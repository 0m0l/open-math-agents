import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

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

private def cellTable : Nat := 0x1000468003a2007fe000ce7f9fd80044c0025cfdbf5000ca800211f87dcfcbec7f1f580048c0018cf9be5000a73e2f84000ce001d47b9ed8006c1ec7ae0016c7a9e9800301e879cf7bcc7d1e580058c0037e000ea789e1800681e077cf1bbd000568006a40038a001ef00101800099d875e0001b0010e800869d474e00013000013a2e81d273ceab9c759cd3b2e61da72e00058729c93b6e41dc71e00137000dc8006d1c470ce2b84719c13bae04002c2000a1000398003b1bc6ecdeb746f9b98002f4000920013f00116800061b46ce002106c9b18000b1b06bcdab5c6d9ad800181ac6ae001166a9a9800691a869cdbb4c6e1a537ed21e468e000db0006e342d04000d2001c7000328007b19c66cceb34679998003299865e00095000e08001799464ccab246599133ec84001ce000d30008c31ac618e62e0018b00057312c418a61cc7b0d000628003d18460e0018100070302c01825fe00051000fe80082400424bdaf5001002f2bc17c5dcbeaed000dd2eaba400390b9ae5000d72e2b8400144b7add0006c8006cc0034cb5ad45b1692dab417e59cc2acc689658002d40033600090589612c6b04002760009c5795d2beae40031a00166569598002cc0023e000450001a8007f95454caaaa5000312a2a815653e001925394d2aea615852cada95000a48003e14851e000d1000258007294450e00033000f2282a01424fe000704f93d28a9e40012c9da74519398002a40014c9ba6d000be80051c003a60003d0002a262981324bc99a5c4d12d8002392c4ac9aa544e129292944002de0014b0004024a9212648e0015b000db800174003b48fa3c4811d8002191c46c90a3448919800674002188ba2d0007d8004440039e001e24491180000400452002244390d21e8640000c85a150010b2128440005083a0d0000b8000710440c82a050001b202804003ac7f9fc440fd2267e1143ec8a9f4460f98005740014a001ab000641ea7a0f63cc7b9e50004d8002e8f03be0010b000441da764002f0759d43b8e91e2740f839c939cc590e58002e4002ec719c50009a800260e037e00083000358006f0dc36c6e9b5000cc8006b0d835c6c9ac378d51c26a40028a0017a348d180030c002bc6799c340cd80068c0026065995000ba192644001e6000aa318c518e620cc30c69985000c28001f0c02fe0004f000fd8007d8bc2ec5e9750003a1725c40008e0004c2d8b516e5a40032059965000ab162580be2be0016b0003f800490ac2ae001962a8a915a540ae29e0017f000788003b8a428c52945000a98004f0a027c5093d000668005309c26c4e934298991824c4002820006d000ee80088c0042849925000048000109023c4891d0000a8000408c22c46915001108008608821c4490d001068008288420e002262088110a4040041e002061f87d0fe3e0941ee001e100010800088781de000401d8750f23a07a1ce000561c87112a380961be001890004f0da3606e1ae00187000378001e4003b20003b000170ca32400070318c4198610ce3006817c348bd000ac0ba2e06a16e000b70003d8001d85815e00142158550b22a4001c6001df000f98000c40003c2789c1404d0a2264000b4258950002980079c003ea0003e1184508e2204810c2488500049082200520fc2987c1683d800594001a81d87500058800734003a01b86d0007206a1a0380ce00183000c7062180320bc1c85d0005f80070c0033c158540b0298003fc001141384c0a0258005a4002e600171000218007e40004a0000e0781d8008101c06e001f100005800034004540b82d0010f02a0a01804c0c8240681103e0802003e001e9000f58000a80c02c06814038090420402201c1180c0900505a0203c00c4b80439001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1020000500000200000000000000000000000000, 0x2596c8a09240000000000000000000000000000) ∧
    ClosedState 279 (0x1020000500000000000000000000000000000000, 0x259648a09240200000000000000000000000000) ∧
    ClosedState 279 (0x8020000508000000000000000000000000000000, 0x1259648a00000000000000000000000000000000) ∧
    ClosedState 279 (0x40020080508000000000000000000000000000000, 0x9259648a00000000000000000000000000000000) :=
⟨(br 119
(br 140
(br 167
(pk 9 26 0x19aec6a02b18e570f0fac22a8d7c86b236ebdd6d47995bd5cd4a41f670080e410d6a81ba56c977237ba35e7c24155c3f6f1e8d47b158f4336de1596dd6318e7bb54aa71cdf5fc3d09ea777935d5f5e6dd12bf2db0fb7c17116db160897080e41311b56586175ecf4d46213da28f0ba9d5adf234226711b53af646db50cc247a0a4185c22abb786b70f3741a5655f72b76411f91e9fe463da5a74d123daf628f6bc0d9d9be2e86aa36cee1618e5ee5b96d75c7c622e619ccf76b85cac0b95dd86a5bb455557a9d76278c456dd59b458cba8f752ab77ec0fdb553a1cfec76bf291822cc3ddb81f56cdd88ab6b83fa256e58731986fa719e3dfc1f3a87e472dcc54a0e8eb8cff1467451d8247353376e9f91efeed632289e3fab5d40fb38daa7eedd2c8e6d1259d5767f09efbdd1ffe457818c51412f31cd8cfe15a348264dfaf9047654af71c866dd08f15237df594b4e7da2ab44f18b7cf71793)
(br 159
(pk 8 30 0x550a166d8099a855027cf7b4413dd6ec05a58962bdf6ba9d3f9ea04fd3db7589a6f5cd0225a9d2eb3c2e6a3ce2ba9762a79f7b5de9263d864b0b87f1be9b42a4d311f69fbd79bfa0412b9a9c973f8d56182ef02dd9b6bb218254e4d15e1a86b2ef353bbc7febaa5db1c8992e6c9e85f9bbd767d0bee12f558a9d3f0bc7a0a6f02792f131ccc5af01fcda6ef23737fc9deebd7670d59e9776eabd3f7cbacfe13c1add8671435bd85c2a4d53b1b64df9327ef9b3)
(br 171
(br 157
(pk 8 27 0x86cab5c9613cbeb0ca9312b5e7daeba3e090b02c4f15ad11ed963eacb5e399d43c82427c98ba63c2b6a174501613d66030fc771e172dd72ed23d9c96478f9aec5a28d07fe9eb14094511b53db5027c9f09c275392b10c1239453b4cec34ba28facc670ed4acf5337176b163e2ed99a2278180bcb750f7c256c98af1b72675779f4de8f4944c17988f602757166d36e098b91bec2bcc596a95237cc0a79bc7150de3d97d318baa7ac7f112af33d7882f2815cae24abcc4f04f02c2d98b0cb9742e395990f84e2c5f682792a7b9e83)
(br 122
(pk 8 25 0x2e850b255b6c602faf118eb3da02859cc568ff8c2e263fd988e0dee2f42c0bdf545cd571a731a292ae553bb47ced53c687a160af3255b68d05e83b88f56ab331f6b9a71d31ef7d3a551ef140a94d3a7254c7da2bce27a8afa69e308988e5da4a9583efb45631af7d9cdea1f050378de83cc78d77b9693c7a9cf8ec455513256b4db47a3a7509e43cb4d968a13e9c2b171c47c27f791e52d39d5660f856bd740c5a957b502b3758f63f741f628afedb0b914e5f6c66313c13dda974c6f573e39a26b907df7744379db518dfc278e65d04fad21027b9f8d2f6dd6f91aaa435b57985cba1b115fde9f4e31a560f26bcc715fc1b2e872151f04f2b01b018e5fd971ab6a140e48e16b9a260add674c456fe6fbec997)
(pk 8 23 0x1062d4224108c891bc54d50aad2ed575a0d8158e5640c0181ab51ba5d8ea8ffa63f94cca8858522ffb12c7c39b6a91c52eab2f4918eaad7d9514759e91b4dfef61c7bd062e3aceb16cc3da52b46841d6a4c6355f61cd5415fc7b2b4057aad7f674ad7d9ce594a05bf8175ab3c67de256a9413cd500c7b56c6b191ab71f083abd623596145c97dded174abf43ee6a372b40c964ab1eb9559e5b8adc580c7b59f7b6c952971b74b3e2a7159744f)))
(br 187
(br 71
(pk 8 24 0x1230330aa0d2f4a378aa83eb01b8d6aab88ad418cdf51ba5c1b01be6ec0597f0f90406143ac52387cc4ad66528f65d3f9f31eb30fb8dcc0501a0f66c692c5ab25d712ec37b634eec8dc298e0ae6fc73fa26e21f01a59760f1eb7bf4cc4a370501b6d661fd70a53dc7a591cc72f34dcba7f258eb96d795bf64d3bcea4df9713bc2916cc4f11e1f4bd282be4bae2b379915dffb317b6fa7cbbe2e75a5c890c7565efd6fafb4dc065b9f7c4fb1f07f5c8a566bce6450a3b0e74ccfc7dd09d05f934f1f6819f79d54cddbbac737985cc5b147b7c79827f1778def7912fc70fb5c56469fdbe7999f018afbebb3bea94aebdd3885036b9ed9de33fe78c76ea57280ddf0fbee3294280773778df04ad0efedde4bec92cd95ab94398183e5677bcfe4d3c663dded67)
(pk 9 26 0x7f6f8ad7693ceded6307c5791f960cd7456f931b6c4f2a85028ed88ad54ebd9ced6db16d78283b7655e149e061759c279db767b003ab6d43e5b82beb6291337d9e8105769521f96d695ee293d76ef854b9d6a59666daec3a6fbbd5403ed20c8afe6d4dbe1914b9f7c5d164670f80ead67a3a5b5a52af5dfa86fed0fece2783e561745a77d34d2e5698bea292fbe19bdc628afe09e8a6223f7c360752eb992c4da75988ace061f8a8cb23e03ecead53819b42e0becd52aa89019a68e7f12d89daa4b1630f4f962626ece77e99a3731df8e13c832acb92d2cae8a56748b46e6382a26823db8bad9e48e5c6f92fcced5f47159b3c59184c0eab171b4e8ed15e5b87c15ea1719d1f4e9066d6bdf75c418adae7f7c9159d8cba638f10633f7d17ec628f6f8560ebecf63be41b8aab14559b5d775a3bf1ebb45ef19f713bfdebb4513c62c142aeb79b1836cfa80441fd9fc678d31647821df694cda28f6349e13e2e988e19e5d764b7358b56a9ddfc5aec6aaf359b6977f40d529de030569406a0c9be754a52b0adfca591acd73005bb54f5b4df4b56133c74bb6827952c5c68d90bb0c1a0a6d77d5ed0a97def9fc224ed7799f5c6bd8d9dbe52accabdbcac775))
(pk 8 23 0x26bdc6f759d7659d720d68b166cfd666f91f7642a7b967f4660cc34eb113dfb7bc6777a358b71072cfdf067f4867506c9e67b1b6f5eceaaa76c11701fed53b330aae6cf759334b2959d268dec5a05f2117585d1aaaedb6e0bc983e151f3ea25f6916cdd613c4bfb0b5b70f72617369baea82efdd83eb98ac0cd9fbe75dda2be65c63457162c27a5897aad784f47a9d135992d4aefb165488d5568b16a7199331549bf83eed5ec2780e52db762ddf3bfdedf)))))
(br 162
(pk 0 0 0x0)
(br 136
(br 122
(br 159
(pk 8 29 0x7d7d84f3fe35ec1d4751a171cc9613c125d7583f96165debc5d09e2bc5237cf71be27bd269d83bdbd71f62791a7f36b2bf7e41dfdb34ea07c4f027ec2e4b1ed4ccba4b9dbd5f23b5d79d79cdb7d1bc6ac9e4609aaad963b0f83706e3c7385716bd1ed338fd84fff91d6b8ca0eef828e3f5ebfeaa65b34ea8f25086cc7395bed76edc421f46e77d8c564313daf3dfeb0983323614edebd977f239f5d88486176bc650584df36d4da55634784f7c853f66d3a82fcf1a0b5df14bd1090c561754854ebdfcbb77ce685c86d7b9cfe56470b76454aab3b53a9f616417add9c4852785d2caa73a3be42ecb1db5e66b7fcc4b048849a6f9af1499f06d3f7f1f7187db60ecb8da83e7675f3957fe171771bfcacc4b669d4c65dba8c99a970fc7b1)
(br 171
(pk 9 25 0x1ee36d8940632e7d54256d86719f6004847f1cf002070a6587c4f084df050289e7318be968c4df3b10666ffc1f1cdf73c68ed5aeba0a4213d55e1ee77d90c2ecb3ab5eff9755ad91dcba3c1962717f169c87f191da9c17ea5fdc2b42c2ab0bd4c74baf63d76a63dd73e01c008973d1f1ea92eade23b52d2364f1efb9953b517f319aad317d7358de6d948c830b413dda8f8df4b2b4a5ce0fcbd28d71f634b85c5ec292dfc7f62251775e6bdb533a1b9afff1fd064684f668565231750e613daf7583f8c4bf637cc54b1e55f311b27b5e430aacc83056e8442e7a9b71d9ebae39896fec339175f4fe5289ef339d8fb86c61b351d412583f96478163efa7b8c419ccdbf500711b3d63836ad2d4eaef72a0e0bd7b33504c666940341b31eacf74a509e148d00fccac1ec46f18e6558f6241738cb18e4b92b317d6e9f42fbdd83f1d8b3c6dd0baab5e398cbd441e5a080e3c7f621d8a5962547aefec9)
(br 187
(br 183
(pk 9 27 0x32b952d4b3fb654e0df6ceaeb3af88769a1925734b316a9dde759f896e7cdb826d0768f59f387855a647add960f8e3f8c7f6f876475525b9cdf106ef98976af45e7f0fd691ec6f559857e4c100b2cc71e05f389e0b71061b8c1359806522d19a09b41ceaf5481bfa9b6e7c837605e32596fa9c7593520137d2ef54156b1acf2f9c3c2a631cd66e7fa1ffb3ed4e0d8332ddaf0f2f5369521b95adf4b95454db4fe08f676a75ddbe40de30958c6576a514837a63a853f62b1d8f6bb6313ca7129a61ba0bac1125b86d4a4fe2afa76698c3676b95b6e058da7237cacc67616ea9172aad2c0e9fc4e84f1587dba62c63331dd827bb5553acc60fe38564799afaf51596f765d98261f3fa1847f7d5239894ed41b67576432dd1a7387ab48fd37e3a356671823fff636a03552ea0ba8cc2b5065a89d7e3a3566155380df5ba33159d4ecade73ed9a6d90673eadf738841fdab42d36eca9b5b63b0189e7a895895adf3edfc8ff9f0f0a93fa9cbaefb2cf665f87b2a964cb5b87e479d8fff47f4b0e45c1ef5edf21c9)
(pk 9 23 0x1ba17636a20784e83ad32d414cfbd5b7b263322538a5ca43b5787d5191490e04fb3af8be4973b513c64931edd40a0896e65cc970312b18cb9f3899f6d91e64ed5baf54087c4a2b6391999dd9b76649148b505668d7dab4ad6faab6bbcff8c5df3b174ac32e24a9256b7cd7adbbf89aea0ad67aff936f192c87cb9e58ec658d66278c7f4730e6dffb167b6250ed8b363a142b7da63dbadf2378db8c061937ccf817e43db1e23fe66712b38c8929cda297dabec3e3b6f1335b7666152d1c5b509866047de3950b5cf9b7232b5a6334cb950267db7997c4c67b34fe46d292b64633e061ccfff605f777fbc36e3557d92eecfa0306e92db69a057766071cae7db69718eb5148abb6cd18e4a06c27c8916a0441fc8140c20986c3312f2aabdf36c0a06539293584df2dd41b983b2eb19376c4d35d8f6fec6dede279b696335be55e3e0186cdb253b5d90b7dbb3a5))
(br 183
(pk 9 27 0xf66683df7df4db09e2565a5c7d2c0599a2a8ebd43e0fe375a3c19c9eadfb035f5ea0b1efc3c73f7cbb1533366a4f2372a12eed9f067d56c498ecc0afd87c93c90d5a92fa0d0378daf655e1e8f7f0962dbb51221019595a0fa59fc2beaac668017878847f0d832eb631510a4a16419ede390841aa5568135b52b5522b14b75668e069b6474c8eb8d54bb2d6ea59765677d9f204f62975be41f3378857e1e0692eb46d95d998cc6641515eb3758a43f6ea38e713d1e920d6bdfc0e042ced8cdd6c62a2b7ab6f49e75dd88608ad2382c4cc5439fdb2579544cedb85724adfad7a4f6de09f448843705a0dc541b493b51707ee68cb74422def1c7bcea1ece57b0ac5d0441fc884f7aa6dd2956da82e9633566a733eeb5288fde08457c132fc3c775a5cddee687edb0445d8cad9f897d567db6ef901baa4e45a0dfd95aeb972b41fb6e178d1e1e5a0dacdc4072f6b4a15bb525c56a7210420dd9a9fa5eb42d29c958deadd59ede5cd54b096bd5d6dd7ca94998cf6403a897c91d7359b9ae2a73f8b4db93db409efe1987c1fad2ae3066b73ac7f97bd8fe66dccbdfc9d7ba0cdde5a3b71f1cdf6fa0fd6bd51e9f8378d2b45c56df)
(pk 8 26 0x1befa31f5c2bdeaa810bede1982906efacc6f8dfa563d91b7bb577c9ab34fc33b08c36fbdd998cbef06e12433be94723b77d661981c76a37dfddf97364ed6463ab11fca70df6c52b186f047db7db266a087cd70dc723ab177db48e9da80d8d024d41067b6b336f329f988f8e3173be95827b8bad1e5292b7414d9db1f6df67c6fcfc1cfec3edb033ae08df6bb68df76a3ec4adfaa710182a3dbbf4ddf93e4cb6f9584ac6af09720df631668aceb556ddabd86ccc2e918f67f414b0e42e67d4e5a87e4b2185456d73f9be77f5e27fb3b67d6bc283b8f82b392bb)))))
(br 152
(br 118
(pk 8 23 0xf3030f6fb0072d2f6757ad98f04b1d0a5738f3a8578cdb623dbe13acfb6daf548f52d6a59fb799af615506cda73e36a75395570c4ef58763d91d38968d8e655eb9b711ec3a5368f4a572b981e3e1d81e6d6d877166c8b54b66128df2a81be137a2b27e7615bac7a5903cc8f47bb8789b71f497fcea07bec06eb350f4ef0cdf78b5c3c6a036dab4771e8dd38903e9c529771e32edf160d46e030fbaf9c68846d5be6d9739c1339f4fc1b06ae1fd632b319b0fed3893a8f615e1f1af10f46ac5f585)
(br 106
(pk 8 27 0xf63b1117de824d75ecba87b0d03c6d43db0c960b1b506a3cec1d95582f418ea3981a76f3be38178dabe9ae3b037edd48f41883f5df1fc487dc7c1dcf9b2eb0ee2c3bb30f60ef10f63b61e11dd961a00b84e662e3c41b8e36d9b94802c3cfbfa46e4e91ee7cc58741a4a71ff9b24bb8e4b7989d0183a07fa9f606bec768f6c9f7664abbb8787636ad1b30f045a9985c969b77d7ab9cebdb8aa9a1d875aebb528839ea08165ce0d0bf5822dde77ae688b159be031dc788598e9cf9f64a0ac9e2d70f3af891fea4bd10c59d83a2bc4d8f7abb77fcd1bfb711f38be8f64d00375d463d040f1f839f13ee3a3b417581ebb35)
(br 98
(pk 7 25 0x7b8f23c3b02c834bbcbc5b2c662ad66db76e62eb6aaccb8e9968f39976c3c65d6982679f55f0f022d57895a0f23c0c32ce6fa88b1b568de2d4cfecbbf508e8187bf55c3dcd6ca37dbffe013ed74799be0362f6d1d7d1f0ed8b2102cc5c79be0d7f1ea5d03de8d4358dc352106b975a140e466f57bb8b5da20d368d5ff78792d74d93d87c4e83ecb0a172b)
(br 83
(pk 5 11 0x62c1da5168d480304b932e23ecdb8501aa36f5)
(br 90
(pk 8 22 0x662559a46eb16b642cfef466472ddc38b294331de18ea2e4ffcf83cb4596153fbfe7302af65cda6186e3d70f068297d465cd16a7fa60db833324a36a3d80b0355190feec39ba9278edde035c83555345edebc4866d13a8ec41868831fc5c78b90fbf1df6a211826d1b5852c8e606ede2d68b88cd6fe61b51cdea173a82f03d3f169fdc442cb759a852f08bab76185cc3ad8f09e405c7d6412049b523cec1a7f716fb5df51d)
(pk 9 26 0x1b25562437199ebde1fec954ec3c81fd2b7d3f15adf3269bfbdd7bf319fbb346b22b494db0df3b2ac671653e587e751f67967c758241eb297d4f59f9de32e7c32d45a6d94b8df0dce7d058b151b9a6bd1b27adbaab87a08ec22c655747b37c1b81a37eb72cd9e55c3d87819ec86439fc75d2d0373a8edb2eb0fcd4168ccac6f86d5eaba060f4949ab87ae55b55624db3de6099261b8bac32d1a9006086a643b07f1e52876a876062a371f761d87efa6d41746a320315ec33b8e8bbc41b7f52b46f8d6aac3bfa3655a2d37eaac661dbe098f66587e1b9558bbb23cdacdb861e5d4187e9323cf655ce8771d0efe80e998f876148f037b2431a9b48faad123fea596585c7b758343cf8fd2835f48f3b6bbaeb45d022e3c7b06ec3ccb7d61a5c14da2d0747726245e5c74eaf0fff9969738b46c3a4d16b160af521))))))
(br 157
(br 171
(pk 8 28 0x3e1f32156889d1cd2306cf53f76e0ffdd44c6833a91b8530cad0405e33a83e4dbe3c5827b18520cfd6a3eae4b57985a0d993f053abec15e751cc563ac7fd568191e0fe3dd2085e01b5e05bfe092184eb5f95d4409912826a2141f88935effd390640105e518b5eff8ac7361e6bf2d3f32b1eb349f51068fb6a631ea0c1f82520501a3f9c637af331c642a7983fde419b4f480354cfa7e63889f53d6cc7aea25ea8deb3b879eb4e0da8f89e5c3c2f319498b313a8ed1ec704f6316f315b9e3d2eedc1483b117)
(pk 9 33 0xf61f1dae5057b69a076c9713d226e1eeb20e14ea3aa4f0c522b4b2aa0b75b782f2b1692a548cc7deb30880d5a3d5a656933d79c0639d2fbe316391e6f1c70d9df750f7e1e6313c62ef8a7ec3d9f718f88ee352d69ea2d821ec3de3b3f31cfdb8b5f45c4bdc3c1b7a8b539f16d37a91d030f7f261e77c4f77bac0b7dc64747261ee59331ba82d76ccbbd4ac6f0f75d6967247a958bf9828a9ea0a2901b68544f6c5b5e034747677d2d55244b6273f8918dce57f4296d0a54e27954278f9a613c3e6dd282c738611b53b45f5ce528fd698c278531d99e61cdf7441f5b98d067df0f5398cacab70f3ec52c64b569073f106d377fc8f3d301beb3e7980e49db9a23e2b411db118b8f3cdf7ecc456ea0f8531661d689e3323a5987cf9019d718a44ef99d7048370f0520b6cef2933eebc58e39b652da05fcd8d5a0f1c5d5a5b87fce3df3a662d5a2780bf31491e2eeb0577c939c09e16018f8acb7f305a554bd))
(br 172
(pk 9 22 0x1f58bfe0bc783476a8dfcd8bbc129ce448ec2e0b87a33db8f158e7f5cd7beb7cf9b9936f043168d8791da3bf4731ca48851e6a162371f15b2a0d59894622539f4b26d638af02ff63eddbfd35c358e31ef8b58231f0d0247cb8ed660aea6325c346aedd23654c62b1f290f63dfb37f4c39aaa370f7eafa8f052a8fbe79c07c96c5c7e8ade68d2e89415ff07cc7dcf7a531b7da6399309e34ce684f6de3ef5261d98e590dc5d63d1b136ccc5f7c3ebfc791e3f579f613c2c199da6dc8ed79b5f4c5e833368e7cd417a4c7de7c963dd7419e6479d8d52ca009cf98b5e0be098b0a1e8f80ed748c2a3fe6a2262f9502aadbd0706acda7ea1abedff30f18265d59828ef9cd1b6b8ab1d9d5076de111fe3a7a8569b9ddf0cd664210605427e9bd04f799b794531e4323cd415f1d18cb2d705f0fad)
(pk 9 24 0x3b6bd8b68bfe658edba2ab4163752963c63f616a162e84f47b7d663b06d38fe62418ec3eedc22c8f10796d17a9a34fe1e3ff38f425293f8f6a4d77cdf53a94d3e512bd4b9a8bc3cd4fbf563c5855667b08f317a23683a9deae7c5884ea84b8ddf26827f123fe5d606d9cfc0b24f1f037ce3c1169b76191d0620c79037451d1e92e83620689edd3cf2c753b07cc7cf94bae69b7c7bcf57813daf12989ab4dce62f5c3321027ba98b1f07e4c1a146f8fbda559a9c6bae9fcd5736381fc6d92d03eba52a2414d56ea45bd54ab326a9eb456c7856eaffacdba1fe72a8a52e35b878291f0378c9aabccf8feebc473e2c5292b931a6b8cfce739eb4847c6ae239bd5ff13a0dd5a750fcfe73e6be591d7182b77e3d9f368189773acf75eac663b878b46a304c4a39b2cebf601acd70f73fc8fe11529758dff7bb4433932a852efae1eb336b5cf5eb8d5af907eff81a5c2b937385a7323a6a5c3d72f359b6406ef8ad5a9749be75e158523ab1d2e31c5524f6358f62295fff5075af0fd663b1cc7b96c6f90edd44a9217e856dcdd6297c8d5e8eafaf97ba0c122d5c3d2e77dbed70eac5af7cbad962b655a6c71d054917)))))
(br 145
(br 159
(br 122
(pk 8 31 0x1f423613c3de6f10b31cb57a8554e3b4baec4d2d054c80e05bd718cdde0ce4f1751ff413fdfccfa42c304f6cede0ab118866121742c4293d7724fe6bc62cb32bf4ea7b23ab2093ec912afe4b8a8956d109ca974913c151ee382560a46251e82330fc19b651c3d1947aecb51685c6857ee7193c427f27e3d2d778cb9d8c5fcc172007ee4857af05d3318e6eb228bb2db6a74c49b5376556d4ba0902dfc3efb18fcdd627973413111cac3355e15067ca1f3889e5cdfc2eebe702cc44aeb1cdf6d6059fe483e3d7dc27f3bec7304fb9824f37f05d34b)
(pk 8 22 0x313cc964b85a4988338f23c1ae746989fe1f2e91faf3235e64e2331da590fcff4bfd33ef4fe19169892a45416f9988f7ea5c82cf4b9975f78e233f51e5a809a5c93a61561b65d6df065be45d306bac27b64248ef4da0aa74b899b6f33ee6ae46442fb2e92aaa4b6c9be5481c637a99f3d9cef32d5caa76de71630cf3cfb09fd6f4001091d6198ccfc14541ecadb402c0e5695344cf19d525e09cef37d346c3df399f7d39e28449cfa63d6319f06a92a0a312cf859ce03b4c7b56663b2a413f63d189410b7d92a67cdb44807512eb33f224317de73abeedb9ea0a75f11501bff2a48bca8dcea0a157589e967133c66ffbb))
(br 175
(br 99
(pk 8 22 0x2082bc40beb36495c22b78e03f7814c7df071b215699f4cd0bef6db00a492e94d3e681bfac0e4b496d1c54e73ee685525e3d98cd19af1f3300fe619a177303309601564c770b9c3ecb0f2f323feb1bacc56e334b9a48cd5adbdc2c32136d9b45bf9b192ca24797a3119af1c5c0bab5de1404d1ba7e4d5b76e92ac6db12bcea98b2551d050070b53a3acccff2df4d2cb9c1262b9321919b2783747ac27a155cc66adde662eb8d)
(br 90
(pk 9 34 0x79b9a63f87b94826d93583725466c967967919fed5e7c44591bccd66ac824fe36f66b40243c989679704c2e4278604ae09a093599a3adb05ef32dcb3c9098a9b755529736cc9f6b762145154c718e1525442aac6d91290b231c4f5b9fc639c817141fad4dfccd993c179e3b943659a9f96eef53a91a4f2cf2293d4dc0b7f0f2b310991e520ab1fce94b9cb85daddcaf73cb9ab7e8cc3d31c17be98844fe2123eb7cc12d948903923067e7c219a62514d68d3f9523231092165c134b9c275bb68a588de1254ba627f87d611b54b2a25664013aec98eda715cce24a4aa5d8b3cdc455e9a25716deef673bc24ad212548f53e2c6717316782f2e0cddecfa480b2dcf1f16493c7e2a738d9829c5b5816b31502c0eaa0cd734d2af0cc7d9a5292b1764f12ff92ece3c9deb90f99ae7c91201c6756acd1a2a357c892dc2ced52559152f339708156df2270c398cd19b3e3659ac30dc6733733144b3467fc73763c5b86e2e3c4e2dff6b0f354f1fa7d8af44b9c5e91ed64d12a4b39ffb6630cc9faaf9990b319b1aaf9bac52e504904c2f7619ccd54b685d9c8580ea7554a258a6e5d8f8a4859334e28abb3d13c6b5d99a330e5d48d0fe88ce1f99afe18d53fbf1c252f51)
(br 72
(pk 8 22 0x3bc95e2c3734b51962c9adb15259b6a55d92c640e798cbaf19f4f504c3d67cc58a93465e77302c56e67caef1596ae110b1c1065d6b33d5381db43d25c0e15bb2ec15972b346e67f8c59ac38d0cf4b2ef1ab4cd0fc9a8f4bb88e47a17e641319292ec22236e6ab4b512bac2a8f4bbbd4f54eb148666b195399d1eef3cc2d731702e25e8b34671f0bba892aaa82c71ecf13f6719bc517e896cf7a62d6125442c6aa832e1299ab519cf3fa68ab36d1344462dc75146b3c52c7c13fdaf12a211f3d1559ac5b681e0959ae203a959e7acf8ce2ec7fd635489636ae71af4b8a6703da6704c4a19e6df198ba7109ffd602b0b8f2587dcece11556888d9ffb6454db8ec59e4b518a5aa845b75a2a84a947fb4d22d55e7b7854f407efd9)
(pk 8 22 0x3eaa443b23346d7ac34bbe954148b719cfc5bd296a66b3be85278efa5a904dd6236148cde847643d6d2dc22b0a5df5663cb122e85cd967254ac4b9b589a702a7ac4991535a1e8db3f4b0ccaa2a210669512eb52e05a712fe7e1e710fd4ed30fa3c25bd8a030508aaf312abe5fe91f24db4acdb9e817ad4d7d2853e62b4a7c3d9c6727e955b8eb12db7598296e8804224fcb3ca9eaec89b74b0a52a5b884ac53e663d199919cad7a0aa6dcc3413198aee63de1823d31208f985412f0f59dd82a45613b2a50ac7929d7af3ef04f29d755a8abb798c92aaa07))))
(br 187
(br 99
(pk 7 18 0x2a88f174b27ff9989932bd656dcc3f18adc1901d53adb25d09e47b9bbce2e6b64959a300b84ff6bc0d5487e621e42244d32473cd6f4a75d3bac0757a005b78c8ed8daf0fb9ced4ad75975cf1ee36662c5d268ee9c2e256012a99109d6adb8797d95a5bbfcad1ffa3354aaab0ba582ddf8ec02323d8ac664b04f0b66c9)
(br 67
(br 180
(pk 7 23 0x3ac1b5381be291a5b6ceb1170b331594a52f5e5429bb2d5cbf69711b03fc6a8f6a8d7084476964064be32d54ec5ae7cc6725389e64a2972a94c9cd39d2fe62a0e6b966a28069601f112934644cee632c2d59922e6b9c5f794a29cf)
(pk 9 26 0x8aa501d5ab99b3230a9f6aa9104f33152963372a45068fce2b36e80d9eeff3228948bc4b3eb19bde030aadc0dfa798b8b3f313694e25213c06ce6ef08a90ba3dc291a9cc85b888eb722f580dcd034155c8a7cd9a75cdb94ab393cefc33edde8262dd15e693f2a7147fd0ba522e568ddf375a3e32cccd06d4a41375944e54527b166e2919e78fecc8068a66959f603a5dd62386a341b14e667a854c6f50afd904dd61715b33376cc52e332ce25807f677e2c4a4d4b827f11ec6516e6e7d2554e2292cea92cc5924e32689433e99099355aaa8be9452adf166cc8c4b2c6cfca26889c5cf283b941b26adb845734962c92b78a5cd3f63170954a59dce9cb304fb98a9542a676c2ddf6aafaf12757ae3036db291721def0a73c59f7c5917b0eb9e4f1c96929772a3762c0f06e44a9c2a67f59f6459c605f5a4c8cc6577633facb74bb0092ca5786c1adb05aa9155be600f168ddb7224bb4bc8b3ae4891d2fd3168f75b3479e3672ede7c40f245804d3f7352fe671079c72d572710352bd1652cb64f3a533f74bded8aca46680bef53a4e2d4a6700fcc0e949c7ad2f7300c559f))
(br 59
(pk 9 29 0x7f31b6a91f95a56355089b42a23cd75b669168e95ac43f1d79cebe247b9c1b9acf647b1b1c56b85ef1e0ad2ae7cc528688f66b70c40c793ac5c47655fe245b9f01d9e5aa9cff0aa0bcd2256667bc0301def24028b2e7c27aa8e790b3aaf6ccd72cf8771ba9cc5bd5ca8dd9fc42a59b2bd6655fe5546854ff49246c72d5b4ef837618eecc757cf6c03bc5b5cd5280db25200d2c9de16b3269dfc5d629ad128ec7981807b2e28e897eb6cda924b09f730d3b30398b6ca9cb536acc2a255c8794741d03c3f26f78cfd534c3c935d67db33beaadc5680ee62e295d825c5f12466473edef7715da4b334cf24d7294af69f5c100715412dcdab9190fca71714aa9578aefcd9a5cc1616f66dbd8cb9822911b0a98ee5a536c0ee232aa1f695cfa0acd57bc03959b2cf84703a35a6291c87953bec22dbc03fd6d2e62e712cc4f2449b4c495ba295c9734d19f729376c13edb9b22549eb1936f1c747ab9f18e03acf6cb9b3e018a88eda2aedc105575446db291af6ef213539f7cd0af11eb54d30e97b67d04da4278cdb0a9b613daf47bf1fedc573634d1acdb8f01ce7dba4d69b199f367)
(pk 9 30 0xeb79e33ed28945253dcc5da0114eb3f225cd195efd92ef0094e3c9a3245db318fcdb22952ae7b66cc531b0db4ef6e8ce9ae2cf19fc633928cff59b7769229ecdb4ff2cd4a67f0c4f3892e27973c593493665a83c9298ba504fe68a88e8ac3323abac654b0400ea8dea578c4164bbeef6f54591b695e07a48af197b5413037b792cf2dd81b112386f668ddcf41334eb11d75bb56a2cb3302ef66d01f5406d1e2523eb2a413db8a296af567ddb948e66b0991b1f6411f6dbd6ecda8b279e784f3ceb4eb8ae523c8c046a99a6d492a2419129180faf64caa0917098a867f88a5caf561b6df6fa8ebcc2e3b34d9b7312954c820d5972370303dbadb6bccd7a96ae5bb3accfdd975b68ea893680ea758601e55cb8d249a1b0aa44b0985c8e104c8da2ca467525982154893696a69b6d9af572993ccda47192b38ec9f4c4cd25034cf80d24e246dca96466e6ce19f880e3241d35db3e9c4d6341007d972b0c4a03eb3d5db87ecd3cd4fb66332109edd533e29a54b))))
(br 99
(pk 6 20 0x29ce68cedb8224ddef6d8999369527808042de976f3bc5cdbe7e9707c71ab1e628d0f20badc8ffa964c984d544b9e184fbf8e319a6999038655466d2beb3c4ac6fe3345b9949b3)
(br 83
(pk 8 27 0x1b7c472a2f53a5f6d8b07f8b4cc8664f09999269d79daf457d0758b539448f20ce5c27fd8d333eb534fd58b19f9f18ad601670305444326db3c119c94328bc4ac261101bd596fad1735890cfd5106a9b7a5da7ca0396a641d1565e9d2794f4ebd4156688efe3392844079980601e95998fc326266b9c5c73e30b89584dc73c71aa96419e78179da44995030072c99f72836e2b962d2fa6110b91d4a5226ee51561312b1a03058a52785ee60dbad6719c7e93c224d613a55cc2e6dcbb759e29d9)
(pk 9 27 0x585b6912a740099f2df16034109e5ee0267f0fc3cd2ae59980e5508811c5897659eb326b180e7dc268013edcf795a133b32e573b9ad08b09a377a80c5248caaa936c03199336bc2792a2e92d299fd914a52d68de39d9eab34d4b8c2663c866b18cc07b6eef3695adb33eefdd0556682560ad4e6689999fd915b4a66a34cf8cc19d9ae6ccdde77a9f74db27b3954a5ad1bc9a0663977ae4225582b05eefa72d84150db098cd2b10a349bb277e336b3c53c452845c54eb9b5ece1e4b767acd002c262b6958b55150554bde6d8a38836bda3557a7ecfa44aaa0b3c67c62e0e22a2b6de29729b6e6ceab2e05d01bb68efdb384701c4cc2cce42cadbb3326c7867dbaa7f84a8ffa05b6e28ccdb5b9b5de2a6406aa9945e5ab160ebea3c3f77b45ea13ce7d6133e030a41ef182e890f79988d8e49f1d4ee232212b41bb))))))
(br 122
(br 188
(pk 7 20 0x1bdbe62bb0afdc1a92f353304ae41fdd474760d8347df6cb269b5b6dd4fdde2d075725daa0fe2213c973906b747c3306daef76c93557a7eb979d2813d5171658365d0f2e7926bcd558cab042dabcbb52aaf7a7eb9e5259f9)
(br 161
(pk 7 21 0xf72b092d3f87df6ad474da16c69f7764dc441a7b98f66942785afb5c3fcc9fd50455534778fb6f7441d9f920a95251644381654f747368162208af835724d550ccc9b2826d31da681713eee6359a8bb5a318e85c5fb87aafd7)
(br 71
(pk 8 25 0xd9056e60389a834accc2b6383edf06603bf8de4683e4194cdad2dcd7794ccaccf88266e6528ad5253a5f64bbdb07c7f974fdde2d7a9517c98ae42ecb46b7c1cb671ee94a37ccbe44ff33675c6b1db5e1716906e6e6987ae35cb26bdd974df2b48e4b618b569a7fdb95bff36eecd331f5c4776acb2e82c83cb099cd56bd049661e6fa6eef568ec648a116ff85ee3cecab0fdf61935cb25da663110e99958641e4a57f218ed6d4962b97128e2224b99634779447c11fd8fde6beca9c31d5a3dbfb7eb252a5d1d22f16d873969b89e1931dde1906c56a56cbbd554f2e6b7ab6f747f3d43fc8e5dca4b9bc4ae20be0aaa9cd7ee6a799ff355db8895de7113c63ee4d7cae770f)
(pk 9 24 0x294721894719ab2fb21ada86a3c83c86b1ed61a84f920907f64f9b879372ac82413492b0f69b8681f4b450f22d4785de7c1b9e6833dc2e622110cad0bcba0c968dd24d4c707e1fd73fee2d779dc3c4b106c5fc620d0fae1ef36741b0cc12f3e4bc6b5ccb92574e86a431d8791588e1a9587e9d3886e4bb5857ca1abf8bb977c895ea4d71b878370cb76bc65dc3c1a31971dab48f7f2e1e4be318b5eff14fe973d97455906edd955283511608b0fd2c8eeb226f04c91e4a1a8778c9370ffb25d4a16e0d6397413c46476d60692c8ec60911ceddb8ab0fcb87c50ecde1abf97483962bd36e863c78fe472eb2c76328313dd48f0b8633708efef31f0b92c12d90c362ff70f1583f2c98f6cf90d1fc4f972b2965720f89ef96e834128d38dc3dafa65b89a82b8798ab51dd78139652906ab5ed909edd16a347ff93e6e1ebedf))))
(br 99
(pk 8 31 0x1af6b9747c5d8f1dbc3d2c9968870f658242f5a9f9e6eaa8d88ea6619bbd95674ef3b0f25d8f06b459654b5e4b3be4cfb7f8242f5a29d6deca92cba6ab4104a448ed73ad06e19ec320b5fde61f9878ab6b9763cd3d146866714085d8b741213cff0180f63f1ef0f0485d2c9ff5ad79bff1c2d6d0ff478665d2c84f2d765835a23e9f865d47b0dc12efe6ab936d516a35f2a56b96ee75f6c98e0d8ad70f)
(br 157
(br 159
(pk 6 15 0x25e3c3b1f3fdce13ccfe224f3d523a92e498692564973eb8123ac7b9c5c8efb91e8d05b5e1f0d7dc6d9d8ce282d821d4252cfbe204c50d7dc3e1ecadaec43d8b5aa8df3)
(pk 9 31 0x14cd15a6f7655f68dd96e74b829217ccc060dc67b8e8bd96d15653769b74f6165620e2a3725bdd2cbd4b770b4417930f68af306e8dc558edd4558fd7a6e1df393778941dae39626137da2f6db45376333d17b1ad3ecc5fe0b81815f172e084f35229b79503820c0f08b6f72d55b33829186542cbad79afb84f3ddfefb50af841a0af3fd7c07c3104c4adb4cf00e1afb95ab51d3d589064835e7de451512c071985f2b17d2c398a453236d6917d2852d5605fa86d2b6386265f0c01db4565a478c52fedde79c1003d6a4dcfaf3cfed96bdb44425bb8456eab3cca5cf3910eb27be19e722cad1c82c5467c9a2b458d54279752cd11cb0d557b49e8a52fb9bb5a766d9ef8059ed161b135052ca91de57aaaa04da7b009ab42cc58a83435620f696be030cf5c7c29476931e478b9b4c5ea6a528a9049739cac82e3deee1c262b2585dba92f5353edb4c815f3199ba68a2f0cd1b041663ff02eaa0bd617a845e6abd02e5710ce0ed84ebbda7f23d54e9335528ce7954cfad0bae43340834dbae05c7bdb0ab75ea32293a9febe3a8a5ff0e94a8f13ad3c36b))
(br 159
(pk 3 3 0xbe2d8a6ad7)
(br 167
(pk 7 24 0x188d61f0a825b625fbd68121b836d15ecedce46bdd350b4ae5ca7f30b64a341a209ae9d798e40ebaa48342a8d1722adcf3e17d706bb74ec5e346a5bb2cba2b450ff388e1a896e706eab10270c1a551fb5c35297f06b19c5be5eedd49e63ffbc495148cc5ed8bbcc3e7f7f81591b5cb7a5)
(br 87
(pk 7 25 0x62c5b3c5635d545a92bced4ba3977b33314bbd58da68bd868a6aaa2b72bbc541b0ccd79205e2b35848476b7de786bba4786b14fff7320ac68340912d692bcb511b53aaa22444c7168371ac348d2b67b336e9906deadbfcc2dd9)
(br 124
(pk 7 24 0x1a9d928deccd2325816e7c277941f8e9cbc4cbe452a5cd44705bcf952cac782f82b90d6e64d23f3cd70aacb99dbbc075ecb56783ccba2f25eab74e3a2379ae2c0dc350963c2a6557b4db44bb8bddbaaa37b2da27f9ad391eef198340762be3c4ae12191d8b1c7268b6e65cc3496cf46996ef983adb)
(pk 9 30 0x173368a82e633154ba9d73f9a95e8b243369cf9763c1588ab2470f91e27904c836dd62d026d06aabdfbc0b46407468cd02379b41a2a8eb3c1b6eaad382a3f0ad02e386294cadc6d414b38ec82bea0458ff8b7d9514511dc5975a2038ad2e78fc48a0676e6bd4ed6975b2445cdc5a2b7bb120b16acc9e0ae09d91f240fc5cf09ddd12d9ee6a3a5a87d2e5d7d8ec8b86039e66f3943641d89316275cd61b1a6e5d1db9dde4b87b457f30c7c07079392e98e63e71dc78831fefe9b71c8de638ed523b77f62405e984f46e4b8f8f6639fe1b897245483bb72963e95e02dfcac8f25d9d1d8f9fdce8a48f3cc706c6f29605279b4569316403e08ff8c8fc5b759e1db182f4fdde6d67c552bcc72d0ff5a6250c9192329d8a396bc3c859defe5d4b243f739afe438f3b72745a1bcaad1782f1dba5eb5034aa578776dca583b7407e181b84491ec4a3a046b40f5498e0d88b2fdef749aa64dd6780fc7b74ba0bc071bd1d7ad69eb9e56c9e2b1ffdcca4d391e3f2dc4562cb20a6dc4b8a83106339e16c9e36dfe49db8f23b3bdea563fd3849a82d8f31652fa9fe3e16bf84f738decfd7))))))))))))
(br 115
(br 159
(br 134
(br 152
(pk 8 25 0xc3b31bffec18660cd880d867678693db792c178d5ca2913572d28bc0706dca19af8b5efaa01c1e1bfd42ebb017a684d62e57ad55ccb3ef2d967046a108f1dca5b697daf867b635fb60bc6f46ae79c44f9c3f02f7ab6d9516e0c1a9636f5f2c992c2825f01b4db3d92e682a72d502078d536c1b6f3a99f17df755debb16b65eb4c8d02ff6f51a9bed962d153b2d2c9282e19c36b0db3dae62d77ae4b6644f)
(br 157
(br 166
(pk 5 12 0x3684f1b6b2fa67cd945e1fc3b9d8619a34de6235)
(pk 9 33 0xb083cb9f6759560d1bb9c5ad90cdf4cf87aa9b59a052c884aa61e757b408671e13da20bfdb2cfa764091bd5cccabce739542244e9f30203c4f7dd78aac5028dcb432b67a55d9db3d4d7eddc91e44028bc4e99f46ef5d79ad0ecb68b9d279d5721985cab3512f89d6666ab33ecaf03c1d5996d7b6199daa2d5c9ea05b28dc7e7391ed25aa4f0dba37db36f0c0f6c86669fb4e2f9cb9ef571c3d81b623473c6487fa390ef0f6cc36bd1b8fc61c7956e70b9af6f07bf94fddeb93d0f6da93ccf866d961e99f6ff154aa27edbed5787b7504f55f933ed943a3729db4b67c8bbeae52a1570d884f032c5cf54b321af6a5f658edf70709e2cfee9db237922d96b2a173fd83c61978766c1986cac79fe61f3c690e3fcb32dc1c27b441b5b50ff3dc758334a5a49834dbbcf1db62f8c3ff473c558db323b26f3dff4397c72cb36c7e0011099eea691777c78cb7f8cccaace347f8cf8ccb38dc3739ca787a3d956899f612d5b73f618aac3f13afab90f633ea7fb2f5e10d8e19af74e6f19d3219690cd1a71dea1736cfdf5725ce33d36c66a8f76462d9e716a5a6a1f6a0265b55db2d413cb43318e19afef1cf9bc3f3fce78d320792ad36ca042f))
(br 92
(pk 9 39 0xbded8c6f64b0746e6f9099931da7181e41e0954a4585226aa9d03edb887322281319aae618992d4b4d34e056c41a645a4d53b5ec3c5cd8d644b20f9a693ae544b0a0deacb4e34089b4e3a88864b41d2a20ae6bfc19b9036553785d04072f6f60e0798ca44b2d0c88a04256db485e552db514d36eaf1a497f8fcd5cc162240ac6cf87a96b07ab83072845b16576dde0e81e810560fe406fde0a8d55e7f3fdc70c76cdbf92d9c777f6ef127d9f69a8d168c495b635694383a079038ecc36c37022fe56661e64609867c3d0277dcaaf658edaf05b44b6f36a0864d452812cfe59555ff659a06a8c5ea9e7e0c822d1a08e92d83a07b2fe50235129354f1e4fc32abc1b6a263ae7b65b0740f778c70df076a203836b9bbcb607a699d350df4e6dbd4120d3fb06edddff20c8de07c1c83a1d353f6900f5cddec444db3517b54b171b666224dbf95385e3fca01820db511ebff324d30f7d8d6cc5b1a935a4c7c66dea703d8c2ec1f890de1bd52d2147f8cb8e067b78d5dea74106906ccb3624d18755fe3d7c2b78782b320d5c9dabe4146f5f1ed364b44d963b7df39caaa8016a20398ebd8a572fb33eb983659b696dce1bd34e7a71ab1a54a7d9)
(pk 8 31 0x7c90ebe35045db8f6124348b3fb6f05e4d187dec358204b1c7ba60134972f343b7de579cb3f3e56a0357d25a652045b9f19f2e77d8370676e2fb5dc991076289a59cd25986bf4e36a576db2811ead8c75b7149e96d8cb42d9ec6f89ae53d82f2d944fa8b59f8c61c3de9b1997fc5aca87be718a583fd16c8ff4a93f21b44ec8396a744cde7db0d1346b5e7f90e966b2506bf68f3596c1b1bcbe1e99c62def0ff37b4557b9d5925a9c11d9408945af9779be6b4d9e85))))
(br 133
(br 152
(pk 7 22 0x1ca556f8362747b2683a67d1e03a9c7db116f58e33f0d3ac4f04fdb63ed8ccf04d92bd4af1332d5a62503c5519dc91d3209eabca7df78278689b4e8366128644f16bd18dd809f7767b223d058af91e6dd999f36f64e24aa72c2be5986c1299f57589605fa60c9)
(br 122
(pk 8 31 0x1a66d59478288f3bc85f5db9daebc13cac2eca8663904b7cd2559379d4dbb197d278df4d87b2f9fc9b17e747b4be857b1072df73877ba9eb7f4e58b32ea0b1cd8eac47e017f289eef63d30f6c6f53f974122adaf1ca3df65f20d36efa3e04a6df42e1e527a6dc837fc732f8735d0fc0bf4d3a05315652c9bd2418e63c3f6bd9526c84cb2b7cbd55915225655ea211c9cc6412079cb758b465f2df027b1df6bde47af85472d879a52cfe17177360bbed6a87541e91d495967ffb1caabf6d2cb26c57b6f1a9fc4aef8e936a26590fba2597364e0e7968f1d7ecab097e91e82c649d6e70db310f8cb1d51c97496d9838c6ecd9177dcd8c527bcaa22695f20807e52d4bef4320fb7f4c754d969ce2d5987ec64312f9a1997fe49b12f4fd39c41baaecdb626a76318d)
(pk 8 24 0x1a63eec0abe2fc6eeb3889e7a09f9e6f866c66332eaf56da3a1f02fc41576f507472f76983b927507407f9475f62109e33cb5bbc6630e6cbfb660cfd0505c64073d06b3a8eebd8c55952a709e21db32c2e2119bfcbb4b05df419259582b94a96215bfd1a5d8f884dfe71cad33afc8290ed3762151255fb09ed90642271bac5a5da3eccf905b09f60704f3d08ae5049a0a5a92df2c6fad9348c9af13c9a7ac68eac3caeb5537cf67d1ec0066c31fe98d96217fb651e13c94fb03a55f535f662746beaf599f2ceecaa7a166cef35e67e4eb2e8e59530f0fc4e82ba876092185d1bbd5060ecb7d9376137ccba26ab2a67dcd06b649431c37351eb9eeb05e9f9747f81d7c6216fda593626e0e73eeb417abb16b9a9facc46eabe6cde357787e5f04e327)))
(br 158
(pk 7 24 0xcd338645adb1ab198fbc398bb4b165c4c67eb410cd39e81487e26753d25a9feb64f5b7137796ae55386fc4cbbf6227f49d319975906ce7de583f7218fdb34ef19d79f744d67f8df13e3a41c622d6792cf05)
(br 136
(pk 8 26 0x3893b6d8e6cb3751b53505c41a7f7a8f47c75177fda24ff5e77acfec17be43d907173a96676419b62bcc6b61f3219e762a72af7780e41c31679b1559df66176a213ba8abdec726cb6bda863f7d9f1c62debc71559f96aabcf4a4179c69c6dcd8b66383ffd3f034a4767aea236e6da4529b71f16f5e71c5b0bc29275cd26dd49bb32372dfc990ca7ed926a99be47365f3fd2377a9ea13c776d7237857b2ce3d67553a08b49acd16ce5630875ed97ced98cde9f98fbd7b54891dfb7b34fb6bdfc4e1759a0ee198e6dbe0fb2d4e67c17bbd3f3fbe59d7fcea418dec607dbfce9b21b4496b343e98964d7b35a2a7658a53608be2b9219ce9a3b20ceab3258cb189e5577b9cce48937fd58cf532eb0b85)
(br 152
(pk 0 0 0x0)
(br 172
(pk 0 0 0x0)
(br 177
(pk 5 14 0x5929f8e68e9bc0ba673e347b6f0f989e887abea29)
(br 187
(pk 5 16 0xe5f52684f8cdf47b6f46e0740a9c2d81fe505d67dcf36e3a29)
(br 146
(pk 8 23 0x3e59c2d5346ffae52d5eadbc2ebec33ee6d727df973c79f25f0bc156c39fe98279f2bfb653a7e2f8af270e7ab1e2d5cd4e8109de2ffb6c1789d9f578e23d9bee538d385cf5357db4c76b9be59e3a2d927ee4b3e6d16cd9c46f5b00f37aa23ad863cb33b26fdc6a2d9c4172d98f37ea1dfb87725f3b65985b0fed8af5c957faa9e3a38b5f665f2746bf89c66d26371efb7ce7f835e3a60db9ea70ce3d1d46e1f3fdce27dd82693a6d72924df6146eff85d4e67ed82f0ce4d39f46e6fb6ec3c45b0447b3be4b60d3fc3e19bfee72ef0cbb8e8bb8f0bf113b588ebd5c4b68d5caf6a03e0435f12695447fb49b7ef613e9ee3f46b4e54b0b657283a34bf591576c1b15583a038b7eb9e26eac924ae4bec37aa6cb6810b8b5b6bdc1bb729fcdf04e3)
(pk 8 23 0x3e59ecf69f51aa087e621f36d9e3c3527441e75f2ece7315c8d50551b2ffd408510fb65f75b9c5c274cfdb9f8aa0ed0e83eaa266cbea8ddd87e15e9f93b14796a2745b5f08b46c143e6fbe99d96a7572ebd79f4face928ebad9eb34d27fa633d1e8bcceabcfe4d72ae596be524119d353f7503a23c765f0fc5563533a3765ae6aed8de4da726d4e29659be355c8664d36c289e05497c9fc760d67ae5b7e3))))))))))
(br 171
(br 134
(br 162
(pk 7 26 0xc9fc066ab60c074fd4a0bc1c2b3d99744b0c72055f319ed531dd8c6149f876b553ba94a0a114fc0c7faa04c9871fc2e96212ec4f2aaec2799d0ac3b333a1769497d6e82f764bd105fdc0885dfbec4b05aa80b320a4b7baae96890c42ce96ed609e0acd)
(br 137
(pk 8 18 0x1af9c97e9896d2da6cf7286d9fed6641735e6689fd82790bdd81783b212a0b3406195d80ec1b16113fc9672211f6a852265659b5e161f8571ed171c15f60bbfcf76231665ac9199fefe240ab325944fbe927e31d1bed8b61781e0359c1c050bcb67ab37a854075401bdd95f0caf883acc3828667d674df5c82fbb1662226eba20be1884876885d2cb732cc4e417fb2ec72d17bf3aae3)
(br 152
(pk 8 30 0x47bec1bfb552dbd471eecb5492dde3ae4fb6569d864b1eaa25cf785a0f2a8502bef645385b30beb37ac79fc84c31fcbb5f44cfbdbcb35be739c84140cc30f2171f86581f3b945a1744da45bfd87fa21ec9f99d31ce73dde01159fc832ecf62d982673edef3e73e1696dcd05699941555bc3c1b889956595b51ef9c8524b70fc6624fdb2a73e274327b75394325a4a0cfd5997ddec30fc146cc13d83fd12cd060183c9fa057203edc1701fab104a1cb44b55ce197b7a0b3ed0620e3de1e01dda4969af7f1872cf3816c339b48d14fda4b667db28e8a96a7b0073f5f073e71e9ed7241b487fb63975eff81eaab35389572031cda7dc4f054147bb6aa07bbdb2b312b2da2a76b)
(br 109
(pk 7 19 0x2ec2f8ca0e3d830ad2c5f0aa710c8ffa1faa92b760acab00bf1c727d4340c8d8337e1cd78adfe17e4643e70562e4a6dec313cbb030c51e167f8225950b67aaab9656ef48e5ce6f90ecc1dfd5db3a7a326fb9c5bde6b)
(br 118
(pk 4 7 0x598f3a5f6431092d8627e7b2d)
(br 69
(pk 4 7 0xbed28e96e43655ce2d)
(br 157
(pk 7 20 0x316317b22af1662be5662fc491edb0a9d595e8339f2ad31835f674c7d276e9541cfa5f4fc3f6dbbd076de640306d2349190f6872dc5bf3b1db78c5ecbb7cb41f1aa82ff6317235396adbcc7b65a054725f2b05fc717c478b8667f9d43f12c06f6d231738e6dfb7790cc82b642daa5bb59ca031c92aa75520d99becd7662f9f65a17c3)
(br 173
(pk 5 20 0xd1e706ed241a3db29fb6d058d735f1ccb6e544c3c92accce7dd)
(pk 9 29 0x58ffce2fa54a57e668172bec811e4e696991cff7dee38ef1cebe73a5beccb8e13c87923602be75f21d2d99864b59571c62835cc2b2c2fab20cc2df45fd26ab17e340aed5a24b254c5c79ad9e643599e6a040f2d42a63752a2194a99f92bc3217f6e8998cb4c79571c0df4c2f6649f1deab92a207b06ca844b571d136e8959e813d69cfce727ed6dbc63969ce525c4bd08db14087b2b2d61fb5fa608da563cc69f98f4e22435fdb1872957d419be158b422d45b7b5ec588d9be6d3598dfc94750b4af1db85f1236836061835f47b8e5b35f78b93f255de67c15b6033757e9d5462de96dfc3f1db098b491bef298ecf2d4e540cfc6bdd5c9225b47dbfe0cd451d05fb605be959b78633f6c6dc10bc2a8dcb66deeaf9b6275165051ba897a7d9ac94877390662d729fb6cb51fdfe6f8f1c363125439f677f7189122e113ecd7ca2758d864aa04c6f79a64062f8fe5f0189d2dd9d15fd35f787fc6c261177a0b9a2d254b603a51fc5fc5a05998c8065abc4a076cc5968fef4197f62c958ea9f6b96e93f23fec3f1d8f66b1af9add6d89554c955e8ff874f0700a178367a159e96c729fa0a4c8c2ac3469ad071af6d7c3ca9554fb2dd9)))))))))
(br 133
(br 103
(pk 8 27 0x1c4bfc5d955122b439af3fc5a166f92a1f18b5f0b8b54b1ec6fb05d96a660a4ab5e8f769bf246f9c83e96213ec6f0f2eab19169887b39b3a43255a2674be427d6f8be146201858c87e43ef17c0b76e58de2ba04c70f22d7558bf9d4fd950b4e49521ebcd78b93803d7b7464df24bb7ec950e7a2ef4387d1fa61ec2e2d057582eff63675950cc2bc837fc954fd4ed343a3c3e2b10d3a5505705c5b5ecf195f63528e495109bfce195f6e8f619acdca814791e06c6e20b86c5a7325462ea2f9590c3e31210af029ce645a720cd1f4a0b82eea0cc2c65be4682c56b31561f87cdf5290c16fd92c46d3f3ab4d662b2ac782ebc2bde80b55f6d3ef67)
(br 96
(pk 8 20 0x2f8ba46ebff4ef6f92c2d7deed12ebfe13d8cffb5eed464c5a547be71eabe4233b164b109698c5a62f2d9572dd8cbf3e4192c76cebd51d1694bf61b53959eedee7206e6fb5e39b6a3d7dc5a21a74fa0dd9d1680c5fc6a57bbdda117a9eb2dfe18af9fec5b1823da31e57db2acf37c5f62ce4fb8eb4c76af8df3941cf59ec5bed1d0881b6405b16827ae55f7399e72ed7dbbdf813cc51add169becef78f)
(pk 9 27 0x2498b76f8b5f0bb741780e76aaa2f8e75e43197f8bfda1fbfe13d2827924205a58b76f84f0e44e19bfece05c4f970e1085d88bece875cb1716bd465a3f43a8bd3a3d177f52dde199762780667c6636f82e95197b8841739364259911638382e7a6fd3a0b8ce3d13d0e22c6bbed3fc5ddf97662ef6919b4f5ef0a85c83bd1cfeb22cf7738533ccfdd8746e67ac27d8741cfb667fbbcda110321d9e179f7b4d789e05672cc15eaef3d564baa741237844ff75bdd883987310488d9fe198847ffd68a9d921ee3317ea657cac9214acf1e13c09fcb76497db16730b049af0ee3c8fcb5b8ce02d9d4b1f4e813c2ce48fcf02a1b44df8171f0e054b02c5abb25464be674382fd04a16498f62c5c25427acd1797465eb76211cd6105e03a3a432dc22a74fb10b3a431c99d8f0b814b59d9e0be8bbd0fa6728157ced5ff6bd543c84487658b955bfccd4a10b12ecb4278bff6ff35e8733816c47fa54fa968f09e19d319c578e487ee83)))
(br 136
(br 152
(pk 7 19 0x6bd4bca1f80e39a7e03552b4df7f33301bd2ebc84c67d443ff63d30c974bff095881496a52136caa4aedc145c270fe4edfebc7b31923ed272df4c51d75071fd75fd6475961ce04f432b55ca9d055406eb2d23a3203758b5c44f)
(pk 9 31 0x56be8c732c5b75d7070553903960164ff71b4442ad4449befe2df891fcae658af0ee9d1afcaa0e2ba0a9524bae6f78ea4b7db447221627d2b52d96d16bcac1e9cdfd8d4e3968975ff1d8847a15ee067d3d1e93bdd5acb15dde5232eb4063b1cbecdf0e7f79cad05c9d0768bed3f7398ec8c6252710bdc72db739de16ccf7779664a7a85ed16bd8b49108e42e832cc6fbfb9c4f22f7a865beca9fc5a304d9d2b457a370ef19af0dc96dd65884c4723e52a3af502fbc5288d646f96c4ebad8c1b7a81cc6653f294df7a52a0c0b212944b2b3983d4181c524301a0a3a6fb9fdc1525906c33932b6631c424b7aa08ba15f64817a48b87a41a59beb327e4210d577b10f50d82de1e5bdb6e89d16c5241b0f1bbcc64a6bc72c55a312135eea0f851b675d7c97f6723a6f82f4fdc473109d41b863bdc5803bd62344e6498b01d1d059160fa1cacc587df7ce715b39c3ef958e73888596cc98c5c310b0b884dfabbf))
(br 140
(pk 9 27 0x2f85c961ca4e9339a4723db7e8dda6030bab433cb3b5468841ec9f5e43b4d3a22fcb1bc4f234b77d6bf440b7ab105c7b7d1893a148863c0ffeae8bb62c9d4a9c718b6297282b492c2e5dad095bbd32b51e279caeb05411e88873fa8e9b6c4751731949d6bece8373b2df7943331daf68b4a3d4e873926309ec3b3166ba6eddf792a0442cce8ebb51b5a35e962e3d6f8843d9ea485ce4fa5dd692a67638261d285b692dc59fdbb8f6d8bb3b6763f50b3e267e543b09baace765b1a0f5ad78842e0392f7e00c27ddb7e671d7b4c4df0a679bac580de82f0a85dda09013dae75d95a071c85312cdbe3d7692e0e5dc15f2b316a5255af552f91b81d1d17789afdd0738bbb20b7f9e4782b117c5f5dfa12fe8bacf960ed8cba0b918bbcaa50dafd316bfb46bcbeeab4115974830490c96fac79d00f2c6ff28a51f5a3e37cc60f9d7ce738aaae2d0e0305e7d05672557c428e82239f135ee2278ddc584f4387dc4421e6b4c6c5e79c694d793a491e67625563156d362c06d13118baa1d96631fed7f)
(br 137
(br 167
(pk 8 23 0xc63eb531c0f3c75da0a4596c6b41551575904de03c589641d1225ec8edd8e7abfcb6f12eb1ee36c9ea6bbb01c931607d8c10bcbb738e6cb68a3d235c98b0b31c3a9d7b959ea08e2c1f0bd25610b98b83f43e990a8fb65be01b19d4daf126fa9c15b0845af75d98b37fa460bc8333842659381b9d97483922c366c46ffd2d977ce37d665333b5d98baad05ff48c6ffd7b8f83eb324bdc634b11c79282eb7fdf55a177ba5996b36db5851eb160335b5e8f27e0fbfdb3b79e29d3fcc5a2fa14e7d0767bac569fb19cb8bed)
(pk 9 22 0x1c5cd68854ad715dba8259355cef73180d86d79d5c53f059c82f592f679c020f855995425922ecf6b56442b3316196ed7ab4f43e1b81ceabddf45d05667a62213decd04e4b7194387df6fa1c8518f84d571ab59e8327e0a072aab2d16bcc406e77ba58d612dac956675583f8b0a053919734ab3f34d3f0f9fe1701acf3cb90ab8c10164b1f62718e88f1db332e8585dd631c5955cd32310a39418419072d5afc76788365ae58b4e24f59efb1cfd42c2e3dea8af33e3c2bf444d79ea4a8f5856607b4c6f1080ef741cf463a3c3e5b5d0952c14175d82f1e0647d6b34bb5980e916e6b2a9190f24f416561cd8b474822b0fbb59e0f857178c922e4751bfa87919fc4440fe30dc83cfcdb479744ae72b716d620f8ecc9b731f648eb882f66817bb4cd7d8458b0300c22140ff69b31d313febac59c63c41c91ace4ad3343e6d46edb7fd9692062e85bbe5))
(pk 9 36 0x3ee2dca6d01fdb41c5ad954176b6a31e24039ed900e569183e3bc61bc4f1af12bfeaa23607a7e379d44a820925bb783a1c22aaa77dbfff45582eff7f1078283151678ed8b393ec74c3f51be831121062e5ff73d74c618b42da6430b92dcedd1bd9e8eb4a597d974d7b7cffad1fcff6bc847dc956b9c724915bfcb70fdff39c3f20d4a5bc7b584f35e21479745a5f2596fb4ce505e236cf6eb168e844fff4c4723e64ab6635a08d74a4fc6b9213a6b1ee085e3d66031d416df249ff185a561d89e37c5a37d1d3272d2974d63e3fbd5043ec4311f13a0bcd6b36d96182be1ec323e6b6dacf759cc587d4a47a1855f4966efb9bb66270f62598b6f8e36af9ca59e79b5f5cf8c4d36e8fbeb6e3707c64d9a52092363e2db783ff59e31ecf18c5ecb94e7d4e8dcda036ec90938b8f172370a8725f5b0b8c5e563c5b215b507dfe030e6491bb96cfd40f63ea762ce5ea1bc3725b0d5afa88b0f2059086fc26178e803995292d596ea3af705defa63fffed77610cc7f66185bf85d66db1affe872ebe98c941febcd3bb27))))))
(br 167
(br 134
(br 195
(pk 9 28 0x2ecf58320e4dc6cf7790e82e549a5296cc4d668140ae2eec0b13c1562dde4d3d258df0acd53a400e0c95200634a25c13294479cb302f9d830885c66529713ced6045afe414a0e668660a0ddd9beed269c13312cfe5caef679ad04de2ecacbb7d7da82c8010dc2ead73c3967f225b3e056f817b4334135a9df704d61ec3512033d2ef955b66268ad2c07dcc0d8bbbc400bd5679eef5cdce704cd66f3d56d4eee8b402eb42ebb01c78d1757fdfe4b1db5e13c0b019b79c6b1985d9ec3fc65b77a2f6793422dfb105c7b66966df1b5ce3799a13c3db3e031eb7c28a24299a378ec3343f6cdb8b30d9a718b49a73fbc392a69db4fd95e8384f62c0e90f23dd125eb699f316df2468b3da5605d8b0add110447b83cf047bced3b42d29247f98a6dc558a4eac348d24acdf1998b1be4d6933e15b6bb76b34dd0deef0aa51cd8db6c589d4fccd7dfa8d29215d996bd5860d8444d76b3d734a18e3bb46db72cddacf7d8542ebb8bc058e7f667d4aad768f6d1254da871d8ab2e263cdd1fb49fe699216acc2aedaf51)
(br 165
(pk 8 26 0x8f3dacda2fb535eff2cd88f587c2626bc4ad87bc5bbcdfe79899568ac382487dd0b4652a0b61dfeef2d9eb9e157af0540c5bc599e33f2924938eda6e966e5734525a5b67a4a007c48873eb132f9490196dde1a56159ebf2cf85a6e9e7c76113283bd7c91e2ff62da8681706e7c75b515bdd871e05c563b1553a09ad0ac2b3366397d4067a20d57a68360bc5568028bc0f0754f0e18b56db57d168ad07db944f38c51efbfc7820fb5171159813dff67dba8ec6f05e3dee7d82bad62f0dde5a1ed87a256c394eb7e3b255660be18175a274daefe705dbf1991efb92d60008175ac5bdcc412928016f8ff13c0316c069a152584f678d707b49198b5ef128bccf8357b17121bdb17b32f42d3798b13cdb3d72d998b0e9ca91837ea1bd6ccf8e0f0dfde2681bb54ecd)
(br 201
(br 137
(pk 8 29 0x3f623dbfa6e599f7fcda7e3bfe0f1bdb790588f6051ecc9f5af65a0c390df9639f87883e908b25971c317f1f883d11ff3aea3dd8ed857ce03cec0b39f5ef73b7cb2e24e61ccf67cc5904b3cefedf1edefb79cfff1d82e3f25906ec46f98fe38568361e3eb2dbe20eea56f7187f39885c771e37d1e37cadce423f98a0a599625855235da0d6665f3fd99ec63d3f896561fbdc1e675a608fec720bb52f611323ddbc0b47aeda41644b6130bb1870285c96ff8ebba3afc8eda2fbed023f649d23e64683ce91678e0a3b30985d576f61b4417688deffbdc0b2ff77817d22a512fb47bf8c3675b7c893f9d51ed169b36b)
(br 87
(pk 8 30 0x1ac1665df0737c6b0d65780da40f3e4441bbdcfb193edac2acb68bbc9afa8741822f04d8c156391b724fd4e4d635c9bea88220d0a41cb607a7ee56798e46a701decc60af447b9df60326b0092abdc10e6965b3fb1f8901583995ecd7e7b2c0f055eb1bbde240637e2c1e3bf86a0ec432489f5289827a513e24fa06ef1d905358c8f06e2c310d751e83c7f98f6e38e0d43909bdcc429ee952b2f6197acd3edb67cc6e66bdd7b25f6835fde7ae54e6d019bef516dfc3786b6c544fe0d1bcc7323e4c85e43f69da030ac5823dfba19107cf4bbb)
(pk 9 25 0x5b0c78e2b13c15a20dd86f7669e7d0b3665981e91d3a7f85724da35ed165a098786edf02fec0566e930c243d99a0b06e9604f73a4bed9a4b93cc309e876bd1efb19a2be7674e46686f92ceb44ff300844b0da403e9d050a96c370281e962f6cd6b04e1304f43bec0a07b35eed3da05a0b49b4d11cb7df66b439feed2aaf0dd45583bfbed4ce8a263d0ed118783fb76de4b01e1213cb4bdcc41520c15036de0189e51ebb0d0fef54af96debb5ef944181afe6f23ca7534c438903741306822586aab02b3bf6a01c5487f7728ded366254fb0d68bfec320982249637e8931e709ae71bfcf92cdf18fdab344b513da20cdf259fc170712a314d2257e74e541312b863fd3a3c71e3d99fd0446d9d1fd6df6aa76890fe15bae76f839d13a23a98b34399bee70933a3781ef962dbad1048a49506b9c16963af695fd)))
(br 189
(pk 9 27 0x683597a4fe7d94a3c953134ebcf1cdf79f46b3a2e210e3bfa09ad0e3f8acd71e6fa0e8d5510f6e0de76e7d868ba0d9d410537e4f2a435bb7658ba580f62db7b2cdf46bfe62c2554ffb5e8f0fc2797d8681128d838ab1e158fc128310e13a47b3c9073cf958240d4181a7b0a81bf6c46936cade9560822061971cedcb42b3789ace8b5a751034112169d0c60e05d8837b7659c7694bfa0ac5cd66fbcfaa9523176ff79c0dfd3070ab06e7146f946fbc76de20e340de44bed6cc3f8b9ad0715899b6dba03df28d05eb353a83b6dbb592a44237b3a4b5505c170b0fda7389e20c2bd21701bebc56b31fe9d1d5fffaff46883158863c963cffdb58389e7ad0ac02ce90bbfce3a1cc4fe0ca0e1153a6164ac5d54a9e535e7f8850415e7cd6626f107d27a1156d98fe7fbc71a4ac87f3edbcfeaa63f462966bc57cfbf0830defe6baa4b3b45c560348d5561482dc4a342ab3c3)
(pk 8 18 0xad4799fd785bce7f01a5995b9bf61c7fc33b504c7288b06a555309c1c0bdfbb609ce331bf7f3350e8ffb11ecd9268fda861e16fb7c99ad13fb0dce2e168b78deac5b7403fbaa909adbb7dee2b07599ee5ae7df6a59e8b7e6f85c83f216fd9f36dc7b96c8c523f9bf5589ac37c1bc295be5eff4c1efc52aa2d20a0c378122a2e6885e4becb30bb580b090b80f0c1f8076f90fba7d6213cdded3ffa2aafeff)))))
(br 140
(br 201
(pk 8 30 0x1dca7a6be958b77a085cb6624b0736eb1776d2a7403b7ddad10ccce1ccdd5285a45aecf415a2292db161cd2cdffa258e62e52aed22c54b313cf976b167a4b68db5eeb45ea7522c15895887cbaa21c3714b9c4ef70b8e61209e6f989ea9ddbc25561871ec15633eb3d290e6f18ed9e7eda873310bcda2e8f56f3c13f16415294853ca6eb182b2c5d060af01b2c038f2549acf7bb167b8ccdd04a3dee7b3dfeb187b37dbf7d48cfb22c0605b2fb48bd55f5ee5d72d3a62147cc5a9412e7636f8de9125bfa413678acd78699e2e419da9f2a58f39c6fb16eb1a6782f6d1565299e08ea17d1768732711e73872359696056230f1f3166ee34a8ce421d42e7b37f964b2550e621f0af10d50a73db7c4f7f)
(pk 9 21 0xb30502807a51bd3f5509edbd1ec71badfc583fca1cfd981861e156c0ae55562c735cc13940a030dd9ed7f9f416582b1a35fc0dfed479f6bdfdbe7382adc37cf54e63e7d98e7f3e8d2543f2eb0992df6b22cdd62d9ecb1f2aa0b182c6e6d8ea4b0af90758b19d03d7bef68fa158d5b6d16de7d555a8f0f85796eb909a3db1c2c413316c4565bb6b6dca8301fed33afeda5b01c37d84c5dd8036dcf1c8da4dc266ebb646a56313a368ae0bdca4ed3139429bead18b0acb0fc76ed8d63254ba06fde3fb9f066bd0602f6b1bbc0c05ec5bb2309dce6296306142c8f1ff167cedb1e78b84eed539ce5986e33368d36691bd237017ba03b1d070780bcf449dacf9163decd898bef02c05959cd9691619a9dca52f5c139fe476959ce1e0f53b16158cc4e0605b9dd672d28540f01eec15d9b16f941c15e7bd728230483766f0298a951a916b6295d652fb85d7626ed8c64589c2cc69602d674adb8dc5b37b0605fcc590ad4a91948390f64bad68eea4f0fdf4331d917e5b19449b53de3ca58b247b11fd9))
(br 137
(br 165
(pk 7 20 0x36c5b6f81c1790700f67f207f77bc0bef6268898966f977f6a09b623c1ba688557a4f2426e6a49740e01cec36e6d6f82f23d89b704c9da0323ccffc3b018dab79e158226b728dfb6ed67a0bcf9d406d9209be2b8b)
(br 177
(pk 7 23 0xeb754d1548db789a7f88bdd6605a7196156a6a25af2817fa86f9fb64eb553fdebba05e055981f9cb3b918eab1e55cf3643eb6ea76de92112d4edab8b0e7c28de9f8ffd7acdb259ee9ad1ff216a17188f01f75da82aac5818075b)
(br 201
(br 166
(pk 8 30 0xea82fa01f4c9738c8332cc9d179f42faafe7d37b95046bc34c8ec271f89ab769187fe38320759a495b7ce72afafc844aa37c03d9fab137406838b034640be0acc8d803aab3a378eda262ebda1fcf466f61d86e309cc52ccb5d0372376f908c6ec72b7fdc65bfc912c5eec5bea0cd124b517f935ee32e702b0716d679f4135b2c566246355e753a37b48aa07b310bdd04b76f807da3137f9461e3f9cb2cd6829192c56d23d88576f70b1f)
(pk 9 25 0x1b69136619e4dab96c83aa57ebc84d8d1e1967bd0f5fe07184e0ad8f6f6678b8ff07b03fd01baf6f9b483ad90991ef47a2a1705e7d4b03649271865cec704ac20d9e9663b3bb1b5b625c1aa18f07415efb432cf6a20bc06270afd5cf8b3758d6105ef562f6f16d7b5c9ea0988556665b759f55ee636bcc9b60eb5ff461e1572955da3bb33d6f80bdbdaf7a8df15c59671e3e7385a99ea8ce0b196185ca89e39ccaa22b911b3ff97af02c3982cc6ac791e0a83aff845e253f01d57a0be303aed3788f6d8e60baa031bd8f167aa3cc5e32b1be7f83a0d67807584644ddb678475e31cdfc62aebc2f16ac7da01b3f165539f6e449da6bea846f18bee9da05bfde7c722b06b9cd79af0b0685f6fe41773a5bf8ffd53abac332aadae4f98f4137555a8b6fcf09b24cb9c05e6716bb6b))
(pk 9 24 0x1accf268f9f516428c4c832ff2b1342e0fb15b3b45b9da11238908588fe6b83883adf8916e3cedc5927cfd50fe063f988448b6d67a35c893c72dcfb51f16e5635ec7cff6efb68b1b16f3e3d884ba5bb49cc7f959278f9572cd661989ac1f671ec644ec58500e3c164dd48cd67a8f62c4d31758a98bc632cf246b631707412db4a3d8cb720c6214de41cac310a8f03750aaed7fa087d9e8f8b23237b8e690cc1d7267bd08b6f7dad9827926326bfcf4179dabb1fc5ce41f3215c7a9d1274ad8b7492134b133c651f224cbaa0f03ec79ce55396d8b0b7c6e77d7a5db10fbdc227c81cf50bc9a59866c7ba632685d250753b166eadf68bde36da2f53bac227ac598b6bcf02f0dec762e0ec8107cebed962d70dfc3f540dd6ed923cac93a5b4397776507b31d77b0b33dd6e6a0ea762c0edf))))
(br 133
(pk 9 25 0x23d8b9d96ed68a1caced1f24bfcd38b009e79f6a7fcc5ba9ff7f9587c8fa742b47f38bb8f62e5fa658849c73ebc56fe3e8f6338b5d67f86e3918fb79fdd47fc6ada8712e579f4186bc8383a082955cbdbbfe0d255f6ff339dbb12dae747f955ba1d3fb951b80cedf199d06b74720305ea75d623667310aea7d8d0552c0de71eae7cf1db198a481b063c5c1f37576c6e545962c3ecfd215c7b2df7af1c87cbbd2822683d9a335e3bdcd2bb7f8ea03f3d3f7298e916fb33a0988b4f1ccd1735e4e1d5fe032a5b6fb768cc598449713a457f4038f1cadca82cf0ff3866fd07f9d76178d2e250773491856e873e383dd9f68393d1239d9c4e17693a9060dc2d7db35052ce73354a63989f6090466337ec3ae5f68ceed39017ebfc66a093adf64163387deef3efb5630199f16a7d1f4ffb41f32e1ccb672b689dbf8e7d399660a0f9fe0315bd72e08ce7d0aa904f07f17cefb107eb6f497dacccf1e65a3db20342b1ba84f0facc2bd44a0c1cdf6a17fa5b80df68f23d0613d8c66134b573e5a3c4d0573e5281ae5f662c17ed4edf731704c5fab3476859040d25a2c5866e73fc84a250e170cc10b39f71e68e5819c917f3efe3fb16cb6359b09b64b727ef)
(pk 9 25 0x3160f8b6ceb326d859e16fd3e84d67c7846cc130e5ded812c59099f318b608562e049eb058040762d767aa599c87b3f707c59fddd52b0c2edf2edbac5826edb3d2b58566b6784f59fc98b270c022b1e0cc16dae45a4b491399f183fce0bc6f852b7ba1d85c9a0ea7e3d9d51643e5bb644e412933b583e385d07413584f8b46fa822b94fdeadb63b31b637b743efac78b0752378959bfe13dfeda7f062c2473077fddb8df0d7f1d9f54a172b0af64320a5c6dd62fe9db7daf1f2487c8d8833fc7629c30963e837637c4f0e7fa0ea0bd4ba0b67be4720d196bc27b7ecd230de15a9534babb53b95863ff39b431feb9f3cf51739f160bc907ca45858bc70459b3b3d231962c4f8f1e7db26f9d59c5605c916c66c36eb160ff39fe420b15fea0eb3a5dfa0f8cc722b09ed79063ccf9f7e5cedd18e7fbe54a9fb9d44b7c96c3007b3bb1becfee01a67f162750e41f6c870bc91c596ca8908bdd762e1f01dff5291ece0bad97766d61d5bed79ac9c36034a4871bc0e920bd9e5b16c3a13c5b26bed2774dddb136e3e82d458b73a2cb3e384f2d09aa76fb3cc4da82f5b30826de713977169196c3eb37fc0b3a96f3cb723d9dacc58d6766213dff73)))))
(br 175
(br 134
(br 152
(pk 8 24 0x1dedf5c8735cff28e7ca4425b2d4dbe3a7d8ae2cd9a01345ff3fb0c4f7382f2dcb5075f51fde812dd3acc05a7aa1b27bb08c8d3b2df1b3f65248dcfa682a69a6ae54ec19ca140f2d4b69677934b30a0614926cdb7a473f0278846f32d123c27e2cd6d965ae494b909462aa654bde9f80e0803d45d56a667394026f8f69adbcb6e569c4dee378ca100b3e38c5b7c12704eb536e0a4d8c36febc968f1496e278e09c123a4b73)
(pk 9 27 0xad0fc3c72b4edeeb980fec385da243b2dd5fc06964d7fc9affc72687ed11d906ff2b51f8b1b4fe279f41b96a6fb45f2c19871e173d9f2c462cab0db28f09e7f85fec3fdfc8478e05cb3ce32f0c7620e3dce0904f0a822ac9167fd8cc51e6e9be166e9cd13abcc3c6dc5fd02c85836bcac6d0e6568f5b954feb9be41783cda4883c131c478b96f953ec8382dba37bfed7bff7871dfc667dbe5b67b109074a9dbd502da4ff6d8b5fb76f5a568fffbd30a4ef16a5641c1c30ac73797ea3ac6926385e224378668b2c362c4b82fb694448849569cd8fe82e68f6a3fa0a48ad12016e72595d697262f951d2de36d904dbf2f4e505ed646bde9f2935cd62e0905be6d7da6d36e6a386cf41ee602f9c33512922ad132dc3f1ca6cc4c6ead27fb5e72a5aaae6140b693fbedf6a4a8acdf739f6ff13cc8e38114db6c1cade70a894b73e6895569bbcad05e1b2db2d16b19e36996b6cb1636bd0f6474a369eb6c91adac22900f2adbd038c7a6ab358a9368136e0eec6bcffad05b9a13d0e6256f39be3965b45a414fe19a496e9b0ad5cdb786e1bc2cb6bb32fb51b5e9fc17eb642b0355b3))
(br 176
(pk 6 21 0xb9be5555a2509e2b20d1e693787cd44d6c5b5e956e87d76f93fcfeda3689ed36da3a65047375b653f3d)
(br 136
(pk 9 30 0x314758b5505e0bc3bfe964763db2f1b16d7bdd9537c0c622e0ecabfb67edcedb2e866e60a4bfa5cf4c334eb33b7319ebb76da46fe495e7dd12a506e3fb1641e7e65950ffde154ee68f4877f6541ba9c15b6064b1c54a2510aa82b1b942aef0af37dbb365bd936416cc01df736ef1496cda317f687599b4df38265d032cda8909859cf8e32e6dcc9c32b9acdb6a515b9db3040a26cf61f1bad05668309e16db46fb1bedbbde4b3be6d963e6ebac13f88c7db35589fa4b6928df7d0a1b4b5195c8ec9a0af42bca880dba36c9f918e178e76f9e87c4e4d09c2a9db63ffd3783e177bc2815fcfbf219d846d41c7b24f90a397b82f9184dfba509d4a490aea63827d04f7b66107c6eac496630fd1b80c9a46eb533edb7da6dcd56dbcd449ac6db12bede8b5419610a05a71be6dbda52da0ec8cb1bf9f1c4d8e98a94cf9cf9c66dc4a0af4e559a3b4e25eea08f7ac13ccdcd9cd91cf827b65cd0a96bf6419887c2bc8eb642abe39ef16b346e152c2caaffb38e01fbfac346c4f8e9900f2bcc585e37d1b3f027e2e9c8e84f65b6406a77583c23bf64db8578552377b3353b4c648373ecb6c81e1fc5dcc13c7e5cd3475af8e91ae68dc07ce13c3f0a01bed3f82cd)
(pk 9 25 0x29c2e21d94909a66a3a8d3681be48cf8ec85cc7759fdf2c76dc2cedbb180e8eecd508833f6dd059b8b19f2578734fb5a506eb71eca5038bbf764fe177281bc6bd1e9e385cc91afa5b94ac58de4b7c961c683b2a25ca72bc719bb05906cb669fe6d4398b9c761f1963edf3ec66bae89f613f5e37ccd2b07cf7e94ab96cbac069f9f4cfc5b791f8c13d8eec3de5aebe441b2a2b0f8cb6608676fb16fa14f96bdfc496682c847f05659386f8cc62f4c2c562fde053344d3d8ed0e82aadb19b57883c61ccca6cc4669062e4b51225e2fdc7cb6648ac3e825984f62dbb767cb7d5a2500f7331c8f4135812e2daca88b9af37eb46bc35d9927ec5aed88149b63c6f32d907e4afb0fb6c6ccdbdd06efe9f51ea731355bec3eb998e3640ccfaa855a69f96af95cb1637a49cf81ea735dd874c583e01cdbdd6dcf1c48e098e99e56d02d3bb3175a497d2937c2a2552e318eff9b38c4d99256bc9c32782613d071296d66fe95))))
(br 103
(br 146
(pk 5 16 0x178f29b5ec60d6bdf6532a8b844c82fce032684f83827fc8a5b6476e6ad)
(br 136
(pk 8 22 0xc8a7f2abcaa33fc88428321b839269d8b6de09de99d9f18bd7858175a2520eda1912b2d5a919480af4644f32a00e3f4744a91b16f40d9900f9982d5b8cdd05633d3c74db3a216dfcead31a9bd4278958b3e854db2c0681f7e7d090b02cdf270ac360186fc69b13844a4ccc3d95a0ab40040d37c5c3db35ce0e09e0be333de7d193694d8b73c691b9738eae596f512acc9ae2aa32cd)
(pk 9 37 0xc6327dfcb9c2e19103da83f2fb53a94ef63621b1f20a176da9feb759f3e9f2067fbb59d4973ede3e42d95218121bb9dd57591cbde3957b62dffa245db7c8c62961bef6a8ed0b1999a2892890bdd755899b5e22811334744e9ba9a82a733ef569b6ccf7a155ca0e01ecd7b1ffc4bd9e884fe7198dda76ebd1e76d99970edb02d2ea86c91e2c32c19b7ea80caa16e50da0b6d951feedf9046c22b0fcab999bb2362c28f90b0bd64e276d543b6ced17137552c0df5581b7a1ce46512158b56588379240adf06b2b55ca1b0c76f8ad8db6ac92c2c8741d7b7dd8463c27998c278e4663dbccefcfb195dd564df0b40dcc05189ffdaa7df90c120d6d18aa8c667e4a4420a670ff596e7ef3692daf7da85c87291dbaf128dd0bb9af683973e278e0914a959f32df6dfd5ad1af2582eb44f017053d81bed58599b475e6215e6bc9d0ef547b18ab658dacf2af69c71b6f31ed9f25590ee70362d59df88f0b14b184f91ab4ae37ec61b3112becdf478964266bbd5909ead368a47c1b43fed7a8f33bfe210482c72fb738df0dc537da3c83738c98a891739ec2258ccad41f332b457a7335738d)))
(br 191
(br 136
(pk 8 28 0x6681a0894018f89f163db9068f4aee642cb18c923097114fe4c614c68efaaa83e32190a8eb6816b08a43e13d8c64ce83e0108395ef666aab0bd40adae71e4dfa0fb236ae7363bdf25abd5c465bf16ae7c0e115ecf4fb0dc45936897ec3a0b6cf9b98e555b3660ae461120d613389c3339c5c3e9b06e3d8e86c0bc83b88273335fee6367138dee70b99a6fea9f2726fb1036839f2f4658c1a966c82d5adb55a53d43b0e7f59c14df035f42e630e1cf2cfbaf31e88c7592702af7b2a70e6276ca9d2c0ad18bc77e589e4db66ac9)
(br 134
(pk 8 24 0x4399f562c526d21cda154a25419341cfac32333e6d4141934b7c648d2adb5501851b1f5af41fc80049a7d4a84f01a4a9554b71cd998b054392aaa03bb3bc52dd85d90f63ff7eaa426176fa9cd7966ffed739f2ad43989ce39ff90199ffa19a76ca94d9bb2ed2cc7da7c9c92377bb5bf34858b9b66d56b9c4f25413cd1dfbb4c44b1770807e45c9b24acf920b164dfb76e198175a24bab690cf4f9320ba5817d27b0e05fec9b1e6cf3816e749368a54b733e56e2cdce652a56f7b598b149674a0aaacd)
(br 165
(pk 6 24 0x537e0724603edf9539f2f57b4962c9187dde677d76be4073e648acc58beeb659f35a1d4e0d6cbb5666d2dc520dbbc73492ecdb90c9609335002f709ea5)
(br 158
(pk 2 2 0x1b50755)
(br 140
(pk 8 25 0x37ea709ea57ded585eadd1f09eb3673b58b9d9e419661fdf8edf787344e665c90b99fd94129c39b384fca8b3d95285d76820a29ccc91bd107dfa9d8b33e4a83fb79db5a13c06db413d0bb7c33b7e16ad0ba09ebd4dbd66d7fd6898b9cb33de463e4384f7d739cd4a5981f783eb35290d59018de52b7d242ebb14bdef40deda1d05cf1e35e3ebb4399f6da087b3385679c83eaada27)
(pk 9 35 0x82f90ad1e1985dce15adc1cf1a0db78fff7ca8b341d6459a0cf92b01d76e76d065baccf19b40db36bfed8b6d9250e2731739deff6defb030aeb5540d8ad4a274a869cab7ca97396e91bbd968f1f1a7246452ed2dc154ac58b7aad634d3a4a83709eab3632a674787df69b0b72b61392e7df94486e6564f02bd05725ce7b0aee24f9068b9bf4919b16a52ed8876a3aa50d96f66df37e0df6f09e721af358ac36e719f8e80ec58790ad84e4efd712622f7bf6f92301ede07f7e331749c922b4dae4c615b6054d88b16293d1718f7ef935582b9d2782f0898fbdb691d84055847b23df99c46c2e83b6dc559ccd4abb09eaaad0b1b7866642491827709994336f04f6301d5a295db172352a599bc554931e8eb6dea826fc0dce4d7bb166fee4dfdecabba36f7ff635fdb5a13cbdbb71976b53743605d29559af93e5babb47923c5a9cd785e7686e6684f52c1cc6dbd7b7aa6dccd20c5cc79e092590c43392960041452efd9))))))
(br 199
(br 195
(pk 7 23 0x3b7e749db07475c54eb981bb33bddb593b5e3995aa1f2b5ac1e66cfab7087caa45bef6bd41fb33e50606ee677d84c53683bf1ac2e4e1bfdbc7948b5cc1291800995292274a8d0a6aa9bdf87d22d66b083b676bdc49b29eccaed362c278fb6b53ed2ce2629413b694b3ef17326a9b16b0a0a46036d98b889cce7d4683a62570a5989c0bde4a162594d668389ce495)
(pk 9 32 0x10e017d6b59f0f9f3049bedef0de96db0aedd0371099a26056eae59e674749af543a3dc417379952bfc8ed2ba58941744c0f294edf9ef91995acbd00e9c0f82fb6a82b8e62e4e41247da67139926c1403ed09d32215edb61f36ccaf6be5234101806533d690b22c09d91fcf8901caa3c9237b8f43485901d37de0ba09ab77e00c52a5f126721806f4641a0b049c9ea6fc0c12aa671e277e8ea9d7251b15dde7a2756904e6cc29b168302ece15ce5bacc3fb78f4ceb30fbb41b13c039137a99d4e29fc85884963913934f5ea83a9d0b62db6c2c80ebd909b4c1a39df9de42603ccf222784d6e0337f366fd84c7c1502f7e35a987c3c8008f57c8596e032b3e4061237f9577d99f25ba18b711e167a531e853c7c26b3dbc76b3e5244cce278071b731bf0ce551a4391609e0a6551d1bd366bf913b7fde3955b0817536999c83736dac295))
(pk 9 32 0x6de5741d05237d9fe6cb58b80ea5133598155384d2a2952bb44e692b84a9ccd9a400484cf1c15db6a8950380b85158d638a7665b8a6f9552596ed7763b51a13c4ac72dc0767b16a555a7208fa9573af6c701cba4b7caaa6c144ac696e13d66649b09563a9d512a73589c5c662ab597683ad374530a272544ad546acc075296e1b1b47ca717766c60afabd836aa69557ded12a94bb0bb5e651ac756b336720e551714a46dd056ded952c4c2b8dbc41d50506db533ca459135d2aa2724dbe464b14fec41d6800544a34566b1701bd02a35da0074a720abb553d638cb34c6839be7fb9cf1c06fb412999a6b4d9cf5a0d8a777de02c4cef5335dccd93649bbb613153112a4f193186e093d028c86452f57b3e43d853d2a22ba3ac58570331dc54e337b464474a683c63dcfdbd8040b548386dce7790706c566c5c89825b78f8fb0cf66ccdd31d8b06d4a32aad60a776a5678a44a93c6584c2ecaa46c756ae6951d4ac2c0b81bd5ed666053233689000ac2918f6a42613a0a8f02aeb4ca639209a46db6c86cb73d01b18c93b414a88ad8b738b977b2c75121fc6038e3b232aaa7522c073d5642cedcf31aec840dd99552d5a05f95cddfbf))))))))
(br 159
(br 103
(br 137
(br 160
(pk 9 34 0x1c7ef192f959889d20ca9e9902efbda9a41e6ab7b9734b1c7671fe27cf5c8ae2244c6f3ab5e1fb4d9f39f4fe3a5aae49a0a0d35844c627820b43bdc877f95104f8f6cd45a68eb6d13321fe640e5f00e78e51303c403b8b6f40bdd04877fb182ae7bc27cf0554de912bc37b3af6ab99890caa5dbb2bc141aef92146cb6e22da3559fe6701d726d7bd98e232ff047eb19b7cba3a3fd89eb6602f1fa3a8702cb332712e1411cf632a302679be2d97c22178df15238df628e9e3bec962e32d0ff465ce05636bdd5151d1ecde00e14223da6e40ffdeec6d173b3d1d0f6c496fb15d14e636c7a261cb8e5c5b15d884ea6eccda1ef14391c0e71b98b61601f4cedcc6092e150bcbe1cd1ec662659c3237c65fe9f92df689a2a9dec678dfa63963df6f52682b3b44d314d3327de723d9e8ae76b007e2ff65782e2231b38fc92be34fd6331b3c38df277b99e9783)
(br 167
(pk 6 20 0x9c0bb61572a9ef6f777acd8c1f36f9807c1883edbd1ec96731f59d6c692ff21ee4d7e79263c1582fa58c1b1537d3f2d9ebec960381e928f53)
(pk 9 30 0x3d2376da0a4bccda4d9a6b39269b38cf130bfd9afe72cd9bc4927dcdc3392c74fbf513a7ff4cfbe73edad1ef70d2964b0e7da4a99920e23a97e508f2ee5f316d35d633fab3ef638f283c5702a65076926b956a2d867cfbe1be5b677d23b33bd81e64db60e0e71ef835d6ff98a1ca6cf68fd8c5c56dc8edbdd619f30ac90c90705714fc8e78fdf013ac8165b13d98ef9bece872d527bc9fa3a5367a5e0479f16787c1583f702ee53068ea0789c4c82b25d4e3b7bddfe23ace44c9ae19773826cbe961b9cf1e0e079673212c36fbfa25e2641ccc3862fb47b9d9eb2036d38e81312fa7dce21a4519c674c10832ee790ab3f2867971cda514b618997779aae2655e5b72c7415eeac8580b06e2633c0b9d1ed119ce68760c1a5701b977f83f3e9b6967541316773983d306b6f3fdc41e34df63da299f1cde259d1d798aeeb3978c92054d9ef4e27af35ecd2ce1d78b4cc9c434678143996ff1d5a313678ff53739cfeeee2260f2b639efbddff4dc6d93bad59b6ed121f061509de84ff64b850b82a5b7bbbeef03f8a3c3ee73b9dfd329dce3)))
(br 133
(br 122
(pk 9 27 0x3e8a97c92d8c72097e8cc2ce687512eb7a85c420fd2d36b35b50af25fe5a6669d58f482bcd3f0f8f1affb148a5584bf9b4cd36b129890b10b9c3c8d5361712fa5158c0bd34d8d44a213992c73f6479affac63e3d3ac33739afec56871387d15af4734ccd2398da654a3d0712828b4826171a479da9b5040d8579954b5a42ad312f55ee026b6ef371414ffe40bb78847dd5199f36653897c5ca6a2582a5c6f0ab6f168d5e897aa355985f6cfa7dd5238e4333b51089d0ea661f26e142bcc8ea07eafd9283efb07faacf73d9f6ead21726ea905c7b8f3bc84d3362707c33370f8dbe4dcd2ea1f15937ce437d6bc1f87d366fa59371be9b976bca94b21feab25e3c554b6b03f88b4dc76b36965a45caacd12d8e28968dc226d12d9a427d0f8d7ce3acdd4cc699be33192c5c322bce7549a75e8a8f0cb357d88653635538ac2d4cb8935d60a72e34116bd2ab35660b60b94148bfe5ea4d538d31777d4482dd6f5f33ed15af7d47bb745e5a8aecaf7a23f5e62350594ee933bf6a692bd597108c455d78b50b2e8a21479f7f201d9acaacd7c6347b5ecae931109db8599a0a5489c568afa169af7c9)
(br 112
(pk 8 24 0x1beb91bef4070a8b65de66d2a8533e9c15d7f5acc41c72deeaa0bd7558c5af41d2f89af31599fe973271211ea5fbc7f84b0a03a7ef77d867d6be16a5cbe25f5884440a4bf93e87e15931d4eb0aa71ed22dde1f8eb1bbec72212fbfee149c39ea20057dfe970163326ea99324f18968e0b9379376f11238e54badeacf6349b8262a42e4749ca8a25c71e5660531c995c4b8591dbe6a0b495af779ea5cbecd)
(pk 9 34 0x46e348341fc979bfd4effb9d9d46af99f0967e19fb24b7d36550ff3991bce65972637da7e49665a09a99550cd4eb852caf81eef8b5fe0567c46a9d5f1705f5e0d817bcab3f37c2f9a82de61746aab449acf01d36cb6bc5a05a35bf26778cf29aa4ab0eef6bdc2ce90f2ebe3fd9f77c3f4da7fa493fb02d4f62e0ebfc2bc9a6f86a3f4dc921c115ff90f5f2cf49bfd1bc465bfd1a4a49a5fd1c5887eedc55bfe41b4c1fbfd1acf37c96d173b2f19966f8df17cd5a7e92dcfee7d88d5f2364c17fb3a82e966a2988be4ef3149f10963932ef41d969bd782fdf0f8a7a5ef147cf7854b4867557e3c4981a1ac95f1a4c88aabe493a61ce28b82f1e2525bdc25e2876b1fe1769bdc2b01e4d1e8d23d7d9a248beff7ba351d37d9efb798b9f7c45a93698958ddfeb)))
(br 85
(pk 2 1 0x1719)
(br 140
(pk 5 15 0x6bc14d49c55a7ef92587d264c62ce6f9274e6dfb927e6b3)
(br 177
(pk 6 21 0x29b7c6ffd2544abef11871343be8524e09e95491bff22a4bf9f9b7f8be48305ce66b4ddff13a28669b70b3fdc2984f3bbdc44898b9be4a95c997cb667693d)
(br 125
(pk 8 23 0x1159ad6631a974da999f655863b63f3246bb8dfcf128d31772a6d2f8c870b0fb5e0bc909e5531f6ee273936e315077d989c435111565b69c39db8f84f3cca258939152eedeaacc839f387c0705989c83d86627989ddaf05e2b3419e8c4c4b66616d3b3de653bcd0eb6abc2ab92a52a3e9ef1427c4d0267a57e444c4e811abdcff6dfd6bdce3db8b443e928a140b9a829be2b3105be431bdb3c9ab6afb2a472cb01d561de6d7a484f5f)
(pk 9 29 0x7c856f4e7c6f97a41b4c3e61e3cc2d5412ce7da0e8f6f8564730f0ac2d4e2604be57ceb65567c23abe66e2a5137087cc4563ec4fe70c6585b820a2b44cb5408b5f2a6e3f59e15b1ac87361f7e34899a2336597cdf7717c199933b0c561e4156a6d16f8dfaa37c33697fdf67d673155658ac3cd1217c826a63db2a196f8239ea75533aa40cc9c649fb67af6ac373a6c92623cb2ccb8af126ff7c5c15b3cb9f6ef99e1c0553b4555955999f0fb4df2a68175a1c7b4bbfcc669624e19fb714d96337d817fe39688ce3c8fabe2a0668144cd5886a199582a81f90a62ac73674ea3dbbe8f238e4171ad1316f9df873beff0335f771516b1bf2e27211dd5977fdcffbe4388cc528f20afc6845a64696be5eec36bd36ce03f3d8c82f9b93fc6a270e65d2a6bdd61ed9c2935698e433c4826d20b4b0be0381e150b9226f67aa62d75b8b3439de9dffb0f9dd3770b2c89c5058d7fd722dfc88332eab19d2a534b89c4f)))))))
(br 99
(br 137
(br 145
(pk 7 29 0x4dbd0942d4e157798efa1dc4d73226643f1e9a9b2b61aa26d136ae6a767ed93934c1e985c05e8d8e47505e0c2ed110c788731cb7a472d1417de27df702f0c3debc3e49710942ab983a47316bd8603af7b29b77093d6f50edb0649c7907975268669c0d86bdc2e352b20d53bec2e4d01d6c72d30fb5ee296e73adfe1a85)
(br 133
(pk 8 31 0x47b5e1fa9db2fa76a9fae41df780e026b367e994c67d7fcbe9c6e54eeb1ae92cf2bc8f7a4db3adb8d4c703d4e760b0af474a62560170a6ed7990cc870e796fa4e1cdf52c1ad1738ce1cd0e6d06acd17b5e25f19b7e398f65cd62139c43f8f26cedaf68be92cc49ae712ae92e26fa5d6cea8db00a7ee125a5965835a21d939a53436aba250c9d5b2f33d598d53f546d8052cb2dd7af7d65794dce63f6196db5ee769a9c2e8f69668039e8a367cbec9d219adb8e4355d2a41ae725b44ac46ec43565b449cba2b6bdf5ce14fb1c828f876c6cb75b898ed36c99a5d19df537876bdce624dcad1e1ff7)
(pk 8 32 0x3e4c67fa04bf6647e5522ce50fa1d1e5abad4e8131dced326b6cff67a269701d87ae4c7e6351dd744a03c2a274bb9c73408694c3348bf90c3fe7dce3b2054357b44af0cd22522ca64d6c82dd4c6ba391aa9d1eeb1fe3ec77894f2a4b92912bdf43f4112b64f955587ed1e244af8753badde2b9219bc536bd92e1b3f3de263b8f98eaf78c8ed78d3931e4997738eefc7496d80ee74dd3a1f3e4ebb20e7a4e4c59d804f72ef9807e97cb3c92829fb1b6d9d805cef33cfddd6bef4920ee4fc8075f584a6bd82f128de140b3dc16d95b04ecbf701ce49708916c1b3509457b4cea5373b44ba66a6c3e47494b108a74eb92494d2e912bf3a7166873d7a057b06e97d0f9f466e73119dd2dbd25fea8da6d80496f3fb)))
(br 167
(pk 6 26 0xa64d0de3da2b967a2f21e9c3e3536d9a7d3223e9de834533d0f8e5f266bfc8dc6d79f429f22799e03fb8aceec313bad2457)
(br 77
(pk 5 10 0x3b8299ae7f73fcc4a615257899a773129b00b642a7f8792d)
(br 133
(br 122
(br 160
(pk 7 21 0x6f34e3d35373bf8bcd54fb824b9567d8578ad05c6370525fe98fd48ebeecc0afc6d45ee13c1b990572f2ca6cfb27d3412d56ddb7952633aa6a7e1dfa98c3702c25660a2d714dc4e8d1c92e2f0e4bbbcef0be7)
(br 181
(pk 8 26 0xe6b349e3d98ec5d4dbda55561b82a9d279ec1eb2ef76e01e9b168556f58cdc9283acd7139606d2c699b1f11e5c973a8cc634987a74310b82dde735331561f8accda58664b8eced5d6f54dd67964e34866422dfa0c739a087cea8bd66cbd29bfb3e89d660a54b00966c7090371e85c68cb7db00a6e9b0b4953a0dd66eb2a4fc70e9dbba9f69b3983e961cc9b0b598249daf13c692585df42c2bd0ec02cbf70fb091f31e703a09fc536d953b6cb5259e8c8945acd0cdeb01e6f6ca087cb538e171d935b7b6c5a251c73ac4f6ca7edb0f85fcccb0fbec760921648f660fe303f2ef57145e213366efae78f)
(pk 8 27 0x5a0e7ee7e27075de69b375a34ef075e62d1c857a5ca8fe3a7e27546d95e657e01fb15baf9a7167cd78b53f1bde89d137f68d2539c2bdc9f82b11d6162d3d6de67db2cb4ba363c754b8b4a953ad30b72c12858f92ee24e0e6ea2d9236a698f0e61f01d1a8f0496ad9599a5e95205a59f8e5bf67b8e497ce193d128732d0e7ca19f559bee6c4bc4592e7a2a7bf1389bc28e699210cb8b9c0b2d138afdf8c1cd1d0fbed179dfa76671eb46edb24f77b491dca8eb34ef250b69ca7198ebe50b3ac5a66bd0dae58eb8934c86dc74c8e64d971deb6bca699738d3a4ff641f2d15f189763198c877a5d6d7cd87baf6db658c4ea70db873e74dc091f38a378bce24a32144f)))
(br 206
(pk 5 18 0x27a4d043ef5798cb492d75af490b87d1de2cf631a9a5c30e490aef877f2e7)
(pk 9 33 0xe216b363c16fb2582b18c63786e167a15e4bfdbbcd43b173f1e9d05edbb84fb0e8bc7563e2239285acd3ed749c271282b64eac68bc72e287ef8ac38a5d05662d8725f18f63d54ace1c4a73e0da4f0ee9c17fb10aeb44abce7c4282f968a6ec632149c471990e1daea99fd0cb3e2f0fe6c870d05d9b8143bc66343cb8ba4b3643b478419f349bfb1d47e4db1c390ede9257b85f606e9b77c6b5924f090cc2c0bd9a4e3f1c9fbc5d0cc2a2d53a1d85895c4cd65bbc35fb1c8351e7517eb0acfd8d59e7506e198e4764e2b0ecebcb0fe6c1a1d49ddfa27d993ac668fb9b108360a4b31c6536e09e21f939d47635778ad740b26dd4ebfb335e63b67bbdb6334e1ec771e4d13c1363cc72d5b2ef8ac96f94d8d5f633442f9fb24ed473af18e66b4416fb7c98df4c9c44f24cddd6efa6c33d23e8e4126689676d931df28727709df09e875d15b4b5e8ff71263d0ea675bbc564b658edaf7d930659aeb6deef9da9d46a870bf3806face7dc43349e964c3ccd0487e3d938e7e2f0683fd17d98c4ae2fb5331da0049adb1929a5896669080d9daa5884d5b7b9daf6947b1104c59a418f1abadf67d878d19a32db53a6daf734f496fb6c8951e7d849c44f631f)))
(pk 8 35 0xbfbf213c8e7d9c816955b71f52a254e69ddbb391eea03bf33b576e161e4a96701d957a5d02d8c683596d10f3499969b2d1e13e263e49f0815fbdf14e82df27ca5634c59ee18703b8985cc8169d55662f9688e50e0d227eeb32579c3ac7a98f44a29c784f2459924cf455e66209ece26f5acdf609ee7e2cd3de5cfbaf1eecd4b4d9721c8bbb87d537b997f89c04a6c16753baaf4fc650e4e671365ccbf7d967f91daf35e644ae9866aacc7909fb71a2f43a4b85137eff13be5c9afd1d6f44f0d92b3c84f41c6a4e176996ceddfe8ebd41d2684e3f33d2ad782fbee34e156e2acc79df397c94ccd9232fdc3ee73fca6093109e8f06b499c4e7a4af7816db25414335998a26bdbe5ee57)))))
(br 91
(br 137
(br 133
(br 122
(pk 8 28 0x1367a064d67ed333e762ba805ea73eb096a8217056de426193135c6a70edb46678fbe5d6602d8ebe7d8bb3b26e353aa777ace3a25bbfe976b30a9744ae536a9c9abd844bfb277b4c1417f23bfe40a6a07166c7888ece9f66b20dd4bb1fb6ce27a4db9b727c7b3a161accb8b139a7d8af495e6d907af1067b967893ec2cd6f92f9c72dafa7439bed4572a42875639f3a61b87298791f197ce61db598f0e659582bfec9)
(pk 9 33 0x106d6e2c60dc2394e770e0ddd44a0a71bb49efb24c6569bbadff1ac39dd82b886b3708bacc60de5d88e43ef1be5b70e3b77dd625057fd594df2c54bedf744eb66b5e411ece237becbe54422ef7359e3afc8b98de9966ba73344b2f917fa18852688376e38c2229fda9ccd02fd17dac757df900e4d3471bd5b65dd399afa7668b9adb5383435530bbaccd7dcb548ea0aaf959a6e2715d98e355ea77dc3883ef82a8bda641cd456a714c298eecfbd782f1af89f8ff497637d779b59ff20ad9997f86b87335f78429fd9b02c36fa9f73353845b69b988005b263e2fb3e73a63714d31f598e3aff2131a9d6c98ed31ad4c72abd4ecb7fda24382ed7f62b7d335af4d885f23f06369ba9ae4bedea08b7fe1d1d0512a6e9b6bda2faba0fcf4d96d31ddbe4be9643b2df5af334ba4b4dfb90e0c8bbadac72117b92dc463762114ce1ca796257fc63539b8d6cd18e8866d7bea6e7e3fcfbbb4d8fa287516bf60dfc42adb787aa2ef05782bf1fc87b170f6b9e613129ebd5d63d72bbf8c6b2e3a9e93a1ec0bf0fabcdb5995cd37dd3835fb6392ff48392f73ed9a3aebccf5310976be9b8f))
(br 145
(pk 9 29 0x18f1416dae5a633997292ff60d12f3ceb094058f6758f0d59c2bf6b93edb30ed1d32ecfb6d973ed8f2475bd49ae58dda6638cfb99eeeef012e7cb9dde86d9f995dbbc9c9129165a98ed301c179dc42e56d9342aef5cb88ccd867314d89d26bdcd7c56c1441de8dbd906d6c7bd623a92b64ebd8b63d689364cb8b7ee16cc49a698d78a7f24895e964bd84352129d4712fde458db5b2496debfed1ca92e479b245b4536faff8e4b5075eabd92588f765eee3044b98b6f06a49d576e2357a5d8d42c7b520f356101331cb5bda91d24ecbd4e6a5935050e86585a27ab943b84bafa71585f60e2738ef75ed368ea5f9475aeda6f73c674972974eacf770adf68024b3ed9d130f28ebd1c91b21dd5002a7968af69b31cb501302f2ad923bd5d6cf33ee2824a587bf1865b6ff)
(br 157
(br 122
(pk 7 21 0x1e4878dca6d16cda8221077d40be22188e96bdec9d7224f5055e8579d5d6f0f7fcdb22c439e8ab880e0bd225ca6d21d0d07e4f912f8d885189038ecc717cbd0f28bcc63f3bae86216be0f2512f5b61fca907ecb7c58d05f4c3d0ecb0e437ed9d959d79f7a67d2b38b186e8bc3f38bb8caf55a5c86474fdca2a4bb1bd27e82ea6d9a79614757ab5e43bba0d9c9)
(pk 9 25 0x33cda826de542bc9b67a0719dcccd3682cf4ddc473622db1c36ae2ea6682bd63bcb9954d82c29af4ba19d697fb0ca98f6fa773148b0bbef1a9c5b82352c3c4fb0380f0bc37b8844f507640ae2fb91220a1e7835c766ff18e67952fafc73b9e9880eff5f14cc52edb05e7cb2adb156ff9caa6e130ff57147a4490df677871dd950690d66ba9f80f678d4165c82ff2b67535582b0706746d96871b7f2760a20f44568e8d4de678156e5c72fad98c4db3f759b7042b3bae86f3e65c0b725448ecf4ff18734e309e375b946a9fa0809b3335597de85bf97895ca9cf13ca7bc4e223d98d4db820abe27720f05727b8c5f53489d90f4ff3b4fce1549743f67439d78e61dba87683658a95318c38c59a20c6461e2eeb36e5c9fd382ecd239d63fee493626f365f0ec2c003b6239bda215e4d8362b5e05751f8f0e4df1952d7c921e7e669243f3167a7fc5a643a983ff73d6261f4b))
(pk 9 24 0x4d12f3ccfa051377a5cb33fc6b33c0bbdc7e481c66de4348959ad84b2d9ffc4d454b889a47c664ba6d41319ab386bb2ef0c86bac6332ff38e7816cf43bae7e638f097c5f667778eccd0a9512da5dac31eb197296a975ed437e7b6f2dbbc0e01d7cc68e9eae50a9f64de6f14fd0eeb2d4be19038ae8269b1e7a5ce2d96d009ded6489a1bf4c54a1c62ce23f6d0e4896736c91fff4678e9921e084b804d7b8e8dea7509b4d9f500b6ce7c33f2f1e72a5e1cffc64bbbc44e20de87c6ce6b3fe0403af8ee2738e3be4c7a2b1e7fc833f2bd83a7533ee681ed9679353f258950ec6a602b8c163ca0e1f6c8d5ee2d8c625786a572098b8951334b7ee0740e32d30fbe52cf74312fec33cde54c6257dbbd95712e8561c631521b2aee5389bd20424b3a278dc4db0390701d52716d38f35953e60927ac973516d7c4af45f3d111ad4cff0b85))))
(br 133
(br 122
(br 113
(pk 9 24 0x9e75cdb18c3ce6056b334a9154764be31ac7ed7b1751c8ca9a61bc4f2f8af15cf71e20c399eda6392a5369620e9d26c7b53bf423c7a6fe40e1f1e15e31e6e4b158e4730fcab0161f22bcee4f8f23d9c3c2e3930f4dd36470efe9f4ac1fd65745d25c5d279d42bd5465af1aa0be416e34e92ed38f0aacc9713c412bc70f7da98c57baadaf4fd95754187a829b859eca7454a0eb21f8548966e8f6325a0a9c7bdb1d52e721c83985e65d6cd1348375a3d054cc15ef9d7c5afec47158deef7e3e997d76eb4b8ad3f02fd4ed54d61ded9a7c40b3ad330ec733e57c574e98f3a2ecedb6d39b050edb6b34d987b1cef711931c39ca8d4cae32899b318fc75b375aebec38bb4b9bdeafb710af0486fd340104f3a82c83f7db592ef437aa209e5612bb5155656ba1d74d4e92df62b398970bdf0ed76db12aa9acc6279eabed78ac15f63724f2aae0e7a879b17df682cdcb)
(br 106
(pk 8 22 0x637bd6358501d761ef8896cfbcc5559edd5e1e26eea8e1ea0db61f89673710fcd80fa5cda0eda05f78c77642b306dcb87e175441e37c6b3350c89b8e6962bcb9b51e151d552b310f347dab1cbaccb0dd85f641ed665aba8ae83b640b3563882b32d5144a6d0fd52a996cb34755643a9d8242e16ffbec39043b547858ecea7b36eec05cbf2817ea014f72ef40b32051935b658f9008c76d59bcc97f0f2381d3d7ad9a1eea242e0e6b23acdb21f875f)
(pk 9 26 0x1f61a82bc279bdb653a6b419bd50a812153edad0e6455e33bb07c7e631ee6c8f7dfc83e9b1c8e6ef36c4b37699f78ca75373f18f964df6427855f21addd645555e5563d8ab08935f23986a2aeb7da5954caa9b4b59703d4e0ea7e4d410af064c4a1d9577c1ffe8f02b6c84038cfc82a217cc512c1d8e8960a4ab325c87352a28dc9af908a3ab3d9fa209bc821790e644a6b751cdd309e03a3dd6d915b2c3e9b53aed9a450d4289417f1557abfe8f0b0ba6e6d7d17d1796aaaeb972aa692ec726d2fb626d39f28bcd704225541637a3ae5d8df3de2d74caa82cd3e5376605c77a69b5989fbbfee6e8bdf2aa21daffe4da6e2781727be93714c8f5a63254be98e0ddea03857be1de7adb77feccd0b1ed96058a8f2e3450f98fd5f4e6fcf122f03776e267c22f9d9f3073134cd53b7122b13464edb7bbef9f302f4e8fb6c82989a76c13512157287124b0edf416b2399702791be999f39f7abbfe64dd97b62b0cfd3acd4fbf932c2a3c2c0a058e69acb539d5d63f3c3d6737af)))
(br 152
(pk 7 27 0x3334906cb57d72ed9880e257a935dee6a9c09f669bb2c3ef572be867c4e2d67adbccf84183d9d51afac6dfda3c5cebf73ac3de3f6db0aacc5489edbcfb67c62073ae9df576ff0363449e2fa4d554546ec80aa9dd9ebbdee49aa0bf5a2a34073ad35b26b5f)
(br 124
(pk 6 22 0x92f959bfecb6887d448660b9236a19a6e097ca1ceae2ef59fda3dd68d10975b2059fe82cf26a7e3afcb3a058899e117982f0766e29a49eca719a3c93d6bef725d2c53e1)
(br 109
(pk 5 20 0xf5b22ec3d7d0e2e7da75663b20c161facbbd9d09eff69857b84ba9b0fc968f)
(br 118
(pk 7 26 0x395c227ea68f1b50dae36586dc53fb3fce5539b596db7db33190af16cdd92ecb624478e58f3ca647b2c732e6a72ebd712116cb3aa70f7369167fac137dab86ecdb199b78d726db317611f9e6d9fa99ecff3a87d96390f7f2b95f01a6534e3545363714ddc24d5553a0b09249feb9551953a21708d4be9726f787b6353ae49ae2144aeb)
(br 83
(pk 2 1 0xe17d)
(br 102
(pk 3 5 0xf92f9c5d46afb63)
(br 67
(pk 7 27 0xbe32ec29cfa2f77c56aa208555779eb89a9343de987cbbfb6d895fe9f87d34cee6eef8adfe1f326317053a895cd6daccacfd678ac3eff5ca7e79fc98aa9354c7f9099654d38c66cba07bc7763512885725d7353f55eb0fc128f)
(br 121
(pk 6 23 0xabf4dad920c2a42673e8bc83769b9573c6aeb6312b8828a6f51d196994497c1ddd8c8a66a0a25fa8bda6e2eb0ee1c174182f96a73e8f9e617fb7f887bb2b)
(pk 9 27 0x3da3df8eb6b76d790647d3a058b8cf5f0418be300985bb2aaf2ccba76bcc71e45e9a2fd5128bff4bb47f17518e3f1c5c089fb1ecb688ad7423a1f1e9811fb62bc2ed7829d6ed8e5d1baab9a43c5e67f11929b47e4754dc640b7add9f2a64d2ebadc4f9d368b1d1214c3a857daa7ee2db7aa6dd9dbb0fdc2a75f4a905857c3d64d37094c7547b891f76db0fc7b53b3a530caa47262d16bc5c4bf663ef815e93d96d7fc8cf8f2682a0ea744bf5593d6368bae6c2bf6608aad1d03c0dbd36b95ea01f3eecbb3d19ef77dcd5518c9d3d40abff4d51786abb112089d557359e2b1939f77fc8be1935db128a93e7bcfb77c4d1fb0be41cee1d344be3eb26e4be3298accf2f675326de889ba0c1b95214112b7dbcd7c013352a3b2033c9a8457f2cd97d9c88732cf057782bf5b2c6d1f90e463f39b90e7315b3f4c75eb19f553747475fb1cb6788f504b57ab5efa7785209a8f41e1bc43f32a3a60bcc7c4353263cfbb1704a4d3795117c1a145c4af9359fb202cb0f17d9f7117ccbedcd77c574eff))))))))))
(br 177
(pk 0 0 0x0)
(br 152
(pk 4 13 0x155c26a7a752a207a262d5d99dd65d71)
(br 121
(pk 9 36 0x3e4fc72547b3a096a71deaf41bb6f2db2aa7f31eaedea64d56b0866a745216d14387c31b65e8366d195396c42bb2d5ea0a42ea83c9adff7a9ccc69be5b841be61f43b47be0eb8c8316a05d6c2629108b6278348fe66d0ac5386cd072f8cebb16b4cea1512b8867bb16952ceaaf3aae43341d4e85f1acc5232ace294db9e62ad2c84f659da9d9bb452a093190e6d4112a54f9710aad6ca8a0e1126a08943304859e74e89d12b578f5e2251ad38f57116a550644e7e057b1b3a26a75728a5f78791c6ac7050b7ea64f32eeaa3aea19290160ac71b96de9763e254eaff8bb5c9ef98f20781612e10d46641e9d05efb47e8abf442c6838ea107bbfab695cf29d0778dd4efaa40df9675c213cbeee598282f7c8cb2acf144be5b6a726a05c4d60594a866a744a11f32abd1ab6f75bfc04fcb1b446aa7557da0e9b97c1d846ed1ed92f91fcdb7865ac279f47cbbce82f950ccf34893d190509fc217676d1fa5448e0590cc6a21156cabee2864faf414ffa74172508fbb3e4cfd3587c27beecc7fd953b53b68a9db7b2c1241289109952ad53141704e741719b847b4e84f7753)
(br 122
(pk 9 27 0x1d4fa1a9cbaec21bc9d394cb3310d8eaab4d80ea70e4369fd559682aec641b36b3301c6a1b85c31355736117aa78beb0987e61e824d12a9d6c5d268b4eef5052d8c8138382bd59a74638361cd8504ca746d3905a6c07538f26c8e79a26d4fb26d06dcd31ea8d32db9aaa2fb78dbe2523ef46c47b5eaab0b7ae98544785855af3bbea1f8825d32d5d4171e504d3f35d85ada72cd9b25202fcc53546373533caad55a594e952e503867f180e1e5af0a9b452b6f4824d0eec4a9d79e36de15990490462504ee53b0e41fbc6f5268c49916ea82746c952598d06ec547ed4165c5d8ea174bbac52bb04e30374b3d90d3625a6e173a9b58978795566a1ed76db4a8ea4b85c17a25f4538d764da561c0a57627db18e403d55976eaabc4cc140b971485d37bccd9e24d555b0b467f8d38bb3b08339fdaa990efc7ed4972dede20fc45cd7b2e9d93c7714bec4b4d53a4f7296c6a47f58998ba25729064d3acb85bdb1292c17d33b996b)
(pk 9 24 0xb09d48f657eada6eed6d46d4a90f17a9d3642cd9173fc8f3d7da9363caaada20f776fa71754db1358710b76ffaa2558d369166ab050f2b9259ada27743e99f4ea03f4c3605eaa6c963b2900b177a63f346212a04e3c4a4d052596c25c6d105c375558b74e98ddcd61ccc5e9ff072679344deb91c987dd9d6ecc3dea0ab982213dbc178662f1b377e61531929f52cd66d5b555977c269d3b2e1ec175deb38554953fdf6aa755566ba73c3cc489663ebd16550e68ba87b73e9f9a317976165d849a366a1a9902d385c0f7a2c77635194fd0eca9257ae8eac643ae87ed785c7929cd1bb4a93625b5e766da2f4fc1e093a873709a9371cc29373a895cd3225bb85d88dba775b59398cfc729daf6d965d759f8e4a06e2709e6e1db590eeb291718f126e8f0cb58769619d302e4f709fe5d895d5511ad063923cbab96887938b17584eff53b84b890768f0b689526247ba8e409b8437149f8e8f1ccb9c4c46572d14184ed67bfb)))))))
(br 121
(pk 8 31 0x3517427adf7cf31a86a6427a9807f7c35798284f53198a786176bded9ae541909bd8e5613c7db33e11666eb7c8284f0d7bee680e4d2ef2b22436a98d5df9f8000955bac662d53a2c95262f53681e3505d918fcc999f608867e637bacb613de827be827f7e9d18beb64f42df7fcf8809498b9892816fa357387316cc208954c259a564c6078de71c25e6b909ebe6c803c3359ddec9b2cd379879b22239d74cd45717a3ad9b55f63344f05cc8970603c81ef748973bd4cfa7e5f0bdd8249acfd977d999b4c6cf59ad9662b2d17c12ccdc6af176762ac56cb0fcc485d52a7417ca85a5fbda80f27b5b0cdb29fa2f08b4c9ae2826254e91d95916049771ee22ad96f38a2a81f0ccf79acc5b82d309e5da99344b4e95)
(br 133
(pk 9 31 0x35e0014b69a6d1e4b8cdce6bc33f334c4ecabfc729ed9536e799e9759b18b476f77890f28f916b099b547b50897d76e6b7fb23fdaf78969acc4ba9ccd001735bf2faef64f0f6d19b95122f67ede39554c0f4f7d6209f115d663fd897ba3cda08acfc3d00355f619aed88138cd4ba58ab29be9fe7b0010667fe544b73e55920cfecda1b1d56f4db714b06c727d19a3da6111afdc4b936547aff5d81c00113b65f412396fe1c3fc0047c563ec9c7621632f839ac97c0777df2ff885fe6c85776aaacc98c4a7bf0f49ccd3594cff1dbeb5e551bc42aab4baed897dd567d093ef7f24bb095b62bc64f5af538edf4cd04f24c788cda75a6530fb9d2c15dd85dd56ef553d197ca5c9296cb69a9c72ff9addf8a22d5048463d1ceb000827d977d3f538c8374dba3c12392ed2dde1ccadce75b351c3e3b0002d969884bebbf3451d8cca627806c4f65b7eeddf49b35e575d97d9679a489ec022a66e4e1564aed520dc78a92e89c4a1f6b0792b174279afdde977f25dc988472090b)
(pk 9 30 0x35f710a6c9dce1f7c92a8aef2f9ada2396fd9e49872fa96d94890599e870919efa967a9b479ac3e0bf704fbff30d50eec76e0a323d99a1fb2daf0006262d47a5fdcac72895aa66a28297ddf260b0cd5decbbcf7df8147c566a25f9a6cf4df9cb1046cc4159f7693d1476177d5485df2aa800ad84e7b9ad99b23b4997d662d556558c4e05092546bcb06ad62d55156c6cf3379da28f450c627f637ec44e2d390f8cc471abb976f77f84ecf13c0919a4b19254da97779fe9b026a84fbb2dc904fee13c09e01c2a2c99e89643739b5ca82a9778677679bdd6c49a45a4b2d72827a8fdb6335599dcae1c99e6263408b46a725b68dd894f43309e7fa3ceea60b776d375adba1d049a0da9c954fdcd36b337d6fe4846c21dfbaac1ba4f758ffb6e058b8165ae753a0961ab211259a954942d9560ba3cab2166a16c2e6c22f40d4f46f128e4bbd35d09e8adfc916e086a425da5400401e496c97e618c9254967f958163304e968e13f7897efdf))))))
(br 146
(br 157
(pk 0 0 0x0)
(br 195
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 103
(br 171
(br 133
(pk 9 26 0x3162e19530af0f2a710a9416ff26e3fc654fe9a51c4a390327b7fb59be4b04bf649f7dc5f7dcb24ebc6b1ed5bf61294c7c62531cb4b18cf921569b18723f32db8a20eefcb084d78fe9d5ad13b721866817fd667b153f66bd96ff8f26bc5cffb13bf4cdbcf37c3785f182bdf6a767b1a5c944b8a5f05cfbf6631f937d792629943938eab45347eb1d57152845df6e90da60b73ab5ef1e5844b7d47bcc319b87b496fa3affbeb5e8adbaa2164dab965c2ab16adf15157ebfe36a8f630a92e3e27031bfa637d1e8e9ae9c860c749be1fa1d5afb971098c0c237a64941a2bfe37cac8fa7219f68ffa548e45791ea720c752ac8267ba4e131391dfa4ddf6fb5a5386e31d1e31e3af576ef701f78fb37ff897275ebaf1af9763db35e418f3e93cfc79e352c3858657cdb7ddd67)
(pk 8 25 0x660cd1f148e1720ec49bcbbbd8616fbb9c6bfe8f9f7fe87689a2c5dfded11fc985c63c4e09927dbbc3c623c82e624a4de1c7576ee2c58ae173eda42f250e25fa6bdf7dc21498a31ff938222e964d8b2709e9c1fffc69c9a5c5591fb707fa22bacd1e1f73879cb05c06199c80ab330e4365cdc9bfd04bfed126ff61f73879450bd680f77b9da2621992df1a2cb73b6df58dff0fddb85cfa650e7d1f931b57f8ef528efd7b85372a64b0c643cb755b261f37c72e7479af6713c250598bb70fdff7bab40b876db3dce1f6b1887dbaa77fcd6d2d7b9d96c5866d1450661768c909ea65f))
(pk 8 32 0x2f1b3853e7338bb841fe5b446708adb187e413657eb3df66b29acc8f1e1059d8da22e8bd88341792ef48daf04df06919ec8efb8f23f182ea6c591a64971168988245ba4fa172b23df262b9b16d10cdb64b3aa2f0b71b7cd28f1f3194edf25b6c750e983d25491a6d57348dde6b06b84a63395c38e747fd6bfdc0da1c0f08bdd8d237780e62ddec7a433495cdfe7999cbde323f1646d842dc7b591aa646bfc3ed78252377864aeb586044ce2ad2537b834565592ef48c97140a98f0b6713c1527))
(pk 0 0 0x0)))))
(br 167
(br 101
(pk 6 25 0xffca8e6d97add258f59dd61a8f316921658077ed10f77ff213c417b24eb538d5b7a4499d1a42cac2620bc05d5921a9591a961aecbbc28cf4a095999a2d)
(br 99
(br 113
(pk 6 20 0x3f938145c76fb29fe817e47f772e8d46735e7fbfbe8eaee3bb12d92ebd23b2da5fdf2036c956cc7f8397416eb1ac787dd2ce0b75958f61f7e668254a2d)
(br 152
(pk 7 21 0x1fd06fb7b906b4b1653e891e7b1bca7750d44f3b7331a0c9ed26b3799c8551abb703c2a7b59bce9df6b98bc8d6218b6c65a566d118ef472d93503d8b77ae6f316a3c667be18dab379bbdf6c36bdef5a77)
(br 169
(pk 5 20 0x2586c061ee3dfc3e5b53a5c2ace83b16ad21f6456093bbbd8627)
(br 175
(pk 5 23 0x31c76031be35b4030af70580ee50aa5d05556161bbc0b79f87599dc56b984f)
(br 137
(pk 9 26 0x15a770a6a25bf974b6758b53160a37b1f5bf8f4d5663fb121f97b777f84e35690fce43e36f051c91bf9bfc965d5c98bbdb3ee3b80af5e6ff259fd7306accb679bd993b72b4c958ff05c2b843f1d92cbae77dbe87cefba1548e1f535337ab2dba7b9d4acad0fbb8e6d2ff1dcd5ce3b9d974c5d61a89dce5d06bacc43f8d730e8f03cf1bf80e871dacc7fd44ef7b2699693a86d410bd61539346aef0a73ab5a4da06d343de37594e6a5b412370af47fed0ed5896f5e8f7d7d834c4952fefb526e39a3c7687175558ffa4dbde8ff5902f768842c0b39c2ff70cbb584d4ef70596c3e0d056660716eb4772b47cd473bb5b7bdc158f7d50775406cad35aa1abd0a7df71fc571e5ef181b38f547ac2dd768073d0a9fa08cb383790986c075cc4e7af76c9cfadb86fe78dc3ea130a06339d807661ed0e8f59bddddb6531dc76fff9)
(pk 8 25 0x1ce41f37b46d6653a982dea0dbb78d21cc81ac9bf89e7d7a6ebfd04c5a239c4ff915ab78e5c82e7c168bd96ceb082f62ca71a09e6482ff1f49b9fd4eb38ea9652c621762f9dc31a7a0eb1a7f9a3f454279ea98158da7059a83fb3a2f1bc6a1bf708d1ab960e7ac36bdfdefd6299ed98fe070aebdaccf54ec30bbac07d977853b80f8491a3edd0562fb7688ca3cf1cd435b321377a1c93adfa1a8570cc38bcf377317c84faa21ef65627))))))
(br 133
(br 171
(br 154
(pk 6 12 0x56762c0a2ff67fa3c16b08856724d7829924e782d54b3dc5a9c973269f7492363d666bf3fe89fb3a4b178c7d7fbb59e8bd8b53)
(br 166
(pk 8 25 0x3ebb51aa906ecaa4cfba2cea1cc491c7215952552a4ed54f96cea4c8b2a739f3d9e7e1c5c2b80101125a8cb2bd23675dff48405e5c3753aa2442624075847d7faa416ef68bacfb27a4871fff7dc97314b0ff20c5dceef7ba461c4a9d6101d6654a1c16d60b8fc2a75e1fea91569723bcfcdc3f3b64c724b35eb3584559ac421fbbc2cfb0e4e6bc756bc3f158b9d564213a58333ffe9afa6665bee93cf85c90a6478d3ecddeed11c9ac7c1f3118f2caf6ef11e1d6107e7a211ca9d0eea630c5d40db6ef53f68eaf524cb8e5eec751b0559ccd641c0c1fd854e35ad40be083f8c37aa4d7f58557de2580c8eef413a9090fee3909e4858c40390f382ee725b49cff4731ace1cd1aa74992484fba55a3aa59f7dcd60bf3c5)
(pk 9 28 0xb0a488a537d25c69e6ce79ebdee23c38a61f88dc971ce721d04df60e3d6c39e08261183a458de2af5623d6c31120b94f2a6d91d155a078214de4b11ad9c39c6e1c7924de37d44553ca9a4c64c4b277bcb21ad9c7c6358588d38fcc17b3dca639f9b7af24e2cc5fb9a5aca6166d87e9d95e8dd151e3d4cbcfe8de11db33e6dcfcf3b902c2f4e4dec24dd0731d1bea2753d75e05e23e096b3f0373c80e25ac28bc64c768845ea6b0591daf439a2ff532f653538c80eb33d58e7ad84b514e0f248dc178a7ea03ac20f17bf53d1bdb444594f5e821f89c0fa792094fbc09b818df99c98f738b9faa646b596a38f260b35e54bfd4e41fdc9b80c9c10c57b9ad1a625347b2fd44b6595c3f8b0c40f13b2a9315daf7ba9f1653a19c90fccfd65846b31cf5b415b8929ecceb079d64e8030262201f7f6d5)))
(br 183
(pk 8 27 0xdd7da7632a4c4733ec63be8571ef523f74fb1fd246c52e719142a64ddb6e4ddeaed66b3833e70e6acfb9151e5370bdc67aad6933fc4e6947b1b7e62ad37e4d5546ab4c81bf227871dadd43a4cff46e94941eb0667ca3d96964ffd2dd3bfad0e55a73763467df893313a5ceedffe0d34c534a9b18c8b8eb6ee93c713b2578345632b096cf3de2b87f161da3362c550f4a19d24b6f9996a63b9ea80e8e6b3ef0af6a33bc719e1c1a339948c2bfbd28ac926b62c3fba01d27257ab413d562cc736bddce2b48c63b58ce64ad53df95add55344daa97f96ddf4030cd9e343adba735394d2343bdca915dc48c8b83ed9df6e2416a765c6bdd0eaca461ed774c74bd)
(pk 9 29 0x9ba4865fee7248f1c3278ecef467b082b4ef90100815098b7cf87362f2a33d529d4caa676b1ea1e3df5cafb673105333aa6d88a9d8b31f5b752cb2d9ed10f828db387c37708ce1ffd438478715bfc029527b5335baa70fa3df59c67aa23bfde82be2e949832ce2d41d549c6699ddacf56beb2a398d0540bba439da1f1542952b6e038453f01b17d0af02eeb3e9569a7181f81e07531a61f3cd7c562ccf24ee87c3f4895b73342a1119d89526b29b9d8b43bdd4a2d8f34e889fbc33f9f4894ba468d62c75cbb4aabd312453345859d89619746e660aa46336dc6699ddaa9073676bd158b312cfe73adb6221967d39cff4a69679f3fc7fefc3e8a27655f58b2ce9ca976bec6661640af6f2e3dcf0ccaa0a2d6ea1cd24b20eb95de0dc2a4b97551eb1e7b6bee6e12eabc3d85911b1ca3d1523158e24ef1f6cea75d67fcdc19f6ecf3483aaaf44dd9d2d4f2449dd3d052a4f1c5aaa8dca81978e2bf3e6da498817ea1d1748daa9678688e0542b774917d52aa5957accba74891cbdc33ed025d2d883733493d0f7ac5492fb4e5526edb6b18db147236bae3dee19e2c08884f48e48eff3b52d15ce8f34c949bdc335317)))
(br 175
(pk 6 29 0x7db2aad5c4cdc42e138e83acccd8d0f94e128aaa62d7b0c964684442c36b728b0c6db748c27a1db52456f7)
(br 169
(pk 6 25 0x882a58978d9cc4b85a2cb438672bc7b2adb0fd155ac336e4c08fd334d68ae768b5e773fdd656b30e7674b04a3dd7ee0a92c225b53825b62b478cca929fbd2349)
(br 137
(br 181
(pk 8 26 0x4de49724d333030d8352243ead5b16c2d8bf6a2a58db7fc3eb6333b42c6de7671af3c938b33345eb6e0702cc58199981dcfd649ca8fb8a7736b3c96c58af2e42f9624e97f8dab953bcfbc480ee76780d8b65f7915d667f70db8b7a33a0336b3807273d678ed5b0e98e7fbadee4d779d61c26a5a983333c780386aa436de81bd49a26ad4db1562c658cd8e44af77016a945ec598e153103adb80b6b12f5ed162d370b91c3e0365a3f9c82a60cdfeeff3)
(pk 9 27 0x320be95b3d91ca89afb6e396215e1cbb81b7acecf348acf61c3243bfd254c2a59cff67484c0d9cfb473b3b6ca65bf314ca905eed67bcdd56b6e4de1cb6cba70ce5b654c7e77b0d6cef46d925386909836838a8ff7385ee6268f5b56141d732132db4d646df9a1ca6acfb9e66756b0c8ed78d6922ae70f8ad0e3db9bde3dd631c33ce47a99fe195b3331101b3c8ff71ac14f6eb7681c0d80e079b457de5980dadae6474fdda7682f82b3670cf3b3ca6088ca4bbab41136ac2d35916fbc6b8700d0e4e06a1d66b9bbc9a912ccdd56321f8d2228dce6198ac07739ebfc03ca7a4960b3d4799c4eb9f7f902ad27b998c8d71e272a40767ac25b5cde61f77e2c4b7387b3dfa01fddf6753bc5d9e3d7d27359dc777d8739f18078b3487f8bab4da03adbcdeea70cd4cfb24f3498fdd))
(br 85
(pk 0 0 0x0)
(br 113
(pk 3 5 0x2a98be4560a55ed)
(br 160
(pk 5 24 0x16a4d13a03b2a035b3d7ba7eb9a2b5e91bcc27b75b68f00ecd9e5701b53110ae56ef)
(br 75
(pk 5 19 0x533b8a627a1d96d13105530fdce176bd15a5ff77ae6d10af11b65b17f47f85f75e6eb)
(br 109
(pk 6 17 0x668a2aa9c9927a40d85d96156d4534b7a4b47a1d953fcce49f989d8b12cc90754a46d7fd14df4f523dd05fbd73)
(br 177
(pk 2 2 0x6e85c33)
(br 165
(pk 1 0 0xed)
(br 213
(pk 5 12 0x14fa407636bd4c6f01dea035cbe82bcdd8ab4d40bd6f3)
(br 106
(pk 7 25 0x66344a970e1d503c83fd92d667a39350b957cc35478d1e71ada0887cae67138578722be85c3f35768f6db0e6ce2e4b7378705d2c176b0d7d4114d0d435537a5c937db7ac5ec61a998d21c0f87f1a323d99a29bb96a8a0b3507439b3bd44e6b0bc33b6b5e3d82c33cdce7cd435198574b193b535eac66f19ecc070a62c150ab94fd9eb379b5e8f1392d150fd61ae9)
(br 164
(pk 4 7 0x1358d8b05456bda2ad)
(br 201
(pk 8 28 0x61f683ffa03b5e0b358d6647b453fc4e6779857e765b841d62df60939c4f6543f1a7db92387ed79fe773effd14d6270bd512e1d1e12c6f70a9dff458d1b6ffb171a65c7d523cb968da28549bfe2e556b0039a8458b59b3d4c33091c8ce8e6892cf4726b0b8fc11776bcff19c4f0078d4384f599913f9f04b8d53b0ffe3d89cced13d0cf747d6e86bff238c92e342782e2be88663da1cf36713e9)
(pk 9 33 0x1a4972e782665baf1201e7acd612343d0add1747b9561a70f58d664dc2ca3de6a9007b78256db43329c4f15c4e8704732c370a95e0eb75dacf789585671a49c384f0cce605672340e79f7091cce115ed5e697619f52cff6bc6242c0710fe62a468fc05c6e91e8cc1247a4c5ea83d9701c2b1b16d179b754e8f4513b5e15635cdc96a710c691db799555bb5e6c678e079f6e5a36ff8ffbb484d07eb16067dd105ce4faf483d9866dc9e9ddcf271c72228fc6e558397b68f69b62e293586b8d5c8e5377d8ee3f239147dda2a41ecc6613c32f9cfa3e753fc3f6bc8e7d71dda2a0384f5985022aa07acc16377400f54bde891e66351417391562e2c5ed3f19b89ff91e037a3344f59b770d0ea66dacf3c53caf62bbd4d66700cb32b853eeeb3caa7abdb17e6439bc55db331a13f7ac101b1b165ec2857d18d237fe3a8c87e13e9e5da2a469377fa289ccfa4052a27a9b9daa2b843f09ec5c692ce89563c8dd2dd05dacd12ba1cce4e8272bebce66662b8c8dead0b35))))))))))))))))))
(br 133
(br 122
(br 188
(pk 8 24 0x1a4ea5334b07f5e8a8f07308b0af3aa5941c3ec6d789c728aeabfb10937259bf5a675a43efb0f22712d5a73ed275d79a4d214e7e5d15eeebed22a1c4f4ed7d56906eb91682bb7158e46f76a9cfb964c5143310bbf249b92c9716b7c7a6f77d15eed22b109eb4e8ffa109cfa48e4333d6925bd4d7fda99b9e5a68dcd7c74f58a1fbacea8f9f8114b787896ed51e7510a7e8aade735e154e67aea434fd5a18bacb292d7cdc75054b479ef149679d7222a5fd138b91e23c569bbe77f6f728b4b5ef)
(pk 9 27 0x3ed25b68eb485cfb6fbb720d2ca367e39bb4fbfa2b4394a0d90c836130fdba3d8ad1a217d0bb48e7ff25d88db9fb9e5025abbd4ed45ea37bdc734789d6ebb4643fd78253ffea0bd1d7d316ecfdda8dd1fb792c8e398a0e2b84ba6161f73f25752b76f6ebb4db916964b850c55bff6bf9c3e25b9cc753b4c15da93143dd225fee49d57073b510896699b8cc9f86e694bb11a7374312f249cd20dc4e922ead047fb9756cb26934fd85e1c692392c72210b1f18c523c213d0be70c1311c3eed47b1b512f75f637a3cd32107d1e1bbdc7b85e902e4b7f1892c74dc921b0f3f6879702e005b7ab276a6b3ec7c868a1cc7b4387cc5151bb5fa46fc08330f6877fc8342c8b83c86b49fb218ebaf97188b9af8dcfb0fc7bdcd22bd173a104c9ba48cd1a1116cb8c7ef348792164df1715022f5af169da6ff78f58eeab0badbc8b043438668f63baa4a2bd43e1b8920b13a1cd3f6d7b1d8db68a15ef55484a17fa22816c5ad0024be906e0d81724df04b2e5a198b5dbd2c77a3bd4964225d1ed785a2d696decc0b9cdff054f6fa108f815ad2eb347a2f3d5))
(br 112
(pk 8 25 0x1f649e5a99c97878fc2c331b535927ee7d9c92457884ff01b9fe3f430d6d7f5b10847321c531cdc6231498ff444b7fc930a9bfd12c05852591c7edf56839925d7f6163121344666f8168621957ac5a937558375695afa2d19816ed21cb249c8a27ecff35f5a21498f2768f5d52c6249a5b5f9d12fdd522b75e6bc0aed3db00c99af1f9972c99f15953fe2bc866f8e5a205909af12eb51c638c4171086161e4a90cc7221445e2c8f96626b104f1a280f238e58d373994fdf7503fd7bebffb726e073fb787904d9e3d8a9434fddea77b879d79f466d193125ff8c724737d145c02c2fd87)
(br 162
(pk 8 29 0x62117d21b754cdd6537f8e63937da43f9bbfe56e598e32fe8f483157a544bfead43b186f08a3ac641b3aeb12acd521ec54cb4737ca7547fd8dd596a27443e1b51294d2c9dab4b16a77fc6ffd0f855556ad25921b4a9c2a567d19856c64cad498667dd1758e48e419090e63f634bb75333b529bad9d317f8cb1ed45dd7377d9f4ac8e6f8e6481702cdd4eb367bfda60bc9beda23fd5a8329bfe870fb582b10b2da4a975bfdf66b491c85862c063ca591233da8f72605e6ecbad7f8ded17fdf61fd7807ec5d5962efa1f1d5d74ea9da6d794c2a0b4b3cc7ffdf70c98df64c0daa98e815987df54c2b8d089248492c40dca9688e48e43637d854e6696b56c5)
(pk 8 29 0x1ba4996aff6bd1794b9e199e8a9d10959ed33d77dbac5cfcfb55649b44f40d59ef37c724732dbacf75b45e6471c85cdfad7da3cfb159af3fd0712bed662aa3c526fa5bbde3905c91fe7d1ff71fead6bca66f8158ae42ad16da9dd63947bec8fce5565a59548ead8d26e0b4925b5b18a6f0f7d46f54a6937a8a72cb483fc66fb9c8ec416ff90c348c71ac2cf52a9c17074991cf6ff11bce4388939e891c86283f6e4b7fc72d2438a22d5ca9174c8bee258ff4ddf5ea4df764cdf1c92639565ff6e82e5973ebc3da4857bfe4323b4884df3122f2a894dc1654fd8f3c66305931082ea647691cc3926398a725154a6218c973d57fdee430f6ff1082d0ed621c97f5dbb18f82ee7235d4609a99b6f79b3c3cbfe96442437d8ff8726e7ffd6bc726fa2d699))))
(br 97
(pk 6 26 0x14f3746cdd0ec596d173a3c12d8c68f84f44daf4fc1ee4daf3266b3c12c2b1b3a3c33b7c429f9e80c4a8f872ae2dff6bfe867cc0aa5e519a167f9376bcc49c77ef45358b5df)
(br 125
(pk 9 25 0x10ff427a35a27730e3a0be26b6e43bbc9c89e2de6cf4931f6bec1cc4f19d0913b110badba119b95ddef7226df32d9a7be1996fa1f3dc4f863347e3215f1a6eededc0fc83d78f22b68bfe6b97066f6efa1f89b3da213b176b75ff359ec1ec572f4a24bec4c65decf5ed1a6fbb54a2b68a6ee73bbfe6b3fc3dbb414d69bb119868d89e7773b478996cd6e92e5776a9465ff35d38d1710af972eef61b3c77c4d8bb49768d2bfe6b8a1ccf702ab943a596371fb730f88ae433de9da313659dbcddff358b9142ff5c275156419a5dbc521b6f3252e58199915603fb2975e52c93ec4cfbff05ee4b9870590e4dee5af0a82b25ce7735f79ee3efbbb7bd1339425a4d63e49d11370577b8ecf37c06aad2fb688563e256db1688907f25ce6b3bb10caa8b53f055cbb77fd372e72c9bb17d22837315b77792daf1f2afdb340fa5cef86cb73bec4f53)
(br 177
(pk 0 0 0x0)
(br 121
(pk 9 29 0xaddbfd7385cea7707e29c59a18fea2beef63cacce3968f025c69ffd43906a76db859666b9c978f3bdc8ce8a7305cdf3930c97a20f38b620a2975acc5a11410ce35cb4cb6db7da28c45cabe60b82b7c4fdb60e07d89be0a85630319ccd45a7259c5f7c0a96596d143a9d8b0ba2acd1e770af30dc3ce557512d9af4639ea5768031883db2e6f8c3ed197096a67372769d084cf51b1be2bdc21cbef3adb8ed0af436a2e73e9836ac7161db0e2efae7753cc540e6a89d59d17ae5a262e1fb0f6fb20cb6fb1e47d383c85c72e747b3ddcae798c6fb29d0dccd89a6e2b39d1ceadf39e3c8403a4ff20ceec370b2d8b67a2bbeed1913cc30c9db373eaa4ee392391f86ea7d41cdf693d47a2b44721bb9c2df6863ed5573b1d4af47e19092e27827f084df1fd0891da63909e2a0cc77ed09e96067542271d3f61e4bb0cc316b55b641d565c4aed01c657b03c840fea968337a154331921e747bb4c67e7fc7241a6e20e3c4f345f4c5d46d90c5668091c91c2b17ec1f6c7798cc426258baa3d54427914abdb862f679c8919b098b52c13d9e0fb6e3ec7a638c833fcee8f08990c8fdb799f019f5cf14cd1753)
(pk 7 22 0x29c0d8b692d464df2a566a75951ca3c8b22e0be33fcee1567d85c375287976e3a9cb380613e3198fb170cd9665a599b14f33e92da21b9fefb210cd3fedb9d4d1319bb2a2ba96a91e1699a37b1b8a29b4832da3e0e0371c9d7f66d2dc1c56ce1e44f))))))))))),
(br 159
(br 133
(br 115
(br 157
(pk 7 20 0x18f89b4767aa76579a51b611886807271bd46631977a347215ca2b239fd3e97f489dc324c686633fd362e2f8c89d7cb2dd6412f8d5ea140bde9f81bc45a179b69b39df4be657c9a8fd44dfa9971cf3d524f9fae713a1ece717c646ed9f6998733a98bed266cf513afb77d1c7922e501b27ed7b31cd82e359331ec8e1fb2ffd53)
(br 112
(pk 7 28 0xc4ca08deabd3f1a83a0acb31f7974ca2f13a9f83a63885dedb1d9de17b5282f915d956c8ba07157ea053d1f9b79e6db1d98f58d660d5ec97ae98e11049665a2ac4ef59cef51dd386c90b13a8671af8cfc65231b1029ce1242abced41ba8ce73b00f4f39b2f7d65597ff)
(pk 9 31 0xd226d271b131faa9ecabe8346de369a457469627f5e54f73beb8948a7de631f0a7e276f4682f678b99478537a92397b6f45e55db7d46842178b9f52f0af58407298aacd563930a9c1d65bac28730a4d14b3c5a17715389b6293b61f1cbdc2bc1d6547f9db2feb4d8d1a5d9304dc131cbc57e57ab6f1aa34b5679aadd6291717522dbda60eb9a0d65bacb50a2d01c56f40acf8db6353d361d8458c29331ba9eac27dc30a58c1ad30af49f5261798dd55544a9accca3fec29fea64930b4621926ef1dba98371ca494eb9a395d498c6712f71759aa87e8d14f3d46667e14f173ab8a365ea665996ac7debc99614ef1ffcb6441c225445d2232cf7580a2e33d54ffdb499972acc4eb6504a7be877d40ecfc321fe2f559e9a4905e363c65bac2acd9e32ea48e300d1710bb779f3c732039358c09e51ab6586a2566aaa60b94d4e8bc1792038168d6147a7ec6cfef076123ebfceb24173ac69ce64cb7a8523c17bfe4cf0eb2492a68d65bdc5c077a67af672af7053f01db20d658a78d61295f0241af28854f4131cdb3cfe61efa63f9322ec998c1635b2df)))
(br 99
(br 125
(pk 8 30 0x28c65ee659cc33f5c31536ac8b57905dfcf79bb19976e912824d0a9ef14dad90c8134bc075e477fa83abcbad4fa311c7ee29b169fc28ed4a79cd891a2385a701b98adbbcd546a2d32fa7f18ea54c533d4c91dced306b1a6cc47c1b51c5a14178d3971b843f619c8c4a67d9b858a37b856989b85ef4bd559ef353b8a349aba3f8ef8b9ca28658b2d46ea28dea15376594de6cf75be5a6c6177b834ba760ba8a2bf7329b3a864db5a8ec2bdc805968a30a7f46bcbaca6c67d3922d3c9)
(br 160
(pk 9 25 0x1a45e4ccde7b6c691b227e3f29721bbf208c9845a7d639722ea49be705796b4605e3f0336dcd915c1a91c682b351a39388e75c309c3bdf8584975564ca0885a95e4b50ce78eb3f6c82c610e5c724163fb12e106efc5a2e712696ad26ff4fbc69470a1dfca6f53ce5828dc973219f579a7ee2b31fda5db8e672bcd2e2d6cb8acd049aea53cf64fc7e4bea459d3e34e272268d29b22ef598b4d26f34c6e98399ec4e176a51bce1b32fa56dc4e320262d4b66f188e9b7d68d97eaa46cbda901bcdb942e63953a4632b76fce46de48d2d8ace238c9d5c29bb0d4f39f77922e516bcd55de1f8e5c2e75b7619cef54dd9e4f8c970aba05816dfe319d1c14479738f79590b87f6dc0a0b5d45f728d55b6339076fd042ef38d61b3d46ef8af7709149cba057a89c666f178d363708ac1bbf18586e78f)
(br 87
(pk 8 26 0x67973116a9d4dcbcf3b4c3eef77cfe39c68ac30759792d498b0ddf6d98e8a1ffc74d8ce6a51a9177f18d933cb98e364815b493de39e36f3597b8922b88fb2f74dbbe391685b1a469b5c646de54f2ef0e62bae9e0d7091bf44bd1a1cc9321977f7e2a2759f93feb7d02d38f5321792f8acf77908aaba670ba2e8af596a4160dcd9528df1817963dbf1c1a0290f39267e9b77d5189b492ebbeb2a7586fa6706d36e355382cecac97451ae9b568d98b2e9e8a4e779bfc71e6353)
(br 134
(pk 1 0 0x63)
(br 94
(pk 3 2 0x3bd164e3)
(br 109
(pk 5 13 0x7393a185a3bbdc22d77c679273a9eba23e187f194fa37d45)
(br 174
(br 102
(pk 6 19 0x14f9b598259d891afedfb9c72037756ff489cd396efbbc3fb9c3db12b29e42aaef8e51c2d69136ceea971c92ea7bb763f8e65c90c21ae1)
(pk 9 33 0x6c9df6fc17cebd8b56177d223292d95e4122d3139f53eb2ca8f736050d189c368d80def212b2923f0358796dc9775a0bae587b53c9711c57b6ebdcdcacbb52f23f619df0d159b6ec3cacc8b2d67c277d25f8e433527249c924dfb9d96e1218b6b2ef92424563159bd4fee7a7834726fd79c377f16984bccf9acc6b1a1d8669e1f8793fa6c832ef56798badceefb0f487c4bf2db246824fe62d20c297b0cd9a6481616cd9a6490ccd649b6921b2c73ce73dece7c32487cc45a5866dde43fc70731ae9311ec628e319b8e5964d84873e70cbbc8e2d4904b0f2b1dee7d20ddbf0fd2579658b4e78d0fa6f36e06e10c791ca34e506e0022732a2b9b7526c8477e91cc4e38783ce59592d3947c1bc004f45b7ab2e2d1584fde1681cec2d4c92f55de3b1687537baac5a731cf99d56c33647ef22b2658784fcf4f670ebef8f51ecba45db76fc1336352625ea9fce2dbd56de03a131eb2ef346e642a0130a3bef59e090a82b9f3bf22b337eebe52f61675a7e5a53cd4ef869383d41d116c35b559a441b312bdbabd49c074fc5aefa99f11cb48647b2f8d1a64b65cec34dbbfa6195a89f9bd7906de62d6972b4cb5ef5d))
(pk 7 19 0x53bc4e2d69cb537a0c8a9fac2753fa8529f6c13b9dc276a7c8b0ea618d027213b9f8f5a79d629ea358dca7758cf2f1696a9ba375cb3d3f977789db64be6e354690b84f5927aa70f1cfeb004614b993d36cdb9b2187e9bbbd86e153c63a9d2e1576a87799dd4c3318afa1f6da49d63559b3c3e9f8cb6f4a34f4bb578b7ed3))))))))
(br 103
(br 155
(pk 8 34 0x1f3bf31938ea8af9472892b1d5878f65c6fd2e8e6d0f8ada6b277c14da3516aab3e11c9c728f62427a30afe8699941c47d2cabb71ed8636abc9538c14fb8a61a2d51c9b7467cfd0fb398637e7377d378cf9d326b6c278a8f0fb4a184e0b4e53e6edfbb720c56548e5797fd96431560d61989a60f8d17a9c9afa4dd792a596facea6df7f27d8a8f3ef6c3ecf1719cd247c7ee37ff2e2d626c83e199210a25caedc1acb4dd361fdfe348aa8b46aa336acd9e4d68dbac428f5382bfc37eff328a75530c456a36545585cc82cff0d73a2d2ac69b64c200853682f7ad5059a7adeee55c91aeb36bd02a6bec1ae161acdbf79b3ce507c7b4ddf6ce0d10b0c9ab94be333fe4158f14f0b93645bf8a4bb5914149c3ff7ea645935f)
(pk 9 26 0xc813e3778a5a7e7d1a67829f98f898c4e292d0b414ae29dec5ffa06cff7fa4c93839de163bfcd9d4e7a06efc2d5315017677d468677e7a2a187be04c3d1705a3ca6dfbbefb998c526cf804c448b46633ce4cfb8d24f0c2edf8351f3f70922ef49923292135f1b4013eff308a37e41ff724c426be61fcbddacf90de140b0736bd5b6eb3e6cd8dc45a2924fbe8d17de9c4f9b377f7ef703958ef456377c5aa70b9597c673cdb2fb84575ed074b9143754f909aff67428be42757125c072f6cef9c6042cf220df9a7e33b0f4c672f949bf9b31befb9bf2fc786215ac715187fbf53a7e294d8ce78dfafa98ef7f83629634d9612a486214d82c52ce53aa6fc39af8c9f22a0bda67d2b058d0a6d6e2f77c834facec69b8a0859fecfb10a5d59e119ca90b8556d5c2a76fd9e0defe93d51a498acdad22d59b94ce7a6b7d961455f14badc588beeb18faf783f1af6d7975b889d7db3e05bd67e38fd8f1164f3da64bb4bdc727f92e2ecb47bed268b8c2927e5ab353b4c143e5fb2bc7fd541d7b3d69630c86cd68a475335))
(br 125
(pk 7 33 0xfa0745054153b3336a6c520d048075f6190d590a958bf2f1aa8c97975c43688b41169b42af3068fbff4da5fbee77d92f2b156d49fe2ece91ca95845283bbcbebb4503ccbd591c855b78b4d6536a43f059ff24c4c807e5e8a653fefaaa4582d07655611483603bbfdc358d)
(br 121
(pk 8 23 0x4d46ea79665f1fe47d98eeecce7a513d659b89ebaf4ccf59ede712e9a8167f99e2efab36cb8d514ed9187c95f6983576147cbfcf94fc6ba6647a7ab3df8e55416487bbb19d4e8588f866fc847f88586be49170acbe1a3ff3f18be216c8f4c949c46339b3b0d4e3d83717c15ad465d9c804c5cc6170d05617ed3f49c5f52f055e4c74f2fd371f67a5efa3dbfe7a1d8bb89d47aaf8517fe5d606e328e3c979af7fa551b6016a579e711dd56f5632f9ecbc1aa2432f522820d25fc70d070be9a8ce252418370a7e9cfe7a59553d24bf8a22c829766745953d2f06e3519078a2efe58d4ea33389983689d23ab66a9bf368b57642bc97e2d7ee6c6caeb1)
(br 113
(br 95
(pk 7 27 0x14f29d974d8a9412a855332777865fed30ca98c4a7148b1e4dc4feef5f217059b7c89d0754e935b63b16b22c916beedc3f174f631997f8ff61e1dd3a3cfbd305c73165e17c5c84f94506e091c91cbe560482b5d7c9beec14f6574c5f23b567483ba7a5c8fd2bc959532e817dbbeca7909ee564bc5c531be2efc8a398e596efa6e109d9f31efb29c562d550bcbfd)
(br 69
(pk 6 15 0x634bc798f454d83447a798e9b62495e2751a3f0086aa347bbc4e2b549546a2d1597f64fb591562fae94c520b)
(br 71
(pk 7 26 0x15eabe5d3594c768f1ad47f615d13bf2ea8c735572baacd4fda824c79e1fb2a056b32b1e320dba9bf5dd64ac82b0abe67c0ac7cd06d4cc39aebe54f4fdf60fcf5765fb2cba76aacfa432cf6010480e355556552699b79f1689c8e39)
(br 91
(br 87
(pk 8 25 0x1b5932291ab8829ae0a9c72cb149591c3d4f1ab6d226df98667e4d5f14d9eefb8b2f3a8f097b12472ff35004babb6db3a2b08e64be9fa9e395d8adee41d641a2be333a4765bdc52c754624c641fd86c3b30f23dd7e9b231f9b6c9ad33ed3dc4d6aacf4bca932a0d7baa9b4cd67e4a33ee3c765d17ea76098092c13fb4fc2a977ab2f9ab6a2b675f25d3640ac62b51955a0935eadb755be906cebdeb229f8c76aabe2b2ea9fb4df2b04de6fb8bdd63514b38821a4bbcd8d9fb22b8665e7dafcc7a619291f673a7bbe01306bea9e5aa5eef83765e74ef8ab1a98b3afb2fc52a7baadf51e65aee8d80130abed611ccfb88ed9aa630d8d471aa497b183702b1b95050619db58262b7d755b3a36af714b3bd01a3878c70365eb2cfef)
(pk 9 29 0x53327127fa9e9b716317d8854fc67f3e2fb2d8cd6cf7529e3896984b857cafed815eadb67b18370721d6dfd1ade873624ecdb7b839800e335efcdfb6df4761b07679675d1754ca7815bae58e6f7c6633d94f0a05a70eccfb6632903a31c2b18e6f75f0e4a965bfd36149fe9b538d4f46473fa1777ed38f2994f3aa3cce86e534dbacbae506b194eb126cafeef2a06adabf540f2ea41359599541822deadb25e9e69d18a71ff638ab2cf53a41a9e9fdda6dcb31ed4f31050fd00595ef7c61bd34e20a0efd3e85e0fc176dea9b148e5c7a639b8d9625f1bd58261c3f19d5d6df97cb5599b54e3579a0b2c387997116ed4c63f319b56dbe8a59c673a8a52ec75433e31777efa0d599919c83fb1594dae4a93d55c60de7aaa357505ecf20ce6a747bdcd6037ac857fabacdf8c9895997db6cf4d1e8511e9b15ff41a761772e159e059b599acfbeb33a0b205323514877a67aefcce822e3e8c6c9b376ea9105552a536a68e2f8112ca89a5871b0f1d9f21af57102268915e321c3c4dcf07e6a26b882a9eba7a2fd519fec0d5f82a977ca9d714fd540ee6637e7abb069ccbea756d53fc654946d759ef))
(pk 7 22 0x1967af21ef1a9d31d3c5af997a8d9c4e4de32fbe596f735a8c720d18b1cecf97bbbeaa2d77c78be5592fd3076c4be1ce9e3906c51d497824c7ecd4310d959f32e0cec66d1bb9aa7834c769ae9f6a629)))))
(pk 8 24 0xe1320abeef148b9da836dbc17d908f2faa038d53f00923cbdc49a9fb645dacdfd3305e3d448be470beef473d1a975e7c56ca8c8ff170a0bc79f28fdf867dbe233d7c15df14bbdc49a62d67399e7fa4f96d9387ff8fca3c9aef4ff4ceab312eb6c2ec3739ce6d4387b2f4b39a57c3e21b487d7932edd1ecab3c4e1749cdfcbcbe9b70f98b4f0e326c1e45f39a6d86fba59e4bdadc20b5e44e723e8bbbf97b6f06d46a24ce3cd571acc6a2fe7a9d722ebd2cd34efacfbcefb7ecf14a9e6b0facd44be5c25f4dbe9905d20b8259d0fa8dc27279b84156d51e1f0580e2b2ee54a24ff0fd9d4dd96e74787ddb97472fba36273b45)))))))
(br 137
(br 127
(br 140
(pk 7 33 0x2d855235b761e33fa8dea9e0383a379b79eb9accdbf27d37fb75e4db621f3bd0c225dffc67a4b1b2d79f98a492478fbe3e71a9c22a7bad76d3b92ee3cb31ee328ff1ddbbfe7cdc8451eef885dc7cad9e9be1ff718debb705accc64427135bebe37d8dff5cacc22c37d05a4442f75d92df67521c4c7da6967f2bf)
(br 112
(pk 8 26 0xea4eb6d2f971d47ea3432b2c711d4cd8be59559b8b5287f60cb1d330d02f0c6d88b01686cabf867a1e37d87edb7ab2a1d03f0b36a129fcc77d9741ac3ff865d74f1fc97b64ce862ad4f5b1d4b6ff9a51d8646c69cb8a19d0d14222ad59654430b77974c70ba86b6c33ea3908cb12e676a5e96f1a18871442898fec6f2659fdf6bc9262b0c42a912c16fb1cc8e7db1453b1957f9b8161e85b65e6cf599c58e5b51a181abe2ada93feba2e81fdc238ebf2a74868997f2e0d690969eb33e6f21d71a8dead28bd6f729eba41c32f87603b4a9eb6df)
(br 189
(pk 7 19 0x1ea53e34bf1e9bf2bfa4c3f517e287cf97f77187ea8336e6e2cf0e7e2da5ca7f47f05642bbd2d969bbe5fbfc8bc4c33ffec8f1ffa50ccf0e665d64d1dfbee2fb244721a58f9771d74a9dc42e8a210eff2ba49fb17f1eeb3ad2cdb432ed4f2c3faf87325fb645771fc2e8dcbe5a8ca0a5d9c43f267f34678ba44f53f53c8eb3d92188696eb10d74a7ff)
(pk 9 31 0x2fbbde6114891bc4a65b1c63dfe5d3528689bbe5f88bf3f63e48ed048339f44c4bdffc57621ade310792d3674c6861fb9a5fa372c92a63abe6cc3aa452e7aefc921cfcfb3ab396659fcd3c89be5dc4359ecbac7f8733d0fb5264b6ef48aed7c757fc1aa71291c47a7bed5ea41ae8f9b33efbc8e5348974b6e692fd92362d8b7de23bd4897eefbed5a9548ff0494d2eeb415984476faef21036433d4bd22474bd231af6fe911fd7db2fb5998cba9791d0c47530692f0c3b3387fd1b047e5ff6daf7a4c48677ea5d671417de19e39251ce3e69792cbf171265e00975c6956252d551238c397bd29a5f1926e649f34131d98bb92be3aa367e6962268f9a63be2e254be352e32a797ca6621f624fb78e4b98e372d85cf1c1a1f7d7d92ca7a9a7efe2da5d469f85d731959a0b0fe4f90e25b93a404ca78c3eff97fbc7f0b94de6ef4b92c8ef9110fb8d66d247f7aef2cc4a687727124fc97dff23cafdc269eab3d3f225488ab0f5f3a48386627fbaf182a38db6e6bedcf7c61ba9deff7ca9fc4a7cfc77fc832a8dcbd53f4895f3c77b88bf2a32daaac97214894f32edc3e6262559672fc96df))))
(br 121
(pk 9 23 0x79f1c6565be097fc48f9bfa265f31491bef71dcb3c16dbf967a81717bbfe62c602b8d0291cb97b3fe4225e49bc6176797d4f074ee257fcc43e89ae8919797cc4caecf91aafc1fcf73fe5cd1a8badf65417bcca3925f12b692f197144a9ba3ce61f1d98d87f4c47fcf1a8ca4837ec7cafdf6b98c97d8c1a9790806a6cbc8d4ce37d2380ed331c520af936f43e2fc4c7df93d6d3e63c61eba25e48f9a071f7cdba36f8df5fbef9c7fc325f26a082e9d3face0e1e4179acacb8c917f3c2fb6cfc67ad97126536b37102ca9e33ced02df0682f4bd8fe45f36d37f20b59b1dd8943fdceeb65b8b6a3c4a8a0d4bd8c16fffd85b92470585c4a1f885cea7b0d46fb35bfef97d05e365eb6d22e2a718e4609fb2257b4d47952397c6a81979b27a23721b3c65e4be441d0ed51366f62472f61bd4d844369eb2ccbe3f2071b467f95f3ec97fcc4c1e59512a6c22a77d83a9f9b504be5b213ac5cf9129a6761786a03bad3f2facd05025b37c97993ed5112844f6e44bcc8bbc5d68a820bd3f12b584e98de82f2f9b26a91539b5132da0acffe37df63b194dbe9ffbe38c92d9ebfeeb10b1dd8ae9)
(br 113
(br 167
(pk 6 16 0xc74b65ebb77b9ac2ecb0ef4a0bdfd5665459ff2912624c7c26931ee5de637acbc7c99f4a6bd48be54f312f565bad05725f1e7e416748926bbd2f6d)
(br 140
(pk 7 23 0x1dff595412389d95f8d7b57aeb1aa090db7cd3191f64fa7aa775a091cee1d23fdc8fb91dd8782b91778d5722af529fe92cc9623de8e6f35ce328c24071561fb7cd9bb07351e95caf28f06fd91588762e213e5d6ef598d51ebf091aa2aca3c864767bbfe74ae5662779a5f8c070fddb9debf0baecefa33175)
(pk 9 30 0xeb51834ff6315871978ad4e825aa5dd476e683a3ad9b6cbf75b646a657be4ba591eef6cad858644bf1abacee9e3bd66bda9dcadd6e6b6f31219def125b04495282f4b56ce31ea9e901d6359c8a5c54d848e2ac43d96d8eca603bbe4b6f9df0ef4f7ae575efe375a8d1ef53bff64bcc6f407539acc9a61997c894f4d12fc6b675859cb3f367e50566637cf788f3a9572e53d237d891bef1cefbadf2bfb93be7ce94bf845d1f6a930f2dbea0a7e26befcbbc1d3e644e3667c9925ce1677ec94734cb8be76c48be4650d2c9153d2476d3dc36fc9fe672e82d22eb5996d0572e2d93a9dcb92de331a9bdf4b009968678e36b1376489eb2ca91a87635b1d23f68bc3b4b3197e2fcd59e9121ecae62fcdbd3df11f898ef26353ce19bfc8ef947b223b5bbf49895cdd470a452dc5597a9741232f963213bee18a3d47b8cd7a5ef2f1a7e5ee637cae8bf4b451091cf7090c496de89d1083adb2fd17bedf27)))
(br 157
(pk 5 10 0x3b2f80ef31ab653f7126da5c5ff313fd878c5617)
(br 145
(pk 6 25 0x624733cb6ef5cc6ab96d8c9d74cdb13c7408ffca5d10de8ffc22de7bfe48ea46b8c319997759b502b98359e114726ff64e67afc97a68bfe273becacd96b0d45c4277734ff)
(br 103
(pk 9 27 0xcf1ac4d5445aaf622624f1d2f77a6c5b671ffea7992b4cd3f664d3c5ee04a64f67ee21159a05593afec9fc10ccd81a86b9a5e5b6549cd27fbb866263399ed67fae6cf8bf96192bd1dde0da9e5b44c04c708353623a599394b3b0f138f3c8c7099807eef65864447f3e7ba188e63024ed33b9fe2384ed2977d3b8337bcf8e4bef6a72836d3e25e92e51b1a59cee4d8101ba7e1a7e5edd7725b081e26f06fccc3827d89a442d91ef67fab23ff3a7718c1d2e81b08a8ff5a94d9f8c6571accbf7d1b527ef55193b6cf59bbfe7fdacdb1bea25b64b6997d2f8a6b6d09deaef2d8de5ab4d049b966134bdc7dcd37d3a87e434d9be4d5e44bdd71bb761bfc675fe9bbfe3136e182cb69f92df5ea9b7bc783f3fcd2196b4dcbc120d12f7f86ddeb96ee6da6e815e573779c44f96179b697712dbeb4dea9b1384ed38a7763cf25d2fb9f904e5687a48f2e0bc04af38ce6d481b3f3693fcf01d46113b8de89accf563f2f3415397e5f758c5351e57)
(pk 7 18 0x9473959fef9c68f456f844071be2b4b2e886d6cab3e0e89b842db2a96f908665709bd1ab0c96cf41c76bde333d7c5e789dab4b0097c5b53d8052ee75d0ec7901ce725c4c4b8a226f566edff1dbe4e36cdf599890c27bc8274b8a11f94795cb917)))))))
(br 145
(br 125
(br 127
(pk 9 30 0x845fb6aee196cdb273ad8b19862732962d8f8960a2d8f95c7fce45b6d46d6c95bbc3241d7e2a8615863ff61a8977aa85fa10ea455896c32fc5775bbc2bd56307cb45d270bf43fb31fd1da89156d4e54312d2a88614962d6d044a0e27156155132f3e87dc5d632ef631da894bc559375d6a5861a31293fe2d7f85a29778ecee2b63cb04bffae9ff392fc5b2b8e676aa30b72c4efa771da8914bec55b522e1c8fadaccda95e41b658854f48d248596543c8bb0e3419fb5481585744856d0795b67bad8dde109383ea91692faa16d2321158159eeb655f603b6c68f1ca4315b16bad9e1f89c522acc61561637cf83e4df1e9852fb068ac94ffbebfc8d15e5996090f2ee0847d2dfc34d0ca30ada4d4b897e6771db1956e49bf79372b857f45dcb10c34979c87c42292a51c0ffff6d10d2c834910c24576208d1b3a2d55468ec52cb156ca857468685b6d17037520bbb84e8f146d1751aa32d5ed1425cb6316c34473928d8cae552296b132ceb6a4b472052be5473ef51cf96a2992e4a32d06aaaf6eb0aeeb6276df)
(pk 9 32 0x6185ba90681862e19f4b56d46ff9f07c5d467fbf9f7dceb2ac6ff0914d4e2d65496cba630b5871afe970131fc0e9183525e772399e6c446e6ada3f8459f5ff5b30dff4b0471a8536fde10d497e186ada46ce125e5b791ff17a30a8f5c33d5cf82a5ec71416b7c120d01dcafb70a49143e0d01c97adbf8559e55855b59903412bf719b4f78a1ced9de5a433bc545b8d0e68d0f8ee8dd65d6f9adc263ce3ddbe450fdfdd65d51894ee6bcb384b9630b9b7fbfd2b8a4bf02200dee51c2e91cbcdd95778c4d4339e314baf6573cd7e6a4bf23bac220a1a4bbbc233f3bd5208984f37da7e12264a85b7a844954fc12624de91895b6fb6272f55a5cc34b0bbf883afc5f8bc93e8bf21a5b9d36922a1282f2764054b3b2e4b90bbf9765e4e246c431cf27f14efc6eb0555038626a04ccfac86a5a0d4b5ac1a390e40dedb075ebe761551a8281d24122d5b71bb))
(br 127
(br 174
(pk 8 25 0x33955dde66715c6a8975d22b986df7ab3cc39732d0621a58ce4b271bf51b0c38d15a894bb3d4ea5e4b4515dd4861f7d89c5c970d07d93a3cb89657779521f33b88b48648c6bf8ce0d1d52f63fd14ee94687b9eb920ae5a906cb51cbeb3c952eea624b93c924a347662ac9be0d974491de9b0cce9715c6703adb89d9eea1be5eef056c36540706f4da90692d370b50d96aca29887dde6f89dedb512cce710eba6e475fb1384ec514d3f64872d941c41c5e4c6972ffb2e6e1f04e5a777f10dbe659dc34d2f30695d6c920b8359e0b8c2c4899926c26986c5df35b01c46e91c8c29b87f2a970ab7f333c33495924762da6ec586964729)
(br 103
(pk 7 19 0x5cdf19f491e9e7765a9d478962be912dbe259487c4b0d25f1a3b8a4577a89c1ab7544bf6c9a0d7abfc27218345697fd8b6eda3bc6ed333a0e2d948b78ada8eb273af3a698d150b71a16bfd0715c4ec316ca4df0ab4c5675048ee96a9)
(br 181
(pk 8 33 0x4b33e2ab4dc9a2d2fc36e967567bacc737c1ba09f5fe9f84e4a12dc85a82e253fac9afb1ba28838f4309e8902aa45fcb8879d32ddc5216d0c2946eeb7a65dc85d25d491e424dd953afd3482f102869a98a75ae57e26885ff2412c936c4b2f3d4ed76114b8a4cbe206fde0bb3fd8a79fef56da1884ee9160ddf65482e6fc88352e4b14e183b211ccf4d297e554610bb70d34851b5beac8df2d31052420d9b41b9d41ad915337ff82e06fa7eccaa5f871a31cb6e0adf4bd4ea4590cff7d9d69637c4a174bf78ffcf3ecae2947)
(pk 9 34 0x29e8d1da3d371474f3a9b6cb4bc1d21b3a299b2f496ae61cf3d797aa6ff66914fd18887a4bf8f92258cbd5de82cf3127012cf0f6ba67ed4a345cd243c30495f4f6559fa4c4529b97ec734bec347db116864acbf970f8d3f68e5384acf0f64c7925d5eb3f75ae6ef5d3d40da7b7c2da7414ee5b0ec96055fae6eb46e6915a9eba8a255da45c46f5b7dbcc556919ea7e828dc5ce94dcb48fcf0b40e26a7eeb5cd372496bffa613fd4304b6272b449a486495f834d24e12338274b16c92112c25d2ee052eb48b65c1735d431bd7b0751b8ab53ada3cf45dcf3b8f4b505c4d3f68afa2e3a8214ddf7249c5a49d2ff837621f09d1c2d11c152dc5a6fadf1354e85b9e0a6fc69a4866fb8a5e21a59ea4e4bc1c31be971be158fb267439927e3a2f128cbbd0c1a2933eff))))
(br 177
(pk 0 0 0x0)
(br 113
(br 157
(pk 7 21 0x3ac1313b3a59eeb0a8bb4e9e9b25a1b6acd8973f1779a26c5d5b0b60fa46ae6bad1a17679237a4dd8e3318eba4ee3b45469885e9e3d25cb94e9954310d2c002edd3706b009c8a7749d4972d8e58071bea2fd9ca2d417dbe837709f62a4b452b114eac4434b2b85ae120fa9b54ee2e503ae131b1db79e1e4c6968a350aa542572a0aff)
(br 122
(pk 8 32 0x13a0e4ab4c57156fa7d5f9a366371391330f2d4a5e4315d57e3151e57342a5a8a473e9ae22ebb8b892d5b5381b3263f51513517453d6f427e8268390f1b8badea820a0dd46a70e8294be362633181be5ba98d898f6d461cd96761d9b5dc5c27e5b049aeb71193bb582d175f863753920c2b6b03741512d1b7abacd635a0c12ceac13171d72fec6a4655948e6deefb52da9e434b02e6dd92fd5925b52b0a6eae93522721097f7aac6d15cbf308175fc5)
(pk 8 23 0x46988352d4a8962e0a9311c9ad1fa48f6d258bb84632d25bd5be29ebbd56559b0a9926f2c393d7132211725b85a90fcc54e2b97e1533ed95b3fc2de916b52e55576e9b835b2456d07e5710b84ff2fd4f2e19692568c4b0b6417ba53f31dc230a5d3706e326d8a9cbf0ab65f62b88495fa26d4fe12896397cdcc6ed5b799f2af35f68394fd94fd89c2d625becfb1729ed60906fa4e106e43d48b6c60ddd4d22e6eb9b7ae1457354f31d7e16f84842af0bebed8a8951b49da944e33186a9d0482ee1156428a756a65c12bad75731ab3ce7d041d13a2e8525de65b76a2f50522eb0771a2b7c37e5d3f7d92f8cc79e5481bf0b954eb2a5b1ea09886611f8df67a9ddbb8514c4709bf8d545a1f9d5468bd154ef5731aa549cca93f2a2eb6592a2e4329)))
(pk 8 26 0x5ec952d8b5d7158d237a712124633073cd89165e45657aacc647c31545eb237cf4c261b4bf9a41333fadb8bf9a46639ba8cd77267955e949a52f1be8acb7fc3f569cb98a9ce4bf0df7ecc6c33bae87f29d30cadd65b7a09209cbc529f9b5543d2bfaf71ea39e6159b5b72db985d5673be8b82a6d7fdcec59c97883cbd9d7262eab184dfd926c23e543707d6c2de25136d4cac1c2a0b763cd9c073f85572bf)))))
(br 136
(br 125
(br 127
(pk 8 30 0x33a7f6de91b64566743b2bf9ae616dfc2422e2321b15604aa91f0caa8606c47433fa5cb6da36b0d520c86cb72f30c0932e5e8654ffc32f715c2a0a961b5ee1b0aeb64e128ca0b1866a97f5caa165cc0a0ac37730961a7e5f08b09857aabb2fd041707013cd6b9fd9d2363e7cc9a533f844160eb6f4153bd4e3544a3e4ae146497938df513aebbef35cdf771e6838c2ccd230aa0844daa77105a5ccecbfbdb25b2d1dfc5a682b92d43e774fd371d9dea62d71904b46bfd2997546774dc166d7985cc48e7faa05dfd8c94a403fff9b8bb3301c2a2d7ab2c22ca91d14fa56158a5fcfadf0295616dfd8c76477abb8526f9283e2b979f42cfbc38d)
(pk 9 31 0x2315005547cdc9be81698ae3f9685719721d35ffe08bba082dfaa663f512936fa536316906755e5a60d7f14f5c4b86618f8e42d772e9efff239179c093fa58d76dbdfe94852778fedf4bdcd2182cba5ae77fc6a409e4ab79f7ff9d4d8df43e0d55778524ae23bb7f5de6473ffee8d170962a2505b88d42d4db7d1a37fccc4533bcbc53e7057ff373222fa9cfbfed716ae4764b92a9c2bd969b83b466185a06f5dde6476190d5558fe06f5c240ea5e2a047f618341b153e57b04854165d6a502d7a248e14fbc8d915372383a5589796fb837a9ffcc30bc68ae1426b9d968a03a14ae6f4fc9748fd4e78d5c8573df9fcc8d7b8ae8ec63699146df3f8adde2a1ff194af814fe2365f03715aeb08450216cdf08c6071ae43622d3205a7044e14b9710dde164bb1239a4b2f35d7c6ba04969b0ae76d8951416e1ca8fb97975140da18a416e117189d92e3b1aa28362940b65cee101fdc97f991c9cfabf2041135057981a812fc365b4da0ecebbc2a8dbb))
(br 127
(pk 9 37 0x1d51ea365895f61f5cd371caf234c95e6638a5f69b9b5737a8b837015177514aa47d94b0f2eeb263a7405adae921043f32f1f7a434d297aeaa92f5f02f645f2ebe472fb06e54fbae7d530a52c3fe3268b537348b41a978b83890a2a4543f908352f6ca9d6d244ae2ad955b1b4e2520a5b5e44a628a8f0a9fc6d5526af25b750966e1b0d494857fd06eb6a08d3a913161bcf8ad1a9b98ef92ea3c8fd33e85a2fb9f4a2635be9706fa5ad9b53f168a4162590aabecbaca9d5cd6bb49384e2102fdfbcc66775ca614dd52dde0b6c99d3184b642a6fbe5768a210592febdcfa0ba7537431f42ed3723d10c2d9663ae6a70502e09178939b4d321a3c96ea139f4762b87c57a9d21b4e6e37fbc0d2929a382ed20b8142aa736a4464a92fdc43546df2f3ae37c7ca772a0fe183ea6ff8a6ba6bbff542fbf949d42163149065b3a975ff1cc78b4d23d2d8ecd2c745c6695f0438dc4a5460bd523d14348b2f348fc68df46ec86f95c3e2947822c2ed91cb2a2d7fcbad2d74b77)
(pk 9 36 0x32453f96e5e3905ea733e096c8f51d545b213693736f984d979dde6aca9df60a765d25e558beb9ff8f47b2f79824b497a6f2a45e726cc22f86bdc8a6a6b20ed1ec63fc515fda24acbe66e2acd39569a6cd3d562d30f2eb7c39d96bedf454bdff755b0d362d2a9a895f65da325ef313355e67d3f30f0682d4e5d7da8c9b6f97dff4dd861b9a5ce674f91d85e73bd2eb7c4a77618b9e65f2914dcee691bd536b498d8a18b5ff1d89d075b661f558b35125ffda9807a70505a294351354c65707f7b409df612abfe178165e618a559caae630d4f9bf4fa216f82e0abedda69f87ea247b9b73586d2965cc623ec37694dfd37cc8297e61e1a007aa86d32d8ecbde3409cd05979bef414a5fb8a67794ae82b03975794be34d2e7039b2cdffa9b77bb0f1b9fbc179dda63bcbfe49b73be9966585ef14d1b64171358fe86b2f3a988a42696d05de2ea6b348d7c18d8f7bea9cf66d0217015c41baaf59782ead81d2f0bb0c3446cf5074142f18a58f784be11b1da5fce12b1b64ba5f4158476524fae15a0eb353a08281659533a2f7697)))
(br 140
(br 127
(br 166
(pk 8 27 0xa24c7bc167f07496090fe4db62d413d03bb21ceabaccec8812ef5f1de27fa7569b3b8cd39616cc64d9d3d488366e31fcbbcefaa7cec87dcd2597c436fb395409c693c334bb917aa99c6ffbb640de331c8cef7a7ae98df4982c96f7826377063b3e35525b4e4465a6f8dfd1cb9757af5269970448e5cb7f497aca9e37873aa0bdb6bc955892f3711c85ee77afc53f4a8dd6bca6e15e962ed1e4c1cb2f496a62eb1f8c49f2561623868cbd24dd1d8c97d5059ea7ddb7582d898c0bf95575a4d4f51a5f79430732e013d32fd4f10aa97691b191084d4868c68e726cafc55a4cc453bebf4c6f9cb318fe2c9)
(pk 9 29 0x169f6ab25f20d91c550d825375ca9ebe34e9dcf07fcf18fa4df53e5da7ea2f326cccf18912cec4bf55ce485849db7ce785a773d24fca699f0463732f87d6c5b1230b2d13adbcdf33e4753da65f5ce44cf0acce4d9769a445a05d9cfc2fd1cd2d32389d679de4ba80488aecdf156544179e26f24b44e85ba61d8f8868e26aab5d7e4c24e0b3c8fb6774dd722749fe9949f25f1cd00443aa9b9cf9f71fde0968ff56b9dcea9f9164c5357ac0ac2e4b05b6dafa64b0c46da9338843f37f48df7705da49dff61834fed77b9de16bd815bd93071e973a7b7f2798b64c31e4a4ea84bfc83a5f1cb9abda69a60849de7c925e885e6db3faf6aba526b60f3427a7e5f4e7d376cadb8ef2310ae57b0f59dfc47ffb0cb95b769eda3c1a552d8351e6fbcfdcef096b8a8c986c4d55692902d56cc7dc919cd3250c1a471c9bf2216b9a8f06a8906c8e55802913d3b9be396578fe3))
(pk 9 31 0x2e4dce62109faa33a8ff149505af90c8b4e1b0bf579a4b9682fa4632223663811499ef40a0b4bc90c5ff45735f24eeb7db3cb54fc96910fb48248b4e4d5f99517e0b32af71cc906f09c23e70cfce6909d50240a49243a7516accbeeb1cd4e9fb3f5c6da6e1fbefe9515185dd69fa9d2ef305a29c39f9d013269295bb248846d89d05690febac2e6a447b35c3546faa24d26bcd83ae109c7ea37d82e48c42493e7761089c2e39b4b2c167a4aaf996f58a6ba685b0955499717d55c29745c67604366352fdd8f5db3d7e97695cf3d19e2a3b61f2fdd97e355ca08b9d54e69eb4bd8c531e06a5ff5c85e127bb26a7e4353a6d96548e4565f6351835ee8e04a6c02af86fdd0292a74b82c8e5fb7c811becb00f8c2a838553a7e6927519762e01c44c6f4c631d72d09ef24982c8e76658d38dbe175da6e477535c8462212382c2ed454e9767ae4f52f4fde7544d35f1b3d72477ca9d3f5f34afcf901c1a91219e8a422379887c42a316aed563c0d8afb3dd2bde37f4cdb7a9343eee67))
(br 146
(br 125
(pk 8 26 0x77cbcc46f6a4ef04fde712d96e30369dfc22f7f148fdd4625f545a4a0d62855b33f25e2206ed86b7b1594e238ba58ef6578de63144bc2169ca34e3ae1abcf98977b5113a3923b2d726ba04d75b1aa5ddf8c5615bb16ca4f735307d31af36fa47495ca283596f521854da9737d4e4d2abf8a50422095309a8315ea45bbf96306d029fbbd4e9231637dcf729de6acbbb2efcd468a6fbe4c7ead326a5c4a154bcda293b)
(pk 9 30 0x6e06ec612c8cea3125233e760f22aaaf90ad95556cc523bd06acc73e8bc22be04af4c6ea4fcecbecef50969d463afc91d728f5592799b4c724472d8a82e0bb91961536a9fcdf34fbb1b46dbb168da6da9c2e5b164d6dbcbec625cfd20b8eacb2d156275f41d6312989ee25e2cf0b69c3b8f0731706e16fc85ad2814bde8db9e06f665f8a3daa49b929c8aaaf7697bce29e751296d1b7c978858c8e7caf8259559a0aec2bcf25fee0d31c30d60edd89d12986ca8aad578a896856cafd087364e46b12174084f9e13a481d0297a4af60d15a08b5eed21f9b1dbd04e31ea3b7adb6d2684906de5ebc49a82cf169adcf4e7384af67e2d89d635c98b0c556ca936cab1c177f80767f3937463c7831e23f3db673c137d2f0893573f911af720c7f3bd4e77fa9e75491d43a49c6275f17ca5a6395026d33e9146f764fd6a5ddc936f5a65dfa9774e4d410882452a7ae18587a4b5be2515a0be85c624098cfe57873b99885222aaf414c59f85b66cf18eb9a9314331869f4fadff716c531e470ad572ca7b92f81bda63486474dc1ab97a0aaffc94dfd2eef))
(br 127
(pk 9 25 0xd46e47f77ae6a9a6ba7ff188e2ed93d7da7e65bbf5cd7035feb9856be52037472470dcd6c9ff4b3d23ca5f69f8a8294ff5df60b6a43eff8e4c51e8afa23bf848d3ae0abf0126d32f32fd9e5982d55cdb23ffbc4715431b58c48bbee6ab642a29839de1510db6ec5a16aa83605430491cbf32c16e5a362e8b4ec5662057b57c136bcc5ab367894bb9f935d4bf2e6a8da7559e8b4729fb3d74475f4132169064741552fdea1f93fcf0e1e1d8b4560d321dd5e1943fb0a93abb82ad07f61c3c41845988835f8b9a91510de9c67974acda05e832a59d53cbf1b6a8833b3d80a77d9678c87b0ce575c5fa387b0d0372d4bd210f2dea2b5d8c91caa15e39558cbe09159891fbccb8a5f1c7a5a5459e2512e5a9167bcf198e448b7de67c0daa53246d2096db66d7994817070b8da142be6aa8e4ba2dbbdae861cc91ff2ccf5f85606d2cbf55582d241a8a548e42e294718ea828b5bebb93)
(br 157
(pk 8 24 0x2132932cd0c6ddb67924befba4cbd936604c336cfcef553d49af78cef69218db03ce3d0edb5022ae3765b13a4ff058af2ab33179f7387c32ef798bbeb0d2e21409682cd76e4c75dca49f38e6d29740a4865b4939e7fcd846c44e10930d1c1918986fb37ce61e54f1c7673e586381d61779ec559863f2fcff04337a4ef2d34c9175546a432d97ce6aa2ef40b65b4638b456bda042e9133e91a7eb96ca4e9f5c160e1545)
(pk 9 34 0x20ff66414f5264996b44835ce151a99658c4f5d5374345fad90675e5e8f4ba9cbe216541677a6d54433aac6d057bf0cbf26814dbcf9ae292124eaa44c6f58b2c297f94e49e551493db4bb3cb62b3d2d7f1ae6b9e94a6e652f70a45e7c0dd0cc30aaa977382cbecaa9d2c2895cccab2e14ddce86557a9782b652e5f1698dfe1547a6c167b0cec9a292cc5fc7291409e83412df2e9ae5d14a6c035751e3c4b19b564422da59597f81ada5cc98abd735dbe7a1526f9c7d498abd72470dce6f92d2379a6eca8557cc8c5f64b7f05a28b8fe1ffbeaa04236229b2e8e47c17316bb5823cd65f755beb522f4e952e106eaca6cfaea219eccacc5a3ad540b6497a437c52e747b3a7f1690cff25a6db21f4517771be8e05052fb20d4f79f698ab674429b21a4d1eedc967db13b7fb5453edfe14a457d3711fae1a0b238b8d717e101ccaa85648d755fabf)))))))))
(br 99
(br 177
(br 115
(br 134
(pk 8 26 0x194d9daa3df45c1a8edd51e43c301645f0b4ce1a6d791dc24b661d3c53f0dda8ebf40ab092d409dd68ff3e9dd335640b42e16fa76ac977dcfc7ed1fe5fdf85d498b70cfe6fc847e27ebb42048c6beb3df9670717fda3b9d45c7f2fe008be43c28b51e2ed685d5f8b526ab43963ebd0b53330f40b2eb48609069fd27a9e774dbaf276a109fc7e47afa4cb34953d79708343f2185fdf74fa3ba6f7e82214990deebcf382e8bae70d962f854f79c3f26c0d25baf7219ee9bfa192532cc3fa0b2fcba335a2b396fe7d06b2e86266fce79b59a8588ba8f05f9d667695834fe1fa498b7f83)
(br 137
(pk 9 26 0x1f2e713aeb195297d549b0bcaa1dd29fe628985747a1fea72bd51e1b82bfab49b44e2adc2a7b3b24f50923ecc7a02e8c2ad31eaa5f0491fee9bdd28c0e8169a2ae3c3f3fc8f5d1ec4d360bef26e8ca26dbd72f93d21e92aa09d442b10f124b2cdab915cbf50accb3e209752805660d8cb77b40e857885eb04f5692f8e9a61bfce7aa508fc8f0ea2649e89ee8f4bb662d5137386f82155f07e899f354578e5dd52a456615552d42bfb5dc7553d1efab9059889c3f7f0eca7acc899deebdcc5a461e570f62e34bbaea8c2bc7be9fc7c6386a3d9b7a87cff55a655a12539465ce2ab93d6de6d9780d1ee125ee51f36f39d0f31c070048fd949489ee571ca87e164ed3d5b0feee6118664ad6669085fefb426e96772be738ff2f0272d956e8ae5b44d24e5d23bedeb32f81342f7ac8f4fe73d13038c7d43c1dbe7946a2b63710b0ba09fd6783)
(br 140
(pk 8 24 0xad0b319691ebee1411561fb4ce1ed1391e421709d7ad19ce3e53e84f916fb4bea54dbb936c77923d5abfcb6183f46b347b060d349385ceee76753654b84f95f5094f3a82c6bf4f58263931dda6bf3b1dc774d87b1f0b89f1b2c6f53a0a053f717a8d626272d49816bead3b86f7532cab34c7ed201cd4f3f25c21a8b85f0b0bc0b2f9840b10fc6309e8d7b475a10b5cb21eb956b4d7e05854f502a55b34c556296e719cfc52673e0bd04b51f0bfba7a5ab8c5e2b4acd29d9ddcebc89d13f50a3ab1)
(pk 9 31 0x76dd3bb2cfb36ef512b4c2dd65952fd79658b7f4cb9300f8665bf8dd3b2e85d68bf813ebb53514db9dc4a3f30b25b5645c1da6bd65e0bbeb5169f39cec7c4c639993103ff47f9b16b4665f6a4b0b2133d30179cfe0d5e4bf69baf880bf4b511202f0b02b6a2ac493b02d187e3987779055d504fee15b5322260bcbe2e43770162d4080e5f3f9fe2abc9dc153fc2f0b5d505eb5a7b8af7416a7b190c3f093b834c527ada9741da9fbb5a33fd68c3d89d9166e87dcea7e98ac8bba9bae7398c75bd6633b82f683f48b1d8eb2636f3bd34db8179cc6be05f793b5df2cde01cbe0bbb8b5f6446167e82ea3a780e62772b3367fb89d5221d43ca5012b6a924e896768469cd9bae2f502f3c4c0a2bc3bfa1f8142c0b045bad3f93632c6e20b250ec1729d8e6ced43f4dba5e5f5cb3a82f58983ffae3240b7534f854f271dba6898d5eae17d3ac0dfd687d64be7dcab843ea516b0b2e72db4e320a49fcea9b173193331e19ba89c0a840c273d41fa1e2d7c9d579312e9ea4e13e5bac2817da09cb718878182fa7061a746e2c187e43069fcc43ee11ed0f0b9fe518ffad49fa25696196d431eb3))))
(br 127
(br 112
(pk 7 19 0x7ad1909d5596a2b9168cb88be2b8526fa67a5d37e82b32d929bff91f5c2cb1d85316fcb65d2df18df887e8348b4f7f1fd4f43c34d5574428ab7518ed4e639b8b9d9a7809e4ed4e73ecb5656eaa9bb84c40c55a7c5e6343c21fbdf)
(br 122
(pk 7 17 0xdf91e6ead01be8e2560dd2057cdcab11f3a34bba8d79710f89abc8de4369a295d569e0af46ea7d1d5dd5b96219dd372d34b11d406c6b70eff2a3a79463f01b1b3a56fd2195cdfadc2bbabdcfe0ab1ac877c673e62bcbd5370f884c8bf25)
(br 125
(pk 8 23 0x172a33be5a9b9d2d10a0e42cb6f368355ae2a748eee06f088fee23fd02bbe177f9722d7f32a55a7a8c7c31c4c760b37674ee1f52a9e65f7ca62a12995ad322b22d6de9189836038ca4f14d13630adc83ca398cc75b960f34f177844727c7075a916854760575f8963ef826b94deeff207b1543d22faff24694b6ac607baa356a99cddd6e22ade64365af29b76743f14614f9bcbcd9565bbe1fa087c35a6659d8710a218985c8ff5c2a711e29d4ae3ab1)
(br 109
(pk 4 10 0x29b5232c6b096e43556fdf247)
(br 116
(pk 8 24 0x6fd1e5cc34cb47825ea0e9dc658796e5f5122132ccb53cdeb4c4c643c8f1d9eb525f835dc3e54867be21ef90a6fd8da9fa5f41c77ad3beb70290f2dd21916928ee5cd5abe3bd42794fd4a5fcb32fe4cbd31b537ed2b49477210fc5e3a8ee9bd698a98090be987d4f239ff7ef577d6134eb49b8754a477726f36ebcb84531f8ff95034da9a6e7ca51956c796e2f36d50c8fcb29fa5f7741ed4f2df48eb96658ec4f2c9e4752387e21528b4c4ce1e1c3c5566d6786fa782ca9dbaedeb)
(pk 8 22 0x7525c12bba5c23dce8843fbf32d4e869a56e02cafa9cb92957ca5f9635b1f2a555dfbcc42c6e2253fa9dca85fa353b648e8a214bc4c51aa6b47ca972d541d56a8c64baf5a79a9eb06fdd7e40d33b5b4f77d1eaab6a74a1e21e82e544dc44a7f2d3945fe5809a267f53054efddf5b0674d8e6ea72dad29fcf96316fcdea0b13364d4c4d4a5fbe5474e8a7c2013cb07b1933ea6ce8165f2c68e77dbf1965487855bfa8e9e6fc42d4ab4879979d4791ca7627a5b2f93d52adb2da96554e36af570b3a5f1354ea782b2d8ea36ef91ca6b7318bbf25f674b73fd99a7af74d22122e75a9528a98f029c71b3deaa547b2dd6ed53cdcd3df28cb603b4d1e5fd693753a6402ed79a004a774a388fc2099e91b56302504dbf47ba98cad9b887f08f96e57))))))
(br 125
(br 139
(pk 9 29 0x3d62b75040a5ae2b960c2bcb0b596acb74eba62ad9d73b846a429370d65b9c112e11562e4916a141d676262482fc48ab6559d4dd4f70a8042e76255f2acb8537156aa32757385c1d6e9e24ed72e33605c66a41def9835326e32ee5283a6d05ecf41194880d3f76bcc6a813a92a476581707f4ff17c1d168cb3c9aed7080d22f35cb8b4cee53630b8f87ddd03b36f976e5f32fb66ebc8f665baa94fb14c1b687cca87e8c7fbb997df675fcc191d373942ada82e558ec2fd1af23532b14a6e2b915724fe7def834ef8ef2c5f0bb8a295c0a077be2b49c60bb53c23fe74cef3fb9831563da4b85360d307daef82eeecb3cd4dceba0ee6ce5c651c1294a7b776f01c8e5f1d85798faa785c194f4dc51830a2164ed220ba9a6d131f2da94fc1beb3a8a6ee55fc03bcd13075dc79e57be44d4653cb067f1d4f6e878e5aee052bbcc0b5f4111f2ca7b2dfcdd19ce85752fa996f3ef80b3706e0c5493cf3f9543ad14c02ce0e2b1)
(pk 8 24 0xb6b5353f15a9b74f77f06a2b18475355619cf85753b775276ae706a2852e95ac47302d1bccc74a2449a1517adf25cc5e2b2a906e037c3ad2aee95aa555f7375fd9652ab718dae715e288ef70b1fd5962463dd17174c54a5b7d496c4c7af5bd5597e387e17c18efaf28a14b5fd3f3d626771df2dce3ddff74063b2545703f4497d4cad252e9a8573dc29dcbaaaf93f814d5c41bda1fee432166391cba3097d4a399554a4a974737b82cbefa5376e58ee25628c9cf8deeb3df18335aa65a1912a94beed0d3dc08977d861bce2685a9576b1fc8335a4d96ab2ed632f))
(br 145
(pk 6 25 0x95ad7f4fdbaf57d2717e4e8541d01b7ec6f30c71cbc675fc5b1e17f8714faad1686e53c5cc68fe110f6ff9c5fbb8c72f254d96cb7)
(br 133
(pk 8 29 0x495650f229685d86639377a857159c93c25b9f22709a934633d6988cff4675b937a78da90ca327708a32756b9574e143c673e4cf462721e4339851fea85b1e33eeafcd243d54a797f46dd1931fcc6245bf267c2e2175aa9897ab2d9cacc92ea6dd3f254878d35f958ceaaf5e6e148b01858878b522cb96ecf6e8936dda6c7a30685a56810360bd655c31a8169e7cb3a3c974a9f3663df5709d8179c6a50f5309de61d96a04a92dd86e131dce530ba2acccfee05a08ca45935ce63bcc064ab4dea3e0556e3)
(br 101
(pk 5 23 0x695f89c1a150fbcd72dd2dae6eb7a9888f4a7ae225408c8d5365363)
(br 87
(pk 7 32 0x3a9ff37771cdea3b8b6eb1e69251d7ea28ec7f97f791fe08777fe5a8c165d1a936e691a72e5eee2fe08d5db8797aaf2f793bf1dcbf89b9c5f95ca63fcd8ff1f41c4e51ea41493de9465a414a9a9ad)
(br 69
(pk 7 23 0x1bb46275fb3a350a9b41b8ade615c56c1058296857e6662c7b7edd76b8ae5890b5b59d7d0161b565365f3cf1a0b3a4e878879e61b7acbe48479b6ff842b694bf47acc145d70a3dda0a2bd4a5f24ab0b5bf7f87c5fb3835cec369)
(br 137
(pk 8 30 0x8e8acb25eea456943eb203a9d734090ffa10f27f31d494a6e709d6cd21b8fe3f10ef22fc4c5f828f3e4be8980d1487d19745f2b0acec2735708cabb897f2d64162ffa8d4f5e2b928fdc21fcad2f465a1e312572a4b697f98f7239b79700887b749c69a1e2b8d5727aa530b2612dc132a5ff3e41e19253cc3676200ca723661a72c762b82d371cd3f76c924eea05c23baebe988dd31c776014fc060f15ced7d4fcce899d8d64b6503460d4517494d2da3f939a4aca6e709f0d7e0ea53d890f7c80e5ee5799f3e7c97c551939596d0fd13696e96c072fca6779b23cb9be4c02be752070c647bee38ce24c58cf5665b76b74bf619da97f4bf8d48f92493b73bfc7f3dd0f1f)
(pk 9 34 0x532cac76ed21bcd468a47a315879556a47304a5eac9b4bab9196eb3a0596917dd2787121d9590ecbf1681715796266c9b16132c4ba91306e5c65497f2b13ea0f3ec49d5a916e39b49e40b091ebb60b3a4e6a451b1314bab971690dc704ceb1e420105856d4b48c25fbd5095e16825dd9d7133be7de75a13a8cf6169a909674560dde6c03f4fa6327e10280ca67f9748ed20d877617a84f002f3e05d6812eee145ebe1ec556b740b0a77300f176ada95abe56e74dd5fb844e6a6752f12a5a0b4bff6b2169920f69cb9e47c51f7951e916576583a9eae66eb20db2af5674be4e0ab6b86db81d457bb8b51155914145a324aa5eced695acaa8c8ff40e8293a51c792eb941270ad46d2822704fd61d3a818dd533270b4612fde75a6752f4570f6a3f4c8a3aa9e9bd1bb877018747993e9e787556e912b968aca904ab3534a2702a3deb13239dcf60b42bfcca94fdd65a9ce26482ae9ed269fa3e3fd1e8afe05e7))))))))))
(br 195
(br 127
(br 145
(pk 9 25 0x2eb7ed24b16d3b3dbac6eb0af455b97e2feb461edfba9d68e551284ab6145b16c95e67acf53d562f03647d32b4755bd288ddd4965d2451f0c6231a795953d4e2d6188e120d4b29e67a396c1a0651a9fa4879b653818840aa3a78b676a8dae9862e29fb60d64f22addb9b79529f593b5546c52ad8fcc3d9653db6cf1569f9daaa36470fd74251da1e3145c62db00baadc9c2591eb204d3fe8dfd28b5548e76eb7690ef0c7c75173051ba5a5cdadfa8901b4b598b70a5711bdb5dd0ee9e1d96f3f01406963b639b91c8ffa75bee98d18043729d6c4aa531d22f32945477044b00d510f3b00e26d52d01121be1641576dc0746834776d4c330f490d5946b747221e1a2d6243ab0eb414242106bb77d5b8f437d3b4d7909aebd6a516d7359a972dba52ed81bfc51c688395d6d9e1b5e7c2eeb2cf3e4ac30b4ebb936d50362b899b09ab5962da524481ba5f30225e6071860a25aa154793)
(br 137
(pk 9 25 0x5d2fdf66e8f0b97e5b987f54f21ef9712cdd476a77faa8b3c305e5442ee278f722da9eb32b966dd2fdc43f53d54b6173112a29d4b7d234fd18ed367e1d19a4d2ff31069e90d4af32da5c2e473847cb725bdd73042b79f44d46d247cb2b22b0af1d8ab3ab2cc4acc9bbfda43ba7a2914eab78d9152975ee42578a3662eb12e3cdd7a52a1eb90afe41f59e19f21ba2659a971856a63490f13aef20f94f2b4897e8262fabcb8a26e1d729d8a067b83e1aaa65d990c754729fe967a42b8a2cc3e76b9a78944b69554b96d1a1f7d12a6ea7d185c5f34e95daeb06ebcb8ab225635bb39461bf4974d271c0354e271c310d69da3b29f66cf1560d02634d9a5cb35d2ae3eab21e32fb57e30f46f22157e4b76d7a7103cf9e5b91b7f2c607a9ea73d10af9da5f694738f9a26252cee65cc434a1bcf9f54bb4d2272e346eb992f4a52dc98e2667d3b8491a7803c6ef94896d4e89b3cc6b723a952ef33cf85377452d697ed25f34a3d6cad691f7096e57773854f30cb6b30fc89d3aa66b95e42bd9e751d51c75ac84b372db9d566f701fd0975c0fd2e28074fa37127)
(br 140
(pk 8 21 0x8ef34719d0dd42e4b5e51334ad812470ba2b111c674b1f1dea3621a95599735f84f3fee1d68deebc9382e274c36ea5b16eb31a0ffd014b71ac6db3e842962b45690e91ba6c330d1c8db08a5472719c8e860f8b95a15aff5c4bae66d1cb2ad75b109d48ecb0fd4659e97735f869d07c8ecb539f6b43bc33a85b468a051cc72469598906c8e9605a52975c39e193028ed14c56e0f8247239af27576a2f24fadc436a2b05ef24b569b62a5696e125e50cd70dce28e144d3a84cdf6e5e60353a7f474f)
(pk 9 32 0xb716f1b9fef7218ac069f8a74bfdd69158553f187ba1bbe5c4d354b98b95608a726690f7e7d553f21a296987f403aaab2435e526031db4dd6e2ea2ee59ba975a0efbbe6aad3713d7cbad73473d55447ad23e4f2dd42011b5218e662f749a89b6e56eb82fa585901cb99b4f5052eb31cc3f769d5174c07b74f5735c8956717badc4b9acdc42a4b4549f3434d5475ccb6b3710db6c295a72bb8493765a4f04d187f9570d59518be072ccbe9fa2a8c865a1517fcdad53c3f692dc1bca99d1a3758df225454b12737068512c548d6d06e5b90df4f9d2e10d21a0590929a4d957734f344b34853d36b18541243417155ad34a38969328d6e7aaa437b83770e59a412e1d789847234930a5faaa291d2c2ab904c4c43f848d2ac899263904aa9dab2470acdceaa78eab75f1c25b84125b91d151efae313658195aff0b75ccec3a53e9a69d53d278ab339139b94ff7258961a23f09d586b327))))
(br 167
(br 137
(pk 8 25 0x67bc782f52597bf701c06c6b37980607c886f7a7cd3c7f85694f75b73b855e6032df74dda701edd7ba8c371e8ee2e9d97e8fd72dc7c03cec9c63f75987c8ba4bf672f61d97e1d3754b1ec68a7af98d17ec47cfbb6d1aa32dbb754ab38f20eee3bc929628bf5335d271de451e965b7456f70fb9ccbd703c15533113c4c79eeb49b5227576a0a0ed44bf29629baf34d67b1f59726367bd35)
(br 110
(pk 6 20 0x9289c13a96d594ba9e8f0fd687e2b926924b76b3d66dba33751cf515e649d295aff7599cb7)
(pk 9 28 0x2893183a56c7a45b6c4885b954f5ca5488367a3c80706f2a313e64b22f39e261204fbc4d868a6bc5e8f6d816a656e965496f328d81fa569259e824a76dc51c9a0e39adb8796541236e95e4a50d92de656c4fcf95a44f5c340a15e44a6bf1af136dbcfbe4bf196a66b96a2a8d076d856564842d253708361f97525ce0d310f826cca7a4c425f8253f0fc1b634505fdfac15c2a3966568aa2a7e4b299e8d3af24d405a8e26e73ab6c9ca71b648d4a6952b527bb71aa2f2fdce39be5ba095287c8eeb7f99cb7096bcd1beb1a7e5e7515686a9baf28bc169fd3314f0a5bbeb5cc43a054d406f359a7ef9488b70b28dd4e0551836fce2ab05e7a85f9e53f3193a25ef3a88558749bc124d684eb18069a2d05ee796a29fd333e8fde688946f1301c5bb9d73058da85c631f0da88fcead0b131cf4e9fbb566fb377a9d94651bd45ad458e271e02d1a95e6f925fb406cf53b514fd8dd46ec7a54b3634146e9fbe54a63dd7abcc1f03058b54e075ba0b73b2c6a76ce188a8a98bd26eddf2a54fddafa33d840a6a07feeb82c15ad47ed9131e8765b465fc512c824d03d66d29353e8de6cf53a7eed63eb8d)))
(br 139
(br 96
(pk 6 20 0x6ebb5734981642fa6ed1c9745585f1894a69747947372446aadf75b52e652e3e70c7cfbf3b7752e7aee56f980de77f96ed22d)
(pk 9 28 0xaf466d156aac19d6149bdd4912b07468a822ac51c95f94b5a06193461842a389b11c2e0c16079ae55ab7f1c92932b25eaa911ab75b40b28d7ef30bbd1168fdc9b6272b8412519aab5ae62174dbdd2f24f995c3ab0676f3efa215b81bab5e7f4f6913f53cfde4ebefb9c8402e4020d9ea9e93c86812380c1d85a4f3d8a9794fc1b9c2e4952b2aed6b9e9b6bf20a5c3b7a4a1db48a36b9a45a454a81f33b44bc23128998b4a4f8a69ad05412a305bd45a2544d02eb0ed83a75cced97179b3cf8eca7cd894162170b1adce7128254ff734b2a6316c9ef938f559551d55953a9ba9e89ab5e7c2f460d478bbaeb969738b5dcff3942b6b8575f9d8779e2ff894b2f17ef4c0302493535c8421b9137cab6a0dc1a48bca9e972164323f9f06bca216d3ac3b35d2dd2946a5fe0c9b04a4834c453c1a2be91d1edde13d45297faf3641926d06d02497a4e3b937caff02d7b48b8a2637855ba0dcda7aaa0d98835027770adceb3d50694eeb9714798aaacff0f2ad6306b2c112e76ea0537e61852f1afb9075560dba816923be52f2dde6f7172b5efdf33ee7bf))
(br 125
(pk 3 5 0x1eea56ebcd540b83)
(br 116
(pk 7 30 0x17f8d25054e816a2379273d7973bad73528543e72d9bdf7e0a3883d4e3b01af6a52a292b3053514c6b3f4b9bf7a5bbcc1f9782e3097f1a3194c3e8fd761bac152e7af31a8ef5bbaef8b495)
(br 151
(pk 8 27 0x1d3b54a6fdeae5790fbac1d3b59ea7af25d7cae6eb1aee8282d298e839b4f46f00cd5e6533e2ed38fc95bd6cf1ac3695501d1bdba0daf2eb6de93bf1ba763e0bae3d4d8364a659352249ed0fbe4ce9b83acf3b774095bbcc4a7ab982bac96ee19e695b1a82f5dbbda2b0f9ea9814f54e04edb753f46eeb2d14b1b1426f5df3bf27015a42d29c2b3eb28d0480d8591cc9453ad34920fe2884159fb655458f0084d77f1b1e0a1fe2c314f27655a60adb69ad1a77eeeddef9e6aaa665d4dc3e7691789b6766a4d7286a5a2343567cb1b57c85b24d3e6b89df435e45d53bb4613d410f8740e90853cf759e037bf8f29e0c057934bbf716e9df254fcefc516ae61abd0947cdfaddf313)
(br 110
(pk 7 33 0x5567b4d731a8c21fb2cc3fb5ce9b5c94dd6b9be5d562500f026ab0f4a6f94259137e6126c7fae298505c35ba2eab47c3572c4c070bbbfe10d4e43561d282ef5df05d9c8e8af34b96e2d)
(pk 9 25 0x5d740d69d727ae2b31ebef993b2a3d4aa97063d899df551a8c29bdf82ec479c917706e7268852fa459bcc06ad13843149bc63d30947eec3c19eed29b73ab19efd1294fb4f32b0f8c1f9be4142b2158e6ab5ecf496ad5cdd6f9170d4c2186944ace3d0b19d4e15f1239e75a338faf260e8ca3e719f2a59aa4e3bf25dbfaa51c795adfd2872fa0b8a338c283be52a3cf7f1377e34e235a720f2e4d38e37343edfe0c970dbccb6cf12a26b9bac97f937e3925513058374a52bdbf9b15bb79427249e8526a9c956d94d1e3b4510be8ac3ef76ff84174d9375a15c5b92c3a32eb8410f195ca7e17287b132d61834a341f0644cb754edf9568f47655c6ea4e3dd6cac16d8cafda67bd44fe814951e7a876a57cae5c45b24d9a2780435e761a6de7f943544da62dc78ac07528a5554dadf2a44c22d98a9609550494f5c3bf14a1dee85522bcefc2e1df3895c4170ac1a3c5a3e6fc356d913256e83a52c7be68c574dcfc356fd5a914fcf513169bf5695a987b3695d7))))))))
(br 186
(br 165
(br 69
(pk 8 24 0x51a1e4359ab526be8dd70b6265b8eefe16ada9493f7449f3cb944a377e46fd29628bfe61dd7df2fa2fbe5fe43019a9ad32a2ac2d5f89807aee68b62d9324d1e84ce91d22ad01b330ab88292abd8bedfeba6d154b86368a6b63243dc51aa5ed2f6916bcbc532fbe487afc6ba357e4843e85864696a497fdf37ece508b4db06d7dc4825f5f81db323403398501ba12fee8eaee3bf7ca1df8f3a159bbedb1b4b5c57b408289992a775b28507255262d82b1c161553fa877b9eb17e5e9257)
(pk 9 27 0xdd4794f14fbb42f30a8b53630e864d2f772b58927466ff9df449bbf69bf61b3a5b4d82d592dca60b50fd77b80c9616c9b9cab15a4711e4e8596396870dce29b5c0dfb8da94edd2dbce4c36a87bad7cd717d4de8879dc43d2743ea21e29ebf68e63975e5e50b0dfe02794ad5f48b0aa5e43cc72392de7bf17d4314a79fe4b29a05137398adc2f85817bf368225daa252f3fc8e5bc935c89af95a87afcec618b4bfa17ba4f7c3b0ed1331d425b5eda6a55cb8efca1f90ee4c1d3f9d45f2d0512fbe5fc69f2ce2f889afab586f97d0eb75dadfbadea73e774553d2acc5a1cd7cf46d5143b0a1dde43bc36fcb70b7e4a743eee234e6ea43a10733b5b713340b8973b6d344dcef9235d536774505a2f5b24dfc03ef85a7ae72fc3b5f2dd0f07dbf97bdd24ae22742773fbdc45f1323c991aea2fc891a2a46c784b5b0a2f9917cda8dda153059a88cb0dba0ae25316bd3fd241d9dd9e5729a4afc5fa26e5408551a927ccdb9d461f3feb9272f15ab6e68ff07df823bad0f7c931e86d22dd50bcc84dee6ea38ff5b9afce5fa1e2e24af8412d7ca9502f58d699db0dca530f8766e8b321992d46d68d4af8b987460eeb91b2e46a2bf82f26209db3bbe95))
(br 183
(br 127
(pk 8 22 0x14d723bee877dd2fc4263bf32c63dc9bf21fbaa3315b9963b5a876ddad374b5898ee44cedeaabf2d1b0fb66a65a3c7431fd6d54f654ea7f8b5a5f634e685b5487a94546e5a364bc696fbf7b5282f6a25f90cb5315516be5d62ad793aae514a6063fc878ad9d53c96e145f7161469ff3a898ca948e52f7e4ca36708ff20877e477cbb875772ddf1c7778e23fd01a94862d07c47a33fc98dfe13e10ed6e1df7c2dd9fdc2f9d8c752db59bbe53ef21be9ca7adcfb471a57)
(pk 9 34 0x2cda6cf6552ab6a6596b88f7e45661e218d3fbac55915bfe74897e6db7ea5452b85dda23c76bf7cb8a958c7ab36d9931866cc068f37967ea47bf8c77d2d234bf17e1a8f316a4725592a3189696ee10bbd4ff14fa8783007bfdd17e8d8980646cbd6c0c4dcd5631928f9d618d37f22d492ff91572e94638ddd159ba575f0c8ff8c76eb7ab2c7fed15e4ca325fbf3fa4fdc37ecf8c0758dbf8d553fa2f5f2545f937aa3c8d2d2cd7eed1f1fdda03b3cb6cb6fdbaaa7a5f87d66d2a628e4c5aee599f247eeafab45a7729bfc2362a3da65d258f79cee7f9fd2e9360deef53078dbf5c8af2f4fc0623cc8b6b403d296fbe0725fbe54a899d94d8de7d5b242bc50ba05ce2295e4c2bbb47cad2d1bf93df37423d1ab486e232efa945b25cef4e549913d22ba943e2d39c5cff6fddc15c52181befd27bdc5a2f90a6c3ee70badc56af8cb49dcdddfbf884dbf52834bf15c2e1f738b5027f2dee434d26762cf297928137fe7dce4d8b9fc8662f50fe0d0f))
(br 189
(br 127
(pk 9 30 0x29e2d96607bf29803eff345f909bf3d7f99c966fceff5d535d1799dd69771550a3d7a9dce2b6efb4dd64b2b812ad6fdcde5157be642b75cbb66c6474699dd6bd9fddf19419f98d72bdbd5225377cb72e8f5dc8e8d051925ee954f62616f1a7e6ffb52e93c0f16d9c06e68073d8d4116d7e01e78b6ff23b6c67e446aaadbe522abd954fd86eb1923bbf2648db73d320d238de9705e5b6da8c2a14e2faa6fd7e376dba1301863c5e143b9bc156de08bf20efc477a0abdf83645cf96a0ab5fe4e15b8ee0a4bc5e57244b6f5b26565268be34aadf91d14120a2db953ff92e64491325131a629729d7a65a4f840aadadc82bf8981566c63215d7eaad2ce4563eb5f1feaa8248e5b3d2e93632ac4c570190da6e2878c33b96c0f01bea4cc476aff2cf4cfe4bad338da92354675b95a87b890d1316d6261dd3e34e3df2d)
(br 167
(pk 9 33 0x187ae774179f0f989fcffdf9bf398a684cdffd17f16445fae9239d851407f7faf46ca80f48bea7ef92eee9965d5198d68ad2fd4c48bd70f6b227a43d2477bf06e9197252a2cd4d4643cbf73b0cfe625a6fd1cb711faec64ac6917b74ee5701ff3ec331d748b15c8e8d930e7ce5ac86fdb2a2fa9f8ec2be317f1e8dcdd4a9bbf263427ae5e4576ea8c965ba2b2ad28787476a5c1b1ad259a552f670753782f20bb8ff920796e21f266b852459e2f6e92a8d01d519c43de8a8a2649dca7e9410572a0ac99265b298f926fe21e8e6b9277e4725e3ecaa4dfe550535dea45bbda1fe87adc773fb39252a2c3b6917ca4c15045b1a6e8b4ae349a4cebb9cd70906d86472dc14ce6fdbb228d15ecedb8ce9077e7a1553518fedfcbc39a2514aa29af3ae979fd1487d6a3cad472283b1a1dadc8391aab956b9f7b73b82bd6e76fc23d15926bb11eae65e264563eb)
(pk 8 32 0x77661f1bc96e27cbae5e184292f8a59c10c38c33b7f2f56a092d3f7cbd1243e0af559be9ea292e5fc275a3d2f811d72f40a0ee51853f1d7b505661f0547bf883efc075cb85ce1f5997edb0555455b1dab6b35ca7eaa913d3f91c931ec1eecdf28180ee15ed9edd0a96c7b7d3f9db5557b9a7ac192d8d154d1319d2a3aadc56d98bfed4533badcd050c2b3c18619f93f7ac6155544c958d2cc7cee8e42bdcded2996e89bac1515dc5ff7ccf2dcb8e3daaa7f632fcb773a7e9740a1e3b6ab8a0e6fdeaaf6eacc9575a5c1487bbe3970b0d3f7f897bd017d190d54ee43daebf2d29b190f3d6a2bd87c14179af8351887eda44e5cf2dcc71a62433fbbeaa5a8a89a2f7a855bf714b99cc9ca1caa65a65a65aa0596c6f575a5c535b93)))
(br 127
(pk 9 27 0xb95b35c91899fcb75f177dccebfdc45fe57c81abf32c54ce10b4eb9f57e45673baf8a6ba4b3e718ef1334f28c3c7c59e2d8a3672aff688f5f35d4da6973fd9525b89917c53d74b92cbf716783eb6f4a7f09720fd9def7e3b80b96a6213a90cceca9fe1267415cb931277239018c626f976b4c5f670135ecaabf0bb3dc4dfbd4737e63055b0facd4f4997e2b8d2e4962b2ae7464617290d227abdb8b3dc287815abdf00c5fc8d285b776da348ed452e4b478c8294d225fa7e933d6263b9674f355b192cb99149a5cb615237378a6bf16e9cf4d4626f95f5ecdba536da8b1acc878281bbfba46e5f99da673ebd82f77dcd488732d856791bd28b7c463d980b67a8867cb46e8a1f0316c0d77dd00c2acf59a45a8b9bea33cfc5f59a26a5226069fa45df3d698b6a5e38c7548a1e57)
(br 139
(pk 8 31 0x245a65a80c25e2e647292a7156ba8cee62cb3f9eefd951fc3496630a849bf4702e2b265b82a51f6ecaa5f24b55f37fca2fbdc124b219fd2414f5ddf93dcdfc9d235c612dd4af497298e67060c854a36435ecb5314b8eda5ca552fb13da2b8be1932f5c5526b948b0704d76377cbdbd4b9517ba482f0549a09dda6077b5cbd6219fcdd9135cae6b81b6d83cf38524e75f8a14d26aa2b06d372b6cfebf24dbf1953c8dea7e21c8c1f68cc52fcbe51f3b89feb9a5017b8a5edfbaeabe4bf81)
(br 145
(pk 4 13 0x328d49a7e034171237ac158dee7f80e5b)
(br 151
(pk 7 24 0x759832f275d70fa0b89262efcdfbf9671a2fa34aed3375830a6fce78f6985d86e2db055d17de8db5f2db4d02e22bfc9c7b526cc7b6191d3f478e5a93f8243e9773583053d7d450fe2b23974f43fbf5f531cabe82eb24f6bb9c4be9646b7694dd23a94ff13)
(br 155
(pk 8 32 0x3217df443af1325acc867f91c2a17708eec3df58c16eb5ec63e575c8e81258c2e52db3c87bf14c099133905cd442e0a4b2daccef72fe14db68bc6f0525b1d5408e566fa0ab6d029105f95eda6e50132de59ca8d35d7d2a2f8e57b064a6a7abaf2649b7f142fe9057cb97b418e973b2f7ece0be65daaba404c72b3052564839eb99dbf44cae226aa92bf4a3385dbf695ec6f678ce51c56bae52acb0751ecaf2982b5104abd15c6eb19dbf3098a7ae66a914cf660eea94dd630b3fb4ed6b81804d4b2783)
(pk 8 30 0xed2377680d028ff9187aea094cab4e0a49898e5c2a54983993226518e47fdcd75324dfcc4ea01d1cb732e4843a4926b853f91c571705e3cd26bc4d96dd6543edb598aea52396eee0bbfc8244f1a3c89d2b6c6634924953468961a6bc170b6d2e7fbd49a992cbab30a9dc1a17313fd4af3d24dfd4a5b91d25b68f1cf51b8d75b4d53e4930a1dbe775d7da39e36281ace0f88e4b3d7f44cd22bb2acb6e9b7727b1a7b9582bd2a359a364857c259884762cc1e153245ef4179aac31e3c1d3b9fdcacf65c891bed96a822d81e5b73b73fc99e7a5700e89ae5a4179d5d6a7aa39f48aaa262bb181ebefd7c35d871ef72cf1b6c17a5ceaa70254c5596724a58a15bfd7caace037149a5583)))))))))
(br 96
(br 231
(br 171
(pk 9 30 0x2bafc9eb0b9abc8b54a7f7aaa95a659d24f8996ec3237dc46bff7cc6ba3fe992a49e8794aad316192a2d3b68c60ca7990a63279557c1fc6e60e9ced3b932058c43dba4a97f008153badd70b4c34ab496e1546929ce72e0d662fc9eefb497e7a253fd87bf0b5ce2bb0cb777ddc32b4f5195a768016df83528e5a4c02bf129ddce01a598070c97f35a9674c1efcb72b2c6bece04876a2dd7ad25b0cfe5b9832f98f7e73c4e340be0cc65716c980be3c1e988ddf929fe56a4d4f7737ec1f7ce167526efa1e234b09eefc8995f189460f5d0f37fa65e5eb02b33fc33df34a5eef1b9ae956d17c953195a1527836e91a0519ef38377ca3faa77f2dc5f76aaafcad2f82bb75c9346c4c8d2525c650f235fe6b9a706635f698be87b8566ef9fe12afcb7df82d1ef5d5aee422547fafb0c57691ed833bc78ff53)
(br 201
(pk 8 29 0xc180dba77dfaebaacdfc4d05df3fdf472a5339ae8f7f17b21556780cf7cc7690a3cee7ad75f8dfc6a582e0d375fcdfb14ba447bca3947872ee2b97ea56979a1e35e5e952dcf337e617296d4bee14a650f2ae0d2f29c98ef99c28f5038d14b4fd712f15d4f2fc280ef2cf4792b46306fe4a9e8e4b72ea3ceef771c310f251fecc0162642db68dc682feea241d059ce878c7ae7ba1f4f05f84d735c85ee0b70efcbcb8574978ed6106a581617674a3fa39930aeb71bf3b057f812d2392fd54659cd74a8d3bf8f0ba7b49bb89343d4cdf8e70d7c7f8ff320af719c0d1a6279afdc403a5734d49bbe65fb8acc8da57bb851e772b966f3d233d4cdd8d5d3cdbf43ca7beeb864f34a5793297be17f7ec60ae2899fdee9352b5ddf4690f79d5a1)
(br 189
(pk 9 33 0x26fdb832da0b3d13029274614aed44c42d6e875b6bd8fae78d45edb538348d3bc9e5cad27a5fb0c93aa53b3af8bfbf2b4bf6633e99dc044d6b0c0740a9856cbf068994dfd1e0ef7eff1fe4a79b7e64c1a54ed2fada80e2b9ddce3fe7442dd255c4bf6a5a4f4128782d33df11a899db3c9569894a67721eb737e192fc84e75d0fdc45a7f1ca8c15a93d25453c24f58321e1a0b9bf3de7526306179ff1a0b92ac73660ca7a6cae3251efc95fa53c7b1d8979bc37afa07e902bf1dcb488ba31dcbe0b2196fef27fad306a662f9db11dba494dfc7eb9da697f9e380cdfee99d2ed334eb9baed45ef7fe6e201c28a71312da634c60a7f83aa319317133b5cb4aa2d46c9926c3696ef7c049dfad0a76b777ee203a7821dfbbed287972a353d2e564ec2f96c9817be33efca7eb8f74cc38f0bf2eee57a1)
(pk 8 24 0xbf1a36f3b19f1a0775c45a6ebf97e7def90f10f035365b4bcbf3b51defdfe0c9690f9325e95007c6bf1a50c99bb9d28f7e717a47bf94a5a1261be3f740a6ddf17e5e6ebdc2ef569a4dc56c3b43cbf254ae4bcbe4aa2643f4843dc71b3c5a1cd37a34f5228177dca838cca3deadd0754a5fe0c01eea4d025f9e975135cb9c5aa624c879683af54167a9d66a52d97eed6fc2a7f928df90f6558d54b57354ae2828992e571699fdf49d096cbf4da5ee777))))
(br 249
(br 165
(pk 7 18 0xdf90f3b864b4ceee3b16b3d05daf744deabe21e2d5099c2887f7ca116b5f9a0ef5d2a28c28ffdaabd132f8c92b262517c7feea983276eeafa6c1a8133b8a94a12d7b8fe6aef97e9792b867d6fd1a93d86930dbb9e59e4ab882b4c49bbb3c96032545cce53e7)
(br 171
(pk 7 19 0x7d4a8ae9ba3c43dfe6ec4c4dcab2533aee0bf7cd26d9defcdb2fd1a15eabe3d76f9acf02819bf4b77dc5a64a90fe71b65a5d7d0fc772615c17b44b02bf8257c73b9eaccb72fdba8fc30f52faf2dd712bc6b387f1ffd5da15bf21e7ad73cf749546e8f2ff06768b58353)
(br 201
(pk 8 25 0xfa76cddce87b482c996ed45cd192eaad0b0ca17a6bbfc2d9defc43c30f43ccee833431e0561a98b7661dda4c9db551e536fe5e49b752f4b2857e1777eefb8b068f25a9586fa93030b74206e3952cbdbf3d2fd671a055db2613793059e852fc12772b94a8791ba443dfe5185cf73939f2997ee105f38b3e746e1dfd509775c4739df543265ba37d40e94f7e6ea6e04bba35471ebe25cb615da037a8efbf197160da6ce7d33a547f25)
(pk 8 27 0x12248782af757c5f8d7343b034da5e192d2859cf56e97e2d77d36df95c0b5ff1e2bbf853a15b9a45a5d15fdcdfa8c5a5d0bb899c8794f9c2d73c992a69254b6a759a94bf6fdda4a2b4b5df40bccb661e798664ab1e76c6bd5ea0a5b8e57282a319c344ca1d28d79af95789da5f03073872f1289bf53d42b4d267f768951fae1df4a1e192595be65b4080f7f20428b5229b2dd46fa47c681626efee8a15b670c9fe67735c559068b5368d2deccd74a9f5da76cdb988b544d17a0acc06819baaf12de947790b74cad2b68d9c5ba767b88a15f772f31bbd4b33befcb38f254ae1dc06f55f4124c5c44d7d2e9797e43c2887f117d9ddf5992ad329f3b6864cef746ea73d6b83a33fab74d7bcb7e5f85ab34782c6a94a783))))
(br 240
(pk 9 31 0x2b851ead4abe0a9c33ba3be781789431eb360cd70777e710329cb5018ca3dea2a3bac1947bf3d4ec9d37eedd836e9133bd4459d082e994e2ad0855314d9ff40195d05bf03da63b02eeb8a5e32ce4121e0787efaa31683a2464cee24e6ee76ebd69c32ff3d0a7ae79268bcba5aa5e7f3fc87f6936dd8d16a539d95aee8dc8ef56795c2dd317eccb346e7aed0aa5ef5698b47603b39226e9955efa5fa5e7a1567acfbe1dfb49b9935f74d7cf2dd467f46b4f7e7694ea6d728caeef9dbbf46e0633ea8b4ce01d98ce0c05a13d4c99f88643b7fc7b68ce9511e9b9935f7e67251a5832fe35ba5307eff338c85bdd29a269797e36aaa0e8cfeaefb9ddc5a50c78efc4d26725257cc3b4dde615325b01b48af005db91b7952b8bbe4a9e947ae59ee9798dd1e10f0aff0ed2010fc8ddf8576fd1bf686f26fdba6fa30615ba256714fd773b75dc5f6fd4cd441284ca95729177050cd1b882c0605530aa3c50ee90f7f8a129c99ebea376ea3cb432ed69a45cd49975c4dd0bae3bb7fce7683ae2d73d73a3dbf6991fba6eaf8cbebbf1a29a540300cae4aa359c4b73)
(br 171
(pk 8 25 0x2135ca515f7f8c95259ff7622c2a264a96da4571ed464b21ef7ad618152b775a58351ebb0d3737429dbbe5b8dd0a15dae0a25c4cf3ef82f8312d4f7d7fc71a739838d17f7e6389b4c2eef96ef725487a3810eb9dbb4f527b0c8eef96e1dc697e7f374577acdc0abe02f750f35fdc95db318549569b6dcd79a3740bbea57131e0d797a9793b42a8db660e009953c98933b23775fe6fc971e6199cff51a712bca6e43d264a73b48e5ba8f2dcceee0553)
(pk 9 29 0xdd693d71a3e347399e345682a76da2fb91ba67c663a5104f88c877a4a58f55a177c2bbbead979ba5f7f92a6ea1e713177db66df3c9837f4f739938f6e32e579937ba8d4e8f25406efbd487e0c01d9b8bb5babf10f25298dfe37aa9cbc95dcd000748bf67554ba4ddc2fbccaabe14327677e72dcfe87a5c2fa1f42b30c7d56fa7fd72fced77e77cab02d39cf131298f891377c0c43cbfda73a9926978be06e25fa05dadfe18c306bba59bf2fcc7baefa8526258d11fae9530d42ce3cf1b94b6d36d87ba90ab34090206f52878a9dbf1a9a1286952f6717dbabf01b8dc496ee05622fc792a570152663cbc074b80c8df330d460e9ef69afbae279d2accbf1fd9cc69529a3f0631ebb8a26efb06d30bfae51d332110f61d08c3e22c0ac61d0edfe21e4a8f02faeee53d21b)))))
(br 87
(br 222
(br 171
(br 201
(pk 7 21 0xf75c89d0f47b3a92df983979fe05626df1a77ce5c4efa9e5e8efb6e6ddda2521e0abf33a2a445825dc77222f3afe10f88b5e43b707116eb6e851092aa702af8176d1e05622c06a649771d4efbf12a4fae24bbe8d1fe4dbf1d68cdfa1e498ebae164db9de6f116a7ff04caa2a9dc2f8117fc54641d6cce7172efce3df38bb5e91adf9290271aa2a05e8bd2fea6353055c555bf1dbbe060f)
(pk 9 27 0x25ea9df46afc18f564eb90f00d03836de46b5dfc978a9bf6251bbe41c29ead564b3c724e5d0251c8b60ca38a05fa77c1514840a2a3396af57153b4ceefa2513a2bf85e0190f6fca3192d53f12bec45f6817964e0e9e5ba8f499564f2f842b688b734ee6e8cc4c89a4d83138565c89f2947024a9279dd0f24f17e3c7644ddfd4e215c85da88bdf830ad92faa13c0f7ee258c60c95d770b3a899fe4b3b8bf8d77c87bd3066597f1511677cbf1272f97b6d73f843d613928bfea156ee3b47c104a032f853bb9adfa98eef5235fc8dd49e843df17dbf550af34938124f43fcc39695695afe56706545ee198d3d4933b4bd4f12a29dcb7a3087be3bf804fe878ee7f355bbebf33a2fa35c496c6e690f3170b3a8177d517a1910a9937498bf8d2990f5699d836d9552f339882f18d9e5cb617f257f00892be499388b29f1428c18512a3dea6bbb9890f77c325f25533ca054e974992c167fa45cbc2fc96bbd306a7279ea7f60cee46f7c813fafc5fbd21fe64cc936eb8a0465eed361bb495299feef9278321e5f8c1f7c9c8d67493bb7e3d5ecbf60cfe43ceeef96e27a309b793a30b47))
(br 201
(br 240
(pk 6 24 0xb6fea644b2f799d4a6dd6a2977296c7acbf7ed33af899f4fcf3033757e3d2d85375ebf205671ddf23b992a85255145b5a9ae069faf955df44c87bcc57a1)
(br 45
(pk 8 25 0x21e2a7f34d5a1709df9313bdcc71a0aa3cfe8dd48c7c517b6dea270e8b74e2df282d466fd4e7b024df069b3be155edc20d38eed6de27235eb95026705a9dcec1854924c7fdf8cb951360c9521e27d7306df82b9527d676a0414b6e55f8ff185e69255ef8b9c7f249cbbd4f3e5318501a9c49323979835e9bf2ba28fed731851292c9cbf3beaa5ff59bf05a441239254159cc1bbf032f3e5ba6ef9887e93d37f86195325e93e73b42ae50183c3fded1bad9ba953180d135397e575f)
(br 162
(pk 7 17 0x3f80e5e43c97d198dc7acf3531b72f2d42b94c1c080621ef5469b73bb6d22e502d4f5cd71ca44c73b9e94c96e2e5c32aafc43d364e5097fba0877ea36d92d267c8ab756c055b7980ab606eb35f8a6dd469f95c43df25fb74ee6dd55f)
(pk 9 29 0x2e56dc4a930531f7d17a041794c951830a993b91d1377d25a5461bc76a3271298e9149cbc195bf50c32edbd3f01bac0bc644aa11bcc6614fdc406190a2dd2bcf5b7d53ad9c5be502afc47d51d8c9e92a0bca60a2556dcabe7f9ea051ea1328d37eb64b4fc2af892f25490192f0a20ecae369a6ea34fc4a50e5b9c577525e0af744dba0350a988da121f2e21f14e760ca62dee8ae81933e542695b2724c9799e535c4fd646ae433422773bd406eb6e8ae8a4df102d6fcc8f6335c9c4a532dcdd7f80dc5ee974946a545597b39e60abf35ce5773f94c530a05e2a29bd4b92c6ff2d0f34f99f2ce06a4f9cc67f8d23487a54c69796caebf1163f9ea2fbcc9693468ecc92a8137e879e6f1ca35b2fcc606e26ffae22c334221ea1ef8df9de22d9c2f92ff988b2b8d7bc9387aef92687913a12fe22c19545ff746baab8be4063fe333c45e0c2709f198824cf3619742676fe22c94e11d4d75f4ba295635260bcce2dd0887f1408b6bf88b738525c5a8be6f6fe5ee56def5019ebd62505e5f8b7c5027cb1b38aa066bbd40bdcbf7143c5f5316c16841e51b))))
(pk 7 23 0x6b7635bf710dd8d48be4573d29b8487afdc9dc7f8d31bb95c6487af278ead488adbdbe523baaa13348e58b747429b15637be9795af94dc93ac2bf697d4eaa9177c664cefa351e62d2eb2dc576e99dbfe728443fbe1992e705bada94d938c6f5910aa9dbad2eb734e6ea5ee10d699c3bdfbbe53479df928dc184a2bb06bf)))
(br 240
(br 165
(pk 9 22 0x11a3203dd4bcb9f3d0ecef420187687a4ccb1dd68eebed3d44ce21e4e0b67742272f95ce3131dd4c41534a8d743ca6efb7ec3499288d23857ce8cd082d2f0e75ca1ef8fe87a499c28ee7a0e907933d7e45a48e780c4e50e98d75377c87851df89a6a74a876bcc78c75b71ab3dca97b0daea3254da153d252859faafe4b683bad4e21fba03029aa267529b3c0a83cdd3b79b3cc8fea179b4f888e4a44c038dc4af44719ef84e534aa1673a772fc5af7496fdc536ef9fc5b058c856ba8cf9191e66775d6190acf7142c85a4a21ed750939eaef9e7ba4aa3ca61ab95864aa089de664f3cf0b49467c678be85767eab285ea15493b8c90f488654cfeef9df4a927af9c8db8ddd74982a35ee00d2cee2d8ee4c4e3aa8fe5f45b56f7cef929e62d43e84d70dd24e2037ebba643b47b9d964b2d9dd247a99ad7d6fd4cf54a82adf9fc95670dd93ddcf41d254ce035f88b1e82b3c27e2328f6592a154bc4aaf99fbf61887f394e287701a9cae92916bb7e6be197e018d7747c95f3c645f2db3d04bf53ed)
(br 171
(pk 7 30 0x13710f8d4bddf41c160d9513d69cb5728b48030429bdf45f750dfda0541d31ddeb3c1da1ef55e40f46ec1819067e0cc4c5a2a493fc6d42a75556a27f46af232932ff98ed0a8d7af1254d71dc7924ff2093b0cb72385b260da3494c1b39a886f0bcabc48796ecf4bbcc06faed7b9fed333a35834ff7e3a8c8764af30aa7efa01f6b7e21eee7f53)
(br 183
(pk 7 17 0x285eed45251a0afeb148d4a887bb9d4f9898ef1e13e0cd451e64499927f42a619509fd7944d464a9dd36928d33928775f416797265c44bbf14c9ba1ec1a6cc1c9a34c5bf18bf84edf90f3bbac578a13929268d6fd83128ca6f47da2d93644e4dea8f659ddbf254697fdf)
(pk 9 29 0xf911cec3a3355c4f5be38de5a8c2a739e60b959f1de24a880c5ba13d5ca2b97f3c8990fd44f40eafc3248e78b6e7c07ba0767e0c81e5baab92a9232ff5018ae4bc17292f7a671eaa25f857a1710a4bcbe9502a7e4a90f75e9891415f69a5c878553f03c150367a6d8302d0a98a1aa97b4b7e5fbad26674fdca4a9281416ddb4265caddaa50874aaf4035445bcf2863da6067b5c22b91c1a0a7a43e8513f94b92a5314c5b0a4abb64d2405197d29837eef6866375b37e879daf5698a8aa663c5b4aeb9f241ed5f8952996e4b33a4a4d86cb252e41d44daefa9fa6ca677eb4f5c453253fcad43d14a1270cc9095a6a377d152a6719d7e5a56aa8aef512a4854ceed6ffac5b16d1433bf758ae43c5abd64cea050303b3f0bcc4a3197acb9eb9e16ddc3795c1406ebed0eaedd70abe9fd4c955f14c14324e05eb7ca3dbf33855db832a8bf9eeb3f94d132fc5f0a7a92839f692dce8f7d3ff11692a307554e2bb4816267f4b97cb64b2549c2d3485ef9836fe2826655470b2638efc5acf2f6d))))
(br 189
(br 180
(pk 8 22 0x1e7bf4694d26efb95245feb9ae76d0a4d0f35d6cdfaafc819d75b0a46e9b2dddf4dcbf468ae92672d10f6fd36efb94f41524ff33c8ff312dc37c68efbf35d0f5f34ca1acb483a2fc94d2879a714d75b2982887b7e5341d17a2af99c532ad097cb749a348799266509bf8d1399ca193016357cdfc937efa216951ebe4f25546b5f062f9e9425facae5e65a8caaf26dc67e0194fd5f2d32fe2621ead453b91b427fa4c78be952f6b90581)
(br 45
(pk 7 23 0x12fdfefddcc8489d46edd7339bfa125e5fa24f4dfadca3c1a4c7f2f8bf7b8d37e97e74a3227af242af6eb94c959b40893d1af5365a2aa5fbf1fe6c5a5f453bf5815e357d246d9696f5cbf4b9aea62ee0c9b31aa1697cc81acea1e46d098e0428a62bb065f3fc87834c1add424bd484e25b4d097fdf)
(br 30
(pk 8 31 0x930af1a4b738367afad2c18ed9bbf86ac5865b817525f8fece499cebe1ae112f929716835ced49e96e5f8aeee60e6c5f6fd2f531dd26ff28d2a6fd1a0a5ff7c913279ad4531696a4125bb0687a4a4f67586970498799da60da2834fed32f56b9cb75197e324b7c92a8990f1297c7ab64e3fd243d9d443fb45744ddc3dbf8ef4e9f8a6c1bd35346397b53f2fc5a53af66cc7ce49e89a6d024af08abdaad7c9fd246ab934d1b9acb16a3dce112226b6535edcd7299e0a0bc1a62be31e2f16c09bb5f229c09bf29b064a9a990f67ffa1da48bb8321e4a894fe4fae29d93c9b9fed25dad25beb84b71df7e06e195a4bd489612619265bdf3bebfa1)
(pk 8 26 0x14a729a5c5b5a988cf6ae45ff577d4f0a36a9b751bcda8870f39f46eac9883a530891dd152c7760d9c71489e90f7983bda89a85df7ae985f0a43cff6fd4253199b92a55193bee864fe62ef92ae2f57dcf37e53251dcb41cc512f591b1e6fdf2d73ae9d2612a1e7cc7881c62d2fc0637a9cb7fa4beb5a93e59cd777299aec19882f29a4c87a34282d46ebb7eaa814b991cb8cb5312fd1a2b99cf51bb7e8f2dc955f24cbe927f60c8789d36814bc5f7cefc252fbe526335433dfdb2a97ead21f424bd5916caec18c70180982af62549a36a9bf43c43ccb9a6fe84533baf8e503da389))))
(br 201
(br 180
(pk 7 28 0x10a982855eabeeb128671b3dc43b85e0bf229bd25a5cfe2fa1e4bc698fcc951461525c4952b9cf1425798c93bbe67464b67f48bbe198d930aece10f798a99d070182b944e2b97e7ce7d082743cdfd0a22524be9346b0cbf15fb43cc2dc25bb497e87e0c32ed17fbf81)
(pk 9 30 0x25e76c0b95ae26675c6e32b910fdd10fcf1838be64a927ea0549a99f2ab42768caf84e4a498f2490f77c057580dcacf9b10fefc99a77e495b409fc838fef97aa749b6f4fc0637ee197b3ea9a69533caa7f3197a1e6fd7e5e4764e552ff9a513f75cb735fdc7f1973b0dfe76be5d60ac1bcc964abbe25458d26ddf8ed4a6ceece24e20148a268d2daaae4e78dd3f019a487f9beaf887be4fe29f6b954621e14bfa188b0ee2b80e84a1dfbb41650bcd26922a4ab0649d1a047f5f8ee5ff58666c5feb9427a1493f94ed3b59e32e7df9bf8bc969325514ceefa056c2dd524e0cc1f7c4a7f453072624fbf2e3fa4efce77f9bf67307032f113299bab90a2bbeeb9271a15d7bd48f44e878579f916370efaf1e6ba557d89173559e2d57297edaf69f8879df5c952e9fe89cdb853f2596ef4abea2526c0c5bf70a689be53f47ebc925fdf0c96f7e4bda6c1a0ec76de1eadf298339f6df11ff1a4bd72e680ca6dd25496dbddf4fc4a9372c09a4f59e27a12aafc5f8c9e894614fddf60d4243e4425efd8350b386f6799dcbd6553d196fdea6775a7ecf02f2a370192abe0f))
(br 171
(pk 9 24 0x2fc4ac6e2415b25ddcc6be7a9339cc9df2721e518ca547fbf983671dd4cf749a051a32ad77cce148d2f98ecea49830a7a43cee536fe9e4125e924bc9c57226be43c29bf8f306a633b0629ba92c6e25b72b9a43cb892bf691a97258bf25e651afc87bd204967a825f5690fd4aab9da41e2b82a0edd25bccd75f9eb522d569c287a299cb777183933d6fd4fefc9e02a4f692af529a3ddf608044a153f924a60a5b018899fe5b99ddc0b8301ea727827dbd00287887b7e2749253f8fe9523e2c45ff04c56a48257760f7e5fd74fd2e5b8664da92fc0a8785f0b1a030578d6fd244ec18bf8a43e080abfef98349a352efe6fc07e0d9caa43dbf0194fb484c1b5c17b3dcd227253f2f94cee43c12df927be4a88b5a053f97e55ed8d2342b9d254a633c90b5dc87bbe3ba0b07bf2110f6b94c957a389)
(pk 8 22 0x226329b33b9da4bedf89c87b0649a35dae6807422bb7e274db068193c7737edf7e752552682978ae4be6da96913937c18ee6a64d0f05b469799d36168a1de6fce2abbe75f622c5d7b94f92df83467685dcff307a924c9a6c53f7efe6fca344d7c4a9b2d97e2d8d23605890a7c9e7b145a4a8eebe9b8c927ee98942827fbdd24be62a649e4a65bd44a09fb511687915daee10eea049346a5583127a96fdba49cdbd4fe92a77123ab2c5a5f19266352be772fc87a85d67f13312c7ff04c2844354c96ef760dbf2ac91898d412d97fdf))))))
(br 165
(pk 0 0 0x0)
(br 222
(br 69
(br 183
(pk 9 34 0xefc512bb58df4f1ddf9776e5b59a948edf8377c9db848639189dd0eeb49264a78e56e5f068aceed275d20353dc5a94dd1e7f65456006b7276245bb129d898d2a7d3512f92fdda89b7ea3716e97d1cc72e0d28c1b791bf2721ef1c476ffacc6865356d0843c9c1646ed0bacbf3757e3469b7502e2eb2f8d4543f76a6ea782c86a702c8f692df9e3bfc92ed5b54559a9c2a0d2d87e627f94c64ee5bb4a366c276fda53650b3a773fc2793df37e6aed2997c952aced979bf2fc4e82bda45c46a393fbe52f671133f96ea782c878c0644c47a74ea677aac5bc9e0b51a9d6dc6100d6c956ed28de5099d4bd646b75c5b677ed409425b911231a7576b7e7745e37a7e8a4a90f6d807f2be9b1fe5e1a606e343df00cd497b754a4bf7e49bf29f757e5717d4aeb1abb4898df05df4dc99f5d65f22c12fd2edd114cc99dcceb313f387f0e6662a7e9b904ec8bf20eacdbaeb057b7da1db38650487bb47f4dd36dd6701bbe92e149e310f531dbb61ce294d7e51a35671f83)
(br 171
(pk 8 31 0x19d82bb45727675374bc8780b4ad69aec5132394da51e4b0e79cb73b9fe60fe9867ff7ce7028951eeb67455b2ad27fbfc68614bcef93c5018d6d3f06473074643259ddfcada501be0fadced23fe1b3a93cb749670e44e61ebf087253bfcb856d9b4dda2bb49dc654bafbf0670aa76980225138177425aa0537e8d2501bb7acefc7979532489dd60b14ede1057b60a5376b758696bf11546fedd3176a5daf2601a268a4010a5315955bf5fb191a6482ce7f9dcdfa1e0575a3c07254a6f54fc655487b0dfcc7ba5b97b93495f)
(pk 8 24 0x6bafc5fa163031285517857eb77c5fdd5b7333e2710ac88d7ab02177fc51ba34969312a5c9544ddf6ebb42ac6aa07234aabeefd28aba5baebf500caac72f92a930a80f4e6bae4953255635cbd5154aa724f814b8cb848d5f17dd7bf2abb9bf7fbbe15e4a4e5e75a0542007da324ef517fba0aa73062a3fcbcbe77693fc53c1f4354a53f8cbb40da1e28780399cbe59d081a26254b8545fc6f553a5eefb7464ac4a82cbe7c98d2a8b1afa5f91a6227044efc8dd25328e4cdfe54d73935f8493ef96e49bbeaa432442b7eb30359dc2d718939dca25bf5b9b6ff6541e59dd26ea9d08dfebbbe9797c72539209e85268d255b)))
(br 201
(pk 9 26 0x5f2d943bf4d8e71ba96dc29a7aeeb1557cd50202c68675e5e2890abf6da9cf3f517e5bdd129e6392ffbe3d4fcbf4d83aeb5389794fbee00f7f131df5b8165fb52aa0a06d0bb53f6e8e5132f896348e50bbec58601b9dd65b15df26a73adf82d36e5068e502354bc9cdffba589b49156e835cef7137ae92e544dba8f7bfe3a98dd65d0942a68a5096deaef95dd615dba9bed40a5f262fc056b3f397e372a7e495353baa4dc3833ccbe49a372a04679b2f34ef735d6cc19a80ddf12a4d2a4d947245feba451372bea28309ed1b7e47357c8f97b4a00fb58da4295497bd79be4c84e7b2e18eaa078ad4b24a3f3349ed72f5738ae6fc35157c5531d715a289fdc2734bb77553dcfdf1d5da8aee28d7c2a8a7d2ba9d839325dbf06e938137ed2f37ba4dd6398f6ff33a48b4fbe31df8acc61d519569e850f)
(br 171
(pk 8 27 0x2d8353c5fd695aa38d312dca3f717f8606eff10f05277095b865f24c1f5d4a5b9af833ec0866b25fa5c6015f8d13f4bc10180e37efc7280eb7dc2bc50adbf7f8c02149c276ffcc4ab06dfd9d8420a55ce8d01eb814ae5360cc193a5de60c9397d0f528bebf24d9887c5d49a95197dbf254a7a1ec37b9fee14715b24a6e71ed86ed60144d14f4ff770cb06925fa7e5b9e90f709fec310ff724a57be28ec256c9238bef48d2b3fc33df61b525b883af60a72e0160cbf52aa9eadac943c15bbf61771df59d851ad4fb9ca8a976197d2b448ad92b09249cc03bf01bc694c953bcbcc03df61a591a2fd1a9e2b3ba092ace2288eb0d68573502a560ddf93)
(pk 8 25 0xe743ceea177d96c1b756cf2037abe4c6b62bbaca115b9ddf4db067749d2942ce287e65c32a1aa3ad9966be1dfbe97b7e4ab9c97b7eb9374aea144c93df8d37f3625ea515ddfa36fd9d1ca04c572e743cdfa84a7af92cff3b90f0d10f6a5556cea6c16df8e55940be49c6750f469bbdf17cadf3ee693106a05f566aaef92a273ec6e0cfa150af428aefb066326c493cbf4a04570279b97f5b859d06a955a677b97c497ba1fa93fceb9309cab12dea7f94d4fa1294beee2558ca3f54d9df9c56a164962ba4d83ef9252f4d99ddf2fa4eda9a9634dbbe77d0fdd1ddb7bbe25512f729b75bf40ab5d7668e28695d652a1e75b777e8d697c8aee73e706bf))))
(br 201
(br 185
(pk 5 17 0xe5c180d665b674ce53b1a4b77d3f12855e65bbdc7293)
(br 127
(pk 8 26 0x11b042a2525974da06f9c98b761bab754f29ef51e52bfc5cafa9de6a79d4ff5503295541d18443d7fe4f7677b4efafc552e9fea7af97fae01d9c752965d4f31c0f77c612d44a0a5f9b74c3bd3cff36a9cbe676bbdd1a645cafa98baf9b324defca0ad87a6213dd0f19ea8eee690f10967f5c36dc5fc024b2aafcb312d187a67be55898ff627bebefcd759a9c2ba944e75822ddb546ef97ec309)
(pk 9 30 0x6344d22826bd52956c3c9afa929d0d6742d9842c12970bfdff08b672ef9bf8d25497bbeaae11db257ecf8a35d6c4aeb67a7eaadd255df0dc395bacc97812dff29afc27559c92ab346e0c5b9ba82c6aa415fc93bbbe8992af952accb7e676efa3d8251a4abbeff1a7cafa0925b9a9f9b44ba1f4a4a9c354e589acd6dddf034e4e760fcc6ff5dfe0372a397702e296e64979ca1672bd44c1ae12559d2596eefe1889c177c1af93fd5507254147230b0d4ab32dfb8c18ae156df2e394880e8d7bb75ae21e612db0e4c6b8ad051bd12e17c98e9744cc60f2277901fae755b753e4a1e6d8ac1bb8416a77598b3bbf25d15dcd7c310f6fc347ddf85725a97f9ee92a624d3a267f96ec375bde94cb227f5866747975c984201e4cd7db2b9132f215bf8d14e5695248ae4ad9af82b2592af54ba9e5e5ba4bdc1639413e4647cefe092abe60fada6253dd83255baa5e50bf8d255a91ca944ab67767)))
(br 189
(pk 9 30 0x15a93bf1948a045a8a3925b9c1a255b71a16e9d1894c1851babf1318397a45ca5629ddb1acf75a082ada895135f8a3c1938beee56a986ff1a0a9c37e791397aa8d47b28cb42fd1852b628ae72e0c4f24641aeab43c44d7dda5baccb65fb9c82b37abb4ae0d55299dce7671940b07a904ee54b97e4ae0c97acf7f361c81b913a315a375f40c9849fa87a35fe226259798b52eb1c97e8aeab46a4c67be06e187789996052bbd64c936943c8dd8d27df2dc970902ba805938990f0329d273beff31b394fda16a5ddf417a97e15d3187df3d06f594f77c06adb30845fd9be4ce772dd5aa329c0d132cdd6e5667a65d0ccbb877e49b4b0cb717c254e845f32a350752f068aea7f517da8fc89c0689a0536eb3c4b94947ba65197dd625ed13fed5f843f3313f532d1bdce12e9a26bc8652a47b175c120b7ee501895ea6239255b7b0643c8203c4c6f69a052f1e9ae337fc22fa2616848cb84bf14ead08b6eb5ca44f4be557cae8d433d56930670e263936d7e5696894ad43c63325f834f537ce2b95bbaee01bd68954d4f3fca973b8489a5e357c9e97f0d467695d2615ddb1a48cd95a879da539217f746a7553cbf3150bb4649ce5c185d7)
(br 171
(pk 8 23 0x51efc2cc5ee8d0164af96ec335f061e8528d0f6fcb776a2d709028da799d6feccff23583ef9ae7fa45a3c72e176b7e82a32f992b54f2f96eee494a904be89b3a4b52a5c5f8d3d77e5b9bff71370a052b92a4be0ca641d277e0022b42afcc18ea255193959f36fd0f245a482855fe56a484f83ef983b31bfd72fbbd84276742d8d8a2f814bf77cbe2bc690f20e43c9dc237fae2b0556b84be8d921397e09e4ebb07a90ae6bafbb887b06254fde7da6fdfe0ab7ece97cbf25b853777c4f862fadcc1d9909bf3072f169e9dd9c898a63c75f0aaac18b5df93)
(pk 9 30 0xa577c5fcda05056670add9d37eff1ffa90aebe50942574193122be979256b7e5f2dddf50a4d0f33aad44d2f40a6cce50c9b7eee0ea43d6e89a5ca60da110f5997e5bdf92a12a7edfbe47b4afa1b5ed2dacd6dd8c953383792812a8062b1a7cbb4641a5c4efc87cbc91236e251350b7ea7835ee492b29af97913b94dfadc5fc97c94ca34aa5ca36fd7ceffb92f77d42879df1e4998a1efb7eff6ea1e2d2d99f4fdeac6b0acca6ef92793fdf4ce0dd4aaa324df7eb6e812dc959b17c1acea2a95029b3fcce15cea7f8cbbecea6d542bbf73bb80df2df52f15d1aca9ddce7cafa0537266fc976fd0f25497c694df293c1b12755887afbeacd4f70be4b66fe859d28ce6709692a6a4722b5d31479130d0b5df9302c9531ad3fca16716fa5ce979669383409bf4b8acb73bf427fafc3282f5352beed6ea5e7ae98d065378d18e2792a5599fe773396e939b21)))))))))))
(br 165
(br 139
(br 125
(br 115
(pk 7 29 0x174d94d04cb897eb9075a60b968c2cb7fcf5ef21d6864284d53038be42194da080e0b399fc0b01bd4ff5680e1f9fc612fb897edbfa01b3f647dff8f89426af9adea077ddba0a1f4dae45f03884724b3b39e5e77b11fe94055d0a42cee9b2f87cc7b4a576b6c3f7fcc417a3219fced2527)
(br 109
(pk 8 18 0x23d0d3a084b46459b3882f684e65722da0774d929170b57c17052b4b46a412923817b4dd7caf9d84a95c5bdd712b0b4f50a32536eae4529a05f527fbf89791e284de84528b95ad169ff5322e5ee88857fca6ad6de32e2cb17cb59e29fa3fab505145716c88645be7de0ac295a52c40a7a91dc5b6d31c7d4b60376b4e6f422946e252854c2d7ac897cdb323e12de795e7)
(br 103
(pk 7 23 0x1df5b420ea22d02fb5e5b63576ee9d4bf3b4ae3742a69b4520ae85dca7af82bcb69a0e4315c2bc4ca35f7aa941464294a8c5b46a76afe29f47152d095c525f46e6b77988f8dd3ec4c436a684368179bbd36ad1dca429ed2545c1f04d37df14720956b3a4b4ddf5b6176e97e89938f3a794bcc416c26a525)
(br 93
(pk 7 16 0x17e168cd923fd0145c9af5ad32e7568b45714a37298f93615fd4fa17bcad0cf687e0ea8c52ef6b3bd5ac4db2705c961f988ac52fae78a18e4e3087c52ad4105089db9692fa9898e191f36cae05c51bcea25144ad872164b3bcc88da9428143e15fbd1c0dc13e939ffcb0da8e6825b4256bbc2ea377)
(pk 9 33 0x22a12851c910291d05790768447533b86f2935bcc29798af780bef2d2847f96bccd7a93757cca9a97e50fda92c11451dd7deaa5798b4ef0a655ce9753d4603a952f79bb4c9de15afb58caa58b5f6ad948bcd962b3fddefb3ccef4fa14d12ecea9ef3ff8b504cabba6c4ddea970a57358947c50a9d6c17ea4a96c84c33c8376de033b87d279225701c5282f9ef40b3ce7f3286945085becb4ffcbc5f6b658d4bf3e5badb12a5c9c5ff6882615d3bb44ba332b3677bb922be1bc4edd5e4be77fb53bc373e5acc2767fced2b8dd4725caf3738c13ecb4ee4ddbabf353ce271dabf7a8f5548ef7746c9b82d9e6a28e0948a9285dfac82531fe14ee059b7d4dd350752f29d5f89ef20491d4f0589dac4b44f2c3205f78bfdd4517f1302e5eed0b47cff40cd8b995204641b8b8bf15c5a3e0b8f205fa2eec99510b346526264f2a33b11c6504cdbc5246c76af32d9e38376ca9e05039dc97427985a6c25192739)))))
(br 127
(br 75
(pk 7 21 0x2e9da8fa8d804f33914c34ffec8a91706d961fa8c14067a5184bcd7b7c8e5f4420ddd0b946250b8c9483e26d6bb77d53d793b884ea6a2522a45c4afe0bd395a1f2b4f1c2d22ddf798370ba9d2d7f9bf512768a43)
(br 116
(pk 8 30 0xeb6578be41476d92fa94b716465617795b231b508d9b7ad8da8ceea45946ad6a2fa5312b6476ef157e65695a5219ddfb0ca96eb67ce7a08968c65f61752b8849badb8f2b4f30872a5b0bb65dfbaa57141c0706f7e018a44df75f74656b68ec9a2df651f960790bffcea2565d64291b45d8984de6d926a44bbc76c02916090d3bcf40775a5db203147957cad8595a0bbb8bcd1adc3e0b997d03fff0d07e999d67736a2dec214ba99d8f19d8f4714eb682ff428151e163d4880d96cf410fc9a56bb9897985dc7bc4afe2b78b6c1a47a72af3c735596e53ba95ed52255565b52b3aefa458a928c2c2ee2657bebdaa45a4446d4a120856fe66240ac4b46eed9469aeb67b88b54f23f2c48f6c9af567b887e83a6149d9615182d2e4a16824296132a7f7)
(pk 8 28 0x43a38211686c2c899ab2fc710f6464f46742c3bd4b654f798badcc42dcefe843bf02f467521a38236ce8ba2b7e0ba19d5ba0b7f084371145c4b791fccb1485b4f53a2eddef9a912e8c1ba2a6dd796fddf7bbcca7491858bb3bb60a584d9986f7f3b7adead914c7f6ff46cea291b796dd76d194ecf8ff4f02c514fd45d6eee058372a580483674fe47258ec521fca82bbad96b74d1fda9fb1fc521a8f07c5b8b43cf9a4f4888d82f9d3fe72a741b8614b375168965491c4c236ce1e6a4ae15eaac5d29146b77fc7b5337f478fe074beb4655fcf53f8ae2d65bb988ffbfa3bef782a4d4e54a697ad773122923b2df6620ca39dcc7674a9177d05b648737)))
(br 115
(pk 9 27 0x7685286cb16a3dce05f74bccf6a45561539d7c53ef12a263533fdcbf2e9ee3e7f01abf2f037b47529b2dce2d06bfe7ff3dde89a18b9da36a1a4f7bbd5968f4bdce0712ddac54a3d4b60bc0850cfda443e197ca097e760367b88a64ab8c786dcf5db14c0d6a27bba913766d2f3167f68a7ed0e886da77a94b41953293bc3ef74885648f6c25467f5f03a4bf46229cec5ff68c805f68bbd9b3f87e75654d9ff93904184539549ed94088406910c2076de7f23f3c5a43ef0f8d4efa5086a6ef7d4148c611a80e0a67b599e82e20d53c2a0dcda9149e4377faa044129054de026ff9ac159ef51846a898b86a427d1f1ddfd4a6441c444f2f13415baeb0ab6d057fb6ff820783af56e89d96ffa8cfe7714cac7a6098a6bf0a47c5fcbcdd309cd0385fd3a422997e1f01dea27fc70cdc9dff4cf355f052647bba7f17dac9b271757e6e8507ddd97db5a48c28c641eb9110f54f742ce73512db4dd0890d4c2153e4649ab93d65ea41725d64560f82dbafe18417213193c30938166d1da891ab65ce270ab6f49e258881c7a87db6620377f3bb5ff017da269910ee8d44e7abfbf)
(pk 9 34 0x7fc479cdf45cc491ed92c1d4502bde07a5d9e625bae4576dcd835da251b67f29894caf9b00fd3e949893ec9e2d16e79cdb52bc9fc9cefa58fa76affa2a39520b5e4a60a2d20cfaed02e2ea427dd2e922a74db89ffef1f1364edd1d8292e8f9af36792a251e86cb61df7d028384ff464f3f529ee4ffee8297c17834a6b73fe5bb6cae0ceebec787f7d8b2a334f3c3e0782f06a3db6b92994988b87ca09987992bf7051fbfca94c57b8f538b5ce0a754d115fc5a93cbf2e94f0b7db3d4a7531367e9b3ce5ba18dd29a9d2f1fc7d1d793a8289507107dc9cda2d1a63e0aca3f367859230a6230a5efa0e895dbee059d9ea6a45c609989d4954b05e2e1302de64d93a5e30b2d72a315c5afb2783ebfde795f715d726d1d87c0e7d0bbc73dc3e679dbb414d47f9497e36f0789f6433c5db3eefa0bc1aed453a98a949a53055b9ff1520a1d69363aaddac7fb75dc4239))))
(br 127
(br 140
(br 155
(pk 8 29 0x364a567c94bd680dcd6192da68acf1ccb30d714ba69f4a593f8e15fb9d686364295b66c353c16970dc2fc63c6ecb0d2e0bbc97946ad8c51e4323e8c4bfac37b82e46678b9c4a35b1b24256b3671a6f506d725b3b43aeb47a28ed47b205b341803a547f78f505da6cf5a8f1f0835b7297e2b01a454aa775b09bbd9f02bb49c477129d1f77af29b91ecf8d5998e5b2a41a67b3e1fa2b2cad177723d5a1f7f04366ef5f)
(br 83
(br 96
(pk 6 19 0x222e8c7649adb511c8a5a6770ee7fabddadd3391b6782f4e2b64d4e0b698a51bb759fb60d0a4efcd6fcefa197c2fc0cfe0d0590e3c6753a0b8906fb0fdcacf2a4527ab7)
(pk 9 33 0xb62e5b5690c560da94bf3d46e4703dea062d90bec0bae6af7a91c565fc98b7bf1ef99274e26f589a26a4f335edeadbcbf5c9eb9af31854f059e16d340702c5ce53f96bbe5f8cfbd3d4ec2139294149dd71491bb8061840b987d49ab610b8e34cc39edbc17861f3f922bdcf33b5f3bf1e3fe4d1d81485f43f1ffe486b62df7d84cbf0860e81a9d1ef95ede65a5f34ddc17136b596fb7bbea3c15e91e07dd006dd7aa9cede6054d6dee697d9e6010390e44057f45489062b2381b3da53b94ab703a5b82454301c9be7f681d2d803919ea1b79ae4da2eb08b69a47db72191fbf539daee5879a03f102999c176bd492b64121238b7c421b0b3dee41cf5cd2f8ac2b01e4cee8b29a3f80f4e53a2c9275acf71246ed53ae243a05fc97ef35b77345c037c97f7e05c2a1ed8e5a523f75da76f13d76cf50acf2f8c417058565513138375b23c562d71268ad2b0aed19c3713bed1408bf7032345615d5f26497ba9c12176fddf5331d9df8f15647c68151b13bc9c414e20bea71eb7297d9eb723439854db99c2bd7949a4f44c0b9b979a66751587e3b10cf98aed3a82be90a3e8c8f77d9))
(pk 9 26 0x1de47bed46ef79b941b7bec9e6fe53b65de86478cf5affbdc86d48a4931a44ddd22c8d7f007f29a4dc9c0bf48ffb00fbde66a5164c5cfa8f32f2a763d4783584c93f5ff048efc908391a8ddf06eb69120948aceb586564ffd6adcfb02eb7f27df7d66762b4423df992d4522494704acc03f3ef06d42b09b4d4689bcd151ee504b0df60b2ddfc2b428b95b151fee0fff2db00e3d1a822a3c403ed30f3a9345b0af443952344de34b7ad770ec3b5b5f7348d3fbee4d523df2a0a72b5a8f7340acf8ed260702ea7c699d9502db732a076a2d320cb761beb9a3b3b8f9b6a54d24f7bb4da5e40cad5f8c205968450566141a10ab4a7fb8e6280a3e82cf16be4536dc7bb9406154acf4116bcd7910b4c49ad8a1706e6677bd5df365d41b06acc0d90bcda90fcbf410fb39f4ce935e47365884922e765b5109b23e471d5348dc0d7915a167656afc1af78d015ea4d45ee27ac8aceb419e6edfbb5a68b5af753ae2a71ca268d7981b0c031f0ec15142ff5e91a394ddf5148a8ec35e41aff90ca5419322f79268d1ffb478394746a3ccf87e1f6598ea75dc4bbb95af526be3d0b87c7a67c431a71937f2b)))
(br 136
(br 115
(pk 7 26 0xa44b5c4baa6822cb6290c3de26fdaa8eb4dfb12076a75a1a76a6fc1a1b12c1a3f041fbfd172e946ad599745abc85d27f614a8e4f0ba29ad3742d4676a398361fc932a173902cbf2128d663a92d75a9430a7cbad2b54e09f4254362087747c1f14ca90d7ca8c962d77)
(pk 9 28 0x1f7c4adde257ad92682a3c141b0fc76fb2483061ad772b7cc93665bbec0bada3d46b38d0fee8ee1a2f81b3b828bef4bf1e42b297d9b23e6cc99661ada0b934565a2b7bd1c922946966da320a2d039a93ed1938cb925bbe835151e5f2eacc5a270ffb8178d02e4c2b7cee9953ba696e77939f4b75f0691c3efe3a8664f0c7a29d5a0bbae3de2d36b2cf96ea69fc4d8d0fb9a1dd357c5be1bec052f81e4cef194153c8f4287c2d4d24c9b9a49948cb54452562ded95b222d92b0df62ea90ffde01db505662d7b806f50c7f19614568a430e724b45f76e39c10f8925afb3fcdc379d506e45f4914c783a057d7dab486ff87d4c0a4a6d894360a5062ca3d61074d930bb85a7f1f5ea340dd90af95c4a9e45b1f3bae41d81f98bf498372fbcda95e5ee1eddcfe01856a29bba0cbd2fdba2dc33640ed197df609753ee075fc9b7dd4dc9d2c5cab78834960dacca512b8c924dfc7f07f8bb85b93f72f87f25ef09cf4c8bf1b2f))
(br 145
(br 209
(pk 6 25 0x16e43a55bb7e0d36b3dc52c728fd90069707191846fd2edbb5231fb1740e638c65cd913afc548f9fe293b82eaa59d4b81d245d4b03d4485b8601d89976dc4b5b7dd3b96e29ad)
(br 161
(pk 4 12 0xb4f5046119715b73b89ab68a2552bc07)
(pk 9 32 0x86a73a836ff0fca30b90acd4f068e43b92d9128e6b749e8a43364360bf2a3cc56c8e21e18b32b2a41b6d11c67d6edb88fdd4119716190d72d90e7d96ff2b338ed14da4d12bd0145c9c549feee3eada3ca7954c694f3ffb60ef6d52ffa950d99adb8355a9148c76a578e56141d66ef194ba9c28a9625c9524a3d8f364159e32eb4dd1e36aee468f91c92cb2b61ae877977640e8fa3525ba565b0384d77ab446c8641323479069089c1b3bada807cac36a2477f23ccb09c26d5eb6b70869c439b9e74480e973cdc51ce2bf09fe8e51e3feb69762168f8f3f57710f3c62d316e3c1a1f8dd91e8735b1daf2db4b83417ad619579b5bf2fc1b0491d1acf714ba9cea8f0b7b6af55e4ea0f19cec1afa23d69cacfc3d92347cc3568e6dd75a3d340c47b7e1f2db6c0f0353ae2584cee4d1901dfcf51756e211c8f6352e2351e5bb246b69b22bd44806bf068730690c652e9b938b7108cd3c1ffd16f14d92deb43b10b1929669a9d66e5139879e69b6ee48d0e84fea63861edb8ec974d3270fbbcf53b36e9e7f818f552085c4c767ec9e9c4e63947952ef469fecf88d3fc0f74d36e91e75546c559740df51436c5195c9534f6191eff4dfb)))
(br 134
(pk 9 28 0x29d6e1f53d2e0396b944b6b96c5cabc1e437791c08af6912cd7c91d93b966b7778b759f296a2f4d1357e7b85a154ac700614360b69a03c0dcd4b9697e53ffc86fbd31ae1403d2e4d2dabc556a7826bb650517bbdb781e0b764bf2dd348667de80b599de490cc51797f140a9248eb96c5fbded3642d4b7b90c4b914114e9a26fdeb96d4a0de79f494656b4d565b495ec614ba9c4aed0b40c5be742d63b7e47364c7364b6441b5282dd97a538df0517ed94fea6a49216620da2987f5b7897260d1cbdcad728b96e47218ad2d3d2fffc93ef4bcc8f52639a7a9adbd22931e8bbb75c072dbcc4a5b99f290b43bd68a56c1b1ddebcc472ab1ffda56d3b6c77faa0c7a641a0f7b47a65178854f5a0a1fc916c3f097b2eefab702b32f7ec7fb641b2dc2b92212dd991e0712cf525eaff8574e8f20c650c4b1fe2ffed86fb50e247b25a9e76e775a058779593c0a1160ac030a162e05599081a3f01e59818cae2496190592fd25b7c7865dcb343d7134a7bfcb65d7d88454818366cbed6e431fdd)
(pk 9 27 0x247b66cc78cb4d77758c73bf64b73f806b6f341e2108743e3b8978b88afe9a0b80e0d95f11ff946cfff3c7ad7111c764b64232ab74601bd49b722daf8ec5cad9e97e09b2f9b37985f4d0b993948f5f1f6d3cc7bb24a12fe464a30b3edfdae6c92b8acc9c074a7f7d7d87c0748cd9b307df75c5b4b0446f598ac07548b72390df7ca1dbd16e7f398eeb3529ebadcf3b795b793e4378187e3b04fa74aeb5e66e16639a6e37ae43fa32ee992fe601d39ae36e3dbec78f5660935f642e970361e4a94b9e9fc860dd0044cd6c094b16c9c1fa700f6f367cf6c00dfd6d9f18ed7e68bdedacd25cf2d73e4de01c78064d36b5dca03b33111e7b6f426edc9e475f134eead2585fdb69bd327c80cfb7a03ab247159fdf48f431a6b75d2ff780d108ceb80e4779a49ff432dc5f7f11c563ffbdae977a194bd440fe983fb6ed7593451aa4969b87cec8e6c959b3660f81c25c0e6ef43b0f9df5c861ddd)))))
(br 145
(pk 6 26 0xc218a58291a6297d9493e9dbacea0bffd2dcd52acc17356712eb46dc972a5cc23d7702a19f5fd1e0ae96c3359b44ee78abf25472325b77b7ef7)
(br 115
(br 137
(pk 9 26 0x14a6eab46b950f273d184430eebfe4d0b4b33308902d527686e2b72b96656b2568a95ada1a87606dd2687db25b7d197cc699fa91ec90d51a1f197c817ba62407565a949258480b216c9e94696625a97cbbf0cdd9b3e5c41ffa0d44d725ee4b9c659e5302e5e4de18b8cfbad9eef04b0c6a237754eb9a97b88bc9e23db6cf3152bbcf5136181be44afe00c3f53934ffba1f6c80e01d29d4ba52dc94bce44e5ec33e54acf9bb36e68c82f279ce6d49ed935e500756ad895d64982b35c8849aef0fb64f9ed3fb3c919345b03128543e21a51df882f8672f3464ac77a99fc7f87feea692c3ea791e91977fe750370b49e05b5159f382e216dc13205f76e473a9b3c17c341659fddcd442e26eda096c17b3fe429acf74a777ed0ca0c4cf97784439fd310f80ecf4147ae43a6183e92539dd6b641af57c750d676ffb3cba42cb6a5f5c5361db11a9ad31253fa4f27)
(br 112
(pk 6 17 0x6db4c0a4a82d483a398a5219b02dfc25978ef437a05a5ed4b9dc4fe822e12b1073629237a8c616ea95f2034a8c97d9eed)
(br 151
(pk 6 20 0x2f9ad662fc153479074c6dbda042bdd1abe4536ef78ad4153a51de7fa4f746a821424a47b5cd40b654aa6dd151349b1744cfe1bf6d666b65414865a6e9de8c69eedc9de3e69f1)
(br 136
(pk 6 21 0xed350239b2d222d0be2efa814da371345a06a626fc81da514c2f2201d31ec129c2be8edde9b59ab5a6a6cab6f03d02ff8a5726486195c83a6d52cbc53db36cd4ade23d25)
(br 82
(pk 5 15 0x39c3ccb74069b53c86494bc5c52d934fe57952be83a25)
(br 62
(pk 7 23 0x8f2d16a0d6b3d1e079e80c86ed6c8ad0ab6769a86544a4f05e3980dde0e81e097fd26be134ef5f6cd6a6c8652479747e19620521beceb544a2f06d1e9acaf07406436ca952a1692a9867e5c43372e7)
(pk 9 33 0xb7d136b5deff8160f34e9c14adb312a4203531373ce50e926213d4ded894ee2547e01ec8268d37da9f5a952b645de7f967362132d9019f726a61f9d8cf12a4f6db8a45ca036c85cf45330ae54f5aba8d024f720bbf9d2605874ba2e771cd67a9d0aff1c4d82f54894483482a74f76b1702eccfb7f9525990856fbfc73273fd53ad46be57c0341a50a6e70fd1a777d99351ee29958d632a610cfda9e5d3b867954cb5f6b44acd9f7960a8d0fc4a0b9ac900b35f3997782b8b2e5e5682dad1854e916ef35ea0b82a0f4d8aadea9505e8933ed902e916ea9c06cf7aa4a9bbd1a61b5986eeb305cdb26b0c7665b2775980e97be80f197fcff01bbd4480fdd2b12bb783b5abe26b3d2536d901fa7f22ce5f7925f4a2519e2b34c56a66406d93525fc63c19084354c769b5983affa945fef7cb88941588be77959ee6bda3e9fe05517a9c12110680e934d06d9e7741366495bdabe56aea04dda5134dbc0d265f14f788bdeb5a7f850347ea63bc5d8a6d6c47994bc7ccf12a6c1d52835b6d37f1dc4d25ea66453d4988b623c5c7b61bffbcfe4db3cb4291f43)))))))
(pk 9 34 0x35192543e47a267705a310a8f8d3ba9dc5147b1324cc90c624e12859a9b6e39e0ba352a09e265f9780693489e99c2a0e89df24d453ba5fda38cbfbdfc324695df34a0576adce3b20d491d839935d71acaf03da6091c8de82cf53bfe0b99d249ab33ddd02a95e6d33d1bd059ea70fbf9ff2460341268ee35362fbb856f5276c03e24326cfe4e06d049a1cbbc4cb898f26cfe8d09e4accee6769bad1e6b1ccb71c9e82c576bbd7e3b45ce6fa4a97cd41d16a2a3cae7a0b4bc8a9a7735b2a2f9de267fbf85a4e3d9b49e437796e3b6c835256c1701d12a99af262db12b154ae70fc9cbcceed15c2d5f09cfe5d7cb2aa79ff82f1e71d912bde3b49e43f70e4ada56dbfe2901d02f3678d4be5b16bbc654c7c8445741d1a2701de689b4cf5c5b677eeb098f4cb978be962fad8ae9aa50ca3c1d76835134bc7c27433759f12bf8ec42e6b65246bbf)))))
(br 171
(br 139
(br 87
(br 125
(pk 8 32 0x1affe257bbadbb9e7fc9c0d8b719098284ab1b3b76e144cb6f37baa9b4ff06cec03614246d456274eac69164310b2de627fa3e99810240593b066d408c92b5b14b896deca9713c2274a742670c8d55e6f75f1a7833bf7946dad31bd7b711f6bb5239bdc4e2ba3765badba055f9ff5d093e2fffd686bad3b1ac577502fd01b1fc656b5c86d1b7b9286b278a6e87ddfb46d92e3e81faf376895143cab4eefe7091477b5f6b193865ef832b4aeb92b79dba8e019fd7b3b5b4ed32eb08a04773feea08b572522fa9cdd60c2c0348fbd449dc89bf9ce0b290b57e433cd74e68b5da6b1f3dd83471fdae1f81531e6e721b676d143eb9717d0cbbb758d5415dfdf)
(pk 9 34 0x3fca6f305836ceed8ec14f57b058362b6754ea3c4e246ff06d55460bf72fb5247c1856ce94a28ff799681f3f91fdd1eaaa3696fdf68ae2d4ab2cef78fedfbdd89de15fba45a0e0db9a290af7e5f5d96c7f86ebdb6559456a65c14dfef3678c69d7f2107cfec18494615fb857e67f02cb7a578f35be7516476dfd69eaf32f94ca905e72052ca7f685a5ba184737e9191d4d790b6297d4e82d3721a5c120dbbd5a4b8b42a3f063b6b1b7eefbdf0b59ea713b2f84c180c7f56825bf29edf8a5ee3e0fd1bbdc212b5f6817790f6b4edce8f0522bb9dbb1e623989612412106d8340b642590efcc19c897ee7f1bf8f6efd1c3a65befcf1efff654fba320d793dcec122749fe307fe895233fbfcef2f96a255e5ce8175bd4cbad359fee6853dc91f7af62d564412de6bb5071de06f4c1ed87b05b2521981129077e21b59fd4f5c5338895372a4d5689992465566fc9d226178e5554656b7eeb298a597da8a6fdaddf694bbccb777))
(br 69
(br 101
(pk 6 18 0x5f915dbc2184e40015caf8392717e460d8482784d60acea8dbaf31c91b0bf2737f72dd5583815eeafb8aab3a0ddb4b948ddf3218486018594864b64845761f)
(br 91
(pk 1 0 0x19d)
(br 125
(pk 7 21 0x127521c3f58f793732ed352d63b4aa26dd77c39b176bfebc9062b054b226125d3b9da4377d1846c1643529f432e3b85dbb2c7b51a959e2769817b4efdefe51a0524c45677a1eb9de92307f4766b490a325d73b5c52be14dfc05f567a373592dcf46bc894ee3b2eb5c7ca525bbddf1587df5462960de776076d60b05e177ceafa1f7fce162a347)
(pk 9 27 0x28ddf432e9dc140f51b3c72750fc94a6ef3b82b58ad1e1684e55b654e16f79df46cf3efb4bf3bd6803db76b104e29a3d5a16a794fef9df842b95efcdd13fdd53b7eced68529662275f9205f6d92d979bfece98b7502cf18f7b7f5a5649c8653c1aedce70b191789cbeff9ffed0b5fe2485ddad1feee70dd82da31cf9cbb3743f931e35aecef9e0fd2c435d8ab3960ca509ded7f3bc158892962fe946be13bbb58331df9279833d8b4fea7ae2e9960b3a80dcedbeb496a78efdac18162602f841572dd16a9857006be1699679dc5729ddfc25f99fb252efeb47b37e962eb77b648edf84ead497e76fd92dce7224c78fc52effbe4941271adda29057fdcec1b10e5fe7670aed46a78d7da06e166fd89dbba7f8b452efa5de621e0ca63e3744e826e995c988a457769babf0c969c3df2453bbcef0a8f15cbf76a46fe1c9db6486d4e0c2916b758d837ff3c06cad230b0c8fab2e7fa20a8c2b852faa97e3270b649cc26a313ab427db2d0a5bfef95aef24491fe0dce6b8a6fdb26fc72a796cb3c6785ba77939c5b3f62fbfc6dd1fd1bb24dfb06faf3409bd5977e465d5db9c3ead47))))
(br 93
(pk 9 28 0x96a5674d61746f3ac96ea376a253478a6ec5a28e493936fa4d1bf73be27031242c51e8259e1f7708b07c5714b75ce0fddc06faa31689c12ac8ae5f6453cba8a1f238276411b9256d2f705b3aacbcc5aa3139b2d64bf3e07c164715da52fda8a271135f066baecc8d6fe1cab6c197edd739dde1edbc222d02e9e92d73f822d6cbad0ac7f16ccd692e5c2b7528e7e022e4f4b82ddf273b62c98116079acee00e4f9f15845cecebcd5925b07bf1fdda6559dd705b481649afc276be91c16d2e2275a6640b2fe29ce8ad60897e53bb32d149c6231d777da62751815aca7a6efe49b5f064503679c2935324e908b0ac937f6b8fb7e02f2cc59ed21f3f979dd2989fdc6585b5e3c6d69499fddc0b01e537201fa298ffeb1412cb385ad1e7724e93eeb80be5709ad5921373b06cedd9248a16e1f728dc3bf3fea793ce27bc0b451392de65fb84ee02c51294dff35b3aac9dc961166905efc64feb7)
(br 103
(pk 7 29 0x60d4d5a0bde29d399f00277ad9deed5a4d486c8e560dc77c99850277c1cad7aaa307de53d71dff4cb931b541c77e0f5c1b551dff54eb2dd6cfa3695f0298fb1c9b2c8e5649ed9264a15ba98cf6eb69ed4524ddad677f7c93090ad6e49fb822cee27)
(br 137
(pk 7 26 0x1a4ecd62e8ad1d1e15c3b29e947f0bdc692b185e68acabdfcf9c24e15a58ee70a3cef3a0edb7bf24927da49d9a7dc7b9df39ddfe7bb48f88fc1eb9833b185ce2ba2f2d48e7fb64ac51ddeb86dd73215dc8779d40923efa9493e66915dafc215f10ad7e47bb89c1175a11)
(br 75
(pk 9 38 0x17f261c9a7e975ee61369ad92c18b40af53a25cb52bd4bf0482bce415da5f51a94f46104f2b77a8739d0dea96b839c67ace952f3018cc4c5b243f29fd24be907f62dc2ccbf73533753c968f3173896d669e13b7773de4cfa51be95de6f7113929302adee947a491948169c92ea6e8b7807b4692fd4a2bdeaf36bb75db3f12776c7ce2d0e50af53d29d7e48445a5fb5d1e62da51a7e70e01058b56e053d4998f75d678e4fc2f6c8b5a63dedc1891ee9bbdf73a95e65ba0b0664c19b4935d14b48b4324a16f998b58c7768f3d768b5bad353c894673c3951b9d7949bbd68c439adc3c8721232ca92c55b06ffb9dee759cf96c18cd69ad1ed314ec9260d041dbb465c5ebd4a797dc2cb0b24c191b7fc92334a5f91626473139b9f5a24c8c6f6b22a99c260eb40653fa24d1b2cbf01b8a95f65f76be87ec19894f5c916e31e11f475aa7bb87728dd4147b7d01c9d3de061e0f6a2dd5e536efb6781588b7ffad3b87e02c45befe94fbce1518674bdddf499d8bfe64920ff5eead5bbfc518ec4add3feb45a148b6946d5ff1763dce4733d3717dffee49f9815ae6b77ddeaca3d88c0326c1fd298e43b7d5b8d7ad770f7c251e91f)
(pk 8 27 0x3e99d27555a2a9ea35fce825b2aab0e2464ea54c7946ce9d5c3a4c4d970c53bd46e12703b0bc3f64a05591178470f593b3a13ae8d796e77ba8e4c4182d47804d90d61672ee98a8d9e70beb2def05e726d27b5a3fdf5ce7a5fa9d02f06c02fb53d02ac83735a4f9f1de6f75974d6933849d5aa379bcfb06f7d49154a62f3ef845e52ac9efb9eef5ef6ea94a6601628f358372fcbad23e0484f83453583b0b1ac9df464ba5f79f675ef25df5b88a33add1493bf5f66d2e9d65d3ec9f65e7e4b9d02ffab2ef87d5a7277cbb769aced0b1cc1bb3df653f087c5d9df9f1993184be53c924e93dd6e4913bdc5736d54b)))))))
(br 151
(br 133
(pk 9 22 0xd62eeb01be99fec76efddebe09679a75a1f1c9468169897af8577df647006735502ee9add6bc87d9dfc710fe73034fd9ca60a05d6f97142d6915bbe477dc78ff7d9d9daeb67b8a3c72037d0556aed0c7782aa5a6fb2f91d594bd6d44ea5db2e7058ec724e05c8eefffcc41735850fb9cdfa98ce76ba6668a6b17db2dfb4d15dae2d4acc82766bdb778e482b345556da9b759e6e89deb3bc2c924f048adce3b2faecedc30591d240a7f1391c56bb1dbbe8b5b260b82f96752b21f03498b8e66e46f7924f9c1f73b5926766fd4ea9eb97165847ec175bbac9feea48dfbb45d2f1d8274ca76fd740bffd7908988c6b2cf46eeb1db4d254ceb4a32fb7e395697524ead35336ec7847a05a69f9d55a5f8ddda0a2fab72d9e2e2fadccb3b24dae287fc7eda952e746eeb699475a3b45711ca4b2d1edd555a5e2b478d)
(br 137
(pk 8 24 0x10671b33d385dcdba338b6417975a898ed3139eb9a9fb84b5ef807b4c6fd901c77b913a94a7db2f96ae19796605fbe83c4073d1bc159fae4e1270336f3ccf2092b58e1d20353155ad07acaa9fb335301b5270c97d1298c102ed79e35d199f1e10b6c22b080eef315e5249192bed999e6f248210336a9c6fdb6c86cb315f11744eb3ddc13ad683d665acd9e97d6eb91e6b6a5f44a3e6b8d325dc10e92ac975a9e4d24a4313aef48cc515e6156b0556e2b61ab43fda1ad2d041addf4dd2e42fa968f5691f6cee8a2579f0f8422b36836770facddf04e18803df41758ead6274cfc333d2e1f7d35c79daee4b8a81b253bf722e6b91f73247ff6c92cf79a5c568bc3eb936cde5f408b8235a41d751bacee578d)
(pk 9 33 0x4b856ba9d5a573fd240bba8a9f8cbd735e26dddb129c2ad0a17185a897546e2a7802eb6ebed3f69894873715b37772ee3c2bb3cda0da04876600caed32b42975f6254ffbc4fc1422aae6afaec43b323a2a98a7173764dac248567b5126edddb7dbe896ea75c546e6b693fc568f71a7ef936e0a7745670e60add7121adc17717a1ad266b851735f0df514f4b7ed0ee2e437d9c8be0fcc64d4e8a56824a7130dd532da1f79dcff77cd6d27a672dc8efe5694c72a3358a6a3bb679ddc486ed12b49ebbd13479fe672dddf6e8f8cb3ccbe0367ed8e524ad8f1e62ad717054bf2eeb2b976ee5dd845d95e8ca3759dd1ecf03d4f2fe6dee8544ea3795d467f051d9add6dda717d9ef5a69f9df0fab42b98bcc5dba6b758032b97dfcfb3f1db3927144aed8d)))
(br 155
(br 87
(br 125
(pk 7 16 0x77a5cd714c1bbec64a84f2f5a0d8adef4309dff0560dfc6bd7227f405ad6c82cd56113d626be7a984a60e61b0364e916c6734b4d616a986feff36db191c3ec346e211cdc5ce6bef85a4ac92b2ef885233f8861b6b95b24dbcf046294f066406f5cd56273bab211e6e30bcd9ef7ad65b8bbdcded)
(pk 9 37 0x70f259b660f7e83a2a262b8ac1b061dff7c67be5a80c57758554eed5ed1379bdcfbdb1292a5fd324c18f8c7bf433de95e717f0366dc940a2bbe0b218514fdf8888edf983adac9a48379f23fd36cb4174c555460a63e0cc1c97d3fa2b2cdff369e77cfeea24906fa7fef854d56bdbac22f50529e633ad67062d67749bf1ad034f05238b41b3acb8d3bf34d656cbc8f914142d9c1992037592ac65f058444a96e7b9c2e94f269e8bc4a8acf2d92d1305b9c9c3be812db90a9c4efee729857b20b6fc878373496fb0197f0c2d6ff8411eeba767a28874b192c47e953cd665c230b0fbe472fa5dce530887ddc21a8d4e035506e2b7d845c44a86c152fe30845e6a769335ad90ff077d08a9d7c163f8f82451edc90877f83204b42dcf735cee13bbfcd22570bbfde768220325efc15f630a05de40a9c23832f88f2743e17c7d07db38a9fb436e41badf4fe5e62660d130a3d78b59c5b67f1bd83c6693bb0cff2d829fc94e68ae4f548bd4c95169ceff81bce9bf93c1f4b18f2308dc8906e3990d860a7f10cb4721df7e1156c4c5f53027dc0d85fd355139240a4deca32703f8ca66306c2b8a4e0cdff799d7))
(br 195
(pk 6 22 0x1b7064377d4671b9d22744d84c96dfab57b7785673efd830fbb5de4be5195e20ac18886d08e95f11dc2f7aa0b18526a5)
(br 125
(pk 6 18 0x3bfbe89d689d10f0616bbd8345fa6181706be56e5bf887ce06ca632cb3bea8c2e5ed22938432795be7c4392f70c332cb13ab5fd2c8e3b)
(br 69
(pk 9 35 0x2215dbd7c733e117133d68e6f575b4c5f2b87fbccc97c063996d2e0906f18948d23bad2e038a3ab592c9d31a54a6899f406ebef9832999d84ddfa791835f8f1aca30b47836473b4fad33ff071a89824a6efa5c7c35d6b695aee618c1997112b1b4c392f819542b818534e04b639a0d8e58d7d9ee25b75c9e30dfcbe4b358ccb8bf1307eb4c32b0ab835f56a27e61979f7e3417a460ccd28b606e04cc1e224e92a0477f4f276b1ca66a257aa739840b89acc17f0995c1632530a7fcc3f06089804175b4a7afd85b332334817b4e46b3b8e5f6b3e2254ad2bbf865445a4c763df8e7df9fd8c570560d7c2bf68e47f5c6740b9aefb9c96fa0b79a5cee30825bf3fc627fb2dd65b254daefa9de6397397566e6a94ee30b4a262b454bb7f5a860d64e9fc96b32187f5ca59191df515373fddfe12a9c2caa9546638c215dff79df01d7b052f8ee2beb8ad83529c3de6719923f983458d71018c2d72d)
(pk 8 27 0x183672a5a4ff51a9dfc7293cd69b7237eb5ce5ef45139afee6bc4cd75332b245fdf8fe96478adc7833a974cf97cee437b9acc69529a2a262fefc9692564944c9515f846777ab5bf7089d27be02b1b09a4639409b59ee5c192aef8c20b44cc1f983656d53ba0e8f7087f496d02e523583ef82dff19f0c8d8994cc91a5a2fa5c5aa34576a589dde2fbfe2577c16f772b858c06aab68d87976e6223d6a27bf37f4ad73b)))))
(br 115
(br 87
(br 134
(pk 8 32 0x33c178544a9363411a7641b77bc48b5ed0880c4a147ba649247bb3f307071480b265a34f6c089215de4b437a9e3c9655a934a558c159d2ea9e772598b84093b96885f5ff73b0ce106e4cdd168883b82cf61a7e115c9492663027f12a861ba5562992ed4092af4111afecc7bc7f31bec42a76a70cba3fc98b4da4091b24c2b7421db678525676ebe6de742149f7817b4f4fb1dc9c1991eb044ad44b56de5d36b3d021de33197cdb831afbf7e1fedfbb9b2153f498279398b4925d6b0299e1bc199e6bf73d59ec1beb0d4e2906cb57a3d0503bb)
(pk 9 32 0x18e154012da9c06eb158947ba618e30a2715dde211570655bb56814cbbda36f70e7f49516a9d3f71129ea5f05899d5a6eb3b85e34deb6c151353f74055f5690dc201badc54e3995cadbc9e9778da6253be59c5b60312b18cc78db12c91b55e5d6fabb7fd8cdbd49dc228f0fefcdf8e57cc1dd99f73503b6033ee3619d433ce9fb8b4c522736cae190fa54fe48d3f825dbec6427c6f4bb193a906827f5197e9e4bb19770957abb7da9e43e81518c82f3ba9f7446ee9dd4627d901e2baefbcdd6d96895d79e16832950f84b1ea7499eb65a79e155c9b7c4d2becb13aa7bfe5dbbb744eef55056b17d8c0cb1019dab892dbb8cc198ffda6fb3ff967aef7f519f4fb5d2a74757fd1b8ccb1dbeb75fe53e8d264b2485974c4288dcbad1ff2146b3a09778aea331258f8ef212372ddc39b2f84399c46f0492d5afb96c1efc5d6fc3e0fc9ab4c486e125fb9a67765b58d6aa1f33f89299e25ebed))
(br 69
(pk 9 33 0x33a532eb482d26236698d258728d2b8a67b1ac7c7f5ef85a9ed0cf11685ded1d8079e5f058bf8349dd9da51872e107c753bb434688395d2e94c1848a51c34a87769523e481659f6857e112a09baf53582a0d39cf3f715c857111dfbc9181c86152ed0776d286f32375c2a553b88259657921d8f8d2572d0ed0b2bbfd68be15829078669c1a34fe8104a4b115abe30eb4cc4c10d887edd0a03b2df6c67f1d4c62660d1325b2df74a49a302f4c5ded1db48fb935a60da79e635da54fb1dbb59e820a624a6b270d935afa8d542abed6a45363988be2baa94c2f48c232ba5d71e0f6a3151f28925a0ea78c22ac1bab2120c9679e2baf958a6692e9577212d4e2641ca30885d2811b6aa7409b4c3c4a1576b6f598376a2d4b499e6f0d7da0baa3bdc8a53b7699ad6d6554f4080ea701b4d1e5d844b0db2530cc1da9598a6c70c86e308c6a8a656acab44a2fb67b45389a9746c73b59dc0bcfe22cd132f8e6639b4122b313b19922aaf8be3e6c95b2ad4b8e0c1131ef2cdda47b4cdb240b76b5883d289924c94a52f38371f00f3c0336a98a6efc3bf)
(pk 9 35 0xa61edde05c19dd05558cc6ece5a328d77f4a34795c4b6349ce24fa6b70b1a4c7c76a9a3c96c6393231d29698de7db6532970df52a3b92b5a18e0dfc61305424fbb3dc9d3d3b5fdfa359d049bfca87623a4195f6ca098ecb2aadd5f7bf3b6751a092ef2aa53b446466fcc26269147bf7d9d98f38f7c19dd593176e8d1f17c3ec33d8b4c1a49c9cf26297dcd32526094a8fb41d6667d1af2309bb1ea7b64ecf7ed5c9272dc44ad299e3e52a4968644416b452b745afb0fa4a0e110514a9506e05c932767546988f6ed0cefd2c2d2b52a86254690b254ede51c89532096eae54a761da987c56992d1cc1f4315a65da220a0e64e0fe9a47d6edd9d8c72564af21f8e6930b6344b17f4efc4aab694ad1f2b5da8647b12b8957f1ce73693b407735074fd4ad33b894f5c72c061f4796df65d728b9a519df81ba18b42dbb15ca50fb76b4436bef2b1bf34ab275258c27601cb625fbbeeb4fa222d234e4d27b0bf97467f219598822c05ad2fb7406326265a9bddbf3bf78863f131758c924a05c194e956a4d67f27)))
(br 133
(br 177
(pk 8 29 0x17feb7554b57aa7e03255f6d37596e4702a2a4df49c936b07eb42e69bfe6b7596bda76b75f73c4bab4be931087e8a1566034fc9502f68931090d7c7409e85275f6c5ff9fbed590fcbe2d3d02f740f698660ea724c2acd9e035500fb417f712ab70fbcf82f148e0bb5a995515a675f6e907d4a213a9add6029ac9d75b1768a5a6ce3fcade2aa61ab5df23e75ba6a39ea37ba95a68afb8f)
(br 96
(pk 6 21 0x768ac858b191abe1c3d5a159e0bffcffbfcc71bb74176b18e9f4cda4720cbd5df68da9da4f4adba672fa377d8b495fa29e17793efb8ff2fa4c5af3ea68f)
(br 87
(pk 8 22 0x14bb5020db48c708b95872e63b90e6d20a8f20f2932928e35dfc2631d262d77d2e43aa76a9f141e4b721b3d0748d9d69159dacf6e94836effd03cfd674b777e9c3b5257a5c52c71da2b230a6dba0e76d6bbecf238e24325c48b45481437106c33df18f5463bd2369fcd1e0957f98a45a0efb328a675ac8ea65c4a0ead5f0666e38e9a8d4e6332109ffb663852be2a4ac39c9ffc6569f1400c8438969445a9d30f38d676c95fb8dda81190cc9bcced1969c6937bcb2cbe06de9dbd66b7d53a8dd45f8f08664564706d15720349a992e1fe3e3c088fa57b159b7c99e09a29dad65308d86dd6146db77cd27df2744bb12b51aaaa7f69a79ef3168361934fb579290a7ebbe8fa79)
(pk 8 28 0xa782b0afa66c58679fffb6f19d2abc8ab18c5a293a857b7699af216cf179627685a16d48da169ea326fff431fe7200f6c07528e6ed46edd2743f6a7fe2d2546d7e8c5f4324f14ad33e39fe4eb3dbabe2b20b2751cad7dcb09bd3c649d5e5d62d0c97feb4cfb154acf0afb4fb4676e5c69f4a3052c59f0d9e2f85e91376205eda7929e5f255ac8d3b4c6b5a4bedd529afeccb05a969c0193a6b8f2959999f1fe1b91d1e5f5e45afb5330c7d8132eb6367bcdba6ea2985962d711713865f273694b4efb93))))
(pk 9 30 0x30d1f8c31037efb3a260ab2ff43e4e9acfac4657c4b998a674ce9f8addf1975b4d147921346de8026be2b0ab01f98b77a62810bfe60bd4ecea30ebe65bef8c3672fbad7935b2cf5464dce6d25492e9e7f8b8d2dd3fcc4cbcc067a10bcd236715c0e0fd29f6a79fe9bb0cf45795678c7c4035842989ea94db6375bcd4e7a0dd532ddca7698280c7fb463714b80e574085f2ba5d7355145a3e90993e8732bb10873c1fa50b42e952951308b2c0686528454efb168a4898b97ca5ed270874aed7def3bdac2295664be1f0c889866a7bc2b2c86dd22d283fdaaaa61863e27323d58bad96cf32a1fa569f784fe6173bf7e4cfac60adb1c85cbeffb3cf5da6715b10b9d5d6c603a95263db2d9e1591a2fda76d18cf95539e90da60b2ba283fdf10c2e2510b1bfc44fec79dc4e12b5d68a77b5ba03a94f54625fb6a87d4e18b3f7c158a2b44d1c3fe4ddf48d6101d9ea57682c9514da5da3e43f7))))))
(br 177
(br 93
(br 139
(br 125
(pk 9 29 0x127b2cabd975a753d49cd71e62b274c8a58309fe54b84d597f309a0c2b624767997423fb3fb471fa1a7a9559ce9b3fa6e3ead02d5a3789c3ffcc4cb62bb645a47ddc615d83148b44ead7387f0ba7833ea8f1460dfc52fa2d56c13d5749b9c2ddc615d684fe7d3644fe9c25a7feb275de4cf50d5285d4a92b54afe79f509fd5ae78a52877be1ce8f15ac69ffc3e9b22657462f21615c2a1a05aea6cd6b6e54b5c97e1385b4ffb656a5556968f56b8a9534650b856c2b47ffefee70b4ff8302adad94bf695a568682c059f48f433753c7b2b95b956b8ffeebfa6cad2d26f9c027832b27f655ce2d60d36d7a335f29c4ffb1569fdcec1c50a708dd5d569fe6e3c7bca26aca6df4a1aae71962b8165ddd9bb9aacb9dc29b7d977993706e5e5081e4d02e55df44de697a6d5afa270e80bddc663cf39b141f4dca4294a8b80f0de239926bb4baadc1972a7045af2fb4fc9bba0379811dd7aa7ef301a0ec8673cc1e31f41fce199133dad4a44f2ced0b9480d058544d42c408bfa848e89a4f0c868dabad7769aea8c19935a96283f1bc56332f53034568fffdda9b88d9d54cd143f728b4d6a34d9fdbacb77)
(br 115
(pk 8 26 0x28c7d24a370b06a7bfeba0f97e77ed55414df0bcfa7e29739d45ce1b6a1766d951505c52b6a154da9e75494fd4b9d3b65e3ffda9b113f8eea9169950f9fc5faa6b45f85c5d927f1cc1b4dc4c2ee6c5d8913739367fc63fa98a6641f2a8c1d08beda93a8e6cb29e54fff08658515cdee2cf7387d7e06bfe9b2fc116e76252968a6898561fc62e0544e4fd1fca544ceaba2bbb5ba1fb6f088b59535a8cbf4127)
(pk 9 44 0x5a2b4d0670c1310a10af53d15389c7c2e2ed7d2a41675cbdf2ed601a78debcb747b0fde7c42cf52b3a6ffece16fc7b7da99bbedd67b3a8e79f97149ebf48b365fa26fe386860a6dcfa9526d88d4fd8e1d4c550beb2d2f76e9b76740bac87f249c9b2fe8c2b98b74ac3f8740f42e6c5afa4ea104bbea7e3758ae29269d7ff15bb53751ba98c7a5606c55191cbf77cff5a3b69e291bdea2d67a95f5794145312eb655b830f71a2bcff39274915ac654a5c2a17ba5ef57d3fb06e76ea986c85854035a99b85a46ac8572b26f9532b47427699286b4474dfd2fc19399a991630aabeab4bf05e9b2d0da86d68f4854e932da574cad19a57eac83a9b750bad906ab6854c5b4d97588752b947ea626d8b25ff60cfee70a67583058ac834da6dd46df94dba9bb9cea0a2e1042df25d759b452ac8cb764a8ca1d250968f65e6591d47ee08b287cf841d0a94617c8b55ac62908e74dd20e6e56aa53626fde2bbe2b0bb067f8f0347c107277e37f272aedc49df994515dff04aed371ec5a2956b9d36492b7087ca61777)))
(br 146
(pk 5 21 0xfb861953368943e5d51917bfc1ae715c7f6598a8d5a4e14e4cadf27ab34799c12d2f7)
(br 127
(br 140
(pk 7 20 0x634531216a4c649790395bd620c54ea7cffc46c06ab6498bfea39b875c6732dcfbe13fe75117fac51ce5e057ab1938dd6753c0b25ffd24ddc5f2ad0856c4e626c9dac42e8989d04e672e998fcd145b264982a2662aaf963d728ca328f499dd52f23bbeffa4cb7cb2ccd346c62d8f)
(br 136
(pk 7 22 0xd3cb787ffc3e625d67465e697c9a28945a7d12631e4e5b4cba2b7fd041d7501eb86a4172f5d14c5ff017764d2f1932dbb370fa99472e16bf873e1f817180c56eba42b1d7498bfe7f0f85b2f0b34a8d6e7a8eba6d94b8ffa5052f3181a294697c9947f62127319752e5356fb84add698f)
(br 137
(pk 8 20 0x2c9ce7cce07fdae4a5139fd7977f2c1f7d908ac97c7bdcfb7f9df47ee8fbba1e42aa77bb9aa512844654c3b7fe03accff0347a5e26e91391ecf9d44ea28cad84ff7572cf2df4dc52f41693aa48e67faf24d65fc9ba7c95967234bc4a32a51a5d5fcd3ea159ffeeff84a65fca9465f6472eb64424e7def87c1bba17453abe81bcab098ac2a6d7d91cefe5a5e6210e932d6ece0565e7fa5cea9103d725d79f5e3)
(pk 9 29 0x3e85be587cc718b6a5b7de32731bf9bb2625e7b8f84cba7817271756e9b87c1f67d324dfe06907257275194fdea79f6ea6e41d9aebea5e36ffc4196e4ccb825b91c398cbfcd7621f01726fea607c8ea6f314dfccb1703ca9ee9a79d14d6e0527058a8a61741fea54cfe9333a8f2c4e0c94fff9e8bcd4f340fc06670f232b6a37d84449f7d5ad487ffef319f19df69a6e921708f0b510df1785bad8abe7746713b520b6bba908f4625dc65a77c931ff5a5d76e038e63ff5d9545ea3637cee926ea9794f67084b524acff9ffa79f78f48d318d6e4eaa15e979a58e23d3a2edb5568374dc677d310fcb42d931f74f49885372df0f7c156c9e96d26c6ff15a481bebb9a4a18873272dd5a67ef97ed20b498a08323e54d346921f109fc2eff0587915ae5370f46f2fd794b85da8bfc161e5cd6c8b5d6aceeb5dff2eb1c79ae47c9f7))))
(br 145
(pk 6 24 0xff625d36b9d9631253bd52b7cfc991da5ee5fcbd831fd9db27a7d9ea4f8576b305358feb7)
(br 183
(pk 5 16 0x196e111b35580d5aaaf9298ae76afdbabb14b48b4f93b5ad1f83)
(pk 9 36 0x24a3c56eb14a95763083e8fad35cbf17191ffd70bb9a9f979ad5d8a46626598586fc2e7f80e975fa5e9bb9d86822b35bde3d5bf212f087a6b7abad131952ae44edd0896deeac99f7e257f1ae17fbf768a5ce1fbfe2ba9ec3d2adf95287c8e11159fcff1fe6ee13592f0f9099ddc2576d50039f9fe8f7fd4fad5f9747b33eaae6b3c2a7af512eba4b64ee6b5d85c55036cb94a88ac03bb08b9a9f957755aa53d0af68c8a46ed685dce33f74a52f195b1c3ae6bf7531eae2dbc8e2515aa82c4e13bfb2d9eed7581f53a5978aedd930c3d3bf08aed4a32aaad44ca6e71482dc2f78a25faebb3382d2e62fa0e9ae4a8a5a00e6b56b9422670abfbdd268fc185decaea998b4ff196e8a726a30fb9ad4b06aa56fb91ccb2d80e11675155ac31689d4eb9cff6ebd4d639a5cbba4d77f059971335de850170a317a83adbe5c54aad3fb2cd7c33b9cba4d792710bd534efc8e5c85a2aec52dd01637aab5e5e477bbcf98ab524ba216a42e0a4e3fb3a26c181bbecf557a6e322b73a3dc262a79dd24baf75dab5830bb4a299c16972d1a5af2f14aab745affc62ab49afb54a13ad9dc5ab7))))))
(br 87
(br 139
(br 125
(br 115
(pk 6 18 0xa77156552205f354c30c5eac8ffcf3ee0c7f94dfc63978f897bbd51e396ca49bed09d9639b9aacb06a7ae8cafd76974ff4bd369133f0629f707d8d59368edbae73fd83e1)
(pk 9 38 0x32f4f2ddcb55507505b3429b73fff4770a398b583375a965b8c4cab2f79bb4a63c7ac9371f1dbec6745297a26c1ae5fde6fb768ffbf8fc5e3ff7dcd49e5553a38ef1429634a9ff0b7beba2392a4e0b1fdf24a87cba0b9b11d2e7354d2f7985546770fb580bffefb2e88e7635cd8a546f33be781bce238d97cbb58f098c2fb77f74ff3fa5ef3ef367815e3936ea25fd52f76a45e67f77c84ffe6e94a29b29b4bc1d29927f9f40b0b2ee08b52d6069bba916dbaf3a13538cd4f69223891dda90e244e4a8758590f21997a4f07cf6a6e9da14ffe792a166e9492fef8ea53471dd431552352654a5dc22ef92a0aee852ff39b4616b061d374ddf5410b0c8ee6f29a8f3c7773cbef220c7f9742d209d092a4d93bc71ffce113531360c379481dea59e5376b6495c260ea27ba73904d4e7575bfef5679ba1d77e1009a96b1fe6fa365b705816f90765c974dbc725d7c8be67acbccf05ef3d37680dc2cdc4dddca49ba39d4d7179133fd8c4aa9e5d68f529aaffce68b4fbba26f685029d9805f56dcbe5b48c12ae31371fac80bff1df098ca497f7cf911fb5c52f08bcc3e8bc3b0b363fc89f7dfc0a23e018a4d9b7f08ae29699fc3e53cff7))
(br 115
(pk 9 24 0x1ce1f0ca682da65f8b4ffe782ac429f702e6c3c92f2fd722726d8bf891fa85e7ac139c4e63633f25e270e9100aec129b3bee80b5db8504fed9cf1913a4ff4c52a7e0cad384cf10ee35957dda3682291f582639ffd36059d9d4fe63da34c17daa3169fecb73b9a776e851378c564df6834ea091fefe8276f11d58b066797fd417876dd7385fa0b7b53d7aa6cfe9f83b0a2d40a7fba398f4a47bbd822ee78dd0b766e81a4467ddbe828b7181a5d770a5ea3c75e416291856aa25ce0db74dd418116b9e640596f84ee812d4737b8ff5f9eaddfa294d8679cfe030bc7abb0562174ccbc307ee9b185eb8432ee7f6ef69a9aca98ad02d826a691698e6fb01a0a6dc45a298b41b3258278c3bf9209480bcefb4d817753f7101be4b04f18a55114df5fc9bf72e87cf56313)
(br 98
(pk 0 0 0x0)
(br 133
(pk 7 24 0x3d0d86e78550202bfa9aa97e0354deef46ebfa07cc766797cbf068ad899d14fe8fbec7be7834be9b705e757d8ecbf0531d203775eea3ad734dd0b3c482ec82214ccbd601758c25f4795a3d8498f08297a094153cb5fe8a70939a5791ed4bf5520c06cf1db858eb209e9ee1ed)
(pk 9 39 0x3f8a5ff0697eabbaf3298e6418dda19b9d4768f4daecd903684a42962157d943a4bb4dcea5314a3c2af3513960c3e877576814bcc4520d53a8e4f24f7caf92f6d0aaa99ba8c7693c3e8f7728c84ddcebfc15ed77d14676847f943e67ac020d0f2ca943053f675520dc2de14dc50bd4145ecf0abd42cd313034a12d708f350e1370834a60a1669efa9cc271376a0774dd9b083a1284eba9cb1fe3b9d752fe19d53b425b29bfd4f48d2eb6e5f06ed940a6c16525fd683742fddfeed0681b9653afe6ecda891c7dca40ed536bbe674fe755ddcb497e120298c7fdc368a6840ddd7f10b4b3d36e3fc798a6cff9d8aceafbfa6900dfc80d4e913694d2f34fbbccbefe7cc10fbd5d601efe772fede63aa06b4f10358bfdc2715f9b33604dc885dbbf26dacad1fd3770869b34e9d4f7811ff9d1ff2f385ee1647fd14ca4dd9b01b4254a5ee68a5da0b6cbe8abbeb9470a454e92b8ef5901d7d694144d14fe4afb94f45692f9fd5a0b470a9ef466b27)))))
(br 146
(pk 5 18 0x324b26e761be45714b75b7aec220947ca662d48a4166ab416e96b49bb832ddb27ae1)
(br 127
(br 140
(pk 8 26 0x34e37592d4bbe621f708428e630d34add3f148fa730837a8bcef96802658459a51c21ddf915784eea39b8b7ef25158df8e0b108acb76a5c29bbbe1f31249d957ffc3b630842cd95ba6e1f67374b6292a5dc3bcbd1eb444e5c525b6a4c43e2769af2558ad7692de8918e495a8e899887c2daabb8f1a5dcb6637570bdfcc41a2f44c0a3ec68a48e2245af335f3ca923c99a6930de1510935f27ad4b4dbab605a79f4ecc45b2a7d497b5cefd653ef223a26a3398ab5a236d7753ee59263cb7ac9a61cf1bbe82f547fd86ebd4147e9af2d443e9bb1bbef503)
(pk 9 29 0xcf1dc10bbe9eb4fc63aabd708424e3b857d9a443b219f1818ac5d931a77446df6f3019e89d9ea35b19e775ba4eec6ed6c79262dd38b6427a6775cd4fc22e2bcb94a97fcbf799df399fdb2ac94fb9709a648fbd3450871e79ff9b98dba4d41cb2b2c60625efe6df8d05145ba49fccb0932ef253c3a8ae14dddc36874cbc757e47f15807ba5582eff587322fcb25df8255df71486cb6e32b45dcb10626697e69f7d5112470a16f974e444a3cc74d3ff04c6645faee7e5d819aff611d5aeed7ac9972f29d9647931292477129511cd5a9cde50a11ad457d4b84b2f0bbaefa8acb2a4ff26ac9e256e7d72eca9c7b3f5d80cb4157345696bd2daeca4774880d8c160da9c1d3f9344a829f865ebcf3c2b25cb916f2bb6b5f4f3212fcb73f87ca776ec8159f2b56c1f03015e50b9323eea986d7d51a2f450a28c2b15937f238b6b73d749f65e2d9b52f47b4b74163e8216e03273cfdd3756bd28c41af22d71aaa9d2e15e6e2034bca32533b375d95a41958c8a43b0569824dfd47ad1c50acebf4c482a38f926918cb61775c453f547894193d3a95a8da4a45d2d15ba65c54d50b65e3cfcdcb73cd52d3f229af3aeef13))
(br 145
(pk 6 27 0x24cfe1f312fe5ef3089c4b4eb4d15a7e56e325f99b65a4cbdc3e548ac22f305edbccfbad17b9d36212ea7e0316b655acee16e9eaecb705)
(br 115
(br 134
(pk 8 27 0x4522be937d7da7e7532eb51e7a6b4d89452322eb942182398ad1ead249ef5af4fbba63bb2c1370ab4922904fbb766c82c37d0cfd8ab79f2134fc0b9b5d8a5ba1787b372f2b5acb405dd411cd7e2feb22fce52d771f6825a415db0f1097e97f39ee33fbad905e6b412fccb775656cc6a719cf3f9bf17406acb3c53362f85493e97f061997986fec456be9b4220e88d8541c93322ea4969609cd986b04de96098286c7a992ea89059ecbcdd0330da92db2c943252053fff7dc39df57eaf2db9ad32d536035fc4c7ac34bc46d4f359dcfbee0dec1ae8cb7784558bf9b3ff68dd4feb4dd4fc9f9682af816ed2f129978dda56d3c2d2d990e675fa3b02f2a29797ff6ff)
(pk 9 32 0xef97f239b1a9e9fbd51e9b23fe986fee17b85fe9ff82c0798deab69fb84fe9b32557c9aac6136be9f57fce12f33ca03185b797e9fb64a8845f6e4ed5519491db1ee9ff3ff5b07bf0910882f4d99df9adbabb7d2fc7c520a01e97c7a7e3bee80e9cc4e6b5c9d94f5d017bba5e3b2efcb6447e7a0ea88d3bf1cfb4ed34ba9fdce140b693fd7e678f8171af98d4e82e2dbc22aaff98d361d7a8c82c4cb914a5ef41daa2827f759acff07417957851ec32fceedd53c3e5a18e6eabe5c5075d84456823b1682f17dea7f11b7d40b9dcaeb0a02afec9ceb6899bf5f9eb1197a4ad97af2ff996ee0874868efe7d4f3d7eb84178efce04ea4dd1f1dd8d7c920a39afc6ef6e0c21518ec734fdeabb2fc1fd3cf07960d76aa2d712fc42757aa5f1e4962631482bd4bf132b85a97f2f48a9d17b6f7ba0e2726ccb3c229fab5b27a3b969fe2953cb60a9325))
(pk 9 39 0x2f86ee774897fce903c068f4bb3cf90d24af79faa3fd7edd23cacddac853fb49bf2e2eb12b6f56453ba96a1f2dc1a495ef3e54b3cbeddaad60a991aee42b63c18be9b8cb77ede7bf14bf83e573232f01b6f666c18c2f3dffb815bf9dc157c44978febe623b4517db42ab91fd6e212ebedeac6e7195b16d2f6de5bb9de6c1ae44aeb14a7e3215058118bdcb73689d197e32eb769896e9fbea2864959991e2a34cbc2497aa5e63bc4c915b6ea091ea77119e5eb94fd79413160cb744cd47edf5144a1a69ce8732b2afbb19a7d5360a29921bdee9f96ec1844654c7fad138aa5b6589abef707dfd3f63128a415ba1488b6f4989b0726bb28c4e5d10724d60a76bf816ecb6b6ddca67d55e8ee6b3faa9896e5fb48acb4d21a7da1fe92ea72e9853b40ccb55ad38f995b376eb9cd3cf02cbe0c3e76bbafd1ef72492bd4abd64956968a44149df98bd4ee2514aec5a0aad533e626c62fd6d3693d924b7edd050147ad693d8cdb245a9b1588dab5bbb21f6a4221fe6b05c1adc5fafaec1277192dbdf8447be99cc4562779a7e8382ab5762d2dc9383f97a8a5daeb637b844be7a57))))))
(br 75
(br 127
(br 140
(pk 8 25 0x25c8e05b75f43e9b80e4a5df441c98a5dfc64dd1eb49345e11cc1dc953c87e91a5672526ea19f49b512715c3ee0ec421fa0a9e4a28488b25eeada309d622486b84c6f222c98cfefff075cb018871bd4c546a787ca7ab4ef5c0581725f54e1e412a33aacdaea7d6af263590c47cfa0dd25dfa66621f7fcc0346b6a76d3e6e53d9c9721ad19de9258e31d72b72c0d0fd3a5688f26ea4924d68774f1cf4c1b515e490b24eba9e490dd24921e1f65b49266d4923ca9d7b8278429a58d5a9b87ca929de15e5aeee6fc1ad78f)
(br 139
(pk 9 25 0x1dc643e0b5a04f7cf5fef9dd14f23bdc3e5ddde148b1e9dca54e9efbf146fbba29108534f377be9783fc26efba2bedfd723f8fe8fa4770587fd6eebebed768ad21a1fefead6754f2b7eaecd277e21d9dc1652e11ff22a51fee559cbcb1bd597a91c1b77d04a7851fca473dd65b8b9acf2387e39a45957ffe816767fe8cffbb88f147fdfd883c91ca60aa314a9ecaae8adddf70ef95385fc7ccb0a5e7da972bfbdcef4e81656bfc764714fea2915dcfb4ebdd761b263e5ddb2efa4d966ebff991e14af414ef57a005fefb39f106fba78a9f31e3f7c30ea491655e621048a4900a95eef9953a4894f0953bc28ad2ac969dacb1dbae8135a7f9da26756543f518343ff2c6d4ebf40d472b628db045cbd519495a292d505b297836f37179f0fc5acb45771eb2d22f314b883afa8a4706c1a23d1fd88efbea3e5dd4689a7eed75ab438941444b0b21fb3c6d465ea0e91d8f498c9)
(pk 9 25 0x3fd9f5a54a7ea780dba12e914f214df4d4e8ff8cba0ff39a6e49751fefeff8871a9ebc8977e1fe144a05756fdaec6a74ba620b16a4e0102e28bcb1a9fca2360dde68a39952214bcba2593125babc9529bab28a5ddf9d9a54f085d5372fd4a32bc952ee0549974eed706817a47c06ece81bdf97e32ff0375cfb4eae4e52d059763cddf71fc3bd27f8845d97b651e0b309fb91165a4991b3bf08a406e93150f784ffafd1eda17f97ae3fccb0a1a1db8541ad9265a4dd8f5ae64b96b9ea097de61f03ca419592c2ca3c2d2f79f04bccc43e3d1efdbfdc21bcd75dcb29dfc7fbb8c6b35a5a56924b5afee47ae9fe41b3d7234ecc07b2a749d6b521fb7e0aa39af591924c0e7d63867cc9306fb8178467a0d595da9d4f31c8e3276e07920598e197fbf95a7faec063fbaa628c344a0f7243b293d64d462529c8377192af4732a12e5bad68b3facbfb147971456bbbeb2dfcc49ba4dae3e11d96f35998e54b7e620d37a2a6e06aea9d0f3ff35df2628a6bba87efb0166b43e771088d9ff482993f715a531e0e7a4ee5b13)))
(br 139
(br 125
(pk 8 27 0x77dc0f9edcec662f31ddd8c649fcea7704794454db3ea0396c33cb2c520aff3e613030a4373feff4bce135d4ddf529840acf7f394ff8c05a33f835964708af83fe0c8e923096c950786f7f81736494df9f397e4f90338765dfdd300f101ed93a8de47634bd04ff221bcfe15e49cbc59e9160e2f28c0728dfd2251af87ddcc1b183ae7f3ad1252f3754cbea545ecf79d6bb5c58c3ffb00f1cdff1fe4525464bfcb6775e61848effb842375af308e0cad3766e0d87e92acbcfb52761bafe7360f5ccacd9aee13fbfe83961fca66f412928dbaaca9c1ad765a6cae63cf3cc22055fe7fa1891c8bf523f7355acb359cd15e89834cb9253fdc479b0ae15c7ecb52b8a2632ffbeb9a7f0b3fe1d0570b0a6b68cca97defce73bbc5)
(br 102
(pk 6 25 0x2bf115c37940b398245a156640bf7921124af9fcda5127f4195b4f02d888db068f7d2fdff73b48feade1)
(br 113
(pk 8 25 0xdfa9e1dfd37ebe6ff2ccb7737e1654a6e6ffdc5a30835ae3a9a4ecd63987344cba2bb2b59184952a53723d19a923e015e4a6299ada58cd27793c5a0abb1ef84423486d4ae0d79b3c52a6689fd63cbca16c1873fcaa615c0e6010e269985727472baa6bb401e8c954d8358301984ddbc8844a80e05e0dea6b06afb3cd72fb75ea5d4bd9630e328f499517d75dc45e164a825f4bad3c215d8816d75185aa306817e98b07805a4e54e25ddc2210dc5f0b7954f35d06aab3128d130b0b70632cc2e69b5830399e7a2d979ca89a9eee0afeaa780eed4bc615298bef09d9ae3b28cb47730be948573a8c8f6b6ac1b4be8c2a70ef2cc7cf872fb8af3ba263dbb1ee59479e45fbbe75a0b4d682cf0f4cb0629413592a760969ad1c20e9defcc5c40cbdad69c66efdfb)
(pk 9 35 0xbf5a7a82f5713153df613c8a6801faa71ece57d3256f59cb8ca33aa9efa18706eb0f91ebe19532fdcefb10efc1929bfbe5a4da5f73a3c121a19a53e9495b365698968be760581d043ef53b56e837679eb22d4a30884e79114cb42d9bad06f0b0d2257d6491efc29c106d7e0de91ad5f052cb5369836ff834ed43ecf7d8854afe636e83ae233792b206c0e6ebfb7f4f1f41b83a03c7a9e091d9f4368c47bfc3ea35e5f6756754f1db9cba2dc1946cab7fee298e689b1d73ddf225cf5fdb38375b4bd54a6eaf8efcc02dfffac2c879518121b9da9741b5abc8840d1f60d9d53cce87e7a8bd596ebf804e954ebbe48e6cddf73bec491becb9cbc4c1a3b48514fad7fc1ad2d67d31739acc1afb7e1f3490975f61f83749e3be13e9f6b4558ae6b20d960586a6c9b5f81a9ba252e6bae95aea47317fd469bbcda5c3da3744239b2dee169b0752258d9d23a9d04b4845e6e160eec51995e76fcdda7b2ca59b0fcffae049fe26c9e483034cab24d9fe3d76a75e6d2e177))))
(br 146
(pk 5 27 0xdd71fe5059e035c9ad4e2d69a2bf99c1232e2e54d9a7dcb75d973df128edb27a5b49)
(br 115
(br 133
(pk 7 28 0x33a1f98bec530d074425d7387cfa73187d1af2519d94a03c78ff73fb80d53529fd0523bf23cfa143e3a95bbf21d74ab2df975797d8e6215294cc648ddd38cdd29948fe5abeca836e2327abb)
(br 172
(pk 6 17 0x7d7a84b8d36a7d6a9a95daf935b751e2e7e442a501f7e6fe8d76110debb9f893955da8c3fcd)
(pk 9 29 0xb4bf76e1fcdbfe236c2ca9e73fcb4b3a920fe54fbc314dcea51682be4c54f5f18b0f09bd2b6d4b2aff97d4fac8c53727f4158f2e884839660752e01dd535980e2a3be559e2df68cb3ac4e49ba5a6e9494bf20b606e6a7ed4505b2a6cf7a01651fba92ff24b2e4401d4a5a8b54c24537354f47bb5259ebae24449137a2d01dc523a9007d64ba41899720b5ab644aa64de79cd2d007660af9dd0463d22ed5f8ca81f487eb42ff2d957a8b401f2d7c73a31cb5a150fd2349a48843d96b0cc4ff8e60d76a46bfbb05b1e0959ab21dc4d4f6597da41a1f51bb7dc28eb51e163b6b7495b25262ffb91f364d8f816c65a3b42be44eb5161a4d1f763bafc2d6205b9c1fb182bfe1a750bf0b9b1d5ea5fc4c9ba795a5a16c90f98a4fe8cb53eb5ce16d1a3cbf67b9a1f9363fa6570e624c0ead5e4ed4c4559ff0fd06a7a3cfa2d0497ecf47baa9884ee10a278672d18f61f7f0a7f61e7c343ebe771dee8ffda76e930eb2ce8de5c9096c37c89d4e75d01edd5e4576581b1e7f1359eeee75cfcbadc40b20cff03552faa7b3a48e1d28a65d39fe7dc31cd56bf8c7f7a56472d9afd225c42b361aeb20d3b9f2becb6982c617daf22129b8a9649f64bbf)))
(pk 8 32 0x1f2137b4167ab779bef4a6d8d5a8f129835314855134999982c6b0d7096ec33ae0df22977f1e47849ada36fb0359cdfc55f2cd837a359fee2ff894f47c5f34f751e8a11ad1fe1cf078c645333fb816b20a639845eea345c181cf1d5af936c982132fcce518cf8efffa674553ab4bf03af88db8e0c12325b9094491e5352afae5145f671adea8cda8384403fb8cab2ad31e511e8acf6397ef917fa44be623d7c7b7096e6fdacc6ce32ad5b06f35bdd861bc577efb0f8ca9467b941c42ad97972f98987fcbc651e0a31c61508927e6f7ef9ba5344d04d652fe0becfc1b85e7a5ca6b4dd13499d8cbd229c78beb710b9c3e3b2eb64229b5dab4f389bb9e69795c48b84cb5f23a946179a2efe48d67d5fbbe32ac96e9b15d136eb9a773d7ba5ed92d)))))
(br 139
(br 127
(pk 8 29 0x3ec2eb775968222e54343e050faa45f7c98bea4446df66ee348c4e9116a7ad3e43a6e93429d4dd531dbfcdde1054bd8c769c4bfc3ef3edfa8924552ac8fe160d1ff3ae2919757300275b65c2751d84822656b5c5ca7f3d0f2093125277dda00dfcf71952828a0b79f6cb2a293a8ed46f72704fdff3035268affbe8efd68f26247fdecbc4e65aeb3ad9564540556c980c2730b521f79f518162a0d079f73e82e54caf99c2124994a3cae319bb1e548287df60d1dbfc37b8a469115c761f26f0b64ffd3d22c520ff343f2ee9126a3679e824a303fa01f086403c3a65d122f8589f5fe06a8c2c824e1d98b1e934b2dd469c520c99fff66ea8d8ca482a652c7c9)
(pk 9 35 0xbe1d3eb071e62c62bb523cfe92fe9c7b1567b1e4d3eee9830b65a998a5a88065769bb4d2f52702c57c63eb743a3097c4239a6ece835c217c903ad33ddf9a6c6833841aa6538f80b272991b0ced194f375fff648447f85b9d02140bff23d3729836dbd4f636598b7e274bdf6fa5de74613d751469b2fcd4a6c1784d915135d744bde494c52d2e74bcea818a6c9062ba0a05a9184be0b5a067850619532ad383a1530622750376de3676f48d54ad5fe132a227bb138648222a29f38513815f68cf709f866c72854dbf1d47e7c70cdd644dd530937e61ff9ead6a41a60d4c42549f04c53c02ac974dae74d8fc99ca70ab7e844e1cf3d6cbcd2f048554adf9caa9ef85ae9846ce58a05a7690df5432eddff091527898059ead911a7dabf34c54edf314b5819f83659b4124e37bbea7e16ee99898c0cbed20dc7b3aab4556290694c757f87ce129ae5df75b766cc182d96e11edba290d7bfede3c9792aad14bb54f460580ca6294dc526fee56857f))
(br 125
(pk 4 11 0x3bf975af708b95e6296e8aee1a1)
(br 124
(pk 6 29 0x31d4ef55ca4589daaeeefa68f45139b5376180e8114ee0ca9e15ca9e60f644aa7529ba14ed97afc45caae4bf6e8799b14b9c32a65b845df2555af7)
(br 127
(pk 9 26 0x548368da93109cb954f7c6d06c53ecf3fa920cef86f0924e10b372b2ee06bbeff1e7fbeba1f28ddf8f1fe33a6ea905d68a31d7ec98985703649743c894ee52f45d33a69ba8ea837d8c49d8942bbb8ef1e7df094eaa4a3030efbfa781a53248f7f8ffef94fad0fe929e757dab40f478ff3bbede7a4ce1f33b371e949cbdf7f29e29fb7a5d3abfeacb1b644a0afa428dfe9770edfe0691b3ecdc15e627fc787d5a52895151e0ad9ef9bf77dfc2deb2162a09d4eab493c9d5f5953ff4b7e89a6ea78a41b82c3c96e674932afe15211a5dc0697674169b8791df85f6369c2fe8a0b2a4f4ea3b51b4939bf6704b4669777a89d597080f2463ef98470fd94724ba0aba82c7ceff4c8934a4527cf8624db2413b25297c4efb4b82c83898ee3e633ba94da8988d8db1e77e6e0305d694e91ead31baa5df7a61e59d3ed1ec71cc69c9671d7e92f373e69e6b3c8184216272bcbcd94944d5913974ffee6c9da291941054b96e924d6d53)
(pk 8 29 0xb257e455f39b641b952c022360a3cae9978eabf3339bbcc1b953bf367e8ff6c8d3bf97e58fe422fd836ca9465df14aed153761c78c47c19d2fcb17f1eef8454a3b454dd9d2ebcc3fbf3fddc2b3bf89cc1fd3d2a497e312974954579becc19521a9bb00885df1d8f23087520c4e8101d465d6c8ee7f51a05597dcb47afd3710952efa5ec3f3e32d1fbf0b29b9cc65f31d2eefbb44a4efedd0f8ec14ee8f109522b94db2fa7d987bfe2520c787ddf3b94dcebf254babbe12a9d40777d22a55cb9d867744c612fc572992a5d76beaeca96c99e6c92b7307eead))))))))
(br 183
(br 87
(br 139
(br 125
(pk 7 19 0x33b609cdcbfff5654e82534732d596791c94cf7501b7d15c5bee3878ecdb8a0ca18ed16892844bd0ccf7c0dc0bec1571377cef94d423e9b28470f48b306cb2fbfd02fe06d579c899febb2fb9a812ea4f73aabb891ed5db9a81239dd7e759779e271683f42898c85436d09374693d13735dc0b4328dd6bf4094fdfad)
(br 124
(pk 6 22 0x36ca62dc6dedeb7ff937152f4dd2e40d3ccbd5c45bf585bedfc94f5fc19ff4b478eccf250feebdf8b5a41aad4332ddddf)
(br 93
(pk 5 18 0x9b452724af4de4522ca7f7ca1325f99d4aa26f76926c2c3ea24efd6935bf)
(br 167
(pk 7 24 0x8f2f15836bdf5aab6d8cb6bb29e93e9d230ac37ee5ef2a60c55449ff60db4f13965c4909bac182c34762725b9c6d997bf56aaaf7ff3698bece3b9ceae68ec4e8ab7375dc3d54662c63b15fbbfcfe82ed48b06c1aa25ce153be916f9d)
(pk 9 33 0xa79d96e97ab555da4be4f24693d46b04c3f22b708906f3ed216d68a7cd4b8b6961d5dc5bdf032255b5b86c5bd50695a4b6fe9d0ba54bb98e624b15b48ec42ac843df67421a769e095dc65545aeb4b85696a7a9d78ef703607422de04758e655c6e6d3c2acf4151a3847f716854952fdcd2ea8940a4f675bf06a3c3ead9b8b70b11473565952e9fd891ed37569bb4f9b1a92a37ff1cdb6e6a9d6906fdcfe1505fd7399d2059d45a3633dd148efb108373663454bd024bc36fafeadc19831835bb74ee151ecff8dcd4d8164bbca822d4e307775a40922a711dfc2a0d18fcd40ab4d363555394d6f8328e3c19f3751a46638ad02ff83569d5f62d5025b568de82535b9b7b8becea83951da3f7e307372b71b69ff770543bd2dda1321fda68fc1b74efd62dc26f061f7f3ab482cb6fb1da3c2b40a5e8f1d96c1bee6fdb4ee0ad09916fb20ab7f5a2a3d6558faa3dfa6ca6d2db479475a60fdcdaa7cb33a4a48cc4be97eaa63a059d2b46dc1adcb41536f7fceff)))))
(br 127
(br 136
(pk 7 19 0x16aa8a8ad54aa4a43c6169b56e19e10579419754b7b89c15d2c252d931269776f50762a2d0f9e38f1f8b74f97a1151949a476a72b3ca2243bb908bec3e4b659a6ec4d499697edd530a4c665f2a35b02add9710dea094d4ed37a89546931384764bb4dca65fb4d3f3d7cbd49aa35503)
(pk 9 29 0x9367d26d92dfbe7180277d755572e13b98e150db5492d31549992d8d264f41d67f680cefddbd433e5a774dfbeaacf729c77535586996f7c6486e5a744b933fcb616fbeda13a063d06ce391cfe4b56486930f8b454ad3d49f6e3172444b3a46545a78c9ae25fa34da7fbb72c971909d7699cfe67c656c2bba734d23ba98cfff1691f54c97e67cb6d901a4e9c4ba3759ba7aa8cfe9f977da822adbcb991249908b2aefaa96d403ed758eb04dd32f753a534b3773c326cddb94321b0a362268dc89bad9ad3132f89a3633df0c80ee4cfad9ba7704454cfb9ae29fbbeaab95f8ba4bbf10c2199a7bd59e452adc2115d98d6cc6b71764c5b032705455c7b62dc2a0d8c29731f9a4d158231a0351a2f36d8f3dba24d551b3debb4b6eb297c9d67a6267447c6a598948c5523fd3a47ec924ef14c6b631d48ee3b8addf756a4928eeb3f884fb0d08e93484b298d416a5df6fd4ebbfa16a2bb5d74f1df84c68f431eb89571b4ddaf567badb2b7135da76c5630324a348d5b53a8ff7235257e53c522d49e5b6ca4853df5e4764e6353b4c562adeea3495e4765fb65c254a290e4c936314b492d468f313397e3e57))
(br 145
(pk 7 28 0xd2630c2ceb9aa55c184e8621cd9232d1764c431f07f9ca3f726d1d1e665e0c8b583ab99886c6b62a997b8aee716a5da90f91cb630f09a6f541073d282ce1d01a7e24969ac77d25b7ab2c57a72ab18ae5bdf860cc1d5254968f329397bea2f01b3cb6fe04f8dc5eb3f64916b76ea357629)
(br 95
(pk 6 31 0x4d83b5d636980dc65ea705af28f9b15835f2bb7b9d7ea2d2f895ba53924b0bf16b88ce0cbe93c426d568193b4be0d1f25ba4b73b59f29544da937e3e6792e4cb677)
(br 151
(pk 7 25 0x1acfe9603eb55055524ff333b9db2f38edae5cfbf3d25e2b46a29a7b2153fc8de267ed9552f51b7406ce4be3f0675a5c068106da921af2e27f451093983758551eab762dd4c46a47756c67f69ad999fd1a15089dc965b29c991e0efb4a79edb714510e91adc49add2599c4ea3cb6773d41f938b6dba5353a5ed25a55498b4949313)
(pk 9 37 0x17b04b5648ef77faa911fee5cd679ae5ed9218cb9c3229e45e9ad99b7e36cace3457d7f7abe4166956b4c3e4abb442116c9bfe22b4da05f606e915383aaaf9acbfc7ff341c3c7fa79bfac836e76b0cee3f2cf8bcbf90ceac68f17eb515eae7cf31a6c9c2f90dfc11aa2389f9a67de92e8f2b3bf1d9dad61daf80cf7d3eb978632ab978dfb8cbca9355be5361140ed8d6f4e284c0d93bcf8ac522a35aa96e0c1d9f6c58c1a436da6eabe45a6da292ac64347991c8759acf6ab89ebf203698af06194a8c4ae2382ca8d449bfbc8b4868fac89648e6990193706116135c9b59eaacb4d8ed8c4aeb7c8b4ad4a866458d7241ca1a8c36569cf364e35c525fd43d76c1b915f2b5fe5e2bc98ed97ad8a6922b87da45aee60d556e48b7e5bdd5d94f7b96ea256d4ee53c934eefa624ff14836a7f3e1e4676f6960aad8b7bf49c68be2773a35a4b714b191bba3b08b8a4aec5b13))))))
(br 81
(br 139
(pk 9 30 0x2989c05b1873144bd615657835833b4be51b07153451a6c4c644d2b92fa15f39b24393089f389c664eb45cf10f628864e4d568c3e7c64be15e0ddff708b252746a7926562ad5a13f7e847502b27158d1e963e9ad36254193a42df06fe28dbf158cb4c7833bf536377db29373bddf5ff1292776a17f8ff3bef3e26d092c7b8f7d5d9364eed3654dffdd368e74dbfd4f28c279b3ffdcc4a7d0bec1a8f693b40ebad06329ba3c833f5c98353631f347ea0de57307237a691764ee0f6cd2fa4e000944f58cbec4f3626d8b6d3409f4cdd3cdf9f257cf17546da28c9d06ed4aed8c96277d4da8774d29b259249bdc27efd699e8f696b3b28c0de89a3755ab20d02cbeca5df94d8dda2712a9e41b527db102dd7141cd1adc274b92bb739435a13f7c7f84eb74bd5afe1fc9d26dfcd85f2a483a1d2423efb90dbf2dc637fcf6b4ba498372b4ad37ee56a18361db58d7bf47b4e0ca3a523c4a62f73dd4dfc54b751ea5a117cae4b1f)
(br 127
(br 195
(pk 7 19 0x3b3495d4f3fd262b37423633fa4b72b94b46caf9f1d4964d53c54935d0af7e00d9fbaa614ddcff7fccea7a4c7c4995ca6ad9bb7eee2b80d04a795b6f71631290cab2e79fa31dc56bb962584be7ca6111dfb8d2432b896ce69925b844492bd3ca7819fe93eb14c570aa34ff8552d24b7519084b5bb4d6dd05c5ca9312a352ecf12c55a4ffef9a415e969bb85ee9327)
(pk 9 31 0x11fa4ccc77d2eb2fd2648938362929454edc372124c575641a03be8a49315675efa91a697149fea7e901a9403e1564b731d6a4fbe0ef497e19dd14a9925a4d2eead759a506f7549f5df7092d5af7479fef423682654bf138e1772b7be77a4155e913e74ad77e9cb703a976751ef463d3d6f73be7dbddc29656a4b3ba4efa929d3b9d6cea5bf84e3b9743ff94ef4a496e77dfdef4af19dd22bd51b4dd1e7553c84c73fdf4727a10c92dca956ab25d44d265315918228997eed6334b392671c1ace89dee14c4dc25f9dbaea8972ba940b2cf12bbe7fa3218ac0dc47992f80092ddaa50efdf2996eba31252000b385247e96ea9e7fbd31bec96212b97e14c98fff71f17679759fd72cabd29d5d374ac2b5311e3fff1087b24867f15e742b8f21dbbe4e01f2f7e0ee21d28d338ae5cb72a496630322d3c1dd3c672ad3377b4ff2f6b9310896aa62a496f3e6221df8975f17cae43cb0cbb788bda9b8b1be5bfcf0ae947bbd14f492c22cf52949b60ebd5ba0367a3cdd775292f1bdf33d4abf374c657eb085df934d))
(pk 9 33 0x7319d8f0ad9b85a3c7c526d1292f0fa9bfc149cd37518732f7fc4add6729ed615ddc19c1cd92f339ad2c33ab4adaaccf9bfeb1387360ceb28d360315a6a463219d36301ba681b9dd7c72ca89bda918ee55667c4aec8729b1f31f5946a78731cb395c97898d6ed15d237ca26ebdbc67258d2299dfe5e535d89f495b8cffed894a689a5c8d2ba3d140fafb3ba5667725cbc0b91875e0dfd2325b580ed90af3630aec4edfa490936df82c1ac6b33b89c5639259831f4307f9bf4d1590d2e1f155927af06e713cbd136ebe9dd6d43c92da577c212786e7fb8407834d884ee898c22b25aa436df677da4359925b203dfb88d33b6715a947f4b129dd5a1fc6f3d67897d62bdfbe58359896346ff65baad27306a6769ac7c7789afc25dda265393065fc32ce6b3d1d83ea69997acc3e30b7e2bb3cdadd8d52b644ebb14b87be60c420d0fbcf8e5df5b89a5987c76e74533b88c9e95a924d00126facc1f7cfe8992c67494797caf2f13b745293f7)))
(br 109
(pk 6 18 0x16d9c43d340b9b738e79b270af6612959bf56cbc27d211f274f7c252db9dff4dbbfc25314857831dff3eff3f9423e6b)
(br 127
(pk 9 26 0x3131e2bc95e5c2d44ea5311e039239a9ecb6a2f55c8ae11ef9ff654a6928f4dc4bcb44cc44b419b641b8a0be6e492eb4dd1e039065ae16e9df12e91d4b7b3d904ba5fe16a3dfc16895bbdf6722a49661bd2ee25767baccfedd91cccb5b9cab41affa4cacaeb3c3f313ec5d20f2cc515ffd38cd25d6a2970fc9ccb6fc942ba8c1a633700cd96732a4e5a21ea52e895bf17f262778e1372c2ff2fbe43dc2225e4838f16e2720cfe4b8fd4678e1153dffdd375fe6e9bbb2ffa08454cdbe7c3f95c5bb313b74ba5321e3b5465b55273abece18a13b6d8b74efafd664d38574acc7a4cdd2b29818bf15cfe6233c9fbeb33be5675a6b751e2210fa5631901cfed1b1580724d1bb38980363dd68d8b5fe1464f9d56bbfa4ff906ad1ca8d59699fd9d06bada8a6e2b4ba9e655b6aa5bb4ae9a4bacb4d67210ef97718ad2e8bc5a53dd44c8786d33ff769da57691f)
(pk 8 29 0xaeef9ae9e4d2e7a0aa98e59180c841aaa48c9b3b2e77c9a9642628d9dac49daa928f2a111df3ba6d6954624e7642696914abe7c9df4daf50f10f2b649e9585777c37175df635526c2c1acb158a45b7631278e1cbbfb22b5b9a9068cb8a44c4baad0f1cae54535b26d0872c1b8dd625661613bcfcbf7e37fb2a50ad37066fc9780b97ed1692ebf568a64cee8996e2777dfc29a9502b6e253f864a75ae7933b95bdf6e9eb7e5bacd76291f12f3b485468f528b706ff14636d68450f77c967ae72dd38914accc64e32213fc5a1f45d260c72b351bfe253bbcfb2db24b167249625738c21f6ffbece496c9fe1bdac97930f8f56e116e96c7adff7c644bbbe1)))))
(br 93
(br 195
(br 127
(br 145
(br 125
(pk 7 25 0x1b625f2aacdd4cd6cb500fd4ff246c44b21e9a4ddd6af0a828a553fd0494a5308734771678a74dd0406dd238349a96309fee3d62af39a6f2f1d5c54f961ff4b0b83407abc4a72f5b2dc48f8cdb1369596cf75b88c225630a91ce416b4dea96e282a545268841b729513fc8ec6636d855ca0f1ccfc5d26884ac31c60a8a5f8ac720eb75968390f6d96c616d)
(pk 9 25 0x2134854dc5d4fc571ef190667c2a4dde7ec1318ee2f54ddb79e3afd34d3cf3f4a691f69e156e07ec6294f16da72c94a515da8a3d1b80d2334a6a7ee2079eaab3d7e01a294fd3d67582883b32685551b4134b6a7e211369537d312d4f529895ab60302fa5753715968b7ff9ea5215198e0ff4c2d3d8c6b21688648344beb3e8ebf786090e7950845c5bcb53d7921e4504ac60a15e97ff7d679ff173d42f46c331048c4e905d0f5b806259cda62e42bab3d663ae329e4210e1ae939f5863ef1b3d552c87a38831c91d4afc7022eb2aa2d374acb702e180f2a20ba4401b3fb2b2ddc0226acdba2740f4bd9e56ed966f5f669bb32e940dfe20c2b9b87ea66bc8f9e7c93c5d5d5e56fcfbea0ed8b54e8215e63a41b3e93a145d69757d97253e6f54ff9a4e7894cd969a312d49aaa2d53bea7e820ebeda67a3f0b57c71766ebca3725195cb134e694aa5d26b751c13a07d625c50e4a7de47c2b2ea09f3ea8d8578bb4e806070979754419ec9be99e7e999a7ec9b8fd149b9e7f0d1c933892ec723e4dd8bee304d0dad987764bda6cc5baaa8d9e1f4f18fd65504d2908964d698ac8552817fe8a255b18ef460115c43e7dbb662eb8e69cfcdd1716ea8b65ab767))
(br 140
(pk 9 26 0x25d66396d402f56a2a798e5c753784314c615908b596ce20cb86c1cc54d0add621ff9b61163102c2b20ce5af258618d2b3b7e0953cbf12d6f790db8293147b7d7080d3731d9b5d1ea7fb863eb822e6b939164c8a67adcbf6e9ebf2898b5674649b4d4f76946ce0b139e7f5cb7042735199c7e23e9348f603bea9e1f87beb63135da1fa3822dd47c86ea3f735f2c5b1ecc5a44e9753caae380d26a38a1ece3b2c730269ea36b926265b9c45a5b3193bc87b6ba4dda97695191ffe8275390fd46eb26bfe0956a9e916c6d300d1c5a44e5e0493913d72ed7eaa107256c9156c9b688e06e5ed25b89c912116e4c09d7083973ad9c4e5bd28c6f5faa787e158866ecb9233b4a6e65c953cb61f96ef7a32ecb62e2b2670b7fc4ea31062762d724b5c13132af056964ef2c70a0361b5a5184a5802dd36957c885698673da6ed38c91bb5382fda0ffdc918f3fea7d691dbf1f)
(pk 9 28 0x4493c17b953b74133dd5cc9a2240724f49d50acf2b5863e02ee958917fbd02bad6d61a94f65e2975eec2abfd354a1f2dcc5729bb5115b86baffd9814ba5faed4add67a3817dcb33694a624d753dc8355a470a8f921595b8d04ad0941ba081b9724257f98a9c399ec8e9c4bfe147f908b62e1f6ee90f73127af97082d4a57667bb4bacba831fe1b0b87919c7c1f3fcf72b9787bc52c7abf349d6daa553846ecd2690fbfd6c1085dd6ceff879269892980c7330ef278e5d959ebde088f52bfdeeb925bb4ebff8968ce233a0cd22a415f9e95b4a691e45628f2cb72f93bf169ae06cb74105ada8172e94d71c72d1345bba497ab902c14b3747c7ada5b511b2b20afc36c96e824b7b332eecb305979666b84592c1b5925a97a3c421fd31305b467159b19465a49bc85177d401e38225efcb33875c7297979e23996cf59eed3794625eb11627ee4917271547c5a37b3dea7d2724e08830d7dab51e6d2eb2a8221518b72d6ddf8e62a248e279213bed643913adc0a07e164f082791568b9d65e42dd8518b69f274812ad05b496edfae5f2bb3d23ee8dd93695d9584e33eaa17dd0f)))
(br 139
(pk 9 30 0x459b294fb3bf15d66bbb2e8727b0a7dd54390d2a546cf0e7b47d51a5ecf6339ac8ac9c9770752953e7d963db2a05c4e6c75aa1bc8dbdddf51938eb15e285555342905a8eb462493d77462feb45ff9f3b4a4a3cf631aceac64e0bd212f77ed4fd80406f5635c89505df5289dd6309eefc5b9bf0b21174f72ba28633637939bf4de108db95a59e4131ed46df82c6ab4d3d655c25724a31714c6b176fc522b22f0b2a5fb4be8855a97e0c171f2ec154a13a8c4a12b594c5628e6d242bfeba26c3fbb519ecc7ce5dbb9060fceee7e13b5361520c7c1f8797d9d546e752a9d7ba492a2913fd17f3f09b291736a954cc2bfa2700f5926ea844836236a95d6291347d522a98cd94f3b94944c9135cec1d2bd106935a7173b8442ffc4f5c18c9dba5bed06b069793c6be10bf3bd50f8b84f2f25cac5f8775fb065d05b3fb48e97b88deefb7572721107e44529384e171449ed6d3742e77290576dd4e1f658c2b929a45df7ab513b7191d3f67b8a262905e2b9c23f413b74eeb6828a6289bbe30ae422eb05a953f14d6c985228deaab496e12b5bfe09276315b06177bbbe0a35a69dc253c7d724f2134d694b4e1f2d)
(pk 9 44 0x7e5bb0aa45aaa0ac2d34ab9ad29104a4822cee2556c9a3d051705e0d67a5e1d45d9c4becdd6cf05e03bea942b96d39f42e3e6b839934e1fad4b8d3cbbf2385ac60aefbebfc3dd752c4c2552407d7528944ad38957aad34c4cee9733bbe474b19c441609bd7f3e089277d4b9062b0f8b7760d9fe0b239df8402e93a4771f79f07c7e2770a5d6dd6470595fb41242aed575c5d85e502faedda7084ef4a0b19fe10fa5d6d4c471699d860d7d7d88504ff3ab3c5597fc9a6b5bf1bfe1a51494d1ebbc192628e11dcf641b9d4dac0a14f5fb64cb71df4920853fcd68f29d382e8a7a41a039ad3776154a1104a8d544bae1f67b74e1973ac4bbf2953449a94d69a07975a88de33f5eaa8c531715a5ebb0d35a177fe2e24c5f75f4ff05b7e1f53044956dd6e227ed0aeefb7f1425297be7705555b8140bdf2d16c9bd705f9385ae97129bb271319fdf7a7c87fa9e7b8bcf8355a03a5ced97a3f06bf)))
(br 186
(pk 9 25 0x154c5468ab65597b3c227ae2f97340a4714c7cc5a4519cc945709fd0f16dfe15428c20d94e5ecf25f038359f6bad8c4be48d693dbbf394bf3fdd73f23d8ca653dfd1415ead2e54bb06dfb84c8816db067f3b983cf453d32d315d66aa5fa5e5a44c53b3552a98767963995aeb19088290853ad7a4bfbedd2b5265a298aeb677d0f24ca61fa7812c3d208da9a38a6a7aaf69b6dda9f8b526c6eb7ca8dfe29efc55eefd99e3884220da5e4744cbf21eaa5b8f1e7c7ea76615da0dcb7abec15a78ff7342eaa0d0fd4fbc82f466ffe8a7ba51c98fb132b8b51858cb4cb16bd54683a61977df22b8b5f76c3dbb5898c9628d8348edd550ba9d8f3b7ae4805e32147e3b72d4dea15fecb3c3375fe4bf4c2fc215c5bfa47692fe2d08a621e146d15f546392d96b3a2b70bac63efe482502771ddfcd2ff14adcdf996ef9eb7ed30af0aeef8c8b71986123ad3d168497018a5ce1145eb29efe49772dd366b2558367)
(br 87
(br 240
(pk 8 26 0x1eb8857aa08cb51789a167b7e1510b767715133a3ceedf89cc65efbeb266d583254cedfaec87be4aaeacf0cc7a7e7ae99afd621e2a49eeefa538c22a8521ecf69be685bf2565e36e3e464b44a5fbd4259788fcfaa195b10f7725477d2342898aee22560c283c32195b5308b14c2d508eb132dd766bc1127595b20c5b3342e6b2d837397ed496e627abb43cff358b6a62db38502d97853fd76dfb5fac95287759e0b649fef52544b1e67baddef249b0d9e925bb06d26b75b7e53256283287be89cce9f92a97451283e77532924463d56fd4297bac978b74ea9a6c9794f061ddae879c893abcd1cd97f28d70b764be49ba772b887bd0cf42cea4a6d6e26e8227452dcc50f29ed)
(br 231
(pk 8 30 0x7f5c14eea712bad2e327ad2c650942116e74d8a4ef1312b7933a040bdf19cd22b47af24befa2647eb8c2973bb192a27979766b946d7e09f5c3e97168c9ffa125579e13d4ee62254bc4e0e2422d8cd6d29743c31a1698a05e0e249d14ce6b3ba05365b2fdfcff0c8146513a10c929d4ee97158ae2ede4329575b1a28a5027fc981b21e112fcd67cbd4b8292f9302d3bac97f7c1cf5d36e50a9e82a2662fa4ab19932d9c631432fe24c165ed70130aa5c0689836cf478e4657612fbe8785bf27fd0a058901487996972af2928a8144d2f50b74bf12a98bf31cbc87efca15528e4adc6335c9cb54f692990f2a52edfa2ab4bf25eff3396e21ed66bc9e0c43ddf60d2615728f57ebb2d91326f1bad83d733d83811e380c229b735258367b7ea62994c1)
(pk 8 31 0x5519ed4bd5951a6eaa76ee8b5ce8f035ad0f16c5b2e625305b5e7fed70953a78ec3a16903683f2a04ffa84574da045ad75f8d6faf40dc4cc69514265ce97b0dbad4b4a3c4a292fcf4efdf3fc49afc8798ebca3c5b8309742ce49ea12558344ddf04a5ca7765defc43d6e3182ab5264dba4f6b8453662531fed375ac43d2a29bfd3f16e5c5fc08bfc18f1cb453bb75d264e79f898d73bf68c90fd214f48b536f4e556a5f242721fdf24e292f69196321fbf061c6ce29922878aeeb6310f292495b85361126cb4f58344d2eefb7f76046c7122d97f27b94912d0b5e904a741f5a0960c29ce97737ae6777f5218cc215f2974fd07768cadba0809854f4571cd93a57653245a56c535f8e5bbdf9ae9797eff3bfa935cfee516d6897bc743e847a15e84878a56f23)))
(pk 8 29 0x2d2b75254a5df50253769424a90f5b3b9ac566a407255130b4309e3a0e6380f4287861ed0c3229b75c90ac87f7ca11533ca6151cbb487bbfa4ce50bbe6769979a487889e7dfcbbc18efcbcfe1540942b726a2441a85468a2735a4c4bd2743df35e05f270a1e899fd835f82d09e850f0aadc5224f25fbff4bd6927f099e5a76b592f793eb173a1e21ec7768f06e5dab52a5de90b6267def936bbc194c6ba1f2f1fdaeff24ced0ae27f9744a7abca3dce2d59afd86108b6121f50f13743ccb0997e656a873136bffc39c3024ae41d318456cf9329d4c5e7beff026ec43c2b536e9ffda53d375da38bcbfc5a2ba2643d2e5d8fa117e97b2a9735fb5a4ff77ddc2a94f206d3048b7bf42ce5b8f87f8f9df97989287959d2a55913a047fbf90f708b76b3b92f93bf))))
(br 127
(br 139
(pk 7 27 0xb926eff7f69108775c8e4356ea32901341c0d0da469149e096fcf9d937e7fbe6b24b18e560ff7cf3e397d73522ed06a4f5577e5e6fcb7e102a293521ab7bb0c481b76b753aad70a5e3fe94725eef8a49c56a5ecf4ba3ddd7b548b8546f949e29e14c75ed5df48b3eaa272d1f27686c39a75b630a95aa32907fe993ca8e2644ea99f27a2957840da8d1cad2d93)
(br 136
(pk 8 31 0x4914a0d4e977298c8db5dbf555b05e970a74c1d0366e536e98fd45babd4eee031f38c1d53aabd608b6fe2d8a4090d6138d0eeb69a6b888b7539f354b479f14eb8c6b6abd07aa110753f4ba9e4c7a16bbec8925a5c4c9b841d56b7ea72b1fc9cbf1b215efc5aee07855f6aa321f08b94063a85557beb0c830880c3f1a14eea9d3f39407ea0d97e27bb51a5e3a9ddc2d329b9a46d54891a65869371089a4b4ab4e41c3376e116a9e5c5b3ed50d97b5213455122dc6aabd29d2a5fcb6a7abb13aab5118e2d7569a9c77535b9b28e1c872f4575a24a2a8d4ef544a4f29ddd8621068240653cba4ca62d1847f279785)
(br 140
(pk 8 26 0x18e5e71d351a0e99eaf2ef812c74ba0a8dd54f1e897474933ea301cbcad4bec8242ada9df79f3f9487777dd56d5f52e296e8473c7ba90a97af3edd0556442b724bbead47a8cee5a2dcee0563c20008a47c29bb11e5bbbafc2a80c6d5f6fb3753d79478f99f5d8bc8592e17cb52b612dfcbf7096e8a259096d7916f464e08df116bcf82576cf1b56361b5241a3d4ea30697edf8ab3b959ff238acf3e4b16bfc98e2bb5b568c254ab2567e5729f976ad0a5ec34bb14a7ea7ef85bac9341aabd8d3f76bcf80d4f54148aa5d46efa9d55dad97a38bd2b2a88853d67c8b6157e33e0aeb552dd4e5a148e38cad3f8542815d476d35b5397f263f82bfa672a42d3ca7a3c683edf9068f7dd7)
(br 134
(pk 7 22 0x6ca2f0aed376b4f1d6d3f08823614b4cfa7395b2ad53a0f342d4b5e8e69685bca5b320567cd2ad7287cfec36a5f4122a2d86cc68e193d0899f27f04c6b6522d8b40a3f260fae53f26a0984f1977ebbf099b5c7a5a156fc8f2f0b6eead41088ac04c1b238165e7a67df5729fb9abf)
(br 137
(pk 8 29 0x2ecf93be7775310f8eeff7add91cb733adb999f2b87671847955a5f973c77a7976920969320fcdca90b9ef906821b7789bb76a58d9bb25985a61dd6efa1f714798b2579dafe32027643ea7ae54ea48ce96a4d1b0d8848d06fc6a77658e72d6997543be31cca7a3f2c06f199d7091c68c80c5bf6a9d316ba8d8f591ba647fd05a6124b338ec71c7a3654aa9fd22a7934071bdf5b3e45473d9f3b514ee4155cb06c568f70bbebf3b464448a47baa5dbacf3fb4cffeb14f11b2a5dc22477d67a29975a06ccbaaf533e035cb3cad7fbf9c644bf47bacc3ef87dc32f)
(pk 8 36 0x2d9f40db214026eaabc5bfb15bed53f4891b13909a9d49b09a9ca916cc8a76c851cb2c6178e051906f2b522df0974d947049c7761d710291b4fda6a781d03459d249e794e22291ba52f42dad0f1c4b8d1e94c593fab7ac236bf1a7188e065b679d40abafb56a4c3f2f0b40597b1da5b64be4c4d29053f56ce2789c6f553a7e91169c76d8c82f076e49312c2149cdd6d1e978f87f659ebb89c76926738e1302f4d24cbc5b9123e9d3f2444437968ad930b4e81f5bbb24d7e7d46aaf56b0d2656a3fad6dc614fcf59fb22d94f2140ea99eaa29cb45b97b4a449a3091db78e4adaa5f854fcad7a0fbd60816ec5b29a3))))))
(br 139
(br 125
(pk 8 24 0x1b3ebfb6f60d22c2a2d1e784370767afd9d1cc76aa6ba9e7eaf98c6477224bf35023ff7c2ff3c5f0d4bd3439b19499e951bb9eef9ac15f51c2feba5dce7f7d11c3a41c7d4c0d9f4a546e22d2687d2f1357e05aa4711f862620ebf6ba45cd24f2977d2f9188e899388be08c8b5df3589dc5567ed907c646bd76594fc2ac8e60506daefbdd123c354fe5389c2a82dd565aff429e6f68fe2976c5)
(pk 9 30 0x5ed6c40fbb409e7a9ed333fe8194087eec35daa616e339c9c16ccefcdf9b72f636e82f67b3abe622505094bfda23a59bf11d72fb859012bdf8e396756e15a5e5b0d922f5143fd4eb42fd3c9c471e433025186bbefe290362915df429cf0d3fbe8550291a44fa1206c1da6d97f8ffaa479adc23e148f206df59d9794e976e1ad5f9557497aa81a669e0fb847291565233f8254ebef689c67ea41b17d2f7f88d9eaec4eed2ea0706197d4be262997e53ace9f6ef3d1325f4f712a9282f16cc843da29f09a6532db1b3d777e2aa5ebb410fe0df25f8340de737f130516a044e29620f8a5a66eafc4e0d9ffed1ccc5f52f5c0256cbeff2fc52ef834d72e3742d14991da8c0d33f9e4bea95abf174fe124bf9c3937f2f1f2f2296743e7f518e417c4cac87fb45376a5eb9bf6b1ff2e65e92dd15df77))
(br 155
(br 125
(pk 6 23 0x899ebcb37aa152336dad9ed93bafbac37e32db895bda0f1cb48ebeaa3e0fa26277f1ebf2610760a6f4506cb66b3bafc4da244a0754e2eada98b6c6477346d5472e1742f7c95)
(br 145
(pk 6 22 0x75d2ab8c9a4aa6d02037d569e9aceb2d2a85185ce095464d01c953ad82716c9cf31cb84adf935c5f51305e129d138a1f)
(br 136
(pk 5 14 0xbe15c5a6533b98b496c9b2d47b6c8e9745)
(br 146
(pk 5 14 0x19ed735a9ca61f7ab180d029b2db8a5ca325)
(br 195
(pk 5 15 0x23aafc199ef5723bad8958de7d8e45f5a391db83e1758c7a57c61)
(br 112
(pk 5 18 0xa3b4d83615aec52ee729fff35c76570164956a24bf69a2925551d46d225)
(br 102
(pk 5 12 0x124075589d5fcbf15efdd56556b51863b5e91c983e68d6ee53)
(pk 9 32 0xd325be99e03aaeb129d60cefe03dff6f11ae047d4bbfb078c3b53ca451e977a2f9fde7d22a7940a9c76d3c989fea8537e3192c7364791e62eb65a9fbf633d17c2a6c6106ae9b6cf715f86df6e95b14fcb48a9e422a32fc3ff16b47b3cc6be214dbb80eb12d739831a40df970660d896d362592472fdce77ad37e0a050369924b52e4b2db0d4f4d97ee74d29ed312b0c064b1f23d9e2f82bf98391817ada65f8aa1524cfbecf78956f22aa3f0676e717ffe2534bb9bf810026dfe134dbbec7677ed31c612fe3183aae2ad728c3cd15b8d6ced0e6fe8139134b43eff3cfb7e056373b396c5a635f3b87cae2f9acf5365b16894efc26fd4c1df6a8d1ebc90651fab19e38364d40bed463992cd7da7d31f6e794eb8e67f3483dc87b5bd98c95d65f047b7117e780c077b69c37bfcfff13b534e24a29ed7d6004c557b54965709b0608979f73b95a71d50d6a308a4583f933e4b7fcf9033fb9a2575e9efcaa9b7a0d157bb5fc76570f55f47b8d536f06812d88dbe8e5367a6b768f92407b1f68ae81088c25b3585244b47f8d7a4f43f5a35836770faf28f02a1b769ad7cedeb068945a0abf318eec37d2d53d7))))))))
(br 151
(pk 9 33 0xad0993ad3fd9ebe2bb9a47c68579724d1c159f895f29b0154d57be41b4fd052eedbb1da151a46c6bf68c2cf7ca7e9746c0907ac5f29b750291690eebe0a9fa34c52f5a5a23429dd9fc5145b670bfa4d7e16b3b414ce257175b3da69c56eb99eed538360d359dd36b656bfc8ed2fe07ccf2e8f45a316fbe77c9cd7aa0aadce10b7a5ad72033e5fd3f7599e4d48975a28ec07544a70cd9f8eb734ddab94fc4a5b85605c4d221710d9d6532da6e4b4d97dce5bae515c304d3f48e6e94c1783634a6c421fd7ed7f9ae27faea6e1712deb46ba9be5da250ee0b85cd564b7569ad89c57b556705b5fcf16fe5a669818b69a67c0a7eb97594e1b244ee48875a6b973c1128ed09e2158d389f23656fb4deb908b865ddfdf84baf95d15daf467af8bfbf47a28435aa7a6c549fe0dde242ad37153d371a2fcb99ee28dbb1ff54ed6711acf7a0bcb47fb3d4cf3e4e13f08beaa2d67c9e0c268b57df22af5382474daab6ddf5db89e96f13)
(br 145
(pk 0 0 0x0)
(br 115
(br 167
(br 134
(pk 8 29 0x6eb4816473679dd17bfe6769e644127fc4432f1cfedd0a984eb43431c0f91c18ddd4c8d2638fbf16cd38d9fb26992412f2df82b7b694932d930603bbe517439eca9c22dd1bd86ce96831ce869caedeb4317d6de0a7f5686b06677755908e8d9cb2306435e3927a474893cd48b48845ba4b3c7d92082906b59f0ffdb9742267da46bbbdfa4fc49232f214bcbbb49fc0f7d4965b65ba3c77a492d8986432f59e821144c1977c647bf91393290caf241d7433a4c1aed2406c49118fb60320c8cfea79f1241c1b07907cb20fba7ab776406de5ba140ad61eb1996e9041e6b2ef652a1e38a525e9a5dc1b4590192a6b3fa082b8e53a9306e4984a9d72fa19c184586dd3fcb47a9903d8c39bd0740665853bb76271165684477dded)
(pk 8 25 0xed7fbd5a97fdb65d0680d2605351edfa1f70885ce3d5bbce0e91a83f5c27a5d34c93f883a331bae78ff76a4a8cea2ef1c173efc49cb7a975c27f0f821ed67adb9ddc0ff6b3dac0a6ff19dc525da788276ff829dc0adb630fede05953ae1569ce7692c83518f90a9e5731bb4726785a730e8ffed85e9260dda1452c42bff9fc834996d1b92d86a31d8e42f789759db95dbac6293b9ad9779319dc627dc19dc7792dd06ab43e8d3e9d58dbac33bb855affcf00f67f9c77eb16c540dca63c32c298c90141b25116bc8a5ff61b9d517a9de260366b0f96c0271aad4149cf5e4ff14a9e95))
(pk 9 32 0x613c61ff4b696b0fbbbefb57953c8336399bafe7fd8df64192d367fe255f1e18f4f681bcf3fcc706498d4cd2c77e29dc8e43b4e6d28f2a20bca7bf0ffd14e9c78e246536399e9194f6f7c98f977e310d32636ff9c63320d539ad4f24d717c9ba1783ad90fb4d46952b4955dbe51aaae2f4533658d791ca34735180d368376937cb8aa94922e2544524a12938dff89417a98c35a6a7949a9d55ba032687db263e313176d22d4ca99e38c2bcb94321b499fdcea37d31358e44e1f5546a6c290730986e318762aeb54f262dd4d98d2a2084cfc0978e0a375be7d86a6aa3fe3405e0792e79936d9e9a679fef3f2667dd64da0525e7c6f46825f20aaaebc189c189cc5d9b13a4cc80e266782fd924e984a3e5a14f70f69bbf5b2b9169f64ad9eb9a1dfb6a98bcf875ed290bb0010aae54f5bad03e4b5e59639a3d367f7098fe988b56d243715167d3f34e9c1f059301b9bc150267cf55406d920e121549af2a7b9cc452a34ffe4ede57581d2723d2a8982f2b84aa09933e4c06f94fc3eeb698aed911))
(pk 7 26 0x9725f491dbb4f2f3e8f6367934d37b1891e7064b9682497ad26ea78699e964895a4c7a1b18adb99c4e7706ad95b2324dba5216a4d4c26c6a9ca7133b58c64a646f9f2a4ee62456801258963893ea9df92373cab720194cff19eb75b33e347da79aa04c67358f3bf)))))))))))))),
(br 140
(br 146
(br 160
(pk 9 31 0xbe25e9acf17c3b15017fc6fc3a4554cfbea8b2da03369f22f387aed85545a462bfe7a0bfdc4fb3d011db9d3f2fbfe5d918cf5f0a27f4c6de2a96b0f172ca91cdce5d5190dc29b9cff78b65bd14cf975ce3b516d3ab8b38aef7b97da41df0e16810fe2a68b7ba9a4ee9e6b28ddef72fb3b45e6e156417aae978e6392f8da9fd36e473b55e61dce9bb4d4680bffab2297cca33c4def8755c869b91df44d5bcbad280aa9175667c8b66439dbfea2cef0ad1921734fc396cb9b39157c7305e979be4be04cf91bba9b79e6d9dbfea2feccf02faa0243f7938273382a8b67c519cec1e13ebfae166cf6980b9e5cecaf3bc2da927f0eb9c52389d0928148a371b579b517a78e97866db2a62acd5791dfff53d4b6ce0bc0f19d9e1d21da524612fcfeaaccc7b516d5e9ae4e7975080c533a47bcef5b27e1d1ff4c5ad54d6bc741b7012dbcc8ef79b49a5fa7b9acb23b02f53bf4c53df3c8e77f39df254582b440b40a4939eecb2eeadaf428f)
(br 166
(pk 9 25 0x67408677d76ed1659acef9ed6c1b2e45aaabc4387e8dd6c220bc9c9740b68d7de5543c917d025d40168aa844977a8e65491cbad16bc229b93bbcd79e2f8ce978caf7738372c4e500e79ef26020370eccc971f5cc224059de8f44dfdfbee4f719da91cc513b9d723ba1244da5496a11a116cfece40c891f19f522de6a33958a11f3b19e2b08fd4396a679ed7c877a275db94267abc5bb913a4a03afb624f793ef70f8e7e1d6f405a5a21aa1d1bc5552e77b7b93765a02ce7db9025acef2b9713e6771c871562bdd9de87f2fc9f0973b6f5c9eac20f22aae6faf81f5bc80a1a4a1f5cfa35eb99f3310f14be1a0d63f023b4393e5fcf1013b7d35f56cb453fa49b7b39eae473a1824121d7c0733dae2977cb504a056f38e91551aebe33c7d91dc96b0e3955cfe4337cba0ef3cb51f33e2ade2d45ac0975ff689cfa3703dea3db96ba9e5014b24e67d520b5cd65c2e65e1c4e35184be5a8a90ef53d6587c3369bed162fa04b927979cefa678f9ef14d71f89d26845c9235a98e818769a2a02aaffa85a3de349fd2f55e4320e8c555c8e39880e5fd4dc65b7df61c9b272e86537c7c6febb3e3)
(br 174
(br 203
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 145
(br 196
(pk 6 31 0x23f786c3a5d046149e76a75b6e91bdd8613ade70bf90c27fb079d223f382c0f24ee749ec309f6c831946ffb90f521d9c84da77b90dcf225d7fc2743eac25cece74cfb1984f425cd3ed1)
(pk 9 32 0x4893ee7977bcc2ab4ba20146e3999f73bcc458ed3ddbbebd29dc70837a079c76d879cf2f2a91a99c3f271c8ce915a8391d5ec393e199520929f45a6e43beb3a85793fb5668d8e78737f52f301f459437b1a95209272463cd489dab185dea106b2794791d6a7db56e74796a10c50b285e6238f4ee5d2fedcbd9ee59ecb93b9d863b60131c1ad3873fb563498f0edb672a4121559a82cb504f0e3b65d168f509ccedc33f45c3e78978ace99f6adee8dda6bc8ec8ab5738d7fe516914579a5ea1678faa23d0fbddab7784f423dcf5d0cee794402caf41c979189d50a05ff4791d67e44a2d6dde2d53ecf1ac011e922b5d107ab6d51657a041aa75160b7fc3f1d0fd1e5d7a0756ad1abcd5a2a3cce7a69f98d54eefaa478b7c0155ea70f8f042748a46eddf5246ad355dee39798a793a9da6abbdc72f35bd1eef3edeece3ed9e8b1ce4fa2339d9ee97b3c6aaba84fe29e1672d167253c9ca70d02ccb67d10d4b7a46db68b3f49b6a2d9eb6e426ef48c24973bc25f51d53d2fff8c7479f59c836887426cbbbcb7f99b6098111d787ea2abda28b23f8b01))
(pk 8 29 0x1dd4834dbffecf36fcd020768480eb957b93ecfbdb7abcddbb5c9c79f792eefdb33c396dcb6eced10fb2c761fbfe6deba0bbd1fcf25088bb74f95e32bf6c0f4f81b24eb99ca10ebecfb2734a381d8713744d14fae6ccd735d9cd4cf36e3af4cf02a2730e09a71aa461cc514f9e39f6e1f938b981cf4ba07b49896ac121fb2e4b4c54492f60224c5ff97b31f44353b03f35048ec6643a9e1d247e62d5360d8ed7b55d4e07c78c7564e5bdbd40f195be1fa462b675737365c9f5506d22f7101ab93edbc1b4881b95ae6ab24b9e88abad5ea0df9bb73d670439391e3acf1cde63b4903cba8f405e81d7bf6e6731c27ffaaed1fa0df675ee5cf491e795527c1acaf6783bae07c124d9d86d22e6becfb272f324928f434596f))))
(br 184
(pk 6 19 0x35837b275f89f353d20745ce4d23a1d79a0b4cdba78ad72a949aebea78f35f5996f21a2247292dbdae7a8f37ddece268ed2cea20768b)
(br 180
(pk 7 27 0x6acf97faf46a435f9ada2450953973b921e047adf06f870d3befe3dd59dfef16fab8ca33cde1e5614b8557b79b9d577aae63c6196f7adbf721c22d790d964503de64fafce386dc4eb4d4e5b9f8d6918bfef06bcc5bc453f2da06448b5447c9a12aeb85fa1ddfb647b7cfe8a275e6ab9f5425bc9f922fcd4b6f7b309737d513afab0a3a4f9bef34fd66ce4b937672e7cd9e8f5f)
(pk 9 34 0xbd945875a927da52244cd3f68d9b48efb0ef63a39a6eedda26b39f28bd7a3c87db5ca84f321c4ee7a2ddb8f6455453709d7cba47dcb5edb35e4fa3dae9c8fd728b2aeb9ada2ab8ca871f01b7a03d3e6a3d3b36fbcbc9ad9f2de4d3e92e93516a011bc9c3d7c753c9c721b6ccf81e802d17d7a82bd353ed78d4d63f8f8699b4949e13c81e9fbd49c273510f1d7e382463c402be3a7ef503c4765d46e7cde0d53f00421c8337c75eb17806b5e6f51bd63a270772796881bdb83f22f02c3a919be8139f137b78768bd46a638b783ca8de48bdebdf14d7a2f3827e2d3c78b789e8427e1f5d7e2e76c13bbc9b0fc7607bd07fa8824161f7e386de3a3d67efc7a70df548706faabfdb09c1fbd110f63af52a2079fc17793bcd5a2ede28474d74ff6f50cad4b49e9b72e39554fdeed18a9f04fb68baf16f037c5877aef4d1ee878b1e0fc1343df))))))
(br 151
(br 198
(pk 7 25 0x1f8cfa13d051f65bd7934ee6498af387ef07f1b9744313a2944513de2881eabcffae0ae1c87a134c555e7a5de702c98b79a7df4f1cf9e63ae596fb53d26f569c79deef8713aaa2851d7406459dc227f195f22ecc11b922e794ff52e726137bf4cd66a269c58f4ffc9b7c125cd4abc7d4e67)
(br 204
(pk 7 24 0x818b9e6713aa7b4d55ff516b324cfbcf408d5548bc7e6f4fc9a7e4d694884fcd8ec86f51374bcea917b39518a2a9aa3927fe5509a43a7ea82472d324765be84f3d789bae228ea4fe5d577228d448d55c8d4234dd584daa5bdff285ab7713b66229bcb78e66ad36087de783f49a9f14fbb937c2a9f21ffe275ab4593b8ed95e4e1849bf3d61f)
(br 166
(pk 7 21 0x229bea16b9de4cc1b21917ac91d44828e4905e494ffc8ec870b21eadae470fc9c3da88ec1b13380815f97a1c3c863da2eac734b996cf9511d899b51194f41e269a89f26b56a2d237ac98824303c83d7266fa446ab790f9e22a1e0b5e0d899b5177952d70fda5f24e77ae89f67)
(pk 9 33 0x5bd0e33a09e755274fd62916f353aecc7af5bb8ee76697c94546ef3ba1df292555d6bc86f127bd64b37df60382f3f849d23b73c88e407194b79fde6d737da6ce2072fbc59cfd9d04bedde8df565cd19ab378546f944f32924467f93fb56154056633bbdcc23bb8ee0a4c97354d1ea4f9fd02c3fb3edf26f8f69bb9e1c4ff7876ee2df464b5547e799e73526b9accd5d539f38e67c14dc4fd3df2d143f5a2c8e6cbbc3cc3c968dcc714a4d5574fbd78816a21548c6f48a9eb303d55ab49e8dcc7a71194fce3ad3f3f3b99f271df0e4348c2a5d40b56a124e99aa86df0e8128a99a00a9e4e7d3735a4663e789cce80bd4fee7516b37fd1ff4f36799e915cc5569f33a02f56de268aa46a2c1fc7aaacccf0da911bc37a03ab13c15387f3f34f989b6635248514f98e1b702f078ed9e02682b31bcd3ea41f3aa208ca6aca29f2067e8745933ede4dbbeb79ea26a0a7c4e3ce496f219fc6fcf104e2ca47267989f8453e4b1bd2313a850e7a81cff9eb8a1f))))
(br 161
(br 166
(br 125
(pk 6 19 0x7bf797d0110b5ec6fe7df710aae1190d150fda35f5e3cb4c1f93c5d399da1633fddda8e219da4baddf)
(br 167
(pk 7 19 0x3bf6c50edeba02911f5c96a80b9d964d0786d42c8bf3d04edc638e8e508a9ae6bb4c8b3c1283c8cd2d735909866cf41cf55412cb3b450ff047bd0b9f0dfae66717b4491918c917adece4543bb59e7b8fb45f4966deb8ed27ac26de37ade355c8c67ab6dcd71efb8ac6bcb6de09405231858d073de441b7788f571b)
(br 174
(pk 8 30 0x4e26d1df5a21ff6a4f1d9522dfae0e61cfbff6ba6c2d47c075567f6b534240a0b9557ac75d089c8643ade16c6c4761b9cee26d0855a63096f058462775990071f35fdddbde55e48ef141f1083ad1492875d9cd127775f1ce3aaf0a9fdee11b56d30e6299eb7b5165b3a6bf79348a09a12034cc82cb3ab3ae4770e62b5664139da84678bd61db5d5901d9ed1e70547eb0eb2b92589664162df423bb38f9f5ae76b3b0d9f8d8a66e72858e8b226deb9213eb39da073b56c97cf552e7bc4573d0bb7fe16bda27bd85af6a5c3e91af54cf9706cb7a462dfca150b5ed68b56e755d8d9daabf6c6379e3b08dab6987e777fc7ddf024d1afca7fea9357b324896ee497cb1ceb789c236afac07f4cc99f675d)
(pk 8 24 0xed83364bd5dcbae772191c3dd772ae43f863d36a45cab92de9934ef2663de8467fbc8e77887db04a1b981518864e809f6283f399042cdbd0648d7ed490f9936feb0c741d71bca1409acf4b6e647c43416736dded33bad501103da7bd0c519ce613858d6ed26e6bd73b1f75ccf966b9426bfd689bc7b058659d018bc33b57b636dde0b238c23bd33227405140e2e8c9e9afdb9e7ba28ed967767e363e9dc91d5eb82c8e8aefc92843322927ae5637d754aa7acf2aa696f33ea269356d73fae69ba2a8c237b8e50684a1551f1083f276a27fd9cb79421f5f1cc3c9671c4cda8bad2e820bde914ec1bf57da45cf87))))
(br 145
(pk 8 23 0x22b6c75d5a113648eba14b34c742759f0a2b6b99d79e277d1a9b72614756f325cffd08e46ae54dc3e9349cd08a2437bb522e8e64c884e19a1edc2ed089f44db8a1518126fd0ffc910e734203b46448e8fc6afa4d5bce52e26aa13077324d671f023456dbef487df45113aaf0e8a8a7e3ae99c713a321f7d55eb6f72738a14734b3c8a4cd2b7942fe31c7c8603b9524acd5e5d20264bd96a829fdcae6193591954eb40cbe79221cf909b3e1996ba5b7a286dcb6e68e955fa61564e43e79a6a93f1f8ce3e5d143a411cfd053773e60679416df2e3283b0c615501d9eb97fda38de3)
(br 172
(pk 9 26 0x4555cfe2ae1f89defb68abe61e7516f13fd80e0f9dca235f6d558de7851454135c7dd63533c515f4b1af574fe48234785f8f1f30f5d03e77492abeeb9749ae692ebe9f9af8d89c8fb650fdbac51d589a26c52f93a26a28511f4175c98720f92d860f2ba399375d254f6ac5108d141f458f0e7ec6109d1c93d62de2a0ffb9fc77036e3e39beb565efdc564dd7138462dfd67ba39fc777b89d9d25f675c5a12f680935f68a47410a9a8f745faabe378c8be7edbc36ed3825d0fd4f2459da8b6c96c351ac2fad7af7aef71bc2ae0f298fac5ba11a8d7a286191d5b6b3c55fab77a2a69a504846df23f604de67abd7db36c1e8dc679105e8bc51123afd611a2d53acc6ce35158511f4fdf6fe1b7547e8bdf655f1b26a9e67758a22b7a0f5dd5713e93f8a255cad145bd2cbdd5357ff2450f9a2de6af5c4e48bb854426b84846fa48fecf74710cd54f6b115fdeeeb93ed)
(pk 8 32 0x43828ebe7a1f6c48e987f1dc613c047b55e34f1cfc27a78bb1e6ddc8ed2dbcba7eabf1c12f79643f99570b205351784ded34d1d03c9ab93b67f8c04c07497993f8feb5191e4fd0136ced5727fcf38c7b09da3f6877fd9c20fa718ed5dcf5b1da79b3a1f18f82afdba5d702edda95ed271425ed9b73f2a4c77282d27bed46faa7bcc9a6bb387c918267ad9e7012d572cb47ebcdb6b9b40f31d1d185ca9126aaf404b53ce0ae51e48b385e19fb5b6f44d634fd72a141ef2f8eb3cc9c6bc3ace1f9d714e5bda7ea78ced36ac4fb679c3887ff35f51ed3b62f2d596b94051e81378ce07d9f5f1b))))
(br 166
(br 91
(br 174
(br 162
(pk 8 23 0x2a955c755ecf8dd57a083a500e9b45ca38feebd9ca4cc9197122abf4eac0848b6c655008574e052e0e8c81d82f49139522a18173e1a7025a8c80ed44e7c7e27504c7ab90649025a80ed4bfe638098b5a15533eabdb78ca5da3de48b4e8b1e83c4313786ef6398675a666186b56ab923249719b67917b97cf03a36e69d1672bbc66aeb8564897d8e48ad8e3d54b9e8095a87d57d16ce904e7eae69a0c9174c78107d0e834cd9c39be9a21181b15f5c716cb53220644f4b69708d9f67aaf244ce090132191c91e5039158632d452f4ccef638f4d5a0796086df1b36cb535)
(br 127
(pk 7 20 0x9c87913be0d7511c4613cd8eb963239c559cfe2e8c8f936fb1491247ae09dfd59075cc36ba19a66775a0c91afd681245c7205e80eb7b3c3b0cffc83658e6b97d7c9745bc773720ee733b52d582c9ccb93b7721f405f20b699fc88b3211a2b3a37d14824fd6d5a49aece38eeb414072c3d8b9e18e1225dd6482d863d4b8712f012108f0ebf23)
(pk 9 29 0x2458e19e452322c3bbddf6b9ce760e7f5cec3f7a8119eb5d073b919031416672717223c89cb3b1c9af503c8263eb9011960491a08a9037b2e5a23f39eafd091c8a0eaac704f0eaa7acb2df0192490262e995711f9c1b0a9a8817a6f935de4513a0b2e452557ac6740555deb59719ef8e31dc706a91a48fbaec73eb5cdf679775af8e71cc8d743be90ee5277aaabac6a7b2e72ded068b1ae5cf7c80d166b87cc9035435cb77bac638acb97c6dc09e1dae5d9765a29aeea6d991d51d952b232b7c97a2da61a138f5a7ce090fcbdc534cc89a6a0790ee3aaf2d4c718ee51a96d7291b4c63c573e4384ef45435a2cd70d04fca4d3d1af581d73af68a5d2587d2325fac8bf27cbd1a8abfd38e73eeb69a8054f2751cd24cb381c73a2fb8d4232299482cb67035dc1cfd7ca2ae4b52fa6e1c9733a0eaa0eb528a3b688e6f925f5c8a1a7bafb1c337c70cb8f8d8273e89e1c7b02f791b4c757c8862905d681093ebf81b40dec43bd41c6c7abe77d5204877796f91aa90f8deb891ebbae8b0d75de7935cf6a2acacc3aaada611b52d15164b1fcf)))
(br 160
(pk 8 22 0x3bd1403a854675871389ab7bd4b60461cb6beabc9f09a07c6c83e78914d6782f078df63647d593edb53306a059e71cd63f26b44ee27cb60798de7a19ee566364f8d7b7149b409ab48f4c166bad8dfde117bc9fd5c3f689a8705824273b698de83a842a5bc9b43edc910f1543d643bbce39be93ca176c53b50d9cccc9acf0753776996d6eb1359dce8086dcf50d9f41b4fb440d9389a861383d9f)
(pk 9 23 0x9831599a8c7308b5ccf836f802abc7e820f26e29b7a18d782d7da35e6e84d75086c824dc5cb1227a93fb542e506e4836fd63d779f4361b70e53ee55c987a85261ca176846d103d7b4913f969a43a8403f5d7b1a9fcf52ca1fb515458cb949990e768b52683d0ecf84ce02eb06c8632e5d442743b2d1793e67197ae8a9a7fdaf42770de871f877a22683a073bc879e43dec0ffeb59223be993e8a872696c9b8145e3567f69e86a43fd0d4b68bfb4970d02f810b7db9e77889ae4bfd923bf5ccb929bbe884fe4721fbe0ba121d155732e4ab26b9090c71fb59f6c1abef832e45fa67b8e01de89991cdb0d80d8a3b4d22a7c0dcb0c9ab8acf1f35d9f1b0d40751baaf488dfda35405ea5a836cb7583e8baa31b27c2a30e7bef0de5af6b9d459592e91637b9cc7585de33c883a6b07d97ae17a693e5446707a6b1ffa0d61af72eccd011acc8ef6c4e585ff27d231a8426f8476e286dc59725fbdce475bc6bb2cdf41d0edbcfecccf65c8f04c6c87d72286cb9473dcf36cea33f388f054e9a361648ad96fa107d3731b2b46e209ec6fd599d0eccc678a6bed5f)))
(br 81
(br 174
(pk 9 33 0x1a901a2c9ad32de816d973de151d676d32de817a516ed09e05ce9b698cbbddfaa5f0463b9e1fce73b1c1608f4cec1f86ced46f90a4bed08e7fdcfe4149d58a14984bfec31f385f45167a4b21b260b6acefb7c96a766e1c9d87c39e1872ed4397b837fe773ffce3d5f1dbeeb784e217f103f42bceeffbb4fe1f7392e842fbb4d4d0800a59259efff556ad575167f3ec45ba87ccde22c88b7f77c72d5bd5ce1f0e4ecee25ade1c8fcf7ef9b000a4cf5c2aaa2c3c8933905fbfd6a41a5cd33619256f2e5da92c06b866e3f28bab987ff3fb561f08cee4dc3eff8c4f87b3f9c754d07313bbe6e5abfe77f561e25a6dc2000f3b0dab778374cfa06df68524ae1c2dfb6916997d552351661907e8b7bdf9ceeff87e845f35cb1dcba25fee5d15bb7e84fce4883a7a09118f6ae3250f7cd4bbef93d10dec97a86a90ed48f9dfd11db3708c3ee77f670724b80ef5a97fd73eeef836cf3bfde3b25d7f1b)
(pk 8 22 0xdf1f77c72efc6c233faae77491be4e2b0fcefcb2def969945aaf59d6ab42493ff42ef8e5f27f671012021d5f17f2cb7af6dbc80843b67da27e44d7c9fc4ea22d7b3ab6f33ecb6735211a583f15c9bfe65bff04ef0fc921bd592eccc76ffa8cea7f08d36e7271cc387faa5526da7f30233f79daaae92211581feae1c7d5d6ac4e0968a595522be3dc6caa7aa2c4293260fc40181397c9b7bd0780f25c7ed603cb535ed))
(br 160
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 96
(br 125
(pk 7 27 0x9726f5d8da6e395167ffa7d3b1946aefa055725c658a3d3bf5d458e4a90ce36839ee1226a7c6a3290fdf1368d57038faefd71cb7cab9d57de1cf7c8ba237f5293cd77a0b5be6d557b0a9b5a9729520b6992d8609709aedf157d539f813bcd4564bb1c390fb7846329fc6a7de29aec6b78ba619c8de118d6ae43ed)
(pk 9 27 0x287e9f75c874f9afdac6c03994172872c8ade4d1ec09f7bcf12e5c6c77cca8bc33f1cefdcc3812012be89a11f4a16feba1d8d86c739bfae82ce11881e53b71b08c5d76b3a5e6bd0a1ce719e7c2afeff3eabeb937ab45e77e3651611f292c9f3be1b69844a2d9c7b50bc70ca7bbb439871068b6708cfe1ca5b565cd0e30885851757d77fddf3b56f779fcd473997ee6fb3dc2339c9ff193e3d846329ab8777c1a4d99f0c67c6cc66ba92af6b987459fd724b06e88fbdad6a304cf1b1a8ca5496f338df14cf1bc4d2e861fdae55e5951efdd46e131bb59b53a810af4dd9525a8f5606a6ce74bab9ef590367bcd84eb8ca7be1b44ed3d68a0a8b3515725825da97ebb384606b45df7f26d9ef7c6ca2d8dbbea16308cfe356a4a933b441b145a8ce4f934860976ebb3d058dbb83f6387aa35c34efa13d48b585072de0af0371b618452f50c88b7a58ca11987ab3f8ab2e2b08b2dce0d6302f1bab9ee4bf566bd5c967d0d876880d0daae825bc4cd99b59da82ef79f2a42315b4496e18a037ae97a8d96a16735c228a93d8663957bdac2a325aabbd2f355f))
(pk 8 28 0x551954593e5d25bdcee5f08c074bcdf3fa590fd465bcaaced58bca5d030481db1ec9926df4045f676a43ab3bf8df77cd4809acce0eb2c0e33cbc7a826fead458e6280adeafb3834b7ae4734225d057db7a6c9b06e845b03b516665d2592e3baa0d09c96864dcbd9e3f95a4f5c900a4611bc8d4c3d99b5133e46fc27f2de5d31b5f37daefa7708c558103f37e36667ae6ba8c9a61e914149edf3feac6bd5d425d25aab332ae7b3fbdd05ff802205eaab52fa393ba00b5dc72848df5d0c40de4cfaa5f26b4d223796a55d74b21d3dcbe9307423452b1cf9a91c8cc5670f4865ab4dab517260fea8866a677879da9cfb4aaa17bb84fe6f93e1187ed5942ef2f8d4f4c3c6537c72d5c506c97266d444fb3e50a0ade4503942aace55979aeba32b9eb))))))
(br 171
(br 167
(pk 7 24 0x7c1d5514f76d8d854c844feedc37f591da35732bea95145ee536a46379aac224d2df2e5edbe26f5865ef349f0d75734c525c9a63ebf6a4c454db087dabaf6aa634708edac24f86c6de7c0419bdcbcedef)
(br 184
(pk 6 18 0xb3c6c673ab933acfa09ca81e731d5584178c66554d46482f213db5e44f9bc275179e419333d34d7f59565ef5)
(br 86
(pk 8 25 0x2708c51eda70f93e28eba2a5e04bf9af26c6c4fd99db2791ddfaa6fb9e41b2d59e3bb5626a5cd5fddb07f5c7adf028edfd4577e4c3fbb71bf9a39bad1e6debe79ab22d5145ff498abae865593c8fda3bfb603d35ff35ac2cf4f87b5777cb7b5ce4c84fc9b9daeaa8e8edcf2d45a61f1fd7b69329daee67145df1bfd60dd164577c861173c8d264ff54fa6f4759f0427e9feb6c43288451e979dcc3dcf21bf4c3e6da691d2799cb5476a9db9e820dbbe5bd9f051fa26607ac2cf6992fef9c73d4b9b69a67d1d41b916fcb)
(br 91
(pk 9 26 0x238368f411d837f68f65df57b2da0a3f56677aae4b790dde2664d6d9a6288db27d593efa5bd1e93cdb2afab8a20d164253a2bf9ab4943320c96fef9cded2da581f33ae03cd440780f71d8d996b809af6f4b633a68ce07f59a8d3914ced78203dcbda5a9df2db1c4755d1d6ded12688f4cdfc27d6f39f6f3c63f2866d1aba48c70d99fdf48c7bea7d8e9da7b8641f6f03f277d338841e3deb32bc07994f883f2a4ad41c91e5d7b0391d834599f022a366058ae31244fd5f565bd9e225c8a2cefdecc727396e4eb672da0449ea896a091edc88486c34bc8cefbfbfe55fb58d8571b5d179ceefa1cb60bd8d8544eb4db67747a2f26baf56769bc22ef67c325b1af573451d17bbc178c8f6c321cb88bfb5a69f29e8d0438f8d1d670ca688b26419a73a83ccfa09351d68fd195e64179356a16f6f9ccaf33f59f6e43b53e8bf5a68f75bfe7f6190d024928927be34fb5ce8e49870ef2c3b6d93502f55cc74db826f067ee3655c1b2396af55ca093e5399f1899d9d5)
(pk 7 15 0x31c9c52afda4b19f44d64b9dd0e723eaad5d45b2dc3ae1fd27db02769ef78caf61e339949e88b47147ae8a22633fa4dab77c72cf4308aff2ed1657a8b6792ece8ec124655cc7df1bf26471bc6535990c88bbd0267d66b78aba4c6be308d6f5848e14473df67a3cee65deaaa3b9)))))
(br 176
(br 186
(pk 7 30 0x3b71b739e945164f7a36438488428ba8ab21a8c8368bec875bcf7078caaba026b8a2e96dce80b45dc77d71dc2f3e9dc1d3b76cece70371bebf9d2936bc0f9ac76efc6cb7a49ddcd6b8d7d251769f3a64731bfb1171ba735e4cc9a2637f28097d4ed7c6b3)
(br 86
(pk 7 26 0x4ffbfb54e36f4a9eae76f34d366f306c8e07c36273aebb4d367728a2bb47307fbc8eab9a697eb5e4c8dbd228824cf9d5b782f76e6b3d1848e931be0407c2526648e9b599ea04a9fb35dd6f3824081bf6d71923a93d9d55da29b9ac7c8e0da868b107afbee717e3c1391ccbad1e8ea0ae4cf8a293c6d01)
(br 91
(br 160
(pk 9 34 0x21df4457d9b30f68974b9e726c7e093ec0839f3fda8b12d3f8cd462f0c70e37cfccfb951ea2dcf90e7b3d475a89cfc8921b6f06ddef7584cfb9cba8f22faaa82f1ed4637e98e7c68f21eb8c71554734b25d5edca9b82f0746f23ae5ce67c1b518f6e38444da7dde5d4ddf60901d8cef69d09df5463fbae68bbed8fbeb6b8f60f22827877a116d9d8fa3b1ec1d3f93ea31bec73ae28971ee19b2889f1e78df6289fe7e2ab5c8b7bd08a8b03443bac2d662df738c12d7408373bd8e119b0a26f73ba8b7a287e0906cb55097b8147bbdca809dfe63781e2de92ef5caa8de5134e8b5b1179c9f5f0f7c6624518726ec273e1459f04aae22d5db2aebe27e8c8f8d8f527cfe146aed96dce61eeb320cc45945812053fd391903e6d44816393617acc0f1bc69ad9d8876382f799fcf57b45058b723e5396a93e6988881a13be0e11075669ba7e28be97dcaf3db00708cd88d909bcc81b088486e121eae091ea397f1b31b6d2339f699ad1d21d8c114fbd16a8a6b41822129bb44c6dbd72abed)
(br 167
(pk 5 18 0x476b6d93f544fe664bf34edef2afa255e459fd72a101322bd2db9c87c6d0163)
(br 181
(pk 8 31 0xee4e972739e6e8f0fbecba80bcda611866a57a8b1331753e13bd6378c4f9ecc63c8db273d55e28eb7bde6b9e9928506e46b93d84c6a2c17b1b1ec28edb3e6da047b0f92c1d4521e84f4db1145e3d5850559c6c2ab21fa7587d15ac1e4639b6121dc9df611d5dac163b8256c55c86f73f8461f9769a38663d813a93ae48d7de23a4bbe1c4b10a0487bdcd9024fa1c224b6379acc81dbfa55c5d1f145c2872588428ab24b2721ddc178deef6990d67ae439eb5e87b4774db84653f82da63bb5bea85ce119574dbec50f88f8de890e27d03ae4323a6f06cd4f983f054240c5155bbdcec6d1ef5a3)
(pk 8 31 0x87ef945b0d46ef1d86a3d64e392dbcd47df1d7df5bd422ddc8663fedae41312916f71e823fa49e7ddece53f976190ef406ef7a881e4e32bc9deb046bd3a7c8ba96896613cb98fd64fc39ed6884fae0dacdcf915a2eb06f4c33a2c0e9be43ea2b7863a1d6fb908f0f4253ed8a72d6e7bc39f419777a29df7a4fa805d6db25fb5a3e613ea7415ece7d86db1cfbf1f8cc632b94c72db6ddab98109c247ae4d96c5ec9e5c9fa727f004d75ed75a26b8768b69866eb20ade8177a3c0ba104ef487a139f40168baddbe78c6f6db3e0d7f64f9943b5d02e76d99f4d8889f827981584cf923fa27519029f0b7b471b3a0941c9f2d9082f1bfbe4083db784f45a2f31ebbd422eb80827cca3a39a6e8f564277507505f58da99fae5a243c04dbbd83297ee212e844cf8a2a376b5f1b))))
(pk 7 26 0x31b1da3d0e1743611a2e310f9a19b0ab2451124d2c8f4755d02d101d45289941369afda119aeeefb3ec3cd94245fa37027d454309f9bb0813cd3b7448e4deaf54378c96ca8becaac6f7bc63607f791d576896c65eb723d5163ba323d4650eba1d14e45b45197db5865154623f6bbda2873d5f1147b438c22aaab8ca637a27bea4d6a3ef8334e7ad16b97d6f))))
(pk 9 29 0x6719d6a538d703d1fb6fb77cff42f353cf3c6c8f723dd764487c71368dc1a473fdc99de7a931b11957a3ba20754f0468de6283f5cb5d2f7da0a3a7a11b458de578c668dbfe11db70bbe7f533fa329260264e9d8dab01bffc6c7a9604b5c555c6ad2fb66b0893eb97ac7914ecee79b381fb192625a6f56e553cfe5b33b9d73b68dcacfa952564a261ff4039d9dda68f51eb8f72d83683af6b94d91c768a11db268ca7769a3da936d9d46fb9797b5d7d27c2bdea54a0b1b9baeac82c777786a9e4de194f236357ff739b50c77672377a4df7cd4a3becc3c23453fd0993ecba1195967a2c6a34f4d83a21adb917d39370e961db03c91bca056c03fdc514db5628c24de1184411e9b0da2a7ebcabb5d9c5d6addc4b6ad57689ac23148ab3699de0937e603a11d3b44d4c5338d7b33d813f1e0966a7ab81ddb79e30245bd7666f353cdab09ae1a55f9a474149a0ed116d9d7c079afab454dcd76b3d7999d8fbc53ead8dcd55cd663fa7bd19ab8a3294ee6bcdf4f4d65124daefb23aae32c5e244f71b399ed)))))))
(br 143
(br 152
(pk 9 40 0x11a47069cd65358a2b9659bebe4f9652ca8230b6d2ee797068c2caf48b5c48a278edb7683cba67d66a748de60d965b9659bebe4f9570392e8eb9a6d03ee3127c674c0dac57d354e4fb6dda829b91076c451e517c1ff6c043e8bdc77dcb6a7b85ea662836d12facdc47a6933ada198e41281598f40eb2c51eeb38ae31ae72ca03fac8b617d4f89f62441b3ec4d331b90663bb659574f73df3134ca6f95734e3bda22e959bb57251065351c4e1362bb5e66f8a2eff217635b61456537cfbda6a3e17ccb5ee280b9c2340866914d8d486e137c4e4b2100eed37de66d58507735024d55eeb410d791fdd886611b6ccbbc86e14d832f7e4ed39931cbda3dc51d22121b2a9a5d5ca9d04f7b284631e73e5dd96711f3de4cf98089db69b1111a64516959bbcbed784fc407f683a7753b6d9682808be3fae27dc4659d55c8e1f405cf2d444ea9d04eb47507b47352269068e6ef7a71e793bdc75113ff4a91a4ccfcd2227167d897c0d931894419628e7cc04245de64b5d267d4ebc99d6514557bad05f596ab93a1f51b9d35b69bfb36d1d7a965d3bb)
(br 160
(br 121
(br 102
(pk 8 24 0x1867a83b6a4f01f86798a92cdb5208ccd3bb33faf4a9e7fdd6ee5d81fce69ce99d5f12790bf0fa527937861a6906e58eefa0794dda9f3b4d209184c38f6d7fdce61befdaecbecb3e82ca9e0d1d93fc2083a5f63cead0763409a455ea0d0379ce1bc9a7966669f0379d33facab39dff3b61da20d0ccbe5c4a7eca73b849f7fc6dc1c9a152fe90a3ed3ec433ce7ceca937ff3b9063b53cc487fa8f33c0f0aa1d9d6541b39c00749b68fb6a7380047591a044cc1b39f2a0698481bb7fe3a33a9f26b95795ec1bda47505235d8ab053aec396595dbabf7036419a4769acf077a60812cb2ace2fa9f13e3b49a4e6f367f590b27878b53d8f1aaf84d5e97580f05901ff60fd872cb9c07fd327283678ed5a0b4dd6d44cb9124d47439f3be9bc0d6542addd9665f3befb9968241ed0b57)
(pk 9 39 0x870f41ef3d4599a9980e67c15ae00130d7c07c1d9d2e937498677da0d0f7ee1ddc90e2a6b07e4060c78da8776d947fe1c8bd57a081e547b53e35626b6f6fd8da55b2a0d5befb58915b46c072e9341b5ca44951479da21594ecc6a659b18561a87769931a1c9a1506c290e03eca329ffb5708ed5fb744d34f356fa0a30f578d723b066af1e7d86c9f35a9fc20e5c676851d4cd5cda53fa3b1e3e8b56406e51eb28ab622ca653663f70517e1cc4d7ce7681d0576fb9f53e0d68988cc4de0acb96772e24624f73bab9b4a6e24f90e1483f68663683c0affb1037f66359e592c8761551b601312e885f6b2b2f9c3b474199abfb0fc1749ab53313eb57da76f09daf707954da07c12ab85ab6bc9e23bdf2c4fbdd0eb903eca564f4f7413b0ed1c7bda3902e5907e168bec8156424562fbb43b06f3c736d3894c9f6999abe19dc0a7fc17b4ede15ca9e76bb85693e3c2a43a7cfc703da970a9ed3ce76e89072c55679ea7c6ded5cd94b28bbceabfd9a4667bbb))
(br 106
(br 157
(pk 8 24 0x10c8ee72ed531270c381bf604d94e699484d22c47f76baf62b11e4c91b0b3a6d8178ca95e476079d6fb15656190f266d2e40f4713d5c6961a3a89138cabdb5dee93674a2799733741c476d139d75447910a2aa1249f8921eae20f1166b8a55fecc7a65579a45378e99e08a7ccf73b0dc49f078c22748d98f4da91b286cc636c77b40453f0eed35b4c554f9b4cfd29f8a3156527e0ceae331fa89fe7dc9eab64995613b3c08fa5b218ca511d89c8188b7393e0fc344eaae58629eab975e3699f487abf685)
(br 115
(pk 6 19 0xabd94517d865f7b46d913ea7c1daafdb0e55cc49063bcf2f90fcd21c3676956198833b90e9f2709cfbda1487eb1f4bf0e4363596e421849f7ed65aa43a0565e7)
(pk 9 34 0x9fc66d06d7b2d4b6e20a9a6b75a025f6788eb1d5c833126b1927dcd48fd4dde8f64f7d8a223ea433e291de90e156173467b4ce8cc9176a6e9186b470ab0a2a0eb35edd7867691d1d8110e22d5e3af3e62486fb6da460da052293dea5920eedfa23f3b5240a470cd63deb2f633e521ee433c3d52a849da28825228727d293069b8934c593d7336c8822416266115b70b757033ca6d35c1f0dc20af3e299add7a44e194164555e877d24dc2d7c33245da34c8c50909cbf72d49f4bcc5ce86535bed1cd326a3a536db1aca1b60628259d5873c343590609187de4761ee3c4b3ff9d8776a4d4f8ad58874fb7cd272c8bb5548e86d1e19a6ed583c3d8256506b3d573120a6b2e99419d28e435c821852459f8fb4c69a1131a7d55728f10e15735f19d91c0221f1fe38362f91dcf557127c141ac7142fb486e8a5107ed7f487e7087ab91c7b599da9e5f4ddf47ded0ad59f4ca7683c3ff1d04a9e4bed43af2f58a694882b7c72e34053e76cb25d0c8663a0d82f79866b3674c75cc150c32b1d51750f6511cdf8f0c9a98e90c3349e07bea59e767f7)))
(br 209
(pk 0 0 0x0)
(br 166
(pk 8 23 0xed1ee87c77655c3536916590cbb03b44ee5337c4fd51dbee51123ee650a27ddb8103d012db948e2385107af82465cf22b7ccf9b26e444e9f428b3e9f21d34a30ae1d76178f59cab972f54af13a5f0a99d2304bb531227a37e31eeda8c9132934438ef1aae4d195c71cb8e08569f1470e82ee7d2716e2f2021ec4f04e3a2f0790240bd48899b849a3960c9e2121c341240d5e284f8544f02aba1f6e9)
(pk 9 30 0x2ed3687117b48d96d55a68f298ad0183bd5049ac66ddc9151e0dccfb1a1c115535e6ccceee0e03a7cbb556d1765df6c9e4cc6d45a57955722b27cc81334fc09b49b089b4a6d71580ec63307ce8875ca4f1399f4045678efb21c8c91c12688a2709fb60efb266b8936bcde955ab6b84976273a8e583934db14a64fcc3ce3b6d0126acdcaf37a9be82fb1578cf712f5cf53f57229150d1d1bf8c637b0ea336c114f9be6d477e915b73608a686cab95779d1280a8c5102c866c35f1893d69866f7631b54d554af171376430363335b9dcaa57a459be9f13f36799e991eaab335f47228bdc54dd8682c691fb98eec8a412730f1cc42394dcc761ab22bfa4d70a8cdf2afae530f71e51bee74f76341e73598d14248e9be0901ccfb567a6d6b86ced6afeceb7d139449b0666d3f545f76b568e0f2ec8bee65)))))
(br 162
(br 157
(pk 8 31 0x41c67a813ef4b11bd5783471fdab9071a4bf59f75d65144c70e6982212ea8c9731bd4f85ad5c473ce2fa9327c0fa718c6e4b9ebdc28c09949f80ec6a7439e8dea30496c8183a59d6da15139026d636dea34982c8e67887a748c9fe383bfe7ac26eb799a6e2e15e4ef048e9b4231bc685482f755cca27d58c3235e79e1508bbdb7d5cda933249b0c07bd34f563298fbcc48d81368dac6fbc4cf36dec55f3c448d08acdde642a3e29d9ef46de82872eb6c83d381d9345ebdb8d5cc266513c09a4de3d4f854a711357de49990a0f9dc9f1ed462d62b5e69625d3dc4653c3aaf6de279110757cd)
(br 166
(br 125
(pk 6 21 0x8641e357048f61983e7253ffc1aa31075e9f0c9383cb8e40e6619c7ee2afeeba13f7b523ed5c650163438ac331c9be7ba7dc2437789d8855deb6f9748d6177a3961d7)
(pk 9 23 0x3dd1b22350ca53a0282ef76e55fb7a5fea8c4e620f21905ee7bd387c7b26bd07ba75d0bdfdd23284614c6b0098e266d44d213c08f4a4654bb973ddf998d4504d2cf87e0f20c5913eb8d7911aaf8e417a026b0987a5d070aab26390c84c6535eae641ad38ca0b5e1c3dd2329be434bc50e3c6b8855b7d5e046481638de33bf56a91901412924581dde6a25aa0e918b5ef205e8ab49ee124f8d911e86103eb8cf7530f45946e5a885ab1bc813d6ba00a44445b8f01190f9ab36a4b1094fe8abc6c8b36fabc1e1a863f5de5d7a0398e01f5c660647c8fee6510ee38f4c90dc26fb56288e5c5a231dab3aa1cbac43287ab8f73c29c8c13568766637a09ec69a46f1456dc6148c650aa5dde546af23504675c4d8a2091ca2c8a0e13341e3447f755c86ef29c309747400b0987f490c55aae53f3ca3734e0823185f5a25231c0eabc7baecf8c090461ad75ecc71e8466ac233133a2f19dc73bc04fb149a13e11c8d3e93dc9c6796aa763202b641eaf2375d6120ec7148b54fbbc9bf6ae5edde0a93e277baf722637a3d5ee9e1c7ad27b94b336a4292af4f1a14a3b193e91bbe087b834559e8dc9fa75d5f))
(br 178
(br 121
(pk 8 27 0x157b6fab3e9238e0e23cd9ab7a61b4888fac3d5fb986424167bad7c619b60f63d5eb9f45f1122e9fb36cedc45ca911091d36f7c3696dbcfeadf8ed1475f67b117de2f3ea2fe68abf5b3d1797d882275f9f772ae621f8ad99bccf1d36771ed9eba34e31f7eeaef74d9dcba215b708991b7c1c220d3170b5cee212e8ade632da3b914560dcc68a1bc1eebd203e95e8261db7205e853ee6921137848fab19fa57cc4fb16cfb19369346f23b45a437d59f64262f33cd7ca8974ee7a11abcfc4d099884cecdc522fb9ab451f45e45c33dce4fbf63b8691cc5ae33137fb238ab36b2a210f7ea4433415f0f9ddc2d2233accffa9f)
(pk 8 23 0x52fb14de68bab19538bd99e68a72388dcd5f3522366ab5ee084fd6c653831357cf0a845804cf9bfa472af66458133f946bce635138a446fbb6f31bc4e845ca5a85211845ca938ad355e357fcef3f1ca521103cf43e67edef323accc9caabc9aa780893e5eb2c24d8210163ca35c7ee295fca408e6eacbe4b6375a0507d2526fbbd4ee191117a7e61c9e7b9ac60ce3e522d5ea718ef7eb33c9d04ee1a3ad8b4c63a45038ccfaaf404511e81e53cf3b8647c32ce13c1108eb30c0f07ecffa6f9b4efa4c63e37f5f36211de52c3ab9794d1398eac297baf9df2669a7d7))
(pk 8 25 0x72b3c5b1ca8099e0f2dacde77b5642dd5d369731dbcdbd1e7e14bd11446625462748c334d9364c35c683ee67fd98fbcf7063a3e915949ab26fd824df3d70c8877f77780f9129b4c75c61a34edb4dff19e6dd3e941368ba9a6bc0f275233f04eb3c76d39fb130d22435954c876addcf420e2181d8fca5b413dc633bdc77d58fa4f5c6d59bccf43e2d7949a82bd889ca2f6079cbf66ad34e7d7c74113a3294dd6f433630898e2104a7e0dd3cd1a453ab31b5e536359a466dc2115e70c760dd71b4c21f3bbdc230a55111f52621a98a0acdcad32eb5d8cc65598cec8aa893422f3ab9ab41e69a58c7b0fbab8ac6eb6796eae5d4dbd27ec3199ae708a40fd5bdcf579a38d))))
(br 122
(pk 0 0 0x0)
(br 102
(br 96
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 164
(br 165
(pk 4 7 0x72fdb57df53845265f)
(br 145
(pk 8 25 0x504e9fa0ed30accad1cf2a90a440de267aaa68dbd8e5c2e93495744517db7c14b940f06d8f3c42ffb441554d4abd94b2f35260367e26836442bca4370b3db78734feafd87b71cdf10e4601cf7aac4dedc1427c6555fec4b6f9cfa5938eedf1b0d558daf546f49ac611c99edf03493ca187bf731d5c436bf9aedc0dbca46ea1bf17944f703785caedc86271964cd34740f7794f12cdf6953c61779d5f692bc2a9a0a6a2ed570d8c4e63f749c39ca268c9c79faa362683dff144279323aef729de9a3599e2438588b621484e328a42a07bfe6b3699fc748d40bdbacbab0ca0b9a0ac67dd5ceef733f5603cdb760e7edc2f743b18d)
(pk 8 21 0x9735f762353ec266dcf015efbaa8db361bf94aba698d1b2255e69766ff12a94a4c49ec41b552219825abef09bab8d0657ca7bb69b96ae72b8b9f235c609049ae555c6386a98851adca91013308a259d62df33c331b36474df931d4ab04720dadaa449cf8c262ab8750d31d5d4f3f0130375f6ad262fa4dbfee6346aa9483c59b1679be970cd2627eaa0746b954e77f768b6f779e9a98ccf2f9acc48603b5117fec0bb7a6f499ebbd5b95cd1dc050d438eb37a43106b4a1dd893e6fdc656aea9ee52352ecdae6b6f0378977e69159407786a9ca14fb62719b8d0241b26c7)))
(pk 0 0 0x0))))
(br 164
(pk 9 35 0x77d576ad9623904bf5759e1aa8e6d77a957fb3b855eac148f1a23cb88ec33b08cb28cc864390c34a76593ddb945f5df78c713a34dab0a2f47574b9f337c2b3c9af7754f49f13e55820ee9c2883d27b4517ac2273be0846abdd8fb271446655dbc8767f3cc687d58ee050e9b557598e5724f9b7eadbee68b32895782fb633d5f03a67d0422e5368f61380faa9f69c746d8d09d727ac6e5f3d25577a450e0da22404d17b5149b569f81efb808146fd5352ca5f4787ba4c1eefacc6ae53d594f643289dc1d0a2271a9d4f42b185101e385a5f64328ae4d4718c28e9be9f2ee1d662ee7ec7aa2e67ed5bdd1a01e274fd53d6cf3c6a43f29558de8aa1453eccce7c1d59ddb18d5de8bcf57f0d01621c2d24b6205d5b2cee2705a0944cff313a9b71cc82df04ec7ec1ac68e98e378821e34d846d5bdceed7a2f2fbcd61aa73e8d09e1c4e82afaa5cbe9113aae15598444eb5e6dbbc3639be67d38abbbe5d7aa45a6f32389d694fa2cae526276acee7b7292ecf3bd9fdf4d90c04c0f46b5e1989d05e8bd610ae2353205290a6e64d)
(pk 8 19 0x1a51a7751ac203eaa08d4df1483de10fb4d19ab41fa5d944df5f34b2a0d239be9a77ad423ddb10ee76645f2ed1cc736aa692937c0dd7871df0e18fd6ba34f46a6fe321cf63d4d410bdc1631a905348e7d0d9d634d78777904654e11bd7aafd5c468faf6871a96d73655025a987038dde439ec5f4094404d95e39844230a2b7765c809a0ef47ad211c11760faa236aeca94b3e1450ec63a83c28c114e792348bbdae812d4ab7641288cae69f)))))))
(br 145
(br 146
(br 180
(br 122
(pk 9 29 0x13e16d4bdc16c87790a0fead1ef56265e8a9d1d9a64d27d22f536c902b95ea25889b7c88ef2bd57b18b70131f124d39615967e0c2c30cd27909beaaf71688503c76d29fa9e6cd127fcc404d63a1fc8614da27e6c15e2bdd094cc9f2857b0f69f495572856010fa2b7b47aa87f2c4fea415d103d85abb1395c702bd7c746e83b956ddff37a02ccc33c855178774ccca213079b7a4e57915653165b6a7f2e2132034cc8e9ed95e870aa2f4fdc4daf4310a05b28ed550171509ef7862fb17b450e45f2500462140ae57f0654b02dfde77b1abb2cd9cada25f2c9af56dbccfed3311118d5c0b4261951bf1b98d16905bfe15971376321a2f595892fff65855ed8c868f6de6f36ae6e682742aaee6b9484f6ccf81fe243781e802d16585e32ecb95e4d2cb5797b8086f4055517b9a1bd010aa2f36b9a556275733103c9bf4626598854f89737ab24f90da272c8a2f38e0bc768081e7205eb2ad9ab27db63b454798bd012868aab91cfed2ff8e46f558e8b6e6f3df331937652db49b49a7b4227d1d3513542c355cfebdaa988c61ca1477e8d47b22458118f2ac21b763e247a84c5a6ff84eb4de6aa914062a5c7671c9f2d81f3f29)
(br 157
(pk 9 28 0x6d88cba4d1d666e6e57a35ead2399099e382f6889f23de89ff33780fbd97b0f64e2f3c819e76ea9ce4fdca0e474498755def2e79e796a595ee3b0ab8755de679c92d4de55fb64be9986e7931d4166ab1ec9a1e29ab31a102c39bb769a851fce935bc81245a65da62598be64bd529c9f736e4b919973264ba3aa72f8f72f5ea799279ef55bc975540178f95f8cfa915ec13b72910780f5ef2cb942648c8905e4f9e39ce4bd5d22b9538f66de9f3791d67a5d95ef4b99fad87a9f8bc91f7923088c6c2c6db73bc487bcf9ebd8c20bd554e55f536d6cd40788ed29f6d2057c7e250876872283c650faae6d9725f9c97d346a2f1b79b7f3cbbbc6a11db24c98078cf2dbcb9db5b01ee7246465b22c9553679309957971adec817793e751ed4e7d265b36e78aa86f71946a8d55d7bb28e75cc89234fa4c5bd6d6dc9130aaf6996111778d4abea9737b0f8e8d45ecf8892375cbbd071a9b5099026d48a9c9f04b4c619940f4921d09b4af72e3131b924fb577b90d73652377d6ac2f34a4a2d09cea9379020bf885)
(br 127
(pk 7 22 0x631ff9769b9d968bd7c73c78f4dae4d592cc58c2a4337c8f1f65a3773ae4abd53c4627601f02b6b291fde2de2fdc463724f84a6dab0a67b8b9c451fc554f51bb6c123b734226d12bd4614b93e8bddbae59e0b2497017ab69852de81553d2dbcc17999e7b895249ca8d4d970c7d5bfbccf637fa7)
(pk 9 27 0x4b8945faaf0abfeb281e03d8b88eda239a0214091aa7cb28d5c527af3bc4f86f32be9d1796e5d3f73a1e4491e7909892bf115ec368ca114f8e0f13a4d5392e112fcdfd3734f327cf3d1c66391778d63db6e70b9a099b46aefe779c388bc6508a9d3e38a86a8bda68ebb79f8dbd2e8ddcf2d59b5a2812db4b9a9fe994bd092d34faca3505e1236c398af6c61407bbd8ea8bf054d6021387c7bcce7ca41afa6f9738eb59e48f275ca816d86636a91845def46ac64dfa82a9f8c51c7e93e48cb9f6f6f127d8123b57404350f93e6d40b9dbe27f1ac23ff9873f10bc11f322cb92f8e3c55cbd97f165d25e2599ac2e71a93e14355387c239e0cacb1bef33ee5c001ffa3629a7c20a8f98d9ee29bb0df486d78e48f261177c7989475cef57239f8b591783e4b9d4b79ef5614040ddbe0ae2395c9ad2c82d1df733ce7c772f1d578c24bdf1c97ab8f1db4a7912fc2a290b9d4cb8e4bf49708532c2f1a99f3f1173c73e17bc78fc42fe5dc46a6331e8da6e42cfd27f9e1db131d33e344b8567d8439d1fa93b497db9897a7110005f4faa7c63e0527696e155d25a58fce1d6f))))
(br 176
(br 108
(pk 9 25 0x39c147b3b33ea736fd4538597595c4d2f373bb761b6f197936d8ee5acf25443a4d18de691bb737c17a8ee4cfb89354e5fba98d3737c63fb5736fbcb936ab2af2399ace399f4749b578dbc39f8f3c6f4319c725e3adbb930e7e7f708e61f29debbd6f48b49975652538c79760aef61b89dfb6a78a18637a461f33e477ada256355c15b69fcd84cdde5386dd1e5d35935b437b8e250de8e835b671c738d458c716f17f2f4f72454b84524fe0dc3f6d9274e0d4d973de704f331351d34d3cfc1cb517a0a1f99f7ab6cc74fd2ea73686ca712a5d860bdce37b6c15c4c5360dd5c8b650dec6111aa7ea70d68b25e46ef2afb640c9dd85beaee7b9c1c48cc54ec26a0155fb68bc223cf6ef64bd52ecdb1d18cfd4589b79a7e8396fdb73a3b7207e9fa47148eb97a73b3e4b9b772f55ec97f35d81adb931a8c6044a37976a7aa5dc53968b280572252e4aade8730def49773a464b8fee473cdd88627b2ee16949929cf7925d37f6318b84c5c9bc4aa2d5502a73d5bc6057db0cc7695cee5075ec6a81395e71d516aa20709bd53e32598a41d9f23a17815b53f45eea4569312581a834dc8e5d22857d0420b2e3f25ef21fd230b7333e08a9c4aea49bd02f3afce16b27)
(pk 8 32 0xb288b7624dee1f155dd9346a965ab500aaf6a20f129778d424d83f76931aa2a7c1aa0c7b469be7f55d42926227c7d366274c7436bce50b0d522eecb4e27f880787d3726b84223555d24fe4fa0dce5fa9dc4a96bd6f07a6a5f87b16ed573fc74c4224737d374db5ee74e25a267cc4952a723bf64e106a73aa8c7b71fb312eecb721571f59577b704ad79356f1db56970af49a6e0446de691bbc39350ccfe83b18b7c4f41ad176e1abb7f707f262812c42fcff876529d65b92a4ef3b75beae1af39ee8d3d1c90dc49647619af1f7db843b925bc3bd262688e5db8e683b0d26e78b760fc5fd3ae6351293fd31b8aec8e61e35499b4b655e2f0f63b1560791cdb4e67c3e4b995ce6255fee3c6bc77ee4d709520946a48975beae626ac9c274b9887f4cc275b07e3cea256b))
(br 124
(pk 5 19 0x1261dce4fa7ef12545611480e974749a07aded5aecc47627)
(br 184
(pk 9 33 0x7d53c8c2f79b9c53a8a7ed789f67d86be3ac20d69d3f5859ce7ca70e94f0a44dc5a0122fba7c84c7d2921367739357c78e8ce4a539254f143e0eb0c1a2527fb70f70456f4fb9e3af36bccf8965922cbc8a9267da8d09a8f7b4c5bd254e6706d610691685e7b7c48328bb2aa81e2738e12a8b09f8a9759461195570e421cb26b397b33d083940b3d5f1d19fb7739031e475ca63a5dce5a8a6464527f4c8e957c1d1669c8ef79a9229c874f703c521f94f8d1ed94b2f3852abc0f4579f6e918731e47923169c3592abfd29e928d2d596455bc84cc75edce3281e27ca4a91b525d458e5860e924946f73bceaf69ffca11952557d1204652d453c47a2f2cf57bb7539c76883a4e1e40c51a8dee7270db2773bdd57973d09c830fe295783c97ef344abde80eaba4a7da72ce31f64e0d854b57a81ebc935ce9fbccdaaaef3d45e8127c76d7a8da6112ddc8a12fd1a920597ebdd955702ffe55f19037204c9917ad965292ae4f99f2d8a573c5cff4290e46a0d37d42a373d951a32a4aa45bd72ef3b1398ce3ee6d33e7d5081e3ebc817c08bf1099caf6edc76631fcb84ea9247723398e846f85d9455f8ca4b67de70b7fd6335cb1154f9671c221f99d246af71bc76e713ed85)
(br 158
(pk 8 38 0x10e4ba44a5e7f5bdcf3caf32ebd404c1b312d47a91a5e38f4e9649c9f2da3c5468bc6db368ab85b8727a733a8b3effe7fe3c873931b98a2c3a3e2e443b8f2f8d84c6545955ee79657bccb50751e1f5161545e6dbda04a733aaf2d58c1e1734e399771a05458344f854dabd8cad5b2c7cb56d98c74c64f9b6ca0689de6d2abcda0ef797e0c2a7b9aa1109e7e31ae63e63b29bcb9a123a43b1ade93dc27f6ac3e33a7c5bc662def4730691def07cde53ad45bdbe5ce1ac253cbcc543c44b855c44e9297af6b9a755498e3ade5ce9957c6e2dee2d7988ec835a9562f07cde0ed974ecf81e77c08c25953e27e84b61469e37129)
(br 204
(pk 9 41 0x1ea7adc976b6625dd9483b39c70cfdd86809a5e19c9f9462e73b09e29953540e304eb63b72a46f301b2ec49379b2dbd122df2f2ae1923caa0ee372abd1404d038ce236e5df3c937458e55cb0c04de2557a2e3099cb96d45a2f08bd09d9e1c7ab929ccabe386dd57a45cd72b9ce7dcf28bd2333845e773368545d9ef9a454e78e839112a731ce3ded428a026b9a59338d46555ee6aab9502a2c7ac5e2b293a14ef571b948d4f2026a119514cebbc663aaf4096c2a6def03a7e3f15a8fa138c34ee21f861e694f2eabd2c84f2245dadf893ec345b79cbf1911227e536854c70271e790898cd4275a90667ff97e2ea1cc7c5a89cfa80517854da3e0743f195ab0fb2c2f09d9f81e3d77ed826cdfc5ee0db949b03a844e19a5d6528bd45de815508ae40fa76d99c834f84be9e1d27866e72d45447deab289d55e354b2676d8f68bc7351a2e992ee53682f2d83adb27c7b03d469f9e9485bdf572e38c1a1155e72ae5ea7eef5198e85a65f906db4d)
(br 220
(pk 8 33 0xeff7a73d03a179259c355aaecea4faf237b4de24c56150865855ea0ea7ce7d7b2edf543c43546fb64bc09c6a8d315076bc2a8dd6513ecaf2fd0f9602cb3ba90e4fc9807494bc8e1f33e89235952fb9a70aad76309b72e711544020aa7c0ead4abcdcef9165cc985bd3f4592f35551cc9d699b6b67d27cea2ac3f68a6e329bc2906036f0eb2a8d429f82f2cbf5eb4e62bc90f1ed7b4d745501c03f7ae65ccba3c17d3acb5784fb51089b579b939f1aa8b61d95c4b5689963edb0a0ebd4c4f4b7a7e671cda68f1bd9f1d5428f2eaf2ef0faaf3178958417fd9f423cbe5af6b92e6ed1baa8ded3312d83ce52d5345227)
(br 166
(pk 8 30 0xfabb7a89fbc5fb4dca9139f81584da5bc4f9777248ae7bdce296981ee38cf91dca309b4b789d6a0bc155b55237355162ec4ea9d8d734dc2bc22e5b91396f45338d554de25ee5ce48a5d7358503deab8a448e9c54efbb2ed6c77d3e9891f785e36b3957a2c6a4ba9cde5dbbcb50aacbeaab0e5d9be0bd36d7b45a6f12b093ea17398bbf894e5452e4e29698ecb78e70e810dbb5ed16ac22357138b390f76f12b096dce5db105e97a876c00ee3fd5952f71688f92e4ba486faaef34455423e8a8c237a4a85b77250bea7e9de247336d515841782755a72a994178442a9197836e5527febc4ac23995105ee707914cfc6af)
(pk 9 36 0x16f7a986d59a8a9c9cfbcf29181bea41fd926caca9de5b309be53ed8f79a9784eb2f29766f3eddfc473fd2dedb37d2f7ab94ecbb2dfa78daf08a06e5151e1f17b713d5082f31fa973e74e3d6e6ed226dc094f2f2e5e7544d86dd4203b4d552f4ba069c30d944e6f2ca8309c1e15abd3f2845ddce596f40a299d45ad46a01a97939c6492ef3276f66f77aaf25fcc04c4bf9cbd73277340d3cfe9d6ec5b7fbea4d9bf791e6c75ec04e46392ec545cd728dfef271bd897606cbb4ad431e35ee764bf0cbbe2d30de91a9ca7e571491c93726fdef576fe6b7976798d4f9ae61a92a8a5e391d9b5b9309aec563b77b4b0cb7a9ddbb9a7569923e529eaf0132daf6817a3d8a7167c6713507abd938edcd5de369a2a5d86814bcb57aa7e3da8ccfb632e28a973349ab6957b2c398d650f8446a3096a38a04a791c66337972611a9b42b0e68c54fcf5a61bde691557781e6d0a9514fdcf57b5edb51a85346de5bee5b65cc8d2c99d143ed355e5cf1088e3c096c6a5c8f6db286af378099060b7dce36dad56103d3e07f2e545a63da8d57b56b983a5b4fdff27cf40f595af29)))))))))
(br 164
(br 125
(pk 9 36 0x3fe0df0d7782ca8b67a099e64de0bda314bbfb1a846edd234fa6e0cf2c1c47437f2a0bbce1bb8a38f54e553df64728834ca198730f9d721ec8eb1977062b9cc7f6b9208a30e43cdc5543493b13eaa1798d37353b938558e9560c523b8d729bb9f898dc40f76e9bae4763da465201bf78691b3ec43318aea9c6d3c3cef8755e5c93a0b30f6ded11ed4e8092f04c7459381bc9cdf48c659e9b73a9c1e9f2085e39046ff90203b109d458692c9f688ca0b455549bb1b5078986cf84e823304e515d2294850ba4308c293efb145c52f05b2d14fe6fa4ade07b24658a0d8fe6a1459e8680ae5969f06549288511ad3b0c1799f0a0a286b7897828eae53f31658d4f6462c29f146a8fb8a625d239e99f1ec1e24db8c3afca790789256f40554614ba9dde871ec093245773b7c627c289fca914ec49e396b9738527737c15746a474d13628bddff06d4f3f887f606f18c68fc214574c70e24afd87938ac288fca7cb25)
(br 174
(br 121
(pk 7 21 0x3ddab55dff2de92cb22c6e37e9e13f16ed9f45a046fc8923bb2eeaeaa0a37b88b7c6e37e5919e716f5d8de8dd4f054d8cb8895221fb2f0c55e2b1114ccbc22bd195dc1d2f3137d261c08d22b7a1ee473c57ba48c7a2c4fcd835574dc4acb5cd944899728d4b7948c7412ac08df26f0e83a480f40ede832231eec87a72a81c33732296f19faa829f34c16789b9a0bda1)
(br 106
(pk 9 27 0x3ed3f3d41d57439511ee7a8b82f702e490d3890683f72b4935c24bab89611273e690690d25c22888557194244fdd6370358e7da7e825255fb701239e1b7c4f8df4f13ea2cf4d437c3c50ed224899e700f9fcdcab722529e738ba1ad2ab90d259e0b2581a8320a7fdb8a4edc237cede0c51a62b9cbb4f21d9a8ee29411bc4abcc459c2a7b9d9eb94746b3700043f4553ca790a374fc1223c134b12b99cf11673ae90775394df48b7f1d6ae53e49ce530e41c15e7512f2aa8d4a24a52370a9ff64e0531d8aedd3773f1104ac9dc7b52ce825a211883db92335432899261aaf14edfdc82721dcb26887653370d42bd2e8ba467d147e1da2853eeaba4c391e4ba3c565d0fda2e3af2965ab3f90ddb846e74bd1124fa3b3842174d30e7696118eb1ed5b448611cecc325e949fce20eea4a73f6e21858753b7fc520bbc83b6fcb21bf876510d0f2334d73c4434f80bc323b4bf85205b57a5a20a4d28a284fc109f825230c9a1)
(br 178
(pk 6 21 0xc355eef5db331950e65dba0e69f7aed9999c9fc0bd4f1d2644ba04f341b01fcafb0661df6abdde6faed16aa5e0d3d)
(pk 9 37 0x72a84eaedd868e93e97a9d1c91dcd0423e8c094ee3809d3fb7907b9296a5a6a77788e1b09c8fcb222051e7e50803e884e52a78368eefaa2e973429a5cdd8762e94e79a3458b78b784fe4aa27553da2cf8f4d866d59fdcefb0505b0c1b2955d459c824c893e37a055155595b7a84a59c21e5c070a8e83b8177b4e8576b912f941dc0b973c4bc0909429a00f22078cad313a29aafb55e09e467e4889d9c3ba2c9f0e92f2e4a4d44a8a7a16fd440f40a1c55683922d3e39020d946d11280153c86f0264785aae2b1954ef57d8875bf4c4fe187ef407396e4d348bd44e56386f27c1b19491dca7eef03c973c923a915cef55730d2e739ee68839e4e0d8824ec306d0e8398f7603d16671ab875c87e6381ebb27c4b42729237a6448b7a0349c0f2544499f27df63533d51953d5bd3522729ca61a2f78ca8bd48e524cf9ca72cbade77dd99c91a11a92e37d50e609770214a140a8b4fd4e0eb9d575519505ca4f9ebed1dff99e2df2e48d8ea2c6a9233d6f53a5d55ea91820cb9e04c3bc318f4f33a8744d341565ff7351d01c6f25ea99c9f1926847344d3e55bcec88b87286892842c399247609a6a253f22353972a4140e794e9))))
(br 104
(br 158
(pk 6 22 0x14ebfcb3d06dca9782b657351d25d8b4c09d7f56e501714fccb3def20b38cb3c25d7e9f99c9fec61d0c39658d)
(br 204
(pk 6 22 0x3d1df176f2a2829f9895cb2c8dbb6a2aa67c5fffd23688bf46c5940a5ecf33e7f159667c8b0573c491b4861e5554fd96e390e65e9445b454eee12ebf1f8249c4fb391cba10ecac537)
(br 166
(pk 8 23 0x1dbc10edd0cede6dafa1728d4a1ef23622c4bf136518b38c6a943371069d6506c615c899b51713f91c6a4fb957e4b98f42edda6b96d0cc1669823534f79a755650a589bee123b44a23feef67d3b95c4cf46986bf21a484ee8aaaae48dc52376678261a37c48bfb2bde286250f89dbcdbc72edeca6df0e477299cc87f5fb44c717f363277dca5e9b8a4dbf3caba89b7b173939c467e1da24f91c4e8b01)
(pk 9 31 0xf57e5dedc28f6ecfafdcaa2e0b8ae4baaa55cd428b7d9ee74f89782914592e99f55145727a7b0a20e6ffbdd99c138e809acf62a9e7e473490d8913ec427452d29b31223b15ca023573938c472c133e5f836a746b9c6a9f6794f152fc31149ca128f789f148d4c8bf092bf787ae44e9f1ec8eef72a9c6a27e2944a703f9e59697b3c7e105a2e54bcc74dc6a025fe789d459490fe3c8d34e2b5e291bf72508a58722e5286aa8b778d6ca248bf27405551a9f7791c8fc30fc73314bc80d94624a2329b99ffb0c5560b9c4f9c71843f39f13b3f32d9f4dc0706c3182eab9056ca2898f7633e1189d1e13b8956025ce7901329fcda6eef31c8ba6bbd445f81e8d1cc61239be62274059eee199e9d0b95960d87e5d5c98e32ef4bd9e9b3bc3830fb7b2a84900aae275014d97e9f239743f7da5e8aa767))))
(br 181
(br 158
(pk 7 26 0x67a850e3fcde793ae57e916e1a735a3c9f33db4fbef046872eb893e146506fc3b851eefa769638f6ae67cee29e1d9d4f69886a14135b89e9b5963d93e03a5e92d79dc128f3fb85dec3289a4c8cf652ca27628d)
(br 178
(pk 8 28 0x32c479dc179d4172c9fdca6d09050d9e627a324fb4c43d098c741b34865b50e18f426d290cd57728ca08a7c4126a5b95e90f6dc8718e9a351120b771422f6280288046f55ecaa3a873ba9ee78a4fae5364765a87bc4772eb20449a9236bd01f046def8a45198665ff6494390ec59ccb0df871e8289d47a6b5e6243a17d836d327d9f01b879b8ceba0cb15764f89662aed1ed391368361126a2cae46f13ad45368894dcf6e13b83cbb53cb851ea7b446dd0e4df2c3aa8589dc4e836cb67c457561e509bf5922cbc1525f651)
(pk 9 23 0x32bc6a6253a2b2d95e1f8a271c290602310fe3a4dc384f90a025253a1d424f8ce988eafcd611b9d1ecb6bda6ac99f5dcfc45a7f5395e8629f13a8f052191ccfa6e10c1405594bc767ace2fcc40a0f43b9c52675d028a7271a651657b1134510ab299f4f91d028c314c8bf08900e974913a3a52194d232a0cb8c206c8e16cb2a4779b21a48610dc1fcdd9c34c5f6a781aeab94fc28a7ddbb2d6520aca8ea19c3370f582a715e089475c713ece92315dbb0a4f934e3a0b850113e675f8212fd0d2f4bb84248a1a9b3b9748eb909f2c299202dd41505c2ac8ba4e5193d1a05042c41e75268649a522a6e4434de6631d0e1b84e439789a5d45e729db447244a49453f423ee4f195ff3693fbbd362ac91d5d23a6c624e5dcdc27a01135ac27b904484763423171cce80f7c890486d451e0da3a9f93e1f8c5ca0a10c1189940da753ca19b34e54d714d7cdcba49e8e41cb007a5e3a87414dc55fae44f9490ecf865d313f4faed578ca3a80914520d8c74d0155e9a7aa1d6123b5e0da0bf1da28099d77ff53837c155e6d06c649f2ee9cb2fe3a02d3228fcd303d1c03bf1c3f4d0a06dc89ad623bb789f975f91d41e5914b)))
(br 166
(pk 0 0 0x0)
(br 202
(br 90
(pk 8 26 0x197247b04834e1ad5d766b3ab9cba473fa1c92c269a6a34ee740846f1203bd22993a8f5be199fe35de14b498ea7b9d2e75666544d78f50572ef05e4f99fd39e419b91c824d4b9c545e7afc6fc692305f4eb78cf5bc7b3b20a348dcf37cfe198caef0d09b1b2f1173ccfa449a3245268cf153a1d725d13a3b8e8df1ab0d0e5100da3aeb14bf4b2f51d9e493caa3605c111ba6e66247158e15c39774f0465219e5fc50ab8b85de5441a9f31da8a370791162a3a68dcbf4320b3e28b117e4f9173cbacb229a87e87149387b9e4b4bbfe8093ee26213afc94bb3105a3703c0d72b152e7577b0c513fa7c8d19ae4bf034cacb12d94356587e432a203a291d4e8e9c57e255952f67)
(pk 8 30 0x84cf4cec48bc5343340596a7405a68d628360bd8b6f1bd1d48c3353a80b8a7d4f2de9b0658a1c3b5bc33135e92e7345e0394904c7d415a721ee48eac20d8cae40737c229748b3127db78d4178ed23594cfa0a9f3ccf1aae8b7b3d1c4db7da465338d4ba47219dd72158fdea4148c9b9e413b19eca3b8cc8b4e45cb5f85fe583487d26f9c71ec1d3121b4c4748bd3504df739ef148b4be28527a9f17e7641f5333b9135a664873d26b0ccfae73d4e31b2d09149f1ec15ca4452a72710f9e43afc9462a7bb))
(pk 7 26 0x354bc1d4baae5179e8f492afa646c39af27eca35a5d34354bd9c272921cce820793e7f37d2f33f0f88bf2899e5f929eb889d185961512ae65d40ae54f8ea48d334e479f4e28934d35c9e9a84a12afe5ca73d9134c122b2ccfa743c687b9e5226cbd6f23a0fcf403f95c4fe9a41fd44d6397e61c740d55d872e06c380f2753e2894cfb1073e267c938b12368b145220dbb)))))))
(br 122
(pk 9 35 0x32b2d57075a483c420e55db7d1bf1992aa7dab0a876870da04196a80e1527ca8b2bc1783a8bdcf25ab56f45be24b93a36f947e638e90701c2a8106cf6ca4bb69b74f18e1fbc7b6236c04d4d384420ede0e9765caac4332f2ad0a4936ab651428e0fc7cc7510eb4e4cc288702c138fab2d4ba0e8c78aaf7345ec29e6c5965d7fc63c517d54759f08de0b1a2c73e2f78dc74767e05b995465ede55b296e08360fa7c978e8da4cc6d5441f67cab01189c83af320f15ccaa976db09e99cfa9e52313341ef6397d396af6589d46eb999f40821d48e6020cb139f49789594a880eabcde72ad9654f901f3202038de07b6f8e9b6817986dcf24743ae38c21e027bdeda643b1c6ca9b46f1ec9f03e7e5944331d54fd0e5d27c7b31d5d88c4e41d18f1153425bde6b9f346df1d39b057905ed441d13a6af6de66ad3eabc7b1da05969fa026af8bd29389a671f3209d9871644e0fae8721ffa439a704babcc90bb25015b2977ae6b29a9a7517f64391de2bf)
(br 127
(pk 9 38 0xd25c8c867a5a462a3c4a54f3f479be1105bcf9fedc384e0f10ff7861e652b98767c9f33c53040539e27879f93f0241cb348a4ec9bb2828ea6d87f72412933e7d83d9629e1c293e14a36ca5cd3c11bbd513eabde3fa1db667d9d7997456924704a05365b0690cee6f828454eef28823731724f94f04cbb28469215ff34fd812637333e344109184a4b2829933d659f8526909e68a7e354296792422a7fb6dc7852f308ae6aaef4b9ea9da9259be5f83f3d2051b4eaa6792fccf3192b77e90a4bfcb870a5049f5608ff6e27181349552e661c2d7894439cf290a216f534ae91af74af60db2a9bb6c832ea4630a5c11ade7dbfa020d0459be43247f5360b0a51c29aaedcbdaa4ee4394586b99a8bd3576dee431d6d569ccf34bcdf693c8e08b78938edb0cc78c252813fa35dbbe955027a97e19be14c1c86c431fb46e8d2d954a53e31208a636ca4041197387b95576ec34d9ff2c0874c384b8725dbe92fb625b190690d360b5393e3)
(br 117
(pk 8 26 0x29f3489713c77d846d334d3c39c703d2790c21c3fd29f83f0fbd1d788eb1a439490fec4699a7f34a7ef1261e8b5cc9fe581fdc892e197674657dfb109f68e1da1c7976fe62141075a637a0ee68c24f9f7ca5b29184af7a7f4fcea273bbbd1d5c87ba61d4fac9a4f54ea796e043ebab4ee40f27cd32904687814be348d3d34fcd2f77a5cc9739627e5278ee5658e692a723bbd2fe23b89b7d2923993f294be1cb9a7b2c878f1924f14bc627ff59e468d21fcffba70b11bf683af25c36b1d2effa9e80d3b2c612199ef49f77a0afc7a24c394fc5025b0466f13e78c243cfc1fbc83ec72e37e8b0a54e647bdf26148ca496dc231fd82503a43eb9a5e6faf637bbd4ea2ca208c09822883f870585)
(pk 9 35 0xf20ba69d178465c614fddeff92ec4d64eb29073cc38f9f54fe03b94cf9b51798e9d025bb94042206c2cb97bcb32fbc9c2b0e69778594e3f39b730bdae7e85735f6b98e4d6629facbaf19f4e6b4068b0a7188cf97b953bd557e3276ac2b0e8dc229305b5ef42898aaa7e40e32a463265b5953e7daad3c405e82816a8fb4cabc469c71e157ed83ab99703afb5a773586838c20d987b2c9b1446dfab97139529f8ca07f782d4f21e8b47b4dc57e8d0c2037c6b90bf06f0ed7db720852e4a24dc8c3349f2e7a04a196ca95cd1794897bcc0761ae4778d1d6d82924683b9588618d76e09e9e29694d9d70c6fe5795937e3777e31ee1d6505518fa32a3771389441f80a3ead384e06f18bca7cf10762595054ee2710b3894fd3eb88cc698d53c8c8ea1f3f9a29fec14e345ee2a731d567c394fdb9c41e138ccf53d8c76d46809ad1eb2cfc5c8b74e513a58c517da09c51a8728ca4d63e5514a2f48e020fdc5a43e8e0fa35a75e20f0e148228b1fbab188a231474d90daf936999))))))
(br 164
(pk 0 0 0x0)
(br 146
(br 160
(br 112
(pk 8 29 0x518803ebea170ee2abb85366dd3d02a8de58835b3df56ede2917eca2e4da22ac3f8acf76ed5915069ba0273e15e5b13c90f1648e83c8eba86a6cc75e2bb2d4dbef3be00915c73b536d76effb239b63fcb6ad3703c9d087f78e8748bce38e6ddcd4028b261e1f9ab77f7e7824efb9c7545c3996be71cefbb3bc7e419de0f32c930eef1138c0871dbcb808cb50835e6cf73eda7c73edf6e2ac8763148f7903f05e62cb71dc4f429b60b720289d666167567a0273e36a2ace387ee703eaf0dbcb5c4a2c98a9e4439986dce7dc5402426f773a6e0e99e17e91d533314bd9e274c72da7ed618ee74751b9736bdb0fcc3c0ff6f2cb6ba26d3eef1c75c8536f9c926d8fd4f4bfdcb6a2d9f)
(br 120
(br 122
(pk 8 28 0x1068dd5702e28f78637c13952f32c83a304d38933ed168d857a029f34d86da27d1ba7e9b8fb4fb6f137eeace7d1650055799f405a23f3de3a27cd38246fa947492dbff3fe61a7e67d4f2a0138e9653ec4559258e26ae905f4fe39bd5a891bde51d73c89d0749a5166afe9b4738a4b3dd24dabe37d883c55d86162ade7da65fb5262639b5a2fb4916d0c5477aae99a214bea2cca2aec4878a76317d9be870575)
(pk 9 39 0x46e221646f3a848677a46360bd5a908835db88d9348619a712d1b8a80bbda2cb2e99f21d87f48357a7cfb2ac46a8b8a0be707f7250b1c4fc6f3613eef4fdea80937e917c515631e7074868ea856c4da35970e3faf90d524159882f5de61c5e71d579ce9187ef58ea5959a022ad4314efb9d33bdc2f7492eb45f64331509d81e051ab7d2fa8b68a09896e853e4df3eb915ab475de927de75328572ef25a3a779b47fff1550ee1405360940bbc7ee73e9be3905855eecb43b8634fbe6a2c55b4cba6357209946d02a67d8614f75fb90283cd5a9aaaaf075e6fb4fd6643b563ae8b845b41bc85797c7fb074abbea99869282d37098a37074e383d3e6994610e0a44070a83779554f94c1d4b2fa5f39fe72094673c3eac0a6506dde05874a615045f4e7c1d07c51a7671d03a23b575339ca614abb3e5ca7c7a65cfbb))
(br 108
(br 204
(pk 8 21 0x735075df7ea4bae5409771a8dc8e778a8f7ef5dfd1df16e6455bcc40d037bcba4731d31ef98da1538e275a60dd45891b6a462c856298b6ce6e9a9ea01ef3be8de669c6e7ab387336adfa406c9bef15586dce3a9edabb19ef504b7b9adb1582f728552f39502cf1c76d23974c7bf9c831b9024d2a271c3f06c4eb09bd51bacc2ba677dcc5db6b3e19022d45b7abd59b6aec45ef3beed95ed336f3db4a8c71a788a5e308a9debb83960efe99d1bd5c5d87ea79eed9c713a2665b06d73155bd41db9)
(pk 9 26 0x1de37bd438fde2a8dc8a38f44cfce7715f25e0b238e0ed3c71f4cd2ce5ccced361992bdbeaa5f4f945836cb4889f67dcce2be6fbbc0724b3915de37b8d3d2f05f179ce92d616f7a8c27a9f97c6d52fa7877166e477de5e66b13f1e2f8a995675cbe8ec9be76991da68c4fa3c8f13f14bee7bca371da5e150dff4f43b2df72671cdd469cb0d3256f4fa7e4b31d025abecda5fbb2ec5554ab7235a4f3dc7cc1fef3465673aaed5a4dcc3b13f73c34bc476f9a589ea2e27bd2f2fd331469f26aa8de0eb569bacdebe67ad00870f3167fd33c16912d4617aa4c0df7a0493aa7ad301666cbba24cb5bcc42e79503df730a7d3bd9592b32e6110b3bc29967b8582935026d598a82ba4be65a3759bd7cc27fbdeeb32fd3c2fb8e8df9cef20f1b2f24d89abcf8bb60a82a314f8be39bdb79ef546f145bb91b4b6155f17ccf45ef65f388b99bd071f2d735f0bcb9d5c454f91da5577da98789d6991f72ccc0b271d1b82f0535b2d6f07a9f2b7a89f8dcb363961839df144fb69149f5b32cdbe26ec4faaece2ede38b7cdaf68dcc72d8ed7305e157113ebe6796dc67e55d1e4f855c4f44fbc72744fb3f9c1))
(br 180
(br 102
(pk 8 25 0x7bd5d79269f41aaba7cabb6b3a1ce6cdf4752c89fe797dee4d2063a9b092ae4feac81f323cda9e64d204deffa3aab8165c5e1e964bf674a97bade2073de64f97cdf475c4ca2991e179667b2d264b6ac65268359d475e69bd48f332bdfb719ef4be47fb8db5472ab96f922facc6303421238f4f97d1d46e04d098e0b23a2a40dcc8eac3a669854293f0799e8169bd8d2379c3951a3524cce84732379cf36d1948d408449863298e9127b70a6a57937817ee08aaa05220a1208823a66d1bcf5f63c81933b739f7a844ea5b3d479cd919236d3d51a9f13fe62d85cfbb1fc63ee199b412391bfa5424b214a1809cbab3bcfb671d67)
(pk 8 28 0x35cb6e538efb530f37c579eb98bb8d5f779f428b7b6bfe150dbcfbbab8ea5be4891c78485bf9d730a82e9b44499d4e382e190cb6cf625cdced7110dbd26b7089d36a1b4ce7625337d5768a342afb0255cfb764fd8f991e7db337d84de64979afa8da2475b51bae6ce01797f33275c5578451ba6c5bf6dce6d9b777f4677566fd1886122dde48f26f99b384f84fddd9e66314266f96fd323cbea64897db69a3f9beab97e7162718d0e7cf73fb1a526cd7305299e99d2696d233d5f0370c76ea6aafe329f68c05f1e49fbee05e5bc0f1d9528ea4b4ca69b6d82b7ce205ddeaf2cd70b3d71883df4ef9c7bb13ff35e49be03c24fe5deac534fb2c779d93e5deafb7333e21518aa440eb97ddecf68a49fc2a4f825ab71cbbf3166f73b67a1))
(br 204
(pk 8 30 0x5bf483d5759a4de6a0102cb56ffa45a6153e8d1bfb576700fcf075a61177a032ca3734cca7aad441a68653146d3ca7f39df7316f5de5a8b8a02a80f79079f8139e63144e967ea0fd4cf4e7bb33cca3db9c088a4581ef22cfc4e8aac1796a8dc650273c11aa20eaf045ebd4cf73dd82373db5c828413365dd5d2f8d2afeeef1b50acf542398fc1a7f32d6606fbcda2a0272d76ef9208b103ace67a342a1f96f46ee7d20499628579acbbc467d7)
(pk 9 35 0x5bd3e5bdde4d3fae6f7db13e7a30a9e228124c7b48f792658a0bc5bd1f2f798a7aed03664b40169a1248094fa9a5e638a62af336a3cb632af8b7f3903726daed1af77391d726fd5c5f1fe5802a6dabde6f53ab9e2a3c8bcca26cfcf577c40a0f14c9af546eb3799b40f238882a3b6a12af5481ebb8af0f79a7d7396658fc46e5351aef2d572a2cf1bce7c0f4010af4b27ba7904fc52f9fdff0882f23aaf054013d5ce58da98951999dd9cfa3c0fd58da26c8bf569bc68158befb68f32d57aaeb994f4d3abc3d1ecf155a4cb65379a7cabb0f034a93d8db1965dc6ae7156f679bf17b56a0130f07869654225be2aeca62de7bdb03d4f30f478fcf726c901e8e2dfce47a06e7e8498bd6f30f68a9edb50beb56ba47eb811ef2d9cfa377aa027a5f351e2d3075b6d720d9ea167cc40453eb7bddaed306a8d25ac498ace6585cea25446f8f500b4d4f30f6b9a67b50a8b6799d1534ec6b8b2101cb8bdab73827d265aaab49fcdf6a2e526c5ed340b579680bcc7b285e692531efbd734dc76e75ced9e6d6cf316b99dc7))))))
(br 180
(br 157
(br 166
(pk 9 25 0x5f8b507b0e009ada250d38b505dc9b467c0f4f926af344e75cc1c22871b3c90780246e0f24b5eb2057e13f720093e03f9e4480f399a2d61a50e4f194aa1a21a3824220b5ef0cb97b2e34749591ec1e7aa12debdad9b7d942c84cdacf40b483fae4709fd5c6957672de4dfdc81468ac8e9127dae9bc393725d4f8d1bdc9370fa2b9c972e73f19b43878e64ffd08fab48a357e2cbee5bca9453391daf424bb56b0a8517b3da28dd491b836e02f5757270f2fe0ed4b4c51b23897d4c8979b934cad99873078e7cec2f356c6d2e17baae638749ae649bcd7318d7ae39f3b5ebc89d518d772e1689f5892e62cf2de399ecce73c509783e3871730e1fd59cf9667c90e183d5658251b82c6a73a1d15ab31cbecb1c82c87f701e6f972ac933ef6ef6934dc972cb46e2b111165d6eae6790221afc4b632e7a6b55d7b5c8abb193708c434934e9efce5bccbb608ae47b548b61365af6838c5b51b8d4bdaad8f75ac897c6b67a7cb92cb61234ae846991f12931ac8eb79eeb2eb85b04542c711d2c124dc2d07912f8d4f522cda939721d8cfbab594873590fdcb0c534e7a4e4c8c6db1d8df52355e37af6d353ae50239e04b5a13d36f1)
(br 174
(pk 9 24 0x7d13fee922afdbeae55e288dabe89a620da32ea7787b9cab1ffd7490591d1b2c9868f4568a341293a4a72ded1b4504aaaaec387123f8e8dcea9369a9cf7e72d441eaf579af424941e2884f44ec0d1578fede3d5bcca19565679ea048e8f79a851ae7439a75ef62a81f2e43e7af8e42692f306f07d0a34f1c878e8d120fee76d73840f92f52afe6ff9e65bf2df641e84ffd95ab2ca33aa83acaa7939f7d8de6ab04a85cd33e8b28ddeb1a066972ab5963a63f478e9361aae83a85cd4fdc8eaabd14e64091d42e689f8d0df5741cc4488aae0e3132a34e78755c9f802921dade27fcc3786f1f0781f4f8f8e7b87c9f78e1bce68e8bdc09579725ea9007d4bdc8855a7cd56932ae1ce451d43b10e6eddec517b97508e757e579e61abc74897a8ca92f12912d54e7a81e213e35e5eae81735e6328657a6af44decb76ea167)
(br 167
(pk 8 22 0x43a292e35af8e73e88048020f7d93aea48fd447db6135ef6dcf2b348dcd53a113d137d26f239b437c7ae4579a557db68bd4d56e161b9a7a098ad78f69d369b68eb98dd1a4f859dca0ee6edbd4f55f1e28c51bb2d72318d6196f3d73524276ca0f1a5ef574965a467a37b9ace50bcd3e34c90d64ed5c9f8f0b1225d4cfc483b2d1456779641e2ed8ca55636793d369074faaf48c2ab27d0efab09bc4bd5c65368ac9f69964f33ceafc4d793e0011da3841f6c6f0dbac2abc9f05e7b1a51b11cc56545e68b7b8973e6d5676e975ecf5a9697343e3989964ea2a008e68383d1fce235b7370f9a4348d5bd468a03e0e4fa46a13d5b)
(br 178
(pk 4 8 0x1e3c8d9891b3aa7a73c0ae4daf3)
(br 189
(pk 4 11 0x2291cb9bc453ef53d5ed5417bbcb6b9)
(br 171
(pk 7 23 0xce89f1c7195af23f720e194ab83d0e4fb5da73f48b970c21795745628eae25ab43eda4dc2d72deb0a4632b9b7b25d179cdb28d92edbdead305ee6a37492f60f7793ee708d399e97146de9576bb84228ea0eb3584f5b7a3c657ad52463d93651a29f29c339da4be8856121305a2aca7d6b43cb94e22450f96d712d2874fd5c07bd25cca195ab21f348e6f)
(pk 9 32 0x21c53a1d3e57d531ceda20b7d9573286ff35e525ab314390e9f2495ed872a768b4a49e72ef7315edcd41d54448ec9957d48385e043e76b474a7d21115bcce732b45ab27f6d273f3edd481735e9e72310e78eaa3082f0dbb5639f3bd4f5999d7bc7a818bc4767e8727c7ad582da937a469273f7aabd4802abf99ab2a9bdea7a91bcccb14409a46f73f9a350777a7d7b5531c17c78fa7d6b4746d5dbb44f3875e5abe727cf5655f1cfb9749a3deb7203d1459589098de31f730e287c47d5e9be9cdd793f69adb84463d3a8ddeadb1ed6459abe13337ba0e0d59542f128eac23de351dcd48a489b8e47346b13a4b98700980fcce3c76ec628916f7474453e69a45cdef0b087ae678fb4d1d6ad6116d7de4f158336bbbdff68bec22d313abdd5cabf9957cb2af2afa71e1ecd3275f589465bd165f51b9d61cd376e8748bff650d60f8fe6228e996db9faca08f7887ae914f8b7b45578bcf66109bdc07c75727b909d964557698c20dbc6a462358fe635957b948d0736fbf3cf469db815b)))))))
(br 151
(pk 9 26 0x61c38d523488ad9d06a3483c0a9c8fd14fd3e3a02cf799731120981151af24130b5652e6d37c55b5261887f5891c4d39404ca54ee736ee48107a0fa44314b9eca7d6992012870732832c56935ef0d72bc0ab9c3a44a6dbef219be812440b1407e57a7ecf0f8eb9970130f790a41744d6438ad73d591f1a49353bf3a1f244ca47914268042474845671415891547ce9f204cf5cc9b530f6558a4161c0a65249a9e9cf89f1a8660782c6e39a02e26f6b927a6c16677e8e59e35c683e809be9f85ef533d5243c781fc338eff8546549e0790c25de69cb32d0114a45deb38ae2352386a29147151f736788e6518fa4d724455cc3f0e24c5356b81e6b8e8399b5644faa4e79321b487cdf677cc09674df3d1aa1d95ebdb3d26f3697f5bc817784b9ed759d524f34a3d0c6fe7b33675617d8a4560f94da69705b123957f1153de07d0c16d30892c1a93dc54e9b2de1247b3e28b6ab7c6914298f9267492095bf2cd70a606ca694d828159ee7675a6291f612591b866bd9bbcc43eb2812b2bcc116b953ae2b34db9d969287aba1)
(br 166
(br 122
(pk 8 26 0xfabd9a62bf1d0046f5e58d37ee49404a1d59c7636debd949b44268ab78ca7bd5cfafe05790d06c47f50f6e2f2cbf76ad472c8fba52c8e5576ad464fa84fe62df1274e88da025fce55462653d11e847c976acc543ae10d57698c38a2b7f1c9887cdf688c5b6021b73e9060b0a50c72abeacabbdcca240215e9f2f24193a4046d7a1b7cb17b0910aaa8718d7eb8e64d94621f1fe2bf1daf697d68b2cf6022ce524495962f1ca00e59cf98c39ab3ea1cc43e3d87b7f24994b9d336b9aedb2f37)
(br 127
(pk 7 21 0x2961eb7b5ca64fb2dab2cb727a6b8e4866f9ea12bc1f456214fb83e3d52451e0437b6d23ce4b9e9b755af31218ad8f5213653aeb0bbd22838b7c691cc55204a35653d1588863c1d1a236066c63859728d550ffb94cf5cf4e10c3bf745e6febc89097cb1d8e6bcbdc04c26485bd1a5f23aa41a436353b491bab245df242908fbaa857ae63b9369ef1)
(br 117
(pk 8 35 0x3d29cf6f6438fe5cc730e6bab9ff1579f4b24fa8c527a76a6d1ffa1daae80bfe9b88e169632a4c04e39b0dbfad7af218b909ede5c67e365b848680bfeab8667f0ff381336e48c9e43aa4691bd01e7512a33dca5360927cdad7937cf6544240476e7abb844fbfa1cb93e94aaed4bb7c7ae21c6b9db5a032f611ad967f25d0141ce3ae7f46a178c6cf873fff5c2edce607cabb5cbb2cf63199e76b9c39b49f4b2ff8c37fcb6bc9165f381233244f423ae6bd19a5967b10f223b3d6bb5e720ab9c03c7c46aea61cf8da6e16bd01a70774ed67a0bd6127d971a0bd8febc0ac2d48e6638d77b2d070e425be2c2538db9be6d4b2d78f663aba983fafc42ae811a8f66d971d84bb746b3cf4edd9f0eb0b8c549)
(pk 8 25 0x691132ca314dc91dced23b7b87da3639c390ea91a86b5455f73a98970b333d2db9c7b2a5a5ada21eaf70e8391b6521d1bae1f2ca526dcba493e0bfdc565b739524b8760fd766629633d41c73e7c6877613dd26ca76edb07f5c523d1e436e4f999d84cb0be1feaf911639f87636212a04f789db8df4dbdd55de924682a11b9bd8724f4437e792e4fa040f0cd6549369a71a29789585ff68c8c8762194c422d306a1c722940a497bcf688ffdeb2bc48497943af67b223d584f7ef55cdab98c43e919bc87e7666c63d35247c4a9f8c51523fc3b5e1f03c15ef6ac5f622fd940a88a7da6927d7143eba04594540f70b482f6996a814921b5cd45f9195644b92fbd53))))
(br 182
(pk 0 0 0x0)
(br 178
(br 127
(pk 8 27 0x6398c56459226fbcc48afdca48fcb6bcbe8dccd4ef34b2537da6d1cceb5786450d219be40a3d25de4721834dfd222bdca4df6190d8d898c529b3de3c7c459b18ef1cc4b0c86a75ec22ceb1ade338477a91292def5088cb15555f798cec404c51ef48363733304ec7a0e62db5f6308dc9a6d2676194c112479b531245edc3e8dd8ecc77c910336aabd825a22b339491cdf5cb0c2962a91019f8de1f2cef2a71ef9bd5b44734fddb6d7be8ab21bfed48e5a21f693ddbe62f331c6a597db568bce10d2308a4d99b561734ea5369894b540b334fcc652627a5fd7)
(pk 9 29 0xfe62ff866a665c69d49ad7a3daefb474efb99e90f8c8629cd8dbef274db0cfcc6bdff49f7c92a928658454c0bdfde757439e92c8618a9f7a6c7214e359675259fd9d77b85269b489ea1de61a43b7c39bbc05962ffa8051b8df1d2aaae0b58422f121f40a02d379a3a9b489def7567990ea74e779def5e6290f2431b51abb71caae80bfed13f86611e72aeef9246b69a5deaa658a35f48258715af25824c3c86914dd7c7636588d1e66d4e43eb9a64f1e9fc7d4c9b3fa35be1fd4d1d7d8e602746e28450f0702f089f74e9fb1263149fc6a5f05e6f8591573598e6329b5022913aabd074d82f48d84112357c529f93f9b2a5dbf98a7114d8df09799ebb76b8cc02e3a227ad48660937fbd256f16f1a82436e3146a4af895b6111e895af49e1998921ae71d17c7c5992286255cac2ccc6373fa454770da612ade2b2cc34df2ff788a4ed38b7ebb1fb9660ab4d0159c74df23a9f9a84137b733fe4592179734936c793f09229e9c8c57d4e552a9274ca7cc6905906dec2b997d4ebd9ea3705e7f1ffcc2268b10f7f8e2c3efdb9ab475e6d33de59378d2f78b0e4e9242763a8083e3f9988de4a4b2fbae2f8a412d77be367))
(pk 9 34 0x3d07e5cd6372990159c1e2bed4cf71da24d3594fae61e45ccc049be11dbcbab8c51d0e53b6915ae8d2ce3d0e6de73e9aec38db2807cba290b22ac17243791e8c8aab9957c8021173ca9d01ef06503c07a9b6d7fcc8735f6c0f294892ecf251cfdfa614c08878c2ab25c6508a45a453b692a7595ea4d03d611db92b6f4754f95eabca70bd3f25c5129bcbbff571948398e43ad7192e9fe980f9a91e5c22877fd5793522e58dcabcd8426fb2ed731d22526f0dfe611f49fc3e87595968a093dd148ac5ab37d1ecb59480f9d5c5ee5cca63af9368114bd0a5cd7989d657bd49a9f82f45408fe6ab0e88ab94a6c9725ef1276cd2c5a2b28de7a8136f5d228ec5e00f8e97cd72a48f26aef3b334b6b380785a93b3f2680f37bbc097d14e1c9accf6cd7be3b9e47d43a9d957d022569b1dc98da4fb12293f9f183731b1cb6fcd60101ba1bed5a6cf5cd7b4dcdb293642112db82ec273a38c5ef1a73bf8c6291abe23b384bcdeb988e7c68e8ab0a3517acaf32939d4ef347a34fe8aa917ccecf45e1153bee485cd9c790da43ed16ad652a4e7c79633b5db4564a4dab93defa1))))))
(br 176
(br 108
(br 112
(pk 9 28 0xe790fdce4541a99aae093b503b46477d7d8af22bd67129f82be2f1f74e4aabc51b9df61db922df1cea2a87ef5a75165c87f9b7da94cfe8bb1174e470a76fcb8fc9be13335b0a2e76fccdbe72224e7fee6e6d81255f2e13c8def7738569095eae791bdcebe3d3345ecf84dd583ae5f6f325d375f9de223ff11c8bf6d036eef255e9f957e665b5d91c36aef0dbd45f77b6a99895e6a013994ee712b581d45eb920c36e53ad47e0993878de5d55ebe39ac8bce67cf5bca7c5a8ff15c207edb5e5c20b4fb120d95577de3be29e3f3af63abbd558e5b07b8ae125ae4834dcbafba364b8ebe61ee2c90676afa516455cd3eb33ceaa469b858974fae92e0ba727ed75cbec1b53ae6bc97545bd49fa66538f78ae65cd3e27ee752479b4be3a53bd5c2d2db2e96f73cbcdce8155e5392e72db1c7d75e42954de0e4b7b9e5e7578de1d204aaba9f25d88babcfd85ad5ef2a861799cfa472f7229cc707502db2d573074bd84c9f8e8bdbfaf8faea62463023abb50697b1faae18e810b3717255fd96a1af0972b623f3973de70de449ad53f765538e81516edc41b10fe288ededee3)
(br 182
(pk 8 27 0xa2c546046d4097eb7b5c9737b88ac5bfcd674589abab28364776ddb9b7733679b95c5890decccba545cd35aaf5c836b2935c4448bd65739757245544d667c1b9f8c240845a53fef16fc64520f2e62edc1a8d22c097ea34fc1b36ae5deb51e3bcdc49b8a2ac1b15b1bd0ac5a8a7863f24d6f478b5a730f9c6556b46088c63aea53a3bf48177b3e5395629d9464f31d8a77a071dd92254e8e9e390315df54534573af237974d6b90a5f)
(pk 9 30 0x12e5de37ab9d3f2ae63351129c54c1502db1dbb724f1d5d6f1512dff40a5308b07e7ba71f6ae8d6a6e655d2ef702c8e6d237a2f666d1b39dc4731bdb7aed49ad3fe52e62ded7de73917fd0d8d7fa6b31a4cc4fe2368d69c34da5ebdd522f5daaaf97326d18b7afc5de353a2f05b28eaabfb97e378360d3f8517f025cf9de6f52478c614bcb525ef653cfce7638b7ad8e7d1fc4a7057aa3ac637b4c68fa158cdf31955b0dde8394f46975f1b7f6a85abcf8a980bc7650156c6b0779cc74baf2754794c0563a4c1fa9861751da894bd3bd455d8e0d2dee69ee1b493b70930f2abd4c482a3b257bbf19a52e5ec36ef918fb57b2840c9ede18143b6b3abd52e8f594a7611f74f179a56b777217fdeaae2a2d7670d38e6288a45715506cbf8e97b67c81a75943f4917fde5f45e252d60ebb79bd2e46b3b092b7d39769753bbdab1cfe8160e7daa5da5d164d61b1274e8e9adde35a328ef239c2dcf6c0b6503aea0f776a60deb794e3783671eed7b4741799f59517b2beaf17bbb8f11ab79285da9a3db6bcc1c73158de0d809aa848da56f838deab5789789de77a2f5fa4a34d34e6db12ef891d1becb1448d4f7b4b8ec5bd4c14bdd9525de257a3bd7e974d6d)))
(br 124
(pk 8 31 0xf7478f95155e9fb499f55c0f53347572145a6cba7c4e5c92f7339cba3b52707f0c304e8c5330b9bebc5f4d01666dcef15e06beb9d263e9c5daaf1fbc81fbb29fe8458bf516bb73ca46b305e53c753f711379d878c42dfced7d7cb202e9c971f1f97655d2782d6f31cc4f4bebc8ca4f851b63e9f89d46b6a75ae3ee1156ca8365f0691cf7c3059b4128d5cb446516f1b64bade1566f33e9bd0129f2bc1bfe98e67de680ea2050bc7eae3b7e7d783f1e53ad8bf77d1a3a4d494fcc4ec973dd6f25345a4fed7048ad2f49674b63b0fcc751a3dd43f8faaae5ab77988b7896e10fc560d90c1a918fb5ca7d5dda48ecd7a4a69d53f53)
(br 92
(pk 9 39 0x73897abb9ced268eb8ed7a840b280ebb0c2fc07b7db51653a7cdb8b255f89e97e55d4f579b6fe29d6f250ab83cdae151a4c2a3ad4488b4faccff178fa35241f939eae34cc731ae4f8f91793aaf6936c283e7bd589f2a364eea1aba2d3e3b693aa681588f525d77572da4f5c26b949bd55167a768099f50bbcdf0ed6f0ee9c6bce53fd8abd4faf164379ef45c74757f07d3e925332ae1756d102b1174a893e31c7539760f8f0bf024bf054f813a56f551a63c73eed134a3d8a492552edcf7493126e8b28b5beae61aae8d24d6f11d4f955a85a4be73ca69575be22de317168a3b570e4f5a2e20adb5b25f0eec6d46a9c736ada43f314908b152d1e78a3edae1f89c12918df8c4a05ebf4fcfb0eb884bfdd3a7cd5ebdea5dc79269247fb9cbae9b37dc700faaf5013dc298dc85521d097d760d1bfee8d05b5e3bc34530f44b637dde5ce327c17a2957cddb9166c4b5702597c339205957a1ecd73d4fd1602ebf38bbab93e6a2e4289525157f65)
(br 52
(pk 6 22 0x7babdd85a45a4c9aa3369d53729ae435b2b44d5d0b5e3deaf6bf397724c53f5d0a6b2861c6ba3533e4d5cd3e2745)
(br 44
(pk 8 34 0x518ee3bb6e7277aaaee225158371eced40f6d9674608b30f1d87e1f7b9c73a82d3ae853c757648b9fb0fc5931e89574d3f973ab3129d577394d793a9c703d771e03f1d29aec5e1eeca8a7d9468a27d012eb5d657da8c7b0e5372e835464e3f657ae449fb22de4c43e1aad8c54d3613f776518b1259424a1d7238962f1a629fcfb814d90d576bae56f13659ea629887c12d76da02255c935cfc74752df1e0a83)
(pk 9 25 0x2ca92476bc8624dfcca0d22fb8fc7bbab837a0229a7caada3dc539f3d6261eb9de0591f18c97b2e1d08c46a48deeabaaf1bd3f1edb61fbb6b9374835a2d9548d26ef46a890247cdafb26d7e624a917efe9245ab957d75bd7b39f1be3e329ea459ae126be886f1f9d7194d241fd5937650968c536bb569a55dee63d768a4852fc7394f6f89aefb07cf62df95ea335d793694c7ba145ed797e5dd95241f1ed47ab2edab9f9afe2758e9656362ba229168b348897e1ee4c3dba87ace1faf2edcf81648ad7822bf39f069be47f0f8ea6da2e76ba9c0eaf2a37aa008e6e79128d422a012a28b2d7a2f311ecbffb710533e4e3127e9b27cbe923298eb0b44a36f986c4feab96ecadb18eececb7b9c5e5ebf65fafc1338e808293b8dc9f61333d712fb1945a5c179b572f33d59a6cc3e25b738969c1f5f9f6c3d3f3aae99f458f))))))
(br 184
(br 166
(br 196
(pk 6 23 0x5bf941b5b714a5cb548dde078ef2cbcaa5a28d699eb9dae62419de5b2fb182f03dff6bda29151902da62e71bfa765246226b)
(br 220
(pk 8 26 0x285f46fafcf6847368bfe6549f67519ff1b74458fb4237fbc22c08b3de6ca14b9f1eff76cfbc4fb578f7ff8e60a961f7013352da07e5bb73ec695229ccff52e81ab8ca55ecb1432a3914ef01e9ffa399dea7e24dcbd256f0abc58dd265b699a83ec46703fb638ece93fa122e07ea7cb2cb89316f2314751aaf4192e2dfb6978ca6d698a49f5e5ac33d5c0d588ff65fa0d0b2af7a84f4b2c936dac07ada34a74bc17ac2efe203ca57ca73486abdac2978e7dfe94faf117ed94f7419656246d45bd5250f6ed106fe58a9b5a5578d02bee29a31032e0398e078351a46cbc8e9368d5e453281afbfd55ed24776e452fc68cbab358f58cb235eff90d027a078db6514b2a3502f4bade40a7c2937e8527f579d7)
(pk 8 21 0x396043d55778dbfea4702e7abd4597b91c66d19d40f797f6c5aa5e03f125dad6f3398b880e0bd429796ab0920103cdaa327ce7db7a60e3edf797c4e934bb8b9c9f110c6beabcfb2ed13d1f45927c3bb289f5cb29adea5bc074096d2f494993e5ab4cf4d481459738ea17b803b7ef6e709dce67d44da356de5870f5942716f83b6c2bd422aeefabdb63549409ea071535f9ce76d06dd3e2f93ed45afe8abfd138ca4fbfe8a8dda68b2d452ea89141e08e1691abd6503d25026d69a6ca67ce6b97897adf2603d2f18e6d5f1b604abe8465157c5924bcd4e5b2a4c35aaf5f40bbd423963e73ba7)))
(br 124
(pk 5 17 0x7bfd4d5164fade2769895252e62ff97e718f51aa81e3b)
(br 196
(pk 7 37 0xfe13d09dad38a54f73987f139e804cf831ca01abd1ad2e74754efbc7198d4ec691498a5dfb62ab2a226683aaf2de0bd402b0a7e54a9ed331f3f18b396620a5f697bcd40265af99f5e4e7f51128bea138e919cfa5c6131c67a65f7c78a7e3f8e50894eca12deb503ca72ae3d74084acea3dce47a6afdea63418dbfad7a327d65)
(br 92
(pk 9 28 0xe76f92231c54ce1112bcca7e539e054f49f13893936da7a03b668ddc417a7ef512e79e13a7551853f50d5e6302638aad5d348ed84da7b458f5420f28b63b2831eaf6199f18e4ae1089fd26f55849bc4df3def08a2df3f8ea467a475edaee54b9c733e1d01be38c0f291a8d399f49778a4c5e671d5476517f6bd89d655f840e37dd50bfef290a58e2705e4d1c76d46e24fbc548107bd76c2867e1d12852f52e30ac23b7789d540f5b38af6115f036d9d09e99f40a3acbb355d362668f36a804cf93436fde25e291612ad89d26269494f459c74bacaaa07c5e2ac0871e051dc667d61778a471f6ce2bf2d97d3e31c9f715ed022705e2df1797ddeb097e6a2cf88d5de538b7f7ffcf7672f8790b78aa37b7496884bae0ac6e01a7fcb40a45244cc6f4744bc51a3968b5c1d8bcc473e32731b8eb281f2f)
(pk 9 34 0x27c6302290a81eef238e5ff5b748c6a7a544a2c9ccf89557844b69f8cebf22a35ce1f3d2fa8043f24e9eaf01aa146a4ea22573c79a7ff7ab0c8ad35a86ffbcbc3d8a6ad7f10946dd54e389c46c747bf7b7c27738d68b3d1be8e8f6449514bdec6faf8bca805be35195005ce1e8891ec5938e83ea239eabde5e1a94e331837f1e9b2bc17a7ed45458963a6d14ac29738e354be041b4f41b79845459387a9c17d5e9f97b8897a86df89423e811de9b2f1d9c76bd9f01514c5933ec673de584d070f979270a5e93ff3e225184e3a5f6c1868b5083c37c5473a53e843e1f99d2e2ab33e71c0f6a2b08945ab5138fb71d53a7c59c74abc9d2ee746af6079c75f9146a5487ec347a34655f1d458a4556abd571289c4d5f8358a84c538c7155b4c9a93194f497afaaf1788c70bc5271a2c351fd440dbf14f84fa491db6abbbc52352a48625e2450d87e111854f1d145f167ca1494bc6129d7c4cc4dd333e12c7492521947c5f4fb3a5ca2ea9c703e2f318ceabd1765cb28ba33186a157d0b4aaf143f4789c6fb39432f33e430a5271823e6bd98c9abe4599ff10078a0bd1d479c49476d32a20dba8bc68127e9cbd9c62f0945302f4bda4a2afc8e83c2571f2d6f)))))
(br 192
(br 158
(br 127
(pk 6 16 0x35d7243d5a9e04e596f76f2eb353cb677e66d776e7aaa4e65c78de6bae8ece25bfdc2368b634fd944f85)
(br 196
(pk 5 27 0x41ecf095ea0103d736d8c2d306c03ad9b4228dc7b07546816ade6aa973d27c4f851d82f4746f)
(pk 9 28 0x388970d41d52d4938ba1d45955e1e5662ada96927d7468baf427ef09d7e7d7f09e7ec7f4dd51675ee8e9c71ed3f11ba7e2d81de74584401d6ad45029f16d665abdd732e93e39e3a5e110e8dfef1dff52f1d49cda735de3c8f625e4f863aaef11c4d4b8e6f835b6a338c5e5f93807a2d3f478ed5705ef325f6613b6d500e08c977a051d7a16f8aae2706bcc7630844f493ef519752e2b0e378a2c97eb8345166f5ec37d5fee9713ee3a1febb70cc9755cdf47a5e0d6a70c37d19debf1946d43bd6584554ba3e2ab184567de8e8e5aebda5da68890f89f5fa8b09e8ce3a7e37ead6522f16f7b93765cb8f627d51197f47e65d3326fa3639f3e8aaae2065db47d2753ee4026589c22dd46593cbccb5d2abbdc49ff55961c9b9db5e76e3780771d965d5947ccbd346e36e1f5614c625ea9734f8e5df5781d27459125657d1da0600aa2d59ab9fb2c5950f459757346ed4aaf47b2d7b08bbe2f2aa1de8bac6039255726edf7d871ec6f0de3ef3e22e8fff71d04ed3b32ce1c87354bacabf07c7d248af5571594bb004e7c3e13cdda65445dd5a5f0e8dc295497c62cbf53ed49f57e4387cab07e371942a9f8bf6327658bf8bcb283a392a24fa370a1dc75c767)))
(br 166
(br 108
(pk 8 24 0x20fca915124f9ad728b25f45e93544937324b497eb9ef088a8ae5e973e736af6aa37c4f91664da60b227db42d4166458ed725167aabb78c6b99bb28bbf548bbd8e36dece237af64fb33553596bca489a6b516b074996f5d89f49fd0aae9e4e58bc91b1c8b126b5efa2441d8e6a09d8ee67abb7798fce070ea3f27dcf02245ae83f106c5be346a8148b20f267f5183793b8d51b74c7f67979c522088debeb99c5e8db545aaed3e36fbb5ed72839eaac08810d3ff789f0a9aa9922aa401551a9399d23075a918e0fcab92f9a9ef368dbef5f81f91128bf48e08b72a4e0081a6f8aaca1bc36ea66af5106f802a2dca2ab53cb512740df02bf075aeb977c5e08a8b91917d53e27d2f492faa83f276b97)
(br 124
(pk 6 14 0x12f2fde7a6d6994c7b0fea69725e0476a9f5bc313f5af5453e112f761a4baf86d5be5e2af973280af6bd2ff7fbab)
(br 92
(pk 8 34 0xa2c4bade9f0b7cb8aa370566e0d91e2f1eeac3bd6f0598bdab3df88f601cb7885363d9bcc495265a5d9ffe1e4df3fe1b5707d2ea89ee7bffd74728b7cb95267239bf57c625eafdb8f5a555c5ab1ec574216fabaed5542da455ecc771cbbe707c11ab9b49f695cd76a628604073694c6acb3b3de5ed100f27c1b15ce2fdc729b45578d06fab9369f546c2bcea93738f62df370697e27fc492ea89e9b49160d81c1fe29107dc74bca68dd731a349f23b48ed265d923ffee71d2e4e4098c6a5fb5e5c83c6e31d2ebe63922ac5f2f1da4dce01daee3957a989e2c8e55ed1a91cb09f8b9c6f3db926c4b875ab2a2d11c7f54f8db164aabe45750e7ce3dda6d96a614d3e2a36bd0552fde61c89deb9b94e7c61b9035afcec765)
(pk 8 27 0x2de3e6ae849b79b83f2f6898cb7b893f7292d7b46c6a6713ae89f45508597ca8975727ba857b2736aa93e12058fcabc36e0945ea9143ee3b19557451f026ca3193ba83f81003c56f84ed9447a1138eb8d9c01f94f7bd844da9109eaa065e68837c7ebf23aaaf6d18bc4e55e47edc274bf3691c3f8b255bb1cae4dbd557b24745b6d22bbc72e18f152f2cb766a45126a8eeaf25f0249bb27d42b28e497aca6a46ea89eaf6458df2dea14bc9f38e752eeca671ae98ccc7cabd954c5494d65e7cb0518fa28d435bb1fd6f3b75949d2cbea475cc5e4571f2ce7c1d4dd8c544424ed3498b7a98f63b738af))))
(br 210
(pk 0 0 0x0)
(br 178
(br 155
(pk 8 25 0xefb36bd26d73bf1e18d4ef5f7ba488e875bdb71a9b497891c835ab77887f708c8aa87deda22522756f7a1123178fb44db9622ff743cb22350e3fadec3493de4ca64d1523745f8eab146772c6f6bfdccb115bdff06bed5472637b8deaa91a136b5643eb86f964d7438f87315a3ce21d1b071f7ddab4948a4c546377ea372aad7ae88bcb7b447b7db56870f8a8deaa7f2db385ba11be5bc8b0fee7bdc88e1d2e79c7be304b515545948844ef31c1d22115093bf4873790effbdd749c55cb4941c6f49834ca238b796a5b8d069b4655548b5627779aff7496b)
(br 165
(pk 8 21 0x8ed99ebbc5bcde2377a915f1b50e5f1103e8dfd572d5b9cd65f43ed8b7b5d4c4d3de4bfe8e80e2a3b60df66a74cc113d51df74012f9b5ce4756692bd94c1a0d9e9bc01fdc9c658a1371a124dfba448b7a99892f9ee87675b39d1b80937bde3441cdebf127de448d5307fae5f1ef149c096723bf69f09ca6623e68ebd522557936da2de178ca01eae63c1c84de61999d7b00e222d9b586198446555e1b3d79a3d9223b4026d0898e73e802abd224ce4762cd99ae8b)
(br 215
(pk 9 24 0x1ce37a0082f269a97c3e36827dbfb42752370e9225b66d1a80e5a807f505e6590e17af8da1d4018a23e0ed5accb50750051ba844f45acc2ae736b5d766723a8bf125aa1dca933abd6af1516d82f5d143677236c4ec5e5c87e851e0e9f6cc8a677aa3c1d4db9e00967e1e00e4eb511be59197150041a8f6b3cb6c1d1efb72eebc0e866d6358b60aafae41b72e7cfa2bc4bbeccb5871b57aa8446d5c5bc666d5cb5c5bd365a854a8b2e1c1f2adff8bc11abd4c78ea11946f49734daaa6777a6fcc06ecc35036f1b9162c87c277eecc17c1c532ff9a046cc1b50b9a352ebcc4ee7ce697fde13a5348db4655caaf0d7d4a2dafff9eeb58e85446f0fdb655fb3bdbee5fa1bc33964ab955df077fd4c803db90072da21cdfa3ecb43ae8bafa9b923ec3e131515f00eabb5d55a2916716c2b4233994fa16e44951155aaf4946e1555c1b066f5351d59ddf1d2ae7c73de85224e43867cdf9bfb474a6378daaadce3)
(pk 8 29 0xdb854226d739caf52ffdaba45ff73aab0da20795bcf5ceab7b501b00444332372d426d067578b7dc92269b3f1272ace6d4c8dd9caa46f4581c0a81e4ca2d744d4380e0d557ba8b13b58aa0d9560eb950bc755e4d074f46536a463a0a888b33bc4a857f9a8d475269bf328b6a2f71a8b330fb6c9b9717945d5e4935eceba51617917cc6dc9edc35ef07b93764522f5bd8da2abc2accd4c8a45c61a1eabb1d23bee114596bd179253e0e82f6a2f32707f5bd55e249f536b31d091796d579e6eabeb5))))
(pk 9 30 0x2374d72d5c8ec691d922a2e380ec76848eaaf0026be1312268babcab2cb447e3a4c3945fd0a8fd2d9bd66b286f8eb381db96aeb79c76ad654b291b4584d02db1bf2bc16f76ea8a868bcb0b799e0e5450f15de5ce44be01c6a5aedbfecb325f5e1cb3cb39cd4fbb6489a2ea9ca2dc1d51040babdc160d2a20396dea8a7f2f7a95cd2383c39bc5bf1273484c8783b45b7b33488df1124e23a6fad51d8716fd4bb700f0021fb6f16f37a2aaacb45bfe6df2cb2c37d3cb51509aeb2c09459ca5ab9d14df50c0124b8e7e3cb2b376e37bfe67c6113a043ad10378dbd0a3ab32fb95225def12b980f57a7cabc0db9aef48a040707525e249de85bc2dd5d578cf5595e93639e86fd099e05de91c1d2f2d62c85d3d0741b45b6c6f595dbbbcbe8a650a81dc092241bffec7aaedc0748c0ec8c1c87474546527c4e4095623a47817fc1b18f221bc0e43ea291a9e51baa21f60e774587396d483521e45515ab44ab5795794de9a4a6b2b56973563309f841b6baae328d40746ea2cf1ef6075007beec78e1165112caf5bbb2a227499be470cd57855cd6990f2ea109e6c4ea46c73eb6d7c9f35d35ca97bbd733db9)))))
(br 174
(br 187
(pk 5 13 0x12795e0f5541c4a151bcbbb29ce270fd97425dfda4613c39422743813)
(pk 9 30 0xef17bf355739e6739347b54979cbcb529af8db29e5aab9fbcc5ae4bd1a4d2da444e77aded2f316a07558714c19d089dea2fcbcf39b55638c74bcaaeafaba5550b6e3a1a6f5eff76b96d7b25f1b73e27d3b5946d829e506e1d2497938dea135d0eb6be03b4c48c0e7296b2207f790f650a5537b334740f1b576e039cf96fb6e3b72a4487919cfa65ed7d657d8547ff333e4d25fde55a1971ae97f70ab6f564cfaca802026edce390f5595eb341c5af7a2013df4c724d4695684c20b548f794d2f1bcc75ecede34276af109e5c6126f5da63b5969e143ee8d6baaaf69b0fba15be5ed58eaba6273e7d39c6f97bcd561f88df3b1852f1e739a6e7f346e936b83bf71bc4ea3701f42b6027ed8997c5ab3ebcea833cb84a63b185eafb8707e0fd6f6578de43bd4fbe60dc69a5aecae1313a7dedd55636a73fd9c684a1d1734e77d8ccfa6287db234b79848721cb6762ac3353cb4dea5a89daa057bbd45581e5b59aae36afb73554913093b1c7bfd32b57b28b57125db7570c0df1a91695b55ee27d285d43341d5749aaffb10f1a91f506dcd3d70ef776097626ec2af12039decfbccc3d32ef5cbeb2b46c3337c614dad5429f))
(pk 8 32 0x21c812ffbc5a88d955785f16a298f6dac203a689b2f317fc2de87158de110cd345f0d853dea606c28b7a1b4f88be7d48d945af7dd8a12fd37cc872d5c70b66d509cf8c3657a29b9430f783c2de6ae8536cc811496c332eb44c41d2fcd7f5465f26f78e2db1cb9cbf68b2bd47969193affa9e976b883e5c7b4cdb3b21cb7a5d4f227546f40fb99debb2ffa88703702d7b28db87b9934a15dafa7c4bdde9aff9aba15d989b486d327ea8bb3eb4f797cd61555e6924e408ea9a802aad33eebcd7d0bfebbfb14c1d5f663735508a7cc75ed2f8727faf32e844f93abb7fe3a27d02bda5e3b1852edb3d550525)))))))
(br 152
(br 160
(pk 7 24 0x14f3f83f31d737c28de57e2fcde41324963a5c2abceec368aaedb157c4cb03999e99f4363b9d94cfb4827f5c906965402078361f8de6fb45f634abb5876f1d3193b62c9a608c6f28e91aed47409830241a012072be2865dab977ea2416bf397455c645587e5d8d5191bdad34521844514905d9435a7d6519bb)
(br 125
(pk 7 20 0x4106c1192fabf1349fb90d41b7a147b47227ee65bc5feb823516fe40b8e1d16473d156b979a483627ee6e508d88c7bcb95f18d5c08f8831e228a183e5d08ddcbe3ff78de5bd260ecaf518d4a4118fb516117f1375d89dc1370d45b1519448e61f6eff9afca974c8bf30e8b0653fae4323a9d25ff658688eb6cd48e99bb)
(br 96
(pk 7 32 0x20b6f5dbb5461378acd05da974db4c1b799b5ca2203976f4b55cd02bd8b7f16da2aca6d5f48c220db4deab09e96d1d45eed72af65aae6ef40a0c88538a20daef89be4355da641dc855cc7e2f52d5a6814159452a7b983972f595e71d1d51bb5878949f0a2bf5162689a52faa3509eb4deab298bb5734096a8e8949f2fd45ae85bd76a35f4138d0923da2527cb52fd734b)
(pk 9 30 0x2fccbd71bde691509eb5cd5ce92ab9ac230c81e144d4735ccfc2355e0a9ec46bd9958bff306a647e55e29ae7fb284755cd5e68148acf949227ccede36d352367c2b039e598cfe0a2bcc6265650fe8b189356cd7ef17e55d36e639b4f40b5cd7a2de9ea4f8a37635c419f9457e928ae57796f55cb67ab9d3fd89faae11a2bccb7f6353d594cfbbca46d853053f2d811afecd73fb5164a39da72ccba15d834bf1bcdf11d88df33c4190e7292d7ec3fd749709ad459af651d9f6234d12b89dd76ba4fcfe14bbaae55f5c9fed46855dce11d705d94b2a09a86f1375d8943230d304564b3bc553ccf84557a5920e58c8e5ab9165fdaf25b588b577a0e58baf8d53c4668b5efaffa9e1108dc21a3ba39164823a101e29509446b5d00fd241ab91ccf81ba162358a3ae32c83598d2eb4988cf3f10a255f9d421f942df08c6d5ea3208d94468a20d79f150a45fdf6244a2c4db7a3b45f72310676d4eb3144f4d41af3bb5f))))
(br 158
(br 163
(pk 4 11 0x1b75f3c23438cacbda5bc5bf1b2d26a1)
(br 125
(pk 5 16 0x2deab8deb96bcbaa321f5c64870a92149447f8f658442331)
(br 127
(pk 8 20 0x32d0e5d4b91c87cf3faaf3d1931a0c6bccb772118fb5fbe836517d8caaf3d2d83f8d2df727525a5cba41539870e79959021241964418c8fc5d3db8e78fecf99f8cd7ed12c5749ae811af963fae504674bbd24a2474696f1d972c4232a50e14327aaa8d12f8b2c8fd79721228a0586fa238c6046456ceb5ccb06de89692d73d5fe92aa342905aedb1dbb456f34fd8c8e8d2a51ea7cd88e40d546bf98d6f29)
(pk 9 30 0x6b0ea70a6ca28b489b20b153f5d4e390a9f71af316a8d2e8ed2fa24f5db91c8d0d59718fb8d6bb49659febc6bcd472edc8e620d3ddbcd27db135f560da7e978448e9664378ccc6b5718a1a5daee297222cd451439925849f6b2a1dde288fcc68d2180ef4abd991ba5023fcdc1c83f6e06d8d4ed2b286a6eca87f328d23a05574dca4ba07d52ae2967cc63e6b9bef506a7e5d29ecd7e0f864a701f9dabbfe3fd9635a64694a04bf155c425a6326fb49ec10d64a9e1aa9f3c19469bfab710cbbd374d8eeae193f9be7a838c5d5f9af5c2a0f9e6fe6f9445f957412ae64d611aca5fc68139e8dc2a288cc1f870f4dbab25bbd5740101333cde115381f1e1c357c4de7deba1e0906718bcd2ba43b5a9e53a1ca3548769351ad0eb296b3f022abb5f56abd05b7834b2bf9ae596345354abe3238fe510a34f34b7cd66b9b422b2a9c1b0e64353d7da0454aa55b2a7e7ad2a79afc46da729cd4e22abfc3ed1ad0e5fe587d9c586b353f199e4b7af365c39be37852fe81d25ed9f239f71a538fade16a0c93bae55350f9cf96d578a40981075eae26915ae6b2c396ffa0f6a8474fa8a3738e7d0783eab46191510756abdea4b67cbab96785))))
(br 160
(br 151
(pk 8 21 0x7e7dbb38acc32e3d3f04c3fa36f799776e70fd658a0a3f59f3eacb7245316ace381e456af2cd769049a5ae62318d81667043bc335f9e84abc9f0a81effb56e2c347be98b9d742ed8b4bbc3f65596e725c522bbb5dac54aedf51a9241157fd72d700f8234c56d2d42b425d3d6cb1d07e27dae8d811deecb5689a7e907fe4128a9e27f8936a345946a9edb06a2f7da3afaba27de6df029c5dc5634836dbbcf5e6e54dc963b3fa8d141a430aaed4f079ff10f49bf248365ed)
(br 80
(pk 6 22 0x2286dd33cbd3638a8b267cc463765f50c68b7fd7fcd6b9144628e285f5363ca8d1e7720cd68e8ecb7b2cbfa4299beae56fc6ef1ecefce16f5dbb73a855c50271d579df1bfed2baed)
(br 121
(br 157
(pk 7 20 0x11bc527c7dc56b55e36f98bb8c8b9676e8944c792c8cf398c8a331505e62ed9561b3b7e815d370be9173ccfe73ed74d5c98e8e39dcd6147ded67cd59178ca3b5773a4d943b32ccffd1b48e14b78f5c327cb6f37731c751ea149b933cc38a596e46b2ac7ff9c28d71e65ae91d241e3ef0c8ef1271da68f5e4aa7b3bb565d30f85374973b1)
(pk 9 32 0x38eb9c0bcc0f4dcdf3d09b777d2df42abae718c8395a680282edc1e39608567f150907ab38e7f1936bccb7953da769d9ab66637bc3cc3d0477daa66f36d975ff2d53f27d737dfd7083640e99dc2acb2fb585bf2f9c63c93ed899e2ac27e46e148836f533fc48ab9ec329fe20ce3a411b70da7b8b2fa13fb68ee599eb50a84fd337d459c63b4ab0797c242a8f2ce836d14b2193d8ef16d854279388dbaf24193e3f0e384a3a7a157ab1e57819b0eaec4cfe78a06c0c5578b449bc4fede07e9b51027de96f8a6d37e0aaf76ed44673c6dfa2df728b23bb3e156193be722b3d7cbb1e27cfa7f55e049183c4f8aa3a36dca4b2dce5fb29a4d580f6b475b682599dae4b2b7d7306c8ee32cb1e76990d583d65ed635dfa68956ca89f3697573f6926362772998f6620bce036cb961ea03c1d1b9d71b6d7232ddbe37d35ae67e0a35d980f6d5cc1210b1bec833ab44ba77695e53e638e8f57c5d37d1e643f3efb56fd7))
(br 120
(pk 0 0 0x0)
(br 94
(pk 6 24 0xd63141bbc17869b618f355a2001629b21372d5c6bd45ab07b06d541000fd76e25e5441c98a359d854fbb933d1cc3ccfb2dce5d)
(pk 9 32 0x1b6513db4f564d9eae97d420973cb4d254021453fab0ceaf10d6f28ced17b851d2ee2925067f0c9b412ee1459f23a28a483c7740b588a07c748ad6d7ab8d7ccc7f28fd9ae6f9c2ee9b8ecfeab977171808bd581642bd3768b4d02a303c83475f772359abd735ca2357aff704bb7df385118ddaaae29168e9708ed0aaea8ce381f77579b42191d3696749520d285bee177c120b5cd5e32a4335e5db90c28dde59da07a0977ab5f348badf68b8576b786f2dea376b5c47d5bf87687e5bca25f23e977b84867f5d837e8edd35716f6ad24761dbbb59f5ab417a855572eaed2572a30b245765f779fdab2a596ab8549f05bb771e70a01a9f259cf638a9349238bb1ad3f148e9b9c707b5cba50b19b43db8e0bc4ea372d515f53f4dccf81e51093afa6082ee2ed992ac12ac2860a7e04aa1ada62944a0dc2d13691c8bf4553dea3767f34e088b9f02d74deae153e8928edd8459d40fd98794306e4fb1c23c8c906937d92d2628a2bc8ab2ef29de5f0cddb4ffe03701e9182c65a9448398787ec77271da67520cd6ab8573b1))))))
(br 162
(br 172
(pk 9 28 0x2f6469366f8552ee121ead66ff92c5ede7cd3d2f73691469cd8ad70dee6bcea8125673794ceb9554ba37a5c86f39fe91abcf4fd66974d34c10b5a76792354a782698d38e2b0ada2ee4404d3f798ad25cd21371069ee30ab33f49e8e4df069571a39586559a9866dd508b0ab16fd29643fd91b8c555edf74cb93f16e5caac7584c6a922f1a0133da4db5b3891b567f17955869fa391be66baecbb9fa1c4247b339a35f079fb1bead4d75504c131ffce69f74b3a975958c96ff91d4e7bcf27294e4fd56cc36f1a71c21822d52c86dbd0e6afed8c4df34bc6e6929f5dca0b3fa34231c96f0a6325f4b8bcd05cd72934d7bf8ad5c4dd54fc18e3fccf5cb7aae289dc2a9148c7272af6aa8269e18adde23975dfab0ccd7a1348ae4a3557c61c80ff57364d36a7e472de19e92ac6aafc44db578df6fe7d118c3358f6a37d9fc336a5f75cba119ea1843d27f2456f16fa16bcc71bcd18efa6a6bd1a9228b9aa78467f43d947d8d0ab57d79afd591bdb9af2b0eee53d26628d9525a8a292431cbbcf6236ade7897bfb25f19238753e29494e369aaecd7ebb1bce4d2f)
(br 176
(br 161
(pk 7 19 0x14815aa5f5c72d790fa4866f2a26b874d5e8955ae7fe2713475e3a6ac3e8d43b336b205ae55e33f10d3403f5c43bf8fdf63da8c5138ea159505e9866a55711181fe25ab5e2d4f4e3a5d654388d0629c4ab428146f98234397404c727f48df64b0fc3fe1a3aca929324669d7a3175043f2a4f4d6922eeba1b9abf)
(pk 9 30 0x4686fc6c51bd254ee22896f0461437c143902e24587a1234e15dd72347db5eb926ba9f906e69b60a0e96f594515ec4fc8d8d3f81246f4772fc56a737cfe28a3515afc4e2167127d1c15afc715fc08bfe69148dac238eb2b1a7eb3ef674b78bf0b1fd1e1c039e95153b6d95e6d08a7e6b86086eed749e1aca288e1c38708c0b257b0bf9277079a2b780d6ba7c3e55a7f76d7821f341a12477996f6b9079b1076392fb796f3d927996fb08bf6bb442371cab04a75f208e63d8de2aeb9b45647356bf2de0aba6ba1906475fdaf0f945c5798d63584d3847d588f546f0af6bc7b4950a297f881f5dbb0243e23078095d8d5ca55711f9ad1a2e8f81314fe3db5efb0780f6deb34fcf555b66b79b88d41fc39ca861191d77ab174a2635bc9b02729767f4b9c63b554e71c778bc6a79c3903f65bc8728847e6a8cb79e899baad14fe8e8ba515a90e09119ab821c75d72906802abcd68bd04de55d716a476ec81cafc64d157a0ead54fe28846e567cabd057d3fa4bb708667f2f8343e9b8bf4e4d23b4b5b5e5511bec357a72959c779b1c68d63f27f24d13dacad713fbb8724c8326b95ae114b9b5cd3f9c5e97d6f36f08c5bdac286f8357))
(br 76
(pk 0 0 0x0)
(br 192
(br 105
(pk 8 29 0x1aee3f4e38e42a0b49351766a233b823269f7563aa0433118ecf5a5c21fc50f835f69bb5c7d846123deac1e5c2d327d037645f2cd5351709575605fdb4c336745bbb27cab02d60fe30232fd51aaceca1edde3409754ed4eba7ec383581e3f1587d2ff51c8bcd603c9f55e1e4e29a6d3d4080e5a83e6a1ae74b3b2a59533638d3b86a6b8721d1c87d3c306a3e6b69729352eb781097e348f552f0455e52f6e28bc876d27c0f157ec125d6f3796a811af7f206ec54872d502e50ae31acb7a0b3a0aafcb221dfe4c8d1185)
(pk 9 36 0x1f4b9e380ea12a2111ac1e23b8ed7500aca0bdca37a2f6d91652e5a9c71af1a46b593ebea140b690f662aa053f769f954ab2ac74abe6069a71a815b024b55d85955762330c15e9268115630c7dbc33c9098d9e41a4b07526bdab2a35085554ab1784627dae426e69ac17b1af66f09f0a118557bd32442cf53f82553511a15343535b95146de3583b4d95eda7a1150846d45cd4fdf6aaf35f9cab3619ca4896a153e1bc544f9a97e2d4446da14101ecf9f4464de2553ec5e2dfff689c71569b37d2423d78ab1a870fcbf144b79abd75da48b339b43998820f5f02c3909a9e352de7a27eec793cdb6e2b36d17e6663587e3568847ab0a052fd008bfe68be84c6dbbce8be354b35e1197e828721f2bda66b9f8d58d41e05926d2d97de6e6cb8bf2edb51a119e924bf5d83c5fe77ec4d850d4be4f96d17cb9ea7e2a17c2a9e7ae6aed1797b48a4f4bae240fdac1e8a1190990c51491aae0d501ebf3782b408a82a5f0aaa9a1bd2e802d72a21e4e3b9484d3f3d675571e9))
(pk 8 24 0xea52401e2b294854df0887c70a31782a6f1be8ea2c0f349b49a811b6cb1a0be7be2d6594461205386a912f4ade234418ece6318ff6e15ea309152230863d84b58d68eee50a2c9318ab1a469ca6f269fdde26bb96f158490f89c779acb572456533e6b45efb0753e7a31bf8dee29fbcce2f42231829bd428b21e4f34098794d50cea05e653a4fee50683a6b089e9878af333334d27ce2bf1a502bf8a22afd164158c9b45acb0e35e48c3d9bd459b4f42956ae1ef8934d7b8ec7ab34a35be8bd373b8ec26c6fd926512a8c37dd2e1d59fdf65f6b18c2c382bd2b29cb1abf00faa358543d7)))))
(br 167
(br 180
(pk 8 20 0x55cd30e937096f157f115a4629637f3d1f66fae77af607b486999bbc5307046378f662aba0e6fb86481ea761c6e21184b7aaf632d9e9b4cb4fb3e34bd8fe225eeae83a34f5c712015086dc0f39789237a4d36f309ae766bcb85e5c934e7a71852e83a49a94e37a0e2973aab482f3d3bf5e8c22fa153c397b8d268a7bd937892f2314e0fade97cb38ed22b259a6498889e8bde667a970bc08ade58634d4d23506de9c228890794f462a3f97b26b954eaa92e13d368841b1b65)
(pk 9 28 0x38922919e87507f1a12af73e6d184edd6f21c4611285c7bc5bcd4f5729e256ef65d9e8cd17942919785be44c2723c5a23786d9989d48c614baf6049961f8d48861d750ad8e32204c4d8bd2f02ae3a7945b6d245e9c444a1ef08fe8aca1fe8476506b6577d193e690aa9148c1be24d2a2c738cbd2e3e48f8910076f2e64718e21b8bc0df286f5c855ca11a45a4630a458ef6a338b956f01ef4bd846a348b18525549a97351eb8e594979bdb45083c2368b5d0e156bcd671fbcf120a8de36e9fa700fa772bd492c3918de0f94f0e7b2f6d7b440f717508c37a7c28d187b53d973cbda97bf1221d1cd25121d76c5af4686b2a0680db6aab1c6d28a8cb78c24faaf667b7852178e39a922cf3d27cb7c8c43f3cbc87a24abaec2297a8e0e31ec253af717924edc1bae5d1491a6a91a5e87b299))
(br 125
(pk 7 19 0x51dd96f438460d3f83555eb788bf83fcf06e0d8f606f3987146ec834581b54bad13be8c231f0df28eb822ac9fc829f1cd541334d0546f5e423219be8247c6d355323fbaa8b31e79f466c4bf0f4c83eb7aa91cbf29)
(br 174
(pk 9 33 0xab98a465c944ba8d39eca034cbd0e3bbee75c3ecb4081ee20551d722a2b95a9ce6523c4e3a449cfa4630836ef2eb842368aca2db16b90d1a2d4d4efa71c6af5487970130f1d6ef67a6b91e07e9f5c5227a0fbb1a75ca4ab9e2e465a634f4d3bb79155c1c84b4a059eedc7319bb1afa4a4fa71d232d1b51261efe6baae810fc0f68974f50267f67b2bd76f432cf0fa0505221a905af034ee53d1df46347ae2974dd22d71482ddb974727d7f219be8d68baade34a6d25c597073a96a2af5bf3e8b0345008510d41b969a9f48b6ba6754f1a1f175897788f5901315a5ea2d557316f7153837025ca1cc883a5e83ec432f6f1926ae5760d01dea2ace977c482f45697a8b5cd570cb91bdc4f4b9abc1e69cf16d76cf06d36d232821be2a5be1c915cd2dabe716f496ac86fae74d909aaa04b943b09b5230aaf21373c153bbf5c0132de2b5ce1c2ad5823cb3f87df483028d35e6c83f129a1)
(pk 9 28 0x4ea4a35024f98c13d49e0dbbc8633425d10735f52a2e6cc3d0eb99428692512356c28a9f3c32e6e84ba93c4ca937068c874df20129cd48d13a9376468463925a6dcecf27cbaa30f8a3653e8b525e0e2d4d557b8a5e5ca7d9ed317261368e7c7d7348921d0b44876ba71f9ae8d43aca47bc9361b43e9297cdb9cc4fecf7d2e89ba76b8df416196d79b91b503179447d28a1883024f9b5a8b3ca737b9cf5c63423a126eca3555c8e6b078b9bb1a6ee1dc8057918776d2511cc2317ed7826b83d4594e4f989971a5b5e5164a78bc289734f04a66ea1bf72822b10a4eb8464187a1051459bb0df428893e8f89ab55e43f21eaf0dea8a8b2e942733d862d748aee846ae25a9516887e5d35aaf08f4c5dc39ac3f538479e678131ad3268e6a2d04fe118529fb2b3e35eaf1f5a66f2db949adabcb335948be5ca17a715383f65ab9ae32b28846aefe70d6b2a1e9c17b8dd89107bbcda1f13321acaa33d2906f289343e0260fc0ac20bd3e5d06f87538ecea19aae2973846ef5181e82b28ce785141a2ea96f))))))))))))),
(br 151
(br 119
(br 113
(pk 8 27 0x146808ed9a51e7a998ab1192c3319ba4fb0d047f5af07e43156918d496392dde81a7d8a3bb758d44686751c92de7c55b4866276b5baed4f01beb45b6ff9d4cd02435af35e4e19a46e2c716e3d41b38fbd7d95a90845d83504cd686ef6d99dc428ce0a41a9ed781e437da8d1ca37d20ddb834a23d812bb6bc6b21b4b5e118fc470a6c8cdf483c4d9eb364335b9f403a33e80dac142674a9197ddee359d58ce98955588da6e4b7fc4e860b0cde7c55b52d2d799c432891d651ee4f00f01ed63f08da2db7d12b5e3371608e082b1086233108bfe2104809aab45a951ada92c0aa37d5bc5)
(br 101
(pk 8 26 0x19a0adfe44d91af574a41288c3ca31f9a842624a52b8a15a44c708da40f22ec8d64f104790ae28d54bf44748e6652a184dd910d12be441fb6eeb3697c1a11b980de693ecf0575ae6aa4cc73e5f71400b3c6ae6b1619834bcd57a159eb56be1993f0131cfa148e3b5ccc2aafe934ad89a6d6eb13ecd28ef27d80f3f79991fe99ad1820dff78891d18f8fa56d2eb03cd6236a799abcc9e3b02877f4a27da53ed5349a34adb0098503c3f3653e6d209b6e67293ebe15f10aca3b9b1c3dd9ab1428a4f4543290779e0308cd67d0a6207a28f7ac2a110ccce14d52c34a734d41b7628e44b6f73693f828cd5f18d648e3572809b64acd53120dc3)
(pk 9 28 0x649aed87042923fd53cce17e091ca204b34096b24c9cd588d2e0dd293d655cd4aef034b809ac211b4ce53d539fff91f8230a53c8b3cefe2aa239a8cda50030d6720df47b61934f522aacf1ad94d604c108e6ac70d54a1f6a4f6288e91f5a0e33bbd617108d1546fa5219d4a7aa70d758d453737f0ffc41a71d54d682cf0a7e98d93311eca48e1828d576b99b205b0b5efabc8b9b4fd7cb4cfe0362ccd03cd61a01be9aace603ea81b652ee0f7852914bb6554f46a93d733fc9a0e334ce83d281afa0fd9c4a294888d158875bfb5ea751c8aecd60ad9618446aaa3fa3908c5736a44207a9d46c313b568a472c3227a963bdfc52911ffea095277e18aa35128ed4a4fd653e4f1fc8ea51d835b2b0a4fa70894b8d906ec123f944b98a7ae727a8cda3559a92793979f0f27f38b1bef28d4ac6cac1e75ebb55179a511b3121e4da54bcfa8cfe026aa355d84927ea404958d749278264c82bb63973208e4e6118f5fce3dea36c8c7c6cd9d21592797d05848574aaa49f265314454131f4ad2248f127c2a3d8c77a11bb1baf48d893cee187a53540b4a61a38d4378d9d23dbff04f4231388efe3507ed7dfab43)))
(br 161
(br 93
(br 164
(pk 9 33 0x3b8ee2e6ca7c71dca361dc5e00477638f73a27fec7b25b2ee80133ecf075243f059749f6a4e52b7d825baa7b5effb48c58e9b3d8c4774008ba4bedff4deacd90bb561c58b340637aa825ab8326345af3d85df6a7b525ba6f5c8266b59aefe0458fb82cd11926311f8acd97a15dd8f7fea54901e28ff90608b916cb3dbad7b98c58bb5d24fe6aeed4f68a02d7b3d16ca03c19fd9575e35e93f80c4d1f841b599ad79d824d7bb53c6296745362a8fca8906d16bcb768d866565a412d787ecea4c569b37795015cdff3b2e696965dc621e4037f67d9473c8165c5a2c46f03dff0e425a4c701cfebb6ad36b28ae280fee6c5b2cf1d96e41bb53daf0cdf6aa9b210cd01f05549f6248d232248ab727e83364de1ed512377f0ad7367d953757e18aac769a8054f271d8dbfe8a61e1572a029180c03b987727dafa74d793a1ef5668dd9737f05e0308d1609b20348b95013f93f4a08f99886aae64fa02e548f127)
(br 152
(pk 7 18 0xc5b89c60f28c56e9fa0225b685c62e08a9dfb20c4667fd71384641320ade940930926f7659d2ea9edb698c29772846fbc3f26a7edd3d0583999a46309c64e44e237a5c9a80a454630b65070fd4f1d846c7)
(br 176
(pk 8 24 0x6203fa1748af23b08dab7dbc3d57adc3e01f8b52091acf4a2923b9ac3f08c0639a3249ec11a093aca26d5235b1cfe3ff7aca622709e492eda2167c4863d56a446c07489b406ef0fe661725eb92e129241e91254472198aca92d53f27e11acad36be458e4f91ddb36fbc0631c2c416d4b0d5bbbe8a2b284647316d2a56dc164fa0ee2030a1bd54ac88c722662b2598901bbdedd87a5113b49a588871b)
(pk 8 25 0x1aee2bb3def0510934234da8cb993a4807ddf124ea46ade9fdc7333b282a7b013884819dcd94185b8189496156b0236b80d0748d998551db98c2bb2d6446b9b2b780b3341c9f3f8c2bb13b8d287780b33185767b547ac7057ded726d6e0378935e5c91776de4b368c794c704eeb8a9e8d90b5b748dae2b170d49bf561f35eee1196ecafc6c8bc62f5d2e8a118a9e8f507d334e46272a4c74041fc6ddf7302d8de91a6dab986691808bd797184096bec915f6946c8ab95655cd2f073ef78efb6e16ada0ea4b6f2a50736716c7529b2164f816064bbb32bd077a6bdae1f69075f4d1b075179454a11b0f1b0a2385c42677bb3d11fbc3d847d2c5af999ab1cd014db894a69b84598bfa8891dd365bc9144ccd1b938c73d4fd36030aa45244eaaedcc39377c53523dc5dcf8c1))))
(br 177
(pk 7 26 0x8bc7ec6ceefb538e61ec3159362e1bc09b3ab299aa7a2b167f046cebb48cabf8ae60beaa6f0f9de1c3797dcd4bb3b0cd67a91b1b213809a5af4d89d76921707ee6aa062e70e1761a460262898a498decb3a23dd9a6b26cd94ff044d26e022b636e2919b5ca4d89c0c7f66856b9c13579d3563f81f0cc565d7)
(br 113
(pk 7 26 0x3d8c7494f65221538e5f1edcafb2682dcd68f9e6cdc499fd6f50148c14cd52b892ed948dca5ab89c76d99b610cd6b5e5ab1eddc7e03fa3336f6fb7175a58d15b99d0e273175aa82423366dab8be98f14bb22954c296d20b265d9779ea799dc54a7204704f4be5d0fc9acf10a02eb3347b53cdb8745b280f21d2f5c8a677d294cd0dfd64073c8bab7d2ad847ed7719b)
(br 120
(pk 3 3 0x17ec22eaa1f)
(br 125
(pk 7 24 0x13f11f61f0fe1c87e20ff9461557f3eb8866c30b9585f729b78b1246ec63b24185cef2245d927c21cf53c2361358407133438c2aab9f588bc4a203d2c6d6013fb682a0a3a9f96ab0fd203230af649163b88ff7b01c822a15f290e9625b10af3aabae144eb61b1471fd169417717a12c7e4f)
(br 101
(br 165
(pk 7 22 0x1a304336bfb2ea9e4b3f9f6569b08c06415645c17a335c7d150e22c04c5aeccda603b65d68e828547e27cd16be69040985660a0322ce9016d338460a172e866d9fa0137d6acc3cc4bee69aed66dbf9f5b4871728df446772460e79048bde944c59ef1)
(br 102
(pk 7 19 0xe614cd02b580e8099db63111ba52ae890ec5aadb52a42e63b17db454f0fa6c962b33956d59a2ee2034a638ae8c2b209addd7c5f3b856fa9b6ca45ab444c1106eb0fdcd1336cc390e46ec4d502ede93b720cd65117cbb63a4480ed80e153d5568f1)
(pk 9 28 0x188fa176dcf48cd7af9ab8705ac243d18f59cfa2ac3301d074d82eb8befa672e80dcd0fcf794e68c29f39523d651d284a3b056da7e5aa3a66a46b6ae50955153d4a5118b137e7895b6e553d1d18c89ea6cac1fa68577933feccd1f67749f9eb51ae91a9e9b519e97cad220620ec8c2153d72846d14d80fac4fa0d2861be9580f4b5d1d68854f78825cf052f9eb0dbae2118f92c8147e8e07e9b7d5d8ec168d05d6e215b187122cf31b770cc0bd49590ebe5848d8545c1bf6437b1d1d53d764d52badc42f5413f7b03556b9daaec3eabdc4cd67095b2db4fd4ae520b34be5ab8be9473317c1736e8f3dca8083a9120f59869f365220eac2a7aa946f4170a415491c772a75e55bc8ee622335a6c871f93cb084a913d82cd20231aace2fa098b3c4a03d58bb317358b2b23aabec2b87e2208f83eba9b474067553dc5d6d7b56620f8cc2b67209eb9f648b6c3e80b48b85873d4f09e5561e8c73ece6d819c59a0feb90e7afb7fc2a917280c14c5ac7e0f)))
(pk 9 29 0x383e116db1c82a3adb018ac1cc9f4afbb20dc822e4f96b0e7d21c46c6cd991364c2313ab75e790e17458017106163b8e4fc4ad355ec6c3eaa4d62c2aa7b94b538e8aa5336f634f5974d611a8c2e07f4a116db03f04d3c61c871ce7873f6c2438073332bd5eb9aefe189392734c9f18e27ca67f08b475a606e6381c418a8834d9113311d48c399daec6e0248ee907160501d99a3a6743c6e7fc3ec5a5c80fd46fb20a8cceb120182fac587c3f53ccef427c3ec5a02916c845b5d9e063d053f87f6c67824dfc6e604eb6b0e8dd9533b8bfe2aee62b68b52d790f15a48a3302dfc847f07b0ea5cccda91b5efa5f07efea7dec7f69d589b07b45af30f7d3085188e6d2368825af6361f7d53d0133987a0a9764335d92caa2eaca389b2751aec9b1726c4608c25f44213bfa94ccf5cbe6dce955dcd69b97472bb33973171840627d5a8c0f3aff6d135fe8edf6a418a2130f49e4de90fa466d25e19af7d8bb2b49e49f865f6365845f492d4ac40a51)))))))
(br 154
(br 177
(pk 7 20 0xf3379bfcd57e78ac9bd58266c159d15a2f0f85c7e06e2c9bb999e43fcbf8772705b16fb37dab1dc46866d89c9f62dab030476507c0d77288cf473505df69189c3e43d71af773d0545ec5c90ee9f125e81a5d8b25c2b384e772eacb8601b16d9728ac38f2cbb87c405bfae01fc83e11bf906b28a2cd)
(pk 9 32 0x7734deb9a1b71443e8bdaf152ee9f9ff3fccce1519f166696adb3ad2237a7caa00f23a476d6f7249326d72188d85c3e7f3526cc767a4547ca25d2217758bde7b16f42be79d06fe689d72a46eb4d99a31e44564309087570c238b9e722936b835610d73a4361b68c713b578a7e6a46aa675ae862669b6662b8e82df3e4a46d96b8acdac59fc3e0927d220619aeb0df9f25b29b18ecf91368ae0e14e6f145b6bd8bbf2d74f936df21909922378258b48d7b089b5b63df9316f93699eaf8389f8bd1644f93a75f984e88c7adb7cc74913d8094f1bc0c870d584c70fdcc046675cf9aa705a376badc48bfa388f611dc275655cd2f22db2989e1c48e7bae0e23aab5584fc3bad737a025fe4c873b93ea745e677598b41c91dce695a9d65075b6c5b3491317249f035f16a0454e8dd8b6d96ad120d57afaca971590e02e52eb3db23d85d730193e493fb3e0ec33685))
(br 112
(br 113
(pk 8 19 0x869b04672a77ad17d8f941a9d955ec3f258e62837d5d58badf1be75c5d490e6aeedf4be8e6f8770ea788ec99c9e736430c481c501fdef493f5e8c93c3b87d223b4beb5e5db14537cedd166c62a93ad2c8ec46156d5d18d336119a7528aa387834662ca8f65dbacc64d99975373accfa493d5ada8578f3eb6fb44eb1d8f6f9a783908c7f146debda66ddc4f886d26a38e23528541d26f5c07a97ac45eb824175f107e0fdbebe08c068e8edf682d3a3668760308d858f69b8d2bbab02dabfb0d4e475b3a0f7c80c6a9621901fba79a6f621eb9774624f53a6249fd203d8e1d81bbc4205a3c39a4d327cd876433569b36ace93e48e99d3886fbd118fd6b)
(br 209
(pk 5 19 0x8c7eaad26f809ab2565ac07b347be6ef34d84d3b293473b8ef7fa5246e6bb45)
(br 89
(pk 8 21 0x6b6c8864280120075e3b0df0ea70951f3c164ba196a03107adb69f46e15f3123578848f5f9c510c97f3453cef6d73de5209d613e179e82d7c89f04c0b08b13335f1bb6c0646e4fc047bf2e37311d076bcd905d53b95515acbdea4d7d1811b3576947175c561817ab21335e86a75f4e2cf5cd74eab46f072f68e55916e53d113e906d5a1ca30b13e8e21d536629149f11f79e653324fcf2daf5ec9e700275bb823a7927b1d8d9e79d49e9)
(pk 9 25 0xaaef1b79af39f7959d483a77d51090694aafea308c11d3d0c7fd2870ff4cccd6f8cd13f074103d4e638de7a1769931fc436b846a32abfb4b3c627f6955934f91d1fd2666a19740611985956555a976e41ae6a31fa4f08e2349ebb7a3ebfedebc4fd2c88b0a092d1c9648e316bd5967547de118c52cd7d850c3fa1b644b11d2811a1c9e23afe316bdb35e53dfca23ac06d121a0bf92c116b20c4b28a8c2ed3ab3bd0546d5a975cef7fe1ca36fe9926ef41cf5736754a2135e9a95b60340466ea20bd36e86fb06efa074cd118cdbca9c47d4a8c696687eb9beb6cf75e6935c3b5cec08e94fe4a0d631eb236359731df5f8794ec12942f3c3dd6a3d7a1886bb118ab3acd6a56bea4d7e883b39bad3720b5b2ba4ba6fbb8c3358e4ee63a185d04a795293912942ca5d594a9610e948455927bb7d786aeb31f4887a93fadac5))))
(br 182
(br 63
(pk 8 26 0x180526d16749649c50b8d6163b837c3aab1617675b3de7a2b6be6cba20066f48d9efd599d6d109a41a173d5da4d7b4734a4cd5613b4acea8da2fb34b592df4776f99a7a0ba3b57cd3577308c56e562ca7a0c22eb3bea82ae562d56940dc0e7580cd666a0b4c579f07e55cd9b49b21735af2ec1c778adfcdf0cd762141c96176af5c0ad712cdece9d6a52d4233666a0d38ef6f8eefe9b7dc30ac06f782c9693f48ff9d0ae4594edf10a0e51034ccc99977b245ef20c28ffca3d58068fd279852c1fc98241fa4f33825a96bcc4bbe6c3539046d637c5135835ab5d0cd4da9d0e7525823fb1fa5941358a28e519df0eaaac835261191ccdd2666cf069d43320c51359dccd1ecaadf10715dec3c6f9df5c00137daf49eccc516784f25d35fd229bed790c9)
(br 70
(pk 9 22 0x2a4fb3ad52fa17839d70ed7814a24721d010d2e8511ca4e919d0e176897576bd90dc501051475c0d62d5905a4d2be355ed76a522bbc290719917e9f6b2a36b3d24b882a0e916b8ad05ca35a3a8082a1c9182f36afbc6bfbdab9b388d66af4a70341e8abe226bc11413bda59afac48a12a71aed7ab34bf8d7f275c3de5a456a75ed731cb5d260d68a6d4cc513ba1d74cea6c67fbc97838d4f4ef0a2e6be8cf6203def35d8d7f2a7045a54e5bb357b2026a089891b5cc8eebd0403a5e0e089f41bdea75cd070fc24f415b45306855a1d01696b20de5f28bcf352d0089735111ac7fa5e6946a955e24b5a020ae68d74ba885c30a02033d41ccebb2f8be036b988bb3345ed32248b681f2e5cc55ab405ca309b4be476c901e6a4844d59dd6a49f9296ec4903352480d059a124d9fd25ab6933f5e57877489a765ab1091fadb6fa0301e45eb1450e3d901f0f666abcba6cb55a3a4381b5a9c0789dbd9c5ed5)
(pk 9 24 0x1dd4617dcb46b7128e5f5ab3bc355f7d65ca251596ec4a3eab3bc06a76ad7baa057f24f0d0c5abef2dc0619bde5ffb5a9caef20c1a037d7d9ac24b9a58d5adcaac79a2e98b5e4c6275bb828d54ece41334d6557f37d268e01377265f1acf3828e2381321c4ef111cee1a4535188a2cd05189fc8308d0eaa771be86c3405e240d6b2dbeacd58467f43b4d861469e6fa38e5c305837d9ef1dc470ace6c8beaaa335599af31a9cbb3cd5b88701aede7cd67a0a2829dd07358345f5bdece5798d44e87e7d0a41bb01ef3ef29ea9e68302a181bbb85bdc4a0e147bcdf668eecf27494f15e159c6777b98ef27b45ca116911bbbd508de6418848e08cd6d5a8d260d925b9de93de60a4d405d641c165d4e77c8c386cc3f7ae6d72b0eefe866afec7def75b56839fd7b49b0d262cd954fec5a45a8d15070690d737aa5)))
(br 169
(pk 0 0 0x0)
(br 91
(pk 9 24 0x472023fe58434ac2bceb6f023cea1987b206c5ef3bc975443a380cb548969a299b4e932ddb44042a0baccd6cc905525d65bb3fcc555848e62e2ef5f666435b74979a5dd72272b9a667560e3ce08854af5b741e6d278cf33f9a67e36a78552eda637de8a8dc062473aef355a37454bb149e92eb05bbcf4787133355af6d9585e6378ad4606fcf87799a6d780d0167f5b0c2323cd8ee3be79aafbc673bb3c7cebce91d35bad016680d77bbaf899e5ddd65b937078220336405dcd56bda0a0ea72dcd614771df9b7677959aad783f014162c47e23da28b7c3674e25fdb4990e44ef08b88f68223c8887d623a471b439dece2388e56be79c98beb72a9050e0e48bbcef76239ad050e5b852225de6b8ac48ea082aaade7d1790dd662053d9decd19bf621d9c4619fadde3dcd9dea74148be5ff46e8080da6a784662ce86609057596ed7241e5388e62ef3bd46bb679558efb18ece3d9010b2447778b880b3cdec6dc5d68710d84efc303fd5c9866c9677cc1e539447735aa87cb73fb564b02f6526091450cef01c535)
(pk 8 29 0x7e5786b5599aca48dcdf2f333504abc514e204ce2404abcd5f1abf88f22c7f315545ef04576aa916f300cd4612164ba5ba5c8e6b0a9eb1b2598ecaf5cd0c9701e0e00d7d07930b5ef405c42a1ebbfb3a638371c9be152585cf5ab2fb1b33a03adc2196e094cf24b01d2f9f76554148aec06d5af71477351fc095bbe80f9a33ac4eece17f3a676bb8a5c6a820308dcc7fa719d57974c59d2f8458da9cf576b999eef9133ddfab1ad94cf39a12ef8385f919305c5979afe31d901c910dc43ac9a34e9347c3104156ed76746688933cb944a4b63615430465d262d60f6117377bfb64c3d76ad610892d0749e5423))))))))
(br 161
(br 101
(br 165
(br 105
(pk 3 3 0xb6f7b62d7c65)
(br 143
(pk 6 19 0x61e0f89f63f5a9213016af80e79c715cc7bd934da01c6e28817fee683ebe15712026a6ba4664172fc1)
(br 127
(pk 7 17 0x2004cfc880c4cd57ac291922dadb16d9e71ccfa4557b16031ec1bdb9a0ec238084ec17fc06be45e36f12024adb01866456148dcd8e864c95fd6031bc36e9189507331e90efe67ed81c01c8b3c6f02600de85)
(br 119
(pk 7 21 0x1a09d1a2bd08dc9e10fd1e260e2e41009b255fb626682c5ded493c098cf2374af1077bee1a92909b88838193e3fb1d6dc42cf55ec58a366b9118ea57adbb65b56112327c8c6be68d67ad4a0893e4606be33e638ab268de1fb6484d617148c04dcd2f8f695e33)
(pk 9 38 0x12cc1c7d0efb0ba6c56f484dc483fd5ec78263ca95ec6cf0a38219d1d51ea282fedb405e99f40167b1b1c7f1c48f6a5492c5b551bf841d8663bd30d0c56fef718e59e57b33a4f86dd9e67cbaf7213209fd2f74aff127df3e8a4b0b1e8a362b82a449e09b899f6d909af6a57b1b3c0e6de66b0a460170a066b44024f81e413477c48a3828a78266708ccf81e4f935b631e0241fdcf137b300c897acf146c31c556127d9e80d2bc80ee9eeb0f105f163d03a46b61e25ec882b22d57b193ecf18f015ec15fa0a819524b03caf6a4fb89340f1592de80eb691ac228df44afe160952bf0981705b8bf8f1322651496ccd07257865c40dd075b10825d6cf48c998c37b6dcc3026144875b93dcd2f617b8e96d8e097344cd4af62dfcd40376d91b564c465c404c070e25228257b1d556c5909825ae0896d0cc444b515840f3d4180906af2ea1c9a6d19c548890fc3e4d2d855af8bcc5a0333cb74c5f11e8faf4fbc4d6837b48d22450260ad641520323274da062663b934c705e6d338a2876346edd2d98b1541887638de5d6661555e1335b740083a71d9985522dd41d8b7bb6712b87780a299d8b0ab8b6d079a45910f0113a9199f3b9ac51bbd9a823369016b0f98796c514101e7af9a291d9)))))
(br 174
(pk 9 28 0x7dee33a68b386ece2bb3d4f688cabe68d0a46bcbadeefe4317c2b7d8cbacbaabc76434db3eb8c5f47f8775154df2797b21dee155527c7146c069b7f1721df64345949311197b394bea10b8ab018c2328f8ccd7bb067fb2c9eed23f7fcba3b7de186fd91fca20fd5c9b698a07c62fec6d425f407895446cf174ae31f454a15d23bd83ceb85d21c5832cf688baf77607e2e8089d5edcbb2abbb9a23bbfe329566888dee8753352876511ee5669ec923bd8ca9628ee674393a533d713799fd22b4be847570466caf7eed155d0ea52afd71f176616cb886191444a948e4198b5b34794d1046d169bda959d2daee85571b4ee675f3485c56653eda2fe4fb112261075dba3a1867e36ad5d6abb1b0193e5f6cb5f3e08be315a97b0bc15c48c733565c59d20b1ce32240adeca8e2c7f72d29cb0117599eb8d70337861aa2662d992ae78bdaafa480e639a3863133eb98759698c4b3a2e01994e5e201aa21beec646342da1a4adf62c904c6d446c2a36e746284c63aa2404900ded4aaaabc38fa679650ed2474d87c120be8b4cd11a79ec6a9cb230cb4a186f6637ae0bddec85)
(br 102
(pk 9 27 0x1ada214f93e0e199941d4fc0ded6c3ebaa61373608eb21995ea45766898e3624f32d296c2120c8c9b02f1bd936b3312cc2937b0ae82ee5f0b9c480b8a1cd61f07df746be18278d85cbd984e50383fd93971620ecdd8ae0baec61eb39a0a6b2fbd05dd56095b0eac54cdff1d90ddb8661942457fa1e90e8c1f84b1ba52b17c65f736cef4202c11cd1aeca02f484c328ac82143a0fd6c5bd485611ba3a53df88548ccee910449b7442b61a8dac877baf8c5cd36aa97d24a328bdc2b93326e1c6228b596117bd856555af8541f86e1585a6c71e4f2f7222fd5033b0fb97b1717d6c6a05d90edb26509ff2c1c2ec6faf48731843fa1624093590744cd0549e68a18ec25af53362cf456626515c3e024cbf5364b345dc196affc6884f5813d56c6cbb2f9ad36d955d35707ae2faff994ac2bd2b09dc32e36ab96a3bde42e71f75099)
(br 93
(pk 9 30 0x5d31211a9e418c7774d8bc8a262c77a1b77106177d10f8232eb3846f56300b12b15c1f88d8d4ce3bd22e0a22effbec761f4d9ad460915feadaa4ea4a2c77fc160e8de18f46d61f04807ab48ccd75a95c4a3d10a3613e9a9891af639cfaaf1d885b607b1641304b6527b3851171af4994677d8cbe934c4a95ab145c4cd3b988d449f593b9897457b204c5664f0617b9d7d6ad6d48e9b159ac12a549198675a2a7be8eca905b008b8accd0f21f35a8c3304adab1f0c31c3194337d3ba8f94150712da039900809899b0dd6b6a28d8d523188a2b6a2b80980682838549f5841555591ae182536a5308da91b9af125530a94c80404d6d695e3b9db9e9454a474130ef87ca31da932bf83284d5c317caa7a679146d4a0341ce5f12eb674e5b0bec3e339aa95e9b2dbfeb9b27a9b728ad4a092eb5ed71dcdad9729346a4f96aabc06bc9759e4135f3c6a5169a3146ee3f1e8e38562fb344466908c2bbb04a95366255787f565d855ca6d1aa0232e2ffb4416199063785d36d5a9ec581576c443f451b3dc4a211994bb6bd5f1b)
(br 210
(br 66
(pk 8 27 0x12b4d18c46d44a3b3893edb404148e6529b3a5dfa31f73ecfabfae311da8d571851dc31882366b38233ddee36a118a58f7679b06682b0f550ae7121575b133e31965469b1702b7b88c5755daef75e0c39e964ba476022b8c8645d571e846035f1ee36a17598d85e6c7acfab007ae7db108d36a788ea7fb9f748656b7f3aca6d94db947662c6c8eb8b5636bd29923d62b857bd8b9a6ae3feb9addc62580523300fd16e4f53cfa3324f3284ad6bb7135d9a176184ace0cbf5b42addc5d51d098757298ffda6c167f474cfd291728098ac572d4fbe267b1d7671750f211b7baab4824cef1fa05ff946063d325ecbe2bb387a17b2eb0ac158aae6b87)
(pk 9 28 0x31cb0aa58d8fb0d768719e5921ddc6110804e85af4921cbba48750a6c1b99dab10be83a6388cc6d0fb212ceccee97d626b83bd605b8b1b6acce628e18a1d37f6ae1dc253beb8fd647abc9a962e2651613980dc2b13b8ba4210b34ce335526766ccede45d43eac5d1f1dc0ac4ec84e8741f3299dfa2e32be8fb899aa78e6757fc3c83ebaeb0a9fa7f6e88536d5b39f786d2470b8163bf7356fb24cf735eeedc14bb7905eecc6c570bbb927a4866677d6ac19fd88c0592e98786dd0123b561cfebb733b0d89f6ae5d81be780c9f013339fc65ab00daac6af46f9a5878864aac71d3f5d62f848aeabc39f4f462610ae6746f108e7f5ee5d20d18466699cfa3e7abe36b957b501cf461355d5db2311e87fee369b34a6c427a2ac14ba4753c961f0b0c37609ffac54f19519ff1f3ebd32804d573df9a3b6796d76a353c97793eb4b88ab2e84662674dc39592eddc63ec9c7213678d327f34a9244ca6adeaf29b3aadb5ee2f2c958233ed88c2d73ba6cfe158ca3e876b))
(br 171
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 219
(pk 9 24 0x331be2717a6b2f6cd75b65ca35994eb02f16758e28d1c32b5a6c767b8f98dc3b0c9263d090eee27ec717cf016f636e74f4acb1cee669adcabe3d35b9524c8b0f29ee72c1c2ce3cd31dba08c0bf77a17cf797526e84986da1b5bdaec3791c96fb2fb526d4da087cee0908f1b3dc5c61029070b97d89b4a88db3f734ba6cdd824f45f3df733f747a646232b5cb2636e5a501d7a6b13fd6f7729dc65c404e444750464d4e928a4becd6564d62339466147e94f1f0a2097fc9f35c39ca4a6c8918232513298056123fbd1aa2bd85c8215ca67af8ed466ffaaade1e037599da417e26c9eb11ff398cbdf0c01f8b76af5289faf8cad620d5e5d51a44e30e9232a500dac3e674d9efd0cf826f488bbd6ff895b6a5197127eef565607cc31fe3662d1335360f94f0b3114477f47a331ebe80d0557827ed41fd64face15a0dd94f72a4aecd61999a67fbd7)
(pk 8 29 0x34dd63783ac5a7e033120762f1eaa24262148d57013309893e75b59349148c7b8b734d6184c977a69fc1058175c30af8becf5a81f99ccbed84585230acfbd843decd60ac58160c8cf437b1018c75abad3f27c0767b6d1d808912eaaedd04ebd7b1afaf6da44ba0362df4653eb59afdd22f3395d575f1e9901beb8c99c6155cee038517f31c305f09a34b1ddaec26912308712328f73c06e531c6c636f6ec62daf482ac795845db45f01dca4d3da5)))))))))
(br 106
(br 152
(pk 9 22 0x8082bc592fa789878561fb387c390fe2b3a7297d4f0fe4c0ae39d7867111da221eb7d7f03f08e4b0cfe93153ac826450f8e6facaf36aacbb72c20f528475702c920be2a53d24026a3ed592b5e5a2927d3917d2c5125c7f5c72c8909866bda817075288db5cd9184809a9cac48ac275b0555c26641d9d70c34a72779d6b091b2b26a6d33ab61ef88c218644e32e33ab3a92b21477f5e925e95fd0c5f4508c3efa61e3090dafee3acada203dfc9f5296d25f7420de42759270f146c129bce60c74307b6f5844efbc59c5239982375b8e1bd86c5e5798598a328233331af5e918ed56a107fd5615fb823bd84b675a2862887efb1fcc7c32feb8b8fefb6bfaf16a10b82eb675aaf14072d4da6bafa9e62dd691f79ae17046f53e3fb5cde20f5a68f6f60c208bc5a946553da63d03da64d6661fa9e8e6d2fc89d66a0b65)
(br 164
(br 124
(pk 5 18 0x720b15184abf28ab018ec1b88672d255d89c31dbbfa3a1c7fa7816969232957bb2ae23)
(pk 9 25 0x55eaa4495163943c59d528061552bd294465284d63a024f85c06f4d4351bc0986fd710fbd99ac21580f64d9f74b9e8f7bdff7ba18f7450163632809a46ab8f4d5b2a7a8423b99142355fec31c6f5562d4f7f7b84641c9856489864984c614b394967bf483b931591cc96d2729b91baa362e2127ee5634071b5287239b4bb703dfc3b1effe86923c3c9cff5705e9e7298eabb559747127cff958850f5e5cd4a92cf40517b19ff443b6911861691c8d443e56886fd961ae669ff823692152842fe72c9977573d965dc6f55239347b43b49df15fc71eca38e36e49e131c89a56477c5b8e8eaa8b8722bd90675d9c976b99fda938e2eaae286c264755d8e0db83c1ce2ce381eb9b8bbd76a5b09dea5613196463640d2348a7cc59862ec26e27f5cf1869d48bb6584daea520d2733352bb355b6f013674aafeab8d59d59c760792c178afb35e65c58ab5742621c98d9584e55465838cf4a15c919c96171182bd4a1c8355d17dcc23f8931595e4baac58ec61a191c2bd241e68e934fb9651185613e8b3303da48e6534f19659b8037a9f1890464768958ffae187dd9c6996476ef77e5080c92b77a95542a23e7492f4acb1c2b8ab9d0c1))
(br 180
(br 157
(pk 6 20 0x6c90992c9310cad86aba3730b337b9242c25aab2806c0263985221f27daf4306ed49dc6390b098158b8dcf7251945c8df882e8e6ce90c2f7a1)
(br 122
(pk 8 24 0x433fb491df5861f43bdf18f63dd0c579cd39a37a19eb2bc2ac3a0af4d2446dc9399c535dee2b71c15ef7079b21589bb31bb5c704eaf80806f76beca4924bdd0c4febd166f2333470b9afb2895a949e80a4b1b4586776bcdc7be968b5d79345fc3eb285cd18b7b0862f7327121f7fdaf691d8f6bcaca2a4fa6123857a4b4a182360b4b9eb4a1bf8c7059e87915b3e3906d79dc63de5421718ebce1a0272047af0f92cfd68b48ec7b128ab9b865b9d6461a18ee3e76e7b7fc163fd559dab5cc3b983f0110c9c80e968eac4361a458ec26ccd65555091c39fa173fd65a54abdada8ca567888ebeaab312b99085650def8b7fc3305b331da85a23f994231c8862e1fd0d27e910c2fae31ee79d)
(pk 8 26 0x43007d647b1ba679451958e5b01a67936a02f120b6de86fa5f6748f610aef62e1c8ae4a224830f7a14b12d1cc712fed370fbe89c2e2ae7e387063d562f1865ccdcbb2712a4be5b12e1c83b988dc8df88acaba94dd2247057e8b9062ad7b43bf8aa39c3bde4c72a1cf4de7dd211bdda672e1a2a94875649a71ea90ec490eae22f258b80daf1954a80a447b55c878b6503992ab987b945112a1fe87c3afdc655f45f6aa16dfd0c808e61e4161ccf615ed5b192ccdcbb3ca59ab61e6bef2564a23b24fd80f1fc5837d5c56838b68673e9311221a6b337b8638e69baaa19da83708d843967c3d37688e5ab7dbe92c1676ad497c1be1896f72b1de4f438b8fe1f7db5eabb5765d7)))
(br 176
(pk 8 26 0xf6b2abc76aa6f6dedb128d7c463399c98c0c595ee99c748f50624dfe1c251f199b1fd32865bb10d546f2f9841f1ad0ddc328e4465da1e84379577a43c6c253ebf84623bd12ddd7310c850e2e7d3e8fb1aa97c87bb046ee61d0fb871dae1ffa83876a7d0df1bf730c57b482fa6edcc6c3981dd806bbaa1ed0080f881f21a387328a4ce39878f71ffaba6baeeca553fa4d7673e5d1d92cc61fd30e31b8bc802abf88b571c9baafdb76e8720cf67d118f71180e8407b4b585)
(br 188
(pk 9 28 0x53c961e4237bee1bd86c6dee11b3398f0cadff13aed0c422a9bc875702e86c7ae3c3dd46549bfeaa4b585eeabd0e2163fa03dff1da4f6885d99b1a3887af2ae92591cc864fa45541fff886c6bdb4e0edb31c529e4778799f490728d837cb2970bbb75cd7b657a0e5ab5586fa12457371c2af6138eabc42470df372e78e5930f0cea98a4dc7d4f49e2d4a39e4e6bdaae4725f1673c9bd42f455fe85d161dfc21bfaaaf6a56b9aad577b8237a1cc2353c517fe292c4e1faf5d9ff6bd576361aea1eca45e1850d57938db2975293e7a584a363db996cc684c9acccda4b223086231f98db5d878966f7c4d7b2871d0d9c2ed6ec2d927cbe7aacbaac656b9aad7b1705487d61c6da6973d2db94fe86704c65838c3c6f9227d86672681bfd3978ac21856cbfee08d0749096233e8ffbc397bd26d9b428de1321cc3547f2afb9eae6ced08530c71fe94f3c599ae6876b)
(pk 8 32 0x1ee71cc710bfe390e64fd258cabcb5e3b50b56d12f6d97a11f48fa4c1f355cc67b283908d9dde86349ec387d57c5138ef4355e473e851090ebe31c864e03d0e479652e2f70e4352a457926a5f890f427143f6e2adfc08da18502e97d9eaf621a589f1b0f70fd2790619cdc3eb9a2bfed162c6a437d92c7baffaa5551fc9c4a3d11d5c2187c4627771dc158b38c56b31656414331c83f8d886cea79efd135f7480b57fb876ee72b58ff548bcfa3ebea15970c7a3e854fcbe4395fb8dba471636a5b286876387a879d3dcca08cd4ab791087a86c34ba8522eab555edfc8bddc5cac9f7dd540de4b19ee867d398f7fac5b51128debc8eeaf07ce38ccef270df1d07ece41deaca77d7))))))
(br 96
(br 125
(pk 8 28 0x8086a93cc77282e165f156f4cf1183f0e92c28c5c8e7df77a0e9940ee903a123dab8809adecd3196463d7ba6dc765f770a209fa4d2a4c39b755091ab9abdaa9890b2af32b491cc32b01d612afca6961d33028cb8fdc9b94ddc77584a6d2e555df6475d259050c1bfdce53d6d9b4a92d5a46f29f79db8533504c32bbeca245c1243156fe93f89474a3b8f44ccfe55ccf1390a27dca6a317619dc12472584661d5c171974dd9b79e8c2e50fa2fff30f5553c55ffe33ea9b52fe0592937298fc76475288f5708cee4b5da4f873dc3248c153cdbde8abb98e4c755582f9d3b89980917c6e52e6675fffac6ef7f0e48d9eecd3e8e42e28a198eec635f26e771560ff5648b219caf6c73354cca91edcb278ec874bd7)
(br 109
(br 115
(pk 6 15 0x379dcf4767d431ee36ab884dcacd19abe5cd343f06d45c143f1db958d9761c0fc5c33bb02e8cce9ddab4d8ecaccad5)
(pk 9 26 0x36456b984ead91d5d6d87ef4c6c8bde851efd353013ea85370e6364361a2b769997b455332a5f56d43f40557aa737164385e9e1ea1c1d21a47525cf1b2b884c7aedd6126a9f8da1cc6cecd4aa58b630331b43993eb1b0cd3c831486aac583a7b0ed5eb4b522b3fa84c6e9f5562e78d849db90766ecfa3203456900f165b5d9653177321a2bec044d6ab1e928178cd45ecd59a2095cc0254e362e664a8b74ba1fb6cf67d3d63871ed331ed3c3d1517f1b453bc04324a36e026a63655f4d4f6ea00a4514a8bbcc6e02322a76f63048abbd2747a6a0619365edd8d98245f226cc044a976d9fc7b53cba7a1d0066acdff845c33bf1fd14e9e6373635f579b717f33000936f6d435473121aaae1fd649b734a6e295aece6a28d4c3d9a7d3fa45559996d769b15b950c2b674cd31b43208cc567aecbde30b02cabcdd4f3b72b239942b5ec8e2e7356123ab20257a6c8265857b1fb1a1d6d68462f5e61b9a36a2e05bf87b7362011ea4684276020a62dcd635ec14b67aff8189a01d3c09904aca789a2e3f07eba05b1b01cb6869b439015314eae0744ac6db00fbd8b404072d97ca6057a3f9ed47f45f0e6373632fd0de5bcfb9f1))
(br 105
(pk 7 27 0x104e46d5ab0fc837fe2aa977a2b29948e63612cea6e9b35f8631b1a995659e8bd043331ab21992c7776dd7fc965ab0955771a386ba046335f066cafe4562c234ddac4d6af486566957ac3f414cdff5fabfe9fd790fdaf0ff59678de1faad84ffe3663fb6886f4b4d8e4d792796ac33bb2ecab2ef749bae52b1b715dbea98d255c6b9aed4a7aedc6537f432fe3987)
(br 120
(pk 7 31 0xc9ea083abda946f5562c1476ace536adf633cddfc5333b4425af0ceb8578ce830cc3f35ca7f4acd092cd7cdb1b5d846074e6e88cef432ec886826fa1faec7f0952b1b5edab8a6bbfe435d)
(pk 9 27 0x32bf81e3d6771697f358e423b387315af67504cfeff8a26533515a446d9008ec395659d53ccf27b1b33a3948aa88dbfe66bb99d5646163667c331b199f54c39690ccff465d4306af3aa25dd14a943344ad7305be856b9b74ca1df46abaad4215d1974b9bf8b832d8608cb0c8a515e42e198179d7d432997455a8cd6450328da765437645144ee96488002566254aaa3b6c9361c49e2b2e935430f7b1fcabc8265d0cc7693f3ac6d76a31475c0ac76c9279728a2d269ce8ad0c43abc8ab9f879743331ba335835e1f11ec561752bf8ecced70827ae5d1c94da7e8ab50a1c9612653faed597d975951594c431706ed792c76aab755a4f0cc77ce8ee7fd263612bd9ad46a14388c250289599a95dbb52aa67876bdff0cc7fc5ddc8712b95ff557d6663f21c3b95c164391b73c822c87379cbfeedd54bac58678c394730ecfa4639561ce899a1ce18bdb3b8a9ea50cc614b2aaffb4412173495714d649e0b8c20eaaf636b99eb45159c4605c238777a95c555a5ca19b560be1b44cd4535a9872b08db15d85df159989aba1588c2bc652af6e28aa6cfa135c7708d2c9060315dff049c823532eb566b55efa0b439b)))))
(br 76
(br 105
(pk 7 19 0x394d873ab153737d86a2301ebb52aa825ac56019a386bebe71cb9e2d1d08d4aaaf71918486c6bb4dfd01e7708d9a20cfacdb289bc326c9c7a862b0d59bd62e64f0e5e465baa535fab5d85615a239108eda5f61189d0e5cddd8f1b)
(br 90
(pk 5 22 0x7c3b3dd63d82327335734997d4208c5d86f5a5a97fda26b6db18a2d771)
(br 104
(pk 8 31 0x4daec1726d7b31b430f7737bee1a99fc557bac1e0fd4e809a4aaf21ea49b6392ccd8bb16266abce3ae64df58c7bcb3a096bdff654d79c8578d97ceb9368857275c430fdff273c3d24ceeb1398e8335c4debd46c6c6a37b4de87e570eb360b92b4c391d134c82e31f5cbeffb94da67d7313333adab3a4b5b2e7d6bb1363f118c6caf48a39b6987689423d9a61c4f25dcd7492881729beb5e4fbd52bfe802abc32fac5ebd9435d998d59d4998bb9af6e3a5943bfe5cd6db2cf7a6d0326d730cfbb160bd95a201a18eed7392cacf3387a95791468d24b2d099980f49e1e1fa8dff445fd0e54a233e9731726e464705eecabd8bc6d25a48667713d9b79eb160b8aa46e527c6de20f34dc555615f87b1b62c15a6b1691b3e7db9b491d2486570a238ee7b09d0cbe876b)
(pk 8 38 0x4d973ef6783abb144149ad31aaafb28c2471daf219418ca947b76a5c43b6702af9ff619eaf24d1da8f5e3395dd65cd36a3715849c431859a26e53faeb6a5c41e5941451c621e90a25602f187f731d4263636b1c2e21393addcb08391f94b0e0b07919cdaec3999da1d25e49d7304a4c4bf719f5e0923f7a214ddeecea51da1927e936872e64aac88412477b8f64c1d0fda45c17259ca87463d19f164d488285d99a95eecd31b29649bbef651190ed6d1))))
(br 86
(br 102
(br 125
(pk 7 15 0xe6dd90d577abd976067f7297def0439bf806270392cc7432215b3b7329dbaf9ee1788ede59809dee2cd2ee944d298856120d4a52d19c59ad23d118ef7b350fe0966693d9525866213495f13d52fd0d5ee57)
(pk 9 30 0x27b9b56198460b50801bf8ff0414c37b731fd7b9bf72e6a6a349e0262e6eec702709dedce6c9ba2493c8b82acc72599a0aaafa53e2122e7ef6514c9a7aaa352e7615da8ca23addbfbb56a15db1b08c55a8cc37a567797b17d7bf77de228aec2e3536e938854dcf52652596a4846a47a65b98652b12ddcd3865ccc7c6c574310c0bdb94d9551b0c420969d909db232d29a5d6b289c558ae77334424163ae67a6a64f61936b28cc1bb2a5f50be8467f5ec97a24b2db0ac77f0f76e674b2640720ca67226c46d13452c119943963943b60d40ccd404654f1b555a312cc4938392b058cbb20caf7dcf7439206e54b65366ab5ec064f976b6aaef52b2a1c92465bb6193e6d20f7906f6aa1c86e089308caf113ac21c537ac9f2d9caf675d282f2b8af62ad4a2b975db646127dde412709e4d5641d10d56ee545a3d63b51c8257b0c95c399b356149a6f7d019052c8c90dde65104d2c88ca5b2e36356650121bacd471269cb34e2be2a414cd158cbee064e4837749594be328f62b7d5283a26bb54b2aa88b08da24313aede9863d8f7edd55a536c3137ad614757b398fb399c9dbe88722300cae0fdef2c8728300cac2a78fd30c35393dabf8bebb3f82366a6cb2e36a757))
(br 93
(pk 9 29 0x9c3ae2d955c9a328294f5692e561be90605b282efb5966cce6c8e304dbffebb6963635170555c0e9940bca184afdcd1a518dd975c1766865eeffa0e824f92795548824b66b89d278e69241bffa925f44911e4070571e764d13082e9aa509f95dcb9aae4d2d8a29232a4c3095927ca6398deb82eee268ca533be8bd176554d8bbb99c1d528a2920b210e60f6d2824f8a38d85c93d8782f1d61642b8f2eeb2977f46523a4b468c3dabdc65139e1e4fde170aa46078ada2771ed4175b6909f46cef3526d9a619dcae3b8520df4f61ed7ec270303cbbcb23bbe89cf73dab94b6a241e6590f6a4d2099942d8f3793bfec8e0969673bd12bd8596746baaf542b86171f6a5705e591975241fed4b6126dc152cd194c48a0ea548905dbcce8b9e8ca0926a590060ae3f29054c6125963806cd0af464182740d4a638ae6a517f)
(br 120
(pk 7 25 0x461241aeced4236ac3f14deef4333dc236ac650a0b0ad1c426bc91e9afd53dd66ac037ab8af0dff55d75296da22120c1211a4a9f3614a8e328e6237fda2096bb3925762115bdd86ffb5df497464dd08d5bb50493e19af6a1518ab289ff9ee231707bef2cea43d118846561fd9ae51)
(br 114
(pk 5 20 0x2fb52779320cfe2ea131d8d8ac65b9927a5951dbed27b44429247)
(br 165
(pk 8 31 0x3ac9b9643326771ff96439cda9eeecf2d8ae2ad46931a9ec160566cb6a369a4c6a4efe1a8ffeebe0f7378d83c82d220a7a6d6da02324d048ab6705cf684a78ef2c9c9ee9b0302d063f8fe9bf72b3dd262326c391e1e5b7f53cc4b1b9b0493b0ca6a115907f608f44d718b3d82fbfd0376a455ac2e2dbc72a3555a9efb3f89da265029dd4211a582b119d8847f18beb6364e61865ff5cb66acd4ea637f4271198dfd8cb57)
(pk 9 34 0x3bb48855718da4deb8b527b8283dd6669d7365de8927bb84703de99493d24dbf924847a15ddeae3f0d2eeab85c1ec37bb52a568a6cecd27d15d468bcfe3280feb0754a66b444e418fcf63b892d3ab3341eab9063349c42d1fb519bf60fe39b0ce3ead3615dda8baaac1baecc4a9e92fb55ccd688ec4fae12ce67d6392402f0f38effb4a4c6d5c4a904aedee7b96d25767b8b989239d613ab05e8c259931732aae6ad5771fa3d1fd99f153d76a66fc752a8da2ab9ec1182fab0747bf5860b51e361b544b0b2b632914b80e7a3925bace3b64a905aaadca76a6ae6c1baec4b92a79abd1666c6defae3f927e8ae66b0fecf755c12a785d269b1b56bbececac072568e9b64f24133eea9362a158481765a407b12ce88c7afbeec311c5c1fc9e15bb8ffae2385c6569213dc9df6a3f9ec76ce11fdc328916bb33fbeebacda638e6393fbd15623258fc12e2669dc6663f3fe55a97fc2bd23d8ee92fabb1c8cae3260ac464b1ec2e66fda4f109ef86d731b7d8fea3239f7247e61ea4a37749e7bd083f495d98e827719527de4c596c2a39a4f1c846a36164160fccaf7238b82b7f3dcb7ae32a48fff5279ef560533455b0df6d73b28ccd3b93b0f))))))
(br 165
(pk 0 0 0x0)
(br 81
(br 120
(pk 8 27 0xedd462ae6c9b875dab2274c733586a78235f21cf76db9e4e7d54641d6ad8b7bf411a58230ceae32ac325aafcaf70a7b99476f365efdc5c9ba10ca126adeea782d8609433565b59b1975251ffc0aaaa3d1177ab53dff33486513ac30e7467454bea75b78bb6ceb2b17e46ef36fb09b7819ff68813518570e6de6a6888ccea44f54fa50469bb0c82578b8d4177b2c208977cdaaefe1ff44f58da99aed0e3553df5574dc4df56ea21f52d12034cdbaaba7c61d5f19a2a6326f)
(br 174
(pk 7 26 0x9d4ac6ce4a62b0597d76a1871192da971195861705d0f4f09d0ceaff8a2138a267d126da4ec6744e82ce36f3b36625b293158a21572433618cbf638a1e6eae7b8231c9bfe9013faaa0883bb0465628e78d461d998ded21725951075c4864969fa7df76a5ff618a233e88ca7dab85)
(pk 9 29 0x28dab02cdb48241d779a75269a7816ec53d13dca2c6d4a3298dd5c876b0f59da2fe43b47ac673dfa91a9efb49415f618d395a3046cd1900e99acd5e89ef3633ec90ec719eb22f9390fd60afdc2f88e4a4f0b0c7924b3de1c4e0971a13eda4d6d128aecfb15a941d716898e28e363ee935724cb9987dc45cdaae21fdd46198d4cf9ac23fabcb0ccd508871ad1857ee0e8ded4b88e3cad67d3964f69866357fd57393354243cdc9023a34d95650bdd55250476ab8e41ff2bed27b646a66847a427c7efa0ff4b39422b3359ea35e55955dab619adfc7bfd6932814fe348fc611ab16916c8ecf5dbfb99a3ffd9f5ff1d8ab1e40ffdd2c11de5878d5b38d70e1c88d8beb0787bb56f5c4cd4dbec7e271cb45ff3122894f871709c650f49c1536b0bf8f68cea33e7b528163368be89223390e64f09daccee199d058ca8263b65279442bbb0a38d86403cac6dff145a205bb528e4fae27aeb26994d67d927fcd34f8a267695db164fab1ab279343)))
(br 174
(pk 8 26 0x148749aae56acb3a4b33aae731bc4e72b33faa7bef8906cf20aec076782aabe97cc6eafa249a4621f5a1d572fbfb160293f77e2cf62da3de4924d5d267262c720ea082a99b3ce25f6d50bddcab67b9dda20b1d6ee862bb166a06d15431aa1df41be740772b166ab48a46aab1ca4814ef058a35219feaeccf6f0c75b3adee871cf28552eceaab0cff3633a1c3f24bec36fb7814ca68ffd570e7ac837655cd5efb22005dc511562105555a4f04a842b8ac31c4c4c577884772675fda49ef0e9bd485fccd9d72aabdd2ed91dc166a50dd9262f7b)
(br 102
(pk 8 22 0x65710ca6b2621959b3d6146ed8d9b2ce49906d16cbb8127236425ac0e82ec735b1b1c9386593cc6c733635bbcfeaad49cbc61c6743b6599b1b2f9b576351442e27bd9de7de20feaad8db67dfdc3f0543b526d3b9df954d9d6f8265ece44395e3649ed89b49f2ad8b62e20b1b2b1334b23968aa9945efdd7c933524c657ba6d77b23ae6dac24dddff7bb335085d8656151ab1b32c498b636bda027ff88cdf73acab34435391ec3df14d0c98bc6c337163becebaa7ba4614fefa6377757)
(br 93
(pk 7 20 0x1292fb6acc6c57a264afd9564d5994c6eae2d4d31a8b87eeb62c0f7f31b3918672d58ac2732872679261e413db6f499047bce9d6feab8834b232ab8ca93ff0accdfb029e39458e53d99b1b0fc65497b857266671ffed573ac9f8986e5553125b6c8d525571d904d278f6139c8fe655184619b58679d29efe5332704a6efb338f63b1ca4f0598dfbada92d247f3281b75b2b1fdefcba9)
(pk 9 30 0xfa12bb33bad8d9592c2fab53d4641fb3894476271dca7856178b3ac6ce2fe17870a27dd5c9e2107fc2c3fdab8463e9587e1be8442ce8ee2ea31ab0d573921d0619df41e7f7166814e5321761b3c6d151ab8e3ad76c6c6aef71d5b3ac31954f3f8bdd1fb99a43b39d6cccda41b0c3a158c4fb8b88327ec173b389444e21d49999dc4e211ed9d619fccdd1195872f8ca0908d57334ccf8957eb1444ec36b075db793d8e15550cd2ec3312ef7b904d666856ee9b8ec6c8fe8c87fad119e490f6d7943feee5742210acd6fa23139c50f572aeff3607f0ebb50a6e329c71d90e32bde08fa56ce67fdb0cccdc4a27bbf8164f109abab99a27024fe2880f33c385c423b55ddc2899a3b1ed4f1a99c4e1710a4f619ff4455dca7777866d5c93f92ff4e53519442c375b5fda80a7f7df7358eb2b3921fec4e02fb97b717bbbc4cd86325615a1dfc41b8e93c079c8ab46d7ab1d814d62310b0f)))))))))))
(br 166
(br 113
(br 91
(br 225
(pk 8 23 0x1183f1759c6a32865f71da18ce436756e21d18d7f4bb338efee13cb3abdc9e404035d871dc3da8172e7de5554da0215870de67602e516a647e158647ebb197dc622316ed650a8d0c0fdc730f6683c8721a8cb76acd6350478aae3b554d1f4865b82db2972d8cb8958ca5121c2886d61fea84cd2f7464ddf62f1f61d9ca3417703721ffe6d4dc7628845a9519dea9458babe839c73d0451dbc50ead46a88355eace4c89a2899f4403a3f671196ebea2c650566ff9878d423058e4652390c76e13124d144ee876ba7)
(pk 9 24 0x538722ed3dd8ba86c62ea9d575ec7b593c3daedee5555942a70af9f19450ae8cc2eec886b632b96db8d56bb971c2a3194b7438db867979f2db6f6135b70cb7745891ace9d8c6b6ab0100959e5a96135f10db78b7bde7421d7e46a2c654bfb8975ece1dd396ae7fd7c64d6b3698cad9a748cd4623387e564337c439b937541268f13eb3cb61b720c67562ddd9ac43288dbe1d76288ce306795da84ed2635b3406ff546b31ad9a6bde07439bdbfed59ca5f6f9ab079517c9b2117797c5fe57082c23046d5d0fd7cb6da67705a0276abb5ec1161183c639d9df4616df236e0d4e65d17af641872763aae97b07746cce6d43953558703f776adf25ba198c76630db95a374dd5707e86d5b121cf9538e4078cf2a1d5a2f4dce38bace29f56a61b54318e89ecd586a5f1fbbd0e4d21833c9db58862ed3be9a2ffa4f55bb3134436e0b21a4f55c6328c9aca307))
(br 154
(pk 8 21 0xe5be144ba19b5d76668cab703b19ef2390723f778f21a8e2ad199dbe23a588c2eb7c86537fe6e03ccf96e0300b66aa96e32a4c46e3907af3bc11d1b524306bfe096b8eccd9b29c63198ac868e41b5e67c9c495d65d129ded951dde2307412abc576a4832ebfed768b5fc208eae335dc321180c5743acaffb2a9b6bf5614e2b49f0e396333e61ebca8f85367721b57424d8234d991d90ccef0f046cd5948355e51bb8aea175)
(br 127
(pk 6 24 0x782d6ece8c2e38c868a113a96c7b46e5700d8a9c6d7721c862ba9c55bdc2a7fc3412675e54611aea024f8c4a253ead951954febc479b)
(br 140
(pk 6 18 0x86a568844eece51875148a9b08f566343ffcd61be7232b8b857921cdce5ef2e8b73b19cf611f08c2391dbfe7509e4c3d9d2e8f66b194228a5bfa97)
(pk 9 26 0x23d1a4c56e2213b72888e1bf5c243a0cd5ae9f6ec8314ee6fb5c8a166b17b80a2aed00472533588c7b101625b69c380d2e6694c86bcb69f5ac161987b288b7770f7ab16fa29b1376dd78d590de1e41a2f0599a9bd7d94638ce165465651cb462ffc22fce8adab3aa29098548abecaacaf7ff974333fe163da6c7246c0c61fe8cf9c7d13e88d4e0661ba39bebe4314efd21a998ab2394daf5e4654e09e117eca9b1f4d72a18fd6acf60466a9b6bc6d4861565557b4dc471dc3f59a0ecaccd4daf2875d0d4cd06e8749e9b6890cb72fb85ac5bb2a6690d37ae68866930c56fedd8f1c6ad7539ab47439cd5c118b2a7c168a7738f0135e866fb44bcb11ec2bcba7d0af5b8ffafa6c7246c1167fcab4dd8d9cd7b5618ed588d79074861615a95c2abbfe4353a0b46d7903046d115ec69b9af7b87e976548363fa0af3e81b3d46bca6e25859d9af059441fb5631eca3b77b855720c168e20da211b8917e99d2eefabd4e8064f8c21f8d5577b81ea571404ce8a9777acacd176969b8e41a670ce1656714147229d82322fd350da91c15eead782c1ed5b12ca3aebc0328a5c1664fad665)))))
(br 169
(br 127
(pk 5 14 0xc69b1c87f2ba3a2937b22b6ac77d7a9c8628b6cc573)
(br 140
(pk 7 19 0x4bb8f87ebca2a371df19acd7d583ed79b7126e1c7319d8d96cf4d9034393e4d1ccd6d588c0e98bc6bc8166545358b5d598b9b18f1b775b99990c234700d8c7b6ba1c769bb5e82750cc7323b8d5c677fceabc9c708c1f77019aba36bd7323ae8cefa21d19ddae5d1efe40eb4dca30b1d5)
(pk 9 32 0x35e515db5cee5ef566b314392c83fd78e6c41d634dc535eea406a8c58db6d9ad76acd75947cd70969be5c4d7456893423a73e8d6ecff9fc7663164398251cd70fa2b560926b8d5e27daf0469b16b3b8398260f0f5722b566b08d0e62160cd1f316acabe5473519878efe95711be4559ddaf1450eba21f2a4075ece2fb85073114635a73d38e4345636ccd55ca9f3e9cca32ac5dc585133de4231dd356e312afae0fe5463c430c538ebc62f5eb20cdabafadc5bd1aecd7c6cd767058cc0d573153b3147b7600e6b464d55037c8b78251869468edbc455cd610322b35049b8d8b7229a833c6c12d95506d3914c6e0935b28319a355db58d6d7aca0ce59068248355e5bb1bbc9a596aed98daeecc83c4aa62c0c3f137c5cb21371f7f27daf45118e62384884f56ce3125cd443676bc9c3c51b0f1c55b235b9824e38d74e0d65eecd9e2ca91c1f2ae8f652dfe9943ba1cc5f2bb41ab82cab9c60ebd467b)))
(br 177
(br 96
(pk 9 26 0x3de00d5da4dad44a6439eacdb79e6ce9917f145729348740514cfad4c6d758c7d438b532b3d2f01728c575a93eebb880faa4dabcd90ba6dad5707a02156c9e8e20f55f55a65a853e5704cc6d064d1c42f33989dda65a8a3140bda6802704ca65ab95b4418d7a7330a7574260ca867fc83d25ab975605749a4cac3c369597c2ebb6792686213c6ce51510eaa3c11010b3694d37650b7013d6be2cab822072085dcc802d7dd1a6026d4b90182aa288de3d4be790167b593437f2906af1ee2cabf19a697d44d5b5d01395b56a59dccc8f42feea3113dd5999ffc86abad4f7e2d28a69dbc7dd767c933526ece193298b73e2a30e6ac660b746bc87ae6b95aae1c3cce8726ddc76a662a435734537837b1607eb91da557ae6bc8cbfeaa4d453d8bc1b4dfae825ab6c2bda6475e42e6beeaab4e784626ddd5723e89acae047013dce5ab87465453dddba282f01e656bcced355ed4b5dcb0049a48cdb8b36ca2b294dbacd)
(br 106
(pk 8 19 0xff0c8230db7974c28b4e2f2cdb7e79a64f87e830ed270e53ad63ee1c04185053edb6deabd9f2e4981bee1159b6d6c20d6ccff711435769185608ce8643e990e8e43aedc710d9ee143b5a4f48facf4fe3662c5120267dac7716bf50138e3798962d0733b1bd272fbaaf5959a2293f043f33501509ac0dd206c9ed134c39560baed8d99a93d9e8726e1a06b5acc461c7678ae6e0d871374bc071b1373db3480ebfe8be336999efaba6787e2311da5015cd6569c11eff4cd1ed053e40628cd6b3e8f68a5d438cd6b55594d4c6eeeae08e6e41bfe3f1cd57b163b4522945655cc47718263683ab6334ccd0fc83f919a55c1a4730f2d71b1da0a2b89159d65809f5a5b27d801708ad8b1aae6d665)
(br 81
(pk 7 22 0xdf3ffee7b994da147846fc5e61e41b285171c82809b5a2ce34d9c2efe76e7f29a6df4df6a4c9f47e6af74e2d1357f41ae138e6f95c7d28e30d4ecd5b58edecad13394d26c6c76cab488df207a6ee3a6c6c5d671ecf7ff85727c5c11a6c54174dc8b1278bc9947f40eee849eee7bd29d4985da5b4c6eecd4bfea66de53b29ae1cbb49b1b7fcfec3709a756d7846d1194d757)
(pk 9 26 0x3d1deaed7e533d7754d335f95b4d5b5d3e33a0ad4bb6bbc71ae65ab0883ad108d14ce0735cd44fea4e536f117c35abb449f3c705957119a265716a505560222f28846cd0c8d461554b9a7ae3db6c9a67c6f45e4f83ae5335b2c5ee8d7dd30f499e96a802f770beaae32af27d410f6175ab166f87b0b958ded121eac7a231dcecc6e285bd7cf2b9b79cf8a27d7f2a8ba6c1fe897480bb8efc233bb526e5707efad3712d49f0c96a57144864dc07566d93f7666ffc09f8ac7f6027715d3720d463b26ec645339ef0f011b7f1ffe21e89150ee38830e7b03ad4b1b6999f55ef74d87e03b6dc457d59c4a2636dbdca28a4da667da2379a2e3aa243bddf46555ceed915f3c5ab3d747128a6d573bb16430fda933b340e8570af2809a46ff81f0f8d9d00fab219376accec60265f677dccf6cc049a26844b5171a70eda38974aac125bab914ca719316ca26c81eccdc58ce3b3c656d9b48ba7762eb37e467119998da0f320ba2906e11ec7770b5786fa1a9953636aae07c3b5e9))))
(br 119
(pk 8 31 0x4568c5d78c59ca4f2a8d88dbe9b4126abb28b5dc9aa88671d798dbd25aa36b6af9f703ff473191090696412f9546c72d17f00df412bb5b85e4c339825efaf7fd8c578a04fd4dc399d92d4e7f7530c344058e296e2353a0d62b1615369d49f66979618ed4ea5dacd1585ff7b8356d4724b49a5ccd19976668cbebb708d041d53be43353b652ec6a5cce39e854565dc590d79433109f10d48d83e233ff5565032efe4499aaed0671821cd011d557186fd32f2836749a11b856e63635668565b9f629f7852c87dad88123d353358d8acbe8f5733a8c2e0b69)
(br 105
(br 233
(pk 8 28 0x6bd8d8c2e12c2be2aa4630f9f36dd9ae586a897309ea466dbba24aa1121aeb0aa81979433fb84640eca932a9753e0798d6a29d383fab637866bddc83351dcae0c4d70c6620b16b3c70c5af356365b16eaf66886230dbe7c6b0e3df0d1c0697d5486476335b12e811ebecaa71db2a6b8f9af0f8483d9af0bdc5b4d9fc39f9b897016362b2ae70e7098dd92e350260e5d4108c56f9044a9c35b9b4422d90d446d049f3d0f85412119c708a9deebe08ebaf613ef6ec8f8dfd2da9731a96c9b8730d771b3b866b700c8bd651ece39cf9068b26a1f7caa8ae82324fa6cc69777358638cb76364fde4c6c3a16ec4be6b688341239334ee9b0aa5e020e75e5baca5f35eac3340e328203405b20895165f55f719af73b9d49f35d3c5)
(br 217
(pk 9 35 0x6eacb843101b3ec6632b8c9d4a66a55266311a80d9a7284517958cff8783596ecfb1068663f9ca1803e56381e4faf65a9062b8de4511be974a65b9a8ca2c83a1ad5678545bafb8e63192e8d6c5af088998ee0fd31158ab304378cb49ec62668f8c462f7dc62431feb21183446c351f6adee0e856e63dc7c61e3787839b145b9ac20618b1819bc628329e5d46961b1cf10152bd898e28e4c30ec013ea281e01a2dcc6b1645b45046e7f231679ec314dfeb34cfd5896515888c6df299a5abe49abd83acf0a97d57845c71e95cf71eddc3d8a1bd6c232e96e2d7e99c6c358cfa59195b8723e9bbfece98debc7b7bbb80cd25bb34775d074237d093952e58523f734ecb3a316d76e03de380e350d5a6f6314051780c1a9ba2c39bd01ed354a2da5c70d6e66aca669ceade1c29986c57b259d170bb720dee2588c53669a3f429e1bfa1cd4d79ed06ca6c88a06b65165ba7cea630dd592ca720e9f41ed31bc35c30679c59236cc10cc827b6d98d065c30d5006a89918d6f3c357f78461550e5743e68adc77c300739756dbb3ebdc390eb6f08cb99b7d94f50ecf0750437d50e556ed458f6daa6c7cc3d12dc033bb343462bb96e5d1ed730aaec061f6ba7)
(br 225
(pk 9 26 0x434bb858d94d8b5d761b7133538bb6535ea6418e563578cb56315b9778d88ef73df1b01aca5b8f8c58f899835a2031de9e8bc31dcae3ab58c31f3b974c4ea5bb48cc779b00ca721b5906d786ae3acacd0d4466366d49c38d636b16d970ddaa8d4575b01f0698576c32ee54e235697f07d0c5d8c22ddec1d258cbe537ee0d68b671b0d784d10f88545b4b1b5f388d51cd1119c44bf74d8ed6523be4ffcdc3c9abeddaf0e35f569b218aca6b70ff95a6c3318576c321a6e5d0791da2d78467306ba2d771cd619f2ed79ba023522f6680c07e19c72b23319a75308077662f1b01fee0fdac08d7c6f62daea2ce3aab1b6caec998b62ac7e9057641a9dc24b351b3346a35ec5ab203eff5579b7990d4461d75fdba6c3525cbcb3406b632d92fe361cfa030464279075795b98d8e4ae311a96ebcb5c5)
(pk 9 25 0x53ddb5ee1557297c1d11be5a6c6a755e82bb35e643931b82ee7b95cd714a273a0e715a3ab2ed066e3b8cc637166ce119a3eba1075e8dcd6b2b57154e874dc333bba90482621984687674baaa6fafadc392a439c6d95b98cd3d554da3944824d75f1aebfe7d54d7bdc1fd7109acd4cab842241834fe1f6d1ef12a8d4b66d8717e8b0371fdedcc53198d735afa2a8b5cdc2b731b2dc6ad7dd90155634bb1b7108497433525e46a2c0d19856d63fdcce1bb33beec42f86e639aac1fc8d36322fd55160fc4557b84d62b5d923c6d1fe86a2b825043501d95f4b28cab27bc241117b8ee298fbf83435c6c2a3e84cf5feeb2af89735728611a8fd507d8ddd8cd5b9f58d8e54ed117cac5bdcccd069758cfe434d8ef5cc6d768e456b3943080ea8e54596e668bf8d98c8dc0cd4a2c03aad6b9b1c3))))
(br 89
(br 120
(pk 3 2 0x356d711e8b)
(br 217
(pk 8 33 0x87b30aebd95e4f3d6132e99c2ad916d3e01ee60a8cf1b1664f859235cc662269dbc08fcb1cf730830adc5cd5f6e119cad65842f54d2b3e13feb348c237296e8403d164049f5ec1d1016cb941eb66ca8b72b9f245e316c5573184ba7a1739349567c93e34bdc1ea76dea2c2376e6b70c9e69aa19844615085cf573ca8ba801335ff5083ece43708e521a9cbaf75611aaf10b16dbf741f599ee19ee30b190d730b9e8ae396e99d86fe2e8578a15dabff846d3af6883943a0a46bde9666edc33ff21fe41faddb627d2e9bbfea721b3a3db58c269c30ad2ed937dc23da8b51b0c3eba3fa8484c3effd53d5cc2e438617ad91cd730ba8b27d559e2de09fcc6e7c8291cdcd6571e96ee50b83f0ed15ed554eee86372781cf1cb7557fc7b7321a0807d110b482fb7af7af77)
(pk 8 23 0x6365b6bd8b3f87d54399715b89ac1e66846a12856e59b38aae507b16d935ecdb783abdb4411b99ab033969c03a2cabd063ba591183f03a1fea4bd96c2a26671c9a9187eb99cacc65af0fba0e4b3c6cd60f08cfff411803c9f0e034120c649ac316d6e01e8b33a86280f21fb8b957336360feb887465093335e03b335886ce6af4477d26bdc77d1dc466adfc33fbb5eb301a8b1cbec505caba61c01ecd6e2687cb751603acc5b81dccf7470de03158c20ebe55796a918558b2690cb6ea1b32ac122aaadb0996fb257)))
(pk 0 0 0x0)))))))
(br 171
(br 96
(br 105
(pk 8 23 0x6e1cdd8c71609c33fe3b76e64c3f76b91dd2315b0edab872edeea621806a6fe1ab1d990fd370894cc5a2d2d363bb770e40362d76ac15e64b73bbcc66037036966896230ca5729dac6337bdc329ef8e4c5bb29eea62990c6608ae88ec43b5f7c6c87d262dac62d7194943fa989425f366fd41cb26493c248dd35a2d5a0249e06aa236b6a258cd26668ed7dc3203d2258e4cd690cc12233f8f5c52ebdb56c6e125a97e8f4eea61ca8b69a9555cf2c5b194cc3d1335af08c837d7bd941b50300f4d88c52c9fda43f6acb729825a2ffb5c5)
(pk 9 30 0xb2a1b450e3b532b5e09a7975f5766eeac28e928dac433b187a99be118a70e8e595a6f6145a3f6a1f887d232a4c76d7aca119bf278d1b2c50cb45dc7f0ca51456eb52bd99d767743adc21b6a4ee63476f36f6d35a1e0e1ad1c51339fd14ee570628edd0477bd36d9afdbcdd376f6a6194957677455cd07f7e6862d0ccaffa5cbace96a093b8d6d108cd2ee570a28e62876b9be170eda4236474d6d5866fa8714ce3dd796da92e823ce9ddba2b857d72983f6f8c51cd70924f6ec383c1ff2360bc1e2664184673c9910f3a3d83995ba71dbccf026d7f70b6dbc5162c5708dab19aee5871b1fcca865523c994cdf6d3447f7a6fb5662d7377decbdec667421bd0d6877312b9431c9ef44ef099ace947ab10ca2fa656b9be5199a4b6acdf6bc98fe28a38fec47b0e33ae8c5a1d94d7198fe1213aee1fccaef0cd731ca0e6fb5395a5))
(br 106
(br 105
(pk 8 24 0x8675bf897144047f86709d88ac49d4fe7b5943d95629fd6561f6e1cc8ad6118ed650cc7bbc9278d6fa25c5aa19a712b28f646c3b3fa2a71219aca453d88786d15ede8d60afeb31df44e8edaf12a02c3596c200ca9c302275e61b19bed1bc806c49742307387d6557b2c9f56e551bfad892ddeef62b16d3d69642336c989d5840af2dc3f407adadb7a8b6d895f49bada0cfa49c04ba5ba7123dad4317e1e61c9b09b4b47acea24fae592d9a5acb72d5dc62fad15860308d61c6c3d8e3a4884b6973696a711fd348da94e236e86f71af49147727e3b0101f458309ede1e5ff338a2ce2421f5d959a03c80a1b19077f5947b3ddee7896e1697d0ed070e07ed6c5b0d65456300ec277bb0069649692b6af75d96df50ca55d2f9f71ae687d7)
(pk 9 31 0x1656881bac334399ecc2e11be83f5959a2ac6747ee16bdb211b17a4b0f9b1a2ae66d8cac70fe4fb6f45e6bd00f7bb56d9ef6b88f615ed76c5aab1ae72600f034079adb11d3e3cdaf696d8951dfd8b45635cc9cf71892749b16c6b9a0c4220c9f5b87dc5bd33423a53bc23770ca0588fa67fc775484c47b09dc1ec5ae68a211156f4ad60fe16392585cd62132b0ccd01fa44f0716c228adbc42bb1070375e2c567bc1123bf806d6776788fd65659ab9a7c75c1ceef0f1444a732ee3722fb84613313422c6dc7bd76aa63e90d6d49067f27c9c279126ab3349aac8474a8613fa5b6d7895ff189f362d8c2d5b283aec5ae74b6e5567bcc7107ef6b08d8b431aef601bbea9cd03ccab98ceaa846b991b6ca8b62cc77559dd7b9316c06e5d7108a2c1e6b195e6b76d096c5867e693da267566bb404b0b8b3748ebd207ead54f4669ad013d5575ffc3eb37ce4c6bd96b84ed38c585ae7611bb84f14111caed4a7ad734ffdeeaa930449dcda86317d662c0cc7a4ba67a7df5010459aa2ceb10c9dac4363d709ddc23e12aa020b335d67089f66acf65e63373ad59e63b6b32c9))
(br 86
(br 152
(pk 8 24 0x9f146d3ea36bbcd4a3dfd4b25d13313e231153fb213f584e405c79f9e627d27d08d4a36e046b62dde83c52b5eaea31bd1b8a36508eeab2777b499f75bdc4480b2bda69fb49c7459bd8233d79b4c5159422da654ebaba68aba7d66110464ed28dc965b4aba6bfe1330bf99b783d7ba2c4d27d16517bdd24c75ecb5145b6119c73aadee33e4e673b8a2db21f9ee88dd9f5ec228023d935a68b26d787974faef07f1)
(br 110
(pk 8 30 0x6455d1eb7167b162d9c9732e663a03145167aed4f13362cb77a21bae48b7ae45bd8eb8a038c88c9c49a6dbd013d7365967bac84c7aef11af60f2ae55c7b08e4f5d177572ae72d4bfe4fbada2bdf9957194044fbcd8b275ee94079144667c11b0f0cf9bc3c32513cd7566b568df5597dde1103d51b70ae6aaac90c4d10e9344f6ff9a7525d144e3663ae6ca97c1baa92dcd1c849ded255d6f3a528cc2322bf9bed731b1722d3a3f9bece5b8ef4330f735a4e381ef30fd15aba32af8657)
(pk 9 31 0x1942ac9c0fa666501146c2f1ec9ac596eb293e7094472d1a37fdd6247d6a01459714b8946f475de5a81e03d920eda2196e8b862191641ed975ee8bb43ab82327ce7ef64935665798a332fb9e7ba51bbc9343273bd4d57cf1164cb7218a2f34b2eb5957bd484e11dbae103e8c47b284e0b41d0dff92c30e6ae6ef5b1c1948fdea50cb576de67619be573dd24dfd7146232489d879741fa1b0de1e49965f601944433d99c6b9e8192c996ca3d62fac70b6649b5a5c57b2de28b288dd6a2d55b6ffb16fb2dc5133b4515063d0973daee3f4ef1c6aada9432dd14af6610d06a3b9824eb7d14fe684e36adb7555a7bc13997580dab7d689950c4711809438a716b906118e5d78b11d6e0491c32a1bac23f711d14aebd92f7322b5ceb095ed9da506552bdd1cdafa432db4a5d157349f988615e4c72fa153860952aa36398a21e790066e49ee8732ca023d1cf599d691181243a747aa6d7ab8558651d1d0196d8b1ed617984e97a5778c78a517f)))
(br 91
(br 124
(pk 8 25 0x77ab80dda2a7544bb8ee3b4b2182c0b4b9376439e18ace8251947ff4abe78b72887ba78fb24fe28a385fabb8486fad5aed5c12d96780c9f3fb45372ea9e1186679c043b08d377082cfea78f60f6ad8b7db3a9247eb438551fbcdab68d5c863d89b75ed2dc315f466aab16faeb3b024949216202768a4fc380b3b45031c3cd1567fa79de8e4e3ecb716e0f20c5f879227355b16a7beab20ffbc424316fc28b4636559e6887de77d84be63a2bcd7b17)
(pk 8 27 0x33af64d5d8ede68aeb219df26f733ac201fdff50e339e1e4e8eeabe2175ec4729846fac5b1a2a4d7c4377d9bf96e5ed065eddf279c43716df525f7780dd611bec941cfaffd5cba630ca6a71d994c76094555c51d117724e4bd883ab90cb72f866a791457d10e442257ba4cc3d55deba4dd1524c3ccf9354cc6acdf21a293a6e3f3a8a2803c4f7ff924c755facef2fb870caba2dda1cce8e4c75ecb761a4c5ceb15ecc31ce4736ada2f70b987b0c425ba2b3bb86579b84fec32ddee1ec3fab851ff9cdd928b0f7570786d92225ed251c03d497b61e49ea893f0ee3f80bfe28a1877ab84526f78a26847bc7bfd1478b34e16de53b45f50e68b34e1677fe93345ff546490d14d145ef06547709c88efe5da3))
(pk 9 30 0x1f714857331cda3794ad66ad1cbb4337c32fd2e77ba375946ba45196c228dacf5e6eb6764f3fe8a332f6bbb322aecf59eb3d13562e5288c08caee25d871736bd711d9cc6c431d99e950e6fac21185ddc4743ee89621184f1d4a035503d61358ae5f1bbe6c4b95b23d14579049768f740023790661ec643046cd450375299d617295c21fff64fb6b0b03709995cbff6a3d2fb69b27dbd2596b1091c93c25e7cca059ac86c7ae37c2304b4407b5b5cba08f75d6c687e133a0fd158f859e752db5fe8bdb8774be8730f632187e06fff45779245c3045d1674cad60fc334cbf44626eac32dd90c859258d119b3ae5195e9be45e131e19c2419be750cde6ee35b46b23375c0cd9aba1971b43d5cb30b906669dde68ab9ac2ff8cbee057a343a804eaeba523865688248375af6f76bb19dd7362c42fb8615d9c2e0bb0db4473ddd7f)))))
(br 176
(br 106
(br 105
(pk 8 28 0xaa7717d04f49f71eb03d65aadb0181aabaeb9bdd4589301d579fbbc33c7384fe934726e24f1e18f84610eaae6d677865bb6bb8b6573798cce18718fa477415b046ef20c5160f717527c063add8da8b7010af4984bb60fdac08b128f98c650af49b6e22cbb6bebfe9a43c7e12f8447707b6d79aaf951655bb096c25dc988e23d57f07f164ebb992611bac9fda2db433ac965dc7b43f10951d15e2deb9af03270eeeabb3d35895b64fb4dc232857adc0ca23fa39845f208dd83ed78ed792faf6b9fbb48f6e2275871b)
(pk 9 26 0x5984fd5f22e6a4c767783c4f876efd3821bfad16459e98183b036b0ae5c4196c7b4b80608d166d20a44dbe77670e19763f1b5a927d86d35b807c407acfac1dc8bcd7bc6c27fbc5cc37d49b5e5b895d6fe3bcecb6873e8b92495af498d90748947c3aa4cde82b37ca8b711acab2dc3e48dd9874291648ada4bb80ec969841c9b33f977b6bc9a5af47166dacea49d8c68e3e0bb5925dcbb2396daee22ac958e35aa872937343f21aecefaaa141d2edaf46adc2d4b5fa6244d7de5dbd02ecc83b1dc405ddb45c4556916b0a451dae86239236643f6eb70bf1c63dd88e4a1f8377d356257a3afcc3b436b0da83c3d8d64a9f11c83d78764f9d72f790d64a2bc6be255d79263208b9261d17b5dc5f5af031ee3603da4c6d0c3f9325c7b0b91d1ec834bb5ed135a19beee0196d7910ddc4ad7927f6afe71636870b92d84ee64e0f5070fac91bb0479a41639de4fa0e9986c6d6e5d85c3e0627f6cc31db6cc3cd795bccfe1f4727e2311c53a762eb9b896ed6404477bbef5e6b0f96e1701fd007864faab4dd6bc85c91827f11d6f8cc663c90edf6d2f93fa02a2c22fa639a4d6b3bb01b8ae6c6c9c358b906eb5db18464fae6838f6fa4a65))
(br 91
(br 124
(pk 8 32 0xb0b3a6d27f278ad4e4bc10685e8ca34187c4205c89468e11bee1ca677a181b85cbeb726cae4919925360b15628a6ed115dc21f08c333b11f882443eb127bbbec8e7f7792c3f860245ccaab8c488327e25147cc8ecebec254fb8493c1f0e3128653848a7a75dcce8b89b8fc8e4fbec514da1dd7c42515e4385c0c9c1899701844be93e49060fcec422ab68dbbdd6474dc1ad10cd3609619fc3bc1e4fd188eef172599bd58462baaeea19476a71440b9dacddee3b64ffd)
(br 173
(pk 8 27 0xa1585d632c881ea579e389990988786199b5e672f790fcd3e491c6d7cd37bd5134be03a2c9134fbc44eb1cd398db6451d1007b5e4f9dc84edbcdb336352bda2b89798444a19b0cbf7b04f6100fe6f7bb2f66d26d77612fb444cde619a856e34c0f63653b6e729334393e32922da1950c535f5da8788031d8e61c9668c7b8593844535f4ddaf68977c429a1da63297cc70dc252854e596bf5651f085fa36f9762328451138cca129b45dc41532898712b18a676aab155b5ed1b68846e2775b9766d819066dfa69f7bac871ca85e615f5cdc933321f9432da4d675ee4300ff9c6c801111b40653636be48f347b88f7999d51df23d707)
(br 208
(pk 8 22 0x143363289c9b5326e1c5121e8c9b419e6e3936765d94e08da9f245242ec355f197bc9e4e2866de1f14e6cea5b8cba21c927898676714330c7c4191170e5c6f675b44a76aaeae2afd736689449b410bc3bb9556d15850738efb516d0d558c0f346aefe698ae75d55df78f3f3e5daaebc4191e6c4ff130c879b7b8a2ea61aa96abd899b6c9f55594db46d250eba25355dfdde1d28c5b9443b8721c9d86438490e8e03cf6728fc3b128f8b0d166d798b9760ef79a6ef191ed0efe72bbccadb73fb85376bda21f0cc12c6a161cd80eebc4e3b6de9f951195da1fac534de364d89492ee1f1090c12496de3a90ae41b56787c38ee51eac2e07b190c76c35d1742ecf8514dc772c90e533d86ad3e28bab64b6036dfd28c2b9dc9f6ec3d33f9)
(pk 9 25 0xa212771f63083e7423770f70e93c932bc88ee0f7d24c9e4f06e1180c22aad120c9a5f75b1b2dd8cea2b0cdf6ae49e128fd18124724c9cda04d538d5c5f0bada0efe79b18ac7b0f91d5761a85d63bf10489d8dcd87f6be4476652590dad190fa92130a2b7550cc22096890d571be4e35e4fc64821adb3301326b6a5cf95ed2ed48ae5d9b49f48844a60ebddd727cdca01af9e6035df344a5ece6a39e632c8bdc2279fc922b683935cb45847f34381ea2dee49c912a0ed33b94c069721ef75468d59b091174ba95e026a1f304923076190c9ae54db1b759c9a60742703c23e69f8ca83dd976d1a2c91f906593cbb93cf25df35367ba383b913b8b88e0601e2ea65de376104ff981e83ddadb97dcd0cc125b8d1ceb6bad549b57245420bc1c9a5b5b775a5cdaabb25edf2d308822d48b9b486c6c6d79c8a5dd7b7c100c97113471bef))))
(br 112
(pk 0 0 0x0)
(br 96
(pk 9 32 0x3bc8fa2397d845e1ef72e8f504edc4f73dd5c06efa655b9f505da8f68cdf1402ab99455824ab9ca6f5655cf73babc231878dfcf7711c9063da3a5d08cb7530ca4a1b4bee172b52d12dd053786ee3f82432d1b44a27d20fdbad876d65d94d373b57d8ecd6c70e3184576e27b8c8df8d813af35e1a556bea37f4727f4d895a7ae7baca5308cdf2dc127dd77da8daf5b505b1b1dbfb9be432982576b2a38a2774d8cc127fba3afaf5a91c8460d63145a2650354cd65b4d8245c392de84c6c127b94e0373e7bede76e235311cca06e9b3968aca29d5c325103ab2aaed11cde4bcb4d4eb3c631bd78f6abbb5025869b4dda2533b21cc3e508c5b81314566ee1deb804d576ac517bb5c11ef3dc0fd794636e5a8467711ccddee9af0f3d484723ee0908be85d613dfbdc5a2393ea475c1750b46d26d17d1c9bf36e69b79affb570b6326f59ed89351eb8cb4423619d82302cb4e1cd4b5dc45172b9aef55ddcd657)
(pk 9 30 0x53374032db194c2add5057b7b94644f9097137434187856655cc13228390615ee9f287465cc917b8cadd7368f56145fc420dc335fa23d1d9d57b0cc32c9e47118288bef56d506443e395c2b93ed6203bb0e519ba0ea02db6329894eb0ed5a0b8b44fe6b1573653986fbab03c42c6435cc76d10aed635fd946332daef5c873eeb84627daca69bab8c3dd3d734d661f084fc8bceec915f2ed6c3317eaeee1f7a6f50e7740487baf902fb712bea2f7a80be522c1ea2c7a9f5b71bd076b959110a6dbc279d847abe05ecd18f56c0b82308ead73dab9ac08e8c6d5791283a41be5c49f35b18aaccb244710141c38576be8c5b29bb8dbab049f6a368bf8ef863ba1e08579b21d0877a31df445148b0cc8e5d0688fee1e8a27771915cd55a2832781e1de44a6c6d3e3d618666d7d834fe3dce8efa20e8ef057b83865fa238f645f623144c88de0d3fc392232b58a320c8e82a2e6daf08d8c556639b4f5a23b7d018ca28b9a76a876365717)))))
(br 181
(br 106
(br 164
(pk 9 23 0x88c2f3d927c6172ac241e11fdc2b082d79472c3eed749c889980e9a5fc4749ed6d91843f630dfe634babba841fde7791d06239decc7f1bc226b20c618dc672874a2c920ef4476c80dd27f633def03645a374b9b2c73ffae2a219defe63820c28f6d46bd9105c28e6b690b3be5c77f34ff263f9081621f780d8b633fc1ca782c0683bcecc70a3b65bed718b4731d077a24fbddc7990eb2567843b93094579e8f719b23f20ebd1443bc89383e1e0667b1dbb8a7a0f44e1d717d84ce56ca0aedcd6bd85e767249d651cb8b1844370ec9a7e61f92e2a3bb7cceacb5cb706acb4a19c471fbbd0612bcdac6b0fcf63cd1f5277bf9de2e6a496d161b4bdc2e7f01cc735c5209c3b34a3858eefb29948a3fab271d7c73c7088ea0f30c57b84c219764d99161ec50335f4e8fe3f8837a5f8a80934064ff782a8dcf7cdc47f2517ceaee3cddce1434510983cd7af93e0ff8926fe400b16f5790a80da24e7081bf99e6ee9faf28e93e1501b8dd92e3cc579e74ea164038a2361ef16b0959d910065de61501f87b095e5b8963f86ab247690ee97e6ead757)
(pk 9 30 0x4faaeb671d45b1914cf25656b8b70e55c7cfe29ebe8e08d83de61535f79df2635aca77213a518ec5b4aae6661ff10bf7ac2a2c9a6397c479138ef3595fce2c58cf23fc44877279143e3b7fdb6f30ee9ed6a5086fe3b41d15a54aabadc3a97de717b8a2b6d4a3b8718b5954f0fa1cdafee2c26cccc70fd27eb9e66bbb2aed722f15099c2ebb34c8ad807f12dd0e6748a2241ae2f657a283f4cb677b5f5edb52a1328b4884e2fa3d854ad7b31b444ab9663e33d29e630bd1576b8b7b0d6d2d7b6d8b277d036291d6967920608843e108b64653658b21c0ecad749ef7ef10e3748b31d4582fe65dd99dd8c03145e2d1c2ad748b075e6c6776cc8976879303ac598b473baf8c3ef970542e4a077a65f018859ceea145139b433d658ee15d9ac0313de4328f22fa69de7713cb9a42597457b9361c2749fae23b490727245999497b2d29f407b0cbe329fc2ad79d46bfb2e2f9bc1bfea1d525d9ec227ba5e286f432ed59bc9a6035b8be9a475945f31e196e4b3c13495d98765d7abc1))
(br 101
(br 105
(pk 6 14 0x45db45030fb4866924541b848a1f5b22db529a1cd13ad7cc3e121b5e42cab20d2ebb8619b)
(br 113
(pk 8 23 0x7095cb3b315c2da97097ca65b0e9b2834a074341997c329360a39f4570795993cb3e2688afba239b3617997c4ebea0230899dec41e8c110351f9b6461729b2d5bdccac6a7a3823e108347a1375075db9b27be816288cabb7d37de7c338a430cba97a065d497e0a3aa787e808ae32e24d2e96dbada39a5f06e912a10f40ef283899886ccda53d06eb4053e3ff47ae0aff61f886d1bff9ff28a1dacf73597686eb28f520d7150e91bb0e06e5f53cecd3426bb85be418a70a1bac5777)
(br 169
(pk 6 15 0x666068c2b0b8784be30b44338a8dcce9b2b8d5a9eeb47453296127c230a9fd0c15c7e51a1b189dd70aed7197e88bcaeb3a11425777)
(br 115
(pk 6 25 0x65be10ccf4227f2f9098542b9333682bd0cb7225f63156358ae3f0376716d098db7122de13345c242fb548b133755a4f0cc162dec848bf44b746717dd6e56bceeb308a893f95ec2bb)
(pk 9 29 0x30c26514597c7fe23b0bb494785d6673fe20f84d70e195891b7ff0aed66db0863fffccccd61b37b9caee31dd615ed917cc4d996c5faab0ae4fbb8de8250c8b14f59030eb01b1eb212194c4b594f6b2885c3f10e8daf632e94f8aa108cfed5927ad8fe6505ddd078459ee9c4be572edac86287653e3285806a12029f35b754c453282de6c349ef750db5910bec72dba84be0195cff22e12de88f713eeed2fa19adaecb4522cff360bfc2d636ffe127f344eaedd607a1df42fc2d6b6a328b3ffd66444cc5b6d366893666def0717c17d8e32a84d6bb4791244c279db53bb942a82d26d1be32a08791ad1da4a135b4f111c2c6b53689df8407d125b4da0e84ce1219b46533a44b09899b1a2bcceed97bbd26cf52793e6b7ecf2c31446560136824374e193d1ca2128ec6f8ba85a61c6b531fd9c758ae67405f546798580d6d4a671c26a74759b4a0ac3eefb53ff179a15f18ff95dba6b619b451194124cc70849eb7457585dda91dd174434f30f3b0b185e6cae2cee253e5f3ddfc04df493de70e13a2a0190e57e68572894e5b63dd2cd3722d86e10a2db7b)))))
(br 140
(pk 8 27 0x2efe01a99b0cdfc51124265b59b1fb9ee3f1d9ff8a7120847bde8461effc91c70e45f0706fa13d5998ee108da99b054d0cd909a2bbddce69ee9bf30fd0720bba2844513f8477b153a24db8b590ea3a51cb86d3228fcef09089eb44766bab8439b7d01b946ba33841722b307f4a7dc606af9fd57d711d7752a0ab29104bccbee54ba9e033fa1c163d329af4761b3966c645ee6bbaf63bd29fc0fd6cca9e2dbd62cc7572cc1245ecf1477048a26f0d30e9bd66a56ebfe9b193b2cd8c76aba3927b1a2c114b158d576e88c53ffe4d5184604c56ba7)
(br 180
(pk 7 23 0xb0b9ac2a32807df265f0bb656130f2a4456981995e64723793d8c0d29bbf100da27a5f1942b072ca699946befbb1a54c3dc982c2e4d8708eb285af67743b380670b5b64e5939106547b31de0aaecd5c6e8ebbeaec691e2838a2b29ac652ede865675ee5c4306826940d08cf54ad121aca0933957f335cd92e9bd7)
(pk 9 26 0xc7075db8de80b5e4491075146f4048691683acaeddaf361180c4323ac2776b895ca0d6cb691537a26ba6dac037a1ba870b9ac7ec6b291e6df5e77b084c6d4306a3a266c75ec8bf65e62a7b9a5eec66bcc977eb0cbb7708c32d6b2b442a7e92d37ae1901ff422dd6caca0e8c77ad735c5e5d9eed7fa333ddae7f21cfea6b2b5ec32db4c9b7b38ac20eaf64d36b64c720c2335825a2b2c500c77e121dfdb243f29ada27dd78e8f78717f5da277618c86701ab8fe0afab83522d010599db283846171fe4cca699c69d07088da1287253cccb3341c6165783c2a35ed8da9a3d1942ed482d6566683a4f9700f4431db52722718bca7a2c6b0e82a3d6dbd9c57b3d72c7432d98c7069ac8e0b1957c2fd383aabaef740e8c7bda4c4a0380f343591d38eacd6db29fba065302f3086f11634041e1bd7c1d3940bc0f5de1e3da1145a277ef16153c510af125cca6d20c2329e037a176a403dd2cace6a60238e909095ac289178b74eea13683bde55cbe4d5982dc2a30ba475f1604680994ba6b613156cabfe9b04807ae018a94e5143af63277a5)))))
(br 106
(br 191
(br 105
(pk 8 26 0x8a01ac2236c59aae4625ad89a23627c4fb5c57b8c307ae8b77987e4b345b4bdfe9e607874f32dc5f8b078866b58d7c441bce0974230a371d4dc8e9acba0fd30caa571c6a345a95de7a83b48465d7b90677c61acba2e81807ee3be349f1528a8ef7f41d4ac58164237b927bbd52c343594046dad04e641352a99a8b66b4a5cf661a5917ca9fa15e5d1c9f56defae1ac968239c53178d2790d4cda5e64e4059abe9773c909b51475a62518bf3e241e4648d3ed96335580e9f8f3668474a31c1da54afe41113dc736327cd569fb0c2283847de3ddc762de884d8fd6475de19c3c1e0677a7c36eb284466c047a3e336af19ae38cdf30cd59716db0fbe49b4a77135b28bd6758443e03404b6a5e27d48cef8cc7c6c7ba024f9e3847e8fe378ec1e79b59b67b3ae956587)
(br 113
(pk 7 18 0x6582fa2b0ce639979ad16d9e8f4654f86562facee29fc262c2c6dd065b4baf22cd0622a2cd97736f5c77932706513b334bc10fca527cf7adb62dddcab19d4f7d9e88c62cda56061ec8e62c9dd6533436b0ac6513a09ff770458e6b62c2a936bf9f3884e8733c15164399d4f0fd45cb84f2db2cfe40641f77d06ddf67726b5e9)
(pk 9 28 0x223297b5f6d94f08935cf38b31c3e6b6362f8f333a3a0a5d6dccabdb9e493c65a2cc480ec14f8bf26436bc88c6eb4107a13246da209e63379a87635f0f865a5790d1cee6b5b74bb6c432666de248de85b91ec2625ae435b7b30419956eeb3bb6dae7a6b96ebf0706dc83ac3a56c104cabe7f63603509af9aa57adb8c2433d36b0d8d262a59f1334833280d3288cee71cd643319ad3e33454c3696d316220234f6681acf1d1ae1c872adae7bffc19f0cb286e2c2a8892005c51c55b4a44b687824111c07145b28896da081a3affa1e4cc59c59a82b53173f10c83a4d68753ce3b669bb865c6144d6a669f3dd674205a846793da2b66305b5643e121e4c66ebfc8a24cef90d4998be26b417bbd00f1ec073f9acf493774cf226687e2355e308cd3424d41ca7432f183d7de3d0458cdf68b5ed21af8b1687de48c1cce639557e621ace893af1b246f634e372610fbd6ce6927debe71a2c09fe11bf335169379a3a89259bed283c3893709b787deeb36accbef94075c9c01b89adf52665509bed72188635d0cee80e2c8ee2f9439ac6ba2c9c13e878b41c8e0d3d31680b34c6f2bc55f584fb35f5c223a5)))
(pk 9 25 0x18df7815ef50a02a2cccc0e44435161fa7ceffb505542308479a62c84c228391b245df2786def2661b7be29057dd66367797d8da4854d78b4380cef4101fc8d65f1f9e64948e2fac778aa1c83f2b742970b97c56ef2d899b443e1f80db66be23cdb26d2dacd998f6c58aa37d7893f9405a896ac5c517dde82d59dd3e5992522116da2ca2cb65f93f48ead7bad16ca1fd429377b1b08c8b8b1680dcc798cc070bfd675f980d261187e29df86451110f8475f17f03a9f007157321c11075bbac8abe75f79dc3fa45b2e98b3af89c77c93ecd405deb980cef8d82b669afb2a3a1c5b18607efd7ab8f4827ab70f9fc23a5118ac155ed4517b6daf316b54052e4f966d155e8b023675f0b515c149a5d65a534d4b7379823107011f8564fe3627db7f2338460645e241cbeb98d32304c5bf973ab957472cfcc5f4263d41ef2ccbef3411840765783a451191e946ca2f0ea7fac4fb1627d06a508db6921fd580b22dc1a231c3228e037345c5f01bf786238b87e1f455291788f6d665))
(br 105
(pk 6 18 0xd1778b45bb91d37048a5728b0331b5169b3350625eac645f5b1c59a27fecee5b4d94c3ed63ccbee26b8ba4f33d1ddae94412f96c56e179a999eb16331648eec35d17c46637ae87)
(br 140
(pk 8 23 0x6b88be3aa74136a1189d546ece9ed113aa8d9fdae8708df6d47ac2e31dcace5a8676c7cc3cd93e0cf98f694febd9d7053f6ebe48b8b6d8de6d0fb94b5d37114f639ae76be30f8828d3e441fc1c28d28c3fb73dfacb507fae5d68becf711917567bc133ebc50ebd4a52c1c2757ca53b6e8676c9152a7c6113e71fe4e3044f8a2d769bcc612385d3692db08da2399754f6b03019f9d0ae68b27f770c9e8769b91219b5f219b997dcd10f4617c66d13d48ecd73a53568a6529fc49fa95cad931c24d59a3146f5cc6609abd7146acacc83a56e8deaab08a892942573027dda5c4a22f346f70fc657db6c9f3ba1ca39bce83321a9e9b04974a3f71943ee2d1470764139127d04f514862b0ff0cb093ee2bd9b57341d045f1b)
(pk 9 27 0x2e65f00c5f3348a072219a7c33afc93e50d4e3347e056095f5edae155cdb60233abef4b9f59a78973326367710d99e945146d4e5aaf691b65730bf869fb31f687144768383abd9adcd159c57d017ca2e90a373b09223b5168e28e856c6b2fa4567e6a5136ea7b87856d422e68568d448ae285c8e15b3907fb28f16ce915d452c5d78cd1598dd2848c5ba824d6430193e230683b57a83af2d17527c065f53c41e18eacd35bf841c9e0908cf48fee34695ee0906bec8e119d8860d5cc2a5f6749f335e6112d54ef0f0480dc483a45f7f41c8ef9289791db5e0cd1c50194aa2cbe08cae087a65054ee2f91560369289a227e8daf01eac4fb5c932832e2f3e0dc4cc2335a09fc56ee8707f0749ea2e6c9243cd99a5e5dc5f55e1572c0486405e8f69cbd8f87b0e1d2028301fb36ce3a59bcc9f118f47f08e4517a02b095149eb2cdf63f8fc3fa2799cd0cdcba66d41df2db6194c06b0a2f2a2641fd7dd))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1.result
