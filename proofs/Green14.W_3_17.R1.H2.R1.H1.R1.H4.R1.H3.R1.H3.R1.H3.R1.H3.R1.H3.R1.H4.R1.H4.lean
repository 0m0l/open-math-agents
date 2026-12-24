import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4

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

private def cellTable : Nat := 0x4000d2001e3000283e2f81f27be001b27b9ed8002b9ec7ae000ee7a9e980039c001a2001ac799e53cef21e878e0010b000cd80024c003860003d000fd8000cc0001200007001113b2ec1da75e00220759d53b6ea40007ce9ba4771d13bae81de73cefb9c781cd3c2e6400186001c10004c392e41ca71e000b4719c5396e21e270e0015d0005c800241c06fce0b7d00032800751bc6ee0016c6e9b9800459b86dcdeb6d0009c80019c003a0d9b65000ef800759b06bcd8b5c6d1ad800681ac6ae000c06a9a980034c0024a00096699a534ed21a868cdab44709a18006f4001f0cfb3d0009b33ace40019e0010d001098008399865e0001f0000b32aca19664e0002c649918000e19063e001fc6398d8001518c62cccb15000a1312c419a61ccdb0d000bb8006618460e000b66098180011400360bfafd000d72fabe400220bdaf5000ce800651785dcbcaec6017530aba40017a001865c9718006ec000ee001e9000e92dab616e5acb7ad5000a32d2b417059e0015f0004d8003296458cb2ac4599612e6b01a057e00135000502baae40032cadab5000748003c95855cacaad000dc80010c0001a00227000012a2a815253e000110000029aa614e52e0021c529498008140040ca3a8c521452a6a24000b0a1a845514180073c000ae000524f93d8007c13c4ec9fa7450139800351384de001650007b26a9a1364ccaaa65000c1800311304be001710005325a9640031495a544b92980052c0029893a4d000388008440009c91a45000ed2429012447e001be4791d800124003d48da350002f2328c4000fc8ba2c471158005b91444c92a244a111262884001e20017b000d421a8610e42e0017d000b180072c000b883a0c421052128210a40e000e50002380080c000747f9fd0000a1fa7e1003ee001ec3e8f9800824003b07b9ed000318000c0f43cc7a9e43e0f18001a8f03bc809dd0008c1da764000da000943a8e9800290e839c759cc408e580022c00150719c50009e1c2704002ac6f9bd00039800130dc36e0003700116800068d835e00216358d580009c00044699a4350d11b26840042a00024338cd19e660da32e0006e328c9800220c831e00132318c58003f40015461985000d318260400302001c42f8bd8006a8bc2ec5f974310b91ba5c0e42dc8796c578b58005ac002920018e2c8b11665840011a0011e2b8ad800598ac2ac57955000c4800630a829e00174298a580048c000f2000ed000fa8008640000a0021f0010d13a4e4000144d935001141324c09e25c4f92d000ff12a4a4003de0004a24891126480a023c5091c2888d8004688c22c5191429089152444002d2000c90003e8002e88420c42904218818002cc0027c3f8fd000d28005e07c1ec3e8f4200798002fc0033e0008f00014800070741ce000401c871800208701be00019001060da364003ec358d5000f30d23406e19c3a8cc1d8650ee32400392001c70002d0c23006217e001b7000f20ba2e05e16e000a2168598001ec0025c2b8ad000580aa2a05814c318a41e05110e284002fe00087000f0800774000c0258941304909a244001982388c138458005840013a001410003a8000d40005e0002a0f83d8007c83c0ec1f875000fc800894000401b86d00009800038340cc1a86500100062184004141785c0e02d072160400ac20854108290861404409e000db000c204a124002b6000c7000d10421002207c1183c0981d80043c0039a00081000da0320c01a05e00190058150360a400326000e2048118005c81003c0981d0007d8005540013c058140300980054c001bc0380c0200501a0201c00c278042d001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x1000000000010000300000800000000000000000000000000, 0x80210042169425c04210000000000000000000000000000) ∧
    ClosedState 279 (0x10000300000800000000000000000000000000, 0x1080210042169421c04210000000000000000000000000000) ∧
    ClosedState 279 (0x10000010000300000002000000000000000000000000, 0x42169421c04210800000000000000000000000000) :=
⟨(br 126
(br 173
(br 141
(br 163
(pk 7 25 0xb75b25d44458e4d614e67ed46378cb6a9c279670edcf3f86576148c894b507863cb22c522db1f5019b5c95667dd47cc79f57f99f59b724b8f4ae4f0666196b0b9d6a3928c79e652393bf2d748f29bb16e0795ccba5a68f05d87cd2ab341071d4cecbcfacccfab9864b96d6fd3)
(pk 9 27 0x3ccfeeb1759476bab303ca5d319f2a4bbec2bccf633ee474dde8dab0392cf4a27f2d4eff34d4567b74ccadf03873e1e07bc8e33b67edc67ef42f2c152eab8ce1562c78f2fd3e816c597488b4cbef05d0f292bd36313f4dcf4373a67ccb289fc768c1623df05cce57316fbd4ef1f417e68f5bd760b99feb74d856e512b267cec3d310996e0cf2cebbe228c97630c675656f843a638275b0acd76b289751f7cc972066782e3d5985a6c0e3112d762ddf186762dbd87692b38538cffdfb46f8ea11ae1b2e11736eb038578676eb2d6ed9f3dacc4cf66ccf18ad4338aad96453967f861cb0c6765c3d0234edb633fe7bc3ca77f38873d04ad484a7d3703b0acf873c894f622e242df5b3f872c312232b3f6627c3d5b614a2cc644a65d628882616df25df4aeebd30f56a075b631258c3f37f87a4bbead7c81eb2cceb7e6371e7ce086735a558444c689bd5d8f40e9b188cbf530f4d8b0cff982da7cb2d2911445ade34dbafc36a9c3ca0a765de81244af1e797d50564c6b5b72f))
(br 135
(br 153
(pk 8 26 0x164b44baf8ebbcd71db206fbacc176ac5bfa6959ed2cc17c45091f776acce3d20214e07cb0f8c42c8e687ab98efbaecf665c6262b2fcf25c451141665cd77a05acb2d2c6794ea5471ecc48fa25779e3a70efc05db5b4b770b2514b3151712c4bd952d5966f4edca6b8743aa55e59ef820b4c52be31f27779e22675fb86c5831059fdab79e670facbcc1ff36da2ed5de57c1598b3415af320687bcba54c581de787fb4b5dd3dc39ffd7e5ea55e4cee745cef6bed1894fc132d49db1c173b9da21d9cd32ca1d2a167f94f94a78694e67770068cc885366391cc42d0bcb77a5b564133824f63aaf2f)
(br 155
(pk 9 25 0xbab64b0fcbe574dad112898d649bed3aa6e9f2d70977ce1176a9f73a5ce744f9f052a2d84adb0498e47a097f5715faa5f28aed5f1d5b62d99c716afab9111e9afdee191acc16cb187b4ae34fe7b2c3af0e58ffef79e8a77baab88b629a70b3d3b64a34c1ec3c9bef4679eeb799f6314235a73163aea0b2d49694447dedb234abaab92d2b8d377888a8c632e3dcb2316653de2b9470f528c72a798a8136b3623d38c427b1e132c8da7fb889842ebe38618b0eb5753b624c37fe74f4f07482ab33489f4652e9ccb4df6889d7bc23159aa0b74c62cedb3918bbff21fa200be3e43ede779cfa470c7d6c7fda896633bd1b443ea567166ff38d5c315aa7fbbc87d987dba5b3976890ec63fc6f1ffbaf38dbab35715c883e27d3117ef3bc2e4dc3c74efb30484f84d2c2a0b25f397f3cf3c89df66ef7c1cda70ff483f4b593cdaf0f9ae2d34cd226b516c12912d3776e98d3d8aea67220988e89d4455c5a043d693a69676abb9c836a31bfc4b9b2dbd518dae338d35bde21c05c30f854a5d529dd30483f96b2310b2f)
(br 105
(pk 5 14 0x5ff9e24d6b295eb377ba98d6f477392e464139)
(br 87
(pk 7 29 0x1dedd633ef663df581f6345c9327c030a7007d43d94e1ea544426b52bd6671625e6c6311755aacdcb9de173a82e5a1f4661303cfe4bad4466a5dbbe1e17d8a58b7e5db861ee10a8bb635faffc84ad39bebf619fda5d5ed3671c33a2dfa2d4b18a941ff3cf3fc9e7c7)
(br 165
(br 114
(pk 8 22 0x1da3d819a1ff702c539196fdf6677b0c0ce6c38c8b6eeb070be544b1131019c3e396cdf356dd7e2a116fc0f43b2b5437f38c6eaefb789ebf9a9d5deca0927a17d6e5f17e2bdb7eb27aeb476f96d7ad5a6ca49b40cb2621986fe7792d1f044bc968eed1316d6f178111417ad899c78403dc642524c4f845d5669e38c9f842f94e43c242f6b2ce6cebc0fdf0bdce9b38efc71a4b9427d6c5b1304655d50f236530cffc35e2662188e3ea2a73f7e9)
(pk 9 33 0x1165f96dceeb1ee4bda079740e39e1e8c92afc242f65c2307e91a64665263f20574ad57ee33c81f84b509bdb8d369f33f8524ddab23d2824740f69de4790468545efd3752b0aafa333d11c7d44f31781f2f8d33f8880c2987bda63b5360ccbde303ceb09112c940cfc90f112cda3d2756190f7685eb7e634cb6ceb0f0674a471e8d7da878bd36179817c61cbe7add0a745c2692226fcc8dbebd1f0bc1bf49ebad1de3056dd85112be2669c2dd34da87c1c2f7687d7a49a5f31a1f767f1f752634a8248d66572e78790ff217cddfa7814e5b5bf7c8adc9b997d94cbda7f00daa4bf1c0e05de77bb5664250bb68b8c493b6ccb9370f5bd64c75f11deae292ca43f6ad7fe22019abf25d3b42cf204f22a3daffaceb2594c707f84f28e7434def688bab297384c1377b478ccb3ef073facd262025d6f72f8897ad))
(pk 9 31 0xdf1a766b403a599c899efad5966380fda0e79beb43f314edca16f69d3b42d8c5ae69bd15f5652b56e0fbb5ab223877e0f7b6cadec638c9bed03984a42568ab9116101595bfa8162281aed857692e245b4a94ef3cdc5f8c5bab75b4e5b18912173c8625e33e256ed2c2f3d8c633d19cc61faf5dab5b20560bf3679e742965cd7c16df53e9b79e34dda3a3d3145a9b8e43912cfd42f57c121c110f562d913e82f9783f2a34cb7cbe05898d25eb434edb33d4ac607b742afa0bacc13d30b4af259f74ab31a69b18bc8f40f1133915e619c077c4c04ad5999ebeb524c72eb4775412dae879ec705669b0c54babe5ae9af4bd137521efdd6f1b9dfc1eddacc65ce5e62b88a95d6f33d83f7ab48907ddb6da5397a36c5b34d7eb76707ed4d6e72dbb7829c174a703a0d90bcb6ea6b03b4b28d303daae759966dfd337d7461a5827bc5a1cdba3))))))
(br 139
(br 153
(pk 7 23 0x59d9e5854cf6ac26f316c5c14e45f4b652312bcbf8200d62c72f7c9f5fe0b82dd98e59912cdd88b9665bedf865a8391c0665ad07ebffb82bcb872fc4462ed092ed8b32d94ec0b339ac5bfb8c43163f9a59f75e88e96b4626ba09fe0425910118665c1745c81aecb477b4b31cb329c3e6b94bb95f599dc9602b7b2fbc37)
(br 174
(pk 9 28 0x62c9f45a456eb1e8ebcb288b4efc300d361dccf2e4de1e885db796319ef4cb8630ba4fbc3d125cde1b2e87867de1fd09c03232f29c65c0633c234673a0db9b09dbc3f2b7a7c3cb1baad5e694e39e6f0c9d6ef609e9f8be4f0de6274be49b267ddb624a5d1cfcb34ad4c64972c1c5a3b35cae7d9fed13a6ee04dd32794c35b96d7e1eb1a2ed11125caefa75f273a5c8eddce98d4eb04772253ed6eb3271dc8be5da8eebf5dbfcb7071d3cbc36f37c572e9b0d36d2df59bf0cb4bb07de1ad56da584e41b7abc9b00665bacd9e92efad21ebeda21963ec665f53a65b70f76233c7be653e39853926d8ac9f61ebbd99977e0a73b865c53a2e1f99eeb0e7e5add7ece26cf4f68979e13087afb070f4b3774b1beeeba03de829de6c24bf28261039e3025a7f975baf2b730f4de64fda5f80b2b49fee75d9bbd33ead45b67c9cf3ea316f30427b71750fd32fd2e13d993c3759d64f963e3af2c4e77158b6273b8ac7566cf8161112d7cb7c39e823bb1629c7765967f5d622897901fc31dcb3cb25b466c7fad41cd3)
(br 165
(br 163
(pk 6 20 0x8eb33b409ec3e228b8fb3ec2d20fc735912beeb52d29b24765c4b59ae8e43d3a16d2d6a5d27b9ccbb49860e7c75da2e1f7d87bab07edc5be65932e01b31df5)
(pk 9 29 0x3adbe61287c45a240439e772ea39d76a5b34d7e7b57c7a42505a5481a9f4b2945c4b5a3900be1f758cf7ab709bc7053b2e169afbd7b1489b989667ddaf1c854f435937299b43c57d2c7a151971facce5c3745d0f759ec5bb21ecdba60f5365a879372db0b759973dac87f93326bf2d80be953981def87e5b4db3897d9fc7948e3dea26cf416527d87a96eb07c096af5943f33d8c7b231988e1b855e6b559ba687a2e5aeb7523de8975c91e6c8cd970f4ec92db937039c6cba5ab2554f87e3ce6d2cb6ecd32b23627aea8b9869be99764ddfa0626d3c61cc89f3b1af5674d9ebd26408316cc45b133dab5a011da1d760e03a6cb5ab5b21e7d82c0576392581dba5b0e8e736ae52352a5ac63cd3795d4e191290f3b1cb0afc1afef256ac45f6494e93684a5fee7b0a6ed3450b7ee89158585a997d83829c0f1c0722dbe9ed0271c099e76665bb9b6ad8409b27d98edb44826165db2aeafc0f899d89b0f92c6fb31663e265b0218c7cfb6ea2eb2ed25bda6bf10f9bcaf316980b091d25988ea4b0fb568bb4e23666ac4d9e5b6a9d2faeff0cb2474b4c93c45fc3b50c604ba5d98c442dd3611d838497f0dd566b55fbcc2c8e0e4ce5d39f))
(pk 7 24 0xcb67a6098f80ade27c4862bec76293177e59eb14e8b1bcd6a2957994e45274699b2e8e47476ce2ce1e70e88a0631704271b89724e1706e3a24ecd981bdf8c7d3098ec63d23a39473bbcdcf0f))))
(br 136
(pk 8 30 0x107a99d05f1cadb76bac3e63d43732e1cda746b6c39e9768724f63776167cfe7b9b7917e3eea23c7cec76c77b5136ee6231efb3e75f452ea4e138a58c8c88f3e6c8c05855cb3e8ccf63b9d76badb17d1145c4e123871cebab09d7eb5578443f795f863368257bea3b09486e964d8c6ef6402dd74dce576fadce5c12bf6146622facfa3d9834f36ee62c176b92ccecf9ed663adf466fad5ad16948092caf47410b0ee18d2b3e4696019ae2bd9cff116e80b096cf61f76ac86e1df9ef22c82d6f2dafd17279ae1f79eed3b55f043759c714fd6ac1ba39d43055d5cedd5a9451e7f4174ca5e41f5afc31c81da45138674398730a5b2a6dbe22b3ef)
(br 143
(br 165
(pk 8 24 0x4c930fbff96bb427014487d7ab6ca5baf7cc79eb71cc9d5f75b556f6518cbe33c72dc677f9b2dc3f6577bffa6a02864d1639badda046a5f3ba3fa60f968ed8f9f697c12892724d1efc354e2252e5336d64a597a6311aca7cf2f4dd9b7199b99b1de6bcd162db3271cf04e5be9db80e8f6ae3e7c4ddb91a1d8575c3c59ef5e824b552caed4d9863d2c986b35bdda87af594378f760045db795e94b8679eeaf2b27a5af799f8f26c269e33fd536b227ddf0f0086e4602f827b92d03e2697cc311e996a5bdf697cc0be26395b14b3f1d6e1cfdf)
(pk 8 33 0x2777ef1e9dfda87abe0ffd3cd5e5214eb529d177d3bc8bcbb52f9deaf57e0867777f14aeeb357caf75b4efa7f2b88fe190ffb81dab029ddca4b50f78c440e38c7ec87683361384fded594b4e0996c1466c28b28fac7afa0482eb3107ca5e343cb487cbe27caeafc78766e88acc3b9b03bafbdf52c392d7bedc9b750fd649b8235d696dab1e8dc292d4dacceace5b6e7abe313b3a8dcca9613b5c5b2d7f00f8c1bdba67721dd5fa623779de39ed5a331e9df0445e347a1eeb7d01df16536ea76657fbc66bbe89c45d33a76e1dc79ffcf16a7d91efbad0f43926afb5657be827e79489eecf3cbbb301f9495e1f2be509f9fd4efb5038c5e73e07e40ecc672cd1ad4a94de8f3d0fcf96d6a22525a393fc7096bd4657410b))
(br 163
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 169
(pk 5 16 0x9ba5ea8be79f62876ceb28eee4dad5b809ec75f57af20b)
(br 181
(pk 1 0 0x3cf)
(br 164
(pk 4 11 0xa90abacb5ef3192d663a62c0e09)
(br 111
(pk 7 24 0x1d5dd3697db913e3167cb68cd1c16d58f5def2af96acd6a465a96b4f96cb49b520181f8f1ed514858b5f7c290f1f8e33b0491fab07a26e5bdf78d32b52d2979eef3a423472ee09919a305bbd6677e9e599f79e7182e633fc72e9a9f58a0959bbcae96474361)
(br 191
(pk 6 23 0x7eb5df2953eb154a07babcc766b9ab9b3188c0f3d117790fed21e161ebb51c0ef318a6de79d05c32d98e8657f098b)
(br 174
(pk 7 24 0x52adb0c67691e55bebed124a22c3cc5df8251ade425689e96db9da239e30c5b36b60f9be29d29c8d656f04abbbad4137be31b2c7cf461e52dbb8e72dcdcbe0f72ed5a48b67cbf10316f87ad63cd732d3c8ddcec1cf5d9bf7e8965697f8697f88b3d65c1ec963317e3e3b1cb4db87aa5d58c59b1a54b32d0c0eeb)
(br 97
(pk 4 13 0x43c12523b96b3752598b11617998ccbbf)
(br 185
(pk 5 19 0xd3adb76a2ed11caed64b4c67fb2c16b56ad199ec0eb323)
(br 53
(pk 6 24 0x73cf3dbec5afe1e52b297cb48ceb1b1eb04a5f464529197cf233b18d29becb9631bad970ec8b25acd6a1ae70f7dfe43c2ddd6e230fc66357beb2d31cebc24743)
(br 180
(pk 7 19 0x7a0de9439ef3d94a53afb87acb90feb00cff3166714879f6e939efc9b4f0f7a6e7e99c34dbcdb96ea5f1160f3cf2974bfc4defa906e5be3cee1e0c55109ba6eb7989b8794b971cb9d851bf516b31b9e983d6a3e1d863be16ee054f4f6571cadc171599776ac53160b46ca67df8cc0de1eb52da5536ed58ab23d3b94b56578e595f94437466afe1)
(pk 9 29 0xdd23062d281eae4f4631cf299b24a74c59e79d662c9f4b7757d656ab701e3d8e478cdab12514a7315776c44d8de3896a45365173181549565b176a54f518679b25b298c1319b57962357acc3d11cae47c541546b76ef9ef357c1ea31e67a673d94873e94773ac2b72b98f362b93d6905dd65be46b62953b34afcd31ec87b19937da3b87e07e6c630fcd697d65a5dca7c3ff3291df623bb498e540e7a4da063ccf59e71cd87a3e91a1fb628ba548199e990a707fbee9ac81de7f687dcf51f3695460a9a66fac6326e381f8aef87b6595da524d8499c7719e58956c4f5d667873d950e72e97c9e4df68ed1d5c078a7dce6b0fd0e7a468cc4df2cdf8e03dcbb6ddd62d92b96b9973167fd9859d7eca1b562ccc63a65de7b9caecadf06ece8cc5b0badda8eaf8783f290490caf25873d9476eb31887d2bb936c59bfda473a7fad17eed33854173d473165a40ccf5ab4acdab21a333b52caf0b))))))))))))))))))
(br 166
(br 143
(br 116
(pk 7 28 0x6f8bdf4fe91a31116c505128f13a95e8a49f2f518a55c720ba6a1f8270c82d3ef37d692609e6d8c51e559140f7976ebee6bc0e29b5745a197e1a256796bd4dac87e0bb2bbde7e7c65efb3fd3)
(br 119
(pk 7 26 0xb5292d5063ee564736a894339697c059f2be6cb4cf8b773c4137d96aae220b8e39f457ec5a1b89c2b773bc31896ae5adc54e133bdf6ddcbcf8dca781cff1a6b707ad88cc33b8ee2de5a7f4ccf88bc44270d1d656eb503dac10ad87dad93f88e4375930cef775b9c61c0f49822b2ee7624c4f9de72d574c358f)
(pk 9 32 0x1059f33f05f45e537449cb9b9fd793262bcba195b16f7957960704dc66c4a4abf19e7bc6ae09d99fe1b827d4619c697d663d17be994ca5e078e3cf2f450dc3cbe53152fba8c4ab2978ca2d67967593e75e16ce3cfa389fcb30ccf94a79fe5704e1ccb075e9df8f4c7733f9735118b7964d609c8ab00e7ce33fc9e5759997640ef3c8da21b83403d4451c9cca5b0bcf1e7e3b0a07068d32251376e40996f2956516f1281f2c84412377bc86e229938d1d69ba0491bbcb73e67c4d32ca657d9cb88e25679603866213a6ae9a99673be578b582cf96a67f2bb4b6df099be19acc372d6c81f961172caf1cd5393884228157208337582ccee99195e27c837a771e95cb64fe267e39c52667c88e5acb574c39578f118e4eae5d2f88ef4770b3fd328cc71bbc0677ad97b5f3bd7ace75222d08a3595a95e31b31196647f6f3cef27039d7e91e370e56a1a760f5de8241ba8a564cb67cc504a6c97fabb41739777f133b44ae516b31679627cb349c7294568c0272ecc624453e7f4ce37ab50dc4e39b7)))
(br 139
(br 155
(pk 9 27 0x659961cfcbf6019065a439582507b46794e41312cd9816e2139b0245483e7803049e96744432cf6c70823fed47ea521ba9fd398c2a1b82b62f62399fee228b0dcab3d5e94acc97c1364671ab499638761ba1855e58c4cbbb4568f5f23cffc291f44ebe41c7f67fc06ed59e58832658a7593fc5b430b006188ed7a09435b4a69c75df1160b97e3bf3c5782fd29d5ff3fce9f1795d985d239fa6ab38d91ff1ffcb0b57c8621a9fb30acf3c071c315a65822e080d5f69d05f6f90da576f2831950ef489856ae774c23e32b9970e0fcb622630995f740485e93fcbff215d9698b2cd7c2979aecb42da50cbbf2f3d1caf8dda24e7ec04b7e227ca3e786e9b08ce76e252e591ec2676abfeb6ccb8b3960465392972d664594e1064744419e8cb29dbf1cca73f4eec34c47484fd89d34987e8f1d9a50316ed4c3ce74cc516e6a75e7232a06396b14f910b9d7dd8a702e15e599683ed054a4f3dd9b0f44201a3945b0ad127ef)
(br 161
(pk 7 20 0x1d56ebf08f91eadb4d97e7332e3846c808cb217982e65dfbaa0da997767579938cbbf6332c47a61efdc3d528e4cb3b015d86a0b89dd38f1ad6e1a8067dacd62adb3fcf3a28f84bf233cb43a0a6d68bd11f30d)
(br 175
(pk 6 30 0x16a2738cce49b5566575c568a95e446c89e8621013ecc2df8c5e621dd84ccbea5ec14d95e392d79eef)
(pk 9 36 0xe2220cdff499947f964a85ac525c628d7da95c4f7dccfc41f989a6f4f1a9688a52a2bfa3394f93297ea6eec893157d3298f255c44c2253e6710af2e09a414f662b3ec830996c72b50d20bea06792902c885c3ec0f0412b368be8ace3e679215a0494a6297e6c26a457a21654a703bee01a1bc84dba05becb5e7158c4bf2dad011d862f9a3dd3fd8526b4a96c8a3bb262d250132f496adde43b06f99381cf489d2fb2addf56db8acf2d62a0af493798c426fdbc96e10a5e2b37989da286025650d7ed3a9472ca891dbccbdfa41914780b2304432eefcac431518b0a6d5ef3c255f6f6c2ce31cc72dd65014d85ae991bb5e9e4c4e35f20dfb440bb25790434cac3f40e5f6b396e9bdb270472dd34dbcf8f02d7e1ab0ac53395cc5adcff65688096834837932e6c6241b2fa5795b1845645215d29b72c4e10cd77ae26761f25ac11c5957efdba68fa533bca0b2c5537de1647f96f35abbda26758a1353e3105c7240d36592b790a95e83d465610b671f4cd676f1253cf0ca48cefc39d7d3638e6b645b4dfd30bec7259ea4ad9968b6cc5ef0ac137140978a5a31e1311ff15cb792bde6d13d))))
(br 135
(br 175
(pk 5 20 0x7edc67faf7cb55d3b26172d6db72a55dbbde7bac168f2d231fbb2eb05bbd6d9691)
(br 182
(pk 5 20 0x5ea196855a27dc3ff2fb7a07af816cbaccafa347bacface311e98c12e7754dbcf)
(br 155
(pk 8 26 0x15f07b2cb531e116de863a701fe54a2da1835577696a15ef3c7651e35b9d65d4869732eec57e9c1111daefc2759850764b45c588d7cef4603dd61cf1a6ed529fe0b86a577957e6c516ce5a2a03d1873c36cc32ba94c6d3af4a405d47c99dda11b39110ec8353efbc2331e99f71133acbb57fed3a27a8ea0f19e1ddaef2bace183a43d75888590446ed27dde090988d0ae97798b6eb9c72635d9157c20c8bce59dfa21c67fe977a184382ea9b5e8985a8617be74c39ef7535b0aed364379ac82c7ab555871e5825aad11c5438d36149747ba60b15f081)
(pk 8 34 0x41911c59c6e980aec67fcd8a0199f72e6180b095fae5f76e976ce8f74e0b4423f6f441f329c0dbc3a73e9cced073eb2e090fd94a196deef8cfd6f6cc223661fb7f28a557edf4316caec2091ac3f22827ed3d7ac2813d7a47f2d9caed666347ba764093c9fd4bf5d6a7c4f61758fd0474e0d727dbcc536a137ec69fedb63ed6accf22b96219961fa0bf662cfff93fc39ea559825d61547989650413d4f2fb36197670a6cff47accc5825fb05b454afa7f05caebf2d33854f46ef97533f78ce226d4a8ce834a7038c536ea0b75b4562bebbd663154f8f5a71cccb808242a8c2db3beed1478f5d7cf))))
(br 156
(pk 6 24 0x1e7a71cd3a32298c839619e0d282a7a0adda6ab30fc150909f9b147a94ff6843d2453ed7649b2c3f29558ae05dcfecf89df584af)
(br 111
(pk 5 22 0x15f654785486b37eca5d303b0bea395e1dd0ecb3eef3ed765b5e86e23cb)
(br 141
(pk 7 26 0x1375b3b4e875bf33f88a6c52c3045bef26ae324c63e99ac7f118f7397a9ab4e39854818c544a6de313a082ef6ce47e1e7c174dbc682e9e502c8cf4673a64e3708a087ecf91584730dc4e3b654dda845b105b4e0dc56095ac2e982e3db33ccc438d4bccd6e71c888c43982ca2b0fd66b504bbc2b9623ea751d748e49dd32d708c562b2a0d9)
(br 174
(pk 7 38 0x7dd3e15288e62b68a067f99ca6e9abea0a46b623efa9a639af05dbab261948bd7dbaad80e7a6943f6ebbaf7a6655b9fe8e55986dd289cbacddbb3742b365bbe071dca59452d6eb2d5db2c0eb2863d6179ad4fe27)
(pk 9 34 0x23862ee4fac8374709b9cc59c7a4d212c194665ab148ea4763b8dd5389f4fb777c561123a5c8a3b69d6609658acb32d0b02fee670971f8defc2067fcfb1f92ea55a839e454f86e09f23ba88374713f2915d65bfb0a5e40798aeddccaa210e9c0e7b65647b57dc5918bb82ea7eb91e41e2a79cb16f6995f68cc1705e68628938cf3623d44ff316b7159974bef2bf466d3a9f58a2884b2ac92627ea37ca6eb4162229bb3ba6113cefa959689157eddab3460dc457582c2a03d6a1b82f48b36703f2cff2c82cff27ac553e6efdd0c47daee5f9dc9cb2a4777dbcd562d47466b15a71cc120b53e522b114d8ff471bbf647cb84312ac370abf91c3707e5297599fc4ef3614d96abc52f3612d0495e82cb2313fd10c4f9f05bfb74cfefabb04ffec2e479395e8c721f9cb82d62bcca58437756319c030560b455f294e6b34a9682da705cfeb205c4f8431fdbc9498caf0ddf4f40b11a09c66b0868df68eee55acc3728beaecc6e9b3e8fbd))))))))
(br 180
(br 161
(pk 8 20 0x5937c9d1cbc2f1f9a7d595f453a6971751d98b6c30085608588ff7185fce68a9f0af4ca6e163ab0fe6c33d9868afa574b4e2b4d9d3b20d4791a0b2d4c0b1a424f23f01532bd05be49b458a6f645f1a1cff1c7a4d10d2bcfb6c564ce0b8fffa49988538e77005f137390682efa272cd9b2c04935103e2f2c96f1f01e984d29eccb2172067f30cb607ecc3565a89d30d05609d1750e2f34f9473382e4623e9d5809b34985ed5a2869a9f7ce91fe91d461e0bce48936fa676acf3f2b157e0b129c9ce9fd64af2363)
(br 163
(br 141
(pk 7 22 0x358c2093d95fde7add7996cc2a67b5bc548ae730db92d95edd79528f24c6ad482f22cff04ba68f3d2962e67d8b6114944cf3fd2d3f23970572c2ce82ad2b257926eb952ded2f27194ccbe9be92aa228e17984f5257689feb7ba62f5b6302c3a527a61154a85c512554ecc02e0824589d75b0adde47bef10a1ed4b2cb5d)
(br 140
(pk 8 24 0x3488b62020b3392ef21dd104abefa1f09e1fbaf491274ffef47874619f6d16738fb748258abe5ba891e0fc2a74018fc29d7ffe489504f68ff18c557c20c7ea2b2a72c3fe19738263ef2d48ec5c3edde291fcb1487e58a1913cfb163173a64f2bad9d341967ad1eae4ff339d3098853520d0ce9f14e727986721116c68b72f968f0fca8ef3a8bbc996952c4e9ee2c5b3b006ffea47b4ad7c1389233c997fad114fcab56ae4890cc79a5fe6763174a6e314974b93dbc51d375e58060fcc5162c6b229f229953cd7c8cc5854ce093ffee0ea95bc3e0757c04ab209c967adf73fd2a1538cd2451e171c6ed18a40c7a82132dfbc75a46e2c4cdc593c456ddfce41527fabce9804e9dcafb3)
(pk 8 23 0x5ad95b98640c264752ba5b05c5d3ec54b2763df9afcaf61006c274eb770e974891ea223d5e2ef796c75f596e76ace5a4c619c7af2c670ded824628548187c3a22af98c167f8ff9ed5ffb88382677d5bd48a574afabc30d5ec8a477637d3fde4b36af332ce9743aaf3b2c85c0a703a1c725738cfff1abe578ff6705cf1f79e38643efa040fb3e74ab4be2118e1d64e18c5f39fe5768a39756e66db8fa63fc3b6a24ce5e6212bb0ba630f9e3c74ede4f5a90305d539756efa57bcc7b13b32f)))
(br 182
(pk 3 5 0x21e8eb373a0a3)
(br 190
(pk 9 30 0x56a558a95eb6c5dd4fb3e7b6ad5f77bc7daeeb71dad49e5617e7d2abff0fc3dcad58d8bba54feafad59f5bb4e12df1fc35538d2bf013f8ed6edf87b58ca5fc3c1303be7f3b487ef87ebfe204f7d1e1fa9c7f0d3880834bce8ae4bc031af7c1ffb9be1abff1cbd7d2e47247f6ad43f07e56c8e33b80ad43eb7b7c721f8ee5f360e9edda43cad2f87e6ae53a6dc6d51dc84fe13cbc75a7236fa3cff9f127de178f808e3b78b3b115bff88f2a1efc3a27d3cb0a9c760d32ef9d17e5b621621e2f3b9fe0d32f4ce5cea1cc5abe8cd656287e4385b560bc5c59776701ec3ce5ceb28e373ae2b3eb51087ec964589796b173a71e15ec4e293cb3b85e3f466b142fd589cf418bcafde3a674ffa95ab3161fb0b62575ff944ee4193bcee1ff59fe678e1ce8967e8463db22cf78bd95a76acc58f5be563900b56475f2b8eda20d7d05bcd74ef53)
(br 165
(br 141
(pk 8 29 0x3c8495f5215432515ffa094587edf2d88cae1e1cf2add37d296ac3f7590682df2db3e79ba6bb360a8f59e223e9fcf5ab0fd9f632ddf476225b2887ac667f7887bd82416e7027c8ad05ab11d2345da8d28cba3b410fd6b6427e9115924cd2d61fadee72db3e7f298920814e8fbce85d87876759f6928b972de0b3cc7ad59d77b62871178c1d0b47bebc622d8c87c490fe721e4243ec9e76ee9978741687e1)
(br 114
(pk 8 23 0x3154dff824df6b159e8a0cad8137ecf85f1c1582d59be7b09b4599e179e54f48ef364daebe83e4329b5d298cc2f05e10ee268ccf6c2ef47386d2a229a192db4b0afc5eb26397c632ebea398fc853beebf178eb7bed3b45e5638d2a8f6444b2ee47b104c2eca7126ff9061fabed5a918c5cd88bda7c4a75d729b619b015bdd6825d1d4769db134d97923206d535825f66a25f3af0cd7ee7b7bc5adc0e70d36d2dd35f78e31eadefa2bc4678ad7eb747291d13d7edf3d358b77ff71f39dee740cdf0cc1c7c41ec2caaf9b5936157fa40cede5ba19066c9956d535b9d175fbbc3e26fdb0f)
(br 158
(pk 8 25 0xfb612fcbd6c3e71801bac0a5f38c9304d455c87eef3fdbc5b1cf987a8d37beef7ff33d234932ffad2e43860b1d8780d7143d3b76b561f8936f82f3eae4b671c204cec425c581d129282dc4894bd3c2f1252f05bcb8bccef879e73e9e278980c3216215a90c567b569b345bcc26028786603c8643d296f87a9b2f1359794a87e6fcd5b10427aeb878035b3b47a9312621796ad0f67ca483276887bcbff053e16fcfbbbd1a7957a4279e8bc523765fb7809d87baa4bf9f07d864bfe71e6ffd)
(br 105
(pk 6 14 0xb55f83e5e8eaf975ad757e3e49bb567bc7dca90e5d9b1f6a60f77f9ca27a2f25f772e9ce42ca3961013fbcc5297de2de670cee1e43fe9f4bb9f)
(br 96
(pk 9 25 0x31729ece5fee2a7dcee72d3cd8ee157d6d2bb63bc145c31548a472150cc2f2df0fef03d530f45d05da5bf151c3d5f884b6846bbdda8ed3f93c8391521ee34a949e8efd6ed410582b1c5277be3ce6cb729879e6726b0f8334717bb5de865beba2d911b45d536440ca43e2c51d0f3a4d904e9df642a228b87c7e0b6ee0b37d4b09ebb5f4b23b1cfb4f9d6a62ffd4b2e1ef902dfc207de5e1c99f87ae843f3edf314725b76ca8ba3f20c820feef25d529bd587787affdf48bf1162ed410fc7f5d1130c74b657d4a4c771e81617abc32fc7bc4efb279c5c76515271f29538fd16d2acb8a75f33c6f97eac53ed01256159b1dfac9b8e0f66d7147741bad9f1977b24d5f38f93ffdf929d9e6ff79bfa733e163a38c5eb31e1e4dbea6ad5adc72499adde87bf8d16cfa1923b7e1eba03)
(pk 8 27 0x14a0b29e9f506cf8ee8d7e2f57dd6237b2bfe4b67951768a54c77297de712a2fe73c573a90fa6a066d664fcc7f09bccda7279c330f0a7ec5c821c5f69d00ff23a3f175e28bd847251368da75da8b91eac2fe7013bb0adf19fe21523058462a5f369eccba541def18a65d2ae25fb7c1e8ccfe7a679c6be345f69c7ea38a43ee2ba6f94c5202eea21d87bc42b3600a6ddc62156aa3add8532e3a7f299c9daefeb0e3296577b4dcb7e146bd201ebd0cb3e0e77d9377b0a49b745ed51c6fbe71afc58763ebf07d7ecf9c66b2ef9c3c065bc3e2f48d38ce3ba2def945ce20c92356f35c3d5c9bfde55bac8c958e3faed9))))))
(br 184
(pk 0 0 0x0)
(br 175
(pk 6 22 0x650d5be527fd85dc41efc129b0b3e65c0e89d20b689ede4e99d5934c3c299cb87ed11c9eca287cda55dfd67f99dc55f7d)
(pk 9 37 0x21c97d97bda47a3172e69f4406138201eb0afdb23c46c83970fc10aaca4a31445c460c235da9b573de9e08b4f7f4c2bfb9fe7b6ce053a6c1f22b14ced10182fb8c5d64ba8b11eedef596895665cba7f80bac631208a2e65c2a022bef4d8c5d67fbeee9b6b0bb824f6f20f58ce9fd2a15c3d5f0682c97c633bd0fbf33825ce561f0118d6c67b718bcfb442b820bad43b5d3bc1ce9a5cbf2277887bba558d0497e6c510bad43d158550f67da3a444772269445dfd6027b2eef9a4133daf83b3d6924c2671a54b719a320a6ccefb80615057db20d94a82e7b7968a1e6fa09066de4632b0167d0f039ed19a33484abe053c161099ad2aaf8060718bb489beba0be2071668b1b8b2eade3b5ff82ed38080c9e3ac283006898b88b8ed036718507ce212fdc72e6220c41978db1261e8ec23584a364453a74ba21d17bbc0445b44bb2ad40461abc7c158aeef20957c1a0b52389c5acebd9c3e1b65280afcbc97e3cf6692887c973d9ff9c0997aded3d382186e306c9a43e3ddf33c517d6ed02a021cf75c118adda61b6453ad4585a73f9973db45e452d395cd97402c67ff9e03b2b5c536b188a5f3587d62b8a08242ab5738e51fd))))))))
(br 103
(br 215
(br 163
(pk 8 30 0x1afa7de79ae9a2c729529f7b3e3b345a57c98c44262fcb1fed40199f560b83ffe63b6ad5f5d34595ca2b531ad7ecaf5eacda232edb14d9c5db2bd3be53bb5f7038a68ccb8eb332cbc6322c94e5b4bf4ef4b810a9f78066b82eaf968bcd16577ecaf59af493c213f2c2cf30cbef6b5374d1da2220b23d278b7f8c609f6304854f2d16e857a603f4a94170fd4cba74ec8a6d4f331ad67c2db1ace13457b66026f584c6cb59498694a0fdda41a2e53714dc7ac601a942aa60705ad41735d1cb497599fed5af4af68889d0eb0f9ebf)
(br 115
(pk 0 0 0x0)
(br 165
(br 121
(pk 5 14 0x1f41986926d297c756a529b00f0d0a948e5363a26fd87ce5d0f)
(br 139
(pk 8 22 0x7c8966ce1b561504bef4c0ea56ac9b536ab3e7463221d7d35ade37857cf26f749b5d29444a65d3a6772827dba02521e9ab971657ff3a6b9e7ef3e156aadfde38672bd5a9a4cfb4db66d5a99e3d7b4d1716d9a6a7c168babff54a67fb453850ac5db113fe10af4d3757d9f0a9ba5622b56ada7bcfa9bfdf984434671d297798cd7b88e65a3d1a7a6ab0847cb6b7b56c9de1ded1ebf6f3cc6b27192a079b06e1)
(pk 8 27 0xef0abc8fa730a8e4d7ad43f36bcef4f3f25276f4c2a0e7556c87e7d6f5a82a3f6afbc5b5f5d3bc89e7a425f5e9afdd3865a6b2dad487866ba06abe8cb539b22e91ef8ebc5b353ea976918a9c4e1e1e9c8836196b6487873f72aeb4cd90f06bea89f47a97d17769b48da4fe23e7867f79f569af53eb2224a7bd691447d3697d8c59530128cce1fbd0b0c531af4ced2ca741f7dfdb0803fefe31c9e34f3743a150fcd9be9b0f926ed07d6ec8a456c631d7d4451ef6159f09edf0ccc2cbe9b2f52f99e630fdde6b5da677f38bdfbfb25f7dffe7ed199817cf52fbffa887add7ef54157d7ed6c63133ea1eefd3d307cb49b31a782d9f617089f6a768fa7144f71b766daa1a63e57c7e5b25f211bfbcf8f6d2463d150f5f76967d8cb567c4ff7f9f1)))
(pk 7 35 0x8353fac67df6cda5d2be1220c8c6fbda5efd0d43c165ee7cda0977bb7c505cfbab3eee5c43e150bdfac6440db318bfd86d63d38fdca7a52f41c7b3116c7462f04fa3d29b1fb4764d25d69c3f714d8c6d4e23965df68bcf611d))))
(br 222
(br 165
(br 141
(pk 7 21 0x13f64ba53e31ce6d9f6976bc86e1ec3c23536326fe8569b2f09e2633ae96d9f1db04cbad617ad33c67b576bcbef98c7ab118b42d2a8b9b565ba631cc5e1fde8b4c64e11de97a7b2f6ac4e0b1e86f661782f081579462363466fadf0fca539eb2f351)
(br 114
(pk 8 26 0x87b1accbf9b6e84cd6d2d8a0b5652152ffcf11d94be5f95b3efa4db566315b73c04af68a1f098d354effe22e530d2510a5f38cb32ccebeb3db60b13e05b499dbacfbe825677c26e370a978878ead6ac12fa1559f204de9ccdece55baf35e8b8c40f34586e153d8ac7d5da68c13657e18aea05f410e7e4a2d0f1e96de7ae9fc2f592702c38b2b2ccc65a87baf3a0fa6afa836413d896775ab2cae83e28d991bf663bd2335e8af10bc822f1d0ad487ad61c58ad8c173a66c17e9b231939cfab0542f524f904c63999ed59ec13b107edd368f4c5176f50f53)
(br 69
(pk 8 28 0x1d790f4661b298d5ca73df5dacf87ff7197e2a0ab972d0fe6c3a6988bda29fdbca083ff87a0f9ed582b7a0753d5f2ac7ae7510fbb7e9da7383f083d234f633f66bcf9e9065b292896b565581c29d5f33e12d3b098c1526e31f93cfec9b76b3ef2f676e17cf888de5fb67c837d07d8d9c1dbf7ecfdb1a2e31293b54c3f38c9bcf8549b34c4de9f082be78c77a5a877cda7561a626e525b4dd92fd25822ac1cf3fa5e617981e371be8cbf673b14c2f3a4e6acb6fe0a8f4e31787e5a0780faf8adab6fb3ef28246275979e1f5d)
(pk 9 28 0x83e626eb52d88b7e38f9c8cab0bc7c2326ecad22fdf15f1ea33460f373ca7e40b12fe735bc86e0b21eb5bf318ec7fe53710bd14bf5b21ee20b30c26537d61b78e20f38cab118dd66d52ff9d7ab2a22d5c7e6156c317bcd7a26e721c065c61f9482cb6ed1db78b35b9c727ec9bbcc393197ad42fb21cde8e3532f43fe2618fad19c2df33abf7d793cf8b9f3e790ead2721efe3389b149eee781d8578be6f246271fe0806b2f3d74299eb4eed254566334d91c97b56dcd996dba1f6aca4edb267299d05608cbc77cb3e4bf1bef47b675e7e9c57eb36e94c3e63462305658a096f176b0bc96c3f027c54af5ab3eb199c3ea23ebca0b0b7f89a63b5649b8d338c2cbd375c65240c3a6990fbf38eac34d8c63f276b3f997e17b1e7c0bf9c9b8a3be87bc87e71af416370d313776a0bc986a9d74df3b26c3776bc8bbf5ab73a0acc163ab2637f2c8d66353271c4f6c13f387cda2ed5af4760dfe88fca09fc4ffb4f))))
(pk 8 29 0x631787c16f16b50a8b6f4c2a218bd9ba373cc34fa957f1d936124dae9e7d9817fb63b5a9760ba6955985a1bf43ebf1d272f4ba5e859ec376acfe0913fec7ef88357a530595897c35bf87a085564168cc6e7f316cf825ab2ebb469b28135a6d6fa539030ade82e3db04b4ed595ece8782e15e20637ec639a1e62d7aca092ffc65d6ac0ffb37ca6bd1db3388e8add3f3c15d206b29c97bf4bdb513a3))
(br 201
(pk 7 27 0x1a41b81d36a6bd5a873c44bd5d06eb3313bd2e498bcff09d6b7d4cf629c16a945656a6d7b657b4efa09159fd669b1886e221a17889d15e9b2d13c703708635bc5b640377c12e824ff1147e213df8b30493863e4f6cea291d7e34c1e2271d977cf)
(br 194
(br 165
(br 94
(pk 6 22 0xdc979596e6cc379e67a2e4dad454b49b820edfd90ea89c59f79ff43d0b0539f78c738f96ac8ffb1443a6e6cf4cc4a134a926b57ede7b565a29e9271654c34b2fe3f91)
(br 237
(pk 9 33 0x9b5d5e87e186f338c3f312ae889ed56ca3fd932c3d056f0e6c668b15675bebf05c5aace28abcf87effe928256f691165e74cd60cc930ead98609f4f79a4a4989eab26e076a874ddbf18dbcfdda8b46be98edf5e65d1f1149e29dbfffe14df2db5d8e09c26ab5109fd378d2a15476518b54e98f806b5692dbf31562674dc6596be229b8a64e22fd9c613bcd8d6f5f9bb7be1d8e29a89defe31f113cc65adf06ba6d8a1e1983f04ceb59ba35cd8331af273fae9be7f4dade0d07ef6fa61fb3d78bdde533458e627de7b09450f0c4e9e885aa7199c442f1333de474fc8efd13ede3b0a69e82ca212acce3109e9007fb10640fba6a6c999ed2bf273f85bef59179ec4e6735e067362287bcf5d26c00d6c4192eb27e33f98fccef5938d36879d32f79ade1a0ac7c261fa6c69b28832fdb089c71e95f96de692c70e62df7acaf4d165ebbf8a38547f2779ed66f)
(pk 8 31 0x3f89c7f5d2d43c0d4983fab717ec07cbcde0ff79894168e223a6786f87b485e4fba7c31ff833312baf6c4c3779b927d05fb4d9c69e74dade62e8b2d7be89cd1674e1ef3ca239b487e6f7ec2f63673777c1fa6c9b5b1d79e6326dc7ffc6771b78ba37906451653186877560693ed4289fec9744e3a6788bcdfb48d1780c79fa2f529ec3985ac87e79c14723f4dab5ade8310cdfb5a08978b7c441943cba559e3023449b86fd98c7c5d6b0c4e98f8661889ce8bac36a2dfff2f4ba17f7bcf593bf7c4e2101807ad9bb6a1b851b657d7a0d3581ef3c0b9b131d3470a9de735d6134594437de83fcdaf577e8ef5df257dde26eb4bd3e898f4cfab38a0912399f0e7cd8f44e152d3f9edab3a035d3bd797d33968584e2fb78425d06b3edf48d7ff7993c319b8785ffb3dbf3d03)))
(pk 7 28 0x3d9e49d95a4cee19f6dbaf82d17c63f6cda9514ec9e7a709c8a6c5aefbf12efe5977849dfbe3bc9d745d2b38989c587cf4743c2ead18c2d6f6ad36b2d2e725d0f3f8bc4ffb1c5a44f0416578c4e3856d8ed65ab3bfe9ec56df5aa39d))
(br 165
(pk 9 34 0x398e9b8e513eb79867f1db0b49560fdda5b61397510a9d45fbc5a37790b48d17b37685504882b2ad584fa622ae5baf28b973c3f2cc27b76ccb179df39735e40cda573fb610dc4f2f16d867d951c9fb153f6cf7a5e8bdf4742a5a0aacca30f3ff118468e3fde7f2da08f5ab358ad2af21543f620afb659b2888cefd8dcf3c48df4c31ea0f9e5e8076a2716afb7ac21a0f83eca236655903797b6951c9894370aa1e5af3d6aba049539d59b622e91158b62113effe1d2b115a84fa796e5153a1effe39ef59e14ab28b561338de437f31da1ea096efd9f693afd83e455f0f5da82ef67c8303ad6516847bd5c93dbbc4e3ab0ee12be3d0dd2538c4584cce1be0978e99b4ea73d5cb620745d0f0dde585e7f43afe79869e4749c677d95633e8ab5a9536b74b61d3dc12e882c62746879ac168e15206e753)
(pk 7 25 0xb3ef0ed8c9c8fe7a54efb55e85ac222d267827f5320df86b8b4c56303adb049b50f59b5657beaf5dfc45afd9752ae743ca6bd06acf281a167b6c6a662dab599b427fa0b825de14ce574634b95f6ae1edf3bcf357e9cf3b524c1eb1bbd4abdbf1e6b7f679e91de1a8787d7efdacd1f2bcf119b19b4171cc5694eb30aa382c7a7b03b56097d43c6295ef3d7bc4338dcea3))))))
(br 96
(br 215
(br 165
(br 178
(pk 7 18 0x2ce876a6ca65df03877e82697dbe52157d3985ed2df4a8e6cad4d39f531cb743e077d7382dbeca17ddc3cdf798b6f7ce94e3826a51e9770f3739f61657ed6afba737c53677d04a31dd4409978f72a1543c51f6c95fa7d38d83263f318cb72f8097d1ddf15eeac9e6ebda73e67d4d6bc455badfc09f9aa3ad454fe2c5e6d58c5359817dc4ce8e71f1a91fe1e775d)
(br 174
(pk 8 30 0xf31d327759ac3594fe39f4da76c47a7b35ad5946bf315949b979b56cafb5d04f9f97ce9dd838642876c4f62b5ead9c874d4c9f49a79c52762ed748ac944537909c83cfb29d16dd3139fc931f794cfdd8e4d65173b48ec70a5d32757ca23ae7386d2b55a69d0caf8b7b5ffd29dd32d944cf777ec23fa10e902500cf6c299ca297cfaba2ef5bf63d3bc3c6e8fc7d38642b65291a15d7c1fb7881f6a4a8ec2473a0767cafdd877a631fec3a8fe73f70f23b2e92f)
(pk 9 33 0x17c774cfa3d8794cce2f7dc17a4864ffd763928baec9fcfa3de23ee2e221ea307e45f3e743ff83f4b3e97cd27fee2513f8fe516f9dff62269537d206b497c5e74cff9fdd2ecb5baf2f33fa54ee7d9a2d5f1c9448c1a4e0e6c94c3310fb23ada1791be93e6e8a54cb9e7775abe213ecd16393b09d748782d1d9f74de66d4a8edba222611f90387c539f14a99b4d4f806c26d108749bb741a772e84ed429d91c84ea21e9d91fe85f94427f19fb27f69e21d4600db414e44ba0d5b76b567685b5d67ca6070835be9b0888833a386fff4fa761d8a7f51816f22b339dcf62afccfffb0836fadeb0fcdf2ec70e65364db7a1d04cbde44e94e0b21287b652a48d5223224a9d85fab1a4bf620febe2d94c1f136946697c425cf6fb629557dcb8b474270f07fac0bfd8161790bb48c97f2816fefda1e10795a774c7af294e5147effd63)))
(pk 9 30 0x14ce9c36e858d92fcffef1c4eb697e01abd84e2fef25977bba18f2a9d8594165eb66347bd16b1cb6ba3bf4d2a23dea925d0f023f5e6c196e8ed1e635fde9fdd32ea39449743ff60b8f5ab068b45177117d3f6ba692dbd3eaecefc42b3d29415ad77532f5c50f6979ca2d37ddce855ab29f578a6299eb18c6973e9de1da9a78614e94ec6bb6969c2a3d43dbeb50d46472ccd63ef7acbac4cb6094d5d69557acc4417a54c3a8eeff374c3e5ebbc12e9a1eec11f349886b51e21df8ef53791d7d38622952bcb4167fc25f94d2e006a6ef2bb0ac24bbbb56298f58cb3fb08bbc534ba316889494d74298bd70d8ca3f5deb5693aebeddb03b4470c25ed8a7121cc38a68ce9d9126218f14c63f34792e61ba7253cd74b5bb0d2710f77854c594aba8cdd65609289eca4af591d68b281c0361477d9b))
(br 201
(pk 9 33 0x3689c23fd75ea5758e65369fbd747af20b9dec6091fe76138aa1c049381de456d8a3d9616ad5f4d8bb7700f895da5a7738f4fac6cfac9c4bd36bf22f9d03eeeebca2d37beb40e5979909beda26f8a5c773b3c92e4e6fc72cb4e52153d94c4f87c56cfbee077d57dab4daf57608eb5d57bdb3ed98ae630992ecf8eda40e0bbb5ab2bdf44e3a450f0dcef0261fbbdf1d69175677a5321fd6fa3beee08d2af77eac4b938cfc4d231644af1db3e2d8efbd0f7d6318d668e679b46339deba6b75944f6d38ac2a8be6d3fa1e57a6c7413e744ea6b257dfed8bdb14c6e7db30ee1110d14a5a6fc737c6e21289a4bc7b6b6ecbf499e31f61b21d5e9d94a8c7fb16472cefabdab15ed59bea5ef29316fb884213b3fb68767f0909c277f2bc8dab24d76c2218716ac9055e315edbb40eb30afe9ec12297b622076ac1275d6598fc409abc769706f0f43)
(br 194
(br 165
(br 135
(pk 8 30 0x33e7f5f99eaf9ff37d750f17a941277159ed1c7b151e83efb92694e14e576daa82b6473a2259bb04d2a7b1d471eafcd6ebcb6b4df1e96b19f4c60cc7a22df2ea3eac07fa6833eff50f5d9cbb55e5ce39b3ea6c81fec5f866f37ff558bd4d89a3bc5597094d50aa3b4a5f64cfb0b979726f6a0df0f0de7f616c966ec81af517792cad1443784fd0f51efc44bdd58d3363def9d175567d466cf968eb3c5379b56c667cb3f74f6d8e343c97e085ecfa1f3614ecad4ff82c540b8bbc90f40c44b463d5974cf33e378bef41b7fb0e9f61304888bc818f5ab5ea6c3a2a0b5dfd0181fc3df49374c8cc33473894eed3b568bbc88bc52de7)
(pk 9 27 0x37cf51c56591e9567dbcce9be861337d8ce9e7c444e79239d3d23bde150eda6c95667d679d0f0819ead5a9044d4cdf13b2806151eb0beed382444c7f4cf96c83f71133c776309be8edfc3a630990333d051c2c4183fbec215289a61ecf8cf1df66cbb2ac3f1d8e67f7d21de827413a399d31fceb4a5413e10b6309cb62a22510ecd8777acadf43c343bcf61e152cc10f50f9b67c44fe3bb1af44f7e3f9f6bdd58ee33bc8f52ad5beeffec8cc9ba942b8f36e8b4a987e8ed6a5b16b9445c05f20e94ebc67d90f21e42b292f780323db79f0f54a896fb621df6d2ab5590d13602fbbddc3a4e01a2674cf10ba2c84ad8a334aa3854a63fe4e5b3ed0f0b0f64efb84cef893bf2ad11187e88acde8741704223afa1d0bd58f3879eceffb03b74c7c7172350f4bed2559f647a995db256ec9b1d6faed7e7ac65e3f8a66fde97ab47ad5b88d57c3f7dad454f368e4df79cc456b04c3316c9ccfa1eef299bc2dbbce677651e89d0537d3595d))
(pk 9 31 0xa6598efa867f16ae8b3a43f7b61a8f69c21a24e1a64fe4e0dc229a94e91efc595369d1ea51d470b65112f7f606a5d2a87b7cfbc4dd00c8ad25afd9591cba677dc120b82c2993d90d595a76fb88adfb770eeacb23a7a1e9dc95bd0fd7edf15bf6d5b18cf12eea6515fb75e6498345323de4b9b5be1faec237a69d595e2bc2fef3b96b19defe438bc2c272d5eae8df87116902d8c7af195e3b96b7b85f4ba1505d29d64dbc452bee0a75a3b2eb29def4bb0fdc5642a57adf29c0fb107c1a273a2ec73bc1bd4c3e2f71b273df97f761ae5e271d3b2f4eefe77f982dab0e82d5e1d6d34b896bcc5e0b35dab77c7076a69743077079fd1da717abe8cc094b3c4ce59bb0852686892ec34ba23ed99f374fb79a187c4f82e151e9eda7319744e77fdc10345725d6ad26d18bdebb2bd5f472ea1efa09599b))
(br 174
(pk 8 29 0x2f4733bd30aef90f7da2e23bd1167c7796113a77a56578cb87b1865d9889f7bfb123f591fe81c8e5fa37d6f82e57af4c5a184477294ca7a8efa0195674e9b191dab3f687d99597b1721ed381c7a2a239631b167ed0cbce98e5ddc2a516121a2e7b7ecaf820856d7a1fb510f21e772cd795ccb635a96dd305c44cbbd37e1c8f0477ba29ba08e876a74d51731665c728be888ee860b95e630391f98eb319ef2ca265c3d04c595e09116105dd30d043237aeb068f47687bf6ff23af4c58c67a417728824af270356a437f2d52e74de694e6bc5b770388f7a3e65ad30dab7d2d59f6e9ecfe8edf2b910b7e6d65e9d8442e1582bd7fb0ae1e578ee3da2edd78a01a469add3cb275d)
(pk 9 29 0x65b29794412c265912b90d6a799574c8c765b197077ef48e1bb583177dd69504abcbd118aae8e3962f2066d2341fa112e9ac2ab42322152d4721bb813f7a2f2c46b0b30c2a8e8b9b4b640cb504e9f57a4e38948e460f9d2d5b6235ec3a24270910fe8b42d5e6d014efba191abc2bc4d7a54ba2f3b9add30dd96a6235a969fc3a4e27d9f4799d849335ba6956e87c5e77714b8477a7f2eb08bc2c72dce1b9af74c2c5f866185504b640ce9b434433685cfd84c0dff6f22b8e27cd774c5bab6c4cbd3b9cae28efb09fccbe25d3b834730f2b417fdc394c75f5bb0f37c2216274424a7a53fb62f39662c09e5997bece117961fa208e9621a1785ce9b5e1d196743f7a6281a771ea64d782e7f969399682372fe1e18aaf32e55fb1bffb088c5e23a38b29af4dfcb13834c9f4ce20dcf8a7f4e20e1d94e37f2c935b662ceef371298f762098eb3e67dbffb06bec3c0d57a363)))))
(br 89
(br 201
(pk 7 25 0xb30ef78e55f2d0a80a1ee2ed67e3bcf57c972d94a1e0dd5e5777bcb3e8776a1837d582e593d0ecd8edef630f4ecbdeb7d3eae85b25ddc39bd79e1fc6e597777af50efab544dd8bd0dd77cc393b63a9965e7a3369c0e2b5ef104f88bc9fcc5808adddde87bcca69b67c76c68cdf0d)
(br 165
(br 194
(pk 9 25 0x16f2ece1a6dedefa55b929bccb79d9be3b210ed8cf4e31b95d10dfc1994576df2ace3239fc759519f4c8fce8f1fc379ca67fd5f6fb2a3c84a0d1124de6dca1e5e113f9dfd1e2cbb27d6f28fd1e8743338d36e7d581fdf37ddc3a1a5d177cc5926ebb2f0bd1f883fce7d9c76a5aa3b894428b2c77c69a331167dab3f8fc1dadadefa2f43ce321fce2da897404b7f4e5f16a03c45a5f5b30a8a766ef981ddaee8087e0cfc624e6449f130b1c77df3ceedce8f38c7dcff4d8948e6aeec67bd2d91f0a5c595679e2a472e9dd0943a7643de7b7de4f417f9e87945c405f4c85e1a7f112d16acfae90c5e74f7c199a2d36878ec9b3a510bc0fd045cdb57ce26ccf2f26c35f5bee2c6260bc7c09fd3cde34cc75bc1a3bcf96f3d1dc3326c7ee7378b69b10f17a3ecb4e7f338de77779ea643be787acf6ac4470d8c8f7a5aba69b3b8be5fbf1cf365103d9f3b9fdab2dbcf45d325af2b5115ebe90dbffb)
(pk 8 27 0x6acfa3d5f978f5933a719abb783e3f71471c7e796693479622cc7dc7a674db48191df47ad5ca8ce8e7f2880824e5dedacceffb21dbeba47058c6499d8790f45de78a8c613e0b6578b1dc3dc4e5c120d17aec72fa5d3565bdc63ff43dd33ab47ec7c635bf33f6b3769fc459f179dc16fa3a0d6eb57ce1636a3daf467c09447b6fbed6abf3a090e959f5fc7f223d88adfc40f97b8fec1f7131f4c3a3d0eef8a872e3e61d5bdba15717388ba6ee6f8b9ff483476ac671f91e469ec7a2df69dd74865ceafbb5ba01a3dbee9883fd834e2932ead6ccbf2e9dc5e3b06b28a3d30577f0e74f7ccfc320f8ebe81c57ce289cc3fbc22cb4a22b74dd66d3babe7b4be5d0ed18f50f0aad5ce0b4753))
(pk 8 28 0x7788c375d793bce8af4b82a23efe223facf8bc2d86e46f2fa6d0c52f29dea19f42cef7591bdb33bcc7a390dd031dc371787f2a230b967e78865f8dde7bb5d375975f59f1c8bc770f3acc9dfbbd9f1782d69be29de8ecba2f0d29025dc6322020700ca5a71746e23ca3bab88f562d0b5e8559e2365d9f178cf4322ad5e787e31fd9fbb210d5e3bf583787b3e7d5efec771cb2e43c73c97298bc3f0f439fe78373a23e231598e9b)))
(br 82
(br 194
(br 165
(br 175
(pk 5 16 0xe9fd672f6d5e5a4e9ef9a2ca24333fc45d20ca1ee719ff65a271d)
(br 186
(pk 6 23 0x38c16e4b9eaf9b15b289074858ef8ec5e2b30a0b397a2a10616517b644cf3d8f4616f5dd0f2dec667ce8efce27)
(br 94
(pk 5 17 0x7f8d0677e9945773669fda2e10fd26c2cfe7ee644e0d79116c4e3ab)
(pk 9 28 0x179ecdb7ce2f601e34ce2c76271fca227fa7d17ef90ce8d2494be6ddc3afb173eba6ba38b7fc7e42f357c7f61fc1fe9fdbd12359735944832f507a644398e9d3699b28b89f667cde576d2a6bf3c1dcdc3ccfba678f7c86511179715bde79fd0f1e30e8fefb189da596ec6fba736a5299fd0f7ede44e74ce98fb1ae288a257acfaacfa3adcf6535a256afd90cee5d33e82237a4193e8e99e22273c67a3bfede78a8a2dc4742c3a03e1e5333d5f415dad59f466fa8b82c444ef234fd02ce85f9427891977733eab1e5f77e1ec626cbcda6432ade7562edaf1cef4637f37cb639af57423b1671e736bb178b9efb197d58acf33d79113458fb4db1995e615790bcf4e8ba3b7f289770f0d1edb184fba6ebd9338d846f15a9bcf53ecf7b632182456ebcab1105b09dc030576d2956c5125e7d879ade6b50aaf4bd5d35f322f5067d0d2994585a4863b1797b4a311597ada06bd97a2f221af0b1557cee8799c74035bf234ba034ebef9b69770f5b66729b2621f93311e72518a1eee7d159b0eb7c3a62b56c5e67f06abe79ebab8a068a9f64dc3de445b4c399af78a3143c76645b18945a439e71b88639310ad49b5d19f7cf1b6bc9c42dab7b6d89e89d03))))
(pk 8 31 0x4a8eabeb7b9c867f03a25e7fd2752aecbdb51124ed38554add31bcf6765017ecee311597a44171eb7d36e21d7b61b6fac66bf3cd376af8c5ab5eb626fda854bd532f55e3b16fec5f7a82f806d179e57ddc766d3dbe8e8f2af17fb62bcc4f1ead76670abf6863f6b5ab2dec6155e8840e9b5dbf80486bb1db4a9463793da6cc4f3fb2f77c2c0b22aecce6d7ec762138e9188e85537e630f96ac2a1cf5c55d8e9dc9c5a3b99df6f5e7f4c05bcfe2bb299fd05f36bf6211d95ca271df37ce9e7bb8c69774dab0a89c88feaf9b4ce155e80b56e9b4aed1222fd8eec7322be6703b74c6bb74d125e1d5318fdb1ea6c637f0d825290569977b6fda54ce22d38c536ba168e9b5be8cc44e5d1720da249a1be9fed599c56155b6e9a6d771d0f))
(pk 8 36 0x56f3d4fb627b82b50dfdb43a2eb6c12368c70a2532530a9c55e2287bcdab1d85e0de388b8a1c1ba379e4982e8602ee2027f112186e751ddc26e3b5c8eee2b04beb8b5766528a68c4202c2e2634774c46ef7a3ef7ad58f50536b6c035d697392e3d3fa956a8b82e3ad59e55e10ef461b1b3ea63b988840e3173615061f129fb65e2e79dfce0adb3b4246332ee75b6092bd9c7f2bcec63eb17a87f4432287975668e1bad184efe790da4ae0ddb47aeb7d2e8ecc6ff14d845dbd32e1db3acc44343afa4318d1bcf27))
(br 165
(pk 9 35 0x15663bec2b7267bf63ff22abedd4494442ee3bdbcd24e49a651e1dcf8cf93b7dba8f038a7cecbd314e5429b39680b0a2b5ea3e38275b6f9ade7bf6fb07a8fbe22ce1bc90dfb10915125167c0e030f1d3271f11e97c9bfd889c3697703b3e64c9ce324cecdf5bde44f76794722a3c036f14c7cfb5ebf6bbb521e777f125136cf456c222cf914fef2273b7e74dce879fc861e99fb9efda3aecb66f105f639edec99cf7ecfb56893483bc5989569061c97d9f454d9e3fb8b5567ef74e74bedd7196f6b1e7f3a6eec3e3799f2ac698ffca21bd6c70c7c0e6b5d88bcbf6fe99ba3ed6daf104e74e335b9d943b656a2287af5363b6f869d32dad48a2dfff109f67f43d761f5d166d48304b090cb4a2f20fa6c93e2dc9fc4f884e1b9cb37e7d90311d376a3def177cf3622ec76782a48d8f7a5e9102584863d111dd58cec6594dc3c8ffb085beee3396a759f038ac457e7f792dfed9d83afb2ac8a674710a1fa4e70d33ebb691d8e98c45ab7ed7e4e25f3b0ab72f160f93e13e7d1270c0db52c98e645b6b3ecdc9bc3b8f7396f7f09d44631dd1748ee2755a9937)
(pk 8 30 0x1d22bbdce38f4ba6d58257aaf93b29fd762b2f575c4623d0a6e2210f926fb87e317710ce9c5e55fe40e14e7f3d99c4576339d36926afb88ae386be21dd6daa3de8efe27a2bc432bc937decb75851bcefe73f8f4f66b8899d2e3bdddcfd31a7bc74af57c44775a024e23a1eac5369359fde44e49925cb3277ae96b1f0482fcd8717718b779e8ec14caf4e36ac4ec61dc7abf47113d98cba9933a3d37044ebd1bff605c3e31739adfb6c4861ed923e6d2a57977cf43c696757cc665d1ef33ced4273b4da5412bb656f8ac62225d0d)))))))))
(br 146
(br 165
(br 154
(br 174
(br 190
(pk 5 14 0x11cf767c5b349e03c1cceb6ce28d23467a7cf638bd99f6e3b2b)
(br 140
(pk 8 29 0x8f6e2c47345ccee70da258569cb48afa460da373455f3231b5065a33c70bb4c1334f4dd4cf9739c3e37b9744f918dcf84b751011546d1b339148d12fe7b136568e5e1067bf97687edc9edd6d579a181b1f8c4bceffe0cce9bdd362a23beaaa6dce2f01236b0aa6de9e93c9d8b747be2dfc8acd25eeb7d476f91f3fc47ba6c42f369dda37b75321f67c0f6a809063d3b77c6b3b2377)
(pk 9 34 0x871dedc4960934e3eeb52984f602adc8d0f681ab952a2436d3b38765e43bf83eee0280a88a936c631a32de737d0f7b7a1c4313e4b4be9ab4eb6e70d9fc0a31937269556ee706627c7c5bd6e4686f0fbb4033dc96d61ebea064ff35a3b0a1fa6253a3becaaf64322d9a73154476ea2fffe45f8c252de37c8d6326a3afe1c5fdbe1368ec7d83248dc982acf35944967b9595c847cb5cba6bf1d87c3f768f519adc0a74364c7a7f9fc035bd7e658e639ae2211b5cafcd6aa47677fff22b3b8b7c8d9b33f74053cd46637a2597ee40c1293d7e018b126f69b7c9acff8ed4ac99ec5f806ca34908a704d7db90e79456e5f8eda7039acf4d7829f89932c42b7b3feaa2a96cb72b9b1356e7bf29b670063d33b4a1ca2ed0065127df9ff67d36ee1356dda89417d326d108063b3d35a94f6af99c9e775fa0c555bb55176148a3b466ca9a5e1debe8c4f16aaf58c64f67807554d8e691da68bc033699eeb4b1e555c4fe1b23179e66fdf3)))
(br 175
(pk 8 26 0x4f26a2a56a6fc861f81ce37913f886d3584f394ca621b89e36e54a9d1e1515a2f91b29ed6f398de1a5a5f1a62138d1ebf24d6f4d486135111b9cf7099add35a264da52ca1fb7449a5a7beceb0b9ef6bf33c3f1cc6d5115f3c36a96118a7b066652913e3c42292b35b0a582a371ecc4732d79fed8212d57e2e5b1128fccf296eade6b533c86d8c2cfbc8ac75e86fe33c4b88cbd2816e34b30c794a6d28addba1fc5d480b3524cf3d33594c733d8b46fe61b4510d87eb66d34d35ba6bf35e6733c54bf5b94426e7178ddba3e157746d1b82b6d9a99cb4f7358566c5f8f75fc661cd2cfe3767dc5363d99ce5d6dcd65b3)
(br 171
(pk 7 23 0x15a5d7daadf294f4e75baa76794539e6b8ac7a9e026b073b30537c4cf2e333fe6b415db8c6cf41879ad06d2c838b8c458a33289ec57d61f77f25aa7288e66ddf65c07e903d5a8cd4b666d7b8b45615bb8f72880b4a94fe3707cc5e66feecd8f68bcd3afcf7d)
(br 181
(pk 8 28 0x3a6ca67c5416894b47a6809664894e2a476792182c6cce75e5e25bf8978445f9dd7ad389cc52a88dc0d9fd3df60eca5b5da3e19318f8a5136a924cd6e987df74d10c6c4b5506c6eed1cfccf2e7713fa332dade6b06c5ee28f65c6dc2368dc4f521f76bcd4c2a8e6dbe7862159b12f9e69b8cd941994548ecf73594d6f738e2a4365345f65c588e602f4c1b3144331144a6370f8a70bcfdd09a3e5ad2e733a9f1b3c855f4d5f00dd64f32e163e43d51a5156fe796d16cecb5a554233f23717c555274d140b896f894f4a1f5b99745f3ed6f09b553512524f1d97b182f63b3)
(pk 9 38 0x185302f98c8bb29fc7b5f3ca9bf2fdee15bfe719e79f28b448fb799e6a40e0289466a9c832f194a44271b9e54fb09ef863770dc26761bc628367733948f8558cd0cb895fcf99c9ec99dd7fe6130dfce3e79eb4c5883e1b34b7ddde6ed1d86e2f4d531dd6e2f1e6373daaa5db30958326250b97ff3982b38c7e6aae4e7f6d8c7b15948eea60ff139c5393505326aed903162ae4331e6d50dc0f1ff8fa17d2ed8a49bbff8f862673bfd356915a68b13106cee0b0e73163572f6cfe39aa95db449149eebc30e6c251edb4c1fa9c0568fb9b4f9d4dcf315a6a3f03e9f6f2dc0ab7b3ebf1ffce0ccb4c4affe71a6a1349877f30de3ed22144b542e43fcda604c7ccecba25aa1faa77c307d3c8a3d9bc9f3cc15cef1602b796f0cc9314c05a44f9f0c361b9dcaa37b5a6ae5edcd5935b01bfcc5377b0d76e46b09a71598a1b96fed738f9e6e31623af0fcdaf63dd26869cac06ed397dd0dcaa158595618a068f6d3dcd7364d13656c6017b61288c7be1b3dc5e6726c3e0915aa8c662e999fd61b4afcf026c60701691dbcc7a31466b7610dc3ef3c58969ec3b2b1cc5bbdfdc0b2d7b91767944376615)))))
(br 158
(br 133
(br 139
(pk 7 21 0x1d07c93d4f4ce33c09ab3244ad34d938c0fc7b7e1ec9b307c5c5a7816dc3a725fcbe593aea7f93da4eb0e7a1ecbe3aa787eccb2ce1e8dceaa4b35a24bc5f8644a75598fc947f4c0fdf8d37eb73638ccf3afaa4acc4cef2910cbff552fb26b33b0da754a8f656afd03db3922796724e8b31be49af366a9160fb39b49ba5246a9297edd83f4b)
(br 181
(pk 5 24 0x9a89478e5df4a74837dc3ebb3ec4239ac8c4a5e4ff6525b48ec3775)
(br 166
(pk 2 1 0x38d9)
(br 135
(pk 8 23 0x1f746ef528d733c62ebd6b29af20fbac7e357c64f19fb8b2dc7dba5b3ee65e6c9b25e441e539d3672744967de79fee1906b7a25b926d3ce3695b945e5d44ccf926cc5bea042787cea907def4e9b233b6ffc58ae29062fffa9b19be4ea625ffa91069b35d97127bc9f3a7645592fdd80a24fe9274e994ad0a67f74ceba96b3c3780787c33e98e41fcdb739dd47fa78e4b6b7a4a240cdc326db297efbd24939d3ccf232db4ade511aeb492a44fea3796d96dc5132cdd4b567cf0087336e9814620cde787c47cee33d)
(pk 9 27 0x1367b9d4f9c6529c7d5776681919eb4eacbbd2f884e9ba6cfea5a7f3a69e5fcbe3dd988f543ad69f78cfbb24a732fec855bf9ff9a7a494cf59a8892dfacca55133c8fb2718b6b3e996937de3a9a1cf0fe49e78c55f13e2ffce876de6d121f0dc42419d31ead23ecbbc3f6709ffff29fe2d59369970bb6d57545f3d8746e1f8ff352a7ff907dd30296a2426392feec6f38fb429f3dc989f6aae29decfeb1777e9b5984c7292763bfa87a74fa9d35ca2310dceb25508d3d65920e81e5b5dadeea27362d09f907bd7b43d1f9fc087f5374c3d1f36ba85397f23548ea937e51449c6393fd6e65c5f90631109fe891c9c652b74d650fcf7c84f48e9a7ba9fce7ed490fc675232fa4ff0fecb8fe929d098cba88e64d988d16ed1183d4b24655b5ff9d92567767a33c41f5f20efa87b24d7eb77)))))
(br 140
(pk 8 31 0x4943f4cf9613cbf8c4f60733ccebff269d3bd6e74f48c4f6991c885d70af6cfb9a4ead80875d5dc370e97bacf45b91a1c96eeadd289ff9cc2c325b16fe98e668e71b7dbac653ffa6e7d299ed1e5dd7b44c79329d38cefd3692794bcf3e1cfd4f42c0fadba9d891bdeb4278f58414fde75a48313c3fc416022f1d852b671e340faddbcebda1b9deb41f1bdd59333bad9f27a6b4f9cd89ef31096c16393fbc96984a1ef7a0bee9bdb67ccf1d48d75a304d6e5c57f0d94b352fa2f934768df531a094a2a5f29b2dd17cab7920c034be748be793b9f0ab6e04a8cc6e3f8ea28aa5b8dbadb479551e9b749da2de127a6b7536ead5099c6af978eff33b2dd1fd)
(br 161
(pk 8 28 0x16fe22cf4033abd966d72d4bf7e5b8da95a47318877c8ac6bd9c0d9d04a2107b6e5b9fde4ffb3c16a5461ec661e99d2f906f2311cda519fd19e6b87efb5f0f475da07a3d7ebb6e96cd7528e2bcb926e79b11996c2d2c30a896cfee9fd06d874936d27b338acfa72e5b3df347884b7e2dfebaafc2caf8b6136952cdbe9d8395d93e9f35e8f38dd37387ebf3a5bcebd347afcd70fce31df141b69b7d5dd4e35e3ab5541e346558cc3f739cba24f16941a5f83c70c0f3b2efcf26f49e8d7058988d699e67797501e7497243d792a87e041e9ec1f9336493a74fa91ee7fa35de5c930fced5b3b0ebdb8749d3b73b532e9df84be9adc13eabf33c7224cec1b724e9dd9af35c04b41d9c96e6c9b91e3a1ee10d2f)
(br 119
(pk 8 25 0x3c4b7e5f9d6e1f4cbfdd1dfee60cb8ccb9676e591d5b0f7bcbf991367ab75239098efb7fa79e3b9c9d9aa13264ed541611af655bcf66db716131d9857f908d5a8b8f6cf5ffa4687ab774ccf099b4776632f5c917fa0db3a669bb445835328f3fe94a576873d3629c0db974abb43f2d35dde73aaced14e0522afc760efcb92cf6eb6ea5f25288a1d37db8859c1cf696df50e8f0392cff073d39ec779d852defcb4393b16ece29c55b2eaa2abea6c061e97ecfb9ddaf6951efc87b65b925bbf88557b1df5cd)
(br 105
(pk 8 27 0x7a1f01386c261416c985ea1cf77b2968e1814daec744c814f00ea977344bb326909669b9f0ebab3cbc4b05a25d49eebfa0f4ebb40e02bb3382cee3649465130a3861607b3eb3109fe97c4906697f0a05e9adb03eee9325bf1d3cfb54a7d3cf649f98e72f12f9e81493baede6462a8d9c819ba92b34390840a27cab03a6c3e70c559bde4da967c599a0cede779bc1ff3c7ffba1d0780b05f30ea6dae1ca587e3ec0ab7a4cbbb37d3b)
(pk 9 33 0x3ff84ff3f4ceab66bb7512024d96c7c1f1b31283e265dacd9f39d6cc8e98aab29b495b9a6f1d3bf790b349cf7eee24dde7216bbeec721ef4c9674c0a3967da57ffd4493d0f66c0805d7ac7b42343f418538569ba50f566ce1cc5cbb03e7aa7c7345c57d31cbad9f3fe4b0b1cecbd3b21cbb9d4ab84bc71f3768e27a0dc23bf583ff4f2e3345eb7b54964515fcf9949619dba5f67c42d285f0eb2e17aadd63adbb3ed364b5f4b70b217ede993892d2f835f79c366bf692f895e725a17fa87e0b1d2d2dfe8c58d79aab54a7a62fed3b82c8df474d796b264cc8d1548cef2a7fb5512598faffd84a4d70fc36b7bcbb753693268b5dbb3294db75d667fcebe9e08b3b47c6d0bedd131a536aa27c3ea226dda3d2f023c9ed5416418e814eefae246eb117a60a227dad7348386f2f279aa04e5c63b))))))
(br 166
(br 113
(pk 8 26 0x239249b8fc465fe89e86617b837b429c6241b555f0fdba49aed19a24f77383442078dc041b81ecadd38c72364be7fb72d515a4bcb484c2f0c86310dc45994e41bdbad91924e377185da799c8f3678e89d2ffe7b9760f6eb5442eb8705513ff7a71e593cc97509a6c3120e39a7acef04fd3bc9ece71460e65f77b741267c7847241367be1e483df23c94ab4f2311649bb4aa454380f1ba3c62f3bf)
(br 77
(br 174
(pk 8 30 0x3d2e8d72f86d369a7daed74ee9b33cda4300c37da2ebb4371985f850bc8497dcef3a7c9a97c36027bd7c5d9f6f333f6e9177ac8f091daa7d06afb0ae28273e76f119f2b46753fe39bae2e0f4bd48b335c4ee46fe20cce3d3fdf8399b0bfccee94eeb67da58d206678545d7133c12772783456eb0121b3f66b8a5b68e4919a5f613dc23bf3d5da53873c69ede7073d2724d40c9a9e69890f71a798e46f6bf200cba67c0a25c48cfe1b5c538b63e42b00cdafb1cba97285414e8cc2aa500c0436c8357fa8a9d4f985655eb0ace401a1c7349a734ec5f6e99d3e265391fc1334634f3d32304cd26d949dd23b970559e3a6659be4efd4d24d40f7bc480d67b3df)
(br 120
(pk 7 23 0x497967d4a1c73cec4ff82566e2d39de3a24da04aa506906d3ba8065597833d4acc19b8616299b232ccea9b59a397c7a6a33ea53690c362b38d4a2471f6956d391898d3f6a39c8eb47e4c9b7fc8cf31dac6b2dba6a5068e42fd89db0b734cfc77f073360b0547e3726447d30cb25c9b58ed8545b7f294d92fc7bf)
(br 114
(pk 9 27 0xe2c6926ccd79546d3d1c5c35216d238af6c6297c0187be45667b1ad8bac550f46f4a30f1d20decce2055d0332903a3e49e72c76fafdce07109a6e1bdee2b35e5b634dfa531ab395069fc2d2fb3ef6c6238ba703318bcb4a286f0bd4b2f80a1990359b8b540f7598571bf326f7024a5b3cf966fe10337efa17cdf716f0c0e71e90bd141d7d2c7acc15c5aadf0873e0738cb3dd42fafcd65b26e6fb49cd907192c6c94ff9fc625d7599f0720c6df2b3658ebf0d924bcaad382669c56439c7193f6db4f6cc5612ca28de0b150937e7a4db3476f9672fa33b4f73ba336a93cd2d63ff5f0340fca6c73e02cbd2fbac97f484812b61b99f7f1af362ed3d42fb2df8eef2b247be653ccbe2f0acd16d65a4e41ba6bb497f7f4e69768f72f33ced0523d7d35a739efc4d97da4373fadaaf5)
(pk 8 27 0xbafb4f05bed36b26b7513dddda5e655504dd953e38f72913735e390fc9340c8cab0a43fdfe20284c8dc60bc9f4a34c4fe20de700774e359ba83747291580954e5cdaeaed3bbdccf49116471e05b2f448accef277219553def8409a90787a55eb126394bb45e8f9a03ff2771f6a77dd66fc71e919348ad391fca64a5d4fb05aec1255233badbf8998f1ee531dbeed069ac0f38d35ce6f02b9b1d669b098f31dda674490dd67b81eb6520b23069953574373bb08d802717f232ee39765e59c787ec24cbdc7f9a291b4f769af3e0988964c8a994f7ba6b8a6a4be434ce113ec8bbdf38f3e55807a7f3918f7290fc6dda39d2bf))))
(br 161
(pk 5 14 0xfab35b9b57e8ffaf21f82d3dbe3b4d83f6796cfa920b47393fe79d213)
(br 95
(pk 9 28 0x1b9e98ffe4f3ee1f7be81e4f4a99fe98b76e3a7db7e02d9a647c3499c627c1532674dd65f1d9c66f594d834b33267dbfe67bcc3d59bae4f78e1b26b8b1ff0cc7fd187bd9fbffc3edd4de8903ce33df9dace997e997d011d9ff0844f74cd30bc7a94f24fc35da60d61013786f4c9886f9b11866d7ba097dfff31e72fb3efbde4f19fa57b9decf89fbf0deeb997388ae2bf598bc953d77a4f4c7fcee8dad8944979df4b649b74927fde7bc8d764584c9d555f4edd3712e924bc1a4f1ff49597011ff9b6b75e46e75db725b392ccd29294590929cf9de7db2214dba835cecf978758af4c37349b24375e6d6ee761dc3d10e4cff3b33d34ba09237d398f13c76989f739c685f75ebb79b1ba406ddce2eb93da5b8a873ba9a3993df45e5227a4c4c719f7a6f3778cbba8dafcaa2f494b8a2fc217c90bc080f67d7eeb1c9e6ecfa3602860a7465b74b1c77a4bc855eeb73eaef9cfae325f67c09666c4cfd5227aec4c7b98877aefd5bad8f3f4ff9c87e06659f7baadc42cf0af9cbb9ff5b80ae2997059c6fa133b0cf49664b63b3bf55d69b066e7bf06b7ba7b84a92a7d53b9c4fef5be94ddf)
(br 176
(br 114
(pk 8 26 0x1d67fd933fdaa6b32eeb492ec79bcee7f0dfbe5b0df6e47e7c64cf411a67d7ee72796e5f10381905ec4bf469b9ee5b1efcf8402e4cc9e7d66dc936dda9296c7a67cf1bfcd655b1299f7192a0e7ddfcf37e38e17c070cdabc4718dd0503834d372e86c936a93cde7711f2ff683323dee67f8add7e598277db435c7b8adde2d7e02efa64da1b0396cd371d63cdae2cf8d76c0e5b34dd6e3b4dd7b1ac4a71a17c074fe128cff13b9fc08d0df6e5b5fa28fa0a3ddd63bac8fef1f4894ff2ac4fc7b8b7de3492f0e37b9e9fc0e0843ff97c14e31da6cf89f6b193e2b6066d371ac19db88190cddc028677e13e7fc2f9da7fcfeb75fa28fc38f03dde093581daa2138cc2f73f9df9f3bafd0be475b38a17c19b27bee1937097c151dd5e32af7c6bb7229c6213fee73b9c867d894e3067c5ce27d322b5f914ffb0e9)
(pk 9 30 0x134ea1cfb6e2c2436c5d62f67d7e5b3743b3944915e2d36f6ce36b13e6e9ae64199efda6eca726a79d68f81926a06c687a9b2b1e81c1606712d56163c125d22b7227c8fe77591f9f19ea72d86d856e67e68f6dceeb359f7f7fc048daaafffd073dba45d375dde4b6e20b3f8bb377c2a87aee72676903de5c5857e7b8bca4c4338bdacda529de642f4f6f8dafe3bae9ce36e3661c4b7934a7294ca786c0f42fafc6f07eb36d4d35e16e68151edf39135894835b87ec2f2432975e4cbaf35fffd12314d47f39e78e14ada64ff9bef778b610d8ec3b4cc7987e8933df4836fb49a3b2971acc3798948fa57688b21f395f529dd7e457906b3eed6f96c86f16c680b08ecda37f53a80b1ee2df615f9eed787a294f0db59b9dfc3913c5ebf23cee5f697d5998d71b9c3ff996b95))
(br 180
(pk 0 0 0x0)
(br 102
(pk 4 9 0x1edb7de462fa135d86c767f)
(br 196
(pk 3 2 0x3caccddef)
(br 194
(br 178
(pk 6 20 0x374d371889f42fc2fa7e4d1227c2131131b4eecd78ed80ae25249bc13fe7de1fc15c609bbf1a42fd3e7b862f6f7c199d7f39de47f6d268f)
(pk 9 27 0x174cbc752b4e018247d8a8c48fe61b7eb8a257e0cc2c8a2dea8ec9a3dc47cdbe9fd0a9f6f3691d828aff9987e9746299116e2344c47432eb8a940940305f915f5ffc723a0621eebbda426470b9204fcdc4fb4cb8c71e9a3f7cf32d8539ee56bb0147a649e1b1b576382409fa74f9c5ddf3b85d5b71f89be8645268dbf486fe12579db60747afccf1c3d2f23ddc45bdb21bbc8b246fa7b88db32550492eddb63693fa647951160187b248a37add4be415c761116bf1f4bdbf1e0d025fc2c09bb3e9e078c4db1cab22814c98c534b6fe815c469fedf7f31a458c9f99bc0ee7133a6793ff9833014be3d3b914fb34022a6fb9e49d3378f372f6e1be3c8f7bb8faf0951e86c569e5d25fbb8e452ac4f0252290fea246c53dd316fe9035dbdbc687f6d716f98985c51271e9f39f44f21028c5f61e916473ec4c79e2d1e770488b3f89f528deef1f6b62a06e3f98b676176390c0304b88d23ef88b130acbadf3cdfcfbd33dc3f239e83672ea52ea38539dc567f8f5f8331d859e677189f61b4d3fff4d2a3d1bcab0f63de33dc76e34db))
(pk 7 17 0x5b1ba7b63f0542ff4d85360b1fb6235ba7253cf33233d9966fa4199cd1637bcb8849be9a49798ed2b34cbfc0b7d952285eff86be9a2476b72d82a7def4dbacffacd3dfc7f23a4c4cf28eaa31))))))))))
(br 156
(br 198
(pk 8 26 0x3d3acd937748f538f72dde69f5526faf2edaf3ce526dbef23154e7ba9037dd4d9d23b3dd6ed69136a48fca310afd0a5263b7abdc33062b9f3253e8ea21269a9030f5199775eeb7537653a6c3eb6b7d90d698c56caa7f0686df7b206cab1ca21bbad26529b5bc75ed9f68f33da5da3f374b31c7bc661b835f75bba893b79677cfeedb33dd6ed22f1586caaeb13e38f6743724c4de5c2a8f4c967656f2cae7828cd44dd79486d6f6eb4a3cff363b188330fddae3)
(br 194
(pk 6 16 0x6b88d7107a9576153d0f7db362b4267d1bdfd2343fb7fa9266d30fcd8034dba6153ec3e5a3fe745ccf)
(br 94
(br 113
(pk 6 18 0x14ae27b099dc8375bee6b94a3f438fbd7b43b84d99c32cda6fc37125ed8f3a918e1ec47cdf0d)
(pk 9 30 0xf919ee9dd4a6b74d1e4d086469acd3cbecee5508b39bdccfac87e363ba336c48ce3c3e6fbd9ef5e00e6c74661f83ff2093fe2f52adcee1f35b865974e5f33c1f26dfd154c9f5e495c66b6edbcd89d41989f35f7b21b9ace199f7e01ef867f87dd52fadfc2526d643485f5f954de23f5fa4bfed071d91cdf774ccbf5ec9934de464dfa14eed0a84dbb336e129265a9aadccf7f1d39a9aade7f955243f763e1898fa4c9d4df1dee9b7dd2f87b9be3cb76b24a599bf7c6b4bf9306d32b65b87bbfb9e0243f1dffe9b64cd7cf86ff164c8de9b7e4c9bff7133267bad23ce37ff0b9496fb276f19fc9e9354aa3e2ce3a6eec1b0d01566dd5d854b65a4735a34be1f87fa7948ebb4a91b54aa9253fd6dd35bb4e37506ba71712b1d942a47f2598fd368f33e1b77711c4f4158e777f33e6ba32687a3f07bd6cc9aee9d4bd1f64fba17c3326d643f5507e7dc932613f36fcb32cbdc2b3211957ab263e4d07e6eec4f15664ed71e907ed8bb564eb67d33623eeabd48d259e470062af2ed4917aedd3698b81f955129b9aba6b4471efda017d9f37912b84acaa55d96ba6e2d32f917327665a1f1387))
(pk 9 28 0x9e47873ece3dd75eb75bc263b3dd7615697ddd65a099cc7afa1f591fd6eed1780b48ed7e3b60cdba0b13ab28f3fc39c75b8a5b23a7d919fe5987466b7476b7b8e32c8253c4f6e8ef4e8bb716b78263df7653baf066d8f5075eefa5b761858721fa8e8763db2e2d639baf084ee4602753d0ffc69c70ee7c77df3f953dfb8a7b546fa79c7349b6f2cdbe4c3b1f0f73a8cc463bd2d92d7d1ecbacf86e772ce97d07aee8e3b7eb7b7c3d0147bb4dd71979bb19f50f7be4d6fd356f188f87fbda3d4e3dd64e62c9db708decf799e98377d1d3fb9d6b86b3ae23b2ea46affc8da535be5a8cdb1473bbadf45639b3c39a6d647f6635ceea274c5e77eb1ecf517188e89a76399eed3a63b8f5b87b9ea3d1ce376a06466b8e33dcdf661eedd3bf404bde6c0ea65ad2b66152d7c322e8e213bbc8548ab71a6010ebddacb33b0d9af53e51130f83ee9dbc2e9ebeec45bfa63f3ea3a9f4da56ec64c35e0ccc96877ffe6b9939bd3b30fcc9cd8de1f5bc33ca5b))))
(br 174
(br 145
(br 140
(pk 8 27 0x7b8f45e14eeb2adbe16bc8adee552add62f1da69e1f886460921fc856032cfd0d32f2acf32f8f709f3d553a85486b247d614c7cf8aa0adee7a2faff387d3153edce77ff0eb992aa3bedbd851cdee91af17bacdb3fc76dffcf775e39a17d0c89bb1287ba7cd4b43d17257ce4e7758fccf91dbb1a361ee3614e00cbdf77564dd6b73687edf3ff682167d3c7c5a0660539d792281c7cddcf9abffde5edc2a27cc94bafcc1b73e90e89f1c3bd4aa67cbc15866391ded119dbd28678fbe6f96200dbe4be5e1b7b8f775eb107a47fbffbb53227c3e0cca5d6d2da4c8e83ff45e8a162399ff20d5f759e425181a2a839094da66752bca2e4691adf3c81d963b4b3e5ac691457a615856f707dba74c9f9912b48a0fdbc7f52c6b4cd87a0f9d3b)
(br 133
(pk 7 29 0x9f5239f900b0e679e87a0955f7687b25d6b30daeaba91b0e6ba951267a6cff806afbadf4edd3949988d18a09d8b9d66f7014b4e4eac693ca5d6b37f07c5492f27f54ece2e96ec83d2ebafa679b28b8e4e9f50e62a7da313dd359e9389ba1ff28f5b93c127f2954f7e07cf566743a8e52920d2fdb135d9ff2e21f1cb4e5)
(pk 9 30 0x2ab2853bcd71483599b43d2f3b59e2c5c4870e9b083f278a7a0199e9b598b10f82574425a9cceeb7d230a9973b4e8caa9cceb7f6bad66e72332e3b1d7da7c3dde7b4bfb323650aa2efa7317e7a7deaa45bfa65cf4c96b49f69b1e9d340cba89f23038c54482be98fb4acc877dadfb11669e7303656723e8db491e5123549d1d728ac36ee86d4932fb07e0199e41a94d3732e46435bd3d12295738d174cbb1399ab6675c78a4ebdcf2173d6d129917b4b3e5a7d85f1ea7cc74d48a7cde45639a532d3b748fbf1096d7155399de56f27b3eb77394a8ccb995ee1796de5a56e2dbdc0e46b793c3eba3b1d29923dc0d8067aeb2ec7b1afad23b0ece6c9641cf0b6ba550dbc4a5375fc38e87b65cb89f09e72ef3ddf2e79a3c9e9933c497fd30109bf76ca8b1751df4faa43bafbad7f8d362ed65c2da78144fe71c926e989f14bac72f2f8d59ebcb28e5ba7d99d379267ebad65dab3a9c87738a56c723afb7f)))
(br 109
(pk 9 25 0x27a642ab6bb74d95bc31eb9c5699073934cf6c388b1e725d56f295370871c1e06674c9f1c45825f7495bfc5590e254f2ebb44f9974d6f1cb2e78dce7f81c7b6578b739f4e639140f1c61fa65b6514f59551dc22fa93ecc5fa790cc9f52a912b8a248a492a83d84474f495723f2df364cf68ec72d63ab59dde2de6dc9491df6e751604ba6e2451cade22de6b36e20c1ec97dfb99ea9dbc324b584fb3e9bb4e7279fe27dfbe837a8fb1ae64853627a8a24e272b7df39c1caabab9edef162793e67dd476d675df33e1cf57d8198e564eef2eebc3432ebda5bd4b2613fe69b5309b93c0ab78ef66c6ac94594dfe99f71ebea6ccbbe6f84883797737c84cbd3475bccadfa9c990337df69322ad608b26e72eb703b2915d3ebc0581948d34dc4526b0e7d88b76adfd4c98867a735066a6f7)
(br 73
(br 140
(pk 7 20 0x3fedf0a27c8d1d6f4cb082be9e7ce74f0bfac27f4fe8e9db90dd6ed635e621cc9d4e46c71354bedc53847994f020bede6c21510ff10b0bd77c3b8333a453d8ad6f74c4f5519c74ea893d64cd88acdec6808834f1097815df4615fe18ee27dbd7c3b9f1542f7beb05e74cef255fa5b9abf46c2297b7e6dee1325f6f64c0536fa0786d6e3bf53b)
(br 133
(pk 8 21 0x7dcfb9247dfdf627a1ebee3f2bb674f5a66c59f1246023dae9fe6d219d3e2a53a6cf1db30e99d7bbfe33c8cb3466f27a831c48352d98e9ec59b3495726d2e9196dd30abdde45395f0ebdff0c1d2eb8d9924742af72cf55e4b63991a5923fa8e0871a49b39b08f29c7bb116f7429ce3d32bb69b73906a45b21fa63b23c09ee47a7a3965197e8f7b1acb6e2475385b877d8f19fe3b109bdaabf1ce53a621dfaac2d8e409ee92f5e74d48e99bcfb1cf387746d3bebca8f5)
(pk 9 27 0x19437f389f01109f65f8bfa69b33e555b326725e8efc836140f27b9cede999566f70bf3e17b89064db33e5646733cfe18dd2f3b85400fb4f5f8674c84819678d1cd91f7bf5bacb9dd30fc8c7fecc83af8b28394e5f82acbe64db9b02af3e5cbf9978b49a9c4667ad163feb30a74a773a6c7ff2d3e1591933242bd6491d74cb3176dd6d89252b0be6c2a32e6796fdac2f9ba9e6b6671eeba49f275add190cca4d97aa85064aa67496ddd326d912a650eeb1590d9fafbd9da1bf3e05ac36154ffc289e9b1c9f667dacaa5586c09852105f85e703b4f7f4dd9f53f852f22cc2c48425533bad6d8ff99bf494bf4932e8cc72e73dc7a8d5f8f24954eb0fc936661459215517936ded3ed20c7f95caacd8eecaf715b5aec614aaebda418aaebaf8557b1d33925de3cc9c8d1ff365bf72754db159c8ee64cc9f9afd54735b03c37aa7b76a8458d9b152764791e55b2fba25d59f10a2e4304b88abe48ced5d290db54a3f479ae984ed3a6b136c5380454732320c53e56c20decd6b7758080a29f8a3ce37e613ad75e5c5cf0e3af0429f956cd60df3b0a53aa743a19aa5d71478548f7d887e6c2b723d3df869bcf85b553cdba8acc52514948c832b33e10810a77397c7)))
(br 55
(pk 9 29 0x1d32b577c5e1db77fd8553e7f438f75d0f7017fd9cb277663b99f5f466eb3b62e338a9972cd0e0767d7ee265dd676d2c90772cd82bb31ffb215494d9a2d03237ebf4f8b2d6834637d9c028cb34a618f0ad74b2fe65d368b854e65129175d6436165288579f106740ae275f6e00b94eefc7792988c57cd7417cb407fb99ec36e51e2019dc52ba1ffb73fee4390fafd32459ee14eddac7b9ff5da4a52470e466bf21758d6768f0b77b93c8727f4de602438290f7e5b329ee2da780b5bfe9b0ac0dedaf9aa7659c284fb3d60175c72f10ec297b0bc8ec0f591086f7b85e0e0928a3d6f24caf204ba67f0dfdbd4eaa2b71e72bdc1511f975fb9e63995ff11e33035750e772debc996e87ecc2d26ea49974c9e27dba5586f1f3a2ed92dca41ffdd32210b455eeeb53df3d239b46d45f03956cf949d479bf4a8901d0c65c843b173a7d40f9b512a7c8a5d32da2772291d7f2dcec5d090f78e360e93cbde7081a8c7579a9e27117974e671510bcf737d747fe23b2886ecfd)
(br 46
(br 181
(pk 7 20 0x1545147b72eac919f68f154e9bf761756cbc46d65be102f993a7552eb219be6f28b0825e451553a76e46f7086f70e43e5b23b71bca5d0d90dd66d75e1accc4a4db33c5eebd85756ea3ca2aff98aa2f3b)
(br 190
(pk 7 23 0x6b33bd8eb0a5b6ee517586c8c8635ae80bdde61f0f75f9e99cba3a460324920a079ce65bfd553e799eebf07ea7b719e5f815a7ea22ca2d934486f7b8f7b6d53b547bb71eeba5be501434b7511ee041fbbdf0f79937ddc3eb73b0b718a837b5b6460710bac5e5d46610c3c7)
(pk 9 32 0xbab27df629bbf5d80b897505f04956f265c74afac959686fb4478d786563ab25e07bd87be53b00a3cd8f4fc58ea39dd74c5fe4c15ce5b1f6f724a0f6b03f2feb0e5d1fb135969063a2b590ad64bcab2e86d05fd69855362314d70fe49a2d6d8b10ac390eff9b167805f605f3b45e08d10e0ac4a5f93e43f5b7261472896e48e3ca2c5b3bf33b4f70bf747bf52dbccab60cbc5baca2c0febc553625ea477292108ce1fb4eea20280484360f83b289f73b54a23a74d32ca510d9094b5eef320c41df918f7f31c0fbfffe627d7ec2d55bf281d05f605f614ebd78baa4f70d8aa7651b707b925feabc9ef0e79ca3cf533e39a716e57702bd31dafedc1f3d892dbf93dd5ca89b164c8328ab93df746b4f2968cf41a6ce9baeb64d8a9df0e9efbb5aa6b75b706b0a8f17adec9b0a258d4c9f62324a5e15916798e5537c85b95bbdc74cbd6e890f839d4b9fba755b88b4d5ba5a8935a656f635930f9c8096e47391b0bc8f7bcd8d6206ea3e0fcd936f6dd09f3be606e646b1f3b53)))
(pk 9 27 0xc684fdd79a6ac98936f8f9af3e5119f27c3765ce2e91c5b5d3fa3d8549ad648c84c69c587a7b932876c944c523eecaa1d2f003550d94cec8e6794b0b7c67a886cfe5379db96e3a8cdb91d8e62dfdc6b57d55368933ce46b29b0b0ab317b3e3a3b5b91842b627dbce7d5479f6bb7badc379f79aede47222ce9bf886e3ce3b14fb51e738855409af8bcb614d9473aa516e7278c5df1cefe78a67effdc5b470ef7ccf1cf50cba978a7325386cba0979449140afb8a7933ee2176bec53d58d3af4cfbadbdc0fe529b58f72da896d8a6aa94e419ff33fc4d68f6f984bcdda6bb64f300dd61b28ba9747baacd844ef8f5c44235ed1272ee2671e979c6fe4be924ecffe716b74edc6fdbac86c7315bfe37cbafa3b6b159446b875d88df79c745fa3e996fed4d86dee19e49fff309f1f86759ed52e87e3c36f4dfc876f97596396486e29b7d1d944da6b9cb8b1049752343f33cd163eef63d7d04a6fb46b7fc14f4a4186d1e3300bd3107cefa74d1bccd607ceef8247b01e21d06fa7539c544e9bb85eed2fd1a94cbbe6ee34366fbb96fffe9ab8d900bd35deb6608d))))))
(br 176
(br 102
(pk 9 28 0xd238e96fad9265cf4a73f9dc0e3110a646f6547b75b7a66971a68dd23a5f033cbd36d32a4c551f033d27f4914de6db84f3f82c0e1f3d769a554dc5ba7d79c34f39ceb6e9ca8331b3a64a76d206f6db4cfa94e7d096ffdc13cf573d685626b2f8c6f12d9a0ccf51e6fa89379c1fff91b069dc6d3fe1b470fb1a8f3faa871834933d159af48b72e9dc3ef2ab4a2aa6f691da412e319807a53fd7c163a67f65c833b86fac551fe6fdcb0192d93cd3e251a6b74d923f002a7ef95436eaeb37fa72f810673d770661ad1e7b3d3ccd3f96b4aa83f1b07ff71fd6dd67624c9e6f8b6e71d9ebee4c3bb70ecf6462b471452fdbbb5c65bbe8491efe03d5ddd76bf954f6095bc8d8d0fcd0d9beb72dbb43ffb8e263a66ce71a7754181cf43e1b13c1f8dadb33a3c1ae79a751e9d87aff8dfe99ad342c46f48757f29cd7b61b7380ba640d4dc6d0266aa8d3d3fa1ead3ea68efee238fc316d3386cf12a7937db06f485597c0cd862b70deb7b1aca3b40c96bdb0f99cf735a5f71b7ebab699d)
(br 94
(br 222
(pk 7 15 0x4605f51fcb3b6cece7bddb60b4abca0c2faf8f74a9dd19ad2cc7f47361c7664f1f935a54c5b322191baf587896dcde951167ba24868cd3293da1fddbd418ca9fcf6bfe9aa8a607be9f7b4537b1f)
(br 181
(pk 5 15 0x226547300de458849e638ce3617cd5992a4f55219d30d9547c0b9b1d)
(br 178
(pk 6 11 0x1be693e68d93554ed92238f9fd498323edd35e419edf81b5b2f8895af708d6fff11e924b6f)
(br 230
(pk 7 20 0x495667f4d0d8d34a0e5a5ffb3a3306b4e74fc8078ef35f3b9182c120b1f6c1628eccd7a53903588d0fca4459d3b789f1201fa6b3379d33a767d423448de9e515bcb407e986c2131118342e541f82dd3231886f52ea0ffc57ff533d1ff0f639fd347ba318baa064a7d61bc07ea673f9dc36ffe22d1264cf72aa643f71a78643ed03619adc1b9ac25148d76bac2fb31f)
(pk 9 33 0xfa3c127f3b82caaa5790681c4f86f97c8e2fcae6824169e4daf8121d9a71bdb197894975e312a82f0c588f929cab4a10a2445bdcf437dbc5e7fd129ac0f3db3ebf1d341c723db86c8620e69fc1627a8c2254f6d31447cf175a64d26afc36e9c2356e6f1d37b83889474343fcdb6c06a2504c66472ffc0e8964895463a6f9785f1e4236deb8bb30e1b7d2f83e5e7f07e6d99d3b7a0649aa6952ae9c492f1d06919fc24ac4af7c9adece6e86283f17a948e77ea9e498c4872a55ffe3a6c4a4d4bedd069ff67c97fa60697afd1effe7f3786fb781290da75228ba6056f9eeb799397da4feffe71b5e6123cd75e22cff650687d9f1790c4f3a23a5991d6b3233b8bc4db33d1d23327dc6790fb7cfee2540c8ffe2c1f65c71aa93664a4da6219fd341f3d5b91a78fed675f6f74d6817f4fa8f771989417f4ca6770f9ff2606fe9d986675d25987d7166735e74e643dffe4bed28921b2e55ed)))))
(br 114
(pk 8 24 0x2dc3fe6b2f881f50f4215b2ad2f86675b78ab0e5bbf8aae34784225f9a9fe21ebbe1ef587a6ef5bf07ce30ffb4b7b8940cd2fcc8fbba1fea152abcbb54421b3d6170949e62523d73c81ade1f828365d76bea673e7dfb8b9e173cde69b926625067babf14c7e6eefade2da06a45bc2e56c75ae7ee8c40a2b13e5bc8b328f10323f772602a6a3f377b4bff4718b3ebf758251bdc992de4f22ad8335bb28c49302835da71e96d0d6cabf4787a8c2f021b193a5774711aebdcdfe2653780a3e7f19f8e38a25df479a76b57dad31ed74c6862eeca8127ffee3dcda819fcb72e8bcf7162f6df7b4091eebb1987bb13acee46fa8e38dbb49d112cbecf9be5e9a9bf6f69c8e42178f91d7727d4df474abb43e14e758f47ecf9dccefbc9b3)
(pk 9 36 0x494112e817d4c0d80bba38bd53b2baf21b09d79d22bdd7e01f167fb332e552d948f730656d4e6459821b37ba17cba55473f94e65c4a0ed9fdc2184c8d63438e6c329e9b0ed8f870d2af2e97d66ffeb6d3cb47e0f866eaed07c0ebc9b91e0af778b6e2d29cff6623e6b4a5f49cc9545be5c769a17d0c87e9b2907e3e516342d8fda5b13f89b885f4e329432a69e299bddaeb930054be71bdd0c92638f3e7f1d83f754713c7cbfdf7d69068ee6a47918f5687fe7f0fdb846c687ddb930cca50bcee0d769e8ebee5d013fcc932719beccaad622b5e253948558e4aa3ba9ec03162c23a10915d51e4db36d3d03bdc071acf408939b1d643b3299fd3649a3db4c9a23b6bddd63f4f0228fcfeeb78a464981562351eeada6d36c56f16ef713e9b67d36ccdfffe3ddc602a94fc991d441ee9f2a2c4a2d8954a5378d135b4a2bf29369a6476cde3b768673863b77e02523b2d94c6d169bb43b015b9c3339558726718f8aa99750cc754d713fc1a55613271eed0f956da3bfa0fdafdd))))
(br 78
(pk 0 0 0x0)
(br 180
(br 102
(pk 9 29 0x1ea8802463b6c2a3f7c7b13f7cffb8df66c3d6f86f6e1ead8f68f7ff01552dc6c2da8a4ce79a145c627ef9266d3470dcd67de934927e63b37da4b6dd634d8cd0f5ece353be9dfa64d9dcf4168cd714f60917a3b7c8d5f2d99e9a76b8dcf243669c55e4552c48f38cd6b7e99cea6f940e2cd5b34e7bdf162b726aa94ddf476fe3a11d6e1d6e045adf6e516f491c4cca7694e6934e8f4a9180bdd3e3b4bc76e323d34d29aabce1d96d6e0297b4dff8f6afa894fa1d1d5f288ef7c04abe2bf62e1f5db6f170438d0f9f69ab61dd21d7ddf0cfe997857d63d0de1b631635171623bf73b44cdd0589bdffc5ed2df2df3bcce5ccf3b635eda673ee2c0d76fdac196362e1ddf17bffbadf71ed3e57c7aeb1a62c5b109b8d4cf36f9befe87759e7a43ef48d99e3fbe8ae6c2b43cd37f2a3c278981129df71340c3fb0ad36ea9d1eeb7d43945540db8c3300ae32f329947bdafaeb0c457b13b06e43c73f93d6cb76f9347ab617b7dc61c54ef7a4d3e333df5d671513b9858f16d5fcbd306f76f4d121f2795f7189ecf536d)
(br 94
(br 222
(pk 9 26 0x8952fa3d6edc9f4771ddfd25e77d3466d82f11d4f13c7afa5e7d295506997bb5f44f7fc26f869a7add44463a70d9f2aadd845e1a1620dc1e76f8a71cf919ac1ba451bf1443c3029a79a8f8e348d45d7e623dd7e0fc38664387aa6f201fe668e97fe77523dd54a2fa360d8f1bdcb7510374b8d9f358eee20b1ddf5f85ce513d29d6c3c87a8c3e8cc2a0b2a6f9dce895d8dff903920d3f9ff20d5f0a8ade474f87a71896ee2588f6a22ccf67f3deb0246e0dc819787aaa28a73c37fa03788d7164c05bf1bc3ecfabe2b14190377effc7fcc5492a0f655d7be1bad9664bb674b651792af688cf14f54c3a49537294c5fa627b49a59f1bd34e299e1c5e9906af8eacc37479d7ba7da1c7d31bc9b7bf0949a8fdcbe8135375e27ee5fc38cf4cf09be8de43478d82a1bdfc372dbb4628f17229ea9da1b1f07)
(br 178
(pk 6 12 0x3d378f9fd5c8340693f261b03b8c2f0f87b5c85ca3c1b9dd1dc55ce4daf2bb60fb69854018372eda6835c5483ebf693fa683ee355)
(br 90
(pk 6 19 0x1be1c3738d6ecf8b1797d1d21dbeaf8ac3703902f8bc490decdbe3abf17864f017af2cd443d6fa3a92fd548e8653)
(br 234
(pk 6 18 0x71a0cde3ac2ae57e7f0dca21b2a81cfffa426194ef4c368469dcfe550584fb46794dcf494fd61726d3)
(br 210
(pk 8 28 0x44a7d927b386d207d8abef6dda78946fc24772e893a72f9b16d360c87bd60a7d8c4a7b81dda2160ca46bdb2069aeb1e8ab6f0db8c74d349fb169369a46eb4c05769b4ded907a721df66a1ece303b260a4fffe1edad33d0dd17178aecccf1128cb6665d88eea2c4a768387bad32cdda8b8d9661e186ef2edffe74d9e278e362557ca6e97ddaf6d54090f0cb667bb40fa71669f4f83c36d33147b99ed38f7d8a4c44a2d9fff7d950beebd7fe0d69c94ee324f627d9066d303988cf0c54f53)
(pk 8 25 0x59be91f62d39ec7fc53f42c207b1f27d45d08d67cbc1bbeaa87bb37d678f2558b91d4d7c71419095a7206fb4f8167b7933e5e5528cd4b36f86836ffe07ed32b094ee97cab3fc36d545c3727b4f66073b48f97746240ca4cf37cde747beb1b1b35ff8f6d3d3eed2888337be9bfe4513ffec4a681816625b33cf401e6f5319f52df6e5c629ffe295b0b19a81471e528dbc3d0b145dedd6d88c5f51ca68c1bcf727bb4cb944fb35b29b4dffc149ae30e3576d7ecae99082640d663d11a2ee22f9a292c4210914bb9667404c5cb33a51206833eaaf8a26b84b175bd6c27877a6c2d99547f5316612a245d033ea92cdf444a9aa4cf7589eaed8a4b1d8fe1852513db4a9f1ea6a533dfa67dbacda6620a66f7895e3e986793))))))
(br 190
(pk 9 29 0x2a71d24bdc3ada1d37a2e439c63707fcc76c493da78ecfe657706627908f71713d241d4f049c638e3f28096975afd1e4c397e3d37b58ee5d37ce8dc4f32dfa1c4ff31d80a8779a4c7c0994fe5328f8f6f73a7f2e9dccb1706f0e0df629b7930d39d6fabee240cba475390e6b5fbdcdf771a7920d3d9a83d5fec4cf2ea6ad387af72b07a23d3ef61d7bbe8ff6e64f4a78de09e3dded1cbb93137d7686fb10db067d78931c7b8a749df236c5d6afa53bd996337d1ef3e658b99f38cdf021269c849a45d247692387083d2cf88481beaffc04f71ec266ac21b1277efc653a1a1172ae9fc048e9140726718daebdd3fbb83a44af67f80a3beabe7f3b9746e2dcff9ee02214be1b4a757cbaf6090dc3d46eb206bff5fa2e57d31ec373febf1dbea2ef34abb51e1b6329d3eec5e2fa6112a786dbea2eed47adcca8e3df62fbd307efc7643f9ee8f779be1837a0cda65587dd73507c450dcab2068706be80f4c332f01a8dda9cf5287a1e95aff899e7745c3751)
(pk 9 29 0x15f47107be3de7cb78f9ee67aa7053314ee7b0a8b1119de98c4510de53ad8a433f1df6468a36e4f69cfaba57d9e6f0d547d6252f19f1db379971ab615638ecd40527dff4c94f6f0d39e80646df3a65ddabff2329c235ffd9f45c58f91886e2b3b47a833fe3dc41a3a68ed533bd321c6e4d2b6787aedaf855f27f179748c128ffa0fba6479bcc4aa5b43865b94e33dee8bb6994f9715ec46ff87aa453f7db16cebd3cdf57d7fecb9f62e369bc3d67a4681ad78e3ed155be4f1f1e67f0d8edb45132f5f20dda91b4f84f37a1cd7adef6ccf76bdc3d7b691acf8b11d465589ee841ef8cf9bfb4dffad61bfd33d3f814a6e1eb8d5f53e1bfdc6c4afac2d9e8b60d76c336e7a9afcfec3d309919d4e057a66d33dc162c43acf45ce34a9ff57c930dc622bbff14fac5e94e818e320d35f46f1882b4723768c44d5c8c50489e5b1ba69df74819af0a56c33149e8eef79b))))
(br 120
(pk 7 23 0x3776c9299539c6cb8a669ddda6d363476530df74c99c7245dd226bb13c930dad80a1f14d6daf16ca47e5a5522449ad815f4ed9a47dd26bfa3ca9cec378149e1565b73900fd3f668f2497c7e2b7d67c76cfe5b26d9544f87299c6d6491c96dae490ece46f35ed54d43227c5b9c8ed9f1794dc4c38ecc7cc68b4caa358e49b6556e50ca69af3f8de53713e76c53e72da6b94ca4b7f7)
(br 190
(pk 8 20 0x27efbd918ea273e064c96e51e6ba1c8a2bbf0d8ecfe54faa0988be72edf67c0f4944a7b730e46f71dd354db1ae7b9fce33788c3dbdcc9c94f768063cfb9bcd71887f291cf7bb0de7b83f94622b26d9fd6fce0d8a7e1eec7193c93769fc4ce77b9cebb37887654f1cc768f1bdc4baed3fe4c633416bdcdf9ab7e73f8095b7c3ee739ce83e6264c3e0a6d5b9346c877f1307cf866dbb1947c3314dcf5c53cfba4ad34979157627bdc63ce7f22aa75d9f0c627b99c0db9a928ce83ed7529b5ec130fdbc06ef773a7a4dba37f5e23b9d1e7bafda776c90f7461ec2346e49091886c4f017751)
(br 102
(pk 8 20 0x15a88fdbb7c5b97c045ebb3f87fe7632e653bc6874f62b497387fed91e8e6ebfb7c773463526623638d3ad891bb43b8f124eddc03c4030e7a1dcf5b5f73efed925374ecb63e4711f94edff16f9c511dfa7f1ec768e93372631bc463a40dcf41253ef617ef83eee0ff169359fd5c9243e0fb7c36e31daec7b4f34bb927296e5b716931d88febb0dcd0f6589d1ec7a551fcddca78f7ce94a0d279129263736319b68ed51053bd9fda4d6d38e6d713)
(pk 9 33 0x6e874a43fa9a6b4f38fc14ddb553a90ffdb04c373ff1a5350ea9c375f8fd24aa139aa46852daf12aa714898aeda981576298fd27621bc0db4dc39a9afda5346f6d326f8631287fb1374ffc521ffdc62815c257ff5da4699385f0f0fc5829f3e4c0ddb526fbafe9f30bc5baf6b87f64c6f29b7c0abf5dee93708fb1bb26b769289296e43f5fc3b064cb912a62aa6f5e24b35ba1fe506d36dc2313510a7eff49a9a82f388f3b75380b931448ac989f0dd2623a97db786d13c2299d8f9ba3799735c3f3627a6214adf9353e042db2327c6b4c626fbf118234894b72aa88a20bce49aa7229cf85ba023b26a234d3385cf39ae1bbb1264dc55b79e3c986669dced2fa136c5ffd0c9a6e1b889e716226effe864d37fba3c6f1ffaec0a49bdc5b9b9df1f234d47479fd6f3dc3f5a0d31781e92cf9547dffcd8cd3af7b827c6dd78f862783218b129fc1fc2234f6e8fe1b6d228da1f9a9ed87c7e4d09e1bf39dc6ca273e10660fef8bda553b54f70c2c4bced39322a99beca7b81375266e9687ede3b719ad8d))))))))))))
(br 161
(br 171
(br 119
(pk 5 16 0x13c9f7f66d14db563d2d9ac26718e51c4196da28e2b1ef9ba9f677)
(br 141
(pk 4 8 0x15fe67aea75157ce6c172dda756928f)
(pk 9 27 0x1595f154b5d4af0aacd173d9d536d12b018e97e9473aaadd1d19b0b7e15d80c852afedc05f4c93d1db9144e5ab297a8c626278119f77be753cf4dba96e95dcdf3cf8e0e4d8cf466eb6657bdc8efb1fb1167b82cf60745d661aa5fa55f94c74c6d3c7937242adfe918c0a4715e718abfb74c55ea63d22bf37240e36d1e47df82c12d5f989b79ba9580931f99b74bee47534787a9b599771cd77e2e7a6da41cf3dfb6add4fdbb974051f7ca9d7e1b2b8c7be15f6edf5fc723dd9a26354e8efbe911dbf5f5f98df7ea03e42fb8246c57ad1e98cc2df8a68a20c95fd39f77fd5469d563e3307b661e6e1b1ba97553aedbe035f925f94dee7ecea770d4cf2d9ff614551ed7c0f1c6bbaef8b6fb1a31c0aec3d689550e09f31199ec9057fec6d86de79c649a6442bb35adee9824f66dd23dbac78535bd9a3d765b6974de7bde949b8cf3d946dc0db3d693ff7ece25756ac06bbc31b6078e02c395f09013a55f1ea0c47d3b9f35bc42e725c634753012cc9b38b158c5a2f15d4748321e384fd2a24753bf07be7abe57a6cbfea5d2880fdc8ed2f73cca25310bb97e59b45367abb529fb772ce39748e04f72ff491ca62c756493aebbe239581d763a931e0f)))
(br 140
(pk 7 27 0x112e9b7171ce182436048e5da6bccf6eb6917f2fb8ed2a0b83767d4fb8fc866b8f415fd82ab36722e9b0fa541733cd77dc3f06e344df55b66d59824ce3d790fdf41bab1f6cd1417f563166e996f6d8e153aeaccf7387c728f3af6825a73ae105c3f7dc1afa63058ec7a749b5a2d99)
(br 179
(pk 6 26 0x22e9b7b48d45f0255fbeed38eda4356fbeb56672bc866782c559202b1d85024bcdad240cafa9c3ddbf1faf345060b8ecffb4fd475f1d37e6490d154c4fe77)
(br 173
(pk 8 30 0x4715f5391c1ce95b17d1c8ed5f69c39eb538f5a5547bbf598698e397da9d0cba179ec34ee3ac72383eaf0e7a6aa17813ddcedf3b4f5a762fb80ae299d2a07a65175990d1c2ad5968e60b6fbb8ee2bc7fe783baaa2e76d503c9e9959b9cf774de7c78afaa8de7b05badf9e61b0e11c976ad5e9b17b4e1cf3dabf0e0d3baceecd2eaf2fba6c5e79894f4aaf78a52f51c51db69d1ebf26d4aeed583efb83c2bc7f76aab315c3446667bec75a610fd768f35de57e77757dd1723ef82fe7a8894eee2f4b034c228afc974a95c7c72369817aaec04afa953395c1f72fe63cc3d0505cf76f4a7986872f7e2f0992e0b8de0d52c397f1e1f6bfe676aa70dbe028963)
(br 141
(pk 5 12 0x309d4bc1231013f8e669b30d8f45e4f22f9b9c13ea8f2595d6736df)
(br 119
(pk 6 19 0x39abfcc8aeae72d9368f7eaa478f109d4ecba41b7c3596cd71db7ce6e9b9da775f3c56433ec7a77)
(br 166
(pk 8 27 0xf30624dabedf5b9ee3b2d8c672452253ee94d1d26bc3bb14ce5ed386fa8e64707839a1afc2cf3fd9747a5fb08f7a521a0be01872eeea7fcae36a96338e9cf23e923df94be4e33ecd2ea0f3cf99e6317538c72af3b57e166c4e33b3ee0bd3c3919fd3e856fa18f39ff00c261cfa506d99f4adc8fed1ff68bb8efe41a93f09a4f3b7078ce6973e15b5fa89e444a8fa525dceb7053b3b49cb82cebda7682efc0f6355)
(br 182
(pk 9 30 0x154511c6e7551cc39fec174a1f968aef3430e7a452aaaecae1b2d0593e3c2ad280ab652e89f6d527adda437e783e6d75bf11fd5ef1c6b2a8aa864557dd412a155551005ff3c61286a0779e67a5404e643b580af7016de43bcd6eb4017d0c4ba7c736216f245a5c21cbb419b746f6e43671b7c51d8b45324f3a813cf7b82e94f3d6eb427f9fa4d2fb3b5fbf313cb4627d87dbeea871cd37fd78faaa0b6bff2e7a3f26aa697184a7052e7aab75326b478db33d767edd5ee1e96d6f359f6bb1b4c43fe78cf5a1cc2c6955430e7ab8e477578b7e35626c99eebf78a6702557df733dd7b49b88e39aa812886cf7dcf759abeeb3c33a97e5bda955da2f99dbe7fc831eabeb30fc76adf3c86a59cf03ea221146fc976f8ec831eb9cc6c38f38fe5f73dc8f1e21d99a7a91d75841e52bcaccd78e58c2ad2acd0fa7)
(pk 9 27 0x721caa8aa0a45caaebc037b65d137b14d20fea04fa8d9170b1d5b152aaa187b206b7ac50dabfd4a2103ea757776a95e62ed9d31cc78a3a2750b3aa18d7b3db5323987e39e2eb4fdd98f576233768627af28bc39ed4fac51859ed3fb0733d1316db96e5b1b39d5418bdf53a81e598fbf6a23d96fce2a5f87b665b7576b6f9e3cdb475e736accf71b1ccb4eb1ebb0ff5647bcc5506daa15551f8e23f58f7d35ce475a59a91fced20d86bf9dc60b015bc39ec684dd3de7848ea50d42a09791db4bedd8832ae9c8e64c05f1f91994a0379b4e3b57da5e41bc2fa73308623efa4579ad15f553afdfb8b42ab096fe84da56db7daab14833d8f4c405a22b79632de3793c79556305cd77e153a1e3afd55bec20f0dafdc718a6369c511f9aefb9686cba8f7df3cea7682e3cd7c5551a579fb111ebe72e7320c393d14454550ffee09294ac5504a57d682da77713c6252f57b8ea2b36bcc3e0b8e1b5d8c4c6d17db39b)))))))))
(br 159
(br 173
(br 175
(pk 8 27 0x10e1501cf128e5e79265a017e94975f997480d93d8c5bafa84c4ddab07c72dd3743e394bea7c7e26eea02f39b25f2b8e5a66a690fc7576a41f1f63f4beead584d7e9b079ee13ebca5e2dd6499ad851ffaa74d46f6350edd03d76e28f5f8087de6698072128140436fa9e7a887ebb758e6152d298b8edb2dd7987dab1c84e65d4f529d1e955f87e6d3291497ea9c15d50345d765a3afa51ee882e43ebf43103314ea7a6e2dd883d3450c154aa23ac14b5768f1db6ccf711e7a5538d30982dd66b76b62e714813dd1ebf5d9db051dda5073fa6e6b0ff175013dd1e34a12df90cb61c75f68f734d6ebf1d5d9696dd2b4e50867b7e782fd3e9f4cf843f1aeb92ba3c57bf16f8933e28a27183ddaea0201392db2af)
(br 182
(pk 9 30 0x6bc57136477e1fbbd1c3dfadd641ab67197ed60ff392f9c9e809ee011a7a5e7b07f083f0320f8988f48ae1db47f476ce23367119b3a11a614da06f6c67691f87dd6799d9e9e6952b8e54f87ddee7fa1aedb094bf4395dd7b9077367dbdb739eeeb1cc81bcf0f95cf62634ececb863fa0f4a0fcc729ccf09552e5212ac517bf4dd0e62c210661f0adf99cf7d6c2527399e40cd669f29ecbf3b099497fa4a2f14632066f38c71f99e6f3cc7da4a776bade607a521c14fe60251039ede7b1613d6c267181dee5ff9db4a38d8c138465ed38ce4f7a9f7561da197e4de91f7bf79e2b9c9c66b2781c56450d77e29cf6edd7fe5fd907dcf8497c2417a89a7cf29a467871cdd9e9d43df6cb43edd04adc4c1db573d8f4dc3f1cd94a271f590fab1a7b3f41ce93ad6d7788c6b58ca1faded6bb3d3a9c8b78ff115f9dab7d618f)
(br 196
(br 125
(pk 5 9 0xfd360ab2a56928f7827ba3a39f4adcb6bf17b1bcf)
(br 135
(pk 7 21 0x763ea3996b56a9cfb099d3bb2fc7c7254f3609b747394056ef992f80a6f1c9edeea55e6092eb2abeb61eafc05f3b726df7b2594dbacb61edfa8869ea5b6acb4c52ffe6c2d9bb6cbfff6c9bdd0ac1c4bfd379b499e51eb26f44120f55ce3b233dd36b08b0f7e5e1766cf3ef595da3fe8e32fd8fcf)
(pk 9 29 0x1afa819bae6dba76515d8f33bfa10f4c8f1f0f7d59e74dee4be6b2f0570e2f7d4bf79a7b20285cfab437bef2a33ba68f09beb1994736e74c73a48f5b9a6ff9c0296cd640cd7f56eba602d2bfeaf304aec4235f7ebd624d033ab5e3af5d2f784ceafb2cfb6145f79aed59f6e713efa3b6f6d763b591375f8f90cf35a0b9d654ef79aed2a82fa4a72ae593971d229683ec61305c72a59907a2b1cc12f26bca97f36027b82e7d1f4c968efcf08f6373944c58bcf76e9f7bf798ea9413d62e1c8ed173ec0955f52bcf3dd64f33de3ccba4865a99718c652f78fcbff5f8c6a2d05f4ca94398bff506576c617945a64b474160267ca7652a1d17739c75f0efcf114cbd5d7f588f3b25c7c87f2e57d0c2bbbeed2a3b7579eafb4bcc0f90347f7c39c67b9ac9772e6c5de1f806d17dd5f218254b6434c39ea54732d75abe3a1f8ef6b72e511162e357d45ec64cf9e59e70c65b359dabed2954c9eee72887e8bacd29de872fbb8728f23d5fef7d79eb2e71787e6307)))
(pk 9 29 0x7539a539df51ec639d5da761284df4995ac2134cd3aefee3bcc863eb1715c7ef27d0b2ca2e2a0cf19949aed2c6b471573b82e3b4c91989bdf9ad17f3c3b39f483cfa3b2d31bccf703d7f5c9e798c721f96ac869f5a775eac5b7d6751dce66c39ea51238f3d45de784de5383e9e43a2fd30efbc9b31d7c0fb29441779ee9c7a063ce3fe9d56c9b79ee33abdc5e75b70eec6210ece5edbeba6972ddf5760fdf96c5e0794788ea40d171dfbced327b82e4b96c5eb72bbcf6b18f484e9f0d7ceefc2683226fccc250da6ae9b2dabef20e79e29eb5acf518b17abe9b91a7ddb9671d7a608d011a3fde0f42beb17b4f57157ce23974cc2505ccb99de2cf72e780a543ed62bf0ea5e779fb10e5c669079de779e869de02779ee119c7b3201ff3611ce331c56e52a4dc5be9ab9133d7dee73a6697983dde9505db8b7ea87610d25c04bb77baab90582e2157d84bc713b6afa1f7471d93ccec5b74d2ac2b7a52bf1ec64a718fac76756b612bf1e6779f177b))))
(br 171
(br 145
(pk 8 22 0x13635035ca5e9b9db7efe835bb3ec6673812af7b15eba75af4de1cf72983b9db1466ef25bc5b286a7fce2c09bf0af7bd201e6ec9fbafc17cb72b9a2cb5399c172edd33dc8a5590c722bf4bd9a5ff1ed1fac9b75a3c357d3a32ea61db218d7e4a3486ad8adc43d7decafd4eb21ea9c957ed3f9136f35795c714cec28211b5347438af4dbd908d3ffe564792da3c0f875d9eeb73bf4d7cf37e3af49dfc321c75e9e2ef215591d47b447a45c18b0e45efda4f7ef25d7c4dbff1ddc537d7796ade393cfacff9c6f265d2afb9cd3768f590d)
(br 181
(pk 7 25 0x2b959ad2fa2e7b8551e0969cce9b57dd33ec31757786daf91d6c8e27b6bdcae8f33959b915bab2ea603e1aa8c70507d96ecb730aa3c40546cad2e3f79748b65147b18367465cca5b057157d1c1b31a98128cc535b05ff618c14e945a3fcc57cc667b779efba3c977f0af0c56dbae99eeafbae55d)
(br 193
(pk 8 32 0x46677bf099ee7fc3fad8d89b61ca26335d1777df973c97dee39bcf2fd6958128cc62c592fd7c0d6fcc7364dfedab0d8df959d544a65afdbcf0db3dd19a6d96383de395bd97431f8d94bf531892e7b9d12f92e25c7ca2e995a6c72e72e9ee046bf61334cbf1c86d36bb23a8b9d945ac614d6f628f57c2a56d39ae5fa885cb28e615bd811a132d6ac62f3d36fdaa705cbf631a70e5d211fb772fdfc740f528d349463af974f7851ec47e998de6ae0e6351c8e1095f99bb6e321287b8ce73cf307819c3936afbf794750cd74620b842538b5281994de2e97c7fcad5f770ac8cc69bcf189478974efa712dd463e28ee51038ade7bbdee4715caefc69c96ee071c9edacf3653ba479e90d)
(pk 8 34 0x14f6496ea51430995ccf46657bf657decc6152e897e4af84adc2bfe6198f7a4ce65d768f3d2be0e3a52ad0d81d29d5c9fc81beed8a2e390253c50a7ef06d7cdab71621333c2a3aea579ecae5106361cb6953592efd8fa5f2cf4c15993a7a4f1a7df9e2bd81fbf528c4fbb779e021b0c55f35bf66a8547377adca37e8f0f827ccd21a57ce9bcc9f7ea65f94dee57c1b5b029ee8f073485436ee7a25ce9db808afa5cb2b6362da88211b7b9ff16d76ae79e91b1214bed2f3299ff16d456e8f5bd7fe7b9064ef69bf17e315bd6e7338e934bd9d7cf062933ff172bc319cf3c5d903828ef514e786cef7b2061ca9976589de0a1329f2e7c5de6f6c620dba9e7a50ea7d5e4a71cd93db1ebcff6206d8838e7e2c72b119abf1c2ac59fb1e85c5fa18ea3adf562dcaff39b))))
(br 166
(br 181
(pk 8 24 0x94d8ed5f95bbfb79cd3dd5f25497fccac097fcfda889b198f59c319c93df65b81da754ef32dbf844ad381e692ed215159a55e7be34054db5994fe4bb9cf728c788f39b769c71bafe31f9159d79d32f475bb4dff96c09af935f6514d9eeda65253ba65b6db2289b51fbc3dda5bbd325cfeb72d84cfb77e1d2039540c92a1aeb0d9a2c51a7c65e3813de8b8ebe9b4e392d84db135959d33b67da692be62b9458c1cd93b0b39416f333d361353e3d10b586ca3e49a31e1799f65995477f2ef51379dfb6928a39fb7799ce30aa6a3baf3f8ad19f99ee8647bbcaf0999de63781283549d6024c5e6f3fb1370392b1e573a735368e57936ba25d8b01ebe477f144fe8e49ad86bf27fef0c54f1)
(br 193
(pk 8 24 0x294ea1ce38a9a72b0afb42fc14b64565714bea23b63b78d5e78dd35d2949cf2bef1a5174777e569c57b1145d5171cdd3778ac340e5f99dcba3c1a023b0a92ba715ecfd409af9b4733aa886ced33f786bd5f360d95eba7ec73ced288e68b855dc1b3bb2873cce9cf0390cf310a6caf0d855a207a58f0e06abe2b778e6ddb1de3a6c2a0bbf8770d959458eb0e4ba399757e33068fe76162bc5b0e672f374c2439d7cd3f7974a200e3d4e769363c9a65d62b2abcce7f012db6af8af39bf6e215e0a62759b0adb4394ba2e0681dfb3b63)
(br 141
(pk 4 7 0x1841ec797959fc763963)
(br 145
(pk 8 30 0x10eed15fa6564f09bccb6ed0db5b8e56422f4b623b61c6d7ff1c438e694ffabcd2c6e20f41286daa5d2dadc5613611d9c75f10eed596957cc59e4f51e5657c4cce3bea00f8715f8d0870f93ab38af05f349c581b09c234ad19abe69612939a184f2beffe66c2bce5765d5b848af3a8e5bb64a4aeef34f6abed504a94060f5da57c390f1cd2c6527957479d754a509c2813f2578ec12719fe01adcaf5382f233bf738c5a4c6af0dba679ef417cef7775026c886ab3a75f2e91f0a3c6a612e2958381257d3d8d3fe01aece3471c90ebbe9a3cbf57349de5)
(pk 8 25 0x1ff23b4897e3de5a48f775f9a618bf8efde01078cf0af1e34e3d295804082d84c61cf5b8a732e5d778f5a5e59c1e8bfc9094ae05c66ef479fdf86c2e9d3c376839ea1ffea16f32181e7f77aec3f9598b2fdc1a9e4bc24b221bbfee49adb5ff808bcce473eed25629c92add3c365010b616be57c1631f500c73eeeeb70f708ce777dcc7a43bfcba8e416035f5f95c56863adf96f1ceecb29cf207cf0c00cadb616547808d31e915fb238a91d9cb2af69cc4430961484ed16e3915e33dc89421dd615b905966ddaa1aa3d946c298f3aa384d715a75b86c2cfe5d04b0ae20e3babec20959466ed15e7247ef1b6c978dbde3fe6f103f31459e019b162cfeed3cc4c52ee5790cacc617db9148ecee2151ee8801f6bf67f3fc3ff572bd1998b5dafc0e769b)))))
(br 174
(br 181
(pk 9 25 0x3547aa2296957c39e9bc291ad391763296c985fde41207cdab25657d66e2bc824d29964d972b876cbc399e1a9929cda4a70fc700c8368e861b54d4ab274d8a38b6fdbc8f4a6b76a8d95d362f04f986d6e3b697dd63a6b1c8255c96e3e07288a4bda440db54c29fefccae094ba219d865d8caeaf8aee757ccf384bb1a53f703206d97ca79e4cca5b7b9e55f45329eef33b2e8aeafd915e7b95d8456b26ebf9b1537ed36da528af7915ec5e6b27b94dce731fb5336b2c70a642358e94da74a4393f6e7531cd94071f0d5e68734fd8af15973d5f3cfc8e63d1da57dcca76512914ec8a5751e8ece758af515b8aca564723abb30a4bbf8a467e9e92dda54c3a537598b54e518fc4513c8ac72ae7bb493cedf33b46c8f6d23d367ba2e94eb8adc86de62b7fc763b74ea7d1715a3da5d6d6693fe1bc24d2d81d85c4fb3593d36f353efe3fa90e440ecbac123097749715f76d9e72ce92931b88d2c8e4f791a45f56a61e9e2a98e76aef5)
(br 193
(pk 9 27 0x14a7980e3e43f51aea62f688af0edb28835ec577f0716f7a71fb53690296db114dc544d5ea29b688af7253b4ed2f69bb45334df7873f60f1ec532d1ebcedb43abefd8363cb6c6cacd23ee09484a577e21d237aafcec179efd45be2ba3efd5daafc39b5fb21e3872cbade1c9a643aded8e906959b15d1fc73d3c33381476a9c36d966857e3c5484a3d528cf69c73ceace4795c0352e515f88577e7fdda15a88a708d6c4da122986cd8d3eca0bb653510ad0c0d8f1a54c1284a28f11450ece4399dc40afe655d3294dc5ec7b04b88ad14e25300c3e8ef2e0db7bf319731691a14e94e3d3fb49da566e2c0302b28a3a73fa063b32ae9b4cf7d55e651a7ea018ad7ee20a5323836db13c72052db6994cb9da6c3e073bb157cf62c439e6732e07b49fbf36887e015ce1f86a1cf33bcfa71edd3a674e468f5ba5cf0fd4c5b9b34baabc9738c5c074d7f015e7763f99771696155fbf3565fabdb40ff9a69d8846f536a699ce8a6040514c29cadfb5163)
(br 141
(pk 6 18 0x7aaf9d6dc5e7d944040cf0b569b439715fd1e3aad8e45e5df3137a8d75f3b0ec759ccf2b9af)
(br 209
(pk 7 25 0x30f6ac8751b3d0d9e96cce3a5af34d89be730acbbcff63dc6a4b9fc1adb9ced70e478bdad38d8eabe6936ae21c578d4d7614747b35777e7b01fed7ecd6675f9ee1cec2b46603f21db370a0be8cc427b218ef44cf0398b)
(br 121
(pk 6 23 0x1349775875bc03e64efa4d39c87d0c035bf96140e8ccd25e62ccf21cf47efccd95fd13459d7e8f)
(br 145
(pk 8 28 0x4d8d17725fc2b70d457a180669398cbe142bb8a52a9bb542a29466ae26f44e8a56865f44f45795f2c70eb3915a72eacabe53f154aea0251a876cb153e7fcfa6eb70a8538066c4edb6d5e65572d0150e29d7cceea5b6aea9f563a8877b8dea665caf71600d320ff68e5ba7b95ec95fe276a9403798c5430f4864f0d9eeda1ebb574846b5632eafd11cf0efe0d9fca56f6893dcec27bcd95f2947c45914afa1d85da094c2d2ce57cde7fcaff11848a27c129dcb4f55c9b414e39e339cf5f3cf267f9b4b46a06caf0c7cda65cf7699b03f947343fdf9073d71474868cc3d01974c68769d655f07)
(pk 8 27 0x29f9d7dc4eed8ba8de393d9e2eac970fb724254662e979daee1b0250f6dcfefd99c1ee7aa60250da53e918a14f4fecff5f132e9f8afddf8ff9624305ffb3fafc54dbe4ac0333d3dd08dfbbf6025d5b7279b70d873ccfb9ec280814efbbfe2146644a7b6547b8addfb0e799d5c0adfffba78614ed586d6efdbf4dc39e8ccceaf80cf3a2073166780312e438db72bb21c14f1ada5a67fc8cd8b3c63f20beed3a561592e928e6ca5a0706cf45f84057b87b7e10654ab778cff873c74fe65ceeca5a5bc06ae25d4a019699da21b5b829e5f651ab0a03933a2bf3dc2a77344a657710a72b0d3016df29c07bb06cdb6d85cfd12bbaaed94ee42c280bcfa47994f48f4ff8086d94b7f60bcac14f6d9ff0a9261b2d615a2cb5f8e9b)))))))
(br 175
(br 182
(pk 9 29 0xda3a1b60d16a6398351d0de16c4c5fd68a5429c7aeba5058db39e0376a53a2ed89b4c595e199e5cf3fe5a951e9095ed8ffb5ecaeb017b1d6f7c4eb14fb5176165ea4d4d99e0b4e7853a5f3c57b27bf66d755216bdd906f0729471873f3cdacdbc2bb6c43ff5aa14eb27b3fe529cf059af717501b8a00fd6c2f6e26d870634a35e04c152fafcdaddb3feb34acb8f5c5d40f1cb44ce7b43b540544d1133a4b7087e05798f6ffbacf6cebf60dfd167450e3a7fcbe7db8a2ddff8f7761eeeda4a2ae01d6de37138de61ab08d305bf9a4437e6102860d885e67bafc0401947826eb6fda6815ce7bafede5bc0a47b6affac050383c528b9295fe746dbb0f79abb1096fe6bfd2368c5d2b1aa41be234178fafde652b8a671d14d2d3e3631981e3741cce7b68d29095c46c386229bb721f86d7e62da2298ad28ee10e47baec757e1b7d6894694a553ed1856c36dbcd79afdfc7bbb57e1ef641457511ee040274a40237d400ca68a36f47872698b6feb7615ff12b)
(pk 9 28 0x3d9b4b6bf28beab90aca5158dbf5c455e28a7d645cc449bec5cf6545fcf0ac7ffb23fcc0dcd254ac205f5ff9eed758f8992b522915eeb62393aca46c4e440cbf511c6a6d5b68731e86478b8b903053744c28b6be9ee0529f5e45d481cab94e2e5229dc5f38f4ac52da632e206567b1e9cb9179557ca4cf758a8bff528546294959cbbb4f7edf514a316ac3ef6c2bb0a22ad5f38e5b13bbb43f43689c4ae2f47afde32b25fc27b9d3d2da3d7ec7b96252c285797da43eb8bce0ce0739292b3dc0236bf61d881f9c856dac28086ce9bfe15bf9cfd5e7a9b83f1cbb86d1722f24dfb3fec29fda35f15c87039469028e4acd2ee7b7ee640db0b894de5434b6ca86ca5da56fdfd0cbe95f8151ec29f6e2bf66d4c9edb4ce273e92199cf6521f0a74456ea7b1b0f72becdb21ce87b110e69dd76136cafd6e62cf776b56133dec7440538ad2f587c75f84d168cd170aae2abefd8fdc568e22a3b80d840eb27b689cea66c3e98a1f0d4d1614e72eeadaeb2cdb6c2c29f774040e9a7b3e958daa4edd126b440e02a9c8667a2e1b674d4ca5d63f0af56657fcc3366895c0ec29edd6054dbeb56ebce2c87d32ed33dab3b8094cf6f3f4569d))
(pk 9 26 0x7c75634c94d34f656d3da5a6bc07b97184ac62af75388d40c038cc3f3ab4d723182515e9bc40e75af86b74cafb4589e8fdcd67029ebf4a2dfa6d27b010299d4a8f7695c74cf54ac61a4d0699d1e1b010fa94e43d012b6390dcd57c62da375b4727757dc4d7a23c87fb50ced68b4a6bf6170e30fbb4af3ddc4e272a535f99b1c66b693aa19eebf3b375ce6368b7165af181c1a018ace842189e5cb12e794b0bdb3ac8d950a672b60cf094d0bec99ad1e2f3dc094760cc2d350e77494e47f4c7a1725694ea2a1ca9664c3360e6dc7694e7b94a94e3bdd0170985a47332524981db8ce6680a29b9c8fa6c9ac2ca52b6da0736fd34d94872a67fe2fd86252f386cae8f1c8b6a69a1cb68eca532e6735bb536f714d0c3152af06286ea0bb640c934a71ffab68af91a2df114c735f3753c303beef6c58f6933fbf14f19ff299d1d6dc1f30f5797433d37936b74e9b9d29c629b791ca884dd356cb73a4d7f25ce75730e91db1fd))))))
(br 141
(pk 9 36 0xecaf9275bf9c67f73ba62bef38cdbf5bef33d95d9f695d82f34363157c0bc767b1e9c672edf449d37b62f6cfb36a555f1881eeacb83466f786d1275b17b671abe31759b0f6ccd517c7876423fd909adc19ce19ed0e255edf4dd66b7c8a8913eb14ff2bc87753b925e8f3fe3157ca6f3caa5043ce491d7d7799de5a4b64f20fa69909adc36393ec99bb3bce33699e577524d0eeb197e99672a8ff30afea620f59e92b37384c6274f7dae1f5c33d4db9c26eb7f1ce75719e96a9f13d6fd3062b2ff4f2fc33a91acf872e9a9f7548d1d1b13e6c2169cffade996fbad37dea61a4f5c66535d6d1ef6ceb394c8c5f52a7daec17fba307f4df996c76ed3d0fca5352c1265b73ba60baed667f468736ae295f7b3d20d6439e65c3f6aca4ce2f1dbac742c17adacc260400b24ae5eb156416c981fd32884c05aba5a24daa516c6c9221099ff68a948375bee7c055f16fcc71dbe10ecafe78af5d)
(br 158
(br 181
(pk 7 34 0x187b43c8162f9bca5f1462bf9f604a298fade3ffee45c73ce8bc7687f75b45b891fc18b7f449f6b787ceba717c0947f6d1fc73c76458923b799d570ac5eae4daf38f6c5d6689bde57d93b6befd87b2a49df0992c62b305bcf23)
(br 171
(pk 8 28 0x124f4d718a2e6d592d58ad5163d71e1320cb6d2af87acb9666143da5e98b10254d9aef2ae4a5afb3e0b84c5a9b1dbb14a7a5a65ca6315979572a3be1d67814e7529c1736bcf0110a6d65e41665e06414b24f77c935f0dbcd95e4160bafca641997b6c491cdf72bf6d90667bcc3665cf7bc65cebd66d05d647aff8679d47ba65a6bbf8878f4b173ccf45c1757c966fc979599505a4bf3656ca7f0105d666d05a25653c2b4bfd83bbee99ff58a876e5244262d5f35dde5935ecc564bd1)
(br 166
(pk 5 17 0x57d68bbc84c3557c3f49771dfb42caf297ed321b4d)
(br 119
(pk 5 14 0xebd7353603f9b89373e33fb57e689d96bc65700c35)
(br 179
(pk 8 31 0x5fd33b8eca529cbf37cf48be6733da2b6d1324ca0302bea7fcff3d29b29d392ee75d23a7346e8f4eddce7bc5cf1d4f54a75ddbbf67d5ca468e1bab3cef57927f0d1e894f26aff563b8eeeb68adb572cfbcc9f323c1c39bf0296c9e7b6900bd77d5cb44fb374d7f3659a79fb66fbb94dab09a278924df179e95c9eeb3d9c55e0781ca5e77669dc4b177d1271771dd982e1c536efb566533b5dfd3798ec176ad697e3acdf3bc91d8f9eca6d2f3ef0995f3605fd32cf9fab8c1b66df8af920700cf6cfb444d3d6ac26ca5e3bb8d6e893a7c4b51e9b79e106d65cf49b36ca018a676363b9dbdee21b25c39e7fd365a418f4e3be0761022b85eee163a7348f1e9d3ed79bf01f3cdf38f5d9)
(br 123
(pk 0 0 0x0)
(br 173
(br 183
(pk 6 23 0x577dcf472bb25d6da27b44f9c56c3d4f09b3e5e21651da5f84bb2bdf9e5edc38d67896a255ef352a3c773b)
(br 111
(pk 6 25 0x97c0a22d17deda55be7778c77e993f8a95e40f4c84d66718859f1d87ad59dd9300a5fd32953e7181ced9b0be53a54f6211d84d4a07acd9fea2bf9e8f61)
(br 139
(pk 8 23 0x523ca2ed58ccaec2516ad2aa7fa8391eb8c7b855dbed145f0f59d17e9bc9f643df9d3d5f535c3f4cf69e73e76aff7428f68e55e2699ce257d4f4f64b99e89ed27b1a15c673de28be7bdf01fed3d771eccf4f9f61cfda4587bf26534bfe2af1c4f4ae14e0715f3774510c5ed9b01472992893cafd215d45d371c3de3ac39d55e570996ddbdd6b15a25a757b4aaccec52e73b4d512f931f5724f32fde9a04d6b56f64dd3e1e8de3b02a253519bdb09a655e75cab3eb3bb)
(pk 9 33 0xd3d44df689a753bed33b4f7ba6e2ee521ebd937629dae368a2e0ec033da337dfb4cf644f6b9e6bb4dabcb2776927bcc7e3bfb64791eaf5b9c65174d9f1d8efdbe79da3d5df93a8ef7ecf8ed236546715eebc56e4f74de52a7b4792e13af8ef3bd5e679a52cfbc8ed9e4784f74d5f1eb9dde69aef23b66f52bd628067bd599b6dcf43ab9ea9b386ca1ef11bd65dced672cdb68934e9b6ac39ea2cf876a2e891064af5933e95628065ab9297fe4d5bcc5f0f6333a9dcac69f8a2fb56928ace9f94ca256de93a674fcd7ced389eadb4da255f67effcd59e4f5ec136af448f073d5f3ededab977bb0f41c2bf7b3e07a24cf58ab7bcf2d9def8d7bee990b8eefbac95e1ec66ed35cf3ef3bedb3abdf580f769daeecfbcd5cd99dae70d74d82fbe5173adda57fc4fb1db09bfd68cce99dd9c67b15e78d77b798732a3bd99c65257ad))))
(pk 0 0 0x0))))))))
(br 139
(pk 6 20 0x14a2db9b5cacc2a522b9228f526f933e6214bde314bd17eca64db2d5bb824165aeb1d7d)
(br 166
(br 181
(pk 6 27 0x1488ebbef713f6cb9f523b3f9afcfc869d4f9418a59dd677d28fe2a79b8a885be2ef4a8c4767bd90e672865d2be67a2fd5d31e6a42c2efed1816562933c902cf51ec209)
(br 153
(pk 9 35 0x1341f9fe27e13dd771d321b23165e734243b40fca79bf7859f1acc4cb7618f18e3cc72b152519daf38eb243e13cf8cd3dfc985e63980b89f6b318a952aed1cb4e8334f515965d5c457d64771df1d865d247ed3b28c5d62bd1b7c5613e3feefca51ca5f79afd32d3ac50d84d66fdb8bee2b757f00539ed8946389b81ecfa6456f2df2327ba91dfd66ee97da7299eebccb86afbbb5fb0a8efd4aed39fc124181d53b7da23b00f1e6afc1b738de41e13ca881f873d4b1d35f71df9b8bad25662b59ef0e42a27e509ebffbf132e1055c65fabe8fe652fec3b75f51dcfdf9959ce572d884f758aed7ece395e6c2cff93087eed4732fec97b27ed95fe167103bec4da367b63f30b3aec8303a78efd2fb31b329519d94f236a53b95ca2bf5da640e93e71c12d38ac4f0b3c988af01a9)
(pk 8 36 0x3ed1f979bac491ea6cfe8dbe8ee2ed00c3f09b798e7b481b455f33cfb693455fdf0ac97511c5c9be4d88fcfe68a95a6386fbc8ecf91f255f6145dbeed0fcffd67549b1492759ff461611ebe65d629067fc121cf25c3f18c5c8a38b1e99c03791ff4e1532f7b0feddc38f9a357839b62af8869439e471b3dcc58a05f3fe69c12f7837a277ea99c8a3975bb84c625792a163b0456ed926d50dbb81e6c74bc97f1e3b02528c3aec97867208dd71e1c16b71dbc9cc0e7a8cc12bd68c2a41bb8c56e3b7576accaf0e7bcaedbe12b14d88fc0bc276a556724347abaf623138de6bb1c9157fed3cd4e7959da75c73feb6ccefdbdb4a9fc1fbf616471b23f9158c6c8f33cc6d5f28ac8240333bcb7d95a726d3c34d927184c3f7b69518bba9)))
(br 171
(br 155
(br 140
(pk 8 19 0x1b36cd89bd6cc2a1dd5a64fd8ed91366ce7ea67b57b1167d62e06b37bc13efe641af4c569b0f9ad69d67229437e37b8563a679eed10d9e9ee3d20c3533c16317595a6dfb4d5958ad59690e39643bd5de3bce744395113272b62d77d7c0f099a2dcbdcdcd721ae9b3b9f0b4e84ce30fbca18393ad592e6b96bf6b34d99effbe0cf8da96be7fc7472eb9a3d2ba381eea7be5)
(pk 9 29 0x32f3b49ff3fbc90da21e959ce16af92bbe6b85436c5745cfe67bdb18bcc589ccd8f5e0b92469caccbf54ca54169cf58a31b32cce879ca7fcce7b8086faadb1d7d3df57cb31f799fc734ceacdf06afa61b79d2c39ffa854e487158f5b40ad359f6ac2671b2c397f1e52b4fbfd42a3985736b6cf757d36cb433c9e573d6967ccb815df9a26e9e6c7dd370f6d9a719dd3a7c757603241764b7487be65da2419ff0d8e80aed6fb33dfbcd5689ff0a75d98b20d6f12aeb8729ba64da62c4daef4d689e9970a837bc518c3a6ce67b86d9a23534a19a7565a33c565a1332e7bd7d62c7169a45a067de8bb5689871c5acc8bae8f4cbd65982e6d313a6f3be8f34ef7ba73c5665ff61effb77a1db1479b5d326bbf7cdfea023fefe951df66861b77cfecf841bffdefb914721f188086db910ac50486ba21e8132b2475df4d8f64779dfab599685387b36419b5d62c4cb9d62fbe9518843e796dd90f7c91f940475d918bca2eef8e75779bfd60901477fcb3fd95f4351))
(br 102
(pk 0 0 0x0)
(br 113
(pk 5 16 0x1973dde4e318fec56d12ff4ba824176ac26faf349)
(br 179
(pk 6 24 0x4bebdc056e7921df9068f57ace503ccf68a2eeb162074e79ff1269404831ebd96789ac567f)
(br 197
(pk 5 21 0x17eb50c6febcf2dbdc621f74d1de6d23df126d9654b6ffb33c530910e1da292ea3d)
(br 190
(pk 6 27 0xba5fa7abd0ca641a381dbe2c40f013fbd82d715aab77d26aefec7a35f45d3752bfde2eba7c43dcdeb49)
(br 193
(pk 5 20 0x1d6468a86d90943edd188b19a0b2e96a3acb56531efdef33fb626d)
(br 206
(pk 7 23 0x3c867f96c54b1cf2fa7ba982e8f6fb8adc530de5af9e45ad384d4e69c13852be41906a6995f076f80df937576bee75fb28df0e57cafb2abcb64199d0c91b4a36fd3cfc51685cf31e6aec2be690cc5d5a21549)
(pk 9 31 0x65df733d5f038251e92eae2af6ade74969eeb78c57649ba61f738b52a6bfdd1e2c4836e8f417756c4779dfa7f60b8f52576fa310ffd285ac9fd13e6ccf57cae127b12538caf4a7b9279f9f24f5779fb1f34ead5e7ee3f29fb073cfdf4716ff43cabccefafb9c665ef5bcb47ba78d7f6073da3c65e38aff7f4c06cafa7b27fb6356f5789f94678c56aec937574dde8fa5be52c9a9c03bde8cd0f3faaf2db9d7ee9914627b6fa98778da6d2bfb2bb757ea50e7e692ea54fab6c7caed1e3cc6cffa254af3c012f9e9e6c1bd894b243dbb141973a3c9e77cbe453fe8945f67abc497cb6857bcebea626d5fa21a7f333e36a525d5edf74d76d8bab44bb92f66afc514bfb4795cce956fba96bc56c5a75dbbd2574f3cc6682e8f0e0b9e91a3157ecaaf3da6e68c4cf05d1c54fb814e7bad0dd7cf3def148324cd27a072beb65d6c5ba922d3134fd43dd1713580a39fdd305cdaa5b20dba4438da9595b95bebe69bf467fb593cc7038650932bd9ac0f1a69533e90386acb8cbef8368faa02bb169895f419fcb2171355f9a8fe56f1cc1fe76a82cb458a541ffbbbc04febf06aa647f1fec0e673f7be0bb3c7eecbdc2ad17d754943)))))))))
(pk 8 34 0x7691c128e66b99ca4b5edaee68e99789c6b79f50d1e4dc2326f721ec4bb7c31851d6c332ee6a64c7ca5d38f77b1ef642cbb77d75d67b8e811c77dac677544b7cd6433b1347ae2b2b66b466df75a1de5cf747bf5791fa63d8d70d75dca1cf58aebd857e38ce87af649ba734d39ed7eb45db26c5482f32f275e79ca652ed1e941fbdd6e45fc9139f69ccaf29b69ce9c54aa48ecf297ecd23a6c93dd2ffa81fd2f584c8e96bdccf352fa25766997fda21d9077af6ebaf4f9c3de3a88749ad2ca0fd6ba647bb35c2bfba2e5287dd7ac8e779c170b62f325239eca6df76139775228ec173d77)))))))))
(br 154
(br 114
(br 159
(br 140
(pk 9 27 0x3f07e45824f7592e021ba386da440c9d2acb05dc5f48dab834bf49e020b76bcbac5afa8c6f25c8237208ab56b72ca64444dcff1c57e73564e3d9af012dcb06396b3c41cf1afb2f2cb5fbb5ab05e9349ee024f5b88b6e8dc5c0fc4f328ecb05dc5f48dbad2d5f5e15ca2537229cb98b0d9ee0acd7e9dce29715bcb743f7591bc51cdb469279455f7d26af730ec97e8cdaeb25d946bdd3489eb48c975b8396f7c332afe645bd68f83fce591a2d2ed2774cadc6c2de3963ddd607bc0336d3ea08e7e4367742f9ad4bde73befc4d23764cb6ed08b6e8de22026bec80cfea3809df5613d4a9a1b7580f79c65b09a29de1b65465881b96feb0a1b68f759fcee65c8cc880e1b9056e13d96e51462b91939f445567d41f223bf07a0eb715d1f7807ef2f16c08dae272e65d7e0271eac0db47c10b63)
(br 143
(pk 7 24 0x15056ef6c4f8440e965a1f896b6af8ad0fc41662990db489c7d0a8b13d93e5ad5cd20a647c319b07dd65bdeca020e73477591f2f16da4ab2ba645e1f1cc620703fdeca3982c7e270dfcc878f)
(br 124
(pk 5 15 0x15f6251897ea58ad6f3da6b642a9b2d010dd32ef)
(pk 9 28 0x3e5164fa5cab015b5ab12e8c4bdfa6c4b84adc616c9361c0ed2caaecb79967e9f41592fe9970fd5d36eb659edab6305c73a5c1f188a98c45960bb5e07d8c0739e102a9712fba1f20b187ef38649a01ceec6caae39a5f6e956c27b0aacf78b772e8cc36d255b0845850e8cc628b133affcd60bc10b976bcf26985f5df8535905ff3fd691777a330a2ad582c4e8e3b8566cf6c59d604a20dc44b225cab9cc992cc7082dab11e4b93c51cb4abf8e23c7ab91c9c61632b8c645e79f0dab139acb47dd62dcd01f8dce60bcb18d96162d7bad342a6b2ba3cd83988abecb4b1cbc70aafcf6d5bc89795daeb0587d36da25b1665a38898b28f7bcf0528b2b80662cd79ec26ec256dc98489148f6d1b66c4e0b0fb560ff7967cafd348f96ebdd264fa97e612b4a1505690f96b4e0922abe63596ac2bef338d3059a48bac39e5bb978dc8c72fe115fbc3e558ef12d8c8a5f00c125e25bbedc4b0bf4df84b45ddafb96ce5c120b91d99501c466847563baccd90bec9a1978b30ce36527ade2c5369a87dedfd05e22bf6adce9a072387253fddd2699cab7d4be2feb0452e397ed25581d345e2b1116e0a3b741277a5e58da4b778af1))))
(br 165
(pk 9 35 0xce7b4be515b03e3cb196e3fc56d667f49437de33a6c22776ad8c8bf7b2944569e0631bde68f23e67fc81a3d5f20cce2b36c5c636bc2c7aca311cd2d2f824f69b6acbc4def9dc17b1f1025b8bc628f4105acc26114b0711bdcef114de13cfd1f519fc36776133acd06f48ce384b828e9b77a2efa2a31938f32f0599c8af207a1ca28f0d9dd842a027f1152a38da318882e952c6e1e6828738d2a3100c7164f6af8a1975a6cd161b35eb36301dec96467d673f9f638242b349b19efa635b0198e63156c4ffa3198a3208fcf2d5af7ee2dd9d69bf32c25bf78ef636e888557a99610709cb7a4fa4f369dd199788c1f8e7e4c62d2f9a162799a88a6d7a770c546f726a3dfc98ccf189f0c7bccb74158e6fde8b5e5dc5e04fb8bc3602d2c2157d471ba9bcf)
(br 161
(pk 5 18 0x33a986c67774d87d1c3f4660b3682e157d478bcc6f361)
(br 156
(pk 5 22 0x4566679ade3159f639560272e1f7dc62ac96b9d7e2f0a89d85043f)
(br 139
(pk 6 29 0x2b912d4667fd17d2557da75b64199dda070125c7a7b0abcbe94c3fde59939dfd6135b9e6169b)
(br 171
(br 145
(pk 8 20 0x11e2ebd12c5a8f478baf4a79f22ebd2c4dd166b73ee79a899bd0715f286f5bc334cab945f411cca6ba115a29c5dba69cbde77b3e7b29acc6cb32cfbc0e31eb17aa6e3e05d1c62eb04bbcf6d398a2198b93c4fb316cb34febc6939cd40b8453c04696cc562cd21ab459663e2da8b3bdee117587c716ae14dfbc6283ece2bee4eb53df770e659b0a444198ab8a2d65ccfe5117bc23ed37dc36e72f52cbd0d849d6094da314dfd)
(pk 9 28 0x3698c225a961cb89633c2edd162abdf0db29bfa48a0961b746322d58968ab2ca8712cacb367a3885361bcf867631f3299ea52d3186d4ddce712d8e331660a9436636908a5f799f37f898c08c61f2981462d28e090db29146a071eeeb04889383115888442eb2e733bb89c266d0fbbd351626ad4d2e0d856094baf5c5be0b8081d97067df69ce3decf96d1cf7369a52c3503c125c136e0137a4eeb47651cc5622df69fe932e2ef7b623f7a644e097588b7c094cf5347bcc4cf5a39df6e133167716913bd9e67b3374623ff162ebde667ad9de678f9ba6789d1e87023bcf74186d4a0913a6457df57c62020765c7b96bac5893c3e04a9729b18beeeffa2da64d6d2d53cd3ccf0fe4c1af8a33223bee8ff95a383122b64731402eff265bd08c7a5844b31131162d5af4cf6d5d))
(pk 8 30 0x3ef35d3fb49b48a156fb099757c04aa6295d665d77e99d7e63599e58d2cf74a87ca69a99f6d4d32e7b119af52cda9a7b225e85c1231e104fad15075eb56d8f9c2bb225d9b75ab02e6c2d9358e089764f61533ccb9ee3dd4daab3efe2528d87a0e6a7d36cde4b4a7de1f06f25bdb1893e094c1225915933c58ad93709ce26d51e2d9bddab26cd9661626bcb55bfde33a5bdb6ac163152a5359b1966f4cb837c2f4e418c42ac28297d6ee79593fd6da3d84cbabedd5988b8af4c61b070ef1ffaca584c36678ba168ebd0f9ee081057279971ea39fe618de997bafd6ea602632d2599e4e0aa09446fa5bf825f74667b796e99759470fa6a076ad362b5bbe89fde97)))))))
(br 106
(br 120
(br 135
(pk 8 30 0x10677f9162313bc8b54552b19d3c733d94b5675ee85297843ebf5ba6a6c82af3bc77b5797e5d652772799c3f3699dc036a8acd754e5be4bf65c03debcda7f7eff27c300c6d8cfd679d598b5519e32e69954f68c23674b0566f1edf662ca5364f25abc4641ef222094b56b4d71bc443d9b2bf08832309f4b6acffc45d2ccb95d4a26e418f4af3dafd6e2216c675897960cd934667b61159543eb75f94a6b569b2bc49ee8480b4b11777cb2f19f57fd35633ff74b77806fada04ff9759681df4c4a70fbc71455088287e49bee3be094d5fd2779a82c0cf56237c31c39b36b74a57405778a6824b77ad8e3cc143)
(br 143
(pk 8 29 0x1114c9f346244f6ed7975a3088af82cf1976bc224609446e5c46e1867b16caa7ccbbb823f7569b26845e5da72e3ff47199f49d7a115e9ecfaef33c4f89e4efb11c5c3f4d8480957bbc444e67a387ece41fb86e06cb11def6533bf4b2abca51fbb424d45c5c62c9f0dce5c57b5e0fdf5bace9b55291347d048ad3a336575b49dc5672e9b33db9e3260bde7793e411f83f7a4dfb88db4373fd325273209948efa224f30c148a526d1f6e86eae0f9542c222c5e43518a8be72e7715f323145d12dd22949b51c730dd7a0b2f)
(pk 9 28 0xcf904317e45aaa15a9bb1a9f22e2c47a8c5a6339839c3f688c22c89dbac3ba9fbc793190e57de3b9106e6c3bf79a63b6704f86dd6314c67dbb8c6b52c22d055e790716a2e4b0db4de948b455efcb0e60665562cce456594586c3ecbd1f229b58fc88d5de283e5796a9fa44919555399d965257c71dc82317f56aed79555eb3e132b8e5d2d1da512eb22e1073fa108e60778acb45d1a19055f75a398d174a719f8ee5ccfbf8f44fb0a6c67557b0b73e9a5501afd33d1b567f914992778d8ccfc493654990964cd582db4464d31badab3589ca73f7a31cd865b3b1be8a5544e8eca3e3384fcdfdc9967cc66d31631b971f84e1393ca52ffd64ce182cda895e8e64511cd67d36d2af20b195e3ec984c69a2e8be72eeb796935b3eca399fd124536af5360993e11e4aa271f3cb97238fc4f997350dc6dd2862647ccbe2cee9a431487d1472e63976cfb07f75843769575332c4581fdcb2daf22a24e5ca2c4b5777b28af7b3ea9239cd360dceeda474315e19dfc94aef13b2a6caf21b1645c3f36b562705948fb654b3167f9af2d3b86e8eb7bd2f)))
(br 156
(pk 7 26 0x2fcaf8e4dd5445da6724c8a39a644e6789a4d8e4f4ca2fa255e3990cd24f273dec8aafb26ee9f7286c8e97759328ee7464b12cfe7b9ed3623ca0c6392d5e523dfdc9b648e3f178086e275d2cef8af47096f746b25178d857e021f8bc4736097357bac8bd3602bf379347c86e7e20f8939b049bcb)
(br 96
(br 140
(pk 8 21 0xaabd1a6906bf2882bc43eb4cfeea6c27c3f9431287d54cecf8fccf855b436aae973857a363154c60459552d2f176f5194bcac8bc041627696e457f14db9cda632886ff4dcb0646b9a83318a520b90ae09553483d68e28e526b7a1d8f96f02af0ed9442f1b7f744637118d7d92722e20c71d92e27579894371506e46bd6d2f42af21bacb295ff4b3ce861972786e5d8c1165ef446cf0fd1dc49915053aa82c5b5ee3ebde686d47f719e6c1ba6de2b741f63e7cb)
(br 100
(pk 7 26 0x3bc17d876936bbc42d596a6d047b9aeb55388597e6ef18e32f9578fe8cef3bef8da26591f734ece2fa048e4e759189c051ef47d8d8aadd4b8fb228fbd24d1b18af143b275e82c22a2cd2ee520565592bb7dc40574179fd0ebd4cbbbea687e225e9f7be9b77e585e6bcd725dbe37)
(br 90
(pk 7 21 0x3bcaaa7c62889bf04861b89d1c5abd4678d5e19d8f885e77ef810c6ca2ff1d9118bccb47030e28b8fd005de2f4d945afd8cef151555eb27641472ff8bdb3b8ed4853fe3bf6fbe8c50aa39dd2e2bdf4528aba5e8c6ee0b4778b28b65139490c37658c6ef0495ed582c4e430a86e9cf4765175eca5f6b2511b)
(pk 9 25 0x3f5af73fa73c629ed7a0b328d949a7894447be157bd8c8e0431907c5dfe31260ba715bea5652334c7f44e1d9788c37f7df88d0c631b994632231c381e2705bc6cf9d6f1f78bc1adfb7c2fcb174097ea212696579b4629ec8cc631975be4dd97c4632bc05360b1394486cb26de8d85e3712c8c8334cbfa8e08ef8dcfe270bc8ddc6316a305a3f118c632f5518c772f1ef37bc77e5a1d1c6c63476f86ee2af09ba7872595e8e26e922cadd017123b8fd6faebeeb904b4301ebd3511bb935976cda61decfdc55eb1748c77556d1f51d9f5d990bdbe7da6a21c1235f9df741f79f5d1b1547db74af7dc8efc6e12d4a0a3bea687e4d15cbf6c634b8465efd0d8be69489c3726b3e2e810a9d65eee12dee2fcb155644e1ba6a2c4a6e9b6ac2bd78cb0be9a0a3ff385149bec4b1362f350da6d6846eeb25d4dfb85e4b590defc8ecb5ea6a6ca6e3f02d65ab0968d742a28aa87e0aad4df195))))
(br 135
(pk 7 27 0x1041fef3dbacce0b61632a8af531466d6ec662c12c99dd2f8bc44aecf99c17da8b81697147e897876e1aa5f2bb3e673ba3219971c2bd05d798ccb8de5767c7c033b9182dd68e8b99cffb20fae9ba969a65bdc7fe907e7d9867b659b4c19819b3ca6fdee72978b6e8de3e8b9deda09218a4aa1aabd1c2a4b29b277e3ec699267730c0a89017f)
(br 153
(pk 6 20 0x5106a2f7d6591f089d4ccbbf1efac8e0a28f38052e3b06e36ef1f3bd97be8d96ef0fc445641badf504bd2f24c2365b9caa3e36576147693fcd2d52cf7)
(br 136
(pk 6 18 0x137350a8ac8c7166b80aa8aa6f3e1badaafa535bd8c55c98057759e72fc45e36aa786155ab7cbf2f3fc368fde3e51)
(pk 9 30 0x453ef344506f3cfdd8e69ec2afb709461776189ba72689ecda89916b095f348df602cf17efbdf374e6005ddf655d526abb606f91afb0eecbbc67d8e68913775daa58777df5e3548cd635bba0b759664b5571ccaed8eeb50db74f655ae4ae59e2706e3baf015d22e9a312a4c5d6b2bcaaf1964deebccf6ae4c7d976dca244914eeb5d62b6e4c68ca2131885ba31cc6265c62efe58afcf9bea61526827e8cf1b948cbb7271977e632bc2cbf6584c377d1394d9c1bc701cded8c628257a7c30fc62b5f5e5644e1b95e13292f02fef113ec6f63297d2bd657a6593a3bfc46454120dbae8cb29bf23a9e10353bc5e9cd5ee759462b2965839e5bdb5726bcf6c7348385e32889c37058d81f91bbcaf2eb3dbe9b597d0da0b0810362b169d8242a1dbaddcf7349b9637b560b4d95cef2d6ac1672e9b06e0f9472fd189c3b0dbeb2653643778c157d20b1b5606657c704ac8c68ce5d45b92c8af2959038db294caeba14c9cc69b1da0bbc081be177830d5eca22a3640e117781d5f4d7d49514f1ee40dd45f60253b813ee5936b235fde35eaf3b0a2cf6a2ae4713b167698b72e5eaa3e2d2bb6c9a2e25f65beda7288e6ee6b61162b2f7)))))))
(br 98
(br 140
(pk 8 35 0x5223138bdab471cd6a45c07772d66bf1687e8eb2157ff7b917551698a6c59a333ca45e7771610de040f2672cfa02aa2afff09f7ff7be506fa4551f13ccb7bad59f615f88462f34d84fa56e1f9a9e4ee5c58545edf0cd129ab4a335fa7956574788b0d4ff1ef94cb079a45e8e22eb03beb2de6aa32e041bb357b80b4f75ee5589f625375069b7d4f03c7b838bd9f6101453e183bb79567fb0bcc045eca571ee8adf67d7e07cc8ed8f700a2b4b3ebf7d966d43751594fb4fb707bb12e5b2b7c353fcab1780ade5a150848b32d27d88efdc2503d6e3b6b5c98659c3653edee079909fdf6167dc2564ddac195f80b4fff32c451dcd359b7b3edf612bb28f84d9d918786cbb3ec213f6e079320ef33295408bf5541612fedfc57ff229bfbcbfe7)
(br 143
(pk 8 23 0x21c774615f7acd6e25ef88d5f17af44e055bf9b886a2f5513a0accf319722523db70d5becfad44fac9e68a4bfa7793dfcf32d197ef07155beef02ad408aa4df9beeb333c046e3f83ef32bccb88aaa11773b013ea6cbcefcf81d665af113f7faceb59b8f9e259e6536f1c4f15496df67cae0b2d12e3af507882e7715fdef712ce2af4c82e771db3e9a9562f32955c7bd6a37e9)
(pk 9 30 0x17e5ad93f89f038ec6267017584df5043e52f2cb1ee57996046f1cca4f68e462d822097b66bf03a78f44f8e520b4dadc62f3c8ec862aab513c7f8b9c08a7a2efb964b1b83e0f8dc9e972c9388d7e6919c2bbe0aa5d3c3e25f5627cda387bd9d913d321f550fdceee53e53eb366b71e8e61515badf56a1f413d95e8e2721957bc2beee4338664e5f3fd1d7e965bab9540fe665996b35a95cca7687773d8f514228313fde8e9b75be9d64e3bddd7e13e261072fd0c9732c8eb2b46e3bd2c0825f9f782dedbac4eb321c37cb46677fddab21be97e6becb88081d367b4f193b23e79477d329d98b3edab1896b0b0a9b759f49de61365b2e65bcd49ce4b29f3cb23b5f92c05f375abc870dc61771cca72cefca3bd9bade7b3cfa4532efc16e36e096450ce204cbe6cb33d6e7747bd2f)))
(br 124
(pk 0 0 0x0)
(br 94
(br 123
(pk 8 30 0x476ad2ef19cbb6a2eeb7903825da272184bb189c7cd7bad17795a8549e4347821bad0d7e10abea3a6d9289f69955037d5ac98df40e8c1bd989a9ec2075788e6c2d3ba2e092bd39e153d9456a9eb24359bac4e8ec25907ef2385b2c1448d36af58acdb3fcc4a0b4f15e210491e8dab76aa91727c55218deb74d05d90ab364a0fe5803d3d3639b12bb56e7793e9913c7d67c8c43169e2759b569b631e66bb86d5baa8dc1b8860eeb59b560b65b3c822ab1ac855ab05944c59dd3536a4553ea1bee9b448aacb86fb733d3445e910c4113fbfe824d790c378aa3aa9444feb0546e4767beeb318f5613bcadcc67189e8c62520b578ceeeb29753073b2b3f3cb519d644589dd68e0b1bde30abb8aa3765b0bcf4b)
(pk 9 29 0x17edfb2631bd128f3b926eb4db2d3c1b8f89f34bf10c371eadc3fbe8e51bf4f1395585316770489f15486caa68c05b75653c43552311b1b0a27c4e8e964dcf9be13a792d1d94b512fbfd06ebf2fcd31c1f4dfd65557591f2c8f3218f2de42d122732cde26efe4a156fd4c43579789e970a7964b92d94462f3bb2c479f13ec611b1ab8dfc443658372a8fa68de4bc25925acd6a6fe56a90c7a31a9a3adc4efadcbac5e2091bb90d6e5531965e4bdf51c4eeb05177eeefb967d11b2ebf7dc2a37a6aca9a78b3370b884fd2970aac6df712ccd349bc4bb3d5fde2dec86e5263071977e92b29551e1f7d0a89f4706ebf75acc869acb2fd9e5e2ba92589c0e4bb8f9e1161cb96aa8a7dec68e75a4c1613d549343119389e7705465fbd4c4f9af1ccfb24f2c6f8c79f15f353ca6c2430a81d1df788a62ab88efb913a7ad5668e2b24c5a122d1514c9e52578e6df4771fa37d8d56c23b8b9594b9d7f9e3264f9884ae589c42b7596318f7c639a59bb86359eef78e6f3cb3310a9beb2af3ec14594f25cc6377f))
(br 120
(pk 9 28 0x1e472e0deaa27fa0b716310813f6ef194b193d5cf3e2c2789dcb9489bde9f55e7797bf50cbee27c3f40c36f1b5062a781b46af2903ae80cc0e5757a1913e1f814cb7c32a927da06621127350af31dbad4b365f899f99291c55eb34dae8fb346c5205abe39f485f3e1a6a0e5214d1be99757bac3f3eaea651d5427c9d681a9f57a9f6e31290dad44fa6596fb9cb89eda2633e9e27b2e1abb8c25784d32d5abeed4da3926aacb1b9bacfbcb29495eef4d42bc6e77052f2ddf467c0f3510c86d3c4cff9ab52dd7467939dc5e231b8af528a2bd7ae37e0af67bbcda691ac9a9a1d7e571888d66fa9b77a468ffd69e2f292605d8c614437dabcbf9aa6c63498bd3cdcb0c14fbc33231cdd162291a61926bd1ff95e6f0c6da57a0954da66338d664f2164c2126e78b9b38943732df0d7e198c5a6e2792663f2ecf94861cd4164d7e89ba6c62226d32924c9aabc37599355d179c7ba21d2630c6d04e5c8a31658bbd161bda8baca1b05bc69b67d0437139490d96771788d4cc3131de0da64dfccd05c1646c61f90c5e135986e0c5ef5d0de8193e0af5346bd77b26cb65ed3b)
(br 96
(br 123
(pk 7 24 0x794663872a89d36b2821b84ca2d6a31af44e46555788d8d4c0a4dca1514d7aa5f718db56437fa033876bc11cd5324d94a4f60b605f5eac89c37b7054c61b926973bc56ee1c3532e98c536a3b5b86e16daaa8bb354483846ef662f4ee009544f0cb18843702adca5a2c2a49e581220866632aa98ac82370e2bb9deba1df9723c3acc87211745526b9f77a4aa621c2a65f651)
(pk 9 25 0x4386e9b6f9c3494bdc51de7acc8d96fb854cf5ea088dbe31f106e5ebdb718d49beaf06e31fd272cc370a94af5048c87634795e77656fab8ef05dc412a5653ba32189d1caa112d21b56ef4d94dcc2dbc63314f68e05654b88c639ade88cde15154168e273b82532fb915946317a395d918d4883e35799735e7df82abd16cc966cc775e974c50cbb2e6bde7129acd5e1b9be6589b88f6273bf59de5eb229fd0dd8c52052e94c373ba380a525e270cc1782b2d541794d8d1e59deac9dd04b34b86e75eaa3176a5790852578d31bd328f29bbf7f2855632e86e6721bee2367a0b89deee52a9655702593b8775aca3145643ef3bd18d17960ffcbef3bfad6594271fa0a98536d591b9af26d9935f779139865d0fd04a6316f4530fab56a2227535b8b66a32caa9b921a6d12dd46652d387ef2f3d6a6775efacd7e1babc39777659e7e82b5333fbc970dd64aa113dcd14c2c6bc45965e1c53b918adbeae1cbb3c4e0b4db3633b))
(pk 8 25 0xc98373514904c4ba9b0c5455e522bc363f24d55c6c85d1bd5759640e575fcd132bf45b78b24deb0dc36af42f87eda629e59326fbecd0ed5482cb07138aab74d1b01f0af457f164d5443c5f7a981186b2c207b7932375a592ed98b2a7d0be537550dd2e27863dbbd2eaa9a453699d6af5e94b2d66995bdb41b85205689828abd6fb275cd4efe8b3adb4c76b34d78b09b2c366ddd05953ef3ca5c0ed56faf4ee5d0dcb2a6e598cc27352c8da972eaf4372bf0949aac829666457658c547410aaf5934cafd840a079a4538a4cf16a566e5c1b1d83f52356dabd29ba6775c45509e106ea2314ef5e81d8462cd2f6cc9f))))))))
(br 158
(br 114
(br 139
(br 140
(pk 7 17 0x7d3b4fa3767f2ca5e534b5a27706b854d874be4f6ac4efa22839f72d933e9bce1c1012adb52ba84e05341672e5a5768bc9d00b08538c4d78acf6ea754668202a57d1b969dda2f336136b5072caef2d12a9b52facd0e0775e203a09f4772c7702d109fc8a45622ffe8bb44eef2da368e776c573b6751453e1c036fef)
(br 133
(pk 8 29 0x9d47d25f1affd6d82604c5f9e570389f7665ccb414b288adab3a8dc77f2756d08d91779602825a74775b916d11dd765ab765b4a5f59ef0cbb37793735e34d9f1139745da25a22cd17725ac98b3af992126cf2c04756289f33d9f1115bad05de576881ce5ceff26f3440ff788c945c1fed38609db8ffc621e811c4a9e76ca90e0e6d3bec894e04921fa96ca2e41b567b73670cda3bd4c6ba81c9e71b9d9f59106ea94e6d1bce359ebd36961d2cf6d99253b6cc753d13cebbd06c9ff0f408b56cfbb862d67949052c5b13cbe2750380badde3a1ee5c78339d47809fe97d17f2c374975fa0d)
(br 161
(pk 8 31 0x4b3d45ce5cd79ff45f35d05ab20d5f3d8e86d3dfb83e49773c56831988b58a25a4db647a94c43a92ce07f4192c4b4448209bdfb56c6969128df968f0995d4a22fa029c94554575986b44b323fea4b44ced584c77a925659ceff099c3417d4788ba8ab73bb57eea73e97d1af739ed4afa8287c29856f0cd788b5f914db2f9f4a31eaa615255c513db4536d5a0b2cff4975599094a136ac23d566574d9063a92b6ce2cd7c22b924b796b3023380b443ed28222b749273af9)
(br 105
(pk 7 22 0x44429a7b33d66b7e8b9d0ca64c4ac6accff1128f936dee24f855711d75433855bc1c4b3901dc638d458050d10b8871f51bc1cb78fb0c0693f9f4be2aa5f1d6899efab37125f0de4e028f8e4ee21ea04dc845b3f34cf78da255884cfb1281cff25a5f6356625f05b78e6ec75272582ca2d661083455c29167c2a910881de35977bd82cce0304c2e17120b0bb89a4e755c55bf)
(br 91
(pk 9 26 0x97d78ffc62b343b569b3bc959a27688552796d9f6153e139a5247a8e803da131d43474ff27bbf08cbbbe69361ceb8d34912aa82bc3ea2b59a644fbbd6df692d0e096480d2770c4b4d845559483529c35db5e03a6f24e1ed5989feaecb42676811f097d4952759bfe057966b68ebe5dc2d0d3687c753be136aee55361607fd5da112735e7d1f758ef9e4d0dec23f0476dd9d7c9267189f1583e9e76d3e31635667a82d2fc336a2ea7c6241bad4acf81ca53616b709a68fffdab4ffb080b9520d36076168b1a55a5f52b3e9a829677e27100ff50cd8496b34a927dacfc918505adb4d89f92b7f3bace3049249ea1a2abfe328664bb724cd4745a4f2730b321177b22a8f4e3decf88566ed1d13b7252869b4922a86884836887fa99442559a12554e2bbcb3d7c92493366409f16c5b94cacc744e23761df3c6833c42cc28340e926d316c24510a73ccba0c8c5e56eef05acc102bede2ef2a817b)
(pk 9 31 0x611f705058855f92a519fca13f372c0d65a25790aac25b222c111438be7df87ada4d37842af98b112abca49b40a82d116a2ac8f9640cf281076c919c9e275038083427bcf03f5cb3ab8630cf8685f35c7322baf28fffd40619187340b2701526bb0de9a4fa64b600aab34dfa88b4cb8c1da794e504d2314334d01e265aafff28b47a89f125c7665a30c6f2d2ad2d311616d5997e924e80a71d90552292b3116964dccfa6e4d3203330c4590e83e3ce75590398b68a48fff976665fd09f3a22c933709f4744592c71ad2718649fff7e59ef0ea647368c132a0afd96f2eef13e37ad80e1e9e5f2d2c1a5577aecb6822739ebcb271ebc0e02e7b789e5138cc34d066bb116498515b37804e1f17d03373db85b65cd0f4e30cc4e43a886ac25ad11d09fcf26fd05196e3bf5bc7c7ffda77))))))
(br 141
(br 125
(pk 7 18 0x37ab94c9cfada51670c7477a4cd25a0bfaa95d660cc96b2718424e8a1bc5b55874786e1e81c357d2ace359368ab34fe8f22ca52944c3de73fc942db3e4e559ec351163643e532d059f12c575b27248dcaa16098844f277b6992988b13e047f2cf3f93)
(br 111
(pk 6 22 0x14c9c0a9233faa6cfe138d8742c279a8e41986e551e9d56c1b2b955b4cfd99be894870de5411d6dedf4391295639790dc427f2a94f264113)
(br 174
(pk 7 22 0x1f9e4b6ceba9549b61727991cd56f78d6ddae77f3a877cd12b48af944e799fd5f7b67c65cfc788f7c9bf5ab1d76b69d77d3682ca27bf8da7213dce8dc332d9ce7691b1b47a461ddf4df907bceb72709f03dbe453b61579e1cb737fcb2e7c3a2722b3e47323493e1eb6dbcb7ad53)
(pk 9 25 0x268ed276afaacd6eca79c14d82c56530dea51554c714e190e925b738892c31cfa320f90b5047147a70ca64ec988cd14f563da4a6bccd8b632e8c44895abf19e606fe68a1614a4f9f8f03fcff52f6c9aa99cace1a203e6cc88badd4cf89f72cad3b55cb93554371e9d06e9a22dda1d33e8c67823d05b76c55fb6a6ca5b36ac837871b06a45439128e2aa7758de0dcd09f65f384fab827fcc748940ff1baaca3dfc5532d6e6a9c814e326a2ade75570d45bf1b9dfc5755b4b2b3e0db2d25e4aa559fc4ff68a24e46b6ed18bdb4d95606edc849b8cc479f09e37e4d50b3c938e5c4e67cea96887a5247d4466372d5431566da2367ca282551dca1c54d5e29079cab44a1572c4fa54d644149117505acf9c3a8e3fe9344fb2cc692e51f96ddb75e8ccda0543bcaca6df73549ef6d29d665baac0e9b18a3302b8654e8f44a32d9e0f2f52d25188fa9f57b9fdf))))
(br 135
(pk 9 32 0x67d7e080615e54f7a5bed1209d3cf3a6a65d66d5a6c4bea3a90e23051af5da1e60a5adccb8f4a56b5637d1a3e49502f9d3b42c4943afc9f494b456172baed87d5433e96495aae3bed9db0445a745e6b353efb9974a92ca57a9259bf9ec578f3b51ee182cab7633ee192d240a27d6c9b1fe4db6ce79376e0b681f55756919ddcb45523750fc836f8ae546794e33db60b3dd910e4f827eef7da56e33e7c62b76c2d67d2cf6c2829066ad58415acf7a0e9556ad9b5d668ee7dc671c3771f2916fa906cef91424bbe27d5e3d4f9edda3b5d6ae827fd5f551fdd5bf2f9dba45b63f343c6feb7e61ea9f78ea3863e55815345b27f7da48a875bde653cb1ce5b0f54cae8f3aefaed67bc960b5984c1c7f033958f81e8bed3a53c1316d58c4f6bd32eb292534aacdd43da487f96f20558a6baece5d1704ecd7ad596764ce2b2b89fa24959386677b6312b87ba25359add8996675c57599e9532eb2b3754bdf1260f782c82f2b205f532e3ad1cf87f20f3eee070202c74b69e8265a48f34f827f9c6e77f3d8b6aa2a838cf2932ea61fe08147e1)
(br 145
(pk 9 28 0x6f33f8d6abfa5f3a04a71914a50775fd4913a1d1e6bc04e9913736adf9a95fcfa3679ad53ed2e7658da1c3539745f3fe01abed1758ac45a504ae275347b7fbc07fbcda76fc3a6a9387d7e38b75a3fa8ceea961bdbb68b9ff6883313914daeae732e3157aa7dd65325bb9d43e22d04da7b299c6fb843a33b9711758e2acc45baaa76ed8ce87271dc1f67c221f9693ab9e776c7a15f3e773db7f479d26daf0ce74e7242719c4f05c333e82364a88bedacc9641770ea0afe3a3ff687ce310b2e7c26249d13b2ad822e0b8609c7a1fbae486cee4bb6c27870f438a774e107f3a9ba5cb0f6dfcefdf3c7d47f9e3d439ff3db2a55da3783e37f2ce99f2b88b564ece79a1c6cf2fad2df22cdb762d0f8b6d9666dadd4dd44277b6a08f56c9a87f9c531c566d885d63d4f0b63ef305fa39d6c390e4e73b8c757f0b60b56ea2753c2769cff7cf026cb1f5b90e6f73996a66bcefeace1d00ab6c2077b6719b7ed3e3c8def6d9c87c213f0bfb2cdaff9f44f2a4db2d84c275ec0d7e8f4da7d82e76ad2ad376796116febdb4115db5daea394b03e53e743bb576ef8f55)
(br 181
(pk 8 33 0x15470d97bd7dda2f2d594db66d1e9be29f922515a2f99c4584b7de139b4e83b62747eda6c0daabbe092de799f52a6c07a86c4fa0b2637b9c8aaf844b6510122a7864ec21cbf917ce89fe3528a2f18cb8122a54c413adb48c51e82dcec2b778c1c02734db7d4cb5e78abbb59819e5a74728b8c4cf91b710acd3233dfd2fbcfdf7984f0118befbee337faa3305b4b2a325e5a481cceb6e023adf537996e5bcf386fba6d2496bb3f89c6e25c7801fb9d18bcf41296ab4496927f0559)
(pk 9 36 0xf8efd5daeb414be6783eb55f32e52f6d2a3109acc96cf867a6dd682b3339de15ba9e83ceafeee8f0eb2e4952d189b774149445afdd43f2925f9e7f8b76ebbfbab94a2e130e787eeb25bb99ed59deb46791a31ad59692d05d6137707a33768ef5ca55ed8c44b22295dfcf598a5677f8439f19dab2d59b167b295ab1eb2e0f64a756ef201eeeff2404f20e31fb701ef2e18cfea2d55a2e0664f96f211464a30e8dd643df3c47664b24b76432f271898eae1bf84fe7cff02313c6afc84eb253f9fe51613ecf8032b6ca5b9e7fbab0a2370cb69283cbb31496bd772eddf1e3aec508d0dd6d99700c83790e78ea514786ef2678e4b7627f9e8b3920a7493af2ce524b3f810f5d56f295f92c373fcebe65f3c86fa72c07e0bdb4daf56c2d69dbe3d5bcb3684e8237cb72d2e4219b03acbe59aebd10abe2b75aa7410d52fad8cf27677784f27d13bc4e67ea26d9ecccfa0add0e22dfbf1a232ecfdf05a6dd58537fbcda8cd6eae0990eb6aa6583a304ecff54d948ea4fe4741d5bdf14b7fbc08bf0fa3c6f36b9c4eaaeb84154335b5f9842c36b7309d696ed9c336b5623cb466b375139be05363753))))))
(br 106
(br 140
(br 180
(pk 7 27 0x2ae5807b41a798dc19f747d4f85c86e1f84ccbc696265cd83f4da78c21b8ff39ce011f891abcb297999605f55c8342b4f4d86e764f0d170693c7aeb397012bd6f4db5e617d016d07effe9a84c36d8d7586f0be32c0963ab758ac4194e7ac51d4be134d1e9b5a27129af27a254f99da5e67f357f4e4cfa3)
(br 94
(pk 6 21 0x13ec2625369361f32d5584354dfa0f9db09f770e5860b4c986249ba4c3c75535c44581e1a9dd32972cdb6578dab2bc76cfb06e7dffc6db78a25ebf)
(br 120
(pk 7 28 0x13c35505defd35e5b6db3e67228f504550ffb62a8f83e749ff57a67058c52d35e4533eebc8afe1b6791f83fd606b5f2c7969da20d3fc161ddb07c1a9b0e7d0687cec5a6b8dd7e07d55dcfada3bc48ef361aeb4e5c171c89f75b5657a6daa0fa7f10abf4ce27c1667a3)
(pk 9 28 0x1399e04a28cde43ba252131081aaf04c4f91bd05c371b55534cb44978da65a9bf536fb8747787369056edf0749dbe04371aa74bd372c3a6da7c553396a32f45a7534a46782d709b89daf14b563f0b7d5a9f35e1f80b9727a685f04c585e1ba0a9f27a6bafeb44fa10a379296889d36f4ec827dbd0b88ca66c2f3566dfaaf1f1487c1f65c1ffa7dc6e27a30b0bc4113a89e83e57b76d0e70c56d14d86eca3b66d2b816e7083e3e8b4bcf68935e6d0fc7c0fa9027dbd3f9d2f4fe27460a72c7c1d79278f82cc5abe77f709f44fa7d521a7d9a11811b80fad78d2fb2815513ca4aaaf076a476caad5c11fc3a837a1be19900834a21dcb5bb7cdf13412085c012c46296b44bd0d0dc0ef6cda31fa00fd25cae97c45b44afb788c03f53c5ebac1655cb2f4d3908fe81f3afb961b8464ed711c48ab959f1541edf1d9851319caba2b70ecd32c8dfccb1f86a30f08b6088c37cb98d659aa059f25d2f9193c16573ff10ee9e3bd2bf))))
(br 133
(br 135
(pk 8 27 0x2de08051f13e131e9f637c936a24d5cb591ba033d53d2ecdfad34be3cb86147ca2e19acbb4b439fb12edab23492c325cafde3be087a13cb024b0072d3c5aa42ec4d68fb02dd78cce0098b6ba316a953e1fac92cefed835e0a6d68051ac9dc1753e1fb9c96622799cff11bb84fa83ecaee18f905967a1a9feb24b6e89f7525d2fdf85e3975d2279492f3e77b2cdab2892794b4bdb1892c72eacf9766d449ec9637b3e179a278cfef3fc9acb099c31c9bde313ecf94bf8c68120cd89f3d8f40a76ceb28915b6770ed8104e9f19f9cf2f123e3bbfc52960f8fc9e01cb7dcda65f52bc6ba311e7d67cf)
(pk 9 26 0x33a2e5e1bb5e3142f524327327aa092c62bd19d18463d7dbe92d234629440f294d9684ca56ad36232d7b6313d26c6e513387a0447d400fafd1ed48f9e37d3d8ec7289010b10f756fafb296aa79f65f3bcef6bf93bc92fafb9f54b36c7d7e397514afdce13ff45e97daa0f9ab03323e8fbec0ffdef0b1fb9edb5e0e28f9c905f6b9357d59e77af45e0299769ec2609b974be2389572395a7417dfa6473a4ed3daca53a2e419ff52a0bebb44dd5e3597d73926ecb6f551297c0f3a07cbd12ce4b14a74d799c883e4f515b96fbf3ef913f4e5cb32d0536ea573458d39682d7b441bb2d44c5845cb82e29fa05e4f9e2d3386a65c171159572eb3497c9af6c67f53afe0f525c3591588b484ca257689969682f21ffa21f74a38955e4ab91afea529a799b03f37da1be24bfd3de2d7388f9e13c2672ef2e6f759977392c9396f3ca512ce7792375652d8bdb188612f7ad3b4e95cb62f6c62afb5736b265dd64b0b86c7c6f21aa08afee4f1db0f5692c37a899733a33565df7b9f3e07ff32311bc4f9de9fb1291d31639224ff00fa82eae5edbf8ef2f05c032d4dbd77))
(br 119
(br 135
(pk 6 16 0x9a9a0ab43d7faeccf23f375ef098daef05ccef3cf9ce13c2116ded5752365813a9b5646f79eef4d232a9fe07570829a33adef1c31cf098059edcbdb18c926839c99ff19decbbf)
(br 115
(pk 5 16 0x32cf34f799cbf7a2cd2d7b63130f5092555bd1585b1ef3878d1161b88be7bc60b23)
(pk 9 34 0x580a10b867dc21b9f609f49f0d984e9fe68ee7cc23f367bcf08fef51251b2c4439e7fd5f6e2c33eaabe8767bee896894877a912a0b73de1d05f92083c3a9715d8554ea261a771db3e79e77115723ab20b3fc8d124e32ea9c7d13acba9f5a2f2d36fb9d5af2dcf86f3905ccb3682e9b4169cff95e07f2d143a94d5557d2bf9ade39736a780f124d9bc9af50368976a1cae4e3784fd5a7117d70c49225c326f3e2775f333cffbad7a7fb44895853a8380eda223b5909cb72d6f769d1353a5a0ba0888759c0357d0e229b52f8b74fe4f2dd072266ceaab5c8aa1b278eb1a2e7bcf354e6a8e86c8aae5d513de7b1dee1c932d2472753a2e49a98dd3b389af7c125869da3d44ba9e7aa0f02e03a24eb55769b1dbb44564275a873cc6cf30d18837f9b9d54967d4f27c59295682f24aa2d2a911d75bb89ae3441fa8965a4a6c92ee3a4f9b14f7503fcf3db1ea1cdaafa6d12b2eb688ddd8f79b1bd16bbc897bf43a4f9f4b7cc570d15e0adc570718b5513c26a2d34ff379724dda44b8940f1c4aed4d4de2b89cab320a27899de6e9bcaa5bcf8668161b9964233939ab771c81)))
(br 161
(pk 7 25 0xf9f686446fcae3a414d97e8be78dea5068673d20c960d4d8eabea279fa4763979a24af99c45a2b2d5938aa0d1d87d64963625fc83d5b9d26d551206c902736a5118cc3aff92c3b642fd21dc2510dbcd2fbce58069d4db5ccbd5811a5961f792b979aa754ad386c72f3010bc9fa9d5e65513e8becb5d8ec1709f671cafc3e1614455d5add24bc4eea020bfa06a3)
(br 182
(br 63
(pk 8 25 0x687149c363a4661cfba99f021db09f67d13a0a1c761b44877f7f30ff783e277c338f382792e7230fb2957cf06dc4748d2e1078f79c9de92ca551880bcf18a131d9938956fc416c555d5334a6d0251626bcaad125c99f04f26d2b751557fa7344e8997df69e48f7844f6523af20d94e0ebc939ecaa22d13cc162c2d92b2493be7882a66c923bd51552c1f07de683dee73863b25a6ca9d6949068945f06c35e7a4fd0f5e66d1de3348235fde62cdab15ed906f2a53b5349a4554efd59b94c84eb926cd87a62714b30fd012fc4b23e7925f72594858aa1a114976f534bbdf4160d20d5fbd249d3bc455f6120de56ea5417d058e809e7cf272f)
(br 171
(pk 6 27 0x6e8695d6f7dfbd7ad12ab2bb496f6c629b73bc6514a70b90f81a2c5a22267abe4b67c4fd4c5afd049701797)
(br 91
(pk 7 26 0x2d920463c4ff99d29d36270edbbc34e2aaf2f3df4444ce1d20b6489cabdf6417817b6274b92dce3b7bde63d7b617c125c260b0265ece9925bcf67df44f7661753a2ade9c6fc99165af52adfde37a6c5ef9fd1324fa0cb3e52f9e5df3b497ec2da610d6a8aacff514a599fe22abac744efa920d5b9fe1a977ceef2f9a09fbc44b475ab3fd04049722bc9b4aabf51)
(pk 9 26 0x19c37de65c264b114d8c4bf04c6cd785c99de3039678aa93649e7939e7ac92f083797a886f714b8c2925e36237f40f1385c944c505e3e164f0d79444f67a9e785e72ef0d076c265e67be86c1a6df6c28f10cfde75e4960b06ba86f2706dc4db841b2fc9dfe0f8df7ae197e2de1b1f2a835360f0c269b39279aafb7a4b9a75af81f53e782dab78d059f3b0eecbcf109692cf437e95e84d2f85e4ef2d14144aec4916f79397e5e891bc2f08aa9d8421a18bbff29b6897a27bb12435688fb4a241b0668c24f9f3bd2e3aaaa787976cdef33bc6513da6d7af3c036884e441a363a97858ef1af7692158dcd4125dab78ca20b3987149af3681a75257e315365daa8abc5121bc9a8755138f81bc3774dae38409c3462ee98b6e4aac3d4554b3cad12cb4c5b49542de5fcc75926b884832d7968b569b595ea5f7d13a092e7b6eaf3c9ec2cf9b567881))))
(pk 9 35 0x194f523467ef1620b4dacaf47c3f5725e3866795bc84eee51cb0bf0867a78ab86089e19f97273e1b1da5f32f4836265e85fb14b1dfcf01a73ed85127593b86c891b444f0daed2e19e3e0fbeefc0f9113969dc7d87d64464bcf33b3e5fbbf2da4efc21de723ff3b73622a4c9bf6c2f8269ebc2aad4dacddcd3621f1cbbd341a77809bc266c458a4c1ff9e47d4299227169363e456899d6f1c8defa39702c683e876ab9c726d4b8f7d477bb11ef1841739736baac94cd690117be92cee1ff9e76859de0f85e05e52fb75649b3785a04a5ed843d0b6a9dbed8c42fea77919249e767d6e9ad2594f39fcf25aff89ce41ef463bc93ab775f8897e357b677b57d4625d8f68cc7ded8c52f83f8d4d5d5e782e4fe25da90acf7ce73b560e77e97d553a9144fbf498ef6a92df668deae44d1d7d55bb1ffb1a39010591de8f1f7af4166d412343f98743bc089c8a7f82decdaf3c97d427d265469a22e70d07ec2bd26fbc49f9e6b83eb4ff13cc3de1a46bf5157))))))
(br 102
(br 178
(pk 9 26 0x2a9f4ab05ac98dfce52d3e55fd3daa82e2b1562b2586ba8ffc525a668968c8f0aa7679bfcd71739c5eda5d7bcef7565a6a464b5938cce9547b487ddc7ff191e043706af45df04cbb578add668f75329d84f3b3f8671f79bb7703806c874341364ccba95240b8f9c68910add65d6686ed27788f2c377975fa713ba5ef8ce0abab2392076f8100e8a69abbb0078f7adda49a36b3157e9121a1ba5c65c56827b62d025518f17d389d1096aefbcaa41bcabe1a8c5dd6600b27b4f7d45df7baef8772a7571826f24744caf0ae72ea5412acd0d058761d96b5e188f4f0526fd4137fffbae597655159063af2a50693da2ea3732dd43779098055caf0178b7c570d2d5da5826e28f2bd66714b9261ba887b4976bbdf41637def2ccb7738689bb18acc6f2bce30686ec9baa3f9c5b6e6fe92f)
(br 186
(br 58
(pk 8 30 0x1d8f877de4f42f82cce1de59191e1a31a766742f9af6ac934bb89ab4a9ff891a993b416ac38b0c4e212357ed5bc9ec9a17c97bb1f71f1af77d792c49a68ae5ed5d988caae30ec6e134eccebb91a71abc25f8a886aece491ee303e76e3de00d44054b4ddf00b8926cb48d59b7164b2bca272e671ddc6c9befb64d01f8bbdfc017738cfe4b37f8a685f66f6ca32f8edbb26ef8aa764b2337f2c2f22c87c98055e178dc9300b8ce2fe263892a5fd7be9c65de578c1065fda22c3703ac88497029c63e8f77f3802d14d57533bcb78f8ffca636710de9155c49529cdf3)
(pk 9 30 0x3542e535648ca6df1db5bd8d38c365da5d6e452bbcc764a810ab769a21c14ec36f3f2efb92e4ffc6ae491bea09abdf4d7694c377dd64e30b81bbb51e774a8179c87df64ce322ac918ffd6ef3011db0c8246df075db2bf25ae6fa882c2f551ae75ffc51467dadda7889c890d0dc053065cbb8b629ad2b7cb0af23c190db49f6bb6764c7d9769834bb463efc6894c85cb48375138c37ce38c8caed10589cfe029255fa714d0dbc673b5d3cd5919aea6261f6a6e962bb88fb17b8829c5e5c7c1b467114517483e022f6b8aa4168abfbe3110a0bc82cab243706805189dae55be94c9afe0df560693edc36d2260d84d2c099549604a69a7f5de4c6f95e0d25967937d13b294c711357021dbbb1c7ffc3625dbacb48ffd2e28b28ffc51e1f389dcfe1bdd876f1116fad11d113b9976fdda69c61ba3c1a5e5dd91474f3f5e690dcae9a8f7135cfef3498135515c35c5a43649907cce2fe8f3ffa9de87dd34bfaf5b95da476df33c972edc5b922884ae4b809dc053b5b86c64c166bcc7c02f2ea67ff4fef))
(br 202
(pk 7 23 0x2eddc9603be3b9386e55154ae5e710159b2ac86eff38bf9777a0d4d690d9a5261deee5e0fbbe4aaab83fde4bdd7b6314d5ffe68071f269af35cf6772f9504df602068595fb32301457137792d2e77bf9ab1b84b8fef9d93578c5e46df0dc160d1d87edc0fdb9fdbed24f77a98714f573f94c0a4bf3)
(pk 9 26 0xbc17c79d87b8fef1c50af3b689c7aa6e46e2ab38c43b773970112ea639d55abc41d86e5f9661518d1d525f7c73f6db832ced6e47baaae2e777828aaa275be9df34c9f386f6446b74db302f230529aca6a5c9a6e49adfb42fdd2886ddee7eaf315c8d66bd65814feea78de5c373ec970fdb89e4b8eaedd54451ca0dceda49abbdf3a811051b2c76bd693fbb9be772bdab39727955340eb75eb4b2f8994ae4bacdab139055e71af5c4df02d251753b94cbc4c7d9a763e4d575b86da416719441a7f799dc27e58bd4c09aecbc092e0a3f54c5535dd6574b82cfe02f31db4a4a32f5cf64029a2efb4bf885e0d233ed5f7d156685e37157da9601aedfaffe4184d6ed2772f0bc8da55665c90aa7713cd6691eca77b26e8f8ae970bf8a4c23491885e671f797169cb3f9f54d1efba688ddc96b3be099f5668c9609be93b7c2f9271021bbcc16af0a7f5be2539d95c4e9253769038e5c097937b43e0ff4595f0fb5e4d0df3acf595))))
(br 94
(br 90
(pk 9 30 0xce4d91ea2d04bd6619d67e7b2f896eeae185b954ff615352f7126a8de34f30d0e579c662efc37756f99729bf2bd0476e5b3c6f3889a3ca655316fa6fa33b81f25104bca6cb0582127d7efac282d191f65cb8a57e2f2bfbc2be5e9e7779edc806924e438bc535bba866172719862893e2729494c96bcf1248d45dd64b293653ebc6463bef89d9524c38f05b72e2ae23fcf2bcaedf1ec5eef87614e5e6857f9e9a91e7c0e4b806670ce5ddfc7b492bf39712f055c698845b3493e7936c85e1b64ba9f3fe7934e6acf8abf47bb338be8abe79c35985e26cf92f2a3b4af77c932e891a6213976ad6445e78abf426cfacc8b025cbd12056ac7a53278858b32f3a26d551935249cb377bb8822333978239e77e257b563ab336b3e0666d29ef1cba37ddf388f3cbc1789b3b5682ef2904c9bb577caab23ec9dba23fa9b96338678d7aae589da25e37bb13c55b29e2733c89456eb1084c74b4b9e2af796e55928227cee7fb28d365a8b882d9f0392e9b841b99f670aa9a271d06f9b65159e5a6c76c8d13f427cab64b457ceeed3db560b4a98b397235533acc756e1d53449c3294d6ea1cfb9f4b84f173d3627533bac9ec9b8ed85cbb4c3ef3e919555ebb1b)
(br 116
(pk 7 25 0x4c75e5e9b32cf86d126bdba9b16a6cfb346fbb4bcfe1789f103c2bc4f3e897aed89bf5b529dba574327b3bbacffc493be1b9b4af2303d341fe7c2ffa44d9951c4befd3cf6d490c84fe29b5a2e44f8894cbe2b2274138efb3e3383c3723219bf297b6cae5c4fef)
(br 115
(pk 7 29 0x1e7c959bc64195e527d82d9f416592596e31e52527e965a69c3e2f144e7b163d78b42e5482febc4fe5c4bdd433933ca4ce2b32aa31969e2793e938559116789465fcfea6d0aab36144e0b751894bd2de5650e22c9546df36b97298b53622c6e32692a1d66cb590dd691b74a64d864db3275571369bd54a52b3849bef)
(br 119
(pk 8 31 0x2cdf5d1627953698c536949af3972d3e826e24b9dde7a3c3735e7d464b5913d988d26ea4ddba4b0dde41a6ea337726fa4d5511b974489c93027859fea32e2709bf5558d75a611fca985b449acb26379621c5d52646b2079363e542e505beed2d64ced30e2baa94f03664c9f97188977d5ba5f2a86eddb2b89f05644e38a5fc9884ab6124dd532f1564da272cdc5d44eb7899d46ce2c26d75162277f8b32a5ae20f38a91691734414f1d06b2c8c3713d2efbbfd793455f144c320c58169569184f1e5591f9f04ceecfef937cf33fd48f1b022d9768a095512ddb9a37918efbe079b13f886fdc95c5b0cb8cdd6c5d7f7804f7d35d53ceee20b25d9caa62c4e4aab81c4f291d3fc45adb04cde38add478f29f363d377b63b7f47dcb41c26d1184fb626fef53)
(pk 9 31 0x1961386e6769db91dea0dca6aa27c9b4b1541e29a6e24ee4af112bf4af522be6ac857e2b4572bc3759448deef4b89edf2aacdd525ed24978fb8222c58b74a56f24f884b2f57590aee378c8cff75ca10938ef9613ff40995c9e87ed32ef8682fe2af13cdab20d138defa49a542697118dcfa3f0c26f36891d41599c34f09bf9e27f894bc972d1c617a79c3116eaf182e54a5f28b39743257989493ebc4f6d8f3a88f2f4f3ed64972def14b2c77a94d86b888ddcaa2f1548c6e77909b462a63f0c539b16f14f2b8de658264e772b926830444e5eb282570bd2d96931e38c846226c7153dc4274b3bacf5c2a213db6647189f341396cd870348b10e1b852330e53ba3c4f27c0e5b8dc1b7e9dce5d87af77a5c33e9b95412926fbcd78568d3ddae8b007ee4ee9e9af21bba2c4593e294aa5de5c4febc47326d531b)))))
(br 116
(br 133
(pk 9 30 0xf49b927aeb76a093d0cb26f2e53e671336814d1314ef5a2d79718a9bf3c76c91f8ae67eac3152e1d4db2e1eb3e22a5653fd364f6ac76ccef5996997653fdabbd77017d027d9e6b969d07b24017dbd4f2d46bf0cba78b64978e1b5e09a9f35c4f815250ccd5cd927bf2c67d7e9217b9703cf6741995e2b5e88b452a5725d48dd21076f0afa969886486f023ff2623b7817338bc4257bf0bd4b54af8f02e83341dd96b7f9e9a27ce5d0c92e7b59bb4890c8ce92899ec0f13ecb6c55f1ebb5662db130bade72e9aad1056810bcb3cb3a4101793389f25ceeed1d1feae4bb6b53527cd9e7b26b31da7c3f0cba0a4862cd5b7a4d54fa5c8f864f9a6e521fbcb817d88336eacd6f11d59055e438770b99d3c0bc9464119d5c5777369272fbc9a35d7a529a26cbd5e2110bdab6a9fefb9637)
(pk 9 27 0x5b7e6e648ab643649274d442378794dcd55fa77076ca6485a61b7d595e8e8764e171c42ef605c2c520425efd19351b955111c534f1ef24502aadfb26520780a5c424f13b55f5e6771df789aaaef157887704ef6f1ab0b99c044c0669a9557d377e4db2821b2310acc4e0b0980beabc13c7e589a4e77010595e46efcf8aad58dcef02c7b5e44403872083aa88b3bec8aa7641bd0ae54550b1259a5e955643f157560cdbaae3b66dfade2b87bdad5abe221664d2e2112e571e95e23de113b922f77567e8b42766713acf8abe783a0e4e1b8f2ed71af9f2ff561aeaa09c9011b97f7aef29cb32cf3c460936cbbc3b2b0110555de211e82c76c0379e65d2a6759ab8af0d657aef05d360b59fd17a44174d9ec047ab377e8944ca742675627052b82e956eac8faab7a5a02e4c03deb379ebf4f3569b5979ed11d0fc22af0159b2637037550fd7e4bb4536de0dd97aa79e039f8f05651677b973b69f6356676de9867fd1eae9af3c21cb6aabe13772f))
(br 113
(pk 7 28 0x1971275f5856eb45e35bbcf3cf0ee5c1112999332c0a24174601d5937de4bc319c15ba017cff1eb562f77bbb577caab22985fbed58dc1be263cfa052714d5e5bbe9dc8daa69bade930372f38a379e57dfa78c217a988f786e7709994714eef3553ef9e3b67191b7d7eae21)
(br 115
(pk 7 21 0xaa9a32fbc6712eaebd53e52959272ec277cd4b2b34dbcabde304dc629366a8cd37de3bde8ee526d62ce5d7fe65d6fdf2495ecb4de26ff9e0170b7c6e49790f4b338677be050ee3d0416b2e25524a5cdff3d34bd3c4befa9f1e9ff4d4f6677125fbc163b92e8c25d3d656f2738aa89fe3610d50e7185e3779e17)
(br 123
(pk 7 22 0x9d3c233bca6dd12874f2296809dc4f4d3b96ee9aaddb979767c3bba2283de4da3059de79a905c9cec2723c74524fde3b64667b57d4d58dd4c126748fbc6f5981c16c2970428720a5dab4f26c3247adfbc38bc226d3f84a9a8971b88f3bb780aa97af34a8ade5d365a169dcd595986eaf268985a0ee3)
(br 135
(pk 6 23 0x2a99d25229dd5f65bad66bdc282ef95d5f114796609dcdfd10bc1ccb46f3c5764d2e4175b54447447bf9f105682e0b57dab0388a483325d482d3532bcaa499976e9e5bcd61)
(br 125
(pk 5 19 0x5b8ab96212bdd5d6929af377b727d88b43aa95ce32bdd5960acfbb4eeb21317bcf)
(br 165
(pk 8 30 0x22502713bedd219ed3d9be261facc558dcbc0bf19267644c94614efc954ceb707fe612522502f26ba53efbbc937971cb86eeddd2de099d6f46014947fe34dba1376e5357e1e4d53bc6b779926ca450382f3e17cd37c26ed13fc82c8a7f954ce02ee3ce087e7d8c533918bccf8157dda9535e1327590eca493f3c13e6f0ee6a6ab322c015302f2955343bdf8f076bba3cbc9b29ef0dcbd77a6d05ab59292331ec937fc8d33b8103309f8c2f0b0fb23f439f9a780066b4f7fbcf566761e8999de786e457d05b459e64e1ddb876aa6bc2f9a420c2c49d759f518853654f1e49a0a788ecc16772aadd3400a19df30d3dba3b64987ef2e52954da4acf9dc160ecd2f3b139af3ec45828b316a311594179059dca6272937da2d361f8de49bbcaa9af1a7c38a6e3)
(pk 8 28 0x132499a23de26a5536b2022f4d426f276aa3b648880355356048f3b55cbceff1a252a53156f564cdb49af84b8169d190e02b29af39f77929ad51ea2426516465324bfc0504239f45f10abe248177271367603a9bd934113b274957d5e3b8ad9c5789ccbb0aca8246498ad252b6e2bc0bbbcece5cf61da99e37715f0e718b56e8c4f670da69a77efcff982ac795e02cf8ad9426313b0970b99c04030d56f294d89d65dd6e16298cfe637127662c9f6681c568246b30986e57809df9e0a5dd25f44497ef5b86e65cceb34d79fbe19f03deb11ae1285f355b95e13a30986e17efadef3d64479f54ddeb3098e85f24933629a32bd3c2ff3c77b229bcc6e765b8ec371d3ed979e46299384d6f5505e270753d1fde579d84ccedf67ca66f5))))))))))))
(br 114
(br 166
(br 143
(br 135
(pk 8 27 0x3ea54d6dd25695040913eed69453b7bc7a07a1cff386d6bb27a389e2b963ef5eed4dac98b4139733a483302e3855c6659c9daaa59117586bebf2c57871976e7261aac76c16899dd6463d0265bac1622468e85f1079b6fe8f027cbe3903c092fe7cebf4adccf156b7cdb5de5acc38febbc81a5495eab36882ccf645ea7cd3fdaa072b88d96b8ab1416188a99daa39920135986b769dd66767daa071c9c7f8627c709ff42aef466b323be3ee5a39e73e554958a671311c45cf8cf84ea855de3942f8df02ef0525f1bd53912814934795377b4cff5e13eff78bcb652bad9965b2ba49dfa45213faf6a9481e27b0c4f6b15793c68ab3901774d2a2ccf8990e31314837a04a4d9aeceacbb3be33efe04d394d27a5923756929796580a6c031ea4ca857df8f77)
(br 145
(pk 8 27 0x7dbd412a82e09347b48b95c14f864996c3f0d96b488bd89ba47bcf3dcb9ba27f1af6c0931012622a197bbdefa72e15d394aef52114513c0516db113aa775e8a22d664f95dfc4f028455fa9ba5727e54a8aedf31afab3106733cfcadf0aa308b521163f2f638177f23a949c8f041fa38272cf3cdd13bfb2d0caccfb7a07a28fb96ed1159af5b458a3f6966d8ad1d05956607ea22919b1bd397368eecbd5662729efcf8bd2be7cff6a9cb9495447e78ae933be64bbca6d750399f71c7811fa8ce550e07e47ab3eb313abed11e854ce7fd04ca3994969b639d567de92cb12feebbda23d59b4a3968ad96274922565ed2f)
(br 155
(pk 8 26 0x1ee79e0794ace3b2c4f9f34aecb7de387be26e2481f1c1730c895be26393394a5e316ab0c49f3ac08f767c4f8920a51604199128e43797b7dac462672a3e7c5e55b7dc6029ff2366d8e532ef20de322513e823d2b8bda5148e271babd9a54d945bc634c0f10b3e4aa0f549253817eb57c4ff11a752779704e5f966d32c2febbe41461bf8d571e99e7fc4eea6186e1265825248ecc17d2bab39bf7a31a35d999fbe5b13f79de471f7441cf88bc6bd59599cb8afde1a9128aef1b3e72e5bbe025bf9f35acaf4a59c022a2f73e3966d96c14570ac71e8cb45277f15c47b338c6fcfa49a6e0bc4fbc59f0ca59f30cd667b2c8aef7c14e7e949ccb3d8f)
(pk 8 35 0xeb1e37e7c8c3c36e471442dcf47066b71eb49a42a9e01558ea04bcb36917b7d6e014fc99956653e79662ce3e9493109fe516f1dd82a6b7b80a234f11695d9cbc805468ef1884ff17e148e18d2fd25f6f0c443f294133c427f8bcc378daa3d27ced1303e588c210dc7bd1d41fc74325589f570125f0791cf5a4b4461a47d99e7e4dde07279e29bc260b24fd4172e17a5779eb14b46222d58e8c8fdea55b097e082497fea492f9784ca42b96bd2d95d143bd1f972c246f78c72baac9cb89f17c732ecc6ee5521369de48f22fada11f965e5b6913efa466ed47912acfeaa068095c5ebd2d11692462b91296ec427fb5472072715d9637))))
(br 155
(br 139
(pk 9 26 0x47a9441018e3de1c517de18e123ef846cc8e1acd22c6d410071f78611f0eaff79ada72cf7c59f79c9bfa584d2626f08b3d3bd9c77eff90aa0189b88c733b7d8566f20936e4ca511790499c6f953c86ab6caad364224e08ef80e5a4835e5b7d66232a92fba786f2575b6a7d1c45b09cb8589532916b05a4a28e5cb21abca3b4b7cc2c1109440572f4a25e3c72f7e92c252d98aa8a2aad138dcae3918a71b9d7e9b0e9cf0fc43918f03739619148e798df48d272a0cb44f6d45acc0df4a0a88a235268ac37c261b222e5813cb2b944227267b4a3f7c52c7cbd47e1ca925655f24dffbbdf7df08a0c2d92673102d7ffd46155e3c77efb09c61318bae89266ccb529e91eaa3fe71b44abe4752ab0aae5ac2cb098d367c97822ba0b2c16678afed34b953e7fdd7b29447a61adf1)
(br 136
(pk 9 27 0x3cf2d6959d888f7f1ae7711a0b0557e2fdbb05644b9ea3f79e095def87a390b80a0f0d60f73e955839f1cdd2700bba1373bf835b75cb93eeb59139543775670528b157a54fafd1c10bea20a5165727d94549a27477502b28e44dce6d3109f327ed84fa4cc338c7fe35aac27e17c4dc6198994e4df1315f741bf3f8cd205ef86e9abf13a3baca816465967b30ff87fd55f4d3afdf797689695f63518167318dd8cd8daa2d662702649a60842751f941902fcb83f719d7f0944dca2c0bb308c5c158259f38cb89c4cebdadfc6c51b7dce6b13813e42ab3a7c7fc3fb21fff3cf3c62130d9977f738de6d7905a55654e7c876f9fd66dd69d2a08e4b8849242d62e7c4e75b7d4564372ffe384fb7c72dd8279ea4955531431ab212ae5223cadf73adfe088ebe0ad263912a555f67c84419a667c1e49275981)
(br 111
(pk 2 2 0x26c3eb)
(br 83
(pk 7 30 0x77f1073c8926ae6786cb415cb7981e79f3c70c6a09d7c35ab90b080b7e7791a4acbb30afc593595993e03f48b2517794bcf4cafcb43515b555e3c08aba08299ef184c7202d3e955f8ad0e1b6157cd6459a2cb65ce2ff02aef8b88b3e49dd95416791b8f44e45)
(br 161
(pk 2 1 0x1bc9f)
(br 102
(pk 5 19 0x75fe3794d40c96c56ae4b77c83c4a21c3dfd3deca4d8e9513914578f)
(pk 9 27 0x10ee222018ad9566555d76451a705bad973e1713c548e524f84ece416b33e75b082b1b2a69b89c2aaec987ff1c625bb30c05dc4b564172a6d358549f2386a0b99c3333f33a4bb1ac9fe711df91c22ca5a1cf4f2393e92bbef0cb82985b4a5c4c20b0db54ff4c9c6215deed876d36c924e0d8ef9b249b655756124939182dd70e70d649a1b13d7cd61abf88a228717df853e1845a1e64a5c98056138bea30bfae2c27e76530f5aec77b3ec245b2e756d0d1ef0ab288ba95e39fd548724aba33af8ad96444e79282ef3ff8cc2672bb28465af3dce61ac5479aeb3cf839f38a3854171382dcea47ff19444ccf94ad3de46e26b11a286c499b762d95d54cff8c6b0b378cf828ac1777a64931128a4aca6b26db0acbc64d719ef1e67dd67fcb0c4a59646678a5d20af07638d45ca4d3ed9b135b3c552a718f11ee82a60ca39a658032f2d13ff51f0ef5663af2b82986d27f80a351163866f29fbf15e65aae28f0c5e73493e758b9175b3ae0c8b549a42d07a7b5870de53cff3f96f2fbc3113e52263bd24317c828851d365a6b23889ff079dea51e2379e9b18a6dbb016c9761623386ef690841f9630cb662c5a57418c5f86929d736d123e39fdf)))))))
(br 161
(pk 9 36 0xb710e0d2d84da49e1a956b779a55100a14eb736d2912f358ae933ca280a0d43bcb3ac53cc242fbfea3a97d91cc8fd39052566b4927abb25f5ba54a55594a875f8ab22b700c1a5e14a5e35b9723e64d84827c885cf6dd54a5fad33825a23d3acde9c8ebf08f5a9c79e9c2f23f46934fd6e86a479c500dce6d2d84d36799c856f3bb2d1165e45510aefa7fde2c147a8e5b228e56ed223cc576392ac9300d6ed297b20681550bc2ff359be91412bd1e96a48896d7e4e2a8357efe1b15614e01915e6b7297a9697e44417d57e8fff190e04face3b48fa597d05f09c749289fc36f39613e34ade08f44e61acacc7325d4ae705c357efa0216156aa0b84e8f0d0db2c041e11eaa131553c97ced51ea2ac1c053d14514d2ae47916921bc6249a3cae41adb1eb972d0d46d41658681ad65e0780941a4e75027f0586f0867cbdf)
(br 173
(pk 8 34 0x19f0424ae516e5345a5c99c2aef53eb6dbf7b05f32a1de42aef479c66eefc947211bb0aec598925eb46d394a3f302f9eb094cd18435fc46971b172ef24579c137566bb28b28e54bc422c5746d3945e47a6b2922fb66f8123f8c22233fa95e5c721508c8f6cd03cd667ca63d661d7d99af63de197b3290d08fd1e54e121fc6021ec72881be64e2d2f2945e31b21388a4790e04c7e7d194cd16efde4cfb59e54bbe297f255bfe337c39e670b21c165e6c51e3954eb2511c5657981e388cb60d02470067dce79b6530da76e505f3b7ccf40b1302f7c0922070f56d714cb97a95e4b3ef16c04024fa311de71a46f3038a9de137f37c872db8e5e5337887a76c773997058129dab602675f89d1e7f06e1cb)
(br 156
(pk 0 0 0x0)
(br 164
(pk 8 22 0x1f60be92bc8cf1c49f5a321fcc471734e536854a4ca8736e15242567d2e5e54ad25a0e1ada943f98a40b94f36d2b9398568bde3908c19ab20b3e8cfbe1f98a60b7c3fad6fe34f30cc727ddd08bbdda1cf0147c7017052a469b77c49513987cdac26f7a4c560928ac9ac17664d3ce3cce1265150b66acd9723d566b6f9348bc68c8f51268e79664e0df9fc26ff8a02438d8f346fe61b2149147c10d)
(br 159
(pk 8 25 0x5e62cac27140e1b5d9d72d6d91f9311e3c8b5b91d6c8f616b15c9f03d7e479f4891f4f13f80a8f5d86d94dd3158d73a5c176cfe820d65b29c4f514bf2b9765faaf8b2c2ac20d34e509fe74c96c864aed2025ca2202e5897bf09505ebdda4cb59cc52a276f113caee732f0afda05f0bc378b5db894ca931955ca20722b4add96bf710ccbcde1af293c0f22adb23f0b84a0713ebb0d8f7cb3fafc2f4bb8f784b98835935db085f961b2296c09841981aea39add2f9472cb618a4d76014bdceae35a281e188140357d0ec23d68a0b2c57ed2dafc199863f1107ea6c0306abe1a81e21039266b22835bf5bb9d2e23caeda04364dc2bf1410abbd96ca8e7fdda0d39)
(pk 8 28 0x32677ef8f43d77f6b723e848f4a57ed50a9c61642358445d6d36d9aab7c4ce0d139ff08197debcce34f5fda31497f0967173af7fc932df29483895f7954959fe299739c74afc091ed99ff6b3a93e5bc978ed2f571f77d9f5dadd2f95cffa0bb5fc0b5d897ce67b859fedf28b78d66cf884e32f6a9be70f9c6be4a3dc1f2dd601ca179c53e916bf3fb8c786c79d267139af47bad4a0b3fb44d2560be5f26efab358a159e9cb8895d9638ffbeae2adb22bc88a3a5c04c7b89fc5620f1f24982c360d39))))))))
(br 174
(br 159
(br 140
(pk 9 30 0xdefc3571089d1c353fdf535e2d2e6181d32b78ed21f9de677392f292cb584f4be510c95ca2450d72b0a071f38ad611149f04efa973a2789f0fc8d65dab7a3a65ffd046cf396278673d7689c8945625fe873d1d343f7126b4a72229788a4f87c1c54f7ff1b0bf28357d3a137070343d069c8e96b8e5db8594f7de6a75b7bb4721cfd038ed31bc34f03adeb74beafb76c72871649f211167555b2842c0becdb43b295639570cc9ab0fff2de27c21c27c37ff6d1ad6fe25bcab116e3e5c03d2bab8abefbce43833655914f395697d217897eb022c93e9add7ff758de398dd4531a7143d37a6ae396fb8751a5c969864b96e5e5c5371bdd67a772373dbcb7cc89efa997391e516912b753509e7a072db2fa03cd65393b4b48d966593843f4090ed205ede9a8efa13e42cdb4b91c878622ad156dd0222d32ca1a8dbdc4f25c57397368248c1752b09862f57c9e223a271ed9bf)
(br 120
(pk 7 23 0xeb243e0706be89d357bda4bed8b4e6789c737d28ee94888556e3a471de2e2ea5e38979e9c4ba3e05d49ff4c88b72d50a8e5357a558e97b1d5c2d392789f0295cab617f1863b4bb81a2f7103a642a8e771d6b1fc53c6fc5d8f)
(pk 9 25 0x7ba485e32e6155cffbb245e5a52ebaf97a0814f7739ff223545fbb1e33dbb4f113c228fddbf2c8a8f716f749e671081e2717b2add7404e22f5b99e5ad2fa8fcb16c05a57f84d88ae5ebf77388d3c4aefaa7c422f5976b298dc27f47b9d7fb1016b389c776f4438ad85c7631ccb12ff4e90e36287dd4c94b0afd6f02b9dfc1ddd298e72e76a375e153ba3c972d9a1652f1e17bdbc862f694faceb4c7b1ed48ae5f248f38d9d897e59e2cb4c89d8491b1cf86299a3d8a8e3da718f926f1da8f9a59b7bd2cb8bb8aeba475fadc74b48dc5ac5b235dac8aef6592f491dd748f7e4bcd4fb6f1f11eae4533774d61dc2d26711fba8c3402e232f5964b3f4bc3f38f957209101dac363897bebca6a239634598b5b889acba3e6535a91ac1e59558e366fc7b9af08d675347387cc329113fe03c152e17f106b549365897139d5fa69dabaa7e3c33ded5f1ea6c3f206f2922a3feee65bea1ce2ab069dd1e02c25d7f3b63f5)))
(br 155
(br 171
(pk 9 31 0x390ad3da2d557d4ccf3dcff94b1cf3d251492392510e91cd36618e9453ca691aaf8afa34a34e9c9229d17cffabe69e0843a2992894cf48e2ba996ce451d50ea38d32cd1daacf9f4dc172cf4a7872a652decd135a53657d894c9f26c78084de9e8f5fe9d9f2da652503da43ed5363357a27fee6931a530cd1e0b9ad235643eb4d234cba2147b3c05cba9e5b0e567f7086ca3c77722c908140ccea4a8b89f4d174896c3991a2eee4a5af99ed20b847569b28a3986f7df2389ea68f49ca159f7df43abe3ad503d365a1cade6b651d93c41ab49753514ae566599132e7bac9bef2092d696ac7b917dd3665f623de09269f2963b28aeca07a3b4aebceec29a791e68bab6360f492b3d66597bb553227cea44a21eab945d0472e702b3e91a69eab69b34eb369920671fbe4537d4f2c6b2981)
(pk 8 33 0x9a0f612baf5a5ba1774517d6da3db43f00334b1c748ab3491380ac8d8938de22827fd1dce6d0e6cbf8c3055f0d475a715adb691c522acd6524bcf3d48fcb1ff88e229c04c0cb4506b6d25f7109feaf882b6213fc75abe51c3d5a65ba8f9b107cafa28ba3dd8b6ecd98bb7bde85ee8ddb3cbd9bbe09fbebd13a484f6d8843f647fd96df2f713ddac2b491171655fb49add4a5becba7c69c13f05f767cff73885ee1fd96522acdab13a6c3ed50d9865a0786aaf9672da4ae59215fb3edf15c42727c340c53baf2ee74b948d19c2e314dcb2e8b9fccf9d2ce89b57ab31ac8905698b0d5369e8e2b4d53))
(br 165
(br 140
(br 133
(pk 7 18 0x9f4639da53c5e8fd4b423f7f0dce8eed695b96a4a17b9f4f0490cd39d48747860dfd5ac9b327d7f8085202094f0ca2f2edfa9ad583a7b4f0a98d3d36988a32d1f1129ad0e7dd5010f0cb4ff6f0c7532f771)
(pk 9 31 0x15b0c5df189f485cc3226de125f9a84e0f4f00fd2d63b4cb7f971ef0effe04ef77d7974f4788ad6f164f9f66c2299d4a0789f1bc8d0e2b3fef2e829fba0abfcb7e52ac2efd4beeaed23d52de5d3fb4e3dfc8b13fc2af162b6545ca6684be714c69e3dd5bc819c303aeb491c7149cdd85f4f3591e6c9ad90ff3e07efa1ee8a27da49c4736f2e2e9e33978b3e1819b0d36172cf908723b353cf1e57ff3fdab6e9909f3fc0e231d27610e5ecf3da522b692dcf7b223ce09e8a7fbdc2a8ba6dda229d117ee27b0c03d9ea3df3e6b5bb561d9a9913ce4ce5e231ec7ba6d1855e51c7ad29e6b4cad027d346dd67b3388edb13d773e01eb6d948ad1667d2756b269199ce4fe45f0f44e8c399aeb6e09edd4434476c49c23b79fe1390b29973ef70846f2d65c270d3ab58122f91af4d1627739ec560cc449a94a39d0ef69da0469ba68e6af918e87e78bda2c419f913ec96efad5979689f6f2ca88f96f012ace187dce69b85da76e8cfedcb552fa0f1))
(br 143
(pk 9 28 0x1c56c27d94156f38b58f73fa288d3c9a48df2314d61bcf27333d2348bf4ff9f6c9c5fcb2f635b7c893648162f7e27a9b1f4f17c9ef8a91193ee8b627d65171396ee27b81c27d6c4e26e1e6ee9366467a6bfade0946b05396f88f4fe071386f9a40d76467d9ba537c9eb7d699940472074d6a83407b7b30cfa33794c788e477b8b14d88948bc21b7085fe456f957bad698e279239a2b2accf1159eebc4a454c9034dd72f166ebfade8f6d3480beb3e8e1579039f4356f00c79667b108e47a277f13cbcb30130ccf1ca39eeb7693fc9fbe21f7e6f53621f0e19df4c8a9d0cef8850f350106652797d5ea1c81f12299f070a77dac23d4a2ccff8c07b31499f4fbb2192dad246d3e3727af65dc78f7643df97d495bac93ade3e0cf27f687d36827303949458ff0cbc647e2ca2206b58d6199e5ec3fd6d32378165f072b64eb3693c8de679c97b1c44a5256c0ea5653fdd48a27cab6143e7b71599ac1b0e2d9789f768ff3)
(br 164
(pk 7 21 0x1167858bdf7c8e92b67f9fccb88edc366769657994bc81a3b473875b118250a91d73c93a49abdc8e3a93be02c79241cfaa669645ab77e33c1a8e65de61cd6734a5f6be694d45238d76edf297d4d5ff124a381cff1c88fcb3446046b7b935fc4636f322997eb)
(pk 9 25 0x733dc2ece77cd64d73fc47fbfe670de6bca712ddb89e477e7d3f0ecdfc1ed98687fe2990699d6da92949c362dcd2ade774a445a57ec2ca7b138a5365e1bc3527b28b2c717f9865e3dd8b6b42745592334bea11a046a39fe2acbc0acfa5f138832c2b286f4f3fafdacd5650d1a5ba67ada2eed2d35be80accd54f3eeab2ce6cddbb4cef9d1486ed97d066150e4de04f773f53f82381dfea8cb46f9beec1d37917991f547b83a6afe3cdf26b2c73fe7b37d6834d3d3412ed79997755946450b77eec4d77cf6ed4c83335885aa049b1e1b13a1c4f7d2d46624d9e87478836fbef513d4aedc5ab4d2f1ff4171222ddbc7c6b17abe0753e399443e76804becccfcd0bce935fd4a5bf10bdc6ec3d0e669fca2e2b607bc5d4bd6e2761291d279185405ee1cc9f7e02adc5e9abf1d292d2d85749c57e6b4d2d9165f19434040e7b5f9ef1e7107d340d27dc51a2e4a7b26b2d0844f9ae5f3fc3d2f07d7eb3662de907a8eec14866cf8f810f497c09febf8f26bfefc9))))
(br 135
(pk 5 14 0x54d30d1cc6f8a1f37f749b4a2302237b2888aa676d91d11)
(br 176
(pk 8 32 0xc2d27ff535b549e20c9a93dd4a421fa19a4a15c227dcfa5327d393fc970e409a43ec236106584e87f8d8e7554c1c8ea9bf8c221eb03abe0f1fd05e43f6e8e984a38a079fe6b09ba6ddb8b6cff52f587efceab61eebe4ba30f71ebf9203be88ba5765a05412ce496d749c566894a4a092e7935f509d18a6ba1753573938e445e91b9386f2559ac561ae973db9fcda1a23d777cafe511)
(br 163
(pk 8 25 0xc33fa5c75765b1eb7697d7957c27e68d324a7e94ffa91db36f42d9a7fb33cce7830dce978f5100a69ff08745334b6b74d4b4edbd79bc6b35bdf584a26b1f3cd34044cbda3c14eb8752854ff9781f049fe4f5bcd05fda75049770c5af21557df48ca31c2d9aea293dc747966047b0d7d5d3a8ea6a644b8a927c9acf37a4d5af347616959df876cfa72eaf23a750d5f80f6e0f9ce3a133404a095206e12f53cfa3cbdef5aa15269d0e8f8ce6b5202457a8abc2e188cea1a32fd70e068ee930c129442117f171aeb0ae967c3f013adf5140d521f414d5d53)
(pk 8 29 0x16e213fbc99edf29b44a5848191a6a7d1b8e1b6f2ed23f591e2e3982e29ad18a2defa3cfafe114508868628b1612db7cff369ff158faa6feeb37d3522499bfa476fd088e786dc73a0891b0a3cc25b05769b63835e7621181ce9699e7fc56673b7cabeeb2d82e221559b7c244746caed2bfe4567f8718d5b520e90fd68cb55f05c47f43b661cd9c44725326688eec8f0223856d894c83eb3fe673cecdbeb737d3694535a8c1704806470f732e2e7b1697221466b0e6654ad2a667362b67e9b9cc4f04a47dffa1bd48463653f21cde60b8b47d66ca6b924cb7c0924a61a3ae38e4877bb7d67760177d1e3d741d2d8e6599147b2a329bf)))))))
(br 102
(pk 8 21 0x1be7b8b3beee5a71ca718e498efe31eeed2eaee3de6d25d869bb51ea55a5e2ac5f6e0f51f968840c7a1335a488fea5897b44895a56e76ba8f6f23dd89448d77e67f2d058dc5e2bf73a7f0dc7f8ccb2162b195667f0df2d53aebc9c44c3aced532fa8d7e6d149fa32837017cc2c78d313711f176aa73df5058e96ac8cbd5352d7176c97d5ba5c491af29c373b7da51f966d2ada29a86849ed7d2eb45d4972bbc97cd208ddd5e5bb8d25d1eee5e71b244ab7691d492c86ecb797fa00c471e6d026ea3cd3388052e6e97f68875b2b82e92e246fa0715eecd6f2e3be625d7657471ee468e34c09f694351d5924f28b6fe16fccf347b9c974d7261a17cd55)
(br 94
(pk 9 39 0x247f2ca2d2ca1b61179cb906d176be8141af2650f725ab41651f15a326a5a0e314be556113efb96576916c2f8341ff218b586c1f056eaef6206bc906a7c56152d1f8ab8322c4f20d7d1786d482cda18a3c2c77d1cae65a932e49f782658fc65ee868dafaa665b59d1d647fd06978ebc87e7fda455827ddf5d8550cda63968cb9ee3a22cfe8edf0b362ed9206bd9851dcb81ad3f737d1829979572c8d7622cd65b2f85ecaaf6426c7790297eaa3e3afba3d941a85f07d49afcf1dae3252e504fed17b6050f62a8c47e782c931c05dd11b129247e79e5638bb5a767e4a3f90d9b7a83e3dd26c99674b258ba849cb35ce5f7dc535188e7525c4af941653b319c32e74d8c935924becc2f53472cc1168a85bf75b26aa8b70bcbb81214deeb31bf247c5b76f5cb2ffc9a7cf03d35ce18272d1d6f15467dc2c1f03d6815091b37dcb9a437f4517d0515ca2aa02c781f5501997817a82cd607e13f8cb2de10d06c5fba21d559697da416460d7d599ee937637)
(br 188
(pk 0 0 0x0)
(br 190
(pk 8 26 0x491d1e8cf35e65115b441a8c49fd08cb204ad6bb1885e040e0666b0d922c5f4923dcd13c1f6bca1631cf17a4fedf1aec9d01597b0b4ea7cf6074f011ac364ec4051bd1e9a1313e468779ef71930d013dd7492dd3faede7bb8876715936c832a7097d11c077d5b68ed7c4e33385e3e4764a9d7423df17b8be8111aec05dc61b21f235bfcf24aa77f21c366a7107dc5864835447723eb96752ea3adc334391404ae2ff2f487e315d969dd1e47f3c1d64efc05eea52f03f67e8745ea2439fc2cea0b4b9e61a1ae41979e79ebe8eb740a1b013f82f083d8e7b35c63a247463702b77460b474d0fc5e0d53)
(pk 8 25 0xcbe2c21d1ec6e72efbb0b7c55716fe59b165c7ccb119aa8fcd1a60fe7c465525df73dc56cb0dddcfe0d036371472ca6ed24b83777ea59769fd04cb295d14c78c476e5cd3eef966fce22f72e4d4b934343ff6708045f1c8e2918e5a55b17c37508d3572e0b65bb88cacbf3b8ad1c5d83e42f16eab9602c79bfd57e02a5ceec20d1bee8498dc49e88e6fb8dee227bb996a406e5b0cdf3013b165cffbef64730d9fc7bbd8acba18a30de6aedcb07f45e46589731278ddda3d0ffa83732edc347b9a16f2db91cd6e7b99775ac8ea698b658e15e6ae2516dc4161b4767c3f4d527753)))))))
(br 166
(br 106
(br 120
(br 139
(pk 8 24 0x412edf75b6270b2a92bf472e894d4da15d2c71e2c356b8a6dd42747ef03992c71db16f788b8e5996622948847b51dd7baa6c62534f91c8efb2a3952bee4a859daaa6d2f7bcb5363175f23bca638a877a90aad7526f62378716ff83f2d312f51f48a6e7218e597aef4d8c52d52bcb9afb48eed06db5e5238c5bb771ac4392829b5dbe8e5a26bc16bcc9616e82cd68904aef627c345c4462bcbf68574e112189d0c4585f55f06a09f44417623910e4936242a69ca20dead7119f4efb9069b18baabcd3886552291a3142276df718a6cb59637)
(pk 9 29 0x1361577bfbeb3e292a99775adb6589dda2936f911ca8921dfbfb762952ab88e66c55faea08d9375a18f41b02aecff228ac7a3144a94d4b5f5d762e2af9a419cf1e46edcb9768add6f2b5dd2a3b85919e41793197d898b3fe95617964c72eb3e1bb8c4a462ba91cd9c7e861f1cb20abc2ba733e15e573fd6e61afd84fe27d8806eb412aded4e3bb585eabc627745cfe159aeaf19acaa2aa905b2c084a3fbd0393c1fb5e0b97bda3ff513e4b8cd0db2cd6860bd578c0649b6f148b3392bba57719a0b8ecda7fdd59627c4ef19afe855449b5f50462572d759acbc21d735fd27bc8857a54d6876167c8a27bd188afd23f8dbb5366978cfe057786c4f88b84626bd89b45396d3ba86867dddaf797d78d844e314aaf461772d1888532555b98775538ee4e77deb723971c5e5997760b523bcd446af015ad39f1c2a9130c6e41278649cfde86d7e0295ddc4fa3e5))
(br 156
(br 141
(pk 3 5 0xbe95eea5161)
(br 188
(pk 7 16 0x39c3fd3e26e02a94b93589fbefb04dfcb926362937973ff321dbdf4d41749b6297253717b8b7d2edbcb9698bef8d39d5e1cb8c536a7df7d88e66d739af0a71b0be51c980304b4436eb65b897e51df3f88f5)
(pk 9 20 0x35e438ee768b888932313274f977cecfef82e69111461c57df37e5f32c9dee6532f08ed767db891c4523417a7ca6e65bccda65266f8c5fc7ba3326692f08f173a64958ed669c8627c620dc7376dfc2aa082e9b87c204efcd1fcc21b359fd26df0bdee739267be537d44e728f13147b6d787e955a4d937bee76e9f60221b8b29976b1bc4e95521c39adf295d634e455afe6b144fe7f96ef80bb8ecc28cfda2b35bad62b7d4fc120fd1df2c771dbc49f014ca1cf44a74db3abc6121f267b9fe1e8139888674d39afd0f53a659403be517d8e61309fc045a8641fbc5964d3d10e64e37fe44507eb489c25d912737cbb21b3f351c91fc04f114ffd03be2b389108f69261c27d18224faa8fe4e295737c6222ee14a272cd65e6fabc13eaa2bd94d7a26ec7fcb0d9dd248e68ce2f05e677bb970dc723bea47749a9f58a8e189788c2e11079af328fc679b1484cd603c4af125dd951dc5d657ad1151df55393d76cb341cfeb49f788f746270e2d77349aaf1ef1f264cbe8de7c357e8f427caabbdc367d7f19e6c1fc7374fb8700abc24c7e2f9b355d)))
(br 102
(br 182
(pk 7 32 0x46797b269bfa9f09ca85662b4eca1abea08368c5e1399c8cb54fb4e39b26768e869b08a8286f6d1cb54fb26b76be6944178fe49679c3b1b877e310c2c593fa6e6a46f5dbe25e8a8aacaba717b8551f810bfa9377c1b0d)
(br 206
(pk 8 25 0xdfdd4969952c9be3df754f9cbcaf10a9bee2fb1fdbe2f65311ded4224e0d3bcb2134aa483462d3bfcd0aaef1d650dad34bb6f180a73d235e56a8eca0b414926a3778541a51bd3bd4fbcb9c4e69d65e4a2868e91a4a97f525f196686772e1bec8f0ddbd42617f973a9e5fbeb937dc4542f2738815a85f7a0d2d41a21cd9224da8082dc402aaf2e0d6fae8123974347239795655af374d397b9cba0d1b9d472eefb24db52e96a3719c560b7386f5c973c15134a82f6bc05dfe5d35cb194b2438f34044aaf50cbc95179cbbeab8ee17b9704bcf525387ebdb537c3452ad41765f45e26ee7e24bb7da21ba82df42e145dd6a7bac97595c45473eebe8dcc5)
(pk 9 26 0xc2c3e57b914ff0284cbdbe1522506b8845f62b9df470a96f787df790d456a9a3ecefe7d22e90c6c1dd351cc6911ccb4fbef3bfcb8c57b6315377f086657b98a7dbcb8899d6a7685dde3f3db0f1bf8bdafb57d0ab7c6393029cbcf2ee227314fe77a4cd02ef2e92514be3167862ba4840bf1caa1b2df2219d537da95b2256c9664967bd1d36ce10b29fc54ea623fa54b44ff4513bc314bc2ae1de82a29f13b86bd47ef5d0bc34473df743172912b49f63b0dac9ffc6931ee5d97525365aed2a82dd5e5c6f3fa4c5371b618bce44a1786acb7c6e16a48c518a9b9ff14de9f0aa55bef21bbcb9c457caf71efd41a045126c38c3712d3edde2898a498ef43879271a9c95254874f910f775314ac9505dff1fc28aab2ce5c8dc63989c4a287150ae42f4f86d8ac628c40477692f1f62bbe1fe18a8eaedf02947880bdd86e692b6a4d7fc95273af7d9078fa95596b70d4bc17ba7f3ec2ab244a371b4ef7d86845be138c5770a8eefe5a8e24e69f61cfbd74a7c434398a8f7b35)))
(br 200
(pk 0 0 0x0)
(br 96
(br 143
(pk 8 23 0x21b1af2a6bead46e98a772d059df53ac8df1c1a0e6379676a3914384c16b31d6ad522b4ec9889f63b9a815c28dccfa38ec455edf2b99f24f79240b6a67c2c2b551144e47f42b8e02816f83472e6c527963ba697a27ef2194ae59de894dc812dc9bf80d1b5ba5ab2e44adf03c4eb722e5bf95cb465c4926fb1bd941b5a9d95ea402bf86a1f80430bbe054a69652627dda3791adf2d1cafe20e1bef8b1b4a95d0e6bd22d694d2ba38a5df965e20c56836e81ea5227c9acd28ae27681cb34a33db4a9111de9a4847dc42ef293fe15cb52b3e6f8b4d248d37f4e23ba3572bc371965ee2aa06e27c5e65dd03d9fcbfc33e8ef2f8d9121b95ce5caaef35e5a4ef7)
(br 139
(pk 9 28 0x1baf4fb43ac9d4c3773fe577d13809672cf70aa4792fab38d0df2f260d779a5c4a4338f518a29f14cb634c69bcc3d39962bf17c326a7bbbdf60defb9931b7a36c27229261bfe84f749b5a0ec6da3cd1a5f62bf106fd4e34a13f64429a30bbaca0add372c27dc9c4eef70937beef38cf0ef964efa132baf4a209d54ee77cd90c1a61cb7ddc5f477a4bd47111cbcdad2f51caf34435fbca24ae7db8be89d3649c59babf28da8a27b88996ee39a9486219adbe8292017cc320ddf7a00be7b98a4d9ff520dca5909f0b88356afa5abfe65f55fa68a2272ce5ac51cca6eef35e44ed494338a9086eaef14e9a9b3dc43cb8e2963b2dd4174d8a9a69f38ef8169a0d6f906435ade9be7fda5da5fa1a695d6ba710c5c5c4ad126697a6e86e2ea35e59b9dd375c77ddd97)
(br 135
(pk 7 18 0x10aeef2a9a9a72ec96bdcc33f92a3fc901f952624e6875bfa4c867fdda15653df4e2192a93bf0933ddde9f1971d447737d479c6fb9d8561255af2c8678ed4e757249bc4333c7006772d65d4985f51d34777f55134da6fbbcb0a1abc9a820b9ddbe05cb5ee65ca94477528e5788667bf053aa91)
(pk 9 25 0xe752dd79770dcff8fb7ba19a73e21fe184c159b017d492386e0554b9cfeee021bd127ba6e48feff84df72cd28ecb225f6570fc0a5a3b013f9d7c975bef78ee64dc33dcaeb1426fa57b75186ebba2437d8861bf0f4bec61ca84df6f48743232bdda272de8b05d362beb91dba215ea35eddb26355c4321c6fdb34acc3215eaafb21961952391bee6d05d365aeae7fa21c96581a857a1a6c56b6ccbbc85748ef855d2a27efc6e9f6af24cecef08dea6db11b14dc3aa9baebec9de4345c7e0280b0fce16c11dc8adc2af3a7169d7f7a6c3f5b967acfb52a4c8cda70c30e869505c8ad3a6d0cbb9a62a917e8ee20c75aeb13aca56492a2d929b2a9a2f2cb53ed1231536a9d2aebda710ecabc27107089ddde4af65f57f1deeec6addba579edc7494a9cfd5f59f20e5efcd1fdb115a49b504164609f617f4db54d94b4e0d8dcb5ca13a8837d47f010d954a44417965ee90d))))
(pk 9 31 0x22ecb44829dd651a6ff44ddb49140a3628ba6c7c69352601bee3b85c6bf9cd8d91f735068df475a91fc524ce5c3f6344234c22c4b235f7148db69c735eac96869a69181cf164ddd5d90e36eb65912bb1c07091769f06827e68170a2d70aba5721aec1aa7d12f16e752fe6f88ee256bc1cf7f7d91c1a9305d14f1cc2fe61074f0c37ffc7ffb88939752b7627ff5d94fefaf58d0b8eb26f8322d5a72eb2ac98946bf74735ec5d8d2d60cd721bf2edec51d4f926b239a2f359937d9647dd9b1fe91a3fc7fb5fbec24505faf15c590b944ef5cb9d257a39b7cfe48d5ec753ed69b26054d8976dd7d90db484f76f2e3bcd9cba257af205d886f4996f68fb493bac9482ebfefa5569295bbad2edafdda23b137803bfad3175fc7bc731b845db50ff961a0066f63c43ed694deb58b2d7be934aca234f6aba953668b4b9110a9e33ff7c2b8eeb7906f5ef))))))
(br 98
(br 143
(br 119
(pk 7 16 0x3cf7d9c61a91e7c1a1332d3dd4773904e1377911ccec718eccf8e44f94a3b8c7d90895473473ede7a9f295e936d53ab89338ed41cf18919ff3d963d1093c7244a07aca296a754f79e0b9cbb3e454d4c4a4db59b7)
(pk 9 25 0x598bc490dddf97be0f5f56657828c4266f13ef440c9e578c4aa1b9cc4e38d95146c4b7899f770bfdb32cc48a57a91dd5cca38fd49522b2bcae772a8f45eb3f3c33eaf0ff629b279bfe4170dfa84ae4d350529038c2527f1012cd8c4ab13e15ab99f45b20fae5c70d1e7f2d64cb1e0cd538efcb79e5e4f44cc9c51e2be53915446ef2794f94bdecf862ab157acef470e297bf7cb4cf9f6ea5ae33754fe14a7cddeff193265718fd7a64c1fcad924b7d4bb8ab5393c720477ca49bcf03b4e4be4e7718b7c0ef3c7fe0aab2a94580a733cf5213911c7e332602f7e140521085e7a09780aca38c11b9f8f3b3bceb974add1ca525440f29789f3c68d3652657d13bcf5a5785a4497e59371185c471c5941cbd4114af09f3cb4e2547614ae0713e1ae7c7188ca51cb8bd4a8a27c45e586e8e89ffe44a24c9b95f3245c7dec43ef7fa81c075227ad4709f9bef3be6a04dcf5de4beef3981d1277bfe6a52ca1a9c67d89e571068afb99d1c17e3294f3c8bbdba5c5a249f15ce3ed32de7e7f89be3eaa88847cf3bf13ecfab47dcc9ba372913b4aacea13e8a70cfb033f3dc5934d4f3f3e1ba64ef0707bdc3b0349c174d86e0dddd7a8ee2cb29b5))
(br 139
(br 135
(pk 8 27 0x4365ce48f961cd564dbcddc2d16f436c93412ad36772f7ccffa3ad32cee9532e55a91f6f3ef3cd7a65b2f9401778f7389e41829c26bd05bb926d388addce6f2d422ed775503ff31dc08f74f033bd254f776b3ee70a9cfee7bc94d9565ab75ab3e52f1a2596c98de4d5e68a4b89f73a3c04c45a4f65110abe77a4b81c638437af748928a393dda55e6c4056af2a569d7a0df0fe6ca4320c220e67c04c4af2ab4b8c0b8b7ba5f1bcab41297ffcb5e99c869e2ac6f55014337dcff4799313f2c086a7790c81a6f295eb518d92c80cd3e4bca6caa872bc62efbf295a7cf)
(pk 9 28 0xc6b97138346572e64f1a37a7b75cf65d7937a49bf3c2a8f96598123989d7acb8c397771e99de4167189c6c52a8e222bb2ddcb40c8c47e1cb815a05a6de504b42a312ba3955a4e45ad207b9400e259729956f8063b488e589c164ae19232ddde7a0a3c05f624adb53cf1bdbe8e4bb450447cb68c9bf0559572f7a06a0812b4e9b472a8c48711477940c99ca56d9541631771cbaccff94a3e5f995e2bb440db31cc02726179a3c4bc89c6e09cb281a9f5a813f46215cb32fcc157cc8de9e6a440c463823e6edef13ce308f951c8c47144589f039172deeef9b1964e161889caab5a4cb4a83313e38a65c2a71bcd1d8504bc96554625a22c165792f7ef3c047cf3b825a7f9543775e0dd05ba7fd32c9bdc4e79fe5a405a2115fc75a8ae3920c8af25ad15ea3f9acc1b8a8fb1c9eed17926d5cff9062b9113b487ff276a2db3ef26ca42c418f78f5fbbd6a316886b65de940b650e47d85817ef4147008ab9ce36c4e75aee57806f44abbd90ffe4dcebd0dcaf1ff88dab4892a799453906ed02cec62b52bc5a374adf8aea57d59996f44fed2f595ff472f55e5e8dc39cbf33bde62d37c85dc67927d952bc62a4455ab48391c47cf43))
(br 141
(pk 7 31 0x16aab77f9bc6379ff2b926a9ef51e456f916c5a708abc4fb3e52312a7271e68782271b84e04b7291da6a5588c8a1c0505f4ab96658ac3741116fb9d6e5722872ff649521ed423e69b23ea2f7cd244e024bbcf1bdcecf9170841bd61f3ca8969)
(br 161
(pk 6 19 0x34b8efcdf5fbf80a935a91596c20203cfb7b85540e084f4bcd8933999732e72fd68f57af3)
(br 135
(pk 9 30 0x10c3d8776f9ed3993b27197ff7653b63c176fc932e6f849540f51e48d34da9416556fe5ca8f3e4b26e703b7caa452c93efe3fad56eca550164361164d3f2f3d3cb319bee52b33ec625a82f7fa7597f96ab67c5f9ef1cf3f4ecafb98db28f326fe312a9ff67d6a2a0b50d3d1e093cf478255224730803facfb7c868e5747b7172a827de539937f1bfa9052a15efd0cab67cfeaf26a024af11556fa5c853badda0b493864a812ae8615336c2e1ad93fb29c91e7f6fb3e528eb513ebfef2dd7fe613e8c3ce0a792a8679838de79cf9e7dedf09fa6fcf303c720c9168460a32091acb8c4369654741391e6b472ff7a15d0c127fd363175a3b0a49e7cf22b2ddef1a3caf1bf244cce33bcf04e7c7a46b50209b8eb2aed05c39c6152ad1e46f70992ac9a973bacd244973fad44f0fb236d34abdd1e55ef8af94613ff9f9f13cf3c97c7a9e0ae57399b79f2bbdd24fff7107cf5a37bbc15f7e1c8a3d3cbe94d9684c9765390b597cfe5aef5976c132cb51f9f0241106becbcf8e52a0cce1a4a4ff377)
(pk 9 33 0x1487e872aad1bc76c8bd7833751dcec931eb2e71c8abba10c8ca42d3772d3c6f1c8c44fb4c111cdbbb3efa578ef240a726c8f6241b5a67dd2bac7dc4be88f48d8df919481e865939195a4fba57992b7014bf5a39aa74dbc94bf8bf77bdef166d25a41b9caf13ef50d36cfa4bea248d042c3910c8492b29b67c472c577fadc050b7d086a7489ee32bcddbd1183cefca5af717e861152971ba3fe397ff593c6174aa78238d1fb9c43718ae057f103f161315cdecf92e1f627f79c9df959f478147daacedddf4a577a32bfa93d854d9c35b627de41689231bdce87099ee390fddd9692677d2bd7acfc703ef99f47918a69f2b87e15f51cc39b2081866fba6c6241e596ba95d62a08ac13be25d5ebd020e6cafc52ee4e045977c867f996fe25c09eb4f8034da4a919f21efad19d55dc777502b31e8029b37e08f5dfcbe9bf1c924e24a6dd5dd04719491738f48c4e5524d322a47abc73f3c233bb9c056da837ee9eda553d6ab3754487ee759c2f3))))))
(br 164
(pk 8 26 0x7d07e165a82922d0d2f5b96ba48c367f25db2955e271331ab655128b82e774149369cb83b950885df56e8f46490d0fe0505c436add634fb5dcd66808063994b7ccf305e26af4780b2a09dd1d440d21acec80b9f693ef1cb91a55f42a5580b065351cc1a8eba186b451498aff30281da47b4d5cb5a4af417b8af0271bbcb7ed0be3826fe3decf11c545359413579751c4a85c165a53718a1b893ca2d57bcd1cbc0d2d4a7399da5bde3b96812cd2b65af)
(br 178
(pk 9 26 0x3095cea2e23bef8a3e25a51a6239228f68373b60d4d39caefb946efb7767f16b94feba5aa6b8a5c9ce76d1dbeedb26901f2e010346e28bbbcbac965fc7e2d5dda70572c6fef0de657198645010db176c814ab7786e0af17b8ef7737648efb5153bdcb96b34ddb21b9cc573de4d3be5bc954b51b8547fea06eeea232fbea70fedf770fcb55d2a88c6da73d0cadda477f2498e71f1255ee3ba6975de7186fe5c38e3b7c71d7295739ef666a0be6bac16b511ae8ad25539342f87cb15764b2ce4dfa15857bc554b9448f4d0d09abba7471786d856efd4922ee5f10576a3bf93ed92d46e08bb53974491be96bc5de0d151dd1e7f4dea15a3a486e5e6282b97bb9e5fbcf18de5498ae7f472ad1e1b837cc3d712b88a123fe977986c779a0b82feb1cd28eeb5520f937c5f2449fd0d320a8a492e1f8a80b8bcc58cc775a32b9cf777461a77f555ab2c368f710ad1a38e62abdc45ca5a5d8ec5e09016964cf74e7b7c732da55d23d64daf30d04980be8973944350bfa98a3df4e5a34f4a126733ddd4c526edf4f0ccb7f06bcc6e6206e7186c62bafeb4e51069c344b282c5e92028eaf)
(br 186
(pk 8 22 0x2302f498ab5ef01964d66145dc99edef3bded9cce250171658e3d76c0c8feed40cae9da3f145765d175fdc5f71271eca1fcb90735d7b859c9ed537175c6057af24dff167d791f964329bef80398ae5cef2a0e326bce7f43238158b24e22a0d3dc7baa8038f5790cf9886a53975a9043566df798dc7badc137433f834ba469592b14171392aaa009452a82df71bb822776f89d1d19ac52aa0a9b9be437b8f79505c0ba4c5d26e38cc51cf064bff3b87febc71f395fb56fa0b8a9ba54c31cde735086aa822286b7de63731)
(br 182
(pk 3 4 0xe29aca92f3)
(br 226
(pk 8 27 0xe794f1729f0ed1e4aa9f7f1ea5c9091e43ca7188f2f138228f59caa5f1eb4eb7797e1f17b85e5d131dcabc28ab04c29fe3a4c49a4a88ff08bf90ce3151668fa7de4a262be9df5b548d5ff95f5179764d660d1ea490c168ecb2e796bce218fdffc0b829ee2ec2e0761517028092435f637196427b86d3c33f89c1a5599c8c28a4d540449fd02974e61033df5f41219c5ee8e1fa5cd939c6286fbef3)
(pk 9 25 0x12e3bef96a370685d35c65583701f12bcb8289050c36174d71955af47062813d0ebc2ea23b2e2de61b6c2956bb2f1d69fdc58ea823f94dfaf328bc2d1df5c60dec46ca729f328889c97770df9cca1b8a924e63abb82c659dde56a731548644831dfa8421605f970ef2979f46ceb348e8c43b21357babe0b479dec91a6b2f8935fc37f68b2ce1a6587baba4a3b13726bfa189c8df4370bc35da8f92219c3779335fc27bb099f6152ac21cde21dc147bc67d47978433b1b8374b8ff6e4d1b06f48ce8f41045dcbdee47e51a4bdf5de92b21b2325d95c54449b2ca1b2353e0b0dcfb09834456e51693dfb42e931c678c13817fb6afeef0abff8ff05da15aeec9c5ee8eca3c76a3647d29303867f79f6a9cf1c79864db653b12a7459d9149476581c49ddbbda4bc04735d))))))))
(br 159
(br 119
(pk 8 26 0x59f28644b5b20937878d24da73e8d80ecdb1da39d00c6d592b9abf08af70a4115bb9372c2bcd6481279f35231a9913ed66949f6925bf993e0e64bd96aae44ff313d0e66dbfdf44f3513c5c845ea86f5712fa6ec514c6b2d7a2776a5f3b94bccd7bec7713a31a72de466bc574f36e9ffe301535f445104e44ebf0da1d927a1c7677ea2d5a89cd6e70381eb73aad50f6525e36e597844627024db2c22c939a2bf98bb049a8ac2b7269c8451869d63626f7dd1e6a7b295d81d64b5ce1b014d0753f08db6a97)
(br 175
(pk 7 24 0x613880e4b8539e734536d80a44031cf75089d76ce98776cde197919174d712ded3b5449a420120ad873786af00a7205215aa73db11d6f0fe9a2a228eeda2e79f69ecda03a335b750e116bcfaa406f425d34ed8720a516ed918093cd65717dbc2b5bc5e027dedcb)
(br 182
(pk 8 25 0x511783e7fddab5c24117f5138a20b64b53b010f5c43f7e110f6c99e40dab1392485db7607fe9f78b44123b3167fc3f438d787fda61276ad9c92bf76b0cc93c22d3827cced75eb3b667add1987e0576ab93fe3d13a08ed0e9961113ac5393d68da79b5ea503b491968ce22d3c4fbd91fef70865f3cdc72bb405743ad05714f65325ce99ca395db49b4b48a1a7996af376f589cda06e1bd26a367589df4e9da6887f641bd39ee7dc26c5ba679b54a2c4ce7b95846d384b0b5e21f987aa4576e8ac4e742700c3ad794f53ab2f580368b74f7822f4819686fe87eb79ff4122159a3d6fa466eb6a9ff00ca2c3f615a489e6ae28b8243f685f952faecd)
(pk 9 25 0x8cc2f2eace9596113e073fcf2b337af73bcbec45d7d861fffe74fa645d4d3bc5c027261273ca9f3ce91581ec224ec86ccf7b0fb751d80651f292eb6913b2d7e59c32f919ac9cb8f81275b2c2971f6775a1d796674663bd8a9f15a6b092e1a14a9b17f217a6f9baca6e1f35e5b7a0e789c42222cbfcc3917243bc6ee43cd2ecee8621a79da46770abcf51a72d6abcd250d0ebd2cf1bf04525ec753564d8dfba9dd7a3e177cd7a588b5c549234b292d2466a1d0fc43eb295e974b53204011bf6201ea151d5ea6405fab62992067db1a5b173a9629abdc397770bc894b9c2abd5f8ea8ab9d4ff853247697df4ffe5abe3cc84b6f42a1d9d590bc76ee3b91ba8ead40886b54be570aba8e89f57d643781fc33cd2f92fba9d9d55df4742ab59b0842157751d7e19dc12445d1d07087956ba40d02914d29e68b011dc2798af6e1164fe91975648bc426dd623b12f2bb4af42a3ae2ea084bdf74dbab8e4dee3ccff9fe37bac2a22bd2fbf6b))))
(br 165
(br 133
(br 90
(pk 6 16 0x16b24731a7356c47251049bae250b1bb67927c9e505496e5da9711a9aa24445251bdfa26d99e763d82be4751fa9e50e53347bed)
(pk 9 29 0x7f9ba3ffaf249ee97da50be7fbec7de0ce51f73519e07b4b59133470df6dcfbe7cfa0434bab5695f9451732bba391bec331a62890c812190be6f178e60a02c8d1b107baf78d6a4a27c7b94525386092d471a6b53fa17c0b0e5f8fb0ce68f70fb8728a4a68ed7e7f057ab8946996617cb5234439a78d3c974ffaa49753a9d091f65d137ebcd7353296a77f1a49740668d8575eaee83df2b2929a3f9eeba433f0cbdfe0fbea9a43472e9ac3f29baf4b565033fc7320c4f91705ed4f0fb3f9d6fdb13bb753daa1bdba7bbfcb577ce5e91d7a3b7d6356549047a6c48a3b5e35e73014e89b176eb6220daeb906b57cf7b11eb5ef2c6a6a523b247d48d52eb1d092d4bf9a927bad35534fbd699b124c5fb6646199e3a5d3fd1c77144f4865a7f977ee28a3977f0d85186ddb597f26ab25d94e144e87fa8d94187fcd4767f2db70334be28daf5e753ac9d22d7555cb622c6ec8e79928943975c593592d029fe0421e6bbaf72c8e91a25ad32d48d4c81517490ef52cda9f6d2cb3419e715aa591fa0651fae0c9c93516bfc7bf381a58906ed7d291d9b))
(br 119
(pk 8 36 0xf41186995a8453fd36744e5be61d4f187b1249c92e5a71c962297fc39f68ee68256d915a74b97d49291ccda2b57de504c69ea064ddd888946dc66a94ce1d07874737178efc8ddb643b796c4fb494706fb3c4541cc2a68b4d5d734ffadb1ca95a72347a9c3b586756e1a149f6d5666abeeb4923bd072c693ab976ba91281e7dbcde35e9197a370e49711d5f9133eb7c25ea4bd84645211a6e70c68b1c87305367fda88c8a6b4d7cd3c8ed796b24925aa78a527cc4f3789e927229dd0e6c93870e083dc4c698d9725abd47448dafb529e62e67bad36ed2f4a7e98d09fb5b23fcb78cd1357d935f36140e44a6e5c31c35eee873aa07acdbae8cfae8ba2113c177)
(br 135
(pk 6 17 0x3ebc934796ba90a918ff7bc7753cfee5275e6394da6abeeb614666b3dd69a648ba5b804de07b59443fda692269b277)
(pk 9 30 0x26d26b203243972d206d3251297c39e4dbd8af62178f8f64e59bf0d82f0fc9774133cb23b97f50ebd766bc6bb01f2c21267af25d75a2e270d9ed762b6133c3478b5a30df61fbd05fd5ee3df689c6f1d528b40bcc92191bea5f07a1b6ed27b9b1770aaf445643a169d59b73ba6d85237fc46651cd32224db49f35bcbd9a94844a5ec7bd698fbd23ec9f1f79f0d169e04f36bc799282527b693ed6e6f5d0fb020f12434ffbebca1c44f7015eac9dc0fc25b80956e7947e6996911261575f6154dbdcf33785e043da7e1136b317d7aeddd1eebd1d6bc020f09df4568cc450eb90342f99b51ec3ad7f50856a3bbf6b01bfbe6e234d796a0a6c2a5d0e858f97d4139936de0ef9f68cf8d9769bc590de36ab4e5328754978eb36f98e90de40f9cf0e6567d1ceec4d5f6f71744d53ba893771a40d366bce5cbded1762e431f65ef16152d2ec7c57b15f9d78452f2b721a4a3af62eb5936042dccff37917be7357576bf013dc3ddeb28ad7e02ebcf74dee845dbcd68c1b118d8bcd97f2829b35e411bce5d7a6e01af59e30e19039e6a40f3cbdcbded0fb7bddae90c5ebf0161873cf58e51))))
(br 163
(pk 9 29 0x7f99313540cea4f7f439af27ac92b5761b1d21d0cebf4b6cb7fb1c1f072ed84fe8f5f2ca49c9757a7da6492b21f6c5dc92d614ad2b9ec3f5d94aeeeb69f3375e6791c3a55729443d433c93d016dd1224f9bfcb20457967a91652876d68ed6a895903a1da5ac02f33a35ae97639529690ddcbb2d2e83a03aaea5dfa78ddcf78e5e75b4aecf61b013fd6a693a893cc8b1d7e75f0055d44c30e35ae8682db39abe48e6af0a8af4375163e43ff95d33c927a43b970482e027ca0c5a2d79398064305c833b0f2ff7aff8f7a5578de3b78a891974190ca5f30e79cbbaa2e49b754872fe7440a8fccf05da2362bd27acf21cef4589af39705da2eba7c5ee8c72db57d1da2dd7553ef27fda5dc11687925d7920cf33ddbab7826be8e1b41688735705c1b7fdd68c8721c3e1b610e43fe7627760c8fbebc93103f316c2f85b2726dd0ede7a82fda4707c43f3522d578b7b412ea3b759d21cfe97057b86672b87301a4a6a72079683957da8dd7f75456115da239df9352d56cb90b61d2675a65ee3fc5deb4cf68ddc2ea74c2365a8af876c4baf16d11dd230a4afc0ef16eb2babda23a3f644d533e6395ab74ffbac7f8e8d86cd)
(br 180
(pk 7 23 0x39b3be9b793f8fece43fdd9444a21beb3bf4a9e41934d7262c673b0afef04b27404f183a7202f336a34df10fc52efb449ba4d6c687de6030adbe5e0ad1c7118dbb95efa594b9fe0d)
(br 164
(pk 9 26 0x35e0b968b53af275e1231cdfc8be534a888191969ee23b251377290624c2e49b56187110f88dda437b10cf72eb59ba6b5a834ff5f0ac75cd3a223fd7cbaaf05a8e6b0874addc3aeb3b51ef847350e5d3fabe156c4f623224dc2cf293cc22ea71b1da32972b7d5e5711bdcdd6705e6a48464422cbbf8819bb95bfda2ef901124e65e1621b17d92894861bf856360e7bc916917a49e7da6add8ec04022fca7b944a50cdf06906096e873de28099de4ff5f2d4bad63399564e944a4d602afe1fa7d3dc1f529b46f0fc1b793a65eb0ac39f9e90a7ec2f803c98234a3aeb439b5fcfbda399a32ea527a6a8bb44211f43db6499fc6f9a6b36bb774b8a7b6e9a6941bf1456afbb5be7ba35f94453763c91158b1528e42376ee0ea943f368e61cf4499ed9a7bbaca38453ebacf8e54a6fee8ba0eaf8aceef1b5e2db22d50fcda4f6e42adf28db80c7)
(pk 9 43 0x5d31ab55c58bdc60809ad9476f98f7af5db9cad360bad6a99e65dbab6ca27b86c77dda67aec8d6857ba0b8ce7a69c8b6d99737d4945a324ed7d85dd8849331732945c4e88d2341716265da2c252ff86fad5e67dad822a6917907b5c4b46ec1972b6c29821b6378938d293dcaed5d8bee7f8255f76ef82934cdfdd0120ce2582b6c122ef682e2f6b4e6413e943f690d96c191a3b6416c94da6b29b1ed0dbc501163048a0badb6e824ff9be740bea98d52c2b2b78f857e494a21410db4e159a8d17296ab469f14a5a2f2e95c39f245894a5641b54b6dbe5ba205cf43665c1267d5bb9be1e645f5ded14bbe1b46e79ad5288e9047df28e6dd00d367f8e77cddd8bdc3df7dac9ab433efb0a915f9acbbb935fc5b27cbace3f41a606633d695d648c5be45b35c4c6bdc3704574d2168bb906be4b8ebebac124400cf34621888e483e601bb5b13fb45beca2b1be689ed641510fbf2a51cb627f806c6bddaa2d65c9a5e3a4dddbb90e05f5c4978e7b38abd6e0d)))))))))))),
(br 126
(br 159
(br 139
(br 109
(pk 9 30 0x1e5c44e56af69bf0d9403c65d4a66e72a194a73f0ed57a0a70cc6d997da64cad58422fb071fe4e750d0b921fcc379cad9ff84579acbcbad414f32075b46558b0c61bf0d96fcebce558b20e87b8d762d465e2ba8def35da5382e3121d1cc6923b1154cdab2b539efd856c29ad8ecda0d0aeb77a262336ae771858b2c2a2adb35dde43ac8598b00651ce3650c6fc6b9d8e5ac4b06d9ff87fe0e6b5df9e016e32296f0b2b8bcf15fcd76799c91c0320598ab6c7606c64db3639c463238d4dffd9443d4dce877f90f55bc9192d44d58e1309bce79916f988c89dda19264ffbf17fcec38538b0b623ff4cad57ed66988613a6cce33969acfb22561ae4765c57b30a9186c8ee33319379649b4b2967121ba94dd7e48c9866ef467318dcb579228ac876b2ad95d77ff708a6513a3bbca6516fb5e81c339bdfee75b5b9c65f9f6bd6b08fedbab8de4cebf299ae7fbbc4de1e30d33588c36d0c66c4cfb7e6232fb0fb7f9261f89a7673cc89acda726516fccec6b3fdcfe7803bbed)
(br 116
(pk 8 23 0x54e3e5a637900c9652b79fff9c07166324cc7717971f2b187c13ce6dbcc6b95d2d331af31ebcf13fff5e89857e2f32584d2a8ebd66dfd03e8cab8fb7be62bf6bbc69bcb9061eac51e22527039095887d948a21bf20f1118768b5667791e847bc8f1b90e4ebd16a5926390f8c8ef25c3ca8923f6413a9c82b26191981935ca4992143c1c591182bdfb6a07c4412455bd5d050e952a78c86e73833411890f8cc910cc72913a1c06ac4f3c34e0898841fbf07df4c379725b267fab1438e63c17287a092d3547f9e1403b9d1e30c4d351cab8af04ce8c86e1135d19b36de7242b83a328f798c67a218e47b7afe6c070d)
(br 94
(pk 3 2 0x1a2f2113d)
(br 121
(pk 7 21 0x10e7a018b1eafaf2ebd3a9c54beed108353606a1c89524a504ed3eb392f281fde9964bac37221ec89ad6a99797538be632a4f54524e1471847cc715b909c356f225f183a8f9c873ab25641fbd15d696d850e7c7190f2f948a21c663d922dc2bc86ebd3fef1df857392defa87cb1e4788951e135bf720e1c97eb69925af44e37bc6d14103be86e08aba5f8f63)
(br 120
(pk 8 23 0xc2b50ac43fa2ef788a328292e508857e309b5504061b8a61ba6d074e651f96957f4167b21bc88a3314f4e110186e6178edfdb26c89ec3f465d72bcbbc1627411886e1a3b6db2ec916fee51bc37494947a271947cd6d5a4a26ac4fb3fcab0b7db5747ae2cfac27bc283ffe525052f9ad933262671e50de1c066f16f50f3c7e5c82b4d68f494bec2f58ae08be92c1aef5b4b4c236a97f29568f3fd6e657184e55cd71a65196d6f4a692ffeac50eeb2eb1ac289cd305bf19bcff02ec31eb721f4918637ea9563c642fb23a4e1497cfb108ac8c96f28afffcab0916ed424abd5b618de9b6ad2f9f671c289ba1e3ff35b26ac61c8741036489df5851748bc68e26186ae87c79c90ec2b4536926bbf)
(pk 8 33 0x9699d163e1990e4df94cb44e7fcaefa0d51f1c577815b528d3496384d192fc45b44ce3963471bd253fcaec9ad8dcc657e22b4ab38d58b8ade4643e13f1887f469958cf1ca1e5f478de18136b728f1de3d472985cbff9fe993bca2df6b649b7afc57b019ed11529c634c2697f2887f1b72c2a328f111a64565210681c2b689686e228255884ff563845bb73a85b3938d24086739877900e516fd24a32824e2381751a6920309d49deb749878b7088a94872cc964cb69904a3313a94da5fdb618911c90cc2a643c845993197d4509c4c8f07b50e45309e547ae8b645116b))))))
(br 143
(pk 8 26 0x8a5aeb9a89cb713562b767391f43a490f2f9fe7192489507c613a0910456d5c11135582273d6119b04df5afcc497f16b0a698f40e8778f88b6cfb353fb89e7044e72536140f6a26c23f57a3e758abcb8f3fa26116713dd8bd3c6ffe78d5d2f83f7a467feddd6b5f3ca5d87e3c41b7432b24b0490cf7bb4ce27ea5a87c421533a5f35a3ca6ea5a5be70e4423cf2fd21cac7beb03b0a454a905d4a4f76e7d6738d920f380f8f87807b2c166d8b627533396a3d36bb020f8f4ca7d5b68cc44e47158508c7cac609f7727dbd138689a9cc919e1e06f508262ca1a0ff321e22111f3ef8c39ea38ac2da83eb5117d4d5e34524b0a046b0f8af263c15e3cb613497d39073b)
(br 140
(br 106
(pk 9 30 0x5197cae5bde88424714ca1689f971fe7639b9c29e60e253848692f8c726227d0696baf592f91d5c7e65e774dc464774defc02c2fac60b8d7308d7fae9b81c44f422477d9ca0831c21536ad48673cbe73ab824477a652b90c09ce0ebfddb39d7a157d0b939d3d8d09b26473ba47dbd5bb1a83190ae4f5a016109e50382e4be2a7f98c72d28cbab9d2cb71c9396f7dc17759afab2282e402fb1e642f16071f0ad1457ca9281a5289dda5bf43e4503cc9fe7d6d32b0b84c22797c46274703b0bf8dc939b97fb51876e78b6576a32154a764d6b044cab8f4ff1398d85bf027fa8ed70b95ab08992ff398d79ad4ca5709f8c61cd593750b9465ab6173e93b612c9c1f139950c44aa20b3f9e5dce572304821fd1088482bd621b0bdb671860da84e04f3462315de82ae76530efc73c18cc38a21ee344ed239144c3c988a6a27de82e6340935fa7d02f97564cc643931a7adca0ad44e3e65016144e61772077d691cb562e443e714b9c07ad9)
(br 115
(pk 7 17 0xc23b79f4b444f45234d4c70ff2d5651d2307ec32bb0aa9cc28ab7309847a8e29d8530c5e8a7d25926e6d4f5a11c3fee0ea0919698c8ac6c3cc438c278a73699f6461f78ead6ac4e378c4a42e0fc9ac3dd6575a89edef3)
(br 111
(pk 4 4 0x3a3877ea1e53f4b40f85)
(br 90
(pk 7 28 0x369860fb6221e383ed86b44756b6e158e469a46b4519b24539de2d056a42ac6dd2a6b968e958f6a32dc9158d235ea1909fd08a1aae2ffcb7e53e9cb0bc5ac91f9c9e423a452b9ff09184b3f474e9ba8b7286427853cd649c0cced81dd687)
(pk 9 40 0x1e6042512253d4be34c9e61a0ad6dd64dae73939f0a5ab9f08ebce5e6e7fa7393bac0e874324120fd73bffbcddaeb3ea0b9ce30b6324390eae7b59836a0d039c871daa93724e41c6876d14f6d8dfc4b07eb6d0eea72738ae82d7655625a8589c986156ac822c4171d21ce5ae0e4b1fb9f7ffeeae32337a2f4edbaca886b561751d450e3b573bfc38d05ced5a56d57a22d8d756146f1c658a1dd3720b9d7a62d3c4c1307f6a78c86e27b76ae35627d8de1a7ce13db674dc9f0c81cb8c71c324347219c98fd7aac46267b211608e8c4c35e9056826ff26e35c6b9cb2b261fb56ac4624f77acf6835e2df6c9704c5af5ffda2c283483f4f2e4fed1339d561fbbd6549ce2d076ed6c503d715c69a81283558854cf64cd79495c34de79e0bff8068c99fdb08654b53ff02b1c9079fdb4a803d1316e30e5f659430f434cf46652f599fee0dbc68b3f6db750853c3b6b28f851fee9b8211cf91a68ccceeb8714f78396bf6876cec3c4787b690f209c6313fc4d588edf9e92dc611d2377db90c3f43f76c651bd5889b986c681c636f64db6f)))))
(br 141
(pk 9 28 0x3a3e084ecef2896ad9c6ac41719724b393876ffba87271ab90e7a0fc1061adc7c967764bd078e32be98c96524a29e55838aaed2ffe865330f16de2c0f5ecd56c736effe10c13797b3205bec57718b6d8dbb7588836e2631af4ab0dcf6ea0b3eb38f707726532eb6cc6628ae30d8da3d61db339d0ddb39092716c879322bed876e3271e907b1f570dd7a9ac39a0cb36d6e55a1ed2274f0b5df7a1ea6b2467464b4660996cc7d631ab98215249871924c3c573eb1a1e4b3113c9c33f5918f5f463b909ce8d53a63ea15d0fca3affed2e33bf3071e5f31d6350e5bfd0e5f686585044ec4c1f451381e32adc4e45095b590ef4956d62d833b787b3d195f506c87d2632dc8e9d7ac4fce16df499172ae8287956719ad6f562e70e6ddfc07309d2968c4ffb72ef03c9687e53db630f5b6dc8a2739ec83fac4b71db820de1cfafe3b845e8f9ac7d21493d89ce56f8f02719bb)
(br 135
(br 115
(pk 8 29 0x78dde7a5a88705f7562078de4f38fc638a8f35adf6412417edb6ede343d2ac079fe672ac86d3dfff9724b16410f9ade5e1c0f91b736a874c8de6335ade69863bff0f64a8b249b9638e08a3b78d6e7b76fc6f2ed10bb667eb051f19198b2b5ba95a26718d5609464b78e4375a6dff16b0e49457792c8ded9b4b4ffa3e14017b2c724b4ab218b7acff9ade65f21935bac9b6f3232b9656de5361be3235c3d7638dda9e18bce63d218f492d248ca0c9d21cb4c69bbd)
(br 109
(pk 9 35 0x21e4cbcfb262caebd137438d18299c28e62c4f8795cfb099c63913773c925bcaf48c74dc9ec7ba52b2c98566089bb0a76c6d8413ff8790eb101cb124cd9648627b191bcf5ea6c89bc3438b16720f59ed8a87fe2da0d91dfa098e3415bef0c6f1d651db4c90fcebd5dad458c646b75967e854c5a1e5ec645b4f1370edd6287b6c7ff79b49b1863781e6b118e8657fe84682edcb36d94e9bbac2606dda9db01e646e7e535c11ad8b209ffffc4cd9c29d63fcf4ddb43b7e63feec9b368dbf40e7dc298b75a784fdcc39a6238ebafc530de47d1eec945d6ca5be293de60b854c333c907b67a91dae8721ca43f206631620ba1ef333babdbf3d366d1b5192c49c275b2448cbfe36b9fbcb261bbcd736bca1cffb36cb26d79fa8612cc5d48cdca195cc3278b136c10d7f6f7b43ac846f68b15ff973c865287bcdb64676c3a9b61d7fc3f32c1288cb05f4a4b6399866d259efdb0e4ff25b180666be1e5b6292cfb360fd6c6bb8a467bb2319ecdac59192ccdde9e32087b7152f8d32d23768c5ef0e4936cffb0907c8b13192d853390d657b0ff7)
(pk 8 25 0xb585779ab2fb76d5d9b61518682316acff3dc65e6598e7d6d0f9e31cd36f27b00c451c8a008d39414d55cc5bcb87c5a2207adb8f26d4927a24cbe44adcaf72883654436f7b1925f4d306f39071e60e11d3ffac8ff6a84d6d1932eed8d3316498e01e55a89ecc595cffe14926b3b614476cff563f5853a09b68495e84a7b543eac51404ce3cbf77216ff1b09ea32f16157d25f09e535ad4aedc8edc10927a8e559f47b2f9f4dea27d092bad426ddb146098b3fe3b6722d83db91c8e5139417b65be178c0fce20a329b575bc45d06595e5c74de1e131c51a607bb23de4aec2fb9b95a22ca452387)))
(br 146
(br 115
(pk 8 17 0x124ce97d19a6d851d727a81ec9ab11bd330e8a5db2e75e518d87289cf6494f963275baa6d24066554e7452b22146697d943728c70db1cfb79a6c174c8b79eb390363219739ac616d664214f0076d8ea9eda47bb1af361f60f22f9e5af9965cf19d23c9eb568ca6c459282616386e473a432c784c22895b498cc69cf588e90f84a0ff9906a72085d362b1e7b26172630e5596b309bc4682450fa38e98c6e267cd362d1f2898d764dc0ff49f6510f96b76631bc748b3531)
(br 105
(pk 6 19 0x2f6a8c976ae82b796a8c8fc7da7876d7de8ec263651d0855daa4f2a7bb1a6511f23336c9933e5c0ccdeed2326bffe41e7)
(br 121
(pk 7 26 0x3cdec5a32fa63276baaa782395b6c9bd88729ff0f6cbe88f61603b59666c8649090cbb167fc7b2a4975fd372fef21371925ffb24b50b1193965cfe097ff6509969ff1e9ac969f688486f2ce630b479e575d238b00c167fdec12677d4d989d46e7d753ec64e9d505f7bccb6f)
(br 109
(pk 9 29 0x5a9ce8c944420f6500fe79901eff2d7bc37791d4d96a52ca632886f1c5ac74da32ce73b2a1cf76d8e376a6c429a87a82d399e7fde2d6a994d6325595de6c917cce658ed64104e328a1d7f5112c3da9c8718ac0e5182ef3fc37791d1c607acc70e3b59b7695db47f91f2dd9e5dde9a9ffdcf65367d80f870859c3f4aa78b3193393ca53651fa24862eb04371d5b76afa0edb8e3813b57f83f1dbb776b267d95c44a72ef01d3fcc69f2adb30a1a76a4f7546641ac407ae7be9cefba65f4ab2288632ef33a6ec9ab2d6ca9f1ccd71d03dde5ae56d106946d62c3f7b6fa07a91563ee65663276cc5ab1219ff791d7d47e765339193179e214da17c07bedc6452cbfcb2629b7b49b3af38c442ac426a24abab18c5892e8b8cdaf23d2ad95edadb0c46eef229fe4f4a99d198732ab143f9e1)
(pk 8 20 0x1e7b90486e9249874672bbc7487575b63f849066ed441f3654d95c84874523985922dbebedc87ca7f039c984ceeaca4f688ac7292c643a48aeec8e829b69dde2100de4563a43bff58c64d84a88a476c21ca8c8c528a099cb7b1fd238e96afe1f3199544417f397688a439ca6e323ff58fe4f28ab9de527bbb6d0736a6b27adef2618e923d2280fcafa1ece59544c2c7645a397d4c936c0f28884ca3ebbe7)))))
(br 115
(pk 7 21 0x15d322db0cef6b38c37ee4f1f38a2ede5a95896c10c4f4398c7add4019638d5ea2a3813a2ad5638487ca563ce6b145dbcf19bc7c07f4f6a15cc36e71a37a28e69b5be6a07fea52b3fc0f5bb542df58c6d558b09c68a9973a6e322d414abffa6a15962a7dde37aa729066ac5e56f4ddd85605baca2571bd7ad14be274dade8aab232ef1899e510f81213a8c9562c2399d)
(pk 9 28 0x10e22b0c3f18b36d5cb4a52503c7cf1e5187aa75ffe1722b8df2f86f6b0ee178b5bc2b612d47212c98d457547418c964e4b52525f0843f1dffd05d47a13caf167fad96e7fa08df24b2e30de1876edcf495e4ff1e84dd72f39641e2281bc4d6f2a5f1a655ab13ff099409e52ac8a936e1f23e15ce9e6557328eeed91987511351dc2b77f32bea320fa1d5c392166d9965f3fab12ad32d538cc3ce4fdcaed1e4d9df042a5583f192332a43f97072cb932dcc721e3ceb672281c77c67e8ff34c0f61075db5aeb0599c96077921be87319149129d7b661824e2b89eec0874e329368d32d00d6f09bc81e2bdd845048a0e2d1d3ffd586a7027870c313fb7626e475b05cbb9b0038fd7827d49907359f576b402828a745bc784856e1c91d6e499b61b094acaa71ac07adad169108bae1c46445ce728f048c8af3776fe4651c0f115b8853796d4222d91426bd0f6b292af4ff10bc63ef146f8c9ace49271bdb231cd657a674c92d68618fa6ce9d68cf50850f1e438e9f7ac064d4498722daba88a96431d313a91e720e23246608f64a3c5a0e430789b1c58cbae53b))))))))
(br 153
(br 166
(br 156
(pk 5 21 0x1a72d2e7e3e6e0b9c64b9977c71a891c09af53ef308a95fa1c767f1387e2f23)
(pk 9 27 0x2dc4fbe652a56fdadcff71105cb34f0b0bd49e6b900df42dc925586df066ce717b70437d26f81058a57886efa594915824423b0de945b224b9c77c04e42dbea0e9cdc82fe19f3730c0e2beb3c3f72903db93edf4975292be64e33824b23f466380a73ffa44472691f99efaa7ccdc2ef304d165504c404ca92a1627bf9c604d3e3b5fb44cdd2a3f115bf7a8218a9798e7ac75b37472976a089c4de77605d1c6292f37dd183db05ec50257952ab903f374f799a48e0bcdd0429d4afc37de25737e1030b7b6fa8cfdc0b951894a5e7699f312cefa325b1091f3775826761d85c22fafe2f5aefc76f110e16720be8e92492f7dcdf1bbe88417daa1de7a23b23b8df976ffe3024d1337b15263bcd7a178dccdc82fb394488042e82032d4a469c2b64e13e3a3f140bc8bc82e7ff1a4f75be8972708a495fc20bbcbadf4fe25c9d9cbdf14b576d625aa34719e2f7688ad6e30579ce7288acc46117b4456f16f4fe71a391b4f0415208176199f99f6de2ab1432797e74a8c4ebd44e32b16b30812d6ef3713d8d12e634bf62a482c3192ecb63973be99c8d1c477e31df232a53fb3779138c472764641fc769d0e7f1393ca20782e0b611bad))
(br 173
(pk 8 28 0x30125d6f22aec174aa0a1ece153fc9e0fdb6d5862b5d6a52212ad3b43e4b94b05c32ee54539f2cb625276c59839bc717acc34c72d05efc6e2d33bee87b8acddf5f345764b9482e3167c88f3c7472d2525a678ed5acd5f17bd91c8fc5fc5f9d01599fe768715f21cf32f313262b043898c11b6714f00957156299e8be315fc178a171aea4f6c28e7f8e6b6c1267596aa544566162283ef19fee7950fd4f82e5b07efc8f4a30c7cdcd2cfa3fd411d99b812cde544417618751c1e1178f9e573df1923)
(br 156
(pk 4 10 0x1b8e91d19fe01beeb2eb2280f2765)
(br 96
(br 163
(pk 7 25 0x1d013a4f30fa4268e2241ed148392ed723fd22f1999d6469c999e07162bd33806994d481acfee792da1de31d81c0f52ab900df7acfa22f15154c0b99ce429ada3197ef2fd6826113084b9c6f087db2ba6a59c94a2c10ad94be9159b6ffe51657414971aef2d7efa474d3b920a88ef37165660796dde70cfbc2f36b14c7c0fc7bb)
(pk 9 28 0xe1df8c366e1f0edf94cc6a8888dd1012c3f14667b38d90afc59ba5f109ecd71d03e18229ef3388acc7b292d1535e91aa52935d6a019a77fdb37effcddb8cc74dcbffddbbf34afd19ed8dcc9db607fb7446290f092d43ebb29613caeda2d5110499cf6b5f567645ac2152335d4a3a1bbeb5544679f7df1c41053f16b91acdd635e94530e23476b94dd7e2b0a88a1d66eb53e169fb6cf6acced118ab6c124720eacd7338894db4479377f9873e9439edcbe5721f7e64fcd660816f646d599d67f72d51cf6eb15bcbe8bb828c74ae45713388b088b7eb37f2be6546396966e673b15f5338da967e9c748b77ed5bacbf0ae138b383aa6677dd2e4157d6984465aa7198976b1a7899f372bfbe75bb48875f6cc29a0bad688d04756d76f30f81cfe7dfea9f00cbfc28734d91114fc9ac239b87492ee5f78875f77cbf37d7e7566cd9738907c9b54a01ac5048acf63b32adbadded5abeb31133bea9bd))
(br 194
(pk 8 28 0x2383b71c537d3abb25c123b6518b5c53fb8740647048ec759cbd5a8736b45de1a4777a21fa8e1f8c5daef012f6ecbc99e2b2bf3bf7c13470ef371d188a7d6cabb09fcc562991489b5a27f6fb883d0fca70db922badf7011178b45647669f334a9af519a1d5f16d45845673bd876fe3fb880c423dcbe792702ccf23968db7d5eaec67da7e21c5c718bafdb1590955f38875c31c30b228ac0e387be129f4b5d5f52beebd3b6cdcf30f25df6e28538ef602d5ff6e0bed10f7ed99ed5af5b4e27169f30e71018a66966f849c0738ddbcda25e13bc62f57cec4e09a4b8af227197b2b6d0edf048acf6677d112d6f4765d97afd6826b6c12b3a25aea83b83e61386a3db82870fc73fb919deb7d7e09113fd66675b613c74a8ad64c30b3cd7a823b5b7df93)
(pk 8 22 0x1f969a37e1100b49d006fe711a167d6d37953356ccd2d63fafc6e5af7833ec9ecbd4aa7cd53afae766e7f8c8a7044100ded3338a3f444370edfe897bdecbe61ae028cafcff33e88357f0783b0709a743c12b9ecce5efd2d9077d667d418cbdb0489889c375afc57ef6c817dfc41d6af9c01863629ab78a74f60dece88371f96de6e04f4726098597e8c83c8c6f8dca67fc8c977d6166ece1cdae369461e6165c3b04d6ef658e27))))))
(br 161
(pk 9 27 0x1c66b9bf34c87c09f9c133885ce4ca4b498efcd591dae313459f7c475d96c767343ae8f14e66334547c637ccf1f52ac55e98de6bf41224924945ce3b0f1d98e3c8e5588a5c82228e35f7c17139c66bd7a675a21e87319094764b9ea6d04128cde4fea578c4e5dfb9be04b511d1eb546f20b8799c9715ca328d98243f07ce97e8ec3259fc448a116935d1e673c9c8442edc80acc751d24bca7cd76307e3a8f0ed3e672daddce0b18e39fe3234abe8ea519c097855666b69c74a26327044ed66f3087728ee75d16cb154ab4fe46272e9ed8f88ecca263b3d6ecab0a9ac172d8a32476b323f9b4a32c23a0ffa8897eb7a5c3b1e1e8e98c3f38cb6137561465f7ee1d0235bf804e91330cc6ea47bb0edba1cbc2f75b24d8e8ad841f677d12f25142f6935939e6bbe788dab25a4a6c470482465bf505cd64e494e9197f873f2b3059a2ea3d2219c2c894fb1d7f3cc275bc22790adeb217c38b6f35e92cdad1159fef2456ad66311d69114da882aea875d1a49de4ba463bce69bb25dbe8f0d)
(br 163
(br 141
(pk 8 23 0x494533a778b7858c3b665a5b84d12a55ec64b7e7c3a168f738efb705a3cef32e2144a95e426a23a6b92ca672232b6079869938c722f2ad6eb333e8c8e93c4d65f453de5ba475632d96a3358261c9d8cfa0db944a5685a265e5ebae90737a961cdd5f733c5e9967da5a72892ca7588cff5692d258bc1f52fa0ff79d15f0bb26619033ed325b8664f69297ff25b195f32e5bad11e91cbee6789e0905e1017852c65d5c22ce83158fa870edb2ebfcb78c80bb199c7645692e81e397d2651a98b6fbcdc873e36147c5e8c99caec35b2f4a9c42723a4b756b232ea464ed666767c09131c99f4632eb452bb27cc744d353daca1ca21f8deb32306661b26894c9fe395bdde8f73a19bb)
(br 156
(pk 6 20 0x4b9a47649bd1565ac1d5b895b9c666f6fc2144e877ac1e2de75f608bed8cd24bbfc288e65275edacc456f1f23ade5e33a64fb04feeb78c8457fce4929bb798452df9ae8c38f)
(br 171
(pk 7 20 0xb57f1458cfa45f74ea55b1d80a9acc172e83e675a82eea99f308abe1f415a2d1fc8e6e337116ac7a1ee14973928bb5666392373e6633380bac72be5d67cc6b37981ca71e16d2eb7df867cab33ed57e45e6937616f9b591d7e2255e9)
(br 180
(br 173
(pk 8 24 0xa415613378b84a5445d6615a2d38c0afd2e13112065176c382687d22da0ce7dc596aef3b12bf78cbcc8663c279da325adfa3825ce3e1c8a52e03d6b384f575a9c64679c5b4b804e51eb35bec91c392db532eb7738896ba5193b7cc09474bccdc06db1ac3b53973bb45b1cff0bf48b6c91402749ea9ca9f0875fc13513b7cd1f1275e01b527a381e3a61d2bf2fc55357787de68f6b3cc72b28bb9cfb4747ae9851963)
(pk 9 28 0x299f643a512512dd3d0c98c52fbd2ac4d2e30fdceb7e11db627f9568c8d2a60b9c6c6ade8cbccbcb5b261178fa3c02aedcdf48f45ee713c6e6e268cad51c0ef33377ff4f3edce3ee24d20f5b0a56d8c78c9eef5373b371f3bccdecb38535225394a9ad87d030447de45eff47816f181c09018bd1e0b9d0139b8f46127e6e71e9363ce299d31a3d2c5b3d8893cfe7d944a64499c1265c167b112b9feb503c217de91fe3e8c83b4ff30bcc2a674525b4656f3fd8c538f41f58d717a1c9e019fc05de1fadc39fad4d6d1931ac912a3c761de6e20ccdd6c3e4bb514fcce4a513d6f02ec27f0b9b54719efc2b9b82de14fd2630981e1fc7f8be6b88a031d81dcf9b94b498d19223ab4049129045161d6512558edde70ceb1f471c91281ebf6b11407395d16d1ebf16cff14c4c29c274078399db1472193375b09ad04ce4dcf38731fd600da93c8940f475fa3dad2e0eade0b2befe8f23cbd121cd92d574ae04441d3d80dde78ce42a761d8c876a601d77cc3aa2228b70f7e3db12ea407a99d1143ac8bf09e30547a0b4f798e4b36ab713dac155a66fde5abbc063b4674c1))
(pk 7 24 0x27da9f665cafe7c42cdcc657690cbadf9be340e8903d355b951f71dcf84217687ee76186f6b2b1085447c763fd867f27c93181e217932e6782cd63ae75da3df9f57463495fb4db9251c1fa3bc82eb7cc3fd76ae4c393191128c892c36779f364d4a212252df0ade0b47a39799b92f0479a787207ad4031ddba1c0e1d456953)))))
(br 156
(pk 7 28 0x329481fe77d00d1cea7f8066b81922f2d9667671455b9fc1164ba9033feb30fcc43beb2ac5fe6ba11e522bca3b0afcffacec86711f15d738068f359e64441a95bb0afde51fbda73296c3e0badb35c03799fcf3b71c6ce5df39bfd40ffcced9f92654b3febab379615fa3d2a32d2631d)
(br 158
(br 181
(pk 6 22 0x1041dbf316cec623d09b3cfeed18a6ca2ac56f2da9936e336bee8c5e47c4b7d6405e5196147)
(pk 9 30 0xbb1af0f06205eec4d6f5a5be648780d1e61887a34f11813db2237c093d2c6c569ae02dca5f6ac622d5b5bbdb03ccfc2691eda258b05f098671aed6f78c04716f2098f61e1eb6a90034b38d2fb456e65d9f1886aafadec23abf2f17a135b1916d92c8d753dfc6090c817ef67ef0b4492e77a278a2462b24bf6b0ce2bfd21c9a6cf964aed100c72447d9d804deb621effcb867bb56e3200f5677e4cea1fac49b7196e7792e3b7e2bf8dab5b69bb7958b5671a6d19ade1f67ce18eceb191316816d79907c2699c23b4f4f6fb8e30ed2b767c2ced718ea3d6f464efb23b821da3e9568f14782f87df7990fa56f591d44b3e9bbb16bf8169e47248202d6edd6473afa4a673def0ed5da5be29c14a84c623f8ac3df3879e7243d0b9e7367522494b460eccf2ba992d562f3ccb617c98c827761de9ed12943d24ed1917c78497f5764c0f5b945589f6cf9c629a1e9b751c54aa7e10d1685e0f60b49ff33d36d714b38d71fa32b7ad9260be00cdebb2dca7db1af6dab11afe6bd6ac82e309616845af25365eb71af8cf14a75eb5672614f1d64b564f1cd92305ed15a94ebd6a82d196acce8cccbbab68fb109feb6c3f432d527f7c7))
(br 181
(pk 7 35 0x58a097c6dcca6b8359ba0ad3fb2e8f33c2ab3329d013cd445a4b59915d99fd2b517497c4e3f74614d1e88a25d2d9ef7dd77a16dea33695a92edf432a5617168a1eeb7382fde1d3d4da39e2f932979a22f56a0c473c312e539a2f65102516b166b91447a42fbb7143c759bbeedf69c03758c536ce526d5949)
(br 139
(pk 8 28 0x16e7b3ac7e0b58a6c5039275493a02f25af0ec78cbdb61d5bad1d7d6543ac97bd11edb40d30c5643c77a96d2ace2d754b6ac3b7b1912c5b75c94ab4911ec67916b01be673177c4f6a415f10354b44eb059eebfe4b5464f6a64924f52d92de4a56f35d91af36076f31bc0d3cd9c7cf31feb7854be3ef48c3bb2ec1bce2ddbc98c8851e5ac9ade879aca7bc8239ce393d5debb20cc92eb78066badb79298e5d)
(pk 8 36 0xa3cb634476ca2e73a2b36b2a1cfec20d0138d68b70443bf3b70d6ade29e74a3c74cf5da098b46b5465840412c2c2a2b13c72bb2e9daa5464dba474650b151a2e2f8ac032dc2a3e69466340ad088250559f0412674af113cb4266b00d2a5b04abe23be1685ae2b494c561f91a190a9ae1d195b80544f704b60d4aacc44123b33e890cdf817d77a5e888e8366c2d8364168b7440323e26d35c9e8780bc8ac44f6ca8cccbc18e034966ba1ecdd6ae727ade01bcb456b4e1f914673abb5fbadc5bfaa14be482ca67da2c030b02558abf113df17596ccea414e3bac8ad2a557d1911bd0356a0b9c748f0c9c42e5287f7877f143da2ae4a2227b59471dc1921e343f8bcdbe2c476873f87e39594704d0f7996ce35a0b113d87e0f5)))))))))
(br 134
(br 156
(br 133
(pk 6 15 0x13d1a32ca4b796aa850d19478f4973e92e6bd1246971c02a45d113b5bba9e749fca2bf)
(br 143
(pk 7 29 0xd78edda1a9115914364b5291c9692118f4602b3253f535995544e5b5903dde2ab5e270db5bd5884daaf187605428ecf8f8de99157286c3b8f38dd632053247eed1fce3763dce4f2dbf82b14af26b67c84ae7573dfd0d46981cfe418ff8eb7c4593463bf6f2b313dd889768c77a41f65b7)
(br 153
(pk 9 29 0x15ccfc70773e04fab4422b85d58acc028ad57587795f71e63a591e32524649cd61256c0bcf521c4ea279464145903d944e098e7fade465728f388d2e1a83fcfda7c71d94e5139af48514b159ff6e47652d1225038e8062de9138d85b097a44c58ba5b95975289ec85588b60a4cdbc57029ae486f8c92fee826ff3290302719247c25a79452e16d43a497529a64bf67b6e92f8116c6d7fe3b9377c703fc82eb34732e694b14d286f25dff92e311d13d6a6a1b562b791d66572792e7e25ae792a3f3c580f69c65bc9f3201478c85b1bdd3723e0287c04b535259a56dfb38d1910a893e109e279391b54c315b3e92fab63b7f126396bee65c1759948b62dab9b4b4ab64fea64536f75279438428a787cafda719867e2db59dbce7d7f23811492f3e4934c775d93ef7f1)
(br 170
(pk 0 0 0x0)
(br 163
(br 96
(pk 8 29 0x52829af1a415d410829fc74e19c6d6b767d6f4d50e0a4535a6a55011146c8beffbb421fa757f5bc756c109c35735f894d33235c2f8fe3ffb61ec3bc59ff99f1af5b1fc23ac0ab2451ccc59edfd0fe16e4f6693a438d9fdfb1d80c239d76dbc80625b3a67492e2bfd67d17c3e3a635c32a8ae04fe471bc21225a38279f757ec3f738eecc6735ca2550f86d1cea1b28ad3867facc894898d0dee98423a436e71dacdb9078d62d7f43b721b38c970103ca2fd8edcf1259bb23)
(br 125
(pk 7 18 0x69114840e8e9288cbe81e9664a27f26517c6c5b352aadc514bb7404cfc48fb3f0122b3e3e1ac4bf199cdecfa2436740e1b1147464cba240934aba24893a51ea33a589857c69fd1cc6a582adc05038e86d5402cfede09993cf8b9145e31d4c5150e47eb40c8ce699033b9111f1af136ede634aa7f0da1dd782a25d64b31bd4b7b5ad5b)
(pk 9 32 0x17e7faece37ec2dbfca7c170fc62eb3f71d543b457b634dced38066e51edd9f27ee723146eefd6623aed6c5b3b2ff9d9f59c38958ecf8ecd7221fe8ee793d47c19efd1d66891d751d8f8819bf0a202b71d7ff4a40c91cdb372bb1d92c7fe130ea3bbe33320b77eb7a2bf6e7f186c453f77fa48be75e30d6ccf94b7e6bd6f0519cedb90b9013fc9117a924fe3b017ff0661b4cb8c45d2895a10f3f7edd6fc4fddeeafa020ce4a5f67d12dcb4843df8f86d2fa24146f3fadacf264703a518e7f82aec7de5db92591f26439fef19164b9151fe1530fbc51131457faa470297d6c577f2336e8903e497fa4bf2d0fdbc47bbfa4ba64e3c684454e77dfad81ed525d6e5d89adeebce32fe7ecfb9e4b725dfd2ee38bf8e5fadb9dd6f19c699fd83e7fb54975b8ecfec6b0afa8cadeebc260a1bdd2484476f6d2a01b9d66cfadc8aea023e0e0ed2507e1da6fdd4fe13017d6b)))
(pk 9 24 0x65fa8796f84ed230fc17757108cc14f6fd86488a5628fec0e7f1bb9447fa4b75c2e2108c3fd8f81cc98d4ff1ff0e61dcafc22fa5fb161bf287ca2dc4ff3d11982affda28e1168e3aa269c8b2d36ec9fab75bd29dfb0fdda6182e4b0d5bae2dc8920a7a5fbfeae5f9fefeb65f9f4eb581f4bf1c136e854e0b1c7edc9646ea456e487ca6107843fb739b9e28f4f03f1d64fe97dde4b230dba8dafb840f027fa94b40e931c361f86a451afb21247d17cbb4cf6fde4bf3a232879ec0379159e97f1fbc1edfb283cbfe73763c288ae3a31de468c8336ed84d25aa2dc70fcab4cb2aba1c9ee7e238fd474b0a52dde7b03d58bf61fac8f50e8f0035fabc77feec3fdc5aa4f5700c19b4e4b35b29d45b1fe09574396c90af3f38eb173875ac966d103018ff35bfe68a1e3df9c4da1a899251cd65654e0e6e88b286a5ac993cd7f415bec7491092cd604f6c626d7175ffb238df588953f1e80f498f278cf649646c987ab6ea4380cbf6b3ea33948cbfe133b))))))
(br 174
(br 153
(br 96
(pk 8 21 0x16a360dfd16d561f2945e30d4057f6fb483e761f0ed6ec4d50f7976adfd44e725acc88f95ad2402b48856ceadd821fcabd56b6532ed0ae04363e1e40a4eb6d12ab5a4e1238129187c3b271fce91f4b2cd01b5d8147e3a6819cc96a6bf8b16dfc33e39c91f7d0f35ad07dbecf8aa65c756c2a619eca37a157adf4c31dd4559a441b3862d33b474c88a5f16f48859f5d843937612b84b6a390cb93b76f45ac77d11797510af476d23a7547946d6bc61871dfff0b595da82aed289510ee681379adabaf35effe1b63b7974d7fa1)
(br 102
(pk 7 25 0xf9955c836a1b15fabacb58eaf8051c36eb573869510abea10da3e51afb556299498732676473555c892504115b5543dd5fcb56aa4a4a1a81c6f1d829ac7f014cef827411150a496bf84fe5be8e3b34075d97637a66328701509ad7bc4029561fb57165512d5352e0de9)
(pk 9 27 0x2195a83caefa0188a3b0ab10db1d8f9323af164bcd0070f235e89a0b83c4ec21083bad58be86a57206586c9bffbb5540514c74971613f88b4b585287daaec3308c75357b6b425943fa9762ed14fa4e459e38e510886caf8596a851d8524a30e7f9e2dd4ec13c703c84899a5def91933d93bd5b05b078850c8fa844594a2c23b066ffe97cfe4bb7da534d6a2c8205233f55f1386a2215ded6a3161dbe1379907f88334d00f5b4d6925f09ae7e0c37d59655b4d49288f8b7daf16314198141725b0db5ac3d1725c5b1374d45507a5f25dbecf94ddbff958b5ee96a35eb65a0cc2e57697c07a6e7c0ad2572d5fca9dad1725ede2d6391a4a32554fdd5943621714be052892e9a7f2bea89a8ba7fe43b0f5923075327fa1e680a8cec024643c7ca759116e843bbed537d437601ecfa0ad80f12ef490e570f955aa45c85446ea7e7fcffe445a20b0147414943dd7845da4af56d2e6f)))
(br 133
(pk 4 12 0xbd9a0a0211bb1cbc52d69da57e293a51)
(br 159
(br 90
(pk 9 27 0xe29a3b5fba8de53f7629972b793cd62d8b503b51ec9e8e35ed4143b15c1445bf010b90fdd1c8f65166285601a32fbe5c0db2d791af5ca9f415b7581c3630961e395d9033ec64bb1502efb671a26ad9d6d40e02fa3eeb7da02c1c22d306bb72b5191ec95d96bf43c31c8ff35a39682ef2f8d2fc051976aecacddf196a57438387313a1e1576afc14fab503cd13d8d3d8db16afd370be180b837ba2ba8afcdd0dc3df0d64b76e1d835bf0db1ca7ef16b7ac4050adff1caed2a672cab92fd69e98b2d4542c7a8753d925a4e2d98b138ed0edd0a815195bc6c39c71054aa7c2ebb2d314744757465c5d576dd3ffda2d5ab74dab6da21b5d9bbdae2ac476228c8b49fac2b9586ab24607278e66b5e575b8b9f1995439b4d70ab44f6398c55923011d33dda10e1088de6b4950e02eb03867eb57768ec7562113b0e6c2b5c45b2ed66d6fc7699ccbbcfd591d9ed7e87270edf43561590ececdbd)
(pk 9 27 0xb2d6cf5bc733293dadf4d75a973c77747699d371ac331620b81d37ee89dd691a40c17595ad721bcd704b535a9768c597e7476edea4ccd5190a61ec261bc67b595a88f8444ff510141e2101d6a7602acc6445e24924f5adec37e5f8777477944f615fb2ee4571e8ebe81445b95ea6adec2ed4646a0ef2acbcb444e82457d32c644246c20413eeddad8fe3fe143edc2da3b0a951e994f5d92a510d51e99655da7e0a6bdc46bbf4176a1eb410eb72aea61b29fc26fba9edc96a7623a670cd45b1e611396ad6dd191b164ebd68f039fdaab7974de1bcec2e45bdc8b60ac984675d726bf8a8cbe8d78d2e8ed98665b790f315e2c0a65b2eddd2d21e8bda96a370c96a5a61b1a91a8c96a1721fc46f4b976806c88eb8dab7161b6bd21f2b0cff4d4571a81c5737bff81443bf95daa2b470d66ad81982f1e144770444c5bb4ed8ca481d35562271aab6b7470d5966a3d6bd45bdfc3651470c35bb516c8b2df23558a640a8f1630c93f016b39))
(br 135
(pk 5 20 0x19d04056f8c906ecbd5dcc9ffd06410b20c5d4233a6fd3d888ebca1e5a6b2347)
(br 98
(pk 7 26 0xb23b01eb5aa293569d7b41f1d4fd9f615bc0f5ab1a0a2ddf93b4456112ff847f925d4ffea3c27f50b111f44e0b1c22ad52a3ba9fd1a0935f48956f4967de35b5913f4eed21d681e86558a648c9d0f1d97475056ba4bfca0ec3e4e8f4139)
(br 146
(pk 0 0 0x0)
(br 116
(pk 6 23 0x463e3e3e177dc2a8bad4d71cc037d4716246481b3c8eb5a46ea79f5dabd439af1f5bda4b62067276c66849c598cbea906cb4a51e091cad94931e52e89e291)
(br 163
(pk 9 27 0xc313d34c3a104ff0cc9866ad4b947b51149713fb774392d0d9fddadd02a3a316a683c4f378f29eed67d87aa322d6195227a8492c64b5ea23276b79786b8a5be10ec54c98b6d55f10b0c32238e1dadd19432ea40c725ab282363064ec8b3756480cbb40a3b4cd7ab1206864f2eb7c589f6f24ab76e86c16f2af9fe468ec22ba8cfceaed7d6a99e0796b24ae295a40c088e9eb2923b16b3d840abd2069b9f1f1140fab85b6a0b25e5175bca53ac24b8ded2afdf96a5ad222b0a10d2ab96a2f945a24e1a780ade3ab55be1269d96a451b2f474eb1b2d233adabf8748b09e756f4721c6f74c24f0796a02e18267d3476894391bb4b4ff34dab72d526b0c61dbc37421d877363215cff451da7e463fc12afa0a3e9bf08a7f975e2de476fa8fd6751b1155cfa745a4233ef46f30828af6e07984576e8ee3669f5d60e615f824048b005b2a10a99eff2317ed7943e289ecf0a9aeb5bb24c69af2254d823e2bfd60f90eb276572325e496be31fc1d7a5a015ad0943f40739935d639936aa88afa41f1b395b)
(pk 6 26 0x1d61b3ad76ca2eed4e78e6faeab71928b290749ec5d3d4c93c3b78a8de57e6903a1d354a08e94bafca202831cbf4648ce97fa70b637baae99eb7bb548393fcd68bad6ab53f)))))))))
(br 180
(br 153
(br 102
(pk 8 27 0x1044eb4d6878e84c270127159ad6a1efff6a0b473dade6b50c17f45de435039a7592b99c477dda04c9caa82dcb7e6805da27b18bfc17978d62856aa672d6847445da8d6626d98c85a4655871d7943d6692ac56aed0db6a81c7d3f21c6aad84c9e70c6287a331179b51d16e486aa26fa3a48880e4e92b8945e48ddab34643e9ff387b870eef92fd0955ce211159a686b9400d7d6c56cab31b209ceb7ad9ac0e57d20064e8244ab358a8c919138715ece90f947b495526b2a0a333f3b027058d3b5876fbc81c3569338886d65aa9297)
(pk 9 30 0x7f8849622268780e050ed564d66d4ae5ab78024f42074667b1b1591e3282227f82c4113838ad54098159310eccf8389d127487210ec8aae234651d5f59c91f19c05ac472a86e1de497111d5bc87b5ca1d0dacc0f0fc6f76904272168bc82d247594aeb66b46497843512e1b2d43661a843576a7e923e223ab3792d42b89e13fc9c57379c35109c9702f726e41d19066ca6e55f9dc41b7f0465b0e1379272b8e81d240216c9c968789a320dee8aa5661a483e7461ab8360f6ae20fe50d457378b637884af6f3f9af1a2b8ed9f25c353fc3ecb342d03bed20d457288cf59abf240e1aee584d6309d97c426e668dcf58855f012b64e3a6d769186a074959a5f0fa0b3e4ba29b9df03fbe87790599dd6a159b89548de30d444429b940287233facd345a4e1d076f995acec419a210587c8dbfce1e451386d144ac5114b7159739b56f5b43ddb84b15c6098417947f9d1ee485713ad52f8ee1a132a3209db3edfd22d93f5a84ed1d31dba07236e50f508423e4381dbaeb43dfc5621c7f3e73a5cb5718a43e761de51b4f))
(br 133
(pk 2 1 0x3b4d)
(br 159
(pk 9 30 0x5a492085a3f25140eeb07d97472389ce8ae5b236a1d110fd4ab3195bc07088823fb925886d50e43e3297c6c2d456b1d76a7f96ade8700f38dba82131a2d16d45888ce9fe018f92fe4c22d6765a8ae6e4ec423e6b8f2df8856158fe5208d48cb75fc45822b022c40f2ad6f494ff0d56e412d838e8b7daca0cd5884cb7f28b81b1f87995acb597c9784463b16ec8334be8b92d1e57797107f2914de5291cacc3948a070d44963db9fc7f22655715cd6dd272d43ee201ca2d93c380e13a2c905b25d373a0dae83aeb25acda88a7e6b653b4f209851c8cab5930c3c3d1530d3f4386a8c89f1e365115f2994de93ce3081d151973b287d3f0d6682b9581e385705bb4b458936c0edc9acab878203c78567aca9f87c4247b7257f19046c351fc22a36e3f9387a134fdd6ed1387c0e4633c4eb72415c2e3a1f96c26464121b501fda97412468b9ac26828cc92779768565881c091e28b27b542613cd0724cfc932fb29d9c84643ad4143d6f37484da2db25c581e8ef1637b725979309d03ed4a2c6990e76ed30945cfc5b0d729ac7c1fe7bf)
(br 163
(br 160
(pk 6 16 0x1236515a81e5700b8cfebf1d8174a81e9a38b3f8ec1ec8e83eaf9c6fbb9fb41f13612ce9)
(br 109
(pk 6 26 0x90af5812452c0eb222887ff89735293dba116e4a0e130d6f2cf3987b4721af0ad4f3fc13078b243e14fb5235f8ecab)
(pk 9 30 0x7391c24b49232ac4b9477525185167e28ab9d682cfbb564b40924ed6f18d592e8ce7ff5a288a0651de59f410143da88ac98b2ad2533e8ac69196b5f768856e5aa8ade3ff1fe57f1a21f76caec6ee4456d688ac6f8cc278e39a2d19b4e44a7f99c43adad5b9648918ec6cf18b636c2928e5902ac45bb7bb4ae0e01ca2b56acdb2e2c74894ff492bf38f8a13081e1fe7acdb64e4bb4741205e0bc9190c8ed7c7d6f4573df8595b03daa13225492b8ec8c447cde18502225b03c13f19fc6f456b0ec2d4ed6876ff2e9ad1de48d5f738f8c419964ab25cd64b3ff1a2adfc0e37cd3741681dcc92b8ec443a51452be5ae32d428815b0e23b9c47720e3c918f90f1ca2366b1fe5d7ff0a96cc5bc9573404cea1dcf6a6b7f2d4b643a251474deddda8270c42b2cfb9c71a38840f16915bacc8946f0a795f4745de5da0192e4f23918de412085cceb64a3a5cacc3f2083e10ad229feb7c95b37393b57ff16e2e491376bc8e304d354f4b91c925b1a63af2969a0daa8812c8490fc0856d56bff84c5a8c8949721d45da5ac1f19d6360f86f9c936e44910b54215873b3585b26683e50ad8383f3f39)))
(pk 6 17 0x3b3482bb0f02edad24b7dc1ccd2eaff9c58a54449239131763872360d88236029b65943569ca2bf768e8f9c4067e715b)))))
(br 186
(br 153
(br 96
(pk 9 36 0x1440f03915f48db967c76029a95c173f9e3bc62105c8ac2138d98544873b1f00a3f945715f2a5ade30a3bb4d7496e4aa461b0b9ebc92a685c8879c041fcfcc9340ad23b07c6de328fec2de17f32bc9cb8873e912c0f327fe13f9c772391fd1293484f163e0de7cf283764fede07eed8624adb08e40815d2a22de50e9fc4e7742739968584977ed9f71830e6b8adade392ad2f81e7d022de510bff83b344bd297c0709c6bb16d2f8d118971c077cebc276b82efb8e667be9030fd0ef1b9dbef64b23c144a5f5e84de846189b8ffd2ff9709b86643c36ec46cc9d7ba6e053f6ebd7aa1694beb24c8d8ec04a2d53fe6a017d43bc6211d91594a2e306d77e2c75e3622870128bc69ad2caf178439e4d8d20808e18286d99df7049248483bebd28a8584769a3e2c8fc32e931d34052fc1338242b553cbc8d39c9b9be17285648af4e470197974becfbf64b2e2deb36cf667e23fb7222f211df20cd711d78b21c7c02b0f8d7fc247617197d93653e8d80a87d200cec3b45114aed2a2b76a21e0a990fbff8e59404971d876e34be2df16b)
(pk 9 37 0xe03eaa49fefac6c7562054be30d5cfba29938cfe4b88faa878fade4564d35159adf5973e7fb1a0b3f8853297c0504ae3a139c862af8cf7b1133854177ed664da9428d7a1fcb622dddabff88405e5da4982e70d5543dc7015e91ef804d696d2491af6a760f871838e554a9ccf83fb92ad25562f160ef3761a6cfb0c421da3c91544282228e930e0ff384eff651768ec6a09399df4e325885940631a74039fe0a1d936a2ab3bb4050796b0ecfbf9249938f29fda2f2fb5f209557a4b65795943959e5fb1963d09fc44a564ff3392f7c7edf5da22b7a30b96e49707f9d2fb3e35699a3547c00d5c930417386b62bd6210b8de45bdcb2b9c35690e52e5164b03d44014702956718aa64ccf5b2083d42bd211f16c1cd60cc033297ce1b9d0f2b932e79a35f592ed24bc2186286698776b62b9fe0904091c5b9ad7186c6fff57d84a2cfbf6d2bd25f1))
(br 133
(pk 5 20 0x3f643cb5b530c2e3d33b9d2a9976a3dd8ebaf508c42ab2d24b9a39)
(br 159
(br 90
(pk 9 25 0xb51096b851b43c5b021a88f6b0eca3722d48b5b13c11a3687808236a878ae1f09ae0b1a61be9152543cb5024f35b2a3e5a620dabcb286a2b0157104463907edd859232457fa1a8acd68f671458c36a364d6ec5610aed9cfaae61bb47dbb22612d48514a58f652d5323e1cd4ce0bfb11df6ed8427028799c0d913a2c27c2bb8eb7811a6360845811a2e56c998f864289871d1e21c6d3d25793395d0f23ddf39e45b83c432636425771845b9ac41c543c0edcc705fab530cce7f956ca45710b64f588d116c999c1bae417f63dd624940ee308bbd634fa92ae6bb72a769ccf5bc9e76c121c9cfa873d88da8ad66693271a4bac2d4148fd47bc605d6e4513f691e425211d39f4e80e719af82599f8926185d34053f0aa1e21870c5f42af2f1af564759c5dca76228ac92a2c1516a1709d6e4bac7a39e3402ddbc5add6f05c8a6356c6a1ebb44ed706a6b835c6bac744f34477a529af35cece7718da6b78e136e09649d24751cd671e1bf)
(pk 7 26 0x1f6388a7eb74f339fb212ac0f2d5c67d22d2516f2a1e738841cd623a7cc8fe394523a941da5fa87a0cd1853cfe5acd8f2d4394d6182452db2adf882adbc30aa1dfd1d0f109ff6a070d4397d9a8f22933e34fd955c9a8a25b43ac8c4445bf19c81e8f028827333761c96d248a040848a7e41f1fd438540f650143cec3bbf))
(pk 9 47 0x16a2d8385d0f9ab70aa7ef1b2857fdb9d0f1ab8a33f88f4944041f1b2f4e80609c21fdaed8d4c8f5253af8f7146117f34eb771b482c488da7e0d7280947e90e3986c625102ee244053f654b03b9a7d096547b8a343d9f4fca27f010dbc64dd27ec6a01fdc070b688add62f5ce3900ccb8ae6986b7a6474e31e211e82c04fdbf873d12f52da542b71d9cea21b38c9a4e31821166bc67ecf2b7432929ae27195259af26b715bc27457dc775f463aeb68bc6719c42c031f69bf15f712f4ec622200b763e7181ff64dca2b468f78d0f6905936859f3f80b4574110a24bb5ddab147a8ffa5bd7d05c5182d9f5f80806eb09d2da31c4f6797ea443c4e5d3fc7ce378da4a2313f813f59f4fc042a67a558d1ca849aa116d6a91ac1938d2a07278151adc769f85c29d7156d944622b3d9c7e96f42e76880638b048f8a1277f1062a69e1ecf8084eba67b5dd628a5ac50fca51c74168324a10fe1))))
(br 166
(pk 0 0 0x0)
(br 102
(pk 9 28 0x1761a8840a1b189ad1b4e511f1d0a956028780614fa7b2ed1651d6918b8b57e88cad36df33cb53c6827deb33c7bcab2078e222df128b48fe769e3fc7ca1278da548e1be84c45af8c9e510db8b564baceaa19ae674d82aba1dbea09423b5e8ffd3cbdfba543a62674d87db9e3fbfcd72eb4a7f340de8a65aa678c9363db4273f944da87b7d192edb8c287e853f4d3f9eda648875b11e1c7ad3bb519116134d93c57fa0f9beec5b97c87b8c2b438d8f1b2c3d85b721f1e0878f1982e9b1eda8b17689ff51e042d88daadd36ed3ec65fc875b8ff85e220cd96c3e7f90c260b791ebc575911a314f6c28e91af4ec2ba3e328e4f38d58839191a8095da3cacb8bf4d50773813d38f9715e4ec7b9b296f5d62cfd671d21e05fea30ec9f6e2b8d66842ca1f047e8d8b50eab845e4039bf4face1f9afbb07edc4323e2c7b4b50b8fa9a3e760463fd4d2702f1e3c6466cfa2a2d9341fc7795e8f82e7f4bfc4d65d9f7c69e3ecd96cff89de43f769162e2ee6aacfa9b3f3e96c0a1ed755)
(pk 9 25 0x1ea25a578af21aadd628ad1854048e7f8062b65ccf292886dd647056a254e51825da3fd04dfed48e7f5b1fedcbbca758116b1c23f51e871b3e9f519d8316dd347369ccb99d367b1d81ce8446aaa2d61fa476ddef8b62a8778da8aa45be295d168d365b67c7371693f8ecdbd2391c0369d7b6aafa6b7da5c5d76414fd11798e02f3b4e2a937ec12bb3e4b83f655f0fa0aaa41b4ecf95c42ce108175915a708692ae6a3338c51d4fca22b7599e83425a8b5417ffbb68a320aa82cd276021b758cfddb48e3ca57334ae5e296ed52ed9ab20c881b3c3999e367b6a42253fb21e10e10efd558e28b4a5f3d8c520ddf11fcafa30d88956f402f3a6affe85f64c4dc3bebd32f2e0cc176943c3764ed0459e65fc80817a72386c3e1a8ac050ea2717b30bf99c1b3b1c6573d8ecfe74ffe3d9dbee3a8c225169cf7f4faf27f1d05cff75abe212db4e69e246233b4fd866d0a194a0aaca1cfe0a8fff6d4057ad380aae5af58e9bc79d7cd12ffd3b55712f5d61ce3e8bbc55bd55c63973c055f67d641713743eecae77ce34205e995)))))))
(br 146
(br 156
(br 106
(br 159
(br 175
(pk 9 30 0x164f612bb094d5d16053181ccb94474f66c54dca7cf795015b1017e9459a56700a94b9ea7d948cd8c77ac26e206f62a64cd7a547e137254277861aa7f9ff945959971d3db75199ac354aa5a6bf4be0f1a67e1533805f4a97e3d5dec46e4fd2ac2d129b8eb3198b5e18ac8fc991d099f69fd3e75824371d0fc8dee36c7b66d86d6efe26aed94ca0f5f87ca212288a98d6ed3ce0543f01fa9ec27bc2b0383f2300f50170937442aa7c7594243ffd252856a2631b8cb2a05fa137128ddbb0d80b0b4814a7df613465ceeb6f07b8d98b28bacf697caf4a75f78da1f633298f9cef050634bfb1324fb6f49647a1f18973daa023f026f62a653183cef6c56532e7072100a30d2e92bca9e2503c263a3e029370a8bf40fac90a2bf3786c0786df61306a31fd7b993f3249961c3e5b6c6493b67b9f81c97cf60dcd1ef6e1fb29fe74ca7b84c05aa3d4c81d5cea1f77a65843f2b9d4de13465e60a617135baade7de9ed)
(br 171
(pk 6 17 0x9bd177b293ffa921f13ffaef31baa4bf5d5a4129a7a4fc2fe602513bda788926318a33689edf9f5ff027c8a5671b8f6097dd6f3dc0564a2567f)
(br 161
(pk 5 16 0x3cc7ad135cfb4a88b466512287cfb85e4ff8bcda31)
(br 119
(pk 5 13 0x6d6eb3f40f3c6ce3b465d50e4dc24a86afcdd9b)
(br 173
(pk 8 20 0xbb0f4edfb3b55cedb700c675b845e93b7f7e624acf36529dbd5d6fda6fdb148cbcc85cf369c276b16969aecce9a81e65c74a3715a403bf1cf4aebd11d7eeed0fa322a7edae4648cd29ad641735da215fa103a5758fc575d876efc1269ca5f916b235e11741e2ed5feadc2a79751e2688e2afcfb190fc2a7de2019ae4f0fa80c5f375a57eb73594aae5bb5e1f8a2bb69e25bb487f8492857a9d63d26ace1535c3f3b95)
(pk 8 31 0x131999cc58ac0fd4768be65cda798f9e705f05573c43cdbf3df58f17ade69720d5dbb4f4f22b35e538c6f915d8deb79a67486b3d0fa0be0d3190317e119ccbac8064dd88db2a3ec7dcff4b21b78abffdf7856eb35d62997359035d8c53198749d6cedc8f67604df84dfb1d0792bed8c4758daeb8cdfb291e96dbcda40a67203207758adb93df6afceb1507a36b8a1569fa8a7ddb34e9f6cf7bdb24698836940ef6bcd4a7b9a44a4d1d296726e1268686def769eab90033d15ec4f2b32a4afd3b7f67df6c956b8c5ff14a18fce2f8e9e709d6ae75b5e0fd726bb622eb4b2eb3de3fe4581f3cdb169dda07b443717ca4f6679a57529e8c47e18fea942e3cfad94ebbb00c6dfa759d3cdacfbfb099dea259079640fc20bf130a339b1ee1dc6719))))))
(br 161
(pk 7 20 0x14afb259c6e80b539cc74bf635bc734f428c827d48e26450f518ecaefa47a12664f9ade0537249d2632bdf9e712015f8ecb73147c2f06c763a53f59f81fc703d44d136bee6703d6ed395d2475f51905dda3d31936d7c2054f335ce602f6c923e169de4da1b18fecc20f53f28a85fb15b4d2bb639743646f7)
(br 141
(pk 6 19 0x143f4f6e74fca2c2ea79e7d34fe2f318dbeb3e8bed887d2a6b26d0a1db91080977bd6edf19f923173944ba8cab9ff69)
(br 139
(pk 6 26 0x142ff3df54ca7e5cf18a559335e31b6b4ab98eb7814a1bb1ae3e61bf1ecede60b9d68f37343b52b75978d19)
(br 145
(br 160
(pk 5 16 0x195774ac25c57bb4afc7445b3e43d0ab975689b4fe1b)
(br 173
(pk 8 30 0x2eee2d2be8f746151afe61f814fdbea79fe03c066c4a4ff0fd9cd31c299ba9c539f1e70e39b4e1fed114aca529229094095a7eb119d0cf1c5652f6103395a695dbc40500c4f02e91d0ee573adfd79933dc3ee702b2f511b2949fee20fcf7ed758ef7994748cf4cfc494f7e68901e45a3b3eed265eeeac62ed934e3a57592183382c9576b2315a71d460feffc1fc5f0cea53d418aefba4b7143d0183b6d7150f5daca170e7fb3ee3bd77e0f73d3dd2babf6b20b94beeef0a87ad7c21d0a9e65752a3988b4fcf61569cc689a53b)
(pk 9 36 0x4fc7a31793feeb1067c501e3a7b6d40cbcdd6393fe24fc7c14a767ef3335c8da9f849af1b457f6c6f3ed768650f38f6e3fec3f1b5d422fc8d3a0db3dd17e3babcc1b7933cfff9afedef264a5218de342a779ccb6d746d3abcc733d9f6ae5ce1f0fd121b71d7eb783adafac68de451b50da2eae729fef5fab90fd091c55c53c4e7c73627ad3862f6f6c095d654509d3da55a2bf35bab7d0e39854ba41baddafdfdc04883630f5ec3f4a8050db187e094ab63de3fc5638f6731d87bfb5f99574060d839e7e9cf5d9fff6859435690fb54efe2bf0a90675ae0dbb517cd75207acdb8e972fbb9fbcf6398c48e01bac7e526bb382e0d8da35cde6b3ab791db4dad31b7627f8158d5726bde61f6f854ce26f361e9743bded9ff1bc3e4199ce6d38c61cd773ba8f56f05c879fb2afcf71c5887d27bb591c871b22c99070831bdd2381da4d7fd9ec243d0d4e8da36e5024f622cfc86653a360daa7671ee629e631c6995e60a1502e1a60be57999eefea30367a1b5af0fc72e94d9)))
(pk 8 36 0x3da18d65d47caf187f959dd725ba4db24d4e20c0ed39ec8e1c8f3f2970a4d773e61b08f49e6931cd7a2b24751010adfc08b92fde923e26569377cce9244246bbd51fb1d8e7f71cf9c548d34a2963b4a54ffa1906d510c7e21e4dd850c9a53699c77acfe6aa8ab8c42967da64c64cb6e67d24cfade9436fb8066b93d9376bbc76db6457dcd718b44ff0dd091d1bdc3459c929f1f091fa8338ce3db8a4650631467eb0fd753f3da264b73d6462eaf186cecfd9a32576d39142a576a93feb05cd71d94df9a2466ba54095f72b9d7d41776b8be974f76120c7a52b75facf9007e520c0ad28f25f5aaf2b7189ee7f34a3751d9448f7fbe63))))))
(br 94
(br 123
(pk 7 25 0x1851d1591d549fadf3f791bca5634da27e91d1f0e5211fdd39f51eb40f0ab1c0a7b019d791d93aa84557d31a795856ff11a1847f72a33346ea79646a8cbc6cb6e3aaa98c8cba437dd24641c9b0d1ee37)
(br 116
(pk 8 27 0x265f49b35c774bffd3bef2409310e7d6b31587ba2497b344d13d4db54cbbc67b9efc88d6dd0969e4ba031d13336deef178344643b6231a169da2fa8678a0191c627f8a2c0794fbf10d49e23f2aa5f8dc0faa90c1aa207c1a5539a786671d2645ca73da74d944f6b7a84b6322334f8153634c018f8856f28b7566317921a9149ae9b3fcfb26a213ec7d6f5991834bf599ee371d7163)
(pk 9 33 0x6e69554787fc90c7251c1f28beb553dacc558c9264aa124ab378d1e1f471ef728c637681e3fe333593c6e528fb8e5221431a474b5e5d601cd3fde3476a9572843ca1bbc65537b751b3e5aed4da328f00d1dd164cf8b1bc3e4d8775adcd286556ab261a82df80de3db90c8fe80a562686e0d7ee6b88fcbc61f2d10dfeeb1befcaeca8f7ddf1551e1f1bc8375918ac648d3351b3eed157bd1c928604ab8df7eca7b4be89e20f942751b929d55e31befdbe5f828aa5671b2be9955d125e5d03875ed552d03c6988efd9f5284d12b36f974dca4afc0f154ea1c52c9eb3d8c40523e487306d973e54b4ebe46252bdb194a9f9d157be387fc703ec8fb47e7c8f36528ed98a503cff8e71c626b824a45e85f4dbbe249f93f59054734ebe84571bc57bf1b93f6e8df1900bf56e0d34601ba9ae238f3fd17cab340f1bf258711dfa24892f2ee57b85eeb490d08e2955794daccde00faa1e6a3259806524f1e99c3568bcb7c245522c9afb1e66959bfc51200e84b716c75d0e86afc8621a311a32377f)))
(br 90
(br 120
(pk 8 30 0x2795c05495f41594a49eea0cf0845b195c68a1e3bd85334e9866ca2d54c2260fd75c57eb300a9b2f59b54ce9f93cc6ea02db975a71581c8e7463fa451b83515975182fed76e3355eb03fef758c566ea3a1a430c4c6fa0dcf96e2f8c81a9a8728322b2198c62895984d195f9d85bcd0528a7e01638acb4a4e191b19147bca650d219957455eb0f6aa5cf20c8cd41976afd19218ba629d85177e3d98a0d21b2bacaac24d8e741dfec3b3d131551d2a43467ea24a523cf8451b600c825978c933ecab75f876370eeec1a2fa1)
(pk 9 31 0x63450de7f7eaa5fad233af2a32893da864b4492df2975b2c3827dfc7430386a0dcac939f09f26689fbb5428c9067fd66d1bf75b1a09188acd6caf2cfa389eabc45750a32b7b8bacffafdfb1090d44018e5acaeb714d67caa265bfd03d35a6efc9aaf25a2eb4651c0324aa86ef1a24ffacc262b7d039d068dfcaba0aa1aafdab1d8568cfd6f6522adddeb22afd03948ea841acf97534bc9a1db3fea9aaa07597d15b7c92ba313ec649fbea32a16fbf67d976de2a94b3f2f4493626b3248dc867668839c73f7be5a6b8ae691e49257474c9f13f7944dc9bf68f7e0d1785e766890f7e37136fcdd92fa21098ed54c98e6facf8ed661b87ec6376ffbcdf5fa88fdc721cbb248f463a6344acda2ef051259c0cf890196c5e5663121a92ffe33761493414aa2fbf28e1))
(br 78
(br 173
(pk 8 29 0xbf8e7b68a3aeb1ef359f148f7ca04aed5bd745da12ed3f8c85767e2f811d9768fbe1d868f5a57f8426050de137ee389f6f44a468d6740ebb1555d3f20c3d3b5726c51c3ad6bf295bc3b3f4a856688e957bbadba3bcf994bb4229f6c5efbe1d868ba042e89814e300aaa2a916df9fa6b0c64d8817c237a5005f4bf74a0a1dcfc9ecf9143b0d35837aaa6dff99a45a7fdf9c64f0abe8ad76ef2969cd71d8082e86294f47b9c605d2b79774201565a71c53dcd2aaec75a2338defcbf1506ec602cf8ad19e5cba5fa7954d65ff9bb49a7b9f97e8cbf434482605f4e33b70f1)
(pk 9 27 0x5f97e76b7c6e50e7cf66b88d7529c170d71bafeccd2c2ef713d759e7f453f1e33a23b003529977ee3bcb4efa1b6fa323a6d759eddef70f75f8dcbc3c547f4365a311d69c03768ed9f43bad85c5be8ce51193ec91e46fbb09975977b8bcd8c6163bac626bade2a71b4384dd63de16510d099f5d1fd5c185a19f9d3b0ecbcc2093ddf842bff310eec4fe3ef8143ab32efdb5f914626bbdcf6ec82e7933e694fd76f709219a4afe6467640d597490efc68975aefdd998d599d0380bbe1ebd805cdb3f599757667295edeef30aade076ffd464fc37199a1db42eb20c7abb27814e8688a690bce3b3f4fb3166c7b41beb34f98f738c7aae8f0b8b4b3481df92a4ae13ededbadb4ef0cf4be7fb3bda7897e747b9884c371ee2bed6d4abddb15930b17cf7340f21fcc0e466a51cc42b2fdbee9348dc04fe7689ef7099a7cf084231b0ade0aed3f81e074bf1e27e5fd1676f106a69c2b0dfc73e8067ff6d710b9a28e4d1a844a8ef710977e9a4acf30771463e9af740ed240c19814fb7ed64f6bb0ddd633f99d9da015fd3e3a3791585e60b8ee32aa3bced69f3137befc1982ef6d55be313dd1921bf6b309a9))
(br 98
(pk 9 31 0x927bb0bc90e02bdc75ae2f7aa9ed849b7356e027f0f759551da251ef3fab318924e94ad3bc8547a7d5575438ac05e68c5d2379cf993278edf9348f7dc43df5967e9788cb3c6a18156566973c2acf9f6078de8be890aa5cf44a1dd753f9918ab1e79978ab7e022a79231df1eeba6fa182a741638431d7117a3b7d6ebf7ba108ef73f906f23d69f080a5eeadf1d91afd1e3aa11b9d646052d4950b88bc37476f80ab147afe7e493eda77923d4e2786e928922baf08abf4865b978bb4249e23267349463a27df8273f32677a4693bd45c93eff5bb674dc1dac82e9b695567e17c8646a10ffbf9a6edb90be260ea2814f86577b87b8ef7419809aee1290359f4586f09968152aac67e5fbffbf6c27ec6fef0106bcda4b53cf163b0ee95c48c09405d38541a43117080b8cfa471c0a612143b4ab1768aaff0aafc45adc0f38e69d7b9e4d37943122fd3d0dc5e6cf8bc7bae88d428a0d03409f4a13a76df3c594aeab2aaa14d3e9d0ec72d22573c550d01473612d025fa187a8dc48e6c5777c75ee8f4dd052d952fd5883306808ac9c9e5)
(br 116
(pk 7 21 0x1c66954ff88b650d61e38de2f1c477245fe61370b88fc4ce9a1b69df66c17c705c8adf517926a38bceacc8e15bda48bdc5be4db79946843a550d0e939f1dc50c52a9f36c7630c9e935fe667d1de48fa5247a7969ca27aba6ccaf861bc339a7927ef9e6a26ff131a30ec511a8dcdd2937f899d94db19)
(pk 9 32 0xc99e64dc04ff053cd69e6e9b85c8de44be1b74d742fb8a84c6719930e67550837d38e643c27de90ee7cebc1409028f774aedf374d33da5f615b90d4a7db93dee81e681ed11591e1cf6cab85be0f4bb432437269d7c736acce62ee7c46a7d8dee0ab932847bc79a85f2191addbe07fb615f2e5bca1dd572b30dc62a17c2a7d96fec78ac6acc4ddbfbad730b7c08f7522ab7f8864f0b8e95bacd42df0690d446832cfe91b47359baa84372b81ef2fe28e99f523140a6b969f0fcd3d1908a471b03dd4ce1dd3a240323c902954ff11f9cd2850de315632e23fc9ecfa6c628c56f02bc6453e1acd425771219e619a33a4cfb8c0dfd46542e25a07a48ed9c3029e7a6dc5579a891c0843faf19d8c693be7986d196f8691de6892f03306ceda4f76f98c0a379f8f3c9a4a5db369a538ea9f35cc617285f2d38cfdadc06f3f0e576e936de659b1cd21f8809445bbe9f35)))))))
(br 120
(br 159
(br 106
(br 174
(pk 8 25 0x19c3e64dd6cf1d1ecac0a158e3eb3f09dbab69c068ffddd79ae2d729a70fc3bc80ac7d467aff623f6c7c433278b78e82c20db3d318eb1dca0aa2e6bdecc7d46bb2b8a0aef620280ec7fb19fe9bc0671d6ed5416ada4ff03dbb66b8edc49e1bfacfc33cc6ed35cdea4eb294f23f758553f37ca80d6fcaefd8f63e0747eb23bf70497c6c83843a1b539dafd99e3b66bb88ceba33814baf67ff30a09ff7bd594ff5348f7d4ece2571d470923adb9f8d733dc4d7b45f4a5d56d8ed8d97037cbe0a3b4cd372e2cfb33c3c3634351d7d5a95cea0e03c3b325f8d5d5b110a6a19a7edd6b3c9e4f4128baa702bb4b8aa409ea2f4a9db1ced47278d99c8e8c318ad9eedfa69ca5f40e1db1f5876fb9d1e7ac540cd87482b67b2e416b0e86c1aa8b9fcd)
(br 102
(pk 6 17 0x18c46a67b20876cce7a4b21f26fa5344a8c86a5d821f94fa5be8ea6cc67b466694f87f28c7c41f8de6bf690efa78f268c86efe4976eac953fc7)
(pk 9 25 0x18c633d909a3c453249b6726cfcfd98c865236c9915d8f1a068868f7218eace29bda07c11087ed58f49a560d4663b17adb6133f918c350f87ef16c68c4ce134ca98a7f443299a5186a1d86a6c1f939474922f29a6849f47aca36339f46282f2ed1b6370cf9201ea63a7e01e39d642361bc0f2b87f294be4a509bcffe995a434051b83e799fa308d1d27267b9a9ae1af927d8a7f7560849bee80f0071d948d26ec46415fe54954d9fd17ca6f15d6c9a3218c725858960ffd1c38351d29c99f66ba0a48361247326968292da606a27a40ccc73500f033611f5a93c967f898de950f0c3ad7319f794d380f52098d535148f9fe7d8de532b98c19ad417a8b77b61b6c2a9c9fb5dfb43c933cc9caa73d3538b1a68c49a31193fbc44fddb4af2f6d9c6bd1136952a22ca5fdc3994546c7269f8edb5e0b4b3b5eca54fd4ca47b6cf423412310d82c25c97ac75cc46a6bc9033ffd425d29ed6a0287aed076e95177d05317b6679967f71453dc88b0c59af53e629b35a2eb51e99fa24ffac97869fe93440a867ecfdcbc32ef114f503f7146f35ad432fe729716697174e0a731756b8f17936356a6b35cfd9bc7e65158203f3324d30633f7)))
(br 102
(br 104
(pk 6 19 0x4b7b3b4be1a7f5e3490d58530aa6495567f8a64b77eabcb83fa0cba2cfa8be74134315d1f499427324f)
(br 140
(pk 7 18 0x3bcea9282925d21ab050695c380a0e12f8a25e9af20ae3de6be14d585c9e1db21f971bc392b0a5735d1857ef0fd32eb05d0ec284bdb02bc8fdf4198f5e5cab1087daa0d1d236527e4ce29613)
(br 158
(pk 6 16 0xf2d22598a095ded9deeb6e1df8a1d92daf3bdba730ef565a6eb5cfb8ee6c35e0a829bddb1edc134a3258142e4d410fb1a9b87)
(pk 9 25 0x77a3246f15360826173fb7407694929bf5054620bbc52e7a6d933b64aeacf1f9562d2b5e2bd37098840aeb2d5a51975baa6e6b562699da4330db27f789ba43e37c664d3b1d6d63c69d9dd5197134cd0d82d129d51e35e0d1dbacb5939ae26719fbd36f63bf4a54b5371e1c8cb8a3a6a6dab49b709e21b53fcab1586a0d06692958bbf4aec264747e4c6e82dba885630e7b9a877ab187b50d4af04121795edb038894eccbadd1e116d21bb743538ab9441226b8577da934eda0c8af1e07c3307ebc3d10b3be8eb5cdd4aad41f9da677a88a38324f15d6acf11e57c5237d00aa36e21fbd03693bc05691d9adefcb9a70dbe90e9ab5c626785c4db6c4c4121e682a6a4db5d6d81c6bfbc1fa9f10a1befdcebca269c4cd77d5a731360a399dba4d0771103ef3af8cfe2f068c59a72b825aa3b3dcd3accfed30f85783c483363bc1518dcbdc78737445a882bf4ebe3d36c75d626b99c6991b73d365bf7bb4dcb56f193d6e030d576928f1ab9eda271c28cf929b15d9d6e8f5d978ce3feeb4132e033b1030719c672f0da9c1f924767d01837b48d6a25cd8bab5820070e865bad7c65625706a1e321ae5))))
(br 78
(pk 9 32 0xf29a15e6a198cd59ff90f8511e4c430e290c8495c9a78ae1a99778a5a0b9e72b0f684d7af64cab38e9413433181e41ca4599789ed93e7e41209d7916a9cae3a0e25f9aa1c0cf08280e6b8877454e8d0f8530bc443c1690155c42c2b8dd8af953fb51a5774a9a82f14363a02e0e0d4d1d050847866705905696b3f8c892912aef29d7b0b6a1b14a79acc6699f8b6694fe806a0b850667db72210995671b29ad6b4a474d2adab762a7050ddd61a834d6ae92a4978ae00cbcb42e5e594753436634dc2bbcff8f4cf03c1ad5be8ed96b5893c36ca3a924db495e2f09e402e15ed3495e2f09085ab56f7538ea7e630dee821b502b75fb78b64c269f866615e2c7fe92dd5dbdb35cc2b7b43b719185b52ea8b1ab054a9aec2fb358f9d61ccce0d4d43778a8c9df04961509d2b882e679f66ba7e6b378ce466bffa53196a2f8579a43657ecd6b5ef3b47c97c6e22cfa62797b1ee3203e6201bc50c5ab0a70695de2d2bdbe96a486ef22f77c13b3af4d697ec22f2b0a5343bc596bc46f358ff9f976198d6ae0df24ecdd6530a351fbf)
(br 98
(pk 7 19 0x35243bfa712f1e9d5da432ba583f952315e3876b3fde6c9f95342143aa70f8aefd356e81a77c382a877edbb052536432321fa90e7b43d4e2b6163953c121ba91a6e68ff9d25be8132f3ebaa4bbcff09a6cec9ec6b0e515d9327bf61f4dbf051351f0c7cab1090ee36e81e9b098e34b056c595e2ed45ac3adb0487c0f0d5373f)
(br 90
(pk 9 26 0x3ec2df0a7a1eb8c150726ca8841407d3953a7afca9c0b760e6635d9c5574fc9b69cec050d476260aedc8d2afa9a8c8d9defdbc61723b69f9c76a472310a329b1d9fbbb1dbf161128694d2a133720f20f5819f53ef1979713380eb78e069d20806eab72d23b19ed9d922d4f4438e779d8bde7f67914dd435ff21dd5041b341ef120857eec9cd9353667791890333dab099ff006442434102435186303b76dc4f03a4a65ccefd8290eff91ce85e8376230d0144334071b2b7b18c3bac5b929a6843940cc261a98d5c4aafd34ec293bbb29ee9c61d9d64a3918ea7e7fe615357676cddb147f76a5dae86d4581be15250536054b4141e828fcb63bdb339c6b9ed3819c111d8d05a77538f76d2a0de19ee4fd9d6396988210cdd371c736dd1ff7eea701536276e20cd5deac52addb505e1fe5f4a5adc50251599df5360d296dc14c6017c9b734fa365bb569e00a19927f76edca6c9b68721a0e5014e93595da9b0dc21926582ac5ba2f438e93fc58ea1be3833056acdcc1033ed18f7437ba8d80a749a6bcd83e1)
(pk 7 20 0x1256903f2c14da4e4d34ed856340cd5c3ff64fc61a819b286b767f83638c1774570d5bad7019cfc6bc36c2d2f2ec6e53ee354db7617c051f726e9602eeda9d409c9a17d36c6aed3c02bae4d6a4f9a924ae1c619f502d305468be4fcecd735ee2c69c5d5953fb55d8e34f09e8c6d5894ad))))))
(br 153
(br 121
(pk 3 3 0x132374d3a87)
(br 169
(pk 8 27 0x13f6d019a28e8c66f10fb5ccb83e610ef19ab62ee68ae4fc8a57133b5cac516dec70c7bd27f46ca34cd210849fcc858429a3f9dc9835bf389f7d1159ee4899e3de18a6f5336c8c1c7138b16dcb5dde46ca9221750789274457b68bc95c0e21f187525a2a53f81d340678cea0e9ac6c717eebf73f8c4a48d2c7dce8843aa623f21f8b6ea1675eb0ed0aecc26ac728ebe0d55fca0f7340e8f48cf78a074bb61f85457018e94a49a3d4971c990f8db343bb95fbaa3f14f)
(pk 8 35 0x3dbc82de294c56313395c6d8e3482a77b3e3a7acdda3133e1bd5338372a18b5c8e5da7df8d777ab97e8effd08ce289c3285fd2aef46e2052b8cf8ff40b6934d287e33c70a771927904cb64f0f81c3f33a4c77d2b9f5fc8e163715df5de053febf7ec0fd7f42b35abf66b8e6f6cce0532e9e1fe84d6137b639d7c0f3f725dbf73aced8eefea522daedd62b57cfed8b4e754692a50593c0e53f321f95f71fb862a47dd6c6cbffdbea5889fa1b650f2db431ccfdab740a6adf867c76883c0e0996d9f7787cc59459ff44b09ec0add05d6607ea33ff5194a49d34908d333814ff8e7e42a6bde281cda01b45f4a6314abeeed5f87e9f94badd41a8d725e92383b452afb9a7bcd23623eaeb5f80612c22b0854b248efe439cb88ecd)))
(br 161
(pk 9 24 0x5281f6bb1c919d246a798718c1c57c4c9fa435d9e361199e99e36c16612b56830f44fb74d86db407c78142a12310db29bb54c671abe2b0389ffb3f6a203b5ed5ab18e4a95db256b902ab91e693446db5d58c10334906a93fb1fb1b49d271815686bd26c56c4ba0b231194b1c6bb5f042d9f848a59fc6439f140b35638d8576c2f4e692349473a052fc198622f510c5a67eddb5ff817a7238d905a52fa39d1a767f8a06e7efba4a3d358cd3e4700f8e925ad2ac67e69dae76c69135a81c9eac4ae6b29f054d5ba099ae575169dc602d18d53b1ecc8ed25a466d763ea2ba7e1cf8d85f45b4d9c65a995fb1bf96617c118c737528b1a50d9911a1eab9a2c0a8d1e7dd9d2446ba9b20918588e1c343b9fb6282691b3f82c3902b0dbad476c13ac439dd29f9aafc9fad881e9c3b661d6b58a63ea1fbf6994b)
(br 139
(pk 7 26 0xa5825df1759231149d449d694716756dfb87b2a06a4baa24a3a2025b6c9aaea3d368e01893d52ab7188eb269b25a94dace15ba825aa7b338f4754231495a1259d05a70fca51e996ae3201a54e2da3994d368f34d71f71f4c99e0b2eb89b53552b48ad6eb5ef19ed5bc5529ae311592d35ade46bfd)
(br 141
(pk 7 36 0x21058fb293cae1582affcce7b16e49b4f5328c1700c7495338c5f72d36fd0fc0b9b296ada28cb18084f595251e0b15a34396eda5a0ba7ed5a32c6f23a9b7dda2725d758d79d83d4623652e9a7f2f1615b71d1d99f5aeb04ea8c9482566d11d99df5252c8226598a6b68ca6f48e19b462bdb0295c123b439ec42b7414d84d266817426b)
(br 166
(pk 5 12 0x3196dbaae5e2a543f35a64a5f52431a323100c563ad1479453ffbc1)
(br 170
(pk 5 20 0x3bda53523695b5a84de29fb0b1d8d3df6eba05989de36bb1c8eb44569520ad75)
(br 171
(pk 8 35 0x1e46c63357c7af25b8f74e0714feb694b17d1f34a2ca6982630ef67655b99728a2fa3d326305b8fef54d6921513c8236ddf9417c833164546696981de28c5252ea24ff9e60a73cd5bcacc7af64d4e6fa0da994a3d0d41bf24532e615ec0fbb342e93727a6648124d31e227b1feccad6d709e02e927939cd4d3ccbc533c7afad88cf2e79c6f147a4f35dec99229896e198bb8726a73822d61dae68d61f27abe995d31fed3f0aad19e7233cada29575)
(pk 9 39 0x41b1affc67b82d13f81472b6d2a8e018e861fb97526dde47fe0957dd7fb108159f291f5f9eda2f2e7f1d05d3f38d195a1c96c033fcd7ea8f3f69ed5338b6056eaec2daa74f15843ab33abe9267c339e8ead812a55a76e472aff53bdae77fdc3eeb6cfabefdb57de4fe227c138c828ecf8840a7b38dd474175ac616f8c645aba2d8b68fc5babb279ed9338cbab5c683a7f806e21ffde0e7b4653f2e8ad933ed6dfd1f342de271f2ca5b039c6054916c65cb6dd6759f679e7f6a7d2a4d00e393c0cc175a57149ff924e65c5d5814931e31108ed8d667b3bd9d192ecc80f9fb35ed558a7e3968854e35a7b82dd108144d4cfd49eba757f5d9a4c422fef3e413a4fd6c7626132eb0f8f63b88b60323a78cfd59ae8bbb7bcbabff78a0b84d2519fa2d02b58b76e51d0e27ae8540acfa33688a56f1907efcb70ccbf92311081c8feb04761618e0cd861708d18e928c7a4ea1c758ef6fc9e7f65d9a0923ad1dbe9c6057584d360b1b)))))))))
(br 174
(br 159
(br 102
(pk 8 22 0x411591d25d51e5e178290eae5b6a93e1c2b97cd6fbb4e9215c78139c6a0d16c8f59c2b9c1c0fcc61f8ebb0af9cbb572d74ec281c1a42595a83e76cbbf475712b0686aed03a3dfcea7f497dcb522c42ca6b2b86a0d3eedc070bc7b2443b53b11c3569daa1f0fc43951eb71b1c544fb3395c0e6b7386c9fa46eddb9fc44a7d87d1efaf2e4f051f6dc97cbf9cb7d54cb727d57053fff3eb740a212bda867876568ad5ffc860d020723889748da99d6fa7d27e2f3bed158a2d6cfb64678cc7f1f9ab94f30e592d9f4ed6e4f7529cbe43beda83bf21fa38ac8f5633bc9e86a225d203be9087675c386a8eed06a875b016dce7d20d3530ee1d95328edd2d86615b73d251d8eeed91e99b2360d8b7a5ab07f64c65717e34b52e2f6bc9b4b60cd)
(br 78
(br 140
(pk 7 21 0x9a4dc22e7fd3d8e99dd673f69955e0bffe4819b5fb75995cfda27bb53f05116556f13ecbdc78b7e6d6e2c054f8e0497f84f6d10690cb5da9f9cc0e5f97ec6057f0f817280c973ed41b1ced77beac6136bddb9ee2f16572281cb42e56a5e3aed45e058d)
(br 145
(pk 9 31 0x5a9d6477ec69a77f91a1b19ea4d5b386d83f1cf700d03417d84ff90df51986cba5cf049b4b662ca4b4cacf1593f67233ac551c090db2e79ff2d35d6f9cf950ac42a7cb63ad2bf1d81491bfb33bcb56c67d357e4da097ecfd8f96d90f775b74b69fca8bf67b1ad4b4da8bb4e5223e2349562cce73b5c2a7a5a9fda608a2fb45b16d17c0a154386dc8d739234a47bc5f092322fc16935917ed4633d21f5633de2bb42a526b279187c36c6dbc05296739cf7246adb4a9f029237561536ad63beca7c972da091ee15df82476cf3f812b78d8f72e793cdaa54718a431bd0be67ca9e2d93e9ce4f06c259ed58f7417599cda2f5f8ee3cf16699ad6a2dad49b9ced5cfce8b526ad0c26da78a7a2c2e7ff8db64f141e148d98d66de07dd3ea3bade2ad3ac6d10de2cfb28b0dadeeb0a3583d58b7221376de4fe17ccbd7836d5c6bd21d8396f685b2fe7eb50b95160793c0e3fb1)
(pk 8 25 0x1e96a072d973c8b31a1cfe10ee94afbab2d0dca82c77083486eb0ef68fad24ab190ddb84fe5abb0d81e072bbaf6210afdd71e4975b162fc2c7ab6cf028cf7b9af0cf2b655bc0a67a7cb9e5a0b91512b8d8b92ad8a34fc5b0fa9027b4d8b68577bb4885d781c7bfd9847d3c6793ed465c016797e8d4f8c5fd2902a2eed2b2469d0dbda46b509f14430dafda43e7b3b709cc610db856cfee75fb3c0761651d0280b23403ed2fd0c2f399be38cb95dfb5a81e178397fa4bfc28a2fe97efe5fb39f5a5ce8e14f2f80fc3c4c2d118d9585a56abf17969fbb8b1cd72ed747f5fd918e6a05827973b)))
(br 90
(pk 9 27 0x5719d45ceeb145837ad8b62e6ec698f60a092ef1a4f2ed5c94da9685f9638435b016d7a8e91d851b3548a6370a879a02d35b739977d27c74ab4ea9d948e12928f0d975640a9a3bb923328b634fb5bc9e02daa988ad500a631dea677ec6d8ed13595805f5623eca2d5cbb6ac38517fb358d43a092cb1e1451622e34572b9b7e351796914ce82bf54e01a541a92fa575aba8de6141a1b6ad040e92bf056e49395c444b34d63b6e00a5616c5e56f70e17ad649263dfb0bc1c2f5316c3408793d0d81c8a564f0dffb6e5851d06d86cb49e0df3b723a7dfd3b50cdd5aa3dfb92295a9144518fea1d6d6f2f2feb139cb229df4352253fc36c863ed9ed598cb6e3836b4d78e97e0316d1eddb91799d6b342f4d758241026bc23cbd9358d5c9257e63359787e5abb27e363acf7d5f4e8c6ac5356b9f4d6fb233673ac36ed873b)
(br 96
(pk 9 31 0x1e2d4dd785375e5581fcef724a36070501484167f1d35ceb1db121baccf2d294fca27be70369281ea9e6e15d91425956f6343ac75d5aa212d0da7ed27dcd289a6fce456542fa5f5bd8d86430cbea60b2acff6a9140f03a17d8d3ee6a3aab953e52eb4ab1ad5829fe82b783642297d9040163f3cd5bccf634c68c35bdc431e10a191576cbba54ed2b7013fae81bf9c1b4331b1adcb2ba9148e68d7a44de1c7f0ecd015d90ce7d28f10ab8e78246eaeb0d4128e3d78cfb494be212ce922df8c6f25a672694dab0db2b49e50dae7b8154fac854d88fc8bfb0eb4da9b465dd0248715bc9fc8b342ac27b8bb5682eb377ff86d9ba75a49a4d0905085af26b0b40bec6dbc6ef5376cdf90ec269c3d67a3cd22936dc9b647f0469642d34ffaf6e41b705ab1acd5eefd1aefc4be0ba4cb6f7ef260546da5b975e711c8a4dc3bac6897e694a46a39ae62fa88b0404f8a8efd9b5aa67fa65571efb916fdd636fda7627e1a68d790a196acfec2e72935d0e1b6c68158cb6c3b1c124339fa8e9bdbdf48ffb0e2a1cfa78bcb85aaf2e0d692290f355be69351521f1a0daebec1b58d5c2c1fa1d354d35eb245b55b)
(pk 8 33 0x347be14354d5e2d9b7345f2fa6ab10669a9563d00af7950fde2db96aade3a8948f5710a17c21e3d2403415bc12f77db8897ca52f6e79de2503d0be212acfb5bf0803dfcfbe7b70639a83cf3f75e2df1e0d2badc3578b06621dd24a6b0807958d2283afb355887eb781c0a4d8f4d5042a7d9d8ae45bf045fb9f75710df98c29c3b41688bc56653d7b8c28afe0706a090894158d4fd64fbbf00c0e01facce097f1d8761a4631c132e19a75b2b08f71a99702fec7f87f67a7e019ff04a2e6ba2a54678ef28ff65b902fd1fccadcbde3934351ff1bc56c8f108b794ca8a10aba7ea230c71da7e559fed5615588b6ae752f10a3c0e53024771bb)))))
(br 158
(br 145
(pk 8 29 0x6dbf3699e072d834ce7ab7adb24e1688e512fa2d1167578a7b9e9a53c314acff87b6d91265fe8d7c69136f06b1e3674b6d8442b78e5f7acea0a73c38cf64731bc877da259f0d47359368156f007d4018fab92badb265a35f4a543ab7a943dbf109259fce69f21ccdbf4725e6efedab0e23f7e9f835a20194c9e3931af78216c7f9ef529b563ffacce018cf1efd2d4ab62fe1d36806b8a8cd6d8741b34dda6880afeb7846d3ff93ac75a3be6aab984fa36423fbae1c3a0e2670e9309a2d79b5c46f45f2b0ad0f1e2980195b0973daa22d6cd7a54730576df39e57162f9714da8be65e0be5b6745b3eff67698a3a9d891e79dab053ae35ee15bcb564f751cc360544dbe380a6bd6da255f4c9240ed20d572fa1be2fa243622f9eb2e5736d9a5af3a953b)
(pk 8 33 0x21daefb899712bb0adc7c76657bb26d2952ef9cc2896acc965a7bf3d4192a52f308afc7acb7f2718f00acbb4a983497cc2eaf019109e881f5b492e8f671765765529c42c835bc910815a5e4a63b069c8ce074168a24767b81e8f368094d4a01a2fabe0d79df07c751586b4aecf75f9ea31453c5bafe0bf86c7b867ab90d0275bf2dbe2a544a2f9194ce85ffb374e3075633a5517d4a7f278f70da9fd1c4b60c7))
(br 141
(pk 0 0 0x0)
(br 139
(pk 4 14 0x3268945ca267bef240315bc82da56ee2a5)
(br 183
(pk 7 26 0x1059e827f610154b7c8a2dd114ce48376957575a199c432be6ba092e2183a7806df11ed4f7a275f5158ae8768b9cff8684ebe267c6c073a3b14bf7240aaee14927a50bdd65dab7)
(pk 9 32 0xfbf589f05be056973a64fe231b5928afd855f29bc803c70d994051ced0bc9fd955f6ad6d8091867a3206156d07d440a7cb17007a31c67fd33e363d9cc561cfc9ae346086adf31604a8cc566d78afa796bbad4cfdbadf7ee7dccbf5ba75653c5aa4ed0110abe7fbc9ae3b28b486ceb8fd450a1cd69e1f1bdb92b9fc56fb943a2eaed025374e894f1da732e537efde13ec93a809755278a194282b55fb094d5fc29325bd3dee3dc1fe36e69cd37e2b791ab1b45c6d67fd3ea3038370e821d891f5fda4b7885b3ddce67ac8e61f06b7e65cba8946df71038061cc038e7d2b1ee8e02aec1174fb1cce6b1cdfcdf0399c7e47eb13c368ed88e6532db261728933e9fd8bafaf21a7c90c6ffd8e63d6f99efa070f5f473756ad6ab29f8c56d22812ba1534e894b0518e633238b4e5f4771a036d0ccba331c5911a8935eead100c6da40e3d2e9fd0e763d76f62432ea0968545667597594a7e391d920f3431c533a867bafc1bd39971ebe8e641ac9499d270cd))))))
(br 180
(br 102
(br 119
(pk 8 22 0x4d19e328f232d5ceaa4105a3bc91a3c8eba2c83aa91938af673b7d5f1d1ea5f2badde325a996edfa9c824bc989e7f8f55f014948a8f2a8ee7e21d3e2a89aaa9fabfce0b64da2f2a12337f8e14829f8d426a0f3aab8918ba4d1ff8251e672331d54afa32dda801c171df157c807553b2091d551e214665b2e919c69f8ec2c5b614f5430e39ca7f7e68068ca3ccbbc6b71db4e1a82c0738d3f35ef6de343a334a8c4cb99de4161aa5abe46c65aadcd2b5561417058e99de5e3048848368adc3557dbe3d50b5c37)
(pk 9 25 0x30acaeb14c96cf1d555f2d3fe4b0dc14d7508ab1e4672926d4bc83c400ea65ecaaa6baca85c48cd3154d75b21b1a867fa3310b0a923d249798d29c8cb6b535cb54fc6e4f23269ef9054fa39545b3b6a129a3c8cf116d0cc99a6b559678cb58a5c0f96ad45bd65e16a1c10a6ca00ed40adda410c941452b1310d5540165c1267318420324976890d5f6fbf0f4e413d83f251e9463418eb55f2a116a5e8f23e0a2f8ce025a09f6ade8f6e9ff2d93c4f4bb49071c82d71b8558e3d0d4b69f92ed125a84a6ca92df46a20dc96ca6b8d306fbe572d555753404e48099e7fc42eb58aa579059796c7b1d5629fb295db3fe94e4b34cd1ae9a0eaa4d2b57c33d5529cf63d9d31969ff24cd590d7a53d627196c18c958a0ef8caaa0715abe5169225cd4316d089f8117762d3955e45066d46e761e815f94b4fda555a2af9a63202071d856ce5b858568cba694759eb19554560757ca686317420fadc97691d8dc46d71b))
(br 90
(br 158
(pk 8 26 0x16dfb1a027aed59808e83bda2167528cf0dc0eb38e0bf9d84a75ca7478b620cce8f69efd121617e134edf57924485997915d66bd8d0d5a72df6efede64d3d9f255ff2cec877c91c353db091efc740e1ede14c6a286e4fbf3db0a380f032554b70dc6c1edf9458503a4681e62c830d55f59b7cd71d1a6d10167d18a6afacca4f6cf806d1465d6c20b1d0dc0a7df4662146508d73acd6e0b23294eeb59b09791c90d7b71b0d0a5d381e5a5ff97c945f0f406896136bc89f1c8fa21eaabae68053169a94eafc94657e8f05bc637c9a5eb3247fe893feb57c3ae19242de35b3b46e7fc93661b793b)
(pk 9 27 0x1051efc42b7790989f96c105abef23b768d33fc678c812be4f4504302bf20d5f3b9416815fc13131a13a516f0958ad56ef2df52a886c5b23a84d703c6c09979d88f4e01b510e8f19df819ab9459e25137c68378447c703da7232d13d3f73c1511b86f86a750c831d4a67795920e13fe5149eb0ca06091a4a84344fc36bf1d9446e52eb67c1b662b11d06979e9191786c3aa9dd7a1c7a6b27ac96b0a848d1e4cd106539b56640ccf2d4d4e7ab164cd750b62f2b7ac9193d94628eba61411989a23414bc4202df87fec281f1a34ef7b900b5ade294f2d66a2fcf60b936543a4a04fb03dba1590b72a7c538d32d2a6a3b6bf10dae3ad4a19aa74d4a201132497aca280a036ab61ee48c43503a32dcdb809dbc71b06ca50ddbad79cb3346365c94ccf654fca4f691a5109adc9e35e6a47e731b34b71b5a475f9d1ed29c2a6d35ca4ce9a7fc929ebc6f2870580575bdc127e5b0598b2d2199e40cffafcce09310d8e86e761d87a022f92b5376cd39df5b0a1df8cda46430d44507790f5ce561b87beb3a1d8e1daea686d4585e077690ccf6522b72018241a670dc05e4655103ad4565a815fc716c91d0f66e155))
(br 96
(br 170
(pk 5 20 0x299ed4a6728a1c26d2071ef8b2b7442f21b06e960b8348c7a5d)
(br 159
(pk 8 32 0x193cad8a5ca08f4d7aa73d9ae9fac9c65a593267dbff8fee39a4b33f9d8d0f7259499f65b95fc3235e3de54deb78bfc99371f0dd78383ba4cef269eb3726b824f496a7ceb697bcd4953186fc9b4dcc2806eb10b4a3c0574e717fcf4a26e0d572684df485c7b87aeb415fcd1372880ee9933dc879503cba02b4f397ed780ac65a510197c7f69b53688e2b06d94c1607c11d7bbac02e1926e79d6a0d26bf91edcc2371fdce9602511312cd29b1d652f8d845f26eb213f9a6682cd31de4d23708519d6dd6bc9add0682e740527edac6231b326634d790582524174d56b648eca69929a3dec814b2a48efed386e0d35e543db8725415d793338549a6282e697bac98d2cc9a6a29056e52f95cc60be75b)
(pk 8 28 0x2fca54fd6a375b9eda711f1c12d3a88b4091464f4e5348081fd6523386e163d1f861bd72745a1b904eacc7ab710d2d4afe6342bc15a8280bcb493f1bb2a3d4bbe25f10f68e8cd6f10807054facd5f04b2a7e6779492375906fe6896360da3d138e79615fa24fe7a94eb685f64d66e2cf06f248e4be75935e5ab143d6b8dd8e47b2b14972a1064032deb0597e8ca58c3a0d415251ed2c225a0cd12c6cf718f7c139f0e86e23289e8094a4bacd6b2821a5d)))
(br 104
(pk 7 20 0x217c895551c8dc46f0dc0f67e1d6a2a9db3e4644a0780774ca365311d0876370a6c6b551155051931a58c7c4468c90e6899c47ab56e4c602c3bfa5423132686d54a270c53dd50a38c6fe4bb880a043747e4c35)
(pk 9 27 0x284760567c961badc19d2c3b69658286e2f16a1228bcba02a3014779f01c971937544ae06e4297c0f6e8ede3492ea326ea6bc4ae67cbc83f74a81b526b48ed664b1eadf262284b6b3b76a326b83bcb934d46b6e5fc5a8981d35020edfd48073bdd309794d64dd512baa8048366de1b31840dd6ed64d0bf34763ff86695b24a85cfb00cd572997af238ddb131c50db794d52a0baab566936254f9f60dbb25db786e02c796e96a1298aa5a1b0dd248ec7190ec37ba09e7dee1c53f9ee3efa4962abde17c0a2a8d8f746b510555c4ba0b35d1e873dc36460e03c73181e1bf9183c32307178b3341b841e1c92b82f1e1955ee6eee7ca83c3037294c620943a240aeb479ee135ab8b73dda1b51037c590419a541e1aaa18198c684510da08a21bd2050ab4e7f5a8ebc58dc34c79acf80641b45e4c2556317b4e2b069749a8c475f184bda2a9d14a1ca27b8be09068463923feed4169c6e03daad06ee22f7dd42410dd452e5e9ac24182d1da2462db2d2e27f1558b6e90d5f508ab042fdc5a24972e892c7691b8370567c2f7686e8f75a6b3e92821b93e7)))))
(br 166
(pk 0 0 0x0)
(br 186
(br 102
(pk 8 26 0xa187415965e72d43f589c6929f84fdf490294dda216a8111a5c4ba886c8e53d20d9d847421b338ec7483d78e653599a864fcf4ba2f20803064ac93cd3358d0dce363286dc6e2cd7c14fc343a41e74fd1da4a20d27e372ddc6b2d58c82f4d038a7bed305198fb0d1086e0b07416c6ed921f83315c0a3c3647d0ad4765d7d6b91cb246698e4f35dced53ea097a8889668d77d81c9b7673ab9cf94e78f1ae468c9771ed4461a4d5911c14640efe06e3aa70dcc6cabb3a7d5290e489243e97d828e09038ed9fcbab24f1fe68e958a313edf881a2b02413b55)
(br 90
(br 159
(pk 8 22 0x2d5d793ca6ff1a028c89ffb769199f91c05ec8c8686a072d593297ec9ff4636fdac1acd3f6bf2944c8cda9af0fd933262f05bb18cf618d6ef2476bb6a2b25aedc65c5b93a6e3bce7d3da68d924ef8a391d5c6253464ff8f48a074d7d098419bce3b24df9f6a75bd8d27906d6ede45ac91c51a6d3a32fa6d24a2a89855d9440e929153f7d098d42f7191902298686d458718157ea202f8b03ccf3ed8d5bc93b93ea281cfa9e1b4d1d3580e1)
(pk 9 43 0x572f75f415bde281d6bb651665c83be8e6adc2a3100c563dc97694ca4479a4fe084f1eaee0a6a8b466c61586a9253702ab135ee729b26fe8853c71aeb16f41fdfd3b4ce7482bb8c905763f33e8cc489a94d5f22be81ebf5b8c7fb5a8cbc65260884ae05511da52fdabe8cab12241e9207822102b5409195b91a499ca68e093db5456b2167191913d2505be2b18acb55c56e8d748f31b190d08d9ec6b72f2051d2e99cbffbbb405f51ed117ad46e3e8cf8e0718917f665c563d0594da2521fbadda8f5bd3f1d464c636464ec92b5c22fc6e8e533db2997146097534752684472d4e97173f05aa05cddf69435f31bd635c9e92f649fd814ce688dc83f5648e47bb4623213f6a618907f6471b9ff759968401bd9071b7e6348ef6d1049af1d295f8ae82ebcff03f38067efe8ac83c4bf239267dac450cdd67efb4ceb3344f4dc25f9fb8efa27b9d5d4423e726fec6c3a1b3b43))
(br 60
(pk 7 25 0xa53d3dee3dcc5856b551ac19a313c2c35a35d26d624d55c5e4bb7c2aa78167c27b5bf8f7992888d8491a612791abedf338a63bac73130e38f2e4597185ccf02ae35373e8dd0d5887f6a03f1156fc537613deec62a8696b19)
(br 96
(pk 9 34 0x6b9c67b94ca27f612091447c99af34f6e4905f4ae874903ca2027f4629839866a7d4326daaa887f76f8abc47ee6a0c235b99ff6474381c42d2078acfec2aa0b1b12555741cf09ae3721d4a41430e3fb2ac3afd18143621e13c53988d9df4fd887f12aab486db18e5aa88b7f1654823f0d4554fb4d33d970f68dee78940f1ba7e119aefb4163e70cff3c76156ebf33837fab1474218221b9c2c13e25d3dc7b421e4c30e4554e865855bbec37c9935a103c04fe056c53f1ccd76b1ee3ffa6aaaeb05cbffd887125df6cda456531b894d6fb20ac0eca372020765d1a397fe6091483a483f4f6d138c93dc09535fb899721b7cf6ae40e019edc90abe814b36a2bfdb62eb47119ecd2682ee2ce47bb3f6bf1b8f6520b5903cf767c7afa454dc21e5eee7038f456fa1ba31b1c69f9eee73d94bee0b20c363d713a38b9ca7040afa39ac86ec6238de549a7b5d1257e47c2e703cbf41432301fc323ad43723117ac8ce090beaec47d2365fbf964098e071ef84430a91e93ed767f39ed4d75f984bb04533b34bfe2aa0250d046b9d26f11e9753fa199)
(pk 8 23 0x16a218d3b53a35f693f0b7dd24a28f823b5b86daab78312294c0b35ee688dc5e053a70916d5da35becae8f1d813ca7b1d9f68f02bdc4623996e48a0735dbc35dba5f1086deda3db917a6a051de4c22a66d5fb05cb5b2eb0fd935323a0a3caf3f55082a6ed4aa19614d4d4fb75eaac620d2a6a9a38aae4a6eb203d3f03a6a29b50d9ed3565b5d163a1fc647f1db72576a8fe8e21858132e43f6adabeeb786c5e5d5b9ee8cd093f06f192a8fb9a1a137af8eb51a752d105bc618baf5557cba2f821b1553519a2371fe3c434d0fd0475dacf8bcbafbd08aa1a2086f4a6bc5e8906b1836898c8829a7d81ecf98c160dc22f239213475f64aaa8be4d0776a328967d42f7e7)))))
(br 160
(pk 6 22 0x1aaa58e6f1789ab1654391ed47b9a1a8894347fe9f9dba5761b32be9d929c82fa7fd5d90ac765b27fa41269eb4d5b8f4cefbf71972eb4e0d05cd9a59eaa69e8437)
(br 102
(pk 9 32 0x388370f9c69ab20b32ecb1d3f5b66bb688cdf7f108156519a6b1b48d1435102c378f10c47c7ee47955b8c6364153338df289b41776badab6968a6a98683d9a877911e917b76c163eade69ec0379218aca567562425058bdd6055c638d3cb63b66bd6a697d2d49e57ab1bc62eb12b81cf14b5d5dd9a4af3f8eda1f8a6990fdc5b947ad594e83d9a430fc163aeb38fdfb88ea228e92dd906329d3f71a9f5aab1592b96f34b60b83736679aedafbbc91c2c745bbb7387f5c83e47e29a7d8ada48ea6473a475747967eee718f689b6b8691d64d72d91c8f567dfb8dad5ca91e3d3f0fcdde70ddd6fe2e88dc48a574be475178c9ab69fb9c574d531fc14ad850b776351fc34b5b72ca694fe83fcd6b9747ab2050710fc471b6e921de373adcf60d29e582aa1542b10eab6a32aaad96b5f06e860725c43df8e5d6d710571ccb97475042bf19190d8510f7da700d5f0b388bfee0d021787bdaa54103975f4756e0b44abe468cc1a1bc921ca2d23b69f56294e28989f7f6c439fa6c1a692b94c42b52d821ade4d3d9e6b99db4d3ceb7a11368462676f9750e9b31abe2f47a4a086e0b3b)
(br 159
(pk 9 28 0x1ba953ea0bdd7f342b5314cebac61455ab016d4730fa42f70d86a071cc07743b2f8577f1c466e843ab1ccd5ec47b825acd91b269fab92d544051b1be389bb14660799dee7ff631858711b194993cafb26f88997e37213b51ce6bf821bf23da944367f57247951b9357ed215a08861aa5f31c70dca34a7f715729b573ad7e8729b080ec2314537f4a293aca15b190e639ac986d3f1f07c361047c2ad31c0f3f82f841304d182e827f9a26c4c1505059d19c3e373577e7bdb83e97df481815a44cdf9f5ef2af2e69531ee36ae4feb75aa5ca6ec8370d2380fca10df8372328e92d405f0165faf6cd76aca4a2b798ccbb490cf6f24d2b0dc8f646c5223d2ead7ed3914c6f29a657b9af844774ddab3a0b26bf836cab1477ac6acc59b068a2bf6926e182327ab572537b60a31acf15b)
(pk 8 29 0x97c16950dd8cd342f2e0376781c128cd35197fa57665d96386cf7291048fe29f763372a11b95fdf26dd94d1817f60dc54a16726fd036370266a9756eb0c68ce87edbe3fe28fff4265d4fd0b7fc54fc02873f9ed36089b3f5a9ddd42f882d77c304f48fd96d059e9b353c5576c4d0fa24f7fbbb13775ed9947ce614fc51cf449ae30e68ea4fdbcba5c903105fb294064e335da3ba0b8ffc26b5990fb6bbff9c6629765b098a874fda3d591c74a4822a530534a857e64eec74ce37431954a876ac564782e28c7c3314a47375ae8bb9a1b614718aeb1d3f74239cd84d430fc1b2410d))))))))))
(br 154
(br 106
(br 156
(br 143
(pk 8 26 0xaa8c8e5a655d9c543bb6488c625aeb497df7226da291c7e3bc76dcc93d955be38a22ce7d52b20143e0fddc90c54a8c9b652be9323ee19deeb8e49475a5de59a4732c9a12588f2536d55b9492dd68950914ae4fcf9123eaee481669129c33681e7d46dc955fc714aaed293159779a2c716071a641b7c037975b2a3f104567ebb536ef75ae287ea14938667f296996399772f711c6f30c0ec9b9c0ae18e18d4ff794492d6f2299fe255d22648f9f50b728c4b8703917c06eb59292a8d9f43e4b38c75091dec5479aed54a2ca4f639aca6cda8950978b4ce1f85be71d4a3b22aa73dc9652cfac8550ed279f7938677df33fb486cf7111b9c437183396481)
(pk 8 33 0x11c6efb99715b28128466c2acf9067bbb40bc6f4bf53517dd689218188547b35127bb72699975edd5f944ab1c6bc6f245f815a47369df4831599c8aed4497b693537e4b3de4d34c7493dcffa123a4a5942043130d9270bf0dd2f1c4e7ba782bd2aee4a25a5366abaf4e7a645c90c96d3afde5b936b62471bbbca5948a27f3135e68925b757eef36aee3a84373749dfc284f67dc769c839a25988976e3d78c73289ee6729799544e5a1b8d81b21b4cd09bddb724df2eb73dc76497dd32fa314b0edff06e6c13e866a65773524a8326df8f476b62f335aad39063867af3028e6673daefbc4f4c8f945e326ec808acaa270dd19def2ca435086fbe11528553dcc5a6ca6c3f20dd64b2cc70f56f1))
(br 120
(br 135
(pk 7 25 0x5bbc5e100dd6a13ea31c549536cf9ecce6d059427d41d28605a8d4335faba78f541570a87731cd2cbde19c6d8dcc1fbb3e22af8d30593d8cfa679050d14fa23e15c533a4ab5f76ea6c8acfb620b64c1243527d01df5548aa1059190d2c5afb9b48a0b4dadd425e0fb7ffeff28b9188949ed36091790dda4b7d18cd)
(br 161
(pk 4 11 0x24e15a624b4741551cc161b368cf4663)
(br 158
(pk 6 27 0x10437e695aa89368128edd6a7fbc62573dcd5dabe41fa460adf5559dab295a739a6d7a35c9cf2833ee4696920b)
(br 143
(pk 8 31 0x1d79d786d4a8c1a8f90bed422c5ab00df77975fd3ee12497de8b9a83fba236d318630df6d3320286b5388d01914a8e1c829b6c982c1ead03e3cb0cf576d2dd7db5c5ac25119da623ffe7934c713beae788cb1145c5d4f847566afaddbde1dbde82a1d889d76516d22dfae181986f438fe514580a7b75a4876d1595b9439320e0672d31f3bf755cfaa40a7f5947dab36999e9946c9bb5f705f8a0fb6b88ace3ebd1621fbadf776a0a2ed78fab48acad267a943ecd6b54bde2d1b3fc0df7ee88e65d6527301f1b9a67937bca7c2d7aeb06e0bee52da09c4695128ea1229b57a2ac92f)
(pk 8 34 0x2ac703d69e9669549a3d5c54733c9e2b415a313b74a314dfc431b10c9c5e27a2a2bda0ad2a8b100da576eb157c5155fc26b6ea71ce1bc6caf237305e51daa861b197270aa865e18b694fd15f29a30b92aee85347934d855fa9609629abece3145ad76e9bbe2adc36d3a3158bdf463344e13b3d93cf86baa99cb497f7027e91581dd66753437dcaa164d35e791550db90395c838269fa7f1549ca52f6eb2689258deeb3686c8a9bc26536bb51c8df56e4b265da019b5f54adcf3397d08d527ef3b43f6ac00daeef6eb09140a866bc7308938c4831de4eb4278945f3fa9414ea569cb78468e67699f3995fd29b671e93531373cb6ed18d7c729f44a3adc2d04ed18a5c9)))))
(br 174
(br 90
(pk 8 25 0x67ed7d55059ed5f5aa84155b40a39b097acf902e4bf2650939363a08399aeb5326d50a3a30a2edca2c255e25bdb91bd6aba3a2d196b3c9b1275ec2040b926471586f16059ab2c2b513ab91b0091d346cc69e5950dd85e4cade85377c2d9a5d44bcbac05762f0d867c92e9da36d59e45684235d8e33aec9c938422aa0e7344cbb5d60b1fb5e5113d92ff8a0601b635fa659e3ed74330b9615950a46ac46baf1db652656e6348d379e4366bd86b50281cfc593775f93033b781b3ed86e2c202ebc76d6af156f5928ba6e066c9ddf97)
(pk 8 28 0xafa38e1722b7d76afcfe1549410ed70c3742b5ca052d1aece3984742231b3f846248bda96aa2c996bcae411ae8dee65745e4cb57b35a6735daebc60207d8db4ade67d0996fc0a5a3b9ac98e6513d82d0c97008ecbc7f1aef75ff104668bddae2bf5524e11745e4e1ef3532bb40c8144fe12d910665e5d1c4e619247d88786ebc4f715578ac6010829303267ed631aebabf1d6badcb4e2f710fc3fc4547c4449efa44c705a48bd8c828e049afe4771c231a5cf24e65bfd880cd7497138a9c4639abfb22a93d1c972189c5e5d1dafda6b93b5340f0e682cf64569dd6cfb0b7dc4eddcf0fd3578c4ef7175044e922a76b3c9afe52b8df92eb7a12845525efeec0a6f))
(pk 9 29 0xfa410d5a537341f33e57c7d046cc602bf1778a325c63df118dcdfeb02cfb1c9714fd292e8cfb04a446aadf0dd0c2bcd14ca2aa0a2e98a398dd65cf7b609f68eccf550dc4e055a8cf0b92f5fb7cbb0b95f81668cf4de228aeec8c6b2a57a4d92f162de8d65e2ca4e24382d55e9ceba2f238dc4e218596f679266a0b95fdbf8a4d29b7df5047361851550a3058cc35f80a375d8ab253476df2e886516501495fb9c3731a31f63b10e4b7c451b876bae201630cc924e04973c2a512e89d8451fa037ad705cf5d5969c0315954c73463c2364120ac9ed54da59df44a49c3318865bdbe5bf4e3d5ba692d4cbfb510f298c55d28cba3e94db97398cce8c0a5d1f1fcf2871c3b2198f3e03d32f710c6e08d0c438edf537d25906e731af524375113867af505f51a3b7c837398d9f4b8828c964b98d6a1a89c37593dca2364700c366333a089c37496f95408d28c067e321b3f0453fa3c70408a6154b7398f8a7ad))))
(br 94
(br 125
(pk 5 13 0x45f636d07650b916a1a8436e2c99de972586e1f)
(br 156
(pk 8 28 0x11c5dbb2485a317bbb6e536eb0837de9cbb51627f5e10f1d8b67d363643aa8cfc952197bb34eeb03968c58b50a6c88b7dd957288c0fddc94d955de8f3fc367313c4347662ed3673219af24bfd91760f17742fb49652ae91f27bacda6b479fe5ab75bde5423138c963790c4f46ef695708924f5377f348f1b89c2c8faa97742b74789cbc2f470be852544ca2f4b8a29afa7f2a91f1)
(pk 9 36 0x9a8c5647fa01ade82f19feb775eb54493453eba36aa88e094ddbb5f74f1566447951e2c91cdbf0aacd25426f8dc3ea35950dde923976b4d73fca532cabf2a81524374302a9e436fa589cb292890d51eb76925a64bc46a627a5c11c9769b435449fe3d7917956155b98d6955e2b743e2aa9b7df75facd421b8c64fbb510799a8d6e2ec16d4d8ba78aa66729ba64a506398c9726d92589c37598d9350ecf8a6fb3186ed2df7592e052bbc6bf378bb2f592329b2a84360aae92eb30b0bb7608d0d685d4f5575edd157ad6f23d0b4bef34622705bc64b98ca637a3d322997496b70dd1e271b2697acc1c50b722ea5a781d9788f610c0326b3f17369b5d649aa7c0f759ecdb05e30a8e6ed1b2193788d9e410391ade9290d686d9ac62ec903e27bf88b561553495097564733fde3b726ab89eaf87d2521a9f6accf1cd0eb37e3d8894df4c6b7492aac95f4935a4055ddf16e151cde33fd19a9ad4aad2bf2b99e925a4e2f01f88df13b498d42a7dab0a99e9e172925ae22f5121da5e3ca1a50dd64065ab590f0dbe2f5371652d04e6f634b88627792aa3ade82118fae92ec19bbef)))
(br 90
(br 120
(br 139
(pk 6 25 0x1763155758aacef148a3b64d092638ab77dacfabe4065b94cbcbc6c21b9b4c9cbb0b08a3d28aa81ba2ca51dad3684ea5c40d55456bf67d25652290d1c571bf9e4ddb9773443bd)
(pk 9 38 0xbd1e2a984d17d2522a1c62b4e670959bcabe5146eb41158d8c5949ac6e24119f5b8d39a07019a98d958c66ca0660a1a8ad198c4e67c9b6e2bd55a2311c113b3c27fb9483614d189cedaa072b89f1c62e20543085056e6d4713f3ee342411d90c2c047041df4a4c36a9fe559c6379af64c6263534959b60503327beab9dff71ddb876425b9ff8a7ba1313a6d54466e78da8cf96dead5da1b7deec5baed1bb433abb56ed1594812d28f4bb3b0fdf73fdd6639233f351c9e2b21817bb7975b29495477e79de29439da484c0e9b29acd5f5ea84e3470d8773438a99796148a108da94572ada8173114ad79b16bf609765bde15de48ab503460856bc86a5703b0ac9ad536dd1b978c35492b81d687e19db838a55141992af9dbc6b30d7281346529aadc7c35a0b4c836fc9f6bd598280e47c4ca9b2e79687e0e2dda243f9219eec8e68ae4f038c414678e329dd0f9eba025551c3667a1c6e79e21e4dd88e64767f95487f249430fd05b900cc62b05a38c542f1b289c37bf))
(br 158
(pk 6 29 0x1d160a5eaadd27dd8def15f7369484d6eb329af5368216fdf344eb31b154089f6f3b51b88561a89c8dc6fc3d4d17efb08112fef234d926fac8dce3)
(br 156
(pk 7 25 0xc9b7cd73462b4eed18942ca35a3162a6b26ba5a7fdda24f7246bbfa5590fdd6ca7b038ac62921302aa977e4dfb33e8c44f92862eee9af21a947a3192f246ac5320cdde65cab1c50ae8105764261aaded56fb3e3d9d90c04bcfa5d18b7d538bd1edc492ec8ae8bd48cf8ec05748ab75f9382f592349556f84d6e8901229ac87a1598dc5bc584b2a149562b77151)
(br 174
(pk 8 27 0x5c86dba2d69ccd730ccf1bc82272ba98462d33b3688954a24064b9ec250db05a6bab75fb7d4f937562d67a781b6b854cfa10aaa6c21e5d182d31b4f038e62f28b44b0cd014cf7c3384b58b8f68154d4fb781b9a8e2f1395428b0d9ec6d8bc6f5ba38556f5d7161011da651299f0c330534d2aa3ad30a361dab9a6ef2e0236dc9a0ef19b9874f7117b0945bebf1bc232aafd353c36e22f61289159f012be5562057d8aa76afcb6493c49f2fbf760560713bea7a98777603cd16df8aabb012f6113d9eafb8d9)
(pk 9 33 0x175e94dbeb701460337d29436f80a6fc945bc60b28afc37033794919e1b0482e5735aed9525f42d64dd814ca8ab7c943b7d538156a9e821db3f6e4cb7cf60b9864ff21d8d8f45bced4cafd93c8f46a65718760f34108ec357d038171bf7be6eca2c93944f6b9a71a3ca6b7223ea78118945192564171ebac62828f33b556e1b0b19e37612096a9ab7b2aec353586e8d7f1d691c9c5316a05da82ca4f5fade49bb2ee6ad3e89c37611b0661f63645038bc374935db85e769b5526adf78abb4110c5edd86c26bf4db2a37d9ab7bc6510586fba2785e99e0978b76535aa1562dd375ae4df167c364c19812a65aa92556513c1a64334b2a6a1599d9bf6a31464d6b1beb5243f59a856b6e6f8289e05742dc04237f056b54b55d1795402ae43cd4da3bad420735b0f1)))))
(br 156
(pk 8 27 0xf3259896fd5d54e871a68e9277b3eb325a943dc9ebab3355b80be7344bc39af1a4acf9d925c7ac2a0222a4e1479250d7e614b89abbbe1d935768422aa979de2f188eccf9350c7a9b791599d651ef180a30bd54b7e217f98975adf0976e49a11eeaaeb0d535122f475dca4782ff35d219397edf179546e494970334f0869b7e4d925503fff09ae3ffe8a895b81e2191f13eec9b4dc9ae22338f3e2a962df44b081e071753c3713bdc570393c5e270a86e2623c916b8c4e5d11f8bdcaa960a985efc25153becffe4febc2676d0856de5f93c14553277e612f11ef97423fffc4964950a5cde65179d9a7715b8bd1c4e552e9eeb237b0f7e9)
(pk 8 35 0xa10bbb117e8c0e1fd09fc760222f5a7ad48f348fbef0a8e3cfaf4ff340585699f3be6594d31dfa42a023b618913f7c371392e2f097ab5903c73058b5ec566c52efc4518b77cff6e86e4cda8e32f038b7cacc4bc72fcc5d62726a299409fc71e1433af0fb7b99eb28d5ca385486bf3fa6aef598c543c44bb885fe9cbaac47a8edf77ad017178b09e92bf3f8f5de02b5f638ed5185219de88c6eb313e85bad70e317cd016113fbc9bba2de2aa278b49fd66b8f75571e8b3ff9da3f1be77baa13f89e3b0260cd626f34964de595727ba2c73189bef7599f60a20a85740873eb55a26ab59f0546238e23ca891794995de054311a492c2c2194fdc0f4d2e9aeef20a6a35fa393f880e1dc978d851dc4969aaa80a4637f3)))))
(br 158
(br 106
(br 156
(br 145
(br 94
(pk 6 15 0x47292d0f47c22fe9f6ecbb172036edba5e4daef3e0dcfc996ebfcea6d297b6312d67c5e9b7bb486deafe2b2b1f948c4367acf973cefdf25a65a5361f3785f6f)
(br 166
(pk 5 13 0x17a494a40bea51c095b14d5f43add9fb0ba9af27ff7)
(br 175
(pk 8 25 0x30c38846d6b86d849e35ef776f79e8da2609b166e831873d9f8f77f8ef3d00de525690f9f0e288b086a76e8c545f44b8a7f323c85a7af722d3ffa779df0e39862cd59f7d1ef747c871ea6d9c314996340cdeeca4256c5f573d5c36f7ba95499673fc3d8933e22c6c999fb8e91ba353741cf615c3888af247bfdd50273f33beef8425cf1f7326d18a5a6d235fba054fc3e5e2d0069238b316d77999ffadd6fdd801997117935dda5bdecf9fed5711f5ff3f37c1e79c4bf9df6f)
(pk 9 34 0xcf247a0d03b4db6eadf18a893fe05369061e74f8e65ad2b7815120ff6f79d24916871da77c8aa2bd11daec3fcf3ef92fe0207de7ab78c64ba9b7887d3291a5abf3fe2c462906d1d88eba23676bbcf6ae462419ff10b44366d790b8f6673b7c906df3160314f9096d87f8925fd127b25c36d120c6df244553cdfdd60d91c202e91a897976f7820674abe6fe7bab90fbdb6f8c7e92493f73e05cfadadf2d0f745d6672b8e67f3d90764eb114fda22b2bbe8eaaa757dbdceb3b5da24bc22113d45f32e1f82ea51ee7fb488f595ceb991ccd72dc1f452655d6f279de52992d0f5060bf983e7679c4873bb6900b84aefe1db3625bdf351fcaf3f0d782e52312d1170d6e8be7b3395d762bbfea842873cc7ed2edcf8d8cc8c5354fcb45b9f27bde480e6af55282fe41e9bbd649ecd76967cff8af84fe2f3a1e8f72bf79549967111cec939c46771593d2480cf77d67cf3d56f86de45ed19b))))
(pk 9 32 0x1d689275b86a0787d763b0158a44a22cff5fa6c743661498e4f796579b445620bf95c478e39da098af760cf887bd41728979c57fe2bc728a33b72b06b8515cf7798392509e115cc25f363a27f4a962dbeb5ffbb481a3c92de5f1e4f4b3253f466c37e4fc5e055f99d0e8cdd64f1d4961d22b908ecc24eaa6133a388bdb449b456d1714b82955cbc0afb87f0b9daaea0f89efc3dc035b97945cef2d55dbaa5f0de893c26f240f01798dc9fbbc0dc3e512f06faa7b32eef5bc74dbc8e93c3625c9c960bc9e2517de693f41a8da56fa1ba31124e873fd6f7398652d5259b48c0f3befd32eaf32abf8678ed13dc5fbe139e7d59f188761afe62bb39394b9f3461cf3ca8992ed13ff34b15857a4a22add8f6fcc9244da89fa16912a1c9dd6b14ff15b3e3b021ae76e6c3d339d07990b464a24daed7780916b78ef971afe5be2df0baa1deda24da2b3fedf79114d8dccaeb52a7e6b82e31099ff4cb45f536270dcbc557f06e36e70d))
(br 174
(br 145
(br 133
(pk 4 10 0x1fc6f6352532fa029d3eda4837e1f)
(br 199
(pk 9 29 0xf7f24f270da5a6222d0b47cc3d8aaa246f0eda06139cc1f43f9948cf0fd87a8cffa5992e219e588e61f3a106cc3c64922b09d246739a09d748ac3764ca74b2b5c4976bceab28cdbc45ff25a679067bbebaadf1c40c6792b2894b4cda43c10fb89a31c798778aa5f477b440cada70fd39fd43e398d7b2ebf529ae6d1a7ebe43b15a91b58d35e89528e658b4483c49709d6856ed752d33cd79492ed18be1dfd07df505a4e1a246cf30dc73ec647906b44e1f98bc04a36e249bf35eea6d3a5bc046adb1b1da3289221381d12cad21b6e86a139bcf7c24581a75921b43ac919391d8fffadd3a83549e6589e6b50444fb1c799399df7688893c765afbb13af91664f1074b9efb87ee2f26bc0be732fe41491d2abcbe875e54a6d4fc6c767f35c9e2d1f7e44e2d8c8ec734499cd7f9919b792e17)
(br 89
(pk 7 21 0x316e2679aeafa2445b3e1d978e92e0d1d6452717b89b41a01f90ec64b20d439b4ac01ac9b4ce5a2b550da5ff4e275aa91186ea227fadecfafc0f09cff464abbafe2ff7489444b5b15bcf7115f69e02bac715f0d339af0d4da8ca3876575afa8715afc44210fd54878923f1f3)
(pk 9 25 0x9b8c6c39c85cbffa6ad21c9d8fb0f9bc740534cc33dc7d986cf9b436ffe6bd13e676f100be6fe0ec9e1a95c0a6b9b554f24e45fd10ebf90e0d7daf81f551b1784f126bc893fc97138a4c6455220db36235f5f5a0d25d8436d136bac56b8a3ccb5ce22ebe6d0d5da2b68b48bc97f2790d9f62f32e21fa1159f88fbb12235e627759fcd7aa9248e9ce28aad10f9715b4d7b8c71eeb442554fcf3769bd7e1ba521c7c1e1ee82737b8679f2e0dc7081d29e7e548878be1a6e9950efb4a760dd91e7acfb612be6717fd59410d3223b465b430c465876dc5f3ec4467d28fb8ea4abe22f22fb6ca7e917c3e8e3efc95c8db4f6919b20bc9c44ec82551d6d232f338660c82bff95cfb0fcd48b0764e5e9d0e88b1b1e2422ca4b4fbabf10148a520d597680f7f827f3d899fffe570ec971738ed12fe7999ca476a7c36222f2a8acda82a568822cd33a8ed7cc9b10ec727f1f7c4e29ba9e8f6f))))
(br 120
(pk 7 25 0x2499edb3fc0f05bc9840b5f2793924eda22282088fadb5519ce83b27207d482755787017483d9240cff99ed205ab8fffa3a2b4143b86417d1b1975b655111a657492be1633faa1d18687b35dab82da8e89)
(pk 9 32 0x1fb2dd7dcd72cdb61db8e25ce46d071574f11eda57e99ae4e1966be36b382d192ec8befbadb00cb519baec99c16cf906afb49c392ea1b1d7d028ec4e3fdaa7b81cd9c456dd902fda757688e533cb49792fa2de3304991849e326b81405d47a7f8ed29851ddf851dd5f81c0ad2b6cae066576113f55501427693b7d3919c5524b3d92db70c998269222d0b35d5cba8ef1014eab4aeaf2831c07417686aaf8ed7ed23d25df455c2bd3abdc75196d2f03e5eca8e1b1d03e248c8e532b77f0bf5523324d55131bd48c8ab1cde753b1256913b5198269f0904a578a37a4c651dee36ba8a2aadd1d9c9d7c86fd24b97b440f8706f12fb2eabc51da40fbeed1e2fb3f81daa9247677543be89d191265112cfc40352a3bc97beabfbe13a3a487c76b26d4488bab2a781720652c203c33e6d9129d6ff2d8c88b00c9c565b6ebca13db84e76d23da4fd03f242c9e6358554758c88b45f5b6895bb4913b5d6fadaf26961139d30d7c276145f3693de4aad3045b93bc8ea250eea078d858b4a30ef7c557f0d)))
(br 180
(pk 9 33 0x1abe40d67688146bd2c0426f243d1d2aad1afb257d34cb84e4456671d82bc6bf57c5883361288024e2c434d79783b7f8349e67449d268d97e03cd5504eed0d5b944715e32795445355c014d03734f49c5e9281a743d075a06b086c0e0be70365b37c85fa24d0c52d768064f0d8a24e7aebc059fb25908bc98445bca4df8a63257271554492743b020bd383b5fc933c73c649c37b905b243515bcb4534bd657eafa240ec21b8e138031d87ad35a25aa63e14da21f15c757d196d11c0eb0502f6d697b3edd0f744455f5229d384ea2117343b6363e0113a98b478626e17ea444165502a46a538fbdbf2b21f92f1a226682ca404c5f105b947b8ed54927bcd20ced40c6bf9692897a5384f7ba99af1efce79e2d139e3209e3364534d18a59c829b3a7a3b887da262d188c40c4e4d8ece4ffac1353d9a76c923a7f0f99caaf6d0e6d0d68e1076a6324fd1961e24bf300638e4fe3b635a700e15fa5f6927fe64b30a79033dc6e344ce94e40da41abf27c90335f8dcf73f94c964fc1b349ff10f6c97ecf80a3df)
(br 186
(br 120
(pk 7 20 0xf9578c4a2a5f9f86e08e692d538b0c77592d7a29fa23aabe86c8338693344fd851cf646d5e39f2be05c8ef4f334bdc2398c4821f6b842fb20fdc1f0b490d73aa434bd490c52c558e39a259c08b994d5e2c11c8356d8ed12877d02c640f81434c5be8ce8c76228e89464fe4e139ae37)
(pk 9 29 0x11b098b33a48bcf75fa380bcd2307de5d34a4e9b83e0bb860fb165ff3b4aec92bb3b6162f78217b3a27888ec9352c9a477a4d873f815b5c6bafe68d70b907899c7422ef45746b29243a78f834f6cda33a31eed58e4b17a981f2b61020f5ae0b3382eed5bca4f6b22292620a54dc576bf20979af1f4d338ea491d5d2f94bd64b5eac9ef8d14576313b66a4bee36a670b481c761b3dfe8a6feaa01344acf622d57d5ea1d663211045aa7b00dd6671d1f499a35ebe498e06988742d7e8c9fc8c972701afa3985ecf57ccefbb547670c36271d595bc9e3e0b4481b2519259ee463708929693faed8d133db6c5aee717c14d26b3a5f67c1a7bbe92d7ab21b88e67011b92d9f7d5e8351ef85382473dc6a7b3ec0e3a0be33474161302842ae874672483123d2f0bcaace3dfe9352d64bbbd0bf49f4ec0b8d9fc03cd270dc37e0a647b34960b1d57da462e73386e1b3f868d711d54bcce0b2586eb24bb7d244ee7f18d77d5ea307fed0db10ade0b18c11a6f1a1df4ce530dc6d551383408451ff889e0c64e74f39))
(pk 9 31 0x5549107cc0d5346ed5d86c0532299d9e77a29c74bebf6bb482ab494a4bee41b5cfb86fb605edb68a1d123b25a5f9f81b9f0670d2be8fcdd64b59472707c6e01df24a5c825e81b051fcd6497341e8d76898b05d9416aa3b0456eb338ab2536bd472292d12e384410d9f94a3a6beed7035141f3b33c7262d84961bbb4976fb56e237a2404f773aca78bb2f7c91c35463b5503abed2010b006f534344cc13169be64fd2e1b817339c408377c0d5e305a789e0be21fb2010342f3e1bb34a60b1bde61ba780bbd0dc2da2388a082e3b1bd6585353f55294d92d244ec6a24976f842b23b410294b56b79187c55393b54ce1a24976f89d3d7a1bfd37d249741068140d02f21b8561441bb5d549af7798e0d1d6d0bb6d55bd691b4ed125e1a4344fe719)))))
(br 102
(br 82
(pk 8 28 0x765ef1baaa92c1da5cfdbe021b9d4e376d28c6727e96a61794c2ceb193aaec7682b76faf4464d3bb7b8ffdda172eab7e2d217a8935fc367123bdd259c0725aec9c636089caaed1d9f6bd5d8121d25a5190d8ece3139fc2c3ff3ed3ceaa601462acfcbb0d82d3f5b84f191bad1549b0474a60da30d03e2f288ed3f31b768919e7f0d015a368ec048fb49e274643726effd0099c5e0d9b1692d34a6950dbe89c9b2f1f56a4a6dba6d65178082c34761ba5c7f074eef4627ba5536922d41e22aa99c52c5525f8c3b2f13c9604469724918342d660592e320b48e0f13693d2af180accfb16c65ab2599df4762706dd86e17)
(br 90
(pk 8 25 0x16dc320badc36c7f556264daf9a2d2f34dc7fe7c37974fcfb0dcef751ff919aef2eb7a7e05df6e0321aec3417094fb10bee3ff087cbfaed858914ed21c193b2dd4dc44d5bbe03887cc59ac5443eaaadcec3738cef464e1a4978e8b45b236694c8c9bbe8e4b94640876edea1df98280dbbc36329a53236fa3b8ba95f9c5543224b5569af4a8e1282e726433493c5bfce4d6ad194b93b05ce70b03518aa0bf33563b3ffbb11aeeccbb178d79aac40ab77d9b)
(pk 9 29 0x7d691fde5cab9a05db51227f50596e8dc4fa71efe725a6ac82dcee2ea4d759c3474d59d244ed286597af79ab15e9e646b27f73f7ab8abbb0455653432ac42aa4a69ffaf56287ef5e8dbceca8947868555925af44f34f718ba9d8e2ab15735251d95666c02daf360d13cfc10a48ecae274dbdc084debfbc1a5580914410d015336a2483c53f4da5c7f068695a750eed338ecae77f5b443515aec1b3404366d1ee162206fd3be54a68e931911c3aebd3530cfe67476aa490cf792eb73bf4947888c35e31d8f702499fad10789b53dab1bc9a534a88c34766d5999daeebbe476f8b632faea371c5de73f530645c8b4eceb5cb4802b5444b4b935de1bd78de895d9190378f492a815d9d7065123a814177b955de579a2d4b3aaed7a270dcce8905bbe546f15d4cef5122b49de760d08cf1111d477d38dd568055c761086b9ce8bef2994729de9759b76190eda29245738ffccf75692890c8dcb74b8357689037559b59b5c3b6d2f)))
(br 90
(br 116
(pk 9 26 0x2f5beceaf88b56479b2319cf4b78854f87ed594c13cf38b3955048c835968b56ed92236788cd55c46b1a3a7b4144a6dab5ea3c8fe867ac96a5557bc550d059de7d553b1f63d99c40875de9b5986c42137388a55f51e323bcdd465af3df73bd35557e7657464ce77833e25e9f51a082cc58abde8c95cce428fe643a482e67af50416460de8c17e647df26ad46444aebf01cf8175af3759ff6c55f5ea328259f334ff1d778099ffab323c2c44aa59a33cf8e05d5c9cf3c1abf1b816293d1ff6f8ed9f5fad1c5dad8b5d9f464095e2b3c42fa474111270dc5a0b68869c5e4458e8f4555709ec90efa2671928f345f923555deb52e43f6a8331577416cfc792e41984fee1345c82df4cfe76ad7a02d05f79deda9f2933dab5eb0942d829a0d0ddab5eb5cd371ff84c5ecd050664d0bb69f41a67acaf4055536ca91cffbeabe0d6fa0984a0bb3e926f59a6c4d15a1dbf1c3726935f43d00cc735e271daa9ce2705cab4f8aa1ff791edfe259a906f7fe789bbb6f2f)
(br 96
(pk 9 28 0x8919ebf1bbcf13feb67be0b94b562dbd05bebcc6d551ceaaa623273ee7ce75fbcf0df08bdbfb21b119d8555375bab08f427822b116896bcf590ad0417114667a4affbc273bc5759bf92bd2ab45e4270757c56cfbe9f57e27042d786d9f7e796a6be62493c784ea61baaa7636498715609def3c1bb78e2d15bca3a1c55fa13038ef38b3e7f16fcd11e6b8be8086d7a0b411e7cd556adf79b02eeba9f6ebd934fcce6d0fd3504e0b9b4fb0ddba09bb7a46a62bc38aaea82f3ca05cffc4ffcecc779ba4efa69ba247fe76b33387637343ab216fdeaab21b1d5996279c929750159c53af8a3da1dc115d3c35976af518666e8dc5510beb260b1494d6f68f7c78bd3e938286e92821b59c22dcc9b862161495e7acee816215ba6a0df6bcf0bb1a6e9bd6fcf835e5245f53449d7f5037bb6f41ef67d66770c8766d0dd059f6ad7a9a231b133bc36996e4da3a0b410dc8d1ef3f9c295567ca61b3684d84374102375051eaa1bb5602e7239b3abadab7382eb30dd04a58f4da6bcfdf0d)
(br 120
(pk 8 26 0x25c80534c8744ec17051b652d5a32459d4cf5333e3f1561c050ff7406735bd2de6c21344ee099f3a75d98c36e00cb72994130c74553ff67d5c3b1b384bf70f5356894a4859e78332de6c36b11a9a99fb3465f76d30d0338e41e279f7e0330ec2e4e7b3d29108761736bcaccff836d9d0ed1159dfd605c8be836c76aa479bf3c49dd59abe0ba32829b3a6146cf3f884e04593e9d7feb6c83149d59a6fcf3d99d5f7915a095435bf168ed9f5996f361b3bcae4e8caf5057e80c958805f3fcb83323d99140eda67b7f79a0fd3637)
(br 135
(pk 5 20 0x758f5cf27cf412b9ed7aef75986f3d651903daab40add66460701d55859f)
(pk 9 31 0xb249232764e3a1a465ff3165bb399772c21789f53b66877eafc3aeb4d16e4f259413b36e4ac578cb6fda3e79e7a48a52f066dcf504c08edf46e4d04d6efbca6c9202a6947a81ed53a89925b71fe2d32fe65e38e374760deadabd3ac3b9ab728b0abed17d15bc889da9a74b7bc2d3b8201a77d56e162fd69657fd518492778d9f18acfcf0d55f15b45197686e0d12547088be9b41370de1db82984330d28b64c2713368d379ebf6aa8a64ff0363d34bc3b36820ae5e374113bbd3638b30d460be716e4ee74aa6cda8e3aad67d36d146c195300ad503de4744eb7010999ca6c2dcb9e7e45470ef5a71b1b6e09f51d5ea493fb214edd73c73dbe9daa06a2a3adeeb414386e02a29b3cf15dda5ac31cb2cf00c15ea6c28f9e26479391c448bf4c295c04174d42604688868279287155d25d4fb84f7ce30f9e273fd7a4fd69129ce4451cad522a0dbade5f968af1e762bb0b57bcfaa65e09c35650ec69ed7fe7f8777a9b18bc2828e1a968ae6aa81c30baa6a2532bd36b72468664a7394f0a07439d77476739d3742e9b14f3e8cade1a8e1daa9a2ea37011b)))))
(br 116
(pk 4 14 0x357dcd137117a241646caef6eafd669b)
(br 178
(pk 5 12 0x1aed7accda71cc5bea481d65bf2a6eaccbc1be68686e4689)
(pk 9 36 0xa6df2ab892e9e2a84fe79d79783784c3a55f272f68bcb73d2a1ee9ccecadc92d9f6143706f5e30b8e6bc6ca26eb7997b43c3d888b1d67c3703c1b253fc0d1b1da6dfea4def0256067af35d35eaa59af3d05f5deed0586edf4f036e34cc48ea61929b5c6897793c769adedf511c68c3dcaeaa9a46820b6108387af4fe217b266f826efb038c4c364f89e3432923a46cfa4adf711db64fabcbbdd6f26897cf8d9e79da71e9f8e2b7a3c0ff3c25fcf1b0dc0a7d4f38e93cf2f4fc4fc27df89401c1ab22afcf173db6688b30a5c8ddee26182688dcfa624d77eff5e9fbf8070693a38e81a36fa82c2b7c1644f7b881aff195a12efe25d4453754f0b91fc2c0e8cb8954f70d9c64b3783ed2c4bf3df669f4d376b7cda4d1eff5e338a5a4aa82c6d79e514925a24ff2f0b1379c52e8238c6e1b4e3ebc349a57112b8cc4163d7d991a7e368fa4b494f613f92eb7cd23410dcea9adf41232d7d0d2697f894ea0d78940f3fc369f85cb08df9433f34d33b4c25e117a7ea638ad0db0984a69e9f82e6ce640c21a4e1b82d95c7a8378e99718966f7d4936a0c644c49779e7f1266329fb0ad0dca62fbf))))))
(br 106
(br 170
(br 156
(br 153
(pk 8 26 0xd5316faf6c3f34f69e5fc8ee1bacc2e8b870a8d87b01beb4e22152286d6f6edd82b25192e285c7f3b08bbd5c35e4b09fefe69aaceea02269ecd3bb71c927b2d9f9bb1908b751facddca77ca726bfe698908a5f2b9ff7580b2ef8442e36b9d25dff492119a8ee1f10893639ff1d83f7f0dbea597ea2186ae223b01289d67e133ca5854eb94e5be320b8d773b57e9369f26f786e5e2fe6927486d29c923bf49bced5752581736ac578cce2b68825e4074e7fc4bbb28a3)
(br 161
(pk 5 16 0x6122a65e64f25c1a7f11297ab4a4afcdf461b24ae88d4ba7)
(pk 9 32 0x19f2bdc5eb1529cff9de5a7a653140ea532bcf4bc91de61fc99180cfbc9ab5dba9964d6287d9f17f8a3268cec7b988c1947ca3f01dbe1fb891bd83d1d9833bf95e4f6047ff3925be46fe798f7ca36babb1592ed3a7e3a7d0d584a53c8db55eec28dafaf61efe9adbf126364a3ff481cd2ae5b65e796eadecf9f46eecdc5888c5f971f1ecc9e177bacc3a4b79f92dbe1fd106d0ec28903ae295dfc005fdc5bdbb462ebd4fb3eef3fa7fc48e1f0d46348b0db1146c5a1b61ab0ccba6ebf3f9f673c8e999f93cff225ac5a7a6e30f4813d6688255c1b6ea7e97d6e8e3d6aa5a6573fb4a73cd61b656328458daefe845839970aa727e624765c3f3feeb3c84b49acebbf2b9fdc306d17cff69039fcece9f47bcfc0f689f6d2b7b542a65870b1653ef4581e4bcf8227b3ec6d14ae6b08e3623f66a04be9d06c623ad27635efcd3765d9cff47c22bdc1cd15defa31a4d276bf1ee8a8c22df9d6351967c691d461f85cadb3d95d1967d8d2efdcca3e1ef57588e2f8acb4ca70d190a87f89ce5b76713dc0652a253c3710db6c53f698e1dc2228ebf93f4d5321f438e9757e3b7fc99a045b863d979d6892edc884ce0bb605a5e35bb7c44caba8cd0e7fcae1a51)))
(br 153
(br 145
(pk 9 31 0x5d9fc87115c52357c561cfd5d8d8ed7e1cf117b6a558d0fc22bc9fef50479432d7bb1e6ef2a1cf622fa273583375e9ab5c2a893fd197ff693ff38d3ba2d1dda865953c745601a0869fd1b037ce7f2b9e6f4f28a65ffe279dc21c254f1b745b2aedfffc509fceebc5c83e468ea620ba6e7c323465c4965ebfe34ffebd0b4dda5373fc037b65ef8a4f5ab1a72b7ad1fe151953cbd0f9cbc509872caebca661b4a6b8d0c31f27f389e278de15a1d16c3278fbaf3a32a7b1bf75bc6fbe9189c76b45ca5381723c3a7c1537e4c0924ad20761270a82e0df69b5a22b3c9d6513efc3bc476927921c6d18765e2d821fc9dafd4bf1847faa64fe893a9d8c58fc4ffb8372a4b710efecfc1da7fe5f45e3ae28e223ca31e53d934324edd0f9fc6990f3f5aa3806823a2b08b6efd1b1ff6f1fda40e1aa0a32922b1d1c96bee3406e1c4fd223e7089e79393785f7e11df8758d465ceb78847168cc120188bad5f3ec8c6d045e8e576fb491f097e6f71ca73bc5b2ad4422b033fab791427bf2f47c87c69f4568cb1ad17588bc93f272ba381c35b6ceb12769bc5ee2c3ef)
(pk 9 32 0xb3cf53cddbcd87ac1735d29cffb568230f45d4df0227e97de26fbf80edf7d176452503bcc6f0103d04ae3ec28cccbb4c72ed18ec76a34765870df02f3613fa334be571da95a46f7dc9ed71e7a3ab4a775130af1d2fb48e1c1926f81e8efa1379b5679c943f5e798dd4f79b56afa32927f37fe86ff7473db4944b75dee75aaf4612f98fa1cea766e51a53cfc3af3bcd1cc6ca77de2965f8f672a227108261cb9c167fb2c388a47fa6705bc9973c6df779aeb46b8486990a24751f32edcf35cff6e532223feed196533a3c3ea872c68d43cea8061a8ac1ffa9fb3db9e67359d46fe6470586e67529978cc61e9356fc61b73cecf3779f75a7d779d22343b6a0f911a958e2dd21dea1dca70586f24497d6184cda30fc86e6f39cda87228de4db6910baf3fcea260e73ba8de070b4de5d7abf53e5e987e69fa5978035e81dbd1f1399716a234354f6eade2bb2cfc9ab543c313e4da45ead237d3922e472a2643e6d6359e2f30c8d2a8c9ae3913fdc7d4fe70ff6a968fc727dade4f2065769237dcd3ce10b5fa839f246fb29ce7797070cb8a6eb433197bd7503a538e44c3a6bb5756a61b))
(br 161
(pk 7 25 0xdf07d7a7257de6bb3f8083e2f6797b3f46584340d472211efe8984442da4f34fdce0251614b3dc2779b9d86b504b1a94e312b84d4f9ae7d8dec29fbcd7e79e92f3f9be8cf7ea0b44c41b7ea0b1096ece3e024b02e325bb445be7f0708bba50e513dcc5a5f5a8ed1df46c07c42226d058db0affc340685c122a5f3fe575a8ecb51d7e3d7d694f0b51bea97)
(br 163
(br 174
(pk 8 29 0x9a57d18d33586c68363e2f1861a637260188d9e22e13b409f247d5764d7b857c6da46c9e370eeb09417c3d899a44a0b01a5b34e99c09f3187247d810250f195a83e892961cbc0d79bb026fc04f945f00cce0b0106e11eed67973bd384f6149073a78be0b0be2f0e43dda73c36b77521c34770430a367fa48ebc595dba01b55daff4e97249241bd5e40212824f006ba2edb96f4a2ea32fd0e973ddec3aa51d96eba4f048f7d787434f76145f25fe878aea8297d9f0b968b2796915f56a3fd1ccb9693c1eb7034e8d98b26e9798de22ab88ad2f73d96f4bb733f21c04a870d5daf5a4365aa545c0dc24b83e4ba7806d4094622df873044bc751)
(pk 9 26 0x73868e86c76172b50bd86c2b7adc9e3e5ba892c441f5d0bb06b9ca28d6e670b91f4656f2593d6a7201531a7faf707cde2486cfc1c86858870d21eb903c448782b781aba99278c4163d1d35b0afde2ad4ff9316e1270c29a7e127f2d4604bd8b4062f2de0bac47242d0d490352586ba05fdd1223e606f26893c6b45b2a4fe1906d441f1b68b95cfb3583b4501fe8b2d619c98e8dafcfb2bcd27fe64fc22cfcea990e3aebdb130ca253fb8a6b78ed29c5b3fd2758fbc3cd41491d9680bdcc9854e4dd07c61c48ec120d78b1d6e84f2606ca76907e7ea7cbc068fc36cdd7b8c4fb5f8c56e2d29c0d231f178e4de27e4d1b339f0c5a6c6b72d24fda46f2f1d94df71c873173edae4d298e4ae9fb540f5bcfb3fde36e2c0d3394584f6571c94c7c872f5ff3f506c753f3aad29ba9f5eb56fa97))
(pk 9 33 0x2b8ca362f6eadd0e5d3f944f67bf794a44ef6d03675c4263e3de39040934de71f326dd94a760d29f956ac1b5b84f068ed76afb686d81da2fa3a61652b8dd611b7946d17ce9f66b1bc108eb5639f6f7273efca5328d8340e8c760d8ece7bcff344665de903c700c0961c8fbe04a956286dabed5adde4030fc6deb68ae802daa6075e2a5cbbcda068a98b4765d1f981af148efb345601abe4d3abf3dd7679eb6f87ef67d511f46ccf8ae9fa94c5fd3dca2ed1db568cfbd653799fdbebf0fc88fa1adf5fb4ad5324b93c1b5b9ff1c8368a3b63576bf116be2b25d84033fcd0fda28cbade5682704012f7aee69ee2247fa82f32fbd1191c36eb69c5e3a4552a24f736fd4d8c5f76fb8b38b41a2f1e99c8c9d08c74ceb5e45ff51df71bd2c3f896ba2f691ea2fa260897c4397ba2e17f902a1a9eb56a8f73a4bb7c5657d1858113fd0eba0d3b4bda23b059c4ef7c975)))))
(br 174
(br 164
(br 145
(br 53
(pk 8 23 0x110b81475181fcbda9fac9b42a522b0423a361168fc9f4759c23f36b6f94b0e4fc3a866d7f0459d112f273ca52ad8a95e623d668867eb68db645f3aed35e3ed2b481daadf46798c3fa0a79522951c3836dd4b8d539ad4a5fc398fe38ce6d758ad64dded295d036743afe2f8c8dd019e4d160fb3b74f7c26ea1c6c723a3fcd78686b37b3ef32e8ee9024035299e9943bb4a42a4583ea58e3b7496a327)
(br 79
(pk 8 21 0x29467e891c47f467bed29f4de5439d7cfb39e344f778bf4d18e78ada1540c25e3b5e3624e4bb452a220d1f873ed153910b8f161c44e1fa1fe51563276a394b32f3688ec1aa455177e87333abe228cfef2439495f4354eed23417d125d275a0fc1745dee435b8ed7e1b17824bab4a594aa6d33da22b110e7ebb6c985a557b4b9ea42be4c5ae28ac0de9612234f9a9da28b8aa2ffa4390d176ebee509cdaba0d887e6c8271b2ebf809b2ce09c37e4a5231c07439d8aaca5b645f4fe890deb)
(br 209
(pk 8 22 0x7d1bcb9e4199e52973d48a4e61f823e68c89c570e0e695d6f70167e20c7d37466b90d6a1f46729da1fb391c8c70feb3e8c90fc50a53f65d21a87d7edd1164df4faab84bf4b9e28e5d764d2390d154eb0d7d233b2fdda76a35a4fd857e390e5e5c1a8cb0caa5aca156f8ab323b3dce9a5f5948c1fbe969cd1d7464ca4d792ea9c7daae14732fd6923b69f624b4ed0ab2a65353ead4679230d2248f2a47464cfd3741290ef72d07c55191a8da65d193a1380527111d68e1431b)
(pk 8 25 0xfbcc335c545f3ca199c33cd71bda7624ed13c958f7fa07c334612ef2fbb11f68be1f91e579c73c59f67476799e7320a1bde719074df28f95cbcf63931aef161f3dc9e91a3585f742e8db612b81e8e451f552be8c4e06da57260a37c6d9d60c92ad665613ddba8e3a3b35815f613ae29068e1b5296b54d67db7d49b1d2177ccd4d58cad4c2173c154f9ef0c23472e782e08b23c395c6fde18f8e8db6c4327e2cf32a5d1b65232fabe68c9e77cfb5a92aed1d36ee9ccca3cf97ed63455f36909561a946db2a39f67312bbc3465eeb5391ab32033ed1f6e9ee4f07ef019678176b9e6d664c6f1e1b7c0f8d8a91ce637861a46f299406437a93cca82bddf14ed8c932156f9ad0c8ed2a9ae93b4156b3f04f0ff68cf8d290da54c6ad2715be91bc55ad911))))
(pk 8 26 0x14a44109104aca3de908a880ed31d126d0d46df20a7cf55a4f719cfad1553ee53ec78c86aba155d719346384827a5b714afa2deb4700d55e4b7452b3c9ef5f0ddfaaa8ca1c3f05816451cda89267af084e1a84fe4030787f79c74f1d76a27bec6f4b94a2f3a0ac13b3f9aea3232eb2979278b59daa4e467445632aafd1f25da414f5cae4cfa75a9345b2adc3641bc93d85144f34aa8fc5b5f21e24576d0334d51984da019ae1b5b93c2af58e6cb8548c95b443f76abe46cf3ccf3673a3cc121f9b4d778aaa0b3864babe4186da244341597dfabe227b0498697c426b67fada40f232b4a2ed011d9fc36272305fabf58422469e3a863fa383474f7df))
(br 133
(pk 6 16 0x7bdbdfc9759690db924bc87faad5767539048b45d3d758cfa483793d9a51a38e78834162f1d)
(br 143
(br 159
(pk 8 26 0x448d6a27691bd4ff9bacd79b54a27f8a07fe7ab1763fc45af3523ccf6524548d6b9e63ef144ed27ff3c7b15768764addd9356b2f71b48a46fa574327bb8e538cbe5285e7bd10162eca5ddc5738e4b9e0fad3cfb50c83f5c82e5b4f341e2432fe40cbdc4cf5a2eae4b9e76f99bc992ee9f3dcfb1bd3573f9e529ce3eb54c994deae6c98d6579bcf15f8adeae4da799bdcfa47b28b0d44c9c50db3da2edd15febdccf739fe3dce564b8afafeae46a9c53bf163203d94995715810e288844841aa2b290f2f919fc040f1b042446914394f879eb8754e619ae27d8a2e1aa08143f78a118c835ca75fd238cc1b033516a4b79494a361fbc534e514978571a26d8a7e85ccbe0fdc42b1f2db25bc2b8cbfcd)
(br 123
(pk 6 20 0x4ff3e39154a397987d64a48f040f00c1a2b0ae1de43766bcc702533c7a520794b043e44f16d4fe0b)
(pk 9 26 0x1efe5643b01ad43e891156ab922fa25fe6be834379da94ee6512ed0fc91ee0e0509b6ff597f1fd68fa5af73fc101e351fc3b5a1a3dc4e67769692668b43502a4b3f05ce0dd209e6d72490b3ac3e6a9efe2c78c82d930e47521db3be834f6d70ec73590e6f71fed4c6a67482445827b068fc2ccdd259929cf3dbe87c1a529e294128cccf6c5a5e51d9f9a827fcf6fa0d4630cf6692d8c9d725948cc11efc80a475afa3999ea4530e00f93190d26a3a311837262a79a8eeb00c1a3ff303ef156f67e0bc99c16951c8715f5a22b76948a5a2396adda67eb232819b215e7c8cc12d926d3ada504f638bc55c9ae15169ef1c8f93239bc3f23bb0cff44255901c9a1c552b2d1a5056e59f23207ddc92699c7d9395facf3f2465ec6ac66389b25e51dee4ca49af0d52d35bc929aae8e4d89739ac7be4d6748931979a2fa24d22b7d64c0335c2b760d2d3d87a3fca46493e2973daa2c52a6ba6bac6bad226d16d9ae9a96b287c57b7926b3fbc9067be210734d6e2619dba4f6b27dca4dcf9771d1f9e18644a678b13d8f45632b3f26db0681ed55727d674131ab632f20182c9e1f9181)))
(br 173
(br 159
(pk 8 26 0x95b91ed9cf640cf76d903f3cb5da7167817ac02e37a9d4e9d633283251646ae68d91e602789dbc6ac87ba752bcba0a333381477e8b5043dd5c73f5e63a5b6b27b293d28cbe5b63a1d090288cdb69a814453f293db7033338e9d9d6f31c854b43f1d3afa938d6b7a0e93887e8cc8a3d13b4e13c5048136dda98520e9758e98bbf056ae0fda9acbb35fe6678cf7993beb4965da0bbe87e023b4331a8cd044e1ef59efa83e78b96db07f083e435a0f7487cb504c583fd63979f12f)
(br 163
(pk 9 23 0x22fb3f686bfca47a025af8ff67cf7678c81b1246b51e61bd4f30796d8347e799d0e52e2280985054491288bc22321b6e6130db6b4b52da519e7fa1c8d765afe16bad147576b5bf168341dc3d6b52352acafdac7f9af481c916c3296eb26006b5fd1725cb5466c8740ea501709ae4bf50de1a1c94b32eb066f16dd1f2941753e1cf699c2acfa33ac39121fef2f0e6b4483ea414fe3a7630c9944d910969f6a9ca5ee79f3f1849992808df30f85b0e76d50ebf82b0b7e029e60561b744967e7606ab8f77f8eb7bd93cc0b843ba9d12112c4b1a22c1a497eecfc392a4b8ceaf9af5a62c0319cf4b2723afe014a5871f4fcaec21d7f6eacdfa284544bc5adb45cc31dad49e39a51871a99279e87622e1cb2ff296fc79f53a1e2f89ad28f50e8c7f95c399482f990e7fcff4cd)
(pk 8 35 0x9a6705da2b75d9ef8bce6856ce7f8cf65e2b72ca1eeb6c740789c8856ecfb4512051daec833d8b376f31bdd4045745c17751cbcd2a05eb1e76d9d1fedd3b02e863dc497c647dd6e7be20b8fc6545ddad23922cd28906d15d81512b23b78c459ee943aeb57db93d906d165028ec5ebbbf1343b7f9d592c9caa778c45767b7f0b3346dad19c759404f605615ac031fc7a5ad73af4fcd74f05e05d3b288674f75b8ecfea50b16d90ce82e7b4b85e8cbc67f279065aeb528f5c6085e0bf488b768b8e4fe8221818c8066b87e4b93da2a52d79f0e1e829e323907eeb40d6e0b5d8d3f54b9e6766c624eb67969e7fd410d12a6bcf73cc22cf748ec22ce877eac88cd715da3)))
(br 179
(br 136
(pk 5 18 0x1bb8534eb7f116f1675f19e6fcb48e033fc619b5f2683be939b472e267)
(pk 9 36 0x9cd2eb08ca193a954e34f6e88cf35d2fafc245a04a33a4e619745f5384d27613bcce7917c34ed8e06997471db45a67e1fe879668b4862f5da39060289e20c3299ab443dd027ac36bb44a38d40313f0d30c86b75f8bc6e41a97d86f16b5d2dd34b5a3a73de3038037b1e4bd17dbaa406cd3b26e8b286ae3d41eeeb38c68d86ae71c81437bdde644a04a89038247679da81bd3bce666944f602278c919570c38cea87f5b9ee57698ce135827438e0d00c1727fd06c0d35adcff2d45f5f845f9a9405246a945c2aeaf204a8be793fe3d1c5a94f35a41a2e79f693de2c72734fe6936324e96985b190481ebf27a65fc1bd175b74057b06ced94dde25147af8059a2f57cce8bafc04175d87a4df1568eca27b7504a39587a10d9740c9a2a513dbc87ace7b9dbd4568c4332eda2dfe834c590c1dbe3d63dc36f3464fa7675828ff9977597142e67a93b51836052df0ab913a7ed53f9ac53e63b05c6d876fb5381ac3d41f9962f9963265c2429056701c3b72f82dc6bf8afe6f160a0d70a1f06b7ee234c2a2341a516136dfd492fcfcf76961817316db349a7d52057579e446b48a7094a0e155d806031c1168ee9b815baa234869b4c59ff5b8ec4ef6750b55))
(br 145
(pk 8 25 0x20873e4b62fb3e45fd265c3e1b1c59af37549ee0bad4970df922fa54095d4f5048be37b2f84109ff0c49d4575b7d67939093096ab4073b0afe748cbdf8d78d8e669ee29db051712e50517d17875a8e652bfafa181bf2197c68dedd76d7d1986dc9cf3c6a792f71110b71a07a0bb52a6d751bc3efbb2addc5714ff0d5a22319021d2d896bac7fb51e61c7dba21fc9c9390f1934bfcaf9780b6ed171110d59c5641fa1e82b1b41870367ad179c26b0e774ae7f1d984f3a6fc82611b5ab72dc1cb72f34968ecfe43117cf709381fc2ce1cb4b743e8c411fb48cffb95dda61f1436391a9714ce6b613ffd55)
(pk 8 27 0x15cbccbad435e21f795bcf621553fc13c9ec5717c3d951855472160f4bfac4530d7c9ceb0f60f510c6938b2eea213d81c0554feafc11542c39b7139bc3d7945f04b3e41abe271efd6b71cdb602d0c4eff00ceb6702d8c9ee29be93d0bed43f08bc40303c104b5641395501cecd28621d7c83759fc884c8bce2a38d46697c420535ad47b80e100d71554fe2775b57e83dd57e8063b0ab19438069903c7367d6e7b8ec12212202bf3f9687eeb20cea4327f3c19f7381faf5a5486fa5ad5275ba5c3620f1697ddda950da94768ccff9066757c8627464f)))))))
(br 156
(pk 8 30 0x188fa779c3f158889ca53f0cf3f3fbeeb6df51dc40abbfad7fb68ee289635e5ca5955c82b9f989f64fc817c4dcc99323f44854fb2994e745f91f3f4a030a532763219f8a194fa7e2c4179a9942102e4d320193377ce4fc24b3f3d20cd7a305c3f3f9fe5d99e390dc4678c8072a1589b995a72607ea18824bb924313ce6c6b29ce2aea8c82eb41dc9b45329510806432d2b9f63db3a01a96ee19a249e7349c56557d1170a2404a21b738aa2afd73a252a67ca149d7d7f464443479a31d8f486bf3fcfe5a33c74641b0e6eb0bdc45148ac38a5ef2aa23238af735a6fd2679d12449ff1c9e2254938545297915c726690d5a22b35e8e3f326fe4c94abb17b446f9a471f93d95c4779f295a59f1b24be9af159fc76554652815d1f575357eea4323df)
(br 120
(pk 8 32 0x9e7edd3ed8d028e48a9a2f67de2a980434fcd4dabecbf50e70e95dacf89fad78aafad110db2adc56b518bfb9f45ccff68474a311858faa7e302f04cfc70d13162b0a705d5655da3a825e52be81a8d4f938d8868ade81a3d922a9e28344e45bea4a912a4f84551d498c88caa87e29f490d0bfb8ce2213845bb687029c30b1d2a868dc466e2fc561465d6d3b2973ccf18bee27eaa742f1b949bcc9822fa6bd195567ce1a682d9353c408a381dda1578b7a3a1f94a32fba4cd89067577458adf48abb26a7275e88aafe2a8e58d02f8af6c55464d46d1906e7e932a8e1524a7d5515a24d61aa48461d1c166786efb9869f854bc9ba70b1ed65714302f1be4c742726a7f452315d4c27cd5567e0dcaa89029868705c6c1f9c8a7941fa19f78cb8f5)
(pk 9 31 0x4f076a60a9f51cd01bd13f9d7e21e6e10dc458c97fbe464439cf1afe13691d91b286cc2461cc9dda1b4f78a8c9765f342f921b9379c11bddf06ea2862f6322f26e344e461a6c5351cac9352d1849e68e4623f14c084fb8b055ce5e1cf29c0368a3b629533cd4339f7c0d13f9c6e3ec5f1905fa84d70ca87de1219fc951b02f380ad4170e60d0ae4e50d6acf86d765114fc62f013c58c89fdabf61bd2559e31134734f4679c1bf55a2d3309ce4ad97d0395c0f3ed0d1909f109d345e0ab9c6f4f96a21812461576cd0113936d49a1ad278efcb51b0ae86157d410dc7417846761069cef4c28cf38fb5af118cc805f7ab66ad4c6a9b89cac9db175f4b9ee77117a06462c68e68c984047661692717827c22f2215a368a0a326bea1f6ab7a61a4b7c377b86be6834c27476697d80b296789c4dfc986e720b8ed9ee6f1688a374c8bcfbcd1d4aa9e1b90195723790e55195a8c40b3f1153f21a9)))))
(br 166
(br 98
(br 156
(pk 8 25 0x34aafd4781d75628559f61448bad22350fd091761c976f9d4fef343a247a152ab080a963994347b938bad3ce5fcfc9aa5a701ed2cd276fa84ba7ba3c47cff284fa4bff193f8901611180f111b8d8a04c79213be97912019540da50c33fbf015fc767dce65ae71b4d4877124ffcc399371133f650250db999a4d8e5fa49efc4699a3b00c4e5e7d4906b7ee27f03809ee2b467475eb48a94ed383b2f4a775688ad24bf474202c2b15c5e5ce58bf4a4fe2743)
(br 120
(pk 8 30 0x55e2d8b4e437b6bf4704efa429f90632aafdccb2510cedb169cbdda678ce622a8aa76d89c6b50a6e5e0a7f5f89c16370956743920bdedbec110afc62051d81da738d3f470688a391ba489d687712035da8262c170a99e3d5fad5e4aab536d8b4e3121a4a30e2b40a75a55a7e8f88065ff8ad157df517598ad4f817ed08d7339e2718b8e2a8fc7689bd2f7aceb430bfeed8854cf69c1cca968f4c668abd4068b4be7e077144919d3890c55a52564a9)
(pk 8 29 0xe34d1891d09fdce9f8e6527b83b9aaac2e25fa371222f7d223429ce35c954f16468e3a13ffca9ed8db329c79308602cf8bcaafbce7ab1205f0aed85ce62313d0c237e61e203350bf7da19547fec68a89e467df8b7d9f098e6ac40ec69fc06641019bf227fb51c6a19f9c49a86a6f4471f918e618cfd628fea48a278584371cc8e3c6b7cbae2e73de489cf03a7806d11582dbeb5179544e741cc7dde854623a553b116fb1a8e47bdc7baf78887a43b5bbf91f3f392d46e0e39a2238ef4218907e7fe76e70dd8404344f19338e682cbf1b8374897591e82ea7c058fe553f0513d18874fc9727475a0dd34e8e3ca13f9a069d81c4dce86eaa134ec9caa8e55809c8439fef8b37e391de2e708b3e9f9189dee33e67c9e076238c1a89221de573b482e7baef5)))
(br 176
(pk 0 0 0x0)
(br 178
(pk 5 12 0x26f10383462a169d05253f0bc6e5ecda523)
(br 186
(br 120
(pk 7 22 0x1a55622d6ae23b44ba9c3652f67e2f7899e3176a3d1da744ba9781b42719a87e26d623b03bead57aca56342050688c6423448ede3119c5134d56b8327571116a23ff97493a9147622c6b065e5d1237389548ccf18ba855329a87eebd4c9f9db)
(br 58
(pk 7 24 0x71d39d793c9169289fc360b2f4345d11271cc695aa6b7af180baa31fda4049e2886a984f1c3b268bc4575a40e8e03f13e9cda71d63274bd514ffa80a0be7fccf6a945952f8053c8a01b57d3ef4580e45b8a69fcaea629ba2cd28a1aaa06c939c7643a4ad58de8b7527942e32a8143b4dbd692f5fc0443f1510277c033f136f52e35e73430518f11ea37)
(pk 9 35 0x208868e227f0d912ac5a1791ebe82c9e4617869194beaa39855ea4be9ccefa9abccd22a3a082c8de30a80a25be398345e74228c8ef97043f6c37426bd1de5c8c9773cfc1db9f29fc167fc90ebdc6aa89530765e432718615058e9746e1111922279cc2afb1863b6ac7286189a9ba2c97bd04bdecd64c9e8e61ba9c62b811cd6e10eb1ebcbd2aa9b4e344b8429a5e8db60cbc533c625ea5c7fe743027aac51e9344e74ea211b97a62d545553b50ea5e5103a0befaed1cccf1ba494d341a4b82ca13af3a4e2aa6a35eb7d198f076ca39a3876921daacd47854431b0bc0805453f1777c929723d343417add2fa881cae7f05c051925d4faf5ea247e28808ea055d6a5eb494586e8b2f53c515517524da60192e2f6965157af38bd13465c256528b266193c4fe7745ad43fbb156df88eb94449ec2bca39a71ba84734905a248c55e2225465324544b8bb49ec9a7e61a9af44ef7)))
(pk 9 24 0x3ec546220a54bca6263b6462984ed33f53e94e0243113a5c4f223344381c8979740947421fc04161b57c4c8c765623df0a562dda58c7552892e1b27809c37b63b2ea251f044b857b57992e44052e4133b0be7ed3b7c6e75855d334370d5042a2f47b881dbeca74bff0dd0c8d24e45efd4179342f7b86cbae3423b6537980b280571a89123bc9f5c190e8cf34ac684ac5d4aa9b2a5d6f94c45ce3b3de325295f13bad3f95bd02d310a1c7feebc92d786c632a3a1b919a110c7e3b60368742f18ff190ecbc04f350ba2c19a190129b8db38a89be1be4c8cf39ee2e9dbea37faf9a8117bd080af54fc514b7aebcbd0b0dc45118cb442395550d087c40adf0392e9a38c6cba05684ec53e5e0850462dc5bad6342274d2328f98ed817a1b886dd72b7a230d2f41727bc61b855d41a025d550abd54c955086c4ba8f38371db30e1908bdc9b81a3b4486e1b33c63e5c73)))))
(br 153
(pk 8 27 0xcc37dcef5ad596a3f762d1b8b509dda338f54ff7d94423b13a4a4506191bebbf7d6a65aa05a4a2f33ff9d77d6a8ca08c3dd0ee4a7105abe8e65d32b516c16eaec084ed565210d43b01070ef48f2b4ff77f3802b544bc36099d4bd2528bcc5ba56ac9a98ed1edf56ac516f395d05f711970b111ee3817e615d6bcd9ce7015169238dcbc8d67242e790b75c40767a08edd7b56ea92f37ff35a79d164f158af6edf49eef13884e323218bf83e26ecf10f39ffd1ad3fc3a5d97842759387e46f2b55ad5bbcfa46876ede51953e7e7637dfc353ffa8bb4656f188337793d69c6d5a4aeb8d09f9df796a089dd51c036aad46cf24db5a8ea4a38895670dc4d682df4fcae536374cd)
(br 163
(pk 8 26 0x5ee75f6af25ee73f8f2b7d29143e1300e6aa75bb486de63daddee966a082e097780340c0517c8317ea3d905680c94e79374e755b824f7673b012a24ba7bfd027348a8eafb9cce57797d9f8ce5d57d6a820745c6e06e2e9d80d34881302a205dde799af3338defa510dd3ced34ed7a25054a7bbcdd83dfa9aefb810988a6bcd6ea64d025ec871b34e9de333889561508fd05770d12157b80f354c077f289f4081b1fbb2d58549f3088dd18f25e3b2791858e1adc76313cc92760744ad57c3b1b1c35116e571f44912f382c233bbb09bc5c512ba784ff3d222ee191912ba2d0e89015311c79763b4653f08cedce8ca0a4abeb7ef29cd0d)
(pk 9 31 0x423033ca228c93ca36ed1496973b7c356a1e6f63c68f287ef447e40446f717bf43e1abc80603c5be920b113bcf68ef23456859ae714f82ba1f435de51475b96de9ee7446ef338f52f95d1d24f7bb0ceed6a8f403232163ae26d52f7a39aeb7797d17af75a5eea05a73dda31dadf7c81bea08f9fc928da2ed2115d11f98b5a5ce3b2eb4e0ad6b75a4174dacdf4cf4abb1ea3978badf8c90ed38084da5933f9743640c2b2fb53cc028d3c02f71b8fe511d0d81c050cb89b4dab5a846ba5b1c46435f5df05d54dda3115bacda7fb447abb7ba38069917add6adf6969c5af66b91e1c1ae9e5a018ac3eb7bd1b08f2a1dd62b68ad40352a65a71e8bcec3b7f13cb481bb56e2d3b1c5812b448eda7f88f88068b8f4ba2f3f910ee48bb5b04768e9ff3b0fc62d38add601a65a222a52d2bb48bcfe82e76fa4869f41f8e3d2065a2f3fa4cabacd)))))))))),
(br 156
(br 134
(br 151
(br 126
(pk 8 28 0x10eaef19e2d56999fe9973e95623ff615bab79836a8a43589f4b45df440c2e45e4d72a7559ed2519f5405cbd375d6e89013fd7a5adc12d60564d354c8ffdba5b8f96f6f15e110ba2756fc3a2d9112fa7d41ab29d97e5be265194de750e046137bea66b76aa3ba624c7d320543956f16ac47fb796fea3b07efd8c6af4cfe49a1cabbb2e9aa525d26605f719f084efeea7b01e56118b87e55bae6dcb)
(br 114
(pk 8 22 0x3d84c522bdd8fb2c52d6cabf37d5652b0dd16614c7aa6f9bf4b930b4d781c031f2ca94b51765b2f5cce62c36df8e6f8d76abaf1cabb71ec26df53e61add146b6fbae339d4cd7eca962388add9682fb4a75d8699616156f6abf896d5041e179654b3d8bf6bb288bd56f89661b0afe444b12f09a6e1f33cd73a18faf7d33b7e39660bb7c04966ee598c4c3b6c2db8c24fcc56f6065cf4ca66633ad565aaccbbb1ed956a4c256066bd8546638b114731d90ef5ee601cc649b54e2cc3610d73f5584c5b1cb9a3b2926213d9bb6ab60630c6df5e3b957be6eab130fae3b9ad573f617d4765985223bcd4d37319261f23b0d422af7ced9aac26b23d62b8b0d785ffe117f2d8c181e1f11b7f5)
(br 54
(pk 8 26 0x7735e9fa64a6539bd256b2e2cc28f80902af24dd7815126153f2bdffcc313e0503c934484c127665b771354eaee6d3192caf15e741f8e2593775e7fbf15f423ffd007badfb58de8e57a6ab7a850c926134944fb4e1349dd05f5965d1b3084d127f9ac93659dd941340c03d49b41b1727f378578d942773f1abbbc4b78f87164fad8351da1cb4565d34bbb7dc5f4fec2b74d49309a85121b558c2ff88a9f59653d98cda1be84ebc3a0933b986f7f1b59d322ac935a75ec32de3f46896a16512d6c6d35fd71df4407933a10d44e558e88a24af3fa91fff71dc6cddbfbb)
(br 72
(pk 9 27 0x17594ab0d4ea36c2523b6890e96498fb36e91b625f76f814ff148a686ec1be728d9f83f323c5997f7c20216e8de22be84fb9af48779f9c53ecc2da60dbe3eced953251a3e05738ee07186928f86a75c098947de929bb131dd1cc1b88d7848e9675cb01d97731de143fe17c6fbb93744a84265581cfbb2b581477e738cfc77d10d7d252773d81db902adf8482fbb2c776bcab1d8d8a34eb2d7368b9db44b23bbac9ed12052bd73655bca6ec51a056f32eedce3b1f1bece0fa253f0d9b63f5c1e751addd0e75a12852d3203faf01ab583cda9955b2df804a48e99ae65786a6b86c931da656feb91faafc4f9ff803d5f71376118acc7fea35baa103afc0a27cd6997f008ac075d3064777716128584699835ccab4d4aebb36a64afbf6e4137d8578fa642712052657f3f30afd966d1b2ff9dbe3ab5b9dfc93d5)
(pk 8 29 0x9dcc192ca4fb44814ba05335badedf16f29aba26af8b284ecee018903ab1028d79499e473d813ae744e572e9d77735744b9c4dd91c4dcff27c6edad8b651a049badeb4bb2ba381d46f8c57b0a3bea1feb653ce016ab44cf991f15ea3573719f8748a22e7792ac1f5d653abb86a5b6b28d4fda3a402fe738d8d63595e3fc4dd040378cf76e872b86a3e3a795583eee7f1ac4594f67f3b9af36befd7df8b76b206526184d6f2bcd72de1)))))
(br 143
(br 126
(pk 6 18 0x24c907c7beefa1ffa594dd9acb6270164cca1f58a33dda1e1fe5807540bb2f52de5be201b704c0febc75eb164daa9903cae456e42627df44e053b)
(br 54
(pk 7 21 0xb7bf8cb02d6083cb6f811d5bd46e51fe840a6fa8d0d4dadd6e67e65aac7dc48ffe95b933fd8cb7fe257bfc3e5784c0f1bd6f4cde3653edd532f163fe7e6b6156e058e3bb2d331b12d1ca4df92f167f37c08a5ec8957a1dfbbb)
(pk 9 32 0x1f6248f6e4ad9ee848a49acd9628da9e3c07b580fbb266bb2bce976aee201271f0df5beb91411bb52c924b8914af6f7ff56227cd613092c38fa34a3625aa4b75771d73b9fb92a17d6eb2d940f0088bea85663b5bef81c890389f876a8f8fb7ec4c508fabceb277dc96ea2e52553a8d4c8fb7d429983eee6bc5b6d65ab130624a3f6f653ae2630f54ebf124dbba92533614d7b8bab556e0e27c966b8e2a705d2543b2a6535796e84c7c0ea57dc8ae2d525adeb705285fc5dc945d4a6d09acc8ae27750beed52594a3cfe6b755bf388a6d13b2dba8971479f84fd2e8d3ef483e57449120f00be09c95337d038071fc2914d34a163967edb457da5dd259604bb23dec8f4b7ec8f92478295ea48e8f00b2d1e9687657136f8c2bbaeee923b812bc0e762d91325fd326fcfc02d21f24c7fe61a39ffa807545be73a83eeab7b0c6250d9117af1cd667781c931ffa59ac558991eea61d4e35baee9c5d4973f11f96a13bbf6e25b5dbd83e4cc0ea9420765b9c8a9fb891ddc878f358ec1f469bc9f84b99a3baea523bba64da6f27fd48ad51b)))
(br 155
(br 114
(pk 8 23 0x6b02cabb3038e55b54c34780b5429dba2735aec0a451086aac4ae3e1fe3e0f09b5e2c58e132903d7655e4c1f472d00c5f07f2647a17b72402962d7f07ff91f47957be07f094bae478715f2ba2c975bc22f26475b0100a27da4cf796b9d7936b04c93d7a293f0122926ca57239169665a3bae34f7cebc05c996dfc5a1cd2c7505a74cc566f849c365bae1b111a66e81542b35bdfc0be5bb1acebefaae947b3f8fe458b7bfa3b0622a6a7fdf94fe532b4dc3503c6b21f0a3e4389322d4af207b2b0cca1f30d8186cfe0786df5e306306ff9d71c6b9235bf86bba1ed5c8aab1ac0f03ec1884092d3f2fda4567f016575e3c78ff47a1dd781e2ad869feff5)
(br 72
(pk 8 29 0x47abdb6fe1b5b618dcada1e48d3749a647bf163ddf9cf6f16f740a27c7fe7101028f9245bea22b30da64fb5fe4c5b1fd939249bc5bc87d96eca367e4ff5465754cd87548a22c951a8f028d36b1051e6b5facd8520de55f61138c9bfc94c9d6662dafd3357fbdeda2c92dd57cc187796c226d24b23c7f18707a8d69665bfd660064d630d2fac7f23fa9109cfeae3dea9051ec222cb64d6f4fc960569e203f1fd6662595c07c805a44dff30acacb23dadc5129998357d84352663647e9078d10db17cf66b0ff52b61475688483cebaf837aa06cae94d122c0c50d7ec5056f239848c6662be5b998fc33cf6561f3ad9abe23de5da7e02d71ae2dc7a8533eb981a84c6eb2638094b779561f9ae895bccaf3d735a4b55d4dd7fdf)
(pk 9 31 0x284da22e38dbd79f6016fdfc768be5fabb74d6358118b6a91e75fa810c5b5ce7b446bf2052db92210083c2679891ad774a6c48fbb110db7656caf180ad6c221daa1e1b5edc945bc66b0d7b0d6cae9918d261303d7746c723f9c7c2d03dad3f4511ec3a35af0d476c2eaca5b2ac8fb785a64ba2effeac45b7d8a2d6f872913e47e7225fc96d29f84c8a2e42d977d759a647cdab7914a49613029ae559aca5119fba98b10a3b48771e7fdf1ecfe27d4af2bf0981e2100c71f6ff24ca9cff760161942c66abae6d0f9032288b03cea97944b1b028fe47bb891d636cb3f27e130d8844f8ed0e07914fe7d86a1f5df5e03cff21e7e6b22e91fc1316dff77be3f9f6bf33adb0fb7227c0aa5369a6e9f8fe1fdf4486c992d0d4da1b44884ffd2a46b5d9d6fd57931d7ada3c3e3fabf1)))
(br 177
(pk 6 23 0xb6b729496c71c84abffbf2ff44ff2fcff5bc9383dcf383cb2fc76ecb73b0e0efe49ad65b91a660d668e049c6e40f5cc30402cb07158446d428f7965)
(br 173
(pk 8 36 0x1f8e7b290fbb9a975cd78fb5a211dac9fe056b4fd76a34930990eb635ab8ff2bf4daa2d890c5592d13205d32da46abe215223ad5f94ec48e6ba347c6b35e28b3d82565f725a5f6c51747bf48d51a5bdd05cb62c2bc8af0f54d757c2e3a77e442e7d32dabf25109fe44ba71ea7362672fdec171db264544db8a7d1c1f973537f8533baf5b946f38a4de2bfdcbf8b9250f85fa835a9549ff7ea34338f815d48af6755b16ec97f6e24b7f539d67e449123eaabcbb1ce3e8ed2dd25b72bb9296c936588f060c4056b5bb627dbc66bdd5137e5b7f0961f1fe1f5396a9cc6b21cf114fc176895c1c6708affd345f09b55123ed68843fc484fa81e2d8ea51afc187c5b6f849d1ea1)
(pk 9 35 0x3eb4897f3fcae3fccadc61b3a1cab226fc755b5f9571e578ab0f9d329aaffc1897dfcff7d8ff4b075aa5795cce04ab3fc4c4175dff9cb705038f3973f2cdd4ce3ba451a7f3167bf2c20268b78da5250381edc9ae873ae56ea4b8e1d65c5bf0996dd724c0be51235a391116870d95f5427c0fc5c1834f8ade0968bca3926055dadc0e6b7f0ebc7bd3f4a70998b04bc61f1154efb86ce8febf09c101f48360446cdeb6a349335c5b5a1bc96fe0d838147fe0c22d62bedc07c11aefc295a3f8438334d66d6eaa356e4984da58512bb03aac707847067b45d66d53fc8815469f6e74c9ae37aedfc7f8386d4a29028e55baf964e43d6513bebf22aec93494ae6757da282eb6e40c4ef955a65e3439c1bfd9621038c29735fb0ba96a591015858c05d5016dd05fc2630b5597e41e0a52cd7473ab709bad9607a53db6a926213fc4fadebb6e40e6bc971f0e811fd84b7d5b24e115cd5f2bb2c0564ce82ef2deb8ff0f308dbea3d9543d3))))))
(br 146
(br 155
(br 133
(pk 8 22 0x68c711606b7a6afb87e3aeca1f47f794ad9d7f516c1e5d9d8b7aaeb2ed3325e499cb45c7f88a35a1bf85eebf9183559d72afa89e1feb2c5d503d1e3f8bc131c75c9ac4a9feeade9a96cc63f1267f8be4a0f93c0f2cc7e62c122fcb374c19ae558ae0f2da3c3f325283f5793d3344ef67a65933587d6f7dc0f2d8466956b151e5d7146778ed3f235be244f359f64ce34c6ade90b39978e7ebb635ba4f13)
(br 119
(pk 8 26 0xc6985e9f51aa6483c41ac3835c99a2ffa9f06b6d845a2d629ede3209d751ac358ab30d8272c1ad7c828cbfd517e23d50caf88baf1c75f9d469182ea7d19ac53ae126baec04a4e78b9acfb3c5c793f47c13af5f1d3eb8fd6630cecaca370861f4d256a925872b9d375cac6254d526633a6bfa34bf51b32bb2fd833748db9eb14b4d729023071273bec4fdafc42277c78f057d7112e86cda6433edf731ad91f09a2fb8ea5ca9f39ce7eaa5de2deb8b4e673d9233d8b73628d1aaec898e0a7e35afd3614c6b34be5720cf6a557d3f088acbbe32961c7fa9457d72552e4f7323a70edcf295ee08576d81b7d31d3da7ecab238b73b4e8234cafc3a194aeb8aeec52c18cc217d6f4e9fc496d9e2e94b70829d76897398bbf0ec7966529596a3dd71158a4310d5e3cd)
(br 175
(pk 9 31 0x125175b68be28d7b4330699ba917eb266eb23f218a2e561962fd69f39dd3c0ceb4cf09d40d7a67b73975951334448c86bfb31e4e7e98fcaff5dd4c366c0dd6224fcaf44053bae55e2906b28b9ed17c24dc5d9adb4d44b29feafbc8137e220feec6bc47458c07fa2b405818c5e48699bad67628b66bc3f75b034d58d44b2b5566c2614f17c8ffba9fe4327e891b2f4d32135f85b09020febe0fec51b18b59857e43f44a644564ea62eb22fa959eaf813244f34580f6b49b14b3c0c87a4922b95b03759d3229f89f95e89cec0dd31c587ed16ab2a246c9339e60c4fafac8d1eb84e94a1b47adb8775e619d6547b6b45ce9c5f21cde45cea7e1f8e69a60cac478d915dbaeaf857e4b35a15e10574b333a6862787cfb739acc20aaf8de9f8ea36b68975f4411d1617935badff786192985ec7f89343abb0af1b9e94ea3518c1fd3594c9f63780a04e9b584d94bb01d24cc49d7aa77b47ae4967e61bf34912f)
(pk 9 33 0x265d725aa1f31a6674c14748c090f58946b866a9162ded59242dcaec934fcab49435611f65b15e928d37546b095614e999d40ac6278d43f0ff4c2607fd30258d34ff5d8e86ab628d959f88bcce9a52663fe6baf66694493c5b3f5d3a6bf231d876bf5dc134a0ad1d0d70299f5fbc2b4ccd2ff41111d08a07ae18b2b136abfe2907d19f4d3f77e519fe40204875e9f8bbee4af3c9a509503d75958a22b6d0c75c75fa6f74b346543d519447a6c23b014d96d53aca7e8a048d7ebd988bcd414d9f6a3405192a3e1ecbd274474cac25b6953e3b2eadb0129f99bee46823ad179ef3030f7177dd2e54f90584c1b54ab7398b65a34ddef28d9ff4c77f4fc812ba797f836db8b1db49af0d4ff4b92ac3eb482a7cff0fccc77a93f1ae044c79113abda7f7e5b2295cff21f08ec7fd1a0261c0b5402ba4ca8d132cecbfed630d1bc43daeac51ae3163f241fe59266673a30d6057e4995cff98d8436d23b2d8ba37afcff8096e8d16d3fa8f6926789e3e3151a5ab3b6cd25d239a5dadb51aff17625a2739d5068d0ff18f))))
(br 143
(br 165
(pk 7 19 0x1c1a3cdf890576f4696638dfbb1322754fa2b2ae6845d65581e8fb913c6b87eeba3708898f418f3346c35c8a316734bc52327773749c191346c952a9598c56f35a8d50add65aa5af26fc486c8d58a4813ca852456b320ce0d495629075bb08a74804bc29e71b0ff5)
(br 175
(pk 7 20 0x4798350b28c18dbbc6bc269eadf146e1d528d719f8c3a4623da360734719fbbc41c796c231211e0cdcdb8c0e3d1bf91251bd64943330f96e66ef33cb581a2eb3279de5a3a998387f8fe524c57e151a54fc18b5c1b9c4cd6d2706a34af8f49bb)
(pk 9 39 0xc2a40df3a856f3fe7b66daa705c62b65b4a8f6fa5c84c579ed3369dbe8f02ade1313e0df958ab20bb03461f857ccbbce9268b89e0e64dacef4a9278669d7b31de4564b581acd1e019499edf068ad4249bacd6cafa1d3fdd6ef47bedde96a987a8ea8d76d56103d1a23c8d8d18bae75d5e5f4034cb5409a97d529fe46c9a337ddce6b75baeeaf227d3333e0c379839f93f706761d75c7605229f69a5251bd6dc4d69dce4f2e799e752aeb75c622ec1d1e7dadeeb9ad95935930dce4f99a65aab750ba8f9c191a64b350e579295d96c08b8ab6d2c98ea653373913c1ac514b46f53adbb7c8f3b3265204e0ca43f45d32df57f030043e1faba7edf57d128fa1266a1f21df5c44bc66edf39cfa4b68f35a2f76f2b74fd3336487396d768f9ac2b09e2ebe6141856aff8c353bd5f0d7e8063b3afe0fbfd0ad833b3f0d56f7581e892b9331e0701098ebbfa684d6e27b0b4694805f6a13fd6c28d7f0fdd6b6528952ba84c0b8d16c7c028f3ff0613e8dd25a01b0f1)))
(br 139
(br 145
(pk 8 32 0x4cc73cce50f93cddb7b3fc3697c350e2cd2fd893cbc1a4b85d730846cdc1dce662b308533333ee6eb9d1c1f97fca5dc9958cb993335e115bd9e7cb875fe1d073086ce284644ff75d426315ca9e4752b0f9fb22c0cb4e0fc92a75ec773c25df39259975c99792e79d23336d4a460f1c25f26de59998315984eb0a27c9e1d076e7b721ae9fa618b0d86a6373ac530bd8f60e52f2d3bafd3210e7b98ac76c8dd4998ac6b211db23e0cca75b975c34c1fa6a7cffacc11320d7ee3ffd2b786cff1bcf6eb93c4282ab3a65cce81c263795ee72ae7e04e39fee775d048d3f0dc4994cb338f710e28e816dc111d0ee9d12d162c29d2f86cf67982f1907090573cff75c3a7f8d4c2714c36edc8778812a5403bf149c1c769359560920c8d335cd42b28f0daff2c0de1d5)
(pk 8 27 0x4f75da4e2ca053f2ac6ff4c8afc8e23eaeb9d2fc6c655fadb35c051b4e3af37660c559d72c791e661d3595edf47fdcebd096708ecf65230baf4cc376b70997e0402ffa7e616b1acecb27b5ce8407a64049eae3a784063c03c6082b4641b4e3a22c2b70af8aff54009fe7b712b0d8a7f63b4fda4d3426b0700ed652baf17b7e9a25734667ed4b7c653a60e0f4cc88d4c88b44f0669c4c8b8ae7e22fd3ea658f690d93f3b003221695fc39c1f1222e6caf6e0c7e3edfbfb9c181e0188b1a697cc59d53dbe6b4cc832ad6f251494bc1b8bf66b47adf09d427f4f0afda4e0cd6048c83092db71d51d78bac524cc30fd9373a3304856cf54e894fc07d201d547b2afdc1c7cb))
(br 135
(pk 9 33 0xca993294ada7e7beba95736f8d5031c2bb147efc973527bbf494d5419e51942bf2251a2868d61a2ebf53eb2528767861f927fbe7b029f61f117396d6f4bf1211ede07833f6e0d949e9fb7cf6236e383bf559ceb98ffc185746bae468fd4029901fc1a3be88a7e5b2ac1cea7fc251ac3a4a1756143b72eb986e6e0c3b7e7ec75735b93c5604e7226644fae6ef7dcb54aebbcb2675d853abae3a9f3f013bdd439a7adb837f823a9894c33ec884ca4699732e6fefa7d5b3a293f813af5e3fe507573012db2eaa548afd9ed19abe1a95df5bfd73ae51a51baa9e1f52958fa0d6fcebac2675eabf6dfd39d73dc385cefceb2bf68715b7ccf2bbeaac4c915fc1c2b6af067529d28615eb9cfc99173febc660d94ea1c9945bf64c3f5cde31d31926f605e24032b996892bb36fae73a260cfc0e1d8ed53ed8d4d4dcf2291ccdb3aaf3af95047b63659f76f0d4312e75b2d7f13f1ff956ebd9469926072d4d5aa7db1afe0a17f3282eaef6e46986a04a74ab8f23d0ecb79b780a43794765b2b578308a332e93ee261f5bcd)
(br 141
(pk 7 31 0x1420e19dd575d8532bfd39ed8a1d6e15b039249a7bbd62a6576ebacb034d354ada292b9addcfe4d5c31cff8b9c79524ef91d26248ff473c79989b967e498f2ac8f960de90e9d91e8d41)
(br 105
(pk 6 32 0x1c1bf8d37db8335973991fd56a9db96578d2534fd4fb6e1a9d45f03c7384a6429d2554eb7b7e24ae265fd251f7120795d6d0ecb0fb4cd26a31fefd330100c91fe0a8d1161)
(br 145
(br 123
(pk 7 26 0x4c8ebc5e55f8add36a94bbae99f657f2aed64e9af5bb72956a9837544bf88df63300c3539f4847961cebfec3ff9cb3f73315e7f4cde2d2a877ef09f4fa4422743edfcac7fe1d85658d5e996fc86a2789fd4c9dd8436f3ecc98d46f5be1355668ccb114cc48c9f4d6fd22d89c7)
(pk 9 30 0x8a0566d9fe60ce0c1cb7f1926d53ac2c695c13e616e6d53a6b932c61df242ff391460dbb69cfdc9f7fa25c9894c6ebd8d78cef0612604eeb281ceb0bc4b4a5987517dd0ef78d7f2fa632073f05fa67d8c2b74e88b73acb2637addac1d650eee7a6f1969f660c171bcd7761f658ac1973cf1ab973d5593a820491265e322bab7d2a7fe50edf38e6b627d4e4c874c6ef753edce2285f415b7065b1244b2ba914ff21add76e0d8d2d55973f2451c595cfa6e82f853b455f4493c7152fadc57f8d853fe7b1e3ca70657cc973ce0f556e7b92316690d3d3f95baac3d98bb14d3f935eea27a1a25aa046853addb92e7bf8c59ecb9e893fd6e046e10ab7fbc8af5cf1a9d43df9940f2286a7b1a4e8028d362e6429cfb21a5f2661c27c7ce9a29ef2b54f214fe303b5f793de521c53d29648b6e438d6fcd507296ecbf4f0e88ab9ed9096d128c4c9953f3cf4dffae68b03add251ff54e9dd9e684d3c48032b2d82565a48349cb0ecccfa4c996575cceb95bc8832ea4ca24c581ad9b9fce050eee4754fb7226edc1968dd373bb60a875089f10b54ff0ee521dd5c1ab886e0eecdc816a7267c4a1154ed67078401b0615e66e63db8358aeadf5df5fa6fe99b4c7))
(pk 8 43 0x7ffa90692189daca944fdd3606b2e0c357dd170fefc03eb8eb96cce86ceab991696fa1cd883a555f10be97307e954e795c930193e4ac9edfb7390667b47031883f07162fa1deb01f6673ad24bec5f8031fbdabc3ad568a25fb4a96b063d8980e45d669524dcf953f1064b50fd43572a7e77bcca7dd57f03ba2ef02ab17ec019212adb007d74951a570d6fd95f4b6d287039101daa657d039d278dc70b9b5729fc0f4aba8758b34ef6f1b4a4dfbeabe2152125c19fd731fbadfb59ba8c63b4e6b8891c6f2c92122b05fc708bfe8a541735d95962b437d6c4af752e6fd824170fa543f4c9aea5028cc02b43a477b92fbacdd7a1224b7e43fdfa860a6619e2dbae6f78aa9cd60b910fb4efb98c0d6ff4564260780ba83e567582b98e825e518b63b01b761))))))))
(br 126
(br 143
(br 116
(pk 8 26 0x139571e15a94d485f6b26d4e21229fe678093581c5e07cd77888f8d6c4a30a24d195d4fc7b76c42453fc4d8f1feb893359fe9abf6967ed664bebc02b591e3ec19640f1ac0f69c422b3d9571e8733a6e1219076e3d1cd622673fc7dd785a7940fa4c799ca535562c24b5161371178ffd9acda57bbd9546a6a47e12287ede4d8107c4907c78a59df733c8a490235a58a69f2cedf960fbc64cd2a6d04956cb108bc4f84af75dfb26735539969af68e2249898ddf184c2d3306651fe714e4c051ffacc969b326a4af26e6a7f91f9c0f89)
(br 118
(pk 7 18 0x16d6fb787d26456560cfec743bde7ed862e1db05ddeaf78b598afe739c4c8f215acef24e105cebede3a57893778f9dec9b59fbfb89375f89261c0bbf6ef4b08d1dac3f6653eb313c68ef952bfa92a5bcb)
(pk 9 32 0x1852c35e34ae3fd8d109094451668938d13e6b995bdfc7fb75b78c35029569987c0ec899da712d1a4a0270a1ac915bf8bc42558e6b378cb676c2983183928843568322aede183635ac14625ddb7125250d5ac7fc2a6d841b5adf843b3ff18d2349a5f10bc61a8d35bd351d24cec2dd516358fb9cc2845fd261caf1e2666b087f5449acc1e1314933b2921306beb1ea9de44fa48ffd932b84e1c8f60c2bdc914857d6a810929ad77dcff306212347baf1a59e75bc7fe07a66130fc48a443a935a4a3ba8a63c5b02fe359d40b88284c523eb79d52ab15ce9b24c628e2b316236616641a9d8bad1ccf6e9b4937d3eadac573ab1b224c791f6f84525f96438dd9acb236e4c1b0a3adeb60165d9738ec1c04be83fd1e9312c9f73ad8e2cd78d5889b1f6f232bbc586adcbf91e7fb581e35a6eccc9a692c353ff099b65bc9f2c225794b9fa9cf3265aac078387c27d7835abc2f0cd372e2c36c7163a40d664291a644f8de712813265997bc6dc9af4321f0fc8f2dde65c79ae47a4dfb23c88041cb3b74d4773b0e5)))
(br 158
(br 145
(pk 8 27 0x47bfadddedd3a68652728108edf9702f4ca564af6f32cd956873a63aef823a65b63e74352ade57687bf1767971f3fc757e456a979561793e1d7f6e78deddc25d9fd3292ef41439c336956050723aee243a0fdff99761717e864933aca83c4b7877a7f431acf799b9e0edd472b9e724353a2154e07adc3a4f88913e9918b8b2bc6dd7fd534f847b677a61f3a76f376cad0eb63a6751cca5fa4610e8389f0d4bc95b9997480baa74d9c2f826d38617c39560baddf525125b1305f6fc2a4cb8b7feaf1657ab135d0c8de75d892a4fa65ed8b61d07f316de62fdd3cfaf16c2e79e900fd313e0543ade2604fa74f9d35ba1d128f5bc171f29f1dbf14ba7765bd564e4480ed5b765793fd1df45733)
(pk 8 23 0x56d5e2c2abeb67f89c76dcb7468eda452276164d58df8b7e60147b4a8d25fac47be5bcb71cebfb8023e5b7ddc546f52fd1de68f13dd96f2907d768f4cb57cc93050f6d6c3fc5d49364dbe03dbc766a97ab130dd8989775fa6165999e651b84761f01479ed7e2271b789d760723d7e5e7f8230baa1546a66f31fd46baa549d7e8e4ba598649944bc2ebc0e04bbcc187e52b9f5157a261c28853afa9989ccac31e18c104edc6543a0979489d46a3d7eb71f3fa4b54b7d3))
(br 133
(pk 5 15 0x52476e9b451e9992dd56e469af30987c85)
(br 82
(pk 8 27 0xb93cd22076353524cd6673db74c1973b75bdd318392a387c765e2ae24a378b2c09312f76fa65e35f8b1ff333d87cda073865b449d715b9340a1f2df9a8d25d97843a0479f12145ebb1d80b2f541cf3584d6228e4d092de938675c56f25c76a37af3af3b744f87d481daa4badd248d85d79acd2b61d499c68d10aeb9af998ec53768e1563fd8b2d90d1cf69260df5856f2287d6e76685bc5c825f733d6eea024b029790c17e9b2f2a1dfb)
(br 179
(br 139
(pk 8 30 0x16ec24cd4b44035bdf713a0bc76e29c28e1aa65ac21b07aa612ac69a4a67b54da092b166ffcb96e8feb91f766561ebc04d5071d987488febc3247b4a4cc28f6575fa62281ae9efd254cd6f78db94c8ab4da3e96e87d76690734c323fd264cd1cdca65feb7e99c63c5993e60c7fe05432c6b756f0fb0bbc35e9bf5b96f2ceecd605048c5174df4dab94b732b58d7a5c51eccd0533311f7f4daa093695e0ff98ec0e74f493503d452653db04f5e678e6d6499fff1aeb8ecda3591c78d6f155c87e9a95e0a4d617ce99ff9d33bc17746b865d4c980667a9462eba65356e89f04a5381ab5f3baf3687ed3e659b5e1afa7f74b)
(br 176
(pk 6 22 0x5f90d6d36d15dbf9b4431f69148fe6809341e2db5e091ff096f4a3cba90fb58124e65999ce8d1dd3)
(pk 9 27 0x2deaa1708ede6bb75a968bee67baea341279fd1aab780a954e8632adc325dc5c59a92dbae6b97e4e029973a3dac14f1c26751a097d4b3090e48ca8513f4c03d0c04035bd851e71af92dd338f5339afbcc2e26e7cdf730bcc8825d79b3bc96b39980395253303bae65b782118e0c542a6dd781d3347aa721ba68c7f3a6d60d4fe6d6ea6faf3af386b6bb0de0e125457fb71d34dbdc97e7f84f82e10b675f1ee9bfa4c35a5ab9ce1bfafe2156ebf4f6f0935b2ad77127d1af08f8e996d6f47bfb88151227990d32fdd7e199807986fdad4a1f2d81da455dd9a709471ac1284e93338feae2d956d33224e24d3c422d32e36f1ff3322466ed8ed9a76e4abebc5ba5028ddebfa61f03c9957449d7ba65b5bc3e5702a264a465cc6bc2e37e61b72663888ebd8349617d235b8254cdec35f090cced2457d2bbae6d24d12090ced7255bd1e8e5b01d1aecffa9cc23d9bab6e988bae9cf4db712dd7fde3d849e6a73eaa74654e863fc7d5015321f3599b6077fa3adc5fbffbc9330603f097eb79de0adcf4ca575d81ae61f473066d2bcf6d6d0ce9dd81fc2e9ccc097d460289f4de912dabc72cd)))
(pk 9 33 0x3ae921acab7d49b2e9dbaede68e2dea84624437f25ba833bc643472f2ac8da48a9900d26c9fe1fe3fdaeca3f388de55e2b75cd20e891a4ae3cc5a94b603f179ba62cba6999262c83093728a2bc13fd1e8923e8f5dd56ef24b6aba6f34788aa7751d7b1408d7967039067b6e7a264adc9668c1fa7ecffc26d5982eef11252b302f5c42ac5ce49dcf4da3db95cd6eef05de55e4be7be22ec8a9f0a769d714f62b05ca4da87598b6af433a634d853db45e4da4b5995eef05de36121df956ff3479475b96cd6fa99afd26c85e8cfe4b75478103b4d2b0133daa9215f1b217aac7b99852e29990cad06a345997b3a257e1eccee996d26ce13164d7f7d38f9477ec96ea4b977d711cb181bfbcafc3ed28722e74cd8c9564ae229abc9feebc0ed2864b73546925028ef3148a5bf02e75fce4b9af757f4328769126aee9cd14813afc0ceb1751ad6298914ddc92ed6ebf7918a14e1f69b317e33ade7157649dcf69de2db969448ff0ca1c95498935999ace6a3dd3c23fca56e5e24a5fb581c46681e8e29b724b12dd01225febb255d305c152c8f614cd39e2f5bba6a555b8bbc9c85))))))
(br 118
(br 136
(pk 9 39 0x4c7f3265b01fd3777384ec18e67fd68ef040ba313efd731d0eabc4f8f16c173bf5e1bdac7f2bd73615bcd6826b87e6bc5898d5b31354d63e39d261f53e3175eb995fc4d1756d0eee8d635f4c86358f82e74d1a66754287e9506add732becc0fcacdb0462bff3fd4fa556292424ffb4bbafce2d578ccf960727e760b86faf85783d665d98ff99907c93f6b01e61a557e1335e57d20dcc8f1df881c937ed5d381fba89eae6b771af26b98fe6f0209f3f3fbb9d3ae44af1861589b546bea24cdee707eaf15e9e4aab4c7b8cc777f692cf2cd1fa1a9d462677d4cc75a779118285077288b2d335cd251f6e2db3a3784de5d69535a4be88a6657ae696009d0da1254a1e724c4f4b04e7e4fd6c92da6286e6b7c9993fb85693058ce2754345d1e5599c174aa1d848cb4fe220def)
(br 135
(br 106
(pk 8 28 0x1322b7d1bc440948d6e75eebba4f2b4ccf1fffaffb2d0af23fd87e3b6457b19d65a61af3a630c522fee6575d5cb995c4feb846ab3d9677f58e613ae8cd4ffd7dc4ecb5d3a84e74bb250450cd550a1507441165fda58f6ee16e35d4ffe75f36df731aa1fdba96a799e27916e8eea1f18f6cd7b0ce6756313ca1c9ea9072823fb75e96fe4c8d7e358575e7f98def3bfa92ad731a7fa64de77cfcb4c6933a92c8c69be8ea4a8e273fc4998d65f583127ba7ed3c3eb78f)
(pk 8 28 0x1ce1fc0d082e6b95dde49b45e2c01b79fefb9aed577a54de65f30ce75de65d516dcc92bfc5aa17f19cb7ae00667a145c93571d4de171134226e631070a1cd1d52ce332e9b4cde0b9b5def1926d73af2389cc81357fde7e1fe85aa037e508956bbaf11593bf5c094ad33af4fb0331858f78064a77aba3368926e71f10cba92fec9f942e761c78dd6e7bc6fd9158d02134788b9c9328b612ad953fb724ab9afdaab74b0d7615975ae7427f3ac17eccf6343e285d5050efc7522c6410264f491edcb3f71fd2c5934c87d713fa143baedc8ac261f5b9d7d561215a51f2c8c25e127b7a84af05c3e5a7b20c0f2ac2beba25d6faa7dce275b9d71fb553f7ddd596135d372a16934abbb8d1345fcaf2b4c7fea67d091c7c6ad0df92cab69349a5ae8e1f8f18d4373599d4f))
(br 153
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 143
(br 154
(pk 7 24 0x10f85d7b74c26757c48edd6c0c7b7434a3ed507da2c6760df730a591ec52481d1e0317cd3b5e47f181f4adc501695bc95b149ea11d924971ed5573c83eae34db9615a70126742677deb8d2ce8e47eba3c4583f6ed525e51847367796558aeba29e44b39b691eab195e62fa84b6b722a9584dafafbbd8956064b2b21da4316174b75daa45e46792e66fbbea3)
(br 174
(pk 7 17 0x972a47f5d856aadc0fa369ea1cc1c2b60c1a75fa06ad4cc99e123f91d69f297ae4f2d0d7d4d705cb585692c47bf21175c062ec227ccdaaee759d7e49cb33a98b0fcb9e67962fa99a649ed69a468588f9d)
(br 166
(pk 7 20 0x2477339d23384a9f3f695dc73089f1c89d4fe39bad81d3e13ca13b855c24dfc6f690150b0e58ae34cab1d53e5a467f5d8e6998f1333fca23e7e1763422466775de4956bd81b2d94b4752d32563d03226eb66557865453072a464af396f1e5ad687)
(pk 9 36 0x7fb149adde444f639ad1868cc0ec39503d12d50115f6ed715f8322bcc54a773925655a62bfa8f823d832d56b8087eaf44add658195dd47d3d93225ce02b76e8c6de5371aee79a935678d773c5c499b8beb3f1ae57b68d8baeb2b6cc6bf5e1bab716fd78f7d33b2b0abc9e9ab2dae49b269fad9d74933dba6bc4c12725d71ccf6e7595a56994dd29cb69533d19bffa7e37b5876dce740fb5d3f2c42bdd581893751facd699e171d642c5f1a72debb5e9f80d0935c9e57d291475e3b69ce6b8589dfa27e1fb9dd7333f95e42f519e6b87cd79d63c67d8a5698851facf2c7dc2eb477395ecb22fc787c675291297291735daf257a88ece579d0254a67d3c9a11ed2a0cb2adc9fe5b61b0a07bc599eb769cf66b6352e49e3ed722877a8626ba4c2d32667e219ea678ee4c35fade4ce9721364cf6ffe569a336d31ccebce71f24cda6976cb63f39ccb313146795e2bfc9623ad9c64c266b04b3bc8ae499ecb09bb5c9f963176062bd331581299c3f6064fedcd785e9f03f5a3bd993febf7))))
(pk 7 23 0x2863b9da2ea8269d5eef1f0498cae9f89ceb8e89fcc2596a150eb289559a2ea4b429fe6bb45d333cab52bc87cdaa112ce6b27442dba6615e4e75139d43a66eb630ef797383846bcb30c791ecb2d11e02738ef275ed66acfc018ea579658ec1282f182ef331c38f31fae014b5091d1e9fb09d3a69fa840ed579abc9))))))
(br 114
(br 139
(br 155
(pk 8 26 0x508998d4a52b10a45d60f8993c2bea3593ca98c2bb73e1c3f30699baef63747fcf734cf27bac4f4aea6321452759325e114a1fb2d9bbcb3345cfd4bb22d8b33c7429c733dd29594b425df5d64c2b4a577ccca52760631857d7ac63d2689108a1c72ed95e517db9e114280e9c52d09d7432d3da6f2c42a552569c459ec3561453cc75d0a215594acea11588bd62add6b6c0fcb0f94ac5885a9c42ee780a6377a656f4fcd6a1758ac3fe4435715fa88b0e54f1c55a79a247eb25df009bbd407e58f)
(br 158
(pk 7 30 0x15f281cb992d0a217a97325adddeea4602ff88cf72a752e626053d99d93c2b7aed0e46995099de33a8f996ccc186adcf2b03784c1b0adcf3d91125872b93e5df90d72b0207e1d3cddb0703e0fd71cf22b9179299c0f78dce99306495ede5a31c056e7f9380403cd1167f8090a450d49ae175ab89d048ce84f235755892c7bf0743e46b7ca55bac789ec36427c7df)
(br 77
(pk 8 24 0x8b83f265738ea2c1c1a732da603b8945179306e6a99843015160ba4a9608545aac11015169cf5b699b459d16cf421adfbcadf4791f8c0733d0190c3fd9cc78d1d64352781f42b9a661fade9b2289c8c3eae15b2c8c4e1275e1910fee08a440a64b5b9072b4dbe26efb9952dcf4210c468617c92cd415a7f439323a791e6606aac4e46eb6608f4a7ba129b34d4ce824199e4513bae126acc1f8edf33c4496fdbee4539d1a2eea27f2ef)
(br 170
(pk 9 28 0x3580e8a11fdb7d1c537e22d1e1f2dee62bb7c07b77ec7e5cd356e6779929f74d678a5359333d3c1f214451de4ce35ae74a65fdd332081cef5c3a4327a4a1f4d01c0287ba8e67a3ea79aeba9f2e79868bb76992e47c71445f774e4ddc9d7024cca886c990a0d7ff75c72663c75e395cff47cfc9fb26d64fdfb91a4cacd1e59b5bca090a955698ae6b3ae9a434fc34c8bdd2cf264c936ce4a26f5e8a59bf66b78d1fa73ae7163300e457bfb899bcbaf6625c7e091169038e2915f707adc8bade1724bbee6b23b0d1e4509f399f94b98ab65a500f4a3b34b455ccc1727ece3ce950a15766527fc3f2d1882e116718a8675c47f623dce4a1db7ecff99cb4448a8beeba3b7fca58b98ed876c31733a54e797696dcbc9ecd7d987e6a3c8ffb45f592e79652bca284bdd42a099f846eae6ebbc8477d56677dc74f61fa6aeb0f9e79d851eb7f5)
(pk 7 29 0xca62526799dd7134961fd9f7badcc778db2187c39eb781458a2f1c09c8535dd6b7a9b9a387f09667979b36779370bd8626b309391bee2945c73ef2e736ab8e5234ca2c355998369dd74fd6f0f9567b6e789f4db9cc2db9fe031e59d93a950576f9602409a9206679ac698e68ba1499e54d873d6f75d1e75fbcb37b593a618e9565bc9132f7c47c5ff665ad)))))
(br 154
(pk 5 20 0x57922b5ba4a0bb092df66a663fc72ae94925a60c1769dd62b43015cc8c3eef59)
(br 145
(br 158
(pk 8 29 0x6881e39252cc92131cf6fb4a458459ede5d3f13ef6989bb260a0db06210b3a500da2ae529fbbdaa07112733953ba9de64fa9aeee67414d94b034961c43baa7e4f13e6769ce1b26dcf615ddce34daa0738a3bc5f3a8efcfe46165038e8ef1c42ef0ae6aae78979cc1be8f84e1b03bfcca1b4515e3cb347b5444ce873fc75e6fcc2572ffcdcc8f6e1d6aa4a2133de612612cce84f7645aa70eb0df80a73653cfc88370d1cc9b380aff0e2cfcae02a2dcc13b4eb6d665765b9c39860937de02fd0d93f770e876be8e01953a6e481222f76c3bdefa497df27d3ccec13c816e74a3035b5bd3f3af64c1436c9ab3de60ec977b28279d1fd5fca5495aa923ff5117bdf56e074cd73df)
(br 170
(pk 8 26 0x3f8242287c3795aa075d80f66b9ac535d25d7b6c99524ce529772c25ccd73868a5ccd710d4a12897d443d11ffd57f17362cd773a2ff93ac79d24c38379611219664b64cb4e7b98f6d0f73d1e7f86dfcb9f5c0922cf317c3f1cea952d47887f7fa0dacedc170ea3bbaa47f9f93f8e23d9cd46b81a9db399117532a59b4edf47a552ca54fc77441af4a34dc7f25d55f22b0ac50274eb338643e8ad790b5d50d860936170d74b33024fe8fd777)
(br 186
(pk 6 18 0x13f78e6b73fe1b475cd1eea96fb87e49096a5ad2e4ffa3dd573e72566a7b2cddf3626bdeea8beb735e8f65a389d32438b8999ee6cb1)
(br 179
(pk 8 24 0xe711eadd158ff7375dd7836dae9b4787c23ce7573e53a82f79bb32c0c7509ee7ce1fa939dd74d445ece7c98562246afbca94cea7c1ae9fef162d70b1053743fea5cc3feb8c3314cbf73db03ae5ed8c4775fadd9458a730888b3fa56564cef771aed7b0325cf57f23c7739c71fdec6b26ee68e7bd539cf6c9a6a8bb39350af750ca523ee7334cd98a58b8c445c6234e950333c798ba9f2063ffcfd438b207f74780e8c1b69fb4e1fbadcc4fc933106332d627ccf09bc5d848bf788ce6628757f8bacdaf0feefb99af4fdf54a611fa94b)
(pk 8 25 0x195ce7f8ffef07dde316882f6d917462999b031eecddc4e3be95937fc927fef8df774b1ff730d85606df5ef21bae9cf0fac54ccd72318be99d81ae67b8e238ef2424d733bae659b73a09491dfe1b12d1ecc777b3fe3fd1f7d7361139103abfde49e705cea22cdc178ceba252d99d79939daf18b41a392cc236473126f036590df49b345831afbec2a492d6f466b14ea12386055235f540e45c97764b94982fa77c761224945d0584cef182ecb7d7b187a9af491100c0ecb3dbae4e255eda7eae52c44cf7515cc4d714b38ad4a658e7b4d473b9bf88e6d3375dd4c1b48ac3f75e1abbddc87df10a39de362586eec0e26ddf28aed71de8e7b77272fee62905dffc9e3b7)))))
(br 153
(pk 6 34 0x2223efeb1735e11a7ceb19ee8ef22cf22f628c5d6677dc7b1fb26521365844a54a8eb15961fa58eeb5f57323f5c576a84d561fdf1386c60d9685183b2476583b9d7eca925f9d)
(br 171
(pk 6 32 0xd7f33abffa2fb99eb343b7262c62c855fef21581ef87d1eb1412bf1d0ef5b2a6cb38e0299bb8c76e25e5a0bae2759)
(br 163
(pk 7 30 0x62a55f60699b982e999af45f18a49b2d173fe973062fee64477953ac09220ba9f5cfa9abe66312a12cb57d04ce0bb4ec9bad3345de524d78487b30fbbc92222c4935bd3f35ebb45d17cab613baccc6eb1e495a7b4759)
(br 169
(pk 5 19 0x132b9be82ef35b96a3dde927fdd7115931afd0ec27f284eb9fd9d3f2d77)
(br 123
(pk 5 15 0x6cfe3d0a6ddef239aca1cc6455f9ec44eecb)
(br 174
(pk 5 23 0x92f52b35aec9b1f7707dd78be3b83c7fd5df23e947a66eb03b0b9df5956ebf1d5cc97)
(pk 9 36 0x4532dd533267d70ace9d4bf29a11d168fa391143bb947b0bb0977f50a13fce52d9493c88badd74d4d71d03d3629ecde69f9d711296ed2c355bdaafe11496a84da55f20dd7210574a6bc3bade49989f79ab8ff6d94a0f0906ad57902a6b7e3fe53fc15bae924dbff7cfebb35c747f6fadb43bca663abb35da7a159671febf65285beff3224bf810452c4bccacc2e012c59ff58a41abe529207e8a6a9b35d6da642cddefd2942ff650170491428e817bf014cc8b37dd4dfb328425766bbd82157fe9622a5df4d536112bbacffc5d6450d285c6bbd80afc762f9171fe5726a04741e50c937e2fb280f5a27fbe2294b1a215d58b438eafc0fc98a5fe0227c173895952c59a2eb78489f562525b3203dae25927ae8b91627e97493fb2adfaad60248845ab9fcd722b18b3df37dacc2536982e6ab18f896214c37fe701eeb80a6c172d2dade4998c631f8f06335acbae995ffd2b73cff6065aa17f8ec2ee31a3bea6667babca65ba4b75d7e3a0b96a3d8595cea149b980495c0ad175d29cc5a54b4420baddf6e632dcc17ead50033a634ae179266ff9d7cb42a49f63d0e79df009d7a17d43a4acc70d))))))))))
(br 106
(br 158
(br 145
(pk 9 30 0x6d4f509426d7b6744bea22cff0c625be0af43ba319909c17e209d3dd4da22d123113e7fea8cf14cc932ebba3fcc44fa871afe3f8b33275053354e07e51fcdd4f1fd4b1a757f96de54ca6622df47797709df62b1e5e4a26e750c8e67742fbf8fed3713edf03c428f0eab8ee26efb1f6e251325c5bff39ce990709fcd44ddfedc44bff104fc40f3fd6e7d8fb89133ffc8b2bea8ee070de5771752293870e4915bb65754e5c581c737fdd19cd53bbfc3812f25b81e395f9808ccadb00f1af1a3dd7a17dd4d7bee26e0b4d3cebb16065cd486bc79f9144f31b32dd7f9424f84ff3bf8499aeebdd49efb9af779dfba52fe1313e4cf38ac5c9f74f87f3b6e7797bb239fc7fc0cff338ffe4a43a7f9ec567d91f1de576ee267855c47773fb89452291fa59e4ce52c0d769b414cdf444b79de712c38b1cfb579e430cebfcc84f9dd3f580cbbcb9ede1ba92d0e12cdec69de38eeef43a2fa2a08a58f3347e51b19c4e999dd8d47b284f6e991f)
(pk 8 32 0x14994077c749311f175fdeb7a1d3f61484a315d60924d421fa663aee14f1a7c42ae784df8f0938f82653bae6fa8f615847439c17f2e601777d6f91a64fe9723f3897173f34d78b284cdf4987dceef47db81d18bf9f6d53be395c39dc5b99aaf6618be1378c89d277411fd84268f224bbc8c3c41c1fd904a1c9c8f1b0e24ec2a56f04a3da21b6c51cda8cc0456ea46fbb7df55e231de45dc998495efa763295c42c0d1e7f37f7532b28ed282e7011d4cddd8573795bc91aeef258df760cf849c123aa7caedf44a85a4a12bdbe04278f286ec271b0d))
(br 154
(pk 9 39 0x1b01c96996d52c74ab541cf8969ca41b998afcb342ebda6d3333bea6734030d50e4f7dd36073399e52891b68d0850c77f65b72693512fe447f44a28da57b723e238060744b4f35a2ff86359e6a66076504a2f9148e36226d78cd7b46be4cfac671bacebb1e4dd208ae8fe34c74b2bb440f5d86add925099caf47b036a96b45b42be6a3e99e11e6393345f4a87d966f791e998cf13beb99f40369c56d503924361fae8fe45de496bd17c670fc71777cca963387db4df8f5ccfaef5dc4b456fd729513e6169154aba2ee150b45bef1826c827ab9240ebb7b0fbcc35695cd8181eebc744a18a130d12d5117f69c6e55f64efeb9f40eeba926ace52270ae607b4f11b4ec0a54b7db89ededaed0ac9b5de1b47022dcfeb2c3c4f6a9d334381dde924cdde67611b827954e50b8ef986f18e671ca8e0738eab48ed767122474304886362b61cb0870f9edd6df6773dd93726cac684d3327a656e57de536c0cf667b729518a66b27dadc6d8578da215f1176af7dcda9992d324f69dd6d13ed0e7f096aae64d071a77f1584daadc9ac3544aa70fa66ca471b5bfd26e9264ec048682f365a3)
(br 170
(br 166
(pk 8 27 0x1fd334726bbfb6cb1dfc6671fc8bfbe3fcdffed10ebd2fb63b9f8a513ce4a94a5257ae9148eee36159fc9aee1de964806999d1dc6ff5c7e7dcb1fce96b684f3aeb7d4ccce2bc6dd7ea6898b1dd39d7aecce612b9c6bcb2979b08e9be36d0a214529d2ec775049f4a50f3462f2c532434df4327e7d1b69cf69d336f99dd76590ee61fddd1c74451ad1e04fe8e5aba4ccd2bc87e72e99c1b2533659dd6e43472140512ea5a6d54edd1721dbd2294f4d4c35d81be6fb34585f4748521a3f12648642a4a3d1c1222fa93edc4751d745d5791)
(br 182
(pk 8 22 0x6c9ab0df70fb025ad39ee49944d7326f101b3b675f70133a19ba1bd106e6c5d6ea143b4f11f62b769c856886b5c1c525d2ae2fe672d1fe3b72d3b54b7df0690a3b6979cfd4a3b328efed12d695db55a79a06a1442fdceb811b7891f7dd4751fa193243b9995851db903cce1f6f834d16f368c907e18c903fca757492428ecba1f79aec8e4c5d3288f9474955d1c51b7169dab34973aa157633974343ed2f3e7)
(br 224
(pk 6 26 0x13f13e7db62fe1abc60d215250e8f249addc1b8945f1fd0d33035c63876e632bfa6af1453734b4d360d116b78b923e9e713fa8ff8d10cec9985c52da61f0161)
(br 94
(pk 8 33 0x134c58db72776d1d112d3ed2ade8968c76aadccb3326fdd249b964575413ea190ae21e7e824868eebc4474db3475edd85f1d4fd83269ba6a4d45c88a7936ddaa012ef34b512f347c93e8efc736c4352d90e9dcfb00dd486f6989f0eee7b2dc5aa6e7c903adc856e72bf8d88d9e73f0d1364a6da26bb2d33117975a0bea2fb55d4ff33adc850681e8edcf6b148c1bce7edd1a6228f1ffab55650e1094ef0bf345d6b30d17de306bfe224db340ecb69daa9981e0db99c47c1966bf9feb7378344dbe2ebc999f80f672147f4f0a0c9bc459b67fc79f76b0f9869726b8e9269fd12499f6b987c85bb)
(pk 8 26 0xdedd33ce2cae67479f60b803499931b206f25a5ccec615c4767173f25535ae05f48b52e2e6fff931b67fff3254fe3fcd4047161b0e2e6b7dab3f375ae06899940b4fed8f6e7eb25aca93693ae767971f799943f9906fdd75ed38093c3eb5db691dbcd3526526fb135c9fff1bafe3b6d8b4e42b2b7c7febda4052e4c973716f810e2d35fc4ff74d72141a079f69e35c7c95c2f2e4ca4da47621f995db523af2ab9a3f58a43e187fff267ddd9326ebfadec21f0171473b802b7ae6cb6952bb1db0a39a6e37add86ea07bcc9e8190fc9949c7b69c4cb353302eba42b7c974fc368e1bc93f2571d27fba2540e91f7e64ab5dc4a6b)))))
(br 176
(pk 0 0 0x0)
(br 174
(br 141
(pk 5 11 0x273a96958e99b7d733281478bba476b741)
(br 143
(pk 8 28 0x8a3a66465288a66ca890da391e346bc1e8f1ff9d763a31b12379b4a595138fe874699b2935bb48d13d6bec22bb039837d2365472ee3d358be1be69ba7b0a75c1e6b4786daaee03d695eeb1d7d4cc4e762970a659a579188e3d1c278be1d8deda03e99901b9aaf33c76355c99e6b82e7b39a6c442b25a6a6c777f4608bb86afa57d29d75223f23be1119d25f26e346f47b7d86468ffeb15e2f89c1b99ee92ad28beca07adca47f232b15e689dd7c49a3ed5d1d858d4cadc9ed51f3e8e8fe3c95c3825aa41bb81)
(pk 9 35 0x2db113fb88d31e7d7d3b55256147f870d55f5ff8b6fae766f8716b5d44197dc8692b0b4a33cc59bf4f8ed251086a2c4ffabfa2419d77149442a7c52fece79e90ac087f87de7a31c7fe723b49d7591e575b64e1ae86af7d00a5c8fb74cc363b9fc7f2227477d75ae6b775c0e57a3056ff04118e6b2b8ee99e52bdc470cdd38a69cb17518da5012c1f52192fb6a3bb91e29113a962db8f33dcc3794ef96da6ca5d73afbf2a290e7a7579934d4699adcec2936c22399c33aa9fcb9beb5fc399ddbe8bf124c87dcc915fd6e1f4cc1c711e77336bf9f6256f754cc3e753f376df54f184333babc6577f2b655281e9291a6627448ad34cc8d946daa6b0d61c0dbb885c4af03b283657a669d44b0d33b973270d92ce6ea748f3323c39335a4ba2fb29c60e111dd7615ceee6b9b4ca8d0e2144badf5335cd6e1b3f95e0db88535f7f06f2a666fbb8ee3e47876c46bd26ff52d1105e680a0f9)))
(br 143
(pk 9 26 0x5286d339a7d6d3cc719c4e1243c5f110458b515fc9a52a29baebb695dbe6b45f38b0db75bbbc889dd84b4d7b0afe6ec32df759af2c7f46891ffc4f6bd81ee93f60c36d12876f8128cd6eb27c5394210ee537804cae135e90841e13533659acdea461f382e9a983025264cc7e892dbb3af279d86f0d7bfa39a69f03b75356aa1ce2dbe6b1a532a55e65893890d8fc228d39acb0bb6078ded34a14caf58578de519d4a9a8843f3b1268f1a738daa4743f610fe932d0d89f30caf739c4b12369fc094693bb1e7d11658cb42f8b53dfcae75fbe1303b9d4bac6f6547f106f7591bb99c5237e59c63d35022938b2dba7fccb49accb3b694e131d94dcc6b5e71a7c8c026f00e50082e7dd3289237f1bcd6758124655a4b5e5dc520954e4f36b7668938e1d78f53760af2b0be7f0fc85fa7cb533226395e6bc29a8fe2be65c51eb703d94d6d3cefb)
(pk 8 31 0x184273a0df84ea148db62c53f4da7444bf8fe74dace0db0e8a7cdfeec5d93806453e2768bab4e763c8f7dc2e05d85e5cebb1bc0f653ce24841b22799a63154e0711607b0bee5765479d33985484f761a8065a125d86e6643888ad3f359fe077965d2027c92b242b339d0e96915d46995c88c32a3a6d791bd48feca0baecb4f3f76b248ec7bb80e77467de33418a9f8ad964e58750a3b0e8108a9f5d86c05a4764291bacffbebaeea57a3beeb9a18fb83f672d3cd4a393cbb7f83afeba282e7168eea4365a6445fddd128f5cd6ee2465780ef9e6338d808850152d524c7661b70d)))))))
(br 154
(pk 8 29 0x2f2ff9c3f267427f884038da57cd68bbc9649a648c352f8e1b44933c2fa23824d61b70fadb1d6f3390cb5e3634ff4cafdfc73dd899945f1e3b1ec083fbe4747bcadc0ebf691db084e48451223dcf35baaf77a5462df49338f8e7931249c9bac1ed87126754ff4c9a9089e747cd9988e3e31291315ee74975e8bb75d72588dac8a1322339addf86ec360e68f29597d11e7d200eafbb73b1ad50de53af4201f9edcffe60c26ca075d9d80fa17f2948bd353db5acbc983449b499beac9b6640ae85ff5c3f25b484c3eb79a2ff30fafeefe721acf10991f73b480a4d0b88e72f49404126bbf23f09857fe42fdf473e824da8e22c243017f23cb)
(br 74
(pk 6 28 0x1732324bc4c3029c44e9f1e7db290a456f92e9a95c50b1b744fcfc17c7b2a1902ba9d87c99b79366c13e9a9da687306559f6c6a7f125a85f6ab093f27e4da426bb)
(br 98
(br 54
(pk 8 28 0x1e65bf7ab17dc9753e1a834ba5a079fe997973ba1c329bd4994ee5dcb52fbbe968efe5cfefb329d264bb661f69552b31da9d58ba8ca7794eeac0c977ff02ab15cc4fd653e4375ce62ef7919e55e0e7deb991c7022e90a94e7709a9f2d7977ff6eab10d4ff25cff84a1779de525aa102f3bb0e974450e7f4cf3844066a5090aeac21a82f993a02495dc020a1dcbddff70fffff4f8ec3b8ea94bdf934991ba7435243aee4d7ff32e93385249fc58a85c0642fddb0c4affe310b330fe6ed9d493bf9b764a1bfcb81b0c83298f897ceb11bb32971328aff097ebde255a3f84f08fbc945881e957796a6ae12df8714fecaf129e73377bc65a562351db432bf3b3af5f82925d33f)
(pk 9 33 0x7fd6202179de075ba3fccf377e72e91ea45efa228ef29990ab72951ebafb95e9a0773baf12f7e29517d4d08348f5da65dd6217f9b0a7e6f3fee8dfef1dc47cda7a8ef1dafc05dcfe57a339cc28e273fbaedf06cabc90a46efb9994ca77ef1defd840df300afe6a45fb1427b995e45e848b9371dd6806b169c68ee0d114ed258d6e9f69a7fbbc0f2b822c9995f351e9497bf0ed7faa21478699adf06c92b994bdde428eee6228a49cb9d0bf9cecaba070a5dd94a1df3f81e29b98e6ac51caf1fe3c080477cabba30eea4af738069f9d777914bdf725d0e643fc78b9c92e9fc8cc2a3dd6ee454d993a2fc5958db82f1a71e440db4902221e191ce6113b9de0c83c34aa92641cb11b3f27fd785173fe71f7a43b610cbc3b97b1a459d7a5e648dd6fc030c8ca0332264fc76c0558cd47ff13e4b84c767f995624dd85774f93f17e448bcfceeeb8ec049b949aa4fb18a22fe7ce11461a63b02baeae4bc8f0165611daeda4fb73aef78525e091da38064dfba3c0e2902478edd70d375fc77475d990ff3f4b87d68cd0bd480732290d00ae8ed84855d8fbbfa2aa717488062f93242f9bad09d))
(pk 9 30 0x2e60711659a99824ee4f6915b54fb752bc8a06e7dcdfc8ae2d2751334f33cd05de928bba9149bdf88f5ce6caa67363fa3c6c8903dd867754aaee6d13f48cf3428af5d84defc8c4e772f4720afdfd73529fe2103cfb2adaaca82d8a663fbb80d3b9cfceb4a1d9525048f7744df97345038ff6ee26e9789f7734d1476706cda8beeaebd127d9263fe907cc2f42d09e6bb50a256e8f4d8b9dd97a48681c336bf9d71499a67068bc853badd2e6a90a4bb884fe16e91a24c32b8bcee875bc6aa3db9dcae928f24bec7da792ec2b7dfa19085d549069dc09e693e5c13fde020e2bd1c894ccff472739e544f770ed997763ca5473fe4934a593df0345e040d0bc0ea82fd1461781a050a4dbfbb2dcd50141c12ca44dcd43e696991a0b1a996f92e3b068bceeb795d1f588f90e374471c1df725a481f8f34024f7622cab449ddc4aeac4361deef4add3f13))))))))))
(br 114
(br 155
(br 180
(br 146
(br 165
(pk 8 25 0x1d70ecdd5c92c837fc097b1072e4b4b152510a486da4a6e7b953ada7a13031ffc87acf6a7e73c0b206a145d6605e9cac69f27b5c3ff62896a159f5b4e296fe1d81ee97e40fbceb2863e0943d7284bcb14f622851f746237b0c42c092b3ac8842b5d9b96ab9d39172d82c0c8240fbc83d77f3bc8c9730789d67b3284812ac51795650d286dc48527ccc3ff59ed488375c4196108e4d428b90be408a7e9d427b0892d86ef75c61adf9b8fed63ffaa926a896ab77827c9aa3e8f10a0f1fdc51ef85e1032b82ae5253322ff77919e92bbf7cefeb812d6d529feb2d53)
(br 77
(br 133
(pk 6 20 0x46b48f8a73c474a4522f858a71715dc774d54d7c9b9ec1856ab0f8bc4ba12de0f0a2d76981eb7b58f60b7ddaac98c5422f3bd4d172598ca64a5281edcf9203f3747)
(pk 9 28 0x25c7f2a69cf2337b31a866bcd169f933d388352d175e9f412d11238af4aca82026ad0da3172129a596844cfacf6528b88b451cab8f2fd94ae6b6e87c6f4fdd768e6e14cd62162de58334e8e16d50ffe69572999ec5815f885ed319b980ca8673ca522c5b349324b94a12f0242c4bb72535b370d442f6994dd940945e04d72eb8e016ae0c920888cf2f116d52ac16ebb4788cf21b377f06bccf098e1bd5d7e4d7f6e7915a70aba5eb867bf9a2d333ff040f1efc9a2d3c4eb0b3af17cc2a6b5e10c36ba6641baed50c3bf22911ad57fc9e0788302e68c5ed3573862336b9deff96b494a6641baf2a1a8d7498ae9a8f2115d564175c17c436058f7346262c84a9725238b3750c04f191528168c62d061a887c4e3d710946ce75acdc4beb12e85fc999ff1083e165e22e1620c8aef66adaf19e92b9c0f22cbf1a813ffdd6356c63fe12cddd6211b2551766e976c36a6e206a440c40e4b3f11cce38096345f606b318969aea7dab69fc893116570110602a52f26636f23be384bae03daa8c82865a207248bfd66e8848191a4bae5b664963d6f532b))
(br 88
(pk 8 25 0x368b34932ac0f15656d56b4c048b9a711489edaf0c35293567fba358c5be14e4186c2e66de11ad95661f03d6f75e61a3f9c207178e12624dfc8adf3128accad79375fffc1d9f8fe931a66188b55940584a3fa7809178678dac097f13d4dd4facd8445cdb4773b280a588f55afcf6c28e02d5278c3937f65633756f359cefe1f2d6fc946b374c36575e61526c2d52cd2daf0d1cb39f93f2f2b1c197ff31adf2e466de9d95a51e2f6f98d1d3fef06a97202927f1ef2704111fd8c6258bbbd3f4112fafc6ebdce35e146b92cdb0d9ab5a69f2a66259685e1a4e17c32a778cdfd54948bc9612196ab1956cdb6547b496adeae0d92a6f3fcab31ac31a6498f0ab9fae2b58ab998c34904bd8d67f4fdc533411a72539)
(br 187
(pk 7 24 0x6179d86b7e9c42958e54249b061f0ff60c17854cf4edcf158846f25b581e61435558354b8358be153e15af373890af2a54cc168be431fcad6c9fa5456aed54706f573ad86d50f9ad53a6605cd410d708ae3faa71be2e0f9a6952d16e6eb322e965b7dcd1a15bc3fe89d294246b8ac2c34d0c5a04a5f58bc4f16b0dabc77c45ca15ade5735b55538c1a981)
(br 169
(pk 5 12 0x10cab35812bee5262d25d6376facd745c44a5efdb51aef)
(br 55
(pk 7 18 0x456b1a8357f116d5650d9564762cd39ff0a0b075fd94ab714769d833db4706aaf3314cabd20a76ec5dae631fe6b3729048d717c577f8131cf6c856a9fe8bf05f0f8de0bdf2cc1b299583fa745cdf5fbad8d349fb7d37c969bf9b9a76fc5f35958c5e553b7d358569d172d87dce16d269ca62874c69169494ab653fc57e28e3787c167dd4cc1a18c635c73fe1)
(pk 9 23 0x10ac260cc63073f69495ffb28fe9fc78c1dbc0f12faa13f4e67a7e4b5bc929798d9bef8cdd4a4bee99affc96df23266c6b649556107254d6a956fb90a232150b0b375729446fe2120c69b4a390aca2bfff012a7b7b58cb25127a4d660c69856361caffcbccb3f24a6158185bc61f2379a9c05b06fe359fc7f211a8eb2bdffb44fef3aa75a956f24a5e1b20c0fc23d86a445bc2da71acfe22d5d1f7cc2d333091fe75b0b458308aac85bf11df6abacae4658afe2f0ead9be22b32d233f9073f61186239f956c24ff558d03c22935bcdf632b0eccd2467bd9bf19867b1accb639bb2a4fd9b94dd85f745c80c98d819032191b8bc9b1a8d4b90db37b7a90a354dbc72562ab3fa7e6b0dd3e509268b8882eb3296fbeecdc972cf20630d8dae69cf2c32af9cd531a0b3d98604d52bc953f738ae8a3540b0624b6f2f00583d386b22cae352dfa49282d3fdf24ab7b4e4b73b545e63c25bcb63668914dcfeb2bb096809068e35ea8aed52b3ad1bf849db)))))))
(br 136
(br 134
(pk 8 25 0x1f0d3f4787cce1a9c33fd2e49343ee8c5d62577fcb37b3ac08b122969fc3e672932d0e02569889fc9b7b1626f3af33cb907d26d77eca1ab721b3fd0e09158b5ab9fc94e04b5bd76cde43cd413928d71e1bc0837b59c92676cb635b726ee50f8d6699264b36b496d1a3fb0cdd3777cd6e8b04cde5b04dfc9fdf8c3498e4671f26e4d012f6ca1351a61a5ce9c618f8775a66bc3fb0e08f6ce339ff7c09224d4c39fc0c87b1f00accd2f65ad6df1acab6a9b5589c30fb38ffcb924c579a8e5a6e326095627f8092cce9725ad65b3f8fe264993f619bbbe6fcd7ff8ca3fe0f3af876aa8d7976b01ece0566f09ffe1a8c29edac3560cd29a392bc780fdf4b93866d1bed63e9a84dd6c97226ec3125616b1490d5be9acfc26e2617)
(pk 9 27 0x35e8d112bb6612926c9a3dad30494dc36c16f27fdbe5698c4ac1326a7f9b30c6f64c33cda5cb5936b640c7b5586f8f1e4277cff9356f969868f02b682f171ff9c628e90e439bc9a9966f7f6530ca367e1c593f6d29bb4e61bc96f5e6eef8571327a8d558936fa2e45cde618fc2bb7468cb37bfe674b94d5241be8d33bdb7dffdd7b580b53726bbe1b3d95db7dfac6e67efb80a2ed2ac58d2b9696e3c278ae8d65a4b55be3e3f9c74e45792790a2fe7a108f2b25c8a704984afbcd996f69207e13be6ab694dc253b58bc9e92205f3d99e6c87df05e2e3a723745b22824f2060ba3e2ea6025362e4d9624305c5ed587ca49b491bcac5a874fdd794d3dce31476cc223c4acaae7f6a840e5489a7b14b424048604b3996df8190c4ac6188b84bada2026720dff189d088acce43d090c0595a2cc69a201cb20c3575cb456b309a346b51b2e43a19dd71fbee929feeb51a431582e0509988a6e124b94983f652182ed3926628628db59cfca1112f4b))
(br 166
(pk 9 24 0x33d629afacef66f968cc379586a718f38e9376388b3f5f8d2d1cdd850e7f778e58d0287e221aab844d6d2bf47a3cb94a942860dec282b40c359506ad3e15727e2b45da5628db378ffe9c15ab9691017261bd9775ac7fa39c586c15abdf8479c58a2bd3b370bb6bf0fc8378c45c20947466fe1bcce0b318176146d8b5dfce3f915b34e0b0da332a1da706b3f8f9a1398c36d579470267e461ab49a7ef5f956eb2188b2dd74f0445595bfec6986131c91b9c0a4f474288e439f88a3d95ce27e56c28575c8acb2f28468d08fe12436582e7e69e1dd742a3b2c425b3f9fe1324c0f30f3702fde22a062ad0f17345d78dec64fcc6fb885968c8ba552e45e4a8498c5685f09a7e18a32d3ce6eb14cdfbc8895ef22eab75e9fa78cb7f27a6884868e0b2067f8c59fc124309b062acbc4f2207827abf7a7efbb2c62b151997c42f4fd8e9f036fc836c31d3bf956a5110258c0f71659ffd64fe3f7c8e02c7a541b796c29193cfee2d12181)
(pk 9 28 0x51b1f6f635a6e574320bacc69b898ae3e7fca36554f8dedd32b58145b36522f2062d0459f7c3e3a2c08b5edb38b708f7ffc279b81430d9f74e8b0b8d611116b68d3a2d03738b4e8b572f37e3a140ceb78c5d19aa03de633bdba4261bf0dd61f75d967f8277ca445c1720bfde8d7ecb75c12833633a0c4fd5cbc10f78bded825d7d10bc0b9d4699327e72ebca46292b3573ad49057c7088551a7fa115e3a7857a7c11573dc5c628e1b659a74587237b2c8e77f8d36b14862a7f198c2517c2682cb4f4627a900ad5326c523ad589c62baecbf2e73ae6def355fc3fcd8058cc0cac636d37f4447174ccdf314a436126f81e61b0b9b86c4e7b6adaa7f18bae12eb529830361a9ec4256d57580b37d1293cccc1692df8e6fa188ae21bc27785c1cb3718a82d594b9d1e0649e9fadeb43fa36ad4fa395a6310105d84629494df70fe547f30b370f8deae4660dba1aa49df9687a343931a2e00bd28b96bcfc8adbeae4d22cc37b15e540bbfc36615fc57dd33702e7a13371c3d2df206516c9986cb19bb0dba6379bf9be99c727968c68daae742934cdc720bad29b7cff8f5b))))
(br 153
(br 146
(br 174
(pk 8 20 0x10fbed698f89f8b4c9ed52b906af865a7eeb2a6a055bfff99445acd7b373829c7638e7226b2931afe398aa2e379f0caca7d84abb68935688cc5690af2dab75cafa9206440fc58b8188d52d708f38a5178e19e44a47345d32ebc722b2a2b9fd661545d7671956535bd8c25438aaccdef1415188d088db14c5cd377382b5c9370a2d75d3c2922b780bee21d39ec87558a5a76182aebc1093d1466aa4ac291a95e293da7cb53)
(pk 9 24 0x35f45946a79fd8d9ab7a2ed56f8e6fbbae9f9a6e4fb31ffdb146d09c9663e13e6aa66e2d67324d0e54e09cea4268c5edab884c586c05c596f613fdb346cca43f35a65fcab30635e5099dd7b1f2649e38eec5cf87be21dfcab3061f30b58f393487df6535a7faad731a50d1a7f7dd3253189bfbac335607d354c8e5ba8be15ce0fe500909ab526195cddc91ffbe0fc37d7c83b15d6462b87dced1293fb7dae294fc4467bafbe21cad5c025792115c54c996c5b56b154c922daf9e2eae38eb6ba3d51fd246b0af9c0a16418f61cfae054d4830db4444fec59334a16d9c715c9866b2069a96d7649bfff4582ab3379bad72ba7ec68fc8e7facdd75d9e2c5d6298dd5a672615c8b494c7369d9524568bbdb75c1fad39055173865b6d74736540b52bae569a857145652a7c15a9cb234b))
(br 118
(pk 5 21 0x196f6972953fea7c56823de91d75cca975f9ac350e7248cc1b75e6ef47)
(br 140
(pk 4 8 0x8648a1e6baee72adaacb29)
(br 204
(pk 6 25 0x1be7f4f35a7e55afc36cae75da3ef3bd86278991d0650fdc8bf5c6d2f22f3526d98085f24cbc4a497)
(br 174
(pk 8 20 0x79958b5f993cb642e70e7765d94be63a8e2f73ab9fc35f9be571f614366e87d8625e514a522b39d691053a9f33ef4dad589652ca5a2a3fa788eae3e49775d71d9a08a5bae210fa391d6cf6468337df769cf1a796c467f9a3aeb8230b17a3bafe6b7a0a64e63fa55480b235df9baf234c19346fca75d866356c5c058ac45968e9623529ffc54217f13846389e588dc5cca99a112b978e9bfd7328bf9ecc5b2b896ffc44b3fa381)
(pk 9 26 0xf857350e8e5def8e9abdd59816eb69d62a94ffacda44e3a82bf650fb9d1ec8ae044f2f26b585bca2f2799d9637afdbab3920b606549bf7a15ee9ed8b77d7e9a9e4b96347e3777c8dd6bf37853428b83fb23988f8a50ac5ae426a9c6b58a10a889aca6f565175b68e2fb30bda75923759fca4c54f8471ad571bd21e786569a3bae926342b994f8d02d9a399f4f8d662111a4f8620be35e28fc53f8d819132d66f8bf1ae364ebc30071a4d0b237596b595a639d627599c819c6c5c35b549f2a71a6a53fa6b295692e3549beae405c586758bc5636d939d6d0995be659abdbb4fc596f8598605cd2314c700320b43a2e4daf967a48d963ff7c882fdf60c8bf10afac4953d73784952e77dc172ed85640cc5dcf29c5b3f8fc30b05739698a148bfc4b1c1ff974fd762d3954b01718855421b6e2508854b292a0bfb85e0fc2f4e96467bf3))))))
(br 135
(br 166
(pk 8 28 0x3ae0b69c5ffb3189cc0d4af56665d93afc87fcbf33ac1644ce02ebe8ccb7ed69d675dd7fb1fd699d831d069e5f7816a1d10bf484e4595c27c0aace890bcbae991d31949d7913f7d65b1179533b0c315686f14e30fbc230bbac744c136afe18146344688d4237b4442fb95c266d21e5e671d7998ef92a5a878f168e4dafbb2dba30fbd658551a0b306494bd0e68bac8c554227119d15d258f08f3aac75dfcb5d79b8eb291bccf5985525cb594782d7a2f214ae41bbd5f796888b3398d0e558ee1)
(br 187
(pk 8 30 0x2282b618792ef665bf6dad11fe1cc184507ef856df22cd55714c5382ed9ae6ac5c2c1be54979989de62b8999cef75e2f21f0e0794dbe1325c53eb5a6346f51b647dfcb4e6190957fe2120c751733853a0b444eeb0a70f4b9998b7f7b9cce01fdad3ac04b55c0db2d59c5c2cdfb236899e66c221169f2d2e029879be060b4ad9b816fc7816df178e2d965162773a66dd354d3429d6879d6d55321e4580a8716e57b285aa1627005f5bcda137581fbe49899cad93ee0b4b8b5be43e1595709f6163cca851f115de574ab7d3f24ca48343acc9e77813f8841600bac29c83297f2b61b0a575bc22c45960f29b7ccb8ba7e3a15f7c021653d530bfc5765a128d727b0b76e5c8af3332f2c3c2df782e6c87cdc4e607651e42825)
(pk 9 30 0x1196c85610f63a217cccdab108882ea117b09ab8ba786d99d909e74568bb482eb2d5c3c2a3693c2c8790ffde58f38bad26487ee89c7e112de7ed3cce18d1bff596a7eb213214460f3adec7f873f7a68d1ba530fda5172d1167b8798c8a462709f390f9bbf69eb34a88b3dbcdba2b29816da2d2f3f60f6063a429195c44879bad70fa659375e38b75a7e059781ec0c37817d53ee72bd4623672cb18162a13d19d36ef861a78c313a995e662d039f5a796acd0e3113876081ec190a5723c283798dcfaaeb66d90952e40f4cd8513a0d086bbfb55668703d818ae498d34b90fc62e75988b43ccf09fb3190efd858bc87307468c7842f41214979985ea62601ef79be8a6c613d98320d5f43965424e59cb41a347499d3e43f9c2bad1f8b62e50b39a6cd819e58cfb98c9e2775a2e0bacc97596e84de6673696a98859b08b03318e9ae9bdf32f375216c878f8cf61945a2e33e1cfe55926051c9177c05a44e83de8f)))
(br 171
(br 145
(pk 8 29 0x6539dec96ef0b4da66d599cb6be225fdbc5bd50a713e4f5d9946f87b753605b5c92e9c3783cddb211c8f7a445fb336d143bdff18a2e36d2a9b7edd7b4e27c440fc6d7c0b66d88b69eede6d60a995ed5c92884497292ebb22c88d4e799776c6b14e4cd5d3f69ce2c3d84afd338f1c507369e1e4f2295d3f03d53b54717851c387116517fb0a8eb02f91472dcaec935b66252ee541605cfda505f1c5adeaf986350c6c9695ce394fdb91d11682f8e2d6f1cf7edcaa76edb5429d366d27884b75f32bda991710a7e0b5d8e90f946c871b4357b4ca69f8d61ac39ee334cca2c87d106a9fbc9ff1167b92b563994cb1e392786af1945b5429db96e94c4586cd3010d2c39171f0c54f6b30b1c5e8aec74879a8ffb8614e3be4a62ce1e9d6f1ee646b392a722c7fc17aa9bdf)
(br 178
(pk 0 0 0x0)
(br 166
(pk 8 28 0xae04bda6ef7f12eab059adfb1fc0b75c3d86f23fef857dfccf15a9f3fed2dc98b6f9fb572ac89890e2bef09ac57ed7fe6ef58d75fdf37f2cef6197aab0a98cb4972542483692118dd60f01639caacc2aa3436d62af495094e798c1a83c87cfc57eb3696c7088ad0a21e56c0dde04759157da5e51c0bc664199c566d21e2a5abd59bbf29de2262de4cefb9b4b42af6d171890a4af5a7ebd318d90f215d6746aaec88c50a731ac5214753ff3)
(pk 9 27 0xdac0cf2449ab5c53fbb7469b0abf05cb4df0105d762dc3e2e57f2c1f29f397e7f0165659b52357a7b79f79bb4683bde0b6ac2a677935d96c9bee29703eb5905cd58568d3bd690fe71cefdaca98ac16a35df170eb68fe77a2e63299090e3e55ef8fe4763f34f1173568d87a14a341fef820100b1cccef0fe4cc0aca7f1d2e5f71c51a6494f1f5df98b2ac0f878211b63374b7be3cf7c37761bbdfbe2103c051c835fab8477f6e5e3dd015d77e43f4e0e7ef98c8fe65fa0c0f397866d7fdd39bc663210ac7c0f2addffb3bdb41cfbff02a66b255b0a7b4c6a0fbfe3937c42c60ac86ccd3b16bf4706a83570fe73319ed66d387ca6fd8d3029e14dfe0966fba5c1ff7c3510a382436030f15c1efbafde66d42845bad1cab18ff6574787c6986af336bbe8d0c67fdf3f6a627a203d53e9))))
(br 165
(br 198
(pk 7 22 0xd3bfa5f5d363fb0d2e40f4b9037786185fec9b5b0f9a7cdc8307c7b9cf5a2d678122fb23ae97d51ed0a3fa9790bdd7bbd3f4392eb23cfae4db2d7782cf242874b3c97697251094559b804d9429ed3f29d51ecab079e47d1e212f5ef8f29b3d8e56c2aef2953)
(br 207
(br 54
(pk 8 27 0x22f2a7fe1e40d2e546933290fab91f90fb36f906d3a7eafa090aae4620b3feebc3d6c42bf887f5d2e4add9d72908c5c8321416929ed8a9ed94f8a4469d7fbb372b92235f717a4a9f8c42acdecd2ceb85416d59d74bd081f8252c2ac21f18bee2672a13d0a951b648783f4b2951acdd9e6f9be96fb87c834fc5e2612dbe12c2eb911a4187dab5e948bd3c94e43fee8bac8bc88d09b377b303599b1429640c26929aa5cb09ad762c5468f6398c62ffb0ffdf614b9139a2c8bbdf912cdf2f745b0a4f5fa8d50a3d7639b29eccbfbf3)
(pk 8 26 0x3cc34fccf2235de559ec624194d041f75a93aed787a6c5325af4126ba8d4b8961fcdc879ed365b5969138d73fa5c8321eeb535fc9125fc96262be538792e9faec854389c8379012ad3c1ff6b03d0eb6d14f64f099ae5e07e1e3cb29867fc3c87cc8d727aea342617abeeb7ddde97fb18687c795f0f8e2ba2d655c9aef158d17842baec360ca63fa7e8717a79d7f26eaad1e07ef89edf759ede585139069b2da484ca7e63af0f23dbf66a177966a4dff23be1e394c8c52536a65db7c4c51ad70fcebf79e62e49f184d77fb590bcd6018f303fda852c9249155daccab21ea44e25859858b93c3117bd8ffdf12c0b87a146187bf8098b94acbaebb50b0d7a25a2ebd1399fde057ee8bbbd4c4b1312c12974dca9bfe66f))
(pk 9 29 0xc0c4a79502a5a06558adffbeb87b56df21e4542fbade9b59e3461981b7d9b80acd2cde43f8a45ce60a987030dfbf249567966cdd48feebb23f90f956b20c4b24fed689b976cc6c3dae1aed8deb325cfc9f813be6b35d8542826294bf33f6654a92e1e7fd9bb7c1e24c3d4c5da590a358bcd7f71ecc4420495bb2ad0441d8a4a8d9cf5cbc51adaf0f4d8d725e6e26c0f790f618d7e613084ff13e9f986872ef577c65ebb7de6c2b66f965a71109854f72a9721edf50afd3c02a46361eef0d956229b6514f925d4c29e50586b64f29eca65b6020f32c39fb6198d25f961878fb9ff6bb20452c12ef41879689cf692b62992d2e4d92cb6a453131fe9e49cdc4fdfe386abdf01e2f66edf58a52f26b84c4e7b27a15162fa3ceb943ce73fedaa0fd069b19ba6c12d98d602a42602e1e4f93c87b37bb51a0253da5503249cdd17d46a84ca53d50993d2e31604bde3ae6b39f561e533bc9f27aec931e35e831af3751acf0958be3f09e07bcef5340ca8d0990fe747acd69de21d04d7f70dbbe1e33e065e309a8546acca59bf908aff4940977c5dea85ed5df51ae730c9e851f)))
(br 177
(br 207
(pk 9 25 0x1aef866bdd70f29ade43d3c265e93eb2016d51a0db2a4afcffe73c5299feb6f31f0c31f24c1f9514585e878fc7015bc0ad5e686b2518e48c7e66bbb21e852ac4743daf9b836abbd9d72ac69869fb9cab29a5c2ed8635d2e3e87bc517795856889c5e60c355fb4cd7981f1e03d24b6cdcad3738c2d3cd57c57e6e3594c6c975e1e4931b0f30cc764853ee619ad3f4b807e349755836c4c9f986b7bca480bc509b9c8517235f763f63df99a67825d74907d42b48f41a390ad723caebb25d5f1ae57f2cd29897f146be123a1565b48b3cb485669d3a5cfdb067efae15e6e5dd7c63418ff31e115d0a617585444a4d69fb2a1cd777baeafc73bd4d24116fd94ce6614d5757c951b0ac08f615e8f8df721f3721f282ad19242c3c2983d0f4931d93790f13ebb1cf0f4f49525f706cff4386dcd2ed6c87a0c95b22deb30f90f9a55e34cf75c4f9b5771e07c0b58599ad256462fdc3d372a6f16643d4bae4f75caf8a13db472a346f31a5c9ff53e523178ab3f213f9b91e61a7e6d4395621e6f07a065d7790993d2e35a14f3e793)
(pk 9 30 0xffe6ea4c639bf6220e7a2132f7ee7fcaeb7b5581873eb99e1666e9afb99e172606879ffa251a311ae8bb6c6339e1e9e5da548f4bad89759ab4c633168312e87d921e43ff6cdc579429638e43c87aba6de5aa4f3160790f8e21f665e0aef6091cd5f4173b561fde13d5f1a6aad9dffb5f9a2b78d9248fe728c5981c7419fbb22ec71641b3778a1aaffcb0a8f7592e1cc4df381e884ccb25675a6094f22c536220ba8d2943bbd97cca143d69de7f981c74d96809e4052a5ab64ba98ae43e3a1465f26369caeef3f69f8bb66895cb5ec1fca1acd1cd66799b3283ccbd73f6ab339946cd3bfca1679e754b8bde7963bb01acdbb8f2ec67f9419e42aa61d14cad5f025098d49420b7907d6bae5357d2e4797ab4174d92e9a928628309acd2e44f8b7e737148bec8362f36995a6ebb4e4f6ea6cb565a4973fe856d))
(br 111
(pk 6 20 0xae4951cc2c8aeb906446aec958bb031d34ec1b4a0c3c633aea7e45352ad1fc6c952966e965618b4b0dfd70f89da78f34f85)
(br 146
(pk 9 24 0x45bf33c1b0de571ca64955c1b1a857198164202bae71624a07959781b0595e102b0b67bfc9ac3a721cd6d569f7c6b33f286f3445e0fc7053b3c37f5c67e15f9bf5f2d0d553a7b49be4582f8e43c959553abed2c20f0dff7359e285645c891752159535d8191e75e53f2b3fecabff1aebe62df727ea42a43f905b4412ebef9fee71161b059ac4fb0a75d143569612545771635b5d81d98599af7de5cde22c36e70d41bc2b4a3d4c4729bff0db35a7ecaaf94c715178ce6d281235b7c8973d4fa2ed115a6528bbc82c2a56679858cd81b4a58fd835536930d7e94fe6bab9823743e8f03d4bbec29064561097bfa75fb48ab13c3e42cdca2c4586fd526d83e8a9f98610a9a947b52025482da7f14446853a59591760641b4e69ca53f54fe47462d4c37c7308acbe68e18a645d7cf210a9c1135172c5f)
(pk 8 25 0x523af22c2617c9852dfdcd3cf5c52f9c5dbad52579c75d144f1f7979b56ecaf82456f2830afa22d5bcdc3f7356d2ad508bfe65da7a3c0f43b1ba29bbe6f01f27e8a38e77660734ce9b06f9b1726a957db4df33775dfb359832ac367f47b2bceec5b078d7f720c8e5a79fd88926959a4dc6d726fbae65236678dbe0fb181e78c8bee68b3da585652f39c87d135bf0c8315dbea48bf3f0d90e36cfd818db177388b4786d91fa716b5816b659a90730b8be1d06a9fa913a1c17e7344f34f35861796cf216d3e51b417b69ceb9017a3342b14e8f5d9377e94ab21c2f379098337c6ad257f0a26b58d36f8eaed85d38a5dff26fb0c9a8329f0abca2f2349f8d8d75c911b8b0dedf57607679ba58f23e5a2f8253)))))))))
(br 163
(br 119
(br 135
(pk 8 20 0x28d5ed0adcb73adb99031890613d69d7976421a7de815ec15017a92e742deaf796453ef61875c1cd0e8cf73658c481906535eb0986260ea9356ce6e7568a6937bdaac657dd518b57a9a4330b1a599b8754bab72d55085b6a4970033d6840ae0ccddc1de9cecf5a6332c2acdccdee6e0cce3145cb9f52e6c618c4f033a9d4b18d189e4aa5d92db4b90991f5c2b838f4dc4382f87168cd16050547177316d9217ce2bafa2441dea7505e2e25f79ec4662026b854a619f444fb375778174b088a8c68bcde0c219d1108de8098dd548a5de46151894d2ecb3c6cb112375c758416636ad932c35d4e3566eb97bd799e9a637bd0bef3755a3382eb31efbd7a755a15593ab83cb18e6fa7)
(br 145
(pk 9 36 0x5b6a7e551eceae5ed9a715509c1839c1a782be4624b812c3799aeefcb092b352d5cb38950c8e4de50cfd818296778cd163975c0ed5929f855ec4b18a5b18bcbccd601ac575dab25cc3606094832bb44f37a598b6cef6c626181282e15386c260d7b9b88b149d08edc58a8e98652b7a7e394cbcfbdaabd4950a987fa9b182a1622476118c6bc2c31794be951c5cfc09221c5e130f3b2d81a3d2dd713f4bef35426e96ce0997168f43b4e11f1a542e02a3dce6b09d9896a1e8b04cc3439856f3718decd3a908ad298c6099230b18cf1705ca44469d0596f2245ec52df9b87159b92dac314ad35a66e925a63f225c7f061884685aa9cf659eda77063de6e61a48d69fa979015fe6743942a624fbcb52fd42da16aa2e151a6112e6b5f7754741059ef0a37b9cd7778e9edf062dbf799a2099d53287c62d050a122b40629e5a19e4a4517e643bb)
(pk 8 34 0xe0dd712d45b3712f246f18a19287740a82783b30df84cf0c1f8ad530c62a4722d89a5c2ea34a46b5a40cab1bd8d6e815ce39229f93d2a344d14b214ae077908560caee76b136ccfaa75dfe874b9175b16e1a132c0838a47832fc5bb9278e60985aa6aa5d8d0280bcc91eecfa9d42df509b9d763922b327bae2d925f82512e741625f834fdae2ce5c738300a1cb483eb1e3ac9c0c6192e53de25ef4ef25a3218eb919fe75de3eb75ef3a94d982baa30f59d5cc84a65898756c445cf83098e88a5404cf30dd50c1359bbccf1c85ceaf34233d96eb8e648a486ac44fa656f1d6130dd76aa4d953045fa911d0edcd2a82f9c198abff5e9a3de7f98d27c236d8af7e8292a627e12581342758f2144bf6c16bb02acb18c6a1f3)))
(br 125
(br 135
(pk 8 22 0x16d693c85169d4a1595b9b854b2cdfad057a99ab906de0552b8ab984c165909a2f0e33c2e292229cdd5cbaf068f22ea6107c190a74707960bdd0ef38a4856582d7a535096d98d207476aa3c62f56e5d682b21d507c1ccd8c5ef063aeb9cfd7bc5cd3cc0c23c1a2f7a5b30c7162bf516e6e118e475cdc1b1817757dc2229a3654c0d6b3718ccc635e6448bb18c4a5d5030c6aedd0a88f5bbca1cb23baeafbac53c1b2ec88ad3f38c6ef30daaf375473a8f4b)
(pk 9 33 0x17301bcdcd696954712c37ab721560606ee68b87d17c17de66fa713e4de0d252fd1dc1b18d72e7e485763c86bbd68956375cd6d3b8345ccdd6d29def86c9aec0e051b57dd68be3a4d9f82da775c26a359bb74d68222e0ef48ef61aa74cedca2e3ab3d66d2bd606d582d175c51d7b6c6ae5ce08c642f2618d6e0c88d742115a7b1c35befd0a173095d82e8bbae6b706049c1b1bab560575d497382f25a35d09ed0a22707deab10a04b5d949337238246da72ac752503cf692b33312422966ba940e5b6e4f68e92887370d8a5cdecbbd4396109517efd0444422e786855b96a81d42b984d244fa66cb3196d4d1e27b8310a7e7b189a7f225c98ccfd4a52c8f2524a4f8950b5ccd6527b4779a12844304ef4a8a94fb4bc98c883bc18391c1679a125dd92b64e0c97331d685de0525ad2849796173da7f222b999e27dba13383cb4ccc6a1531c18ed8150ca94fc44a63a6b0f6c0a1a7b8e095703cc6b299c92f))
(br 101
(br 203
(pk 8 26 0xd7d7abff814c82a86137399765aa3953097eb42057839abb12eb50e5595c599db34648557369c8322e4db3cb43b0310f42d152baadca16b5a78c8693646b3979257bcbc1ce5d1a2693fa94d8c294b9c1cd998493163ed5cb3ad0a695657cdc2be6e852cd6db44857b6b28705cae634618d4fcc599d756ebdb09b54c3474fcae77a99df96225a16baecb758bace84465a6ea7a6a3a99b5581d911b83e70bddeddb63077bc73c3a3ad319c847c19490d9627c4fb24b96b55dec4a1bd6fcdca121b0313ef4e0d4c723a9999735d48cebf3701ec643f7bcf485b7342f1)
(br 179
(pk 7 23 0x25a5ba89f7398b0a9c50c1aa525469f775cdce0fbce2706e1b1986312495e8458b342499bca94c5ae6150482cab0690caeef1497b03215ac93e6037a90c70c70d492fbde6619c1bbf888a863853c535e670647ae214f3dd4d719f99b699a3d9)
(pk 9 33 0x54e0cff05aec971325a8d2196a8452b723a5b4581a73c2913e0ce0fa9188d8cbd3314ef4471bcdc9be625cbc7ed89705f2d90650a5c538bb2d33233c7c1886e0c2af1debae2db26a97aa535d673ce0cd7753179b8f6f76d0ec7c45aa1014fc44cb530276f73259a714e87a83e8ccb0a6d6b9968114c54fff1c96d532e6a7fde69c05aaef63036ece0ca1b9a3e6e3e1e92e650a998672472e6a65a0b59b375911287a845192c5a974fc6c706a6cb55801a9baccf411883f760906ba8553f0592c8f42755a4c9ac894364bc150114f2d42b2ff14d3436b2eaebab9ba358694237e7e4756bd67968fc18068445ba2daa5b13ebb45c53b265b5c795365e0631cd4e0d2e7550acad0bc972988b31cc8c642509c8d746946f98a6eab28b8852af3dd258cb23d981cdc57edc8e4b52b372dcb11116870545fe5d79a754d66ef2e5ab263116e0dfe04de9bc329bdb0e78c47152a0b92d731131bcce0e6ccc7fabc914275f8ca96d9bb977331835e685)))
(br 173
(br 207
(pk 8 29 0x18b5fb72e0c26f24f14583c03e3432015084dce0d5332c1b1c729a14ca7c18e8a6a2c7d17318e59b9140a04e0c975fe588e1acb6eb0375706ebc725b16a5f2629a7b9c871307ce0c16dc4ba5bccf23cdfe5baade5b9a439aca6f3219285a1a8ba692e14e01cdd643cdcc0aca551f2ccde6643908e92d6ec30c5df94cb75be6b376e4429310f97762fd81817551a637f9e6bf5bcff29a3e7e0164a00ab325bf12f2dd68f79a85ad1c7265dbca69f97e9e65a296c390d09884ffa9c337ea6387793af064b5947a7eeb835e6bb57)
(pk 9 25 0x1ac16d9e58361c0d8e43b1a3c7c092c0565a8493bf2e68f6e0fbfc0d05cc5b72211a70d2f606227b3195c8a47eaeba667fb8347cd2dd97e60d78565a84098ca175d5475301db30c7da61d7639319ac08ebcbaf2fd653f02ee9773300bfc87575be6e32c62f376356dac98d9b604425fbfdb932edd334a9e4bde643bcaca66a68f34c06c72dbae5c565db8b7d53330aff22b8347d4e5bafd656f17e4b2d521a7e56e2d4b92a2f1cadf649561e597f3f0159ad6b78253f5922cc62fde360604a19b8facd17606f181e0cf1cd1ce58852a7065a1573a2e4b8c5ba4b10a8472ebde4be1cdd35917cc9aa18f0d687e0cb396a64d4fd5ccb0fe6f0e0545cff54e9a25c84e7b775e6197f3f27a54dd5b79a3cbf8e598e54cf2ae4728409780943bada3c1bdb4ccff5bb55e68f29b1f52dde4058181472d3a7e595eb18531d6e6702510a3e6981a9a66383674cf2c17a3d647ce0e694d81a6650f5dd3728f31b83a348ee0d2c1f5700b6fe61b25))
(br 109
(pk 6 15 0x5347bbc30d5616cb4941a2147278086d9ba6b8877a59d4c98b7390a8e02465ae29a4fbf)
(br 179
(pk 8 29 0x14d2ebb60c85259de7fc9ae2c1b035d8ef8eeba84c66b2ac34537b2144b2278e67aa319a614d2ebb21426474b035566ae06631a72566e026fc45e4ff758bdc483607c191d5c7155834ae16434799bbbd3f3195d1d1ea10a8096d342ba3a5c93fcdcc602a345e8f707d42a3567fde73a9358c7f74b5d81325f566d95d2e1af9ba8d31bbc5e4f2da3cb7e0cae09cd25c06662b4daa8631b4e5279978968547868a7898c12bd21a3f8377b375bd3f79116310faede6a10b3e0f8a7a395c973ccab0d4dddb388134242f5c9983404865b25c3b7dea773303058c4451d42cdde321d9)
(pk 8 31 0x1739575a145d5f5d9d5832848508822f6d2c0576eb8472e84e3ce7525c26e62d50d1a2d35bcd174fd7a1a25a86cc5ce86391cd3dcfbcf2a16063105ccf292e6e76e485eaf3599c66a3bd8964b852a151a42a5a2e5b75f8897cb95d52e6f25e1ad42b345c114bb8956b7b73fa9680aec2a574389fadc7d51efbf3738f062855cce0788b0d9fef21f3580d5f3feb775d3342f8fff8c8d962ce1f83224cf3732cbc8e1afba4a536415dc59b914b2daedde02b2758e47464d0d2e72d317b836332d42afb895dd73071e0ab636596684ae434cc8beafb83e275f1a3910106a4aef53)))))))
(br 165
(br 173
(br 125
(pk 7 25 0x1ce4db24f2a7eb27b4d81d6f0289f06b59fb8e1f751bc36e7834cf2a125958e08d20c9645e0c1f6e789f33884934fc8bb9383998ff0387349a5a61350b4191130d3f108586bc4b67b98956be2fa6c13e0c715b92547c534245f0d107ab3839991e7e085162fba43c67e0cff2d532f66ea579)
(br 75
(pk 8 32 0x6b0228ba133ac80536d3500fb4c0469ad62ddaa72789f614077f84dbe0c35e33da7b9e58b253f7332e6425919ca568dc8064569649773cb798994844f658b86bcc5a2e52d595bacce018c443818cfe316fe0d4d7e2d0aec8c54fa1cce211f35e392f9ad2d30d76c38a07eb85e19870c945a6a65872dbf699095817d256e514b32e725b714fa978e0e3bf7943e6b8ac02e50fe8326b0245608d5d76cb6f73c75f2b73c7e6515d91320e421a2dd7b9cc345e3df91e7e20609606a9d0e026b9d7ae48b9cc39958858b11181f5d250aa98a68301c3ff9294c42ea8b906ff2f50a66b757e1e299488ac945a6a3c42b7df1c1812a2fa2e05ec03aa01a500f9)
(br 139
(br 95
(pk 8 25 0x92932eb87c2675d425ad3dcce0fda62dfd810059d148b90f45c11a64ff6525a9b38302599aca853f3389990c09fef1e9dec5cc083899b8321dffb75b903a1e00cbaf628b9a5ba87d4f92e8781cbb7b2116a1eb2a63af629a73d97168b6e20c8a8baebb6b98237830279a2b5601a6d425a928542b0accc4dd92d45d9f2643d348642338ce8a2b53e33ee60197fe1257283206ddb4b24a05542bb4d87d9c834524ba50f6ed8c9cbfd735ec52e64b22eb533618e0d62cd4b88bb0dce0e08b34deeb5312c932198ba848bdd94cd725dfb131150f6e87d2a99a2fb8303dbdb62c575855664b2ce67c19ae5a2150808693268325cc3e0487869c1d917302967b35c032dc969a6c578c2e2e1e0d2121c420e374ffcd6ff39d32e0c0e0db7c7)
(pk 8 29 0x4bae6eadf2e621c3e424cc95b9375fe9fd99bad7ba84cc94423f8d31a726eefc3c29fb3508fcd80eeb1710fe745ff61643f45dfb9285862f1a9980cabab56134d7ec620141bac56498fc3966c503e7b0b59dca6ca44f4d6e7b383e27f5f1c615342725373c55b94cca2c2edd4e18f5c47830dd1f6b2541c736e16f1a6c0c936be0d0eeb99c8a2b30c2ab72784c42fda84dcf3932ff1bb0f39530e0e4a4720c1ce6d3a7e9634e167b2129060d3928fff0fb79362a2b50bf65a8b815e330c09254b07d1d0fe707ec513392a4c028a13e9e9f83eff383b7bf13f5cc56310b1cc834d8351c44a67bf3))
(pk 8 28 0x21edfebb3715aed177925f929fc971da74fc10d6ee42abb799a168fde351537349ba73fc961154affe576b2eb66d9061f671b99a4b25d650f20c3f6e0f869d71e25031e3cdcf25f9802eb8ae3a4aa122811a9988562bc9c1cd25d6ebb69759079400e4a7b3392e4543add4a19d0736cd17219ee4b0f13e3561edca66732de9ea340ae6a6795e330c4f93d2c21e5439ed141fc75090ffd8977f21f3f110b21d3318b0350854afae63129549ec450c8aeb945bf64b9fd6f853831bde2a66a125b0af3606b9a7eea53e49291e7e4542510f0bd38a5667b1599cff64597b5292b5f5e817fb50b562b1894bae618106e92f7fea19a4f111cda73d90ff27f0b33a8d4da3b5c0b18a0915a842ab7212c781687a7ed3e6eebbf))))
(br 119
(br 135
(pk 8 31 0x7ec55f79c18a89e0167e531cd32d546d3b28ab6f9124bf4468e96298a68c545371c54c80c1878ab13089ec6abda7d088ef5b906999b634e6a56c29362a133af5403113577de5427beb8f6a175c0e2b7b4c69a0a3a93af3487bae239b829154f77b8321b4e1c59f986b36e8e2cadd660df713d9ec2ba869d0966a4b3cdc2a05bca6d99b91187350168af29951a933ee0513e99558c3494a50e9631ac3d5879ab1c75d2e537a75e49a4aac50e27dba6d59bbc629902bae4b4da30ab45494c2b0c2b5269d36c7feaf399bdbefc75d9eea8ef2822b115c55e81c9784fa2b30af643c2a6adbd46a7f7edf4122e2b4633f0d9)
(br 145
(pk 8 29 0x3a854d6829281c8abf06cad972b6f915b1ab327afc4fb72c280bb15666b13e8706d6afd6d8adec7b9284f838da8b426505b727b04a5fb5e10f2b43b55ec965b5da19f57eea2df3c18625fcabcbbce620bff4791172c3cf6c2dfd29736066bd2552b8303bac70b9f987bf69290c15072d83fe0d3675a15b6a522a3d4c474ca7f0f520dbeb39e4072b5094e6e22ea11cc1bf1accd63966e0722a7ea57df37ad38071aebd34d0e04a8fa9c0190234f35f0d35358ab6cced51bb4dabe46cb99582a787f901a1cc599d7b7e15854b66d5d98b5f96ae61b33be85836cd76e577bfd7)
(pk 9 34 0xab14ab39bbd8c5dbbae3d812ce13375f912321a142300d4ab9a1565d60b15bc9952d715e581dcd1750bf66ba0885fb886b4f69f784346a5793fd0eefea372ffacc2c2beb1579b84a746575f75efc11b725ae2a337d093ce11737511057c1db62ad9bbc6d3baf4a5fd8a7dd0d0a1c54675f29fe750b014cbd852db976b77b295563da95d562f90ad0c050aafbad4c3c2598b33dd700c37dbb8321a14c32788bac1646ce16e125a446affdf404420710bb9159fe46b9b36dd6876105c3e391ca4551ef319d0472618add4fba3c3ddea1533aebf2351a3930c55b57372853dfb7782d1ca6f42623577a7215d668b26da1c1677913392c9f90e84452153f05b4e29a6d8978710aa187bd8161275d7b1c10a967988f5e85de8e75e1eb72989692b0ea72dd737dcdad5ac535c6236beffb09867a9deacc969b46169ff6ad9d7142a8794ec8bb558091737df1835eacaec9e4ba382c8de6ef7ec96cab70d7f575cf630732678c1813fde318378d6c72874fc1646cb0f1b)))
(br 125
(br 135
(pk 9 31 0x3830a401def06955cfae7fbe9567967847a9d70a8abf242b9d68b68d16f73f06054fccf2df7837ba89f07be93fae0f67b9c4f55a4a5bf29060a8f9fffa815ad32e2b5e5cc559bc0a1f65d39d775ef4cc41eaf0639c1e4f6ab0c4f1dfd6998852f83f74b36b88a4db4cde5853fed5494698070e107de03f83830f21e07160f75e0faebd09f55a679b84503f9dba75ee642d08851a43e1f8178343bdd92c9d7b9a5887f067064b55858eb2de29ade5ebee4336cb6d4dd7ff0f00f66d9bfc8d7a58b8b03e84cba701fe294373eb997729280f3ffbda4ad283c187fdefe9c1de957fb0dcc3c269faf539e92bcacee7c73835cddebff2d438deb37ed1c960b1c181d0e8b8a6ab73a78428a2ac140ab3e4a75f7243a59a75bff625e50cf4f1f10a617ac4f96baefd8ad9b65ce5f25a4a0f87852dd4f2e6969ad92f)
(pk 9 27 0x472850ff24b059af45f23bae6781e6b94a5f2ace0ce0c9f2f92c4b6b3afaa6e79a662dcf81acdf722bc9ecb43e214a859abb91ec35cab3dba61b720e72a9682ab2b96b89ed55930cff2fd2cd740e1e4714f06ce3ffc3d2a3611d58ab0d3680f195b7373af365abf316a36f48bea51af67a1428ef8e87ccc225cd2af2a545d66ef35c130f21eb3759b4a6e6bcff4aa921f1d332382e1c53a147f529405a0cff93f1fa0be52a90dbaca67b2d12d3c219bb212ece844b5993fae2e66e7a2a3d6fa11bc3e29a79ed36a520c0786b8362c0700e97c1bbd95d70d80662cf6b8afdc706db99ac8302917864c5b834b6e4b5367b12d36dc8e6e0d4986eba145347f51738e47ea2291d3c1ac2d287ff7ccc33e3c94eb9ce9e165cca66b7efee08421f2e05439564a85ba8e2a669edcf06159fe75c2d1e8e6b495ad3b33af9462c607730b752e71d2c27ee9ece0ce640ce8b6b412b96787d42ea8525f158c5a97acb98d88555a669283e1e5082c1a428e68edd59b83132f))
(br 101
(br 197
(pk 9 26 0x5cc6bb7429b42a5a06a31830b1ed568721f78f93360e1e23c5d0948f660fdc503454ab11368d88fc8a77a75e6cb709aecf6b98882c8575d672a8d037d7a111e1e963c8d956ca6dcdc8eca6b5ccf65592c9b47e62147953655bf5cab3592d2e5baca3f06fda68b8b16e1ef29f8543b7959b9fba13fc9724a29a4a8a9fb9c3b69b94eaeba1d3f9ab540fca6f62a66de6e31b0fa119f642109a6843fb43a87483cb7428d3238582642aac9a6b956f2eba7f6292a5a39369ae29f7acc6553ea2aef4854daca33add74d43e22e2cb453520d20d4a2d224650cd8e4cf14aa532a136968e6460bb22d20ecc6b5ffae290646eb98b2d4b2c92e382a4bf79d7fd85b42dcf03cff75c81a73d6dacd250590c1a4b7120d1e6834d4246a7d45b7b9e75db9e3675d321b47706f646a5183142f69e420e71c063fec507e69875d831f89f4c9fe8bba85867bae343e7f804e53f4c80fd064ad30eda91a7c47b05a39fe0580cdd14f07c4cdb1ee4b0e3fdac0f9a13f88e4d67161aace2711fb701773237ec9b1d2e1e43dd58d78c72e2b75bc9ef14d711369684ccf0fa6d42852f)
(br 203
(pk 9 31 0xbd0561e46f303c26caea0d915ba8d4d937355f4cc42af5aa16f24dd9085eaebd080783284ebcd05a3bf65bf7b83112b4c9acf4d4a4a109f5328669c1db943ba3b65233e4a75ee650b4e3e5cd870f13c6f13e9a8e5ba1f1125eec53419734289a8a9c1dd9869914e86c98d58a298a8090dac7062a3aeb68566419490a2616d0f52f0450af26b592d77855426d43b83cdc1eb9b36c04420b1cbc83e4cdbd58f065b13e21dd7f069e9b09baadc01beadb2d79fd9862f5de67b37997579c5c3966e447dc575a666ebd27ba9fe92adf4e178565a6054729e87559de4b4edd1b54079ceab2187e2f0b8be78792e4296b55d56652cdc7342279aacf29b29f87200a92f03dd43939cbe8427c0f19e3915eb8733f1d7969cc91872137ed36a1d55318699508c69791e9c857b4c45cddffc72d504d569feef1)
(pk 8 33 0x33ede1e1f2f7d2d1785472a7d53a9a3153a9a0c34f2acd333ede8ef59c5c61fed33752581fe417915bc69dc50bd0fdd439c57b351b9e44ab5eea9f4532fb99df25088d5375ade525a23c6b596e09ade9424b3bb1d775f9439d72f048a496d74216e964fa52d057cd91485fc542d5431560bd56259aec1acda5e6ca99a090f21ffb7979b2b5533b7225cd2efb9437a5cfa96ed6dcbae160987d73cdc1535868e36eeb8e29aa705a84839a0892e3065ed6dcaf51c55e6e853f6e0d0e6b750b145c9e45ff66b5325a859b82d040842bcdcc2adcf592343cffabe99a55e60d3cbc68650f4d956b148dce13653fd6e418d36aa38bd4dfb1b)))
(br 95
(br 197
(pk 8 28 0xeb8433887f1aefe0c07e6e33dac975282d7f7aea3aa5e840252ffea34ab77ee4e22a2d2f2845e0d9a20c6c5fd0baf90d7d721a3034a63c9a706a4f6135fa8d75d9b99ba163943fb08afc02eb9b497b9b83606a7c1afda3dde468e961494f06da5e619564bae601981cda8d50969ec72cdc6b259b50af22142c03aa1b230837be217b3c259565eb14836a9ec164617f130d7a094fcb54692e9b9510c99ee778c3e465e5a7b51acde3c2152d0ec973706a104a6ca446f2b71510c269fbad1e0950a4a5bbd33a684bd0949785ef236010d0be394241b3c01e5ea48af21b231c8354364e3fb53)
(br 123
(pk 6 21 0x5b6ba666d7559a9f3dbbcce9fa6774972988f923815914334ebfec21fe6e6097ec9b7764b8d37b275d4c8e061d2d366e43)
(br 134
(pk 6 22 0x12c8a1644a4035914bdb897355986131e41217262d9b64b77f060f1d742de8445434c96fa4ba6697da72daedd79a5fbfe5bc5b098e259ae9b2d36a3b380f02a143b728f)
(pk 9 39 0x55428ad50f663c1baa85666b96dfa66d3cd69373fae75c0697dd70f1e28e53f509ecd70fb728489fbfa706ab38326dba84d4c45a9fc9c1a2f64a129b74dcfcdb3fda74946bdfa5c7b5ccd686dc99c373f548a9281edcc3cab25c86fa0fde7ae6d35c87ca8b787bd99d364a92b0fa1428d399cb721383e233a14f68a41a665e6a9d72156da66b2a50fbac9703cf6dcf7d795bd0e43d4b54164426fda6dd9d70ffebc3c237326da4a68b3839a50e9d9b6435d906b20b6e4973394d0eb61a65cf5408971e16d0a07c70099c343f6679fb707c42b0f37a9f5ff935d722adee67ec69d4e06b58b52e7062339e16b3ec9d68643d0a35dd90f2552c26eae0d4f90cbc2597a1c62a9f36beeeb4be0d2184d35d5253af551759b8a38f92984deceb029b461e783e2b9a3ca6706a542929acb6bb0b44546f068510b1cfda185bb750cd3cdfde9e462d5f468cc833feeb7d3394aec87a28463996a66d65ff950948069292e97cab338a5ec26853cb834bebb00db92acce1303ca48aeb8705ed6468b9b5c18556f30ca50ebbb2214f71c43d0aea6743a856c9b7a5b86a3c77cd530109))))
(br 89
(br 123
(pk 6 22 0xfd94873ef36afd7318ba90f5fcfc8514a58892e2911cdc863bce69f94b37153fe21654bd7b3f65dadc07752a42d081be6b253)
(pk 9 31 0xdcf07c2cbf1ed33ddf8e2ee7816e1a73ceba8b1081e7575d18ffbae33dec0fdf37d0f29aac15b3c467baeea525b4fd0e6b29b7c42a154e468638dfbfc469b6675d86b106cf1ac25338781e60dbeebaed4fb566b87c6bea43d68835243d2e674d8e0d731facc12d58129febb35cc1948840f75c40f7f3733775dec9b29bd1d733efd0a146adfb4dacd42cdde2afdbfc4b2f63df5cc19641e8735949fe42533aa7eb2dd0f29fd1646ec3c68be0ca565e34be8e7bbf5b9677cea973372afae6d42bbc8c2a0cfc1a159ba7eef470599f7a07e1e8c931cb9edd325c5adb05bc52f6e67b20cce2166e7f98303dd7299a10f476e4db0aaecab113fc4617fb0ffdf7ed3685e637d65b9e42559ba8c5c1932a61e30cacbfa7c8791340be39bbc26e0c454fa0c55b12bae383bf13e5bcdcf612fdf7a471196baeb3bf3f13fdfa100b733fd6ee0cf65b75c619bd42a37f66e79894c331bfb16d36c38b2fa7e0f37dd6d5bcddebd4d7ec8dd715e2000e1fc1f109f62dfb03c07dedfa8441abe16cdb24ad63954e5fc775b7cb64f5d99c430fe4e0d34c1a843487ae67500e3a9f6acd72316fbded35b83434ff6395d8bf872345dfb1525cf62975dfbbd08dd7c42ce3426766e6b21f5381))
(pk 8 25 0x7ed36a11589fc4d7189fb37ae68de467d098387948e28d4296673adfb099d6964185833ee6d5f1b23adb93c26b34d9688b427f9436443f830b13d0f234b016a1e27f84cb4a7fb3abd978f2a1534b84225ca773e3c41879a597e9d0460d2eb6cf34670c6bc37fa66fc34dbe9eccef2ead6793d90f46f33bd4cc1a9f509499f7ce37a528d3a2e5e43d094730994a6d8520d4cd3d0adb21bebca66bdeb8d664ee621e4f80fe0dd4729b0df424b93d832313320e1e7b45c7ba125f109f13183a7cebde8d7e6850c1ae6b24335d0a7077a7071e5aef25c8eec60df49721e851b)))))))
(br 153
(br 164
(pk 8 22 0x5f86fae1d4677fdda227aac220e598584cce67a8d0ec92906ab9a68d7c198310809d7d53fe8703a58a7fb02fcc3ee8c6def65414d49292d537f00e4535aaeb9fe0b307be29a6d09aa5a3fa5b287783428b3d1344fdfd1cbf9f7ee7d529f846850e6f8e483292783b49469d7d0a1427b3c105736f06d56e54e502607117dd3575e27f830bb62c42a6d79afc36c075bd7197f7342d6eabefa8b80f5dc1f789727bdb21565171bf36cce86775ddea7cfe442a1bcab039b5d70b0442d03494ebf5efa8ba5f1)
(br 170
(br 179
(pk 7 21 0x10f1db1fd0f27f10fd66ca2f13c7c322fba6efdced9b4c878fe6876d9e1fd6cae24f7d76d3aa79a021b06f57e9aa851abba9ebf2397b69aa8786d82cced3936e6df110d761a15c319774ae27bfd905ea5a2d571f321e299b247d3fb4e9a9e6fa2b5699653e85cfab61f8b77313d2e40acc269287a98b67de1e2168d68870e1f1729f5)
(br 119
(pk 7 26 0xca22c6bea7e1b6d594eeb9c4517438179566132aecdb0b7b70f15fa967538da929622ed7bf0f616a9c96fa826d5cd6cd256c8dac6b754cfc370cbff314cd773b3803a6856dab9fd1c35a4cea826ce0213f64cdb36a79f7a92c8efb46a5f577391efc4f83c4e27b6a9c5be4576ab2694c6c2285)
(pk 9 27 0x7b592acc3e22f298e2537598b0fa1d539ad1decd2c6f12999ef6d59c35dba8e546bf6b2ae09eb40315a55f77b14b6bab4e5e10af6f354e6b9fedcbe87f540b1f405abc5f886d9f4b639fbd173aa75dbdcd071a21317bda6abea543a73cab5c5751b14ca59c03978d742b56b14366722e1790bed99d493c1a72f9ab5c61c428afc61e10bc5c30558fc36b48f0f2159e73a0be569b4eb8a670d8bcb42d1f9cf50b9e1b8bfd3552a6d352b282e1f73accce2f0dd912afb1779aeff601d0b4691026474f69dd4ea16577b02354857dcce53e37117914ab690d5254d01bf02df51d95d4a6bf21e0b68cd3390f2b5d808a4bee604233ef9103a396b1a879527a69651ec5046fee6021b0176c9ebba50595644ff846c508b3afcbc256e616afa2e7fd4f8c5a775f512a3165e8cd5f2148adbf32c5fafb935b52c215650f35959678b45fb05c103ef96e65a9a08ddc74b3d934d64b0732b5c1f8f8969e2d025e82afafdaa2e65fedba96d4ad10b63c3c2f3da9bec9)))
(pk 9 33 0x5728baecd6a9c6f22d3bacc34fe54b9d938a38c7289522a493f71fd76ce3f966b216eb33d4f915f74d7145ca34c49e5267bf0a8fe02c77b6316f88e15d5e2efe0c3faca2f2a9256472557ee0d4f8578f5c0aa38e2d7735688f0f60c8e0b020e6a7e312993bb4da2b8a7fc598e0bb9ca8d6b4b6c54bfd3934add7529832adc5de5e3ef768ec28add703b55f5a2a50bc2d5f0af988bc70abee5abb0bbb98ac836882e497b0a7f75bbcc18134eda115fb8acc1745c0562f517eeba9469bccb4ce2f2236110c51c77dfe89b5f7fd9f7b1453d58477c266bbae1f7986c9714cbc2a0a8be680a31d135fd5f35ae60b0a84cce43e4ac94c879c874f6d17d5f10b45731f73bc54887fb7a714c92d039942c8c045a8b8b54cbcd3fec2f490ef10165b3c1829b2b8bf95beeeb290fc5e6775cd6dc82d7349ea329d3fb6817def38208ae6b1436117f7dcb4d723f52fd1bae1f3a9d8781f913faedf7230f8ed979a14ca0e2fd7f0380bbd2aafa4ae620fed76d2fa3951a4b80bbd1724f57b66d0b21f0e5fb067ed9cbfeb88ecb542122df248541602ea5e411b21e853f7e68e5ae2b37b)))
(br 158
(br 141
(pk 8 41 0x317b6a136bbc8359a64c1875d5de9cf5ffaa703b489f6899e6978e0ce0e48c5665e41a8564e1abeeb6930682bd650b79be9ff792aca629b83460c783d382de1607e0c8cbcda60ca6a15eb4956f357df654490151f076e54e298dea8a60b239983172adcaec3ed394bdb4db56a12bcd5c533c7140f9215a87c979ff0bd06a502f09b49b6641eb778afd4c1956d53cccc2b46535ebce1c598bd734fd6f7598b13e574395aec7535863c13178240f4d7d4ccce872bb577cb9a09b4c19ff4a9261c01910a661b6ab7c080158d33d0cf069579b9d93ea3aa5adc53e53ec5f0493c4facaed2d369cc18561cc571bd81a58ebc1b38592b646d52706cf3833a1d058f92be62ae2f8ce624fdc1d28ab419c1c10eacd9e112c741c9b75a11d5e6748f7c0775f285)
(br 145
(br 173
(pk 6 26 0x2548edc5a072b0f229c1dfabe477b21e83016dc714cea521e743afe17fb6f2707aa6afe8756c3bbe7061a95cd16df697981f4e9989f25aedfb)
(br 177
(pk 8 28 0x79efe28e56ae831ae3670cff1db478d342fae2b2c3c87e9c2bd1062ae7b0b069c3de58569da2a7d35221cd940e9679a9c1ba166e65bb2ed97e86161dd4c1e895a63da0ce191f2b9c3503cff4fc9e9cf1b52ccb717090f652bbcd42b35b64b6f9b4c5b9d768f61299d0e6a503bc685f66e92b831d00797725b67b5281ee0c2bf28f3fc759c651b69da2df21e0e054fd1e9293c9f83edc12cea0d1ee77179bf)
(br 116
(pk 0 0 0x0)
(br 169
(pk 4 7 0x2c56071e7c665f4f2367b1d)
(br 175
(pk 9 28 0x25417c187e3afd9586a78b667069ed594adb25ff25e1b2d9961c4ffad50bc8825f5316f9f75652b3117f13e0c5660520c739512a5ec24b20c0ad51d1cf846c0bcafa00fc8a9f57560db9cf63afe6aad8dcbfb577fa88c3c2b1ff83713d8819d7d13c6c4be7479ae2b87cde00f28ae1f4782c716fa995b13eda3f8eb08965e1b7d7ed2a27d9c106446806a50584b4467a581e315c53390f0506e55ab70618bc4caf204adcf27b0a5238a3a5e3fb57ef5117ed6d9b6e6797d37d36c05f335c92ca8ac7fe0c3500fe20e2227edc37b832d877a94dc5bdf4c8731715fdcff4a4572a7d070f9d5be996e44fa7e7f79f101cbc2dbf8e40f495ce990da2f950e15d172b5cdab7920c44743f2e62f531cca6e295cf07fbe10ca92dbf6d5f8b326e2dfb04a2ecf3ad720fc730db292ba3d95f5e56e3f0fef)
(pk 8 19 0x2debf1e387bf8e3ab94b989bb8315a5a3cd2ae52b88384b7fdf38b68c195f36c8ab7a3dce7fbfbcc56d23fe55bea25b4e0547b2ae65e076c0babc1baf73bcd1e706b6c12fe573833f99c9ef26d5321f84e2b6d17d9532570701cbfbce0deda846fb83f6d6f058bd1e670fbbc9e7982f51defe123f867bff53fc16b773aa75bd11fce18da962e79fee67b1b012fe5347b2a1e22e0d17c0a1afd))))))
(br 151
(pk 9 28 0x2b9edea8560a447305645ed2518a8bacf123856979536fa820ac8df90f08df8482b6704a095d7311697d0386ab33a07ee63acdc127b417d0b34583173e24b6ac12fa95fb831b9f90d15598b46097d497cc57a1290836892c9e678e0ff0695231d3728edf3833ac28062559ee65b59690381fc40701f7d763a095706ff6ccae193dbb6b21a8240f4699bfd1c1f17dda30f00e85f15697be954951d46beb2f9ccc7dd51d6f99dfc6d386b225dccd730c6b87c4c7581beee741c243c4b96f9d29f6dab73a17e1e13652b0ea1e9671655fdccdf0ec70fde7a247a34577b0ac5787e13457382f92a0fc3dce442af8b38cf3dbdf7f0de30d3f6f87fdb1cb0a5584c6bdcc67ccc13ac56fcdc9f87c056f6103b9cbc1166f4aade7f6d0c6adfb66ab6986b17ff3fae7c185fb86e0cc509bcd422f39d5636e13f88a786f6fae6613dc3c87a7bcc8fe8619d1100dd7b482784c25e85f39cd5e0f29e5daace65f12847ab7e1d21f734b21e9e6afd3836ab4a3bc7be4bb7e60bc3651f38b2b273f3ebf82f5)
(pk 9 38 0x1495b441d4611534fc05660ea3189ecff11d368be3a8c463ef6c625634c45d1915990cbbd6eb345e1e0e3834794a43a920558b7da26e41f831ae9e225721cda7fb4a9865e2dc958a6769ff2d59b429cff8069cf52adc93110ea9b8c5c43f2bd90f73012753f02877280fe4da3ca9a7e5373d8c4d7028ae8d94ac4972c5cddbe31c15b83df559170f86cac9a3279b4a641add172b08d29ee57a98310fc1a65668ee730e3c2b1d4903c109abee09465307119d4fd04a4ce23873068f5993e5e05e03a2af87ceb1c099946fba49c3306f3655b85a85330d18e3a6729b84c0ee72f5cd6d9c1a06d39060b13e872ad3f2669e3d93fbf08678760bac2f27e89ed1d66a1e2c29299d93473715623328950b3fd6ea53d8ebc914061e4a91614fd1fd4ab27e9e23821de25ecdcae99df933235b93d6c8e60d94467542c23627dd8b981df746874a8c4a5818d15cd1f9159fea533a7e15baa3dc40e753a01b49ff942b5cc2d7629feab2fdbc9b4356f8061f948874622a50dbb981da20b4793de28eb8c7306a1614b13d42fefad5))))
(br 154
(br 173
(pk 2 1 0x1350f)
(br 119
(pk 5 23 0x1b94d79b288d4c62eb86ce216024d153dc153ec2b714fbc968ebb6a99684d6df)
(pk 9 32 0x2dd961e1f2b80965170576e5b915ccad333d4d850714d0e9e3af1eec2983fdce0dce99bff95d32675f99f253686b228bb884256966e89bcc997392d2a39a6dab606e0dd72e68cb5de8b983189e6beb7118bc1c45e1e16057f38d1ff94036e4ca360fad1185ade1e53d51a3422a79fa67037332375d764cc55f44717bd38837c3c8b85b44175cc88d0bc16d65bd3e05dda3528973375c99d099ce37a442be23e57a8c3601adc560b50825f92bc65163b68ca6d50d92e1dd7111a62b50e50adfcd1e5177d11c775c2a1f0db5bc16e71894c47e21ba10a68c88da5e5721f18aef839a43c7ea3564ab77bd9345ba343bad731ae16ae5de1f4cc0f878b7425ba9ac9e4b4d647d716c6c5e99e75cc516394d61550a66ef43c3656237b5d8093da23583c1097e1e9287c29d7699a3cce8eeb6884c9e4d07799735321eb28ba676e797b30adcf54edc88b4951c0f108e2d1981ca6864ae7bd52fd17bd0d423f4cb0f75d6ed15f95c7168ccdaf333f929b72950d5a5d6fa558c565331b00ea65659028c2aa16f848962f710fd2a0b7346b97b6b45ce4d8799e842a22a3565c1897de43d68e3de2f535fe1)))
(br 173
(pk 4 11 0x22eb360660696f351acddc196bae827f)
(br 119
(pk 8 38 0x7b79bf518817ca39abe5296153aa1fe4f675671a787d8a75eba849bbe873aeef7b6ae42ab15366bfcc12b6c0326ca80c6e794734bfb8059a8750d28de25dae3af7b8191c96950105dedacd19b4e0bb73f3fe018c55f0abc4a9b049ed46b3750b69e34fd66a60c5bd4792ecddcea34ab3d8550f36a84cff442f064a8247375dc199df73697fd57a2c5367b4650ad0777cc5806133dafd732b93f8bad6416003e2ae4a61abac36b5767b1d358dedd13c2c0af34d986cdd6e42c1)
(br 164
(br 141
(pk 8 32 0x655c54b4fc210db24cd6a17d4957152cb9b3aec7317152c2c04d732b03e0cb98f95973f31c06ee69674e0c1b6d999c1bead1b5c1c121c82a66c3a036c752cad0adf05d33415bbc96b83b2658f3035319e820853ac599dbe16eb57d1e535b854a4b533d3869d39e1b7e6151cd1e964f29bcbee8c0d5aa651b627c9e1f0b636a5a2b8a38668b3f932829ab3f0a46d8314a9a3c48df384533a15f071fbc3099c2cc1966754a96a16f9858635d902e6c36fa67a1ca5de02eb57d1e9994c24158db33606d5a2f9e577733ce8ac5039f1d0665b8aa57d117a13a23f7d99818ea55714ceb74b0ecd942b4998279463610c949b10adc24af83cd)
(pk 9 34 0x1d731b6e46a1ca35bce54b36b575f4a9948884ef10a7b486a114d329b486adfb9a31adfe5fb2cccd2ae11f78acb52adf13e4f4ce73d1e3552f0e25fd413d846742ddf1cb73cef460e18696fa9f8e5429e08a34fc3acdc4666fb730e95f28bf7b9516c10ec7f108efd2a2152a3cf60186a82fa02dbb38f63aca820d51f5c39778472adaee68b7ca162e69eab099858e9acab6502baecddb950a8d592d81d770708d13ef5cbfb999e52827068c9633bdb3bc4fadf1d41a126c66faa01a9483417d76077982c75853f4b16d1ae0cf6d4817426789765d7049101dad0a01685d516fdec0ca53336a85d73d839356d657623e0c9b94278592d9533779580ea6871d5fc7119731d02d050a6792dd699afd1f2a551e6b5daa7495be71070494dde04231f4f34bef3ca3212c71d651b7db1952ecc4b4b86f32b5e841ce532a3bb3bc8d432a230ea5d2a37a6652a636bd836cd74a90359a2ed19b1e685856e8bacd2a6719fbd6cd14396081cab66e0b1b))
(pk 9 30 0x66e5c5a1228b8c53f2663150c715973c25cd330d63f21f732877c0a44b9c7ea6f8bfeacb0f4ad8a398e3421b6a4eb94f99736ffdccdc243175e0ccae2da6f9332fc8dccc1973c28e7fec86d7553eb3529831cd730b0ce65c36533689834fd4aea39c727fbee0c3439f8a7e45159ae8450fb7d4da0575c160b8240b0d706b98e6b43104a9f7558afba32e64fc188c7285da37319f3f15a63f20c373cd361435b9bfeeb973f345c60e877587a9c4a45c9b9942b3aec2e78799ee643f4e66f175b62f1ede50d50bc6df03b588b86849d5186f2679bb0b1bc18ebbdbb9f8a5cdb42b38b69cce2a499836c8a115f7c0e33c63732e63f27b83eab6d64124432c3c36dc1b443f51a61f5179af7b643ecc1222e239bc505d17509c77ca69f003f28c397d62853b45251b6317aa1abaeb7eab2076fbcc125222e2399b639d))))))))))
(br 126
(br 165
(br 143
(br 118
(pk 9 29 0x65290a41edc8b41becd48f96f559ab4659e5b73570c8d553c499adf9c53765b80ea53c5332295bc9f1238a9231374d452d6bb78d0c810a47ccf2794dd35b52cc52d667bc6bb6501234ca197393e3c92379ca24de2641b8a65ceb552b78ab2b650ac1e2dc7d0a1bf5499926cdd67b6b5f7410598a09d4883925581e56983e85108ae1c52e8b416ad818ade299e0ba7cc0d8d7dcc4223f0cf49ad5d78dc589aed4842a9378a91b5e4918352e2296787ff7631a938f13ce4b3dd73ad463173c8871f52e2a9c539499911ac3eca46e7018f188a6d473d41f94a3d8d4c8e56a448f67955a254a78ed83f6bc8f27f396f49889524996fe72afa8abd539dc5191f261e6543aa7148fb7581bee29d55b918c56f75e4cda8de395b3a80eb52acd79263789f12a472b36d31a92678c68993d81b896d4b54f6d664655a194d6d6f453ecf1666f755a96c9ee2a4498a9e5677a13d4ab915af5e56f786bf9c2a3db215ad769927bc6a4c6e5710c4e447a9711ca650c9afa7c49d902a9314f5eb29a9ac0e876abbc9eb6b54b)
(br 119
(pk 9 29 0xc1a1d6f28b2df729ee22da58cfaa307629b9f1ae2bacdcda96e0ede188b09acec9ac88be9269e33f458deb78c5bab3559ac4aa596bff9d655e340a3103b3759ab143d36e73af33cd21e6f2fff89ace4279ce6d934abbb0c1b4e873dc951c679acdb7381445063c4b073dea60991ef1909c3b7188976633e1e12e3df7dd2ddac87da8a7aa39d9e6f0e41c67f14da3149b94b02112d43db908cae3c8a6b5c51880bee018054f516c8e6440d1ebb615ab9daa992280bae48932a7b743222db96a88a1c0a4337fe439cb374dab114cd2dd0e49b72ac40ac18ab3076a75ad4ab27d90278d13e04c6acdbc524f4d997389f764d11692b4198f890abf22dd9099e756a7d05d6b57799e0931a5aadb5e75e81b7433cd599503f5ab3bade5ab04c92998196acd252a445bd4605f13eb6891bd1ee74396bdb02956bb28b24cf152b66c0dd487b51660a4528b6b1835af8c8766e045a8222057393f8a927)
(br 111
(pk 9 26 0x92274e78bc56f6cd5b2155add189b14d456076a8c558b3716a1487f23f15f33c9356126ace60598924c5356099524f90ad999b862d789859ca81dac3e34f66d7d3e82492ccbc8ef4f204eaf7981a065f72db898316683ca37b3718bbe2e66e5ada4959779247f0f04fb56a7229e41ee260cda2b33cc4aef0e66b5b16d2cbd0709db8b50f3591bc91757c9d53f53cb99e950e7f745df5ba1f8bc4e0fc6bac52c5b6d18a98ce2dd9ebe178065c5332148c16ef9b1681fad07e6d0f15ab177db84d9b82d2b87f523ed57675caf67b4c39cd96b9b85327071a69284e39a947c78c4bafb3915f6a73afc85e833d826c19e3ca215ac1e79b73d8545e9998301665ba4b356154cc4cda67b4e542fbb4d88f4bef2d51e1feb6613f10c98997c3c990fee433ed426c6ba9681624f15c5817d6c070f98d5b757930687b8eaa9)
(pk 8 22 0x2e4f19789cf1a90280f463785e9227779caa72ac3764a5f330c19ca6b0b74499bc0a52967384dbaac4559c99c6f1154e4dc2f78c6f21ce444c1aa70bf280e4255af4dd145203d5646c28696603c6f3ff5bc92a9068962fc2997af2694ee85a62d24ce422cb24922e4cacdd6f4d926bd77bda605178fc78dab33034b04d48e4529b214837d6148d66ef1f181a90d1ac8b9455ccd0fb500a933031f3035229e73039b07daf31639a1fb17b4c4255983228e445e496c267ad303b7834952ce072625e2ed42e5ffd35240a379690f8f23d269a873250841c05e73cb926278904d5654ea7e1912ad1764871177873cf36294d472ef7dcb52c4979d7a291364cef3924c9bdd16a6c4553be1ade2541f249a69ad7af4f))))
(br 140
(br 119
(pk 7 25 0x1debd562498063873e5ba27dce4b5aade134ca49487934e25b95b78cebb39b9f6e6e41c8e6743254966722eeab5125b5ba32ca54c0bee2153cbb9d131700c0e25cc917b23cf9f5e24d45893a7d484ff7a1914811c938c28bbbcc593c78e3d79b)
(pk 9 34 0x2589c1a6d57d3375be8f71718a6adca4a17b396f1cb7bd15a1c03a93163dcd89eb4e188b0863aa77980f5b35b726704957a45a0d04a396e4b4761f3ca09893d2872da4a8e1f8906f614bf5439fccbd1c4e499c9949e8916e78aea276ac62837597a250e5bf3528364839b5a1ce3a43eca864c58e4b4525b079a59639b457e417aadaa1cf432f22de28709fc553969560e8e39eb8316d6cb6e49a58f22e0717b29d8ef1af4b5ef9a5407274da9f5aa1c2f8f5946e2e72188a5f4cc128f49d270c45b73c69aa700e0f8e60d956adca1cab1bd32890fade39796abae46b7878d6878e565babd53efb8d55ae2a7c530f1f9256c5b150a41e2e03b6841bae49682b5299bd892b7ae03b6b56bd8e24ad8646ea9ef21e5a6e83db8c297a9f18bee2d4bdc54fa660e6071722e4e155e96fca8f36b3c677dd19de53d49280e4fe4492d24bae7359189b5170ab0319d48574aea5e8f0bd196e6c0fca4b724568f65231c90cf7a581))
(br 146
(br 119
(pk 7 19 0x2147146893d80ad1bce445bb637aa77ed85de60d3c47e300a19124fb25fbaf32449e302a44f2d493537611f1613060e651e6fed48a44f11bd1d4fbdee7bc9589f62bffa94034735e820918a24e4597b073ca91efc734214215fe14947b0b23593069e07358bf42f8c72d565b70b216157b5fa25a78f)
(br 115
(pk 8 27 0x35b9f2bf6c0c9e8999010b5b98dc279528275ae442adfaf75883eb94fbf68cc0de415c2eb290169d68476fe31d70c705aa50a56015bd6a6b69c852318956528602c20e48fd7366f35667fc41c775a094b0d910aea52895b9ff07f5ca94f62d3b78c53322172a0adb75ac52375d24899416019b9e41899b781409253b58a07b54e7b72dfc64f0071e495c9b9e9e078deb789b60a1bf1a45c235986dd360207baefb8c535e34c8ed62acdb61eec5559798d2791bad6e11312a65562cf944a6d8064ae775e7b78f8801c98f)
(pk 9 30 0x2947fe0e4f07e1e222da88a4824e19ac4f03d95e638e4e31227d1a75e43a4ca07d4e179a63ee46f01c5e8d6f34aaccaea2151a51aab33d331c8ab4f35ac5236e51260c3e37ade8519e16217ae13ce46fd5052ab05a09ec0378c89e319e6bd04836aac50fc956a22d3301726248f5c8b50b559241e2d53d0a5e03e0ec207accbc1a526f10a2d92a501e39156ac20d05e514f904f223104b032f7dd34f6f28eec75c1d1dd4cb5cbc60b57d336f9e3a9c4745c16bb15ab15954e6b572f197ad4dd07006b5b9e5da191f726503d7e488e99bc66bd6416992f2e2f542b0ad6a34c6f6aa951adcf11d60f5df92ee24d5464281021c25eb14ab234d51b1e5910b72dd01a35abc5e303c8a498e55889f02aa735a69830fa4a072c978b649663a3c8d96dc2d729788956075ba8d3b)))
(br 164
(pk 9 27 0x2f675217bdb55128f1c96d468ec2f02435fbe91833a91074a4f715fbcc41e130aac7662c7bd52f232b2dc056dfee5e9b466435c5438585bf7948ec165a5e44222ad4b5473e4c2075728f338a72c700ea5fc3927a5c0253becdc5b9afeea34935ab4aec5687027943e4f38da85ebbd51da8d3540a25e4bf55a932a5cb611df13dfd9ba14bf3288a6d0a1110b841fbf4ca382cc31e1ff5a52bf7ed1d3c77913908bd89e07838ec0710b54097b7c47e437aed7f9b80327addfcb53c838a372db8e4ef9b16fab7e5be1e3d73cc3e27c934c8851305a3aca1c0f44ad47267936b62cd3de5e310a0f3163905dd857a44f58a397dd6e0e461a1aefcb319c6b7b5a69c0e3bb15ab19ce6152cc2a97176b4accf0ce5a07ac59a9f00c263b6903ad5ed76c0d36eb6540c0b0d0d6044fbbb2012d05add662e798f61603fb2cc709cf27dad12b575a1daa07690db23dda92f52bcb373fc9)
(br 154
(pk 6 17 0x8f47117ae1f03c0bbf345bc6c243113ae75d2b17475cd333d96ed2b9b562bf14d50077632f9dba1c7602b42b2d3d859787b297f47cdcebf9920af17d23)
(br 174
(pk 1 0 0x2d)
(br 173
(br 178
(pk 6 21 0x7b6ab2ac8047e0fd8ab6c8a32f3f98ac40c396f84b3124f009c81cf373e9273cec0d01bb1ecb341a2eeaa4bc8bd2b37)
(br 186
(pk 8 27 0x3fbaf2947911abb5cda476eb20c3e4bb371eefc0e07937ae22d5a8d6119cad333d2a31517269ccd799bd91163fafc936064f75694787cd16a47b00d9bc72ed841e0e73566316ddab30868a68d3370711ebb678709f45d1ec0cfe0563462ed576130219cc5cd795c54cd5f66eeb110107d2e2a4e44a3ae61f00655f038e2d71456874cc9769611103dd641848f6ebe507de77c75e6b280a19ce6b5d88a1d32f3181ccbcf2933b934bc68a5da3ae712058f9a4f6eb0fad5d72969c839998d6502ae68e7b5a87c97751154e725cce76bb71ec99a0cd56775d7fe8e4db2e68fb9e5ba12df976615b6b3251143938ec1ac7f542639655aba812f)
(pk 9 35 0x10d7fe99bae154e781d6db4ef359474aa9f54e1f059153c37541a24ca931337f1727ad40e391ad946fd214fc9506b5038e7af2fcecb22a4ab2e13efe624d17bb1ac2b1030e99bac6239b2a0c6bec98a35acc72f09f73b4b749e9905b09bb340a158b5baf6173978f85f120fcede6a351f0c8659557d7ffa42fb71da8d32810f8981533a2f2afe45c16b73c59aaf82fb739f2a068f51ad59fdd52e0105e6e5f8ce4fe48b8d6077c8e2f65790d3c60681d7315abeeb889edaacadfb716d811cc41b3a065e32db01a665bedc37f3b093cb7f31061a0106bcd1eec45c8322e9499e3c0cbc6769c767b75b56afa3d81a66272068bdf946b0a241be4f301494f3c20790d95bebfa523a68bfa8dc8126dfb0aecb641bab03cdc24acf1c5b226fdd546809258f22e730089b0bcc9c9e437f523cbf88a1c837dc5b26a90690327655f8fbb5978f1a94991cb652622db3724dba1607318a9f2940dad81abf660bcadd75cc44cf6118bacb6d3352653b2ca3adb1cb54998120da72ed0c84a3b672693a94f193edcbf138134fbfa8d1fd6c6769e3c8fbe0d954b)))
(br 180
(pk 2 1 0x38e1)
(br 187
(pk 2 1 0xfe85)
(br 178
(pk 5 17 0x158499c8deda70f88c549a5e41a940417b6a91d8ff7e29c2236485)
(br 190
(pk 6 21 0xe28e49b7d2a43009592e0d308560f1d97f7661176dbe5e798cc6b465a7f433123906adb695bb2b54830fae6998a7c9e78918ac8e5e13c7cd04ea52c4b2d2213)
(br 96
(pk 6 23 0x28de207084ab6ac0ef6d26d521afcf6fad89b5baebcce94f347be7235dbf835be4d25978534692cab4799dcebb12cbd7f84692f71220381fcd7f39)
(br 176
(pk 9 30 0x15887eb43f36d57681931b173d88b9d85ba48d45dcecf0f734fe271fd760e091afcb088ff18d61ff15841e607f7738b60700c8338e1793fec4f152d483e31abf6a8e57734b61fb507ef622c245d9fad300ea4afbf9e3f222c20ab09af0fd4a472b51635a596cb656d2bf51a8707ede1f90940a8658192c2a55a691927c45a819391cc1fd6906c2a5f71cc7222e78bfb65d9af310b673a8b2902ad31be36e92c47d165bf0322e72e202607468a4c6dc6bc6bcacf6c21573a53b74635c80703c96567384ed7bf8d597ea82b3ff8e380b4b3998194e11fd1ce4613da065629c5ae6d585db5725bc435ade070fadcbc4eb6c6b4b9fdc5f5ab45c89ce8e54b50b67f228085e0f2b04b540e28bc2f2a4726792c6bcc55cb69c404717b47b4e55aff2b0a1939c7ebb2dd2c730adaf23a4cb70b2312cbb53e447bf0f2057fd66bc0fc4165bf9c8f54d52da3c8c4e6b73addfc0723c16fe44adb48b60be87e0af99a2dac4c52ecd6c2889fc933382dbe265d7b8ad690f9ae692c9ab79b8375fe6afd483e99bacbc4be225b887cdabbcdc0f43235912ac5384cdc960ff1d516dc49373b0888c40f4331700ae26b4b39896726f)
(pk 5 13 0x5a87c93bf12f4b89c6244b44bf96b1717eb4a75427071c80f768f))))))))))))))
(br 163
(br 143
(br 119
(pk 7 21 0x6758b78e1098e439afadce3048f24d6e39ea61091496639ef39a278acdba3789f4c9fe6b47306758f2275b148f011cb8f8c955b92c26af80a3ac52bfc45a03d60e14c7bc84da76e81d46a1c75f6e879a479c80c90d735d445c524276a309e4067bef43abe223958af1a4823d63d6dd4e029265bb223c4b95794ca4c72b5010396f132da98eb5f1d60915ba3)
(br 116
(pk 8 22 0xb4ae5de06e0601826392da73da1c4b295928b33dd733b4e4284e6615cab8f03c8fb301eef25a2f81299cafd75a8ae0d6b2d6483eef495992c99d989c24ce081a8cafd975c748952672acb366dd12696498f231be66ebc26493068b825e4af1d3916b585276c8a2127b9c1c57fc94b5e68778fe13ae3baf14c94d25a062325867acd26666b75e392910f335709bc9064525ad03c427f99c8191)
(pk 9 28 0xaef18a659fc37b4d6f606a6e735cae390054f520caf75ea9dac5be3c3649d41a6b60c7520c966f0c0f92576b79722bbdbbed33067503d1e27cce3ed39335b098116c361cf699d7fc3558b60fccf88e257af4b5d6930e6b54eb2498e56e55e6e210c2a9914d7606056b0f95f4601fd55f131c8a7885206c96adc42e727baf068391e57228ec20f80e0f1133835e2c429a93d3214f5234ce380f2dc37bfcc1956e76b27c786363cab1c8095c8a60d356b0393d2c52264cd0e5781c8d6c0fa249e7f884ab4cc79d7ee3583d357381c26b7acad21cae7b03a24095f71d594ccef28b0dea6de66871bc852bc8305d5f33a19795e8e9ec4c9556980f1c1278d0d6e56f6e8dec0e493377d989f6a3bc132ac0dedacc4f99b9d6ab296498224c88e724d4f5126558b49eb23e6b8fc25a8b56dd5ce75ede3921d3cdcdb984c36eab23fc7c68d4d)))
(br 125
(br 141
(pk 7 23 0x44d9926377bcb0375c0f6c4265581c8ef207b36edd912b797162169ca0c9894c193cab64cc76e10b58536b2ac42ebca44fc6af4c6516a348a864c5aefcc8927ba92ca692a36d40e61ff3b75b2e6f27431f98766bae165ea142168d57)
(pk 9 28 0x34e6e075b85a3f7ea340a6065fa940f9bccd8d798de0796e9e07edc5b7f5fa2ea3576c62d1528d26c4d902d4aeab24181e45790395ea3429999d6ea5c1f12d3cd6bb79a3de946c796e2d16de9333a16eb415ccaf0398ceb1c42f25e4a8bfe74cd1d6fea6343fb1a39831088b5bc49d4c626dd13e57ade0703d6d6a6b0bcde1f34c791daf14e06a609e45d6c3e4bb1ade6b9a5cfc9ed0e153377f25d1702956876973afe6a54676b432af337eb3378231cccd2cdc759e45fae79bd478b773df801dbb581d1e477f432a63497ed6a64ba54ddbd79a8d5dad50c96c07e6e29c7a591e799a215d925b998cbb1f5ba09792a8e8299a6adef01e0563546bcc9e636942874c6ebd2697db911627f48c1854af66e23c4b86feb6c6f590e8280e0f0157ab4050153e3c2d4f2905dba7b75298150cb375987096b65bde14a796bcc578f6e5cecdd647445983998896e749ed6505de99babad934d474b6f3b50b63ede75799496af5641699a1fae558abb72dc7c5b2aceaebb26bd498b593b7a1dce4aacb9cb74ad68de2349fd6a454cc9703fa81338992e949d2a3de66b03adc99d1a2f2d7c92dd7595dc9))
(br 119
(pk 9 28 0xceb322ea618f8812ef05b9c0ab744ad668c79b968557a05d9006ef01432e277d3e155313d329b0ec181d4995fd4b4e39ba3c2a45765baaccdccde6b591883525a5b5c5015796be4634ba3bae75e885405fa9108ba99e08830f7a08f146337e364bd0244ca41549a082ea64d16c89d3370aa3d5675ac99bf79d54c23f86c18099a41e2b7750b5d845d792ed75f05b8701376990e9c15228e3382de31a735d7bcd6abf5d9ac750c9916f5b3a21d3e45ec896138642a591ff36d492ad0e6f5761c3396e80e6e098157670c8a0b66ed65bc050426b54c88b0609baa5c70dd779598157a4b2d18ce7cc1315eb6e7115b64b4ca9845c4f8a31ad46ab11afcedc8641505d6ebb2d5a89a7838171c4f1734e8739bad49687ea05daf0096a4bb37ea66fa73ab3877cd6647a5f78a4d1ebd0c43bb077bc54e37a04d8e545b464c809a1e9c963160925ad44fada64e9320e674391a5421a4d6e4b306077b667bcd6a579196c4bfb88a3b037109bc82e2aa6752bc2a952f7bd764f6351d1ef32189746b6e608704eed318a3ba747799a04a5301269ac463d2a038eda881b458c04cd01a7c0b91472039bc9)
(br 101
(pk 8 29 0xa6d61303e5a29031c16268695d648c172eecfc94c534b2f14e55d72f5819458e2911a6bbc873d732d03cae9b248703cc68e34db914c1497ea6c567ce1687e3a796a44b555933ed888de35eed0ef20b376c34b5053d91ba8a53c7b5aad01648249209e721c0978a75f1148b33721d202b85026bb9c1add1d66eac40b9a4f00dd969c852ebc4d35438552a5ab25e8e94c5c2190089da82cb297a5dedd1bf3716f394c02c6b799b8ff1119663ee36e1bc533b6b601e7402f794dd72588874f6d1999de0a9df2b98442cb48d7a5ea4855b90d01774e739c540bc6dc3aab0b6efb76316f48b6862d9c95d77e6799d91e8d)
(br 185
(pk 7 28 0x2e693b725cae2f215c48310a2eb2891cad4998d6154b2174852f3a5352592ee287132e64cd4de9e6d31e5eabcdcf5cd830eb19c427469733b269ff7645cc1acc699ae2f5d8ede65905f4ae6eab5565b0fb37)
(pk 9 41 0xeabf0998f814322f64d177393c269b0e2d9d75ef3924940f25afde581a995e5a9964dce64dfe494ff9a29f9806397f9b84cbfb5228a67231a04268eae755b75e2f9246437782c49099fe391bc4fccd1cebd7bc8754cb638af1bae0b7791db90ad616a04a6e74d27f575ef347968298192999ce892256c0a392784dd7bcd28bde725473abfdde4323058848571d20539bf519d4d34ff75e1392d2e20b237793de6c60eb7ed64bc924ace7f84c8f5b1c8b7c929a6a3793c7213b72148729da82c8dde432dfcc925ef19d886b23b60c0b96c3eb7ad5e57e8e6ba34cdc8905885e566691bbd1eec17f4b255bc917a3cff04fcd46a3899afc5f24f2e3acdcbf4d999270a575a8e48a5ba5306d28ef2a35addebb109642c8c8642d4e26735de8be529ff252aaf927a9a6a708fb792a1cec425985a381543c977a2e8651c42a6494d655d1a572d90a1a0f2f2425e4ccd66cdd66949339e67690d37fadb792682fde4cfc643233077e4797964e42f37557760b8b937e0d448e28bc8a572dc1e4970c4584c9e7f911a9cf78cc18e5e4ecebcaba344259baf7531859a5771c8528de28724ab693))))))
(br 158
(br 141
(pk 6 23 0x16f950e994ccc2264f4aa6a9280aab0e9c8edaaafade074d4900e6c4e44590a1cca9786a4f19ee621799fefa07956ef4cd5fbb07967dba1d764bf346890ac8e3c5b53)
(br 145
(pk 8 25 0x2660e05d24985fa4c2ca2c45adcaf1bc268e2103e109fd507e64426e7ea815b95fa27897fd4e29ea9c77dbaac054c93f482587cc2f82870edbcf33fdaab721e4ba2eb2f36f098de8e072dc900543c264f4133b7249f1d2892ad24e43ae31e77e57d19cf151d6c0a67b5681b72dd258265b4f4ab6279025072495ac462ade4aa979a6fa973822e6742e43c6753f46713c5b27d6e455bce9fb798289e8f534396eab23ab986fcd3f16c40b821d6a95d7ecdc0a55a1c62f916e12b8b2a43cb60e6e79e387b8a94b7f25b4a9b4ae97c578e8900c0e14e8705b3739ef7f106d29bbb)
(pk 8 26 0x1d9493562dcf5cc9e894cade373c9a87ede05027f9264f4482e488c8983257096f3b2ac4f8f5b83a57495e2da40bc4e31e4f490380c110f294d9ae7ff547bc6e2ef6941654cd85469577e2244d6cc25729efe67a251e223e3af6c26872ad94d790305d36c0cc1a0b09fefbafca6ecbb5fadc051c62e2156933961294b08f28ef98162660499dccebaf494471c8e624f38a4de453a487dda54e25da37d54e82f8241f890d40a03f4983223b2dc7b2df6faa0b00c3569bf0478bc93ca61c614e4bf4f5daac36a7e11bf6ec2f2e26e86535562d16eb0a55aed320503c9fe6798ab4f13cb6d2f3a34c187d7ed51d9a4bcc690369d12f161fa6ca4b6fabf02ac44640df700c9e876c4b651a765599f6f2df9bf5185770f1ca6462b796ccef366efe85)))
(br 164
(br 141
(pk 8 27 0x929845583992fcf09c36e4cf0b414281e9990f251e49b227ae8bb52925d1ccf3591cdded649b728f8e491cd6674535f2b8d61f7dd6473461346f1a194d48a7f95c0f56227c9327a1c7449a9d74c1ad5f45eb2d53b0271c2f0a0bcad48d363a57e519e65ba9a9fe27c9ed542a3ccf24d24bab61567f84de4ec0ba968d331d3fced6caeb561316a51ca3a98292f8e9b106b492163957d73412995d33231d2d838fb851d05539563a42b1a99232584c72b729c4809bca140f1c8c7255a3d5f41614a68927e9)
(br 153
(pk 8 35 0x3a025fd724dd79b52a462392a73cceafb4a1c422255924aba5008585e46ca52675cd2c114ba1423020e86426df08f17edba16f11af48085e020e3741dfb217ae29c90d77e76d44b8e88bb4ade2720976739e2157cce0b2781c72762543e2bb5073dac7207f30538d53ae852ac0ea51cb2ac52265f324c94bc6b3a02afdd9958d69493581de63b46802756c6705afcb63abb3590a4b23497f)
(br 106
(pk 6 22 0xd518b4601e671c350244b3396a3fa018f2bd3354e7333ca5819a2cecfa7499ac859539fc353df78de2b853334786b1cb553933fa3a0789f1bf0804cf24855d416f88b4bcc97)
(br 143
(pk 8 24 0x12d18cf250cb749327933c231b3323b7413bd36b53a57c2c8513ca524852b81f7627946a96a91ed513f335b96ad6b240ca6931c479d7c75a81d3cd63996aa6b71ac0b54a59242ca80e529240c934a9688c75ae645701f0a6c8ca6891d8991e8efd983291d354276a9b22b7242a0a4bf95e8e8703bad4f855bac0d2dd735df7779831d4cd043e929b28d77b59c9fb6509896052a9b15cfea47f5592601077780e0f1d6fa38b70b543927dbf10bb00d6282e3825c52cb45e3b57d6e9b14fa32900ccfd70ac09c77c748535df749b3)
(pk 9 31 0x611314e9494b5014388facf635a651249b0a1aad46bd2338f8e2bdb71999a556039d30669c271234381d6b04bc059125725ca6930e7f8ebbf4956d54f019f556e561a93d1daa6c929e05f9a5392c35c2e5467dc89fa49b022566d4deda9666233a82e227aacbc1fc6c9656927a94da5a3a464b7b4d17dc4ab7b6b357fee41fc35cefcc39b9c43e01b54cc933d94983654def8e24991690970f852554e4dea845acbf1f118ea0bea6d6ec9b746f24daaeb9af29c4e45a9482505f72814281086a8ca5361f2f0149615fc78692f03a329498e25442ad4a77e8f2f2b81e4b93d0cbc6390d5737d1d66eafaccab06a5325d0595737d46df0981d6e7609e00f1395a52cddfb654935c15bbf8ca2975cceb7829aa6441e28d66b49330a6bfb5a92c49aa775edd558b7540e3a8e92ef35d1a3f6496067f9ae22497ee56668e60c4b071aeab2555e796d13e3c95ef127c88553bdb7dca42e5d722a3d688ce8450a5ecdd5f1a223479fe4293c896ac56acda314bc127b791d2069b29b33ce0823252ab2d8a2fbdb471081d1eb3c27fbb)))))
(br 141
(pk 4 9 0x69290ef5448e5b116e8d1cd0eb7)
(br 173
(pk 8 31 0x824b8c566670f9ae860b3bf7985887998e7a5d7610aec5b0a73d3483ca2df2965e4d7b10e94ba30a58394c4d0db1ff80c53aa189cc72699ce85e7619c2dfb6554e636fc0e3a5a527b29acdfc657f2bd5f75a3bae3b4d8c49766e1f796154e7b03da5123ab6016974361a349b1e4d75edc8776a3472d105c122b59bebac830592e5b4143d5f529ede474fecdcce8f35c3e5d024ddf75)
(br 179
(pk 7 26 0xbf11a144b2b61442d4ed175c9e75d356c851cbfaa701479fe89fa16d0d358357cf698d56e4cc45c6e67dcd6ab3888ea9e7be1978a591abe35d98c43e879ecfeb29a1602c29d9439eb1517c8da6683b0a39740b94fb9d0366e4f51bd536ef)
(br 180
(pk 2 1 0x2d737)
(br 151
(pk 5 18 0xbbc0cdab996ccd376ae25b5b808ecd5bf3fb087de67b)
(br 139
(pk 7 34 0x1108844a3e6a39b57399ddda88b6926e5269a61a80e3e4d92977f718a24231ea7cdf5d31a0fae84d959e65bf0ac0faa2eb38f2ca17249e9e254e968cb2238422bb476aa19332ea911b56dcb22bfb1748676393f604a635abcf60182f3)
(br 133
(pk 6 31 0x268215711279b4b4939aef0c52c2607bb5b9e64a8c2a4dfa7f90da457e3fb6a9fb5b654488c0b372bd66f347)
(br 125
(pk 6 15 0x8eb67f03d750f4d5bc6f4726f4581e5aba448c444ced759bb19666b77b2dee6cdda5e6bf)
(pk 9 43 0x1342a0951a07ae60b4cc9b0f0ac573ae43d65e443fee62fc80bca91af825935bed46f1a66d9a33facaf989d72b4675fbd85bb0ad6c1a69ef2892d4cd6fa348f01935833ae9a47d1bc57447a32de504f46b335854a8c5de8785573758883800f776ae2ba8c4c9a4cf8db82d45d62ae67b4cecaee0e892541d2233b016fe4d65461f5b81f7e1c66d7dd607688ec56b751baa158fe77cd2d3fc8b2b542a4db7478eda5f768acfd2bebf5b87b5d5b96d6f6575e6b4517cce223b1881d73695211e606629a45947d44a1c6f7384cffbb65306c0d8d75baee3335d5cc99badd7073af6e479db4afc2a9616f7f4483f76b5306fa595acd652ca1e0e3f81decbb3fa95d388a934b3f4c1a6687b442a5201b88af55735fb4c707f82ca2ea36a9eda2b9a3f102f31348a4afb9830fb2b548375c6715bae349146026d69ecacde612f4e23c433cac3ec281ef33582e316903a98a68e60cda5ab333bcd0ecad51fe6b8bd904a6a4237f2597ef6078f604ab6aacd1c9a455e15a5d0c3fdf9ecba3b38817b61f05b0788c6c8bb1c5dbb35f37)))))))))))))
(br 120
(br 118
(pk 9 36 0x3e077136140fe295753ed055d96fdad073c4ee2b4b5f906dc638e38a5ea9c4eec2473be97ed7eb510b3f07f28ee8425a3add0a0e12d5ce93f06ee8fd90ad1139952521496ee9af16eadcb4771390a7b633f6698c75381c42c71e2c351ce9c7545738bf7856eb9aa703e1475c525ffadfd89d6d9ffe2897d3af96b99c638450c0d3a71ef6eaa71fb771dbeb181facd5656ada21513ae65ccebaea9c0e8d0ebd5b07d869384754386c60e558edf4e296ca29fd88c977a50a18b61c23e25b1c1f43dfabd1e285d43e4fe557342bbc8caf6b18d32dad498cd5dd4fe4847af9682fab7232bff66aa7a4a55af4c626eb51ca7e874af118ca5f57bba43c488b7e864761321431430e4657d91aa743adb756aef4fc6ecabf6c625a193fbd08abc237eae1dd6d818ed6a5a9fa25f416b75fb2c8642af5060738b2cb5fb650390cef1c579d2ddad1e9317)
(br 154
(br 106
(pk 9 31 0x1adde6aed367fcc1806d58cfd6af8ec12dde6a6a52b49b05d71dc2cff08e6c4ae66ab2e5a84ca0b3da84a55f49445329ab9b457a631595d33df7d0b47da375ddc47e4a2caef1b4437c73ae47f436d0824b4d7b7446eed12bb9d1d042cdf637f009b74cc16633fcaf341c46362398c8f259ab745d9445438453578bd460b7dd34a5d7432847d993c234c5796572d09989b3bbb744b928cb1f6ee22fe9e5ff9831bd335cd6e61cb9a933078c2efaa8e368424b7f430d1776725b2a31368de58c5a46635788d420e9bc40f94aa699bb90d2a6368bcaddf4af4735d7341924112cdf1cd0e75f0a05c946b1a935d254f851334f6bb2a735ea8478897948e0b10976ff6acfeca67b8b1bb837b2bbae66b33c0ecb5d92dbf330a9ddfc92d96eb95d731b26db8ec07fa1bc792d8b90fbb6ebcd7359576cb5cc0eebadd19c55e43ef)
(pk 8 30 0x5085f174a88b62d1368d6eeb50fd7a21f2cbd9436f2d10db768e951100e879cbbb56eaf52c6b991dc5e3e25ab95e12d12d24fbb2247cbf9bde5dbfa097e47508d794267b3fdda18ee2f4899ed24b1cddf767f07cad9519ce7779630ef0e632911652bc79a46b772311c784c8665a2a98637ffa0d65e73e554e5299bae635fa586d1d043efa25bfb0b56dc92493b88ceecb21b2873d6ab7bf6b07e65d63bd7df5042f8f4493c36633b0e7460fb5956433182d25a5327fbae579a0e2325add0e07eec97aa9afa7f3bc1c9e25a2e26a11ddb4ef998fe866344a65a77c2acc76eca13616ea64eba6af56282e46992183afcfeb52bf1))
(br 158
(br 106
(pk 9 29 0x19c1dfc8acafd573532244edf1bd321b45c859f809606ea07b4a6ddcb9a1518c19b52fb9c4f886dc078388545cee172870a3ba66279fe676ff5d5345f7ef11a67760b1d4256d93bf9edb9ea9c45573ec0f1f6d2afbb87ff5226a8c6bff945d1cae770b1d49c1c573bddf76cea56779f6360dfe4173db54fe078722f12357cccc3bc96ee68770584dc9cd7a590a8be39bbf088525add1e8bb1a3795e7f0d82d32ef0251e516ed5779fe2151ef9d9d433f5272bd1d32ca8b82cc0d2e484e23654936bbcfeef043d93fc91adc70de39a0b3bd5eb9a380e440bbbf28fb3b61fe07cd4cd732b9de8f544cd4e088dfc70c9cdf29adcaf4713a6a7f125cc161f95efb81c8d2cea294b414cddefb9b70f11aa00c361a9ec09638b9e04a7fdba2fb0322e167383af484a2b3bdf699a0aee692c113a4255cc3ed5a8456bb3ed7a99efb72923b6523fa0b99bc0f0feedb82770de4850715f2a8442adfa897be796f95c7485460fa780b1b4c81e999fedf7911734a13b08a4edcbea667f95c7456a64dbb1736142c384f854911a4b7c9e7fa650e078e95f54278f0d)
(pk 8 27 0x2989e1a06e1116cae24295d0e770ce05e145d0a2149d1ea133daa094977be827dba9988b6a9b4d3f276545c1f4627a14744f8650ed28f0d11bb89e4fe6d1203e9e0778cff95e8bfde99ba9d2b4d1ceee2d2bf9bce09c854a82da2c2b541cae927b3b8c23e878ed246bf3fa3eec1af3378b232b9eda2ea856aa4a69df7c9a4d9dd1c45884ff77b7cfe477606d0b290ae24d71678a7d49bb703649c8e7533f814ae95471c6850a774d5d83a1b35d2a7b5f9de68851d0d719b1d877e28dbe0ba064cd9c0e571582d7361475da7eb336a49dca4c2921adf7da17dc94f819c7740a460baf52c35e662e6279f973e342056064ce3dde0b87cfebf2399))
(br 106
(br 169
(pk 5 25 0x32e844e3af2fecbc5240ea9d1e6b5d8eca10d5e8ae369b3bddd0e7b23215ba43cd)
(br 166
(br 140
(pk 8 27 0xf29fdcde30a9cf96fea50382b24eaff05c744d655f742f89f05c2a991f93a1c6bca5027a8efdd1eee0e5fde43bf59578d8d13e99f2e4d75ae6753ada0cf4f18bef533c73ee1fab996eb940db3ac24033fc3f2bd739fef8cb61e72e6cefa73bbf113fcb755cd686d3b824fe315cd4a8f476e4f1624ce5cf7d344ef1e5a90a49e6623bcbb9fca4ff6505ef413dcc2afa99a3969b50e571d0d)
(pk 9 32 0x69debc2a093ed2554e0b1bd335d93fcb15e586b032d3f95c76d0a03f9d0321bfcbea66eb114aa3f2885874486daa47271429522f2dc5a53b62d39af6fa4a57e2388e8c6841a272ba3c365096c706fa16b254d6c99113735edd606a4158de7fd715851b32a151e1b6d884fa757df5d710ab98484eb5256aa25e4fe237a471d7ddf5beaf10acaaf8ebc89dd5197a36c76c5d512f27f117165f7845950e9faf5f74486d0c0c596eb9f9f622819df20c45c57ed320e55aaca7790b0a616fb2d946f1d794fd0e6b52bb230879c318f475e86ddc09daa9f8ede40f536e452bb2b2c450e8be0b1d4490c317792085e46d126b494260903b5524b45ef793352290d2bc3677f5112709c368c860b21cfe77f5ebb21f9c22bfb596d9d5e86b0b3fcfc0f27e131b02e38e70952490d9d639a677fdc878f1dfbeea8e53e4228730c757da77921770d310bee0b1ff9cebd6a3d6e1b7d4ccb7b981c776a86dde91f24af06bfc055493e5b8cd))
(pk 9 39 0x65810a24727fd2a8f4caa778cff2dbd11636659c53fc2a8f4a88b1b22b62d3adb04a24bdeb888e5ce47abcb45a096593bf82c87341b07813d5763b37d18469e52ea3782b1cab853993152a7d38e90e2169c74ae39892915e7e3edfe43e144ce1dacebdba954390e8cd39a47c2039f361c9b68e6fd4eeb89cd6079eca53f109ffaa0df38ec1b2d8f1d791b0ae75a37bf9ab76ee0e5dc87427d0e72c4c994291d7a13b725711784850a63908859b3591b2daa1a0d8070ffbd9f9f699cd65f97d1175cbddf1d9687fcb138343527bab268d0be397384e7f1ca663b4208cff7bde0dd5285ec3f84c377ad50a88bae3b4cd36ea85f2d738ea91fd0b6e25452869990a0d5befa7eef26569d76ade8ee0f2bcbd1b2373e509cee99921f64e3aadc36c176103cd60d4da1caff29ffdd2a3b688e95d951736a390cb9fd2d5ea66a63b9d7e93daa1564d7337d0ab71332d9975e85f52509df9cfa4475eff901daa5ac31c5713a98ee1530637b49ff57df477df14e24a12114dccb9910a743b903906272151f2c77dd3aeea8e0b0fdab2915b29068b8ebcb455e3abbcd91a6f1)))
(br 76
(pk 0 0 0x0)
(br 90
(pk 4 9 0x1a6b2b90dbeb5562eae253)
(br 178
(pk 4 9 0x2f72d12824f68ae6e2e8b75)
(br 70
(pk 8 29 0x2697a15ae77eae9f89d9617a2adcea8f6590dfc955782f396b6060b6591bfae652019fec686d6e261732f2977b2c89ffcb8ee1fdad33659ccc8ee851fd3c460e1deee990ae2f474d49416eebd6a80699cfc460e57b5a3c9fbe179df085df8dac399f9f69293c0ef165342fa66191e3214febf4795ed6bb03f388f6b3393c0e53369bee1d5addc9e070b9df733a858ee077dcc557277ccde2918b3ef572f14177a755aafd76c2074ca14e80b3bbae3af2213fd81b5a3c0eb713808dd8589c9e21953fde56e5e6fe594e48bd2e69542b5a948dd46b5365a3c361a27e5882eda085f7fe7e42baf493fc2e7ff8ffcfb7976340acb45d9343ab10b1bb5bb5e3eca7c49543937)
(br 166
(br 98
(pk 9 34 0xef45657b6434c9687e4d099f9562b9db0bb9947dcecfd320903d0a2bc73ef6e1dccc77521d2727f8509d5e3fc909f84ca77d0c81514444e3b6151f2c15e7f3442b71d90a99a2fb03bd1f862158ab9af77d95336c58513b2d1842abc380b7e029fed492c78eef2299ab984c01dea6677e5b0326685139f0d0f765bb2cb48d0e8f5ff38860af1c06e720c4f24ff4d528ab453b88a770b27e01e58e9978499915682376b9f79debd213295665c31e2eddfc99642db887210d519787f499aea4365a1c1c4291ef4b991f249c27a51bec262c355082d0a05572f14e8ca75b105df5aa574d028251dde57b2fa8b7ca9cf0a72bc42874d18b622754eeae746070d125657e1826ca05570e72c69bbbea4a66b98c6dcc72afb0b2c8c9c3b2288a8dde5e2116ba8ecef27b73281638f18893a84a57a5a920e1739262d1df4b5d40b6e1a8f53)
(pk 8 24 0x220b11c6f4539e4544ff2fd797aaf051d5deb13ffcc8479c495fc44bd7917b2dce5ffbbc38994c36d588de5895e01aa7439c4a299a6991db119f9d7a6838442a3f9db6342bb53698067dbaadc9bffcbd991f758a7e163cf35013770391bb1a5dc9fbfc5c9f858deb8adc1ae7d514dd6e133f9dcd795e43927dcaf3a5e8a61d2ed6ab957899d4c4bd8651722e854a72f4b117a4dca69577173ebced857decd415298fc537ef0b8fe575e8261ac6a64852bcfb2663c0e75ecbbb0bc85b724a865bf1ca2ba4a66429dc0eb708bfb2c22cb21436f277039fe1c9cf118e27eae428682f0d754ce3c0fc139ff5069d6197d3696a66278e9697af51d4c5ce7e5623f0496bcbe8e962abd768e99a4835964fd4c5160e4c937dfa1))
(pk 7 23 0x10ab4d653478b434fe710764c8671437f68af5538250e8eeb86c6d3a2706b49dc8527e5e8f1da786d5ae2df3b94c863ffdd51ab5a0d4ab9d125795d1c742fbd1bde4fe47bb90df40d42b44d59ae7b33c170fdf475a28e4321533dfbb0fe851d8344f53b7))))))))))
(br 102
(br 118
(br 135
(br 119
(pk 8 27 0xfa4390cee1abebeeb4ba41cb13c82ee1aa38544475f7aec0cd51def32cee8ca1f219ed76ed82c2af15641722e5d20c29d3f15ad0d5ab1d688b4d12d0a888eacf5ddc43a1181b3da23b731691c78788a4f68abc67bbd8c3782e1fabe82673efd7689063509b2d854fdf718b296cceeefc307e0bad28597730c5b5e4770220e5b26afbacb54fb56433687eb9b0c49f7accca740b57a380475d79398fa85ad93628d682604c6efbd026fb7a5e84f4373792e674ef231aac973634b)
(pk 8 22 0x1aa44857d6acdaef042eabafba5a8743d961da10adccd58e096ab6598c62afbea86e643c72377f91426322bbc88853a5a4b495f643c8784cb64b80a148a928e95856cb1193996b687956ba285d53f25d5e2f55e44b6ef43cc6d18221c055e454951d9b689430b61c45babea1e225b2584bdca1896c188d74ebe5e53b85a0ab56f49cff09d0d4fb29077377912e6b48d81bbc3f7a6366d9069995bac33c8bae158261457250df1c15deae8eb8e2b45eddc5d2afe8b6cb6d19dd56434775c6a4a800bf0fd4937dc9b615117590eba82ee8e578e2ae6d133f4ab8ee6525b9cab5b9f64324b4f5afa6324c970efa4355cdf56456635b0ea08eeff9ecab592bc2a0b16baf5abe67b2ae6fa8ec0d6f0f8f))
(br 141
(pk 7 30 0xa108e8732e26493ad16dcd8185af342d125c9f0eebdf75bb749d3321dad1e0b607a71ceb4c327ae764ebc3cf28ccb598488cacf275f2d0a2d6d025ce96ef09c27a13a47cfc2e725a2314cd5f7dd81bbc9cda67231d82284ab238f63)
(br 174
(pk 7 25 0x1e59795a71dbc9acb6f4731396e4b53e8f662585ccb8ba7e75e5407579965ac3411116bee99b482e82ee058bf8081cc348d35e11954b2bfa96a7721df63795f760b15ab2daa5ab6453392ac33ea9b9d722162173e184eaf4fdd53d74ca8663)
(br 158
(pk 6 30 0x3571d5c8ed9b6c99fe3ad3d47fb4c78ff60cebf725b29d5fd5f77229d6e6824792b76070f4491e3e3b9399d66a1)
(br 143
(pk 8 25 0x25c95f99bbadc248fd693a9f1d23c0760c745b2e48c5b1d9456a7c35eb4b353f1e45e8475cedd12e3805fc5b0e111f8b64bbf57d0b7a9b5f41642c103edbab50c300c9d959e34b02e49837458e79553ec982e574f1ae6181ea896a87e45febabeef0f23f0323a852e47f5a8196e8eed675daefa3ae84560b81295a6674668ec0ded4fbee937a231bd3d4fc3cd77977f65ea43e481d1235e3942da50d95992ca12ca3e1fce3f8985b423e230f9b4a7d2eecb72d25aedacca238f9f82296930ff27e4cc1aca7eca1f6e512995ab9d1427ad098b5af01c638192d29df75b11eb5768f7b960479d25b14153e2b43d97a91ef4daaf)
(br 164
(pk 3 4 0xf6cb3fe65dccaf)
(br 182
(pk 5 15 0x2d5a856372b7565251202d59ae6d0f89d6a758f)
(pk 9 35 0xfe74cb470f057d416fbac5572f141299860c0b2b54170a8ac1627f45ca82b03a2926a986ffe997ddceb59a9976d87e4307b2bea1f5aa3cc36a8ff4f23f44878d421f45c94d41aed68febdb643c8693a5686f3dd7c1af69daeae7aadb3aa7bcbeed11972b3357c3f21bfe65bda6658993daaafa482e1f90e9f1173aeae5d65a564ae58d741f557c3f21bf86234f54ccad5f49590fce8ebcb27e315b6f25675619f87e2862daf2a7537845ab9d46a75c9691d7d56abe1d43a12972e2e6ac832eb32d0657260f4562a73faa6468b5e66f143f7dde4ead317ca55a01433ac93aa35910edb8787e0bbae63f8eab45a861fbb81d959637ae63b1c618ebc3d9692d2ef120ee459596afa850ef218d728e8900d733396f54cd65252c35a3cbbcb5ab2558c4ff8550412b981dba3a2289273aa1e7fc0c3b6e3b896015cd32d50e7ae2a66b149652ae7d73ac71f68d672c4675120fe352ac45f525b4bb9f86757703b5486b23a46cabb6b12dba75e8637ab97321b2d12991bd2a3bb5e7e158c330abb0adcd1d339630fee15e8856ae3a75432593ed61e1f13a14496b1144a1d94ae4b53e155cd649eb76e8ed98775b6d))))))))
(br 119
(br 174
(br 146
(br 103
(pk 4 9 0x65efbdb54830d956891d29a5f)
(pk 9 29 0x234b0da3bee3b3da24a67137496ea6b2d50ca68cf255affc76a9cb462e09ad73eb82411516c9b76daa4caacd67f96ae8b9913ed329f94cfba58ff151d96c495cbca39fedcf35b555f4fd73299abc4032d75c76563a9137fcbc6dcf316dc8068e8209ca7923a18de583da8b75471e110ae889eaf0751bf26bcb2bc466917413469f630c0d6dd72893aefbe8c7a74fdd78c6a66b15cd47b371dbae7b3ed6a465d3a2e6af883f2c65aeb0a9edd7232e8ad065f18704ad81bae5a6b3fca5f188aecf1ab8579af1a1856748a46152090c39d7db9e46a9d967fbc66322a79d775d53ae346d4c6d7e1cae70c573ff7ff78c4f451d2331a8323d9d7cb3fcaed1c28047575c0affde2a6958c0655f54e6b78dcea2c528e9adaa56472f9176ac4474ae15859a2c71615e067f9741b9a1554eebab9614b4c6438e474d75e24cb159d8c626d3c8fba1f854de7dc2a60326eda5856ff375aebb02b95acfbd4e5a109def89a45337ea73b5cac576b2590ceaebbfc9b9332f0a4daa75a25f8c436fa9f3fd360b61596ebba8e9a3e322a79a2c6259de9c4b12d2e54dc4f0dd7d3275618963f0aeffc4f379ae1be6c8b9aec0de3dd7391735cb4a2fc527ed63577))
(pk 9 32 0x6ebe9cc39a5beeebde35b298962ddb8ad6b2839fc423d71d825fdd6cdab9926972a7dbab329b8f9cb16fab44279a53eea6d44914044eb50ab88e23791a3b9daa0227618848323b2c457476c286d6c27a4d4c30d691566c2e6e6ed8add48a37cd77066fbeb67fb7435015d94f9fe6d37eec8d7fe41b0a9627770add43557e3c23c4225aa615bdbcbad735b99efa170b5734775c039a2d4ad743503808ee76f2fa3ba30daf2b9ad9dc76fbe589a96b534dd3f65b29f76679432a62ebeb2c056bc5777a0ad35dc3503bebc9e440f37cb16e6d8b6cf16eecb71529c105bb5cdcba9f8deffe3bc173adc779571028ffd66dd230a8ef76f2d19b1195f4b44bab548a2e05ddaa7495851bcfba30032830d596022d9daf4ebf8a0bb86c872726c716c54df7b29a1826c381c9dc456a9cf6b59476fa46ead14fdbe225321abc5726713ae6961d72b09e3bab0c764312f295efa1f6f334ee5dbd196f44edfdd1dc0e9b6b665b32d66ceaf69f91ea67404fd5b10269f66e899ab695014d919d5dc76bb4129b18ba2db4b1da69be8df74fc6f35c05dd056e272bd7a4fd68771e7b6b))
(br 180
(br 146
(br 155
(pk 9 30 0x935df74b966e7b45c865b2e51766e5d1ae8c834fbc54a90c46b436207d652f8c5d4d0b04881b893e7e45d4c6bb54094360b04bad2acdcf66b29e58a696561598d3c6d7eb1c50ef37689a334ebd398bb1426e096c3a9f58a953d9fe1b23418178182253e56b54d8c4d6fbc175a85819d612758598c9fa992c6a15ab92d8e1d82c360b9ecb4eb46c0cae0e2fac17a720e89a7419fe43474dc2816250653f4d5ae4b2b2d56b29ac58a56177dd1d81a146b8ebcb05a9b85629c96d3a842b4fd94a67b4484f5c0d44285ca656a165319d1fe659da3b4445d7159ba328491a1d5d12cb2b13b22596d17f88bd711b44276a6af45b5c094b04d36c7fad9a25735c755c82e9fa78120994ddae4f4778a0baddf0589582645db12b69c877b44b5c82f8d857e5cc6578635dbbbe21fcba796dcfab)
(pk 8 25 0x778a0a73cca853fd81be99682447ba5208472c2c2b5cfae1588e6e3fd73f24df19346c7b8e2bdbe8c3c8af2d3f113cfdc76e642918832f1a58f334f6120754fbef35cecf6c51700d2afa311fe45d67d0b23632098cab79214760b75c632146c8f5611e5a856295d120186dd747793fc1bcdcaf1d5d08cab18d3793f8a7ee76e9fe3deedae66b37d42899a0584826a12ad8527d4e2067bdc89e029f8d836dcb9dd75ccd7975a74d9d7956ea7e85cb024048c7675ae11704d265ad75622e80cd846e6cb965722eb6d895e0b9952d1c54e8c246172fcb88674559357fa396e6e50eaed482024b1154edca38ecaf20cb99d8f))
(br 166
(pk 8 24 0x8f14275359de4a15d57d96339396c3393b2dd769c5773196e62b65c75b33d12eb9964e5d2b85b8e67d722da693d25fb8638ec9b39934509e4e6368ca844cef2b995eeb853ad2e6562d11525f1a3dac24498937f9176bd3f651ffbe025dd2547b5a1ccf09e75a72995969735785c7fcfb53e15f58e2d0ec2abe33c787ed1796595e635cceccb0e8249c1c13a54eb775d2bcc6eb82e3befa30b6070bb291b7d1ca16365f12e65a1f83f33bbbeecb428c653020272c8fe8112db9d09064615b3bee1b43)
(pk 8 34 0x1962dc7112bcd52715996b4862d8fc70e7f348915ef8cfd710c564f4fd0a6fb4eb6eb1140dba7d9af16281958a7f86a2b495a81cca868f4fce81273fd5d08734a68f33b4608c6431394c098d35fe5c24fe85ccb21a7ef2e0ba0a3c4e766fb5acc13fcb75d05a33684859b0b77c17688dec2b9dbab369d346fd08882e8520ca6ee13b2d3f05a9f05cebbcfd3e9580575669b10e0a39dc77887ddb56c5b0116c4dddcc34dad16ab8ced5ac52bc75040347162b9a142d03962d59fc86f63077d16276b1698b6588997e47fee77ff2b4d365732cde1dd9d0ad898d58d08b4b60e15eb61869a9fee230ed5356c26ee428b72a5c9ac2e58a04a0ad53e97265c5c560ba3a4fdcdc533ba3)))
(br 173
(pk 8 30 0x5d09dc0a0245594fc8314ee6b4766fbae79188249c13d0bd8b9ad22db916c5cee28404b64dcd374b953eb731b53a7e531ceb7cc489c26771cd62a5cadd6973674fd1edd75d35ae4d450dcd68ee544b4f16ec8b6094a1a51bc5a87961ae8a895cd9b84d2e5baf14a641b446f5960604a5ce55e42b66219bf7352a68e95dac5b3645cb5ab562174132dd6952982ed17d20d05b9e571d13a3de9355e63)
(br 153
(pk 9 33 0x2e6b884e5b0138a28356f80c7172675aa7eb564d6745ca9949fba3b7d2142156a5845237b42711956cd7670300b95a1735c5850d562a7e023b13b2cceeb0a8442334e23512bd0b6347646eb474b088993ddc5ee0625d958aac5be7b2149a594b0dbac852d5eb69185cca3b2151c040e7b235a8472ea70daf6b98ad19aa744b2a9436677dd62855d6cb7d1d90a0316e9f0f73403cd1f95a61b68cdf754eb29feac268fd6a7e3782ea7d62af4d5d9606cf2c85614ef60b316026799dd63b215aa74614539be4b33bee37ad4b9d9a16ad4f8545625bb9c408ec85231db316be8d33895a1c0e472daf48a459633d9c3bf709a544ea627ff4173382c00ded5f7ddd67fce34a3feceb8a22e9c9a566795f0b46613f1fd0ef84e175a3b12d0ab246af1a2b4b2673b040b4b92bdf703577278aef6471b0af2cc0fee1dd6ef8ec7e6592d0a12696269f8175a9063169dbab98066788eac3bcd827dce9181f82daaeb7dddc09bbb0b0496dd53eb15731d0039a074a8d90a47a30f)
(br 135
(pk 8 27 0x18d4a85504a6995081cff27debeedbc4a021ffd78959e5906072b99c45f2c569b2bd1b44cbb23a0ddeb95a0b5c8c170aac513eca6cce7facd9ba84daee4d07e46da9621ecf1592d629065775cce3b731ae7fa3db92b99c4474af50c70c68c9cd11dd969b133ea5b2b55d74d66eb37a2be96cdcb20e09e840a7e258a82ab68793487f5c55a7857b921c9cebe5156ba616f4d39119f64eb8383f4b21f3fcb12d3427a10d5be87e885cd3f6e52a230f3de5af65c825f9cb00f5d4cebbee1533a334390617275d2e5ce68b7e199d9705aacdcb62266e4e11df2f52ddccb3dfd09ccefab98892dd768c702e0205d9e03a5855d6d1791594304356fa7e87beabc65c3df42a955ecd89eb20b9f6f5ab2bcb69b1589d1ad)
(br 204
(pk 7 26 0xa566f735b86dce6be1edd362da2172a7ecf35accb9a1e7b9a25cbeecf463766cd8dff26788cad732d4d36a098b4fcceb3eba38a1cdc02b49c6784ca12d9ab7234fef422a2eafc3cce4f36b7ddc027713c7e58d6112bd114a29669af0999d73a128624ee36a97ae19e86dc8c7b3b824ced3bc91ae64d5d2b174b6f72ca166e451c74d54d27688595e63)
(pk 9 31 0x3ac85471e5b417bd03b45f5f75996433fecda100e6e3bcdc961f8ad81baec9650ada258a83f226b1ec3f4d878f687f5c42baecddd61cf6a93c4b6d773c90a22eb896bb4f9659bd9875cb6853bb6add2a9b7a024898e156d3b88baebd530f64ab684a3cb2bc50cd3ec790fa7cbb95359feeb02df6c55ebc8c0fae851168cd8eb6df144291eac6d3a07e1d737ada6c81855b4ab1b5589ad359ba28081376c693d4f9130f29f3fd9bbb91e59973f303d58eef86d19bb6cd5b91e594c1778a579ada304dd479b58c5d23790aacc16ebb45628ea0b5640c589ac03270234b0fcda6b4db7d9baddd7c0d7a9fe599b918a99bb38cb4b2236c105d66532ddd7a178a578e98c4f731d6eefbbe95e1cf795b81d1999ee7655aa6dbe428531f84c930a612eb81334c0e1ed7913ce25cfd3658ad532cdcdc9a2d34793c0fd3c214256a2e4539a9867d8b6b9e0fec54fc0a4fc4c9ad69dea5ca6db487e344b47961dcda2a01a2e7b5943d35d77d112bd431c44d096d1e6dd590f3591a5c937372995f044f2582e9faf5ab4d2727e26d739b92c271599dbec6d095e9b4175de29977b7311e77415da568ad)))))))
(br 121
(br 105
(pk 9 37 0x1ea752f0d4b5deee17bd87caefa3bcccaf32edb5cc3b0430c0a212b92c0c91d6ee2f466545dd75abb9265b78c350f9830292ed17d2bd3feaa9cb4fa6e446bbc5eb9a660d2331ef8ebc3ae6463af1b720d4970a497f86e44216ee36286496caea9c9ccb08a5b7c5093b2e499ba7e4cd956db039260c35059ff069c9cb13807ae6152e75632b856bb359782bcb4975a5897de46651f62b17969ad3f2df502bbdf8660de36891efbbd28872f2d8eec6df069c34f18d7acbb7266df57ca13ab6c931720d04ff9be60dedd73aa2e878c487cd9d649d5b436379ae1f20cb5042c3ba5897d5f74d9ec830fbad07bc25f5d6ccf2676eb257860e8402b74b2b906b24e2d410593d243e1a017b35bad5b1597dccf4ccf77adf0fa095e9b13a31dc7587b0ccf595bbbf375d)
(br 116
(pk 7 25 0x24e50f953987d730c857d491bf2997726aab8ea660d32a19aa9e4cd8f7cca4325c942f07234486c0727194ae5e218d91bbe1c25efb375d0492f5a1f1d09baef26bb54444f42ef5785d17bbfa2d818d73787c8c856b)
(pk 9 35 0xdf5b0bc6f25a153f098242ab9ac8ef0f25596d71aecf3ac912dfe0fd5e997d0c9ad8fc3e457d3fd7309aa74310c9674992f0d742ccc99b1bbf7c498ef336e7ab85e493a1b94422bc37a156d98c1af3aae8b26d86a571a62f029158d24cc34cc3e43145bed24ff528877e2422c6cca2d8b6672bc4dde3eaa5793ed9ba498d6bbe1f77a4a4f06a6617c132deaa7124bee606ab8fb1b87328b6ee8c44ad8e9fe7d9dc9c75df16cae96827faf43e5789c57daae8d784293337b2fabc55e90c8c37978372b0a276b32c4b373969983525057a4796dc0352a7fd65d77d258ad9c45a67424343c06c968bae99bbc9e4b43cbc8c433a2872b59977c75a15923615e312e1d0a0e98f2c94957502d7aaf3d91a1eef15beb7d755f169d5aa34e1ec28e6b21f2db373192c86afbbcff8e8b6183e4b885b9eb2994d8de25f2b3777815acc65b32a5c38c68c7bf1ad49eee15eeab9c390c74eac6b27760c1ae4bc9193cb64b1a6fb591ccff936d731169698ac06c94ebaa6182c851dc5645b72f296986c8f2ad4c1e581)))
(br 123
(br 116
(pk 8 29 0x4d087e589fc834af2321bbc05d79c30354243fc98f2c39df6a32e1c1c09b069e233a06a6de8850533bd23ca027b0df9358a4f6899e9543cff03bae509b4f796272146d43269cee635c1ac0ed487f7ee8d8f94cc967b0494286cb1692c6f356461e0be1fde3069a0743d8c1f43bbd42cb9b934ec70cb969a6ba24858e25a79f609da9def61f75d65669b66e8222ba10f2b54b4266ba1e4f2b1d59942c99938ab82428b50f4610e86d59b85fde5eaeab85ddd3ffb069a1abb8477717a5acd64af66e9b5ea84c6afa0beb443e43996ba772f51cd17537ae278f)
(br 109
(pk 8 25 0x21e0aba258144b720b28b215e4a12161487130d4ff3bc4387004cb0716dcf1f0f50f5599852ee6e00bb899d4c6af7d88f54edc84cff5d9f827a9bec861396990e29e5dcc18c47a91a66ee073fc869933ce803c3a9a7e458c2a98eaa60e4321556754797426ae058a629c3ddcff1e556459431e3fe7e65a3ac8e95e8255af542ba175dd6c1b3425cd10a091df60b4789c85d114cabb5)
(br 104
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 106
(pk 9 37 0x65c3a85331c51a660c35097d634db9116ee4392c6f0f8c57ab26d35cb44b43c1f43ce6c0de38744f790e8cb4445d1acd0a9ba13596782b87eaa1176a700e3adc4b79eb91d5c142ef0f875bbaa6d7cbdfa822584b8f0f7d5aa6cc6853bd5e31a5c4e68a19964b0d2be5dcdc6e9a675731ba7750b2cc19ec0574ae5161f5cc8ecb7384c344b434125d9b98cfb21e05917931f518cf3332679c37c3d93594da2e5a4ce8463f2e36a583b1fa91896509d432f5baea132d3ed650536a1b51188cd38f1de560b75e5487af5651e5ef7e59332ce595d0f5d3ca8505de685eeeb2d2c459351c1704a84b52a7b115943d9bccc7152d30adbe510f3421e6b2c870d2bde3ef591de844b5091097de4f64d4fac504a85646f75e1f1d9b89cc6796e7b44b8b214c6274c916431d755bae7351edd445a0a335e94581ba2430352c9766e6587d746bb067566f8507)
(pk 8 25 0x2e887a3bb8eea642a0bea6caeb995e631dea26e0851e1f87d1590bb0f4b03ebb0c89661b0656a5da65165795c74122666fd75b85a22df4f62b4cd9bd09dc8de553a663a5ab31cb8b5b99eeb806a12bd7306c3c7717a190f25a14ebe597aba21abea8879ab53cb66e8ef23a04d2ddd3625d8c65a5f5ccb0d07ef72843b630f2d2b3185565e5a2579ab5314c9ca1823da1953a7a6ca1bd1e36a95f790f21fde1331a599647d5cdc63473a5d07))))))
(br 104
(pk 0 0 0x0)
(br 111
(br 158
(pk 7 25 0xbce269fbe6f752bd4d709c3d9b8ead5c3d4c3ef4fdddcf190b94030248ee61ddf3a85e8c1c8781e088516fc9e5dc9df42d93868854cd1edc3a2bbb84ea607495952e069dd43644787a6c99898ef42cac0df706dd8c9f51785ed75cca62750aec8f22fbfc161ab2fa7527a3f7c53bd66e8324bd23b8bb89c5e0d4b)
(br 134
(pk 8 30 0x22c75777d9332e84ce4b587daa70c7fd6cc1ad45b1c260fab91d0aee21eefc61ce3e4871bddf765d9d3724ba1e6b6f8acba0e7106f25d0f872d3fdf778d5f5da3ddf281311fa73a2e4f5116eebb2141fd5791d07daa42b0c8f573af78e6cafa075ccaf6fd4e13a4b03b235b57a8853245491d5adf63ad99ae3eef3aada845b6d32a3d698321f6abb1cdddb944924d64b93be997c90ebd8e03f124ef8dcef8b64aec4e7fdaaba6fd9cb2a7b7)
(br 146
(br 176
(pk 5 17 0x925aeeb529a3caf411fb56e20d2e90a0732caccb94e3aa1)
(br 170
(pk 7 30 0x1aed6072eab1416acc1a3da256256d5ea3aca1529f562894cc2ce251ed17658ac2a0b6c64adb278628be4d5f1af2a15f5ddc6aded694fa582d5d792142b96b768897d72bac51d6af7c13752db9a395e3b994e8de992787744832442caa390e1725a18b990eb16ac7e7553)
(pk 9 24 0xca1d494743073894793c564b6e57375c606eb8eb99123b6eab9a3854dda7cdf475cc969b1bc3f58993398f6997ff4d87edd92974bd1f2457dc5e426d55d3cef92c4b95475cdd74635dd581abef2e24291b728f24aee50f70ebb230bdae4d9885fa7615aafb82496ca3287e6b752297abe99c92e838158abaf7bca4a9e592756098d70e929ad05ecc9b758669d58437e1bec4c879cf11e1387159749fb104eb1ea60d5f0270fd71d5ffd25d887e432d16d7da31ceb9cc6184ca2c7143e39bc6fbb0a8f1857b4e78e6eb7dca2e6aae07ba5d3bda6fb15b5c5eaf8d7a4afc5c9ac175e1c742a1adee4a479f6135d15f7b47858b4136b57209af6d8e62d8e30b81a1c91ae125af7565925761df72bec5c4fbd515cf6d1bb3c6cb026f7d43e35f5665f78a2fff85e1926ec137d9e519d71e35d8621ab9d63983ca60630d2a453ed81a73cd6ebde9622b0a8f4cc62f15f769494a82e05dbbd492b4432d1f9d51917eb5377)))
(br 166
(pk 8 29 0x3bae6254b127a2e45d7a310aad91dbe749723f398d63bde96d697a6f9d3bce791722f2a3bb584d73864f23a2ddecd4159d5eabc658fd1cd7c9037b6ce7bca49c4a1f96a193ba3d1d2a0bb26c192dd0b75321f8146f7d474cde5c5fe4152b78a91a5bca84f8505c7415887bddc6b7d4cdd41ab98543f4706bb9b899e89c693dd72d69af3697a8bbab2ad8b55e1d16d76848f92a62f56c75fbe5576070ba99a3837bd731081c62cb7914dddac3aaf0c593a149a7c2e8fc77ef5ccb46bbdc0c4b9744ab5de9d758d9)
(pk 9 35 0x74ee5d1ae35de7459637b7d8322747ad6a95e571d474105dba4316acb9aadb1d6e8694c6f027875a0b45cf6df298b72c86b613e881bf482ef2426e19f7ab6db4249073a2dab1bec8bb819c461abeee92536fae63c0651e5cf0a273b8df4396778f0c5ce851cda1afa46428e342af0a6b77a219c2b295eb51becc77b23bf971868607eb8823e37a3d2a533ed65ac7923ddd6d2523689d74295e0735a0cd92e4902792a9c856b8e9b5d70d596f86fc988577219a7d1bb354d5659debab6b30b7432505c3ba250a190f363ca3d0bb97a5d2d9264eecef8645db214ef41d3ca12f4b5aaba6ea14747ddd7cb39853a11cc9d6650cd85ba14f3592e2db36e5d96c9e7b07f2c43772f574cbb719f446bef837adf11bb832070d75b3b68716c89c686bd76d7637975beac586263b803ed75ac6b0a94e3b68f35e65d3f0c9d160e6feac174d8786c31ffad46f6e9f61f7968f6b3278322b8997335caf138de07f2e4d0ea9d256c30b0cc5c176ea98b69f42f2e4bf5)))))
(br 139
(pk 9 29 0x76686b2dcd044595d6a22999349d1e498921ab5d72f48d4f81d1c579296655d16bb8479991b688d8d0a2d5cca5a153ed59ae22bd6a896ef960adb596f6228dea54736885171595c0ef22d5d1d236accf6898c630ddf1a7a1158c5667b4a90a220fa863a3cba92b575c96af01a4cc4ecb3790ac9b5649bae4ba116cabff91b582b4b22bcb7d123a9260ceeb99734cf2c956d255036c45887cd586969ef030a50d6590aebb5c8da25a1d5cdb66c1064545d330aaeb0adf2bb55e4571bc934792bbaee175ac7327b9d170abee7da66f30e2f656d43b910b9964e20ce81d734b1f6c30c3114b3af24f2ccf4726e9b15e3fde10a4ad535b287c3be06ff1899efb8060735d241f9a6fad1ae095e8f50a1d12b9919949e2c54b5d2e6269b2d23f5df74d509ddaa45e4895b9b5cffe4ddd328998347856966ee06d6249868a8ea56a9d7429193c9377981a5efe5896c66065a24e5b2ca86c3c22ca0a7772d68321b6579428eb6c0345d257dcdaeb02cadd7231b50a0191b76239981b2d8a05cc97b0ff7b270b6557347ef1d43)
(br 143
(pk 8 27 0x8f65935d7471d6e553c3c0efa0d37fbc87a2810efa6735f74154eef73a326c391e92ef5967905b499b2ddeb6598923b2a4de88edf6ebee7b49408d448e2bc646eeca01a1c0efa132564acacd5c4692d623e6e4e5782b61855f5666b32d0fca238e7f915ddb919d56eb9df6a571ff12ac426446db14226d75bee893a16c5657287e5f7ac5359ccef65bcad73889223f08e1df6f4779265b288983358ecd1b435decd99845fbd2e426fb9cda76064e4cec95e9636b9cffed61f87d9b89c757a9b2bcebb5d041a85)
(pk 9 30 0x125aeae4f226824999b5534966b44bb887bae6b68bbeea1caf32ee619bc393c71dc96937a5cd8c25e5b6934a1928efa875cdbe4b570d6a168bb82c1733b377d0c71eda4b4388bbe44f92bc87c75ccde43d3c0cf960bbfda22759770b4243f4d9aecdf2af504776332cd194b5e4da3e4ba256afadf5743ae68f818bd25d819ad0f12a879bf4292271fa399c7da5c4dcc0daeb915e241fd3e0fec57721e6f34fab15d3d05732bd0c0e35a3d7af2cdd7325b7c86746f9952c8eda99a3cf63d3757ddd365798da2b2074391f9647892f53ccf75d18b9e06f2153d87ed5897d7303d14712aef333033a3bb6be99d0417599976536275e8cb19ed75ef5da20ba089caf9b95e157be8ec61e40e3adaebb5661efa24af3593d0fa107ba16d4342816b5476fa55d73769ad10b969b6068f2343c3416643df66b0856983df479b56a96630fa6d9b90689777d32b7d9b87cce57b2d258e167e5a2d8ad43ecdd3344bbaf4c67b4795eb991befdc0e874112a60c1f3fca9c86c3df7704456379ae7b20ddc8a4335d7c47ef9d1159cdfb311d1eef8518561a7beae61acd530d1fbe6bbb8ffc293c22f6fa4db15ae68f9630e095ebd03a1c8fae4b834cfef)))))))))
(br 96
(br 118
(br 135
(br 180
(pk 8 31 0x8fd39ec7fc6bb91abe05e95bdaa3f91e4e0b22e11dc9bb7586a7c23e09b488d05a84ac4f0e41578eb4105ca4265b7736f5e508ee3bc12ad85431e44779f887a5ca7ed2ee13369ece88309d6ccde5f4771dfdb75df44e8661428429175a667763209424e2554bae7df566b4f727f47a0b1aee00d8cd226215709e38dd879354fd7efe20baf521fb56c213fb87f87d99b50c84752feb6a1cb026c69600d090f5a2b1fdaeb32855e5747a391e54852acd39d4cc96e710a50c3b1997a41a6b5432bf7392d1cae5b5bab73)
(br 186
(pk 9 27 0x8775be89c869f822ab572860846c9f63ceb9d7f2c1905ca17b57c03aa9f9d76f0ad5d048f5589c1aa15dc4b3afcc71aa5093917edf733dd747579d6a5053f33c8242e7773d90641b241a120deafc851f0d18ae4e4b21be9ff472bd7392942b2879d6ee821dd871e30d562cc1578b625c7914773d96f4b2cd58eb20b93878b878f1f1576a5edbe1056afbb82c77eb91b9df504ff85305d745daa225b4d567f62f63e84bd29579433f3f6ebdb90e41618f1105c9c873f6a4ee2bb550e452c7d948a4c593baf1c8735f2d7460c4e4328325bee43ccb26bf5ebf65ad9113f629c8a14856b7bb8a55e7b1159265af64c3f1f6d761936cc6a2ad9569fb9cf69d984cbd0d321c3ee6293da7f422fd499eeb92d1c559396d3f599dc351ddfb13b7239bee1e19ede32e2c45ed37db9d431e21e7d91f84773ed7a4b6a8895d75864db1eed461cc8afb24cca84d66457392526dd098d87217f)
(pk 8 27 0x3ae2f5fcba92ae60b2877255adff67dc23a75ddc77d269ca414ccff6450982df7c8e9060bae6cf08e1d5e23d11ddb9659fc8fd8adc8d2e30a2bd8e67ed0c21d0a391a147ff64c4314f4230c7ec96485b326642949fb2ee591876e63fa1886734b061d0a1b2d2ab32320e7e11fed64f68b906d458896d7bdb47fdabed2c22b6892e467b14e25a1906b9b6213374b9dab08b13d8894b637a64c5b46c657ca5edb0b62b9ac90db445ca52c83615cc26696325df42a2b9508b9d1d0a3fa1dfbcb34d99b912a1549565ab5b460790a5cf08ff1255844ff7e15ab8ba7f870a57749176bc5b1edfd0c576347c3c02277d0a90d659605ae8f83e7703)))
(br 141
(pk 7 25 0x23899c4baea5656288c25abcb23dabee65b5c3e0af7ae682a11d2bcaf84ab6ab03690584d6e9cf792ba495ecb1e513de136061cc264bc2d132e4aee382e2ed0a7ed3ac9858c570fb552d31da24734fd64ab65bfd62938a14b15d8d650a11ed89a2d3f595d78de40eeb82c8c8559a872caf6d)
(br 174
(pk 8 30 0x60c8f3c8b6960b5be382e479d96bf6565785652828bbd8fd9ecac2b3b6712c065e838a7e83e7beb1d7776eadc0e0195eb575beca9a67eb64b7ecae3dd74cd1269bb228ec82c1bc9e5061f0b15ab73e1917c56a48e032bdf48aeabeee4b36b756af27b1a67f038b6ed17d6e57bad5f68beae682454fc470baa55bad7adcad3015d8ecf65787df775c0954af2ea464b8a4e87fc35f0edccee7582d12711eb4a517c8aea891eddc956e9067b7dc8d3f3b81dd77518a2ec7b163e9625a52d16797d316d3a2482ee22bd1f5cdfbcb218a58d66bf)
(br 158
(pk 5 18 0xa247fe3c85417c8cd7249d2bc0eb99d6ffd43ebd4150bf627)
(br 136
(pk 8 29 0xd3998955707e8596453fe82b5d784c856ab750f03a9f1b5fc1a743732305a3edfe85356eaffccb7f8ff7e13248f92aae0b938ac8d0f0d7bfa550f1e7f84d35c9bee1f05cda3c5d5ad21ed70d734c5a675fa4ae34b0e7e0b4fc8a50a4786f87f3bb845e1eee2b4cd241735e1fa7e53663fa3d334fd3c37dcd7294a82e0b2b94dda456b343ee7d43bd0be88ae69287a9f4cd2c1dd8652272e742070f9b7a9ecd753e7434baecb3fee47fcd335df7099a38d29775cc26e851df754fde88fa14cb566d5eafd5e75c4ed598323411d0fe0634a1e9287c851d7b306a7c0e4b0af2caf43)
(br 143
(br 182
(pk 5 15 0xa5ce4b33c57d539ed882c73593aa4c77d36af5ab)
(br 180
(pk 8 35 0x3adff5675d3e0bb031d7900c03240f2e2d12af914aedca7e3266b9feee26ef2c0c755f4fd35d229f8f60dd77d1dd0ae723ede1e20c47c3c0f44bb8ee1256d418b8f0a7108ee7f43a0c8af2b77d4fe1e4295d6aa43b65a498b11291d57d05e485017da1008fc37fa111ab9393f3ba1c77418994216e5bdbae824613611d07148d246e787bb9867e03b062672a6f357d79ae428ebe87e278e039696aee078eb751d1eda2863c7c8e2b9ffc4e9f4b)
(pk 9 32 0xe8b6851cae6b91ccd5f5d8851720c568cc96ee20cecebfba9f1491baf45d6553b75432a7f41372c6a54aeebc6d46b51877669d2c7b0f94aa78ea159fd9fb47a7eb27b414ae9112572ad3f237de6667b0fd053fb99e064791e52eefac2a122f81a7e44afa38dca91f7dc8fc36e450a52d0a0fe8f5a9f81df417416790666b76e91542c30f025caa382e9faf48e6657ddd177933a856a2f8250444095ba7f2295a6d24e14b0f7db9d3f22455b724663569f70f25bfa2fad47db68c1898f68be6debc14bfb6d09423e30387a8426073d87d7a3f91eb581a91693c38998f6aaded587c0e61d3e21e6d47a95953e2d1f89c8dab5e9af1c03d0a2feee587757d1caec214b6a5ac91ccc56670e68ec2670b08d663e0600d0afa822261271d43c8bd70c6ccddc7ed6bedd7912774b3cc73f9d68add5a97ad783f17c6f50c9)))
(pk 9 29 0x65ad4736ac29c8357dfd66f2079836175d2474f2ef2b15a5660b73a7e0936297283ab4a8406548b67e3fa575620f484dfcab973f5196a58d35d2576d26acffeeee4911587421ae52dc81e93d42dbfa1a24ab73aeda484a7d2c430717e52eb8248352f54915c2dba99796ad2aaf0a5e47f5a0b5ff8066bd2d32bde2cae65c117160e85495088674c1dcce775b2c85796139cd796f54c95e378877329f4b1de563801eaebacbee4789773060b658ea0ae7331e3212bad4afe68c48d35ffadb2fd06079d67e992ac898be5715e66bb24ba4fbab92d4cc166ba2f95d32bb02b31e20bb82d252ad1e14e2cd2ccc8a073fae7fb3f63d84191a756b52a416bbf7171ecc56aa66af917fb8538e69fbbacae63be891e9fbca3accaf595cdfb2b0a9ed9d1ffae4aa5a32b95f91b9de4e7892cc94ab2be0e2de12b95cfecc1b56998ea3f0300e618fb2aefc2adff0e58e82d053303cafb7)))))))
(br 146
(br 174
(br 106
(pk 9 34 0x66d8e6f3960182df5331bc8a82a575d6a8bec2ba2bf1dab7905959146d12d39eca52506e661591ecf3eda5f71bd12f20400a4a5614e0905637bb6afa25863e891e34d6f1086af3046ae3a6a83d4111b1c0c5f23bfc6902ae2242b1f960fba95faeee01617d75c469afd8deeb95d2522baa2f91f0bbae6d3a58cb0d18ef2993fc8aee731dd8caf5cc6c888f7c30825792291825a73fdd7756fe58688e1b6586a45876fa183ec6ddcff2bd736f9ed6aeb90d2510c09d2de47a9fc6056ef1f54f2930baef3f5b87d88f7f2d0465daae9d42cdfeb9061b0968675f2cc6ee2de320d3f2be694587de59832ebd860c42bb1e3a6340b873ac13d975123ac2816afb066148f872ea263b2c398add7ae30dba6366ef981bae1547a6fdc87109159660c6ddc0ab2dab2918375caddde5d622fa3a824b5a9f669faae78478e39894ff13eebd049bb1637f)
(br 94
(pk 7 22 0x658c39669778e8257c77cb78bfb0c5c7ea0da1836779a2eabc77795302d1efc49639fe0d0382cba55cfc9fb09bcb9afdbb63782e3f74ed38775e7560c9ffdc9fa5806fa375772c9fdcdaa2fe69dde5cd31df09f62112f0cc1bc502bb9a768cd11a58ef8517776c75f469bb1ae71e3bad0393f65a191e7d94ff6235cd6776fe2e98c03cd268bf2d87c50fa660db7)
(pk 9 27 0x1aa8243fecdfbb4495d66ee0133c4289754d412bcb5fdae87734ede1df561914df665996041a57a683844ba5dbb835346ccb6e8ab4e5d3fc16d51cca5be1b7715baf112bd34fbc98c9ae884af0abf60ffc0a169bbb03bb4327dc79e36fa39d0ea3836820e86010c195bb94abefa29c16f8340234e3d358c6ebbbc6b995e151d448152d32ba3cfbbf2fcbaea9a829b0f86933ed0eaeb994caf0fc49b1b261b03a19c221a5c65811d4d1124d1f6e2b93e05a24c1a3cd523f2d732194c77eb9a58caf759e5191f0429bbd7c0834d0e05aad2ebc16b9d98843ba3d6f01518144806665afec0375beae60d9ec030d5d6fad252b9f965c7056eb2bdfb41028e9982c43bf6631bc0bd8241c07df32c34d337c92c163a7b13efba193adf6ebd6afa8e2124daa5781d05d74d7ed746adfcfcb57955877bf10c2c88b9c796b040a5d0a677dd1a6df44bf65d023b8d925864dd3b9834d21afc4fe0c835499133f3ff9c32b815fb4d4513f432e839fb0193f00aea68ea0f926a5c0289637f99)))
(br 180
(br 106
(pk 7 24 0x4b616f98c0f1d3fd171cec734df0b4cc8c8e24c42ff8be72b9df4fce725fdc33ec550eeb2dfd336addcd89bf9c44f613697dc53964b1d1ee6a632b87f779f8c76f1b1cec6cb2bb747c3a1142abc950ebf91bee31cd19b6ffce31abf8834771737f4cc3ef195fcf044673bbad4360da59818ac83215be53116aa3e58efa43eeba186e9df2717298eec64b7970211c0bbc9)
(pk 9 30 0xc7a5ffcba7723193d23664df0ca6573ffabd0c90c0e0ba8505bab507cd38057f710690c8c633b4fb57265a18e3b8ae7ab2e95ce2af22f056a45e8457b0ca6040b4f756fbf10ca15f8fbffb4b5e00c3a59ab1bb7e3ed7173d58055e4bf2e1a58d96b325d2a864f865b85ba82435fad526326bfb7c791e4797f1d2d30695e7dd0ad3bae0b4cf08e8ba9b24c3047b1d3fd1d7ea621fa2dd7a1910bb8a68f378a68f6e494360e495832adba2fd35f71c5372c379725bff936f2cc19dd0e92b0cfb75e8764d5f20d05b92582c74606eb475f926ee7b425326b4af509a24b22fb1e1df2d4c8fb988f29f8b6eaddf48c857ff75e1e1a5cb19e28384dfc7f2305bae4292d1c3c32d0d8e281e77306ebdba8703a18c6c23ed5e70d5bfc3983298f16ffb917add2f8feff03cab6a8a7c8afe07a4885d5187f72aefcb4931fc1b2ac699ab9af5db75e64c9ba5f2dffe3781e26b7a1939d2f3f))
(br 186
(pk 8 30 0xc3098105d25340ec21b5fade2ebb20afc8c7b3b81228bba48f1b1f7931747c03767b7b113eb7007bb6957808bbc45e771349fd8a4af6adf0c833f0132bc0afd650d761fa14d9a49fa19f60715b0aed1d243e5fa7e55a3c0bd10dbcbac8d8456df5d8bf56b9adc136675cd74d6f906b786cfb22a94111048bdf75fa6a4a6c5a94c088fec5afed53a08894cd74ff4842134d4defc5cbab747b0aec3f96135ddfb2cefd666536d2b70fb0aed263b8ad4249ae69fccc435ba148f10e08fc6583a488ddc8617a8638f2eecb415ce663ec57b4ddaeadc5791f7322a9708a187428cbc2d503983e244baf5ccd7a945cefd0d0c986b29ac2fd8c37095738f4d4fb26b760726aeba310d968511dbbf88c8a82c243716a9dde290ab2b71fe7)
(br 158
(pk 5 16 0x3fafcc981038bc776f9fe3cfd8bd4d6e8d85ab7d2e7332edc584ff34a4d21a0106c9)
(pk 9 29 0xe75bbea1c5d8f11c47c52c854c98329ad956071e7f6044bd23a01927ed36660d6114fec4d88fc09e4d2aa453fb0af4e5587f13b7148d8a6c8e2fed69a490379253cbb6678ff35a4838b9ba0e258968e3ca664ecc5b3ae3ffbafc7b2e6b2228be36e2b31f68c0f178ff7e5bc946143bee244aada988571d2086ddffd565fc96a8360e3c5bf9494d33112369c5f1fce6f974fe1b7dc8a432acc188f3ff75da4852af263fc2f8bc028b956fbbcfec956b9a6cc930fe85e73ae791b9a26bf81faf1fc0445e4852aefc017f135fd6c9317a9a67339609b4889cb75e5d03997861cc9ef993025707fe7cb2189bee935af10c7e3edaed5885f892eb26dd49afd1f761e5850360cabe99b7c072d32dd32edca6574796c74ba3e16f2d0d1c8c934d4aefda257ee700a988629c528316e6a562e1f08c0d9997761a8b7be5fb2d1c3da32b298f23e4b08a4138bf117f3246d1218e86a7c335d843e38ad90de3792368986ff9d35be922d87cd3717bffabe4286c084d77f73eeb3998b3791199294cca6b2a9c2649b9cba73ddb888b87499644996b6fea7c5e52136f9fbe2c29261d21b5da38a40817647f434b77)))))
(br 106
(br 119
(br 174
(pk 9 33 0x14a6ede10b75cbd23340302ebe7b3affb35c04af1bde44eeb16c115cf9259dd0c89f2c35e57ad39d2e2447398736d05bae82a7c56d12b96bf6ae4affa1392ee6084f6274329b75e70d7b968c77432242a234757da27b2195c177afd888c31175eeedc844168e9ab9a5b26659dd130be5796ef8ee9a157588aa72bbebc906526742f9ecaf24c4fe304b771384b7dbe90d0be4db9a9bae5b8b3dbc594a7e74dd3bb26378da9530a34d18088d68de2744aeb731e183a9cd5306b9af48885e321b7cd54db107754b2610cc9125d3eae796225791ceb5493417ec39bb9689c7da321869ef95cc9f8d86138877226aa9cd33b87166db9e4d5c5b7221132bbba3eee62ec2f869b09ddb9eeb2d78c86b9a5c3da8f191bb89d84830129797d2bfa85bd71d47b6246e742fa2505d52e3757a899ac61e72d1d748f6f86c046f77138a5bd16bbbccd23eb92955e3ede317416960944795d74cb06e1de39a95e214609d359b731dd350c1cd865d3a15e49e4d0e75e49a1caf353fed49af1f517b352e1376c58c77439833fdb11bcfa2ea33988fcae6ea4d578ebc645d8c97ddc6936d120de512fa3a435a91ba92cc6b98ef96273b)
(br 136
(pk 6 27 0x1b49361114fdf75b8b5f614d699c6f78f895da27753e63a11d492900f5634158b931a64c3312ee8e7ea8532e6c6af5578db7a6bb0323)
(br 154
(pk 8 24 0x165e5f78936f48ba3bee9ab2cfb3db9d0c598baf4864b463772c59fba3530d7a338be99e9a62c56bd294b0a82574d59b07e1cf58a8eeb9ed7a29a54cf46258c5cb3c5f15357cd50beb547854b9e49b5627db14ab1a5ae4e2e12d9c12157710c715d7df3834f897496f2b7232b9d7a2aa7438aed95f8d11dbcc6ea9f6426c66d69f77138ad496b8f618b7753237d5082d04a2caf2e85795b5e3bab97a8623cdd11dc87b937c86a4796189b67468e7dcb508ee423dcd0a90f8b682bcb2be8c6c6068dd7bea4a84d74163)
(br 158
(pk 6 17 0x9afa1f8ec4e6d1dcd7a4faa644f8b9a9a309d484fe35ab0dbe476c0db101616baf504ea85)
(pk 9 28 0xf621975e32b9ceaf432eb72b778cafe2dd726f109e0ad3afd590fa2a7dba6e44323f4b9a6b44dca1cfcdda9c2b2e87149b4486873ef9d690309d4ad121c5df861b795aa910c08ec271cf35172d43b2168a4fb21e2923b4d7739c22d8948ea4a7fe4e3f56e023bea238ea1a4a3caf73bca55f45d2139e6a0bae27530da431bcaf114fc758d9b7a52a1460712b981273a7ea650b38ec56f24ffaeb72846df51fa87162275e5ef89aeeda06ce7640babc5a6d75bab9cee863cf54615f34177a19de4441b47ec0e24250cac8da367723cb0864242a220b5950e5cfcd88cedd05d6a8e73bd08ab97adda6b76bcaf37e9f491193ae8c19629382e29dcd7a228d36133ae6bd9f8468436750b75d32753b95efbe28e692b25d3a08e1b3bbae73cb6fa556542b99a2db483316d12b9af5e95e276063aa4cb1732768e17d2e627d38c2c4f9753aa3cee44776bc8e7469c9e9f05a8b85a213dccc1b037de730abcea8c3b345a860fc777947b09c58e95f67887479e7235086c6db2ebe5baae64342a586e5b4ba77010fd0ce58ec75a2f257af4859b)))))
(br 123
(pk 9 30 0x12e38124e4281b81bae225a13a5c4bea31c16588761581b096f798dddde5cf3be16068b854a5334a8d375c7643658881b1c634b91a649ab5f60778fde5794a0b2c9775c242842c69b54fe457b25cc998bd878e77756d3aabc44775a865967d90e849f9dc85235e90d96ef7b284ef6f1d6395e2202dba731125b717de999852eeb8ed64f69b5bc8c8674214d2bc44c2ef2725c790e70ff6056eeda8b87efa60cf16eecb87059ec8aa5231df7a191d266faf27359112b8561b7ca9416464545c78bcb697df7aca5474097b7d9a1df33fdfdc874d03cce8bef6c752aaf88837ae19e5277113071dd752915fbb5073872975cae5b8423fd83e891bca5f63ab23b8f3751e7e47bf7041ed7a82afb9c769599beac9f7f63ada0da10471e5e877deee7791376683453970ec0be4cd5c87266af4203e195a8ea589bfb2b88b0a8596823b362d134f615c3dea54a5ce3b41ef1125abc65a66b54b2ba14573bd97bb6f5d)
(br 121
(pk 7 25 0x117138acd32e2db9029f92682455cd425783453ea4305bbc7445be4cc6f64c162105aa696228bbae419ecd70fa33ae49887bc078856f8f11e967410a5db8a64e36abc8f9b266fdd0ae80fa9aead5fe32c9605bcbedde92c28deeb89d369fbba0ae64352a84af06a3cff10ade2444b2d6bbe85)
(pk 9 30 0x53c4beea111dd6249c8e25fdf899736c9912c62b9420f429c52e02cba3a7b1a6a55a94de5424eb270e68ef49565e4c67b03e6945bac8512f88c34b0b45c2ad5b0329591399d0ef27b50bad363aafa0a4aeb26e765bb8a6ef12575c79d2f81e3ba5da2b2c9bec7889b985a6bd3b98c857e191334ba264d71b7877aeaa78eb9a4ac95eb792e5321453e29b03cae24df6bd3190877ea6abaccdf48cd50d4dbcb83f9321b2c3bf12187ff61dd8e64e2773da66eab7a090d36b4fdca853f23be062b2bd2a43754b18d42d70745ec79fb4da998d1c86ee57addf4d33d835b42bd7325835f7552a5acb43a3a148705a0b777da5aa73f78193323635cd9325d36d12bcd706bae911f57bdb96f94f88ceed2c694297fb15b727ee09c47e2357867948f90e88d6920d172bd377a7edae5086857de50b03779387337cdf4b50af4d714df0cb5f6dd23f26b78a7c53625eae5942855d1121f78c7d9bdf73be5baade0b4ceec675976f40d6b8c7362efec6babcc0d0e481))))
(br 154
(pk 8 33 0x6edbed42cb039a4eecb1b218b9c92ebc91ac98cbc5d531837f3c5376d75aa22379fcc1f788f03165dc77415d29110a9262f5cd429299beb2e3c7b0a4deee65bf956d5bf14376bf2eee8893d94855420b29bb2dfd819698d6585038bde34cd7332e4db8056d05a0abe575cc62f9287e8a7a277a36f8130dd78ac44930c1ae91d18dacf7d2f7443f50b56ec17dd839335da923c058d641776207b56e815aa6301d6a630db55931a6fab9de80e3f386216588a85651f3419b76a0744a368b54471ed394ac98d4376af11bbcc62b1124caf4104c53eb91aea6cc805976e2377a38bd967f9df9c2f5429a3b7b2c958394d0c77658064b7e0a47e074d462ccaecaf923e5f8af285b9473db681c028cc65fe062b115bb9c7c7f4b16a1beb4f1)
(pk 9 32 0x236892d34bd1ccf08e3f395c3f3bc9c4616b325a194923bc89e67769f985de931f7a4762340c46071db092df7a8ee5dcd13e172bc3aea4b7f04e015ebb84e0eb749738fa0b0baf4fcfebf6945c96fa9a3fd84fe8ef213cd6a82e3b49a997603be369dd7e4fcfed51d4903bcbef3b7e6417bbc29fca7ed27f75e49a3d7649df617d45c96a429368849692573fd7eee1587e9b791110a54a76f6ab7c5e9aef2ad84935b81d3f693fa5c4cc62578d33955964d8321fe7296acae69b8ffd0c81d05251c0576fa3b13e3ba5ce79935e845dcd00a856e9fb49fc966df23b2bd051729be9768cc0d2edf1300f1c69ade92a850e9995edf24c8f6e5585f76c243e91da7e7f4283a2664e0e9b509482d040b7721e3d35ce3e224995647bfba8ff3f00dbb489b509dd3309e3c3fce82412144e976eadd670f10e94d36824291acd35d7b084da42140566dfbb29a6adcaeea468f696d2ef0324c533b2ad3f0d)))))
(br 90
(br 174
(br 118
(pk 8 31 0x2f5962db546f63596499ac6b07bb84e74cdefc7779bb038bd5bb700fd1d84e8dfb17ae1281e955b1bc8e0f234748a026b23abacd1ea49559f5ceba3053777a563ec72d6788997045bfd790afec765db545b52eeba1693876edf48cd6074aa3d6e82fd95fa20e93a5c075b9e54a099efac61772aa5f519acc16fb95c04c3d75ccaf17608ac8e8da24b8531c8ac699e9999c8ce86865a5ef51c0e77431124e7735b2afd96432ef5)
(br 116
(pk 8 33 0x3ee3bc6951cc41c3d6a2f5cc56b35f88b0a095c47cb30abccd0596452245db5fd812c20f18624bc8f9b8afbe6737f280bb9963665dcccde3c2b974059596ee8f73a1c0eb9a0c773b25df41a3b93f5cebabc15b28041cb62f1395efbd7431dc0f3a0de22ba65cb44afd668c2d16e6e66e83230159f5ef41162bc769c428f0592e5aef8548f3ab986c770257846f7ae929d72710e1cbd0d23d119e116fb3719e04f1c9476ee6ee5438ee832e2cced3bebc82adf3f77fe0b8de674643ce9492eb9834524e13abc3be6e17efde887839df9f543ae8cef0f75e43f2865913bc3d1efa43f9dd3ae1a2d5de6a3bae9fb6ae4c87abcca7487c15e89ca5ac3b96f5466faa4efa4bb7c4795841a828f63)
(br 125
(pk 7 29 0x2fcb87a082d956e928e806672bd335e98c4e7987689e4882c8ec64b93387934eb72152d23ca8c61cf1aa56e074104582ef56e4b81cc64e0689f2cf631fec87f55b5a90fb79d63c0ad3331c75b1d57c4e47f26765a09ed1e07bb9d56ef16227b6568bea1e8747e6ed51b)
(br 115
(pk 7 24 0x2d770165318e96a79cb44a648b49405d4f61b3fca5d7986e747bba0857f92911132d64f9ecc35bf29958cb5e226dad45e76479e5acec3cb5450566b774cd7a3b711398d736155c97)
(pk 9 38 0x21e03c86f2155ea099435fb23cea8f3299e344f82dd711d8f76dfb4a9df29ceb9bec5785c77430fbbd3ba32e63a2a60cc9d4eb515e3ee3dbc7edde0846e7779acd1739a957edbaa9cf622ea7703f2ccbc28c2e58389ac682dc854af26debf67bb766e3623896a935d49769cce9565a3cf677271de4a264c1923eede5ad4c33ba555382e48a61f0943530734f6470787dc7049dc56cdde2c1aeb7d5a9ee6a6edab9e4561a8063a99bac1a457d3ddbc770b8af824d653d983fd9d7071d87645aab71bc4ebae2b6236b1dc2bf51e51ddda768949865c586f547760d1ee2b98ec3dbebd153c759815a704a4ab50d0eabc717735c101baa77270bd5bd52de5b61596d3a091e3de4ae45771dcebeb7f3710daa0e1dd6cd6cb751d72e1edf5d0359161c8ddc6b82d587b721b306475b06ae6df21e0e472709d5e06ad4e8b6527702acdc6f41e0ef0e79d500da775a3dbeb5418781c8657975c7f65e996ba071ae1e82718f32ff76e0ac6b75cb878ebc595e52618341527d7a272ea98eaee0d6318cbdcb4b81)))))
(br 186
(br 118
(br 143
(pk 9 29 0x138ff03b0d6eca43b59d74280aec5be5bd9b41624b5de9d782fd861a3c066603decd68e8bee77732d1c44ee8746476503ea84630f2ada1d252280f57e230671ae8b011ff8ed85ca0a57a9258e772babe99b281d4b25c48cffbee7b00ec347eba08c3715790a02e587d74149fd925c5ab7a06ab9b708beaf14d62b8b73323713895c77fd8114b263cdcf8a47f535926745e4c61dd846eb5385a6fd91ec3b77dd88d24a38930f332333dc467e5981d92b4c6195ff715f0461db8d8c923590a95a65799ee3fb15efd95a6446191f2d0a1109e3cefd489e73ae7b5995e6af1bd26e2b9ebb030a88a249311dba48358322c48507f96275096e02d633d055e35f5b7933233ec7f81e460e92b54e27b494ccee22d5391a4aead503811dcaf2333d25d72857f134cea22855bc8f7654e47962de4dceb713)
(pk 9 30 0x127aa66d3c94cc44176c4730a9df375927058773ac961cceeb889fe3bb2eec99f923c2c8f00bbbec4bb5bd801eaef2a3aeef7a22417852609255e5d9263b012b9f7fb15d24050c0f47a5c85542b3494fb1a6f1a55d486bf78b49384aaee735bbe512e9278a2e58190d8db780f0700aec0ec9a842a22778e0b9e472c61bba66950a8d74203abd1d7a434291209f2c081cff5a92639f7eaca1af2db9655ea67421385bf6470d7fdb3cceea6b4abbb9cbf578d687aa6599b93badb87721ab90ab713248af21f0804cee78ef1493d1649ea5cd26490724e5aa70a9ac07c68d72bedc96999687595de18f1adfe4532d0a4e24d5c122b0d197aeea221533dfb03a395e8c21a2452c24e50e59dcfb3aeae50e356d0e75daafaeb23796589cee3bfed6e8ed102354ee7f8844532c6ad95c9322da9952e1d7f269b7243bf20904c1bbbf6b524cae9288c7f1))
(br 134
(pk 9 30 0x23c0b39c2e586516b791ef776ea6b292fde349a9c3b87773ff335cc42579255cb99acaf5eac82cff869fec08bf9980e57d1dc0b99c12660e3aed5751159ccd05f49787340e3bee442b71df9c1167b5988addd5f666d543c49048f9a7fd6eb3b6c835099cae5789d74dc9dd3324d640ae71147aed34bafb1ca51ac056622eb33df1d6fc6b8b71dd41287b03738059c8f763b9219c9fae0b7ec568f653ac316f3d635eecd380dffec0f3690682272ec6b91f95056604cfd7177abbe35a3fabb90e520e5da3acdce82b7a3cb325d574176256f92adb43dd75ab7dfb5fb28249722997cb55f4ff78a2b03bacdcb0aeee4b89f08273bbad42b7baa3d6d6a2eddbe82c11bbd51de08b627b6c277edff5ccae0157af5d71b16a8faaea071dbaeca5d2bd663d8115f42d12676e47771977e1603ab8077d7a851e72c4eca5d3b95c0e9ac2b747f1)
(pk 9 32 0x36a3c9764dedceb989c852bf1ce747b2c34d8bc5e11dd0c993b6f8af8d06cbadf5bc772a4d2e90abd739ec456f615781ddeaea98cbcad52bf884ecb7124a1b08a5b5cff710c4e77bb238897abb9ad3b555eb5269790dbe8f1115ecf29adc57f8a33cec568c037e5ec961104ae5ab78a8f1dbae0bbd470117b6a488cccbb2333c265b49478c52935813bb0168a499e314a51e6b6bbb83b5fcc855779618a05c918c1b5eecff24cfbd8976a5948a6159072cabdaa232f26c7adcc37e9223f1493964309f38a64797a0975356f2bf1a6a9beba8747853888ac0ec3c7f61dafc5eb5715b9180974d63170339d3525c07a81b9a857d8dda4add1ec98ec3f7101634d6c0e6d665da84775d5cdc51c26df23214cf24d121df56b575e2289612bcfb32eec35efd27352fd77fb10e083b7960e26b5b092627d81b2e3c1fb5e06172f278d6b21426b51db10daf42fb03fb949a2158815fd9b5dfb24cd7948a7ef324d46c0820ed7fd9deec8e86b2eaf148547f38d7384bcf6f0f)))
(br 180
(br 146
(pk 8 33 0xc68521c0a4add6c56f6ab728267b2669feea1655b206ee951aeaf03a6882dd5b432e8d557b58c68c5e66e6b117c77e299b1dcb8b5bc56c1900c7fab8ea3925950edf1594ae68e2f1dd0a3ba302255dc852063a5246ba2bc49a718b05975737b1599b6a4745e8e578f2be0eebcaf31d98ee3bbedaacaf1f388f7e31a16dce7c21d97434c21356f637d793dbad2a5c5c720646d69a6df7508213458dde3c633be503834865090a0b75d9bb72072306abd6ca631abaccbad51b)
(pk 9 33 0x5786d08125cae4e07650eddc4a93ee81d6ef180b2861e6f1e24c34f1fdd2e12697c684eafa34036f3c90e439d81d849d4ca363b7d345e5d18d1be8c64b82b5b18fc6c286a075bb0a089dd16bfcdc762b4d1c77736fa1403d1adf42f836d4ca37ab124d350390ac9849d1a3bcddf48caf6f892275b0d4d127040a1df376fa68348cafb79970ad45e5d5fe0c87fe034def6e8d03bae3b75eb73ef1ec9996b1234d40ad65090a6b479dcbab717b0afc5cf4e56981c7641974da50c7bee8f468b7f4a34348f2c249950acdb158164d043bcdc974d65804f2c6ee10ac71c0eb66b37d1807e9745ec2bff1609c85a379c928f294ccce43aba2475be075bb9d73b316cef361f709951e66b781c174d823850a2bd09436a66e2764d37b914a5c052ab62f09ced0442bb943965339d968e02fb1e5d236aafc6c4b80a0651a3b43))
(br 134
(pk 8 28 0x1591c1b029933d861e1ddab551e924190a576f9addc1f8ff6f90a5d5b75a3dcefa075a8b65d7ec45aa8f1b71610ba8720db4e8d1af7edb72c35bba4df8571d1db0afd4b885db73bad1ed175c17656e20d95f84c7757d1eb75933db526f44293377b30dca3a3dfb5bc7fbba240815f532f1afdcec216e38ed7eb3478d83698daeb0af445cef18ed256677131ffc72d6ed140d266622fa15795916261b297eebb4595322c4a61e6d4484cae3ac207410db9d735ba8d4ba699637d4a15b937d9d12bf0597ac58f6ee6f9761c74cbb32ce488edfcb21c0456fabaf181d7e3a3bc905c3c92bd8f688d3e588acbc9b5befa211d5ccb3bd9a3ba38fc778257bb0978f597d5ba084cbb9a4286caeb9bf617389dcaedf494d63)
(pk 9 27 0x12e5b0d94a4b08e21b26e15b4a89f493c8128dbf9991eee09c0a98922710bc67fa95f54cec5ec6df475a903218012c87eb6ba532de3c9a838373c36f8bcf3366651a864c8bcec71a3518b64613179dd3536a78640d344ff5e499e5468ec5ec659bf16cee15114717a8d2329f3fec23e6933b9936fc9aa48526ea9841c045ec6dfbb00b7c362f47a697524832157e464bacaef2cdd236b0c69b77665db09fe3a42ae6df2995c5e7dc47e7bb7ef2c3b90f9c9364da729b7cae2f7ec7e3f6eec20250b6a94c5ec63bc785e5b4792226ec998f5d0acc68e679494c86fda6409fbb73ee8f7ec8f7739e398cae43bf491d03daad175c26029998c361fa394a6a6bc85bb2999e434cbf76f1976629bf65705b7d6ec6762fc24f2843930ea5591147cb3550a572e81dab0ef4584ebdb809667664667bf6d619faabfe30f)))))
(br 174
(br 78
(br 145
(br 141
(pk 3 5 0x5b1d5ea54a6cb)
(br 134
(pk 4 10 0x2fe24feee8647135dfe5af56f31be81c97)
(br 143
(pk 6 23 0x196fe9f9f636e54b973bc65a82928567f495dc8fa5c4e71165fd8fe2dbbb4a291e0a20ad9dd1e97255baf29bc6ca05570e839c43b124eb78f16b69fb5a2f99687115ea3)
(br 119
(pk 8 28 0x4b75f2c1222d17d20d4adcbf68e3a1b18306ebeee3ee24b5745a593f4b93f29ab913e891e2e2ef1b54dec61decc6b34c6b3ff3186c96fda197ff30dd165aae4427da290e8f10b544566533192edcf4948af167d9f72e348f81c3c3a0e272383645d7410de865a1bc55f4dab991f2dc45ace274492ef26e949d12f82ddc8333b8ae6ebbda61b635f5e4772721f04169dab2d12d8bec275795cb1ad90f7ec2b773194d5c8f7ed252289cc643e7e0a3ae3c8ea3e3b69686f7716a1917cb7d23e256d665331baf02afef56f)
(pk 8 28 0x117f156cc1b0a4b91457a197b7373a088ddc57fec7d827d6f9d8d6f2981430a45f870d5a5de1edcf2936ae6579fb29f93cbc58bb0387a0be57b73c2a38b5cd19fb454cd96bd31df891a8791ade0b9490da46c2b7724d666eb597e5e0d54c47256f9d15615015fdc3c0333a54a5731108a1a677e5fe58440a92b495af4095b6527fc166d02b7d1ce92e963b93822abe210f7fcf121dcac757e211bd12c29fe559ad25718f12ab605995a5dcb9a33fdc46b431aede2700d137e65056fbe92e6347ab9e2a097e531aed60b92c350a9836f85cbb92e15e58116ffc51be1e5b634489c8fe33f32bc8e887b5bbaf44e1bcbcc64b8156f71473ed12fbaa07)))))
(br 166
(br 118
(pk 6 25 0x5b770683bb50165a55e2da46f2d01df6448aeb7d4cccbc596d500de2de40e3b94bfa385c8933794fb0d832ae56d74126ee5d0b94fa9cdc954316d5caccb6f437cfc97)
(br 104
(pk 4 14 0x11e8191d98607432cdcba5ad21b2dad4fe188d)
(br 88
(pk 5 21 0x30a2d3b55ce1c7fe5375e8978b4d61e1b1df48041c3b499a72985c68de929cf7ed5)
(br 106
(pk 7 20 0x3886d837f8e6b71fdbac1713ae6998de47478069989df573023ec3c0ee2b98df942bbba388bad1fbe3f7e427225151edd2562efe22baef2ee472b3c9b46c1b0a8add7038880f2cca3eefe5a02ee151f76a2700f143036ee439f6577124d1c77cabad38881f482752619d11e275d0d1946d7357cc190d06eb92d05da44e2243bd09521773b)
(pk 9 32 0x5cca3aefaba0bb7c0956225724c47cdefc8f7f1065e6fb37450091485736b16f106805dc5df2b52adacc18e2c530182ed14ccf19d21e3c53b992ed3835d783ad65d3b9d9fc9c26f1265c321f7022175b7dac5e999264b8357321cba0b96a3dd79dc9c44fee2864da2d89bd35596df3ecfe0d60632f1a34c16fadf75d75b9306e23aca0e00dea19ba0a719407f0dad9b805fefbbba66018520574bf576fae6e20d0dd237e8910a18fb7911b5bf9ba00e16d5146ee58bc1c978786370a0d6ba0747c38e8d322d624b90f8644f8de9aa4a05a724c77ebc6b23a414dac085445a4d5774744b897365929ff0efc5fdabf8d6537d90d2352bfb348fbbbbad1da475967f7459bb1e434cccaf2032fd15c42d306c3c2e5e2d58974420725f9c1defde2cae4521c3c970689c0e02c323c76ca73df80b1ad51b)))))
(br 134
(pk 6 24 0xdd15dbadf75e07475f97f971edd4b96f9f6ebc0ebf65ec42e581ade0f2060b926d698a5bad63ef54972d68d2d6f487d7263)
(pk 9 35 0x40d5dd9403a56d3f038bae3966d17997beb995ebd238689fc3c42860e79d00b18ba2eca95e3a9f90d7aebdbb468ee8910b8a3ae60706bc85c86dba27d7a27b327e02a62d61edd1d2995e558345e8f0b90d89c4f98ede3bb63ce1be6341e0581c3c2ae8b78b7d13e4ba3c7745cde56b9c3dfcce998ef1d1e3fad3cd1a43e9f32d181c2a4bad80f2f068049c520788f5b4cc357706ae80e16c0bba183fb0d6cee2f219121e7b7d796f8bc1a4bb0ad8a7e2d9157d2a275790f21eee45218bc1a4bf38ba7610d6c6c3fbba39d1dc4f6673a98cbdf362a35746289dc5662f0d94ef7ae0ee570161436b9f5c8dc407ad404eea7c2b9692accc70f25c777e3ed25692331b031d739757e0a00fd779023abd3b8844e0d236b21e770340d38bf99cf6df51a5dcb185eb82eee1fe39dc5da34af1d52713b9397a463a77498eec611bbe8ad8ef662e9d8ffc77b79d77ed4c43c8332ff0d736b29739f661b8af44e3b25cc77e30c1aa34af0a75cc74ba22196c33bad8b7ed33cc3cc641bf8ed66535fc48141a746878b7f970f2dcfce71bd5))))
(br 106
(br 145
(pk 7 29 0x8ad899b9ddf68f7118cef045d31bd7cb31b123b99c162257af654879fecb43691032719c95894cd2c1b4e9ad2a2b43bae0b417f2192c7f93beb2faa3cc67f806b6c42826d7f1dff64199c77eb986dc0e575e97bf43fddd0cebab9e275274cc2b69c45fb2b8066b99caf615eca92f444794bfb9dbe9281d9314ee82cc6871ff2add2a3ee25047fea9990d2e078348c35)
(pk 9 23 0x3b8ee7607611dcbb9665a54c643bb1d00e925c03c5ce79011d90c97069adba41d1a0d487bb9fe8900e6e2725c5ddf17434862eddc072c773b0380f1feee03946edd8358d66e2e81c1901e4701eef0f51a0d138bb857a01d11d44e4c0251adf34c4be1e3d70732ea3bec8fbd651b8b5dfda5445777f2edd7231db49d7e202d1218fb31a8febb74dd7f91bc6ee073377fc285778bcdcff15c30e8d7d91e2e5346b2df73fc4e99cab376fae9e2ce892a25dcec2b92a0f5d1a63ac2d623e1c776f9ad8551afdae6955e8733a3bc2fa3bec87c98132c60d75c774c2dd9f9841c47218579604eb8eddda585cf947f8176ec7933c21a90f3c6618e7be1505cdad119f2aee2ec490c744e1ffbb8519c75e03f75763c8fcdc07bfd333269abce1088d44cdf6cdc7617d7333789114ef8502e4e43ae6ed2cdf08330df6e710adeebd468ff851c7465b0af5ba02fb43e3ca35fb6c5bfc476ba631fc1c5dcb6e7380b0ccb93878e86a7f81d46b48ec020f612bd6e4b0752e4e67478c24e1a63056259d9963c7887e5fdc60f88c1b38978435038bf39be93ef2a653fefbbf5))
(br 121
(pk 7 25 0x27e3fd1e461cf0689d469e2d75e4173f94c929fed5c2a0a7e4513ed66adbcfdc49760e5fa5997a8e6d39eca46587e58caef36617f0c426517acb937de6e5e89cee218f1754c4b9a8ba33f57f666f0be14c7d1ad675f164b89f31813aa8d65a6a07651ff8a60a9b13eb792e8798d7f6e2eade0f)
(br 136
(pk 3 3 0xe717f3b1b37)
(br 118
(pk 6 17 0xd6ee8207117d232bdce957ed76479cecd4a55aad66182e82226aaeddc7ffebc45eab76abe81dbb3f1dff64fdd1602bb75ec1ae98c07afede4371)
(br 158
(pk 5 23 0x2e735f63c3522b09eccefef299a0f38bc4e4607b54fb5bcae02bb)
(pk 9 31 0xef85bab74789f3ff38771e5ff7ed55bbf67d997e303c3532c3bc9469ddf0a4dfdbfb292c0f8f1dcb70586b7f848e7f4780f9c27d976f2fd0c9f83b1a99c3c37ddcf657ae6827f75c4fa6abf449f70fbb2b80f020d0461e12c880e04127b45df5d5e59b88d0f18b2f11416ab7d366ae6e9fae8f6862ebfa6e58e95e05696cdfc65dd50225a968baf23c89955c3523cd5027bbb0bd1422d57f17e45190f434110f1acd0f396674102452b83cea45259565d05b44448627c428e5700f02cddaa561aa6c380fdf2ef088a929edd75fcfc02f374d8d302430d48d77a407ccddc2f18d87a66ee5f916f9745dd22ec2fbaf0ee04158bbe8ac44355fa990f0173c7886bb3eeefa22acbf7743b55952547a3be975e2c4f9140f349afffb0a60e4665ae95e9a2255baf4fd947584457fb710646f25d0d6b0048121c5d072acced5f23fddc87c9a3c4201cdc5e9a1d0d2196776b98ce8e9981d6ebf06e1085767fd6fa76b30d3f4b5bdce4e05df447a39f55f6f957f86225dbb800e3eedaad2273eca6b72106996e65620e0bc086a9988aeefc5dcdc869a09d741a77c2d69fa59366cbb7fbd)))))))
(pk 0 0 0x0)))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4.result
