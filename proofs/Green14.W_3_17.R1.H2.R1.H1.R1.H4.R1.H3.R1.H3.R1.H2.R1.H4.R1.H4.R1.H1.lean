import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1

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

private def cellTable : Nat := 0x4001ee00159000c63daf61ee7ae000eb0004480051c0010cf3bcc7a1e53d2f21ea78e001790005c3c2f0400086001f70001f80007c00008edbb5000133b2ec1dc75ceebac779d58001d1d474e001e4749d18006c1d073e0011e739cd8003b1cc72cefb94789c98002d40011a001c30001a8007e400058e1b84711c1800431c06fce2b7c719bd38ede40014a000e46e9b98002b9b86dcddb6d000568004c400294d9b646d1b180034c0029cd7b5c6c1ad36ad61c86ae000c1000b48006b9a869e00059000fa80083400030d1b4500104342d01a467cd2b3d0003c33ace400124cdb3469999352cc4002de000d86599580072400308c9b25000ec8001719063cc8b1d0006831ac619462ccbb150009c8002798861e0008b0005030ac218660e0018b000a480017c004060002a5f97d8000717c5ecbfaf5000352f2bc4000ca001e25d9752eeba1805ccc0ae4609718006240036a001d3000922dab616e5acb7ad5000ce2d2b44002b600186599652ceb217058cc4ac46a96180026400324afabd0009b8001dc000dcadab4571598002e95855caeaad000be8003ec00298a9aa4551518003e4002c2001985394d29ea615052caaa950006e8005994851e001830002380014c00066001ea50941286a01444fe001c44f93d8001c93c4eca2a75000ae2729c1464de0013f0007f26a9a40019c99a644d93129298400302001ed000288000c40005e000144a9298000212849c95a4d0010a24a9240008891a444b12125a904002308fa3c4b91d8003991c46e0019f00041800124002148ba2c461152328a4002e889a250006a2228811a43e0006d000dc21a864002c485a15000bf8001fc003fe00207000fd20a8210640e001f300027202801023fe001c63f8fd20e7e4001007d9f4420f92127c40034e000bc3d8f58001c4000ae00021000141e2784000820000d0010d800848ec3ae0020b000a21d2740ea39c769cd001101ca7240002e00012388e180002c0000c6f9bc380dd8008ac000006d9b4370d9800894000746b9ac360d51c66a0ee34c779a43c8d11e6684002446799c3d0cd80029c0015065994330c91ee6410e31c9798c580c580043c0028461985000bd8005c8c02fc6097d000668005d8bc2ec5e975000d1800310b82de001d50003316a5a4003b8599650005f162580b62be001a1000e08005c0ac2ac569542b8a98002dc00356001ac298a5800468a428c539442a0a1172504003660012e2789d8006589c26e00097000591324c09a25e001d70002d80012c003dc499242509112a484003be001e02388d8001508c22c47915000cd112444001e04390d000428004508420e001642088110a400961fe000db000a98002707c1ec3e8f5000478005b0781de00095001008007c40043a0020e1c8718008a0701be002181b86d0e6360741ae0007a1a8690ea3440035200068198650ce3207618c3c8c41f86113e30400266001bc1785d8006440007a00205000f30b22c05a15e001ce158550b62a05c14e000ca14851800654001342789d000af8002884c12c268941404980038c00156001e9000e808a22400398218841184108e204001860007d000d207a1e03e0ec1f8741203980063c0009a000390003106a1a0360ce001be0c83106e1840018c1785d000588006dc000c0158550009d0521402c09e001560982505a124001de000f2088218003240004a000230010b03a0e4004580d834078198000dc000200b82c060158008440037409824050118007681003e001cb000fe01a0600e02e000900280903e044002d40380c080050460203800c2f80431001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x21000504000000000000000000000000000000, 0x58400a00000000000000000000000000000000) ∧
    ClosedState 279 (0x40021000500000200000000000000000000000000, 0x58400a04000000000000000000000000000000) ∧
    ClosedState 279 (0x40021002500000000000000000000000000000000, 0x58400a04000200000000000000000000000000) ∧
    ClosedState 279 (0x40021100500000000000000000000000000000000, 0x58402a04000200000000000000000000000000) ∧
    ClosedState 279 (0x40021000500800000000000000000000000000000, 0x58502a04000200000000000000000000000000) :=
⟨(br 162
(br 181
(br 119
(br 152
(pk 9 31 0x1e71ed7a6adf43a4c964dba8c6f547e319d4c57bafb60ea7ac9f6d468297b36f389747e0f11969a1f8ca89273cfcf6f3489b71dd3f9b7dc67df60a851eae667d2509cdbef19ee894a8a977995584b95066c7444d4cba4b807e315591c4b899e68db780a7454b99f037c8db033f847f30d88e93bbcbba33f2ea5a2267c1b59b9cfaf4fa828f5939d546493354fe97494504aacf929bbfce49d54ba71f70709f8a955b6c1ddda2338edbe3e3bc7d9611bb991c061f4fca33d7ce67c46c1471fd52ab2da17a6acfbf74f3f7075ad9a928f176c299aa46777b45dd0537ce3476307df2108a998ed5292cb1368955a3f2da67ddd053e65a49c8d2510ed1f37786c6bbeaf51f9d43efaa0cdc55e671955be96a4fb600d27db2a2d76554b89757308d36312679c7bce5578dbeeea6b709bbaee03d89c44db14281ff545a6fbbd1ef338caac3a8d2ebce4d1f88ef96b9bfdcc4028b45d636bed8fe53658b)
(br 124
(pk 8 23 0x1fa4da51e6d8b0482d5179c25f36548f0f2fe4527ee6de5bc25ee06099fca6db22bb9b64baf9be168fe25d13ceef8917f284b24323d1d21659175585f1f8b4cbd96ee3b492f924778a2a2f82316428979ce4378f6b94e226d322ee7b5e964be3ddd91e1913225266fe91e84e114953e2a3f2f94f46ae65b83847890b79d261c2211c881d0f34197a8ed1e47e84bff9c8d22dbc2108f2a104545ebfa481bf39ebde11397b128e3985a3fa49d48aa72fb1924fd0cb2c4b351e5f11fbc8fa73d4429272f373761339878b7048f40ebfbedd)
(br 159
(pk 8 26 0xd94de637686feee04e6645234ee7347109e85a0f19fa30771ecfa72e88d8512a974b4a617bfab49b99f0b42cb69f246bb8fed1260a98dea054cb74f98933dea056e955a489dde9a3b6546889d142e4e3b8b135f2b5ab39b8a85a9c93a985a3fbda9a668913289a388e0514f7f49e7e24f4ef510ae818457cf382927036ad018aa29751e73054ecd10b135fdbbef8a1d80feeefe2c7a1697ccc5f314fc1f17a416aff945f7a81ecf85f16a2873f305a065fe0a2fe5f2682bcc7637338ba8e53228fe7ffe809d585a9e4e0fc7187b5c747a077d)
(br 103
(br 161
(pk 5 18 0x1d34d93bc4122b748df54db567652729bd7f07999ea1e48fff)
(br 71
(pk 9 31 0x62f74eb6b43569136d2991f37a0a0f3ed2b6ce6d8ef0c2aae91f111e3a7c91393b37efe5384f6e4e7b537ff8e20a91de2667f6ac39a4ba9b61dad1cdfe6ff9d05238e2f69b6ff1cdd409f1390dc847f0edfdabe99fe67c7c7e099da902ac79d72edb59ca88ecdb5edfee32ff4622b192cf3954f929bfdea1583cb194c1b78aa0b5647311fc7cdbcefcf188fae8e9e2e918793458bd8f943bb1de7302bdc448e93bcd95ab21dd8a7b6a3032c4db55db3d505c34d394de471db195bffae5d0c8f698e5f2c8eb12fe5f0fa7e2edde7e7fb833e767a6b18c599caa42cdf76f3a4e7c9d48ba6a9259c9d9095d81f3eb2667b3107ea908f4c74c8a483f234cd52f177ef8f1dd89c4ddeac5f478ae3f18e8c2b77b714c74ded59f246a68c7b6f1b3ffce99de9c8e630ec3cb118ffd4643aeb7)
(pk 8 28 0x2683ec5dce4b4c6e0fca9832a7fd1f90523a6bfdde4bdda8efedf33ea1bceb7876be1192744ff7a8561683639b6cbea36f83d063fb2a20ade4c84e1192cd1261df9cee732faa19e387171ba0c8ecdb5d31b8ddb1e965248bfb2bdcec4159d1fa0ea413bf91aca9374fde6456d97da27a94d540912e5d68eece329b6cdd96ebfe7b1338744426c59876f39563c47054ddc979d951d07a4eca53b76840df2e23c3b4a3f226ec5392ef4183d275bf5c1df7a90bebf8793d5e749df5ddb6c8ac63cfdcbb1a276cc1099855de9cdbfd04883d0e3f8ed5253b1af63c9397c7677adfe75504bb6c672b18eebccef1f239ae96c48f11669ea7783fb85ffc7e7ee93723b513194cc4baa8915dc8f3f8476cba73269d84ca86b7ff09bcfe32eebefa27)))
(br 96
(pk 9 25 0x6f8bf4f1e478c8bcea0c38a27178edbb6adaf249607f7c320d893e3c5652ca97c5c1f79dea5497c8fc5664f54e48520ccc2ef615a38ce1d54be91e2b0fb2a4b0b8bdae72ff6787e0ce883e191715734d365216b44f67183639bce3b2f896686705e3a8320fc6670b4f3e7b68a6ab41784eb4cf51939065083a32431e5f47f745fd69948c25f3969dd26e398a7198f20ff4158ca0cf617597301e4bb88b13af857fe8a1974bcd7531852bf19f201212f05a73e9583dbe39b45b8905105a1bc776b45fca93198bb1783f15ae8e9f9f8f7fa3f652ef0b45b81fb3bf82e4c1e6fc1d19745bbf45f3d09c7a4833e3df19e1cc523c74cc13be017ceae6a5cb4ee96999cd126169dd928f07e9a2662f9c3a5666a3bf887df8a18b75d15be969e5224c78ac7546f4d439897c1b298e7444df26fb5ca62b3a8b4c533c761f6b8977d35b9875f4197a8850b8a492ee8c4323b5dd123ce4cd8b4623ae89525464cdf83ad26a492d1f9f2a977953e3679c98a0cbebb)
(pk 8 28 0x4788e33d6e73e5563f91c8a096dd6dd19dfe553cfde1724efa110295a233cedb3eaeec7a7d0b8a1456c9cd77dd12ebd45ea97bf3e8f5fd068fd09fe3a6d854e9a3f3ce777c2151fb76f66fdfcdfd7faa134711e7e44e0701d7fd89c7ebea8f5e3be476c4e440cdd0649bfde671bf4efbf9899cfaa142a18704527414e374d7f2a433fa23ebade79d3fff893f444cfb9874e1ffd74ea8fccd069abd536d628ff7227fa79cec193f67e8e396fae8ecff8f70dd39bcf3979f47d632a58b5c9f92c1cfda75ed181cd4f22bad33e5b9cfa97656b484f5e5c8f7b5715d0e88d9480a1cefe158bcfce4e37985282b9b9e7df0899c4d7c2d))))))
(br 135
(br 161
(pk 8 26 0x29e09f5bb87e0bfac2752617b85ceba5391cabb7a95da3dddd454bb9fc09c8a38c25a2cf37fbdb6576765771e57774565fd1cdf6822c1ea85bac8e0f77d5b594f07fdf718ad7f5d6b9be8e492ab8611b516bcfd4a938a23d5d4ba2e1fc50d517963584aa522aebdabfbacb2a7144c60f8f9b00e8f75318856a2172fe7644e3f8acbfeac3e3a8b09aeeb8539b0f2483c0fdcd5e5cd007b64df58d04ec8a5329eaad44ebf393668263bf8b29a8f319172c3ba51b7d72726c75358183c3ff9c96f59379d9a32732c5caa1605e3dd616118fd69d6f395b3037d6689d8b898ce256786e118ead73d6cea50edad6ab064e42312a9546cf2f8a3c4e67a6c78e35fe2422c9fbc8f661df737c3cc2e28b2eeb3a3ebb35fec8f059d99e595de9ff)
(br 105
(br 203
(pk 8 27 0x3ee9a62ff26c7524445d8becf14921e79b873766e52534ec1e41e6ed3c9b5d1d6a8e5259e0d6b3ba49314f4dd432cb65cd4628865a5fefcf9ec377d8ecc45d999c85ca7121111dc89b6c8a6b49ca7d675899589b9aa7c39850c906924cbe2b161fd362a20abb9686e223d2342926f9b83d0e1fe9ea329f340dc9ca77b29ea6055ac1c167dd3c7a595b83ecceb0b2b26dc98a510137f4da9f120fe3efab4bda7b0fff692e5c7a2ddf3bfe7)
(br 224
(pk 9 30 0x9bc7a53df1d9ac8adccf9038f90933e220dd345edcc125337c47b81f6c22208b2387f0d91a4df987f1447a22f309b8fce938ac0dbcf3f0361412da773be7127fb9f975e79b0122c75de456d85de34fd2706df279cac5d9bf32ea38a81b26df62a93e58737ba26fb9b6591cc43e2b0b9ee2435d769beb1a1cd8feee1ff3c4aeb2ab09eda0a0d9b727a799e0add4d8791568294cc453f3a8de6e98945bbd8add77f26ceffbe5c20e6dac9b7b41f91310ece9aad20aff98a5f67a4bfc6e2a536a70dc36de7f86e939446b70c2e469aaf1725bc839b7b0897de3395bc2ecc1b9af2c92b786fd60e84a1e075ff15279a11c54a6dba78f39ec0dcb9ab9bec9bba6a5ca6cf5bf7c5f4da4bac32b3b3cc459529216474d6d999c958d62fe52473acad4f299edbe68774bfd18a61e5fdf7cb93ad)
(pk 9 27 0xc3e77dd31edaeb4a382aa1bc6b4c5e938c4f6291ec469c9b3597d27dcc87e5ca62691f324aa43743a6868ac47414be0e29ab5b9bcc563b72e3545a829fc93a1cf4cbdb65bbe281c7f1eba63db2efef12a48eeed60c9d26ddd7ccb11773eab32c09c159b1ebc68c473b847be2c0b220bdf1e9156f3bde75f1147f9b0fe678bf18e5d148fe20705e5a27055f61737c98ebcef1c49be1e359582a33e8a16cfc6b538ae0a67c9c165b8eb97132380c71448a3d66f87d36b79ff34db22164d239d0dc89073a6d70e12a7946f39063fdcef9e0aa28bdd6d63ced64451418ed69a7e594d3ee22fb12c915be70ae863111473aaf3caa43b33ceab473d877d662a943b5933aadd687145525590e08faac4ee9e72b14cfe132bb5bde75ddf5a693bbd4efb2c9f7a4eec4f3e87cdc75e7f996f0a68a26f39dc959ebbbea93117a7eeb7254a4869e7078ec2e69364d9337fc678dc8e9370511e7ef3bac3b1d7599f330dd072737e9e249f95dc18ec1fbec8d1d2d31d54dd693ce2cef622e8b9f71ec0a777dc92deccdf37fce669216ba4e9ff5)))
(pk 8 34 0x1e73d4f3bb9db35d0ee1cef52cf21c984c65e36912d35d73f3ac3323b45bf1292ef00c5d06cf12f355a59c5ed65f7d9bedb0af7549d64c66d1755a8ded2fabb0c98df9f713bc6fb54a4ab5dd658ae4668731cb0970e0be5bace472cc72fb0b864be0da1d948b896467d7dd1423c4b5106c8acdd49b74eb2f7371058512e531288bde44ea719c4381a48ed3f1058519d960d848c7f622e2bb8eb9be70688b5201af96f26a50ccd9a5741b29a8cb269eb7712c9d3c05cc4c6b55b9ba4e459a3ab935d139afacee39876593528e74ff8339eac2a9cc41fcf19067bc19a50dda2fa9acbe92a96934b917d364c9bdcdff396f355986326eecf3553fa78b05f49d15c8eb2d4f79c4cf555)))
(br 127
(br 140
(pk 7 21 0xcf0cfe708d85176257d999beca06f55a4f96544ec8d0ef6d4606b2e1cba83164c161e0ce74c7243b9a24868183b26e4ad79c235fd6754bec2ce67e2f4ec9eab34fd855180d5d8970a9159e2b0b39ee20bdffc87ef04c35086722aea7e0a56ea5c8d09e28068e5308525085893bf2ddc472b57)
(pk 9 32 0xec93b3234667f350b6782f7607548352725e65d1f68dbc2e24f97fe5d9f916f4926bdd7ab282c33ff495d1d86a322e2f69eda6f40763721d6ed1fb142e2554a1438470db7d7aff68a1c7544c34bd695d2a99b2cf50685fbc26250ff73ce35dfd27d0ceeef65620bd936f9fb4899ecdd9ad856542eef5a6c516ca0ba91adc8d6725baa58af39d8e41b0e2b1c92bb98ab81ab9bd67a1c5e336277423ce65a1bdd25eaa8850eae07e0cae1510dd2bb8707e8fc343179d67314345c47caa199aa48bdc83f0e49ba491924e927eaeea06b3c766242cb79f28184dde9e189a8339a87c64d715c970ff7066a435b786ad2410d7ea3a96f5d8db45632fea89a880ec63d2de8c06dbcf6d78704cd562b6dd43e6b2cbb90b48ed37aa5fedd8b097cb185bf82f273179dde33b3c168186af3b37db48a91dace173f03ab9de262b10acb1aff91437d8c59f7093766bef81c16671abfe0d3583bb7c9391dc35089f9dd267b4c4974d4d2ccff0b1db4852637b4320b29c9dae4507e5de8664d699aa3d3d90bec06cb0b69a7cd))
(br 123
(br 140
(pk 7 24 0xb03fb92b2cf1a2a69dcac2b1611ace0b77cf8f68b2ab78ce2f6b8cf49a4ef351e72161de89676d95f582d51346245fc5b2c42b3d6f2c9c6cab5da2479df7815f9c55b2a455f39058d4e5f65e3b43b2c8edf44e50ebf30951b5a545a14236f967475284a56ef01594eb7188e2a4d12bae24f31d4557)
(br 161
(pk 8 21 0x3572b48ad4a6b4deb386e3b393302417071db3c66b70eb54c56b36c2fdcc5a53295aceef35133b89976077d32dce998addc3779c4e3cee1dcf0f076cc45ad49c0f8f72e5b9e312e5612fb65bd8de701eb7cf36c2d6f91c7f2f9ca956f65d7163b8acbcf41aba33b891d2ec5e1df72c4e1073c8d4a32adcbb44562e7185a0b55179cd1b3812f502ec56b71d51c9c8e16eb80e3d47ab91ef387f587f177784a8cbfadcbf8fee32b954be9699f026b48d0798c2d22845ad938a67ad7cb)
(pk 9 31 0x4ccc6a166f5435450cfbb33548bb528b18aafa18cd89d6571d1aaa749ac7f039f5ad171788883e6f6bbaacea6f9140f6b62eac510d4ab7b40b75c158cbfe86a5696daa08f4cf2cc4b91cb2c6b94b7bac4c34725965b3e1de706b7aebee0d64e2fe71baaa489fac672f7b99b142d960f6da1c16356b10e0e8a03917299eb78fe87df3eacb3acb4072ac3515bced73a8ab6a80e2bb14386ab7779f5c2aa597a4113b5456f3b5d96320f5aad063b393196e1b8676289a2585a96569f685b9d1135a3f6f9ea7a03c2d961b8f46a2b85e7f6f49de73cd5a939142defe3d1a8b85bd644ed9d61635cf0d4ae79e5af8e6ef399d272fbecacc2ab53fee1334528b22cecee17e714f8a93bce2e23f82dacc6bd1e81c329a872b2bb0b49d955ae275e9542e8705cfe8c096f9e79f8798a0f72518d50f52ade9f95679cbfe662c48f39cbb85c563b713add4644fd638c8e93b7cea15543171678460fd6f0b650c98b37a6bea452b5c98ac68775af4d4092f9b99fc2d228470b9db2d68d41db3ee44f2e116a845adf3328d64c6b0e1571f8599eaa19cb8f)))
(br 121
(br 155
(pk 6 12 0x3ed69b3cc4ca15941aad49c161973736d15603039cc713dd68a9c4d25066657890e6cba326c32cbc5)
(br 183
(pk 4 8 0x2f64e3a5343a9dbe77227d)
(br 102
(pk 8 28 0xf36fbea0fd34df0ac9ce36dbaacd62c6b1b82e8c8f3fb484b0e35715ab1ded57d688b39490f2e99b6b22f696ac375bde214b9b9f54e3551b15145b88b2e3f3107f9f9d7365f49c7d7780a1f0a99f4947a698b311641516d44d62f33ebd574f14a861662939e0b491aa6d0ea31d4493770912711e1b150b4fa27967aa90568a9c68285af3cb2b9f527499af3838871782a7a1696527518d68b961a799885aa71aa9e38fb8c60adb49dbe35be91fe7ba667de703)
(pk 9 27 0x1359f70cc2dc8af5e69391cac591fa6d0e3b46331781856330749dbe9fe2845d7e31f1e5f4968b3c3eca176904a1c060af1bc5a7eeb1a8171fafef179cf63511ee129fdabe9879c7b59647a8a11fcdb587c4d9e93a7eeb43bce0191b796f22aa5cdc9bd1e537744ec512e8923daa071e8fe255708d5f1a825a21715dcd1f07c8f63124d1d01e799e4dc7e5e17a3c6a93a6fac0fb1ca22e913024ef07fe6eb018993fcf21e4e75b14bceba7dbc896291406b2654ad030a9c65bbb8d57a266aab8ee122c451155d4f133305dbd51cb2b51e1c4f3f7222b458e31f85e161b3b8ab9a5304c5a39dddefb6ad1faa48d0af6d9eb7adceabd4417d32f7c4a3071ab9ba24f3e29dc94f379c56ae03819cc6632dad363ddedf34172e5749c56a51d6974d677d02a879a5396e9a836d845ec7f3cd27c41f81744e591cd25a50675462c573506f7ad59125e65d3d8a320d51e9ab454390eb7689ab47f7a2de4e77019acdcb1cd06a30d))))
(br 183
(pk 0 0 0x0)
(br 115
(br 105
(pk 8 33 0x1356851294ef1f8b2e44f2d3d3c529cd6e1a4ef651d3ca3e271dfdc588fe8fcc47fd3054e623fe9ed8f4b74c77781ce807eea339f12fe1dfb0380d272fa4bc54f551c89b48e23d38c3ef13abbcec13a39a0b6d9143e92fb78a6c0617317ba6910b26b7a0b630e9af42dac15223d226639f26326a7a4bcd36030bbbcbc16123ad7d07444aca6f36f9ede20bb7a9e05b5a8c7cc69b237ce0f9f38a72532dc2e927d427679690312e11882f39883f341fef17b0a5f44ade1f29bdf178bb1eceb9749c95e63dd3cee4cee44ef162faa82d8c3c3f88e0ddbdcb8fa2e771f03fdd855bd270325a44efde1fd7c5b9aa0f49c0eef1ea8c3f819284c5946158fc8ffcc4755cb)
(pk 9 33 0x3e97dbd27159544f2a936d1ac796864ceb9a17da6758bbc426b217b19ec17d31763e838d44946b1d64b7f0ff6f12e3385da8fb9d97f1687f150f914591604aa97cca45de79665c7e3e87b14759abd4bd1d9564875eb0ab7d4f09f8d367a9141ea56287377165547e1185c89056acc6a7ab5e6b4d12544fa29f9c3b2b0edd4a3548bade8fd27528ea442a0f492a9658afb2f818f5ef0f96b47e22d15767b4d85328ef5273e44b88934542d2a8ce76f3cb22845e7030fa94b7afa481c1ec50b779eba4b784afa0379d5265d3d3659038d5258a8fc1e17ca0583cf522e4a31ea1565f357f6fb7621447fd3538bc55a4b76b39ea215a1e283c26a56314d5aa82e5c1b6f8d2f531836077b2f8971d450f3cd7ab7672b247ea52f9ddd488ec49d1444762625c4a5fcb1dfe7a785b1))
(pk 8 31 0xf52b93794049d024bcc6fa8ec17c4a0a630b4f6622b07f570f85d74bbd6ef32d89b7051584eec471eaeaa9318fd8a93b7e6ba6313d68c357345403e5969cdbeda20fcb4eeb281f63d563b6de90bb7d528a05de90c98d1f98cd1d6dea574d46bd5778bc7aa91d9a875dd96ea931114b7cb1d7ce6b77a4edf0f224ba57ddb56469c326151d66d677d9bb0f688d552df1bb2f8fddea539811cadeb1fcbdde830781d1fa4edf228d55e6de81e5f0e8139473079aa9396e4d8fc7aa353e5a95531e269d4c70796ebd12ad30dd852f0e7672f85c2f032f7c617c18852266c577a97f4df7a9f7656a28769bc524ec5be1766aa947c91883db60735ba64d8f3abc475460fdbe930e5977))))))))
(br 151
(br 119
(br 104
(pk 6 20 0xf18e8198a2b2d4bb711116adb9f86c41ee93ab9b0a65e8bbd6f239b6aa5f2498a4e4724f967227dd)
(br 167
(pk 7 19 0x1fe6216b1c4f4fc5a220983d3d790487de708bc42d04998ea7f0feb694f7ca8246a9e7b1d6e65b412bc87de76ff99bf2d0be031496d3e48d335e5e65337cf9cf0fa9e9f8a9126f9d2997f4f938079b6fbe8fa333510713cf14dde653df45)
(pk 9 27 0x18aeed99b49c9766c7cdf97e5d8e52c0b8fc59c9ef18a23aa3d3c7969a22aef78320ef4199f8d3060618932ecdf660b726fff867963116193cfddffde69bf03b77b99858a21dbd1761ba69b66fda61b8bbbf3775a5353e48a99e3a13c93754673a6867ba9e2cf2727e1b26e727d298b00e3f1f0cc6daa8bdf0c92d349b3f7889182bbb1bf465f072e9b62ce96bfe79efc725f29e4ccc1b8b229e76eee875e262192fa6bcea75694c363903926ec3a9adddd0cf7c8a79eb4efb6c4d2063e0a8b71fcb177be6d8c42e6e477981c0bdb2152e4a5e29bb9719e485aae29a6e6e893d98ad5e606fbdbf74eee45bd7d98babfa447e25c25d1fd3b513bb3448bb08d50f7de34fc0a18dd333969798f444e2fce1b777b8182d764e05dd551d5273447526e662377df299f216a3fa780d83e598a4dde74d49ca6208671188fc5e79dd34e8f4534a5a4d3a206d748b3f189cb32d40cef963e228e4431f85dd9b059dc9ff91)))
(br 161
(pk 9 32 0xdd535d97fc3637595c5fe2cd778585d8b934918e31f39c7a0fa9925def1bec5172f1297e5cdbdcd8d962f049ecbf5532c5c63166d93759bea6415be3ecc45d44db4206c3e1fa4e05d3caf5b63eefc57d2d585a3d549c6346bbd96171e9ce74ea692a9bf7e33c5a53d7fbe0fde30489b93d8e8e44bb3d345fdc713f6e935747dd61372ffe8bf253f1d161cae91c8bfa162f1def0e75113318122d4f2eb126fee86cbf351668401b8e6f07f2c6ffe9fa1b2aae908e8b8c5fd77135fcd85e0ffbeea164dc9ba4d51ebbd37b2d52170dd5dace184caa1f038ae1d926b83df8e2c6b516307e42939d7da0b5d2ba6ace1917b5c2e9f01c0bbdbbe0ded8ae2d417fc0b6f9c6ba756b9cedbbf348aa2d75d638fe8a7ed27c1dc1e9e67b7fe7f81c36695d2bbda92723d0ca6d4f1b8e5aeef5d33d54ae2d07dfe2f4a7705a032bbad742c5baf8e3a5efcd505bfe679beaadb9beccfb5174cf7cb8ff07d25d9b17e2d08c9e2b85a7c0b56e4f9154f6fbfdf50fb182da50f)
(br 189
(pk 9 29 0xa97a147e178385acf0f5142ff6bedd69386407cb0b81b24dfd70f32f6b4f82de24f2e8f8572f7b54f0cb94d0798c2f0c66beb19d365b946f6cc27ebace395f63435cb05c64eb0d39c17214fae8cc5964664cafdc631fd545732e6bc49b1f8e8e47ded0b40fae8653f128466db343d850e31fcf6ec5d9a2b87937cedc597d665ac9375d2705772a76151c073fb6d9e67dd2e8f8a86a1edd48d1712d4d61ecb9a38bdaa719d7c0f98dbe15213ddeab05fd6d70aaeeece7b8e6d31e71f2bb44bed7113d9d273231527fb64d31adc1f4d23eec1f592deddc91607ade392f018d51fbec9e37d7dd6b3ad36d9f712018f91ceb5bc723e1572d47ecb352276154e388ce2f2de2c1f59677e13c6b1d1ad6e3e9a3d2996ac6772616833ae5def09979dc67449f22393ed7b539573303d5427d3c26577b07c2e66d72a95ded31e5a58168ff7c0e77cded101b2c27f666cf759745cc641c90788bb62127cee2c7c2bc90d2aa691135be45d442d18d55b60b42416f99ed0d82d7995488127a6f82db53509aafa8c142b8de3f08c9c29e2f6eda2adb7a3a4e5f29bb8e25aedbc65ae78fe2a1aa3215d7ff)
(br 182
(br 63
(pk 9 26 0x67c360715a3e5572d6e62ab6e6e6eebf686a2e56e8656a992dee2a0ebb2c0e636dab60a0b83696b9bf2e5694c230b415075705d35a2cf3977fb1506d742e033e4aadb64a4d725dcbbcd9eeb5a6531ab5a03c14fab6cd525ab5cbb3e72e674733df6832bb485c07355d5f1afdf3672e338972713c2d1fde6750f096ff137d35d9a41390bccfd1d49e0f3181cbe837e36c9eb5e5c17525fae81eaf3632a3e5fab97e25e6988ff67ef7097ff09eee9631cf3b836f37f8bc50c567ee0bf1a0c8425e6c176f05afd1c9bd2cc05864ae47179d413fe7ddee5d7427f8c3bfaff172fc6aa6e954f7c7b14b8a49667dbdb5d360f79df8675ac606c882dcb26ad4fb070d3b97633a90d5a4ae03e58d53adcd4a9634c1bbcad1f7d85c7cc937e94eb9bfd6b3fc1f21baeb3bb33bfd8aebe9f)
(pk 9 27 0x3ebf07ddc75bfba390798f59d336df320c938fe59a66c939cf799ee5d7cef07ab80eef67e94903f971043e3d549cb7d6a9b08c35dc7375fa2bb2abadf079cb9724f581fb99f63e6fcddf8d65f2bb4b45698d506eb23882a977a6c58ae9f9a77146caa168a7e197ea48f882fb78dde2f396e25f06cae21eb0b1720ddcae077585ffc0f1bea69a6831046749d24e47df6ef7fbc625202bc6576b4fad52dcd94a95f620bbfb9e317e063ea507bbdf7a1817037de59f61b12e78e6ceebedc42d988e4cd0dd6715df22bd697f6a69ba13c72860c9f3bff5fe694b3bd677b34ab534d43ffbd5f2cd201dd49f429dedf5d69105a22cfd5f85b33ec67fbd25e2571ab5abe09792cab43eb0972fc13abb08c964220bfdd79e5737d9559aa11a6cbcd6ee65d1cabb4d897bf7f93e4b2b879de729f80c9fdd686fb1047c656e896ae1af7bfc5ede5f801d2b11f4d419d5fe0714467d636ff5fe076ae4e093acf4ef9b0572c74cb0b52ab8cc2cae9f0bc51421d47ccdfe5710a7c882edf49d2c317b18ddccc59f693a6da2165f4145e2eefc1a4b2b93e4f59))
(br 177
(pk 0 0 0x0)
(br 203
(pk 9 37 0x2fcbfee2d6fc3f8959a9c4172e93bda9b5a6ddfe8b72782ef6a782ed59ec4f179d12cf493ae7eaffac5f335307f725f83dd33d8bd992c2aba2d2fc65de0b4d63d0c93e7b1d6b92dfaaa1aabb2c0cb94d91124541e0f9a927cecabeca7b9ca60cdf954ae7eb91cebe22399b3f7ad4a1ab3d238c6b33c541cd51af56a86e37581e2d298320f1187187976f6df84a16bb9ec4c320f5d0fc11d184f2c69aa743ac3cd5b5df8ead44d74325e07afd5d85ab3a4a0cbf2f2fcd5b69641f16b4c03c5526ff76249def0b80aab85dfaee58d583a58e55d95dd62683778821972ebadf0b85ad3d703dae6ffb7fcff75a7c0f35b30e3d7fd1740f72d58d5965d16ef0b899752cae0d6f86bfe208abacccd579c9c6da6b4decb7f937ebbacf65101c35ba4f8fedb356a635da9646b28a8c2bdf978ebba4eddbac4ccb166efda833486bbc961afe9962e5fb5192b4dfe0ffa975aecb17835cba6d1fbace4f4d20f7b59e1f15f7dfe7fd3c19ee5f659fa2c17ba7b27c8cd)
(pk 7 32 0x37775c682836f3859755c1f589c674908ed6db06fd82a3f97975be2d72f7e49ef771303d2c0aaba3435171ed3e0fafddd981f3bfa53ddc751f93e0d3d2fde616e596f0feaffe20a071eb5b7c2e2085a7efd7fb97d705411dd939a66c018fa4f599e311f33c985cfd160bab83f25dc93f5927ba4f91)))))))
(br 157
(br 156
(pk 9 35 0x56bacd0aade556075485d82adcce72273339713b6d2341b355ab6281cb337fc15ffb5efc5775aa2479c9988cad0d334ac4ce7fc06cf5d895b83bc799d6bada44d6eba7119847d301dd3ca1bbbc3e343155e9541b49d7923505646bfa311e154db5bfe0c2ddce84151beee448f166e91ddd31c735e4e8bf672eebd6ab882a7a179ca740a0bf5bbeff2347f1ee520f88c11f78577e43b8d378453ebac7414e31abac7f439aa0d83fdeb594ffed587fa3bf81fdf38c8d529aad58f57974d7e2b057843eef770cafcae74c37f2103bac7ff68ff1acfe93b2ef88ae96a3e42ef31a95d69b38c9491abff88ef6b06477ae692f5c8fbda6a855197707650483bbb8409ff4b16999a3c2263779d5f8f43d54ebb292fdc69bc2bf9aa195a81cd724df088eb163d254e26d5874ac93a3494a947a71975dcee3e3aa4dd67048ea4df34df22771da737fea07f4a3f935f53d21c3f461b86a77c3afd7537131eff07ddc676643a48777c984c3e962a3aab43f9d234949c63dbc873857e4d27ae23d5a57d63aa8dae9272d591efe1d48d74d6a5622eb518475cad93afe9b7dfd)
(br 161
(pk 9 29 0x3928dad99dc5c6734aacf269308dd1df08f9375c9a9b5fd276ac7a11736708a69df7391e8fe550ddab0ef5cea93a940e6b5ac92b89b840ebfe90470e51cbdad7bf2f4d756e1089c4bfcfcaefa60749caecad2560bf5864572cb7dd36907ecf1d97ca88e72ec37391ce8856cc3a4ded65115b6ee2e1ddceb75bd12cf7b6fe2fe2f846bb3835dfcac8a0752e938eb459e71bda67facee73dffe0cf1a44ed74d652d4eb495c8b147f49d4a6b75afd080e39ed4566a02fdeb4126abc5ab518f41b238956f0fb3c3208e56df49ee3d235e31e2615bd97fdb23d1574adca77a51848ea5d6385cbb5a1f1fc8d2bbbb1bc594e874cc0e842b5e98c3eba7b0380cae423ad738d4a67c8bd69f0c77e5fc7b458476d73bc7c1ac9ee85cbf0fc35a51d482b3ee478eddffc5fb1da92723d277dc67d8f68ab53aa8dab1eb511d8243638ddc98c7366f9e336db227f8afac7511cf63aadcf4dfa328c9f0a5d7b66ff88cd855d87f0fc7cad222fcd8377ffd)
(br 121
(pk 8 30 0x1bf6b852415c502f0edf2fb154e0705f67d7b854a3fa1c4df73633cb2251fbc5b63f915bec68ae6bae3c9a17de7cb2388564a074fe3c3e23f7ece6472437ee44987153f78a6bae0c47333b99b2f0b15139dc649a6a658e75183f971e0add78b59744dee3d77e149d701caad5c4752e4dc2e2fae9345c2ac7d94ba4d24efdedcc54473a7dcac2b1d5737c56d60388a566b65856df38de2556d12f8d6f595828f61f0a4098715ed876951f0eef2ab252468fedb418cce6d44747a6fa29dd96d647f2e65c15d6ca571ee9415357b68ceb658ac12d44aef68d6fe6340ecb067b899dce6c293ae47b7c560d8450d9c6fab737d52a2c6a5aa37b1abadaee5c557051cd9f4f98a23e5df9ae172baea9cc6e1dd80b9ae588f0e6b6799f130af4b2a954683394b)
(pk 9 32 0x2adf23e1d273f6fe67cc65947e6b6eda4ca96bd7587a15686544aa63543667dfb5962a8b82f8417391cef81f878f199310afb2a88f1dc95d10a175abec4c1fa8dae05de18f738b28f83169e19bdc0fdaa6a7fa4170371f9630dabed961739e5cd237d98bb67c791e3ef6c7e04687df2f85c0e72fbca1919b2a0dde172aa9772e72f3f65ff8b4de393dc4284639d1309d5ab2a4dff6831cffe77fabda7b652d4c3dc99859669275c87d2a51ce33be561e524e7d9578bda6352ac706c710cadc3e8323dbf5a6ab5d6a727b5188e5f0b98d639bf5a0d9aaa36d9ecb2cda596fe24a1cf6caa7c3bb23d95e2b7836e9b2d5cad5fcffdb5d3967b44cfa480d9546d7eb1cdce63c5db2a22b37b4924cae22e9653540ecb6edd6199b0767217df15bda2ec933492b7bed951c5aea3bf9dc98e554923eff00c654aeb314094d936eef9747c2ec5c5fdccdf7b16e26cf06cd53db6efe2ef73b9dbaad9e89590b2f60e4d85de5956132b227ae3c77ba67fd22bf))))
(br 163
(br 141
(br 140
(pk 6 18 0x478974b165863be96f197cef46bccaeb78b3efdd12dcbecefff2e879748365e7e5758bad17d9d27c3b9447eb43862fb43dc1e4b2b)
(pk 9 35 0xc54d0d77e87178bb657562eb75595d7748ab17cb88ea4c2e31ee5fe46a9053032bbacd646b443c1b97b56e98b8aa44ce764623061d2ba7c9a6a543420f8cfb5bec4dcb80eae222f0be58061ae8b93ad9ffe4d12d56b458e926e9fbbb2305509cea9178adf62617055c93effd0c6b7db3da23517b291a221510ef8ea2d7f90e4ce4659a4217397f91abf6f084ae7384afc5e625375899fee54ea313c4564425735bac450e7b7d51c6dfb505c7c07ba6ab7617a6e9393761e07b76737e2ba1d7f977a10a1c5b87cd9b3fc5f2bafd743e7b6ecf14226b5e584b2ba6a726a7d477f169b1a514d4eb786efb74cb5ca727708db6a31e7cbf956f549dfa6729b5d831a9ce1adb6af27181c71e5cd02b6d91c3c96e7c9d0b8e21da374d09f70ea578d3673ef86fa0c5d8e2c6a8cae2ac29f5c8c2ea537ede858ae99c8d536558c54f566e9315943f0076ac55bdf65f5901fcb2dd0ef11717d946d606c8c5f2ad7456b5bf09a6beda5795fb7cbc69cb1d15a0a9b53b7cb13bb98b975d13c6bde00cbf7eeef1bed3f2ba6c574df5ae87c7862d1031aa95dccb3f1c97103aea06738d425f6fab435fc1fb78bf9aa12d49837ff4b))
(br 121
(br 140
(pk 7 27 0x3129ececc4f67bbc565f4dee33256291af31d1799f0199e52f733e2fef4fc1b83a1cef9b8f0cc7b6741e89beefd2371df26ca23cacf346f8c13354d01b455af3654db4a1e24234ac4c2aae5adbcdb47afed72bf5813f796f8263d918568d17ab7ba1dbb25b5c4f4d8d4df26cad2895bd9eeffb)
(br 119
(pk 8 17 0x7f7f3d96828587dbe7703b2cbf8fd9d0f74cc164d520b83650548d299df6c4427a38b952169a8a1b765f78fbaa40ebc80daf672e97a1cac0197ce45317ee6f8b2357596cf07b97122f0583e2bbfe290e03a7b105ae9dfbea904acfafbb84accba15b789bef6860767c49125f2667a342610459dd7de301a245e5677bc70e4399e2aa633ecb67afe9f91a828f83e2b415be1b88b2d6f178f)
(br 105
(br 224
(pk 7 24 0x51bb802ef8b137160fd35dec5cba0ab7882031f07cd79603a38be5e0b571c7f665f58c51a2d77c984c4a0bee5f33efb2b26ab07d12c45c17363b958e8be2d4f4da2406f1ade4da34ee2e5bf2d9806df0a85cf3e12e255f78c3e15dfcd6718f4ef2fafe12b782fe62f8ea9fb6eb1f271a7ee5d7f0fbbf3c36d3a2b0b5a8bf9734dc56f78dd6474d778be0e5e9f)
(pk 9 31 0x541ce5d056d9591aad2ab3afcc2d3a6cf82d6fade7a53b582a158f416c1ef9ac2e03c3b237d96f66e5cf1c1536f63d9af2c7b78ba66f8f4796597efe5fc157782317be8291a3e5fc65178aa8f7cae0bb789b932deccef9b2ff964187e9e3315fd9128ccbbf74c7783a75a672148d658d1d7d5169a7c7b83116dafd7d364d2fb3c454f0f8b17df6678b1e876fecb261ae0dd339548ab2d39bc311c5622bfa9e5f7a110a9ad8d6e616bca9a8d7f7c970a5520374de22f6e235f8c4a2fdd7584f3c8d28f9b94c662b9a17c589be7b12fe46897ec2b3bb13882c1656ad539894c7ae98bd9f18bc5d3f682b660e0ba79f6eb2baec482b662e298df4dc58f8b4edea3178585f5d964cf2c47298acb5df0d65683260d05ecad9867379737ee806667a0fb8cba1f0f6be22722a9779648ebddf07f73646a3178a87a5d1730ac999dfd3ff5))
(pk 7 23 0xcb2fedea337736039797ecc2f0fb1147ed2fc1ea181fcb6d99f0382ac5ddf666442f35cdecb4f8e20ad3e2efaa0bd3e47df3b8f9962f0313e74132f86c8cdf1587c55b235fc062563597460985cac57150708eb8df4735afe7b4b3ad4fa900c16ae4f1eda89be5ea66f89edb646031c47a077ddf806cb27d12b7b3bd))))
(br 171
(pk 8 30 0x18e2ad489c73c19be06775f08c9ea8b0b87c5e9a898f1e88565a9eb78faacfdc2dc91e5f7d8b888519c4acb6880d35648fca1cfac72aa23c5bbd955a668cf548772e271791ec4622f2fa7e558850e9e8bebfe58c40e9f9643dcaa7cd02d743ae707cb25594e3da22145e9bdf091e238ac2e69c9be7a593ef28562e1e7d363c4a33b445e16bd34177b5d9567f70e7d7fe1ce720fd6f0f898e69fc79d4b22145316baeb72eca1cf4b3e945d27abdc8316eb20c99aab78b8c785cee5d99eee2ed7ccfef6883f7d896afe25613ae52c9ee69972cfb136fad37753c2cbc2e242ad4ef6723e953e3ff2c1ecfce94c2d6fae85ad4e48feeeb570f627bbc73dd79a25a41fadf1ef6b447d5ce660fc2dc96b94aeeb9b)
(pk 8 32 0x19b7c0f62a6e5ed0b87c56ef54955ae27b2d95a56f04ae95c03c98aef7fc629f099ed9662963ba59cc137f87ef47315fd8be25ee56d0d69964231054f66b78676a332b14ccd7b6ab37ede0493c2efb8cc59a86656be176c4fb37df639b34d88312f68561e15cd390af86cb3eddd341ffe3dd9c984b7e128184d7fd6ef0b9dc7d763c2514c51965cc7920ce69a6731e8910a1717a9e03e3e6d96b393778c47d7f84df2abcdb6eb2353f7d87303c967dff8ab8483bbbecb1f36726ef11ca6555d75bbdfcbf1fcf))))
(br 169
(br 140
(pk 9 32 0x83f697db6cf5d08cfa0fd8aa36b9eda23ba593549ce7279cf66a41c78b7b3d2de35d1da3ce4fa2c5736e3ce4760d44ae91077bd0ed3fe13ecf0d299f5ae4272265f5198bfc2f29247599dca6f1adecf5d12fda214cf6b199a8453e7d13e1a25e916f3f3bd2e3593f0e43ffd9cee17360effefc330964c9feed2ca3a6dc7bc6bf3bffef91af32f91fdff612c53b3ee4acabf6b84aee57ff1be4bb897f6f23fbcbff186a3b7472cab79b64d761c9242cb9e06d790aa4aecfcf39b00662cd3f220e41925ac712dcc5950ed722afe16214ff580b42df5d22d77d4354b0c6e8688ffe2f296156f859988f9ca32bbac8a0d3accd3ed108fff712c0eeb3ec97fe3719bfd7ee5c2d056bbe9fe770b220d69655d79b4327c97b6563ce8d05df8e3ba0b25f988d79ff82fac94999e76fa9cb6bccac6786a7e577da6ccddce45432bc436fc9666168a137999bfddc2d3e3299f9c06e5c9493e2b5d7d0f)
(br 161
(pk 9 26 0x31b37363c8ad4f0b655a259758eb2305bc43e018ec8b36a7927acaa443b35956039fdab26cb737c1ea6db1d914563dbf66b388f79ce31fdab70c7a071ae350874422c23dd671e8afd68283f4f8a32207d444273a9ef3a4e8291a718fed5b5170c7a7b3a9ac0e3be98442c643dd70d434df0fed6530b42c8aeeeb11a561dbf80e0795df83b1e55156b3bacdfa78ad7e07db1cb2807723b777785d3dd6b7ebff8f6c78aceb06b8d8f323ee0db560e07e76df03ea32989f707fac577f23ea19ed1591ff60f6f966fc1a87e231b6bacb897f5f8e7225d8d6429dda6a40fc07eb1b876bf00ee754dd116886f5d853c788ea61f89183df570c8abf98a45d6d5b5e6c4735b7c1b49cf6e7bce116ab869b38d7e2c0fd7ef1d443b0adbe771bb560fb7cedec27d60f3bc923efcf38ee6cfbd20efb8b6638d4b8f4d50385ddc0dbcfd60ffffd)
(br 105
(br 224
(pk 9 27 0x39b60eedefbf471697585de7bda447f3b878cefce9ba8e715adea97d8970dcc41e322a9cff94638917e8d54f1d5d38d363dfdedba61b8f6d6e180ea74737d5583fefa987bfd7f965d36e6eb03b97f13c43caa4c5f83e52fc7ca331aa638ca6f10701d793e77c533a7f9e8e703ed62b66150ca8d6e7d93d7f1985913cca62b70cbf0f16e743b53af29bde64a5d6d614c2bddd6350700e75e2bf2ecfabc66c3b0d454d65b9e82ac57183e5bdfcf123fbe716ecf3d8e89406fb39d366bdf4fdd6357da227c8c8ba6e6e890ba9e11071fce9e287d080736cbad7367c8acc6bd837faabf89180fc3239d307e9b35125acec07220bf5936691989256e3583c7aa35e4c550c56df3a37cecbef117e4afecf3139c2a4cdf0dcc550d270a80e1defcdd481b83b14e1d432dc39cbb2247079063e6271fd3a908697f36d0a7e10dfc07d6530ef887c4f1fa74358a36c34d4158b37d063ef61b86ac6f7d9b79e4ffac4c3c9ab94fb6f8e2d675195ed89fa7b776633cbf94836d0af97fa9e72e1e9f)
(br 217
(pk 9 28 0x6da1775f644e894fd4f238ac662b16eb2211f69dc6a11dfff19bff43199de8d88472875111073e7d998bba4857d61143ff9301a7c27f78677f171fa2c7c1891df7b49f08ff81c3765018d5de170fac4e779945a4bacd0c7c06871abbe787b9f3ef69a0955e6a6099d95406bba45f2981ddc56357fb48feeb43bda26e466fd27d25de032ab3cbbdc3cfd3ec1c75e21587a4889e3dcd6798d46db4e1644e8969651f3bbfc4e9e7fa38f1a7f686a1761dfb690dc3b0e1627fa11a79df3d94cfff3fc3f7c03e9ecd7f0ed6e9fa1da536eb73e737cccbe62389c85bda2b3a879f7f8679e8ffd240f7e17e9b1d058de83df6861767fe8f7d56897d51234fd0eeb37ded1583c7ae9b289e0707e74bf473901c078374c8e1dca6a7537d88464e18fea4e22073aadc4fa270d)
(pk 8 28 0x5651f72aef8469e0f8f20f8b8ea56e996e3566533410c8e2cacf7b43a17d272913598998cc98751d79a9e8d0e5bb6cacc6174f8d60e5fc5659f3845e7d23cedf59d4e6b750ac8bc46a1d16ef0b94ffc67ffdf8bbdcbc9d6e6f315beff4ff2cafc076b15bdaa926d4c85c84a48df38790384f29c6a737d6efd27c3c1d6b74d253f1583c3a0dff43c9889a9743a7c0e7722195160facdf9b17cdf637e3173e6f8ace31c42903847c57e6b475fcb70d)))
(pk 8 33 0x25e93ac630f6677fb25a566cb991f383f9e16b6c4172e258d48e313a6daf107e6a2d672eb110d0d57f9466351d4fa6c6b6b8871be1b3a96f10b70da1a9cd6b3a12cadefd319dd9b970b8854db456f692394f7d2708d74aa571c5ed0c894bef3dd63326fba574239036522bf03e446517be8295d3e1175ff81d43dcac1aa1d2c1f8df1ea5989d37cadd631fd20efcb7bbd05ff3fc89bf274d8685e55cbfdf0d49d4616669b0f4513))))
(br 178
(br 141
(br 127
(pk 7 22 0x87572e9ab45fe5dee0e70e761d9e83aae4f0af35ecef5d4211e7e062b87a9746aa2ad1a8eda21ccea95c9aa4415d397777bcd9180d884f2cbf803c3debbbf4f95a6278ef9cb7e7965965d3b1cb1298f8f6b7d5c7378d6a3549da14bacfa2820e78ae9a611afead79ce44ede1339e5)
(pk 9 31 0x3ba6c71159d413beabaf69d2a24c7bf6ac326313dbb13fd41989650e2b8eba4572274e59a588ac47fd32da66c573532c82260d49b79d7f471587dc3419abfad2939ae3c8f2ecdef896dfb99a10ed3354e00f3c7ddc779b75e25e7764d2622ab9d0dce43c2f0383c76ee728f39a8c5fdf6530383cf6f3158d4d6750edf5186e4d034f84cae9382456adff1ad246a49d21f47a9c56df27d46737a0fab0eb79acf63b0cad36acc674e44ffd49312faf4736ecaf52518a6577d99f2d77cc61e47cc76ac7a2791c03cd01f14e7d46d5a6386723b1cb18bd91e45a712dcb221c79e2f7dbc64710a3b159141f2f89ef686d25be9f067cb01d3e4c3399f7eb53d8ece611f2d6a67dbe2f7e7df62b4954a9cc6aed466a26dd9b33c8edb10a8978c41391d899156bff943ba1d3e3e5d2635843a6f5a049d20d76973411adecb567f990fde3de46468069fbbcd1e9de3d80c7f2cf6824f78a9f4d89f1e0fbbdf97fbb03f1ec4319ba47de5bb8fe928351ab89f5d635ab690dddde29b2bafc4f15b297a1))
(br 156
(br 118
(pk 8 24 0xed06c56ec0e6627a5908cc884649037db3cbba472bb7e4d77fd268249bbbb1653dab475e2d0cb27214ad349d9a9e315ad5abf1a86ea94fc065353f70c8a79eba2ded724589ccd50da57e53914d5d0caf458ea111a8febd170e2782d8d94863c6789377bd3a2406f30ebaa8c3b350e119a52ccce463ca0a689c71a71635c58ebd9dcee06ef1d15ef8ae75adf38ddc053bc464ba7e1)
(br 174
(pk 8 30 0x42f6853ae9bdf51e825466b1a9aa77bf336ac754b357fa1dff0e838969d468c574cfb1875bf99fa820251d4ef6615fc8ea5c44c67bbd1294b4b7371ff3f6fccc22292347f8f3b9133594e619e5223b5850a653fec20bfd3b9eb42b2a5a7edf8265711bb80a42969a152d9584eef8ca63258eaff7d3f018ce67ddc8e4688d4a5f20480a4de2323b2bc665fb5d871bb7fbf59424cfc9c4d3a03a58aed66ab5d7efb0093aae43bb1a9dffcbb95fa616678c4375851631774b4ba2cc6ca354d7e9dd2dae49ce930a7bd189d66ea3799f3da97038e91a54284bcf852260330dd5fad)
(pk 9 26 0x7e88b487e8e7ed2f89e63bf43af5bb5e94ec633e4fba3f9c97c4c638f0efe977ba9f842b97d0f7ebd6a9e2d643bf487f32b8e2d2bd222fb0bba1cd622c649375626e129bb9887f6ecc3ae3535c9421844792ee75dd9f262a33dbf47f6ba4ea7fb4d6354b30b762dfe2fb323dde316149c5213fc39a5bba6c6a2262ae62fe99e4b9de25e2e91fb1e9b99e471ae53ffc61af986ee6c7a9389751a1c96d3cca41047943258854eb7c253d8dd2e845fa9bb0fd412ee95d1a8fbd33d7597710984d86e95d36fb47bf5d46b2b9f7b30739428c267297034941ab9bb8f4beb6bcc3b474b44b59da140647775e97dde3f40a65471dc22fe93f6ff3c04696bdb85e6bd06cb377c61dff3bdab4b52594ca40a6b048f926472b99ffe4211c46cf519acfd7ca5811f0f88b21259df46355fbf4536f650cca44711836097f9f35c462839d4d5319ac73048398943ee11e7be6b49bf67db3df)))
(br 121
(br 171
(pk 9 22 0xbc2c7334e1059cdc9719f5582fbceff6170187c67dadbf7c1fcb37de39b04d4eef6869be6e6b0b67dd09b7ca614bdaba076553b9bab82b19f9ad7bb4910a43934dc27383e25d9e03629fb28cf7661d216ecce2776b26f490f96b9ef368867c7a6ec2c4a89becc2e1cd1e775f68bcc412b161cf5c78dae73a68992f366f8b3937dfc745971438be2ec8dae77cd9341c06dd98bcee85f5d22bb8b317985ca6ae1f7341d7f0b87c575be5a2713fcb4926e0328e1df632d1d5dae2bb5cbd0665b31ccbb364dd3c499ebf8e87cbf97ee88f4dd671c4bd6f1f22b23bbe683b1ff63bcd7b02cbf1e573bfaf2fb10bb6ca5d0f8bfd433da3cfc7986c0e0fd1e589bdc0c5abbefbed7a267d76cdf2a22cbb94d587137ef80509355b6ca034524b6c2dde2b39a7c03775d31659aa674f)
(br 191
(pk 7 23 0x1dce617ef891b86d449662450e7ae6f9aa9e3d05d1e326e216ca54b81dbe8f31c25a9d12c6b2724ebaca2f2389bb92777c785e2c07fb1d2f9af2c53779b17f6e71e6fb12f4585c7b3a3d5bd276617a9ca6dcdaeae6e2df0fa6aedf8aebfb7c568f0b1230f80ecc7331a75064b590567326b2c1c3fbb)
(pk 9 35 0x1711c09df7dbea0ef311d9784ad83158e6d44ba92df1583e9f9a23a58475d5fc96f30fe58d524a88ad0672d3de00e8f1e5e5e450a07e5a6bbd07d271cc56bfa6f731360dc7a4edf67c22efbec6abfb732780647159141b6f8e6d457f25a4f6226e06d7fcb038771407738ef472f32ef50623ae89b58e6f147e346b5f1df849f37e0d94534b2a22ecdf921494e7109ecf996c42e1f798b02c97798ac12891149e1a0e5b7c7115b869385abfbcd4f7a8f570fbcf53bf18d47025eeb3dc303bc4d7df96922ff849e170feec25bcd5a4f858ace623a9efe0bce8487b9667cbf5f2ecd9963e1ce4ebd22eb815a389ebfb5afd85bb2df965f66615386a6fd393c7f56b6c2b39836457b40e654723eea4ebc9067a6bb15894de784e86b3536a792753adcdf5737d8a9b1d3417d54f53a3d3786311cdac3b7a3b897105360912370cdb57a4f22b732ca6396ea79afc57e23dace71e8e20778b6c8ab7afcb7660e1e3595e6c4a8850ad89db9adef15ea5c38d64fc6b879a39b2a9e352a266538b2e85d9d3e316342e6b27df65456f1278f9a597725b2998988a8e4fc591ebe0fdfc079b00e8aae5e4031f3f9dd9e575fd369389ddcb7b)))
(br 171
(br 115
(pk 7 18 0x1de162de4cb3a6f1e17490187312e5f7d9266925140649f19ecc578cfb018f9156994e3fbb2a3c7d24232f8b4fba2a6964731323ade0344b908e9bf74f06273ee411143e47f7cb0728acf9dfc622ee6d0d4b9dd1ca6cad19b)
(pk 9 30 0x317c6b4fb99f01aa1b4b5de6dcca65feb7089a9e39ad49fb4937b8931f7f2ca0d7a620b7f681d4f13c1e2b00bbefa98d0f2509cc49ba5e65fc99de0611e123da45e1708da262ba0f7d83f39d7c927329ffe740de583b4ef1bf439a993717839a7ab5043a5c453832fedffd27f34df0f8f0be5c6ce13e9a27899d227fa8df028ce5410e841271e171d91fc4f848f4dc614fac97ed30c5964f94c9ba9e32428bb842eef1cda25f178e93f7ea1d7a6b53c9f8f3e54f5e55b84a6a3785ad727e1b314e9145231cc564dcc4be4fad7bc9351490524553d79f16309f456891d4f19c4daa3be3cd52c84c5dae4d2b0efbff93f19ccffd689372f9aa3998e9163cc57355c43e1777fb908f5fcf01cbedf33e261183ee97f33805626f837a4265040db54d7ff09fd91ebfb494c7c5f209745cbf97c2c2ee4062fabe507626036883c0f85944dc57781d9668f73197ee8c374f145652fc791ed529bec0c727c6e8ed1ee4ae1de99b))
(pk 8 28 0x3da0707a6cd193b7cae5f0056141984572752e5d65ab8564103d7c17bf96f039fcbb37461d584acb2ff78cae5dacefb093d186a56545798926efb2fafe71837b633fba37886a5f3a51d3d3625d0633c2b2c2b0f0b4d09ba3dbcb7dd3ed5c535d20ace27c79b724997ec21ac78f91262d70314c67078fea5d3f104065f77ade730119ccbe9a693a3c53209a5376dbf4cbf60277d1c39d9c7da6e765e8e7244f37d27ba4c8fef0fafcef03cf1e32b37eeaceef4fdf6fd4d9c60d8e603496787d7e1366572ecdee45)))))
(br 118
(br 161
(pk 8 27 0xee33bbdb644f69a636ad9677ca987ce4dfb04f179e09e74c7520b723505f58774834bacb0b5b62798cf672eb29a4b09bf9f949225b84e8b8a242374b272357583f0bbecec73b591e298b158fe631e8d5a8b0aa4d6d5fe8ef048f5bedb0baeb148b2df6ee355e894f0dab3d8e83f393582f4ba9fa3ad59fa2efcef0b35b2db9a0a16bcf6f23c9b8a32ddad1e2aca6a73189e9233b085ad31ceef12b17f48f4f86a7412fef586a84f97dd948f13ca885a4aa4b28917052bf19c2db7b3)
(pk 8 29 0x876b43a8daecb38d276eca6897d98d9e7233bbc2e69f76f034e4ecf3fe9fa4fdfa338edd6593eea666599864eacf5bc2c3bf3bf7ac06cdd23a99e50ec2c0ddd9d40dfd53b7ceecc9b8ce737e2bb77a8f9b86509ca8a4ebacf12a25882cfb7e8cc2e0bc56791ee5688cfcf3350e868d5eb08a987dfeb5df8cc9e06c381b962e9d4f887eea73dbbd245bb100a2c52305ee8ac7a279ade74232c3524c67579ccc1675a7c76baf39985c8e51de22a9ee27b98f28c25df53a6b3d6f1c47899adfce04ac729b6c7f3a79cc5ddcb41da70b57adb49c7aa30dde6d58ec96ca6272b7bbd35bf74f3c48753e79e1c11ee4f9290153f43924b8b76d7449af8a62dd4211298b8eeccce1151e5e1))
(br 174
(br 156
(pk 7 26 0x93d95d747f656a2e5d5a8e1ecde238fe5b4baae5ce7d8de1965ed52e23ba9faaddd8636b4b0f7a63ed38faaad651fc128e264bc21f4ea8e449695a3fbaeb94e2935e0a1111cc67388bab0a9c6a6b2dc6ab2be898d5d73f7574652e4b59a0a4b6ad463dbd)
(br 141
(pk 6 13 0x277a27bf5a5464d22dd97e7313f7f9d1285db9899ed7f956a3b227ecd49695f8e2627b3544f8f28c9f7d)
(br 161
(pk 7 18 0x51b1a4faffcc6ba2dde2fabbec17dcd5e92b6a47fd9d263cf61df86b71ee971797adfad1124d956a9be8e02dff5b9ae8c1cfbe83dd47f65f3fab6628dd6cc33eff6575dbf15aa723b6dbe446a3fb56bf424d332b50e108e5199a899ab4c6e1af56e8f1be4509c34a4ebdb1755ab3bff8790c8bc8f9a636a2e9889c439d25089e631c5ff504ad1333ca9f)
(pk 9 33 0xb73082c1209d8d5bb485ae5c717997b5aeb05ac9108e28b713696edaa24a3da48cd1fd99ed196baa0b431982df513478f4766bab7fca7920efb8ce1775965a58d1366f32233753433faf496d49d3b9e336c7f3aaf4e9356a7c0b54a5a835d0bad4997c6709e12cb14f6ef4fff44f9349adf799156ffbf43708bd8f7dd539523dfe3da6b093ca653eaa3629aa2798c2e89779df2afd66e423fd5ae75d587f30f74b0098f22a93d89edd92ccd84e5aebd2f98ae85f12b4322ba4b15c4adb1ea7dbb6b913842e4c47a3f78125b9e32d34185a89c586e56e46112f309e9cdfa623d19d33fb564c71de8e745e169aae1a0a3f93c2272fe1dd88f44e836ae6f30a584722dc5469f0bcfaa7d65ae0b30b311f7734d71d6ec9f1165534d647479dfe3758bf74215c4712f78f713b56ddbf4961172756e2092a9374b285d121151bfc672abcd97c647ac822ccd56ac5eddbfc7496ca9272d0cbe4c5ea1214ef3ffb08f6675a3354fdd713d91ab49a12779cdfe6a6ec17b5f7bf))))
(br 209
(pk 9 33 0x9b757ad70a5362a1a6fbd6f59eeab51ca60288505f70a4bf8442630b546537767a0c5e214d55bcc7764d38975545d4dc3a4d28f27ce43447a7ead19ddd85a4c66ff88f47068b6b0a7dff5221bf1df857ad272530e8b11ce6754b1968e6238afdfe4b39377e71b873ca354fe298349f11211d2628218d0ed7693a9d5fb29aaff2580a214a3260d6ef6c26da89ed71cd7e8e13395fed9ec4ff74182673654d4b34e5884891e296efedd603b06ffbe82c98769672a9b7b2bc6656e996ddc396f31b09c8f41a282757daf48bb81bb66e2a610517ffd67dbfe3c74d3e836baf4bb842ca34b1330eed08b91e11568a723be2821687a29298758dbbc221bd11daad59d443b63189e756fc38fe439b7dc233f11c598ca6173913da4aa570e9dad477c2c75cb509a98eac672279afe74b0470a6d1e7d5a98e51e3bb1d2f91fdcc4735e9aad5b712dc4adb0b216f97afb7e439352c7f0d18c7d23d62eb87843d22d7798ab13d0e5706ad4f36d976974de171fd091fd64c7263ee2874d65271e54fc9)
(br 188
(br 190
(pk 7 24 0x3bd511cd7e63614795574ccb685c744b913e98d5b8458dab1c4d535b5dfe4b20c8f46bf0692d04859ffb8897249e8282ace4d0e2dacf8a189b9785fb871a5a175d264777c48e705e90f1cf3b13e3d0e3edfa24aa6a83594773e90c9419514d44846efba17ae65d47a6f6978b29c9088f1277665f0b9b)
(pk 9 30 0x6549f3f4352c74fa259cce4aa62218f03748357dca750edf97ecc2ddadedf553627c583bc3c23efe9fc7196df16b90604f7221d0491ee7eda1acfe0ff25fefa7b6b9248925af364b99985df76387d4fbf4ba21232422a898daed2ca569a9886a421a6a2962dcbb058bbfcccad832a0fd8fb7e70e1c52073556a5da15fa27bc43a2e7f76d4da5aad165ab461ccaac4fadaa61343c49957ef7808b0d73299d41a59ef3ee7a68cecabf3eaae3f897390b898aa7785eb995d477452fcddf63bfed0602afc2caa1767aed195ee8277899ccff24897082ff4ff573925984894612c19642d846761446f59c985fb98425137cf7df72a8aa231c8b518a325572bb8338c2f5a1df1a4a3a7de8c7a09555c4121617665d23d74d56508c94af36111a8124dc22cd523c3422ea57604e27835244fe10b91f5222fd635f4ef39863355ab7db1ab738dae355f482b0d18e75a0684c677dcd872edf8c375fa67376f47))
(pk 7 24 0x3aa347b56dc47f1db7b5bc45e279ed6ecb14127c8f0bfd7d24869d795ae7f999ede6ca32dbc996f22dc5ae8704e47f2e0fa0cf5b5d0eb7474fd9514172f1227c76a947bbd25f60d44de9d66149ed8cab3ee16ecb829fe66a965eb47ac74496d19e1445defb79f8c06e5376740d9374a32e91e6a5912ee4db7e1)))))))))))
(br 156
(br 174
(br 172
(br 224
(br 92
(br 76
(pk 6 18 0x9fb9765dae757794d951840a32ffa092f2e6e766e32ea66e3baaa91f51fdce5db2a96529bb46965daefdefba0995173364e5d9729989c4c2a4a4c33717709)
(br 210
(pk 4 13 0x15694dce4ae56cfd955a99b9732a2ef30c67)
(br 94
(pk 5 14 0xfa7d25e5ccb55d38b6b58f411c8148fc520a7542ac6f0976e339daa9)
(br 186
(pk 6 19 0x5944e35eedd50aa976378fa92d684b345777b2854cd87230b991f5247c273f5320f137d7371059951a9c237eca689e54d74cbb467386337)
(pk 9 30 0x31ac6e182a65ab20bf5069abe5d1ed7eda751d6f4fa9957d47f2e65d2f01735926e72e795eda12f4f25d2826edaf66ebd3a999b8976933f1ad4e5aadf748ca9e7fb6e475a6ac9546544050949979f77b9f09425c057e4ccdc7965e184a96666f4e666fde2b5f94dea4a773e13b37314d7bb1373b5745cca918bb3aa3ca89dfea54a3eeacdc43378ed7fac98994c574aed5a6f479513a8f2f3e47af4359720ac6ba6d71795cc54612ebd72e6779a4935549849b2e59be3789fb2eb6950ae7d09c31612cfb884bc7a6e773ebb751866fcdcaef3e2daa8ee6777d55a356cbedcad44e39f5383dca15b9ab5ae32fde3dc212cc84b8c7427051c535a6534ade6e72ea884bedc65c63bcf986e95ac366eca9f45054f246f39713733ad09714d7350b0d499cbaa284e17329f2aef59b86b46bf148cbbbc0526e4dfb7151c30963d34ed06a9d97528ed154270237928c5e7c9759d95b8d698a2e60d5050d42b5a9b834ae4ce5d511b725ef2b72b9e45eb08077601756ac2acb84bcd3ea654b97a1a67094c8c05391e42ad24dc1a2613ca9ff5212e2c46f59ca30ac781b7e7ffd5de6551e2e6310864a8f0b77dd2fc432fd9)))))
(br 106
(pk 8 36 0xa9029c3cdcff5925cddb78ec6f1672a654ea8b20bae35a0a7c6ca18cb99d699bf7308ce053fcb2ae7779f1c733c4853e3ab89e7e3ca883a16eda33bae0a9b9cdeeb6e30f1c54338483d07bb0df60cf9bf731bc6273d8e897eddb594326e44c14a977095d3ed86165452902919f9b951650db765505266e44d715d30e687a0ec83adbbb6c1412b39e7dc713733b972bb9b9517db65da654ef5a4481566e59becaa41e6b0a866edbdd0412e32e6173415e359d8deca180aeb266fdc8f20aed637a6e737e5ccae39bab494b26276cd096e87fe360ae5dc712aa496f1e17db2e3977d4fcc7b2e536ad32750ab75482e54c3a8511ec352eb11bd5c5cb85a0d34c56ba642d3584ed427266e282575713cf8549bbb6827b86be32a261e79)
(br 50
(pk 8 23 0x2cefb3a9ce533339ffb4d6864fd4afac501552c32ebcfb9b9fa3e2bbb473a94946685953113fba619d15ae71d315d3e80a25b33cf9053ee54d7a53762a73fdc72c2427d3144b28944339f696ca6e76d1d6bb56575765457aa33a9cfb587d043b0559b80a61852ba672257a4b99cf9fb1ea33eae9ad66fd615161ae988e7d951e7effba94eddb9a5d67230dd6cc1ea7264cefcfa3339690f837f49a6719aff283bdc61fe84aaf1e08c7e11dd5c33b376d1db14cadf855124d61bad89f666bf67944a94c33cf8bc99b98bc65719c33d716860d6dddbc7)
(br 8
(pk 8 29 0x759983497dd7ed2ca728f19730f80c71a9e7c8eb55aa7babb2c8cc96c2fd1f69e6fdcfa0d7e8ecee671e2f41b08655db494eb44b8ce82b648fca4a17357137378d33710c49510148f5f92c9942a9650bdddf4479714a4fd25ad5957ea9c55712a27fa25a4844baf4ef32671dcce6235478bdd62cbf7eb49dab8ae4b266eeec219b84bcdc1aae28fba1feb3957a42d2bf0b5d266e19b8cfbb0ca51bb2566d71793372bb71069caeafd942d126187cf3eae2ed)
(br 78
(pk 9 23 0x349a46a219855ccc306c7bc7f6336232e677d4b2910f5a0acf20286a3edbbb5a1b863b54acdd318eec846729dbb4cf591e33a5fb5e9fee1a9d868ce9b090c3b59eac3322e443ae0d19a5f71c73eac4e7686eebca0b6e11aa979b8c4e76b7119c37415b2ca21bada5fa2f31ba30e93f52cc265c75fdba39f21974c277ae258689661bad7ee2cd48dbe92c8bd98fa1cece3e94ee670cbbaab5526699dd89addb30ca3fac39f8f1cfd7fe39f6bb5634c7a6a645ed725bfc357233aeba83eb13b64e2721b76c31fac36edf64deb4954bbc3e6ec35327df726a5bc7504619f5bb75e59f8c44a5ae1b886a7ff0154a31fd26d48744353a94050154c793564a73583cc64803ff944b1672b4eec729aca7a25b2cc97ad708cc8bd09b8bb55c25c25d99cedd92c46f17ab9bf43b30c79c887de79f1da6701537)
(br 202
(pk 0 0 0x0)
(br 98
(pk 5 22 0x23b31d0c834c35a09299656a3a3566a869ad76506ae83f6cf27fc4aebc6619df052a257)
(br 102
(pk 5 18 0xa833f5eb56b3751b436dcfcfa53fac2a94d25b76d76ad1d950a42f5711cce62020aba997)
(br 208
(pk 7 19 0x6e7f7e35f9e7ccd85351e31385a0adbb43758ae3b094ebe1117e897f6ff166fc590d15fda129618a24dc75585343e79fca54b31ff4f1e2ffbbffae7ed262047c5fb4799b0a52e6ed0d056ddcbb3caa49b98bae2595)
(pk 9 21 0x9a698912ccfb8cdf4179131afa4bf1822fbcdc7d5444b2a2cb8fa9b8b21a03586898f1b78f10d4ed7068ce4b1c719dcf997d21f2692dfaa9570cec4214fa21d42f78e3ab9c887b82df4a7bd15f49cdd358b291242ee1667d605b4824b2772221f795c5eeb8f3145ed76ec43773975afd949aa88fbe361935dcd6963370efc71d5359b8675f9c766d5bf49bee6ca30c24e461a5a3cee1a27fc759baa17be645a6338b686029643e0de7e6bd483e76db8bc4291e435f97e77d725f8cd772398965c220a2187dddfb1edc5ae777e47a21afc2b85ab4c9f535c73cfbacc30c276156ad34b21f166edaeb50cdfbf45e5285ff9defd7fc791eff0d1de77f1e3ca6dc44b9e7cfba48f78f28a96ba97bf5cfc29a9de35486484863517858fa994d478d5fe3139098bafbab84b78c86fd15fbc993abd3d9c4e12c253c8dcff12eddb4bf4a8352bd613b0eb31ae431d13c9edcf94efda335a6ee6d28f1d5014f3e25ded1d389c2512dd57d43eb73bc3e79f4dfed29))))))))))
(br 146
(br 208
(pk 7 21 0xfab6a191f6af7ee6e6acffa75f9feae78dafb8c335fbafc4ba38ead2fbc725b0a3cfad26265ceae5cc94357130ba18b1867262fb118af12610b01f3e25474deee5b591cfc7a6257ba0b34ab874658d0dcccd461b8e450c947dfb5a9337313238a7e5c976e3c7ddf69b86a32ed6542bea9cd5a9e6566e33eec29c31ea64d506a9c4c9738f54824c35f)
(pk 9 37 0x162dce3b1af79716e1e2dfb68cbcc71e8ebb76527eb8e98e156dddb4c3bf213a99293d865c3c0424e38cdc0929d2970c2aba0d2e71dab7d1cb99855973b8570bea4a4faa322539d5ab3a1874e7b5296d52eedadcc237db864a46731808af46fd111d4526dce855dcbee7c4784c498d0a9a8bee3899296b54290286298cdc44a5d74eb731ec94d594d463a0be38ea95c7b25c4a1e8eb5774e3ae8a93fc294974234d3097976e6eda092bb2e4de4ff09ad524b3138ffe30c3425dcc2bb7188e8a2a525b565733ee8e13f4a78e53637bc6ba08d5a14baa3d542bb8e3b56a7135bf2e38f876ebdd71df6e2dd4d46d7542cc95cd7743ee6dc976e24a5b985247b9f32a2c9fdf97482860b7b11d3375ebc60e8154c754a18e7de7d34d1223fbd7100a6270a7dd5cba6a24ae8ece49616eea972859fbb6852dccafde774b987b6deb98ebdc246de7eef851ec72aeff655f9bbba231df76dcd970256d1de7b21570a57fc738e4c994d71cf6891ec467d7e9bbbf26b8fae7fbf63cb6b0c75479cad5ae32e4d95372647dfd518e24b6edaeba65c97330c12bf05))
(br 230
(br 145
(pk 7 23 0x135cff46518aab4548e8c79478c7d335f1bfe1ea8f4b6bea094c9474b9c72261bd135c3a3057fc3d22d7fd26475c788d1bb98cfdd79bca34ca68d48ead04a584423c71fd9708803c7d7105a770d8c9befdd30f554bb1a015b54a0900cc804eca73d38e4d1569a30f49be8febbb)
(br 117
(pk 7 19 0x295edd77d566ea5415aa4cd1834d7ff319f42a4c9e9c74ca98d7ff4701f5af1b8e125e8a2cb94a551d55abeeb6bae837f47d825c77683c531ecca9dae3b64805ca53a110cc732bea1609214731694fbc3bb)
(pk 9 31 0x5d634c699ee8fa74d1fcfabd65692f9f660d0f7fc8f5a2bb19fd0f58d0c9a97a961d6b5bb59bb9739f1fc3c2584f0b2b4bf69d7a350786aeb4d299eeb95a7681f7a3a8494ca8da97a35f0b1aff25a94ad997e9f4b3bb6854ede3a971d6f69ca7472b43ca953778b11dfa99a308baea224605505c31fdf91c4baafaaf69cbdc6ba653089e835fe9a7fbb4eb5ab0e51cfb33b808f4a21e9d5c729a3804ff16c605809c537825d314531dc35ea589676879bb70c7f71c96eb1cf91dd68c633565c192f84dfe66a91ce53ccb7330e3c99c68bf37986bb29df4e428ab834994b2f4961fdc56cc9a87535fd44814467f41ec69990f59dc1542c694cc2c666cab5079375c5399153dc05da6b9fda513bb1c3eeff6edfa891f7dd2dd60346197661925ae9c8d41e5eabb4a8dfad7ef2a2116ec1e356b967fda517b4e532394fae0ce3c813b4ddb19ae61634b23d99f5ff1a8efa71ab77fa38fbba511df422fa82bfa7d4fa3fe1a318dde11753ecc88fbd0f16b7)))
(br 194
(pk 9 27 0x6aafc74913394de62c2bbcccbeba0692a970104afffd7a752a5dc5889b8aa8c66f49179c82308d697554b9891ceae3b9767917b15b704b3082b3119538a1977f185fbf5e889cdd0cc94baaedaccdc9bb5a42666847e40af531c1a3a9a8a2960cffe66a31af5832c50afe9c318bac6a93a45e219085afce1e52fccfb8ff31dcc2c47fd1fcbeae25edc1a39719fb9517e88635daadb75497d852605d6bf54bb9709ba8bee9c30685aa48e21bfdf571dda70cf40f137b1b338e4305a116e965fa981e1afd38ef63b4ffbb0984cd0b20be1b6ef692e3d1fd754e3a1305d38d49b3f391aa5b8f57ca7fa5388626ee3d519da12b13f4a2e7089786737b9776d53a970f38f94e399927f6fcc285bb5b342397713eb0d4ed5f988bd54359297c12bafe84bbb5f67d43caaa3ff3f4344dc263c14f5abaa73e6a91319cb878862dcce5559b8f4b68a75f779f64c24e5cfe72e2a98eb7b6844be0fdccad72e3dd9024e5cf4ab4b87f828ee75024201163a75a743b8a5dfaa2eaec85e7f14ec6fc9ab8d29c3cba167b6c9107fa71534352e7bbb29cb709475b9bbddccf761ea69fe8ed5508edc128ea30dd96d5bb1beab6e0970cc41ea35ea5e1)
(br 206
(pk 9 26 0x633568c3a1aeb78e7ffd425ee531e8247e57fbb1f31b33705dd7699435a484a332b3375d0fbb485a48844661d31946cc435dbf1ab37b2a48d7c739c3c8cc886b29adc3c8f50eece3d48dbe91eff82fdd86cd1ca6a94d6d594c1bfa359fbfe35d1b1a3a9eb2909b70b08ca74228e95982d54a321911acb7539fdf914ffa510f58ca3533f54ea33515b8d67a2dd8df93f694e809d2bf212f06c784338e6374a8c4274f7bb51bd4e621e4a60d3563b52a9cc675ff7e884f49beb86b7ff1cc65316e754b8790c737767b0af46dd90c635af2326edc3b4e35834a61251e535eea582c75d33d855463ba76e64a4893f773d2dc7f5f9dded3da8de1aac5e36e85f6f6a6b86723c8f75ccaa66bfe4519d6310cee25ff089cd313ae96298a3fa779deba2050eebf4f6ea74ba430976861f5d1ef735c76fa99b1a7f1afdcc7c71991dd9bb3f4e83e446709c234a9c8628a49c736f467b666dc753dfd28cfe3deaceb28ff54c23942ffc9faa5bf21351119a1fc6a887a524516ad953563cbb908f5acd2ca528b75bbbf2bf21e991efcd48aa3568f094ec60d7d)
(br 161
(pk 7 22 0x590ef5b70793d65024098c3f979ffd32985d9d68cd52b52932b8d198bd1e1f991f5fd28ffd1e21afd850fbbaa53564750b4caa43eeec6b2afe9cfff6909c3c27eafc3401663d29aa4f6bd17b4ba6ff06a9ff2a5)
(pk 9 32 0xe852e5d55398ed0ac29ec29adf8e1ee52a850fb9738eb69fe6a8f3b5d4d7bd3676e2dad9f69afdb45bb9f0919fc891fcbf31a9405aec2e7c9bfa6b99664bb25b736ecbf73ed3c77e85ba46ccdc48ddb5fe3d3d9aaa8513caf5cb80b65f52f75c3bb75b844e35cfb64ff836dce212a7e24604e3d759d4d9351f31add89e550a2463d72e7b6dc5beb8c7db7bcd76e67553a33b842caa554104ad475d65415fccaf9f7b4cfbb6dc6bf936409c3caf4baaa851458d2271c4948ed7b355db58ae3bda3fd68ddbf4fe635686cac827e3b48063c4bc69bb4cb6e022c03fe5192dfb4a31b32093d265fb7a3f664a21d7697a7fba7c7fc8c42fdd8f476d2bd25a8cebae3b6eed321dc6b6e6368c4bfcaf41c71a6abea96e7b1d80eb9954b9e9b7289ae751e80af532ca8f43869c9bc3a7f1457a6aa9dd32f68c1e6645b4f43faf51f8d26fdb95ae38cdcf8247101fa937a642dd42f376fa8f41ad0e67f210c84ebae2da6639f5bb766a8ade3f6d6dc3ea738e127b54a598a026a4dbfd63c3eca87435affa3869bd5a7b66a7354edbf52b8937dbb8e0d38f463575c3eed6b)))))))
(br 145
(br 135
(pk 9 33 0x1ae6bf1d52faa9d1f4a6b87fa5075e4e3c39975e9c723ef9fe7aad0ec2d8a8f4970c08ffa76cc9c235afc7720bdfebd6f8fa76c50f55c353877afd36b1ad2c3f81bd760e0fe6471f142d7ad447a177c3569f6d70229e94963d6b8c88575b2a56b91335c18d6d7391fcb21e50674e1ed46b839d33b2347a02bd4c9ad07ab14c07d7478bc3c9f2fab56596fbace3c3cd01dc77fa951e4423e9c76920fc2d7eff0a4f6dbd29c7df32e938f41c4bad327a7178ec2c44080e02e94a6479696d32fb23b495a9edab04888f58464269611729ad7439ac54024c2a577d5c777a6f49418719913c8d41c949975e8ed74ad22eb1ea1dab1f4afae5a8796ad52055cf86e0ee407551cf4c4d1a83a587c25c2bf288c3099da57e191df55e9cebaeb0f91f5215491a827ff85919540711d223e9d46949d67a47ccb567feb8a7d2571fdab654beeb4d132f37d2ca66b147fed28f87316fce38fe7cb5ca6873143276afc9b9295b92ca7ff6dc7afad29d)
(br 127
(pk 7 26 0x5c9c43aca0ce5dcecd6ba35628b2be0b771f167bcf66b8ed334a4c967576a235039643e511ec2b97c9cd1cd4a35ffbd17aeb65d34fcb7319f7852c97ddea5c0eff5a9864dd4e3562bb8185e841d3b21e497dded9011ab14e54e6b3e54a289ec0e01133db7126e61a971db17fc2d7748197f8d4e5642d74c6132f5505e19637743e1)
(br 123
(pk 9 25 0x759122155c9a3e8b6939cce55135f5c759cb2ca3b262b9563cddb646ad28f07dd743aa66aba9dd30311346dda942f23154b3eecfa274b83b23e249a6e4fd947312b4365534dcdcc2a6e0563d35c35ab76e9b5c0c2c7386a2c736557e030293551154cee3e28c32c91f6773765594af8d75f41e111ebf1180c4ae38854d3f3f9474cb85cdc39c464dca8937ca950e6b70dcdc4a3b13646e9b5c99b8bc42bc64dd357ead8937602aeed294d728f70d7e5df55f91cb26b8b758eddc26ee0e215f49a4d226bbef1c23918b753986d2747d6b04b355c544aac8c12165f30ce77d42734165e6eefcae3dccaaeed1ce7595f5c5e066b8a5d73eb7795d62fcd358884594d79aae0ecdd2730881da54b1e00a4ddc370b0ab654e9a3b64e7dc25d8d2a373b5c6771c8f35864c6e1b765909b89c1fbea61d190fae338ed399d9a1c184dddb521d9da8f031ce52bb4d462bb72304ba406e1b9bb2a595430caa6684c732f35c8326ca964aad22fc252bc6253c787b91e62a972b2a17b0ddc4d7cb51da69acc369179975de36eddefcd2a957fb)
(pk 8 31 0x2f306b55f95437646531eb5c3ac6b39c8bf28cd0ef4dbbc2191794ee98f506151d31839d3a33862d8532e1bda6aa8c3ca6f418ed75aebbc2c0539f1ae9875ecd9071eeed527226171bd26edf264aa271e6ed0c9dab0e8076ecbe751a1d768d42375d6e26ff5519c85852e77097111ad508d19739bb1574cb528b570e0a306bd19c6a5bace2f2a8fe27974d46d735df4aeeb308b396ad0e04dda1c516acfa16d7d25fd28dd8cfb2d2c514474aa44d90b7c68085506ca9bc4aa92ab56e1b7ced93899f50e28bb9ca3c63a53b10fbb6b))))
(br 157
(br 135
(pk 7 20 0x1743ad3c7b2a72872b8766a95ae2ba59ab54a6525854a1b9f4324b479329d1e3e0ee195c73c7b6e3ac28850aa1c674a394b23c3c9312c6e9247cd1ceb9a9323aad3aa6b5cab7e09b953a947a1b8edb73ea7e7b4743752df8fb72bf0dcfaa752ab8aab213c20ca95c38fff06e9a2ec3ebf33eb)
(pk 9 24 0x7499554deeb7759cc6a974dab3a67b4d3b16a2dcedcfa465b509e977877bb56eb0f076afb2afaa036ac7693c359dd6ca0f1777e651eb56eb74ddeeeb38ecca46941fce1f799021da7fae9233a1caa76dd78c0647d499997496a5d71e7fde5d4d2142ae5bf36fdc2ed6a07e92ed39ce403a41ed723f29952959d34ca8fbf679137b98d1eb577dd5f00488eb1e4f08e1c7b6e370c8cba5ab3e8447465c8aceb7634d517c1c7123d95da1ebef0d5234aa47a468ec76e55bd38ad76aab9c23f541cf1e72631ed694f944f09523723ca9b53943afc8d758752914e77291fdd343c3a1d0ef7c2046183b15ca149ceeb32baddc05f47d266dfeaaf2013b7085d9e9ab00e939c3acba639aba862ddf47a2734d51a5d40447ae1c73b94e3ef9aa3b318547a1eeb889d423a5ff1da61ee7de91aaceba1d9a77d743bac3dbf03c74465d426b0c8f8ff9a09614575f30c71ffdcaf45719774c94a3e0cb8e6a550dbbeffd32ef59caae599a5090e3bca5a631dae11959a577704af476a7358773242fb26594b))
(br 169
(br 127
(pk 8 25 0xeb20c73a3531b236bbfce4aa661ae5063edc3efd07f4f1c576f9d1d4d43eca667207593cfaea9dfa5d650365277a5c575dd932929f8fb7993b8a82662532bcc88c351c71f2b819c73a01edca7156c91dec352c91dfe1916189bb261f1aabb07ec8c3bd239ca16fd7ff1c1e158718bfc756ac1dbb07a8c358916ed30e038ee286a7dab9f720c580d777c162a0ef1d8c3a6b9a86876ee155d652df26e5f01bbf6e731c7a7248e7b85b6f8a49fb12d570f80a555de6e89113c78708f43)
(br 109
(pk 8 25 0x2a98d25d626721e5a432ba5726e25038346676079b7c56ec0f3b68c769a8ed16551daae3b57c5fca9c8981fd7fe03d47febf17c646abaeb1306c78bf0f1a81c46c3858e9be834176e1528cf4b71de46335919b6e3d7d0cefc0673bead0c3a619da3ffd853bf0f0ec186a9b894428981db7759c836641198a2c0ed5a1dbb0e842858785506fc8edbfff317486766c4a33ad0ebf6dc04e65b8f5378ec2a469f59185a675cd928cea9c2adf0b225f8445a1)
(pk 9 32 0x318b1c47f03ba63d0ed53b10fb91beffdbe5f9653d512e76b64e45d85b9cb74380d182f147d29a9dc729dbb02bc9c78728f7d8ad5fe85fb1b34791eb753bf664160fe07f5b7646c539d32bf6f91ce8027ffbca0a92151dd73a6d93338f797dbf273a658d3ff5df54fa3d5191dbe3a44687b74939d790b59d37a64c6537dbf4b74396d19809dedb73b4b7df1d0f07f968f425a8dffa728f8e22fd4388d151d8ea526cafceb5fff9296b8691ebf105e7d4e028e9ec8f3e92d76a52df199db09c2a83ee7725377a18f6233ba7e355e5e3fb1dc59c4428237585e54eee3b42bac46f3b423252c2885828c66997e330f75a1c2c71720bb39bbba3145e92641c3523fec7d8f27524c442b2a877585fe9fbae23ba6eedf221a85afcb68e67d08ce58d1d3abf2fb117731b5c648f1be03bf0f0d1f0021e78eeadf1c48e3d1fdab43b2339c744a53634234148d252c57e40e38e448763bb1a8357efaafb6ba1)))
(br 175
(br 161
(pk 7 22 0x3199aadf8940e07979add36dc454e2ecca84ca65178426615fd3f72b5dc2c6e03b6eeee98bd4e043e09b19aa6b016aca6e390b0888bc76076de698595357fae33eb069b202935918688fadc2927b37136fc3cbad70b358f8793646e023ab56536bf58ebd30d5b28f3307fd)
(pk 9 27 0x7efcfb661e44dc59ce831da5ec29c8764c84271e07329282e7e6bb0f78415380d7e2f6bbbd94edc425681f86db8bd7e6a5f80a6dc98eb23615544dbf5712907eb4c6ca42c2318efc6b741a24aba69098b09c9987c4fc6a76e8c6f3562a9dbeaed464c076cb1aca76e1d84da176e1a1341937169629eb46aba8f6dc2fac5d4b479b762eb3ac34e42c75bf2fc1aaa03ebfe8eda7d84fbe11c6b41f9ce36f8467ca070a72ef09d0772a5205b11f3b8070eb80484bce187cdb816600c799e7287598f55476a9d6a2336585f50f498be696a9aa36529cf77619fac163af582ce92554e5affa444783846314b1be9642b563396e1d03e53bb924f4e6dfa65e77608c977a1623c59de4b28cec62a1b32f097251ffa333919ced77ae8bdbb5382e3d95fa3729fac4fe3d4e75a8d3f6df2b1a3be4a5a6f31bb869f97731813b75537a49aa3fb6e1d06f546be7cddb9f35809f7c3a634e774a42be53a9ce16eb02718e697863f931bf57ac68be3ce41d71d8b7d274d02723ef54e6fb1b1a1a646c2bdaaa74cababbf0f))
(br 167
(pk 0 0 0x0)
(br 178
(br 180
(pk 7 23 0x24e757d4129bc1ad58fe65dc723a8c6adf25a5d539f52e39b7ccb825948f9ee04d2cb8e647ff9dc254bb7db24739d9488f9389840c72205c71c427faa95f837ea11a36ac2696bd309e86f4e87)
(br 164
(pk 8 23 0x38e65bb090a6f69184ad7b4ea375cf653b2e8f05b5dda1dfa811b2acdc3e75a5f5479ed37b3e569ab560cb4b5e8c6a99aa44dc36ad3f299e8fadf848ff352f4e8759834734792d0b4debd29bbccf827f4bb845bbf72905bf5da14ff5ec9681408fd0256ebbda33ead65c0fc712987387be2ff7618d6a5807dd96e748d5394cc699f7d44bad1eef9fe4b163a8eacb91af69cfa8de3d1cf5c076ec2cf7c763)
(pk 9 36 0x223284c0a8da488f57a7b197df0fb5d53846abf7e80824dd854fe9dae7b10efd691fa546bd0f91169a66636acad538f96c9cf998fe5d535af4ea5b4730141246af8f4a7a5c879a3ae8506807bb10f5a9694fb309cd0b34c3372b47ce804271eca6ceed7ad74900f7039ad525399feabd3d9aa388b70dae73b1a1f39694391298bd940ec5427fcd0694ffa355f82d9b566ed8f8e568dc9a1f77b73657721392dce3933d84ffc1afd3597d2c1cebd3557e16469d3a9971ef0db9826fffbe476280a6fdd53ff766fb595a1a2f6b95bfa066b69db20b662335c75d90fb755f535b7dc767c30a1a71c7772f816154b8be4deb5b239d39ed0e1f4d6908dfa472256b59994f4676813bedd51638835ab1a92c4b12f8ec2339da596338ecf8febfca44243af4a7969d33e0b51ec8e6e39b33787696148f48d336ad29)))
(br 185
(pk 6 20 0xa76edf6ef84b77f86ea90bd9a6b866b29df48423bbad194e16570dd6ddfe46bd58d47f30a261c1aa3)
(br 164
(pk 8 27 0xff70ce38688bedab478bdd698ebd38f4e63329d908cf671d46db91a2f5e9edab318b08ada3a9aadb9d25a07531869f8e035e81d4618f8e754bba89e4124144644ea8516e3a7159b9ed5b402f2e0bca5f7bb0ea699f048ea96e9b642c89ff4c20b01ce9ec179ddda6f354290ec38a63bd30d58f8e0f37ab372eedca911b97d720a1d05ecae82faaa14d90b82addcb8ead56ac11dd4de2ddfa6a89f58520952e20ab75b40edba1d9728cffe399b0be9d62278e74cbb5c576df150e6b84d2cd426121ade94efa53bacb78f3fc9666ddb434fc4b11af4fafd0f8b0838423e7e072bbea264275d66ca9ed56a95ea1c929a6a617d06ddad35c32ad70c6a66dd946d70fa6f35525bb61117ee282321c82571a9319fd86a1aed)
(pk 9 31 0x1cd5c36569748c5f0518f4dd6168f41a9c6cebb868f038344282e9ffc4b04a3c1a74843bfa43fb4a301386b734b5aed970d4ec242ea70d9728ef21edf92a824ed7fb86428f870684b247d353b59b27559646156727deb43e0be3bef0bac0639d38ce0fca72f8e9c8e62fff35c3eeb311786717943a2deb669ed0593db4c7a0c3e2ec5f4e47fe8b2490a53add34339abf50587eea05d87c74b765027ad7f8bf0bea7b7b4ebd318c7bb80c5f5936d1d07e291b48bb12a0dd574e05f1ccfb675c5e9a074224e16c96ed77db860fcf6ff1d21890851ec4caae18e8b769c74c75b4568b7eb58ea7103d56ea9095427df0b86d71c41f9ac77f26ba63a3d354bb6e65dfa76c391073162f62acdc0e5b505123314926ef1db863a033b41fbed34375487d66e2f2da82e15d690bf65941a53ffa8c8d091a5eec23dfb4e2f6edb9b755ed1dcf632f850fd3e125add552e18e65dfbf518de46a53b583487d729d79e9984b73546a76891bfc6a8e2fa9976aca62f1a9adbaa1f160d234743775259bb25cd14ffefd7d12cfabcb76fd53c16b429be816a143b5b244dd57529bf2351d1fdab235468292c48d99fead63))))))))))
(br 146
(br 172
(br 118
(pk 8 27 0xa58f014cb56d75a9d475250552ce43c6963d98e488cc96e387872960f3aa957f0e259d6148461a3f489606fbe7977764d478544728634727fdd1ee3bcca609333969c2297b97ecc1e4ff766325b5c77bacf3e99bc7848f9971de62ecfcdcd9fa19c614a5a2a5d3768f6f12cec6ac28b0b1c58641ae3adeeda0da4a69aa5f73f2a235330494d85129edfa3bd919a3ccf993be14dc47f70b9b7112e84e33ca9de6512c2855b2e3986bac4dd97e2cc57a283af)
(br 186
(pk 7 22 0x18617fb4a23e974df93188e1aca07df8e90804618ebebc552168f6781bee0fff4c9ffae1951d86a777dd936bfe3af447654b3bf091e21c52ff4db7356bf51ec3615f81274b55abb2acf1866ab6b5e5f)
(br 218
(pk 7 30 0x4606e868f449464aef179ce5b67e4fd7e231f4d57a54beacb8cbcb5e775c71355d1f3623e5a9fa6e097847d66d595d9526eae21733cfa3af57e1615ee7756fd82abe26d78bf6bcf11eef39cae5d52533f52a5aa5d36260dbb97df64dccdaf415e6e3f6d78c53e8632fdcfa2925b3209)
(br 210
(pk 7 25 0xf5291347dd2c3612a41b1e30fccefdb93f02b2a8ee5cc9a7a1994168e674ffbd1ed202bd6c9976e279f72e602b43654675b48f3d048fee394dc896271f3c0b9f9c86c30d1d3584057aad32e0d88c4cbe57)
(br 86
(pk 5 20 0x53744f38ddeeda316eac8c4e9a354483647b59cf977cd956dd327d5bdc7)
(br 202
(pk 7 20 0xc2c77e0f7ea5a0d17a3c637d5e8b799376f6a91f5326b7425d6a972da0a664944d4791c2257d552fd07dd23d7cae3d0537ac2974d5c765d1253b5d4acab8e6266164b7eedc08d1e6daf)
(pk 9 35 0x6b316b43235b56f6554adce5e5afa91f4e6257297119fb7a015bb2ddb9adea943989844bddaa7233599d970e92cd4c582dd16f12db9f5c70c525618bd852149789ac76fd615f8c5ddeecea9e7e897d4fa4da35e828306e763d6ddf9c21deb9acc3fa9bee9de3bfb313f5e28739c857eef5aa0c5e65cbf1ab30b3eb74c4bb863c7d96bcc61ef12b5c236ee6c02d50c743e7c5159ce71d84a052118f296a5efce11aaa50f74c30699bfd129a6709b8a4aae52b0bf4e41a8708cc5aedd92d37269ac29d25355ab4ca74d2fc374fd8f6148f619ae7e7ebe9a51ebf666dc753708b7659619b1863bf60a37eec5afdaea5ba874d99c169a8926d7356a3db762217eab8c31d19ffdd411bc8f35b0c9ffe9c98a1f8ecca6732e7ef7936293123dff6a5bcd49fa591f84948f2b99986a823af34a4f3568c3a378ea9e57e89fb18667db4870df1cc55d496dce5ab32ea76bb764b1d476c55491e5133c239ce93719c2e6573c29faf3e5d591794a66c329434c261df851ff2ecd12c5822ff6131c7836d7266ebf76d26ec46affd5fba38671454addb8e22dba6c2cffee5dbf213310f792f2a3099c619371dde82b2a573e897c699)))))))
(br 178
(br 165
(pk 7 24 0xa93f45fbb038889dfad5063b39337eb7cf68f0bb2607c2cb059ceb8461308e64ca1a0ba508b2b2dbb6af4825c4d97099a11977617e1348b03834bbdcee7332ab811ddef3a6ed95a59642a54c81ccc6e3c5bbc272350dd4ee3b56a570c0e8f4c8358c1cc7cc323c6eba08c0d94ae6118ecc8cc1a8f038bdaec3c777b1)
(pk 9 31 0xd6186894701d2771677265f30cae3be18f05b105bb0c8e753d8bff349447c9cd7a6199a70e91e68d289f28d29312ccf356d380c8e076cbda9a47b0cd2f1a365144d2cccbbe47534e51445e928f2f98b769b742fc7cce28f626629aff772f98657337999c022895d7a6a9ecf366d6444b49498b5a6f6aded3f84dbad2336191176cf010dc1a424bef0ca723b49776dc05c2cf30cf14779bed36446a7192d8c6b530fe149e85bdd7e85e755a39a65b72fbfc339a4597ddf3cd28efbdf3151ae3996211cf8ceea6b0a56e67cc7652c8d732799115d7ffa1ccd4bf21bd34a642126990e7a4e84d9726452339c933952db7096737fa677cca166a3751c148364a78e1d4df3ab0d31df2b7bbddc27749a8d12d1c4b1f32b92b99476fc892a4cfbb377247525bfc588b18cff354a8dfa618fe7ff0da41a929923c78750747835cd258cea32cba80c6acadbe58e603cc8e8ea44a30e59ce3b1bb8fe75131aa96310701e64ae0390e928c34bf6678a6407fa77330b78a650e9b65213a98d7f1e5f945ae4791e05e27242dd8e6996b835be66d64cb6e47396b98b2842ef91a5))
(br 180
(br 222
(pk 8 30 0x69ceaf133dc6e6e5b87866e9a6032f955bcc7adf0ff4deca1e6604adc207f892c1ad0a7538cfe47b586184eac71ec94e71b733365c96af2876c99735b57c707fd7bf2be7c1a743f8fb5ad9659981cd55301d5b638ce6c71c0a1c65dab71b18968e23c1e71fe97e1a0ddf475af65210abc75d7ea599e556731acd90f74c9639b307f67374a09586c2ee33d2016219b95b09cbe155b0d844a4cbb6384dc9e788e7412b0d9f364db2e44664f)
(pk 9 34 0x1c70bb1dc3c0a6231ae66616ca9a20b8e78b5b431d4fc4b438aadc702aaae2d780cc23eb0aab4fc41313add009cfec805be828ea5a7565aeaf9fcf3d5a24ca5dc6b3ab8e02e98946a0d0381be3788eb5e5901bb815ae12b1155c67ee79dd2c1cd2daeca8e6ca9d294ac627812cb43a2aa959bc621de2835dd0a68596bb97c990975df0aab12ccca6cb496139f6e22696b8ecf2efdb4ca576c732dc716bca0a05313436bde32e9c735776fb5e095e5051416140a9fd7309a1f3c33b7a13b2d857eaab10a4216ca85cca888de9fb3cb7178c06ae6c22fd0aee282ba629b9430859775ddc7ae3320cdf537aa08e82fa909aa4b5e4b7658d4d63d09a6484e74908248cd74e341f11afcc7d79c14b7ec81e7fe59ec7a427ec95f81f740f62d23eeb9d04f2caad94996d5d581ed7f1c9ac24dba4235359981eff4b28803d35fb493305479ce92f120bab1aa89df5141027078a30e473fa2563d686966ad4390fffc70494d99bae9c6eedcc4f65b296187713d0ea51d9ac99fd9eca528b9b134a2529769b657e91))
(br 171
(pk 5 12 0x367292e88ccb8747c65f428cbd8efb3ba38061cd9186754ffa0fcc8d0a99d9a5)
(br 165
(pk 5 17 0x18595e2f306b5e3501c3ecd948975eac799439ecf923997)
(br 102
(pk 6 27 0xb78695cb27398bcc09d96651a8f871e9ed94ac73185b645b9b2ca739888511ac6d70b2147ac7993dd28faf93599712d1c632891f7e1d31e1)
(br 188
(pk 8 29 0x7385874b5311cc2ddcfeef30de61f690380d2c1684f95f91c3f8742103b102777869d993e41b1ccf6476b8e47cca069657690d42733fabf0e6997706d7e2c6626d74a0795aebafca27ea8cf1d94c8bd6b1e236f4fd0691d8d29b2afd1ebd039ac134b999a7e423667f5f41f0ecc9970117bbbbda56a9a289557ac621e8c716eaa5aa758e65c4a535e5fa3d74de2076b80c591d01a695cb6f1c3fb590e733a9dd1d1ed9ff23c46f75fe1)
(pk 9 34 0x87087d2cb892fa5aee16665961b9b9ab1cf144a54ec98a4161c1b1f155f4c2870a467d77e43aaf32d3e9fc871d6b19cd81ebc96e0796e6a8a0ada12b2e3ed2e46a2421465c702f8f2d6ca0a5961ad0eafa339869b63154fa068787dcfc2fd391f63c7d18f765b31aefa8f03d88463efe8f81b36338907f4b8703c3e3a7d2ba6c8f8779b5cc84c90a9a072a1f1d24d6fd8739d36660ff327a1fef21932ea31330ed73a4ceac1f969aefa1fcfbb263350fa2d1e4247e51a8dd9ff2c39eacd54d9adf9a702c3ecf2dae3b65472d0b199fccfbfc5737415f5318ec6b1e47e467ec4b56874c719c96439d6b99e25e53312909cbbc63dcae8f19cdcc9de07a52631d2591f919c657216b11e9b6ad99abbf0b678edf541532d706c3be9a9c75f49933dd9941a654b69033766233a0a03774495c85a4cdb271894e74a30ccd0e9b08c759406dd92c7347))))))))
(br 178
(br 118
(br 102
(br 172
(pk 7 23 0x44cb4b55bb2cc3bb31789c750ef68d05acc73f250aca534c8f19b92da8530c3fd3de602851be972521aad2d24b08d565ce7e2536f1627faad3169a3e7e3d6ed46f6824fc0a71b2927e3d6ed4e02a0d12a930d378ecc7da6131e5473b429)
(pk 9 28 0x146f16fd11a0cc4b7ab89c74b8237c84a1f7e10d66bb8230477eee9933e08f2bcdda258658532429aee99b8424108eb46ec82d222c552a4e924b310b6cad4e777984e446a924eef7a992cdf7c47cc9cb0bb888ed36b79b9de5a5291c42bb9cb15b222619de652737167d120508f11989dbfa72c2924b03427f70cdd4f650cc349d4b0677016641337a5d1d7a4688bc6142a652d7994bc9fbc11cd34dd0c233154a0ced2c8d524c5ca1aa193bcc8e2df5ad7223190df846ce11618f06997dc149fc214ad42193b5bb87189850662cb0691c7f1f30eeabd4c847ba3c0a0692cdb50e41819a38cf1b4291c1a2337d0a6a698feca445dde75c47eba87435dd2758e67cc6f32790636d4b3111799e3ddd28182590476fd52f6f61314910a61bbdbe968eaab89cbbad534da420c184102b43ae60d5a586b532dda9da147f4b40504683069c986ef2cb42a640663278759696a9c6bb25bc96d686c836edded0cb203a53f420f2d2d7e7cb4994365032ca3eb4056ec93864e34d6d3cc21aa58e60eb984428c383667cc539652cad35f9f28f93a9f3483ae33f))
(br 96
(pk 8 27 0x62335a9ec746af567864762192d7a25b15f7844ba953877bb14a629f89ebd1daa5992dac1a5fa115a6732c31ad67144b242bf9211fd28cc66d48827388a4b2c431d865063de7985286595f9529b8459627afd4b3f35ef484e6ea7b1596a53777a9627e76af69ff4cf7eb1664dcced54b598a7690cd3f444ec5596f9998b0c58c2e4ed1bb52b3fb84e2ceed1440c52b5a1c35a3a1d34a6f14272c8d643b416223a1cebda14efebd3d8a43dd18e2f6af4a5f1b1c028775147f42894ce3569cee38eaf412f106a6b0bea0e58fbe53d3c6f9454f321d63077093c995385b0a139130a121c4f03888f52d53d32fb2998c51cb8f)
(br 98
(pk 8 31 0x58ebffd9ace70388bbd4f1cb147a657fa50ff6acc6b0d9f7bb189ea750e2cecf2d9e1908334c519cd1a8651ea508bde518d38a7ae26e208ced30dcb23aaf197f6749314463cc30829433973739da1a6864e3e5778b1ec4fa9038a958e50d1ac1b3d43222bfa1d4ecb288622353df6193ee6a48a2a91d52d40de3c2167bf52a496432d0c58e8a23501b2889cea9778ec860761d4a3d0581036663cea6b11f061936d538246a3b3aa1c76fc1f89ecb3148b76d71370c80d88072534a55194af66b013d44f0b56a698b431165b3082fb5fda8bf67e361fd)
(br 94
(pk 8 22 0x3121bfd2c44303614755e32a239d979e06b4fd9346524875fb2c32a7b14a8bc6357d9d532f5376b210b14def5e81a1ab372035ca5994ce7e34b106fe8dddf8ecc405329991888c627316529ce14665e20fc4353a4e0d17f1d6b08604030e288d73203453969bfa331d35afe6343a6d494a4f0ea1cd34f78a9d3245956a01936fce432b552933faa7620e9ab2cd6592a2b537d88d6cd946332319a2c0965a18f)
(br 90
(pk 8 22 0x264d9145963aa71376f8479e195fd8a969a5ff49c7033147784c34f1cb37d9669ec2218d42ac4b71697f428b59fb4e920fc69fd6116418c8228e469d788c635658a292e183f30d3e1caec21c19accc533a7ec393ffb30d3cc66127d48227dfed284671a4ecb088e7fb65bda19d23327a1c7184464e8a944f9fa18cdc8c5fd1153d9734659ad254f7f0d33c1aa761998f059ead75a8d5bb259cb0a101a8f119fb273170a687664611644d2164b652726387136b884616993599e582939f4b52762b7c8fc729411c9c45974f01fa6e219939686cf2c8854dae67e999cad3bfb1)
(br 54
(pk 2 1 0x1ae5)
(br 50
(pk 0 0 0x0)
(br 46
(pk 7 18 0x96fd4495108d5cd1ecb0f41d0dbe1ce5a4dd7e545be2d2765886bd06a48ed321af8ebfa663cd3954ce38e644b8ea69fa4b7f089b8e693bda47a4835399ad4f47b7dfa2c1186a6be47ce9cf247a9f6f)
(pk 9 32 0x1fce2b5145067665b59ce29fe81cdb73c1a4b5482cd5b890b48bf160d5fc32fd9ab3b43448c26dba4aef2cdfd932b18d45daa44dfd1cd852c88b14029953cb21be1548b37eca4241169e97e82cf4c86b7159d8a7e4388689215fad4322ed6f7e7e486a52e90b98fe929facecccffb3f4ea862223abf8a273e781b94764201d48eaade9f8d5f6a50a716bfa51fdb2a91d83f1d115bdf69f96f2640cd4310344c3b71294ea83565afd3f5bc755a5f6c6af40e4e00e1d4e22939ce1785294a2bffe9fa1d59fc93f444116332c506db2a78a29390aa57f9a08e9316959c79c8b2993e412295a596632647338933c4e7b1eab228ace5efeafe03cfbf0dd9cd7ad0c06bfe79644499fd7500c34cb420c45848860b695fc6b620d65fe8179e763f7491218f2fdc86341b16533e55d9ce030c846bfa273c8462e403cf29f8352c23cc6fce24222d3944a4eabeccd371f21194c96c218a6406b55efe8c72c44f501186cc62c62a58fbf23cc46b9949c4407349fc4816c40bbf4d8f7c83a6b4cb156bfa52ecb96a63590c8f01b2e11adc9334f0bfb16598d8ad0d3f160d4bcf046cc75551)))))))))
(br 102
(br 97
(pk 8 26 0xfd9f9ea7680c4a40a6eece5ff70380908bc03623295fcce9659687bb016c81dbe289cea5297f4bf9954937bcb5873f4d4bf76964ca4ce2585f32dda13109e25dfc58f957193ab8872b8b3922037f45e63a40d252d719ce310da57e9b015fc44c728bf869dd3f5762ac060d3ad29fa0d0da6b29089c789614f5a65d67c50c60ddfc4f49c0fbb33e35fbc04c6074c88cd9dfa67e4fd8a020543825f4d3dbe67bb4830ddbb258ab7981ced62ab9e8638d0e22169f866e9a69967b5c0535efe671be67ee0b5fc5e215885fece03b7c9e9944a1cce573a7805cf17bc679f4d9347e1)
(br 117
(pk 5 18 0x1f54cbf475276ecc42d4edf23995f5a5833598ddc4f4396af5)
(br 83
(pk 8 28 0x14ab2a506bc5ed25891beab6e3d4d1fcd4667648fa970cbd4ceecd630db274d2f5133b2443a993a9dac2d75e96d0a54f938aed226a96511621101532cf8ae4f771ae53e15ea3c8f7c9da0d30fe95a4ce55793bccd64da9eeed7358d4e5bb25d29a59488ea8e25832e05cb841aae64f23d8532dbbea47eca6d9628ab5354f3f9a595854f11620e49d4e768c3f9fd770c7d66e94cb7a988b2cb0d651dbbb086034d4b30b5dc30692db76eef4c27532ea70b234d63531652ee77bfa6c7f0d8e5cefe3397f02af9faca4425b285e177068fe5f113a0412de2f554d3a8c3dd93b51e6b00b3261a791e741a01814d30e51443c69c9e3a440359df)
(pk 9 29 0x44e32595fda180afaa6c75571044267098dc739e259a90e02964ed4a00f08849b11d467618961a318889e954bbb2e5f19c7aa735845d4cb351fc7677bf80aa93d44b5497a5fa4225f2b8463d35ef98476d2738ff0ea51e6964f0d59e5f62015bc8596bfa9434319165a9c7542fcfb1a2798b56c8c76352b8354a0330d66ce212c8ee32cb00af8ec436be1109aa944f00508d4f5575484fd22cc2014d85d9dda1d25a750fc6acb35b2317bb90ad4be167e8b22c89ce0d18bfa9f8d4d65f0b9b1e3f584bf8c8ec05a1e931834c3186e41f984bcb2351a7f54b1e61620e5ae3b03e19fa4e148826b6f989840c4b8730e787434b33452af41a3b5a98a6feb764ba905201d26319c962b9ec9b2747133e71809a1c9d0e2593cc44a57f08b2941a7a9897d35da10da4c6d0c4f210b316b9eadd92c6701931386ef68bc46624b394d5714b44f6dd9490ab9e12fa951a12d8a8919db202a57184bd22326d7315286fe3b268b3b55c1188ecb5eeec050e768d476726eff48d03aa44f478442e9459213b4366fbc3088caf34118b30c4a50b6e036c75285a1c239b129234cfa9e96a1db73666f739965))))
(br 94
(br 97
(pk 7 25 0x96731d5265367a6d122f7da7ed0cbf9a6c8ced068edfac5771d9516fb64eb4adccee4c2274544ab54abb5a9897d7f1e358883f0378ce43b78ca8e508def108acaa41abff78d662eefb17bf5326ec5eed2ff2805ea4b12d7f72cc1fff41abf13c4bb2ab9aa45dbbcfd666c8ed2d0ebf85e9)
(br 181
(br 230
(pk 8 35 0x1daccfd03fd8bb11a5713b8628a6c89d4f3bb38f5e87b966eaa1de65370c7f067f57a63771662a9d4666be7f9a9fe66593180df734fd21f2d4ac5522f17f147f47fc7e580de31a996cc8753ccc88eaffa717c49dd4abd2c858465f17a9cc407067f99bd41621a1d36eefddd9ffae3337c7b1e842f19fe9bbcb53af5afde18d4b1e6ec09cb3d933d4516bc9c227f84a1c7f779ccfd3347a6c2c4301bbddca7859edaf4a42e4a74b43407ffa10f2cc6dd55e8a393b36f9d54e22a52fe5ed7419fae4730e6f56ecfd160d211122df2d4e7a897615f233ab985bbc7f2fa0d8e9011d9e69ff4a59d98d42cbfc18cce6bd0bb0690ffe66df1a98c9c13bdcb3bf787342961e99746a77b5be22dd92d0e423b5885e5)
(pk 8 30 0xee46a3dc700e23cfe76fe8a0b767a8ebae5b41b4a6b4d448a32d23f2cc6342c7c9c75df33e226f92d34cdd2bb9fe47fe80c10ff7145ea36ecf5a734cd198474844c458f5461110ca69aeb4f0ce3d091e741a5194bbec601a9c842da5fe9604bd2d469ffa769517f83484761cd21d225125b9487cb113523f63e9506354d658bcfd167a92c4b724ddd83403418d537491e85964ef90a5e3d5a7e82234fdc393bc66b3aa6b87fa59c8a5a833f56484f3667a8cd2c3b91266cc9c96f362a851be23114dd2e5f6ed96f937de6b69270d1ab6dca7270696d777988ee63e72997f63fafe121c7fa4b6ecccc596fb4dbba97bc3fde81a896f8bdb201e9c25debd318a22273))
(br 90
(pk 7 20 0x34851997e83694d3966b39dbe1917a8c89adbef12350e9954bf66996863dae53deadd81a53d7f6642dbad58832422c297163c44f96d735b7d5269a70d7a4bd6a830b3d5bb21218e43bd2b5178641a426927b2c2d2c0753835b705a16bb764b6f9cf7)
(pk 9 31 0x1fb4a0a3ff0e42bf318bc2c52fef88cc9e08c75bf49cc44f19f1d34e3a124eb680ad2f512cc4beffad0a58f7c886ad2fbb94a84ad62f18bc03d244ad4700c84bebf08cc45e27b59e33fc257e5387eca52f99a61c7a93a9e52945e31eca630713c6fff9d1faf30733e22d60ec991abf993fd1f6a423ff49e34aad13c7f66569bffe7398d4ebe49cd61a65d7007a411b37a813e3f4e59a7760469c4f0929b763f834bc47868898ced3d5ae692fb5ffdbb1dafdde680990406220e12a73d4c67ed2b5dbb0c81ec9c83fe528696d1d92711b4a3aa731b5dbb3d5fea6bf23ecb73fb5fc9a0c94a0627b76d2d771d324c8e6967ff2e79426d25e7a9a7f4023ff4dd912e9f80ad771c5f96fc7f8187ffd13d7f151533d5c8ed393fc991c7f09afe3aea1a869fa5c54f65afcea8cbbf162d4e7fcff263adf91a7e93c033b6e63fb2d7ff1806bf426c8ffa57e9ea65d2065fd9c963b66aa4bec55a908764c4f3765e258394f3aa5f8b661d61494319fd80ad0d9e9f80db9afe03b95ff783))))
(br 86
(br 222
(pk 8 30 0x23c2e9d3443008534f3850d88ffee620a458d63ceadd9ea39805db4e72a7d294ec2a7e533e4b57c5f61f31d01c20c793c070d03126b7f1e94cfb2d343a7324e14b249964d1ec64791f24beff23858bf961cae6926b39799c62fd2a9e28b2d6743887288e98d4b9fee336e3fd29290086c0db3e0d29c02c92793544926594a539441b6dc0565a9e33a6c74089e3989bc92647b3e038926ccfa946b5fbf0465398c74d67fbd428fe89e16ca924dc70181bee1bab94d73014e45165178652d419d406e3a58c61abf3fc45857c4b48616ee035f8e65fbd489028c61a1cd2cbe78f2d2ef99499f12e54534d67495f9e7c17e3938d60178c1499f6fc18ce4c0312c8d35a180d3693a4e9)
(pk 9 25 0x18876ee73840e0d37da5fb1e29d28d31f4f7f9bbbf3bca53f7be3dda23d4a4bef28828e906bfc96bf3b42f2c07ca491a714c70b9734d32a2bf7fb2bbdfc7de91888c1a4b0b7756a69b2afe9e4a78efc3255aee83145febf65dcc6b4d4b7f4ed2f9fb4a1377a302518091e954ffd2f8bd85e20e2fe538606efe47538e2f34b54f24a4e994a7dff5cca3b5dde7ffbb1ad4a53ff8688707993d4133b09b15eb231cce584061732d57d2c21e49361529ed95fe2c768349613ff17988dbbb4d77f2f858ea9eee474b72cdddf90e4393d21d98a0d1ecb7e858ebb93cfe17888ed3f859a0afcbe029dfed12d8c93b9b7c2979ab54f145e371c27cc80a4ecf9846bfa7e90c7ef78b5ea9f1e0e81c9e58c4bc63ae52b09d985ea53d4af3720874ac3dcb798b18a527bb03ffea3c99f7de1b93cf35386b281677fea9e0fd25cb9c3b5c9b89bc9c0913d46bd96b4324eeccb627aa69a947fd2690e64fc61347326ec5e319c02c926d29f805ee96136240bc6ddb5d9616caa51fcc63994bf7fe0defc7dcb4cbab546872da2dbbebe8d))
(pk 9 27 0xea754876c8edb706c2d7f116ecd913d0e6b03a5847de4903be46a529ad9616ccd4487574783484d67c85b92d46a5729c8611a1d9616d706bb45704b0bfe33cb644f6bc9bf17eae4b53c516ca3d9f058c6878f01bfd7e7ce107cff99f5496e3565b5c9620b0a6e791d50b178edf79427ebf1aa9f2424ce0ad76a9c7a65c52a85830a30e19b9acfd3eb4e3eacbbab6e07518257ae39fea57e8eef9f1e80c2647cc72165542a9701931d5e1c876b025b8fd335fa7ead0bd917f6721a7b3b89cb73d55abf2132e16ae7d5c86a9652e5e390336ebf5f20cea694a51969f6732954e8e09ecb3e478e93ccb92d957ed96bdfd8ac2354b4dd9976ba5b4e3d2fdea288e65fa39e60d990197e4b8723d84cc5ed907086db886cefd478ae74d6350b278be10fed9f923d40e01e97fd0e9afd65d3cfe196955d4f1455a2781aa5ef211d7d837bf6f)))))
(br 186
(br 169
(br 140
(pk 9 31 0xd787cd0a2a29687ddef307928e3d79257ddc67469a177c1f25cdf0f847e30765747882ef46846dcd793b55c6244487c6708ddb54bb6edfd0abcb5eef5ccf7fe8f7d535599b866ea794cb732eabb6b6ea5c1b79b7671ace7fbd400bfebfd0a5057935e78cf75a346a00bd7fe685759299486678462676bbbd41f771638c660fd0aa76fa65fef35562903ecf0283e233aeb89d75cc6350e11a8cf507a35e6bc92823d5852b1dbef901ee31e9accfbc9793a01161c7d7fe08d75407de61c77b8e97342c9c46928230d9a177ceb58ec6053dc676f8475c463527355dd4be85ae6f35b4068f8d0a0788cbe66ae2c421abb4a9c197b4684acf3b00a18ea98c6f92ffb286eeae696336523c7c4ced7744af271fd8cf2ce6beb7e42e675c4b2ffa49d6c4ebd79dafb77899dceeaeae6d0d956dc416bdf6637785b28ed2ceb655e305bb569a49cb4354a3dde9f8947c7d6f9ac2d3f19dd60db56cc571d9ac73fe76a3d7e1a7588533650b77afc3e8f4237d5c2e6ca852bc88226fb7787f4f1c7767b8c3e8e08c063a0d80aae6fbd9)
(br 161
(pk 8 29 0x349ecb7549ce1e7f1d321d18dfff6b4c75f87dde92f12fc0e1fc070fff4c7677edba6dd6a82160d8f4d57d54e218f60735ff8d6e76ca0ae99646a0d23e340fd597e0f35ba60d9901fa3cb739c3ece364e3ff53a25f6eebfbbd257e02470faa47a6a8865bbc47464993b194e45d8edc706d6385b7ffd0535aa0ba6b4c7aa92dc3e99d7349be3f87e3c6725ddd631a1f8f51b56d247ff80b7c3c6669072c9ff8d75a49a8cc0531ddcaed5abb0fbfe0a07946d5b3bf8aaef10e640fdffd316e7677a3fc40fb7e8ce774d32f16795d25d77e74f5c2c0dc3df57591c8f1f6bb7c2c76d7fa4ca1)
(br 175
(pk 8 27 0x76936653f999fbd67aa8c1dde5b98c8d3eaf10b47b286ea8527968525bacc44a4e9fd5054b92d33963f98b7148fb96a34bcc3b6e1e0343d8d6ec431da3cc682af2d71e87bed052f34161c1be39c738e877daf2672f2949558aac12a5a3437829d7361fdda16edbb36bfc87ab0df925bea9b12e199eb364a5190c0ed76dc96de76404e7ebb68c7dd9bea8436de0c66d5b1aeda3d8281c61f990625b1cf35ef8e3b58c4e3d411ef4c1a8f438d7e6ca42ccdcf32192c0f3b8a46bbca5a545462792ddf5eda35b7c460c4d7c7e9b5ded1e9aad5af227906df551b33779a0c0e8f829bec671c5b5ace8b76fb7696a3cc6685a379beca304e2dc3d1a6fd2e7ea97491d80af35e52d12b5e3a61850ae39b9f6dd91f)
(br 196
(pk 9 22 0x17fa4d29b5fb0d7e0f1eb6e5bb764225d3b0cddb1336bc6a9bca1980906c5a6a46ff788967635678c72886e4723325a046b0fff211eb7e7fd38efac1fef3acc55cff35cd787e503cf56bb135ecccffb2fcf59b3eff472ca43364bf0f7e99b5ee6eef167d86c07b31ea9cc62185cddedf5f85f71bbbf497d81cfc81e0dd48d8d6ad9bda3b1e97f0e7e90d271ef2b7c7ccaae7f89b280e1edba6dfa1aed2342f277c58d49c7a876f8d629129da26cd4ecf650b690fbaca72342efd0ef30fe043c1a0142218767b34afed94150e3716e1490c9696e040fbcbccd51ebc43a0f6b01f7cd91c61f4e3586ff63c0765210d5fa9616c512cfea71db5881f7c66dff124e1b1d9fa7aa9e0cdf214fd3185a480852622187dd842eac876faf20377b5edbb3c3eca25b1fc94e576343eeb0b655f90b563f999d59)
(pk 9 26 0x1fff87c11bfdf912e6dad0cae20fc674d894b7d87f6252df7e51c6b3adb9f97181e63bf97e623afcc4b32fc8519aa8c30d59bed36924c926cdf8b154c43edf4937eff3c1effbf4e70d1caa5e6023afc964374dbc66b1da4afc1eae0fe5bbdb6e874148ebf491d8bb10c3e9b0bca35a8c39dac3fd1ff808d46b165183e1c769ad7f53bad9eca7b43a8c756e21834a7a7079aa19bbc5b706d7958e7f234075b87f3a1ffad121fd1c471fded015b45bc38e36bfd01c250f04f668c3fc181eb6946f911a8e3f59a97438863e7dac9ac2cfdcfdf01ec32342f21e7fff3fe8cff3487b64ed54141b8c7a3584ced12eae67c895be1fb7077ff1208d0ffcb231db4adcff353b8f87ba32187feb1de0e35aab2da1d0f2d23d93cfea78b86a31e8dc21a2564fa8103f8d46821ec91a8979afc2935a973e40f5b77c4a4aec7ec703d4fb7186eee307d27aff40f9044c0f7193758e03c0a017ff3ddedf75908b0ec3f98dc51afe897690b75829ef1daef8303ec751bf3367e43f7f9682338c469fd638c31608f3c723ed919a527980fe59417a4a333bf3f4341a838ebf20fd1b29121f2b97dde26cf0b1287802e7a247adb8d5d6f37ed8f2d3f23afdbfb18f6bb764b)))))
(br 145
(br 164
(pk 8 36 0x38ea37aa14cb9754f97d54b9aaf34151a30c7ced4b4f6a76c874e38461f29e3c76423a057eeaf138f7a137d51b2dbb097c76329c30f1d35c325a0a161f52e42ea05e75cc768d902e38a7ecca7a1d10ea746815eb2dbb51997048f550a5d5634c611986f352efbcf21da4aacb6ec7a6358d8a61a8d2d3ea9de2d971896948e3b3c09f406bd3b4e485957e3d31eac690b15deacb179081eb0047dd5a376e31d8e6cb6ed58afc75ebec07478fb09f5464263df)
(pk 8 35 0x7d7fb0a6f4b412f696e71ab5c318796d58179b1ac8c7a65dae54d187561eecd5fd430d97067e97f3faf3245beec74733d664bf8719fc0ab4b697fc8c733d5f5798e929cf04272ffeea91ccf50216a32a3d63e8eb251a5fd1fde12c0b18923aebbf42dfecb6ad467e90a029ce34e11d06e6efe46929789ea3fbad1c17bc4c6a35f41ccb03b59c747b09864204e166bdf3e4dd8f87f09e11fe4f3cd73530c574b3900f1fa4e9e5008b23e4813ff02c6b2a3c2dbb3b01c751c8fbd005ea0735f763abd3947b6e99f68254b6f9ace4f534e1ef0ec6bff0cf59a4763e7747a1195a78c24fa60fcb2013af32385bbd1e478f84fac7203c7e9fd26c0cc4f58fea31d5ea4805869e65c8f7f37d1eff6387))
(br 151
(br 167
(pk 8 27 0x3463a5b25759c3c97ffcf6b7734ed19f4c56f5cde4dff50216c8c76999cca90cb4a58ebff69726992c68cef41ba4df87f56bbe104d84bee3954eeed064595dbffe1ba487f155b0efcdde3453f49d17e2c7c573919c4d31dbe1a7f89add8cbeaadc9b31d6aa34d9ce17d66aef61c62bd071bbbf317795c4a0b55394c77d44c2466b0706a6e64c6ab4eb01439cc2dab799da75d8e0b69018f8f9c20fef8cc3f7a6350ec31bf7f327fa63b480ac72da87148c584e3697f99716fbb53a3498e0fef9374e25d963)
(pk 9 41 0x6f98d51b0a5a638e6642c7262df0b1f07dab30bb42dc307e63bfc1eb171f7c1f696ad46033b4be618995cd438f56c6be7a60f8d5a4237a7bed59fc1482da0f5925deff690b1fdd74f8707f647984ffc55c2a792cd77513c8d3fe0d4c753cea48c4bd89c191fd5cff4dff543b4957cd2fddd82dffd70e1eb36c813ccea094715cc30b215fbbcbf1f07e649bfac8ed60130dc73ab237d41f965af2fbec344792739aad73ae63a657aa95aa9f0e4b2ff56267b1af628499fd179dac220ab7ff17e3e356acf6b517badfefd1677ec9d1098838eece0de2a71851a2671a0a769a47ce3d3ce3f586a7466354495c092674fac7533a787b03a73ac4dde735e88dc238dda7f92dfa0489e9332bef8c5a5847c090ed5b8e43f5b5cae7a5fa532715c9653c52726171f4a65bed5b65fef1013363))
(br 181
(br 118
(pk 8 24 0xb69dd9875d1ebd74c1a3b0e7dbab5d5ad58f4371506ff27f4034b1c9ab7c0b4fce8d47f776f9caf2adc5075f7270a5796f9cbafc4439d071aa3b96069d55adf5e58c071d7d2481a75acdf359f66442d0d8534cfd8f3917fee1b49d94067ee93f434318b4b2f3f610e2ea1894735e474961953a5ad9319078e3da7eddbbbac6acb1fcddccb7cfabc996d6cce38c5989466e420e97d80d3f43863a465d6cb6508c7b74a9e3c65eb0d05bac63a59473479de491f34d1a129fac24b06de4fa768e68749cbceb9279a6743c0f4925a64e594ca32759cc2c36497f5becb7e50eca431e23dfa19d2fa05)
(br 115
(pk 8 24 0x3e94bedcea1e29ec50fbc95adbdfce31e8cba9ed5039fcff4157f3b5abdd9379cde63ec48fab0de6d596e71997186296ec61f77c81e20c3cea3b694158665de6ddb58ad4c85a9e7f4daa40e719f2d5bcc7a1429abc33087f99fc9055e54f633ea12dd5b738f755bb5490b2dab1d938cbb2c361d4f4cbaa5793580c149510b53c3c0e399353f219381b7d1f7f3d613792d86db87ab47af13ab8605327fd0aac3991cc1bdf15a6ad6e1e55414741b31b860281eea149fa0f9388fdd556b2c75e2f37d52fbfdc3073da993f8ebbb03d1e75c9ce6771cd970e6a79aadb98dc73a9540fdd506cfd9979ef875bb1fff28d)
(br 110
(pk 7 23 0x26133effa240e3a84e2ac2724064da783cc60743c7b56ad7e443cd0155b1203624d353924a1c7748e36b269361d9639eb9ffbb16e49871ab2d4e02a3c343ecd5fe6c33b56fcab5242d0e7d29dbb0fca0290f57663017fd7f1aa9e968729a3513ff939640f698f713967166b4da4af4fb5221ff46a7d5fd1277723e8b6bb76dbcc9bb4ca1)
(br 94
(pk 8 23 0x6ed545bfdaecb079f4069962beddc1739a070dc723b4c95c569969a59d904a8afe1ba3c232fa69885399a2590e1efd1797df503e3c762c6a4cbfa1c7fc79c87b5caa76b764b3ed4859fd7e40e5fe3c6b7d5498d0e039223e1c960df2c348f1785a0e6c927216844d49c1ad718d3c4b876ec2c5e17aaf1c0743cc9ff9607a4a1dbe990b7e63c5fc1e877e5bffe92ed03df487283df75ffc5e6b5390f961bb755c37799554eabd38643fec7996ca1a9265a9efd49624ddd8d62cff4d4b4d8c50e9)
(br 214
(pk 9 26 0x316ed3f1a86e632bb2c3565ffb6e49caffa6ddcb5e43f730cc9967d421371d5239ab5ddaf09b6e57874b18465b201e1cfbc72a2dbb5f949961690ec798d4ebe658ae73549f27deadf92669edb9976fa6c7dee5f56cb44fff45b7cdf877ebf2ad79e10ee5835b75e9faf39916e756f92d4f9a617d58c879b1640a039273afa03aa4fcc392da1a6bcffc8f30e5398750ebe12e1cc7df3ce98e81d2d78b6596a738d4f3f91e160d35fb91f3612ab80a543ff059ccd2e42b92b2d9ea7a59375e47e509672ad0ee8510b2d52e119f7bef319caebe44a6cdbbfc95321186e478b656b953bb1cc1a4b2b9b6ea5d5a698919ccbb7cee9b57094e6a8549c2ca88467185cc11afa13cd261e3fddf08ee574b0e86a9dbb24ec6bd3eac8e74309b7c1e42c27d39984736dce321654873fa6d3f5e98da188233e93f45925a5842fbfc632ac83c89c27724e96352f93105c2ea2586b5ca947b2e916d630246e4261dd9840987cb3099f277d03e6c0f53dbe138978a4e092bb2d36d79d4fbfa4db48b1d47f6ec0e9385a1f4303ef48f07913fe42ca778b3e9ccfca24fa0f09c7a6c2e6771)
(pk 9 28 0xbca9ea71324a9bd790b08c3dca1421c97eccba9f5a38f796fbc4740ecb354cbaa14aadf23d415e656d2e2abede62a8237c87bbd12dc44b9f4aad057181fb252f7f01eaad5a568270e8b78770dbb777c88704f378240e07cc83609532167fcb1e83f92cb73a32e32e7f25cc3372dd2d542a971cc3dc67fbf5f4bc876b4325bbeab8edf6a80f7d5542b863af1fd2ab2161a7bcc99d929f7f5b49be5aa77ea9e07fb7d51e9f41b6cb6e4b66419fc729e4c139d43c0e3d775429977c99f965684a0abf9b34b85bbcaaca082db24a7f1c48d4b9c6544aad4ecb33efe82804f05d93f8ed2bf8dde25cd3125732dccb859f54bb6e2f3f67cd68db997cf1af1d0553db2bf93dcc03e1de2073ef1cd5497e5ed0d571825bfba6bc9f55c61624609c6af89c73554e71a0a732fe87695e50565a5bbb32df40e3d6c9be98e7d4b5b217327f03d2d8914847e5a1c48c3b47e15395cd6439e995c90937485e2ce33f8973ecd8a7bc9c6591d2dd36c671dbe3b27))))))
(br 164
(pk 0 0 0x0)
(br 222
(pk 0 0 0x0)
(br 172
(br 119
(pk 8 28 0x5eba64fbdd8851da1e10b96927d1f42714ed23e72ca76a499753db725449ddeced4d2da257da7e8f519f41efd1f14153d0532e7456b1ab1c7f331f35fbcd57fafc6672dbaced7ee828ed2826b8788e658f8a4779f54fdf8fed1db367788cca4c8799c6464947cf553ea12d4930cf3a3eee65cd20fef1dbc703cce4c7264ccd8ddfb57a0f4c83f0579a26487fa7c3932ddb48facd8d6dc4c3d8f23d32f304b2878edbf377fff91aa9b4cb5d942ce4504b6908fe391194fdccaa84e3389227ec8f9fb8e27b207ac75f)
(br 118
(pk 7 25 0x3171d24d50491ceb8a3d3b4b3e2b32a214a4b2aef7e9351f7677eb448c4d4b1ddfec624a7d3f4ed3ed38edd735d8ae49f86ac798b312bf748cd950c98b4b3f28ed3931bcfd9fc7869dd1e7d0b420b238d52c62b329c5b563158cc9f474cb3ea38d7f77db3c32729a6920f6baa5da3307b5cb2ddb4becfa1794dda13152d37)
(br 230
(pk 8 31 0x1bbdd5376cb7ea8d7a38df4e432a72fcc3165fe51f435fed24cb4a5878d0fbf791ebd267da7b6a0b2d46fd7f8d4e387376cb4251af57e0d41a9d958d3db32758498c7a4287fa9decb6a9bb7fbf4fa3d31d48960f71f5c858aa58ae9bc4e46a6a8bc320d6ec96cac6823bf38de65f0ce66353ea9d7aa79fcdd8d5665c0f4cf58673e92ffc3d3ec14cbaed29bfc9ed6ba386474f135a97df652f963af1d861299cd8e39aa1655756348edd95cbe66051869965836ff8911cc3d703ea477b0ff241df853d86cdae0d0b01536ff5fd73d9)
(pk 8 24 0xc344b5e11bec4a5512388fb2ca807c7965869971d09daf0488de3aa25d95551cee207f8c23aa23aa9a63e82237b7112ecf2f19372bbb41cbfd1e3f87f59974152d238d5b23b132dd91e483d863e929544db89487c380f4d92952e8291cfe6ef64921a7fabbb494128463aa17319d4bb714399778cb1d5175becfe4c0f4156392954af82532e0d9c6a5d05759fc8fdc2b98a3f652d6dd24d058d318f5bb58ed73b50e4a413de0bd3eb73719fd4ba6c3de66eeb49498656d3c1b04a5a897791f3c65ceaa7494398bc6619c758e78beb764a4e30f2caf4545dffcae3b3a98b6e9b47bb4e43ba525b28e3768f7e4dccbbcff893fc6712bfeb0cf768430f8e96647aff9))))
(br 159
(pk 6 13 0x46baec9fc6a8a5e20e1d1f6ecb70e6311f777d5679e80f0e0b617b44a4e9995d9fde3f483271ecaf1b085b3d7e67360ff58747f6b)
(br 161
(pk 7 24 0xc303d9a34740a6b04c1bfa3ac20e031cf78660ec25e3f51a9b779da926b5aaec72b8cfac3b4906b08fe5b86e290aa05bf19a10cc1dde571da4afcc7342afe909d61ec20377e7937c478399a6fe90e4607954587f758e9986c25398c24c84cfb8cb84eaeb0bd735c8ffd1f)
(pk 9 30 0x4d63c7fe8bd957796e3a771d4de7f0999c91ca591eaa31d7b7637cabfb8426ae25c72778fcf07f662cfc92cc79498e9bcc6fab7c347e93f187525faa7a9706af21b99c30ce3c78979563929a78fe0d148cf6216c24b7765753c733b5b8897377e33bfeb566b2adf862cc5e25feb3d85b76ec1a493a9fb5e76b231ccaa575fc49249bc7019ceca251c31d0392c4aa3629a9fa0ced66635ab7e47534ce75a895de4bddbec31bf0d26e123c1bfa0b118f83fc7b14c625de3396bc06576adde61afccc2e6ceea33f2df576ca72074d26f7210784bfcba607799097caad7627382367e1469863c5561bf4d9da6b13498365e435aec23b1e957f4ee0f6793413fca340696553f21a2fdf91ffa25a975b4266a769af730376ad2ceaae0a77674c4b3981caa7273b0896aefd154ae1e61497684b62d75692939d36573b43bc3946b6fa6bf6fcdf8f3f80f25c916234849617de77014e70790bf2fd5f9c38f12dc70d656ec7e1c9223ce5943c9bf21f1dafc6dd1a877e5c30f96d0a407fe90f5a82ee6ca33beab10b06daedda5a3521eb))))))))))
(br 194
(br 172
(br 110
(pk 6 19 0x38e32bf210ce2ccceffe1301cb18f98058c93a433d48c7bb2cf0ea308b767a2900f753fb59966a3347053f9)
(br 102
(pk 9 26 0x44c61dd25f6e6a90681e70ec8744f4b4de61621678edd4630f7e582138dabd94713ded7d50ea3133da75d49b2585bf37a1efe9ac1c56e3a27b76c50f7704596b69aa623d11c7a4273aa5dc1e3b587ebbb2debea3373db89676b58988f6153fb41e7453e49ac8efcab98e22dbb23a02bb8997db7831730e353d3f2f8d4ed7e487bca95b8ea43249c6850ca93d015dc08b74794f2df0b6e029a5ac8e267f00764e313c4596c6836f33581efcf78fc9ea3bb97cd56dc744e5a1e88acdc1e020796ff5282308d522d4492c6b7bcd52045481fc996f30f37706278cb02b5311325996678717eed479e8c21b1113dd379b1aaec23438d7f4ddb9c49010783433b9f97351fa92509dd2d5259e1df9bd0ce27462df1e92769541192cc58a5fc2d24d0781f0e942f78dda0f09b3fa5e8785924e5955cc05cf77aa546bf7997a1b3629)
(br 46
(pk 7 18 0x16bf662d9c2fcb2cce3cc6cd7e908349612b97d23be3c754841afd2585cddb7bafc7e63dfaae097bb6583671b19aafd13d0e3b4ea8c335bb5984504eaba9f9ef2212b17ea8ce5f64d9768a0afd34cae3aa2b9db6f35b6eedbc70b)
(br 206
(pk 8 22 0xfcf78efe3bf4eaaa339bb692dd8d057fa0dfa6aec9247a72e7506ff7ef1c8f3fddaddfe4dd87bed870edfccb49416596cd2d252a9f95715e1f733850cf6f7849f925b2dfa3889629ee38e3bfc889d5dd4672d2cb77bf4961677cdcf021aa85aff76538c724e87a679da74979e43be23b7fdfa1dcb088ec19f9ee77d1e131a7f3f266a93176d188869fbd3546cf7732d2d0e3f9a4514d1c5de4835fbb711f6f6adc36354e22576ed2d6e63f9d5c73177692119b4aa484c5bb256b)
(pk 9 27 0x1e5be9e2673e5b9c304bcb825a5c339721e5ba62796e2a846757194f659d4b76bccd35cdd8a3399e012576879fe3572c361df116e1d8ebb77612864aa85f300af68fecad07bb6ac73411286bd719970ed0aa851c6ea82b58253a6b04af5856bddc8f359d5257b9ec27da598fe472bd799acccae32af5845cc4ddc4a42352ddb9865f9428617e31dbb71d10caafc83496042ceae9bc4d05b720ff4fca1f76615f98bfa2889ed5b6f2476cd1cfd1804bf7e99d477a5b84df5392fbc5cb96d17cced0d91b5e19e68fb67837eabf646ed17eedf1bcc02017681a75b7870f04a4b26e855bdc30f519cbb34d9961b6ede7ed33e9e34c3b594e76b42b763a4de121da78756e01a31dbb7798279e67aab8cd6710943719555d511c63554f246354e35fade3b4358d1c73563b29852cb7b30f3512187e81e5dd4bd1dc0a6143cbe181e7d40f9ba64dfe238e8c556b732cf1ff06eec0f2789662e9bfc4f789dbf90e18799c6581768d5b3774de249dd9ce9b51bf30e29)))))
(br 164
(pk 9 30 0x1846a6b8d5756e6fd3496ef53675659ce28307bf22ac9021a9d1e8e7e1d4e7796ff60ecb265732f568283c2daf3146bde25fe408b27b494a201a318dcf84be62780e67cc6744b0a61c25095eca7096e6d7afc2d46c6ba62783ce5e6f5137fc96d7b2bf524842d7e5519f4f84f5d70a2492b4e6a947bf2fd0253c1987bc4f008784354b971ccef3a67dc6617a9df0f751a2ceef496b886d38a44166ce3a230151eef2b8e5c28b1b5633e0446142ab8a3427fd8ae70e1208d0e63bd146f25e39a4051e44abbe088437e81d5201c9652102fcdd573015c77db5e7f906df7e44aa9ba2ed9e12f1caac2a480e0500fdb3c8eab5ddb4989e2e81355f62781dc71131878247b4f0a20d38dda3bc0b56dfdb87a0947a8b2bb8ed7b0aea3d79733d510eb7406a96bd94ae5b4e2875733302b1d8d01b03be1d40a1dbea73a4195ca75d1e8363b49253b4a243b42913f3b7154552df0ac701bf28753daf71cd9df028cfaab7c892cf91e10b5f067aa6980ab39a9fb3f27ed7ab9cba14319905cdc08062e61aadc02aa26eff20feb)
(br 192
(pk 6 28 0x2350e6ac383d85f54b408af5cced78c03ded976d2fc8de094d32ed8e0d95a285167d72190ed9475716ddb99f65b55a7f0e93cf938dd6cb)
(pk 9 30 0x2d0ad704b36d79fc9bde6b26e1de3678e3eb92cd663538fe431de6207c51aa35ab1c756f0c0efd4de7e4fe1dd701fc4f1023d6e8436b8360266b1c88f1aed37eac473f7c47a2912c75e36e2c56bcea6602bad6113599b563a7ab18f5772ab00dda78f53103955d384a9bd6aca16edaba03b2234bdd72584ac612d6b649bf8ec52dcea6b1ea4b06d1c8706c7f3a8ea4ac770d4ffa7e8467ebd4c6bf1fc97745f8333289d30e91217b563a9ccf492899fab2a267c19999ef57e4a70271d1ad906c0e3faebe5b7009c513f8120d027f74fecb7038075c256b3188851ae2eda0f3740fe8dd27b2dd7a07358896d12a498dea4dd58baaedbb22dc50a2358d76d0a5b2f16780c51038e826b456a34294b4b6a6f0a143fd716ac0eedac5b70a202cf0398cbab55fb4ac7068598c791fdb414709287fbd6ac3add776799f030290fc738e22f14398d3781db75d6c91af90fdf26fac130994f0276aa2814333c2e6aad96b878a098d7a4680756e3bbcef2191dc60787f53af5d635359d5ab10d63b8ddeae64711cb1c74de614690ef96ad4e660f38e473a9af841ec61d789996d3188c11dd21cfe6a8f5b702df28f6bdf7e5d64f))))
(br 172
(br 152
(pk 9 28 0x549885b4bc4aa669bfaca4b26fe3908fbd33f5edae7ea4de91ea7693eb5c853486768104bfc30e3c655558ffeee3b69d7404ebfd009f6cf49a72c53c8b9b8e095d620c8b2ff5c6249d714906bf358eb2d63de8b77e9258825b74da7efb9a4b0f198920ffb53c9d05cf6e53cb1178a567ab3fe9cb2421480b5c96bdfc9b9bea85a3d8d7f92d9605273ed5020643ce80a391292869b9956f39331df18767e12aa7ec27d1807f4bd5dee092dcb7aeedd85c235989375bd6e149c6fa964facc4f5d438954e13f08f6bf385d6fb71f5c0dafde2e996537ae8948e8751bdaa713dafab23ccd9794d5b5f48f1c37a354cde36156f6bdd365788e8edc21265a13b9dc5b49367e9677259a63c08f83e0f29bfaf694e7d7d87d34c6ead0e33935fa74046aefef44a1e2deab85ae0fa59a474516521186cc629631f68ed33e58bf7690b4894cdfa1b154c4875ea896f333f404034e7698a940f663b7a601f132ebb0c6202d26736e12ebe114b87eac2a2c378b0be8e3a30861b1506a7fd95d9)
(br 212
(br 153
(pk 7 27 0xa7a7755292cb6beac6965ab04826091799c08e9df8e4c9a9bb1f12ef4eeed069bbbf39037a4031e8300b3295b75bcbe2df295e8989432f78c992f8b9825bb5d6906b58c48575ed65695fb5d0e4753a3fac2547afd85e30fa9da432420d7774d75f4dd8ebacd5adc96dbbc6c2d9ff)
(pk 9 31 0x9b7a7698966ffa3b61c87d765a6ccccbdb876d389986a91d6ddf51ad3cb644a2953776b08171c4f0494a3a35f1dd6c46bf18c4edba310edd75ade2799c02265aff5fe4b610a5f5049de9ca7e5c14f8c4f1b847b59c6e3824fda925bfcb2e5df50a5b20789c5ed39b3cb83384b253da90a69c94e7b6dfbac72fdda53cb5b2375196658277e86bfd65a6e8c0a95ae3a1d5dbb1aeda27b9f83009061c72e9c94b8e66e9825e2a54394fae27fb4a7359b333bb29cf1569741753f7760a34fae56f4c089ed5883d956de8d470835ed317d5dc850ccd376e6dc173719d29ce9b5acdd639cfb1bd617a960dba731ce5d6cad2161489ebf3ab1a8f870cede6a308153b65db24b723838d4ad6044adbb56c6a9c1b4dee9834f62796e019936fed7f8ea8d96fa264b7bab54d378dc701430e64fb244dbab7a954e30e492ccd94949fb9654cbc284bd6190a4e304aa4c47653ebc6354a28d3a64fa39cb7cb29d092cc5664fd1c62e4bdeb094ccb75f82d37259cb2a42a5315f5ac4c9ce86c6fd7f7186eeb78e98bace3adce30a5856bcd419a6eb753a69af58405ae619de641aed1f))
(br 230
(pk 9 27 0x28c5f1555aa5ef43c841b6974c1a69f3258d44b1f04fa34c72dc7107ed444b67960347c1ffaa506493c34da8c3a8269bd9cb7b6f5a8bcc1f060fcd552d381f3530d3b13b698da310d4e42f6e280f752f59ab54e3552b87f91eda37e776ff2388712ded7eade69074e43a4cc96ffc94fbb1d51cdd858344abd0f843cb768d9925dfcb49c8985b2cbe49fb0874665879f63e21da1dd6583ce5462185f7c21d43cf6bb7ff5c2dd96bf32f4878cc7c93c307f8ea707e0dbf20d52bfdf43b75c7dcb5285b150670ff4cc964c747a9433e906b299bac099bc9627952efd0b3db321e1da9a43a303f46556876c83dc7ed06d379691f9af4f3d45d30e3c378824e33ea92317a0ccbc552e4b1f7f4cc2c66e1faeb7da34de091e37587be7c3304785dafd9b28d1ecb497d5941a4298e66094d9a9ae7699a6d37b146a21a8ce8223c36d44aed2fcbda35541494deeb1dffdf47685a8fea3eab13acc843a5184799b32c2d505e6ad09a71360d99bbbb4a7ad7e83467964954a68ed0ea36938c86ebdd81)
(br 181
(pk 0 0 0x0)
(br 209
(pk 7 23 0xf39642a54796d28e65f56acfae19b7faa6a37a70da8bcd34964736f8a7d6587de34b94a7d7512307b862f2591de363a8dddd3629d42378db8ade61b2c3ecc52b5ccdab6e2f1986b7b8ef151edffc51cceec5bf5e1c67)
(br 202
(pk 6 19 0x13525f9652a9316ece3798e392b1af168538de6aea36bc7d53a0de60dccab887d851a899a1ae87d9e57e615536ffe577dbb4fb5f)
(br 236
(pk 7 22 0x2f47cbd53bcc3c75ae9543ca74c8fbcf4323d8e773519c1f76b76a7692aa94236dc76e791ec71375bfc96dd9865f19c5cc7556f2da871463e3b5f9754d13f093dbb6a95f97fb4107df5367f99caa119d)
(pk 9 31 0xcd6e5e8fadc3d7fc76b13cb29925b0b6270711fa829b13c8865ee59c7d75d6ecd7a707ce37df997c6b4ca6dd6faafc89e21c18d587a9c0f7596ec29b3378ef5e6e6e16ecb78a64977a71d32289092df9336b1f0917c4cf1d5dbeab1a0bd5954ae3b8fcd3cf432fa9dac5ba975c173bb8a3a82dfad6e9bcdab6bbfd966a38ed0dab6b78c17a154e1aebaa146b0daebcc9432a2fbae23ec7c234cb3d06a718b089552572f63c1fba4cd3c87aa097b960d356a54ceed94e3ff8866ec0fc2ff10f5dda6791edd9f96ba82219f648bf0f83485a5d6bbf94d07e78ecd34e36ad6e6a8eddd9d310fe425acdd8b0e2b235979352cad26ea3fa3f63e9cfd13f089bdaf2c753290e3e2a83fdf7683c26b17bcc1aa538ffaff65eb9243e19fe59675fafa8e1c716ffa3ed7617d45bdebfda08d75b8ebfce2752c7a790edb1cfa33bd2784f0eadea140793cd7066b8eeec431c76125a9df53eaa147de733460ebc56e596513d4ad7258d73214fc286c2e9a658add52fe52d72a23af2e6784848f5176d0974e28e58ff1469c9666faa6cde2af8cd0eebccff4dea94d79b14be28b2d9496662e61e8719a649747b7))))))))
(br 188
(br 202
(br 118
(pk 5 17 0x239910cf6d701768954f01474ae6c33e41186d8565447dfb492cc4f6b559c3c8eb5c0dc7)
(br 38
(pk 6 14 0xd704bcde2c6bdad5f95f96e5fcc81f9f674b73ec345bfe496bd81e0d59dfe3b4f4c6fc4dc4a4ba7d28a32ff5e94127ebee640fc2417f2fa1da23ba2944c435711ccc5af30d740bb7)
(pk 9 24 0x10c741b08cfcb330ca7fb1cc023a160a3337e5f8c6c1a9cd571c7a431d2dcbfb3fe8fd3a1a4ca58b7ba78bd8253aba61fe47e815fe2616b3954f925ab89da61ede94a55732aba601496a46fcba6bd6bc3cbf4cc965bc344a30dbabb7329399b7facc8ca47bd7b085a3d7ae98277e8bc17e2f35d0229cea05017c8d54cbd4fba78d54cf1c3c7b3e8d5504f510c2b90cb71d3125b231ea074a30d7e174f1f76e079797437ae02a8d9196ed7190672afaaf4027304804f43aaa317a83403f6e3242f11ead45ec266fa06bb45bdda435733292dc12dbcd1da07cd3d48342619c7920792805db887327886a04fd9903e9ec24b3d461e96bfd989c6abf45b80361896cefd53c5be96fcf50955103648781b747d21937cc3a5e1d40a39e34b38cff4f403f906c2e8176e57036fc4cb78e88cc68b10c1b30e648de1da0532baa79f2128d502a72efe4bbae76d287a6aa64e392933f97d1862506b2a162639edc0181537046aa4b5c72aab882473615b726f5cc0143c26ea5cb7bf06e65463a0b5fbffea94a4314a234b54103dea35412fc836fd414fa7cb6e3d14532f3021376dd7b7e79)))
(br 196
(br 118
(pk 7 20 0x4273b425394d0970a6f1f7a67db92529eb20976d4d4b5fb86390d12d4fb1cb1c59da29eca6948405aefb10c1ac52c9f697afeeb7b0a265d33d496bf0b656902b5e19bb0ab7e78ed9a66554307ad37da65956bbc6c6f3b5af03)
(br 96
(pk 7 21 0x1d4b3d9f24cf8b5c8e66bf4786ec7f2750559cf97fb5e0d1cbd4ae8f87184991d1fc31d3997d1e8f5faa9e1d267c54f47834cc084b26835fbfccca2b1c3890fc3068120427ae166bd8e1e6bcd7b378bfd504b220b32966b83dec044311f09d63d3c4b33fc50675216bcc57e66027426cf65552768ba5)
(br 152
(pk 6 15 0x3b4c38713c7690c7a10c09f43c3d86d739c96414944b7a896b2424c7bf1f2c6bfdae071e91d0a18ed174a03c516b6347acf8abcbac7)
(br 84
(pk 5 15 0x9eae9a8f311d9d12e94ff52df94ab249870f48f21811c9f26a30dda3dd8e5bf3daf)
(br 76
(pk 8 18 0x9933e0f52a1ce9c8e9a0c39ed5c43765278c864cdc046b6c4ecf8aa1e571fad9b857f1df9e363465212468536f4b41eedbd332939f21c08bcf199389c3c73f34a20f06ac74d368574c5e554b0cdc61bd412b9f1b91efd4d0383ce5ce5d8619babb19cae0cdede74a57b186370d5eabfb3709b4a3cc34d3d499bbf415fe7887ca52a650e4da4f50e7fe0f5f8b6b7157f1d730c3213aa8372b2a7a9ca6ebced)
(pk 9 34 0x1d98afcaf09c9a60d038bc6a4a1842bfc9a66a43fe9085afd09cccea0f33ef9b780b575198b4b869bdf2d743b9768511bc59babe37ac7130b9bf2c2f37051338121e21beb3ca28630a84e0f571d94ac442afc2daeb1c62711bc5280be57ec3679266e056e207a94db5240eb3b0d8d3fc347a6b7e8bcffbf10c16f533ab8b0b4999ca2860d55c0ab1c4c0284c970a0a21efbe302181c17e31a99ede6219d8615494a278f0a8f9904a8707ad55d7ec21666625517a3c3590ced58ecafab9b83cf51ebe49eca87fdbc1e76b0965cdfa088deb5266ed2aa32aa9da262e625015856557e6272168f6e28a1e781d376ff928ce12a6c2739bc50c83ca7d2cb710b2131571559b2acfd78570bd2c0e17febfccc7602ad51ebdb7b9bb2a73eb1c5a6ae2f015a8986ca59c435bac72518785297f21d8c496ae6616bf47b0afccc9a8e792a8afb88250cf25955c57bf330ce2d95617c6095671a90aba95f9651d954551662b1ccf5e7fe7d73))))))
(br 173
(pk 9 25 0x3c4371a46ae67d84625773cce734e190c61b1039f674b7af837a526866ebff662d0ae181c8ec6bc42de6694ca5eaff0b3e430efc8ffd0e6c4b7ff8c3f19f7dce6ee4a7bb43c73e7e4467c91de6a5f286aac8f03c58d23691d06fdb4433fe954f79e78b3aab3d6e896fd69210084b284f09337e618f23ef4ca40c430138ebc4f9315523e94ca5da2abbb50c2643d8bfcb52181d4a6b0176f3b6d4355673e742372974c6ee5c9bcea8370330de57a685a7932fcbc6baa553c760a051e3fb0391f5cc1e04e119ea23cc2f5fb08cc337bf2278eff7d32940a6524303a343af30138139994bb57a70c5f2608ee89685f544beefd03784ee2c3d79c79fad62341e656d26409ff2dc0409cd67c8bb01bfd3a3ffb6879fef535dfe8f35cd232dffac69320e4dec6bf4243746ae88fc324a208c027cb0c0e6b3b4bc8181ae701cf5357c5248f3a4275733ecea824edee3cd051d9903d28f8a56183f0fb867aa4ae81f954f21098b07d884f09875c3b5af11bb8986d79799dc4caaff26eca9a17c6bac27c8c359c9a375d7f87c9bb5f6f46d71)
(br 185
(pk 0 0 0x0)
(br 28
(pk 8 23 0x1f91d2ff29a5de6fa9378149008b70cf50a2d64272a9d3b6b1b4f187b73e43cdb9ecf97fbf5639ea3aa78a2d7f13f486bc8363d4eda7704ef3635e31306cc93e3e3d86fb03b5c7af71eb740f33dc4430693216a736f520276fe9fac461ff8233b7c6b1c35a6446fb55329f33bde43e6de1b1874b861b29b78edf18cea524ca55575f694773b694f93efcca5a7213d53584ca5894a05328696fba3134288f5c0608ce8f80b021ebd3d5504b73ed9491eb70b199a8b7a822dc98a276d0277d5e84c873225d3c2197e652bb335d8cea54f3bafdd23789eaca4cc5103bf56f4a30f6e6ddf28d)
(br 214
(pk 8 26 0x35e944308603fa4b3d4126bbf26dc9e10fccc6a5bd3039db4710f9db56d3a5f94420b4a763c21b6e03fa3b69d03ba6f333f840d26faec243b69d33aed4efb32144d0ab6f2e7fa9de6e992c0e7ab5df67d1441352267292def43b3401443991d39cdea73f6956389ee5d790387cdb8a2a5ee30945e617ae0340b5ce6eda77b3708cb752e5b57a4b5d33e813a972dc237e4b5315b4662d340e6df0bf57b320143e570740b32d75e4cf81d525df1a9708c25d7af6de419998bfdc352e3ae5d85ae4ca3c76b98a29a1451f31c3aca446bd035c35b4fb39df937a94b717b86fca9c4f1cc237c85e01d0b4f00d9bc0846bf2dc576751e574dedb92e654f092f532f50f)
(br 40
(pk 8 22 0xf36604e335f846f1697f805db879ae430eac8c668fc9d07a9c3536642d4f3d9f2ff038869647a654f539d443fd16e0f7a8990f399fe7fedc96772bbfb08caea7fd289afcb9337a1e3fedd52bb53cb43df93ccf3ffa5329bd3ed7434f90236ed0a1d5bd2804ed5020139824963d41e1d11859f40efd0199076bb21994becb7289337a7dd3dac8f0742f1aeda8f7dbc5e62121afc0f32079cc0d3e7f5cb9e37a4f)
(pk 9 29 0x4161d5619951e237864c412aa16f4a99bf1ea4db8934e9701878f410f89499350ed78beb4a097e54e6bc1ee50a09132da1f52f321d03a1453df461a9f4a7c894f607812891c1af99bc9f4eda52659f264bc01d2a9df50484a7d99f18c304aa94a4b0212e14d23cd7fe1ed4f020778b1a53caad71317835a5fa9ad65aa9e269652adc1fc247af2fd990f01edb58de36d6b0d40bfd796e20e2fa8f079ce9900b36e2fd6534a7e836c6a3c3e7697d3585feb36ffb29778d4f038e9f26bbadb866d2bf47b86ca6b9d310b375537a9e6b23fc57afd069f2043c6b2181e650edd4798e8523c589afdf667c4300fc613d5cfb5fb0ddc04f4e07deaf332539b688dec28a725133e41e5b4ea7a0846bf6bd4f0b7d803a7beadb89446f0270b615af1d54cb0c4b63f71186b20eabb394dd5054e4b0df42af9eaff214330cea7c9cb9a9f29329538ebfcc33a8272cdd5c4cfad4b5f6f0f411358e11813f8c07dbdb8bec4a5753d75f4259d5e5ca793aacdef34a78d74a5eeb50b10c4f19f3a5e75ea79f23e05))))))))
(br 167
(br 200
(pk 5 19 0x19cb448cc4056104beb4f2073aacdd74135a650e3ad7a9ea5)
(br 48
(pk 7 27 0x14acc5f2d8f4d616b92c1a624b7c64b50a1841cf098cdc032824db9f155df8c3a5c1666c5615ab0a738944c516517989cf8c3a5c96cf551f57c389d55875cc2f62b09889bf2faa9e19ba9778c4a9b46850765d652a3c7dae2d93b535855cde304d8e61313981ac567b286ae2399ad34337155d73136c99fa15e6a5ced99)
(br 157
(pk 7 24 0x1969bcf6810cdcb3b9f29e648e366ae69b33cbeeef1ae9cfe14c92d66ee5c30ffddd7e8f75f1e3dc72ab58eb5656975b5e75b31dab1f2c965f17d543238f63df8d0cbf5a556c300ddca4cb334a1804eb71c0517325955ab9d3c5f0998a2e63ff29ca04f2d616b928665a78a0a345d758b992cbe0930d32556cfa5cbf479cc00ae7d7eae7948ce6d4f5bda154b9c6add9)
(pk 9 33 0x56876931736a2ed17302c525bcc46b8c7413d827971ba937838faae3027a79694e246f972e32c2e607c4f35b86a98aa1714ed333e8a796d696eeb6ea8482e6d61691cb6b7b694e9431db66e29c02779af9fa702073b53794aab04aa74d8e82a943acdd9433e5cb817992d17319b865cc9b80b9b8d37bda7b39f2ab02ba5bd71650d66f4b82e6850c42771d3c54b8d4f2abd70e650430e9e5fddd9062ed788692da45054f6a238c733dacdced17325bae39fd935df47ecb40d17325bf2282d999e397cf80bbd0e5add5798e74f20496836795d05b2f16bd4b9edf93a29f29519f433752ef1b3ddb550a76bcc12b558d25bdad978f8f6387413c4ea16fa999e2aa26282e365273e38d55873f4f33fb85864cb7e283c73fc345575cc61ec8aa5f03bb895d667af1c76c864edca4943069d71e71c9b286ae232ff99df84eb9995855fb64be768b99af3b5dccc5bc62abbb638b1d9cd81b99bcec73d8e825bb5c75ed2a464a1b5bea85cd4ffa3da09cfaf14d85a9c53cd3b8cfd3a66a78c7640932ee2662166b53ce34ba5))))
(pk 8 25 0x5380b0839d534fd4b0f3b38e6054e00e16ae4eb8034b3a29d2ff243ccab9899234b723b8e16f13ad2bf2f3ca44cfeec8c30f3636477f4f48f012898acc87bc9e647652d596ebc96728d684d868c8f1321e81075769bfa6eab3198b1d36563b29fca8df46cba9067404d7873f69c874b294a2bc8e7e8ca797e6b48f7dff0b71d7a606fe906967f9c4fb4a3a7f945355a870b6b1d4fccc85a8dae3a719a14e34b0693c260710a4751af2a739ccc7110ca713994d9d4ca7640d57999830293274d67dcb)))))))))
(br 152
(br 186
(br 161
(br 110
(pk 6 21 0x23fca8eb2b2c33bbcd0b06c76477b6fe996d9fb2724bd5ae059d8121348f64ff20461e77fca4afd99fb3633a9)
(br 115
(pk 8 31 0x7a5ed646df6a27d81d541e3523cbc8f92fc9477e2a3fa397ab0c73af16461c78e9370dd954e20e790b1cbb41b0bfc600d87521f2aa4c2afb48d23879650b6a2a91329191e84bfd12a7b9fe3543f818f19d25af23fbca9ee30dda2c8ffa89be024c2ac792e3931b1e62c95486eff7e7da42558f62ab5619c3dfa2f774fc06016fc722c27f961bc6166fe3f9eb4e1ed72c3ef06da6d42a927166fff6c34d0dc9bb44264167918606339f62795af1f64ddac8c2cd3de69169f725dd5276ca9af3909)
(pk 9 32 0x62dfe8b48e8883d1fb2cfcff8ce84e25c4121479fa4d8fef3edfeaa7fe5655af3b5dcbf91c4434595731fff964746704ff4b26820735c930f71ccc8f6dfdbe1dccbf27e812c9371fc79953da643cbfe59fa77ffbd4fb3f7b9fc72c2ff4dabb1ccd478d45e59538ce3b5adf84d0b5e1ca7aba4df8f0326b0e50c324ea4cd67aa3f6584ffcb28f3f4d49ba7e3b3e41e3fafdaf019b7a55426137b49c764dc7ba95f80cf92ab5dda4adb5fded7eb7c1f1e25396baa40506de2d59ea9b4c872dbff10c75a5ae20a6bf29b263b74468cdbf1bff6939d58a4dd3f018ebbda51eaad7821efa6d7e636d99f6baa4d6fc9bf32168e80cec8fcb2bb39025f967557780c5e8f11576591d9247bbfb8aa21a3fca439e7f899ae1e2c3db7ed10162aa41fb9154580e7eb6edb6b3d898ed37483bd3273f499f6c7827fb7f2fc2f2cbf3d564bfbdae3a9c0616964f92247965a31f8e84d0843cac3)))
(br 159
(pk 8 25 0xeb17f6607418bcc32f64e9b6923a6d86938edf941a5a09234ed776dc1b8f2fffec24c0f014dafed7a7e035b443a3f3db5cc335e6cd6630525efe6fe6dc1c9b0f23e4e27fac0f237fc99281e47fb77c804277f7599f0efda138fc2d91a649b933fa073fcca8d93b4a6a7e1dcdafc079e611e8048317fad28fc0fff23cfbd2ad23a5ac209663b5d669cffc91265840700b0e3ccd7ed10b75b4a1061e9679aa1bc7a65ae55259da17de6b8ecd97b3f80299696255774fdf6ff7790afd36f5)
(br 163
(pk 9 28 0xe6fda44c19dda55252f672f32a99e04f3d193a342d3597f320e64e129346cd08d8f4237f3df6e6effa3792722d71ca970333e7e7e4ed8282501b677d1c9f80c9f1d613368a0a16f7822264b70999da16614bd12aedcfc935053da3494f71b24a61fc8e99dfc74c99bf7249c996d04b29515e8418f23efe39fb09bd479fe7fc0a16fe93aa8c2e532939d57a8f12b28625df64f8eb3fbc622c03dccfed9842c9f337788cd80162fc81bbddda2594fdf6721100c03518ab6285526db9667a8582a0f0b337da6e51c9985dfafe00d8bb47ade8c52cdb2ca6989328c9f00edbbb83f62a5a029a4c0601722198a35a7d0c7bbdf93eb7e314b5e9eaf61f9035fb352e5b4622911137d81f7f990cc0c4d32fb09a7c967aaf4277f5510bf2a770dbe0f10c4a26bf9b26c2dd76188d1059966cab38bcd55489a9c436b8599ffe7534bf37a7fc79e6449f34bd462048447ee9beb)
(br 206
(pk 0 0 0x0)
(br 164
(pk 9 27 0xc49ac8136e3ddecad2136d88bf23f41ec31504b335efc9a13dbff3f211e4586199112b2aa5fe4b59655ae0914dfc6dfe91ad75fa4894c59496d7b47230e41e297f81896097440162bd492a93db36f5e518196d3183c45e312f84846b8126dbb5ecf01b285b498cb6a3d8bf2ff079aa557ebbc44e804c4fdd24d664226ffeb0cc23a586ff58ea32c9fe96a77584509d41255613f48423252e9bade3b6f90222aff44db71e12e13affc0fbf0083c0e9642430857eb3894416918633eb00efcb2e53f2ffec690181db3ffbccf7da378e5fbac58cc61dfc934908f4cdf6221275de86225b90b08d86bd55025ff6d80a49873498d5a1f6f0bd42abd496a738ef1d711f6c34d3651d81f1ebf10cfdcf7f92d463a71e0a3d52919b18f525898a99fa28d09895f73446edc7a916bafeed)
(pk 8 27 0x8f4d71c091da015f71e4c27951b77b70c09f7e6169bef54697f3f0185f9892b96bd4e755a99858967abb4fe615f9992fb8eef77f09405379d75c1eb7eff25aa57fcf4cb0b5e66162667c7aa807de6947cd8ccaacc5e92caf16ac32d1d26202859dd3e654b35e6d7e3a019980ac77d5dd4ec8c2d3792dea69bd1a8b93d4ab326f90c33259ea21bdb5c98e44472f62fc52ad55bf8e4067dbd42c4f935fdda3311771f36a263a99234e391a76af5ef6ec3133c719e7fa64ce4c50404f6394dc7f2da77221dc8efe7e90ce1bd4634f6b1f8e755e876fe21d395100f98722216eeff9a4dc775cfd9beb))))))
(br 178
(br 151
(pk 8 25 0x134ed215bc3fc726e188d60fbe9a3fbf4453f1457adb003bfe3a0d3f0c87e95c86d9da99e3bf598bfec31214181a6a7e22fb7b2fcb703af22180d28883de31867f47e71c24ea9206fdd2779daa88e3b0efa7efb1441f76da9a57fae7d8effbd26252bb49bb5dc626ebd798b37cdfc2f35eb5c5efdba0bd67d725b0bfc8d331d4686c334e7ade76876bd8ff1c9b753231c2bd6b8f927f748d67c67c972b988266ba035d5344f1dffd88dff0793876c9cd71649eee585d1041c448efd6ca4951097730cc67c927f1b736b93)
(br 121
(pk 8 32 0x6dedd8dbab5c287490fbccc37db3ddc7a23f30d389be50edb777dd191f9d19f8ce771cd60468cf6cd75e34a3d81d957525a23554b0a6bcd3e1119002c63f127bb844ddc9f5fcd6e397974cdb9cc81f8fc830f83b4beccdc779b6524249fad57f4d4db4b8e2c770b79c7e27ece13e22042d8d5aaca8b2343a6474e74dba5fc7c32937a3d9fc3db313fb63f82432ba3392d11a9c87d7aca09c7e14d69288d630de69aba238f9ee3f5edf8c226c42d2c6270f0b48c5d412f301b6e4a563a6427f64bcb)
(br 171
(pk 8 24 0x778e7f49212193a8513b2ca646ff780a64db87b2dfa924fc794afdb1cb5161de534d39a1b359d06921957161852996f8249bfee6e9a6c4618c3a5768a58fee0097cbbc79ffb70299b7373726129efc21c7ef47d706661e95393eff7e965aec28eca194ef849378cbaaee76dfc3b3f63ccc674ad17371d0493ec2cb360b1f454fcdf6e0f23aa70b3b4b6b6e9b7f4da9709e780ccf9a5368fc8617eb8cb269f309ca4b12ffdc4fd2dd01e99613167b95a85aea9c5ab1eecb650c99734df4fb5c431f)
(pk 8 26 0x186db90727ba76805cf37f6d7f1f3c71f37a014bb3c7f63b6bb644deee8f6ddcb30f1871f93e394b11eef17bbb967bb44b8723dd40f47e6384fb771f5e81f7f18eb8effa62d73bb18bced9601fc7d7163147e1f6934dfee8c7945d3d87a951f80a07ef82270dd6ba957a8f176b7a4b0bcdd9ea791f2c36cedc5eb0ccbdfc98fd03b5f4b285a3f01d2cd7c2468971780659ba9a63b0060fb6db807db3333e02bec762192c988370ff51fb2d973e4e048fc8fdf21f37a23fbabd0717b364b019c796e38774a3e58cbbae32eea952d2da2f2ef753ca6f71efe038462f4396d7d4ea25de98dfacbef02774798d96074b57a7f472e88d938ee648fc6f839f27b6df3db9b5c8e4394476eebacb6c89f9b09))))
(br 190
(br 216
(pk 0 0 0x0)
(br 164
(pk 8 27 0x8fc1b5e99bfc99ef3e9321b6901e7a68bcf96121ef487ff155ef932747af53ec3fe66e7b27f9ea0e4d26b1478e8f5edf92657a75bd4f6d73e8e7f2d0a32e0eba042649e7b03a1c32fce78bc04fa9abd2963d74cd8475430ceaaab427d836df1d50eaaab9a66f9db4aa75758e8641df900f5c67947abf27565f335cfa03d2390360f0e1cf8389ef90361f00be458ebfd69c68fb7a8580ee5f91e99df8e466d7bfa50c2c5c80ecd942d2c0fbacea8f57ca11df32550937c0e68bebafff8e30af5fafa7f92daff9bf906fb67984df7d4c92802c1aab7328ff223ceab73425fd0efcdd132417d84986486bd9d25a5f94786df62ad7411d8bd4cb5c0e1b015a1ae82966604980565221331f9d165221824e314477080664074b3f3fe097477cc324999e02aaddfb7)
(br 172
(pk 7 28 0x991982fbdf5c304b847d1f93c99d9308ce3f77997587d9e33ef215489575d347efa1d7b30b152fe42647c7fa47f309a585f6f46647efa7bbf1b22625776790ba6bd0faea6b7df5ac5ec7a7cfc9ed2c2eaeffe8ea264ca5a5a7d27ddedbb7307c36bf1f7f5b3463bc2c2d1fdf4efd96f9f9eeeb41ffb5c387327b059d3fcfe13ff4aadcc55fc8aad637cedd7d63)
(br 76
(pk 0 0 0x0)
(br 106
(pk 7 27 0x7eda28c05f2e39b7256136f12129d5414fc84825dbc93d40adcc12c7e026b614754f17c8a287048e2f69a3db44f58f12d92a25d76d0489ee3490b76e118ceefcdc3e494fa92c2a259e3b0fbf92ab010a5523b494cb42ab58519f9ba3ca8a6954232ed712da9b71f7c29408a2d904bc40787210b76e4d544a5519ea0727a4b3c2319d061b)
(pk 9 31 0x63781dae990b9bad12d977a94478491e3ec9342cc8f58326786a3448aafbc5d7d9a6871eac60247e7547030091cea9dc97df1f5b3a19b33f11fccdf23cd9dc9730fb281c0332ad0a447cf6cb7c36297437998d7aef06c4bab88973eee3c2eb69679892dfa4f8fa0ebd7899bea3eba8cd9753a49fac627d1faf50824636b29584966225992490c394a3f5f5a1c9279dd84749fdd3fd8864f1cf6b92c9f025acc601397d69412becc9330ff90c6eb2986eb10dfa1c9f25d1861c3a65f93f24f10d4a0967850a23525db45cca525737e38fd7d5ebea6b2aa6a64c36bc9733e55c413b223ca2c24c80be98ccf8fc1227985c7311d0c93e4b539d4d627a650ea5fc8abbf124c9dd2cc5bf5d27dfaff2fef4431e4c9447232c247cd3b8160c0aac50ae49fd0ccce328cd675317f8058f8e528c89719f734c391ecf01a1d3216ee9b89fdfb7))))))
(br 198
(br 216
(pk 0 0 0x0)
(br 172
(pk 8 28 0x613a63279c88f0fe1bacd6ee020dbda28b649f7f8663a396b617fbadddf41b1f7da39d9db9846b05b977fd14546ff27ef4b3b4cd1a6f60c72c49607987beb8ff7d27c963e98d9d2984cdfe357b40f9a25befbe58c317afd062552865759e62d727d9677ff25fe4538d4e5c73a9ad34fb619a6fdf4179e4b528775c9f311f32c02ca986cf71cd6fb6fbf2749f2ca699aa54a614b5fa10941ea52a986cf5d4d65974faca355993e049a66613d3777679f9ff2593e9acb30daeaad36ed)
(pk 9 35 0x3e98c078e0935c04fa3d38ef572e034ac22f56838234c76ba3ce5d338ea56bd9496431aa043c7678dd1ea121f6cef65e4e51c0c7a8c6055a839a024fa06a886b8381ae82bc80aa1494ab5ac4a180413cfccf30c1483b8cba1b23cc2fd7d10d34f615764eed7a795d1867feb95273d6091cda9d6fdca805a6682e6aa00e97255d7d35d85748ffd8300c05df0fd258b9819c79e00ecbc5ec168619daaadb9beaa21e3a81c4fd2a3edcd20db5c0f71de8ba085cc037cfb5e4b55112ac71d23537bc4961f461febfd1777d01894050b99511a59e257ebef58fb4607b591c7d634dc0b35c3c74d64f9eaca788a3840824c6bd871c8baf5a59b24a6c3a6d7f693731a6f3d5c9558524738f0e3ae1a9cd63d5e55a6ddc65b5f5415bebd4d81f32948f628435bebda0b38e6340c965457af52fe950e5299b8c1b6dcd649422d26e9b1278fe619bf575eac2bd650d560da3df56b9adb78320cf54fd36f6a32794a023e23d3e4b7fb0a8c1ff9016be9ad7a830fbb75ea50c09081d056c852f313c3e9bcb19ed76dc8ecb1698c55605b9b2efb)))
(br 164
(pk 8 32 0x2572353cfb0a16cad2bf0c9d4b2c27680ac534de32a24dccf84a769f89f89535460db98f1f04811cfee97508116b8ed367f75a192e03005f2a32591ad70a4c4faa6537104841f7ab4422d2aa33ebfb42dd195f242061281407bd6ff3c25b91863f4b2b5e2f01a49da423aa097f9ebf63975b534cad2091a67c71ecefca0c941184987c65534392768f7f666ff6144b7dbfc46e88962912d55db5a59e73c67cea93)
(pk 9 27 0x38e690fbb9ed73fc891ccdea3d5ed463a936dc5a4267ce3ec8a8b64a2079d1a14aaccb9e1e4b06cd74733e0770cd60437c8a383cd670c949c642664dd7a7553be5af29c09368d33f1f84f35e3f2a20fdccdcc028ff91c746b3cedbbf32045639c71fedc326336e1e3a990a41b569ea9b67f9831d93b546cf77d13b8b4d6217198d0513d3267c293d72cb6bec264d313c29a834fdde269bbe3f3d4608d3552339240451419080a9b4d26117267d18c24bf676bf330b3d90ad42d1d6dd46cf2095d0b9a6f70f475b78fc1fe44a2664b7e66fdf125be664405b201fa825549b3913d2425ee6916a92595546bbde8e634759602bf6ddc351879dcaa03326147e220fbd18bb6fe0fbefc24f8ced7a9c22156fcae808ef0f73b594639e394bbf8bf9575231a35f84b5d23f6231cb18b9efe53fdaa4bfe968a16bbccf51f))))))
(br 164
(br 161
(br 174
(br 180
(pk 6 22 0x68cc8a2d710c842fc2a926f8fcff9a7fe8692615671676b2a6cb0c1d8b0ed9865ae411b3a3743b170688d1baad585c12c2f4ffccc1aaa4dfa45)
(br 145
(pk 8 24 0x26c22f7d8ed4d1db86223d32ed876c2947f674f4461a8e97266d84e8ced5395f8e09b469c8a3d1d88d3c9da1bfdb4b0937778d461e8b2a9a0e32a3b26ca354d0ed27b267ca8b1a2e020b94db6d0ca88d5de67c9a4dca8a9777a0a450133ed2e3d1b2a8dff29e6f0b23ba3038d552b3a3f495513cd2a7612adf97e1607117236e3f13c444e64d5a9cd51a2caff89e34d1b53fc1d053fd155a9228aa46422071457f1c7235a5188da8e9d18a29901a5d35b99c75300f2ffa0b478d406ef5fa6b491fe2a1)
(pk 9 23 0xd13370dd58d016ac598fccf8b655a40e116dd69a5522f493186bfb34ff6da3ccf80a4b8e3b548bb7efd82d94578fd875cad12b5d866433f7509fe1a4c861ff9ae041742a969615d49165683930cf8b7e82d989e3d319140ea70c90b088be47eb913656959c85ae8fca226fe8ea05ab36c6ddfc0ea6a5ffc671f9ff4e2bf0c47e2ee3865357f014231051e4ce3b3e2dca20c604e55b343ecae9a3f49112a2c69175c729a45652d95fda44c2e20ae88e547feb889a63f5d2b8b3f66552298998c8a1933e6aae8ed1ea94971d94348f43d637e64dcf6c0ea5c75bfb1ad2a301f56ca1639cdbd175c7e34a35fad75304bfa27af4f90b6881d1f8a2cc8fce771d8a995e84accf90ba723f5d344a27689f8428afe8fca6aa613730f8275ce383a9ca62f0b1921bf)))
(br 182
(pk 9 25 0x5fb6ed594cd24233c50c9105cbd7a6fdd34d698cd213c5eb8bf67943bc68bbae3b478085f2c13c447baeca170147bea071eba55c3d9172e02b3b5dab65886aa6df2322aeca6635e94b8d07b21ef825b71d1ed1843ad6aca53ef6c75ab343dbab4c7cb9a5b60e2895a63026905d2d9c01d2f68f72c076d85eb8db219d3a567bac218eb6d9ee5c5b2dae07144eb0205295d6f5ff10d491eff6d8695a2210d341ad4532ad0d7fd55afcc66fedcdb98f5c67da5ae2080c94aeb3d63846efdcc6ffb4c6e9b516bf1cdb83fa40d52c9eb34e58d510db775a99b671c8b6e53252d901071c7df5fc9e5fc55397166ce975bda0d22499a087ed6907154a271c2d357f1447c171add702c92432211fb6de971bfa391fe0fa47a279aa01db6dd7e0d6baa52487f20ebef14ed78d74bbaedb8a271f44dbbe4a984e71f732642d7ecf952170c8bc235f95b75ff950a2bf47afeba665594cdb020ed4b6e5370da2ff658796548654bd43abf7eb2ae9241cccef729ac6bfc53221d28bf2d709ef5d235f32cb3d8640733c9e72432e89f7f18ca2b387433aefcaa823a5ae65fe4aac410bb5efb71ca647f7aa50e1)
(br 190
(br 106
(pk 7 25 0x16bb705c42e115430c86e5cbce535a22502e437b08675f902fb734537b50434d3372e0255a0a3d1dad6bff8175aafffe6b813da644febdb9ce2ed7ad772eb389e61489c8b20505ed55239a3c1ad2fca64ec2ac22762889e02bfb5d322143b67f67dc904356ffad58524f6f53f27b0ba4b2836c6ba6bd0689e42d74c9a8431d641176b89e8f6f90b4b08b23f010b4906dd)
(br 186
(pk 8 31 0x6547886db8bda442a8c1d191723dcbeffd24db85f0806e716721b5e92bd6dd1fb0b3c5908357e013b4d3bc047354bea9216f10a5ed1db567ab33a66dc0fe8e9816f502d7ff789d38fd37730e9291ea9432fb156bf635253472f52daf10b51b56fdd9156d47a846fb51b5d7e4a424ef1569407218e90b5c881784451f8867a8f853fe8394f1fba61f6ac7407065ea27906c76c6a6b0bf68ded086ead71ebd91fbac8ff6e92a978b5ff23d9deeb23f7b38dabd91ec77f9213fce8fc9df6946ab7f)
(pk 9 29 0x757d8eb08341b3d4556fd020703d1ba165524e92cbaded163929074dfd36e126bbd4f67ede8fd02bf6df730a28fd7416e6faaa5cbb49f27b30de8f80f9dc228e500a3d08373c33c5f4e94165680ad42d7b1ebf653a7d68285ffc1ea0e3a7bd0a093ff735ed39b733cefe47eeddf60da94f69903b31fbb776d3e41aa50b25cda15d625dfe0dae81d6a3b3dec9b9bf27a1ec75ed7e87d76f41af16fa8d320ddfc0d9755ed70cdf667c8347afc9eac685e0e03eb93c0fe78bffe5a2a57e8ece57a9923f1ad719e4a3e7507c860f8b35e3a036890835fe7506ddb4037cb6e67be6ddbe755558dbaab7f8b877ad740e44b55769aef1d610b2ddb9bfc34eb84894083ad6ebbea612106ad4aabf4785b3cb69ea389d532b7635ed0d874f527a9d7f2b41b6604be45b81dec7a6b9aeb71eac7636f4fd6f91ffe667ecc8366faa83484d79f2adc22dc1c88746607f3c7)))
(pk 9 25 0xaea31d049faea7fc7e7f95dea4ff5d47bed585721816341afcb5ea087669fa73a6b0824f52149fb323f539e80213ff3d4d057afc9d7e852b71fb4a3a4461ebd6a3b4469333187b2fca3cae17252b1ceb966cb2d8c55538334a9a6320a747ab54a7091548a7eb53bf3c52b0cead23a8fcc6f9548e62cd58867a95474a5d73a82e3f4d2bbf37e0bd428c3df1d89e58da51d3a5251ebed6acd5ee63a11b4acf0bb5eb5fd659edd7066ffd92ddfa279634d982ac7a500ffe4acb18f5ded149d585347afcbd8ff0b807e9efbf31fb0a4809ff1d8770811ab039601e3fa31b3a244c6b67f76e35cd96bcd023dd28357eeda6be92d649c76bfe94a8fdaf8d3fe8c3b6b99f3a88644756300aceedbf9eb094015a54af12a90834526665c15353f618b385b0f3cebd44efa33ead2ebfd37ded4d7fad41a8fc1255658e6fce467e5ec7552c37f1f71e1dc2167b3947e7a909faca8eefccb10d7e065feb8058cd719c7cd1f))))
(br 98
(br 141
(pk 9 30 0x7f8963f52ab8b9bb769971c53154939bfd89f945e4cfe94a79f017e8d5263c65c796bff6f0238ff1b45de5f80a3ca54783c054aeda5a7354f294b06ef59cf3e25c03d0c15ae2c4cb27a4815619ce92355a89ed7a6fe95bcdda2f92a87665b513d32351ce44dab12aa4a3c9afe5f8bcf3e7b4155273a6b64991325315397e921eb780a0ddef51a1ffa3dfa994d36bab5f627ab99e14d5c2992cd37da69b7b7a64124dcf328abb6a34caf3e7dfea587aa6a95f910a937ecb39d523b135584e53da964d565fb2aa2833cfa6acec431ca4f779544b65955b735bc6ab3a4a64b2278240625f8d1e4d52dfbbc25fedfeae56edcd7e8a2811b3c6a9a6cbcabfbf5cdd5c5a2550975747dd32b6ed796d491ce930ead6589e8f688b85a8545e195fd328318a1ccbafe035a964cc8dedf623fffbf09c9112fff4bfba7ec78d56ac965fcc88a3f134939d34046b94624d30df6594968dfbff7607a9c02d94b6532e0912e651fb72b)
(br 151
(pk 9 31 0x236fc4d3616796bb178dbb71c063e0647ff4bfff30dbd5233252a43ff64b3fc124dc1e2f497d933bd9eaa3a60fe60901b656a52e7a68eb76a7bf4183d523d01778bc7b131c074bf528ce6091eaf4ea5456acb664d4b19e2d7e6784f181f6ad72621c59c8211b44589b0dae5fbf45e4b7fa0dde027bcf551847c8a98d7aa8983f124ddf60377b0806c45cb538eaaf328f5c9a67335d2957046cfba027e78b104c3bf1566784bec351ee954efd32e2f1effdbb5e82596cd521dd707d2c20e107c5c5326133967afc0f67c2651137d0dc72da0b907c63330df606337d9e3276f18a3fde6780f34c4bb9bab88bee823686ae2a14d882ae57a22a50b05ffa6a48643e47c120701c121e99bf3a8c6b474317fb349172fdffae2f0e9c84bdfab9f60f0fb86a777aa73cbf6bb3c33965f90c07f3d89c99bbc435fa4bef082e530d59b2c434b2fc075717dd45)
(br 171
(pk 8 28 0x56edc2ece3b490af2a699860b07f1daf3ffc5638055598c9a6744395a984efe0bcade7cca6639c28a5afd926640b453e54edd8ea3d8bfa6547998f87fda6c467b1c2d78c7145c56a2f128f963492d75c639905fbdbb0855718c7c17fb343982f0bc205251efd2b9feaafb6ec8726320d0d9b2e531d7f88b968f308c85b136eaa0ffda9c3d039300feec845668f7fd2867d6e10fafed9528acc336e8e184f76fb15464c7fe9bd63a4a94e41b0fae9f547bfda20765ab42e9aca8a43)
(br 102
(pk 3 2 0xcf7e8cfe1)
(br 106
(br 174
(pk 8 27 0x3fc055a279288394e72ab44ae19095c84a5e92144438f1ce10c95ec39babffcd0052d6ac4a32d5372ae10d9ca475aea790499747855840b476e129476ad1660383b4dc514b6379542ed110cae79f3515c9bbeea439614791ffeca7d0453ba095cf3c95ce7aa27ace1928cec6625d6954ae193506b5cd34c47602196bbd821d198a66e20a4281daedf2eabb6824d1d0bb700f46df650dc75fd7410efecae1956da8556b8d5b75e8a083c127d057416f92935eb61c3aa3e5cad1ad4c48e708d8a190d506bf8466cc4865b74b54934d860b8389be125c5718f5aaa50e30ffcff57105bfa6e3fc86231976633479ab6e19904ae11d6f8c59c466679f0466ac28339d345ed149548b)
(pk 8 25 0xfbff14535a155a4a1730b65cc3137890aa049661ab885dcbb9b95cdcf428cba53e311e0ecd0509547be610d496a465ee61b10e922a7195be30bb476ea7976d7e826dc61a3cb5257b2b8c33da698bb31b7d242e3aaa653b2584b050e3618947b7dd73891844621eb89effc662e30d2dcdcae6aea9f184acf68cd5335c259d8a468f12c8647aab76a601c21666106d44f518a299e389a625534cb0802cb078d44a495843e83a8a9ade0da9e5db532630736e762bb46a42a14c1d32e3aa424a3e5f6414c09295c436889e16ca096c8559e73))
(pk 8 36 0x30f4316aafcab44a25ab857ae25a4c386b1edb91f9e10a1794ca1645c20b3bd995d1e2a01c4a96430ec7c3510a61b286a8fff0d5c76632ffadbb105a1db712a0a21d28d7d2915c731bed3456c8dec06bd1ea6994b1fbc4aacc2a3b17836d70c41e1ab4acd37bdb141f9d32ed341b23fd717df8038ff6e7f87c1b54afe7381faf0e22a698ab97e6ddaf1f9570a491e52b306de22b30eb9146a04550f93777b4459fe6187c56876bb6ec21794874d34d19ffa942adb8bc2d2c8f5fa3f2188fd4acc2d34bf2bb11292b5fcffe19fe92bfa6b870e2f2951feb9af842b399af52b5d357f0149cf042e10b2fd98f8cc05b74523f2183e1bb38a9e39ce71855851ebf689882accbfd7fd53))))))
(br 89
(br 141
(pk 9 26 0x313d525c723f17298997ad764195c546232b7996df456cab4a60ab147e876bbd57a6ae910edcc665dfc2ec8442c4c3778bcaa04763165930548abfb6e3d4398d8aa36bbf28317b92498dd31dbec4dae995bcb273d2906fbca5e9afd6156791a61994e6739d6b2019a0b9940adc02a5bf9b6028a5e8097822cd30da2fb02cf0aafc61d9ccb8061dde30f4bd7fc150baa4fbca269242992b1c739f32eaab7b3c4cca9cd2439b8c13718e77413bbcdcaec2ab20ae884d0a68e59e4d25549067361591915af10406c4caad43ffa58cb26fb39dbe5fadd8a682246e39654ee9a8d52a517c78e99b37ecb9943b6e630e55d75dea935454db87e5da51d845a5ff26a997eb20bdbccf620ab6c76db81fd2c78bad7a3e659eff65cbacb1c5ff7f2652c4b12edb5fd52b397f957da1ca65622e9fd)
(br 151
(br 182
(pk 8 20 0x7ebd8e85865e6c4511e81b748d5a56bf77f5db2bd35f2c030b07ee9b7e613d5dc9329cb145f6d94dd2692b8590b656a28b5ea40d8c73df74a52ff857a765aa54ababd0218ef8240ebd1d1eb2cead700ffa99a4c318bf47dfea907c5998efe392e33f18f9eb1ca6fd9def19f202ae0900b74b1cd90db4412ba02b7167ccb7f89ed75eee66ac0e096ba9cb4ef4919afc7da2832fd8633175294c4314cc4cd8a9acb16a51f3904bc6b7bacc320d97dea97d94d7a2f427eb5da54a535719f0f44f0bb653242b7838bee9b6a50200e540667d6ac75ab5dbfff31c1f07d9714f2d9e7ee91d4b)
(pk 9 31 0x1d0e1657a5013fc436b813547ae18ea99de1f70e1c1a3fea64b0f812820701d6d05b81e981c031f5bd35463d1974b14fec511490e7156f1c4d744de857f322dc679cc7d948e29a67c7576c710687eb06d6f258a2f377ae8493267c67f8e4f1fe8758ea925f1c5c4b0e74ad20706ce7d2d53ae99f56ac713df22c71f12a6546f34d266de71c277c2dc62f67585ddffe3d9eb86cb51a9bf56a3ae5c7158ead4c8737ca3f5bd77644c753eb8244dfed90b95c7a3ff5c0ba81f013365d7e26177f9f2d92baa54f7a52b0c265b37ea5728300c08e97f9e592f6489e7dacffa2094ebf19258bc0166eb0c8bbbc85a4104f3ec2894b2339a6eb6780bc726e21dbefa955d2b3c5e094d030a63ecf399d69925db2c402208523ff1669ba312f4e64f6cd2bf25b2c04cfbed6f3a9c85cc377a694ffabd05ff95ccf6bb2da15b98bd6f2649dd2de0fa9bef6429e258986ff0b6795ce78e3930c750e6da427b65b48fdd7ba2612eae5115))
(br 135
(pk 2 2 0x6892c43)
(br 121
(pk 7 29 0x2afb450fb132c5c5dbed67123144cbd75f8266a498ae72ff6c699b7a831797f32a752aa44dc72c8d780c5c413cf99f6e2c28cfdd67af4c369657d899652c137b22bed2404a67319f13b7899d139cf616b3b2df62f1330d7a71c5ddecc1d5fd33964f)
(pk 9 31 0x66333ee3f519550e78c562e57ff09701b107f3db73472aeb189765bc732f00ca326ff80b292c5f1fb5c636caf40e8fc54035ff1d4a25b45de9273999cd4c1cecd91bedfe29e2c7ee389e2f8f36edb26b143cc854eb814caeb6c51176c8c5e738ff1d50fe8955752ce9a8dc70ab6c5139ded973fccc58288098b2cc6961d6535a9ce627796730397a5e8174db6071cd9732921cdc8c458a6a3ca4c93c995ee54754071454ab785665d96644f7e524e5c341858b894d96aa0130c2e071d5aa8cc42af615b6ceaa558e7b176b3854a6fcc785339eb80b8544bb0acf4b622ad950c82508d8d9d7a7b39c03962ed0692ca17345679f12856e701f0a6176e02876f489990b05d9c0396838f0bb4463349630edeca91ff96b8b27367bae3f16986463398ec5e04aa2e2fca4dd2b9300b6cd199038bb65453eb13db73dafca3a56ba29b661874ace325b2a27bad9ed171dae16929abba41d8e6634d20c59143ed2c8c1fa580dde5713d95fe43)))))
(br 197
(br 141
(pk 9 28 0x33ee8c7bc39f9bab9861d933f63c41a3d975f8e6d0cc36eda7285cbf9f9dffe13133d5655653479f267815fef986d1db8c52493fbd6127aad944d74aed791fc7ef8c7ada18e69f85f1bc5adbcdbdb97831eb531652f2c15b2afb67864c77e6ddd131d909fb1e7fedd7f11f7e57152ff5ecb006eb833ae64ffdb8bdaf4fd9617ca09cc80acb6bc737d99f2171cae46aea581bb7c4847e03bac5975f9edbedb01229ce9395f601ab97554dd9d9a7f499b78cba5997de22b0cd285fe1f215ca45db97eb22bebcdb88b962e2b8892dfe2b0ad97e3857363962b6db8ef1214fd6b1f8a1c7eb12f2c4c0e17ca08b96ebcafcb10c88b6f23f7b00a3fff18e92676e349cdfe452bae8a8affa5a8e7d2f53bcf6573d5e35bcb29faebada508bacb21031cc32d5965d67aa3f7e95efc99bd32bad3f65865f6b7c7a27)
(br 151
(br 53
(pk 8 24 0xcf2b9847c2eeb0789e309ed8b3dd644eb34888f819c7b780de6b565a9a3f1d04aa45ecf017f95df60f39b5d7a09ebd5ae79985c5eff04b5cae2a32ed101b64aa093375cc9d64c0b7f99886fb259081d960f113af4b5c4d4cd739a64516188401c23e996781d7a2f759862505ffc22aa4b265e77e4c8b3c7660175e92ffec2f10dfe4c16992114efc437f8981e94d2eb30d7a9907fcc6206ff7d899cf6cd216311f759f6ccf103eb80e27a13fce22b888e7639bf7e09ec7566fb6e943a6a21b2ff5c0e2a316585fb6d7990758a64f60913d7a070abed6f5fe145)
(pk 9 33 0x1de03043a47c4bcdd32cab5e09e2d32922559cea076b88af496218bc5c5fab7aff3ccf3112aa8867e188b25bedff060f8b806c30622ebf188b1780ffe093bfc6993aaedfbe3d20e139af618e6d0d3f450623fbe55111d503b2dfeb3aa5062f1280ddefb2590b0ac820fbc5fbe8a12b10aab9cdd999e5ab130dae398bd7a57659309a499541ad59e03687d5621a7ecb0bdd07d27ac5db50aab99d725e3779553f1ec875e61218c7fca9fd056fc12a355c26cc0397120f84b73c59081d255227e1171179d433e452dbafd00aa82abb7e5313c73cf2ab2133f7d34d95615ed6bafc1ed0ccfa25b2d78499e159905a4aa45eff1cedefb345fabfe38bb25962525bfc5e62b22674598c4ba2da54a22d72594ccdfe25189cc98a6ae298b873dd265c7298fa0c2e2f5495c0c164b132169058a886bac3092c708992537b49110b562192ded69278b89feea2f1082f0ccbf4177e0b4fee9c70ba515105e8825f602ff5d398857e991cf740f6c0258b5e996d8ab5a90e10c7bc05f6731712cade0b81885862f10ccb1273c5df92cb7feaa492166284eae00acf8cbe8667e1315fb2c4406d9f25c416cdd35e778b5fb345c5))
(br 121
(br 53
(pk 8 23 0x7792c15399ed6717848d79917433e47adb88a040e36c0ebc61b6e75413c44e741b56618b2145bd296a2140d8ade593f2617b30b1009154b3cb37452a7e31ef16d9735abaadf9788ab038861554b163c168f1e8a2a539dab7e471789c7c50e7bb75b3016c5f504eecaeba61a0c0ef139c8a8f2cdf8836d886d7e132a5d847f78b6101fb17dbad6703b5e03337b54adc2195631b5087baa38987f21cf5c96bf8fc26ec43739c4dc271ea51c4518308d8a1e40422ccb507037bb2b91f7e4b99)
(pk 9 33 0xb015d6b9d4c8bdf903ad5684ec294b1fade5910c13d1fe133c564516dbad40ea36227aa5ec8fa51560271939de213e641377adef180df71e79f2f23fd247e510bd1f6711e996ada5951454a02d93a53e3987f20b47e92075180b6ed7915322f01b29ce61eb80e8fcc36707e3d322793f5a89e5ea9bb8a5d610e67b0bb8e61bbc5c45b2a0cdc59a653f10d6f54967760bbd31403ddab86247ff9eab5d3176e9f93f0221b5d7a961947c17a38ababd229868f47f7e35eb51781d1fe12214c8fce6e3af5e32663c5e748f9fade27f1eb217886837db4421f79533f27e4ddf6e394d52661f3e31e5c7318814cf1f4910b8417a3d69ab999b1bf02f875e6bc5eae17f5c491f969837c5497d886619fbc6895bcb2dbf793fa9258c4262d5c1fd783f7e1371daf5492c8a16556fb4fcb2b7e898512920377dd75f37))
(pk 9 36 0x2df251e62885ca5fd898b1fb76b56bd964947b2e118bfb3268b08e77449eab0396a3e8fd1e44ea57eef83e628149695d29a65ed5283ffa22769c283df5166dc746d9d47eef3168b5ea667d971223cac5905127e5371b71e5e2d4828d2cefca0d122328c332b177a5718a8fc58bb2a62fd82f444785effc2b0c1e17655a2832343b12c48f3aa1d81f1e5c4db0595e863fc081ca6cb83b464a1d85e79fe54d190a920e8a31e62039427a3f0152b15b739d2cbd6b98c44479131a4809581e6417a428808c6b14785952a62f56ed8ad0ba972ed28f7fa4b45e32b11a5307c201b78f1997028441d256ab30b6e055374026db336d2cdb9261bc63111becae7319ffe344af08c347e2898dc759d320f41c79b661e520a03248f30f4856d2ae5e8ac05242ee82bba164f2180e7fa3d74c310d123d3a89e6346ade22bd4cafedba8f2ca315913fe1cdcee183cffbd6379b7cdc329275693fede218b888939d1fbf22b08ffd9e922f8f23f99eb26bf))))
(br 188
(br 53
(pk 9 29 0x1759567af48bb71aa049b2ae38bc8a2cc2a6614dcc330f8dde030f853c25964603694c9140eaa13ca57478262c96430cf16f1af49885654065bf09e352b0b2a550185d4c9bde5fd14614db262eb78942181b3c8a65dcdf8e08cd57ff1651e3c4e9cf8796b914c83c21e1fb2fe7fc7e7c87d75b645144740f11229c627b6c748699b524b4858975e83611a68adaedba1d6a555d6c95c2eff61fd0940523c4602b789771c27f60bd1098bbbcf90f91598c4d123c2a9b8339513dc70b8b3304608f1bd0edb2df9ebbdefb1ce061856da1b26e8fc852e88ac9deae288a68fc4f014b15d8486842584b8ba1088f986ca0f47e0fb2e2184bb317897b6613b7d9575e23e3f6bdf801d0afcf3ed2c4d3faff3ffec6661e88eaa282cc6641f0b9a37efb9a14c7d975e8d177b125a69b4bc6fb5fe12fc2e067f87ede6cb5c94ff6126234c3551de2e4576d0fafc45cf3bc59999e49894124ceced885f62f01ade9a8710dfaff0ab0a89695fabbd4172d5b71dae8b527352dde655aff996fcbf4523fd2bd2d42ffa5fbd417f19975e78d755cb58f0d)
(br 35
(br 141
(pk 6 17 0x4393691eb7e237fcbfed97fb238d4c73e560f28a5fa109e51576e7ef79dfaf35e09cd87646e390eae456dd7ec4bf8f36edb17)
(br 151
(pk 8 22 0x2ddc70890dfa07788f535638871f65ceaba5d3e436339901b8758e8d3cca7b23d9770877754c21b26e4d4b3312d1a752d4a2bd2eec8a97a220599eeaa68991ad24b530274ce391a033d8eb2fae29955b27b5bc1b13c45aef33ad28a661a3f0cdc5e70c5415b1c15279a4960e3d2648bcce1dbc5105afc8d4cec80836d7091c73a262f7f81d75467b529c77c85fd30109b8efb7ebfc8843d9db09e5ff1cff2cf7ef6615f87c440e740db46d408c5b864ba820fd68e43e431ec8496663a2e14f48a77e621733fd24fd9c75fb29569892da55c02dd45)
(br 117
(pk 5 15 0x8fdb75195cf66aa6ac752c7e157eb8e08d9e5526e02dfc723e0f53)
(pk 9 27 0x4502fff09971ed6afcc7e1b7c31f9b70fa4cab9f0fae8e395ab9c70705cc88fc0c79324313c4932a070b445e61012185ca33b3a91fa1c515923c59c36b80de8563bd23d81c74ff2b079ff6ad70b1dcd04aa6ae08ee9af6f4c827b91c94ffc05aea57e49992d2c201ba964c3fea4ff5a674d55aa48f5f913c17ae07260b8f6460309d2915a532c4218c310ad29ad72697af56f07e4c87573909d2ae87d3273a4ad4a865370dc7788dbcf8747ebfe1225a9fe0aeff6ab7b4ac732e61e19306c5122a6467da9112e9461877f811464d24b20308b0d34a65713c1e992185e5002c552030be1038a23aa510c5eca5707a3f2aebc298b31bf5e13db6e2b785316561f04a4fc611ad36d970c30b72263e76e2f05ff8119e76e74d785c3b169a4b99f1cfd85dc7b31eca77f1d56ddc722adea51475c4de6406bd09f1e750cba58397fb39467b5e90a0b138fcb5fc82cbc5371c8d655de8f5bc168a7b571af6a44298b661d15d2d320b91179866628bed1febc8f13c8684db2641f2a924e5cdc5673abb39f6cb47495c86d733221cb6c0edc68aa8b086e1e54dd538e44d50580a8f38c3e04721b6ba980153215883b8fa5fd))))
(br 71
(pk 9 33 0x211d615bcaa67af68899a23a4b128bdf626fb7db1141d63af619b6cb854d7bfdfa0d2a9eae3846ef4d4d37de78a92603ba32ebd500d98f9d3112b47bbdc3655fd1e755af34d6c8989942cb99488edf909ec3ae32ec63d4a21d35cc5095884474884f58fc63214b2bb51b64f5531ea221efd14cf5ff264f54783d251f8cb89b314ffc8a4228a5aa372115c709f2d7aa8c1253153486851e1d1213906bbca8a685d95299f229a2955cdccf03dbda8c4632a567fd349a4dd08f531b33ae25e530a7b4c6cc88cc97a45726e671e0bb0ad278e3ccca8b5ebad1028bf8461538da246f7bc61f47b8e79f01426ecfdbd75b6689307e6988fef1d92d52db0142a73a6907a226baffcf00bafc22c6a2baca9a1a06ff8a23a6642211f0b2e804ea6f199f75c7451cb87bce6964f30a8bd340ecacc88bb2f505472a6fbc37e12c09ff13c1e65c0f533fd069a1759c5ed1654b69d532558fc8f7f839314fbc53fd027f64dc4f07f1e67f79a098c5ed783da231b48b34a69872461a6b23ca478b91eaa24fe81dc82c763f23e6488f369223e0c345d2594cb087c2c17fe26f51ca0dfe8f0b4dbf05b8ebf30ca64b01134243)
(br 44
(pk 8 39 0x1b73f4edae44a652dfabf3dbccb6ab5a52446a99090c250d144ad7f38ca5b1c468889835970a6224a0638ead279e431394d55806125194c5415acb0b6a1630a5d07ecaed71d5646032bf18c28d5538e27b22bebc78daffbef1cbed14e38ac848bb889aae45571014232cb0a5525c5771d4b8544ede32ba456661ca9aff45942c4b964ca8ad1e25ef3451e231984b85af25bf7ec7c12e89a20315dadee4baa391f9a61629ebcc6f02bbf8e650e24ef38c9707da2b7a3daf52835df857c8fb2184a554ca3cc42571d328f7da699a275624124d6a453ec7cfb39030b6bf6cd1690b47b1bd6f12e452bafd6aef01dd)
(pk 9 28 0x9a7c701808359e5a2d0a3a0d91a096784f6e2195126e577dbbc4de39a14fcd69311ae3bd4d0bcb84c36d7097ec0423d30a8c3bf857675f2e5df78de115fc24ff288f5095773efc1d26e024c1a3aa09dbed84c12ba57f184f71d7a7b3180809a35495c067b12efb71dde0d90cba1acf9d31c8aaa57a631db5d63894253d73cd0a8d7dbc61d67d744b8fb2a25b0a3ca3ba0a4b2986135b5672bbbc06309315ffce537bc67cab4f6ef01da84d88263aad3e4c41e55e3b867b1461ce3fe99e598cc96076357f79a6f0890d090fae11adb5d3db9b70b869c7bf2b3bc170358eeda25c232a22526efbd780f8771cff7aa5a10ff40f008cbd9aba31513d0377e35e075c47f35c72b09886440207936b834c4cd7ec603efc7a6a964432125bf41b2369425835e2e39d4cc04f5131889b0c7bf18797e3e3d7f40f7e90c542194a21d73f33cc2b2190e8ff19eefe04edd4c4b5c76854d368bcd46f2b836edaca894521f411c7a5bf38c8412b50ba344d8de3ae5d85568a62ab3723d945325c8d0693712a6995d5a3af90e4957a4b568eb6c447c03dbade5addd9)))))
(br 71
(br 224
(br 182
(pk 8 29 0x17f495fc2f4b6df9269374ffb2dae15e16bda26256b32b664899e7204d21abf045cb90728040b2180aff8e5314554ef04b4295594df90b1d65b2356ec807bf2df9665f7bfc2cc4755c330b4d3138eaa441abf3237fab8e4454c970fd218762db761882cab5e10daf65596c2fd0bcf0281a218ed49a23e0b4d29824436dc413d9cb0b6cdbef6bb44992b80e3ec462ccef61afc4b0d420970e79fe9108b57104d7b10f9df9e0bd110cad726789b8fdf84b3a778bf181f625fb903349a486c3356ad663d9ab09537a8053457e3aa30688bc6cf929658cb992856e625c546fedb882ad7375712bdd)
(br 174
(pk 8 25 0x42015a2399ca68c37799f8f13c5882a8cd56351e278b07f1c060afd8618bad0e9c9132a577d895742736fe2882c16074272fd9906a9d156e980a07017e524b7221925cfc559645e16d24dc415d494d24e1145bb07a64998d14532847783b90ed2c15278d28f73fa4300a0e7ae8fdd37fb2313c58a27fcfcdb223e5b7cb8ae260b9fdfc29dafd82b5a316880c76fd1f03ba8d725bf20a8791e618766c7e1d422880f326d912639a7e0377edcd59095d744f2aa66fcbf5d0d)
(br 178
(pk 7 17 0x53edd707efe1d5d551ae874cf86d5a14f656383667c24bf30d77732c7db87a8f5f68980a9ab5b73da0e09db29e59cae8741bb5652ad6ddb98ec12a57c87610f678e1d2780e5d0d9b2cf9744693cb0f9b7b982604ba0fb733c8fcb7cb8e510681a33f74ccae167f9339086c3099d2e9f23ad45afb711f9e4f0f)
(pk 9 28 0xcc0e30ffc8fe3cff257e41a3d72c083939bbc2cc31f01bfd1e3d73c76572fc94430864c3986d291e3ad765fe83ac365133d4cd961639910363d74b764b2a807f2b1d8d6b89a8f08d712c86365ece87aa1d7c8158e6ec122221c7e1d10cf646e357f34211d1dafc7efe15476428d049d5ab6bd853461646c6a95ed7e51a0f1ccc3d10199fde557b73cca607aad243341226ae8d747e40a598de3843ad36ef610d6b9e0083945ae6eadfc4325ab45e5d506d8d7fb5c020e4c03889893ba7cbbd919e6d71dcd3a258e6d90a20ebb3f0e6d77fbbc584c43f69b736e8fdbb6bb6498589ebfd482f73af26986bf866054a995fd8aa402432ffae61ba164b4227e84d0a442de6d93e406093b6ee7cb91e478b337dbf24b5d1dbf4431f1ffa299bf14cf6c680f32018fcfd3a345d4887505ad0e80eb9752c7cb5e510e93dea5fd3267edd5a4b0ddb))))
(br 174
(pk 8 27 0x7634508e89e47f1cd12668cc88668443c536316fb02d8a3d9770ddecd25ab31b7627887f23b1085b578417ae190589a3fff01dc7adb528ca60710cca58c24d32e38c63bae072fe4f05ff96ad1726c9efec778b0f4fd5a2a11fd23ca2308e6a947b2998e508b7dbf40e0405f0a48c38f28ee9bb113b2625b930cc8e601e3d0bf48630aae24d529a6c2214063980a9fedc4221d71451eba554cdf96a5dbf0d)
(br 194
(pk 8 22 0x3f2e4576da3c091e45942ca36dbf231e59f966dbb3c94c2c2e64c1267b6c68657e16cac6f4d32bb642931855f22b8697e061cc972133e19f0936f8e422abe496fd5bcef0d38ef512e6406bfcf1d467c157507250adcc9b9183c1a0165835fa59215bcaaf519f9915c06bf06ad4e6a90e3d0caecf548e646afe99ef2b494a3df972e39ab8ade02afe26076dd2426e866c57e925f8c7281839ef62dc5855bd3f4d37db3d6a03d10458bd48f5f8b2fcd0c89e686e8442cec3b23f090c9611fd1f)
(pk 9 24 0x11f8f67e90c1ecb02bf38e7405b0c0a3f6344cae42bf19cd7a8d78f521817e51fb235ab2d7e4a1d876f63afd47d2861f1ea49ac8f5c66570ec99cc3ac623d9e072158efca3f51b23468f52217c271d537f198e4eacfbf0b61109d47eb5052fb0b96dbfa3c8fcb03d8c4d6272a52221994ec9647fe8f8b249167a99ffe3da85db51fb65d33a7cab51e7f90c7afe8a2bf0e8aaf59914e8cbf0d23f6ed74cdab3ad283aa67b04ad5ae0e10c8f8f0b03fe39a6574478bc249d123dc97588ff2190a1dca7fcded7a941a49660b6b89afec681daf6cbdad4883adda15ab08ed75d325bfd5a260d296fc0d23f9db073d12ab64754063a0911fad23d13db9e03605f903b5c2e7e6d49845a274d1f300cc8a2778eaaa4a625557b6617184b95dbb3caa4b2d10badea32613663139a48c34b1f3c73ffbc21fe8098f03a4adee3e797f1dc25701d52fd67a8ee87d7e6b859de04f601f08a31e6ef2c59f777e6ef8e075871fb76cc4f2595d0a6431391f0b6dae8733a4dcb4c89ef515))))
(br 186
(br 101
(pk 8 26 0x1e2b0a926941fbc77e636bafeef2b8ecfc91188126988064a55549c78f3ac02eacca33d41b58e555facff83d117aafea50d1ff35525e068448d7552a8cdb718276e6dd7e9af18bc760cbd41a57d78bf8788a3ef41500f59ce92c8d52b1caabf803361c7ae35aebffd2fe01a1ffc054a739d7ae2f2ab6e57ca43a95e2f195c4dc75e9ceeb17888c5ea847ef59861f2b98c1f80dc307a944d94851f9548633fbc1510d53a21eb0e022e15dfc7b43b5cf51f18c21f8c99b2d58951fedf0984065715bf4ccc3b73fc4a576b99cd1eb7a311f4b)
(pk 9 28 0x153de1d9306a49b7019558937f83d52d7a7e7ca6837280ad1027c4ffe47a15488692dd9cec304f0978ab919c761214bcf10c39edf6bddb3761a2146bc61db09f36a6dc78bcaa4dcb08ff89b6e2e1290e811747afe2195811381846227cac569af50bc6218c4ec7c8f0698fe8cb437e21c45d37da7e278496a310d96755e88435fecf12986fd5fbd431427aa5aa51db289b6ebf6621570c39f1ecadbb5e7cbfc06211f5fb44f53341456573980fe53fd855239a68120fdb933cc4d0843bfcf33ff5053d4cc5657aec39996680aa36460fc741f195e9cea9495297ea9017a9363d7f1ea430057f51eed52a53d508c57edbaa5f96ad4a4d7ab304620b44f510c51c7913ffa485c8498c57e427a88598cc84432620820933d7fda2188c8c342a5688eccc0ebb01b1e7aa97f7ac33cc682d73658edb726fd018dbff616ddfa44dbe8bbc61b318bd4876dde3173c6d92b328340d8f3368886f90f5177d8ec1baf21036fc4d069eabfe384662190adf2037daba7eeb09a95bb6acaebf311d91ffe4b1cd9e0d3d57a1d643268fc84f59a52857f4a5fcd197e9afd211f59))
(br 174
(pk 8 24 0x10e016b8430568dae4be3b9094eae89bc74210c859f335f91e47b1c29c712e64513d8557edced4ff23fbf0d0d5817ea4a3c7532bf14499427f90f8e8ffacdb1fe078e614b51cd4938f944f30c7b1a47c7e739c83c8654bfd9f23d0ef651b123d09476a1790cc999b63b086aa3d5eafe9bcea0f5a9980b5d32dd802770910b88ca8bb444a02aa4758fff104841fd67590547afe63021a4cd9113fc092d3210a2aa301413b7)
(pk 9 27 0x9ecbec1efd54b76a54b41b31b5c87cf00b7a67be43e7205a1409211bbbddcc63721f68513d4a4318f1cd9b55f90e260163316bafc14e58bb5ae387cf77fa338ecf2b88646b86dcc9633f966c9306d7a659450ef535c0ddd6c9d3441704b3c9edc43e5549eab5688024b215f92608ae8121851070867426e12f901c519dfc809f67b7b47643d0a6dd99f9685611c6fcedbaf0865ddcdfe5539f689ea095f8ea964ce7e49164244b9ead0caafc9890bf4ccc31d53e5af5f80f0a0101423688764a0deb00623ef17f30f4c51758e9312e0824f434ca3c0e7caebbc5c02ba15f39ef310afcf91d9ebdb4755747c22269b1a755dee990e510b8e4f7f958ead3cf5c1f2531befe104cdb9b1ab55fc2efc93187451e596147499bad57f4d330c410b80fedcf8c24b2506a8c2f32010370e076b80ed728832f6faac70e2237f0061ff26bfd5084471b327b5f9a3087d35f848c4744426cdbb3d694727a898edae2bc711ec2fb54834733db444a4d3f6bd7e11db80ddbb5efd5fe865ff987c0e7cbbf676d95)))))))))
(br 172
(br 161
(br 174
(br 143
(pk 9 26 0x128433e194e3d10f0cc6b30bff4bd5331933868fea4161f5a75e523c947313c27b6a509a5a450129b7c7682825b6fb629c35f5a998e7feee26e1b23923eddfde3c47f1e592513c53af5080978fcb371c4c44ec9334422309ed86447f75ab565afe432631789ee9b6c0ff0a3fa93b95d744a2f13dd36a2ef47e0f3c33502c9fe84f291e2f944329ab508d95b7fe23e5a531fd0533a538e66773fb2a2f0cb2a6bbc2d0fb65b6ba733a6a57e8e99359c5e2c4f6ac05c77fa7eb531a3884aeee6da246d4423011d8646dabd6d8d78611ca218fd524fcaeef3426ccdb0946727ffd6b71867fb1a195d6526a2519cbec56152bbd54ca1abeeb771dba6bd5180a65ab1a9c72f5a88eaacab7542d3794a52c7a1548ffca1a7fe147e1d4e2b55ebf4aa28b332cd25bb7b7)
(br 135
(pk 9 27 0x671e0153bea6a978d7f66dc17a3ff0e68d8c1e1399229fe321fc5863abb2cadc6a9912873a6ebd7fae986354ff6e6972011cedd540100d38b1929f14250cb485df9a7ecbf7f944ca957bc3b1442da4a6f6ea3db6e5330c679a0aaa68f6618edba9cd5491864df64a48abe4b46631dcdc3f97629c925bc7165c77db9f0a5de26ba3a93c530bb0abbd663db06821ff9ab4a3fdc32189690dad257e633aa94cc4f6d8a2bd1ecf4aee64a570cf6477c160b9bc76175d2f9c872ce970ff243218c9bfc6a099ab30d4645fbfe182cc3539c84ffdaa9a0132a2c7a7b4cafc63831d2909ba9c9f598a73c707fff5d479b7eb0c967167f814931e909a4d6ab9bc043ea631895643f99b861602594d2998ea4261d55d2530c530b5f6ddc75523d7e1b5a3a8163cd3a95b60f3c33866919c338609c94956f467321d59ea26a25bd18a51e6bb115327f3ad5c1fd2970dd618edb2bb5855ff1c933ff483cf7aa4eb6b2d76d5da97430f7b7340fc24d1fc34331e49fab)
(br 123
(br 163
(pk 7 19 0xa7cb1e3cb2a4ce41ad2654d4caee213db9b7a51710796a94ee982d5b8b8b6eb239f32a6e531711ab4edafc9a73d61cf1e5f528bc2d843c9b794cb9505f0caa0d29426c305f74d7db91954eb2ca9abac5c1739c2c90c59164c6af58aa0d2e35a144db0929e0a2f59ba97373d92385fa428edcfcb6fbaa6eabaefccad28790243ca7ad09aab3)
(pk 9 23 0x36c430e6ee5ed58793d8430ffb7e98087f09aa8b06f1d8d2f9fe6e53414bed2e18354adb3daea635aa7b77c7a4146a2aa8e4171a23a3dd53474c87c7087dc25bf0b0b7414c6eaf6caabe020d59043f6b513dec8fb3eea180a9534c31cd7cfa0a6616bf14b6c9fedcff46179d3d23863c84b6e3d06d686ad394e43651cc1251bd84f48bf7e23d68354a069e946eb950e40477a4c30ca9ca326a55aac2eb38d62df928fbf589497d55ed219d5b6357866dcfc5bb9f05e5421cd086dfee0b7d5987674c86512685bb9c8bfacb399b755345110c1bb70e2e9d29b66dbaa968c6fb6e3ce104316a7145d316e39cb22dddd56e3c7832a7144ce3a6432bfd82e69c91fa42cb54bcf6b4d18d5c21459e34eedbfe488f66519dfa3e9dbe1e4a74a45ffb4247b72538e60925277667f2ff494fd619cbe7b7794c4afb5528e687b76ed50d0f))
(br 141
(pk 0 0 0x0)
(br 115
(pk 9 31 0x1adf923c1fdbee3b1cc85173aa5ab51f0c5b8ef7542635bd3ea28c7eef137b1b1a422edd2354b5139cf6fcd391f98ca6a9c25682dded95f05d3a8c7b7bbd84d4c88a31ec5911ab511e89e5ab1fe94ee160147f7a5e2a4627f9176f68ed84a68fd4617c2efb615cb82ee3cbee7cd5eea85656c8ec8905633daf60b59db28c2f48c6a33bc5aa8b693cdcc8f7e57d957d84654f7b8eca9a3d933a474ad20b2f2ab643c2547b236eaa24b32d3be29dea4efe5c4f6c18e5042d54292dad11fc7aa5ab3db29cd4b8fed93ba38bd9bc2ddea909bbafb09da7647879148f137edab5b2448ee9189e117e50af69c04ebd7b54b8796a2c28fc8e450b5467b65425ded6c8ed47de023d3aac9ea78287f13d95d216e7391a5094271eabb723f1ad3292dbb648e2f4d25216544c9902590798da50cfa4230beb1b636dee53996ad7a7b23fa717c59d23a513cb51059797a671ce30e672811f0dda3f3b6d6518bca6aa13cad467128ed2f392aa687885b699ebbf)
(pk 8 27 0x18a8413ee3b97da5bea5dde85371c51e92dc58a441e55650c926fc17fb9117011d8f61e4aa1b9cb2909336a0f22c762788451db0b4d56c91f1a2698e4caab294f1f94f5ad22395bdcd5e189bef9ec88f6d45461f8f6f6aa19b6abb07ee98fee3a4864844f4c90cdb9a70efc0709dc2ca18f26fbf0785c05ab1fc774a298bb3791088b47f016ad4630fac0bf75f9af6e11bd364d55a46e39ad3238ed864765e93c438a11ca7b07955a448dd4bf4d63))))))
(br 146
(br 135
(pk 8 22 0x89157a771ed1563e54ea6551c1fa828911c959e0248a1b83f4d7e7cf7dee98652a48091ecdd34ca69d5641f29d1d9e23efb8ee7cbddb164db4d199daa0a4a9ab5c61114c59777ad2165b9c8e2b79ce26682e5d2412e9b866b5d529a88e6ad154baa0b7d249e13d8c5f36d862c928359e4c93124ee3c6633279651e8e048127f4a04b1a1e75609ecf49af5bd9e3aae305e5445416eedc92bacf38d952c84629b94d11458127b29ed8afc724868d5b34795f1492c613cc60f51b2ae387cafa453a5bf)
(br 123
(pk 8 21 0x38f6c7a5b9d30b3b1ed5a1de9b75473eb722131cf7316eca98c4b91e5682cd1ee18b73a635e9d9144c52331ab59516034604b5866d5d1ba65583b660b6e7b62ad9ea821deac09025e2f55041622f66bdb36f7356b2ab691fddeda5957af6bbd345e356bc2c763f0f7ab145379abe99d3ad6f866a6e9c7e3a677f2518f263b50c3a30b47edb14825a32284a5e5b9c6ad0b78ded76d0491eca023b71c4f3c6314b2bcb8bd45114bf511cbed876451fb51c21d36e28b1a6a8d5947b8fca6f68a7ab013f2db95c4a22756ed44c6654eaef771d8a2e398c5edb80f4c177747f8468247b2b7c4cead5ab5b2f60d9dc74895cdbf2e6df5114f2a022dc3dcac74608c6193168e2294d951d0f)
(pk 9 30 0x1d44fbf11c4b48cc9db5e1f3ded86ed580908bc1f8eb2a68a62e13dc82c2f52118ef3ba41f0f055bdc7e238085d9e8fd356a4c31ba51cee4c26672b7860a16f4134ee26df659e114506cd2769a0217ba0eddbfc231b594e3b693b932f9b71ededeebd78a3f3b9c616b74d8222ce951db1ca944a4705e9da7bcee52b4915e83c3b7b53194222c4ceceeb7ab437c2170d932ee5f22bc41e92d2ca1f7785d37265dd6f2daad0a47559529b5e9fa48c3172de8a0f27f95de165e26916d946754cedc5acdb6ff90bfb778cf64c9f8b0ece378fb9ed26524ec371a8bdf947f8d264a46309147e02719653235298bcab114db6b47f7a3b8248858131f8a447fdd32163e02499dbed91d523d5ea970f8367b2783e455287c791f85584b970fa95a883c2adb71d2ff7094ec4fbf660d)))
(br 182
(br 123
(pk 8 23 0x6f90ceb1dd232ba47f5e8135e16d7beca6a55566aef8fecb6e6397091440acdcfb77cfcfbeedbaf873de7a299558d53f76f4a52ea2bd087cb8d63b528dcdb97e9c2929584f4ca848b8b78bb48a36a34ad72996cff204b0ace6de943cca3a4d7b5fb6e0b93f6a0b9d868441725dde7685ae5c1685c1b72f7aaece3e115d9172f9421d9c51a99a861aab298bb3f85317067bd9fb70e21167d68a4218100b6e7a74c4477f21d333ed95861796aa1c5b774d9ee1b56bd35bda3a4f874f7f9db)
(br 115
(pk 8 28 0x1fb4609788bc74d6fc8583ddf1afd6e6d7b65be9b3bbd85d09c231d53bc36eb0fed8dbee76778e8ef4805ed6f83ce5f905cfefc61dbf69454b4f48f2aad389f2ca5bf0ef27fdd4c173cab97e918f425f6e657655adb1fc1212e8f13d8d5562f5bd7c748f89d5a17edaa952ad14d54fd13dec3e9b0791f4acb690764b84b83ff29a68f14cea9f69f05f3c9de6cfbcb0edb73d9286cb4276db3c8eaee20abee3aa4f14d558a78a3f824556aa9abe69eb3ecbc17f6fdd08dc3514af6371a93a9b6dfb8fc92ee412f53b636c7f14db0907753e33bda9dcbcdba96de52df91e7223152e554773d8e9dc5d1e4bb14535563f82453553bdf8bd7c5f0bb2e5996dbe90efad37)
(pk 9 28 0x19e425edfbda1f0b8ec04741103d7f34844fd27782dab3ad92666c1abea72ae588f6922cf651fc8ef129efbf21bebaaaa706c048f6df79d3ec5ce4ba1f778763aad1565592cb0bb5e530efd9a5ce289109ee1b6d07f3ad21f8430656a2dda33eea134cd11e4f19d9ebd016bc559341b1e954edb60b97acee1d481b08b1adcd7ad5edbf2cbee1286a6dbb6c844f70c123f8db4a18d57b4554a191013907eb5cf06e73dd1e9277ddf9ea791c596e184f0f6cbf20229e285cdb5afd8a6db42787eba39d0a5cccf13c85b2023f83f54ee684e33a6975f977a6c04db3adf3f26707f75fc27e5b69b70c2c779ddb8997d9be74ed37bb846443e2983d5ca9bd18a7508ba45af1a95607bbd4e1f612ba6f2ce5c5f9b2785e659a5d3b0bca9f92ebf3844f6583c1b6a1d21a52e85aa9f9eb4f8eee91b6daf4d95cf677cab0b4bac8b569a5d6fa7cbd3f9af1b97443cf0885c21efa991eee1e5a536c2d593e71ed7bc6548b7cf69b695fbac9e4279568fe39dbb58715ea6c1b75afc3754ba64f8fe246d45ab6dc9e1c72c759165b0afc22dbc90b4375eb512989f9a28a943c166b32c354aa92b668f8cbe181fd)))
(br 186
(br 120
(pk 7 22 0x27d851d7ea34c8cff447cb634456a8fd638fd17f6e995f96d3f886cb0e8529f3ff0a255a1e14a8ecb0a40c141dd3de49db07f3db052fb0c29171f554bfe8fde2994911333f41e3fdf9475aa927f7c10a2d23935280b34d8a228fccc1db34ecee46f8ce378a5d91b8ffeaec451f99e863a0cc956b6e5f6bc2edb778b)
(br 93
(pk 9 28 0x112cda43e779a571354b299475fc99a7c4f868597b7e4c70fb8ea97799ac74b7f416ca2e0b6dc7f6ad7f4a06d4a4319b2dfa72c22461e44374d7a699bd4a044fb2c45dc430ba97fc30dd6cdfa068f8bf842ce3ff8863acd3ac82b0d4bb1aad2da1428e60271f06fc7d90929535fe756dd5a171310d364a68c0fb34d0ba944c4f24a44371ceaf610c12ff348a77c1484ffd7ec25b409db1fc3e255483569198b4bed11c090376d7efcfb4091f35784fcd3c8ea0531c035a3f9d29dbef6a6ddedb8cc09ec039665cd34d4936fd943327327e869348677bf5bffe6ac0324e875deff3b4aeeb5ebc53e29d4a8e0a48fd6015d67f615eb2377aa473308fec94a5f06dd62fa883732b56462f39c2d8aa33aba67b5eab433db2f9119e96f83bdffe260f8ed2ace3ff6c5c47027fbdabf219b3967db097c7f6bc373aa64ae1775b2a9b6519187d1eeb61661bb2dce0ddc8bfdc675dafd9e1974d8bf9268684c03fea511cebacff9ab394b3616c25f4fb41)
(br 201
(pk 8 25 0xfd3f83cfcf585c2d9e52bf47cfda90e6be0f83ee7bcfc9ca8db2d216193a95c6af2cdb23ec8e7fe3ace61e69218e41e0d694795d359eeb59c2efcebfd1f9478287f2dbbf6a7e4747f07b3f09b265fe54a1f635e20951df52f89a9da57ab1c759eb57e63f3fd1f869fedb399967f07c125f1306879abfd3eaff2c98ceaa706b5e0fdf2baa23fa95fa2790f55504b6865a8a6d8edf779aad937ce47f5fb517ea3b6c0f19e5964e47c330fa93fc862c88edfff6a31f8d57e87fff65e13ad52c2cb0c95ff237e3f7e41e1f54b2d87a62dadb65fb4ab)
(pk 8 30 0xd3354e8fd7e1dff087be13697ffea24fd27dffd6494709f92cc65f686c9a5f758b847a706c1a1767f783908d9494bfdf1ab65053fbc6eb0740bf624eb1705c7d3639efca8296fb3f082e0f44b7df6c518644913f64dfa0b733f246f22714fbc6f4fd9e5b89da75a6ed79df3c27952acfbf199547f78d2ad19ce77595642c2ca04e16669b1d6bdde76b6d8a2311fa47c07e3dd616d23b1fbf6a4156d504d8796f1813a6c2c743ea89d667e56fcca9ff1fa3c34175f6191cb6b737749189d8dedc50558ed7b3c85cff7ded83635fb712a909aa5df3cffef11c45e2990a536ad490d33f49ab6bced0b4bea96e2ad7707e10537e19b0ff4ef314be8f5fab4b6aa5d69a6c36576447df11e1341443ff5f8a4b6bbc1b19fc76a5709))))
(br 198
(br 123
(pk 8 31 0x1ab7d81959cd796bd6a2250b46528fb98e60a42c75b70f020537a94839fdb4126f010b4766b6df640b6ce1b29d7c772b85b2a13639b70d5288e23e5c145e87b755f51a886828ea8ea3551a44cd643011442f7c12835b76547375a943cebb3bc63b03d54eb4741421843a3dfe5c6ddab186cd4a3aca1e3985a8291dedb671db239a6f63137654d65b8b7632ab8e71ef41b64631868b2c314437359aa668f156b54fd1c02ee2c8c1a73805f1a68d45ed7edddc73865afa500527b230d34323ac8c6a2f5ea7ed784fbf58dbfd57c1e10d6fdf35e4dc7576dcb8b867be5a8341b179d1eef45fe5cc617b584ce4c339d1fa43bb633021d678986eb3865f569613b4e4d6aa659ce0fdbec2b3ba6590dce41ecf0c957f9)
(br 115
(pk 9 29 0x6598f869bdb6727b39c1b2b6f4ed4ac696e128eccbc5849f6527b1af2c67037b637edf7a4c278ad7a7e18e65e2e58dfc9f90f32c763539fd0aa76fd83c5ec6b437eb6f240d8b04cefac619f7a66818ca8aff0dc706cabf60b72adcc9b91da18bc6183f2b2c76d3997c6a50b75df8e508637e4becab232de1b13d8d5575b2d4a2e6936dca947cf1805f76f5185a5e9d367da39f6e048781e4f1f935550c3cb7b18c6bbe7d936a45c76c95284bb652b2c4a3e010976e35658d3f68eb796f72a926ef1836a59f9b65552df826c3161f6754aac35485adf1eededb6ddb985d055f8f0d4fc937a94270a41b496bc35c6855e2b1bdbeaec27b15cbb7db99ef6c924a1ed865764a0f0154fd8c3166da8d7a160b0ee3df9a9637abb1f36ed444c0429568bdf6bd1d9daca88553d613f1afd96127d8e6be07d2f7)
(pk 9 34 0x9a23d9667edc59357e3a57219c84313ca6df8e0a4ab7a5a9cddc3cf1f6a0a58ebddf7d876040f0fc0f13d0571df6df9907d085cc6fc84d1d3910d32e3bc49d8e5b98c8e8297bbe5d9217074986c0fa903d965b91d056bc2e4f17cec99fc8ba75b706dc72ec97e537489abeb5bf175ab1c5c33a6da637e69c6f87b6e171dad4b5637e40554d79be776c4cba7b6a71fc23a9749bccbbb97f265c781f87b512b80f27358d0ede84cbe2c5eddc2212acd974d5acb23b737d5e2aedc706c4d0aded90dd32d58ab1afe4325ecd0b2b8edbe0fb52e8ed8d4a61550bd964f4f9f920a1c4ee586e1d9227c91bdaa76faa5466b529c868d0ec71b76b70d343c21e5bc4e1d1843658b93271d76f595658bb8297ae19aadb810a2949965ecd1f529b67505fc5a54a4d023ae58bd246db44f25ef0cbd6d853463ad766a2f64d1f2aa9ce21c4cb028e4d2664a9cea02aecaa49b56315443576139a2791c41aa82db53acdd32a507fbe3aafc1e4ffd)))
(br 153
(pk 8 26 0x3be9d95e20d91f89ee1c1467be3d5e866db916358cbd47fb72170cc6bac6bc5504237d599f69c6617b36fa41a38ffcb24c9a91f8ec328f5d4cf59b706c3eeb678f5be6323a9cf6ffbf1ce354cf3ffcbac7318c6efe2d850c3d51289e33388ed5d81b995e9ed74e80d825a58ae91aa15cbb338c8ef116e06e65e24499c69e2aabd1563f54108bdaeba874bd8fc3aa8bac5e756343754a490f4c556bc4f495d0fbaceb26ef0dd52b523c0911eebab8e0fd8d70dded78ab42659b108edc3c21d665afda7c738eb5eeb5fbbb1ac57f9543b321559c7e47a14d89e5d35415d6b)
(pk 9 28 0x1dec326e7b40b223b5f835fabd937477ec99daf13f3be38c2ba8e834c6c24cbe77f7035ed7714d68fd34e5848569a646645b2ca1d30888459b28594bfbb75ae867ed48a919c6f43dc78697c89264c8cf1ac65d148b80961ac71d523ff68714706cc614b97fb1ec7647ffa657e6358d379d73c8f156d2927b59e7ebdb24ecd9ba7b5decf71d7afb4f929de2245d34df6c30a41b19ce143d784ec77e82cf2dccc65f17ee9fe4acf550fd66a86e9835a57eca99389ed54af57e219782e2958eaecccded4f6e13da66229f1d278444f2ead594c22e65ff1a9d44ca4f7665563b910baa46ff093a2bb633a9adb28fd76fceda51bba65d33fee8242443973e27e3486548430479e92443bcb8758ccc2ebf165f9db41202ae84497b9de23238349911d9b184625966c12e513cef1718c349f67933c5ebf7c16ec6eb5e9d825521127847484fa82420959ba60962df9ac671f93e18cece82352313d8de3385daf04f178d544116539ea465d54d5f84f04e65630a57a99ba690d1f)))))))
(br 155
(br 146
(br 140
(pk 8 41 0x67014d5ab714def30dd87f2596bb1a8fdab0dd4b8a6b309d9ed0ef1a0c77ba830aa68975bc8e2f16149ddce4ff6d954d93708c2b660b772c93708d856d854e7627729e7bec6d8b5d5f6bc5fdd1f0ecc5863135f0d4825d1db670ee9319c484a6189a1076ef79b61a6bcc341b8e738ede2d580b0bc6b791d12ef439b79ffe2f9dced06ef17b08eaa5952c90824a6f3334b00db5258758c9fa6b3d0616bcefc290b43dd6bdb6610b048ea8f99e9b8c64c3a3aa65d0e16f34b5e3448645e2b23a98c3ffca7798ae85bfcbb0ebf2fe9)
(br 179
(pk 5 16 0x17e0d4cb51130b331152ba67b7e4c6b792dfaff)
(br 119
(br 124
(pk 2 1 0x6713)
(br 62
(pk 5 25 0x319cee1809eee8ade310a5db5696794db2dcdb673e1f4b49bab5f6666226ff)
(br 82
(pk 5 15 0xfa9f74fccb937657f8bd7e1912ed95bc4aef)
(br 71
(pk 8 28 0x32e33dd13f4b6eadad972efb6156f1dcec7cba297f8561f1754893dc99744f3c2617db0eb9f1977b269b13bb3074ce6341479a4b56ead709ef679fb40cb19124a15b811cd362164affc584e48bb6c897779884632a90faa0ade739983ed58ac220f816318c2dff165d0be51d16f9331c2ddaea82215fa8fc745efb39d8d336ac4bdc3e265c45586e0b1d77166a43731337b04ce719fc9250d383ad70a85af16aca665fbadecf31033dd3f6512eb78959e9bd68f61b85b6e8ae4b2beefc1635c75dc0fc58850dcfcb9c8550cce059dbf394cabf1d686f359c86f54b7da8c60ada6f3355f9210df1a31f793f9a06c4665497e51f86e5f745de6ec4f3e77e155a5bc16057f933bfd9373347)
(pk 8 25 0x2e8e9745ab4237f8998833dde64dc30a2fb9091c4b8462ce2cc692ef0dc2379dd15126fb09e5058b975cdedf4e0790a94c12616b5e656e3846fb6527e2e029dfea5444ab7f8c44e2275d163e08e3211c651387c2ae6bee7eaecbb94231367fa45e278de5a644eca62ba0bdbc5e2557612a6ed32d076654d44f76fd9fdedcc4a0cf71d76d2ab29b8e71836d90496d79afc77161d3182fbbf32493e6543ef24b124979dc777f74165c49b84d992d29937337d9cfb8ef321f18264aef0bdb1b6be7ca6f35bd97cf04a76cf78c9bbfca69adb5490e505bc6156085b398c7404eee9b6aa5f69afd26e3e67)))))
(pk 8 25 0x3fc5c67779dec4ef570690bf40ac5b0cc6fc261617b784a0b9d8f9379e9b19d6f0cb9b989863d49bf1309a585c164b3b26e2462df87c5e3bca2be910b33bc0d096fca6263b5abbc6316fb576bcc30855e7e79dbcefcf0f8562fc7315fabf21ba2594c28df99b490bda73ee38c60d1e95a5af15b43385ec60d7efd4193122349ae8e0f38e5665c345dbfb38ae5d2b2f33259abfd3f433978b15e6cbfee06913299f7e22897e95d4c26687465d1f86a6386ead4d8858a1ddc338c47c4cbeef2b8b88bff21d31133b0ed99b36f1862b1d0fbbd38c4bb0fae29ced9190a48b12d64ca9b31459199))))
(br 141
(br 135
(pk 1 0 0x5d)
(br 123
(pk 5 19 0x1dbc33f91cae836ace754a7eef771db5e7b13328143b6d9184dc759)
(pk 9 34 0xaeba1f7713d0d056da8cc6e1bbc2e64684627a65be7ccb31cd0d7f0e73e05684041b659863fb16787caaba2adacca5c465ede3b07cc30051cbfcb73762895f6678ac5ecba6db24dc9ca67ebc2f62695f0c47e1c92d21e7db59af1df1c1f298ce7b4d986cb316bd8a9908fbc624cbfee09498fafc71cf8485446f310fe859e52d12e8918a8f7414b2fbca6ae35b2cc62f7b41e537d4291c47626a5c6b968bcd08e5499eea5a6b4fff282b5689159974b546a939f141d4da3c9194a6dd39d5273e98e92968c974944b97596c4473b43936937ec28a5f2af8c54c61a6f8e2ffd8011daa5677b5f551d4692872fdd17d46b1ca61e61bbcd79ed78d66219c1f967b78d0e4c0eb113d367b6bbc6d5af43bda02bf42316e937128edcddc7614d67de919c7ddce66503c1b9780aced77e5f68fce64c742189cdaf62b2dcec285f0631e38cb9d82726de2e213ee6555328fbbc422e7757a708e9b5f83c6bd5108c9b9cf2bed6706f24d79d99e463753626930631a911f2324c3977b9544dbf26eb3b2339d06923e17778bdda15df6622b9a171e8648792a91cced41ba65551a9c76262f59)))
(br 121
(br 140
(pk 7 28 0x15673987dde364630f43067ee320cbcfb14168eb508ca6cabecac4a2613158cdcee9bc5c324e12caa506f1a7ff918e5448fc93cf14d50fbc19d4d12c2a1db66189748cb9b8dfec8f6ef74da456225918da89efcb0acaa4b8ea94fcdb5f69a61ace251f0c256cf16044d6b30ca6a7136bd9e3302921f6c89e89eb)
(pk 9 33 0x3e450666ef6291c1635c2b2c92d46a64aae298b84fd4f5fbd8a31337b5ec6638eae578d24ec8e70c4083251492f98617d76c92db69df9639c7cd909714c30f84a161f06cce6da7de5df8cb15e2859ef12a7e1f0af2a3b3ee8a62999b5e090b65986298f99c29568571437d85d77b8e395bec04cfcb5d6b9a08615298b25bbe9c4f3bff2312b85a6857fc9a183ea6ee659ac4b559750523fe58cb631232c0dd32936c2f1cc6fc532b931df9263817999e1cbf3d0ce0af1abb7e5dc50b80d1879fe74374c1b197cb6b17e56e19ded5e6023f8075c2d74c1b25d3cc9dc3213798ee19371ce70179a6999337156a92a267124ce4ddb8964f69a37116b54d1954e141626195f1d69657d9f62e219582f8b14ca9617bad4370bb110df65612fe7bc238b0b89e29dc3619f3ccf097be582c676469f9659622aed52cf22ad9fe31964713c9b96a4b8b2a22ad3f614b21b9ce9ad96298bdefb5489595a47ccb59c4f0c8672d3ef24dbfc85c2332d8d4df794ebe3a867fc832c54d039e0bb3cbec6e9b633c545617bad92ec90fc4e1))
(br 117
(pk 0 0 0x0)
(br 171
(pk 9 34 0x1d6ca07d9b182b39cee9463d90794acbf962ad465fc83c3ec4157dc1cfb9d89e76a6e4927bc662e555d2b85e39846554fcbe575d5aa6c2f482b1647db6c52fa49da698eabc62577b2a2f6513d6a552bb4fd82ba68b59fd1dd9e1671c1795cb999ec0a6c2ec60f15995dcf4e39985d37f90ec9e6219c2dd372ce7b4ec4fee71d8ce71617128bc175bf5e15d6a69dc2de35bd99de6d120b769afcafb925d65a6cbfa708ed26dde15c917662db5d0262a9192924b542b98ef30b56f652b43ce1b1b6db22c3db1acbb86aac162be38ed2fa98ed5d177db5f84e730c710adffd6552b847c2ff4de93f4a2a5190565e158db55ced6f268a867d96d9861e45d83d96d7bed6ab4d6762864aa32e683f29642e16ba99218c394512ecd8a76a2ce613b4ace7196db3d741efaa0ccc59c7a53b9dc585d6a9b5d7d4ae839a71fac5ae1d239dd6a569079ccc3fa310cfddb6e3b3c9fa9b8bb36dfa4f695695caab7a69da3b5abad9648164adda28b4baffc05614c6fa85d6a0f17b6d25740273219ddd6576b9556a21aecc93)
(br 106
(br 135
(pk 5 15 0xf73daee10b986eb6da0c33b0aa4ac9665894c4ec93a5466b)
(br 181
(pk 8 29 0x1fd553452a74148e3d32e773a10f9744b292b0646e091361d63929a5fba12f520ce5615928f4374488532eba8762fc8aafc8e824ccbb3553c30a632e3aa52d0f26e58a88ad74aafb2fbbbeafcbd8e330a432aaa45e96824a610f2df959c226c796541253065f91cd3396769862bca32d1cd689159d507a4ae0947fcb17854567b2ca1d246316c5316bb3d74ec3f83fb2d2dba76a64b24371c12eab5694c1917aabb8430735bccb90d1ced22564ec3b48ec64b8770e364fe53652d2e38bcb3f938e49fc8ec1e486092c95873771590eef85c74b454d23987a581cff2926216ca77d61df0d4a0c2e093a8bc253b5bcccb3984ed2f8463b2b078b0ee2410cef3c2b71ddd8605e7917fd40f0b876530fe4652e5d2d7686e6b1ff2c2feb69ff)
(pk 8 26 0xa6fc9467b20cc42b89658250e61bf3fecf7d45eed076ed662a5c77d4accd9e2c322dae739984b52118bdf6dc5e32b6245fd965a1c7f67b2e1056293b50535b08ea094397d856e26b3fb6dd62e0c9698c467092d460ce5308dc0a46eda966baeb0f01e7fb78eecaa5a096565a98ecccca1ed75d0bcd0ef85c330d12e98f54acacf2565535c869a772f2b8aad7768ed6aeb920ad5f48dcff2590485ace2f71d6a1531b5c4303c65a5244f5d18d2ce61d6733b534eeae550b53611cec4b2d71465683218670f5d99)))
(pk 8 33 0xb033ee60f26eef5494e483b154fdaf70d344283f5ea81e4ed94d9cf60f778c79665ac8bc2316b0cf2cc6163d3d965da0b1da5856629a7b25b2cb2be0b3bcbebb845c7685ff9fe333ba330aefe82c3eba4ba53fd347a6a8ebf2a5311783d74f6d77ea4f58bea50b2180fea59e3a591765f929b079b6895af4d05729c2b4dde76becba5dc51719e2170a9a6f0ef2c16731560b5d7b2697a0c1710ad7b2d8897f900a1741bbdf6a5ff7e8c8c4ed4d0b57)))))))
(br 157
(br 146
(pk 9 35 0x7751b5ec8d6a994386e1f54832e44c6edd36878f19deac936c235e18618ec8e51d36638bd844f61f9130611f123c3c5f6d9975183d0e3d1a80f62c7edcdbd2aa4bb184efda09f7ba079b7321de1438d576698d0548b1877ae26ebbdaf13198a35eee4b84592acc5618562e6308cc24c73d291e8a12878cfda2ccd7884ee97dae4444f0635b391ea5024a72b2ec6a2fdeaa4bd26db32ed6076470e93be543dba661221e4efc343c784b742395ed4d655aed31f8cdae8fd9ea56dbdb7e6dceecdc6570c8c231eddaf595fad423e2871e96e39dadc738fae159672a1a468a29ddcf6ad32e56450f0bda7256bc2ba95bcc367a69142b11e19875d0e6bdf94eb223a69ac1eb7b3d6a4c7911fe114e561e456dbc47a63f69b6dbb8ffc3aa263d46ef2273db2347e26c2baa569654ae196ba1065ef6e9867213eedb7b5c733048d7b777876f645788ac1e359dc9ffa3f07169ca89bbdffae3187cbb06a4cce64ff59211b73b6bacf84dbe54b)
(br 121
(pk 8 27 0x2692c1f0be5af455dc4a4d73a64b2226879442a6d4b74ee4c9a19cb2c8d4ba6f2285d8a995add9249eb30e93bb909734cb4fa9d4ad2729226995726b5c9f6d89456028854dc7e1962b3532d60c92e0c5f130ba48084ecea51ab317bcb871fa6cdb6565ec7e73712910b87c0402830928ee85f27fb8987cb58304b3f08451ff55867932fe17b057849f890f646948927e681b3da64993fb7c2a450f809d58d67a8d37144381cb8f198ce8d4ad7bf)
(br 117
(pk 0 0 0x0)
(br 171
(pk 9 29 0x3189ae82df18c2ee3c2ec6a48c63177ccbac8ce267beedbed8b7e18ad8f06cc6cb6dd4613b1c7911597da4c8beb508d95b7134dc7b2cfaaf74e478be63ee754defaba7b629dcf9cad5d3925d8be3c9b726391dfb4135907f5ef629db6596bd6e921d93a51d339d46150498665ce7c1b0f91cc7deb45f9b0764f2c8f2c879cacdae1176eaa612f986452a1e783f4199735379aa2b2ae90c273b9f08d6f07e9b13659be3cb2c78b39ed72ab4bda47cd8fc31f75a6d21707a4f58cb3bca876432b864713a3826cb9adae430f26ffd415d383daecf7899ecbedccb4511e7ed794e0f22934d97eb3ac0567b0b5f6c77aab6dcb99b5e176b8ad4a5775976159654a5532e9c8c6df8e646cbaf5bed775b923c436b934bb29facc3b617c572c21a524df4a7db3b55845eb11486cbca8679db758263c8f26d784b34ae1db306ce421eb91f4aca94a8a2b8ae56c2255feffe2d4df21b6e7b37cac9fdd35e559dd7f6cdbe191e1dacaed38b22323c640da68f25da56b82eaa3389b72ae3b8f8083d6ad72aaee78564ca7055d3ad49b3c89c8a22d2ab5ae73d67f886139b95fd)
(br 182
(pk 5 16 0x354795dd625a6f2c094b984665a6d558328e25e28accb9923cf5c71edfb4ed255)
(pk 9 27 0x1f746ce583cbd1cd9e72ba5947b490785a1b2ded2ecd0790c83666f99a0d96f625896d699870eae99ec32d2cb839b2de0f1cf6e7f3bb5db3b65d6dc49060feb06a4783697b496663aaf1bbb1a7b31b3cd9eb6d9b73fb2e2fbf567656787cfdbd15f5dd661ba338f159afa41f935ac8f0f2f464d735a7e44f5a1ffc07edc4b6b9aaa99651a5b0b3dc37587c25095f71e72d78246b12d48c63e0f8fe1b2a66cc36542eeb66ba7feb9743b1f2bbff28e3c3213ecd7cae2bdc8f05dd68ffd3f598cd3e6b2ab2b4c914604aeb2e2527dddd68e3d4c95c38d9711d8d74ed7af181e19e5b099734e4cb4b3abfcfb6365dbaa6ae9ca850d8a4095eb0dd30360fd72ce3d51a641eba77832f85d376e5565433e1258919657a44e769d5a5beeb1ac1906e43c98c92b385c43f0f7ccb3507985db34aa4c90787289b8774e630f2dbba633b1585957eb7c83ee65d19d42e0f36eaacc63611559a7c8f78b8e75239af0e0f2bb65ddcbe23a1ccbedc65ccba7592ce8fc3fe1d6e37f9db8edf5491c9f655d312eea4955acfe7e8fed7770ed3e47b58d66a10ef4f63d9d5972658cac981))))))
(br 159
(br 141
(br 127
(pk 7 22 0x1b931d131c786769bceab7b0c9cef68e745099569f84cc4542ad646b2f7788aaa4cabaf43413a22a52f68bcd96b07e1c5715134200933984cf68c87802991d830245c65dc3fc9918e6450f0e71fe5)
(pk 9 29 0x3643572b231871ff9772b8d64c47890c37390bda03a4022ab391fde10b2c78e621585691d86e47f799ec36bc6aba3e64677c78b83ac519c2a45ca1e39b84a9bb6f94042a61a69a3f2f9755c4b899f98959c3e35770bbbdda5d592fc3abf6c9da33b2e5f07cec45fb6541f6b2b977b8bd9e716557a76b1ab57754319d37bead70dc321e07931ac8e9bd6a048f96e0fc7ef1628ced5b2a2df295f49641f30c76590caa09da26bbed1943ec8da5dc370f130e976c45b963e58959c47f1ed75a8c4e7de16e04ef8fd330e03f9b1adaa7383e7422e2fb5b707d6e23ac83fa4bb7e263b0cbe9bca840f8ea29ac5e68e728ce6a7439ad677d9743c1f8fc6af685dde552bad4024859722a74146a3f81b0aba616b65b751c19544f789071f905531f965ed4a71b8458a1c6ab5c7964b4c845d8103f7465c65c250af4ae32eed0b875ac4cc6691efc9d80784b6f1e3287daf0dcc309252eea370c6a149ac05677db5db29b2ba113d153e264d6a303f031e552b96429ccec9065e4d1c45c024c3d9d5431762141f86e33a9cd6b559d06fa878025b93e3389cd359ce5588ffa91f34429edde6a798eb1008c83fab69fd))
(br 121
(pk 9 27 0xf6c4c32bafc450ba3d32b39aad91b992e2b74455fc29f92d8504a657e8f27cbecad2e2285d465f2dd77b8aeeff6229a8c545dc4d275250a62a8f32ef1694cb5c4abd3da6ceb0e4788e2a996b2e9fc4c518128bc34c97708bc5ffb197055152c6b519293e2598a6e1c4b5def05247f30941513ba99355361b30aee92f75c0817d730c017b4bf191e4fda5360ac7937298857df78bb30c30c0b105f71a9ce59c9b2aff3c016e9ada4ef629959df6570bc491fd60563ce730c8a1727df63501627b5602ca9ce89d8f719cd6479cf357a4dba10eef5ea26689f74d632ec405055f604f74500aa69618a9b5e6477358d58df825f7c242975853748f865cbe0530c5ef179b5618588bc0b5c98ca8e170fbacaebf696bcc317a7e2154dde4511e8afaa748f1173867bd2d4c512bf478eaf9f39f012a6f39688cca6c62891899d988e31b53d93e22d7f9)
(br 171
(pk 8 26 0x9963a7c160f7509e54d9a33adf9013b26ada138fd5a3126e91f09808290fee07a6d7c47552e827d6bd0f1cc268e53771d2b4268e5b4cc743a4fc181328c397095c75751eb51d93788bddd1fa396d758e6d26547bccaaf18256f2fb34cb5ff91da7e4ed35b3f63da339a8fde31538ce38bf5749bdccc7d9711fde67b13cc3cae70d7c3a61625fba7db585cf6988f8c4558efb974a623ec93153dafd330bb867b66db21f7e4d2042a06ce8cdfb4e31590ee136e4fe51763d8d19db221cc87554d20129b156935da0ab59a5ce33593a876c7e533e9cd29bfa7ecc99554d26b23854ed21bf2777e53e127fb0b4bf2a70a5378e60257c0bf4431945)
(br 106
(br 102
(pk 7 16 0x9902537088607ec9ec4b6b26a3f5a989ace607a7c4bfd1cd34754667a5ceaf9f4d21bf4084f4f9acea32ef70607d8e968cb9cc08ab0bf0ad402c4b241a7c4bfd47e51cd39cea8e8903cfa91c0a5ab39f50905202de9120f877715)
(pk 9 32 0x364eb03c76a3c18a7091d9edd7f91d429875a99c24c6219c6bd654d506d12296dc763523cd3f32d36f8532758ed0ed93985acdeb65c8926e5732e2f1a8864f92d85f6fdf19fe0f7db0b48d414bf31e479de79d60f1cc76c3467d8b94ba64cbaaa9ade03387a9b65949c66344bc6c25ae7a5ac689ed75e97555a2932e2a3d9345b894ea271b6ea677c55716549f5bc3cfd2dc75c310c6a14de8628f6539f0f32e591ab4999cc39f2e539d87b623b6dda51efffc96f58e2e23ff2eb4d6a239a8ccba38bd0f279b332093f8cbb58e2438293864b6dd1d970a8320b4eccc5e3af153bac737721e3cd59b9b2ed675878a7b2120a62565cb2164b51a685cae7652311e8e0919dfaaa259ac48dbaae185a661e5e22572e55673ed97b52d078ebd5bf20f0ab86cb8e9f9a77b0128753d703f2a23d9735856f41db2f323541511ecc9621bf448c476b2ac9ab22f937ff197eb1dbdc2429c79db7540ab470a54b9961d4e9b75b434d07b6424f65712f0c3b10c12dd5bd11c3643af4d6a7ca81ebdd7048cec09c439923cebeea36ddf548f9bc743b9912e691e1e190b6b8fb32e964327ce67f3fc0db5dc35189af67f544be148bc255578ddf081))
(pk 6 13 0x1fe8f622566a32bbf4a33b0ec5ae8770934171db32baf8be12c7cd83e3a6a83c6a87d7)))))
(br 163
(br 146
(br 119
(pk 7 22 0x18b3c5995a51f74e43e5391e1fc51798a685c742c25f198b9f5d98a6885390ab563a171785bf28e156963deb8e6e82ccfdc6b89e3e44f7852d95bd9faf0594fdd1e12b12edbcfbdf44852cf79b5f5a30bdcaec9512cf5d262a23ce3f6ce5942c676bd35aecf9b29dae62dbbf)
(br 140
(pk 8 39 0x27e38e3ded2b9b1686ad04b71ee0d5878512e0296474259b3efcc473aacc63a42b79f1c88ca89372b4472a30cbc30cd5dc750e4bef0cbe90d1986ac508f6224b13dae9ad225cbaa092613891dd862cfb7f9fe15ee4b1321f18664a4b17b2af377bfcce77d785794ff11e421e5ed227256bc12b2ec475a46197b319c82e54168b0a84bf78c434ff4b36fbab5b20913655f36c4d973cff2fb3c4c4fb791e66d96932efb1f0be3a1abd310b134d7747dd)
(br 105
(pk 9 30 0xae1615422f59c1faa44db98249bb2a1c4abe354da7efb18f7bb887c6b799ef313c4cc4ea2505e2835f6891ab0c6275d27dbbafc7c457a1714b361a9cec50f29b3a937329a13fea592519714bc6ad3bca51ce4db653b2e63dcee9b8e75916d04ab5379516931189d359e4b36a3dc49586aef2f1970f0e7ef0dd35e307ab5f6b525c262c6227df94a2e54a9c257383d342d7e5904bcd12c28f83da6e6a65d36bf5edbc7385df7164094cede2937919b65e6d8b26fccdb3d05e307856ea3439b5442125b51517717303c7525bf1d42e60495d2e5ed484b5a1a93316197e176fb6f9bf34d64a5a8b77aa44c2561b1bc32e17b699350eabbeb898de1212a6eb7afb314c566f8a3251a958e7bf38ce984cb4a367911667e3d438e3770b97c4d3f43bdacffa856a88564fd7d9eb78b058f746f3291871d3bda6dd19b66b6abf287b531a9a2c8b1ea1cbb0a8bd92df3f10522b7e5e2b535a1c66442ab6963b863c856dbbd14e092b0fff16f27dd)
(pk 7 24 0x7e44f2c9ce06a5a7ed7b5c4474fcb34d9ec4c88b3ee2659fd4cb6f03486f462cf0f92d7748bd650bbea43939a5eabadffe26ade4b0f9ce229b09529d4f6d227998b186267ff7bb87c4a62575d2151a3856124773719df73594a6e5cd9e534c755e326e250d7346731752f75eee0bbaa71a96f1cb29ce354d312b0ddd4617fe4d57bf))))
(br 141
(pk 8 25 0x76b282e5f11bdaf0dd67549c9372d5dae6e5577848b52ab3ae6ed2b3894be737739bb6efc079cce7f3e5ee54139a5d84d64255703f234cdab6cbe61b4bbd744337bfc6a871da475d6db43bf2fd64690f238d5133443dc15571329b83cbe5777bb9871e4ca8c5fdba94ae3577c536f5e479cec52d32154a871113d852115b2a5ff71a986ef5d694d1f268bb132bece45edb86395b72d7fcb59fb2ab38945e7273438c565dcfb1f3ec5c35bd04ce684dbab41efc94c2932e872da1f99057bc9955197136ddde170fdbcbaae9605ce85415ca67c186a3e6fb9c47a19a0d72b2e47933b4ca9625b110a41ebd3659cdb178714e15d685ad5bc5d36dc1fa132e2f4d62b5e27f714d4a1e7723c5d326a9ceb789e9b32e76f7954baae9f)
(br 121
(br 186
(pk 7 21 0xbf26e6b2316354481735882fbcc8d4e2e4d1f6296a9f258277adb77b28891de69ac8c9ac5365e37e695dd64b15bd9342bae6dfe40cec7bb3c9b7f90a4a8bcc234fc4dee4ad7b6512cf3bb5e3e9b17e1ee4c9426be08657de33d94fc5e59c4d86573b1d34c2b9a30c5cd90aeda24279e41f593559d1b67467a6ec49f415347c66db61fc89fb30ac5bce94f39b8f)
(br 171
(pk 8 28 0x5bba64dcead785d13b60936fec8fcf655754f21e55aa5de7bedcdd66e6091f2942bb20f2dbb5d1c2947deda76ce345d519d52365013dd2d23a3d064d342ecab4812d96e6a73b936dd7cef744b58bcc2e21b6ed908d956e65fef35d7a0979ab4ea3ae18f24791f0672d936d8d287d51e8c3a1221b6e9a76dad0e85a9aad6bbdb2aba756ce344704a94754fab5a5b3f65659cc42b1699573b97c1fa6b28c2b3fb0ac9bc6d7b3c3a3eeb113bf28ea30be89dafc6f19f558fc935a87d94ce7597825269f17d32ae3a96727745ff32c71e4ebd2cb85e3aa53d)
(pk 9 25 0xdcded79ab5aed9151289999f6eee992c3e175f96473634d05b253f991f7a61d7db1b76370fe40ee1ee9a258f265cb71869d9afcd625f4cef91b15ae414c596b5f7329741566ef36ca6b7332fa1873ca8b2628f449cb156a619acc2b75498bd330a5b5c6a4c399d396d295937ac3a75e275386c6b2e4f7b432e0f2d661df2b7b05784ab0af6e3da9f64dd527dd36ced8a7c69782f666df0fe4d915da89fca83a42ad4cc528b8f1abacc30ab33bed36caf982a8f52952053f33663747e4ebcddef10af7d5a876ca6c7b4f21cde61cd376dbbeb9de4f9975735cd76334a520c5e21536a7528bbf0566dd971ee34fc8f29a4b5faca3a64478aaf415f6b6c47278baaedaa5d9553c91c3cba6f3df086db1713fb71b6271e74feac2779d2bb233bc14956356274f8633bf1ee698d990cb93bd25a622a2a15ed34d32caec97a21b236fa68e69979b75474cb97a4f1e439b0eb8a91c797557e1e5d635a52ba3)))
(br 171
(pk 9 27 0x1ecd7716709929cfdc46f0b8e7ef1b7c531513a8d867dee65196bbf343a271275269974d9796ab27d94bdfc632f6f2ce4d6dda85dde9b1483b356f3b4efa50b74cb23f1e6dd9555994a4d53693b4662a47ac9f9154ab65d94eb3d1231783f72cf20cb8afaded2ef0f8b14c3f9ed979c785cee55bf2fb1e825bae49ea9ce589d3672fcbccfa956d2e2719cb2ccee5e41b3c6717b16bc77df6bccbb6cc52f1d5390a699a10a6fcd85b5efb4d2987f284d5708d723d88df8f7b53a9457d218a3a95afed05c98a7f9545dc39f28c990ce5a5ae6ffb4c4dbdb956311f92fcaee52335e61aab2a7e7ac1d692aa94b6c79c36d9b7dce66284937ea70ddabd0732199cd3ae6104e50e9c3473bedab5e665f7c130b59d84e726ecaf38f3bb3a72bff3da269ac8c5662e9b89c1f8949a5ed785d957d95c4288fcab2b394fdcbbf52a994ab52bbd6a9f)
(pk 9 26 0xdbbf75b5118cd28ffc5e0a87bf2bd6b85b29afa417322192da1825e6f84311f52ac9fe33d78d4aa2f4c9e38f6dc1ab3eb3ae94438937e6cc29b03e95e26a954616dde66ad1ac8256a33756540f9a74f562f297f261d73f3322192f147fb3d35de57148bcf6ca25612ce2f2b0f82b07ec766151ed67a51ec3c0f61fc82bae67cd267295ce76218b37fac83e7399af54adbb5d2d36ed04f5d53cef99775a24caec83c6299a6f2cb49b66a1762e3dd6751d71eae2d0ddcdbbb506c57a7f9372193e3b52c4f6b8c5b7227fc4f06e3cb5f0984c3fe755e8b9b265dde64ac3d8277c3b536c361fca68430f23e64677a07eb96affeb11c5ceb7e47befb6337fe544383d86aa39e3d991e2c6765179f5bd6861a858ceca65c9bb861231fca6416af52dd647a7cffdb137c24790c47b6d9a645ed0cb247e110c97dc67a46db34df349bf5c620ac791ffe4a1467a4962fe16d8be72353b506caa6f2a8bc866dcd20bae7e664b3bfc0a4fe2835eeff758b95a993)))))
(br 91
(pk 0 0 0x0)
(br 165
(br 141
(pk 8 24 0x3e0c3e36e1e4771cf6a536e740f265712e871abbb177bc42ed70993306ef646176dc5e55ba57958adb8bdbee91a64ca2a872a908983ce90eae6461867327d8aef926463e76f70987e2f9ab1503ded87187dc8a4cbbab8170f23b6c8bb77789b8fb14b3146af15bdae2252bb5c8d0e4b6e3d3d991b90c8d4134b3b07e551152fe84c9315649154fce5b74b5d2a8d445641370f62a6445de570bb16347152bc41fa1d36ee9fc79fa3547e9)
(br 146
(br 135
(pk 8 22 0x17171452f0bfea1d620b570f82f333a57bf54113391c8b25fe25bf8609dbece69316a85fab14e590a5f6bf6db4a77b488ae4677e893167bb68987c569b9ab18b3250a9160bb343a29c9d4be622578b5627dc62720b356bbba1c4c3f321d2ca958c726adf51d04cb9c9dc4cce890ee2b7e485fa4d269676a54b56f63309fd4bba531cf60fce71a36dbf004f8d93325a98b1e1)
(br 119
(pk 9 28 0xcda5361607ed263cdc73af0a42339ba29dfc61dbbd483637f9beb809e6eb71f66afbf37471cdbd9eca1d41b7998f37ba7733c2315a0c8e73d56b7836d27a08ba8f1560fccda1a0fbdb6996bddf1bcb1ceea9e6ecf6b9338e1e05de825bc59e9c5dd77549e366db26e0b3b33f2b5e779b3bb3c8a9b179371dbedb6d7b2df99c33ee6bd88e73d94998f637b48f96a26ec45c7b0c846b78749bc4db4457e993bc7ae8429dd89de32a9692de4e486375e6d79999c1f867dcc618d3bbcea651ed22c129d6ade28f09cca118d2dad587d6f17afe9d75ae450f44e1d5f98cb28f6d8ecaecf6b57ae0ac1c924b2e0b6231a33d9c83b266492428ef3a168f420270ea10aa8ce594958744c2e6bf7d48bb3f4ce523c4c72c598d792b5419cb5e2f24add36191a46db1de496fdb8b8b5e5b9c87abf97d52499e9165ec9274d79e7c23620b316bdf61713a8278b6ce4cc2e0d85474bb36cc5a4f63a261504e5d0b33214493a760ee913ca47145bdb749badb549cbc662661debdf6264fc8535e1e6de78c47ca99b89)
(pk 8 31 0x16faade0fa71cbb55971c45e44cbedadea5d5daa41b2da1487fc4dbf98edbe08a15c56fa953f2c909cc7cd80fdbc48f5ab37c65c3d523b4dea5211eb57461133991989d05c8bc7088cf7a351146391a0cbe1672027df0a54b8c5973b9589b287565ab0f26f9d8d445b78e66c0a69ccb9de8d6f71d7a7d51512df52eb3722613c783ac47e6407a291ea91c4774e51e464723fa623f891fc75e8d5ed995d7436f4ea38f1df865d5455edf97fae63)))
(br 121
(br 89
(pk 0 0 0x0)
(br 127
(pk 7 25 0xd509b9d158b0f8941fa49cf759d322f7e4b3ebae82be6c5c21893f3b85129bd6762f1ce3de9f9570e98ace9bd14bac2b3988227173bdd7a4dc61eef61ea987cf23188742562f17e525ae9962bcddf84ef7483bd2bace4f2191a2a3a8c9190ea729d178652e0fb10771aeeb38958bbe73)
(pk 9 34 0x628f11e189e6bf1eca846456bc673310ce57a574deca27be2da42e2505932339cb163788e33a8d6ab22abb7dad3395d0fa7ecaeb0b8679b91f06d391836647f92223dd489dd661b3c8ed973169f836d7895f672f06246dd523fa60f555de21f05a92e2cacc341ae87d9e2506daf6233a8c2e45f9a7199799198a64b70f8e7d562ff23c500ad3b119d09c471189bc45e1cccf482c5c889499fcb174337c742a832df5c990ac49f6c51138ce0ab374d321717b15f6775f54b28558ea657a1504930944fc63f9c7d58768c4cc7bbc2c874e1d89124057999cbf7463a41b8f72b12e1776d4db5ecafb132aba709dd44896ddcf115742b8f78ada0a9dc8a64120a52e645650ac9b3c65d378a3b928cfc7013df5e3ecac5c7dfd6ce77479784e2427776cb1c74fe2dc153a10e8c3ca38219dd23a96e875e8865f36c8a8daf0bbcf5f7c1b02ec4ee746bf9b913a6e3eac6ce75113928c62574ee6733f48f87b66f332efb67b4a7eba3564b28c4645e0fdbe3dc18cbf4cc6beaea32f367232f50423efb5fc5ab5e9b6e3cc9331247e2856bd6baeadc474c9fcd787fce1)))
(br 117
(pk 0 0 0x0)
(br 171
(br 135
(pk 6 14 0x65e64332974e46df0b67e46e4df9945348c82ccd64df250792b114363b8b1f0ac2a4cfa9259a65af06c3e193db4e1)
(br 145
(pk 2 1 0xf5d)
(br 169
(pk 6 19 0x3b9edb78f5bda42a59315cb5eeb5182a77459b05aab3650cb3c7b395411d0a8e2d2d70c96e26c473)
(br 67
(pk 6 24 0x18afa93392273143c83a703eceb78ce769a46a32d53d504e75590a64676593f3942fc78ed672c9891c29758ce76c91e8e748e555996f2ce79de3359418ced7b2acf6916479da625e0b19)
(pk 9 27 0xbafc87daf1d98beaeeb4c1662ee2ad322533cd7ee9b1dba5f33d5648cba44af7847a08e1f25c2eb0b24a289f6238875b7154daded2723497d974c837e2619563c3c4a8247f7fcc93d9e7c3d5798461f6bf0bacc31de98ea91a64aad3be6a8bc59945c6df08f4f63a1b1c76c6217c36548f04bde4954c33d95fec7b7c4cbf953cb860a9d3bb14de17078ecc37593248b685ace7ba7651e816b3ae9dacb844c4a775f8f24e965423167eefc9ece5947a4298677fb2abad37b86566dc3a17fee3fbbad6f17c58e72a118bc178b13c197de33130ce63c3b215d64cc23a7a338e7294e162159535455ac84787acdc4f2a5daf3db54177dce8ce2f2ce285bcc38f27a462e9bc5322797dfe537bea17b63abd36e71250cdb3d178be768976d094ceeb3b5a6488e161295aa8ee59c976e6d986341b6b83c2e152ff88f4c56f2ab5e7b5b6a70c5ab1e348d24aa490d99fa458be262b156623d2ecdb33c542c56ca455a6f28f165cfceda3cc531c7a4515b91d47b133a2edf91e90b849f85f0c7119)))))
(pk 7 28 0xc332746723c654aa90dc99ca160fdd23123310ad33c31a896e43feb8e5d49925b30e8f2d237f099a0c55fe896730e1a599bf41b3fde8476acbaa4a5c30a5b65610f8eeb5bced78d7a39ac74dc4810c5210dd4e3d8e4cd38f673439fc39eddd61e42d0f2f43b52cad844b5bbf5d6356db2e386cb98a25b6eb0ba1d369f))))))
(br 185
(pk 0 0 0x0)
(br 167
(pk 9 34 0x1854abf7215ae38e67be1915b9aadbb6412cabf2b14d149a629916caf474677d8faa4bfa5053e611ca937a445b795599c399152e4649f2583e5fe56907dddb732e7b23ca7ad755bbc8fe5cf653848b885dab1d2b71da54abd5bc8acc454b186eeff12bbc3e6734856c38902e8fa76ad32456539c25718e2cec2ca1dee31d7e7771873caa3c5e4fdd0887d378aac34c9364fdd47bb94ac2e4991d7708ac5872dfe785336e536da299d0759916ac22d508cd56e984656617b2ab38d63b641293ec2829ee4b6a2b711613bb2af4e664aa3b5ece330a1212edd975bd9e3996b0e9b26329114d9affac663fdeddadbafc291793ecab49152496c2993f874769958a6f4cb0a7f328a4ca2e4cb9cb5310ed25db9ce56b4c7b7f8dc639559c646a9ca3238ffecf6e61b863b86a56556739c4d336f2647c6375deee5a9355a7e1db5ca14932cba1d85188fbbcba4c27dd2c83bd32aebfde6ae7fb234caf4ed2f1dd0ebdff4cb90b48ffc233ae186e73a95325ab1799cb5e1f4da6f43bbddce638cc565e3c49cf65155bb4c352873ba1b8bebb9529b8eee418e7fe57265c9fe5ef1bf32e90d)
(pk 8 30 0x6396edb6be99ce6b41914f1db8854d8cfacf6f32a95d75a423dcecd6f5d4975930cb3c35955e6cdbe9b52ea827b7b5951cd8ae9b9349c4899e18f94f1650d16f7e08f894e6be9a13ad88e78716e4536eea9f909c6db0c74b15c4c85e698e71bb8d594ca5dac88e4575836f36bcae7702db3a6623adba98d4159d311a98de653df10e7a6c73e53cda8c391ed636f065f58e0db3cd56d886eb5e39fcd5db232a83f628ecefbe6b314d9da4422db29ff85dbfcaa22e50b95cca8735c787f71997ea6aa6c353e39c830d755ad3354eaeeef131d6e5bdd52c31cca45a4e57e6bd7))))))))))
(br 174
(br 157
(br 146
(br 108
(pk 6 19 0xa977baaa1a7ea5c428e7c5012a227342eee5535e9cefd30bfc543b7cfab553966b4124689846eebe31a633586ee9bbdfaa476d2a7dda946a99)
(pk 9 37 0x36e118fe3cd3b3a65d9b7c6b1473e99bca9a8671e976acb698db39d3e5c8f59167db8e2d2e5f233a9b708f700b1e55df05df7fb19e550e65673523e0a15bb78f0b846d12d7edde829b7e3838e77b0ecb69d6ec5532e269968915de7b5eb56118ebec3c0fbf666301b5c6b8faed89bd6911e94e1fb77d844e83bb76b8551f7a775686e7507f2e5b48d2527dd2e67d7935c13aec9bb712eca457a1bef9deeed154b76d769655d018cf3f094dbc7f1c8f699ea976fc68e353f6309aa38426584ab1ee9b4406ef4d1d43aeefafdbb634bfd76e69fc7e194ec993a6fb1e5dceee7d05264ff1e7b3bb9c73df97e1ecd6731b5d757cdbafda23a0377aeb76d743a10c8324d260f74d851ee5c0c9365cc29683c2ff55b998a7d43f1a330dc055a9a9f80c7d81c785fb9de6bc3aa21cec3b60269d7088a8e85d8b84c2e4b88723f530b5c4e685db8e0377a1cd5130a878aa771dd38dca7cbb7376ee30f5efcd20575dc80cbf8f2d7233779465d3f0a8ea1c3c8feebffe13fff1cc385c0cbbae3b1b703554d21137fd98be4cdba1d1fac83c81daf322f8d4cfb8d7dbe14b))
(br 161
(br 143
(pk 6 14 0x3d3b479abdad433ef5a47acff6ba679fd26aba484a9aa96508c4fac028bf5a21405b6b56551f99a6edcee9a84eeff1cfae2655656de1)
(pk 9 26 0x8e9972e27962b7cee0e7b15bdd32476fba9b725a14bed5bb6df1ce23bf0ee9cee3c83d5239f5636f1e47afd6ed5b2a475ec7e16fb6c65f80a3f389f63b265f899c7fb5523f26eb8dbd68cdb7db651337cf6c8e3caa44ee1e21219a27cb1a4ccdbf19afd8f09c708633dbbac94c6071321d2570c9f608b44e7c7fe98f4e98e76b82bdbb639efc219c43c8b710d5a09f78f5f843d3c31aadf6acbd7b6dc8ae380ba6631e8ff84d119b6e45050876a19a716e53edfac74d1fa3df78a1955529358404629bf727695139ce3853d66dccf2e749b71369ca3dd2eb8d3c7355d33be3cbfc57b4b2722143752b2bad5cd28f29e3f23efdf52ff29b7a534ada1357053d61ffe1d6fcee633b1c5ab53b49551efb3163f1764cb1a3c90af4f66a1cb3046aaef6b9aeae1b8ecd0df20203ed87c722e5fad476db0f21f2197f846ddfb5c2e592aff821dfbfd25529a1f1932b742df8e25da1a6f0f2a5c8ec2c79ff4e2fc66946ac867387fff5d1d95d24eafab099a68435f01c09315ce7ac075397d052651a9ad91fcd0a07013ff0bae1ba94df4cb436ad5bb7b7fd))
(br 121
(pk 8 28 0x964726f7136926e251119d72e80499ae8972ca3a8771da425c8ddf84c2ee8359358ce646b29ddc61eda7cb55f011107ec8c3a27d91f7c20c83727d8de570cf7738d460c861ce1be16a24725202c8c1f9d512196dcd60787097ac6da7e68ce963c4f8795ebead89c2a46a5bbe2edcb91c05e375c784f6eca354d1d71f3211c8da49bae135725c7e0199a3aeeb74c8ce6b576299ba6c211bbbb38e35caf37767bbf)
(br 117
(pk 0 0 0x0)
(br 171
(pk 9 30 0xee16fdf6cb31e776d89b1bfb8ed5f75596a1e4d5c5097c69eaa263f0813c2619cf1ef6a4b913d5ee265fba01d723f48ef5d8f88f0bba7655a27b5d69ad0f2d44620e3c667633264fc3da183e8fb39df5cef74930f3436f1ee5a58d08c75542fa1e3d95099de51ec36fdd9b86550f28737dcb483f8f23ee96b9535af1f893dd777636fbd283bee9bd65710c326d9b79434f5852cbc733e5577b7f5cdd8bb232c8ed71fa6a51be9f85e6964ed53a963c52e435f23d9e50e0f686f6886d16ec25eb52807aefbee34cd2ca3ced6fa976297c432ab76a752ba647f75734339650ba1d3709f6eef6b2a750b864041f99a3f6508c67086c330e89c9a4856ba6967570a82436573ba65b42321d296126eed0461e71facbe4ffc49096690d7594a975e487570198debe09ededc8f6dd79e2723eb59510a6b87c8eddcfc9b84bab2b509b0ec8c07552198b3f323e18af06751f36aff09f5b5dc8e535f54deeb66a5fd)
(pk 8 20 0x1c142de75c3d6631e147a6410c1d324570cea67f14fd3ad2e43fd97c8f3521c9667e3f35dfae197dda4cb58931ec62ec75b71db091f3223e0c89c4f2d5cdecc4cb3618fc8fb38cdfe1dfd9861b965a2929f19eec8fba1d8f9bb27fac177f92c3fafdc75e57ea3dc335f4a6885491d6ec9f193bbf50eeb496ec9f1aa3f1d6547842ffab8057f97ba235c79af85322cb3e4cfd8bddba676cbd039ac076ec7f3aa1ffc4b6dff4c2dbeb9b79912db2ae3babcd1a9b71fd98ae03c3a7cfdebe386a8288c82897771640a17497daf93))))))
(br 163
(br 140
(br 66
(pk 6 20 0x3d65f2b9b742c2ef4d17889f4cf8c5990e31c8e119b2bedf0c772e9686b0998c48809095ce9d6d5189980a7e4f9b74b3ebfc8584ff728777887a22bab9b47732975b4d1fb77)
(br 146
(pk 8 25 0x344e49ea9a97d3f6469a006c3ffca996b91e2d0665069791e04bafc78b713885068c3ca9978c6a0b2f42068796a1643e5dd8a362cb74ca5a9d32e4dd918822559da2bd6b8bc84c42d2c7f8b05ddc23095cd8d38d5d36b99f1d68ae97d4a0d25f716894a8af2f188af5f932e834d345090520a7e2f7d9c82e3c1774e12b126496e48f9bc5e7dd4859a2759e7b872c4743c42670d465e3cd646824442a0f3fcebbaf8169a98859f2313be60d587959839eb9a1c1282a9e43d565650ccfaa4be69312f88dae9bd2925bbe2f934ce8d2a4b34a1d79eec9bdcbcd7157)
(br 96
(pk 8 27 0x2f2e717b7d75bb4d2202246fa824d1472fb765b42a394a46152901a7e5f549cb6ef27d666f90c1bbc4d4a55cae622d15e48617d4a853e21332e912fe106a84059f0459edc41e89a3f97f8bb3ac09d027f5a1615d1133e5b42a33df7795d1ebc9f72860dd520fcd510a152c9ce835e9971abf2ddb5c4323ffc8f1128e9f7d34ed438bcfbf615d0b452c3a8f313925af21a330f)
(pk 9 31 0x8f3b411da97c6addb4435468f5769697de34186e389869fb29cb5c34a3dbe912979b2e8718f588616c2660188f168234681b8de10f293926e1505a94b0b2823034704ba41a6705abe2fb32d4bc390b32edb0ae9d105b34c66faeb42650b44d332e338bf281ba51ca5ca45433a46d2ed11892d8d27d34d552e86dba1c9bd606c788616c3744781c370ab2a7e8710cd539c9f25c5e234e4742ba1ab8d451c74f6ed2e54e3acd0c951d8519ccbbbde35a8d4ed18617f59976de6997d0e1bfe0ee508da27206f595d0e16c20b4790976633f1e2ddb774df4eb4204169d64d3d2664d8f3e9082d119be2a8ed102d473e997d0c16e525b467b62523b4e445733fda20b628f0c7ac360a739decb80d0b6de0b4a66bc95cc971de841a9482c891e3365e694a08c3444ceb894e2a2532d097cccfa3b6f7311e1a47913ff2b448f6513cd56db091ccce88ff332e3539423cffc863b4848fbe7dfb))))
(br 108
(pk 9 36 0x18a693b38b654712341793017b8838f4f85d74e5d6871d7783a271efc9c98a1d7c6a4186a4f930c70def499ca12fd9dc96966f6a4350997f558162ec6abe5c43a1a978191e778b1abee944cb1c8c99d726776798ecd42739da0e7220f77aa45954716bbf26a9edd6729afa17a3c067d13d50c7110a3a43268eaf44a214d539bc7954e73ea9406353b45f737e4d5fe901e7d49bb405796282d8a14ea44a4c4426e77992d31787363c9faf5ddde1696d099da040217f50b97be7050eb5ddcb89f6a517b7670cabf5c8cbd316a4ed39c0c3117616bf1ac782c1e77a7695f8bc671afd595129771e475aedd8c706af4c4310a2f5eaa5bb2dc778f274e0bb0ba7021e4e53564d76edc31a97dde5901beccab15caf4f62e2173ac0853bcec82e9c531382b3c84d1db897a47936e29bdc6291b1e47d6a68ea0a5f18e70ceee7136ec0676a0a15a5c24131acb38b5a0f04a4cd5d93145a020b5bf4abf26f5beff81d7d885bd01b867b427227a1dfe2d40d89ab76a94a573974c4e4591673931d45abb49808590aa728e67e5ae94b)
(br 180
(br 106
(pk 8 30 0xc3a2313525bb6b385997049da56e153708734635c40f15025ccdeb4ed5736528f5a9d50d7c626f952a22126c792c823449bb112ef1b286c28ba0c664dc44436b834e9a103f093276b0a59cdc5c471511f2941f723c74d0d6b283c3ba584c41a4b32e68b0b89cf3e356d95cd8b0a65ca892979be1dbfedf0788de1531d19a61a20ebd4707994289bb2ebcec9524d6374c330a6f6c95c4588decf2dcc0287ff30c070f258346cddd132ea5d7c76953855451a35327d11ec5dd091f4a310d1652c06c79d1d37fc78b2fad0c96bbb674cea9aedb519f7088d3eb7c09d50a65c3ca30784664540a11e5f5b815b27d239645e9ad0c74c50bdc9a74b9da74f9ba0c741e2d)
(pk 8 21 0x7d1b337ae964a53100ebb93a6137d96febbe9aed0d4adf19b95cc2d5692e11ae4fb463a8e4de61691cdc7496ea3897331f6951e847d4eabd1cefa8e8f1ce4b9b3ae99078178f39ced4d307b444ba7c65474b097bc01b15f0d2050c54aadb00843056e6db20a6b4c9da246ffad4b3adf4ebd712daa73884d54b42d2393e76911f5bebcd2816a5af2d5acddbead32e6b3e88fd44bad52a147acdc9f62a975eb433b42d234db026b3a75a3c34bf0b4bfdf61259970f2ce020ba11503c23b6c24b4b41b94f7))
(br 188
(br 92
(pk 9 28 0x25accdb77db6699696db3696117916bb454a84c3d2319f6191ffe117772e194ba34a5c120491a72fb7d33d9f2354977d3a6a353c14877d5baad59aa1681c8d5f9d6684ba583c87846b7104e7d9d43a0a39fb932961a6888d32ecfa9e54a56f0ce7cf957151b29f31c84a8d2daa94ded7258aa2eca688b37165119a2851e371ad66237b9d37d3bd3999be793cc971ab4a692202a9885dcb691aca9cead68bec42a1d7aa923df46a2f258340dca2798a7c0d1d6169258e7723bceb8684d5528627329ae3a233fe65530ee8ff04e5692e47f48c2d39d4ad12fdc8c7ba68cbf9aea1c874b013aea347f91ecddc4f04ef34ca9534962c753a31cf36797d998bc96c2a75f80d8fdc5a2777221c368c3ac30ed431ff7f7cf985a6ce539f6cf95a1acf25455c4bf069f2efca42d0973393719f02ae80da28408ee91e67c971d4b59e4638c327da27c937014722301b3c9aaad531517a5d3aafcbeb084f92d96ebfc4329bf34e1f9ba85944329cc8c5ba2a7fbb4721a069d1074ea909b8b5917b2b483411ff813852d53e5390df627e1ca353834d4137fa856b5853aace54584230b73c81a22169d8f03404faf34619feeeba3c8e91e9f1f2fa218793)
(br 52
(pk 8 23 0x46c380d5a46c53ed39dfa6468960d8711a1f4647834e91e01c3aa268526f4b9b8667c31dfe539682d32ff90cee5eb2ffb0ae8238f16068e8671f7eaf6d5b4eeba177d8cc3dfe033e8865b5ae13d3e4ba5308ce6f2265d52030b8d597fdf665ce5a21f4c82c16e996ea93a93e634ed114fdc0ca799663db1eca435d23cb710d970a1c031c9f1f4e6b4cb517e50ed703c1426962652c3426223380cc310cf96884cd4ea18e776cee539971d6566db6b9b6d7ff074946391e118b11a8e479c869dee8e70df847a9b428e34e7deda95957422cf80c47a7c340dbf098942dea591cff066f849631c53068794e18e10c994c9665e64bf610b4cb915)
(br 103
(pk 5 11 0x1feef6dbb84f0acf21719c84edbd102eb395239aedb1f)
(br 60
(pk 8 21 0x6887f47bb09f444062d40fec097460a8977d730ef138cbbb87905f18a6569a32dee777c84f2903e1cfa772243834ed76258975db5c8499db063d38a6f601ff87434fa6a36d5de111218430c71a8fa9f1189610fa68ef302e19732684e33397f94fb8872d1536d2d11d1a23829db25a8dfb1d1da14a50ca610ccb98f7053a67b0a8e8863325690949e884336d7a993e8866a23309baae1fd5961cdc43a1f74cf9db6792a89a25e359b853ee8713449f27d9d27d1a770fc1424fb07d4c4aee0746069ec4595a4848ef31da75b64fbfcee062361c8f219f69415130b80d51)
(pk 9 29 0x7c81def46e18527c8b5a201a2b4641463a382b66e70c150d07d7612fb94684470d346cdcd54d9bc997faf762710b33bd38639daca7222b3704b49dd2c2a149468e2d2a26a83f291da828ea7566e0fa57985c08cf90c7a3239aaa5775335cceb466caf19a2e42f952b431c168794c8eb373554afa2b7eaada3bb1069cdf28668e9779da650dc87a0adaca1752b290f95133e18f2d05cc35502deea723e5a74d9a69a9474dce8b1bca884617db1f40d653862a18e9aa93d9f49a18e7deda1f2123fbcb418e26544743e253da1f091ebf690690a6b6db13855ff5d95d951222a2bf111a92d9809c8f3eaffd763a7b110bf4c2133db06beaff29867d3bf1d08750c533d8ef48c3aff5eafccf9c83454eec23a44e9c3a69fe7d2a8bdd310ccd7e1f46131d69616bab51c3a5506909d948872d25f99f514d378793a91cfb4672388cfcc7d0f09c39e7067fa5886d7a514617ee356889e222f3e92d9aef4392c8fc2131dca9ffb)))))
(br 106
(pk 8 32 0x5efc974c316c283d06cac2fb26efcd3c79848543b9b974d466d65a83d94a1ca716baca9372b54cb598e3387542dadae56910b497258ad41af45f055d13c0532177d888854f85d8280c7cd1651e1a2d4ce0a074d27dae2f0685a2ec15ae9a0d351107be874c976127d4705652bc83df933e2f59ca8a977dcb44790cb516ae2b39cbcd1799743b2ac3fe05da6f1e9aa9439ceca4b10d841a831788559dda12853a4fabb0267c2edf42e237b3c92e67b51af25359c3510aa313c9f179973b7a6090b8f06bf2ff17b14e759d069a20b09e7ced615b9825292360a5d168cd2c31c1efbeebef1bac4a5531)
(br 92
(br 212
(br 146
(pk 8 28 0x1f2f3ea35eb296d8675acaa5c6891b2aef08c2d0c5671e7220d9e51783f39c16b11ce8929dc2d43a5cc4c95b1f4ea3438918a4254b1d0d6685973e02d25cea8a546bf32e313f98051d6b5866dd3af496a329bcd9a68c4e65c46f43a947423688754fa2d7777d71344c3014e7ccba6bcc23652ae214d1bc028296181824650db64b9864a44a59752804f4e65d0e38a96b88463a75038256d27e65c12eeadcf23bbcfb295ac308c20d71dcc8d23cc4ee96bf3edd)
(pk 9 24 0xca6545db080d1e39dda0d6c995f3014b558bb25dc81a2e0ea9c1852f957d32ac58debd0a625cab29710b834068f425dacea939c06ca174273cfb0a44e554796768bb506339232b8875447de59cd17374ba0d7fb3ca3c3125d1ec6f23594846d12ee68037233429a468e8860c5517618661753613ea69889eba9f16e2998d427c9ce12f346706b3df91f8a7f90c0425dec5eb762d798e26b5e4b68876c1384bb54169f2746a811e50cb6bcceb44f61a068dc5da3a0b586a6ca8e4081af639219f38de25204ee5db6f365d9f0c4e72a21105866540a25c8d2da19f427394bf23ebb4caee60e8b4cbb4529075981137553443595742f34c6dd69f48d70dae73a949f610755cf804ec6d3cacf5ae187559f29ae9aa29d285ce7a71c90a58176672ba5d1673aa49f01028addb3e8cf296ea95b3793e2b474d511be9e4cb93e090bb6ca74ed770c53bea344374bf171a501534975c4a94786f7))
(pk 8 25 0x4b77379de7ecbd47823f6ccbfc2dcf64fafa1706b29cb89d67355a5b68f0a40363d7e9a7da5dc36ba7c960f6c9cbcdaee183773355b7f647b0cdb12e149aacfd691e3a4a14f959bb2aca69435df7ed0ee1a8db6d9469b992e6949f67dd13641a05062291d235de7dcabb8b47716817fdb32588de16cf26182ad65ce3ee4607cd26eb85a46d6a95a2028c729732e72e1a8c1a6a9ce4f80aef29ef261a686384843343b854a029dc31e3ca54f82d7d063e8dd031c5a11ab42556f703))
(pk 9 27 0x3ac7d0d7acc3313a71eccd14a49f5d1ef08866e77e9bdde6d905fa5ae6968fe4094b19c78edf68eb4a5f947bcd7e7570dae0b7a6f6218faf992ce2629d69421afdddb3841e4d9ff7d722fc16f5ae85d0ea5c433b5ddaee58addbfc59a72593ee70d4f6a5479d2e8bdba354b0bc757965346fd88e4c70863474a7d0bb4ca6c79795191df5049d7d563afe44f3eaf4178f1f7088963deccbd334d2976c6ac56892dc377a7d084cdeeec92dffa1bbd327d1a9a2e4d1dcc9f8b82ee7654ed35cebdd9f6b51e1d6b52d654f975a65884b1c438d1a3d1d7f948bd3a3175049f53216ffedd92f469712c6216a3b5e94d0d5adcc6aef0bb2a9f32ab68119d5fed8cba525690fa4b24cf59551e654f908eab5e9ce9fc7bfc1f4b23e94a3d2d73a313a94bffdfa9934c5fe4b39ee1a3bd1afcf68705bd3635e67d5211d749d1a22d43e52666e3a09db129dcc0285da32d1edf4ee8fa5186bab68c7)))))))
(br 165
(br 145
(pk 8 33 0x47a3c2fdd087c2d3b5a217ddc247d7605f091e4265c980c3ef30dda3c73efbca39bd4a418eaa8750e7617ab83dd6211b6dd4df946a9223954c2f63571d24760f47e910f05246bf1a709dbfa04cbd2dac1343c30d6ae2f14784764c2d655fbf458d6995a85afabcd918d60639a3d844b450a83dc8a364784372f8e60c82e970cd6bf0b0fcd26ffe82f860b40fab37d1c995778d3a6e1ea242fa1bee7f5b6e9a642a7e93213ce3d4a52e503bb8e91)
(br 169
(pk 8 25 0xdba5a3d01a0aeb79edafcc607063afce831c6efaa5b801babf2157db1a1e5e616baced11cbbb099662df6e9b8e3896ff50c86dc89ca6385a4ca0bbed0c7bb6591cced22f7059947664232dc8e3d7d528f7639915084c31f48cc8f1cd32cad2a9319657e2ced7d8d47cdf0afe8cd943e4579b6e9f07bf507e1a0033a1657efc77d5d2374c734ca63bbcdf018e684eee42af336cd3c765215397ea676e132461d51cfc922274272cad2f3070e7bb334b)
(br 178
(pk 8 33 0x37c7b22028c7063f1cb6a7e71fec12469b72d3283d3aa4fd26fe60c74a4fd033ecdbe15d13716355fb4a105eec2665f866db938e9619b8f327b0c7111d8e2246d58f7b77d497b672a92344b42fbc2314a5c35f897bb27fb8fbca5d4253ede9738e4f92dbe8e258edd17d92970d7c4f9dd2ce61e6969912e18efb4791d088ab8629cd2d7e66fb38f324c9319edc18ee49f7e8dca70ebe446772ea3c0379b1424dd0e9fbec6abf1d1f044f64b3e57ab384676b8e8fdf6ece3ab91d9f1334e149294dedda3df5594b867687c67c71cca7f339169c76119fbf6dddd37b48e47c961e6ad323ac605ad139db806d14dc871f0eac8edbafb09af90818f94745e423b35a1ce671db79f888d4dba653e311d4c8e2ef5d6d8d5f65f35a1dde3c63a5bb0d)
(pk 8 38 0x6dc6399f2490863e18f0b98c77dc6735846bbb60fcc37d8749421c24cae0b551ab86a820d463a3c767725c2523562846744b8d2342ca899da71ef496e526ffdb310f583c31ed89fe9e6e410a8f6dfbb753c9754e4c6077d52a87959b99f252e18dc11d2e124890813b6e73b6e19b65d52a9cb6ff90f263079b7fa2da94b56a3798fecb9dc6261a722354fc2c737dbf47c269f0a77712baca78f4c776d27dfa2673b646eddf40dff434c2b7088e5542d186d4996bc31976dc3418e6a33eb0cf6efa6298aeb6d051c48d0397dbe11db89827d795334f984e3b2e39837ecae16611343941698d197cad587c27dcb2798dcd5edc34eee5f90b14e53edccbb13f331cdb9ae0df574c3c9de6226ca3bf78b3a35de9bfe60731a6b0be1a14b05e7dbeed87d940e0f61bf))))
(br 173
(pk 8 26 0x3cd0876bb840eb76342dfaff3b44ddc155fb089879fa962dd8c12bfddd8de3a3831cea0a7e9887696bc9daff1da4c6285e74a3a685ac3137cee74c498b2878e9639ce6355144690e94784ffc7f235792fa593edb7d4ed7f8e69484c3e94d62225f9831efd6aad61fc83558d2bfc5b9d875fe9f29749ff790c92979afc84d6b56111a30aedd4be9bdf5799157951b14b7ffe4ffeb07a3c637eb5697ea6ab42d0a869fee426650f6dad585466b5688eddab)
(br 161
(br 145
(br 121
(pk 5 13 0x9adf5194c8e399116e380b5611bd05a3d14aebf)
(br 135
(pk 8 28 0x26f2b5467f7d50b1a47c722b65ace39c44a7562534b8ae03e18e7971c76adcda9462d0c9c7db7f8e98796adadfe16b2ad9db84c57ffa507fe383c3f386dbcd005b6573db575a67db751a94e7c2d19f455f38e7fab9c7eb6dcd6f689a489b9cf83b441dfff4c1487eb9c7691323a64a63d51a975e81cff56ecb6d4a44b503f38e2c1901976a510ae98320373ffd388e14f5da45e0fc79461b839d3faa5775a194d11e38d2d7e3878476b83d28e3ffd39955f6dfd9db42d34aa4a3e9b5cad52e7cf6d0be39c3d59c776d8280f4a71dab54d394e7a74c7f1a46194d6897555273e07dbdf)
(pk 9 28 0x4d26b865689a8bc7490b9cf9be2d0d2382b5174d4e5dd9d729c0716c78d583a9f14e38dc9be105c3cde84c8807c3b6027116b5280e047670c73fb6235c71d91ab3739f52eca9177dd3df1237d48ac6b3cb4f1ef9f2e827f343ee53abb14a7466dada22d694e04add9025d37d91c8ad90a4a6576f9cf99f0582d5455ba653931a84fac0723e55f877a4afc73b9d326eb03864a639edeb871392ab764233e4d5130dc1fb446bf5986ef6897db70f54f9d2fa965bedb9a136c852a31cc8d52e533e5cb82eaedb7b4e3acf4e3d1b3aecf947f528d14e39d347518fe534d3e5c36cbea071e85245234d55d04b6e34be9482c3b62499ac06ef3bc5dc795c38f4e14ba7ae1bb2a3cb200bbeeed929d668cdb0325257170985cc35f0057f48e397d4edb276706407d7451ae4a407b2df1fcb26a825f8ee768cd82877688c813eb81dd65732cd47b4885355f5228b40b6db2b2aee65e9bada4ca4f5cbfdf0fff520aa36f8fe2d013d3d28e3a28e622edc2952ee91b7cb23bb3e52d41713f4c6935f1a557d4b3c76dcf973e4dcee594d0cb487d5677c9baca696ed91ff0c5771175c4dab0709189b873709acae3b1199)))
(br 169
(pk 8 22 0x76dfd0fcdb885b736fbe2c2d067282f14f639cec470b7f489fb0536e8a0fffbf53f43c1a3143fbf03f03f68f0185a551d9f2ef758582d720ffe888997e0f479c7225f1cfb89bfebb70b6d398a45f67216bad7414de53db1c78f427e90a3c6defdfae1b97695413dec9fa8b0523df69f3f40b305df4dcb8fe471d5aabf38ec68fe2796c4ea5c0f4e03c15fad736cea4fb5c14bdd4128dae7a75b5c0914fd6b9afd33a794a7014f8a0a191a5c3708f75f81bf522edcdb1d45b6fbe650b57e38e370cedc233aecec50b0fff)
(br 201
(pk 0 0 0x0)
(br 175
(pk 9 24 0x5fb7d056dc9bc989183f1d9545b85fbf05f1dbf354b9dc883b234e32ebedc8f0b2618f86dbaa8ef343f36ed74d1323fbb561b8384a2670e3cef166df150e136c4c48d053191f4e0fc765575541358d4164218ef691a3feda7e73b71cc48da894c6a56c149a8a0f1dd6e7220ab73b1347b281e7b6efbbd8c29eb7b8387371cd95353863db6a22fee56fd9b61629387be655c7539da559b6a74d7d4cf897e918e5beee16e7228be1edb9c73955bf66538980c8594aea3c8a576dfac57652fb6edf7d496d69d7350517d149a6a6675b6e0e65a8203879dd85d6c62108ed89998b3ed553e75a6937edc342ec323a5caae5ae3b6ace3d6999c7dfbf779f64cbfba6c8b9345fbf5719bec6e4dc2135d17d55c75fa3cae0bcd778b01115b257eb007e3889aa45ad415b2469d326249761f84cabf523db6e98dcdb664b412590b13c88b5122cd09e5418fae26ecd2e02703b738e75cd2bbdf1ffd)
(pk 8 31 0x3f95649346f599f38ec6db05b6f50a13dccbe3904efa8b7e9809d47f54bd5550bbe19154e21437ff01e6f3f2d5316d326a9ea416d65196f1e35c4dd3538850dd1ea3ffd23596e77ad660eb47fed5be46dffcf40b05ffcfd8a9a26a8526e74c668f039b686437576e9bab5d376ee180e92ae09ab80c17b6d6fb10516661352ea73a631dd5a89056b33e457daf8dbd39efe90826ccad5f18f6db777955240ee9aced717ae95c326bbfdb69bdc333134dca5d4d29f6eff336de11376ffa3a998b29df9429f)))))
(br 155
(br 141
(pk 6 28 0x3ac5a1f5e5de3b3d9976d9c307c3f9536fe65671979bded7d5b6a939c74f6d1778eda44c2fc7217732afb977f99485e6991cc0807f505)
(pk 9 28 0x3d83f7e57758fe1cff24b421f942ae39ac83beff69f81dfcbff8ed26662fd0218aba570162846221fc955de9fb2b3691dbfc32fd032fc7310e241ead05bf1c2cccc403bfa53f2d731212bccbbe56dbfd5267de67385a2f34b2b305a590a6405ae7301e2c61dfbedf90b89873ee52abaa402169c531ce39fdaef670d336a4cb2ead18e1cc2418f7a04c557e1f56b9736d10e9f08a6657e876ca2f56bf52c9b085afde6ed058677e1699c582b9733e15798c732b795a8099710cba1cd085df7dc20bb74afabcf2313297e6e095eb09daad5f15cc51d25bf5cb998c79a6b38e42b56d99af4ef3219bad3d5629daef2aad4ae3be39d7feca06fd69610176d95d75f55ed3a6492cfb87c237eb4b2cfd341643b2309d86484233d80b2b65fe9afd69fb15c5a24ec9dffc860ae43299d42f4ad465dc768986f18850b8ebd6e9999c71684ed7e863b0bffcc96807cd3f5a9b603a774d4a150cf326b5f3143d8b32e76bad74e3870c05997667d320abfc97eebbb74e18efb15c461f6938fe60b9a217721843169cc21a6998791))
(pk 9 29 0x37c65ce3edd8568869c724edd55dec2618f197fb0353f721cd4c5e573289a7c47c9ee1cfac0d75986d1252576ddc73b546c2a6f777dbea956fc311cc34677775a6f27c7cdf2f80db71cd9addd676b56a73dad34de6a864bc8d5bfff37f6e7ff774c74e395dbedbbbcc86abf6636e1e31c66ff26333fd4f6c53d229f8e0e868bae806454736eed037b87c9da31aa23da6f622a654ccbfe7fabb4806cd2c71d88cce6eb19c8ea7691f2643bdd468f5fa114645478e6f31676e75d6049932aab495c76935f9c90baf5c3507e62ff1b77ff586aaa5f3b524352591c04ecff2dcbb7da6f5a6590fbbd744c11c7869ec1f099da4929ee298077965799296cb234783d32df6db320c960fccc42a11de65d6537db143265ff0fae9c7665720e3e7e9fa52b5f52b5c70d6b03a74eb7a5212b93e33dfeeeb33ef31ff4bb73b9d8cdbf3221423045a5db8eb7f294aeeff4787c84b202c475885a5d265c5eb556b091)))))))
(br 110
(pk 0 0 0x0)
(br 178
(br 163
(br 102
(br 124
(pk 6 16 0x17c1b0a95919863c2d6aef59c43c23a9953858bf1e5752e0b49a69b43426141b2fb81a1e07b904e3ca2bf)
(pk 9 28 0xeee9bd0ed959c2edcc9abf0692c6718e33fb632e627052ed58e46af25e56d0522fc33a59ea9adcd4632f4e6b4794f87cc638a743e8665ee6355fa396385fb8cbbb93e8765de44732ebced96d0315be67c8ebc654467105dca9775fb09a5ea72ef8312e5388c425101ab6b5c3c2dacf9f2ad11bc4b8c76885f23838173c3d51c84f912e65c1eae2baa58ef352ea7016dab424a5dd42e060b8f2fddf09c84669a179b8be9429b602aea8baa46a5cc04f706b3e58eee0d4707ddc04c34ecf9a61d58a3c6382c9f04de831c4f063de90f84e52c4f889440c7bdd91d51ec21e0c721c18ebe7682534df2175732da14f996f610145f6111805cf4385ddc97df20d842fe1a72a28943bb8e8a227c5fc31e4787a6934fc429a23c750b64836f9312dcbb828de4edd7c20884d0ecba843b2260128de874c4cbd7a31976f9beebb66df98043d7fb70bf06db80c0289b08bc7aeedb67c0d6de976e65b4ee3e568c75fa7e0f991a19798aa412871a9ce8311d0ecb0d0977265ac9964ccb99196069f8d44ce76f846219901552ad393d4638cf96431c581aed1090c26de8c7bf57))
(br 118
(br 140
(pk 7 22 0x1a4c25ae7c7a5abcbcdb999858f918ed719fbe23d38eef88f4b95107a1d2d05f9be4cf2051352920831c77440681d34df2baa11df2a5c31e9e48f06ee66e77932e0b6968b5c068732e8f7990f7b102c9f1688666d2d96db14d633b44cb8451cbaadcce74323ccfec069c9ea33a0dbff7e3)
(pk 9 32 0x46db773d8257a0a68d4c7aeda1ef4ee192e628b3377d4293bc461dfb010e9105e461d47035dc7907b64fcf83546f576c8d99b91d7ad91112c588618878599bc647e952dfbb804d1d385d8e96a9934c25da2a55e5ec84674d23db3f6ef144cb89e144ef53476d897323a5bdc31d75425f71ce93458afde30694d9f1474b85b6546f4b4e7ccbacdd94a13b3c97fe30c72c7eff31df6acabf3115625cef5fbbb444ba8df9e250f9b8a74a1719d12048144df65e30cdde67d97e4b61331d51180a8978cf50b863bbb33703427fd077c0686623778f11f91bb5358409eeac52d5ea6909ead125b0999a3dc0ccf297a30a28eee03a588e4f11c3419bbbede96b65b6125731cb4ade219869ac20d77e8f9efb429297c97e06c79899f10da23b70963deb51049f211bbee628fcc10e3f733e5dc5048f4f2214783562fabbdfb76bd2599e3408e3c4f5e824504cb9f2d0ced3cfec7aed92ccd512f75ccb13d99b81d7ac6b5c7c941539a1f71713bfcc0d0f52b6444964d66768b53f))
(br 94
(br 165
(pk 6 17 0x17a37d0b5b7cc463b77e6479332dea11ee1d05c333e123d8b43e4891a7a80631ce8df8f0f918eeedcd8bda7327c7aa5839ef92d1c2f25bb89beccf86842742fb7)
(br 57
(pk 9 32 0x5efd0e2189b5131774d9e6e7069e64471e594f7a4fc7936f3036fd942eed1fe7a9f71ecb4d91bf56293ef635b145ebd176590bb767ab29db349b473beb97e79efcc91e47b36931651cbed67016e626c79ccdb2f99be399bef0b91c24bf031c1afa80c79edc673ef6b449f779bfdc4323e6c21ccb5c3c78e6cbf0490b76d706b49c6bd26e3c8e262911fbc9b9937631c2e46f00df9f2f8127fc797662d14c93eef0fc8f2fc430f27c1a22cb6ba6d7a054fc0f2f2a6d75f909ec44ff0d4c8d49f5e91f6e0c708f5af36dc7a84303df531b77ce7923d6d00fbc26bf96b5c530a5dedcccfb2db70936eef994ff646b146332f3d85e53098f6ecf5a75e49f37e65b7db2f4ed4b32b49c8cbdba9d6a0fff3ba134f78ce6dae2fdf9fe31ca228c63bb91e1e996b83435ca26dd8ed7ab4506330c76265219953e3efba0d0818e330f6527df283010b9b5cdf09cf21abba589f21289fa0ec91fde73)
(br 75
(pk 8 26 0x17e17c53fb8f6618b36dc3c72f523cdf2983ce5ec457a2d96dd831c1e1ad719bec9c7a1c371a9088b5df6cf2028e3534fdb76585e52fc6f83d9c7b5cb26dea45c413df44a11ab76cb18868cd7ef51b76f9c87a6f2c9088b2c2f2849f643e323c53a98c778d527a83d676b835bb2f084590c6fa14f8c55226033ec06ddb7365b5d0837b994cb429637de6bf078e62cde8a23b1ecb17168873688dc66f53282d4c8613db86a1bfe7d8842f282efd96f199884bc5c4bf771b8d60cff6d9349b5dbb25b2db98bd3f3b5a22e31ef)
(pk 9 22 0x9b07ae4f527c962f3321a6cffee73863afd96177342ec3466849a0d2f27e3cdd8f9092f93edf25999ce523dfed74183467179bf94964f8e34d874d88e4fe58a4ca4b17ace6606df9ea83769962143717f0652edf18e23edc040def03e1dbb1766dd9ba8375fbb4478f0677ca0fbb103234cb32868cdff4a4f8585c5f03d994ea51673b2c0f4fb6e4d0d36e8f1e79bfc4f8685cbc169b06eec20a6c992c9b1d53d5ffae06f78bf5f239c9964204df8199bbc2fe50c4119c8f0297e233cc5a01b34b5f2260c7063cd16ae6d762a880629df8c435ae1713776799937ccfb6e144a714e0fbe0626170926fbc47dcc33f5aa64dde49626d7c18e9681b6e17f329c04edc0de66dc34ff28bb913cf5ca706385cd7e6d7146f4df99db08ecf3d9ea3adb93ee273b59496ff3490ad734b6ea76cb14fc8f21831dfe0fee06162673))))
(br 186
(pk 8 34 0xbc9d037988834670a431d3f133288f7de696ab9a24d3a233b4378c89fb104bf0b9b773ed94855cdde1492c5fc2a885f7cbfc31d50a4a5a1bbcd32d4f902a7e17dc69a6b1d3618ed0aa85252a5ccf90a5aeef3031de6c5a37e8de53bee9737eb4d52599f542929ccdc504f3dcc47af835febf3b5a14cfae82a579a698a0aa152d25214ab9a974fdf65fcdbbada4deb94b92d7185a74ad4727edfbc8be094dbbed84fc79892cff5f6d91d791042d6b8e9309bbed44fad8f6a031eaf2476dedf3db257)
(br 202
(pk 5 21 0xdf3bf7c37bc046acb3be7ef6f968a9e5b985d791ef6e77f0a19875c31c0334cdb97bed7e03)
(br 86
(br 222
(pk 8 20 0x308383d345179d1edc39a1036ce65c428e1972383b8ceebf32e03eddfebd6589ef69c40f7a8c4880568bb8462601d69ec268e045f034e6292b41ef367c08b132ebf4dd3f7718e01efc31e6cd2f317acf91ddc5a6535cd37de18c185863825d7d34c31d5cde319f11c79c9b6512ceed448cf8784defc2f440780b5152e3118e96a6e4c030c733e05b9e41e4b1d26f18a2f32975f93776aa20b0970469b8e6ca55ce3db74df781cec71e9d25b29064d675ea383b60c1edbd2ea379b7ee01718f55a96bcdb65f09df)
(pk 8 34 0x74ee55b5c94b445445aad29767c05027ec263577655fd1bc39ee60480d38eebd65afdecd72b9cb4050b1d5e8464a550aa5d372616873bc873339fff6cb4fcdb8c4ebe6dc823b6fc2afb848639b710ee6169ea0d0c7ef15bbecfa347188326a7777784e790624d35a427fe16282dccb6afd066f83ddacb38d3f09779e318e3f41095fb511e01563a94841c45a25fdf65b5c89a708628859ec442d779cdb98a404dfcd9de6165693adcd4e066dd36ee167b3a813075f9ac7a9b969ec717b5de67c2dcf63a0e851eb8667c053794e477c48c6f9d53a39290919fbd0eeb851dcd79db10821dbdf3d54bbed967423ef8681a96a37ace33e0723b867b39468be948918748eb39c88fd47a8a5ed6e618e4f17d66e0356b2bc6cb1106afd9e4ed52e06edd36d1f3))
(pk 7 25 0x39a3b3c933476f7c7ce8600f7e971c3b7fdb2e25f65f3b4aefa9c8349ed7027732b5b991c5c37ce84de4023aa26d1da14be1242a5c4bedc2b9d509ed8a40d499d56e61328d3c9851d5dc4099cce51e9b5f9c6bc95e2463818ef9fd0444934da7e3388dedc56abf2fb44ed2b863a34a76f8757b43b5c63af46fb8da2ca53f019a1edc31d4f6f0eee2fbef0ae75be2d1de31c18ee37df9bb83de3)))))))
(br 165
(br 141
(pk 8 28 0x7e989ac1bec7c377a8bd96dbbc5363139e92f89bbbea13990d536fd571d964ed0d41e13db9eddd36e44352218f5293e37d1e9f4c9be208bc1b1127cbe1ff6e470e7bb621dfd8cb93fc70bd1f36313b5be229b57114766b94621e6c4e8c597b524c3873b3bf3e2cd732fbc630cdf35933b7138c3ee3b6e937b2a14fce43187130b327bab8c41f965495dc9ef1da1979a65759638c0dc71f4b)
(br 146
(pk 9 31 0x8f1eac47cd6831d658c596bf7e21b57d8e4bce38b8ecaef1b144d5271d7bae0b775e8982c7f762fc5986032b8e308cc32283cbfe3aa5897fb7377e31ab7f281e108e63ecb62bd1795f483f9c711dd5f77ef51ebbaadcd7a17131da3d95b735b5f6c22e92bf79dcd3bb659eabd1ea06ef2bf89bee395e64441d9bee3b1456dc622f993bc7fb78b3945fcb266f4b3f7167c41ed0cf11ac2d5259186be46cd8bf7e3f898c30f0bbb84b86edbdb82ea7ca3538e78b6eee3fb2cdcc8c31f045f20b45df1172e3d9845df0586c62e36dd8a65acb5cd60f7880f02c79b799116ed7a650cbee86efb89b4976bf0891e44b3f8a33b8e679d9de75489623eb36264b91ef6539fd7fb611e5d89e788adc6e7128e47b7fc60be53c4a93bb797e2305807955c5244bbcd7ecb770e88897dbb5cc6e9dcd3bee38e61cc5a7e118f4481bcb1f23c8fcf08ccfafddc8aba1f84df391fdb70198965f57707c5c0db6e39d262cc3b7726a536f320b96f6df48987d323fbed4f26987e38c3bf0bc1b6dd32719b7c374e3b7c45bf3ab7662d226a5da19c6f36dc58373169391357fd)
(br 151
(br 188
(pk 8 20 0x3154bdd15d14c3131a463dedbed9f1b6f6a768bdafb131705f1c58e4dc857ed2db7d9159f4736ccba34968964722b495c1ffbb1c3a8d5e8431d3dedb8e2291a311f0f2d2fd52e7b5ecc203ba69bf2eabd38484523aea8db2184ba83ef112c2598091d2288b8f4ef1a792e91694a5c09168b3711a28cffd52d652ae2176896d1154a22e92f89b3fec96ed86f8e4b7891dde62f72f47326a7907aba44ddb6cc66c5bf3c51a7513efd2123445668378889ddd6944567898e61b1d40e7e9107d89991a4de9c0b76999d55242d2396781b8e84e6886c4e972c762a9717a9d09ddcefb60d98a4c47e6e1346dd1e24bc2cf693330d7e33fb6bef903fa2fb330b99f2b91a45f3)
(pk 8 21 0xfe84e1683e734fc2c1151c5a175733cafb98ae4dddb63906a165bfee9635e20bf490c9f3ea21ab98d17a107b0862cc3e0f03fd20f8b348485eaf7e18e1d2c1f10d6f6b96ea92585dde0cbdb1aa518eec7a0ec30f83c17bb19a593e35213bb4ddfd8b37e2ac4b7230d7f8a6207c59da620707e797e7312d5fbf1c4710c25abb3ebf13297f1774fc8afab6c3e17ba5bc77399f95d2c4df60ee92b90c25c460bf8991ed8a7471d5f9889ac74cc493fcf05c2c2323b48998b6f08c3dce59e733b88a2e6257528ae734497e1739b7838e3b08b690b8e38bef1cce3b3d88f9dc1693a225ce308d52b7811996c5d10b67e591798acea9419273d1ce6fdef33445c3393ba1b03ccf928317aa4ae3527c67d092cee2ed26605a4525ede5d26fb0e6c35f))
(br 177
(pk 0 0 0x0)
(br 171
(pk 9 29 0x2c65f08e2fa8f15f2ff89ed37b4e17d82cbc1262e3853be6dba817e6c305b58730fc174a612bfe93e3e4cb937beccfdf6867b4a3cc77c9f3c509becc422e5f309cd7494b42be5b98246fe7f99eddb8942838374e0fa8eefe116662336d4e33118523885db76522ecf116b8e097dbfb54a8e390be62cc47b8e6a81c85f69eae79984b8cecf5f19fd3849926509c4174a3ef0979875cc23967fa38e4b836ba2e21f7c46614fed8e7da57451b708e3c78936dc505b996d79b8e49ddb5da45f84c48a4fbf43c67b6e9fbccbb36e384d7c26ed33fec47721721c26221164181fb72ecd85d3e7db32be5132164dc75e7bee1bc455b2bedae310d94f4a119953e3b8cfe8c43c7ef7dd8107cd8b0b44ed7d93e7330915c89fd2b31f02c8a7271fbd33fa769678f1232cbea19348f99e742e79abb2bb9e6840e43)
(pk 8 28 0xee2e8f0b57a3f9148d3a01b30eff73aa51fe9cc21dcfc512fccc28ff129f8633eea5b83f96352286f1b59b6cc339af4329f7305cc35d658fe4c338f538d4b75f9afecdfdb89917a9d2d1e753cc52682310705a65994fbe1ae9fc4637fc71ac6ba7d705bb95f761d773b86d94a3c03719ac610dd383e25b1398c5373bfec1723e9f8e7884b9d6678df82e4b3113cb05a22ef82d39b8e895716fc266cb12eeedce38e6bf0b036cfb2df667bb47))))))
(br 159
(br 167
(pk 8 26 0x3561f6341af69881c77cd5a1631c18ef606b59fa17ca7c4e9f0dcaff0b1ac63831d6e65fb69063b317ca221c78f98911e07dcfabccc63f811ab2fb8602b5da4f625f2bb859377d898866713e1419697c240fee646a268cff1da33c5b2bcdf31ebf5bccc9faecd099fcee96779da1a23d6e894fd8658e9f0e827680eb80dca021710ccf2f8fed45763df53b45dad1ff736b99bb81edcee6bedda53f7d89e12de4d5d2586bbc064d18e3b7c65b9f502891129bbab9b9aea286196e28886578f1fdbb3b5dc4d948ffd1dff6eb3c2cbb8444b3d7669991586fcca9f9b)
(br 173
(pk 9 29 0x3ccbce9685772ea93e8575e647ffbf4fae11234c86e61a8b7e2fe50b0d937bb3ec0c6e6ee1b51b867c852dda248eb3d687f06e97313ec6b0d7181b690b7a81ad7d14362e1dd0b49747c0eca8a0d7780ced4b1f28f3b54c0d018b40d88abe2123c0dad36798b652e8e7f2965dc5f98e9fa6cce00f28d6976926e24fb25a3a6463974948364b2deba9b695e47b4b016e6fb78cbfee8a534485aae063986eebac2b7569da174793e16fd115885fcac2ad3b4aeee354b185ea7a3d68cbd6ec89de71de41736c60c74d831d7c9818e5314d1d8c7f51a648404021a092349f03edc2f8ff790b92cea4a40e5707635faa6908ed4b0b8070ad4f523f49d471008380e44367d8ae96258bd691e035f97c7f18e12f4b0d3223825f65f036d635839da4f80d368a03696a327dfabf4c9867685c9b1e3e51)
(br 220
(pk 0 0 0x0)
(br 180
(pk 7 23 0x17751b1c06ef341187a53209221d5f1970211ec74256f9bb8127c86831c8eea110497ca09469bd1dab5eb0a53d15bc2e02dd530cbe9b06af2efb992cbca3403a385ad16c91a1b6b8f4568c7039da7f)
(br 171
(pk 8 29 0xf686380ab4e8a2d9018ce8e5d3f5a43e659fbed1c46ad26e1b23d8a6957210b2cf7b45dcd2068a7ef371ea774bda992c90bfc47c266d13cc0ddc2d971a42d974c8eef9f19e6a3796cb7335532f30db9f3bcb7ab80c3eb70b8575d0ba3c48657ec7b44b33f79a7c8f76934bba42e76b588474ed79859168c32e750daf25351b642d341048f9f301eec19216233ee9ac25cefcf0b5b2d1097fb1973aa0479e218edf28a2dc638d6ff57175f6ca994b5a21b338f977bb45e436ddd2e771494d7c19df616b0a62ee8f3b4a6aecf2f821ba3aae097c85217266183ad2a34c868ced127ced10e561134355ccc2d9e5ddd8848a219ec3f1ed4727d1e45631060d4d450c723fbaeaf8cda4a214cf977c7846c2ca5706d776419cbb0676ec8a2fb31863939b)
(pk 8 24 0x3cc570ff2d0367e03b287c4331a3f144ffbdd25a4c8f19b9b2a63d4e9992c48c7f145f5478edb32df684e24070f99c454686c0619b0c33701f3d766c21bbc3a3e636c9da030cddbb7b5cf83eb70366781ee80d86da95c0df9896760fa980c9f8cddacee038fe09774486986ba65cf1147ded6ef291fd08cebd31bcca6d10d7bddc768f44b3cc3329fd23c5a4d93616b92ccc3e31c6ba29948c717))))))
(br 157
(br 171
(pk 9 28 0x18c7b77b9d8a3aa3e63c8fdcca33887732039b31e3a02927b0900b6fe32f9f4cb763e3baf87b343b5c6323eb8a6897d2dfef569122eca119b6be3163c7ced10a1d97fb98adcd5aa794908ced3e4136734bbeec0fe9f199e4cf1b287f5f086426db03c0feec306d84d26307864855297cc28a0138b5ffcd70768a26d76ec320594d2c39b2490b5132e5f6e6a510eb9ec75a5ea0bf6a0fc793499dd0f255cc9294883c5ca54b9251f362f87f231c9963c464939d36cad73b08f35977632b6d7b524f521d38433742f23ad706ded35849afb9bc63b5f2dbff91e2eb52122a487ce5320f5d219feae1be75a20351bd94a9c03c7edd4b9878e76ad4ccd161738a68876e5c70efd9309cd83f4a39087fe9a03569143e67ed11eb78cefb02ef036e708623238bb335aa69155a030f8f20ecea177be11a9c044283677ff68a69b766b523c7de3c519ced591655cc3bbfd)
(pk 8 25 0x6f9361ccdc7fd610b97f4a54bda6b333e171d5683639873fc98e709ffa49a4d636e64b57198d2aeadbf093f487bfba2941e65ea1ea9ba5d701f1fb73281af8ead7d4ae450f0735163ff36fae71d360deecb25f9cc56986e39143e3c4ba52fd4accffc29918e0f7b71ee3c265f6943ff9143c0f3995cd2136dff41c07fecd8f9df33e36270727c3635318135c258c726577fbf476b7dde024fbfc3e92ca45049ce9900c79c8e9ae1d7ec2760b8ba96573d50e9b576669935d28ea6afdbb6142bd))
(br 180
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 155
(br 167
(pk 9 23 0xf51cc4c3e0befce661e52d45b5cd70217131106bf714dcfea6b88634ffbf42dae799eaa5bf5b9a44332e17a8f1cbf9b1947a806b74ddfb492dd6e813659b8afab8e3988988594dfeeed2ae5f81a6325e2a6e658443f1c9334ff39bbddc3faf8991a699b3cc1aae1f3c767cd1a85063b5dde7ca6caeee091699ecb84cadedeef773112e1361b8f7917f94437da6d9ed226bc95e2438dae22469f29f89a63ba97f8b7418ebaee2267845d032fdfa66caefc71f3380bf36b834137eef770e301c374cac314b7ec5c719586ccd45aeb56888bbc6704ae9845ab5fafb1f3bae9ea2e008882443c2ad71cc33306932b9e67a95d76645fcdb8e66170b132bc1d399e799cc4c5580daefd2ffba6c67df80cc30f8bdde87777e869940716dd17e4d0d0178c5efd686ff314d94ddcfe16ab8c4ca0dcf0f8e65722ed)
(pk 8 29 0x2fccce7259d455bd5fa7685dde02ff0b0e6633b43a6ccf1ea3fdcbf14ccd3606847579dd03f7eca18eef2b8ed76643b772ca6dfa0743931b21a6c86c5e49c243febfcfffa9989859fb361e7866c0774db4d831df2be213161679cddccf3168a241cd08fbecbe67cd8164d866df98c60c5e134db35bcef4a03065da2117650364bad58d0c7c23b08c2e1f6da0d945e075eb433b54a0379dd2e9749bcd6bfa210d297fe9c65c4ca106dd570078467f1d12fa8bc3ecb3f2fbfc737eb4999866821dc3886699b38e9b32e21f99deae4dbbcc231ddc4d670b87c065705e906988678710eeb1911d))
(pk 9 25 0x258c43ecc43188c59b14cbb3efc03170b0c6fd75dd84eebf5f17835f53cc31c3ab3c0ecf7e5ff7133bb3148f95b45fef0463e0e7d5c74b4b69c75f8985c742c4361aa1563a98069b86206cf390b1333e5b4506f207fc671da8be5749b814ff7d43ff67984b8cbca34395d074c8092c3addc2f110cfb258f85a1cba1f3b48df30587d524d26a629ae8b93584cf2185e917cc26302beda4432e8b1f64ede67dc70bada137bf7dad599feee2f3d85c2c4cbf76a64bf331362ba3abefcd87be3d9ab3db3c63d0ad2e383ab467c0f32f36e6615f90d378433d84a28c4f300c1cc6b5bf013d94bfe870b1c7bf3131bea3aaf9ec768b05e130dd34ae90c12e318d749876b8cf64504a6434fe3bad77c2c6325a41a219121c8a262f038459bc94ac717b86a75297d6a22b9efcba2ddc3a54dd25cbf893bcc974867722535701f62b1c8d39d354e191785bcc7f2debecfbf17f0aa476aced10d7799fdc1f4b1985b0c4b7754858867222c2b78bde3260cef18bd4e830b3144bbfcc2afb88a31c4c44a6ae73))))))))
(br 157
(pk 9 33 0x6597e3d469b30d9568b5e5af723ddce44cec6e7b732099de34279639d8b67155b7de44e371c450f23c1ed20d9edb67f5eafd9b56d703bd136fbb3d942e0beb91e4c88472dab1fc7b47878fb7abfc211db6478b8feb39caa46abd5fb332c3de21b8f5ab6bb59a595be728f3c5a489c6d581cd6c6870aa74034d688eca7e9bc64780526d2ae7be652d122aa8e78722694398c7158ebdcb21f5635b7d4eca171c57936f648e3d6ac0ed44e9bdaf48a78fc487cb0ecead6b46db5b09fc1743aa47f13d71a61d1ec51d61e38fad785ccc3fc7b713e489de3773c64c7cb8c376532e56d8e136b23e9cad25c5f6521ff44940ff6f78825baab1c4bb5ee4a76baf9f3b256c48a7096bb0c3ffc3e83b24d54d13689f4898c319d68e9c2617186e0735a1ee90e84398741a5a65e28be4cb2e998af6a36f8730edfd7114ed4e0bb581e735ebbb0998d55eb8edb332acc99607634b09922d786e17629d80d75e2d70cafc1e6be921a5)
(br 169
(pk 9 39 0x29dacea0da0a450f23fc78db221e4741991e93dc70d588c728455a6892df6d8af129ace62cae5953c5d37b1e31ee30b4d47647dbf1ed95ce0707b335aab3db8e23e6413bb6bea8918f5796ace9ba9d34706c3cace36e67c4a678be4e35f81c1e16b64e767986631b997480d75ae6bc556cc4cc4551f59be427b21373ae994df80c1be929da8ae994cc81c17e3c78fa2a83999ce35eca6398d06626d9d5d7184d1e625f8dcab32916af25d0f05a67c7f48294c74ead778d69955e27283650d012583b170787403076529bcaee6531c519f88981a730e8265188b89b7377a583d766407b65b6cce372d712ce371c033b133931d2336fa9da63c66cb7e3bafcc4b7478ea9c1e397b66393b130680d75aed64c9328a399f247f2314cbbd525939479b6251e93d7e353e9c7ca16a1)
(br 193
(pk 7 23 0xef5567d663ee12a89e1416cb95e4fe142816ccea55ca4ca1a2b7a46ef1ab94a5b0e59849914e445cabd7e42696533199437731dece6cbac30fbd322a9db98fa2c2e53657998c1a4bdb0985999752db686644c81cfe0d06c85a54e61bbd7e4b31f1ccb25c39c6ff0b4f9)
(br 173
(pk 5 20 0x42d58f03a64e73e4ff2601fd11fc4074ca27318aad1445fc885ad253622df6db8e0f)
(br 196
(pk 7 26 0xe7651d96387be8d57a16f36b9b6338f0f2d71cc9e9a1f555b7fa23c9e96b10fbb684f322b0aca9bdaec31af7d0d9909ef37d6243f8aa27bf2d45793199630ce641ebf7e986b71d427e35aea7976d35ac76c94cc6a972efad38faf90aad799018b4fd4726f6d8f4127b79bc5fad71aab7fc454b)
(br 220
(pk 6 17 0x1fe6529ab68dfacb7e4fd754daa5241ec6fa07131be9aa9b7e4fedf6d9d7087f624d0d211f4c33abbb32583b4e9a5bdd)
(br 206
(pk 6 30 0x31a76ca6891bfcdd555604e6abf4f65683beab512dde2e98e8e24d0d0b5460db6cd9df04af4612255788ebfd7a0d06db6a3fc9d496d7)
(br 153
(pk 6 18 0x78fe1ecb7d67aa87f0d035081e0dca43bae6fd8e06b0c9685d94bcadd12df4b034891eee6303bbd8d01b5c1a42ca4abb63336cc4fe6da2ac727875b337326dff8ca45b6f9)
(pk 9 27 0x634db25a4a6de7b7377955be9b7379885a17572d94809d885b4e0b33d1198a7fbbe01df75ccb423319b9318eb730bb28242c846b9d69d149e04b3c617d39c732531788590af4991e7ea28953475943462c21642ca963e908fb85e227dd2b43e64027fcca7ebe80caa09cd72a8b404f743c63756d8dbd1829975e4ca4398b5ed6cf9873f11ab7c7a3e8e76c9ecd5a6a3b2538b4660eba7ecd4deca36531df48af35384f3ae91e106e753299ac661d704f8f4233620b51e176523a621a4b5e4350edaf841698a12deccd9212604e5398b9cc267dc7d199afe9943498e66d44ea0758e04e1681b9498bc63f2cc20278f3313cc4b715434633792c3e64fe1763ca6633225e5b2b4afc30a4f22bbc4e65b23ad14dedcda496ccfd6522d7f83da1586351a7048eeb3d5afa3d789fbb6752dc6adf03be416a917b297de2169949e833598618d27edbbaa41b0b59b6402633f834aada4f90cc09143d7f3629c129a2ea8663b2dc6ab4ade99d3d4496f89941f6c8ff35e449db65ca653e58fd45d91f58e6465c786996eb4bfc330b68bce9df20269c3cd91691))))))))))))))))),
(br 163
(br 117
(br 141
(pk 7 18 0x1fe79b6de25aeccaaf188dce6eb705d396bd561b4d4c2e09be5e0abce241b5940c37eb0da035720de796358e48357369560dacb836553bc41637ba128d22a65cd5d1a895d75da7e01a7e2568aeb1af18972e0abcf2bdb2e5cf62b12aedfd052dd82a71f)
(br 121
(pk 8 19 0x1b4ad129f3e1e4b778883fb66e6e60e461b4cd1389b6083af69e2b8affc2bbb91cac589b2f777f99e2cee7196e3d31679f26d05edaeef9062f20cda9b28d994636d3858a38936d7d9ebbbe0391fc42473712b7fb8576f2deaad928d5c5eeab0aca68770d1b16c061923965fe2f8917f05d65d8c4be35ef96e597d8e2eb6781ece67e580d86d6b2c8aa0a41944d9bf872a3368465926fbe16a71f)
(pk 9 24 0x5330379b746665ae97ed303b0bdc1f25759b9d38125f29fba345fbe0908de29fa6cd6b525437392b97c32a71b427f717fd80e04cd3c7651cdf39c26526af8da2b9afeceda47df178b382178b612b07bc68498d5b9bf0e98ea726e53a35d61e6c8e4aa3e1b40c676a037cfdf1cb3d82031f2b85bd83f37bfcf3cb30a36b50195caf16ae47caadb071cf58b572a533dac735d8bcae1bbac1f55655387a98192b5fc0f6b0745ef16d85a531c5ad963d15e0f340f0bcf0271fe3715b43658d5163d31772ba6d7f7d8da666ba701cc5fecb0b1e46b05f994bafee5d365744a3bc404ecc07cf1447b461134683470799b93fc563692adb3aa0cc4eecb0acbb4c72cacecc0767ce42bc8c5ecf3502a3db5b9715818c7057f2fee41e16a71f135c8c27dd18aaa09541ceacaa729d0efb59c6e77164d9785e8e4db32f3cb99e9b536d82a7a05a094b4d50f8282d6b3047e9e5b)))
(br 102
(br 119
(br 121
(pk 8 26 0x2a2fa54369666c82cfc9bc537cf4df011b8a23a2f1127c4131beded1686dfef8d8b20196dc51eaf4169ff18f3ef1dbf85e227eab2788d27fb95a5b3c70e37fbc950c963a7cc1ee2788e444787427e6e0cd3cc6f6e284e5601df50f253c8af4bd2f02f1b3c871167f78828153d63af212e2b3f36c9b53cfcfef8a8b66f8b487c68f1812c912606fdf7f0893cbfec8ae24475ebcc1b8be0da6cbd050b57f438a2178102707e4dee3de44bbf9b81fabb44e0ad3f2c659f90ebe5edfdbe1b7b8b81984e189c958a07e06b7806296e26089789651f)
(pk 9 27 0x11c10453e305f8de77ee3362b4fcdf01ee1ec045147830ed8e3984e0dd67cf037262cbd0406f5942888d934f98bde16967e6e0144ef3cb1941ce43c72239358e84e27d3c010797b40e2386c55b20a8e808793018069bd0c0dc95279e51e597b7f13c569fc48e714e9fc6fb8b8ee7717438bdb2e708c059605d0f9e022b2db94637a1f17046fe78b0e7cf13e2fbc73a0c6d6897c23609dcac297b5b202d0ddecbe6e6568a272fed15399f5bc74e7686df891a30684e733639a7889d3675628b30e3a0380e59e3a7b649b60d7300944016fc4e5304ac41da68a1bc6cbdc991163f73bb057f8da9e1440b7c06890a47c78c9fcf5bc892b4e6cfd115e8b2d638a2a5d7abca1c44e70aa362e0e7193997c04e30aadc4fa9f43008556fc511b172f8541ee4d120a2fdc23673d101a2705a5fa78472bbf9dc04b753b1f3edccbe68e37913a9e0fc1f8217807833dbea2ac6e0fd7a0ace11c6d19b7837b1c2e6c1144e707bb96f362c83db68711055b616af4096e6d85b4f5fc564cd1213f71f329de9cee9f1308e3783f0786ecf165b))
(pk 9 30 0x1f06e1f77a184f7f424ff715191c0346fbc045b078855d9ce2e6cf07c521ae90d49a6cef4db14b22b01473686ee2d9ce0f1b9a569d9c3b5a16facda29c543caf57aa028ac6d7587cb23a2c5fd825eefbbd0996be0facb3cb3933939d8a8369220dc73c19e329fbcb235169b4d07bace434314da11baada1aa5a2c11cfbd6a2b108b16c0644ea783dd61a6739066a5e02a02b7c736f529b58a845c2b4aed7c7b9b022fec8295e83af2a7afe032bbb3a10f85d0635138910e6b16e68bc2d5e013062c8728d66917b45d69b37c7d3d507ad30dcb2e6e6b44868a21739751097d54b796737c5c03369c64d0d846ef02f36fe8417d100d7f53a9434ddeb3abba92fe2d9a94ee72361e296a5a2b2018b29c2983224bc4d35128461b92a1a96c8e25ddc73a0f14b2162fca3147dde1a646e0f04729faa97f4fc1b81859ced1234bfe0b28b68307e799e1d38dbe38c557f08cb5c56560abb1c4cadf9aef1785e2da2a50d3428307af83697ce3646bfb05699670bef93fef2cf5d9965e77b3c59dc7d0856aa0f41de862dfe24504e7d4bb3dbe0db713c7de4c1a633c69af8b6af0418d9ccca2c912bc4c1e720d77ba97abfa94e73a86983ce3418e7d69f))
(br 92
(br 166
(br 167
(pk 7 22 0x397018094c56298a598cd4fe6614a084f3c66aa09b3578cf289accbc57b3ccb82398a98a6379312b2af5355cb1d857bf31bdab14aea78e21694d4e0fc34c66f1264dcf1567e2be5418cd882a9517c48f69b29855a7b8ca785a6fcd9ef1c23595c89caf15ec434b519e1512196553d63b3c2d3f2541a9f)
(br 181
(pk 9 27 0x1a97acc6796530a8cc2a6b0ca690b2c441abd2f2270889c2cb0acfc3d8ab2c6a731139b41562b73e39f70d70505a7a504ef9e131e87b34af646ca550c90a1c1a32cd7fc3989c244e78da2932c1a659c9a95e7fe90d3418952f3cc1216ba672c8caaccff0a8e83f2545f31c6d0ab4fd46150692a2b6b3cf0c6c291bfd8444e61f37fd38cf233ecda019cbfdb6755ea8ca6d61ad85972c79e1a74a85e6b361abcc4b80cb3e14aa874d6799ed62c7188cda5af6a6b083f26d6e332f29c581a6ac1357cc288f233621a6117512a1a630cda699988da16c161546b7a972bf99d4cf8a84d67593cd4c3ad38b414171855ac71e7844f674c565582a4ab2c5d99f073981ae99d013fe17b32ce6d0d68c28cfd9e67f70b025fe950241cb3e13ccae378a17b12e31e888daa5c2ab3a7e161689bb8e9af7ce6c08452bd9bf36d846cf56819e6a6615eb29d47ad2729a17834f)
(br 86
(pk 6 16 0x62c2bf95ed2ff4d1c4124fe085caa20a195ec22f295129cc71f71081ade0e5fdacc19fb970b)
(pk 9 28 0x216db045c82e88699dd9895361837927fece97adb3333e1a75a43d3c98e799c4cefe342b557f68834ccd851b4676ffb3b94b8b9d3cc940bb3610d312a7c5746812d71b3090a6c34ece014989b2544afea65e4c1106d51b0b6e2ee44bed2a7cac74b4eee319e7901a9e9b0e30d37b41a4fc4b09093701adfe619b6d2c988da2f46d5cfb1cce34d89d9cff25ca61ed9b1ea5af127d7935ac7fb60b3e2a168ee149544f89f5753c4acda0a133519fd9a4353625b625cd05531129f53a9e7a19c4a6d34f3e4b8671b0a8ea13b231cc6a1a6ca4a9553f4db08da9aee62702b1269612540655bc94db6504a78e67184556c7075fcd70601759c76d50a7e1569610cb45f7b898d18d42a0fc665ec8ca30a884bf146734324a96aa3ff7d89f46c4f0c9085729b673057041a51898374a7e54313c312160b5f7dc030a3dd9599bb053f0b0ac2702d5736dac16c6c27c352f8969614ff9730ab711b42ddca082ddc71450c6d7f83f08d523ab39aa0b1796f35772621193bcd689a3820ce909869df095a2f015a22efbc2833bcb9f3e4504cfa971b5855a3ad17db052d28db6ca36b0bed821619688a554ac6e22e25d36af))))
(br 174
(pk 8 23 0x2561651acdbdcc25059183c5e77c505aad0242c2f70baa5944f17b4582554f9ddc909c52cf2891cfadea86148bcaad22df09c231211b4fdda9de7e332b9a80b6de550135fd58239b44747212f36c9853519941108a4c2a56361a8950e9991ae185f8508c2b335054098dff46e244425fb931dd8544a10a55a26c8d341e369c8bd946a1a18546f29ee16b440cdcfa119c6c1bdd842368ef9059faa1a24293bd686aaa2f004f706fd8972ab0ef80a36c2a8dea5d3f3a56a54fb257970cc46afb89dcef3bdacf6032aa0d0ace11ff09e7916b69cd6906b0b28b)
(br 104
(pk 6 29 0x9fad26e2ed52032aa974d0dce495b5316460d01cf078bc6d2bb2b4b0a366d86fdccc82cfc4f9aadecb)
(br 190
(pk 9 26 0x10e794db893e1a62781d342527dfe45a4e7d94cc2914e6d9e4ee369e6a7836bfaf2c6f6fa139c61542c1305e7c9bef693a93e09617ecb55514c9f579856a4cfb28d0e854f04811044f5aaf2542c146b39afe7fef80a4c4acd0d44db9e08055e22019f8f313e5a096e64a9d57a7b6461a6c28301cd84c9541d9c74c0ea3fb06d7f41496e78e6df1101e8504f4202a785ee427917980d69a7fde43b3d7f0a41b530954d80807fc06278a84e942d28efe2187f6c48449f629a366bd0d34fd95a4321568ffd842ad4f01befbcc39e394d8d434c744f65c8d343379a698a18330f704f4d7fef94f6af32a9ad3ff13b8b14d3e308abfc9f00c3afe27fb41060ca68714153d9e79f7fb716149bbb8584f53ca602ff770bef264b9792a149b732ab20aa61335af5fef14fd84971eefe019a01910bd9)
(pk 8 20 0x5305e97fb2cff291b289e02ee13f080c0da54530b5542ac194f0241f70aa9f79f08c3bef8e6e5c5ec5835e40a9a41a9e6bc142156b5bf95213c154aa1358094c1ad21a657bfc07de5e46a0da9eb503ab546f1dece62a78aa169657f8985967b52bf3c09e5c7d9f6cf85a5bcd85a9e2bc4b6a095bcafe6679e607cb4520b6c767944a36ae2a604fabb422ac39e2784e1d6f652ba6c1eb1d2a0153ca6aa8d237b2298866d34aeee2bdaa956d)))))
(br 77
(br 121
(br 138
(pk 7 23 0x4a2bf79846d7f84666a917e14ef14baac2c1b5de9e6c57c536fc606c649f0b8dab50ebc855f61cdf7b885a575bc56bf9311b25b1c235f6cbeedb62b450709c1601a7f3c41e893eff7dafe031de4caed19b344b6cb4fe242544ec826a50aaa5a216b380d3eef6158a2f7db3d968730a07041543d3c89eb)
(pk 9 28 0xc24dfbc3efb5289bf1a69a0d4f368b657312af2fb6ca944b8e6bdc12b89f0f8bb13e574fe0d12f31074636d3c9fdbc7dcff14092f305f6c5775e839612b3198bde344bed06db9b0f603469fb9738de60be0afeb3a6cb66f907dce6bb16fc3b255877b6e6fcffc2ede1f16c4abfa9e6e202f754805ca11abb176c51bfdc59b8cfc0713e3e17c1055ca6cd9262d325570db9605f4598ae5e2ceaed3e27c5c414d86624d1ffb518494179e26ecf1f07f141fbd527f12cb7d86d17779a2371b68dae4d10320f825a8547c17ee6fd9df60b9b452e0e28cfdf16a783f3f21fbd969f05979a2ef6639570314e055fdb6291b236e2bd55769b65acea78f4e45eff144ae89eb3b80d7aa1b80b0abb393043e11897610dca7a93bdbce50e528a44ca7ef657d82efb0dc4d94da9f30a25db887faac3a26b7aa595f6ef5709b337cbcb5ff305e62095ddda266b4c5e30aaf6f3047c58bfa0a2785f1866609d13e4ed56f6157310432ef7fb45f7121125b2270dc6d0312bbdf78a00a6d77eb2b))
(br 141
(pk 0 0 0x0)
(br 110
(pk 4 6 0x371459e0f390d45d4f)
(br 119
(pk 8 25 0xd1cf175730b5e62b238bcbcd1bcf4a94c2c030fb0a3885c1427f3dc60bbf9a203e6e1293f8221da228813ad317b9ef17f171c48d4fc2db2e6e2577e59e3df22705bc11165538e8bd34ca60dd3c51b9c9a62c321cfe3aec1604aec3f5a65a6e467d3a7e050a24a39ede00e1385d8b0aca3a200d394f9f520f7638fe500d4fb8bf96d4f6636dc85e5b9b05c445b578a3ee4699b142de31566d8ae24eec2c6c0149fb8983966d89e7337d4c27e791b9b0557f08da2951852b65b14398781f4f01e6db896c255b27b2bc320e72621e596ef07bfd7a9688a9edf144093)
(pk 9 38 0x30a6aa96626fde2bee24c2516c56f6531decc882b3db2c99ca9ef18da39858130a1e20a7eca0b6df5fd1b355493375698a1c952fe5b1cce4328e4c35db298885ba7a7e257c636897fb1df05615944a9a60f257b88f0604a6af185865527262129783c3db35fc95ef12e16d0ecb15d2a16b5078e7b89319e515e0cb5208a42ee13ac70f192acb0786a732bfd8956a29189ebface1377d8bc3707b33fdc9f69543b4308cac2bb315662a861bacee717ffb15dbc352fedf68656f107b2c9f2345e2253310d76d0ea78e7de65c1930c8829fc48df12a009ce24f61aefb2c2f250b77ad44a878ad9934275bd3fd104ce5de12134abcf3ceeef614e41ae5b797f662e13c5e89e722f26cb72e2241daa360f0d4b6130217662bf98653f1b55e2540d820551b5fdcb94c5b6f8d5e7fe27b2ad406d11b4254999a244f01fd832ee02ae160f41b04af17cd9dc177768bbc8af54cb5d8ea1b415671446d4fdf501088b6118ad09c4ae582bd1f)))))
(br 118
(pk 6 22 0x2bb32c04a2c2179edc4b5ee1565b27f050510df2eeb20834dc81f93c5230a2aa2b268ac0c4140da195eeb1285c2d46d859e02afe67ce4c5bf1229c5704a60d)
(br 87
(br 121
(pk 9 27 0xbed2a9f859cbd3d6a535e439b97d90b66cf2e4483237f62a610c40f3d35050e9ccccb547689c8da16c2adfe6bf8f389392de4e6c7216ae008a47e64f90695eb78d3712a74f54414fc9518397f6550c85ade0d1cab907d6449e8894e0f4e864aa8299c1982c46d11fed34624fab8045adb758385ba79d7b2126112ac49e0b0569e9b7995f7c032257b846d6f9848858830abcfa7cdf06ed84efed933e68fb36c092b82556f85d3c72aeebf69127202dc44fdbc27e0c9912c45ab9c53ecda44a36bc89f59a2576644cd307095822c4622ad94fc34d96133685b2b09dbd344aab84fac25df0db36759548d78d9ec11678d9976678235fd2adc44a51cda7aa1911337e625764449adf6224fc6c2d0abc6cf4fede79ef97f4ff971129562255364f09e08f3c584dc231053f5185b970aafe8f85309588e2786b832b57ef)
(pk 9 35 0x2bc2b62b6d847a1acde27b2b068cfb46d3ebd1ac2b4f0e6df18a55820447cb196b536d06d69a9e8db3254412a91b6f182db15e12a835677f2bcb65329e13cb62b5fdbeb522418b15404da158b784b09565316d7f0560913e8ca6221b83ed42c411b409291e926031de1302bf864955bf08da0f6922735b7d4f5a8d4c2af32b1176179e056076e25b06c2d4f544a1581e36df41af59627b3355760f111b466af18de57dec119dbc8316192993571e369254aa2080cc46d74d8d2bcaefb332d8b85fcb615edb1a8d88a698a38403de837d8bb35ad46ae415625c2d0ca6f313c6d2bcae162ed6a037dcd815c4e953c2332fbc678ac2b05942e03a553f0b67cd045541b419bd35659318b953c2d9d32ad7a22cb07ad598a7b34fe6934e4832d83caaaf15c560f1b58219799cf7836dacd8d300c2c4f15cda62658b8ac9f60868576585c0362a913c2c9f0deb))
(pk 8 25 0x15dfc730da067fe961332deaa57b14179a7585ea427de157367d9a81f908092a2db7c1fcd855b977b65be253410552a07f127f9e9fe2d9127cdb666f8b7cb9303f278840c0fc85542dabc9b06e9b20f5d3c1b7edde836116f5fd1cbf92b0a9e23959cf904617bb1caeca464a80c4f4d857d7dc3096f04aa4df593e6657bbdbe07fdc3c39becaf75b9713c06d0b4bad957f13d129b3f2a9885b09f7ed078aa079e0d)))))))
(br 157
(br 143
(br 166
(br 91
(pk 6 18 0x1c656d5efd3e95c2f9595ecc85e231a362b1d1f3cd6b0ecb0f596d656d14add18af11f7255826b7dab499b8548e4579ad4559aa71bc477fe17)
(pk 9 31 0x3b5a1c4a9eb1af322a363a79ab5ed9601d160ac20bf0cea418d37e8921762ef3ad662285face985cd6dcc5592a1a6fd318eceaeb2f30586e8879717960838ec982ff633210e85cfa0eeb52a1f288326ebe208656779895177775b971dff8835f20a450757822a1070d349049959bfc760bf9a36ae7fdfc3294282a94415d398301ce57cea61b536c195a92a63c12355ab780e2aa864145ce72b9e675e3ff1fe4f8661477b8e5867e03a0ae1819dd83f679b6efe2b97c077f97672a86fb36efe7570c34c75ac74cf60756edb0ae1a9723471771fc8ebca361ef98e8ae20b45e7cb85598ad635cb86509f50ea57d54fdfa7b31ae9d5c31deb2b28c0768a10bbf5919f55254e28953f0137f22a8da27bcf773972e5aba979fb08a630759612fecc4274c249423501d64e4aedd5f62cd29af047c093d9aaa77d5465b8794de0e60aa139ef257055141c573fb6dcb8d7055287f2b1ce3b8d36d8c358398eb419179ce7b35ba86b070c96e3aa31ee79826b0bf28fea38d8752e8ae50f8952ecd50d30ab73a9471c928dad8de190572e5733f07fcf3307feff5b))
(br 161
(pk 8 24 0x1c2fa6898ed8d7f2bb04d48de53057f56dd30a562f0666bf6bfaea4eb38ad9e9f9c8655417c2037f4d08592fdab07fc3a634533c124226192281d36488a3a5ba490bfc7b4a0aef5be3a6a8ce3601fe876e87728574a2fff9fab22ff7a592348a8da6bfd08c2af4ad941fb8562950dfc4557bffad7a2b6142ec16dff905d136dbe5bd2aa42b925ffc4ff7397fa3056b327229a226c62139cbd34633a49eb3d8bffaba95)
(br 110
(pk 5 13 0x1deff74cf9eda2039782eba060b9cc3d79c942572bc3e63)
(br 121
(br 176
(pk 7 22 0x789d20c9d65378f8fe3d2d7ccb720ef4aa2b6757c6376546149147f33e9bdd32465e8b81fcb775e876b665daae68cb3a555eb582e551c598abfe77ad61cee2c9d1eeeef8ad86d1f3abf8712085287f196a778e8bb06f2a9157a3fa6e5978093b24ee872b)
(pk 9 28 0xeb57787949df5584cd347a118e89a2a5d7708ce85f155eda96be32d64e7cecaf5f54b5cbac74157922ac9356e03b31270f9d415e6410ca8a74294de3889e4e3354b7a50cc556abd105b9a68f41ba3269b6beaa248a93af9f1c4b2071e5ede233bf86d28ce99947372c4aafe2de971a5ab712f115be0708a95ef32c82c68951187413adb6b0bb3337ce94ac236f0c3a560728fbf4c0d9147328df25b55b634aee5c8d41467e4e33fb20aed8fe3dad6957f12a455573f12d5a46fab73a378b2c8aef1e8ac7132365abb36de180ed65af4d84761dfe92104875766d824e9141dde3dc1b1a6dc93b9e82b34dbf30f4b53a569bc2be987694eea566bf95ad6158542beedfbd27e0ca6dab866b44a4f138bfad455f74fd4a6b60bcffc072f12d1717bed7f59d54171aeb6dcc7f7d9ecaae5d0579bc4153a35bfd347f8728eff960bf7cb222cfc737d80f826fae8364d056cbccaa6c8ebea9695875dec1939de2b873a74a0a99bc5340787929547))
(pk 8 27 0x3f8e8957f592fedb30ef296b85dc985c591f79874ac0619c6de2a570ceacf3581d7f65aa86b2aeb6131907cd62e2a92dd2754323b3ce732cdb709540e752bee820c183ecf0c63edf359a85c7badbbc11bbbbff4107bcbeef9615e7d8f904cfb976f95cbeca10789c76e38dcd15c7b2fe3b747cb5c23b2bcab3f15bcf72e0de6f95915e655ff15c2adf7c8ea26c6c8a9f81c2ead9d35978cc1366c3462b52964d67c8bdfee4fd3be11fd4e83358759915e7244d28efedf8d8edb6037991dfe570777d5e3885d272a8acd6078756994d51e86efd2fb05dda2255d67bbc0e95)))))
(br 135
(br 161
(pk 8 35 0xbfaa16b54604dfcdf0f9f7e7c952bd36355f96e46bb6baaa4637c093c876e34debc9aa17e5615b316d82133fa8caf0f936027bfb7dd230215b3e0127926f6eaf4dd4752f3d0086c2b1d66c7f6c4e5ba7eb1c6adb5e5be4a89e69c3d15836f6331d6fcbff5ac7938cf1a51b7cd91fdbe2f16cf4a3bcb6dd3630cf6d7e5feca6d5a06cc6bca9e8c9193797f3d5e4759ac698fc4519fc33a33c4f6fe9afaabc89198c561f85b318f5141ba8c3d674a036a5c4d791fd748d22bfc4696db2f16317a0c124d8240a9c032737e95e708f7e26ff2b4b679fac952b6341cf380c6c0b998411fee265bbfcaf758bebb1b23655bce2b1791)
(br 134
(pk 7 19 0xab5796d8a090b80d8201df85b21d698fe3d51a9c0dbe3e012285c7adf519c88a9c09fb874413b9170c8e7b6ca8c5e9f97d34ec2d9c80b31be457fbabff36f9357e74e7495a6a777b6574c5a529d5a1481cac778fb3efe5f1d7a3fe2f33f381c7e7eeef1f158bc4abaff332bc2ed126ebf8f7831b)
(br 62
(pk 8 32 0x88741b2f3a25c24568cd81c2e593c6afba21f0e78afe2720c641187ae62bfcc1357c6c266a67818ec560d49b332b44751b79b3d7f0c96c2ac9bd988af39b2c84f44061760fd85b392bc6a1715cfc578d456031db04e45b4fdbe329a939a5731178c0300fed2409da214b04b6df538f82daf8bb59c56d17785d060bb94a87336921f13eb36d1b7899f5e40e3891563855b21df79cb1adf78de6174fc59eb0996e66476785dd69512b3583fe0f88e1f6096c1f9691bcf11e48e6639356ed96fdf8748319b14d45bcd1f062daac7d47523048e2a768889ce83cf614875fe1003bf713ad35d4fc7c09c0456921ae891d84b62f255de619b392e8412d9305efb53935f26c9a3e8d8afac726167904befb6cb7d7fffe7)
(br 71
(pk 9 26 0x614cfb81156208bd25462b77876a32f8ac669530c92646d0e635e4d503a4e2b3cfb051432339a0ca362e4941dd04fff3c5d0b88101f7331f20cf39b7e0490e057e5f26c1c7dbacde632fe1f2b4c716f85750601920f8d317d368a0119d1a48ae5a5b05b96d28fbaed6f5fa0c3bb2faa669b46c07e750dc03661d99c6c96c3afe9a3e1d9b1594706f643a36a303af8ea664c3ece8ee1d36265f4970d06662b77846bfb6e940215ff0368ab657f41cb48ebcb860ad2a9de67266db0d361412c2bf46e6ff3883c36f6fabb5181fcefb17d9964e4329a3d9b483033be78cece2cc388eb7915e70cb3db69fbba6f7803870487172ea13ec8cc4d74b29f869d284cc25b2b32a6e5879e4f7156fb2c83f29f2c34c5b2e9161cef347c5f3efb85c5ff30f28d8acb2ef60ff91)
(pk 8 28 0x9bbadb6885c8affbab2042e92d90391412bbfb9d7d95eff5bce4c2ee00c1a4dd79becce6c174af3715a7e615d2e931585cc3e32ef749e1c15a493190791b4e6e4f2826c2b2ac7238adf7cdce53f1797ceecfce43e79e7737bf00ff7c8dc1b1bc07dc8a4188225e7e17658a0ac70cb3c7c1f2bc2e222575580bbc4c952fbfc5f3492022b0f85de6ba5e7b9140693f58b679c2bc10655d8e8e39a3e79dcbbd525f2ffb95e776fcd8af260f7b8be4d34e4b215bab30995e548f8ac2b2ddfca3cb074b6ef6307d14df1d7e70d374ddc4a3eb38ac0d33b0ebf98e364d1735)))))
(br 159
(br 121
(pk 8 25 0x223711b1123a1fcc2c8ec497cf96f8a3f85c08bf5d91233fe5433146e0e7fda8d9594381dce2a0e045b5fd1b5e8f448c69199f6c8e8889e42a976bf0dffd5d9b40700aa81140fdaf82a2eba03b9c3fcdf5a0ea6d7e8de5fc138029b46fef5fb58ad0678604cf891ba67b35579054f4ff220a86e035d07ed67fda9ce07b39f6c51d1769a0de5e32359772f8be1bc179a03038bd9855037ab4d546caa5baf2be7397bb2effe1903a1c5e7108bbc699346bba448bbacaec82c8c7434c711f009988a8c7a030fa1f087d56c4e9bc09c06bfb588a4e024f21b7867b1c31598e9f3e2ec7139d463b5b)
(br 117
(pk 5 11 0x30fde4d611b9731a3734a91a6f318075bc51065b334da32b555b287)
(pk 9 35 0x6c8fe1979b9758e5543867ffcee4aeeccec668a8288f270bb0425139b24ebf9ad054d22a5466ae239144a5e59c766d7587f5787f7fe90fe730472bcbe969ac1bbd628aadc129ff9716e2decc26b43b099fe1c06553b8c8cfcc08bfc6c7c2dc7c4d7a34c04ff87eb607c541c2dc3e761fe693693b05d6126827b019548df2e1dd692ab1d8a196786e873ad181a63f743a62d1bcc7a63569dffc130fd5dab62ed521b96ed2551dbfde60563a1c5ffb85599d70906ee2297c4f2256e6f3ad693497bacb2610f9ce6ab45e79e70d5b751c43b33fbbadded90ee69abfe0bf2e5fd54016c87f0dd0ebb2024c1f870c934ae0360a6c0de3e06f5f09e2a9c5fee5575ab6ba34c891256fbb05362ae8804379fe39d437558d4d632e7904eeadbecab5dad43ad11702ffe3241b05858a23a4c5110cb9c1b839fe190fc896503866e815c2b7bc40efb4d8378d55db05a2a939c1f9acbccc368d3308f8aeff58eeb2bc3e0f9da8de7b2548daf234c1a6cf87a033d86e29192a3b173495f7311f28043f009780eeaba11cd0a751848f52d72e67cfe024d54604d39c65b9a08ebc6367b00c4ad4aa03a54831a675265b)))
(br 123
(br 171
(pk 8 23 0x7d964b7390978a6b441383657df9c76d906e6daf306451f4ad37ac2cb2f9f2321dd6d95bc5d864414d4da7f1215636b155cc520fbe126d6c59ef1d77f2299f5e43bdf06c5c5910b45b22b2bab6ca729bd7e678c5b75864830bbc483f386fdc3bef1cf91914f1721d9769a1fb042b391dba6c2c5136785cf1dfdbec155314c2b285b09ee25c2785e655779b8b156f9f98df09cc2d8e4fe24772df88e27c2f39b73fcf1542d8b85bc28a43a7e38fbbc4379e6459b5f)
(pk 9 23 0xefa6ef269ad1568c2afb05a2ef9b3145cae3c41c045ae1476cf54bc57d5bee1096e8de778450dafd4317ce98123bbdbe2b51be1c589cad5392a16e6c5ff31568409ce709e909cd3b8b62e573682e2df5a664aafe462129c2e6deb08736afa9d06ad314b667d822f8bbbd36d975ab6473e9cf698fb7386edb67bc5dcf1836081c2b2d886d5615be873dfc236d86e5f60d6efc36b6d50c373339418b6449042ea977bc477e310e4ae2b4442d136999ceaa70c4717e5bd34d00839e7739e62db1a15208044b7ce5da68466d00984e7f3984b73e7c15571e7238aea46cac120cb64d0b68448c13804e04be7a1ef885784246b39c13d379c3c9aaa55e47ae1865342a09dd42d80a29e73081788da9ac6634c12b011677c2a458d86b02ad1360bc40de15afbc51b60a100e1bd0412c8b7d35e41bc844dafb595c7a73af432a522a6a36fa2fa364768807bde71d9f535991b26908e21195b3c9b0603de984b66336eb603bedf9d))
(br 119
(br 187
(pk 8 23 0xed24f388c908caa012f9f9277c20dae78c6925dc51fc2a875f19e7d937e5d00e787caf2d8152d9f4f167d8d5fad7041f3690e67cfdb2df5aaff433ce7def37cfa0da1d271cc7a2e0f959df3668611ad5a6f38065f79d9ad456bec19e2d0d1c117da737c0fc7ccdec0363fe2a30ae531455f78c6222daf28d8f40517304c5d0cac0fd919b4aec56113180e2c3f70df8377dd49caa23dbc56f1857853a62391148e24092f6918b076a115ae792d5e50e5b34a6df4998d328b6ef060fcc75b131c89ec1753cfddcd041502239148d5e80cd812713235b8f4db32303271066377f9bc6cb5c536d4ebd7d17cfe0e31be99b6ee563dba65b37cdf08dad6a48f546f78ce1e2b62777a4f0e4180c05e63f8ac5b5d5a879ada1)
(pk 9 33 0x19ec10f8ac84013d778a6da595d60b0aef0f80d3e7f14c5fcf946e73d98b918db79b95b062af112f718b0eada0c5dda82ef7faac04efa4943b86738ad7ad979a525fd4ea358e4767915e60d8e6030156c376c904df4b5822395acdc04af713955de931237fc6556791c415a9074e77a35e99f6c931dcdf43cdce4376780624fa92d9d139b924ab28fcecc56c938cf68db6465922a42e27397886ebf96e26a865508d82d15f1dde7db5bd7f5eb451268be805ed1b3ba28f6cfaa1bc467e8db33f17871979c1152526629f17ce57a8cc11f21faac678aaed6cdb3cf5b39d46f15ef7194e78914e05d3c533e47318ac8abcbc57a663c80489592667bcea313d11b6ad2356de2a313ca9ccd0684a32b40dfcb62e88f8a3b3d80de65fdf37c8f462123de809ad4511c8ac113418e62a37c84cd836717b910e842ac56cb49d40641a28ec08155fd0be4eef3a365b976225096ce6e2da8db29245419f7448937d0a4ab6d979cc60db731ce2af34271413868e3aa2ecf93ccb6e39b))
(pk 9 27 0x778c2a8d1b77f4c8abe77d13b9db490684a37277ae601f8c72265f77ac84313d565186f3be69d309ac85d6ad92bb7dce0ac26ca9b6b12d0c11fdbc6d109aabaacbfe28e209d3812bc2eef2f00ab51b6c85fbe1051de7699b1dc8a0e1ddf1ef643e2b2cbe85fc4a412b68bbd463b04bcc42aa1195e315f476b7bbd5c77a1779b02acd5defab55888791f476f3778ed1936c68afa64df13947dc1715bccaa11e460debe518f83b1782e5b5b88bbe692a00af8bea31fd5d6777894755787d31cfbc680f0651911c43f91e6cc6a1254a3efe70ee248e3f83f54bed8d12ad483118769500e934e8bbcbce712e1792b34d920bea07f6df4c7a23798d34b6a30a88aceef6cb7d1bbf947dc986a9b77bba638699d5cb594651a6c186b12b4ce457738aeaab387efc44825ee5511c5e99364b87c2fa86ca2bfce7d4d1dafc952cc9))))))
(br 166
(br 143
(br 97
(br 115
(pk 6 19 0xd6fb0386e278edc3018975a62505b7fc298acef19145f17ee7ded825ef94073189f8425d12c71f0aee39a3eabc7d59)
(pk 9 34 0x672889fa278aefe16c10073f15dfc88e2f13e8060e829076f6080e7d14c8af86d915a7c39bc71ba907fa29b180e7d278eaf1dcce184c8a6f7e9d5b998de227d4318cbe828e6870ca6f0f2278bc253889150e750b78965050d3f5aa67b5994e39a0673c4ae9a7eee36b14eadc4698061a661ee5925535850bb04bec56a117ead42234cd6169bd6570e8ae442de22b83ba60d4fcdb2794fc2fd5d57982e9898e6eb6e27195e94cf7efd8ba8367a9728aeeebaf1b89c711d9108da8b513c5f7feb15c4f6b15d7f6315aae590d1051d06af96aaebaaf15f343bdfd5c593f67914a6bcbcc1e2513d4a8281c7cba1cddd4e6827505317d70d6cf18e30385cae2b0ae8283d6937a29aad6bf85a5302453873a35afef301c733a1693c80e6d915aee8126aad231c42d5fc32c68ac2b3ac382048d7d317bccf41d099a74e94bcbcd4e2b0ade6419c4d6c3822aca638d799a22af2f3db057823e79dfc7b6fe79e091457748887534d1c4d5027568291df153b413057f0f85a830ecd2f21f328504bda9bc292e260d29e68ac52f209c8d1fc0df156a37cb982953c416755a032985aa54d15bea1))
(br 77
(pk 8 33 0x443e74691b2889cea93a4685d6f652148e21d0736dc254e883ff61b9884575670b80d0ee9bc4d044f1c56ad520cc4458ab3a0abffe994446441728e65f0f1aa3bfe0caa42d5cca3ab7be82d5b0d30930bebb959efb579c8ae578940f78935fc3e3b661332abbf55b3d8c6cddd7941582ad0687cfa721b95889ca7d1167beaf368846db5d3cce55e2b8b9df04322b86bf482ad594ccc1e5c7cc133031995ce74a21cae754a43c6d94a9ccb3d0f296915063985fcbace46c0e565685a39c57832f2e5c7d4be6177b8813674b59672e79e095c575b0e9ce8a172b42ec5ce6442b7d60a159dce94cd051b1fd0f7f3a6cb5fd4ae5c56fa2b552560e2265d8eafb2d7f44acffe0f81dfecb5ffc4b5038ad9a1)
(br 118
(pk 6 23 0xc34c2ae360b14e7350153f46c9fd6cb1efe3af9bb9828ac277422ff85355309c2263528e8549fdfcda6500b7f528b95ae6e93702b769733)
(br 115
(pk 7 21 0xe2ad466daee72631cc39e1463a5d7f05fed34173ae5c278f4bcd29944ceb4670df46bad36d7f4274ed46b3a9a4d632b3edd37193416e1552d13e82d262793d94de689397d934ea0c3c0e61e3af6a5c71848ac76f313c541761b83d3cc282d26f351afe42536d8b5f)
(br 123
(pk 7 28 0x2a19834a209d7992aa70dcd510509f6559355fd42b0bf7328b98232960a051c67d50dbc1194f06712970bab70a5bd06ae0be880e67f08438ca95f50acab6596a9b8823b6153e24a5c2b3cd56e24c1d0779a97c42ace432a5298d5f6ee9a6cb0bb57a90e4ac37615a62aca6075fdf7670eb1982052f32bca1e3ecdbcfcb5b108982329ad4e9c6adbc4c7357ce7)
(br 152
(pk 6 23 0x3a2f87ab9488eb1a070149b95e2798ce7adb447621c272fb2684fca20bec77dc35a12656e0a0315e1e76deb)
(br 92
(pk 9 38 0x33d6f8332f3c4a16af215156531b56f7736d3b5bcaaed6a0290f520d13007cb84c2441a561dfd1c417d131359c8b51705eded12d498f4b5c501c56cab78986e9f3f06044bb60865535ad11d3883b064534162a1d4f50c7138ac8e132beb5b3142f9631506033ae9b450e26419762c79dd08daa7e26e952e8b6e215e291a1ee5978bf81dafc4ad05cebea102e3a60afead5bc2d6db9738c5e25c2c23b568a17eabb31136a8bfdd5a8d320d4eb4ca69ea8138bb5a9aa03f88da75317eb8616add9c418e97941936543915e6cb0ee2a13a91a628d32d5aa7d09869f70c84b670aea4e4831770de2ae3041d22715fcad86bc53559aa46a10a90508f44751a6255c6682b3bf4facb139a08da74253f98344f74cca2e8289bf4c6940bc2c656c35cdba27bda3b5a833a21778acea5014e44d5e657752bc5522b5afd80c9e734698555e7271bed6f0b495770b01457d2b05e226a90f)
(pk 8 31 0x9bb05a2071ace29a6cb4fc07ad8ab3e82c0ea1d6d09f4c69a66b0b99ce20b0a351b56f68858bb759d09bc1bac5c51b4486edcdcb8ec4f5fce7344ad8594e63050b54c352fd2b7343889afef35a9aa2ec6a72a90ca685bda62756113cfa63829845c34c220bc566374e7e17379a6a63a3674371c5949c9ce260e320e369aa75fcd79eca6b6014944d6ad139c3a563531e0882a103194e8558e7bfa1173042e43e26556c05569c86ef13540e26739ccc29ae19aaadd9c01a68bd82d6aeea4112122b86bc855053d81eb687318d3bafb04cac0e79f1b46a627385811a1c2aa4d5069d5f6ca56c6985d5c67d6c574a56d5e15d835b54bf5e2030f))))))))
(br 135
(br 115
(pk 8 24 0x8fde4a0f0a0607b6d6862f2c82efbe2b44037b59d124db900fec7d5798a0466af8ff363ae148e0de3552f9801b7a257c293b1d5f64ca780712dc4f3ef19364a98e44e0923837898d4fa013be5c831a905ee16c2d2578f853039ac7f269a2f888784ae4d35cc6b3511ede16b3afc06590eda29a251f17e4a6fce014da5412a4df6045feedb5f965e657dfcd11122d5f568fe47099285bc6f32542ab384fece524b2032b)
(br 101
(pk 6 15 0x3cd5e5f11d254dd09f581ee701d64f195b04aef0935d6738ad07c3227c42fd4ff84ecebf)
(br 87
(pk 7 23 0x69bc476baa9019e72eca9c505868d60de0362b3cd5788e912e878f393fb08cd23734b9d9729d476c10e97ebb0dd520c916881ce70b2dd851a9ad07366253d7ec10b5a6c28ae697f24ca28ea4083ce731474c406d12ee7b0649f70822b3d364dd579743581f3bcd63afe839b4485ae91841093286bcded5fcfa3506f5e5d45580c9b0f6780749a6b4bfdf93f2beb)
(pk 9 24 0x699e24792ba49f1b14c10f9d054c5f3020de3ad3c23c979d4f158b1ce4d8b87298af13a94d95ef3bc569882bf4d2ffec562a5f72e30624be2ffd9f6075ff9c9b168a7813d1a8be560def1ca35d9c1515a9ebf1601c54b2eb3ed282de756beda29a6b0378d4738b21bc5805f62e38a1ae500b5bc454fa1ae5a7da51e7e738c4729167973cf3f1f07c6a63078dac53135895a2eb6797caf1a75da0a0aebb0f40dfcca070fe3a839ad2d6583d4660848125b4a04c6c8a358b4c13069e6507bc9363af9c699a226ba96a8cd116c482d0de037f0c96a9e043e921a62b408381eea158098c3f990e03b6491ac096415a52fba6cb318ea153586f7ff89f44d9201b4c56eb0270138f80e67d4cc41bc6273a68adf65f31afc1bcd557678acba87d9384bf5a6751b585d620965341bffc07037ffe51d4e765238bda2b310a492db40efb654d1a6011d40e62e198d8d5fc90d3a79e9241d9379ddcc736bad1693596983c035a1a62b2270672f594fff30ac9a4378159b5fd5e67bce892276287aa1a615c90ca6915f60f1f2237))))
(br 159
(br 118
(pk 6 21 0x18203421601dd1d98237651506fa23af889475e5cd11ec14ca153f99e0de7d6880aa731bc40dc682bad94aa9b912ccc1fb06f3f19dfc2171afe442234c1641)
(br 125
(pk 7 26 0x9137113ab50dc4115c699aa67f58b07e191360ec10b3586d225742fb3088ad728aee71dc5b2b107f75ad088934f2b9717d2ac14195e1705afe20c5e0ade39e78af60d6994cad5753adce255e6ae1d255f4425760464764186f8a10cd8d310b115ff65e61311c41b8da844ae4675156223b3d08b2854affe5dbf)
(br 167
(pk 8 23 0x6a81a6c198f2988f357ff133cd5e048106e559ec952a805e62f9ac045e90ab3ffcc8226c6e1f8bf41ace2c06bb3ccf357156209edd65780caa2fa902b7f74ca5b85a5906f35937fc889b94bfd2e726889e6c22f9e2b972686f048be095d8975954699e784c234cd3d8e2a71ad2d150e61216be178b84d6435824414b5a2e33ed8e01df8ad5f2d513855d57dc030de2bb9755134bd2a0e2f63ff9b3)
(pk 9 28 0x6d60ab471355e2d22088e3535837914457d6669738d6c484570af4ba13290ab4c7051ac459e73178e876fe2e156650335b490bcefc5f841ca06e5cf6c8c833cceb973db2956b50dc951dbfc86687b4d6647212abcdd646d5e452266d052b8d307d5f8dc1c5f744222c2e1abb4186987485065ebff696f2bb44e7313313628daa95d7b53476d2aec32833ec6998d4ebfb38584c5e3cd7ffcd60d650b1d3c42fad1b5cb9e7fe163a842f1a67994e968828291de65780c2e29fdbb916b42f3d2b668eb317c667a2fa1b3884fa79ff8e9ad1b2f4bc1a538d329914ad398f55ce18e9ac2613c2a6a0a252bddc84c6ccc5faa17cde23838ccf31daca7e9afa83584f9213d0f4a766f61cd5c79e14aeeb4dbec34c2d030699083f75b4877fe208ab31d9cd2c2662f214a80e0b99785dc3ba7f10beaff8d849eded70de23f94c069687aa4b45e07ad10d188e7a7fe50bffeb23157b098a03a39ac3d59b3cd99f64715e0ef13dbda6b1e8fe534b4e9368a63151ec1268a280922d68379abe616b971e910217aeaf5957ec216ff1d75))))
(br 123
(br 117
(pk 7 25 0xcfedc81de63891db63d07e7399982db1ebcce7449581eaf4a3ea3d6acd5e90659426521eb0ae56f3759aa0ac1e9786199583ca6718f4956b269b42ca54d330f2cf759ce38b86fa81c7a436761134e5a21ec16791cf3b598dcb9829575bb8f7c4c11f41be28bad96aca4df38fa558547a4abea633cc578d959df6d7f3bb3e2ce8b055b679d)
(br 152
(pk 6 16 0xf3a5212948b86039d3ccfb369a535683bc6b3a0ae5d99e75b3ed828378fb80ff372fd63141ebec2369ce16ca11882f1a7e26aa1354a6b28c61e07b321199df38373b)
(br 77
(pk 8 26 0x1c40715b37d05fc42ccfbcc0ce2bced138b3d95d6ee2629198a8467b683a33c4bb611b42c0994eb175b3c42b3194c768dbef6d15c571761779f8700bc40312e5671aa06f423b7898c2ece9c4f06897d8710d560b420463942b62a240e47229d673008bed8dba71dad910050aa4cc17738fb5b00c3807ea637885c14a86f11d391561666613d15cbb59ccfad4c63b9b09bc5025e6cfa70211bea62e531a7402ee1bc02fa2fd6c1519389c712279de62b15be27ee9b335ab44577d2a8b1855f3941bed9f670f)
(pk 9 30 0x30a0a9b5344fd0d3a5a16b6d7f4d298799bddb4ad52999147fe982ad643fd57a7d1add37d50ecb8d27cfa9534db46009b4bb3142ae3328da667d13539094a5d9e8cd4a9af3aa4ca669eaa95dc6ab55fc422354bea54e469b46ae74c7f3e80fe8e95a2a738cb7176ea0128c05e72de7aa0fe043f5ea1fc4a579c528568cac7dca0a816321c2e64b4eacc07156342be2958ae2e15e8cf479e28554fc4ebd1b4e81dc295ade9acf78a8c3aae2cc685b3da5f60760a6d6c06f94fa3a7346a9c214e8cae5533e26ca3b53808aef299a6b04c671b1bdf9f59ce9f13e28ae26e9a9cc476fcf9542e6d1542ef179c741face894251d6d84c2b3c5876839b2205728af4ae5cc601c54acf3f3af4cb8d3ce4413b53e80b459e22536082a2256f3166578cfce5e6c528a81d8d694a9f6eea50a7124dc8169125058522ab9d2bb2b474ac4ae5d36625a8aca7dc26f9b0275b91531d4fe63135f9c621bc8368bec84fdc5cb516cc725ab3110b550f))))
(br 167
(br 115
(pk 9 23 0x17e2404373cfade84eb1d7c0312d0da23ff9c62adfe749572de2de31e7fbd2c29f736c22f8b8057a623a7534b18fe0716f3fbd8fa69dced40234cdcf1a03a546db7e548b71d3eafa138b797ab74a5a5bc3798b44411fc20e1495718af41af209414e344d3e680406fc5788e8ac7f46d95a216a6c9b9abec217d5f4b0ae99282e46c5d8fed10ddf662c50d326ebe2fabc4ae401e0e6bc6a53928d05592bd842ec50b1f0565598531bb885c15e164a271e385153901b7d044d8b70339c46f78f0a0192ac726e0d941fe28be9b20856c54d012ddbe827d84e17c9b24ae2fdbf0a2511bce5acc54a9e2250bf5587d4f16e0fd3fce5bcae9b45ee15ce42ed7f7111bd9e4f3ef1895dc414d4185b81308a9ce38c5a2b2ba36cab39a25e622fcd0b7ad31c69544a53d65e305a9a958915cfe2c95cb5015f7da9ef1c293)
(pk 8 19 0x1160b493683bad13ac6982234d79579641bafbb9a5364c5798abe0d57047ceaa67a37c3b55e89e58d1c5f549a74576b1acbca58307db6df8af56c718aa6c01dbcbfeeae4d9cc17e7b541b8fe5009c6397bf56c5e22ca27824a8c67981f3994bfa51d178097ca7f585c0c3554a1a030515b4b6fce60340a94232bcef943701aa4d3344d5caac43589e54e9a6366f29c34c6bd0bb0187caa1bc92fb7e5fb4a0cbcb774cc523e208930e8454d0578e53154c48e26dad34e4931d7616ee2bb17c6fc3ad95b2b64506a7810e9e20b22d2f31c47fa75761311ca0deb689c177dc21ced60d115d1796e7d78a6869b9))
(br 101
(pk 7 29 0x5a87e2577156351d8ad7d4f01b6276166358ce8d9e3b010f8d54f7b50e2b635485a8ad9b89c06b38ab3554f5fd273a0c846b26cd7463528c0ace01c228dacea87b5014b1abe3b1ea36eecfc58252b9c45616369e1ce0c59612fb1508bf52f687fa639fea6467189406754c7bf07efb68ace423512af86406eb6787c23137d4e72cafc4f28741aa588e7ba0d17c6980668bc6d)
(br 119
(br 171
(pk 9 31 0x9c04564c2e0360804f4fe759ba8c027a453cc25d567a70b87c2ce75e85a3d04e5e6cdd4601455bf3c16806b744450f56ea3e5c26f3a8ca74f089e1931794fe217f52bb53d4e49660245ee2297929d3a9efa9e3a3638e30cf86f3ac70a169df55198a83ee4544e1e8ea051c1b8ce9c28542655fd29126bb1300f9ddc0f3617506ea0717c92ca8d7959b846b1c54175cab79297d5ad8e8e32bb048f6077965219133bb050a7e1df3874e653ba9e70fb30ed18f39d08cbcf683fe7f10654f79ca61689bba8e6c38e5a53ea0bdaf124de8e94c07f329f3653d1ccf812e95b42d1539378a27991e0ac723af2ee5787d5acf451525a798153ca7a10bfe6bc8ac17820ec9a787c2f94543f35b9b62b6085c055416437aa4d8abe724b6f3ddc3b7953cf1a10b81471af21770cf31f2aa98aec93e22adb5ea8aec5409e72b5eb9710a5217ad87)
(pk 7 20 0xa78c601a7979e7969ec2f2785fe63188e2a7a2484d2a3f97a365613d7f5ea8d4fa70091b79af2bf5e98d462a6516422ecf689c41bbd382b1b51af25f02474b5e75bd46639b2285f26d122af23b4901c498aaa13578ea7acc635fc2b6397f2fec52f172fe31afe7f0ba6d82fa0557b5d8f80401425ebf84f576ee1e728857ce73e9eeb65e52d87))
(br 117
(pk 6 18 0x2fb6caf688563767cf6b3894e7058f95c38d1813f17c4e70f9d41ca36206ebe5e51dfcc8ce39a35)
(br 115
(pk 9 26 0x2de06698dd353b29ce0fc41615f6d115d7c5c4aaf397bc42fb5654b5f9f39c984d85a79c4efb578c297ba683ae615837bc56ab65310184e247bfb590efc61120734af362cd9cb5173142f9b2468a272fb1458a75f78b231851725d32497927aace726d3c53d68115437a129e3e2f8279150696ac75f6e2f388def1e2baac934f0f9cfdc1b9dcc2bbc927af95e7701c9efa03cd17cefc427818bfa2d231adb072bcbe5e3559c5f7da68b9e25f262f9f62e263b4d41d182ee701d46e9d3c12fdc59d3bf8bd1fd47d311039ecc4355553c0abe9e2bc48ebdee1662d9c3be708bcee9af45e89924c7172b5f426954d020bf1a02a9314d2dc01e14580e5bc0e62a96da6b0abe896340744e7102a448489ebe39bce2567c5180a6c18dc5fd10e274d8d01e2afe2e01261a6b39ce8417b06d25eae5515c4cadbfaf87d476da36bc80d27ec730fbdc4bd242c8fe725abc91ce746c7341585691287e1a8bf7f2086ba22fbec5c57315db60a15249cde71048e73f74d2b17feefb1f6b)
(pk 9 28 0x19e0bb011da69d6c14dc182beba7931b5b3c32f329bda67c1b8de0aacb2827936beaede315dacc2b1249640d35a201f70ac37a103fb517f04939e4ddd0acc6c94d58fd63b44e10e34d13af2af00dd93f511bde30c9ced108cc5b6bfa16862b9313d461b8dacac15535808e2db518e94de6169640dedb356f2450a4cf869ac7424957bdaca7506978054e6a846ca9a1b94d82e9a8c12bcd3c00b9e369ad5da4bb882f3a7ebfaea1229d47c18da7389d5d7c57eb0af4eb235f4c027496b2c9c4bcd3ca65763e4935a28be831b8b363a1439d46d2bece1ae0f486b02f687d4f13caa1b9659714ad26f4c772ef68114e34cd7f54f66de348a3cfd6ea21368ecc6c186af9ddf8649c500bc60dd24d8bf29b734421e4f36a914d7b1396aeb656336ca6f322d283caf21a674568aa94560f571a636520f55d68c9b082bf909147537d641abb0476d269c506bbbc67114e0560ab57f1d20c548a9a3f5b))))))))))
(br 169
(br 143
(br 102
(pk 7 19 0xcfcb0673abb32f76866b5a8daca3d6da7e2ad7f2dc1701f5af2ef22ee0a483ee3e069b6b62f931f506a798cb71b4d687686aa7214ff36d9d35b96a2e444c738d0b7226d0ea34db38f14e98d328c45ac6da6f952345538ad8d0b91629796b74c3cbd874bf86d461497d27136086a120c67c7b1deeca6b49d50c7c6b871d8992aebfd)
(br 77
(pk 8 29 0xeac5056d178bd8e6755ab319878ce6f176ef0ebbde236a9e165796aa796d1ccdb60d0e38f4d25ec2ca62ac4c3e0adaaf20ded91b5a2ef158ec2eb3b89cae9f9115c450f92a2bca531cd05ee330b254b7099abe92d7713333ee34ef15afe572bc370785d258ac1773abc48a1f1b42d8c7722fa99fe8db13df557fcf1b5a2175a97ddc767774c89f5c11e9d473ab8b4c7e4bc4751b898681db1ce32396ea7bbcae172a98db2f33cc34889ad46438823d37b52e7ca7e0fda81f452465b846fe5308be82f1afaa3df736ce62286bc50e6d94fbca1d3f33c58aadf542f4b8568d2f36919db4f7d32c71cd6d3cc67d1ae30e6227a72e8a74cdb7b26981a9e2bc5154bfdabe8936a55667412e399d3e891854235fd2a846221a7b9)
(pk 9 29 0x37b23325cc56c286e15d3a1e8c9895c114f2632775332e7819355784d5ce9aa994aa9f9159c26b529b3de6034fc4f60955dea45fc4456fa7b1f7ba1c5c667b19a9b91ddf4590e395533771a78dd13a168ac6d0ef48d5d99ad4b708d82bf8794de6b01be5a5553ddc8a44db36488d316e3afa3d8596e665e53796e5230f2d05e279b3dded0a118fe29c15e27b6feb38f67135874730bed9b234c2d3c5154fe9a15f1f43c21cabfaa4ee55bea1b9d4c46a0f0d0564a8ab1056f61406fb1b4db56abe06dcabe44bfab91ca621170effbea0f31834af1a9cf5b03fac3e36c8a74561e4b73cfac25cecfb78bbab8b1fade2c10dc767315fea0886b10e85ba9d301be95b6e394eb0b57845062ad95d6c57d98bb8aff429a166632d47d2b262b7dd4efb1365628649e17f3ac11cdb6c68791c50b863b2bcc61ccaef4f30a7d4ac9)))
(br 135
(pk 9 29 0x4a9243a3fe7068fb8220bbc2e07fd64570c0d578fbfe6207c0a058142e75fe9b2ef5911f7ecbbdc5431f419b683f7d8af2a466da3e79c648a29be8ec3e8f9193877dd36b22b88b24459ee3f8f82d11152fe0c3cf7e2ad62c904fae899f823648812ffac1d96e903588b2ee163a8335b4d48f3df87e5fbebfcbf9baec9b773e8ade72cb45c4e8358e164ff4af85dd29b22356295efb29a4e34cd220c58bf364524af1fdd64ca301e0dbf6b1ac097fe377788e23691cf6eb0b4341f80838a68a04e35da63ceef2d228eca6033617c35dc3f941f1a675be8fa779f5ac0d075780ebf938eb1f6203bc6530b60becc4bfa44dabd0eeb312605bba7e369ac7c93f9c1a47448ac32fb1eee89b14eb9b318ab4b434ceb0fc0bca3b5f3af4911f6955fb2837b148e16eb49de620857fc6e1e3ef1f6ffecc58501097b89b7d1596e3b24c29cf914296c81d8a0f36d01877e758ebf06f44bcc56be2970b54ef18f8a83abe44b78b1152a1fc56d10dc5db971d0ac5933cfa44579c6984d5e158bb3)
(br 123
(pk 8 18 0x18c3fb7c2d37e1e8c3c8e21679c54a345799d303a13ce6d36dac3b0dca32ad9ecaee22aa858da44f389b43e6cf0a81cce81163d0ee461902caca7f9de65505f8877364415bbc5808fe0705b592a3d7d3c44aa1d4f3ef4dc845e6b5077bf9c563231ba543a84f11ed639bc1bc562a79ab81fc382a1dcda982a0aa5474ae6d0fa23d3550990bce2e8e1cfaa7b05f6196798d3a53dc9c69b2547d4512a04df5e454f380f987af8a32b3ac1d674d9e60f2f8daae03e09e744a99be03b367a4e6b1c4758d7d0bb162b86f5bbf)
(br 115
(pk 9 21 0x3bbbefa9e0de7d58ef387e8c2b261a653d362a6de34ee62ed83791c3eb714fdf59d8d3aac936ee2fa2bce26f18d5b791c1bc3fe2634ee1df3f8ace5953e4936c8d09e72a8564c47c294da1bc69b24ed907dd6392514923e13d22cb539212b895dd1253c985dce13c9b1d44714455ab9f11a92a79efcef463a645f5a78aab53a8d54f117d14f723a4a8d406f385caed0c3fa4f11a61064553cb7390d3316fe342f8a840de7702532ab64fa57927c6f387da46a2c64668c186ea731c68698ec45dea320c5b4ba6570bb9cee635bf4f2a94c4a4726d67d42cc5de02074dba64a826b2e4274f17f28e47cfb208f6a794cfaca172543fdcd13965770dcb731354c6177e394da9e3a4a8e4fbdd971a01df648372bcaeef4d85bb96aef06629044d4f4926c1c836b07d8c1bc250595837afd7c5fd3e70f)
(br 101
(pk 3 4 0x1ceeaae2451fbf)
(br 185
(pk 0 0 0x0)
(br 108
(pk 6 25 0x2243854186f41baad66d317d09123abbef09ba17d0469d65cc0df14316464efa869b2a94f7e93834a65fe52bc73e4dd606f1a62d12d207)
(pk 9 36 0x49c56c343da4e78b2f3629d56fba73acf5b78d8aee1673f2a7e368869cbfdd1f1be84358529853dfd973facad9647574d3faede273b0a7659c3e32d12bb5d6147704aed9e4c29ef915d66f9b4fa0d653ab143f2ebae6ccfef2bcaa212b6b7938923a843bbe1eaa9d4f1233a8fab3a48da6329a9c7c76c577e34cfd24433fac88e94d27311a62e8b4fb8994f74fa3ee14aef3d08ca051a6d20d299118a45880fcb35b1d752abbd7c2fecb5b62bce209d47673b443237ceab2fa8e8fa6c590d29838d6e9e2656facaf692a9bf272265e1887be8c58630587d8c9d7970ddcfb7e12410837e559cf0694c1520b45de5f53d7443362119053dcade28c1ad8558d2fbea0fd377aa3aaeb6e9c4caf1ed5443270873c4caf629ccaec4c5542ee938d30addd02e9222cbca4f7f065f87da55b79c1c3ce1474e491e4b7156d8e204e5524e35095eef29c7cadbcd7aa9b0d32bcf7be0d36300ba58a457e2dac5f868cf75a6c950a8fe9241ac8825f33f28464f5b3143f2d6fcbf622c83190cfca83315fb0a2dd7dc091ba75b22fa695f955f60d6b09badb6da458e6d0d0efaafb0c9acda5ff897e0e261a637))))))))
(br 172
(br 143
(br 97
(pk 8 24 0x18ac2110ebe9aa5f358b315abeccc2dd9bc7a6a77dba46193acafd3137c895d6a0712276b61fcac2e9dad86f70e9dd9cd198ae66752a57622279d4c4984db9a98712e9d74cf3530b319adfa7d78f5820f9b7d745233a95b2b1d9d76af13bb5bbcae1631c6c698278fb6ded2bad5d66b0e93870d7e653439e6df77a7e6f8b9d0cff31ac5c8ee62fad4581fb50bbad050b54ed04cf78c2fdc6b7712e263face82852d90243e263fef85adb3e9585c5e67a43ba60b15b653f1aa2b0aa39ac4c8874f44aef17b05be78fb845f6e8b5df7b535c30a55b6c8ad4f8a1ac57df0ab86f69aa45f6ee9a939d33d46ca6f19bcf34a99a1)
(br 77
(pk 7 18 0x557dff617e98888efffee3e888f81d266a3b5a92acc3ea363e3b6295d673316778fbf7b21d2d48958d5328e244c6355cf5b3b9f5e6a621ffc4409d6a62327e98869c8fb6a9b2e72e9542d3f7983e3eefdaaf5b6cb3a5aff9fe9521fc44a9305c173af37db14952b2f59a1)
(br 102
(pk 8 23 0x1ce7506b38ad9fe796b7d6ce713cadef8d49515a1f2b65520d4d3bc208142a14996de1d891f4639a36f891b1a646c45c3dccc6fa5c7c19f96b69a443eea2b7dc34dace46a9d3cb358f4951afc4118df0c4d8d85cdf5f7b4e86abdb96047dbdead9d0885ed47a8705d94b5834ece44a573c560e9b4e4ef1767832cf1b934ad8b1a61d0f8addea7179cd493f4ae8607c5dbe2b67b9c6b5a85a69ce0bcfc4a1a7dd08424fe6d6d522b0844bacea9cf20894adf70edbc17721d7d39fac23f7a0c6a1677e7bb99629549de34cea9a3b260142c85825f0b9c8861d961f55)
(pk 8 25 0x849c1ade73857f63896f5511c7f1c53417973c27f88aad57e8cf2234c3a26cb1aa7e79f354cb6fff108fa278247a726b56efb2d1b66418af6443e3084d6739aaf146db29523869999f65f10a39d0ae7e8765c48954d2b99e4a8ad08d42bee2799f782a211a76719e851b78ce729a2582474d0ac5e1b5b095029a313d7c4a4cb5cf57309a3b044477e78b0e92be30aeb61592b3f394394c261bb621132df944a0b2f44946cc6a477fbcc26aa8717f6482332a8ac378be2272660d46d0e421f6873c3acc4fb509b6b9e2b7799b73db076dedb4390cfc8e089c4aaadb65348e665be58cf1daf95437987c6738b8ad8acae894272a95bc2e9afd128e3d61f))))
(br 135
(br 181
(pk 8 29 0xcf5bcaf4dbceee06f9e3e330f9582de726eb3935bcaf4fd2779b3dde4b2a6af555d9852b39eb0ce485c6657a6ce837eecb0ede6091fddc7bd66344e65a6caf7987c692feb893cc1bf7df439ec8967b2bcd2746cfa0fce535fe9fa13b0aeeeb4da540b616543be52456663d12a7e30a7feef36095e9b5f24b2c37826f9eef1f78d965f25462b57ba6dfe177581b273e9e72f3cecc66e42ad5eb207f29f4d62f13239b9f5837b3c2f8307c8e835783e2e2b3ad3fd235909c7c58c1d21496535e30bb3d360dfde08c4e127e25b9edf1357ab5829a1053f1fcb2ef364a83787e4dd)
(pk 9 27 0xcb0f58c47c4bf0d3168fe1551845aa2559895fb12a558efa3cb0ed4c222fb3f30988f74eb926dabf255e6d619cd12a4f148d92b947d5d4917d927e74664aafdc8fb9eee0b1d69650d13725529acf21a6632bda41a66a0bf98af0d24df9e23a5233543af38749c6b1366337279a99e2baa82355f9aafa1d359c869834e1ca6bf069c37d26e49563c49a1de6939c8f43fa8e3695df0fe1e9b6466fce3541af14de17594d65c3ba6833da4bea82dd54e0ddacccc62dc2c1bdb26b6f91249e3dcec2327076f385c93dafdf435bad3f0b74d7e6ac93cfe63d651e6469ca6a3089d1a9ed966315679c9f864d0b1d21395d8aaa7bdd1ddd645e60de1dd365af54f65349df66667b58d31f0eae85d825f2ca4985edd6ca339af349c353d0ebd63f95ad6e98f5f4590d1f6fcfa8eb18f3e91a6449d4fa95392b))
(br 159
(pk 9 26 0x1126dba871fdd6a93a8eff3ff0da2eb512ae705c34b5620d3254bc17ca2ffd8953882eaf1965a27907eaecaf35af4eeae739dc47162a4a85a3b75d6571fc3ca1189c46b0dacb74699d72733dd5fe05912b8ab29bed6c576d0f3d74ead95506b0b865f547f39dc31d0bba5d5f21fbd08e2750bd5efb4dad668628d4fe55474b42fa700de9d415692fab5056b3e804886b153a8e25565111a9f5a54e179d0bc34e7171e63711eb29d0f2720a2d0ea5e3aade4536690d0fff60bc6ddc35a11d65799d45527109f5dd273ab9c05a1653d9d432ee1bb4dd1a60a47f7d86998bfcea7d1f6de7cafd6c14829ba21257adf7b21217ede0fe4de356ac72a9f22212423e86f027bc0a6dfdd9834ca925455938ec6d178051a6037d7693bac6db386dba04ae0d3ad9ce0d774a6f6a4e2f1a6690d70dff34788d3fb00455b20deeb1c55ab7a695c5c5f16747ad6675086b67f5b974c2f31648b2bc50e036b64e04cf7c87f0d3d90b81a235b06fd611ff20d99cc0d2ed6efcee83311fd9e2c7ba2a5310824a65ba9d0e6b07ea965011286e22ef3af984469a24410ee1331f)
(br 171
(br 133
(pk 7 23 0x2482cbcbb9e49c52e8ea6fce0b0fc8535a58517b14aa2dde57a6cc43e4133dec4a5d2ce1bdd657197d8922f332b93708cc4764979f3d671635f5a69305b3dce33ee726f8a61bc3b1b62bb89421aded8866cadbed1b62be3d)
(br 103
(pk 9 36 0x3bc3a63cfba18bedcf3e5674dadef397e499e12b954716c8be01c51b582572b3174809ba399cec2ad4924f3a9258515af999303ee798d6a1b95585c3befa98882388e18a4af6c62bce20e14271f24b542aaf87e0ed9eeef3aea4933553f6d9ed7aaa8262b515bce8a199e12ab4308d3f60ace3697cae1b8e26ae29f564c53c60c5602591b426c2bba2777976f54c5b5190becf0fe2e54d0370fa6d1bba3b17659490d155ac33355f489caf6095535e70ca4ae97bacbaca1bceb29cbedf67bbd8d44e1717c8cf9bf6c44e9b9f47d35f8c7d017995d82369ceef178fac9778bd853eb05ac44ef3b3c93739f3eaf958ef492b6659dde1bc44ecf7783799e371f4209afb3ffc01594522799e84749434fd820ded93b95859cf298ed35822e2b38f83f4d83fde6790b6cee56be1c4c2777aa499382a9b5bd7aa799d32cd32ba98a93bbc371b5a1bac84463b0529adf1cc5c58a9394fe7024d8683b02b2f70e8b7157786f10d9ee8046bf36fade3a9b07c3585778dbc243dc0dd25349d34425e776098de729b6d3636a6e526b3faebb0358a2f92e0deaf5b)
(pk 9 31 0x93ed2bb091eb6c56328f8bb778ed5d80e786489d5ac295daf94dde25926daec1f7002e372a0ef55270ad9435597704842e27b6cbc33c8582ef94565f17676d477832620e49dcb7e2d7665bd5449645e1d9fb89db2e716e2dc0ba8db4cf5d450c4ab55bebb4197ca6bd5b39c86e496dbcc9bb0ac113fba84f392b7cdf7b5e7750371edd0212bceef39c4f5a92e013b27ee4ca93dc92255f052db39f39cf96144adff18028f6f9b690be5661412278e2b3b2bc684e1ba0ce45f1758e61474d79fb8dfefe22fcd9ce6fb6caf26937dbc6173a9aa38979dc093764ee3e0fb6d641bd9bac26f72b0dceee76e604f2e208db5695b6537f9c43d67578c590201f133199da6de655ff3b8ac2faeef98d2b2be53da374c719b9c612cad77c3e9f867dcad09aa5dd93b8126c9bcaee3bad80668be2b2389bbde37139ce7119ba8cf4badec518bf8569b3ce71b4a6cbdc2affd120de2f75b1)))
(br 95
(pk 6 20 0x137fcc6b58dcc621e996f571d06f5f1adce0fc03740324ff0104a6f07ee9a49aa1b9fe2cff639380de84b2d2ba0fcc6e479e4978b13aff28be0fcc6cac4f61a60d)
(br 123
(pk 8 25 0xc8c56b7bacea6328fb8f163f3b3c4c3a2dc098f14adbbd5dbac58a367b656c3f819bc2bbf17e0ad8d379378d5fb326fca17461de98bb7d15c57597197e15b3399d318930b46e4e5e858c6fa35506f6ab6f1c68dceb79d9e155e8ac241e763a30797d10bbf4d7b91a6c4cf49bc3a577d0afa6171043779d5b738664c5f8d8befa5517c4ddc2e3d2b8be56555e9d32ec4175a12b68301f39dc6a26eb16d62268cef9b75ace830b953ed15633e2700cd1585ddf898870f26b893ba39d534a30debfc5723b8165628641b837cabe167d5fe1)
(pk 8 26 0x92aac5fee9687f3fb7d475a62250acebbc2b4abb90b862093225ec2f44927bb9f106177d17d0c2758e04c085d8a9ab52f3ea38844adfbf0ad12e44de148e551d28efc262c958d934378753692eeb1c8e7b6d9ce0bbf78f9cfb1047cf68c7be0ac984a93021fc3fef91df4c41e42e754d3b50fe27a0c2e3b048ab1a63636530c6b2a3b180f9cbca3167b4632bee6fc388d97de872e8efa2b2250855638aaf936c845cba1b1f6f4d0eb61f2984e37271e7cf0a8aefc5193c7a633eafdecf3b148edf17affccee255bd8d2a9ed465789825eeb54185caaca84e895f0acbca68d857e73b8fb3c20d)))))))
(br 181
(br 135
(br 87
(pk 7 24 0xb3b4f65953e30dc9b098a890fceacf311109e541a48e45c65678461735dd54bece67e53d7406726234c7da55e2160f46c4456471288f9693bcc0645664fc3534176b78823b26d0c89fb77965852eb4306bed350625f393599840da26b399b1854d0cb28ed06166346e6d9e17393ea4fd60372e08741d0acd8e6691b5f49d3f3e81ee937f6af)
(br 152
(pk 7 24 0x4d2d1fd4e0330466a595360391098b05c9c8a3abe837cf0884c54faaf34b08972991c0522b04aff333c4fac23f654f715e35e28b385c807eaf1b8ed91a7cfb050edc57aaaecc5dce5f67a09e97582ae46982a41bbc2aeb44c7524419b6793707e9f9e6bec1777dcd0dbfb260f0efbd352701a6dcbbccaf391c6154d9fc2acaf591d5f41389f38e437b3)
(br 102
(pk 8 24 0x2c37aa4b28960bc6f3d762fabc839b3c78a174905c4f295de792a7d07d5df705f586f8ebcc0a5ba972c91596cf3d9370ebd5569107f843ae483f2bc3e44fa7a27f06e4832f9c8379f59e4df585dde933454c392a54cd85829eb770271d737342ccda7eee4a87d9bf1c93c6686d10780aaf49262bbd20dedf2caa628607f94566f858b3dcfaca3e33fc6b4fbc54183c23730a48595e610fabb651930c3847ac3e8bd267a4b430d46cad2553f9a7327)
(pk 8 30 0x153e71f15aec1f2236a0dde3b6592aeb0b8bb608340379d958508983e620bbbad94e791c5d8b1888895fb068ec5dbbd82471b996698831fd108bcf84cb3654c482df44df9d9817e6af3ce6796ff3f7198699d2ddcb8379f8ccab3b9dbcc56334a895938cd8de01e788898b8acedc53f778dad1615362c4d84a2b79b3dac6e4af5852357c9198fbd66315a4e0f2dc74959a2bdfe6da2793da7e8302e9578d09cc552969f42379c062b06f1fd5a252bd9b05dc45d6e40ab1aaaad15fe257139ddcdbcf3469df6c2579f08bbe71a36eef3ef1dd9e140379c49dc5c9a733f1366dfec29ae1d8201e93b8b36c98db251e3dcffe716e39df539acfb9e3e967696172951f444acee1bc7188be6af5f))))
(br 159
(br 173
(pk 7 18 0xdcaeffd75e66b1b4ff2249c0ebe0fcd62a2fa6cda0de3583fa78274f2252ac40dd7c634f6120946aa0a888543f2caa58a77f4c7f0706d073d78dd42212c967ff163149d943c49c6bf30ffd40ef13fcf43d2dc7645d69b2bd941f342bc3e1f86b9ae19efea2f95ec58ae98583c0ff12a8c64e34c1baa54f0b7fe91fe844acd571f59a0fc4ce9b59646a2fab8bf8a3b310d)
(br 178
(pk 9 29 0x33da584b217c37a9f74af82667cd2ef129946f46d1c7f14d1b68bed747f237ccff613d0139e95228772d344adb29199ab0a73f31c96c492af329a9709a6a5a662f3a098a216535b689a0a5a1653470718d8f7da4b409212b784cfbecaeff4529bcc3e3d511a3d39f6a92d1997adcba2f56a5ae9180e3735403a2cc76c8fe3d1d85eccae04e53799ec66d04ee3e22ffb588a46d2da378138f4ccc1477f87cae530de630d974cf8520f65693e4cd2d5bc3e3f97c8a3d0306986e175a5302717886b60d1d95d9b4a7815f6ff6b024999b2b095e1488eae5906c4b436031fd84127a1822944dd7d91c421bdfe665795e36771f7198a5d01e68dd06a9108b2dc6a0bb32b95e133b0ec6985e1a2e957a427fe617fb0a35418ecb219ad99e0bbac23b41b49985c0cad8fc9c7dcd1ac6dba228f59476ef858532c19755e06f349717f4812452f8b11bba6b13777d88a5a67d12a78146bff2b807f323ab56746cb2cc5d83116b6c5133183df6a7b0a7f9b)
(pk 8 26 0x678222de9fe63a7981cbc16f5be7367986dadcbbda4d999f7e71b5191a111346c34c3c4a889e6d62d3cd4e46837a5a5306c8e0746fc43ccbead38b737585a7c91ad94a8883e34c240369be5cc23b8a0a0f090142559f29955f991cb691a8da294f23b975d3da8d1b6308ec26a9154bfd94fa5dee7185e8d130151b3cc5ecdb2eb3984ae5c1bc8d0b48aeb571c6eb2f91a452b9e89b1783c25053cce988d7369a353e8e64706f091295e1f136619cdfcb83657f37891c1f88246d64f367cb691a2bd9d748dd6d2d5687c060db548d8245a3cd056b7180daab20acd340616bc48d569c60e1ae6c8d2de1b67837a5a06d15cb88d3991cae7ff980c36dd4d1d38cf46b531aa799ed3c8db19fc7fa347506d21a666d91d84376688a7996e8e1a644fa2727)))
(br 123
(pk 9 27 0x18a7d582bd03837b3caa876b43e62b958cdc87f8d82e7e359e90e6bf10ab29994e8a8cc67e68da7edf0a9e60ef11e96f4e74c3f236c66295c2a9a6a74ce57ac8d94c695323654de425712b1b095e279b5e9e7630959bd7af3f13ccecaa799580fe6f8733d366d32329fc67e34174cfa4a9e89aae74f30ab3c5d190e518a8589708e4254ab3c1bc74aea76532998eaf7ba7e162dd8ca65526f46de7e70f328595be7159dceb3cb7372e589da233f82775714f9e4c17a8615fd82d4de64d210489cd82d548874fa6677cd8d5dd5b0c9e2543423eb30705d3f6505cd4f3b320be21dee1dbbe6d5bc5188574db3c5750f1631ccde4a891a9d27438e8f68c9bd5ceae2729182a66f16dde84de72ec55099d77c275a6f3682bee262d6715a716fb09d4aa873cf8265db3ddc595b3b30a6fa1b39a2cc8826cf4a8653f12a339b67b956cfa4df706f759d3ca3a222b7e733689d64d3655798b064ef73670f59)
(br 167
(pk 9 31 0x1ff3ac8b289035d4fd52c284709dd4fee153ec89c65bb379a2466af254aaba33c2be15fcec26d2e87e0c3311ee15229ccbd2f7587984b454f30dd2dcd52b63eeb2a9178aa527cf0588d1fc48d052995b1f1cfb8466c3304f7f172e0bbaeb46c4966ae2f49c6af995433f14af4c7b5d1b5857a02b5b179fa41aa8a2a84b3128887cc4b767bad745e36b902c757a12a905c9de2f32bcaa57255a4d575a9e5b9c8c8148cbea34db30bbd56df4162f331aef4c445dca32535594df9b53cb775933accc3a15331fcbd24f60b199fd12f3837b3d3f132bce304af9d774ad9ef28f69517cda830f6cce734799ef7e1c031fc0bf4a6abb34e787ee96524a675cd877ce79d5c4da257b28af398b05f705c38a462ac342dc22063a2c73418f9094384e4a6c5d2226094fd5b7dbbde87dd679d3ce4091795653ca464187c8acf551b469857b4add4f5d4dbac6d02d5eadeb68d9147f2559471e163)
(br 119
(br 187
(pk 9 29 0x28dbe33ed315a45bb5d81bdb1594caa058ad38b729824ab0ed244a8604d77940176ea466820b7b02af39f216448a8df888712dca458798e531d0448df5153cfe2ad95ab71a46d28d98cfb5da9c1c0a802ed8277c0ed2446db281caa3b237aa11a78ac712547f3aa8cfa8dc182dc54235a8dd777a134381e48e515bcde73d9f51b3d21ca616ad2b5f255695eaf4c87312987e1e8848954a76ff9c224c03b3e0d5b229a46bd3e80e038ac6c254e3d3099598c17249360a272b6caea6579ceda4bc14fce091e9f6bb0e24d36551d8585faef485f50c2f620af99a082b7a3bc3915ed23a6c0531543519f54edf34146d08a706e99eea411fa90fdef3aa4c4950a8841c09cc6bd3d8bcc5164c511430e492f21ea4c8f284722d6c18852a419b64552bd0d564cad7b10b125a427b1cde73cf4e12a0ed05f510adc8a1f94fdf3cec731cc55d1cdde56c956d7a13e9862461c01866eba74f164488b8aa93b04e48f57aca6dd3c8aea1179f48b727e0e578f407e9954957d9384a26ee2b79cef09d4f26ede9a6778cbb64697c98aca7122ff98ec89552bcee2e1f2258a29e8a2b3)
(pk 8 22 0x49dbee6d80bb7dc35589e79541b854ac920145b286e55427ba8906e1dbccaa39ef90a244139f1898e1f49df44882148e62dc2b77da67242416cfbccabbec115b9e73299cb9703a28a37bb94c559456e5caaf347073ee3b054afc53db74aa49f38bef64b7451272ea335e84c13b3d83272bb01527390b569188b66f3f077be7a229dc455f44ef882153bb7d1ce6eea01714a6f30f5b7e72e8588e5f83262fb319b99b07ddc84063b24859c9654efaa1ba0ee94c8acb4f14f16c539d22f96489e9baac32c53eb94db1306ddd6e097d4e31e86edb12b281d8374052deca47f3159e72733d5479e2f9e480def9e7f3a78e9acb98736d75e254183109e98b3f26d6ed255651d914e456cf2f))
(br 115
(pk 8 28 0x8dfd749a4d4a65526e0d31c064497fce5f4112b4e2085c357d21393411125efab4d3c4dec8c3e47159c7b8434f8a7d5d42f921a607e1c6ca141b7d5e6388ebeda57de27753d462b2aa12385f06f23b4316c5921fe360acfe4c7d51b2acbc2b1dba81564dde5e17774a827065f12e2b7d87d1b490ba6ddc34dc306f393de992d1d68609798ffe0a195506f1875f42e5e031541c4b8821f53e87556b41b7986e5ff636d6ea31c40e9b0f837f9c16419c434c2e0778d08e3239d552346dc4ea3e99372326c9126b7b9c92b7a6466462d37bea78f4cc5e67538c5f5b8f48e070fbd82c760afce26578f48a535f449e7779d51257b46487c4afb0587c5fc5ee0bf1856472f02f2ac2e0c76f3cdb482f455bc1bdb62b0fa4a0cf6ef342e773c66dc91)
(pk 9 29 0xeb538a7beee6ff9c732eb585e037b8c0cad577e77b48e5dc13ace63440ff875dbba9c73df0a7b78a8dc157b2fb3c257bdf7d3f1794cd553d8575b042d02a136d5b17656f86b3707f7d94c4db56fcec102729c9c1b95da0d8575a1178cf3d683d0ca675f9e6c1507d777d366aa4e5b8e78a5eab2316f4f17bf3e322c91c6d49176c2bad9e832679cad85ba1f38e24760d695a3e3985a565785ecf79c53eb15ba7a4ee1f5d15d92e12e75de6aa7e687272e9c4a615ad804dddf0de56927a72b1be052997d3693e295e41e50d1ad2d22b2bc5a2398995e766f94f2f551a6b6db2ddd33d8ec7334b5bf3e779b176018e67b15bcfd66557865a226557503706f07e49769e2eca655249594f2d685a4efc559c770e20e680692cf53bce01c190656ef3addf5b3aef54a684ba3256f295b5d2f1773c1bcd6f33d8655e1799e2777493797d062b01b4bbe292554adb3da64e34c167a73da160a697de35a687e68706cea16b7ca6ee0d0af145f0de26f7a296f79e6cadbb9d95e1b506aa26afe557)))))))
(br 178
(br 121
(br 159
(pk 8 21 0xbe2e4a9ec4713e47174d17ace3712e0b1157c5f8252ed6a79e27713e8a371e25e8e35f98bef60de9e3a2d4c73ccf19c1052ef29ab4974d071ef65de370b1d07edc5e33582e09d3e7cc25e4d9b03793d680aaeee84fa4e2e2f4d9364113e4db2a7aee51f6575938cfe036b21bcc2170377db8d50eb411c3827384574595d9ace824645463dca6529c9c775f62615847a62c8c6d0d30fc9f832beef772d5645d8da73b0afb00e266c5957ad99f7e3648d86cd6890a47f6e6a90189738d8374a614c1b51cd1b4c40522a3693e781b208d74f1f)
(br 171
(br 115
(pk 5 14 0xef8d83c495db25bfb8be832b3bf8c615f2624c1a3946e45f1736c2c37592df4f06f)
(br 143
(pk 8 24 0x33ced2eef4de137b5162b53752e16af2566506fee4de031359304268e45a78ee569769a9bb6db9bc62f53cab03789b2a9e4057da7e0aeb5b6719ede37f8829f8e6d177cdfb8809166ff559018ea24a7be722d77c3620a7ec10254f2e2a791f17c5f14bcff3da1a36d101434c9bf04c2325c49fe4626ef749a1480ddd945ffb269cc5fc13ec73f19f62b0180a413c60fcc79256ee6531733c1bf3c5e6b17e9e45a91b9428e373edb37e1c20d733071bcb5bc8d65f8d91b0fad7c6306ee466f9af4307fec2fd2e5b5b61b36ce65aa9974398536a2efff3)
(pk 9 25 0x79a9d5b158bd066516fb6748e79d3c3a53f863e6ff88771a53cfc53ee389cba374dfd441652e21375f0fe9749298934bd430142fdd26e2ff9cfada80a53a795d937bd53ceb23bf0574bc5f304bc0360a4d762a1ab596bb778f8cf8141f7e7c34bb918e66166c018fbbd4c5ff38afcc599e4c1f13de2e4e19e736eebd53645ead9e63ef3a9cc2cd9e22c97ace1f0c837dd778a3bcbcd4e6a8e6f3b0ab6bd52b1656c6980de2dce02c7da25f135a6537db28ab17d760b9b00fba9cda0af7de653d75e329bec7ceee317b04732eb2b0a8941cd81416f673379dde71b42ddec1305e72bff1670fa48ade716c27779f29f12ef24b9c165e0fb0bb8899c8dac4651d56de3c28314c7aa246fb53989fe5f39ee0fc41494d1702f0a003c2959deae68eeeca84e2d3f4db7a2416c536721757)))
(pk 9 39 0x150d91d764979c56368918bb7d8f38fc9c1a07db6ef0bbfc56747113c8bb650ec6c1f167ed270bbad3c704ad5f5185795de23809d89e36ad6da23a8ffc1c5911e48f279a9a7c1f65278766c07ffee4f17b8715de17f87d1b63448d37834ff533541f9ed462c3a5f49158e21e41f9ed4616c69ff27576079a49832bb0fa9eff6213e558dc52e124abce2b0dbf62340a3d34126e0ebd6e6ef0bbea14c3e9f1765b8e2468794906b6d3171a4df13eb46236d42c4f3d8919889549de778891ffc38aed31cf6f1870fcff7227c6e9bde7c30eab9b6cc02aed399e3b7e496880773e282b1db251bfd14ad2b29afbc60de0bcf315c80f4f20dfecf1373ab6788bae94e38ed5f60d1e81c6667a6e17158ef71c7b65ac978bc61d713a545f7720a7e77a0d5b21c5d25b626fb1a2bed96da55fe1b01d242e772b105e3399dd269e9f12a770b891b66b4b70145f20bccff3a0b8ec383b7458bfe2a7a483f5fa6cda0b816cc6d5f6215867d7d3e2f83ab6170ec953cc4ae722ac1fafca782104cfbeca60d449dc7648fb597a3a66a826a8791d04cf96e1338bc68dbc44f4fc16ae2fa363f85aecd8836b654df394c2790d12a6d53c5fbf312f)))
(br 133
(pk 8 30 0x3c8779a7c235f07e209c60da4efd78d3f5786a5e2f9f6af49d8201d5f1267818ef2c032bc3269ba2c13badb9b03d82fd0b4dd9cb5311ab92e898ecf69bef0be1eae2fa7e576fad5364d16659abf4c46dca2bc22f991608daba03925d2b0891bba3e13e36dd3923becc5de572997c762b0b13ee32bbad5674fb754c611530f54b70dce76157a3d35857e794d670cbbc76037d55da0cd60fd8539f2c6d1360c7c6a93a6cc54dd277abd6c132bbbc2ddc8b646a0f2de7f78c1bc0dea603159c87d98bafd3a95d8ab78ad0efb77654da255b2215b33f50e3e368f7ce609e7274f)
(br 187
(br 141
(pk 8 28 0xfd2ff2c45a66974bc4caf53ab6596e23cf2d5cad8144f0a61f0f5e91eb4bb3657888d44cbba5b63baecef6ffe86ad6958afa708aea6cbc2b14c7ddf0ef384404f5b2793622f3ab8b0f11f2bc3dfa4713c5e2fcd8d5979407acb864735409d963a0af58513cbe2f4195ea431d2d62fafd94f4cb0b7b009c8bbb2cadb58f55206f5050d377d8a70ef12ee09be35ca32c0543bc5a2af5f32931cc5e9f)
(br 156
(pk 8 25 0x77ef0145ed139d6a11e7b299eca4f0b64eeca891799846352b4d7d9b6772bff3095e2bd209ecd5c27361261c5d96e3d53b454785273da6998c6af7e5bc4f3f82b71648462b5aa13e144a6dd124899ff57db49a08e2623f8ac4927932b9766cfaffb64bbed5fa68f553066167ae882920389f2d1b5f69ad23bf0d3cca6709c02d38d57e3e158affe1f492fcbd7ac28dabacf6b065a3aec3273a697624df22a71f13359969e2cb33daa71ec90ad84bc4d899bfd)
(pk 9 28 0xfd0f95eff153749f17d5e9b7f931ed644fd3cfb2befccbad5391b09e5b08ad5b7e88a1ea7c9c46d75e62b5ffe93ead9e384bcff56c56ae46c7f0bafccb456d87c1bc0623acb307602707dd1ccbe0b8377bec952b9ee36a77f9fe1f43997854e6b1cd3e26c6d98ceb4062bee09f263fb6d2d33f9e3b56caed90b9343787c06a613ebf3ea9a1efd29bccd04767d5ad7b1b15c91b6d05fabd611cce32349514cf6dff68f5b2ba3f8ac0ec62783b17848eb4c1187ee9b75b0917c1e6aab6f6495794c5e41e90bbfc0956c02a7f74df1f37c0cad17ca14b8275384bc41bc4cc25eff1db494f04cb3dcd994cbfafffb0583c2e6875b0fa6df678a1e493c5f690fcfb660f9ecaddd00a13c3e13f2e2a13995ec92c708efad9747e9e27c8229f9527f45d0170cd9849f5aa0dde0deb7af994995b0ffd83e1f9b61f3c5ed993667fe53ee1be8e96e10f866ea37bedfa017fca306f168bda4ccd52b1965f20fbb36095e194db48daff573b9995dfed22ac566133267334a9e2f85fde71bb85c3e926329b307d3e0369f3f47ee95e0ad7c1fffcd00ccb8233fbe574dab5f652e56c239f991)))
(br 115
(pk 8 27 0x5731fc3f815ac9f66b47faa6d187ff1057462da2449044b8e615afa9e4c9a0f4508abe0315ab54fe18352f80e2bdbc1e8b1b15a9e23780d5bdde30c7741db36d4c0f2b86f3b86bf327d6ae59609158ec2caf0bbbc4101a9e923e0ab3d94f71f72bc732b8af9b5a85b2cd57884dee68a71a972ba365313d7cdb5bc2331978beb205eda9ecb2615cbe2df6726a958ae176285b7c37911acee44bf35355ac22e47120c5bc4a307696131564237a2c93c7c5e9b2b8997c6fafd4f893d9644fdb2346b3f9dd7e4271f132b1cbf5344ddd3620964bec2a78bd467a5bc592bff164beff49c7ae18d456c7e7)
(br 101
(pk 0 0 0x0)
(br 109
(pk 9 30 0x4c8a26dffd9ff4f25406575d3fd6407350b1b40f5d9b2dfdc8da1d9e3e01e8d4e037b5b28e079591b319221c1d4c7dd1a6d7ef6f9c4f8593cee2e18e5d6c17c594c0e0f7d9c6939e2cab6b55197cc41e53ee65cd19fdcda57857a7d261c59ff11c99e7a787bcf136da493e7380c4f15bf704c11726ab834ff9b22069471b3d01ecbff3d9fe9f03c9f0d7ea485c0d1f03f080fe75384d8c0d278c22cf72f85d9f256a49369ecdb830b1654e3e9ea83e1f8bca3b19dc3c9b2f7da695e0f8688a17fecb0355c1bc8f89962ee7b0506a717cbbe33ce0dcfc07939b09d3f085c2fa480cbb3673a9e170289fddf60fc895e2fb2c3426e4911b596637d8371f2bc2e351efe81a46f2e8c2bd7d88ee5f39c1fa1d2d6fe153d3627939c1fe28be6d26e0c711ce2c88454c4f1ea8caf1abec161b5d91b53c2de79391b3b9128e9ef1038bf969b49dfbfe1970636bce471a8f434aefbdf84668441e56f2d255c8307a1cee444c737db04cb5f163f708c9713bc709258bfc8d9e84c73a302d2292c1a799616ee1f019e645fe13a7a98446d4de92e274fdfe2b4492a35518f40f51e5d6d3fc3)
(pk 9 29 0x8845b89327f09e7070f97eaf0897bec16a36dfbaf3ad306f4ef33da8327aff082d63255f6938bc6d07e29e6a60fc1bcaeb535834ad97c576df0173cbe38bea0681f8fe92b65e9b15911edc2faa6d2707e27a8f862bd895cf151beaa76da362b5edfa0c6192db15a0dbe0f18a45847d4f2fc37834571163dc629abe2d226fc51b771b8440a9395d6994cc61cc611ff0f1ba4956f3d8529fbd3662d137d7ca7ee577d54f15b48bc8f9c8dafc4f788bda4ba9244af6b1a197d6f26e8379cc3851d8e6c6f2b91078bc596a87b4883c732bc5ed3e39e0d755a9e353c5ac472b65931aa0d358e693a9e208bcbe19134195e9f160d62fce078690ec5a45781bd3f27c1af186eaec0dfdd96d2831f53c2e44f19386b0d9b2ffed8a4918f4931749e17ffe806f389e2f3bb098ff4ae79d1bff697d836a45ea1c8d87888823503eb6a78bc07df94fade92fdacfdf389837ff2deff573f58cada7c5cd)))))))
(pk 8 23 0x1367a5fa3b5414fc2b93cb7756cadc90f85f36eb8d908f426ba094927dac5f0336fcc27d5b659d47f1eb4bad1b6b31a6d7a570be85b7de330fc8dfe87dec4dacf7508b615243da14f9899e6786f550954da1974a6c52ae926ab89f5d26fd03789598435b27c4da4a63b2a98bf4cf6c6919f7ecddd10a7c1bcc7ac215f6575a48853e62fd3329f73bbacfdcb1f2215c4c898c6d60807ddd646eebf5051a9ecacee9b7227dbeca1f5d178f41e674f)))))))),
(br 135
(br 115
(pk 9 29 0x6204458a5f1ab28c41d6a0f54b7da2a780da4aa12a0c895a7af35e5598c6aa79540eb500818c600abc76beb501cbe06d89cfb1ea89196ceb6bcc7445f75809151b2995e8317feda5270f29fbe157218fd904022203b38355fcb6db23a0cdb56717f1be702ac0955cf78d9ef160b693888557f77bedbee47616f3958e51b3ac88b62087656cb1d62bce511f65b650fc2fe228df5a4e1b89bac836f3beddedf9a528c6021baf2454b49f52ebd4e6b620fda47c15b1018956f690b2f17cc6a50945b294c46a73836df5a91476bff6476db0a06e041fde39f18a22f9f76f2f2bca91619ece549cc1833ebc7dd7dc1aef804353715f2db7d6bf66160c62812378b7af878779e414c0f9d0616b9706db2dfa79b8f781db7e14ac77f716ca20a4822f92e3e94de75f04bc673ec2b456729e76551115ed8a26215978ce4ddf646ade634be104acf38798d0fc2a15b12d8bf97121dfe70b712cb2f77250056f87635fb31bbdcb85b778e959f61b0d4942ac7502c14df075e4bc4bb9b9f74f39477593)
(br 119
(br 106
(pk 9 27 0x16dde3f924021f967aed7db6ee1287dfe30b7a2492f97677a492e19c292bd6aef43a9eef6fdc419cb6ef5fcef871ec855a83c8759f7f3c8307bbceebcc953c94a2020fc523316c88378dbe5ea8b3cb2c4b89425caa1cb3da85f9ec118eb96a413baf96aaf1f43cf65513f4fc28a79b17f9b3d24c6c77bacb150541d792eefb4441e5e0996efb5155dece52e2173c030e4d8569e53d4c5d02925b2494f552ed1c870fabb7f03b44b65636e9e35f6c759e2157922d58461c5f2d91a110f05b96533ce873166c1e2d99f822a6c9766c76fe16d2d37ca74f6c91c2d3cef15f60afe5d1d9b2bcf126e9a22bfa6d8c15cb17de71ab1684b7ca79501f83336eb14a7b11ebd87a8723a9e4a3182b36db1107fae0459e6c5ecb4142df9c9b0782a5ba793e65944ba2ddfe0c3d1d54865b27b1041ea777b440ebca1dbec12b89)
(br 114
(pk 6 20 0x194917b44755cc1fbc69fb2c1b771c76a496fdd136ec18f7520657f48bed7a498dc4eeeb51d62391115188c47ddc028b7240292e4dfdb1372f66fe0475ee524513eab59727)
(br 113
(pk 7 28 0x1d920f224387eb5159881e2262fab652626ead51b1b42e7a203fd18324e28441ee4f3d9c025d90ebff78925b07b9d8d1c85ba78b43902a785be265bc45b397d1cd48445f738253e4e39dde4497a4bda531fd1b59c5da0c74c41f882c5548a8625b1f)
(br 109
(pk 8 27 0x29c398918c8af9360a470aafe3d1b4762fee5f3d3648064e0d8477d6f9a449139c9bb641f81c670c6be1e2094f251b54ec51db5f3629ea7229555daf9765db503c5f08b903826791d829bc8a2565af22db5e3d08a7d4f1b17c76729ac17b19edf5560a981287e2ccd036bf259536d4275af71270a85324178abc51db267b640d0e01bfb7d6a5d1b97cf7e726bcedf3ce746d176c52b07a2c8cf71562c80f146ff792aec222da36f3b15be7636c455dcfcc62fe32670dd951ddd1f)
(pk 8 25 0x7741c6c324f86e2f31679de4a9e89778ea53c1c675fc9f6b9ce28ad5ddc83eef8721cac721e3bdb68e8bc721e1f41867d783fdc4a77a70066a1de689c2f12b3de35e53f5ab738906e071efeb961e8371f0369b92ef39159d9123931bbef8b4891244b8c094083cbc47cb0271dcd863a79157c9f0bcce07b9c872b25b2489cf6bc2b46efe2ff123e01d3e5f5bfb96cef08afe5f9a8d8079b06288ce779d934445fdd6a2b0794f16d37249b26d8c892d9364ab4f62b77724d4181c2d0ddb2ca97cbf8c8083c3f1ed962de7be8abdaca8f51b390dc02fa4dd687a567b0090ab519c892db7c178ad3c0787008784a3e1b4e45e33b7fb87a0153cd8ce2da241eb56fa9f06397753c1e9bdc4178dc235fd34be7dcff3dd)))))
(br 113
(br 152
(pk 7 25 0xe44c2a3a099f3d91d96451f58c750e5d152635b978c6d1fd09d9efb2295da395de0a49ecbaf381806aa13ca1ac540e1f8e55df98e588105bd63ebae4e0d6bf742a31eface2edf60dcba2b822e8abcc821cb5bcc415d551a2d61f8c63181312f3c51463d660c9dea00af894a6454fc63c69128e2679fdbce178a9ac73d65b)
(pk 9 31 0x1deead44371d5481ce7389f29df96659569393779914caaa16de762130f0b7a265c49e72503d7f725a98a5b65bcd27f18e455173f1b22a6a1cdbc0cca26165fceae4f32d87d2da7e0e799ad061e3919cf6138307eb56cb7cb5873bc585b779153fb79b60625220b609aaf82d91c9832740662ef1a9587c013d4886be71ea02bf98e4e7d390fa724cf579c8a79fbd3f49cbed115eaa5bc0cc458d6370c4457d7f128455e2b41403e733c7c03152d84f06481dcf16d5e0915b05a1f58ef0d82ad585a415952bc1faeccaf7836f530588fa1e3edff2dbe1cf25de41d761924abc562c6583df6d41f33c65be3eda8ac1f5a0e3cb7aa36cf5ff431ea2bd06aeda180d6a7d0ca25a24457d600f957a95e3d4644a2f3503e1c47418670f0f91bbf9ea2b4900dacfa5b2d42c7d1a979b62a0f06ee71cf9e2144aa902db692e0115dfd94c68b63506c7c16bfc9f387522179cde0f2d052486c83ad3d95abe0396c2df9caec59966a4c4183ea181ee77897f927a9057d1ce1b00f9dbe5ac382d8395bbdcdd))
(br 120
(pk 9 34 0xf38bd1bdf350b4510bdea5fcf52d8e54e1698c9baa0a0fdbe7ab5de2590197de693b05e34fd0e04a7a37b201d79b20216e586737cbe5922b05af2f49ce8e5257f65804b66d007a2ba5f6094a022fdd2994a8bde11d75ebb25d4193004bfce5bcb78c85e4db6f19149f35d9c5831be8e8b18e4e9fbecf68718e363585a7b6dbccb659fced7629585b0f0c1622b0d64a1c4107ef1936fbce591454a5296daf1caf9ce9f80c1c4716c060f614f673914be49ef60a1c162f4939eeb15f617e7845ef159d0b60e3d72daf2249005ca4989309e084cac2767659d8112d9cc921f7c6bd897f53cb60b65e742df9b5c2ff149cd78ea1cea44630bf57961604dfb50b62d0b616c896ae5ab0f03a071b4b6d5878d5be8dd767dbce26798793ed96fad46a174a1d0996d0e163680caf287a312d95e22830b5a2ef60ae9957a8a27d1f)
(br 103
(pk 6 24 0x36fbd9eefaf3477cf32f1c7cb96ab736f5c2f6a80a1f5df50da26b2d498d4c4154f96bde49de6b1aa7eeed7b3820a6e493f7411b5f7957b2a0c9dbce1103653af04be2b)
(br 106
(pk 7 22 0x5f19aed6a0fc677d91c33c9608940f319ed3558644a5d9335698d41d4ddd33c3c5b137b57d97596a9176b516d37971a8a22fa2441655d4dc93ed8a62f6af2497c354dbb06124cf36f1b6d06ba5fee09bcda1dc83f78d6f11cbfbc2f36924ec938575ace2b)
(br 93
(pk 7 24 0xd66bc6b947db2030ce9b8a2a7b0a832c9c83e7a8a6e75eb7b0a0319d75962083f49830d72979cfeb07f449a2dbce369ca49ea137cb9ed17db141fc11471adf16a22039534b26b54a0dd7dc6256b38bcbeef)
(br 174
(pk 4 7 0x1a3e74dba7d7791582fb)
(br 69
(pk 5 15 0x1eabfabc875f01529acf9579ce150c96ddd9560825e7)
(br 118
(pk 8 31 0x8a1a7c9ba7c058aa765b5eb4d3f213b3cc58bddcb98c6f544f814774f9a87a4f989b475b5ca83006b2314ff589f5a864caddf10b6af0f5ea653cecf3d564ef74626a9aeb788dcba16de735b2f3c9a6a9f8dad13d5d613fd6066ff8d760976bf74d5a99cfa06484f4ed779ce301a6980663c5ee3d1561b90ead3d9d5cbb677dd6aec88ebca06cce651131a7da25fd5e01ef8af32929b6b432dd52831b6ec91afcaf1a0cadeb31a7ecb1a86a35ef557bc57f8d80c673e88c9c8d9e6f532b27c116577bc51)
(br 100
(pk 4 7 0x1d6caa68644abaef0472c9)
(br 202
(pk 7 23 0x44dd538d4f6db239a199f615de3946d5a3a928e6bf6c255f05aadcc4cda13ab4f554b28625d963a0f312fdd579740cefd104b8cf7f688d0caf39c33356a0fd85104674189a040c02f51a8941f66b939d8512a0e36a79b31eb1ead757b7d2723bed99bb45ca9c754a168e75127c2a46fcc5e392275beb2aa6759b5e7)
(br 114
(pk 9 22 0xfb190dcd6870aa0d4a2d833a2355499e1b0545f7a838f5358be5b927b45bb51f37f0b7743bbe75f726c9b925bfed790fa3593273bc5493879274da483e0a5aef8b633f7efe6bf13808a9810383d79d7c48bfaf2efaf3d81c0a7d9edbe6ddfc7b2d96b258a0b76a7b46c884a673ea1ebe22a3644af8fe27cb6a5c8e5ae79af83006976216d9ed0d6f2399c4f8ced0fafcc74cf3d5956fcfab5ed3f419235310ce4fab48b1a7d548c2db1865dcbc4db5e2e2a903bedec3201f316cf39226fbdedaf3eaa2c8c5eb4c32b5549de2531b23178641c2dc9a864d5acf9f0b65d9343c2d906041eb5145d35fcab591be2f6bf434d30aa1c7d2d8d59e2519c4fe6c3608efe4dd4837ee07af98dd722d83d36eb5391c6be60d89f8db6c2aba114dc926c49375c9b2727e2da3679cc73e6fe4da37be49b535e318789ab2ba0f0207979be47db0be48d4499bae013df885e010f2ec87b52a1855cd46c48db6355a8bb49bfb91b696fb516d09cc7be5)
(pk 7 30 0x1c8f4742aee5b0ddc303888bb1ce54eff6252ffaf08a9ed78639a04ce77368078657d4a152cc4a13bec0ceeba72b598e07c6c234e529a819baaec6d6556f528e5f6aede65d03176a519d8a051cb52f8b6baf63b92a981ec52388a9e352a273e70b57d227112074f9a3503f5e47128e8f432c28a22083f1b4d7c95394c67eb03dac0189d115b741f06ef))))))))))))))
(br 159
(br 195
(br 102
(pk 9 29 0x25c373067f06f51ea19622f414beb5389ea4ae419ce5b20f28e7a463a18028335a9f48a269222d8e63d4c55d94993e6531578193d4511b5672bb5154e9eb0bdf534899b0da1e0a8022856bdf54af2da5a44e1b6696ed726c384fbc157a906a78d82b4f3aacad22fa11634338a8792d44bea91cc1ef3e95e3eafa363ea9e0f3c2f314d569fc20643c44d687229341b8d9a5f5947cc27d4b44ff28c8d5d65f0dd5236f70f5ef1822d8fa7e6a5ab0595890d4989fa930899c6307bce3142ab55277fd54d30173c4fb0ac887228f8bd1b13368efc236cd913d626acab8aeb5178da2daa9846d5e4fa3f915dc5b46d7d08c21b84b8285525763ba4c2c18334b58851b4f8aed2c41f89f16f5e31eb26d5e6093f8d80c7cb5304dbdc1e211787d37a0cc131d244d22fb05ae8db4bb83c646b94c2d2fb5b)
(br 120
(pk 6 16 0x17c6d3d5b2e31a95cfa2b86f1a57c9f42b781be0a2ba287c3122817d8da830787d95999eaf1ad9e532bd2d53db21693)
(pk 9 33 0x773bb139fed6ac20ab2c19513d54f0b414ce6af26f613b39ab2f3ec2bae2fc147b7b878e31cfbc0decacf2291c73f308a96bdb64f57b5e613190d85fee6d4fc67fd8f8afeb19bac223e7abbc0c2fc10be1f62c10eac4e70d53e832f8455e662f13ff56ce53b8dcf51b5df5b1ecb26b9ec2dca221f75b04f57d17cfb629f99f82107adaef30fa11881685514fab78b6713e5131fc27e228998daa7bf3e095f4fc061f75e9015ca0341b089754b5d0e8fc1503dc1b0f8732f85b57933d48459c109f78bfa5e7a88c245ab3565ef10dda2ef3d484516082893d2f375cd874cd850dddcbe7a8426a1bb119e90d53e0cb23ad9d3b39f6eee7009b45fd4439ddc64fa26d44cc6da71af35e5bad9ead236b044d9536d403ae6901a6dddf6b3b0552ad8da661e0da1bd6ca22f837a6f783226e84317b54abbad9ce1a9880d98c46e337d2699ea23d46236bbd6ed41b87ac8b7d6c1df32d85b8fc599a2362a057a19fd86f03715032f3de0cb4af9f0f067f32b7ae024a6b8f5adbe8d3f66ba118abbad83796fef00be998c1430181bc5b0f5ead7a460c912f57)))
(br 140
(pk 8 29 0x236476633a5a0d8fb053187f7196e0b75aa677a749c8deb9ade6870201ef3a811c5f1b4b4feef70c0870cfef6338e225e9d75aeb53aa1c1fd995dad792620c133b777781592f9ad9e872b9145b5d5e5e7ab1273edfc02d62d83667d639d48a35636f319abaf2745129cb3f778af45b799d50ebcc7e35433c18a2a779af21300e1ef27c02fa27facaefbf6866092db444a8dbad82cf0cb976bbbc6d5d16eaf79977087847e9b69813556a3b2dc22b1b48ceeb58ec6b35e4fa44d9620cc6a5b575fce71dce9aa0f5d6ba0c07f7020fc0794cb36775d28bbcef8214d8c74cc7f1ab3d7f7d4d60e96f2bbce76bb05889f17d9af2c2a25271280d3622cf19b17b45177fd858452202af329675739d069b60aebbd8a2257b1a93bec32d77d1f74b65e75b)
(br 215
(br 125
(pk 8 25 0x30b3d796307986f5afaf108b8b5c0884c6d717653012acb5b4c426a312bc3f4d8d7635231738ae6d10b58d6cf19c447c6b1116f482d0bcb6ccfa8bac77f07af4d5691ab5db2c10139fac631abbc76a939c1ed767e282f8c9ce0fd7a6b0f96db2ef3300dfc8583f61897620ade738da3b15a3b6a25b2989599afc21f53ca95975b0577b82dab809d582d7697d12742a711288aec2d222f5)
(pk 9 27 0x3651c93b3d4c49f0bd4d60a94c88513d4378d7f3389c3bd309991a3899f5d5e5ae6b7d2e98c5a3133359e64266d7778fc675a5378905d591fcd98bed53d0e5ee12f584aa57938cc379f46b1565d1797f4855b5f272e9ad09355c29f2747662bf7349986f0b46bcd7def348da6095ebf8364749c84eab6a83795d88c564579b0b7dc579d86a2523f8d9e65b35a9e07e1bc537d663cd1d4e2083f77a6d8a552bcf56794e5b69b4fec1be368749cd52362f2dbaacaa2ad4e2bf3da2176f534e08af3558af333b12766d177b15a432a71562507e553d59f698cdf4d3362bf0819cbe4ea72fa1cd611d9c6d4f678646285362ae115f4932d361bb120537da06caace196a257b5d8562bbab93564d3de9385b9b68969a7cd26d35c9b059eba550f0cd1b29b8611b5ec8d8a194dbbab8ccda7f0fa8707a3f9ac119989f4776767bb8cc981e32312081e57b3e31a7aa416da9ce7a93e59cda2bcdbda01d228f589a9f00ee934516b0bb3b0ab14bb3f213e093fc2338c598c55e773d569ba83cbafa03cda1b4a2eb2bd8a7d6799a6e935ff660d3c8d8c6455266b4d7af16ac2a289f58243271f))
(br 205
(br 125
(pk 8 27 0x622d16c57155fc04b28432a7866be62ee4fcc47dd71b1dd5cbeebc149c1ea70666f3a8574202eb161d15ef54f65409c05275383cea9bcbc7b05b1011561b83f4dea7079d462338a332eabf78cc42c4ea1ffb03e9fcf0ce3693a9c1e754df9477a7da1bb83f0bebb655f693809ad8acf0f86e660f539d5948802f6bd5383dae6b5a6221ba6f5782c123573d8fed777a139cea0b6b07e018f95ef506d315749ddd3d51449f2caa46682169bd671710dd6983f3ab3cefd657fb41697f1edaded079d4e82d5d1d2202197d)
(pk 9 28 0x17d4c6bb21509dd366fe0ac9c537d2fe710b48d0a30e2bf3c7762938cddca7b5ae88df559ad5e6a1651f28bc277a23cde4de7411711dd99aed315e670514daef177872ef586a2cf64d3f7780dd6f11119d8ac149cf52fa9e875d67d9c4deab778c83336236ae82864505aeef23a1dd5655131b436e783791b33160ba788e876be4e5deb423335bad3657b14370b341a718954af758590e2fef05de837a9e31b3a3f53fb46b1fc53897d020edfd0ea73e9af560ae557d678ab16a4ef35ea1dae65151f4af1149d0ed70abccaa04163236878bfc6c054e0f35837bec5fee8fe035ea0ad5bed0ef33aa9cd489c178b14ba672988a4e7d0ce36b30b7d649de6d735bc4aaef7719d82f519b2a7e15578c444f54fded3ebbc06c121cf17ac175c6cf578bbc458a33b3df6031fdaef30ca0af6a1cea93a9dab2bd52511f))
(br 200
(pk 9 28 0x690f5f6842f1f69e3aead65332bc451ca60de2a5d3bc37b58a7d67994e1c2b8aaeb181b43a29b2711fc5f8d9b28dbe91b2342a57168b672e5f7983fa5b34d7a5856a22616d75d0bba55d0667df62f70cda2f898db8457c126e28b3d60b5514fbc17dc622e090796e85b534d75bef3ca7330242a9fbedd6572df718dcba5af69f455b5caacf77ae82f9ba5855e1e05a458d0abec1bd63f78d8fe1b8fad677c5237f54eeaac7dd70ea38463ed6af4bd23675d65dee66fb0dc7716b5a108f99959f3ac37531a4e222f0d3f30ae9af94d633aa44b8462a0a8dc76eb2bf3daf0e30dc447771e556aa4f3bd0bbd27d52ebe058bd7c3ac4149a98da4671d88714ca728dafb0dcfa00a79f61437653112af96ab22fee651df35711c325bd0a0d85692bc12c33f17464b51d111fd5cd3e6423ade8aff5e5c578e3bb9e310b77eb2d843821bb971d95ed7b2ec8ccfa8d6ae843760b4bbc44a22b82ed5de288820c978f6443707e83612bda5eb5b)
(br 120
(pk 6 13 0x3c5e63147fed3d72a4e22167d542fb2d37d3564c2d0207d4884e5d144d2723b311b8906fd930435419f5b8dd331f)
(br 102
(pk 9 27 0x6900e116d0527c6bd946ce723622d92f1fd5bf55069aac6a34bd44cbf69858a273964039e2fc15fc9f4d984b6ee5a734d77d115847f6ad0884d66f1c4c23c73c235386e45af79984b6ee3ecd4143c164fd489bc083fac27f8582f36461bcd3eadaaa5b8888ced23e5aaa187d0626eb3b29d88608fc6c5b678bd06ee1a9329dc378a0a1e61695fc588588428703de46d8259c3fa5cb8d70516c5e7b7bc4dea5ff640feb1860ddf366d11b35e0a9c1ebf817a4761193e7a9141442be05e7d68232d97f0fd6f20c6d5e8dc425e41bac8483163b17a0a215f1fc5b0216c84f5d78c5823e0542dcf72e061d7d0da83ee23646cbc376cb2a7b02756b51423d8ea0c76d90ca6f5a6bd22312296c3bdcc17553c0cbdd385efa0307e10bce19b5dc83227d3ad4e2cd6a99bad88a3d810aa0a8fd1b634d2d049f7d43ef11aa699eead71edf547f78a3f6b87c6a296ac7108846b7dc4c8dec9ab87356830f0335b0786e4fbee5)
(pk 8 28 0x5f66d5837a6f6117e362f788ced5b652d7982ad7cf9a73ba28c5ac35d7912060decc2f1617f26f10b51b22b5ecacd3f01a0a16d749df4ee3267e088a113b9b02064fa3aa95eb041bfbbcc6b03313b8a21ba6f3e8593fd617d9fd8faf5ad9f626163ed6c3c0a83d121bbcf0b6476fb05d6fda23b3ccdb2f306f1df7819af837f717a4e594d8b2de2db052744bec9807ade2d979a1236678eb62c2fb3e48db5c772dfceb03228a3af779ea429fa9ec11f15bcf75e9))))))))
(br 171
(br 99
(br 103
(pk 7 28 0xaf69772137d6a77439e77b54bb4a0aa355efa2924e2212c8ed676522aea95a408ef2579748c355ad56faa7b6952ad4b616c1bd9807ac930616cc6aec26dae5cc67576d0c46f06f5ec283f17a0c7679c7683679c56080c633bd2e799eb3f7886e886683781fad5674962882c2a6e918c98f7f34cd06febad96a831155594846164e1192d4935b1aa5e593da95d23332b)
(br 143
(pk 8 24 0x1af830b7f67385b9226e4cd55fc2d042abd9f06728df5799f3aafe1689f787b57b5d9501897b8bf96cac6bf7f141cf3c8b4ac10b6ae52ec9dc72ee152d5de941531c3efa485a6a8b65a8f6fe43c9c06c11f248b5bf8cf4d393580b7f5e75e11b05dccf0d8f83dbf8e65760b5cf53d80c67654711048e27120b59f07c1c56bbd60f9c31594d4a3d52ee5ccfbecb7b6cae5dae2f354063d46c1b60a4e79b77f4d2ff742de16c96a2d18d4adc455914ae0da4ebc8c65b77eb1d74a2dafe98e3d8cbbfcc7757bcc56b619f7f39c37528b7d649c2c57d95b5710a7252efbbc56ca26763d42f8fc2d1355)
(pk 9 34 0x1f0771b8b6071eaff4c7600afe6f9dd78ac8e8dad40e3d593bd6c73e1444914f92a8047fa66306c2a16bd961435f3e2ed6a74cb78a2b1e879729a26ccd7856331bb2abb2da0d31cb3fd42bad894e59e5797856cb655158ebec48da2ef60abb1322b3c1bd065ed7a118f9f4374261f190f43e539d2f9ef5c217d5065eadad748ef5f2cb5e021f17642191ec3a487a66150b47409df543ad4ee026c9d5e40e01db268a98b0e16b19af5518f442544a1d091c562f00ad10a88519c2d0c7af3a6bc74ab17dd0ab31e081959179307d0e150b4c63705dbbabb57b04561579c844cee3e1b85b2487d20f3c93d03f13924e619c0c2b0cb924abc57af8060cbcebc27dc9ba58a15da856cc6335e674e3d58f5b35ebad1772b6a63e452de1037661900ebf5853d781ec640ebcd780e5b0192af0f709af012146b422eebf7c5786e2fef20c055d6fb9b80cd6c57d8f8af12e0de250fb2a2acb203216ff70fb632d83eb70cb915cbe1f5778229e4e6da981d1b5e4db03238e36b0b41b19c92ae20aef58b2ba2ae2bac98d5d2f5)))
(br 143
(br 93
(pk 8 28 0x5fee8bac67b1575b0dce76febcf54fc5d9372982aaf33f25a216a9449ad96c932701825dbea51788508da2af39d9e16aed7c925f5ff64a516ce224abfbcb517c59674d19e4ab934ae5def8235e095e47a7a84b24061bd6d827d10aeed10b684ebfb5dc306f157342d39fac1d150b54a2de5194925b1cd4aaffb329845a95a2db7dae94bd6566f8b6ee4c6c85abdc8c6959f7af55)
(br 69
(pk 7 17 0x2bf58b6aaf4c77f2ff846303778c62a5d16c7cbf9755c2a5e5d0b5785b16e57bb8b3655c371eb05ea75884b65785b217ab142b152e8fed82c16212b75ab8b43d81d08f63f1b6afa518c2d8b87)
(pk 9 25 0x12e15432ff07742d1dcafade51ed27ac63490318f045fef249324848cc6f6e457e29257aae72b76985863eef3418597614b83f74defa0ba5137799dc5a13095e4deb2739caa8b25f4956d4e7d3a98c67629cb282d54af3d81d5cad95e033af3a753bc979dd3d4caae1b99554c257be877592faba1177095e38a3f3d4842df1867720ed6c5c4ea156d9cb095ef91cab4b4e0d9eee150795e6a8575b493e594582b49419f29a2c83c20b3ac5260475b30b259e56c562f83e1689342d652f9d57926497249166bd960df61eabcad8796cbc35fde758375bba5445d8bb5b7775ab84fec1e37cce6b4d0f3fdcd6842af1b6cebbb249257738860c5d3d4f75b7595d1f9f55e1581d861c2fa155528845f5d179357489cc2da7deb6617d2ec19beaa2a8c98ac24c550f15e487b15351927996d4abaaf15b2f5d2b16576739559ec2c5758f9f6bff78fa6ad33e908bb3bd5cba56c115e1fee5d07ed7b9c5e3ec183ecf8ea579315e59166bf65d62bcf55d799aa168790e2db057f46dcbb65d6571567d0b49bd0c915c2dddbe834933e4dd8a0f31bac0c2f2faab9b5)))
(br 151
(br 87
(pk 8 30 0x5b263a19c755cefbe0ceaf7797c2d8968865cb0569bb9df6c4a2d886e86eb3b0a8307cd937a97a72276284543af0f4eca71080e75de48465d16d950b4f4b25f60d6c7c9081b9bd5ac10d569b15dd6d5c322c56db2d79caa183f5a8595baedae84aa5780b141ed50f472af2271d7706f0dc32adcd2e9553f0b7e706d270eaba36fcfb7ccf5d06f16f12b4193a042d80c7e3bd37aad7aa42f1ad379cbe03655a2250b6dcde9)
(pk 9 30 0x15b5d576288bb3b0dc1efabec062adddbf35de2b7347c72be7d904aec370fae9c8b8bc604e6377bb80e48e4c78a2bc98ba4c1bdbe5bab6dc49bb2362b04e748ad8ee0c2fe94fd8ad7ad5dc7692afb39af492fab9ce064c63ba4d57e7c7549b94c234d6bcbeb52bbb86bf16486567354f62d3b3e924ababcbb3659163ad952cbce037d8b61b83ee4ef9b6f8af5a69bbad73b03e76412f8995ce73d076b672cf6d99f6c841d23d1281c3eeb422bcef2d392d2832bc5b298b0dc5582f233ebaf098a62d09de9257b4e285316e70edec2df558af2ecef6a8f554f336c2a3d77b64043d3a8d87d5b2dc41f3b9749c42927d7b7c63b53d80c46d953d8850d80ad108c371339cad96c3d9a1def85b26f63b539bbbebc9a0631ac722b7c4a2158d2be242dafdd0e9755bee1be081e9216c2dc91972391dab631d380d85227448cec539c3764618ee8ec666c1926f2d3d797c1eb559658c5592ad8b1deb62ed8d1e91de6d912b040e891377ace1b6dd92844fc3a452db7eea68a2755c960a6f4e1))
(br 119
(br 93
(pk 8 26 0x1127778e4b6493914a6892a1b477d245bd78fa5e77ad826f24b67b5f0b706b38ac0639ef104921d0b8f7d7aa1b2a725fcb608327ce6f8dcbd55ab9cadbb9f4efbf3484eb3bbd13a2775fba395a8afee66c516cbe3a0ad30ac6485004e4b62b5567ab7745da13805c53d885576118766b65950dcbeb5689e755392e9cf79ce2b9f8f1ba56e694cbed7e0870eb6727774c0a6b197f7d1f7ea97764561933c6dabf15de48b0044b8945147083c6b45de922fba296fb713ba6a2975c8b6c28cec59b134ce7d50bdf0c9ec5ec12f93619830bed419e4958e333f5f12124bb4dcde7b1d0d578a5d19d36b54d0cb2a7b449565a178ebe99e5)
(br 120
(pk 7 16 0xb5b89f7da85b0f0dc2dc9004b7378925e125ab3175e72d99b2b041c67c93d19f7f7d249945bcfd781e5e51b078f649f5b2df77b92491dbe2891f818701d6ac685b5e3d7b0b69bcb5d1608330e167d2b)
(br 114
(pk 8 21 0x75358a2ed7aab4cfaee3385235d2ec96898b3f2f0bd3f49d24d438b64285bd785e0fe977931f5efa8f7ccdb666bdec0452379838b6c518cbb695a6faa6998f4facf27b72130ec9544faa2cd2190b3dee5dd6987764ef160f96c3a1d56de43cd907af2077d06f5bb51ed247b7d1eeb98a5dee3d41b7324cd3d9e7490675bdd778b175ed275e53058b67b26f19f3269de2de683b50f75c0dbcefa038061d2569b17482c4e4f67)
(br 96
(pk 9 25 0x5178e8b6752b6d78ad9d7897ad416bee50ce5d81510a59ada48b05ad42d97b44be62cd268fc4d0664dddf47e7510ad72283d0f94922e63aaf297649163d026500baf7b26855c92885105cd2b65d85a262af2a0159451b5589bcf41926b53d99e844a9b06492d566319c5d9ce9a36d92fab2b94fa5ba0c7a288f8ca7dad8bc8326cc03c9249324da6ad87d94b4efe6fa0b437d330cc98bc8a39a11e719870b67a56132de5e2b0f967bcba2b5aa3f13655344b8bb7780a138943e17825a63ce4c27755b245580d6a8fc9226c55bc5b2f059d48acf128f58b06655ae2f9a41ab8af86dbedd8a199526da692f19f40ed045a62c06831790a6a975a9761cfa39a286560b01eee085916d78a22eeb6654058ac178dec631e83d5b22894066bded9975e31f29d9c0bef0c894db451010975eb55ae8fa3e9226e6602efeab066d3178f51fb9)
(pk 9 25 0x4a6daad9f425f397c6db4e0e697b094ea6a0d3f10a0e90d6ca792836a236df186c31cd6939b4c25236b4d8d4e9336d70ea650db6f78b64dad90f7a08e8c65c49baf2b687779598233b29c8f87536d7c1da856e684b698c8efb57292a707dceb71c3ad8ee345683ad3012ddbec6b5e8331ab693918f4921e85f9b79c9bc325b3183876d32d3319a6f53f0dcb21aadf540e190b65a9d2c9d6f54798906daf131c042dd48c7a840d8270666f6e2753ea8559d924d1d5aa3604e28b1d6ccf35fbeef0b64c2d8a877ce03b96b99cadbc4e710a69d47e2bc68b703ab6f3696e2b510a6febd13828ebdf4bc34156c058dc4e738ac1e5949646028b0996b346344e56c051b569144a849b9256fc62dd5b2143d0d80789df24c385bd79950dcf32adecfa2a196c2a7d6bb7c1b5aa1cce17e6a4e343d3dc18f6b4d3e7d50d06214f1bd55ae92b6135b8c76a56e696f2d8dc66f7d1767)))))
(br 103
(br 75
(pk 9 24 0x4711c9a13a6dd299f3b20996507b3d6ee49211536f148acf1adaf5d59cb2eb0a8ea6a36421bc0cacedb62e3e7c1bd13a1c5798de0a771427ba2ffa4afcf24a397536922a779df745dad56592a289ccf4db491cbf8a34aeb3d077f210b6de17b30aac5a6329b3c3d515e55831cd79453b95caf43854f61bc6377694d91c8a591ad5e41dda51ed4e3ad2eb96f2686f0195db6ba9b49211157cba672ee909f8ecfbe2d9795d18d5e49569996c74fa5dd269190b76329bce5791554731f2121eb72ddfc4107e2f55cbc5bebceebb699ac1e5a6bf8ae5c59507e208bd758cee0601ebfaf01daac2e3b6830841b6548e0de0fc28468359c5e036601bd6fddb6777507e11abb35ae9d8eeaf8a15d7fbc5f9b18c87aceb9a2a1a192318ea1bd35b10b2b4506ba41b36083caabac1e19692b)
(br 69
(pk 7 18 0xd6c6c2da62dd65a22bf780c5e5a67621ee0deaee68b6ef27ebe10a5edb4d8554a20d6cb4e0cee670af14bf93d526568c89701ab8b0748d633bbd0e0f31884bed54d2cb5e5dada94eb9b176c5bd52e965a419bd579b14a89f4765d91d796bc760dedb03feec577a4a0fce5a692d5758d67d9a7b578f3f7213b8997b4b3)
(pk 9 32 0x67b199fdf6996f8aa864d567d5919d856bccf2f39e480d956097c2d33e9799c57c935b15355b90af2f5bc412fcd84fac5fa5653d81e0dfa42bbd78820fdae5317b04ec06ef148da18854db297eb630b5b2cb6d9e0de843e9db04be032b90ad5734ca3b33e490a94f7dc02150bd9fdec1771d802b0b8b245ba48e2ae2bcd8afeb654c7529ec2ed0b4a68c8aa3386ab77b2a05bb7cde4deaf2f1f34a6f818559bf28aba55b759ee0c56cfa0decf2cb295b42bd053432eea865e7b6a81e554189bac2dcd80a942f5f3bfb94b5b0edec86f543b1339cb2830791489da41bdd6c539660af632aa63913a95c4e3939ed37d4f6d242b7770b70f9a0675777a94edb68cf3b2276569214daecadf48c17f7b54212fbd5389d98579de2e46770fa5eee4cee06873da6b4877de20d99aa9219697cab6cac110924bd34d6ad9ed5c1787b14762ecd791bacacef3bc4186f194d95e6b15aaafb69a480de5e846db919a485505363ac6d6cb4d5b3b03d07349243dc579b6bba4ab7355dd)))
(pk 8 23 0x392fa6874f5efb2a97cedddceef16e6bdceae137ac04afaf7d8b6578e7ee5f3b9d2af139dc3f6910473e53297cb27d538e8824d5707ed10dc7139da7147739da2579c809aaa715bcde72a96dde3a833e87906723aed43c98cb6996d6e0f628b77db780fba36caa25a25a68db2cd329f51b655a2db0b6be2b0ded45a6ca5b1d1d83b2dc4bbc375683cfa4c2b0b6fb0b734faaeef590e20e8b6d4423798a2aeb701b45e2456da6a103cc5652d86f1e72d89aa9dc7a42b3f8cee1d96e0c07da89ab983788de73bf3eadb2a36c69d506b3b2ad1d20672dbce255701a36caab5a21bbbd0643af2f))))))
(br 99
(br 183
(pk 8 32 0x33f08febc7f46d8a1197df60de4715b9bf90e042d528d42a319d21cce11fb9d7a944115acead8d485e76091c4fb9a5755cba631679e48f6032706a855b496acc6ca47eaf690b79cbcba57f58538a9caf2d5b1a250b51fe129b04aa873064eeead858248acaeb1ea969e29ba62175c6c672b8ac8ed62bd521a83857de412453a55105f32285aa69e2e8abd85fd242d79b4bac11f153b72707ce5e69397caf15cd4f457a4fd62b8f5af1abba6914851fa4ef329e3a3fbe6a94e123077b47b6ab5692040724a12a8f4043e938597ce636f53b9de077b0af7a8fafe7b44e1cbfe10b45aaf5e0fe945fcf51feb2ebacbe87651352d3c560b6b69f)
(br 177
(pk 8 22 0x17b64a6bc9e76654d3ceea7d6cf3c6d8d269e8cca7af16ea7b5f27c2573a176e4137e7dada5e7015a9b5d616c92b72b8d64515a4866f22f160bef394f769e45178b62a135524abc0253c7c0375b25f2bdc98d1317f72a56a2c1fd7bac6bee89b24b66f8b77391b416044a4575b4ab9b679ee95e79cb692c10ec98a5cabee05bfb39130b582aaae01f59ebd46db901d34031f15ff62fb317c5ee4b65fc99a8f785796d85b22a0b5537c924cbed9248b05f70b45f2d9f65ac95d0f85abc03eb01caa8938df5548da3d65216b055dea2f2f6ba57132a85ace38864ea5bd28cd74ee3e5775854aa577919073585873bc8596e6998ab0b79edf0ebdd4db2db4c70ab042d5287dd6e9bbeb69f)
(br 195
(br 143
(pk 7 21 0x1af8fdf575b5eba33ba62461ab58bdc91b26f6839c7e0a9a86b0e7380ccc151f2d95b0dcf446cb68753db253758982a8d0b4cdd3e1853199216c7b87db21c72e770f56438e68a46d82fb3597c6823d3daeabc469311aaaeb7a8ad87cb6c16f8e6152b)
(br 151
(pk 7 23 0xeabc23f0ce52af1501b043d571315d1b2ce7b4dd08af6fd6974f3ab5755e829ec08fb573d974da92bce90f66a3d1687a0384f4a6f691a4dda58d47e1687b825f06d05137df09de56aef4f15e1fd78470dbba9e82b7c5b4535e8d87db203608090a9e0969616a27b56ad7561e8b6aa01eb25a6caed3df54be551ead4aed79af2d94f722bf71315c9305579a4afeb6b)
(pk 9 30 0x14a5b0a9659b3d34664c6b3391a7515b864546d0ef38641529ea722e10274c6e6b42b779cb22b66ad5eab75473f4c98e7f2291a6102d5acef69d50e192461ac7b368e74b569a26f38ac6b02cd74b2f6a48650fd231ece73886b7d96ce9b967a68991a7515b868d8650fdb46b39cf6cf0ca68cc986e74cce38ce2e1a36c1c69850e8e758af0b456476fa366655c273a97cc2dab98d1aa95957aaba5943a48ab3d178fcf9e83696a9ce46bcf43759c32ad7b487ec8def9f6e27ee037aa8cc3e8594371ce936805d4eec12bfbc776bc0c18845bb51c8b743baa20cb6dd50aab5ddce5ea8846ab71e43a215ea9b4831b9a09ce7556f4c2ca366a3cfea5b7b467dcac3687fac0fb7cccaab774dd60dd3c1b94f7b748d4368c9d5c4e2ac5f7b2c8ab9195e3d871c8ccb67713150f94e7a5d3ba278d8cce45efaf138858243b9d2772bc213211d418054e5b8e6fabda16f4c3c9d6963f)))
(br 143
(pk 7 21 0x758fb5c6cd5d30b538ce9e65ee0b1683e754d5949c131ec7f0e47e6b7243a2b6c6bd5979132bbb915d66f8fb6d67341106948752fb40343b3d74b616cccac7d9eab73a8b6a8238acee1baac2d164da1aadb645528ac48dab192f229b58254e389d4b774db616a9e591ebac335b)
(pk 9 30 0x6dd79cbac3e8d9af2363fdc1bb4a3791a686d26d674d9f1c477b587caf6975a36751aa2535e762d6c56cc0090825796db4a9dabe98f54a2ffd312b9cfb369127110f7bcecd9eb3a0d7c57ac867ba8703789aebad673e4ae0b6ae3685b26eb66298a82567dc0226af3bfb477964db6a6fb9c678dd78659eeb35909f74f167b8e71a39c8c415d165ce775d154d26e1a0dfcb63303608f836f9c18ac52f4c3a022dbac3ed2fa854c5a566f6804ad063c84c6d770cb1aa5439f62b57389af1c9b4e98981bd0b4bac3eb38ad99ce2fb548e74d6432c6804ce2ce041bc56ae0e26dba15bd51af429aee2d8790c95e208afbb5200a18d56741ad56c8c3c86e2ac74f43d0f97aa36af83eccba4c8de34d7ec8e4a71babc1f31a87b9af548ce18fc17cb6df6cb6c1bda599d5344dd6cf0c8ad74b28343a4e2c615d15772f9aa5d3d2a8d15f57bacc12f80bac5a35a284cab271acafd79275d0d7ed5c3de998426eb6102b279cb6f5)))))
(br 177
(br 143
(pk 9 28 0x4903f15f344c75ef847a83f553bd742df558249578c95d86723152f5071b44d2f1b406871db915ef64d178eb6d1eb671270c6c3a566bd4f6b14d98332a9db91317fd97f4d7db5ecf38cbe543923692459acaf2d88d9ea764d36d35998b438b607490cab8af15458780e72557d56a2c5608dabc8e8f8afeb15cc2d7a36032faa4af746d609ad4f0b0fbacceb672eaf3a8782d4c9bae4719d9cdf031cbd8e82dbbb91f0597b045346c2c4f0984ac06ffb19959d8da1355ee648bfb90fa48591406b3f78191b5670b2d8469acf15c2d9b087ddf5b05b4dc21f5ebac4dbe57ba0be2d5295f795d0995e570f8acb6bfb3dac28898e56eaa492bccc763d95ab6dfdb0cd1b7292d715aeb6cdb5de16aa475b20cd6d846d0fb05e2550715e6f85a27deba0b4aa1edb05dfcee5678876289d39336bc0e2de10a3671cc919f5be81f986e81c4d5a2dbb9f6af0595eae4d6b30bb8f8aef16c85aa7b7ce31b5cb8e5543c57f5ace17d5e5717b647f29a9de2036bbadcba685ac16fa9e3b1d92f5b5)
(br 151
(pk 9 29 0x2bc751bd2157797515b2d7a6c73be35ee5be150f5391c2dbce415e75d9b07837ab54eaf3d83b142f89e94d6bc1ea76fb054f3dde417e9012288bdea7079ec33cd8abb6d79b40a9255ed9778af9b076bc57cd3d87e2bfb82a574d4d83c58aa92699a2ac7d15e3f83f6dcdb2a0353c2da45f55123017772b7124aa576083c58a2f144bec0e1cabcd9b68abe1872aa6bd5e1b8a23936b58fcf9caa95e92761ad5c8ef14d95e594962b5eee3b0beae368641fb6d37c34d146ce04d540757979adbe7a4d80865a43b17d60476a5780cf63aeb776096441491f1c899be2c1e0b39eeca806df5501eaf1b876510e9c8a236b0723032af1d8f8afb384f48dc5df6a5791c74b5b5581fe90b5433519a0f8640e8da9c1e040753aa20c8ab5a6144e80e481fd9ee96a0b9adb41f2b4af4dbba691c1db216c68a25a9d4959c9e415e3ed6dd2383954d44ec153a2892316a5aebd8d0ab46e86d263a2ad496b825782a2c1557caf79d4ed90759d8d0b0f0ea9e036287ddc070fd8216b4c5193c31ee1)
(br 119
(pk 9 33 0x11de279c55af0275416ad1b1edd62b3c0107ee555431d858a25a82dc94c7322a6dab3a85428f9d1b6bc07021ce4e3de19dd1b79cf69b0b039ca4e49cba8d97ab6ee03f88da047a2dc7a2a010a95e72a734f3c3934321df371356f6a2b14f6c753fa377f01cd17897ac767ddef0bf049b36a1c7aa91769394caad78322d94af05f71fd1b0542defe323e810564e2ed8d0af03698326d5e4bf9e85e53169e732cd3b098587736a1c907b24928e5b01c29f740f785aca3fbbe546d8aaeaff6a3bf6dbed7bc55a369ed1b16ca2131b76a2fef69665d4d5e97cf970dde0362937b94d8d3d8ee0454dbd79f9f3d5485e153b6085a4e1e7f28ed9d6c3d46cdfdb2b1766b15952dd247acf07e93b05a47ce82d3eb515d04dc639ba5b0be5b6bc4d82c6aa8d04a6e5ceebed946d670ab30b6ba6673387e71cabc6605270f)
(pk 9 34 0x550bcdab86d458acaad96ddd5c56edac153b3ccf82d4d8a8e77c6a25513570aa98a7b216cfad471a26fb529f88e196c56719af564d358ad8d8d8d796de233d2a4e0ec56030ddf61fee77f89dc3dd659691543caf52af8361f1442a93afe39b6cb56def91c16f65ac6cdb5919af07857c456e4ef940f96d5b779b42da9e28964982d95954bc2d4b6ae67c3e72a7b7ddc2a26476551b1457f6d8dac8c742f2b1d9ee6b314cbc994979297d5d68ce67cbd718e246b34907ed4471f0c56ba5b1b5ed53b2378b65276fa37e70b6368b2338af343749c736083385ae96cbd24f14d2bdf4555f2689f59829a6d0f05e4fec67a42dedb3ece771c954b6f38ac1b9f4bdd6d446d1d3d838ade1b56c6b5ef39a66a4ea5d702465b0ab7c1b6cbc41bd9eba36b6c3eb73da6dd66da4770c73038e8115aeac8df55ddaf6a2ca57a6bce394d2d808afeb17b1a2bc54cf938c83e2b56dde534d773d))))
(br 115
(pk 7 34 0x21572b8fc53d956dbe938ec8a152f2dc2deac2dc6de770c776f878daad6d8360778816465fca21d2fe11ab2dbeac228b237886eaf0ec823d3d8bed672013ab0f358b1c87df66da9af390bc40e5a61e8ff5e147aef54f07e592369f)
(br 183
(br 81
(pk 9 27 0x7246ca715028dad7bb5e775a83dab19d12e5a45bc38e5dd0f4f26d1bf3c2eb185e604e56aca8ad1b160b938057f30c9d1faa8399bc213391b5f6d5f73a91bad8d4c3a477df33a4e49872abac025560bed5b759169e8e1d3b0034f654d29f25def12a85a6c7639ee6dda88e2b4569de2db6faf24ddfc1e87f6e11ab5693f9c1d5a8ba50720253153416f8ac8a01876bd1f82b1bc2619a93bd844967adb5ef3158378d5a46dba552f3da1d6aeb49d082d23a68ea6c9b2707bc54a757d1ec4ce567288ba9b8fc76eeca42ad8ab4495ed7a4ab936054bc043ec1d200e91b6685f8a5515d83276bddc76eb1a4bc5833d6c6d53d27920be1935ce298551b0fc077256c0e36a13b9347c8d8b49ed49b0aab54f3db6c3f1fbd41230fad56338566a483f6d8bc4c260bd0ab8a68db6e69747ce8ecaa2177c235f5b57937bea9ef29c82bc55ec8edb6f8f68a29879be5175a9e2361daf0714c26369d56c9bf09cb56a82a7ea2136bc5139c6d75ad40f5d82a0f3975309947df421b5a5055be93a6b6c765553c0e1d57badea9f)
(pk 9 26 0x1373449c59270ae13a4904e46e6f0e9440aabfda1d2b0a2e46bd4f29e1392ac493b7f0770ba82b7d4f96a9af65a9ea6a02e4bd43ebf96e7d145ac63669343edf77159cee44dd3539e8ad9a9b43d4d524557d0fc1d1b512a7e11375a6caf0b5ae51f69472054e8e6d70855979d590b4cd269e875150574ad4846d1449b7f355796fb57e70ebe8f6b5656d0dd2bc2d29b7db6d79f48a55076bed356c1e2a28428be8da2ed12fb6f9aa56c8e0edcc0ae145009fc7a0792306f8d985b64257938d43a8da6f355e24256e6c3baf2f2eab39822c1d8d816d8bed2fa3d10efbbc8d8fa9bc0c9c1239b72e1d93a29549381e9ef5175abee0f211b55047a352b95846eb675b609a14711aaec1fa9e46d7b41e155b8138866f6bc76174ec6ca63bc256d5e03e501e2883b91e82d652bc56fa26fad75084ebd453a7a7c7a8d59e892f94de3608049436dd2a95eca4daee16d8a77f01cf5a823d4378074dfdb7eb4268d9583c7ad3e3f2f))
(br 189
(br 81
(pk 7 27 0x13474f906f60b1a2b0f2291fb90ea39e7017996d36350740a10db2700b7c56399aa5d16d24e4dac129bce5b915271503d5c5bdfcdf8d976b6288ecf62aa36db027789148e938d5361520c16751fa9e9b2dc09266bac2f288747c3b84adbd8db50bd44247e56f13a96e73a6b0b5ed59542d70c2ca6bfa360f0fbad5b3da7d0eb5)
(pk 9 32 0x2647145275e48a3d2dd4f16da40ae3f77229551ee88f36690f46de737c09edc33ab5e57a4952ef0087a0daf23f9b46de7776ac23604bce8057979a6f49d1b54354a0d09e76a23884e944f6a36075bb86214f9ec9b3dc2007097892578110a2ecd5549b6ad4e8563b397881ca2130dfb8863f3d8f59195c6ad236cd2e8fa6f9854069391ca6ef1b5d3038ed06fb2d342f38d455b2339d6ae187cf63d2bd6dd6077dd1b354b712984e8b7740e0ecf4070fa496c7403c6c0abc2d936e4453aae1155e6ce1b51df0b3cbe28ad4e704150be364caa46fac1d9acf2a89b8675391456b2702a8d83a10dacf2fbb9ca9ec1134d9543c158fdea14e3f16c6a1f5a8d93b49d34af2aa3f7a856aead808c3ab0f1b40f3a90e90f64baece871062dd5e3d8dc3ea9145f546d14d4e7af526cb6a78af5f3ac8267c9132aba6d60afd25d5716c3c5716afe1546c56a723a9e0b40f028d8ad547a86f1d8af5b70cadb58f54f927ac026a7b2143b08b))
(pk 0 0 0x0))))))))),
(br 163
(br 121
(br 123
(pk 9 33 0x2f00afef15ab5c5c2fb391c2f1b42ad2d66bd5d918c1b38b3bbac75b5a5aae567767c6544fed03697814fda432ca6272071563a0fc6adb0bec82d8bb3d82fb07e9bc532a2d808551b2389536d177209a7bc2b0b815112b79b6c572512e3b95fde1462702d13c270975bcd457ef58e39cf29d9f957cc12d95b359d6f7b5b2f333e87650bb5d3f254577c8957d9191bd785bdb0898e7937c417fb06fde17e90d466ae8e0b7966c353046a5fd600a0a0db65e6caab582ef577899f7d91d9e74c5d36eb2eccf20c48e5a2d29b46d9e5b625c2e2567ef82c2f8677168b2367a682c028668d434717549cabb08c17670da6a758d7c61ae5213acf8a59cbd3605cac8e67f6268bba71268f7ac8576578cac6d19547172cee42bfb02e5b3d3b8dc57692f15cef1716d791217db349280b7951739548646d3e5e6162a8da1d4a3a6b7dbbd5d8bf3cad0b05b9d14b)
(br 99
(pk 7 22 0x2d96c541766dc57c2d88d4a468bfa21787e2245b2b06f2a44e862ffd82ec39e2ba3857bc97c9483260997f78ca89c8e67b5f706bdd9e252094e663d17897657dafe6b05cd6558951b77b675e1312bcc2e2b2bef8428fbcf448b82f82159d1782fdce6e895736f5e77ca678b0371365156adb635ab8bc4bb5e725b4b)
(pk 9 32 0x4fb082ecf35c4f41afe4c2f9e252dff6282dcc2f020d4b4272fb5ec28592583417162f47617711be2a176bd82b1d06bfada25de30fb12a39367c6fbb65e63ec736f1779894ac26c56bdb20d7ca242368d0592c05bec2678a81b7f476c931a2562ed7bcfbc0d6058a5e4c416bc262e0b8689712ed81123b711733e2b67b058467de5af17dc7b7241929c62782f7f3bc151b4496c16dad415be20b5ecf28978db21480adb158b86ae4954d82f044af3178196f39b8bbc6d7268da6a2d9139f69f1066d5a9a0af410b9ad56545c36cbda59018ab3da6865845b010b4a8bf13940dbdcbc27a6ef30a42e6545b2171c8585c8a25afeb11ba475a0c56176461673dc73af6665391446a5f0b64f9acbdb217816b88e2f8ea94ac8d160be0c2c88be59dd856d91447a076ecbed79a0ea7fac5f0896c0ec8dddd67b5485239acc198bfae0c025b6febc2589a3895b8a9c29112fb5fde15a242972e96a0a16c55b20dbcdbe2ca3bbdaed79afeb1757)))
(br 141
(pk 9 33 0x1371b56f9b7ce76089b2a9bc676ac75e2fb01bb8b6db26efe153da5e570b8ac17304ac2db2b78ab6f8089816561792b04c442f78fb1720b6c1fbac22539138d4b3815fc745988b73d8d4675ffbc83264fd5cc5ca1d316096e21445e7121d1aa1c5b2bb9c369a0838739b471656889989b37f35967b4c5b44e59edf1017674701a1385f12f10d55f7c2db9146c45ee9e616ef419de56076ace5bedb07e36cd0b6ef158a9748316afd2758b6565f75a36870103b144ba42a3383f1b4e5366916ce59ecab65b64775e09d369759042fee0bef9f5d786a2c6bc6ed3ab0bfbc59e36ef0a8b6ae0f044ae338940536214e583a59447d5b3d919a714d26d0dc320fc41079566522769268b854e4ae877729f5e22716e6e69df0bd95afb56afda19fb615692da9bf301ddebfaf2df67929f2eb23abffc6fafffe65db2dd36264715ae8d7d74a2b8ae8efa9ac3b4a3568bbd2c0dbed3cc5bea2ac962b0d75ffe7fd486eb4ce4578eeac35fb39d82d13ce6d74f6a51359)
(br 166
(pk 9 28 0x77671b00cd4159e72875687a2a196d8bc8559de82a4f5fcbf99b44be72db6349f77609589ba488c189f682e31259c82e2c17b4ccc5129d7dafee2502ebc8da32fa9caf40baa5af4df6a2762a36665e158551bca1115b6dab3d9f2035ea0c2b078905f05a4165ceb78e89a0ef2167180f1b652eaab4b38e23d7d59e2671bc50e3abd5693cadbfdd064088d012dc673aa9dab5ea0aad5fc2f97848d9af2c97ca31738db633f5acf41b17b4042fbd0aefe69222786583f646c0cc6d940cd866f6618db05e20dc55052baea63a6f7d5ed4d8643cee3362caf69ec1e22029b07e20859cb3c4f0caef581b7ec1de2682e9af404dd546b1a2dcf41cd511b4671bc42fa776d3ee6c53816b5e82f6a120259fd58d60c8bd9c46af3b98ccd7fdb052a6a32d1ad8d74c5d8d22a9bc24d049578a63b5667eb4ad12a076c3d0ab02472bbbc145392a059e33255a45d056d9c4caf2ebf8aeee5f0bc652d356cd7f17fd5b928dabeda3367c192233db01c54fac14ac19390fff)
(br 171
(pk 8 33 0x2e9317b5e5a69b7f9ecce16c50f7ed06238b87ad50dfbae1d6cd718825f6bd4ee1b3ccf368bb10bed37df25d5785564c0854338b2eb129c5fb63ba1cf45c590985d3876b5e333f5e4d2e2ee1b97def0becd12b60985c837541c5192ce8701b05069b156cb104569a39ff5a9858e935f4a0ae685bb97d4ed7ab857d2596bc7256a76605fdd13fe7226cf46c2d07d6065064284f160e88517ef8b8da659e7aa2b1767381c3d1bbea9f)
(pk 9 29 0xfbcbfeb3af44bdc15570b7592a035d6cb48113d795fc090799f415b203ffd0e7cef95da44a4a80d6abcaebacc44f5fc9f7217808bce44aba83635b2070793e67d05f69afbebc8f57f13c643dfa84c6e2f456d300e9c21288f6f6ca0c1ebca258d01ad4dfbd75afecc235b7fe0f655ed5d1eb7333ed76f91fcc6089582ffaf474ccac5fc1edb5391b84512bb237587acd6a4fbcc6be106d3657331045456f654b4b28d4e333e8281c7a8706d79cb11a26ee36bea897b4965b4ee562537c9f1ab6fad323dd1763d725d16a909e6adf51d039ca7c2a3d144ba4faa58a5fdc3926469977456c426bb82ff089dbfed0103ae83daf5782f2639ba3765c20b2ea7cd4237fd5c1cb2dd2cad3052b691a1bb2dff841e16fb35a246a57cd9e62b2384d126a0ab02d97992b6f656677179dfffac260b6595eee90d4893ad642bac8d5f64bfe7dbd9c858c686497085fbe6bdbd942cffe7860c4898581d6f1eadd06c2be1e98badac57b0904ee513acd7af32c562f4f80cef9953e28b14e70dd9b1b)))))
(br 157
(br 143
(pk 8 26 0x19a4f71b5f6356c9af4d579ca1e3631be48d6d85c26833e5ded9235ed0b895b6ad4b0bc76b3a946d1aaa42fae56d141dad70e79dd5d946bd277c8d49d9ebae9a0d4ad77b5deb3afefa1dcaea7d7adab50ebd190cd5ead8bc1c7d2bfac130414a83913b217ab99f15eb607f340772b385fd7aef699709dc5d24cd0833b53ba946a5e4ed6de26b1b40e56d5df62b93759b67656c658c8595065b328cc332d95f285d5abf80cef74d7abeb65fc9857ddd9199d83bc2662567bb9145b9a336ba1caf6ac6d071525bf685beb2b7def3cb)
(br 127
(pk 9 26 0x19603c198c6d5a89a5b6687348bba6bd7d996f62beb8658396c46d7fcb66f685c3b8705ed43fb4ecb7c6c8b676ddbd8236072cedbbb380597ae4cca6bf9d4a36854e735beccc2ec1adb3c2f0bb900f940906a072cb5ad997942fa3008cb0255a36760dac7e701e9598c79e65d760ae9cf70c646f2f48953f7da68dad79f217679eddc8a73de31ad463d75a626dd65cb268dcefbb0072b32ef7804984c5bd243b92eb2998b6d21ba0d7be7c277178b6cae1b76c2d287390ba179de3ee031ab3da2420855e0dbe0e39de7ba11b07e259d5b03eb84bae999c479eeb3e10abb7d511e7bb12519deb71b2367603fd806f3e91acd44f63b4d2dbc5ae56e956a7242d14c7c10f4bd07cb003d1b2cb75b4c768bc4e5be60a179fda35ee8366b65a4e2f615b642077db0764d95ddd8c107418cef3e5bf)
(br 119
(pk 9 28 0x56f563d0111b013ad178b048d8b7258cd75fbd9afde268ec6c673a8bc060c01ee7616c5c37691774a1c57b5c3708efcadbbe5f3803dc3769bd3bad4af0bb865af79b6a1cf64c8da680b904d0eeb6707af397b318b521b99b2967bad219457ba369b9256a1d672ecbd24efdf85e2ea744eecb521d6baebc96bbe969e7ad824b57535cf57e6635cf60c632da9d7a1bd1927b97d1220a9d50dd582ad9ce9a31a4dd0b89b4b244e3a2acb5871ef1ad72cf06092767e96b7c4c933646efe738b8dd333cd5e59396bbea5e1ccd82e5b6bc6e330ba6d37482e0b96c5f924d2ede733e36815726ef739c9ba48772495799893de6cec883ad6c55a0d69aa4b287ee9a897b5ab3b80836d779a4e875fc7117110dda2110ba6ccc713b2ef78455e5485c984c07498a5d27b216eff2c67b1a8378d82a7222f936543a1)
(br 183
(pk 5 21 0xeb425797fbe02a931bbd36ad888845cade088596ae6f9d95b2f3ebce26d24539)
(br 93
(pk 8 35 0x466898b62693836d90f6365702515e79636b23135942bd8d74677ad32f4854ea65910b6456d9d42a3fb186a8d888dbbb08c9027db9c5baf28d8d563b56c68527b33ebf7d1d31eaf2f34d39dab518fe476357e636bf3b34d9c81eacbb8953f936880daf6795c8a6bdca6d777c0ceee55816f8557e017579cfb94dff101965e4ef4085e440346bcb23099b4e76613ddb5ef117611f384d9f1064dbbd962aeb04372fe48e75fe567864e26fa4fb5de17)
(pk 9 39 0x692b8be41f7759abee5f1e836938151b86b55e51b79e58059f3be4665b9d8a34e59b4b4c55bd9944e684a97ec85e0646ccbeb44afeca2d9ede72defd9907ed0cd6986ed3975b15c64092bbadb29ede6d92bad50782135d659418077178c665e36f749de6870df2cfad2c567908645cbfdf1af5fbceb574c67574db232f85ddd8b242b63d5e85ed6595432db64eacc4dbe4d56c0a485efa13f3b046beb2feadb051b3e80a4e9678cde73d91db6d167bed9582ebbf2b632c6720c61708c4a475fdb6eb2f3aa6f7d4f6a53eaa1b2a739d6578310cd20d1b6f85cfa33b454e5f5a9d5de49342e254d9ce0368e2802c2abe9248bfec9a4a9315b2f5fda2eb0db25645bf5e5f7256c072d986488470131a1703af47158ead6af2cdb7d34151b9732c9bcccb17912d5cb30c996df650cb3c0e72b5bf695791bf106b07608d4aec50f298e9bda89ed7f331e86e754398d919b7bf7e5bace1b6497fa5d30b9ce26023ac2ecfee572216e05a437419d64463d923795ed2bc6d788659e072f08a8da5b2bfbddd9bbef2a444addfa1db2eb4d6920f767d79c2e92ef13395edd))))))
(br 166
(br 156
(br 167
(pk 7 21 0x18516ad98cc45f225acb7663302d16785e63299641bd656f298a4cef846a91a0fed6cc77fcee29ab99c01718cc95371badcba5a5f0e3578291afb67b4462b3ee3399f0113a518dff78c39d774637fafce7c66677208d7d5dd86f2ca94a8d4ebad0afb4b467688e99f3976d2b1ac0584adad91)
(br 127
(pk 8 23 0x2b4ee4c5579329ad1dfe136217e8657320894ca18180ad780386e93f3594d4a87016157effd2038adc8a30299ca32f2ad9ad8c7620bc4751283015ebfd7e0280daf677913235db448c1215419477a3f89ef1129faab41cade5204eb4ca315629a0b482a04755a6156acadacbcf2e1cfde69415b5c38054c8956857429fd1c55af44b150500ba8d7c374cbcadcbd6352ac70a5ed4394de2e31ace8ceae1ce3b6bd9406425e94c58c734e5e2871319c755d9ec2230e356d0ec2f718df85e7b98b36db5e9a7946bd2334272cb0a870325a67ccecffb)
(pk 9 28 0x855b16623a67d056ac7f3903a1c7a0ba319fbc94df62b1041ad7baca31d6a3ee5f6b1e87ba2593bebc6e7dc57344956cad97b58f429299052b5716498222463d6ac0edb6b628ae6d51852e5d05318106bbc83b6d054b563b56751fca6a91e8efc42b5e4e8b25e4bd9f3ba4e166ca75b5e149cb3de267da257bf8359c42d66352b5666d79795446a1852f6be6c486d0bc5d6cd59082ca7af6201cf0087f77239cfd7e2158fe530aab6621f845c805a3a40b35e6d39ddcc7ac82c22b607282cd79b4b2cad272c28968a0d9ef175df8e32f20e746b088a8f4029fce4562c7571a8f585d31c5062b142a9728f976851d4b5b6ca1b457ca33582b4a718e20273e6584ebf61447ec0597e88886ab26272bcb3ffe4908f7f683b7930edab4750711cfe11a31daa46a0b6211d21b9cb5eca0d56cd65775dd)))
(br 172
(br 125
(pk 7 19 0x3a6543d13c2fc274a7bf3551c3712dab6b1ad0884594c173a911fe5fa42233cd844354bc097dfee192d7e8daf4a79612d7db8f77b39d7a38c8bfd5a538bddd96bd3fc8a3633849dfc6659ac475ee5c6e3af4a924f195df85e5f65afc956bede2fcd9dd6f2392c6d44b2a629a76cc5199b18f5f6cf4de160d13c639463c11aeb417db11034328492a69f)
(br 181
(pk 8 28 0x196ccec25ad62eeb0cc5cd52fd18cc5674177742d78773c3b1623e0ff8970ffc314138ce7c2f476bd2471a588f1b0ffcb96edd54b456cca3d5a1cab0ec2c9fdab239563af6130bfb85b05252a7f98c649fdd3863b4969158653f2599c3a91bf12ab3f92a2b5d610a52d2dd5a71de8cb2f46c343ab51474deba4a9ed0e7a4d56910fed59ed0e751e8e9053b5328d5a3f8ced789a49ec12ba5325b9)
(pk 8 28 0x429f6578a4885a52ded12cce7f8b12e6278a09ed7a73e3d4b50785963acbba584ac889fb1c7d71874cf259ed82b7882ca9aa2242d26b177d995ff5f877fc3d38a6f7d50ba30fe4f0eb5122634e7c126f16e7f6b28f862165a70f5ec31b0b489e7445d4226b6a8b71ec92b1fe7aa35f889d7c43d0f7fc961efd897950565bc7560bf099c05b5888beda39244f95bfcfae4d27b05cb7fd85b0a2ea8634b82a6f21354f6d5f71ce671b62ebe51b918c5efa32bdce5477a17a544f97c967620bdc5a47dd1c671d2cdf95b5e26cc388d5129ca9b6def18bb0a255f89e3386aa5b8d70cebd65f2ea82f477d4d512b0a5f82b970e38346566dc919f89ed8718dc6cb58e095e8a418ce292ca42c1438bb575a8d8223acb75ea2214fa27c464afcd553)))
(br 176
(br 182
(pk 7 23 0xff0f4967b94ade1012ee90f705d6066b666ae6357933e5f2ce43a571500f4cd50052be23878d6301ed6f286ed131e5bc4969a421d669f13f240727de3ab2b64f89f572345e3b0b3974c0aa7f0a6dd6d2426a93c6ad1a026331b4f460248d35871837e04b374cc6f697fab5d5e802a52bacabf41a6ab8ab9dc919abff30709c8cfc536eb0f)
(br 210
(pk 8 28 0x18d32ff84cc599f69b239fc02ae2ba7e20b5ec1773044feccc2933e9625459820a57c412c9ec1a278e91e0a5bb8964d9ebf310b150d79700817b59980a58392b2433cb1fc2aa331a976397a920215f6996a71e8e8056f84fb44e150dd069a3b539aa637fda563e08080d03b4a5ab82a8465ff5f32e133c59992a9b15ccfa243052f1a7b749b3fd6cc11aaeefb6b23474057584ac1eadc5b8ac389635722592435d315c1d966278f715ef404bd4a998982faca7c2ff1acfe3eb9438782baee577ad874ad674920df528f2a5bc4d656c572b421d650f390348459940e2a663349269f)
(br 198
(pk 8 30 0x1e6239ff26f725476e18139659bc96335b89e33e0eb1cb1ef546a5c250b99b92caaf1a0cdc8e9f19f016e6b1d255b65519c92cf42a468d15d5cf32ee9f62304d3e660f659ac4b5569bc0e65e50f66a970aa52688b6cdb71234e42a5564faf81e09e8a6d4bb358ea367bad740fc26885bfc1e5bb87963c7ac460cdd77293e53c8addd2ea145d014adf7790cafdc2711e4b1bcbb85fe38963af97e4a2b68f3623ee26b05f7458bf851ab6672468bc2a5f7d40508cef95858936845f3599bff489f77cf1ad960f0bd9b2805eda447ba468ec99946b13211589e5e01faac700c9252e1b5635a9c3c66e46ba3ebca4620b2a22b49eb1ea8c9f7d86a7d3127c9f2e0b98cc67852b57)
(pk 9 30 0x12496cb1ff8d06955ba626c27fa9ef42a4f878ec92c6b180e78aab6b01f1346078c1570b758effc5739f4b21f09581ebf319f5d6d2bd51b93bb295592a3b3bcd6e616e5c8d3ba52727726573151d33e5f663ac77638fb74f68959d66ea5dcb9ad4ef69251a7a24be8ff3a53debac3c076b03c0f6703e1c92c667c927a3b718324f89f3153bda9bce7493572997560d563ac654ff93fc25d1638d82bac24a4e7fb963e7a690b482df4ae6ccd611af6b3ad4d63d15ad82a78b5e36adedc512f68bf28940dad7b3eec47bb50bf3c4fb28647a2f67bfded72834932931d838ee273e6b1eb04ada7ec2f5acf6a7650a5a88775bc6bda5e814c731a4b7b4f602710ab2b15ed3ea6f3dbaf2a1e4b75fa48ace774c1c3d39c5d557d589615ff8b0e9aed46309b5dd0762be225d8e637972f49e1367a543b13c95c21c7a88526aa9c67f6025da901dfee18ed37b498f286341cf67496ebb1cadb1bcb895bd31a2de39601720389e368e2a911bab4d3e98c7603a5bc458f944fc256dac7b15689c9845856ca846b31b2c76cc0721269f47))))
(br 212
(br 143
(pk 9 24 0x3bee3e33fb6c5d822f5d7b58d0e336d82f4dc3241b1203ab82ea633453549a174206b2e0cc22c2293f287517a52481ce42d944f5d7b46338f5868ea22e18f5166cab391a6a9f44ba5438d6830a425cb994ec8bfe14d5ccc6752d1039ac415385952a74385d94a6d44f66b0b05d8f71abffeb14cfe336559014b1b9767247fd28688a53192a49ae8bc3cd58fe02878d9f71eb0b2c4f15c4f4b4519b59c61b84629d899fa51dd1534589b86e856c9576bc2e1bbfd3464a522867040cfddfe0fd14124717b2c2e3fe515c32d5b0b2bba94e35332ed8ae86b630a3447757b5d34383c97370c9be9c470704b6ce191aa703b44505b60d338911cfe336b10f84cdcf994cc47ad98c2c4bc229758ff28f28bc6d3960fd54ae9b45b6c216eb333da4a12b)
(br 159
(pk 8 27 0xb82e16a36638e9d367f569cfaeb0b48176d19e35790eb70fb9fcd53a87fd5979c6ab40773ed2d60ffdfc473e1ffac8d354c2de563ab98714d24b0d14c523314d8ded0153bc624576ad8d5e4963205ca33325810270ce524a417d105ede8e1d92c0e388f48d7d5a4d50b62b28474d85070a73ec5234fe041ac6d6c6b19f239fcce0f47103a5ab41923eac3887a23ffeac08adeec13ab1a3bd730140582ad2982768a6381c41068b8042ec6ab5c307bda148357962f8867773317ac73ab141e199b45)
(br 167
(pk 7 23 0x1fd6e9bded636a2073541a091cff75713354aade2a9178ceb41a3380b580f4a538c87f72eda01b9481719793376d788252da3438cc66ae529cb45822646bea5e70b1494d9126837ed44632de1c62ad8c808caab8697fd652ff8bd4c0a58a2506594c77885c388659413fef6b44bf0c8273c7153536c2eb269506b607235e25900f5b3394518da370ddb4d52b)
(pk 9 28 0x1aa7d15b447f74c852d2dc2b73baca516529b42ba70af1415bee348347198f5ab56ca645591aa425e31f882bcd2f25409db994d4e1c75143fe17b182e1aa91d8eb74d08ed82572b0bde2423b92ba5186d212b3ab565765e68b3e9bbf12599c6c169215dad871493fc6ad292753d95b5e335f9eca75b78ae8b3ba6cce26d61797d8ae44f0ae1d85ed0cc238da7f02514ef8b46160ba54cb84453b32bacb722885354d266eae5c122135a540508c6b9b28f041fcad5cbc3f95c12e30ed4ffc62a3b901a53a172ea507e5931ffb51f14901ae9ec08db6318c1cadb6c6a98e034a73e96814d1adddb4a36d8ff8d11a31188460e265beac9e2a0b1d694aa62284f6d81c563d3aa3ad329891f0c3196b8a27a968d674939f4c71a9468bd338c38ce7d8d31ca645bc8895719ce4ea2824539f872f2a313ceab1c8a228c67a8e73ef6a5be2296fc56e48fea53d94cd0569a6b14ad9b55c22ab99c38f885f6f0af5b1614f059f15cad8ba4a0c76cc4204571d909ceb3afc2c2f6a213fe1e8ae84cc050e562b6fdd3010b0b88b4a9b746313d0657264d199309abe96b4b))))
(br 200
(br 125
(pk 9 30 0xee3db11952c1e3d2344a47aca77083420f29dcb328dcd79ecc5b644222c0f114dff249c4d52256a2f6bd14742a531ef2a4759d5d8c714dc4da830b1ab56c2946d58bd671d6378fb89598ca9483417ff3542c4a573ba07bff0444be0295856cb7d0d5d48dfeb3b6de3ee2b12888f5cb8e2c106aed28283b99cf91ca716b48c31384bc654456892544ad629817b505b115967b8d6967d2545ec2250cb059509462fb33b198cd4a456f12aeb2c3b4bd213ec45e2332a60cd1da480ab786efb297fd063697c925e0efb8b2ee59f46236b332a661b8528908c050bd799607e2a7d355fe3212cca9ae08dac682b35dd065f491d86ecb7f85e782aa5d37e1ed3e210b109acbca6442fbd5d296d41145c51d85e161a49d5837bf0afea3569f0474a1517b19af7d089f56acad7b35f4a0915a7e0bc12a497b879955a8a7d44beb3b4b97a5ff08a53e18bd747a46beac5cb108c821229f06bea6bc596bfe7d72ccddce9af419e7c4a6b4fc2ec55bc375f8da35b9c660da90b3bc91783249ee5941999d9670ebddab482e0ba2b5f742f079590629f752e38d29af05d8a14b0ba1ec42c7a228e9ab96ff18f48c6fa317fd2e557)
(br 167
(pk 8 26 0x358da92298b073f82160956b581391a2aeb17b285f2d01df4a5737e22172dc9f56ab98197d8c442a6b2a271cd53b14ae64a2dd2a2f0b6144120d5cc569a62f6532a5fd73418492aa901f73b879fca6b5850bd533534c416545603171975a31b8c44c4b2c28bd5cd125ff5e50c7d029d332e58da6dab3b0a89128d6a52a2a86d5b2a24e3623d913bc93b97b972cfdb310fab53995f47deb358fb7edcc4fb4138c7dd4445e26add30394cd6eb39a516e35abb19dcfa3ab38ace305e6b328c748ab389fa54b7971f55295ff1f6cddd35671c57a6b1792a876a222921906930094b179c6aea74b4b713391127cc6e8cc1938e1)
(br 174
(pk 8 27 0x466545e215760b5aa19cea5ff0826d357a5f67d5cb291a1c47accbf5918c71bd16e3d874b18c7900e97d305f6c15335f758d2429605d2cafb9a9dd36d97c571182ff6c12346b6a825ab88f563331e51f49a63577da6f5e8da62150d567b60ac82eeb354970e2ddab1c50ec29d5d6a711c91d2883bf4397c874b7218909c4ff9aca72db3d9ed18c15fb5b4b6ccc12dac0a948354a2c529ac2ee9a3dd21d823d53999d708855cc231cf824497bda3d3a9fe323b396905fec7bc510855ff4ae18ce4ae9c343e122356c4be896da9c1f964fb3de5014230e382333b3566530f84ee4118d364960a1b08c8590f745e0d758b7f76144a208da5f08ce40616eb60b6d24cc32a574cf68417ab98b1476750ab0bed75c3229f)
(br 104
(pk 9 26 0xe5989f160d577a2f6da69ac227112d7ba4653f64108265fde51ed4b27cc394d6a54dba35f7a03015ed4d390b27d5c4faf7aceb0d0d6237a0690432c27e7d3e84c24203e925704422225e91d1ab96227ed6f66cacf8d394834e4326ab2a38b59f44455ab508713a210697c948669409ca3ef2b34c94288704c27d9c4a08cbf735b67daf41389f3588aced2cf8713b3042a2c67e55e99a6a54c122ee7fe7f84bee721df11c5a5b6cc1ac119f392983582ffeb05d9659e584b593318d9f6e62c9160cd08e97ed19b4bfc58e9ffa8c074f9f4d67b1ab87529ecc5ed3516b02753e52db1fe635a713059f421d0ab564fb6d948be92dcd8d4617a5844edfe1d9c597856e0ae06ca67dff6f31194848a08417b06463f65939ce2317767cb78195c59ae6652f33ce0e54490d58a165b28bc0626fbcf06e5727da4cc4117f2a952488a94ae0dba259970ae85b2d9fed4a18c596ad650a4a675fb54a721519979dcd6c12bbad8cc276ba3933d23335de8a567f6a3a9)
(pk 8 29 0x88dadb6942726ab56a7529f5c3789d4cf8d64b5ea683885ed74099523ba536d9193844f8be45af358ead4ae1952b18d2457458d603a7c075f1e8886ddc45e2167c2ce4eaba1a608da63962483b2f2984ec4b1de0c5e9064b8252d5d82aed841c8372161d969f54f7e60994ca12affe773fc714d01ae9edb88bf45cb07eb3b9dc11924d2f65ab9252a117b2fc6bfe11d235b1653bd2806c635a4be8b7f77211659307107dc82cc65ee2fdc3113e9652599ca68641a4dca316539d8578ffc12d992e32b32825ba6888641af63f3ffe6b41af46d0e979c89a4ad4f65b8893f823a7ffa4bf6588292227bcf0772e333bfb)))))
(br 178
(pk 9 26 0x3ea03af406868d4eb394d378d5241a7b34b042ee1a6b3c17f7314d49328570d9bc4891d82e57329eefb1de559ffe25868cc0c42f1311db06fd6a33269883a544b23bdb5adda5d236e62eeefb68b33a80e5e2dd7c3b26bf1aa9c953db2a6f38d258c199d92ad6f10a41abf135a8b00e97844718c3cb1aedb4e7b1c4ad8d6ff6aac723b290a4d04f6f13755654ec37a625394ecc1ca62b684d2ccc6c283a3221c40e246c69ec1fad4c5505c37d9a08526365354eaf15395b224f24a5a08815e8d60e634939173c514f63083b9f3bcc76501c04d4cbf6bf8710b4aceb578834c44f7371fca6893194e9385f5448cc3c328c1c9aeacabf43fb4a331108382ec621ff54885ac8a5a8ed989e3ae54f88a3f81c9f34131351ca01eb6669632b1fd4d64978b2848a3093549f0388bd95d868d557607bf0952dd8ffcc3ed0f)
(br 182
(pk 8 24 0x3357604827024a4a9336a8a85a7a790934e459f1baad7b607fd88525a08aed9c18d57d496d5bc546027022e027149e225509974e35d183c327b3894e66bf6125b2db6193410a6f4f1538d67119ed897091b54d0429c6829e590b33572e72318ca67abff3d8ec5ea751b6c7b4b215d614f94e358b8d49e49112bafda4842e026afb435409c0b863882fdac6b2913cbdfaa11a300b2f9729d3e27c0756089c4d6c6a8f6d1c4f8e26ac9e6aded6f1ceb7b9707d19258c04164f8bd4e27c3da4866f386d0473e58a338911ed4c4f8048ed84a937bda8db66db11d9cf8129f35fe3ee421c42969682e5d12cc166ac3dab5b)
(pk 9 31 0x6931a1fd8c8ed3379d6c605985f7e3181f286477672402ea1d5cfcc71ac695f97b24c546d6cd9575aa39f23bd89e6d8d472ceffee5cd79d9d56a7b66e9afdf5ed0cc0e112d016663221165bda62635fb2a4b08044dd67f8b9fefa7c9cecc0ec6af69c6b5188fd44b476476633ff6bc6351b160927acebbf5d36c8e1489ea35d258b00e51ad297b786319f574c42d84cfacef6a487d631772091b5a9d2d67a8d8d091b1878729f9ce3570d67418641a92966ab28ed96279d4fa0f1175bfd3e41822ff53813fd7c1fb5a24a319495a9ec221a33bf3fc4588b56bad9c89ef6b08e52c9f4214bbfd7e7f3daeb58ce8c47bd0918125cc0f723181c5246bdbab1c8969f35485f6bf01ffd4b89f356ad7a016b07c38c2eb7fa7c22055b39c0e84e01b54a5c1ecc4b67c489f46a982559b733d8974fd75c327dac4f6ad857acb0e821e72a325cc3fc0b5cb44473fed3aa1d4e14f89ed088f6cc3ec73563fd1c080e2f13c76d21756c1a5fa101d88e7c8ffed62f49ab754813b56d6f6a58970e0bd1d3e23a680bda336313078248d43d194c4f9125cc23638528957))))))))
(br 169
(br 143
(pk 8 32 0x21d4dfe0f33e9fb2a034392a5ffbe554b4445c13ba5995471298cdf38c2eae59131147b25499f598d13ebcc3c0f0d1d8e3d665476d77d9eccf96e4691c4c20faf5ecc3abe314b2576457f787d3daf92cac41abee9d724df03f452985dab238f4e754a49699d7f8a7b6155fc575b15b299c865b6f18ac7667d9eee0fd6a26ca1a3157998b06bad8cf7b578ac2abfbc4e44c34ebca4f18a496e11b44e70685b0432faafe4a9c89bac897f2de5fc5cee6d0d79856b5415ab59d379aaf15197ffc064a84aae1372068f7dd0ef1882267c80c9544e508e2e2fe5d719ebf95c45e6c10d0895b292a2c46ebcf3059132ff92a7b5a88dd70aa2836ff94c5678f7eb329b9bacb54b5391d673917db36d9a1)
(br 127
(br 121
(pk 7 21 0x1749db6388bb7d244f3a7b18b90cafc5fef99565354956c77b9dcd172c1614f3f198b712fc0a3dc48e959feeebf165f835a2157fd763bb92505445176b24ecf0d5cbc6b7b2a4c153952e3a267c8644f6bd3f490b77ef1ca4fa4036bddedf61456f2bbede2392950dacb5248b6bed30e31215a970138db2626fde48d6bfce23c9c252643859adbe156c80ddce35357)
(pk 9 30 0xd7b5c3bee1d392bff876d36a6f93c3237d25e6c125bf1fe051403bfcc42d956a3a6b77a985cee073c7ff72b04c0dd56c2b72df19ca6db5d494183cd77e0724fa5e32fdcf9f709c4a12ebc07b1ceec4dc498578519c49dcceb65bc76b4c26c633bcd676bd63b0a6be24192549ca6ae2bafda4d1ba4f067f10a89bcce73cf311aae2bef1857d95b3da2d28915c97ffce239dc4a53576156afb6d85807e33ba4beede19cd4ee563b05683bf491db5ec16d8c1bf89ca7da8c175b49cbc879828d229ac779e60a4fa20b33fc6d12fe48da3b6346a1486e5fd41772fe2865f9ead349ee8aecaa4e2ba98ad6e19ddc6a0fdbe5dd90270d7973bd7677a5d95d332f896ee478d4bbbbce03fd9f7465b8e8f52716ea657bf01358ee1c3a8739773d8b82d128777252c15def130d))
(br 102
(pk 5 17 0x1afcd0e1a63014d95e22c9c556440d110bbacda07f73e9cb6d7f6913)
(br 123
(pk 9 37 0x6bf640efb56dbea7358ce38d4136f2bc4b69d6f9235dcf3b7a976290e8a519586708baf3d3a369af758ec8bbc024a3ee936da48a174a994c5952face3b798ade744bacfacc1b7ac952fa24653d62e8705d15ded24132bac1a2b0f0d4cd2769650ddde7d0bbb90ee55e307ace46ab79290ab7c8d15952319e1da1877b89492ab8b79aadb45686727d6fbbde303fce67cee562c6bcf4eb223b35e2c0f1ab90e8ec1fa972122b97576fb234e59467f349c2a01c1eaf0bbad27873285d953e86e23120a9f2454a82e833162a25defb68acead8d47a1b50abb1dbb8ce155bd276520e783beb78cd78781cf9097eedf0054f6ccf88bf67dbaede60c4bbc89d2772f9042ceb259b1cbc4d90e5bf504ae938edf5947336213abf843f70ef1d7029db539ad8558e46bdadf397cf6e2ad9b9f70ba33047d721e29bcc8d2fb3dbe3ed5eb397f6ce33af44f325d5b0ac5b64fab2abf9c428a35ad54b8dad58589aaf736cbacae6e7b8846f14d95b174615c395b1b42f6c0f9381e16e5dab718ae74c156cf40f3e47456f151a6c1c36fc419d0cbeabf86eca9b1dbeccae08d74b9f21660be83456a8272758da1b7059ed11f75bee68b6d3bab82f7d36d7a347)
(pk 8 28 0x9257b0aef07e2097da2bf94d821978d9e228ac798bcf30454170635464c67d010f0be925977422b078b8c4afa91a8f9159d8c10f7256c0d49789c86e021e068b9b4cf31261ec2ec12ba970d1d38c57a9a1cfa0272279443b62c8d61a355fdb7d62cafe6c2fd09ec436f1296ff3b5b29e74685ce4253e9580fbf117c42fac6be99465363011af115951157c4b6bdcb51c7b6af1eec71b7afc68e9daac924e84a4579a5473d66bf44eee7249b4ee772b6bda2172c8e7890dbe7392bc168eeb62447262b78ad12eb08c92c9d77e7618ddb06d79299f4eac29d95dd6caa91abb91a6b26ccca15dd6443c91c4caf6517ae2108b10cb5d7eef1de9)))))
(br 172
(br 174
(pk 9 30 0x17e42ef1d49009a417eec7ad5b7ee8692ce485d6614f81b94ef7d134efc2dd615637b2ade594fffd1cc1dcccc0d7f8ff313949470dd08a0bc684e21eb6145c42036ff05a42f171047661454bf3393e1dbaf2912d3de27da6e97ee410f5ffafdf421593593ec5318ce208bcfa4b67953492c9f2c8cecab799578efc4a1a811d9c9f444cc9577fd94b877ed824ab085af97a8c7f7375492a7b1d1b46a63198120708ca70a19620179f78ce467fe3de54724ac10091c83ff70c74c4e7ac16739f4d51fd6449c2a829f025bfab05dfe96269ce5be1ba415bb20baeeb27f28d77e2dc6d12e8cd6ad9371d8085ce49f110d0f4d6fb0b13dd301105822217616b9c8c2e347a79f115f1653e7da59d6664fc919888f4f925296f8c0bc29bf34cf939f78d829691ce42e84e2a3160a483fe57adbed713f378cc0bec9679f612f09fca5d6adb6cf3ef1e505fbd0f7)
(br 125
(pk 8 21 0x25df8ebeabbc3bd77d59a02e10dd971b1233a8fb4b6b0b81ba431e7b0b732da148772b2c2ffe12eff6cff0cf3a9389760b2ffd12a935a6d25a51df46565c6d353e16f171ec585ed263ba7fabc57c9c7133f2cd21faf4e86edcd9497452442de7f46fbb5e895f96f3c625f6d5e1ff298b335d96754d86e8e22bd3d857b85909c7f05fdc1b910ec929e6d463d4711e2709acee5f0b88b5ef1b36932da43fb37d1bf75fe1a3319e149c7a3b0b779ada52c08c4cf31ca3177116bde36d8ba6c4b99b492a848f6f112ff3c92c4d569248cb56ca77425be6ccf5f0ffe33ff04ee9f33d2ccf5365815cf5bc45ded257869dc6676117b2589772e5560b4f92bb6f9)
(br 181
(br 110
(pk 7 27 0x2385597e5b767f490488a5a53576f36c845089732f295ed787f9a65f0d3f678642ce5ae225065e389e6a0ceda4c1ca3519a8df4cf6bcda419d109043572161666a0aa7104d6661566a16ca723b69170558bf7ff5d)
(pk 9 37 0x1d956d912f96bd6143bf18ce4c74414d85d997daf167368bf2b153d55765f4270537a25de3141614af6bd0617663dee2233921172c104a960fd066aaa46d6ed358519c414fcbe174d8eb04e4474865de37cec172bc17ee263a8f84cb26abfcc17e977a492c3412391df0a69cabd0ed7898d42622c1cbcf0132f0bb2f7c253af9c8970e07e6a226aa6dafd735c67969501e50fbb0edc6ee110918d754d7d5ba64d4b3d876f4646321f8446e37735dc472c17ca3dc21968e97a49a3692c340bcd1b4674fdb23559daf355362f6930a1e4abc4ba9ba00d6f9f7486a3217e59d6e987cc2276668e84e5bf0a1dbd11dac5b7c61da59e67b489d4a62f0a998ece4dfbd519852cfa293ba5477659ce129855af2f9aa9b178d75c5d0dca2cee6616c24aa105c1dcb9e368947aa92dc17392bcb2ccef84cff316f17160b0908998dad7cb4d82cce0a534d0657b3c4a8d8af0d3bf13a0a3388e8da8dbe6b1d0ca6a5acec22bdc96f9b3f8af67967bc23e7aa4be163692a66845785f49dc2ed23b7d56ca6c2f05afff))
(br 209
(pk 9 25 0x222f0a437c272418b09f39ee9605abd6d15ff64d8592df7a44b3f82cba095ff794fb32f759cfb7e41ebcbe69c104cef4b256defb315fb0ad797d83b26f89bb87489c92cbf0d034df470dce749869c4b8909a7d526fe53edd11ccbdd365b47f5f97db267e0bc6f36bd090e6a80d3bdd9ff363ad79d4aad85e65327f6c4f89f599e77ca5782f4874f68417e309f1d1c4eb9f0e06ef979a4e5b47776d78429f5398c3a1a473093691781aaf0e73fbed8d76ed0f589f65392d68c71548ec4f3d89bc5f4c249df72d742271675a127c76678683b34e25f3cfb4ae91170c6f11db1a93a9dab5e8684b0d658713c371e9124de8ebd53c6c0d53ba617427539377841236a7fe2723d691d5ebccc5af354eab5254f10d22215d650689e9f0c7bb539bb27af4fe6efac532e84b48aff3635d33aaf419ee899d57a6a91759c93e422c4fbec9)
(br 188
(br 102
(pk 6 19 0x124670ec8a0a8793dcc6d592cf617d1ace687df8414868e42c3a977e7718eff29dd255e2dc1a2e7d)
(pk 9 35 0x1ce169331672d5d4754b2cbed37a698373c76615795acc3fe1498cb9ffe3fd973fc612b9e16ae6f1986499cef2de4e6cb696a614aa1c2ce59e6b6b9a4349f0bd9e84a34b12b360bffdb1848a6f0dd350e6b1576f92353193e6aa8dab2def1355ab70d7a8d9331356e5ae13daedbca7b30a98cdb6fa5be6c4fc147d67ff8cc9702ffc343b33518976bbfd06ef0b3929a590f713e6609a384d9bcc9f352da87615b6dc566eae613f192a9b034334b47217f967ba139dec7084cfb8bd36f324a544ae977bfc52492bc4aa17fbb8af59cf250670d137c6c3d53a8efbb2a31b382fee7f24b36912a6c4b724de92847216fb7e212bccfff612ab33c888de0cdd9b2acf2dc4b6ade891294d368dbbf5e0ef3d6ab79a17c4e4cc0d3f87ffb13c2af36bb2a2bccc84facabbddc987296c266ef3ebd885b6ee1d556bd77b2afb5bda15a4cc88edb9ea6ad15eff0fea629910692ccd6ff18278f953cf1086bcc6da1227d33695bd5a292256d0adc6e7a495ed93d859849e09ba598f3d6f2bda5868c6ad8cd53d9092d64ad1d5a89ef135b49edf4b7b319e742c7657bfc5eb7b8638b499914717))
(pk 8 28 0x2af3035a5968ea3115ebc611db6fad3d7fe9217ddf2acc22f677930342795a55113c9baeba13f09a52da536f35f98d345216b1c63927b358964192c2786e9753e06c97f92760df974ce8e418d73d8d93e50477dabe4ca898b999fe66282b1d257a8d9fe9f7d11c7d89db213cd4d09d8530410508ecf62e920675f7e4a8984d88d7beabc6eefeef59de188ecaf1e8bb5d7fd63397cc374834b0a9d725c87bdb2de2ff658e4ffac6b92c2896924cbe333ad768de2d70abcc5c17fb155ed9094cffb225))))))
(br 178
(br 86
(br 114
(pk 7 22 0x610b1b40e1b83dae79f1567359ec169f448827f9782d0e27fbbecd72449caa90b9ad5ccd44f8586924fff392436b63ba1f0858ce727b08cd507e0d7d86e4fbfc89956aa9418bcb519c5932b45911bec6a5f490d6b9cd0d4c49b246d0dcf678b5b5c2cdf2dca698e9bcc679c90f3cf6728c1fab03c2f086ae43b5bbf)
(pk 9 30 0x9a75b4200725670d46c259950deb61a422106e1bbb11b4b7b2b62c0da3c141df9bb18a1fb2b604953bafc84b22ec6d32af9ce834b42cee0d988ce36ad5e75b35acffe3106a7c65ff259897cbf0f7238c1e573bf46d6749653be0b3b2f495ea0c4f2d636ff2555cc7660dfbb6982f69386e774face72028460133884e58a270817aa2358346ea36b8f4fb42338d4c646d4c0d0339bf255060334250c4baddf85f94e36546759ce7ce067b809cbf3e923b7f86e444972831a1ef9377f8b4d7d97f4426967fc410b13c3203263bb85b76c50b0aa4ca88ffec27b5380e4e49e483c212235651e83dae6313d2754a7c18d6a4a108cd60becee6aa9ad9e36531b2a27b5c1e7b2591c06350d7bb9089cb0552929a1ba4e044fb09790e722f0149f5a9adf6353b00524e709acf6624a5a24f882fb60a545c7293982ffc2f3834769f8d525f6efde0b249375ab12f965e34d3307bc2ffb089c86e29a7d7a63358b8448408966a18e177eec29ef87841a7d5a1c7c6fb6ed25b633a698341e4b1a97e51d93))
(br 174
(pk 8 40 0xff4d33318e54d67b2f29f31be685061383d6756db64b492fc5a7e8318e1584b7ab85728f2a16d98a53dc43e33c6db2b9ab916901426b2b5cf6573125de509b7a145c2cf75fb6d349657726f90bcf12338d0c2fbea37aa1494bc63fb65b6dcd4ba69bfdc6d85d092c76632ba26f20601b42af22337df7de16f0dd09d34c4f3ecaf77796d76d59bbc602ede8ef9dfd104bbba13bdf85c76ca3aa637f8bde3c13b8ade0b711d238cedf688d5726bbf1db487bbf43c4bbc34088868d9476bf087286bbfeef2cf25708c0568a257cca21a5c60a1334b47496d91fc05cabbda195fcc08fdf9b5cbaa633d8342c8d238e7b8117ef19b2c1637bbd09d5c25f0a72968ce46b45290bb6da1b2a0327)
(br 74
(pk 8 26 0x27c2c99b7846284ad1761bb44e306fb7dc773fe8678c424c34410ffdb022292896949c3fcd09a136c35a184e972f654e50b1b1be7b0d8247f27b6a8549ddb4412f975494b2af36e62bc6cfab4bb656d034aedfbf3b9beaf2bf9c252efb6df25d638cdb642ff56dde6d8b81af63bed89a367db3069b6856457e91e7ef24c413ad57609bb6bc4857bff6cc4929f36dfe84ae0f870849858cec101bc662ef0695c5fff18b325cff615e5f6d2db4a86bedd6928503bfc1e0d68579a9746d266cf19048da2546adbfca70f655f62be93160df8a41317bb90b042ff9c1773e9b60c49e7aded9e7b7a9714158e93be402f57f3a376f5735e59e5b8897613f85cf388c02cda2356866d8ecae873e466c60289713c1a93930d53406d10be909b13be0b2aef4b)
(br 50
(pk 7 29 0x6f80585e6720d88d2cd6d297d9ace4a88e7f7d1446905067d99c62701dbda4c5a2c16791413ec8d894db6c39feed0c5045edb173054c6086adfe31a154646a7e03250ad14b4e3ee0da977c806f76f92e076949c6276790bbcd1bb1de7)
(br 182
(br 104
(pk 7 24 0x6b8d656810395bae2de5d86e46f450425cc8f5aef317da4e728904e2083223794222028825f7dbfda22f778877d27311d9ca27712544b9b738711d5a73c31df6f112b40a2494a4ef60852c7677c266ffb795edc534d12282a9391797dde20b45821b08ab45e2092af1d18419af3)
(pk 9 25 0x84aed20308f8233abafd2c1e4fb0c4994e8621662095e46cc44bfd8da608b32abf720e99bbd0ebf686cabfc1eaefbb7995d16e22379532a1f197efbd0a10bec3aae579acfbff332b43c67b7a0c5d52379486bca4975695b0de5425dbcad86a7e5be48ce6b60a0c588e5b42c742946cad4a81af6468ae7657824091b26f25c0f4606a86de358119caf342f8c33b7b090e881a0346450da18ce4f8eda2b3be652df848457fd8ce652ae5befc5fe54ff2a8312ed160bcf9795d69aa4411a8ce9f80c65cd94e59433cf86aca8d794a7edccdfbf390a6b4c4df5795a4b8736fd1237867004e2663b4d319cd67bb7ace16c2f1867578021b51b6c2904e850976fd11099b290ec0b6cd75a63b88c2436f7f8ab3360b2a6244c12bfbfb81b6852a277216ade292026bca420cc6b4e497692a289ca81cf3eef2bcdcc097bc80a8c45b6a3795fdc5273e5b48d04ac768569fb015a2f306a4fc6c2f057cef12aef390b618dafc063b24abcf1fdb433c7dc25ddf7c89ad9b))
(br 218
(pk 0 0 0x0)
(br 54
(pk 6 22 0x19814a9d93eadb080e841a0360983fe9f8ce17b69b05fb896271564689e25ce4f960a7e0323e7c1ff73cf83cf125fb6af36c8210eddfb2aef)
(br 66
(pk 8 32 0x652b6ae38f7cb51a8b867fb371d28305cc4e0bfb932d317f781eadb4ee2ff3f85d0619438ce9388f796880c5bf7b65bebf79a695c6a29b7857b7e79047cbdc820b8ec3fbb9343afcc5729f8ce7df780ce50abe02846cf2354d312bac835c356b5fb76f3a4e8da587f2f19c3ffd8e7471bcb78c88217f7b3c92a9f9644d1dcf8ee7f0155cdf64aafd3f41a68d4320377b48c4e625725d36c1141)
(br 206
(br 100
(pk 4 9 0x31aff06927adabb518088a6c1b)
(br 124
(pk 1 0 0xaf)
(br 46
(pk 7 28 0xdc4e30d71bccc4c7b7233f70cfe70d72529166b9926fc4bd76c809dd5ca886aa954349dbe9a4b62b48ce0fc0c271201c19dffc4b166b8f78e40a2bafc46394193e5977b4fd867dc23015a4064b20dbcc495)
(br 38
(pk 7 23 0x25f7ee1aaf0876cde724873a58b9312dec053b90459fb18c0ed72bd2729dc3473fe1764b49c2e1bf7b49dcc5d7113595e929399ad407f3b48340bd6a699c6fb26029d08cee67376c277b3b5db2adb4dfdbc57692b519c1a3b1b4f6bfca6522ce4416977ab980a11cfc27b6146cc9a546616ff35bbc2e1188262db13d1)
(pk 9 34 0xb3352a2df6151834410186aff42220dbce008cf85526794fba346c66b70dcd61791248b392cf70daca9a26ae0d693b9dd9b76c5693b931aa1194371becb2c3de10e50bc999a7c2f30e5390b06a0c6701985655b690fc77ca72c216d28377ff8cf447d9d2287dcf94fc1a36ace9265adb482f47cfab9ffdec20ce8f9f16af1ae75a2032bc489244cc9f651abfc928546d7173b8590bbcae0d7b18de250cdf3cf271bd4636965a19cd68598df94319c661e97d732b452637b7e287ddb256ce4b233ab9be31c93d89e0d136c9d15fbc57830589989c01abe91ce896ad0da29abc98d462e2b8422fdffc35688ce9fc4a58ef240541bedded96901b44028b906de1a24df6cd84fb56d7965219aff1041b79d2a3b857ad8ce59f38d5a4e4f3abc73f6d70d46d422bc19f71b3cf1231bfce8d834c4e32f7c239d1b7b6efc260e2a7116900e6806841b1326eae66b393ec20fc76ff2c9255f6f11ba23f92a20e79)))))
(pk 8 29 0x5396825a271b4297c0685cbe3bf75a9f92a0db7c7f00a7ee6c48374310be4e54bbce17a4b5c22598893e9b9d8a0b08bf0b7c43a4f6bd318eca3660daf261595bd9e4e7ca88ce69a5427d46c2278883dae293e4f3ecf24b9b1bd5e05d5e2c98293e53f01141130ca295f578824b84a939b0be365712af3bda3d3abfce31d07b5c2e03052177b12e7ca5abc84fee3671aa68ce6b06fb8ee268db4534231411aa6cae033e44b8a4e7d8de53237879c3aa954398bccf61714829537fed84d2c757e72a5c2d1b3cf80d36574fd82c6f3138b7f392dfe3b127c9092abf0b3cf8a0a7ed10785c41076bf73fb9a8c0da9a6c53c1392ba9746ddd1aef))))))))))
(br 123
(br 127
(pk 6 16 0x1d773ac110a49eb417724b40b94d65b9374887443b049ac56f3357e71ea369ad9696619c8459a2d3de0b8d62c4a3395bdc25c111b9fc487f71813af0ad9ab9dd9512cfcb)
(br 77
(pk 8 28 0x2fe2171e99525c2de749de794f3e12e6a368fa3c7bb64fb6f1a88af9df6ccf5bd36938892be305e15672a5dcf38b5798579d9906173b074bc670788b5ecf20ce54372dee4ca4a85daa7784e1ae1472cc25d959b9a7d8f3f94ac678be8817ca86e93ace16d11782ecc3b9e728415e538de2877988b0b451b79c855233a6e24664a26cd9092bde79c8ef32138d54509625cbb0b5a093292b57112951a99407331b47679914e22eb3aa49ad50dbbb0da6b5acb2cf1b14de63f92b061f4fe5665eac8dcd81a7d1fc3c21350b87eb)
(br 87
(pk 9 28 0xeb0594975476b376cbce3ac14126a999ae60c9ccc58d7d967c3a4f22dc75950d8ce9711ede19e8f70368a75c6c8df99d682a36118d7949fc93a36f359b9aa2dcea3bd60b663cce9fc6b9d893ae970ff6f719dc939f4c2d31b38cebc666f15bc4a78ebc7a1590a4f4627952edd8fa1e451fd1a6919b29abb6451d9c96f637a388fded94496f57688977c22ef59c1b72e09299f7b6f375a0ceb8d8948db7e248d07cd8eba851a836d9788fe78dc668a9a256f6788e8a1fda7ccd5212b99ed19382d1a799d35c3c324d07b0afb78d6f1b46acf3050b298c42cce5a267af96f31827b842c9dbf9506d60b5a6c370cbdad70781efa79b5d1d946a14f516305f449b359d9e6cf4fe4e49d1a558d1eb03c5adeca5719ed67f29b64f36dc491adff3d688a42214185ce4fbd63d0acfe79b8c6b41c6c9b6f6d8e4ecd783d1a2166df0ab418ce357dab6158bf777912be333af2e9085c27712bc73695)
(pk 9 27 0x799c8953b1a908886d1d9d599c95afbd605faf6df6469f621476f39c60295e5451bf1ebdde79c236b91b355c2bebc5c8d8145f33aa582333b77883122a2db2bab566e20909d1a4a13487adf6250ef6c676628220b2d1b35f0e1d4ab5d2e644bb877c625df0d7e6caa36e7c5b44175e93ede142ec426bd5e7d771eb547445dcd84217ac19212293e784a90555667c8d68511a768a2505fec452095af3eb1e84671a4ed9b7866c286be75a11b04a6d908a1e438d7cc45b6d93e8aed963d794e7d65bc41b59bbdad7679aa873a8af46bbdc61c4877d270054699b492ad922b7e36293293c475144a56bcd5c2338cfe0b90f9488bcc25c12b047ac2efb199dbbd8467a5dd5293e88b3f5bb9af873598cb3e14ebdc4ebc135e1e46d1a22dbceb2091b33f12ef343609281a2539d25bcfe173647))))
(br 141
(pk 8 33 0x93bbeec8a5788211f2e3649f5e6d91159361c226ed5c8e845fef0886a65397777443dd70c7a3b31bbb5e1ee5df106aeef593b8595e2157a932eb55236085c6a5e9bc1fa0c7153a639ec7a20bbb5eba57a1dbee9a8d52f1109b5ac4f57486b5694ded46cb71d14cd42c1d47df3ade313a457cd8864e1b728778bbb74e48ddb7cf635538ebeab28fe45318ac3593bce9aad69b174ba60735ba8120c8bf761e32ea298e6b5398c0e53e5ba63dd592d65a38365f1db2afb4fdaf773daea19212985c4acf6d910798d1b1591a3fa6c7a076acd657d6c41a107ad68d9261cc67b3a0fc0e11c4a859579cd3cf0adb1582ee9d59e3510c9c671b4762be54b)
(br 159
(pk 7 21 0xd584b2738d1c474a9558feeb07b3b254fecc30a6acfb87f77ec8cfc4d93d2e8feae25c3c6c24f86379e17b2a5a67c4a338919987f3dad8664b2547b1b4508d458296f3315cca8968e149cfb0a71b3ee46ae836d9ad1ec32256082e6d74ad578f5a44ce375911365b8ce3d6ada52d358d42eeb659aad95ccfcc572341282ab5277795ed78a7ab255aebacf7d)
(br 93
(pk 8 32 0xc7dc2b55dd617cd6619678bee4efa2449b52776eca693865359eeb1c458cf4a36c519fe724e4ac92e8b6bc377558b7ef2247059585da49af68db563f82706e31a5786a9418e2726ec1725122f69678466d296330dcaacaf49d1b6c92a3d3eb4bae8cdda3449ce445a70eb8963654693b3bd255d30bc8844ab779c8cc597d9eba92d72631a9ca6a941a499b495eeb519f44c9b1b9b15edd8ac84ecf22a246dba171c48d74c1f8995dd63551c3817def7539d531de63d6eda4db15b4f9dab1fd1b2550e9b36d655e2369af7b3ea8df6bac56788a474b0239ab44235a6ccfa2465e5f0dcaea31146d529a4aa1c2d36ef67aea4936b0b7d6bad0fbb1374cf67d41e5)
(br 87
(pk 8 29 0x6bad1fd09d38c8e339f6f46d10ac5134d1956b6b82cac7a9ff710f788704e42ecf0ee50d75ba4688986e6bd2070bb3d34e5af7765ba6ed5e330863693b4eb95e3fab4371ee1045ad1d5d3978a4e8d95ed7bdeb10a6b773611c56719f46b1b6085dd65756b6c2c2b93a5492f13cd9bace535ed650f0e33f8b7db159159eef2bd74e5ae1c68e0d937be38cfe6fd694c8a569ca9dbe2b79c95db263b5e9b5eb308fdce4cd5f8424bcfdc2f844d271a8eacce5af779e715abb4a58713af5b18d7e10b9b7124d136636e4eec736f1e7db2510eb8af22e912a0b71f79aef3824b7aab5716f420f1152d6d95e0f3ab59139643272d7eb0b68776d363689914719272d76907eeb0bba799591)
(pk 8 30 0x390dee8aac8735f34873d49d69c9b38ac4dc907ba5329d0fdc9a7459eeaa1e460deb60d2319498322490fc3b944d9385c6d13773929832475c1925509b9e0838fbd2ba4ef5384d63b9148ecf0656999c195d4a8ac8ab62cee56b1b04f6ef21798f52dd64929b32b61af6b41b7c8e84b3cd1d05f4c4c4a3697d12d7158cec55d3956c8887289623a417b20cb18f3b356c3d5c5dc23d2b9ca490e21df9f2294e4a688fe66bc9464f6d73933caaecdc04e57674673db5f233bb34dab659f4bac88cd0ea8b2abc426bcd68a485c9543bac444cd60f0dc7a729b3bb32bcab)))))))))))),
(br 157
(br 117
(pk 8 27 0x1341b8af8fc5e3d5d5fefd41a63937763fdcbe8ea8f7da45b60b1ade82bc5ab4d1fd2779b7db245116365ea366fb1915aed95fee9830e3d0e39a557d57d0e96cef06055eaea4de3d7e8ef9cc15f0bb1ebf444fbb0ec19ae38cef9c43c4ba97f2f96d5e0d74dd5e16f046d439eb35cc92e8153a637d54de9aad0ed59b68bb269b69e81fda677dda0ceb24f6a3ca35fb9aee56a2ab6d41969c7e9a77dd9583ab78566b3df9f5432ceaf3d8da6acb6a36465d35fbc192c37356150ddea18ee9f5b686db343741da935ce1d2b75ffc26f7dc12f1eaea490dce74192cf5f39839602b1b922f0df775b)
(br 135
(br 101
(pk 7 16 0x79c214aa37267391591d84b75be11639a237b82e48c5ee18022226d5c3ff96a93b475e0bb5e2e22ac56b3b319c908bc42324224ccd6a494f84dafb38ccbb0f49fff2bc2b7d19d196c89d902f2374d04062adae49631d8f45f66ee3f88a2fb38c6efff9b)
(br 109
(pk 8 25 0xbaa722855275fd8324bf930ee1d46111705c5bcb6cb7c276a5d79e6ccf088b8947a738da666daf384e6bd9963a7b1760b914d8b6f3c6c9a49d822e1293ca89205b6dfdf79d9ec15d788da75948bf36cb43bea4d96f03ab2f25b654f6d717cf53d55765e68cb4ed7b8b26fdd6462acdb4231049b895270dd3f548da77438198a7607ef3a6ad5461bcb4efaf2fed5e596f79d522ac376be6392d492d85b892ea4a7c7cdf5685bf3afe01c10b644c15fd3f19c07e32b)
(pk 9 25 0x4a83ba3380cc65bcbc9be711b17cf2e9111afa1e975f5ce178dc1779ddc5d83f41ace633ee88b62e88cd3e8b6418f98d6707ecfc14d84a890b86e2b2ce5b41b3cefe73e931f4b5ee338b69382f355e3bc980804b6c6f56bb838f77d4fc2dabd3622ba3ef9c7abe083522f67b1bdd56c159c670f9346e3d36804af05fbebc658f6ea362146d772ea7d4ef38ce44ec52bc17635905f5fc98eea59562ab427dd2701952fa13b38be5b4db5ef3964ea223d6626c95dc1055119ddf74aa16ee9f22adaef377dfc2df9ede9380cb7e88546e8b7825d2ae797f16d5e37179fb8b75a49c5b151c14debc57950cb69b5f0ab7f116880d825605f377427e70bd370ee885f823b3e5275680caa25cbeb795edb15ec8939d16c7cb798d9e2d9df1a57877976b85bc12aa4e8280cb7f9c57be934ac57ebcbe9b9f8c13a5ff3db89f2267d41ab49f170e97d9c9)))
(br 123
(pk 9 34 0x26153aeac8af16fa9c6d5eb76d71179c82bd42b6f9e8f57d344e21dfb42b439ea36bdadf79eb49a31b9ef236e7104dfd7b641b810bb05e68ab305f4562144116ee779daf1b4e8e783017111d6b98d6ab178853d6deb4d3506719d836020fddec168b5104bce27dcee8d95e7a874b63b1b5e70dc8fc9f721590a31ec87abb930dd7d3f6bd5b5205cec2dc5c7f9a2d806fe6089af82e6dcb05b8bf75680889ea2f22e0260ebc6d341798f4e3049d2debf9ce5b0dde741aa6b6055d6ce85bad306d31d8bf0e18276b6fa5448daf21042d9d7d0f63f0b7b61e8100eec5c1ef76c8272c9b061aefa8fd96dd8b8544b123eab6dd910b63709f1560b91c844e9291c5542b11789cf9c0178d6b12df4385eb517113ebb9ded36ec9e5006de22f3b04fa2db5ed1770daef59cbe4a3b22cd85e2dfbcfadf5e5e707e2b4fd822d8db475340444f55f0bcbf3615841172fe52d4ef2f722a4e75f04ad442b1457cd6547edf15a6de7392ece6e135f16c89d826d26cbe2fdde9)
(br 159
(pk 9 31 0x1f4faf4c52f4c7366252d1c41d5fd8d422fad87b17d6c8844e84098da2d582f42753d044be0c02d94d8ced153b5616cf436f7268f9d885a3a6eaa4896521e8e81b641f9a029371b5cb8ec3bbfa0a939757cade095b3880feb6b59b3b8897626ad6ec1e535eef7425a2699a6823899f0dbed3183f0dc89d8ab52c97c3bd94de4211adaa5797a821b5538dbde023f8945b49c7a594d20f288f5267c981f5ab64c698eee968cea71233a8db745b0daf556c2dc188a630a91024227605536717c05a534f568bbde642d949d7f6608813d4ef26aa57356a36f3014665b0b6becf6888b82263d5541e9db643ed0c050e27cba4ebf8b9dc4d5e5a927579d444c1550ef49344db4fbcb4c7cd5aa24ffaac6d35642a24d596c713bfdacf1eba47a0fc4ee851b5e698d59438e21e8100de8ff746d176d284c6b5ceb5b15ecc304547f27d7f6e25a7a29aac0508568da9d934bb25236955dc716bc4c1f936a43d3bda71f9dd35deb380caacab3344b4e68e22d80d1fb5e0fc6dba0ab1ebbcd69426b8f4ba86b62eb7)
(br 171
(br 93
(pk 9 22 0x2f86d7b18d1c874998ed9569d456d97999f9be5a2bbef6996b466bc429ea67de75a71233e5b2d324abe9c2d86d871b85b38f48d1eed70271edc6fa25b4ed779bce56be9943df1f6639af5570cad2ed0e67b1a4898fdd99d07cd89c7648da491cf6a2d97ee9ea723937c7ddeccba93a492aa6f97bdc1b170e925ea65ee2b6ca9f06f29b1ded33bda8b69b3bb33d456beb959cba371b2faa98e876da8cbe1f0db7ccc0dbebd9363aee1f2f8ce6f43b4e34ee67d9c5e6d0953bbaa1afeb5ba2ecdfb39dcace72d49bdc5ce42ece47c72cc66a72d8c67d9b1ce5a72575825d73a467e939873b8b6c123bdacf105742ea7178ac429ce6d135af4db92a9eaa71042d8ba8cbec110a7d39ded6e4deb4c3ab4ee874eb94b51f2e85cb60bb631aac7d726f97de775580d82175ea86ab395d3d96f0e5d4924e539f486e9b0ee1f56ac79bf28b65a65e72eab05bd36a5db386e138a2df2443affdf2b64a88855a86eef18d7ccf7b2275e3dbd40655249ead92f80f043c7dc5f246d19d5e39bf7449265a2e49664dd3bb)
(pk 8 25 0xdd86d05729975ceab559cad32bfb9f9f646cccafa83688dc7b9321c6e1dd216e6d821ec743621873286ec65ff5dde7d2bda41515e2ee44cefa23b86cc7360bb9c2d8e9f55b2b0774c1dd0f57236aa9353f3e97c26427dc15ea9cad442372c97749f22b0983cb4a3f51dd2d85bca692fe5b1726d960c9bde757849c6dd5fd6a04cd9d42dcde646c65df39f6b6496626d6d37af5e2d139ccc4cb26358cbb067231ab6aed34ce49349bae2e3164baa3fee688ab634375a965f5697b537765e212f25bbab5133dbf3e44e5797cb262e462da3fee0b779a8639eab1c89c39d56d7a73b9097af5506773c6930e6d249a2872fafeb51b4f7777618d6f9ad7d6c35e097792b50dd5b3d9f4c77507367779c6d47e2bdca0c4c069b6767))
(br 177
(br 75
(pk 8 26 0x745cd24ce5f50a5057716c5b47ca9f12ffa882f7ab38ac6d0ed6c4f9143337abc46d65450e92302f0538de76c8770456151cefab61d8f9524c1fca1d1d92ee8cece39369374de43da2ef59bc2f2f160be9d131b5378548a1d8deb8a3e19793b0e27c76a37d57ad75bd520ece852468bb44b6456d159ddefa2aad3171d79dc7d2e2b4c4bb435795b268b978e1d4955be0377abb19d69964db58aba2f2acd7369af7e7ceefcfbd5c9dc7a8b88eafad32cb642d8eafef3abc9b5b2ab3077564f9b8f71b574985b3ea6e91356d70e1d6e34f9c9f60b5e87356a31d2d86eca9bce37537c43a4e2b5b45ebcbbdd5fd5a1ded954af2379e46fea6cde8540dea4987749d7762dc5bdd659b)
(pk 8 24 0x9daed946d3bb2b326fb4e58a1d476c924cd8a9bbe1ea3e961d2d3ee369175c9bccf4d6cb15aebca6f229d5af933f0ea695974591f33693a97db692457cd17db2cd3e15faf6935f77bcee6a25b170765bba9a51b5436556ce316cf1bc9749bebc3d54aa9dc982e6d3a3ab909b6d3f3e3aadd2c5b9e7776fa4e743b50546269bcea723d1b48bae2bddc56553493665e0ec6cf6a33ab3ce46d26f9e1c9f85f5d02c137c5c47caef3db5b37ce9ec558f579ee1d264d6bc2fb8d7fee6bdedf58d95b46cf50f2bd13cf2a8b787dd9746da75569ae04f53d99f779c4ceee45bf883f16d5b0addec10b9ec5e9f26c3d9c39661ddd9141f95b3d9b))
(br 124
(pk 6 19 0x26427d39ad8daa9176ef3965ee250ebd83f59dc33d4cc5edd8fcefbb2fe17eb9e83a04b687)
(pk 9 28 0x2495e7238aa583aed7ab65a8429217bb7a6bf72f5f457ebc6d2e8fb3f2cb2aa44cbd21ee047dad8f4e8b7bf97aa9623677c4bda334ba88dbeba46bf969c48da3d2d9ae0b96c568dc7e35e7534ead2428fd982ac675eaf70dda56bbb105d7093bb27c1b22f7ad78aa099ba6759bc579f5be0349d82f92e8be6fc9579d1fc2be0dedb279c7e362eadefe15f26b4ee2bdbf378a8f50dddf6a4de563d44bee6d3bbe4922bdea5b0e70fa4f73a8bdd56a865aeec371dc0a486e2f9a2d8b96ad124e7714024d3d8705e1dee7aa8ee8775d506c4a1bdde99df143a5b3d9512f9f24df042f21c922f9a36a8ceb14f5d226f76ed6b94032fb30bcaf12fb85b5ff5ec50b69f43b93b07486d3084ed6c3be2e99d537a3f519dcda7d3335f766b97adfd5906faca3699afea82a30dda4ec42f937c716c9f293ab5ea6bc75053a8daddbda1f1a1d8b6df07e7cab4e51f85bb55fc1dbd1dab4e4fa56393aa67bd8f5c69b68af8755073aef64a42a66171b4b2a979d24157ab144c27c9b5a0beecb4dd47d7a9d96b8226985f76751297d82c6ba63d07ef39bbc527cfb242345de2f933132fee41f2df7137bc7e1ec3ab64367))))))))
(br 151
(br 171
(br 102
(br 159
(pk 6 17 0x8df986e3d211da5aa798d63ab48a228b469f356811ec74eb5b2b64e06f5b0b54ee198d5b8d3429d51b15)
(br 69
(pk 9 28 0x2cf6e981ce71715e822accac50c1efa96e16d3c8a8db6c5b3192a0126c5064044f6283842deab77a59e07cd31aa78b880a5a4710afaa5b89e197271391436359037a74de0f2c8eeb616a5c4596ac59e593aac65af37dc85d082a9fad4c68a1b65bb6bcaddb22a36af095278f6a74263076954deec435ba864d95ba70c909d3726dcfc8afa9290b45b3d37d5b31f73ce19c5a9e036bc1b6463b27d358273240bdf347b92a84e89679e75aa5c5b53c2da1180adcc5b1577318f4a7dbf38f3e37971bfb62abf30a86cf1256361e8b6db9f80e4fc5c436a7a364aa287679b90b44b166fc6307bc1725dd5b07b65be2d4126310a556ed89c8a9f876f6f3029f54f559430bbcdaf0318ca786d8204632d93f56dcdc4b8ce72a5ce3079712bc008bca4eab50b99cee18f5e29a19e7e56e3619c461710121494de7183ceb4f16cd1f3f39be0bc68655b219bb4c7d7ce67de3135eb05e69f95e02c36f6043cad44a071eb3d1b788069f27)
(br 51
(pk 8 29 0x36137c93b6bc559553fb4dd566f9b61b49c2ebd0f93c215dce7171015d56c8dd3548d8d13dec037aa3435bade49dd9158c621e5f0edbb1b991ad3368a7b142ecf576766231f716c55954beb26865f788da9bcc62dbb9ec5c5341c26f928db65be16846a864ff5e2d9d8da072fd6c169bef38991c8bb6d93ccb65f49d1f9e863240c646d32509b6364ec2c1e077b156436a00e48b1284654512d94fdde8356c13f1c9a73bb7c456379a542d18c06d310d696442935d9e31b969867921b93f4f18ed4253142767a9772faf03e921b93f4e558af5502dec71d3e4e03b5e160256f7692bc07630f3ce2dc05152d97c643b0c98c1ec59b)
(pk 9 30 0x6eab1ab685da1bce9b608338a020bfa832d7dbc6ec674aa1879e9c5ba37ab4313af85adb06e2c4e950b5345bd0c1bda653f044af13946f3b0dac1d78362dad0c333f0ed3509d1336634c55b031894f3ba8646ce18ded457693a18ed829b06d6ac64d078768e6339690ca0c03b4c3e936f2537c1b4dab514c6f6e284e4992ad9d8551fbc54e02bd50b8bd98ce485ed085193c486d6d30641c63173024b68c4e03211f1638eb8c2aae67b6db454b83638da3e72529f83b0de09bf4f2b737e31bf5b0b987db6aeca742726fc90b6b4152d9638933f0d84f9b0f23a9e9241d34adda98cbe1f453c6a75695bb4cad8b2d5096bed039c80c50c9a0b9272ad878052fa36a5c5b4fc948bf735e168d85a722daa91b36c64c5e6b5237af93898e7b47eb1cebda073a94f1507465699a1edad55bf38b76db114fb6b4ded2794f636ec1e689eb5e6df703b9f97c07a7cd36bcc4aac2386f3d14ad47e3eaea8e5b24e71b1636af))))
(br 124
(pk 6 23 0x969306de70b582f329b456a03331b476ee6bedead858db1619691325c752d9b64a8da9e47)
(br 77
(pk 8 28 0x1962923b78c923bddbead1658b346d5629f79a2cc19ca7de7e589c3ba86390b55063eed94d16be392ac1daa988dcfac9c19c5da60139c100bbc32cb1d773d08e18f9d6f894aa4e0db04752d8597c25064b7dc72558ced5964c0b1949c06b558063e738f4cd8241aaa25de2ac377b127192ce0f6bdddc8b645ff0b3f716935b15b4916a5c3e668413e2c64b398cedf50dc453d32fbc19d78db16aa56f04e4626daaa6c908ecf01b5ed97797f7d3f252a5da2953144cbe4ff71c80d08765b17)
(br 97
(pk 8 24 0x54b3d3c676905d672789889c19c52384f4567ab64f8ce168b179ad0a96c8961455cf0b89914cc675bc2ddebe1d16c9447df064ab09b89baaa6ade45df646f3a54251564a899856789455f9cb4c4bdb42ae7e9a530ab4529d7fb84fc102fb8e432aaa782ec12d8ab1287c8a066d99e2271f160396cc556b1acc27a7c17c133c9876682cce6282aaf298ce16d7d8226032ad3c26df2aa545f79d5dacec119fbb12bbaeecf8a98eaf236aad96f8ab1286e08b8aaf0dc063e176c603e7c589ef16bc3746c4ab3eec77b5e9fabc061f26ab33b7d27bd050616ec6c41ffa8745b3d067c5d22bc379a2362da599b64fa36470faded29a2d8b89bdbb56ddf14a7cdc13b)
(pk 8 30 0x678bb45063b1e90937efbe62537795e33d5e53938af9fb7346d4bb9718cf63d15662438267c48943b2debda41729950ede1cabc84631dab619176918e0e7896e79dd156f56c970c63d72e8a2292ed2ccd24a6095b79c1c2e5b5f37d2769654d2e379d698ab3353d6f608322d9d94f7220aa84a8e12adf16c1e023969ef0b12eb79a73cd314346c2d29af83642ee553149d822523930cf4fce83c19578ce66ad9371561eb916c02f7d784562066f80c050b83fda237be036324f12d271b05e71f)))))
(br 177
(br 143
(pk 8 21 0x3ba4bbca7a794eaf01b655d9b680e1ec93960b172e60aa82e03312ad48377b2e9c9ddbeefb536d4a9525a725f50dcbe2c17254191f156341ba9257cd153051b632beb4d8231724167e4d560bd48b893c171648c2a93f16c5cafd447a7605c2c81b95516cdfee772aaf94e01b177c918932bcdf3b0592bb23bb91f662544c7781d2ac11dafaa4af317722a9ffe16e2c4c2e1713b05c916e065aaf8767a49c105ffc26156d476c8ddc5b177fa4d4876df05dafd476da92a8cebafa9ec3e57839d)
(br 115
(pk 8 29 0xef1749248b2f9141b390b19ca79185c4542d2d4b60f6ac9367eeb4c395517149593bdb6bd22ad33ed433bcab01db3e72a46e12bbe0f6145b77104be4c72c692808e56a163e9a17c5f2dab47f6c87d69acf6a1692af1b422b916c2e250facef39ab92b4cfcf8e6d493af1b8af7b6c83e938d07c8a2d881727898b61fd253c175f01cb0e7bcd8b2d7abb2a26bfbc06c28d7ef8b3ba58d15979d54ef2493a4455f1afdf6c895a66caf3b)
(br 101
(pk 9 24 0x3a6f4f1716bfc41e7191d1b51eacb71e353c1d369ba4f1a8634d76629b7e0320e9bd22796bd50d357e48ca322a364f01c15a7b285032bf577a407b57792a49471710177c8c03a288a2b31cd22280ba6ad53cc56dc51887f6d89afbb95a961f3519a03d19ab476c80f363102d7ef85daf47f6f9af5fb10fe4f2762d4556a35a4c777a55be2ff493d341d50c76fa26f1e4faaed7afaa48da0ff1a079abb516310c9e81f86e4b6bd7e0f576922a6d41fa496a134a8ab4f4d8dca7e2898ebc8bb1bdf94f16d89a89a08cfaf070d7da6b7165aa9e0befaa096ebf4937c7c48fa4617ed5af5d495fcde0dc47d59d8f58de182a1afed937735e2c2fde43c4a9fcd1014703ddf3f05aa82f04db6fa970b5af5bc4a46bc41547568fe3ba78e5e9e3d6d91daf1f56e5b089db26ca8fe2dbb8edaf229b62c1f363ea1fe735ef1bfff)
(pk 9 33 0x75fe0707ace4c0603dd646b56bc0392dfe7d0fa68caa19e8aec1b8cfbb0f9159668ff95e627ad27649bf07c747a0f58e070be085876db19c1e4b1fd2582d595ed217522281569fe5b44707549be60de47901ca7adb4e53bfef407c52ea492c3ec16288e7662bcab5f55feecdf15e8e8a6fa9c0e0b96cf5e733e1194d529aef689740c0287fb83c92d6a4f7c7a08e972bc77babecb16c8d1fc1f2386d3f252c13c45a6f87fba33fe70fbc53f60d3c5353929a337c3c51bfea7194f4b98ea80dbec565de45386c8e2dbc6c145339be2391597745b25406ee311069e6ec0ea37b29310dc2d5e58271a584f0fc06c5ffc5fa92a5fe4c3b0ee6ad44f07e1deedfe07135929e160fda4c41ecf16cf38fbfc162e6f85d14962f818c84687dfe5447519121d3b0b54b3f7cd46f24517d5e6ec7abcaa40f3f32c0c7183782136faeb230b1df729716d4f0f05df9be44abddc1ebcb49a89337c792285b625f01876ba45c12e95e0f26bb15))))
(br 176
(br 159
(pk 7 23 0x7a9b5d16e78a80aa40addef1fc4a192ef73047c76172beb62bb152dd37e282ba4ad855138825d0f7052c1bbeafc6080f5b3e9e89e5c31d06fa8bea87b3782a3fb1a16b66f29a0a63f0551fa6f63513af9f00b9f29c5b1fc89d5b5b82aa60dd5407c55f05c4c961f75591c89c5f7d660b865fe552bd82d133310b2ea14d1367b4877143b7d1f69d7f27)
(pk 9 26 0x5fbda57a7e1f6363f29cd5b7efc07ad9c8781fe247ed209cbfa3228721e5fc7ff524cde0b42ad5de8954249db29a12e09ce0392353ad4742caf70df45766aded3edd2fdf87d1577c1c4d46170fb927c642df4c9392adf3d3ce04ba4f85a45ef3c51f8e85bcedda8c6d538a6a716c8ac55b4de39bd2fed374c9f5af71f4011eb302d992a6ad6776256d4addfa0c5b1dbd69313b0d2fac50704b7619778ea0dd333011e89cd84a9f53fef8b6cfc718fb054e47e8d2272294e5b27ed456adf1dbe8b73ed4115e728ef318255071235a98bbb51a3f53df8925907eef2f9ce175a8b62a83ad82bf56623f84616b5eb72545b74d462c22b7dc8ee6c2d85d24af312387fdf79caa4b0fb3154be16d26e8ecbac42782ad9af1f1c6adabc0cb11653b34f9ab00eb751aa0ab77f272787a74c4cc4b616be3fb1af1010b6951b837c507a74369fbce1ecd82eb7316bb05ef805c85b12a2f9d9ebe8538b9c96c5f269f0fe45209bef3b495ec6f4d8b6c13ea384b27ff))
(br 178
(br 156
(pk 8 24 0x7a7b0bb4f7a5e96c74e4edfe2eb17d5de92071d4e8b6bd26492bc3ea70f2d440e0c93e271dca6737a663a7b7b43cb511303f8c7549a78af6ccfc9201bd16420115e077b16f483dffc68ea494a9ec76a93bb3109ca4aa19ec997749de7e36fb836662cada9d5e6f85813a9733e893a0a41de55e34e5b12a0399c2c963a72df334713f57ace3ab272784f3dace5b8ab33ee1a0de2213a536cbda419d41d461bbfed5dde2b7a9cbed1314ce59dd8da73b2a0f3674d70d8d0dd6a7b7f9ca8cc4f69dbf)
(br 164
(pk 8 23 0x5d24e31b4c5f510a9a67cf68e2ce67c9e2c92278258d3d846df01b059f7e37c9ed9049be0e1f0f249837e7540b624c0f07ced4efccc0e9a3684fdd98b4306762af6fdbb4198e794c4d6f105de030b87db680f462bc1962040f05d67fc5f839f266ef01ade2e8394c0bfdb74f1e862b232b5b0ab3b0cb488583ab4dba1eff83dfa80abca78f8322dc3dba76666af49a49ab6314296691d8cfa5aad453abfcb)
(br 188
(pk 8 28 0x5a8952ef725b0a3b75952caa4e4f96156f1ed14f1b447c3b5a76ad25d4a8149e1d5ef3441feec405ddee45bf3b80eef5ab785d8544aa19f2be24dd22bcc057a3d449987c4b80e5df12179ace664f693bb0a2f34c1f00ee829dc450534dcdd7ab1f430f7fc0b3939fba5d5f7fbc6c2998098ade4c771a1f7db0f815e60b839e3ad3fc9a286a863be85b397cf9cf0bb6714a5aae2d939f58ec28237c8ea89bfdcdcb699f6e34b87fda60702a3950d5a5d5fb3d50f6cb686c177753)
(pk 9 25 0xec3e59eebb9dc5a77a38124907df87977ad4097b5eae8075ab1cb3989f3cb684cea9c93e47e07b772ed35e42cde5abd445baedaa49795f00abcb4d96c49fe34c15d23988384ade824bfbb07af63fa5ad9535696a8fc0f4e29da892b26fc3656da6453a88ba89a8d6c0fd2fcdc3dca4dd9c4450716e4fc50c3abf1d98d433c48b5a116b57cadd0a2f89f19c8bdde34e1d93f166dabf1d2d41d1c4c360f0a4064f3043e06f3c955a8657e2791a3fb6dbb07914aff3014ad0534e13cb63aa579773caf213f0a1672dd696d234f96db1b12cf33d4cef6f5430bb2605f9afca92eeac376a2921f0f1defcea91fe2808ed7a1764fc109b055b04983772cbc813824a9e97e3a878643e79dd315e6c1392783ecc279d80e0472538a6f4bc99974f6ea2d2f27a16d743f96062cf4e26530eef2ef01e9e60be56f2bd1c01bd039837e27ac73e4ba3e473072c36e3014a549a9e16afcc5e62d8cbb56de095e1725a6dde48aeeb56ac8e1b1e8d117608f4052c8ab5fb64ecbf09ff))))
(br 163
(pk 5 23 0x96f8487929b76df5ef9a5abca63bc4f3d44bf9bc75f53d8781ecc843edb2393e3d)
(br 143
(pk 6 17 0x2b60f7569875efbe49c100f67938f5cb82c5b56d5e4f299247a1b70cee2d2d41f073daf52770d35f5e23aff)
(br 181
(pk 7 25 0x1e7ad079a8e5beab7dbb1895ebbaf2a5f55bedd8da2d5b1abcb79d067612ceef40bb7ff8c649b62bd881d96531eb4bfce924327d7fdd64e9b7718bfdc85a4a9963fe4e6a39653c1db671ead37bda3d1883dbe71a0d7a071ebd85ba39d4d9fe95f33767f14f1eb760793f888a1f128ed96752f8fec8d364abbb3)
(pk 9 32 0x1d30cd17baa465d52395e9ae182d93ef4e5fcda8931f1a5b88b790b6ad83ce315e67548d8d7b045279edc316ef9be1b03e4e3125029e9b91af3679cfb4a6f228cee4eecc3c53dcbbd3f3d8369b4d77193cdd47a2d2f414cdf8da891c47938388e6ff72bc1b49cec0199f2729e0e2386cf367c074a9df3606c67c1f7c9e0f60adf5fad3ee0b6cc8e9381dc34dbddb18aff7603a2bea7b7991cea2553a8cf90f20d80f8dbf2bd27133341bbcdf27b6c3e3d0bf897903ec8392d32af9eaded4b531d4e79eec3fec99e121e39faa4e476d8f7fc16876cc7a1970d340fff36c3616dc603b56faab570c5b7d41b6d91c1fa8cb76a37e05a1e3715e36d5410b06d5b764e39d91c915529381f25063b33ed906caf6d87dbe261b85c7a67e2fa2bc5783ab6eef689befa6d79115270f37cec33ff894e3635e674d59f4bfad9f552ab1cadcda9cbcd6e59ab3fcd5f998bc55a4145a3abd52ef396c4b9b8c7522e7b1a03ef81e7f2ddbb6c8948edb53))))))))
(br 163
(br 121
(br 138
(pk 7 24 0x77afe5bc2f5f1df120601cb2069c2f278c51384fbf8db74bfcb4bf97631ee2fc198aee2ccc1502db5fc4563bcc4f026365e5d23b90be5a2ec89832270b00f71b427f371cb39b1b207ef0887b759568a1c8d128b6ad539ed7a9abe03390b33774f827e24bd792c9c8daa5d09db8a1d1b39f6148e165620cbce43caa52d1b489c4f27c55afe012b77ca38dcba0a27bcdb34f)
(pk 9 23 0x13e4704969dbc4a589d9ef19372ac153c4b2fb6c5855b935135f6993c476785c6fa3e548d60b6c4a2fb339ad05c4f6542d011e82c4f1508e099d38b226829984f472b04f7dde5e42767836911f2f92db6bd55761574f3901158bf294e2239d78bf5c031582e0caf96d06ef09f73bd397fd79af35e2ecc5fd9a1c1fb5d9683696f91c56b4c4f142b336fad3166bcbe2577b7da406ee179e6bc2d8ac10a91a3e688740ccc5f152084c158364e24bc015c8b660e934af89e6603a7b10748af419ef2d353995a389229fa36b1c228e13eff361dbd686cfef27c5b2f3bdaf0bd9105892b07936e9ed785b17707abca36a5de65e13cb65916fdf13db2ee2b46d797239d785e2de280748f6c4ddb7cd7da61b8b0545e5e95a7c5f2f40d3ece4db14c1179896c86de62a3bfaae3623a273640e870b4f84c8e67a7d0511befc5b4c89029de06628b4472d9474f2fafe36e589f01b5e5f13e5b1b4c475dc4f86f7f32a1b8e93f4e775a7be2e27c4f3daf5e2c6f6ba9c71aceca169a5927c1b65a7e440b8149f3d3441b04adf95396e20ab7c29bf8fdd))
(br 113
(pk 8 38 0x2f4fd7e9c89d673d83f551572d0e2143719da2828bec48e150ceaf1b5de1f11c27a0a62cb1b4cacf0319d7f20a3eca96ee99662ff75594f040305f9552d10f95eb7a5b9f8a07ce8bc3601cb760a7e2272f2dc6c2f16caf19c3ec11b55ce69377ccf06cbe578b18a03cf2eafa0a4100d829626b289eff0fb15052d80782df23d3c19f3c0f9a0dafed917b7efc020f9b002ef97ee997ae5def0783f13cef4b0b65e08afb2cf92344adb298b74f29f054d8228d8b7362fe54efa783c2e2bff0db2fff4dc5d0abbf2d52dd89e0ff049802ef06ee87138388af4b6b3a36ef5f056fc2d8797e13badb5489e6824b17ef9be5f1637c8a1c1e1796dfe533137c7cffc12ea1efc4fa78192db6e6dc82dcd23bc6b787d364b12b3)
(br 81
(br 209
(pk 9 28 0xbe2b26cdbbfa0a0751bca30928e9edd932dabc8761c3e67879e24f009ec1e49ed753cb687daf43ef81b9f8b691a21552ca834d1deb797aa4b2160fd8a17a582f951c1e6f959be3e238dc2274d30dd6d17168bce9e36774decb03ad36ed0e0f7537c15d6816354e074141b01d3e27af2f31ea1c1e15dfc683c3bd16dcab1db2cb53daf5f68b730a4752fbe4e427b138babebe8265a5c1e9d9a6bfb68d051c4a92332cfc5e427a387c54022d29fbef30d8becf78d66eb7b2944a9712353c5e20b5e1f05b3f4dc5f346eade0d86e17cd7793711ef52d3a891b9b9cb8c474a4214562ed06ef08509d419a1e9716bc3e6bc9e0ae50da37bf82926a0d1de62e22ec42937285adf6bd09d8519da277af805167205c1f70bffcf99b221bf742d79a6c0e1b97cdf173be515910780ee41fef2a8184f02e724c76fed172e1b5f2153970208dd9b2b5754ee06238572c9b110707797551341c2c2d3e52d2ab6c5f627257af5796513d7f7180e2f0f02e061553d963e5b)
(br 201
(pk 8 27 0x19637dc6d54b6de609a581c7a897246d2a46efe9aa78c57f2d946414acce159d37d4d0e390f03c0c3937c798d94c5b65453030373f18aa50e53e553c1c542638854470f85a96d38ade6469954b0b6741e04a96aef4470fb734fdb60a8191a968ac17bfeb9aea7650b9b02e5b53dbb0b135fc6e7713e1b96c4c03339957cc8d4cd12f89b129d5e0aeba1d7fcb2f4137c6701af20768b100859b5de5fe69ce4d2e22080b4ce065411d02dd00b3f392d32ac5e83740e5d43efa5a4ae507d969e16fb4e7e36b28159ff73913315fc361d0b157362eaf550ed78abca62be13774ab6bd946e1563aaa44df16c9b19caab3b1a536b80a578da0ebfb642aaeef89edb16dc85b2bbf)
(pk 8 28 0x789dc949fe74956bc6c6733d4db646e6c06873c43c1e408072627a6c2426bfba9be7d50fbf09e584f5fc577a5e83d797889e8d85c0f798387c9f158577f2d8052ceef259642e419642e4bb4caaa72fbc62cafe1daf154c70a4da9ef91aa326d7f112d97483df0188f36bf11f2b0a6705bba579c85d3613844e45ddf59ca61183e6e46a8ec73bccabf0a4f931439c89efa8c5b2fe7974ee674fcc4bfc271f1fe041dbe3aa75e5b2552bcc59e1726d6d798b30e4a916b80455af05b965d0309dfca71f0d061d4d7e344f39b72e473a854065d16815e57f188fafcb7122fbb87c8ed917f658b96c771e77c2df0d34cb5301c0cd1179ca74bd040ed79799eaab3b8617f797f6244237a9f3d)))
(br 73
(pk 8 22 0x1fe5b5fd0e33b7c1e36bbd8d5eacefa85977da25456c5518ab3da0ba550698e536ad0e17e59a08db94c16556753d54cbba4d342dabccbc8c6ffe7c2d88a7b14fd829b2f95406215af15f9e4b629b6aeb231107bd88d91b0701c3e6df8567e7da2035fc592144bd7b171387a48c4a87e1591efc6befded335180de88ddd133354b3c62af60878624cef9b2bc5b3574f2aff90e6fc48b62e2c85db1c50b22b7b7b41f8bb6d891af4874b4fb9)
(pk 9 30 0xe404af5490ea67b05cb68346c8319fb9dc7c39c5e451b3d83f418da029a536b895ff37fbd9c41e5cb04f2fa732a6a7c6289045130ed791ad7179bf360bff8df27aa0bd9ff4677a55c8cb269f13ebf9ed7aff2bce4b609b92bc4534f6ba5fcb6c13394633a689f2da260c470f69f4c712b5d2d16fb89996aa4abfdc319f28ca2c937b2bcb13889b6bfd745efabbe9c624d83bf0b636d7b1d39d0633198565b7b079af071ca542dd3d888da5e282527f74de46c8e0fc6897c31524da896f17ff09e0f4d1e9987cf794722a84a369bd945d8f5ff463916d0f6f8edf84f2dae79b7c8f7bab2acd582d8d07e4b0f9d5749516d5a168247a2b6dead36153aaf4674493c1ea7b93ff8616d7f333a080373942db1abd9a548f5bfae1e85ffe04ee189eba9b9bc3d5ff2cdf366377e0ea6f7c9f5391d962dbbc881222fa967682589d7a59c4f2c0819c5df85ba96e659d4c150b624dcb4efae39c690794638a46f2c15dfec80ab9544aabd6ba6d75b204723916d8b2de24c1280d8b316727a7c60e5a7e9b01b5e4f92aeea7af66862b2652acf92aa0ddea71d1059645eed3)))))
(br 166
(br 156
(pk 9 28 0x3cc2a3b0133edb2dcf6011d755fd4600ee42d6e73a490e0274371f11cf4bd0b7bd3a3d9687415872b0ac7a9bcf6a7a26fc530ea7a9a661eaf889fbaa594270ed2a3799247ca7a48f6e8158ebc91ff43a630fafef69b6964f03d96816d8040f4f008f87f530f4ad9eb1c8e01bfaf20aaf38b060bc073414de592277d5671fc9a638da5785b286e6302ee83ff07502769c2e8154a5b8671afce74d87cbef353b289eb4c37210b1ed6c038a9e675fa83e423dbd2b4ac437907a0f94cfab6631c3bcb33cefea30f57921db0a7ad14a9ebafd5769a3b8aab4c62f5bba63a0acdd3602a09e9dfb245bba9f57da67c7b1319d3574ac75db5e999e67ae5d7f0207ef27b1e997cc8eff03b9717afe67db68300d38ace912f27433e50a5d34dea37d4f70e7267d5a8292cf353178a3f16370c1df33895acc9514ec753ab679813c41e7ccfe2b0f)
(br 124
(pk 9 36 0x2f3560ed38bc0a9e6adf4c64dd6989f95850640d6a33806f96e9945e3d135f176ff2dd1b027dfd0bece6536907a217aee081e811d439f6256ad11b4ff01d9ea45f20e69d9749b07dcff0fc7dbf39c1b90644581688af54f2f46c5d845a6ce3685889fbac71fcfa875a89e840ceca4554978c8442a5313e5a19fbbcc2f65033be14ba76d12a57cee3b161d17df84cbe373b97d752d0bb167106e1293799370999ca6d10183b48bf832411da52d0dc0c4afef37377fb14968a80f4f24917560a8b2158e3f89e497facef683f5f98e1d1b3eb932c4a9d8aa78ced11b406ba7ffd4fa04ffd5b86f13daf4a9f69c905635a89e653cce891b863fba6faaa596d59ec4f319f4a7fa4d2ec76ee73875083f5f8588d183a7180d3c079298eee49a7356fa161e113be585eca3ab18446e0dd093524e3747533875962c1505459d8b7d59f4c12799483cb5e89e3899767089db56c28ce7a658f4fb7e3beac3eb61782ace7f591af86eb3b0a368e242832d458495f16ca765bd2a5968b4b3)
(br 172
(pk 9 30 0xe18d58170ce31fcf6db5fa9c4f750710f40c183e1795ef338cd7d57b4f6246bf0275ab87e231161e9d52d7a3aa0ce76dafd6a1f017e98b2d19fabd7239c9fff03d7b5d563c956809c8591d46b37221108c9426d86770dd4c67b78b89ddc9522762ab47f028dfe856a946ce4e7653dbe875d5a7c44b0a5655299ec045c030e27de24f09e2d7a05a0489ab35797da27d09ed159c6094b4673512780a59308da39790b861694d067ef987c472c9686dd1eac769f4c753b49ed7a220ecc67b2bc7138dd5d32547f6ac9fe18d78fb2ab698ed396055e5f71d89efa2bc4cb3fa0fa8c45fab7a248eb517b0a265f4d2af8909965a6fd23f7392ab145e42262391026f49605989f0fe4f8f862cc9f0125e4a4e33dbc5a89551ce25399c7df68b7531d76c3d7e9edd329bdb2d0f7cc1f7b72c025e63f2d2a8fe177fc389f3192a877b6364b4123f98d7af351a1d1b0218c791db514b5fabf70c127b5380bfc7f39f2545f3e7385b287750d1cccb6ba975427f985a3aed958a66313c057af13d9cba3b6c89d)
(br 100
(br 228
(pk 7 22 0x9e9f55ffe2ea4956a285871ffb946de64c7798789e7f83df42791d4fb1c0f56e582b3a16f33946c043387a594622837a34c753d7a630201497d0fab6115f456633a13fccf32dd790b72cf31d0fd589a5e849213027dcd461642ad8e9135651814c731888e8e6483cf30e379a78c50c3926b61bbc4e76579a1cfae9a0cf77456fd3e4fd39261f0b6599684cbfe9f)
(br 236
(pk 8 27 0x18dfaca3d1539d962780f2954c57e721ed498c1e73bf5676901f7933995526270fe78067107c1e8327d4f2375b00ce2ae2962f28dab9e7b3c89778d75b998ca625189e482e7ad591a72ad090ef2c3e15ab77e5a6962ac090739c7f84e92f4e20bf3cf9926307c3b18eb776b89f5494a60fafd75240cb398c74217fd75962e68cf212f85569519a2379e7c4a4d739340daf17bc6830f97f243bfaca553aa46cc29351fcc73c155a0ad8e56a9a9d6d134741e53d593e5f8b657d1464df1b5e57a2aa7a9c6324150393c15b1cfa538ea8c7a441505cec38446e0fa7ce5085e4244fc6f3d95055671ebc78533c9414bfeb88c48eb6a484dd8ee6496379d52a93)
(pk 8 22 0x755e4073a94f8704ac70550ea887a23b6ad3487fd529f243df300afd942f266525c2774d7e7ac72a52426058a62bf1dd39063d53a15f07456365e51b43a38befa21653904fbb253e2f24462751b7994d7e770f3e97979a35b6279ced17fb2c589f18acf69e78a8f4159a5318cbc5586e0cf8de58a89e84630240d68671f0eac4ea8cb43941ee5ff3e974967d70c849b98c76531d5927fb9c3a0a87a36cb3e86eadbfad87f8f4085c1e69a9469460f1628e6bfc1e33b4afc2ce215a7c10a8dad8f6cb01409de24fba6d589e6332fb81d2c8317689ca263dd4389e842f2bb0f74d0e3b2b6629a9f2fbf6480293fa7884f2927b75fa083c5f23bc54f39d6bfeee2e8bcb24bfaa7b13d241e4dc9463852705)))
(br 92
(br 187
(pk 8 25 0x2d0145787b5e73aa4849f6d99bccdb4195e6796b343d8339eeb49dd0a1cd39c2d8a19319f50e42ff29aa232ddcf2d789bdede0b412536dbcdcbb4ee25e5df0ae30e5d521971c1aa865ad8da38bda871d95103a0cfa318b690171954232ec57e88055b089cbd5b328c8ab646ff2ec18c76a5dbf34e8b5e531d9cea9317199c48c292dcf3171808542d5f8ce39f66616c72283312d29a432462e7b712e82bfecb3193729c48325d9074b95e92ee4cba5617)
(br 228
(pk 7 17 0x194af41897f5964858893e0fc3c57daaf44f27da23b65664956cd2a58aff51b2c2c9f0cb9b33881e0bc1f3746e9ce65178ab13d795a867ba4c56a7c262d7983c44f90142d24ccacba4fb2d083dba92675b)
(pk 9 26 0x29c8bea9e7b4b475bc8789e8714c1fe633faaa82799c4077b6f4ca227a7e83fea14c47c476389896e27bcccf8b01f6dfe4b72c2207f89f5b60b6f44f1ec18662d26b607c6c3fd272aef0d94beab486e65f9a685af4b71c44f5411e95e2a3cc3d1556e595a4467788f322468e2cb969fa0774cc74f08edaf43d7d0457b5a09750fa121e07bf45a569fc071146ca0810eecd8c920e58e443db2f86ff179c98bcd1b2bd675411c42c4f318a9961d3e7f9e2a346bf456ad9dc892252bfa25d3f6bc428ec48cc4f10f0219c5ac703dff02ad9c438e58bacb468594dfe57f9946650f7389a5b85c1fe279d382d3d2ed6d961e846429e62f562a7285ac71ea364538c2d56c569f1fb942ee180b0a1b83c4caf921c3cbee2b1417ea48630f7e8a41485bab2b8abc27eb515120fe1ecbc29949807a4719781e9257f888dc917ab67193c72cb3b6618d5b07b3315f8bdfa2b04ce7f476042f739fa6324830110a72d2ba3b3dafd46fd190fa2ffca933cb029faff3fe6ade253113d7e3b1b40374ba9f0b059fe17930266e4260fa705f2c3b2c4f27460a0e302db65ba177732d9a9d4665eade28701c889e11834915a1)))
(pk 9 23 0x18de0f0bc99c3e9ce6f6380f15969af530549e113d3e814a5bc4cc758de5bb1963b730b4274b53e42703d8e141be28bc915d659f5f551c0f1d494b6244f9dd1de70e53a5a473ccf4fa04878114e0375e60f0b7440c8b73eb992368e268b1330b5506eeeca62739b13fe876e976249ba27d18e91062c16c463baca0768c932b31f2e856e70586745925fe882f2c27e6c49968492c4b531d279878c57535cb0a59d129239b504e2257456ca9a429f654cb2f39ca313c0ecb4b3c43c5cee19e49f5065a8796fcb2c8e75e49251f7f58568a682ec4177ee2873471265a166117b8338c9753e3b921dbe8a9662c638a2259aee88b20773996847e0a0f47cfa828a94c761498847347190aa9033b8ee9f43c5e0b07a9ebf258ed529ba412f747794e4fd5d6e625aa46648ac82dbcbca0af315a398decd851c92933178f45c47e5caed5697))))))
(br 172
(br 190
(br 156
(pk 6 17 0x248ffed11216ba8f648ecf31776939f3d96eea1d5ca16371167b1d1f3875b0ea8d2c891647d99f53a959bb111d09)
(br 121
(pk 7 21 0x2e9beba9514af536151fdab43909ce8b753eedafdc492515aeb5c2e4c0bc8af5065f495d4a8658ad70bc485f6626d21779a270a6bc1414a9a4e0ed3cbcccdb2534702a3a925668712491f5d22498d7e6e894ab10e75e1779865de2f05c8e96ddcf)
(pk 9 27 0x13e2ffff54db5ef3419d496bc75c76396243c95f994a69687d7ffa09a9bd863df3d9d3c6efbb35c749e09537ce9d527538f506b3fd4ca4f4b49ab61f49660912728bcc69385296abd6a9a68931b48ee742b959e4eecd377c663693328999958cdd4d7d710f7c306c267ad70a4ea7263a862495ab62c93b39c3530ba5529971133ab51598c44c9fab29799d4e4267229d0c66592985ec8557b5d25b9e14a639252a4b455ae3ea4d46ea0f989df67aa14718a4e7f49a169c2617276e6470494cc7e202fea296c8e825271f22052cc747f6b9e32727cf638bdad584e1d05bd1af1b8f739fdf2eb1be68bf8530a14958762447d90523e4ddcc89530ec9c8b56875b44d14ded992a2f6784a9ed74c7bed9265b8918e3e9929249c427d18ccfef682d3e0ede24729fa7b4deac9b7e9cffebf05ded1d3b52bc26eef9026484b850ec9526dd494dc48239ed0caaf5e23a9c4d37fc937fbe789fc3e533afa04f5d4d7a096ec636227a7ebf4b)))
(br 155
(br 156
(pk 7 23 0x2dcac1b3dbc47a8eb1de61480dd0673f8751cc4937447ef08b329f71e3dccc4de64a25b8a28273e3d2ea3c382c2bbb7e0b31b28bccca63d129764ec814c90520456533e55ad9338905e178067fde539b6e8ce5dcaff69335fcd844473a3d29a25545d17c9578f17d51c127b4673fe7815c51108d38f875224df994d7f5b)
(br 121
(pk 6 15 0x22c6dd158fe7c8029b00a46ea9c55ded5dd6347aa778ba67b159122b3e47f263724a981b67b9c0b91d967c9bf5d8ac3e5323dcbaeef6b56f31fdbe2b26e3d77a9c4a745f15b3)
(br 186
(pk 6 15 0x7f1116a9b954987fe6e9f97d824b993f678f87fae212ada37f3c3e92663bee3b473dafc2daf2bc973141637a13ac77985cbf2d)
(br 62
(pk 5 18 0x2eeadaf96ad7f81439544f12d52f64c262ead9373f5a96d6bc561f)
(pk 9 28 0xef11ddc87351eecbbadf15167153b08e19ff7bbffc43aebe93f43fa7e0d85fbfd4b39a0be4471b954ef7b1ec7cf73d32d25aead93996ccba6360bfc2e66cb2bcf679f4fdaf12ef18c78554989f2ef5b466318a8fbcccb1fd9e5bd965bd09d63f71266e78e8a85f7aa33c540a9381b63693d8f4c2b332cc5024f7bfdd9ec119c9c7ccf03ec7dc2a93b9f2d31b801153f8ebfce7691fedfeee5dfae980b5f564ff64cff33d99e7a1b9e6ee7b548f5258569339b27e16457b92e4fde23b32c54c4f63d6a2d226eaf33ef2e9ae064e552eab7828e78a1db2699b1d6ac03f51e9ec03270ff4bb2cc51733271b0775cf666ad6ca9e5e23d2ea87906cf93178c3e1d92cf914bfdbe73ef39683b49e484c33f72bd7fc337cab179267e73bfcd25794b931df78a8be49453f71d3d92ca793bccac01a7678a815d92d26a2c60bca788270090ae9829a7df29e7e8d9dc366fab41b169e36a0ab0b93af24ae850aada972ab46d942d59bec88e4af300bd84f2c7a098064dd19daf39f2fa13b0ab3b4bfcf99b07cc9eea718ddda73db2ca3d659ec7c13c7a312afbbcd36ccad1d77cf6d76ca7ed23a8b56af31e9591)))))
(br 165
(pk 8 29 0x1dc950e2168d8ac4d9a1d36bf05dbef65199a595bf3946c4e9adc623179c6f5c39d74237cd0a265e877ca4ebaa5caac92cde63eada549256ad225c410ca4ec15d3be78cc5be85e842fbf4fc93898fef1775fb4124e4af32b6bacf4fcf41f7b95e553e574cfe274c72cafd0ef3df33a397cf8ccee8e85e63396d1fcac7dbd2e8a8b1c85f47de73a1c8f62b197e936bbdafa87d69a4ab6ea46c15ad7885a7b16d5b4f6bd5684b974b5d312b5e71876c72bc1d7b1f678efaf7d4b2f90245241d410793ed1925d404e3a85c852499996df110829f18def9e7f306c168eaf979857da1e8551b51852cf54178b5c2ef89655ec69cb286442b5d5234c7217d51ebcd460b7bdf3db3f4705e84429b999772a4af5e6578375b0260d8a7c4aadb98ecd91)
(br 215
(br 118
(pk 8 26 0x1d534090673613894df04837ddded26bb9c5205452ba7f3873f60c6c9f895af4d42397d3b99908292287de1384a627220b3bb71ba664bf382a417ba991bc6f052047a16836bd78b65e6a86fab491129095e6239534fc630e9b241df7105a5829f859348648546fa1d779c71041634b24fe9ae53333e88a7c27e3677a13ee5d8e024896a42543222a5a87ed79e73884fc9211ed2d89a72cd773e79273ba36fd298445cea113b2d59d8e02f381b1fe13bcdaedc45674d7010ce66b1ff4fa9393e35ef69f20d8a56399ba6faacddb9bce4a4df3a7b3ea4e16b6489df2ca08ad27dfa7d6ba990ef6f3a7ecb5d89)
(br 174
(pk 7 19 0xa379d8d5ebcceaa749011e974895a426b813ce96ff35c453e414753fb9f0527dd58504e9460292427d113ab513da3f716b47a47d924f8848abb3e9c97fbbcccc77027ca8cfa763eb5d54eef39ae871a319abb56bb117c7da3ff13e961c8ba4aeace7d2142739f60c9c58df18a13e8bfbbc689128edb123d0b54628282b567b3e905d912bb8fe4d2abf)
(br 102
(pk 9 27 0x1a1ef94e77df1c5aef365a6c2a939d4961738622424b05dbe74e73cf5d96158d8b6bd95ba316df3d8e56f7135649d8c9a4244f66bdf9f443b28708e5bc49afd1e8ce1d6b97ab546713a89b5bf389b60b2fbc9a397a036457aa7133abf3d8f7e2d725b5625d19372ca36adf449f11d31a1dc36ac2f4b18b3dabd45e32a9ca8cd5eba9e3637c2275e76b9ede6bf439f54611b564b576628eb5dc4264b6fa49fc232df6963c270229f9d6ac967579c8415cb4725447873ce713bdb9b644d2536fb123f41522d5a8c1f9abd726bd8eacb037f5632b5f51daf32cc50a13810e73ce673ea3ac70ea7cf6da8fe23abddc713b84d1b6bb195ea3df2c73ce8deb3a4e4fd6d09c5a6ab6246938f403469685d4e8707e7390e97ae166c98d469f18d7aadbeae1da8c56a3d70d0e9393e177706d08054e632cb515bddc769b0ec9f9a38b4e5934c7e711bd765df9afd304d3fe224a7df463495fb2ddda4e73ebce2460fd6bfa4d259647f5abc49f3ceee171fc9ffd7535e4c731908c62c08ebe6a35410086cb37f13db8d548c03967883cfd5ce0ab2c5cf17d5292229)
(pk 9 31 0x2f409d3a31fbbe4b1df10f5404c5522ac2e2142d25aa14e7d6a4db9c484c670a8265acb1c95583271aba34f9a89554cdf25855ec29f4cea3a9163422f6a37bdabd2521560b8c1efc48d8e015186c6fd1b2d63a4e17388f352ecbd598c75dc1b3d996f33dfd47d7cc8897b22af889f6788b5c75d49b6cb30367b3882e77954324e8c113a3911d7090cb596949cf3909a4c3877dc091da58f736659d53302ae20123674c66bba9ecf3cb1e7f53a91b4a5b26a3367880b5c52ad0ec9c88e1b31d1e465c6c3ca59ae09ac8bb480aa1d196a39161d22aa79956fede8e05bbcff1749cab6f3babcd38229e5ada7f9aebd4391bdf19e691b62496633cb1c8cf7c677b3a8cd254cdf3a7f24b49c80596b38f5dc1f91c9bc4d5da8f922130b690108aa92a67da8715b4e9ed254d875ce05c9660ba492bb21dbf7d0170bcf7c83f1f6a402a65f6e60ec08a4e75f96d258f6b7c6c0a675373aab546024a19ecfa2eae29a625dde57a7e0b95eff3edbc57dfa4ecb470fecd3605afd96a709c1ad9342c96d71d4d895e65b4e7336c9deee168fe71c8157293a0ac5349f5762505c9f4da6bbf2da4263fa9de32da939ca540898af49e79799a1))))
(br 185
(pk 9 25 0x257b05ab49c36831c56385c7fa485c0ef9deb6426f912585a114f94d7e2bc2e5313a3134f6750e917ef73b933bf79fb8225c4fceb5d0e4a0bc49dc2ffe0ba48eb100a4b7dc812d71dbcc866caa60bbab77e77495f9dff55b6b88abd1c3f6de7263dc4c2e893db335c027eb7e1daea5d1daf7706f4e4399c46f9bdf9375b1edf43da8fc30b808367716b3ce3009358e44df37dd505789bfaea326eb6dcc2a630b41b4a9247120fc45ed59892c8e9a174f85e778bd8dbe7b2bc23dcdffd03731d46262da8489f381b048a88e221525908790231b124df9dba60884f39358c85460d85471e1989afab03606e845ae6312ebe23abca6171ae8e1f64a5484bb4bb1bc9b85d85267891decf3be4964f99ec8c69092d124f85426c61685f856f9d25527415ab6ba138527d6c8fb7ef32b137f443ae2235fdd9a48c53e7d0c63d8259e452d18fef73f61d12f3159d2b7e70367b066c73943a25671594db33f1f)
(br 78
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 186
(pk 4 14 0xa3928682b9ba251b79c2943afcbed960ac7)
(br 210
(br 161
(pk 7 18 0x1491cfddf1d37ed423b374f1211d2f0891eb66593e7f3f6fc22faa3a134f8e2f1bd11c7bdf6cb730b5e7891b396f177a4eb38362f44d49ddfa3b491178ddecccf58e3322fd44853f72325e71f13e56d7e8ffe0b4c6ef8751c8404cdfa92bf397888f0549cd580ba69399bc505bd6cbe4163d912b)
(pk 9 31 0x349e23aa3b3d0e1713a1ffd11f2de642042d25afd7a0a726f3cb5e816cb7ceb2708f2733c156f9fc74728e53e58cb14c9c082a3fae0e8069cbc1b0effaf5c37d4f61b88e2395b3a5e830b88e373da4ed953e59dc7c02e4d73970f7ccb1362b7d98bf47f10e51dbffb1b32cba17997fa6827b0dc9b3381b3fc561d7a5d939379812edaab6664d496ba4ead3dad4cc96bd6bdc8856d0fc490e39f3a476c99ab7e735c8e7cafcf656538743b96faa1e36d5999d4aa3b317fbf53e3bce836f1f6ab61e56774c7416526824f94f8d6b81bf34714eb6811bf3413ab4ead929c4ab2c08a4a7dcc479388e03c33da472b0aac8eb1d4b96d6faf69d9693ad4e715cc70ad98cc56cb17c75af397b57af102d70b5bef66346f9edad8f21d4f94e3a0d9afbd0b5e2257671b744ac487bba896c9584a97836c4df56c5f2711ded01cb3bd754eecd082946cf6141cf06c4d3b96890ef9da47c3a9dce8822f569294974c2dcf336c9dcade706de21d477c91))
(pk 7 24 0x1d3bc9336585ad78ec907e7cb5746f5bcb6b0a13d9734a9ed828965b5e5794eef52f318b932c38711b88e8943cd11d98e64e04dc4b691e3667ba61687f67811160be9759e8746c8ef3f399e1db5cdc6e98f73360b4bce7d1f))))))))))
(br 178
(br 156
(br 118
(pk 8 24 0x2dfbee6ea92dd63f778ca784eca97624cf968c575dc0c23064467e652b6ed6c0a7ba7e0cb9f01a25ec5b995a76798b286e6641518cad396e62d2663bfa22765064c78a7ec92ec49bee411d6d63909d099ac97509d4e5d42d1697795e2bc58c4e0363797624e1d6c3b9e676a0a56398bb8abb392bdde0363794f9e89d71eceeb5214d5bd9e01518b08c3208ce80713be5d9f863ee675b237ae2df152c223ad70c9c95ebd1d54b56f3c7247f650b16f0708e895e96b33751b731fee8af9f84597b9dcd0eeed9a24b6dea379d912134f)
(br 102
(br 62
(pk 8 23 0x32c61b811d9c833fa621ed9c194fd674b52a875aafc4a832646957eb6d34353d3dbe3d0652a044f2f29c8eadcd934a703e64d3b2b61c0370e0569b658d1789ead5becebf17a04c6adb434da9e37920325e0537ad58d43b86a33dafdae9b13c8501fd3a4ee19919d1eb768713d09bb6b8e8ec261ba7aa9b35d09c88588373b3da1c92df1d98cf6a7d9c87cf02a3fcf89fa6fc506d262ad7d44334a78100f2d1e99f6f80a33b641b26a37e85674970bc849b671585e37738b7c9578e1874641bcfe6afce56391c4613fd12fe68edde02c66221483b526d6c879693f5793f49543212f21d6b674b)
(pk 8 28 0x477c3acadf470c53cfdbc2f455a029cb5d4ba5a6c6d5736d86ecf24dda65bc9747799cf8034b4d0bbe0557368e7c907513a9c266753d8bde36d7e7f71044e5b81cea72031e8ce8e579fb06dc54e26627628ffb227cfb296e7bcf37ce8854183673e9695e4b67e49874dbbb9b913a9e0424e5e44e65a7077b47a189f7c04beee8401ab5a272c519cadee8e56651792d361385668887144219160b08e2cb7710bede1b884c4e1ae0506f1688acae6e7c581cce0de1383232a1ba38bd138f58a03344235e1381a7896ee20b179cb86a7b150a6a0dce12cda72c512ccf24df37d8a8e8377d8e56b146708da39f671095da555a19e4ebf53cd79b2f46e5eb5c05e61b9ed671625a069cdb2de8c7a1ec651b5198d7a0142446ed2c4546eb5b))
(br 124
(pk 5 13 0x146049c48a5fe3b7730a2c8e0db2ab6bfdb)
(pk 9 29 0x178a96e7bfc89c17b8b9b896df8762c927e2ce47a7b0ab62dfb6c5e7325b6a33d8f51b0284e4217689cc5349f92e668327e2bef314fe5ff37614dc58527dc0488c05e78154bab8b7db8a1399ad4e53f6558506dde2efba0da26704c67cf4fc8e2388e3b4d7e95c6fcc6fc8c3792313867dc59432a211e50830624a397f9e493b7f84677b3a0c582ec9297dc2354a6a7e03778c4e8344e6584e01913e14ae3a2e6f6f3bade67db2036f98c62701d1c3fc3a1388ac7a7817a6bbc52950494db20dade68ef8ca405db6273e9391a968c61c5631015fe72efb5075f51ebc76c966623892fc76ff3109c196e44d9c232270dc6b585ee5677e6e08cce3ff6e9e7fe8bbd7f159e729f8c4e237b3cb7178d1249ef27e4b88f525f419eda46731131de491f6c250c739e33a0f7da48d4fdde7b4d160b1186e0df47ddbcdb7242f070dcb73da8c93a4c546a0dae11a9e0b59cce08c99deb7847120158a59dcdb168746d2d18b9e8da35fe67b16e20b4fd1bc299ebe772f53c09a293b229f259abc2b728f76f5e89ed76d86563a4b0acf1e96e24a5b2b1a595380bfdae27ad31fd1b3d9ae843a8122a3165bd5fdccf4a9dc134f3867b62a8d34e70dc077e1197f135b))))
(br 121
(br 138
(pk 8 30 0x198065f117886e6b9881baae61680bc57cf96d91c039e074198bcd12d0d851f206651d4f85a72d2c518b3df0becf71f78179153d8abe8d91cd793a69b9bb867b5e8021bafd9c47ee23a34cda192762169305a0331a30ba74441cbe4d32fcd0b3313ddf442f8ac8d2e3108e5b8117eb61c71396e802bfdc5f2ec49fbe6e597a01cb46d5cc2d23996268378b6ddc9f13f443677beae1bc44b8bb1e889d102db13ce754833246d35dcb280cbe831152e538b67e6f8053f56c0da388375a217c9418fec28df26f1a7e03614cc5da6f78f3e3d56cbedb13dbe2080d128a4499734b2836144c4125d9537ce55b655dec2f79b)
(br 102
(pk 9 29 0x55d8ab5e85a0727f36928938c2e72028e93e117b86e9bdf26d3f871c60b934ab53a974de1baa185a6f7c0c17e6444deec4ffea4474e36fb5c92cf0282e064db5dab576e49e22b7e9e25a17091b5f863a44efa88f50e0c815432b794aece58ab393d7cca99e1900814176ad2454608f76b838ee453e778717d8da7817faa9d9eca368dc029de5ccca97d1b6ec47aec9f0ddc301a8c0537f9f14fb3b12ce02278050d463a077e7d8a06d893e3dc12a18ebb9344416c4eb8749e60d2e15bd778cdcde088103ef991b5cb88590ccd8ffe64d09e8d9dc50440d3c1d229f312f08d97825b2ddb8667e7e16bd35ece13ded46a7c9c3141c44bddc8901f3c05b2628c98b6980fbc2f9bc4b6277617af8c12f81d2014de6e3ea4b9a89c130da4e169e85e02b262a25883733f053e259ded95e59ead1d4727c580793a8c8b4f0bd9f946d0f62ac32ee577c3239b6897070bf2b1550dae2f53eaece9af6a32cfc7406e1bbabb4b2d7766ec7b3a222c0359c0549c325f635b00da38fe8dcfddc94b2b9b9887f5f014062e68914054b4c5a1bba9ec1449c6031fcb)
(pk 8 21 0x22eab659069fcf14c369f898f3f957c4565df0c82f3f0177ad3b78b3e309f4b018f83e450d7cac4f8e35f2083e30a4bb3d64e7041596993c89627920b2f678d9db666441b32b3f1eb04fcf81a70880d82a5e9e05e24ee0bb4af554f839e66e6e6f958ce492498b4fb89814ca805658b1f0ac825ab2e4e7760d3d882c1796c289882eea777b153f2f93e23ae3280de29adb4fd4f78d82c2f749da2b3a4bbce5a41579e3fbc64cbc33459b)))
(br 171
(br 181
(pk 9 26 0xba477987c875d2bddc2a0bab5c3cb2d2d5ed68a4fd4b43dc6079d59f2280a9f8b39650fab6ee6d99e67ceb2db3820b7538d2d5696e2dd5bbb3061c15eddace3b479f8bc12f187d5a97327fcdc33f2d5f3be851128e282a65399f821f2fd2ef30d9829fb442d4e96b6432ca579f21f2294cc1ef4f0a74b5c62fd3d0e47ad1580a4c33bea5d92316321c9802cd300b0e0f7d4b2ad14d7c0311ccf9f20541bfc598805269a01e57b90fe60b1d97d14311cba06db22b182e5bc9be4a778e505c6e5397db7fe9518c78d71921b950c9b45e65e0b08fb6f198e7c8360a142463fabcce83a8c8255b23814160677ca318dc5bfebd8d0b2d17c64a6472497e93cc064a86eef3da6ae8997e9fbe17fb98bccaf4487c4c1b15b31154e5d470b1ed0cdd3dab6d90b0dbfca61171509d9519ddec2f71412eee61177d8cf904c0706eec91d6b60c8e58c5b5c1bbd94f6c93a4caf98c6cb228ec2daef36c94da594f9a787bdb07a0c8a2ed5b69491b5de163b29bbaf91277a2b39b)
(br 187
(pk 8 26 0x2b31f7228e3ba568b836db7d53f13c68e297c3e53568365d17cef29dcbeaf263cfc2ba5cdbef01931c5e484b94f3954b85c3fa4d3967724e513c3eca8c64d96d22bc12a1a0c4dae5f1c7a5ec5d3b310b98cc7b95e1f0489efa9dc5c1bdf29bfceebe16ec63d52f396c12e8ed69836c156c17ca5f7b032df3e53fcf5bcb68ad4f2fd2e19f483eb4db627bbc2ed915904830b97df508d964c599596fa98d852486596163383c9974ed9552f36f31368a890787db2f3159655b693db318c4d7aab57faf5f50ca97658c6922e4fdbf946311982ca71b7d967657999bfa447629987da48a2b0bbbc0c2dd958da45969b7cbe32c6425e2db3303b495ef6779c65bb048763798ce84e2827cb6d8506499984f49745cdcd)
(pk 9 29 0x1c98c9087eea70f9dff4cde7c31d8076a2545ca69f8360b977b9c30dad53fad3f704c1ffcacbbac11db5de6a35eb64b703b0ad17787cc4af4fda1b2a531069e35cbbdd07956739c371b476ff68b0585047df362f82460f27d4f772b04af71395adb7d43e47637b08abef1bbcaf0fad30143277ba2fe7a7ec1160ee6f496f6d978af590b78cb3c83ffe1b2da2a7b2ac132da9fe4159caf7798865f0f2866ec19a2f2cb485931f2457d4ee2b4599e07abbbeed94c75bbcdcdc4c02ed3029cf778d50dde2f6556a54a713a7931e1c33898e82cad929b51798bc7696fd534895bc8abfbe36c5a1e7f24e91b198d0b6ce0819df07bd8494a80517be2381a6ad4a6ff318ea88232814bd4f60a7fa46fa287d99b613c997ded17a6b640dc4bb045f24c59af31dbea7b1cf7ba20eee51766f0f19f29b2a8db39bf1)))
(br 176
(pk 9 27 0x173b9c8f80b4273ee92e6b1cc6f5b43fd3b0a075979e2f655384bb89733fc684eba5b5852139d5c10eee32dac5b7b1bc505a432c104ac7615242b68d1fc24a673ed1539c79ea37af95b3072c0916bf7989e4abc50e72d28a12fdda881d8577afcc5b7a0dcdc9f12874e5365692de2e5bd5e656b73f1e7cc19fb44cb4fb76278baa12b785f3c9f93ee5a14e3470bfdc3e0509f65a345054e160292a4b99cfab8b9b96d772276148e3f9306892941a388f5b9fcd27c9b24739e08f2c410145732b8e8cd56db8812b78145c0922b3ca64fb2c757044ff8cad8eb2d9ec5228f88aba44fa49a456789e79f5d78d7e9fab6af08e05047755c5ded139f2ee0932e805cfa72b67b2733c013dc4f3d1c4bab88ea9742ebd76d79824e5b24adbc4711acdde31dc9e023b7ea1c75b23e5f174b793d4fdde609390a15b2d0ad17f846b3758ef197c6275b40a67cd6177c9a455a83f39c6566f7afcbadf8354b283c77d0e488ae7cdd8f5963a02196e20fd248ad0c2eb642722bcf88b4ed26864d85339b)
(br 181
(br 106
(pk 8 33 0x657c7a950b78ddcc52d6595c52aad41a6ab5eabbc1d698da65c38851ea5a16f180e3d41a6af8d119259c84641e5e6eef758517f3c0cdd311047558deae6f1a5a7cb6c05c9f5d5eee052f42f7754125ace6662a7a8cf63a7cb6d8ca7be32b2d2af18252d234cf81cbb4f36c71a9f75b29296eb9f2530bed11931cf24eaf6173c8ae2e6e2fee3769732c87623aa5def8205b1b5ca797aa26f9965d4a91d82d92bdb617270d833b8d6777b0ab78c79e96b2c0e5352e0db5c4156fe82f20964051775d7ca644b1b432eee2107c67b608ceeec2b2e6c56edb5c93b7f3c475454ba5a0d8df5f19ddc41614e7d4e475e85a5b3656e0ff8cae6e1b8da169a9a77420cd99704196244afbb92ac295bff9517c96d39fc148ad6317a3b0aee5f2b)
(pk 9 28 0x924d36d70c75d763646179d82ecd7a2fe796f24e953d97ece190c7aec44a87e2fa6ffc33abca62ca4c385e9617ffc58c6969834f2bc2ca69b6b87823b1bc6373e05311416177db61f4270c63a65fd3d815feb370fa97345f223d7329e78d0a059691a3f893be5917acdd9646b9b966f747f0fa5a2e219ad2b4f6be29f94ae309d9ecab0a477370652ce42b775677faf41fbe2ea3a9e3fdbc0f67ce5954270297744c45f23abcfd4de0fd06bd3daa42c1ecb6ba6b0a84eadb4c56819c83dcdd4f6619c3bb8999caa509c7c0a6b50e5304b3f05c69f9952d30ce2aa4cddec2cd80968556a9f7d2546f3dad33aa9ec17883d960745024c5fe7a2bee117bb0ad94496e02fba3cfeea4897654a657b3c961e425dd070cdd7a62ff449de6cb55b11f9b93fa5c470902d5b4525cd4bbc50ea76edfe537e845ee76d9c112dfd5442f774a912bbbe776791596c288b6f44af85367fec9de61b))
(pk 8 31 0x678631d2b366e88e97314139f6159e36d294b5e365b3d740515b29071f5788e8382e716cbf4c57567ad7b42b538788d0499e8ebaef652c2a9ef68cdca35bc56a783dfaddbda3d13cf6090a1594b6d9f51bc67aec9d677b4cf1715b0b4b85abc98c759ef11918e6f255b631937ddfa8252d1d7da2f5e94c0f25998ee92d23fd14c7496cafd7899928532855ebdb763d13f7d247f262bc7c31cf5d5715fa9e16168eabcd2546f33f6cdb6b8edc61f22e0925b60633f0409a3ef915755b0fd1f736e7e17fb712cf0d8548f47f1d65a31139706dc5850b26b3ab69266459b))))))
(br 164
(br 106
(pk 8 28 0xb29dbb57eb98d122be9ee9ef85babc2dbb223d654ad1e4d75d6ec7a2560f794f070718b470cdb6e3a7b055408eddd0d8e30368e9501c242bcaa8e1e5558222db6250ea55d30f207d910fb6a615e32872e83633db220711d8c4aec8326ba3b6e9edb45562f0ee78950ec18d91b43a341d55ab7a8e244a95258f412db346e88560859588d2544aaab44b56556cab72c29e4b1912edd88edb2a1b94f21ba3860e25c1eef29b05c4e53f29925d4a8f42da958d8956db5c4aead759edd8f51b2511cacd5974f5f52a5ed1b74c1e72129590a298ad8c32aa64a091e90a63b3f2d88ad18d1dab5185824ac59df094853e8f5a58de719351bcf4385fe3104a61eed8a796c1ff)
(br 115
(pk 6 25 0x1f3b6dd3c8efd048bc8a68f99e73a0f9c4d790a3d07f562b1ab72aa0f9ce91b7a28915f6f7e8bc429144b8ac4112d6936367d01b29bed58bc5cd5e582e9521)
(br 187
(pk 8 26 0x3b051dcbba6a7db047ad07bad906de66dfd496b4c39b6f66351974bb9e73ed9519751d96847b2b5afb65b4f97e9c463bb1e80e9510ab514425bb6c174a958161706c8aff2a99e7a44fbbe08addfadd8f4a63d8f405689af7d39fdb33cfaad3d94df256a283f258a655a9579d40f9b6b6b9f67a5a6dbe4db4685ba5a87ad0736cac4aec8f4897183ea629aaf9c71908e3d73d8aaf76071ea13915b31b)
(pk 9 25 0x1e7e77791caad52556fb4b3daf0b914f38f8ad33f6fce5561734b6c7c07f9df239530592af32b1bb16cb53d2cdb472284771c6c16f3aa871a9d13cecfca798e2db2a9148ed785d1b650287eb2e6bc5f549ba89c5fe077d05d75a42d52cfc136dfaddb2cfbb21d4c631eb83e69a4bcd77d08f1b38db2535685e58d0eea54d15526bf48d8c92cea7b07c19c33918cedb63d693f52afaa4d2f12307df417be9ee0cab50cd7dd82ffe3953d8819f306d4e7538c12282cf46db2536d9a23fe735d96ca176ec17ff311cd499f820518858ec9b744ab2cbcfdca4b3cfbb7f90a8d06414dd22ba6a710463891e837c5221883ee506d3a22f0c80dbb104b20396f779aee53f52e68f9d1a79848131b2dee318ec9e32b2b77c07dbba46c95bd114375ae03be8ac8a532ec6d942e12be701df42fc335d4f721790a2269eeabd0f9faaf29e8d878a7cdd78e4581e9603a11bf743e550bb716bcb72144eec43820390a6f6f9f20dba6a94d1ec3879f173cadba72551bf0e3e429f82ef6e25b267a558219f89a78ac4aa29cf91c8c9))))
(br 171
(br 188
(pk 9 29 0x2482c9a06ee8f9db41ad237ec9cf39653433e40a4dcf65f7138854b73ce4f38ea9bb655b66e5df196d6db2ad1614986324940273c7ce5de030b9545044cbe014be0304dd24ada027c28f7b70e09a4e78bcbedc4b6b644abb6f36c5f71954af2b6e85a5b5b20368579ca61f098bdfa545b25b566ef31d80caabaf39e7d0a530fc914f5f120f9b3701a5508161f5bd3cd92bc12b7a9e8e68b3c0bed87c5333ae95be71297c149333f0abd92720985238f6e49ec2f299e85348fdc239eda5973c5561b78a5a0156d226e8e3636c96998c92764a80caa79c4a57dd2495eff830492531df57eb5cf6ba1b58dfe5c4028b90fa457d6c2f6bde777cbb606485770649b86df531b4b647c135d65190b9523890f9ec71a1cf55b427425649d55af153d0e7b7999e6d59bbf48e1f3d560f7fb9712ead3db5b3aca94d14148943a8e2ca29dc7c12f7d79df0a254ea9695f120fe90c6b70fd3c17e729e79fbafb31125ea382f16e8c672d3b66d86d1e57de639090e90bea968128ebaa019d9b6ef2ea3af44ba48ce5d250d84c8ffe17c970a0e314dd7f8242d6cb485b71614cede530991df22ef7d78c5315cf712e119dfa5a253459b)
(pk 9 34 0x9b01b71b51542bfc0e5d506d7a96ab6292ec49ddc8aaf3daf753ba2ed88a3d06f9736ed233ce8922bc52a01b45db39f6ede738c1ef6bc47a5ba5acf94e4245f303e9703e9e1d47bb6423e82c172e2820daa15952ab52ea7ec8adee338ea22cdb2aa37b290a145ba4cd5a46e5c521b9cd75a7829a5cdb425d22e78e43c5a06c8af353d950f954e3533ce924a9580322954cf94cf9048b5b2664aa5a2b79d9b856969b8871a5489f38cec1db29f0a0db3dd41e5353c98a71e4f395a9e532494c7db7ae349af744d4f9b3338cddcfc7186d9e3d2c8ad1c29c8eadedd680c9512dad2392ad0b36b377b4aadf55b25b81ce352e72e56f3a9ef3079d11c60a2404f8a56a3c907b9531d8ad217039d18a1db36c7c0368e7566e5501b297b5d33ab733dbc5952998a09caad149b60936fd74cf97f86cc4995b4ba9e49182742abbb37de23ff81b7b4f6ad4d82707f9845ad2b0169b7d6e95e5514bbb3cea093e4744c3fe787))
(br 167
(pk 7 16 0x26d82388e91a56f76391795fe730531dab3da9c2417661fd9fdccf7c99672f31f0255b448120b67e72466fa28cdfafa0b4bacfdf29829dda6d8225614995a7c9beeef3ff92de994cd054f33e9cf663f1)
(br 177
(pk 8 24 0x46a36953909ba92d4b9f203bd8580fe22575cbdcb1fd1c3f76d1e9e53c2f7fcda9761429678fe0d916b4aec4dedb2e6b3cc5bb0311492fadcc2ded539d45a1555a0e755f0bca35b80cc55b6ecaf70d7475d72596d3d9af4f0bdf3fcea6ede2530b5bea774c3c9bb755b94f6223eb9aedd9230dcd77d658270eb34d72f776160db051d4e0cb5e363af88b77d659360e6089b7d02773b6e305f7d6f9d4a63dbb7ae56cfe5e2b3a365e2e99edc3311d53eb92dbb3aa8c5638b7fce3a91c6708fddfa5f06c2d5ebce621fdf1e77524679e242dfdc3e8974dde47718ad1b1230de9cb55bf68cf3f8914d78383f9d0b2ddf4018efbbced226961232fe58b7bf7bcd9e27d3a9885891a8dcb3)
(br 159
(pk 6 24 0x18f9809c8d3f9e82ffe5b43faab518eb657a7ff98aad6e23b8c21139bd72ee0b861356d98aae1e3679818ce099ea98ee7a1953caaf56ad)
(pk 9 32 0x3b862a7e5e6649e1bce79f4af54d04f7fa3a16adc6c8da4be9dcce773ce5e7d51859f27766532bcec668433074b0acc111b1b19d4f476fa8cfb7a0fe078db5ee5c9a5e246bd2374698e255d55aa79a5883f0b72136ef355238d8792bdbe60d6b7616a79edc326dbe74c4ea968e33113f415559ed94bba5af1475684b6c677e94f5cdf4d95b3d79c6710ad79bfdc234f456fa3eb8d5a17fe1d85ebd5018ecaa1737d8ba695236ddba6532bd4ef6d7a8d7a134db7d4bff9f223d69d42d4f1b8389fa6ecbc3d3a1f2286cd04e4c4f1a33f41c571b2983adf519ebc5504f938cfe1d750b53c039eb76f62379539493b01d2d5a2383ca54e5e711d6e7b29b6d5a16a7a5a7501eb847ee670e0a1b7cbe360daddb2db0b409c7f6bd4b94caa45519ab2af89d4f93dab49553c710dc2c7633de8c8722fd6c8e4ddf0fb0438f9d4e397f8b8d8c5ae1e42dbb42255fedb38c84f67f2b9abca6a7ab7ccfd3fdc8af133906792eef1076acf659193c56270cf7aa7981fb9b39fe72d58b07ce668f672d2ca762bce588670c9bf9433dd0b832ba2b22bcc2e3b893fff3e54daac19db1fad05f572622ac974cf4ca7216341319a19491b876961e84dca187))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1.result
