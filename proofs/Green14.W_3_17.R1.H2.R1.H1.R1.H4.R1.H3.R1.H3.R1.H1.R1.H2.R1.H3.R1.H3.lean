import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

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

private def cellTable : Nat := 0x40029a001867c9f180060400372001d9000148000e1ec7ae002150010b800019e879cf4bcd001083caf21ea78cf6bc47b9e1800751e077e0013b000783baee4002e0edbb4779d93deec1f075e001110009b3aaea400306000e2749d13a6e84001b600142739cd39ee61d672e0009500049392e44002b8e3b8d00051800379c470ce2b85000b68001c9c06fe001a66f9bd8002d1bc6ee001590006e372dc1ba6dce0b6c729b580064c000a2001e86c9b1800169b06be001946b9ad8006f9ac6acd9b55000b28002f9a869cd4b4d000a78004c400290d1b44691a18002b4001cccfb3c6819d34ace4002320010b0003b332cc19a65e000d06599580055c0035a0016a649918006c99063cc9b1c6518d80016400402001f062989316c4400090c3b0d000e430ac240021a001ba60981306c04002b4bfafd000488005817c5ee001625e9792fabc18c5dccdaec6d1758001d4000a60003100107800089705be000245b96d2e2b640008cb5ad45c9692e6b4400154b3acd0006a2cab240017a000f5000d880074c0038cafabc5815d2c2ae16256cb1ab5000d18006a15855e000f3000d02aaaa15654e00087000e680015c000a8a7a9c5414d2a2a64001720008a52949296a415251caca8d0006180048c0010a0019850941286a01444fe0017300041800834000589da7500015800034000149ba6d0010e26a9a4004260000900000262981324bc99a5d000108000492c4ac96a544e129272944003bc93a4d000e824a9213c48e001404892127a9040014e0018e4791d23e8e13e46ca2a35000da8001f91845e00071000fa8007a91444e001ca4491122a8811643e0018c4390d8002a40033885a1443109800314001da000eb00037800794003b600205000ff202801023fc819fc410fd20a7e1063ec839f4420f98002340012c7b9ed000c88001f400378799e43d0f11ea784002fe000b03b8ed80028400190759d5000c41d2740ec39c779cc3e0e52327217438e0009b0009e80079c0009600044378dd1be6e4000cc6d9b4380d91c26c40014a0018a358d51ae6a40019a000ff0007c1a2680d233e0005f0002e19a6640023c65995000a9192640ce31c6998d000a38002e8c430e000d2308c180018c003ee000342f8bd17e5e40016c5d975000f0800528b82de0004d0001f16a5a400078599642d8b11725840011c5795d0005715a560c02ac62955000e78007f4004120003a298a58000b8a428c5394500032142500a827e0019a2789d8006789c26e001742689980031c0038a001d70001b8007e09424c4a924258918002789023e001342388d12e4609822e0007b000e180045c003c44390c2208511242400102001aa20881106404002d03f8fd0004c8006907c1ee000ce1e8790fa3c08a1dc548ed000be8003840032c398e41d0718003bc00164378dd000bb0da360701ae0012f000f68001806819e001121986580006c0044e0021e188618008640001c2f8bc1805d8008b4004542d8b4170590c62c4000802b8ad0000e8008285414c2a8a5000270a22840036c2789c1904d0d2264002bc258950007d8001a84811e0009c118458006bc003f6001ee10841800894004441f87d0000a8000103c0ec1e87500110800818380dc1c86d0000f800060340ce002020c83106a180400be001dc0b82d80009c003e41585500019052144000841384c0b025086124002dc11844110210921006a07e000c1000bc03a0e400112001c0068198001b4000f00b82c06015800394000d009825000740220801403c0d81d000bd80061400248058140300980059c001940380c0200501a0201e00c3a80438801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40030000100000000000000000000000000000000, 0x9249609e49208000000000000000000000000000) ∧
    ClosedState 279 (0x30000100000000000000000000000000000000, 0x49249609e48000000000000000000000000000000) :=
⟨(br 139
(br 165
(br 146
(br 115
(pk 9 23 0x239ae47d63bfa4a6140a6509814963cd77ec4ae792e4d24a3673c947406c2ec81caa7dd673cf66746ffc06f6788c3d20a6891d04afebb18637117414b97cbac31ce44bb2795f6ff12f4813f4abe473ed8aa78f2be8f7f92829ec6e8db6bf5098d076a9b2d74123c981b0b4f9ae536bafc73b8c9e433447214de4b88c1bfe4bec9f8f42175ce9a9bc3a639ae0495682ead0ef64bca0daca6d1a4b80ba6e4e9e48ff0582bbd340a3ad92e41676719f49fb81600858c816c67f39e6d2a5c11dd3e41d71ae652b64564a3224998e5465a1931cdb0069d882346cdb1740414169a9f3082ffc82d4e26373c4ae3b26bd5f22d933cf48c48d9afab1f90d2c24ec2318efcdc619c9e5c8769273c334a0c99a366d8cbfe059b7a52605ad1b6cf38bfde535b9eb2a4ce5563cd705864e89a709dfaa7c4a723bbfce7ba5ea6b3ca7d4694db5f1f)
(br 125
(pk 6 23 0xdb7eacc1b3571a0969677e8b0389f5e527f142648aca6d2d7e9c4dd1b531a46ee4398d7f97409aa6b594f7c7896f72dd93a64d2e7b)
(br 119
(pk 8 23 0x36af7feb31871b11ba987e9c28042c8f23c282d686f9b013f182d65f3bfcd66ea6f70f98c68351b37fd8d3ad430dc4d0b0980a16d64b23c86d65a3584cdd2633f82825ae1d33a84d8705817fafb1f6096b0e8fb0ac5139ec24910f5809ac69b4e8ee9a944c7abe7f92cffed9d8ee667f1943b09c638f5ee6b1f008581d8ca376b9bd4cb45b4eaff93586ec915fd7e704bb66d7b9da861f00b180533f3fd4e02b47d8871f3b02c277e37588f6b4fb933ce00cb8dc2a987c4bb9)
(pk 9 36 0x1b50d5f1f3d5daa67f1c8fb6bd795f03f94d7259e773cd7aad6277e77535c4e016b4781dcfc66dd5a5fe100f185d49848c603d2388fbcef2b58967f81d04be816bc84ded92325e4cc0ad4f72e863848c9972fff1cde1743e77896b3355e61399de52e9568c9050fd52cde74caa695f4ce93dabe09696e31754c1408d2a22e85d7b3ec86b3715e6e32be999235ad1af2aa8b42ba4dc7785f42bcc103a3d69bd545a660579175bae3bf4ec66e40a41791e9bdda8f531a7465d8a1740a78d779d89696779a23322f157ec9535a7eb8d0d230acd814f635dd3702bceda266e17951b3caccd4ba79c68975e584c2ef66dd2d7af16b5dd27f7961f702a793554ddd3b0c9315e7fdfdbdcc64f30974f6fc74fad16fe94f8c6ff38d0ef5a1fb479bd8412fd06d9b0d7e3935e55553b90c7dcf54ecda6ad62e9ef1eaac49fd849a3e07effc35eed774a464d7943ed64f05026b477119a7))))
(br 151
(br 119
(pk 7 22 0xb654a8f3eddb7baf4ddc1f6369612c2e7389d0b13b5e1c85c087afe1c80993c87d8371ffef710c2cfe459909c4b57e760112a693ae49fc6684029da4c2716d42258162eafb0eb839f585cdc7d96e2e3a3680af465db3187433afa7)
(pk 9 32 0x1299eedbf339829d4f57faa9b647929e68cdb7e60e62df9ecaad49dbf8fa844b538dd1f4c3e61f7498b67a82c0bbf6b9fd3e3a8c66ba3071745b3faa8631f6cd6b6d87fc7d3a138a5f5dcaf907ef33d8cc330cdb6a36a6b35a7286be00fff4625abebf19d980f30ffb9d0533c5fb3f59c6363e351e76e11b1f3aa4cdbff1b9c6a9ecd45b175429f73c3a0efad1b3687bae1ec69a33aa8416945ca69f175a5aa936e4171d6be1d538119048ef09468f875f225c2c48675dfd91edb5caafbb6490ee7aa13feb23e983424a7262e96ef6cd865ae2eadcda933f9ecdc6ef3e0d27e5d27721de48058f499ed7a8d93b84f53f82d4edd5b96fee57ee4d68f027d9723a50ae41c12aa1b0ef5b8eed776cebc91949d3d4feaf96e161d0492542b903b369d8fb0aaa02a7af0e75bb953931e0b0f8e17c247b95248b75e539d824f2517aeccb72557d951de86eda36bd175267b0975dcb747f1eb5c1ea1539f0945cea9776d16fb3094cf4287fd6e4abe1f5786c478b81179f242416c27171d39))
(br 161
(br 172
(pk 9 28 0xa971a3918cb70f1c835f6179f1c42e349ea963aeb0ed85cf9e76d6b4d38f24e7865871cea6dd3ecd66d727899d0cb938a7cd2fdb6b4b26858e22ee783917ff392ea77034cb08ca9d9f342ebcc526b3c1b1f6afb93541759f8103beb4f9d12d3f654b1706d555e750f3a71d43bffe240d814d453af32c4ced877139e1a4f22e4b8d05e2ce34e1d197710d7d992fec1b57b0e0d436eaf58c0b2499493af8648d57c1b0ac6536ddb7ba9b126ab949f2764bf38efccd108ccba9e7dc34b272bc564a31e232b12a306d7293c9df6cdb352fcc4dbc26796e0e0d0738c7b24d0aa333a2c1e0d8efc57d8581eb79fae8b7578ca315ef39836af4d248feb75890cdf85315d554fd61312e14976249a72fdb3ee4bb15b2e750999c92c6b92be364ba535a7c2eb70ad4c94b9970c597795378ebf73a4f6e852ddb605b50bea49a71d4958c69e57e1721b75c6f3832ac5cfc6a944b72665f8a2192d2c6bc739e4a0db75ce8780ad)
(br 171
(pk 8 29 0xea5e6ad24554e661c5c9e0f0f8e4fa0bcec11b5aa86d185973fafc0f0ba378a318b46de63dc1e7785d0264f09d55ae67bca15acf536c0f2dbf1e64b968366da7e131ee621180db9fde509d269d27d79d789ed7c40a23cc2869fd3e157b35a68f70bb2056620b5a02b6415eb5a0f337943d56b5bd8b408b6fcb3f9309c9ae202f90a8da1605cb9ec63cfc9e793d498db4673f536f379a3443cc5bf17322d02c298952dc5ac5bb2ed8ca6da7c9d6a072cfde86d2d21af5264d6eeb89a9d852e81edb42d55cfdca906fc06dc274980515ad5193dfda0b5029745ac56daf49ae389)
(br 177
(pk 7 18 0xff1a1969b3551875f77fa746a7a5f1dfe3928c65c5ee2eba2735e6b50b79c4133f9ba93a050b1e8696b82ecf02d342e8ad3e39519edeedb12fe44ebabf89d0472ee21ca329ecd588379225311dc348c9e8ccbcaba6d8941ef2a31940ec52d655938dbed8e4e60bd718b460b36c72cfb7)
(br 179
(pk 9 28 0x1923463ba165d269f255f93f5e670cc6c632e934b7bd06879e79d893e51d11ed5e77855f8d1752663bcc4bb13f8da1631c927daca9f5abd1a4f33a99356545b1b2373b498bb8a01e36cbb4b3150cf671d3e356af4953bff06aff880acca8c2335251a0a25d684e32a3673d7ac4c50546de56327dedc4578d0a9ed3e67ff9353bd63db586a4c7b5a04d628d92e2341ada36b3a28c68a94e13499ae3636b7735a99267c0b054d068a63592934f8e737705afd9dc237ae0ac6d6041a02ff0a9ab9e27c6bd814f29a49e6719f5d4d1b3fc7d850b2365d06dfb315cf06f3a02b4052d1a6d26dc8e20f1a6d7f17032672e9f27d29fd7e1cf5a9f3f9349b6a3313cdeb9d61d6551b534278a933ca2e19f729974d49f7bba1359549f10cacf05c23615ba7ffc637be484fd68b392754ecfbaf35878ea166ee57b9e0463e3a764f9721b157e62b95319a5ba7d823e20b268d3933f5d)
(br 195
(pk 0 0 0x0)
(br 178
(br 167
(pk 7 21 0x146e6f7174a30f3dd79eb0b8f8e6d0f4edb232e3013cb9df9db28fcd79cab8e4e0ad88ddc46792ff8f690f5282b7b0c78ee99393b377158c71474d851f3b102b4d12f60d2c9fb486387af30c8f54d9caa5f23777397)
(pk 9 31 0x152c2e345b164ea7c9ad967d1f65a976cbcea3364caf24f047845a2b3d399fe03d6cba8d5ebf0ca3cc9a0d809c82f5f05c4ecfa5550f6d927f885af4da84d9f41a9d552d250762f42a7bcf9293a35546916974f76103b7f9f9879dfb9d0ad5e02aacf06ab57e160762e93405544eb3dc4957aafe25c906da2d4c9e57dfbec1e1595e66a31942c970d8c46917494a3c499d5f72556ba7ea7cc6aa4d625c90157abb02619eff4eb9279318ba7b0ab656b9e7f94c739f6f20daa9c8b70b12157255d6ceb35816c50d6ef90911b6533c171f5fa855aaf815b40be50d273c0a2dc5631681192f790f6419eb4283c9ef449b40a2e73d9d02c1b16ff0d2637e6e75b2eee7918c2a682fc4177b3645af234da1a6bc518cc2c3362bf150bcc54b0b5a14862e86933cdd6349b46c63feb3f39ee20d7eafb36bca5f409355eef0b4e6a813f5a6a2b21bfb175fe7b0126afc2dc5fa86955c4877bd152c79627757cd589175fe77f2418eafeb5cb749dd528cc429543c974fae99))
(pk 7 23 0x1c90b83d971eb6869345cef194ea19bf76fc82e4f76c653aad3ccf8657f5f1b5b25a0475b2a795c9ddcc66d57db29d008eee2e4867670837120f759693c86e48bbca864e02ea3b93cda2e985de9d8caedf92755f519eab2a9faf13b7eb935e0d970cfb83493169f1949d13b5fae8536e565fcb8b19fbf559f92e929f5e9e774f21e51211bf31f1c3957ea31975c9f7b)))))))
(br 166
(br 154
(pk 8 24 0x1d91af75a39555363547299abf87d85c26c8fb1ade02d6bbc8f3799e7f3bc9a6e1bd7473f03e4021e2d713d2083b06cf92e271fe1dc1198c91dc6e0bc23241b947bf776d554dc4048e531eec87b1e4da7032608f56602356aba6503834b426a99cf1a371dede5a0747ad21bb6a7c4d1b94e17f499502ad46c2339e4dd605810c98ec8b94e4fde48f330eede533d079adf862a37bb86cbacd1b339b60bcfafc0b02578fbd7b2a728c143c0f3b05c78f5eed81d7fc9)
(br 119
(pk 8 23 0x873eb3db88e49a5b874049d8089ddb0598df62ca37926961a4e9cf49a9d1b6e9ec04c7ee0b63a2e5363a34dda51a7d9a73d9b29e361acfd92f6e395e6f71c6a6c6ccd6fd499f6391edbefd828a7409ef4271df92e177ea361ae4a982c79851ee389d4ab44ef8c86ed3db58a7ee347ddb8373dd2b15baf364e6a0b49a2d4264fe76d38395ad6efd015a2515d62a1ed92c1bc929c94f77f4e90ec63ee335cac23964eb72512dbca6b94d7daf72754e328e31191daf)
(br 105
(pk 9 25 0xc9797198dcfcceecd666afca24c3d792f4cbfbcc1e3dba2674688fd9a95f4c39ef35f94448d9d395e636ea125c546bdd11ee5d87598fa868fea947bf725d8c1e344bac94f8d359cf218babf59abf14b75fa4d3eede493eb739208ba6ec98cc1e393edc6c5023445c1ca433f4af399f1d59e1de729faa0d3d358b87299a73a67b589c544e4d146d66bf313782e3ab7c51b8c4d15571abd6f4e05bdc3427790bb0ec60e7f4082e518ec9832a258a6fb58c63c61d2f371d9fb0593f6e31b781d26f620eb0f4e8d4641ce89cd15348b253e7792e1232e6d458e7649e69eb1235e0e7b30c9971952cebf769cb4a844a71dd107a85c6a361c86326cca7ecf6343be5c4353718960f29fb0ce8c6adfdcc253873f97b96fac35d197169afc535869c92e57bbc7ec3b94e9efc9753abca36257a51eef318e29d11a33cd5ef6e51bf5334af0729f5a74689690d06fb8b85)
(pk 8 29 0x3586bb60ba682ed744b4f90cfb08c15ac347d81069c85c17f2a9c630d57534021b02ede98b4aba6e97375baca9daf357a4b8d219e5e36284e169374d05ff4e214176d5516fac4b4ec5a4162eaa6392e0d8c787625eba394d65a7b638d67ac2efb358dc37922d21dcdc370b3d4276269c5a40bbecdbc579896aa57793ee7b82e9351af51e6ab7538e4e782c1b18cdd69550d02079f6edacf4bc2050bbd88f39f8d6378d044b2092cec73d748f8566576dc1b3e4fb0813082fea9c9daf))))
(br 171
(br 137
(pk 6 18 0x30a3a6dbd31af70ca041ac929c5aa9d4025d30aca937ea8b0ea3d8cb45ce2f6af09a7b71c3fa5bf9c12bd)
(br 209
(pk 6 27 0xfd51cba76933d0eaaa2c86f2abdadc7ba6da462dbeb8afc04293fee4f66cbea5c3c9a2d5190c373d8575afa03b25beb9e7fec0a0f7bde82727f5a38f6625d)
(pk 9 32 0x9fd1af85c5164585972dc464b8e53ca68140a3c5dd16248ff38358c37ed0eeb064eb36b5c9e63b872935e5176ea1d9ac2e6e93323898c166744ec2f29350ec0b4dde2e51b8775b898ef40501d6f2bf4dab94f134fe62a66d719f309848e326489c9d058682526bd6242b8a612e82a02e36241a660b27414d78add5e9aff566f38243c61173179d72a7540468d8553b029f17275e76cfb9ac490d9b42ef7557b1926d7b8249e471758a77aa8683f4b146d6f7d95ca324dcf3e10a9a26ca3a9afad741176bc6ebd9de8d86b15ac39fa2fc75304e247758ad2c86595d161c68f355eb91fadd975cabdef1eccc7d4ddc39cd2639e2891478cd5eb961416f7182fe44d12dd324b8d624f051973bc35e486b90ca8c56ec557b7d4f521bb53a05a7de619b5d79d30a2dd46c3854c3f91e6979f9c9ee882e3216e3189ad946b4c298a78eb2ba2e35ca7ccecc6b826e8d42d82e161d198cb10a2982c9e144fa821db79736c338f7e3e7d0ef648698e0ef62b5b2456cfd9e3acd875327abd2437cd8c42e0431016abcd8a5d0cc5dbf02444e330e8cbb413ad1ea3975982c3747d0b0a419f02ff54cdb1759b5f87ad)))
(pk 8 25 0x470392e717333b09b6dc9e17209baa9b214bdbccfd579b49739dac9a1d76aa8dd6901c3a0950af306d7d4fbb4946399e63175682e9f0482e16920d79f74d91909cb42af776f24d6dd1baa91d7a5ef242e2be8f3e6ed1a742f34efec98bcd91ad2154262a6c4a3c0b853ee5d5f24904dc13a74a13136848f6b45d1ef74fccc5baa393128cb88c614744ea382758dd15be70755f25cfb6e8275bdc7d8745caf931b8656ec954c6d61504cf8126c92bd81354a15a0a1ceb174311504ad21ded81))))))
(br 140
(br 146
(br 171
(pk 8 20 0xd40b30e1b1b5c12377bb6473f37c79cd08ce648dab7788c373d4437a311dc5ec327b0dc091d547af7e886e4757dc86e477bc12d2bcdd0b972b7b13982e6431a32f9ea010b3128f5caa6cf513e9bc31f1eedce6eae713eb5625a67598c9cf317d59f4ddc64d4055e7a95ef76b0494d6b89ae0dce2ff9046c57b18acdc5724f3d89bc63cd0fa47798661f313cc7a1339bddc2376c79a822bdbad773b245f9d8505c62c6cf6b483ac179185b06bddb193593da8be025d)
(pk 8 25 0xb5352e3405b2aaf2eb24f85ee6cbf424d70b026a2410e8cbd9c955b906abee681f1afe3ca53d5868f3d896af92776cf812559f6b4728464f60e236b4bf1e55e35fab5fda49ed2371abe2f80974724ba48e7cd7d6ccd4bb745f35ec8fb39ce685d091b237fb0581cf7c4035c6057e7d99291a0af3af7bdba1225ee75a0d0492bf5b29f238cbb62f87c2dac6e148d8f23e34655473c635a1d5cc79067c1d47308687f58630582afdc120baaa91dfa1dd71b86ed9af8b8d631cf8384617f4b64e97198da040765c7a821a636e85090ba0b099ae0b8902bd44feebf9845cdd49173e4edd4f9249f2468e8f2536affc9cd7233aa7442eb917d66d61d769fd43b33b))
(br 161
(br 102
(pk 7 27 0x1de734fb5abf5789f495fa8f0c839b43abd718152fade53d93586aa5397c0a9fe24f811dea733a24e057aaae3ae53a7cd40e1f4d75eaac9c3ae542719ee69355f059edc6e2bd4e92e079d8c6aa4a073fb8abdac7a9f18c6b5c5f02d5504946493853eee7)
(br 109
(pk 6 17 0xbd09c7a6a0b413a8c65a9451fbf933d4d9ed462324e3bc3c078d0b03ee52df9f9eeea1ab14e6db3b0703d3a7162989a927bf1860e4afe16db85)
(br 99
(pk 7 21 0xaf478f7b9cf70a4a73da59f6e498a2e4928dee465327973de82fc48fb93d9b4d4473478e69fd4ea88c8c3f7274fe1d4edac96bdab24050b93a8d9fd4d51f2736bb686417d76b3a9febe16c78280ee687bf42b58c7ceb5c9d0d01744f67355e0e81ee7079ef5f39ee26b25711a44e829f64b7a274366bad97)
(br 193
(pk 2 1 0x9ad7)
(br 87
(pk 7 27 0x298a1ea73681e2ed78a622fc2de649c928d98c48f47de314afec6db925dadcd03dfdc662f957a05b9c9a24ef61afddcd45f8816bc6b24e10b9c7dce69ff9222d6b926d3247bb9dd15e869078397381)
(pk 9 24 0x1e8205533983cef39ab93db5a36f70ebe53b016b07a097c2e31ada70ba75478be794a4e8093b0af72d07b695e8f015ce478ba48daa7310ae20f256b927f23c8f4ea624ada7706d7a5cee68176d02ad25198247ae57bee275cf05dfc6d02368d22de4cb94e71af0ba99864d535ce0f6d249695fae57a7432f63af244d2d6b93abd970d20e538c71b05e982e0ef281e5d39a4d5e8bf7b9ea971eb4b0b738be357b18d5fc4af7f1fc69724e3020392989cd7193c1ebd1728dd383ee77245f01a325c9a39e2e7dae4f61a5ee02e4e16740af73f516a68dbdc83c74e05a8973de8f66b938ba491a990c8f7ae0ab45fabfcd362d4a6b2d250d2a6ed2a6cf60e5e62cfcaf54de28794e36b13acb4162db97b95f3b274cc9d8d78938e4a63038910f7139ada05f71b46939e0502c38362d41af05cb6367bdeb932e174176a4e83aea1a5ee32fe0b92e47af4ebda4e387d7949a77afc28671482f64e8348117a66bc3ccf20e07a520bf8145f2d3983d73ef4651))))))
(br 171
(br 101
(pk 7 23 0xdd0c62304dce24e968d91ddb18b0ccb197a14dab939a0526fe8361ad7b257c2635944da1a3357d36b8c6d61452e1a58ad63a6b4717b73bbc674da5f2bf4ba3375ea2e71d13bee49daeed82d864d1abd509e6c530a35cd8b8312e8749385c5b51b75ef739bc9952fa5d6923d46a6b4474b95e645d1342a36aa1a39ab4dc7342e0a33518dd7ac30f)
(br 96
(pk 7 22 0x37b9f9d7586f939fc5a5cce875694260fda2db4e36b459b63c5dfabd39a39c7789bad54be61d79513d8345d4cdc1238c63d65f544de97368dd73a9abddb04bf4285f1ce4d368175ee82a1d039de31c1d82329d02b59ad3a84c7a170cbdc7393ba58c4746ed7d9)
(br 115
(pk 6 22 0xf1eeb0d5ce5a5168d99e0a4679699345a58c823a20cb81fac3a5b08f739b51fee62792d2d4b48f079902dc39ab24da43a5e69deb1df1dae4b96749a42b97598dc2afc5d)
(br 137
(pk 4 8 0x18ad2e91c5a1e9d98cef53)
(br 91
(pk 8 31 0x169b35da5d594de8f4bbf5c603d69bd1ec36eeb1920916976f31655e61ea3534bbf58cfc7af03fca246f4c3aa556b24e0924bb6976ea385d7b0125d6a1ff58bfb2dd1756e7b5e6b5daf2aca84c5ac66d27b1404b24696ede3263df3437d2c9aa6e348d5ebd7e88ffdd90f47bfded83b3b0f4be144bb756a8d4cc5ae4d71874f6f2abc8ebd6183a9d0bab9d8a2d1a91934cea69daf55e149da097c7bed0beafd9f7)
(pk 8 27 0x19d6732dd90ddbd4597cb5ee09279b434ce8dbd9adde04b76e45a6ca4d8f43434ebf2352e8eade1931c7a99acc61d1eaf76b7b426c48373cc798c66af76e5daef712ed6c966685667587598f346eb927d187964cbbb4a24de8f72a27d5fb0fa5367497353bd3a6bd7eead18cc9f29adeea6b337a68730a3ba11cbaccdb37bcb5b121acbad1b8361bb2764372f853dcdab2b0eb9279cd7399d4d666f6b0247dd6ae56265c6e0d6306c976d09f5de91b8d7af29353b168e8b2ad3193a6fd62f8523c100b28acd69bba135ebf53b06c35e5208e81cdd77b36e30f0c96dcef713e9faddd1d8b6cddb4ecda45a3a7b2693cb3a6306cef0a4746d7a2eb363997d5f8abf18c09319b41e6f6b8523f742765c9147deae46ebf619de2fd5))))))
(pk 9 34 0x7badd938da94e3bdea11996e4a122d257a840e9daa04b645f19023db59fc0e1ed1d88960b5b86542b06e4e077bc155a7dcf78f3586c17010d6fab2723a505cb9d1dac67841d0382d1e4ac9c7a665c7bfec5f1742f4153a84c6494af1b2e2fc12aa8925cf73d8ea46d67785d3b050d188963d51876dd42320b004271d3327c1dfd9b62f8bb4db503a0e81aa04e961ad96b3f9deaf1b78c0e2fb9a15f7a04ef3685c091a07e20bed91c7920b7b8b4bde5cfdd917da89de301dee2e0219d706cf9240b16d3e1a0342f6619751ee64bbdd05da59b61dac7b7351e2ddec5d5084ad12e1247b32e523df8044e83a2ca8e9cd4795efb1f50d020a5a424ddc164ad46b846e195a3d027b4e6d70e6ad820ca75fc0e77ee8da11fdc24163311f0c94ea5be41e6f1c5696ea36023eebce79cd4f9af5f76c9f45ae5032338b6b4d79f60f02dd0a7347ac49fc167cc6b9febcf9829ce0129b74033e6f1f7c464b9eb49ef2e05c49cd5ca7f368d1891fa5ec814b486c035f090015a52e73464cdba7f09079cf4106c0ecddcf98e9b2ef1b8357a7b4f924e32fc91ec7397c7e7c4b70b07a9b920e1ed8a0a07478d39ee8b9f9de39b6ef2bf5307accdeb527))))
(br 160
(br 146
(pk 8 25 0x48f5c3d01d28242cc586ed27cf2f703b4bb276e8079fad545721975bcaaeb93044a31c16a01322d0cbee371d0123465471468239dd24fc867309369168093ecc1b2e763368dd55b214128dc26d27d09abeb9d7305233ddfcfdf2613264ed554972afb9c75c8dc74d63485b73171738393c72f25cf5412794f6eb12d67a8b6a10ebdc8f739b42923551a7f91c94120b5d066ba4301e13825740a097691d8ff4e3670d1edbfdcfc6555fa04dd7f8b6ed5091dee8daacf86de35ce2f9cd139845c3184ec8e3f3733b)
(br 151
(pk 8 25 0x726b6b57f0b69ed72dd827d89db9c7260e18133e0b82e975ce49739bb9fd9b82d7af14d6f87fccdb5c2d3b2bcaf848120ae71dfee145ceb701286e50bacd577e6f2dd82afb576c5ce135462dce05fcd37182c790bb19b5346ebd2cc4eaa0f676e693b46d57c314cc50f4b93509835b556e7619f6370da245e7c0a9f39bb62e929b431dcfaeb371aaec31bd79ec17b907309901cbed9)
(br 166
(pk 9 30 0x33aa8e4b72f8dad4579cdae86851b8733e5bf242e11b9f36fb8bee302fd2bb6676d56e702fc1c2b9dfc6d3df5dd426905af5d33cf56960a3772447ab84349bcea1730d988f7393a03ac353aa8c66a8e83a2fbd8b72ccff466f1e9ccea4a6ad76dd90ebae09e8d42f2735da40b71c63dd628c46aa27b4f9b6a65442fddda40df7a16cd13be47a0026ed21a9d6a3753b0261a23d3507fba50683d3e737360b60b09f743dafdaa29d4764a323d519b7ef87037c9ab8e3e61aab8b966973deb82316bdb88232f2c57bd026f721abf5cf7b71ddb20bc250928a1344273ecf57b90e0929cc64f6eac9d853eb76f2bc35e4ea376c82ccf18e7356ec232feb43d2ae1689ba32553b736c23bae98793dba7c945be4ead127c4e3f4861a51bc2673a894ebc6a61ccf83e76518f4bb9ab4b3faaef7599b69f2bdace46e51ad724df0475104da67a997739eb9d436ca8e49e6aa10cdb3b557d96b927fb9c36d464bb46ddecc2b32377390c169f2fda0ad1707)
(pk 7 26 0x66c92616d13a947a0ab57386962546afb0ce632327375cd05534f8db7381822db71476e0db9c0e81826d096a2d3edde1ec747b814a321a35b76b8291ea96efe16adc0305a858f71cdcd5cdb8387302f0dec5c170a26dc7ab35364e4900447043ab9c1dd9574f72d7785b07b5ab8c734b791d9e1ca0b64270b9070cecaaa3f20f))))
(br 125
(br 143
(pk 7 23 0x3dcd479e892c10738eaad762482f60e536d1a7cf501cda7b01e0f7385589792e732a63781c3cdfdb3ee39f8380f46c499e7aadc94dffc6aea09609c747fe375337ae4749fbf599ffda7ea1209c0e7b3d5893abb55f598df89467fc21adfcb9d2bca7c64ef377b724a842704e57b0fb986be57ccc12e7cd973f6cafff3d4ea1de9)
(br 115
(pk 8 28 0x23c363c66a11eafa0d98b0d4647b51b9c60835071709349c67bc1ed2551f7ae635cbf41b6b74db9ace3d983f026416f2dc693a5d43a7b27dfc03dc708cb5c422eeb537b9fe38fdfc4c966c2a8f1a37298e81f46dcd09bdf14d754d735f17f41d55750c62af66bd5c97b96d1b4ffc30c6da3e31a6903ec6f98da7cc2a7b5ceafd51dc1392e771a0ff3f15f3bbf895d4ff370715f4ffb84e0dacdd2826f1bf5a4cf6753f8843af5)
(br 178
(pk 8 25 0x74882ed21a7a758bab94f8b4dc9fd7574aea99cfb98d66d91b9b6b94651ea0b58be8e5047cf51dc6eff1277f38ec9e6bf08641c4a07d72faaf8480f4607ce47f094130d33ec1f27d66d7394ee4db17384977a31ba7dafd224ebeabe151bb6465ae3f83ae5adbc827bafc7c0e6f1ba7caf7f8c8bbaed904ad1a7b2e7038beae8d4a7da557317f9ad29fc0f846e7feba7c38ecc7dfa37316fd69897b87d6cbf4b5ec5ca722cf5bf5b2aeb3edf53e823dfb81f4ce96a35072d6b848feff7936dae627b3fdaef56f39cb9c3)
(pk 8 29 0x5c98546e9d70a257b1e61d730b0c72657eaa6dee1a53e3e7fba5fcd45a931988579ba2cd9a9f60f3fb0ce6986ba9f17d163724f046cfff698acdae75c8e5164d6cba47449cf715f73477268e4e7abd739eaffe9c27f9cc65fd540cccbfe0947ee7a9d116dfae7314a1b70d7c735ef5193da97f546d49c62c17ba5c93df53e20b9e3eae3279cd24e9f532daf1f1caf4897fd1da8f5c79838a6a2da875abaf7554f8f55f24eb9cabae7a9fc5d795d446cb9a6626a9f23755437e27a54b90493a5d85fc8425d2894ba7487c17949b662fdd2d735ff1a4af885b2aa2f38203e0b657398f943b4beb353f969ea49dae122097feff771fecaa361181e9e1f1f5c6e6bcf90424b9c83afa4bf04bd789e5048cb59fef57927ae5aede34f607))))
(br 115
(br 180
(pk 9 28 0x1a52e19cd61ecdb19244971c4df70863f2e0e0d5a4c3fd5ce7b134e7bf4f60fc6d5f3a82c6ec39f2cdfbfa1a7f275ae4bc125fca4bf48691f1ba3613bcfc3eabf3e1d23c01ef3579bf55f3f9932e9f1fd67ebd91bb9c5d6d1ec64ff935739c703daff43600e3f666be939043e96d04f0987d1e2ca3ffaf2779cf5cf7201f878a369f5cefd5cdf81f3bc8e31a68b63771797b8d6c6ce0bc2b9c14721d4f908da1ee0ffa7c3ab96f2fa820b3aae709c6e4757c098661b693466c4a84c30e5c20f8d23babe4bb0c4264721a46c1f7e61813a8ea3a3735a381373fae7ebd986de01b90077ce3606ffb3626cf6e26a73d7983c046e0df4d5002b6ebc2032eb9338dcde750ebddc49a0d9ec8fb21c79727f5c0d5519793547ffae4b4fb9cf1affeb9c65bd7e07d8c09f310d04fd6a9d208079771a3c423e62be9bd7e4e8501eae2ead)
(br 195
(pk 9 30 0x38f2ff33aa81d83e2abe36b5312d1341e3ebf30db8b30fe2d385b4e3e94e213231b7803b186c155a31bb66ff9a21b5effe1a5aa7572dc171d94e9e15abe6185b813f234588f70732204ffcf23ed4a723b0f74f690b63241268657fd6e621b846db93dcc20f4236a9c6572af90816f0c15cafa5a49eb71957dbcc30e685e55f615f4b48cce662322135378d32e4131038c83e6f72a93a71b6e5fe4b9c885b2b9cb4746b2765b476a3274c6d9169b9cc4732ea135b50d225f08e5b2b9ffc3aaf83476890755c3ad957cb4fb9ef7e8e1089eb55f5b91c72b9078dc35d25d1cf03f08e4bf1f6c82a9a31e1c6e0d2ce0a86c6c779b42b4c6d06e10b1b21fd6cf087861307c2b541aafa0dce1ced73e3ee4c7dae746c5ce1f39e351bf215426931ba7cf2c2f790eae7eca64fff97e3e6aa761dceb64ab9b8fbb9ce783d559d0ddd2c2390a86ad20f9cf2130afd09a4cd7546e4e94e2ab9d3f887dfb8f7a36d16e0e9e36d7c3a55d69069cf55d69fe5b18e7c2368232daa7637b9f6d92d24726aa8dc9eb92886d8db6788ff070eafa5a55f4155d264f6f7b)
(br 190
(br 171
(pk 9 26 0xd618d7fad1b53e23725e7c6bbf4d325265f7f43991c1b09c7716d260f75c3b61bf2107c10a8d860f5cc7bbcce55d2c1b05f735acd4dfa32aaf746f145f8635970d9eb4262e83d55eed9e902fa83e9b193f7397eea59c78afc742606da5b581d84da6abf5693585482d71863f7d3a846f72cd33ecd94fa58c1f6ee935c9af54b33718d7eb9d69026b836cc1a422d32e7ccf7d95b861a1fb45b149a5893aa1300ffac6bf11c8483ae0df77482a8764b83ff81b4cba0ad66bf5a3a65c8fb24b851409c10786961b5dd24becafdee4f0a5371a3d04bfd60dd93642afa46e7d27c40571e9f970792ee37b99d46d4d3e3e2ececbea0dc847b9371047d9b5f5d23702da6faa5c8f38c123e13a82b0c7bcf8a93f667bd89adc48fb2b91d5af7382442cbae718ecd8175cb4ad6f)
(br 177
(pk 8 23 0x5f949f11d85d193eff3d275547dc446e3b25db46de2598d55e9027519d57396c103ce8c7fb48e96349a69ae320b2895c84ee2518ffb8a3b30ad4d879af351dbdd73854ea32aab91a4dadb3b7bb5904ca3b8f93aaf9691b8c631eb07db7a4d61f4d1356ea31a413ba82a1b5ce18166bfb93ac551879b0d1c795d50586de0fb71fa5fa1a4d26d231d4615a3b4f9cf7b985ac7afc7275e561a766d2a30adb573ae4b68474d1a04c9d7690d2a6358fa0b270d215c37b814568f16c8e4d175c5a8348e34c6eda1e64d1c7ff37bf57396855b67bb1)
(pk 8 28 0x11c659b11e3f4c14e7ae5b49a5f814662e8fbfc0d1f3239d63a7596c3ed6e3ed40a419dbfcfb5ca3705a36b981313bfa31d55ce19025f89cff47358d2478351fdf096f8611d57fd691fe9f028d28d05550998cb92f7d73a7b9747d7ec04c29d30eca8568f75fe13fc7cb4db2bf1d88f66c33119d7092fd06cc6b947ac3412d4bad24ea3dbc3681fffd6b9d42b901268dc5d2d06ebbf4afb78cf082b0c47e1aa621918fddae8e1a96e10b0c8d2420ee3242c9a6c9728ef07a46e5958767abf4055434e123905bc3cd73a7cd6271070ad2614e882770d2d9274d4175f2ab656e6586651fed62ead054de13eb86abec318fbba5e575)))
(pk 9 36 0xb17bdc6c53e6a1bf6c9fdd0263d36906dc99a31c3ead5f9aeb9471f3c309dacaba08f8e3aee38e167b9087509cbf3293cce9382471ec796e3483f5f078ea641b414757bacc68dffc8fa14993bafc15f82c4eda990d26b0d2d2afa39ee6a199cd7e2b543723b5abea10fc21a96d268f1083c6a271d05a708f7fc83ad9f42750a7631d9b277ae1a416afae56eabb64d4ea1de907c1bfefc707fdc1b1b81af64f9a9cd026ed205f70d6b8dc9ee347cbc107c6588ff7bded3a274f7b9e843cd3da3816e34f89fffb9dfab33549a680b4facc7c973948c7be31a89eae07e5c3c6b2d87c9746db56e3d87c6aaeaa61fb84eafa87a436817de5c1b5523936e41c31eb058dcc4979f0c7ac364fbdbf4aaf75a41f320b6c43ad936d6e8f195a0d3d206cb49683dd2372789e692dc11ac69b769631a6c63aa3fd8dce1453498abea388e64639f025b8c87bf1b665cf739b4588c64c9771ff904c4fbdce7b8a91eff2d038cbb4bdc6f844fcb83602beba6cc9d9875a461a0d1f0387573ba43db455cb40ba4ab937fc31ff39a4c84b70f1923df8da319065d8a0d823abba4b2bfe1a4d3f64eccdb20ad067677e7b10b5a7))))
(br 110
(br 180
(pk 8 26 0x13e4b8d3d5a29d66c3ab7175696fac8379af53b7e96917de500e5f2d24ebf1756f84835d0113b57fcff10c6f1146af8c839d584c948cfe0b795540a06e73fcdb864ecda3fade7cb43a3eeb4682fceea807b7793aeb92e9f5e6f2af55f3faaa741bc40aaa9f7117c9dae8e6add799d5e54ec5f576fc9d93b7397396811f166b496abab9c242741c7f972a8d01173815a49f27487c42d2053e271de5f2e739aaf8755424ff39e9)
(br 190
(br 151
(pk 7 23 0x25f587cd2c4ea772e0f739de1a5ce9a41fdd53711b93b1f713249380e1464d5b9d232895949d249f3530dba5b5c6e7d98dcd0d0c7ef8b3e4f955cd73c82d61a0a2d2a6dd6d0f8117386839cf696a6c2373fabf660fb837393ab357c0e2e7034d8a1a1207fdc04be39)
(br 161
(pk 8 20 0xb69d1673ccebd06d5d696aa574b7f745aabfcff3e2453e341bacfd17d5d557b8b6faaf8f73eede7c5a5d0ca0a9d6e07d78a0506cfa742a859738eff24e827d93e0ebf2be9d25c6f945bafce398b06faa6af927038bab9ef327c6eb186af377957b7c4410a6ee9dbcabd551aeb9dfe1b2f3ec34593abf25cbea62eb69ba6b16eed3b0c3dfd57464b1579b5b8abebe8d02d3079bdc776967f2d6b7f9279f1665f5ca82dd2de7d5d06c367603b080f73aba71d3ae689d0473e73d8a71cda1a0df776c939681)
(pk 9 28 0xbad70505f06eb274ee7a87353ade39aef010b42a4e30c12eff88e121277ba9b5e8695fff9fd5d5304904ba6477f110569277babe0547479fc330905dce13b2e822e9049d2d0d174fec20905b9a918e6d3070093b860d01552d326dcc53e619d5ecb9af14bd02e33e31853127a8ef843d4086cd6349f6b6177b74d7fa6b36afa636eacc127592e5b4facecac5358d5f5cd1cd7f93c0ecead7275ad9f43d070a8512f6ece9aedd0d04bdf363fcf58a611bc602fd5a1cd8223b1ec16baf35f49ec55a7548cba7f80d3037582d86f29de375e8ba2fad228d1ec55fb36b49e6bcca248ec33a8540e91afa2ea9b8991898ed2ebf48cde82bcd236b5366c8ec4b9a9d1693a049ff70f9ad0b27e76012d2f87360a2d7a1b28eaa3d7d795098b4071cd5ab2b1b8dd11686c7374b1b759ac086723530a6be26bfd20b8aaa7c244bebb88c9e74f99fc7a0b2d5a6e7a7)))
(pk 8 26 0x1549f7f813ac83d2c355e5c9f1f20df93ebd49c974faccb7362fdf32f9ba5a573a859fb59ba4121a6db36bf6b17d0c5d376ba6186b79acb724e32bea8cb4acd856aba7dba5426e6e9ee255776b0b4ba73ed7afd23a99b82b864edacbe395ceaf96ea63961e917de9aa09c51d39dc9efd3bc72bebb49391c5a1691aaa9abee91a4128ffc0e3e41ae93b748e5868412e68b94db9f5bb12b9c2f858dc12ab93a24e15ae94c5fe906bfdd2721b6993b42538ff1)))
(br 122
(pk 0 0 0x0)
(br 143
(pk 9 39 0x37546bf6bcd55538f4dab9c1ffdee6ebddcd64ec21db058f8f4c41cc3fb93cda14f50cbdc79ab9c63dbae418d382c29a231c7b81c721fddff38f2e0cfff39a0133d47a6e1d7dcd67c7341fb7bf3ffb4070caa3538f42735dd5f9fd86084f82815cdf7b8d4ce7ed57ffe62dbb27278ccf51881d6f2fda44b9d42b3f6bf248c71cecbb8d4dbf46e413e3a4d3e536d834449bbeee8d8eac64bf44d60a64736fc97c5ff5bb276f048ea3a9aee893caafcfe5b9ca82c5b0df73d43ad91d47c39734736e71dbbf41038b7938ed735a9661afe5521fe8c4fee33d5e579a6d191d4fe3ebf76ebff1d4dc57c15182ce78f4e6addae379f1cd4fdc82528d61fff2182df99cd3fda84baa2a6335b93d7e6ae8c136f583e3525e0b09eb4e1ac9c9e73428feaf35b9c9526097bf929ee6f301af3ba37ff3a824225fa7aba23253dcb1408e6a7d85acfe1d5fa8c9e095cd0aaeb57ae27b74b0d5d)
(br 90
(pk 7 23 0x3f9cd1eba492210d028421a779bb82dee49d8737f90e8dc1fb92d2165cfd2e825826f21628fe3e4bdb8161f62a9d4cb4fbacc628d2d2a16a3c8d7b82542cd82d27af068bad6e680a35ec0f9740804d4bf038fd5d696f5d)
(br 205
(pk 8 23 0xdc62a11aed1feea3b99e0bc2b72fad7f7008cade1275c9f65b3fc71d272ae16e7ef6f2327feb8ca674bfb8d1276bdb835ee3e1bc098f435c6add721daf4f8e4be8fa847b7e940937ee343f6958a67ffbf1c638f5570e9e416be8f4f6bf0eadc7e8cb9c9483eeb95bbf83f625d7212dc4215378283949cc5ae9f1eb27414a10d19fc240487a83ba14a3198c56f1993f29dfeb1a27a6effe935c8ba19837ff213829155210cfdc48a0de65c811aa8c48ee808c755377411f017dc126f1ebddc2b66d7efec040b4dc66325f145d5c97e9f1f1b4eb55d)
(br 105
(br 190
(br 101
(pk 6 12 0x1fec9c735a927539f8e8d974fc7937b893868840d2eff9ad329c825db92e4092d92573b4b62a98fd83463a66a3e19d9)
(br 87
(pk 8 22 0x46c7c71dda4126f5c8bea3c7cd2dfeb96ed3b0e6f0a05a6327a277bdec3851f5629691ba4e1e3ae5ba14f7d98ddd14891ed6432e4bbfc78e15738ff25dfe335925f9f52ddabf774ffa75e31592ff5cec61277bcbadc6387e7c19ff98deeb9a1019ac9212e821affc73fc166a21154ce5d738ba33db98c12b34a7bbf51657d31b98df8e7d8bbc617566c564eb712214c6fec0a7d5ac2efe3854d694ff671b78dcd)
(pk 9 36 0xff1cd3d12c16c8cc66fc6a0a2e8dd352eb5bddba16d3f654b1e687d5e68135ca4febafda5b5abc9f73429ae9497393dcf4938ca82629ae10178712204c1cce31cc46619f701d294cbabccf7c5488338766dd546b85ba9b22eff9d16c8baddcfe3e28ffcdc12398175804c1734ba4266661b725e7c73c5531ac2fe9feb9578a9fadd1f3dc0a12497f9bdae9366d72640a7b99d935db29304adc37320ac601618ebed2165c5102fbafc42934fae72bd738c8cc5f5566c7afd10a3662936f72be7d27fe050aa36e68e695f7e5fe2975de19f5b4b36825ee6ee2ea4dfa7347ae8b367ee29695cf18c497dd555c85b061dce5f5bf51b6f6caaa4ffcc6333fefc0bee0892e8426bf8ea66e8f92e6ed31e87aaf8f174cef75c8df1b5e66a64971910b4b355fb3684db2c549a9b8d1b14c2a36d95942ad2dfa6a4966ce6eb5ca7c044eb7181ebd729f0bee69b95e5db33f4b499dbab37457e2ea98de6eda0553410a9a969108ba1291a7)))
(pk 8 22 0x1f6ba1a8d04fe8f3dca886c7579a7c21413349b3fcc9ae0bc26b9fcdcafed2bc3e93bbc1cbff09fc3a376a12e72146554773fa3c163731071ae93a7d098dcfef66c8ddd4ab84842338e38faff925cd2fcff825ff6afa09055cab7039ad785d3dddac4afc127f50ba276df5929396f57127e30c216d739ef6e310ade5c7bff86493dfafabcce6a5cd44239af63e050cffdc66339a3dcb81d9ff6eabb78d35c93836087cd9e88ba0c8689d7eedbd1249c28d5c3a6e3a293874720b189742482735f8e3324ee355c92973787cfb6cbddde3f1f5ee70dc1f1a2ddc81))
(pk 5 19 0x1a0e5d75d61927174f60b598f60477850097c02b4842ff0735fa70806e4c2e68fbaa9f))))))))))))
(br 137
(br 115
(br 151
(pk 8 24 0xb7bf0d466ff0372665889bf43b6b8ca5fdbd32fdb480260cb0469157bf7bd181e9cf52538e3a9974e39618cb38e19a55dce6be947260f27af34f5b319c950133bbb127aabec7ebcd3ffca3ccf1a4823fe8de69cf6009bdd5f63f5b81cf506a5e3298e3d994f7e53eb3d4f7ae3bc6883bfe12366738e6130836fe7da78ee276c7ae5b83bfea8489aa33eb1a2c27779f33d8dcc2053e7db587d2691c8e7eb29f26d1b56b90c1ee339fdb9b68ec07bfb4433457478c6a7e4b30701e8dd98751f96aa659fdda678b60b47869794d209c4f7fb2c09e9974e46e3baa904fef983363cfa01a32694d85afc4b3ed0e6af7f4f0260358c1b7e61f779699f69f18c0a3b39fc99edcf)
(br 171
(br 106
(pk 6 23 0xda8d3555eee3d410df8ceac4b0daecb0d2688e5e53fcc2b2c7e3405ecd6d227f132c596fb9c3fb7a6906f9d57)
(pk 9 27 0x6b2cd1b489f73966b58d06e183bf92cdc29f2ab3a71b3c4d93134b8de70d5fae74feb879566d34f85985aee7f660c7ae4f166c5967c8cfaef1a7cd86379c7ae4f7f6da4aace9863a6bd98f9c99878fc0b61f6bf8ed478dcb31f89f4c9a1bdde59aa68f55cc3f1bb5fe34677fbe653e237dce27baa365ce09d870cb9c689ba583566a89e599654dc4864f71b3858723ba36e24d2cb0586836e79f1353f264f82c34ff678b1cfc1e4f1a07bcefd21a4c3a4d592cd03df313f8aaeff3cfda679e58fcfe2d9d4e3595449a5e77f99f4f59daff24c6f2cd327158fcceb29f1d6ca0d6335d5c86b4138476309fca4659a0b2988ec6779b4a2c727303a46f3ae7a8a0984731396682f89543f5e5c1dc37b87981d056ee7e5dc2e966a3cbbbf4926f1381e7cf2d57137889acf0e62c59a9a6987bf699f4cb35fae749a38d313aaf554622cbab4f2b228c0df9f0dae76ad166b3c13e5a7ecccbc20b2bfef25de04c3496b181edef73e61d47965556565dce79c7e6b84d59ab5867cc5a7206cb3e72cf89e74d2b9d570b0261c0da4d1c9a8b3e69f3383d1b1b493483d1b4f90f89e72e8b36ae2392f4c05162ebf1c0dd5c9a9fb3166a5ea9666f2cdff2cde5fd37))
(br 195
(pk 4 12 0x1bcb3416618d611530fceb9d7ec3e81ccf2d)
(br 166
(pk 9 32 0x499660214deb757cb30aafc8e63ee6f45abe39412ab69519b67bdf90def31f2c2b7d7028e9e48b9f4a3d43a62b34f72d5ceb71f40a59a62af8efe52a8ce2ae3479bcd70dbd849acd0200966baa69cf06c037381712b757c19534cf5beb802def63adf89be52be638b47d84ca37eac4adc7759875f3077c24bfba3cf7f231c3e92e0e59ab9c68f66e20adc94ce62b4f99ec349b48b57e59a3557189cb08587359a6a473e6aaa12ee8f5b9d43aafb5b127abf4e39bd7ec525155ebee37a4d46f71dc17870c59a1dd46e7f84bb907c9298ca1d735c99f35cf5d0dfee20e17b8dd4d81d66b9c72a647b7a3b46c1b1668589568bbd5e5c5b260a8fa24d66811ee358e58575870cc2f50e41dacd166c79aa3b3cc9b12bf20fb88e55c3ae5754d9b6d7073e6b3166f3f208c59e0d9ddf2c395547836074a2a99ee3f761af8b3474cb1875d59a166b97fe6e7e23bb808aa2a118bf6de05960b1962ad6770568ce3fa9c4e78d167e07f46fc506f4ce7c9acd08f2ecb3386b596692ede73d6823ad07988b52fb80eb8de05020b1b935511e8ee0f2ee1ae2a38f169c4b5669776299c5aded77bed)
(pk 6 21 0xeaaa7b0d76afc625df0d160b617b712ab99f30380ec60f79f71356b585a41269842bc934a3cda4e7811bb53e6b39330bb4ee31d70d17ab2dbd5d)))))
(br 127
(pk 8 24 0xed0447ff9afb152fcc703554feaf15fd1ffdbfa99e09c43cb4f02a21b788a5fdc08eb1bd3cce8b6b9a36e5bd9816b7537fb8f0a7609cae1fcab8dd7f068d3d3849a6e39c1b6674e3f76a768295738e437f6e581dda7f255f1c5f6e8362ea5d046f07ef1486fd1fc464f2571338d0de378f0c0a9f177dc7fe10cd36903bf4334dfa4e24e167fbc8560b03987aebf1defea3253dd66b8cd69e67011823527b735cecff04a76b7053186f5f664ecffb7b9c08b08d1be3f0076137381d8a9f533eccee2b32a8d3155e720b17c3fe59b954c62706e3fe90f)
(br 151
(pk 7 25 0xc20e5661ffad5ebbb369db75ee07824f2be98731d80e939e75c2986a8cb3eea99e4112d5d6d711de3f6b9de020b6d1eb3e76ce6e72a97dda209cf6ebea8c5b256254373a76e2110d05b1f90c5d59b8c72fe25d8a4f535f4d67fa376cced7aa5ce045f218ba3971ace9c6e1e8b)
(br 133
(pk 5 14 0xc6679c9b412e3ae110ff0a8b04f9820b19bdcd5967f)
(br 163
(pk 9 32 0xb40fd6c9c865973add531a08812cd02d47971e964c55761eb1c809def2b8d7aa74e4a3ce4f62e37bbb9d795d141509bd7a79c271c9bd2855ae2d1112e1bd806cc53ad2cd2cc58dd2cd7b4f97466c12f602f2af4fb3bd5ef20feb346875bac304d527ce4bffd54da8751ebc9af2e9d0486fd4cf59a73cc63deebdd3e6252b5c16b45a057a6e9ed3e5d1690ecde50f7ee0b6e84e635cae30d2b32cd7d8d63698f2355765869369144f56e98d86a659a722d9d9dffe3ec4d37e21bcdcfb7907a3d04942724e6ebc83cdf4ed71ed6accab3e79ce5ee112f8166363f16817926b8b0e4c310930ca30c90b16c657470c68efcb2699e27a2fdd26b346fb304e6e0d6a3fc1e113224cdb782cff3759abf6be8334517b16684ec54f3e631f3810bf1ea847381db12e7e37f384a4e23decde633d71f87549c9f8b6796bb592b8c1159ab308ffabdc938b35ecf7cb28cf6d7c5ff1a92709278d79c245f35ee7baf08d8fdae9327994cf26ad1669890c8e1d6baa99c93825e79d85)
(pk 8 33 0x117ba9cdeb67cc58653b1a76a129c770d2f703ff8aea67792af584f724e611d5277b93b66efc2d9d89fcacc11152fdde328c657618519b9dadcdbc62d16a4eb33bd86a74f97c0a6e256e9b46e167b99e5d05788a755041667a8d166d5396814996ef6710549a8c167b4f026be16d3b0cfb5e93d5ec22f9edfc2d0b59a024fe1e3a0050579d7969bc6561550a0b039669f66d1ba7cfe6353abfe7d7))))))
(br 113
(br 93
(pk 2 1 0x34b2cd)
(br 165
(pk 6 25 0xf5ac53f3f53eb2d545898cb29d91c6fc9c97b4035f353d4e62dd4e0223f8854bcef46ec808f64842a7daddee2bb79699553bd8a0f1753e1f41)
(pk 9 31 0x3a2af21acfa585a59bce689ec6e2c502eb06c0f259351b4261ad9024e67098c3a6f0539a31fe12161ec87b18daafdefb2cd833b9cb9dcce2ce71f24f6b1bea8437eb94f58f2f6a25e8f63736485232687cce6433db5566f746edcec2b708ce69afc93d1d8a825915fa586842c5ba42bd8fb9cab5e0ebde2cc7fdb35c11cf155163173b13562885daedb76e534b7a9bad949cc7e736711fc69e3a8cedcede6b372c85a71cd0f209753fe714e1f6e98935c42221f22b8cae95f9bcc976d1b6ceb849d73994103fa586379bb5d29ad73b5df624f5d1ee7f5ca93a0934874ef63f5998d863776b5f923584b27c7c57d762bdc7232e27b50927109aaa844fe1043cebbae28d93cc93696240f735f9b583611e9312aa69fee91a3fabc1ec7e12c3e63661a2bd74ff5e607c13a5fc8ecc95de26aaa7b4a35d8d3e554ec63ae878c86808aee79bc1c6dcc8d1cec7fc979ee71b8386ca459b219075c1b2529d3cb9d34d72587c2215fda133bcb9ea9fc7bed1758a05377240a82dd1740e7f7d8a737b8d1ebeb36e49294f04fe0fb9c9a4f68daae73dcd49ad)))
(br 143
(br 133
(br 171
(br 140
(pk 8 23 0x31a319d62c608b75e5cd7a3794a3023c71f359047368c2d7f903c62b54ddb862737cde665f116f46f65ba0e2946329e190dd0a737cc16f3746484f58e68a9bd6e39b059b715e98e1e8640be462349e646b285597ada80372fba1be49ae2796ac5278550267b5bbdc12f501f166afe3183633d655eefec53d49e25edf89e4ee18b1851adfc3c6b966b5a093c9682b7d50095f466f0c68fdc638fed4afb7d9189bb466aa6cb6241e751d)
(br 119
(pk 0 0 0x0)
(br 101
(pk 5 18 0x3740eb2a3b7b965549e6f063bd117fa5f59698b0efd46d721a6a9f)
(br 110
(pk 8 24 0x542b19065cff51836158542ef477e0a675cd48dc451ffd5208e9553f7a51f48e6cec0fd9cdf79bb5ebcd26c7365d099f3535a65f4439a86138c9254c3ec655e93deaf0377a36cbaa9642eb04e0765b09977e32f7036de39b7a91bcb160533aaa918ae8b4ba7954b422676b3f220923acd74ccea760dba5464f03acdc6bd45db8d2cc7ad46c533a058b35a79eee86bdcd8b2ad0fa04c334da4777b9252366dba9f036dd1778b9702715c566f50a30a22e9696b30fa4f4ecff35b6c9e1173411919ae5c5b3e03de8e68f8e6a7dba1f59a46bd7cc36d698c5135e1f749eac3162d16852b9af362bc2de7ae15759d4225dd7e639733a45a18b2cf8db433bdc7fe4599044668caa911bd5715232ae6c45eef48ab2ea3598455f7a1f717f)
(pk 8 23 0x18d19d4feb90d3fe9b5e61e6c491c7356553e15744c7ac97f728d1bc51cd51bd9fe46dd1d61511189fd99f964d46af6660e6eefff18da9e27845bc09c6b46abfe1d3f9bc2b5f93e09ba61d672ee35797e07415e61135313a804d040e9366e88af335d7fe118ed2cf25dea8e7fafdfc0452fbbac57312ff5cc284ebcbb81cc9ad34436e8e6828ef111250c0bef26eb3fe98cec6c0b3e6edcb681aaf4592497b355d6c26746ecb8450c4336ccf41535561778167c9a534147172eb61dcd1affe494b869cd61636f01c434fcb934e6a8d79fb8bbaf3379fc4fabf6b94fac822ff39a416f5f8c719ed4ff57a2dd40ab37aae4b21b04632f739a114ff26b6bb2c7a751909)))))
(br 151
(pk 9 30 0x625adcd7fabed6b94e67be5bb60b6248342c66b57528dba581d8978d8fc63027feca7cd614633d2dce4ea09f5c0c77bae327cd5e6e85072cb14124f1cd625ae7551a2c82158bac69632a8a5d8e76419f7b97afe011f2a33c74bb75c4e689f964a0e6448ee83aeba7a91d98a12e241b77f8595c5a15bbcaf4e6fb809d694979d80ebd6d19d4bee8bd68d1d51b4824f72084e2a9813799c73145627db4b695e94aee13dc2816cc8611013ab1fb5c961e3fd970457ddb4b9cf50b2d8c2463f71ef08096d0fa3924bcacdb0a50f6dab23375da61c7dddb0909d5f2c9deff65b9a3db0aba7bdba04e2c8bb9269af645b9ecf9ee838fc08b1b88cabd724d25d73af24c2f2095caedabec7e9f3dedc63d73ab66fcd71b4d7c96b80b8db9ed3e0aaa1f038d009b7e495ce4b2d72af0935566c7eaf5e9cdc94f6c9dbc2dd35853a87c571b75dc40e1b)
(br 161
(pk 7 22 0x458b83bd7717b988e5e7628c5a947938441d7e31af82ee2ec664d71a3281e177f0c4093e1ef76243f6cb3f80f54739649a2bb655d090c67f07d50d8abe71d0b22e7f03dc50c1255f39ecaed798fc081468453caf1e7697ba111eb2701e64db311e8eed7f27909315e755354f5983812da7f1ce1a7aeb)
(br 166
(br 177
(pk 8 28 0x105eefd4da48eb3f06dcfe3b36d4daeeed86957d5d03b06f5b17548bd2c6fc52551ae50691955f2dd71cd6b90def536b95cfcf2eac9cd439baf465be29edc47773792a8d6f96aa2e2875ce403bf217c491d9b6af9d4afd3665d18692bf84a775ca84c6697ea3d3509ddb62434b2c3349926555e04feafeb3c9461146d4cdb627dc736f344d1ca73c1a7f528dab8979afd4b2a2ef7efdc77cb0755f51a51af5f191dce7bdc36bcf26588b79eea357c22ffc9)
(pk 8 28 0xaf85d961382e3157d964d03cda37fbbe2a363165804cb7360905fc9607f6c63208b9d4de7b715fadc740da50c64b5741baf03c1596aebf4f58baa12fcfb9dbd72bf582f0982fa582fc632dd4d6595b9011392ca3e54770a8ea5b1f519972cbe3177731cf04e15557562399d43e0875cb6f624b93dbddfc009aa872bb48ca6319f5e02b94e6bdfcafc2bcff1603057e3291c41756339bae3de734c704de73d467b01218b9ea5916aa7b7f1ff2d7e84c1b239bdad72db83292d42bf096a35dc1c92d8add896b8e87bebe0b5cfe027ab2d6e9568da36c12ba37836897343ae8abdc4e8bf9ea11a8cf65199c17920a5aa112baef1cd5a4fdcfbf24412eef2d7426813195acdd7f5aae8e68b5ff92bd0d24732094cad55659cd7b8d))
(pk 9 24 0x3d042594f925187b1f97b96e68f6349ea3743d9e3f4f7c9236b4c8b5bafe4374407f26ba5767c09d91cd579b49960e14f257168fe46d6b186a384b038e8aeb188d91fce23bdca279e8cda16f8be746c86b23322ca2775ecdd28f92d965a7fc879f920b3fc11eb2cdb15c7ba302d3c862df3d11ec0399e48ce8497a3793f9886afc122da8432922ba7d67c923b76f423b5a8dede4281931f3bda2cab93836af1ed6a9829577409cb1d08b23f9c9f2e31edb59e7a335ee9adeaa10548d0409e716eea5374c2c6a36256e50828116ac8b542c2a3aa50f9c829483e4a1e48692da8da591041d8c03f9d9664e8e7a8cdec02336058c66e4e1cc366bf06cb4fe9daba2e41057e482cfe1163f0cc116c2b99afcc6467265cf38e91c36bd8b92b5cde0f71f1)))))
(br 125
(br 151
(pk 8 33 0xef11b33c17442cd3977126aae276d2ba1b3fcdc2cd61138d5e8b24148906cf576d5f3abdd8fdda172cd7cd248b3a5b5cb7d6f2dc85e74cc7f732e497f93cd9b794a25ad282ed67f41fd435bfb68cb0bb6f29359b63f76abe0d9deb933ec9ac59a1a82ff5e610f0837ac3a36e55aeedc22bb59abfdb2f6934f81b05cd15fc20f499edf35db6b6599e6357bf51b47aa8b4b08c9e6b94cf3d44b24add5f51a3b3da4cafe17107c12cd0912b5dbacc5b4fa367b2cd18d643950eddb57c7b5eb92689f4fe6ee31d9b7f85c8498cb52dcd0e509c825bd677abc2dd7c9ff72e7fc6866ea32ed18f5c97172986cafe10ffaf64e46309d266ad93d4634983c2ec7f967b413e69f129b9cd1d)
(br 166
(pk 9 28 0x41147040e3dc1dfc95fb5d1dcf6379acfe0e259a9de4af75b85c6b8578d2c66f07390a896e6d7c0f3327578dd05460e7f71d75fa7b57f2cd77e358895d538267b899c1e25a8c94f6da7a8d6e3a9bc8dcfe15256bafcc95e7b9bc7a6d0d734656b8f6ef3f92afd6851fbbd9477afd4ce5e92c1ea6b957e6f02f546923726e2cb251b987ac74c9c5aaea8c71cde72af2bcee51fbaf45aa7260e6b7b3bc2e3c838aafc171e641679ead100ef739adaed21a5ef3d5e557c2e4d5fdc95f61a985d963783c73c2a5abd0b9cd713d8f60bc8b5282ebdbf6182a259bd0495463beeb99f2aec82757d466ae33df686e8b358741e68a8de428a8edd05ce9cf9f67a135a426c63b831c1d7da3b5e473aef304f5f17fdbb2147b2b2a9a5d3fadee07682b70ea516839da1d6c92e6d31ebcd883da62cb66c1b6281d6e1d36f19ee6bb7bd365fa8d14492acacdaf42712d04cf518d913db81eba07764dad62e66cf60399e6eedb4b2c81bafa36d906eb1b4747257e7c268ead76dcacd)
(pk 9 33 0x5ccb735b219e6b7a2593c72c9c77dd85962b83abd12e84cda7e4c61631776b4baa1de73412d9a10aeb0571de300f5f04d7b5c03dedb9540eb715cfe146f3b2fdcfe2bd55b80775f076ad727d66b08c9177314250def9daecb5b9fc4b6104b68d961a16f3de32e46d6b29f76b65878d9861cd3dc1dae621daff9d513bcfe9f30ce42e7abb4d993378e6e1075b788c78fc5939b722363ab40900dd2fe761dcd0ab98391b5ac60ab68e6e1718d72776813267ab5d967f3137991576425a8ddad71bb9a155c96d5c6d0d056a864a30cf93f8ee2baff0d427a8647a13acd6aacf30ccc6e3c9bd4c1dd128eae36a99bc57248961ebf3d4cf1989c3f8abdb64ef6b80e3a61acd166f68f6afbc8e68782709ac6382b435737880f8fce2159f18c0759eafb0e5bd1b9a39be41b8a8d9460e7f391903a1e55d4c1cc4544bcf9abb633d12cd27c3ab45aef29e3f1eef4aeb6996ae83f08e687764075ef1f71125)))
(br 127
(br 151
(pk 8 33 0x53cb1fd9684d2e32dd18dea59cce3b75963b8ca4f0838ae618207be61a3092d56e413e5a8c575579584db24bc8c9668365c83844ddae7ccef7bb14e688b37077ace1173fc2363f3a81c4e12dae0903acd116b38b4c376729f104fba0cf8caac232e6b8b4b04bfc6ec6da5e9ee7345d66dd26b141b1dc7cf2cb6b99eed1916c662b91dd0afc3cadc1c94b34cf0f30d1da4c5cf2a30d0bbe63e3f9b83e771286c59a09b312cff6d41d626894b344a4b6d0f8cec8f99e45cb2fd5acea0925025ac7c258d9f07ce3545ed566d16d70d2ca7dac963706d8a551b966b4b66cda0e82930dc4b6cb37c61b834b087b9a1a9bb15261f4faf032b9ac2b35cb74ce579a5aca1e6a3628b632a176dcd4267f0f06c573d59b0939)
(pk 9 39 0xf7089aedd4ba982a85938c759508d04c4ce67a4cd7aecd9cbc91ffdcd165a9ea4125843aafe6b12dd4119f01d3c57d3fd05ecc6e6b3c9bd8a79ff0718e71d666785d7e66fdcaf437e98b3e7a96f4639ad4541b98dee22b343fcf9aeedadc0ed6dd2cd08d327abd464a3c8b8c90d5e676b73a0abd71a8c95cd6d3598ce68175fb20a89f15176c95e2259a0ad99ae59adafd116350735db55ffefd256cd33d49fc44b966bddb546fd3e6aa28dc9546e4f105cd21af58fdc43215b55f03e11542ea60add63f3d70d46c9d968ecbb9cd1c8c8a6bf6435442e1e3ceb55dd59a4cc4a8b51276558905acd072acf8ae03eb80faf4f85c57f5c72c359eb166f18c8172cd07578295132fd63b712bc836c9c0f0bb5cf503b624cf7f82cd76eb3459bee252cd9f4cfc2be1eb259b846199ecbaa392afba4c59a9e03d7b8c64eac2c890cfd87a7d2ec57e964e685e2cee4f86487eb1ad91f0cfaa39a063d7d46d7039c5668feb2a8c75963f07d5f3e0b2dcb711f718f8c07322cd7aaccafc21e57b592c9fcd825a7b55cb641ada3709))
(br 119
(br 140
(pk 7 24 0x7b80eed7acd0a67ed166bdf6e3dc761a0cc2b1835fc9273791fd1caf053f98d2e7ccf702b9325186e9c190b843d94fac4b01238eb2750b89cde6a81d6b792497e669c4b0150836675a4584b734240a9431cb35bced338e6a39de8b192537836c27faf8da16c7e0117)
(pk 9 36 0x74790aa16eaf3a8a3653cb9240674e2bf997e89cf025ec0499b73cb792fc6a11eeafac7b1f4044cbbf334e31c7babc2629cdee350ebbf60d99c79599a9e48137f3237c9b0eaa9cfd66b5f4facdee341359538ec9d26c3e8c731dca0eb8c77595219c764e31e2ca37b5b8ed08ce79a91d6fade56686579adcda74566b8c3ace146678e9fc877e43946f623bd1f2c9abf653b39668362dbaff8edd63294b70c87d3531252cd3fb0afdba82496013c5ff9ec22e742fb8cf0a709257f9c715d85efe4c98ce558aa9fc1d7b2cd06c7c637b845ba8e9669b422148e0d824fe670b2a96682ce7be68ca1304a987c578fdbe6939e59a0974459a7b4b9bfb75aaf2608815aaf8113a9280a4c4b5b8fc9363f3bf36e257d8494ef09d8fdfee68b37a5723dc3e4d23bf99c15e50135849ebaf98ffce60b3546d54a24c3689fd16f7369aedce91381b09ce7e591c7fbca930e84fac149aa339e07603f344a3eb34e27481c26121b9a0faabd8977ba4cfed67b76acac384eb3459a8e3d87de54625a4c6302d4ffabad17))
(br 109
(br 140
(pk 7 27 0x118cc2e3e6a37599aee6dd4ab2ab94b20a370d15ce6cb01a123f6e1761bb5045b50c58098b2761e2da841435da8247025ab9a1ebafc44bb5328c5161aed021ae67a09648ee32e09b776874e6b342cd16da9cd509547c1facd70485a09351f1dc6e1723a0bb5961a465aa756bf25b88db15abd92c1f12cbbb2715c6eeb714260b19b143516d4e6bf6bbca841e4afe6f)
(br 115
(pk 8 29 0xf8f6d6c505acd7bbaa27f498fffb362dc7eed16d427b8e96fe507c4e6b5351b0e09fef287c3a2a5b954b60a464b5725c3cfd629641ef24a8b63f734d68e1e56ffb144b2bee683c276f1b47fd67be20f2d10aff8fedf2ea33d4b07b9a0fbd947570a3c4689bd28b566eb87e9251b554366d26d608f0c5ae2434d16d9873e57f63cadc5518b4b35effc27750737fc927fd4526a6b36b79255a3dbf6ab9e2d128fbe607bffaa2cde3eeab8558fc1ed68b2cacc082735dfe3ec7e73cb2750e9cde9)
(br 110
(pk 9 29 0x2bccf6b769fc9239088d72e113beaa1339ffe08e29641f5cd1b8e8ff9cd39e4ab711f1f84e84c6ad048f24ed66a1322db55eb304fae45f69644beb0d0fa6b0daf166e2ffad073adfe6d09cceaddae3759b9a458e868bb5fab74127356fadae1362e573414e4b2cd875661adf4e0ed3d5aaf8ca1a5ae7f39ffe23adc94daf28d66c1237f9a5381da7116e8a19258bfe4d2b46ef9b368b46835ea7f598ddf30ff4f862bdcde92a9ac4e7f3588accaf5ac5a66e86b5f1034e6ba372aca9ea3745aa811cdbd0758fd5f35ffa2d666799d1aebc342209432fde4afd1b9a2d53eb93bf706837157ab345db8b4225eb5afeaa9bd4af94efe7af13581152dcf52cd24965862dc34abf16e2943e8b5cd5ca5be58ae35ca3b7f34e5be3f35c2c5beb851fc4ae90139b17fe57c5dc258aa71d1f)
(br 105
(br 166
(pk 9 25 0x97dd598a78baf2c9b4e78ea0f3a75b91f59478a6ebe67b888dcf776f28f74da7b8b08b14b2d6fd6b9cf239f3316a9bc967baa91c6e7baab44de9a25d7ef713854547dd4edd2cbd4394dfe479f713496a7369bc68de1ea1316ca961a733a88e6f13eb39fc13115f16ab2608c962ca92ccfb704e3d7699e930b10992d4ddc827096d4666d82762b729b6f629ac4474c384dbd95e02e0a9da284cbf679a8277f49d1acd074ed2dd8bb69359a4bee835bd662dd4eb35baf759f3f29f5cb249b25a13059c879dd971d496110a8e497c5076e4258258eade2c17fa33cf7a741796f0d2aeb8a312c764c7ee2f6851557e6a730fa3d1cef21a393fe5989668f814de2582d6e36afd99e1f23b5c3547ce965e5cd0965ceb35bb56ed11878b4302d04c722dcd25e1302cb34deaa1ad75e1c9cd1d2ca8fa5)
(pk 8 28 0x111cbd4872e9d82d0467e5cfcf316058f8314736a8d72dd49b4982c28dca23151da85444486b937a4db1fadfcb2c163773f51bfa131ae3e4ecf576a8e9d1b7f649049fc467b8e9e437924db19add36d38d13159aa3d60cb1f970bce8c7e1bee9da8d26e681f28ac86a6f49e5bd809fc8467f04874e6adce639378892c19a59a1164e49eeb5cde4264b3d9976f5707b626f67d14b7453b2ee1d2cd38d7e4ddfddd5705a8ce68965b0d70a512fd4f6d6490292c727bd5c453b2cacd7342553fa5))
(pk 6 24 0x53809fddb3c728933c635526d7b936dfdacd253e6093fff51b4121a7cde492a77f92eb37a4d6d42a2cde2113d9cd)))))
(br 151
(pk 9 32 0x3081f5bd555c5b50bf5256159a09b6eef9ae3599acd694e459a3a39e0d8747d63f410160ee1b68b087d961f4e784e1dfb43ad759a7b63f41b939a237555765a5cda41e670573aa7d3db3676dcbe6b08e7b2ccee6b8d663963ff746dad6e79cb1c9cc73dc7194eaa315dda03ebb4b0af557ec7e273fbff2512871fc838109a0f510e4f407f70e474f60bbe18bb9eaa20389dc759eaaf82cf62ee04726b57f5d7e477ee3dbf8747cb34a4c04361960ef7409afc0466b75189e081a50260ea88aebf7badc1e756b8291b4a0d8f70b1879d62cfd8c7a3e717f7bb8c7260b04f8fd841c3af75c836397cc73ab304dc8c1f7cc91278e0dbbc3943cc5dc4ebcd045b1252e6bbffcd3237652364b718d17f996593da13e306c7b258b292038104e3f725c87d6571c7e0f9e5fcc67516d04abd379554ffc5d63c8f84e0b39b2d67eed267546ab8c6d5aec57f9ec04d75449c2e2e69ae072cd1d6d)
(br 161
(pk 7 19 0x23605b10c9b5ffacce7bd52ddea46a58e9fdfa3bad3d94673f1434b094754a36d2786332c7eabac077f7107a18fe13b5d7d2621928c82a5dc75c04e54c2f7624a492dc3c0bff0da255b2ef2acfc488f40ecb2d6c6253318e2b2cd70ff251bdc95a95fc31ac975c1c0b933facd)
(br 166
(pk 9 29 0x126c0d2ab26d66992cb166d44f992e7a7be966b4d096f69e6933cb3579a07752c8cadc2cdf78da8c03ba82c09cf166c11fb8a9a03b9a1b459a1b249f397598ea047b28adcf7071ecce9a0fae6dc9e4c4ab966ade0afd460733cec33e5d7e7a98d4675d6b40d80b3bd669cf24acc9a4bc6c838a3d75d46aa591de0e01e0b9ab4ed39bac7364ff51da722534da6326687d7e80adc9db3a19d97779cf166dc8cec6caae6b44d7262cd512f7d316555ae32b3166b5b681f3606c59baebe5f966bb54dfdc4d406c63b30977204bbb2dae07078059c8de28638df1208cfbb8040381cda8e4c1180853d9cd097ef28d9b04659a3605facb51add72b345b86d732e2cdf7eb3ddca8b19e567adfab2a8629eb35f6bf904b3d6f98b946eccf6936298ae39477ef246dbc1e86cb2935333b1566a5cf416bf31196b9cf257964ea33524accef62a36511cd25c973b134ed6b967dff41d3149bda2cd9325efdba877acd166b1810f5ea7bce6adce798d66cb33d4643d64b92ef57f5a7276875ae30fcc106399eeafe794d3b4b9a2d06cce1d6b6a59afdea357b1fc7b5b4639fc1022a0e5135669fdfaaa9cd37)
(pk 8 31 0x196afbcef739e3f6a989fd9b596dc7ab3463e71ef4b39e2cd1d00f68c80423c6fce9353610711b6db3236477cc7f6b77b23ad3ca51ccc67b00e6d167f79e08055a4730a52ca999cfeb359a65e6ccdbe787012cfe2759a4fe5c8e3325abb563f4eced20b6897727e8dbe7096b5575c9bfde3793cf725a1802da6e236041ee31af9d8ff88afbce0eba9ea5a67bb48e813fd0d8a6b34635323b899e973aaff37ac8db0c7b1b814ecabfa7bbe60dacd7e1edab6b883dadcd)))))))))
(br 165
(pk 8 27 0x12f63a632399b09a049e63243473a4d8728e2348be313abe43ac022a66fdc166357d160b6b91df60931874afa723caeb71f6d5c97b392b4c82104b5cd40821325e8135caf4e39c975a18cb8691e9cd966a919b47715dae0deb0847b32d736acdc44b05ee9ba2d06d4e47d519b5ae4da420264cec2ec99e7a822d88672c27058c6be1d06e4e24d0a137b5f9bcb40d2d06e9dd15080424f446e3484a723b0a8d93a84072f58ce94d6012d7133b166c3f67d9928b65a46719ce25b27378523d4e4946d661aa1034844b32479db93b3da778f73e76c1068f83c5d)
(br 133
(br 151
(br 125
(pk 8 35 0x39ac5249272542673245661132f8a5c9ae8eb18decaf4cd0bebee8b0b732fec55787d9b659f34ba1329fb245c55dbd3a9ce84a09b6b3342bdad2e64a9bb6cb3bedcda5aecfdb335c4c61f735161ec389b72659deb232d04c61f628f5ae4d245c6dd5d5fb771b4365767d1b3081251bc9ad0ed5efe6586ddda45d50828f5db5fd42393519ff8131e3b4dba3f2ccb0481dacc3ecda2c93b8e0ceb752bfdc1ceb5923cf7b7b92de7c6865dbeb3a9bba3d1b71d9032120236d04ae559a996759d52747f9069d97bb368b5c9ed3e39a0ecf52b8a68dd78a60f31ae4cf7452f5e2573c5bd639b1e7cc1b3de3f)
(br 192
(pk 0 0 0x0)
(br 119
(pk 4 12 0x1fd282b5accdb76c72a36ba849395469)
(br 110
(br 160
(pk 7 22 0x14dcd071cd6d828b3a9cc0ed558aa102391ea7c93bdcfe3c9cd57c16a37f823f7824f888bdab9b76cc4838175cdd8b1c812047a1ee3fb70ef01696dd18d93054d230177444ea3d314171f8e4c55bc58227340409c51cebcb0c61554f297628498b230124697dd02684b33b093b9ad657e2b74c5972c95e861132c2d66c7f5d)
(pk 9 30 0xa3ad2eb28c6144c7ac445b5dde51af5c09cd35c7c297b666b4a35c92c7e7db9ae8a8c6d4359c766ba9a46e7807ef7c9f6a7af09806bcb2f70224a8ec5d3e6cb029e1ae141c0b5ecb1ddbaf72ccec5b9cd3bcfb1940ec649e0b4ec7a0e3965f6dc4369048d7d6cb6d4269d964e35ee694eea39a95ef3e172854260915cea4cd377008fabe59f239b5ef727f2cef1cd9da4e4f8d751dbb2d2305b1fa093c1d9b59bdcb249eba53bd48f15dc5ee8ed6f8a6597b3e2ef1d9b63939abe3d1987d7bbcaaf3d5e4154ec7e7d90f74b24f634ec32f77cf6d8ae20157a9dc7595f5d8b0076b8bd53b9ada738e6cecafaecf80f4219a57115eae9b4a096423baf76124eef27b1fb36fe28edc34a85e41ff2d43ee1a4e3aee4a28d4e13acf72b82cde8ae0753f73bd271075b69233a317ba5952319d8b9d81265c5a8cfb31a7604a72cb3b6b530aea3c54f1ac278d5))
(pk 8 24 0x208515961c9b54bd4b954aeb9a7abedde550ab33dc24bd32a36b9015f78fc3be9f187342aad780e1cf374d176c2b51cb9cd7d924ef3fe855e4d24e84eacec3eea9e5ff3b3bd16737598fc2c6584a8415a597adae30200a5c866d08e58e682839273deaa85ae8b1a9f1ef6fee9d90d3e734f535bfb4b30b5e5c1053584b9d0b2da04cb1a25392aabe0a7aae51c965db7bd78342d849e9842c1a4339869195ee7f76daf1f984cb7f26abc348e54209ae9d5ae3447346dba6d45bb6b7027dae53f9fe1b7fd4c0aba0912db9fe22010a731cc1139dff2cdd3990deeeda8d3e1648d1632ce7b721d44826d5775cff0ea2df935bf68235a8824a3b72ad7c167f1a8ad2301609767604eaacb039b35c69f8e4ed0c8b77a1339b122dabe0b2533cf4f2aee3f0763)))))
(br 127
(br 125
(pk 9 27 0x154e88ffbb0905bcf9b8c1b27acd729f0882ec8dd15ca7c1b252fc45c66f2987964249a50812076599269174949a59459d5fe568936dfc6f10bfc09071abfb2e987354cc9fca8a7b8af4c67bbb69e409d63e8b7bd27b15fefd19a6b793ea6b258895f18b5e7347c73cde0e12f15eb144b2784d513d4f365f80f56fab91969398de5269656e110fcf8d208590faca737dd7ec20f57c61cda542c5828fff7e8b2db54c618b54c71eb35f86908cdeaf929eac27be0a8cfe6407bea7c34c93a8b81e7136e11ae41e49629884a7c2b3a9775f9ea8f1f03ebfd6b3379d4c8e69f50cd45ae59b4f9c6af91440ebe9e78c070f65a4e6ee172b8b7530b965ef857d66cc35eb9325db1c8360f4f98dde07347c222eacce79642699d4ef5eae42f8fc0c87ebd46329bc1b7111257f8fb17413f9b482efd7)
(pk 9 28 0xf71a583965ad8fd8424048d39a312ccec94ef18e4d579b4a14932702597e5664ef7416d2d8fe09cc8441793f90abc8ebd056e9cd9e04a0b782321f2c137ae57ac5aad90d696d631c9a6780e223643542c59da382a7c7bc1af0f79dc14f8299eed8e5a5abc1d8cbfe23b0961344db45aa823463562025ac118e0567accf74f26db8a6ff8220bfc94848286140741d6d9e304304ffdd4f9cd0598845fa73d712e8242b337a4e76d1dabea348dc5666f7b9273fa09052ebf579f61f038efcb39a5512087f146fe3547b9fcf5aab35f9667caf0b277ae4f95e94ea82c4b1473b2c241904db9fc4419791f2bb1f87865b6e113cf747012fffdd7f047bbfe0d19971e3de09cd32b24bb6d531942fd19109d43ed7c9ad2c8b18af7d3824d51838fe3ddfde0935a5abe1a860b01f5d7d055f782da43716b98cc90d2382c3e9367c4f1e4b2c49eb5494231a3463bfba2c16b36b8f94565696e37eb36493e6b3459ea25a8cdabeabe0b3f90c3e8364ad72681ee4af8de62bfd53e61199291a2d84a30d82c4b6b80f3ee35facd655f4861e3fe3f17))
(br 119
(br 140
(pk 8 20 0xcb1bc639d90c7ae51b23dec03c4febd12c575b84b1f91c0add46dc405ee8b624ddcef6b426cb1ff0a4e368842cd6c4994263bd8c022e196f06e971e4796cc495c5eeeb5d18d664fe63955c5a865cb98e467b1b7dc04e6853597f0985d3418dcd71268449f37bacc84da84cab16119bc7449cddd64d378467501471cd0546c938174b5c9a5dcabd378361a79d631c260de22b8c68f5f4e0e8643aedeeabfae10aa8f61d6bc9)
(pk 8 31 0x50eb2d1b02b2e9815b47786c4347711b40d38210d71328d846b716d4247beabe61d71b54eb929dedfc4b6b196a33546d42e20fb8f95b91c4b17610686c2173d16afb5d508736dd2debc2118c28483ad747afaaf5e91dba6e84b5b89ec1a3e94b77f889272f52ee74d43eedacc3a217f04b68e5870d7d69397e5ef46dc5b3fe84bd4a5edf4098f37acc69ad7a6b5eafa217f61dfafb06c58fbf28225746c1cc3ed7f22892875db735e565a133ece7a36618b7ef11b5d48b7cc090db362bee6b18128f253698d966f61067cacabd3697e9b596938af15d4d9673c656132738857d12c5166c3b5406826ca2897bc58746c4354de5e92e128d8fa8a2a361df6e33bc0da693b361d7efb8cbd635f0ffdc8122bbd83eaa1d3a9ec5c63c7fc9))
(br 125
(pk 6 35 0x1fe0eb3195f8c751b09ec630f8caf373ae27ebdd7cafdc95f0fd70faf28f69a0d8ee213a9927cd545d16cdafa8f19abc226a49dee5a09)
(br 195
(pk 7 27 0x9f6173a14db67d4f4c862125190868c3ead10f893f23d7351aac989be93e8dc13fc3c51c098c632410f5f4d4b2da12ebb9ecb1dc7c3493fee16d39f60d9cf1937b093dfa6d07be66bdc8ef1aacd5142318feb95f6f324b2be9a91b82aaf70d2f62eaf24e116b)
(br 115
(br 171
(br 158
(pk 6 16 0x1fa8e5acfc33eee625d45116a6a04c334619119e4b606f9e26f18484238b1977efd1941b03969dd660f)
(br 140
(pk 8 21 0x25cc5737e846f21086e1d6546c6303a09fa6d28dfbe6c9202e25b4cd839ae71efdf78b25ecc0a4781642c5519cdf7028d2056d59817365f9b5667724a9b289c4f2e3ee8d9e5642cfb8798b63492b3537ef11ef70a055a1d65b7979ae7e7187e3c5b0ac3cfc9cc854d9ea6f3a8ae31e5843465f9a9ed46b5666410c1610d5bb1546320b20b14702cc4f2273a8d72c0e7a8c7dcde46c748e152cf1f8c6663b13b0bae0f)
(pk 9 25 0x1a0de3551cb3607197e9d40b727cdca9b603fe36c153c671e31a6d1b3989e28b51bc3c8f09782b42bf4fdcb0a372aa0702a3827e6c84c6b2368b4daaacd92f720d93c2a180a428d817dc7c5dc3c9731c8df10b2477f82d84b2b25674c430ab92d2ca434d1a2c885166f55717f83dcd13cc20b2d269b484077fbab51b41423c842d8cdeaa047b909cd2781a485d4fd3e66d8b5c8434c1ee202dcb0adc63952ce6b789e7545934b4148f975c8df79da40302631c8e320f7e869cd5f87f5fc83ab1f93686b8bddcb2410f063ebdbb167c45cb9b482bf39ae497437bc6648c9a61c6992435ff1acd8814f71d89ad41b3e6d8649665d3e495f859ee3e7347905838361ab70fa7f5c434ecf31e8dbfb6b9cd7bbfd9b3e6b92d3206cd71a6bad25d3d1c3449a9366ac6a99b414f815b5aeaa043690a6d7e97e056d1a052d8b2fd65b18da709fedb1685b5c0b6bcf8c664d4840a19d70fa3)))
(pk 8 27 0x2fa044327d6e4fb9a7b2768612e091c2a4ab54e36bfd7794b20f37b2c5a20b3e76b366c283a5a31a7f5deecb022d7cffcf24b828ef02c51dd34e6d51ecda46df30b1b78b1f87a21d3fd1c737afcf55b928d1b4ff1358c0ec276963b9cd794b2237eec53bdb48c7ae3ab7b2c8dafc2c4d1a49db6abf04471ac7efd211467b36c15c49dc17e63b8e58a6acb3f562f73e6aa0e1abf0d2211f1bcc5ae4f13509b5c843e89af99efc4e682c071f07f1fbf434354266d5f9bcb2470ac5b09e09cd058693d699))
(br 103
(br 171
(br 140
(br 172
(pk 8 20 0x3219e249732f8c6eb24c4b9b19896dc7e334809b5f34e6ddd8946513dc2509b1194517bb7464ddd5ec27732f4b0ee32de4b8c6e6c49bb9ae132bdb4de23009a5b7b74163b9643e08e5ce69aaffc8b231b12d72ee304875729bcbfcb4f312f708c9f87dea33a3258fcd49b872fe76a6cdb5b74796eb1379447319a8d877933a775a2e78cc3f91cddd3a9651ba2235946fc57bcdd5124f6cd1face86b4b62f2a0153e271bd90857014108d655ca8c51613996c37e2b2dd12e565eb67ed461f0f)
(pk 9 25 0x2f75874c962c533c15d6d2ce8cb8465934b49d84c2f5016a0ffb810e24c48e3bf96298949d161519617be58122135f4406133dc623a1923e59ea06f12357b0665d09eb35a68678a034637759ecb97448509836c5535a3dc6a736ca9092745bcac7e1a7bb772c80ec0d9c92762a2ee512fe56539a153dad0e7164dd75e18885aa78dd2d0ad19aff404f22326a9eb83e07f5e8c3c733127825eee308c1ed7b7127716f187b2ab3551b49e730919459b06e13d78907deaf735ce6c64b967ad69a59643e9f35792f967abdcc7c6556f29abd967abdcb4deaabdb92bcdae26b06d69cd5371af43bba07463af972d6ee5507396cea81337b8934e6b987c3af757c59ac93b1f8a866476b3164c6da65cd7e8b157998a9ef287abccbb7abc3c631b4120dc260f578e6a78b5bbac3539b891f375bbbdcaa3a6e8da0fc4836938c46d49f2c45f927addea39aa874165a4bb1b15ba51233219dc1))
(br 110
(pk 8 32 0x9380acc127ccc66e80b799b39ac26f0d965459fdc50e6c5ad0ae9e369befa17720df873c7a2fa2025edf4ffc27300a7eb25c49db584c6090fcec39dfaacce690cd38a9f1ea7600986904bde8c18ccbbd5336939a222f7581d270dd11d2dbc83fe64a46738e6ac8c69387d37731b755167ecded73a96b296e51476f79b4888e6d323b07488da3d2c82c1263c7e2ccecd61119ba28ec939bcf9965960459b31cdf28e8bf5ef71af3d6021126ee31dfb599665c078b25fdc1774d204d79d82c7720b792718dcd31fe9659af00b36ebb2d4ff436dfa7ef4821b35a66856f7037ba6baf25e768f5f4c4e3f15c0d99a2c7c49d2e2475d50afaa1aaaca147de31b765c836608d337565687a2ba3d7d5e80b5a7f9)
(pk 8 27 0x25c210a8c8367368c64c58e78a7b2099afa7ba4e3a32edd08922512c986994c7b59e30cfa6dbc1a6d4f38c28bddc98a6d13c842add9d8592cdbee5ee1ce6b10dcbdeda432ccb38732555ae9b466d5f5726bad79acd8fc2a437b9bb8cd66cc64b8557d61cc622358886c3265d6659dd375664d6bb9a2cb5d8fc7a4d578c592758b35c36cbacd7dd6f72c95c5545a1320a7db4b32ebe9aaf361c15d172e27d7bb8fabde2e9aaf3595558dee0d9d1215ccec36cecb2b9a4361d16b34f25c6ee7d8b0378fc422192e57ebb369106dfef7873c58544263d6592796526d9d30a61215b9d4ca89f56a5889cd279bc24466b9d066b78865cafe35f5ee31b68deb24bafb664bc5848a3b59eb13eb8cb2737746f9)))
(pk 8 23 0x844b7e3e382a9facc86320f6281d8e68882d6b89ec9d82c08ff9d9942d21146e6a0c76084268432b3dba0f613107a6783af4bba84c4fb109c1c24716a4eb33993b1bfe4b096b324e3267b27276c6329bd84f69e0483da5bf376c165dcc42b5992d9549cf519319f67b195476e01c079d8367ad36fcc7c4f8f2bf1f5bd79ea5a1d0925f95024e6a4e76c693795e05c4f6410b61f38da57))
(pk 0 0 0x0))))))))
(br 119
(br 146
(pk 8 26 0x734da4bb3a375c82c2b1219020d816ce53b1ced9b76afebc2b12cb075b4338fd5f724240afb12f5ebf3699ccbb912dac06a92431a7358163f39bd8934231b5b0cc4dacb0592763fc20553a2d84046e734da2e39265fc3f1f2d72cdb1f993f825ee6739a173d8d13b093ed85ac4d57d399dfd9ec927f5a0dcc86836a944bcb0b0cd55f3fb585cde940a7353846f26fd711f4ea1257b9f63273416095e65e614f6cd8f75e3d9b8dffd9fdaeafaa9af1)
(pk 9 27 0x1ee1a8e83a6afb39ab749d558931fbafc49c2c50b5afb2d3b093bd8fd840d024ae3d3112c09328e6bfb2c16c7e77bde18aa32ebc6bdf689389381319a8503b6ae1bdfb8b8f602628135ca329d41b39a3d3b70f58fe6745b5afd66f26f7685d6972da3105c04b5ba2bbdeb96639a47744ed1997af2d1cdf7046da4e66f11c23bd9b9ad6a46d2c7be32bc8f723d8ebdf74161aeb6d16e3f0af625a8e3123b39bbeed737ba204af6e8dde46432c48dcfe6eef73698e0be2518758c679fcc7e0e5af326b7b0ce2464ad31f8e8664d8f416f7750dc4bebdd0e6dd5e9bc33e46249cde67232caa6b58672ddabcc6a6f5e1ce75e21b8586eeb971baccdeb4042847371b788b81b6593bd60ca9c65c3df1730ce58e6d943333a6aa24995b9079a059719337bc33b9bd6225f5a483d713335074b651e5b38e7e0bcb9b572d6c4463df2d8908caf6b61c63c4cb67058518b185e461902b182573e46ee32313ac14c926bdddfd815bbf146c9224dcb7c7d39542ecdb0e8dabd72ed3bd8fc35acdbc9))
(br 102
(pk 0 0 0x0)
(br 181
(pk 2 1 0x31fad)
(br 81
(pk 4 7 0xc7fda4fdb9ac6accda6f35)
(br 183
(pk 1 0 0xb7)
(br 93
(pk 8 27 0x3ca0ee18c7ee3335ee53b3e6411a3fe3f30f5b2c1ab231235a90428fdd75a35f0c1c730b05d9f1edc4e235867cc33f08842c17e8f9ee23eb8dd86fd20eb30fca7be5b1fabe508382dd41fb023f9a43f65146c34924702b8e6cf2e20bef309e60bf80a1b85bc37b0c4e678ee47536737125a31e5dc51b459ec23dbc4e34c4bfa98e61647b5b702966e47518be4282f5c2139ae3055ba36e25be6cba050843afcc51595fa8b3782dca362e83789bd382cc7cbb8b5cbb96ec7e1d5f94c7d1e39ade5ddee0b35851b966e2d71b044b4f8791e2eb89655f078117)
(br 167
(pk 8 24 0xf81c5c0551c361dace687ca69761d8d660fcecd61e6f76af437d5e22ba2c7b02373e73e0fe135d3818c5f923e05d256a5c637db369f1cc712563f2e312cba7ce6b335651b90842de250d82e5a65d11bd9b5f87895ec17b95ec10a79733acd8c216f3770fa0d957889b72fd3d80b0c28bf555bb0a9c0e05bb53fee4771173dc8f864fbd83e1e2dc42273d4bbb0dbc097ef17059cd0d232991b808d)
(br 179
(pk 9 26 0x69c4147f4d3799c7113afc5b598471758ffdeb31a67874053a84677ae42ade070e8b7541ac7ac6f6743bb899eb961c0b477b8ba67516e6d383414c625bedc905910989f5899d0b2e2e9ee9c9a4e7ad0c5593e6153b46c34a04cb32531416c6b48ef1273d862d61d630d16e3e4c41c1a2c85bf8c662d5e4834ee3e0d9650264b82e185dc51bd346f67835f3696cb377358387497f72cc2cf74e6339e7db925b9b2a8ee0b2d9f31f80f975fa2d8717417599e6a2c82d992ef98751b553ed3eaf9cf3719e6baa5382dd38d3d9cdb92e5f633c732cb79ece6ad169729a46ff7369725f30f7ef7f0ea7f1ffcdf858166d26f3eca2553dc1b06ad3f8cebedc6fc7788e1d85a1416119fd424bd53daca734ce2d8b2645125a30b2779f306dac3354e3339b925ac9164dfefc20e7875835f78614fefd673461f78d195557c52dee0d9decd99d2abecfee494eb266cea7f0b632761ed8d6cf91b13fc46942b41afd4ba7b39a0df2b8cb2e781356469ef08dec7f4e8d8755f372117)
(pk 9 30 0x1ee1640df2c39777119289f739a7b0670ab29b4b15c5e5f739ac9134b4cc0d944369c2160ceae1b8c6f1e424a7f07acc66defb2a7b33a798da3b4b835648ff7763f32464db99647995b91cfe3cb2c3e42b706adf5b5085cc1775b1fb11acc8b63b9ccc5ef0f33f874d65d23badf8c60135df98bcbe46ef771ad36a88d4ba79fd19a336c434b22301a66565cce85d0d713735bf8b37efd63f46ccdb189a06cc175a8ccfeb4d6630f3580ab971202711b7b343c62e2b21c9cc3970972bb49ea0277805d40ffdbf35964139b9903632b09b662e267e580ac9595ef66d1b0139ab63c3cc1a8ede046c7e288364d2d0cd1658c65172e37702fbcb4511931908b2e685133bd91b37810a2071dcf631dfba8ea10857cc1e0586f123787ef4e658b469dc5b198dc0133bba842339e0a632a5b1261757ea0ccbd19ef8663fe3211bf59863a734aa04946f7fc9c2d47174b2cb1dc1e4a370742e7c5d5f))))))))))))))),
(br 165
(br 114
(br 137
(br 111
(br 139
(br 173
(br 97
(pk 8 24 0x16ebfc2773d46539415955d5e8a45411a3edee55f4c3d8e2dd4d3cbf8f5e8dda9cea3cd2ce7121b6bf1a018b8ca638b77f8bb3c1aa88cfb7332dd057d58e9406c6d78f55b8cd0e351a29e37e12dccd7efe3158ec354a32aff9bad4aea51febc45150cefabd47cecbe8d53c245bd309c8771904127f578e579df888fe3f867655bafcb2a8c56455e9e67653edf4cf3b97ea9604e06b7c486a15d94febe8e893f9aafa3308988ca76890f30effa54bf243bfdb609fce7909a70b953d23f26f2687fb7cfa3319e8fc264988536898bce1e61caa6c65b75184f4e37a1c9447e159d8e53ff00dfe9d99e3e3ae5c587578540ec22bd59c10cff213df)
(pk 9 34 0x279bdfe633d4efc9b9d21ba297089357a3be9ec3af486f6e2dd1ea77d26d2d7e160766d84a4866e19ebc2aa95e79d9c22631b8d10cf68fd26ddf2926168f7fba249352964e970e5ea37bdb9d26b8aa869278abd31aba4323f059596e430ab12beaf4954eff1998b36050face636eaa94fbe70d9d8f2d33d99c8652c247e97054893be9d89c21f940a343df3485ce88061881a5cde7f55177ab898c2792e6d2240e66e3c4303fbf5d05d4f263d464b8c6e67aaaca2e6a3cc0ba44e28f53e69cdde8f50a8b5177fa9c9b4d5e59473548dcac1748938d669703b488e72989a6e6fef88d9b8a7a89bf3772ae95dc529f89737b4fa5b9fdb7a8486be82e66e2cdbfd2e935ebd8a67233f089a2e1a140ab979f7408a1c11316244d4a0601b508ffc90c1eddb289e4b9f4dd05d4b182e37624168f332bc2e6307b123705ff8b94579cd50ed7281d8397134e1cafde1017a6724a438cc0e3d71262a15749ac2dfe5fd2dcdad2c22f9a4912bd6e98d728d927e73d8678e53718c6ef9a4cf05af3572649efd12977eaa8f6aea4ca7d1729d9e1bc6cf3fb82ea53b3186f54357a24485d0c0b47e258239139e51ba3cc94baaaf4875e1b))
(br 103
(pk 9 26 0x18859abcb74c64f3d406678df4205db8236f87ff2254603790ac0f6f5f99b88070e1bf8a7c1054ff18e6db75e45b195bdd4058e70df43c8cd36b78d5ff1e2d735f4f2dbb0e7a5ba08e85a7f8be1c8a0b54473b72a21e2ddce3c6f916bd54ff08a66b7356f0f63c8346e3847fc7a09bde56f4237df52243b0742eb72081d9abdc89696627f48f6ead05d897a796fa46dd0583b46a10a33b16df4b36ab7169e8171e6637afa19dbdc9729e27f14a0ce0b51947733ce62703c2c8a3950ae54c2a41198e4c5bc9ddf46be448db8db51ae57eb75793d7a1537ddb5f5e466a96244f9a273d1be0b8f0060f1f705cb44a6f8f5e54ed549aa965b8781e5ada1d278391e19bf566bd0a8781fbae350988069411f90ccb607df43a014f0938ae4b5a5abcd40f0badc9a4b5a58740ffa4f59a1c5a7e872049e2f260bfefabd56dd84a3153b9224c57c703c9ab34b98856bf2447a7a97fdf8237bf5d46f1bfbe02271be8403fbfee7b85a51cc953cc97078553f1bcc520b7a86dcf6e2db16c6f5300b54bc78b73303d23ef8b68725e4dbbe7)
(br 183
(pk 7 27 0x12e951e1443fbea7628963ccc1b5d2ba2243dba845bd11cc86fe71c59a9a5cfe1d29575575d8e2905a3ca9671ef40fe27b285890153a3c957d4f0a5284671d63a8cc5c411c7af42681df7c8dfb900d1f8f7e710f266b2d866822a5f5426fa3c3a5add7923f5bb5)
(br 93
(pk 8 22 0x1d7949a7b35336d2c9a8d9be1d1ed1b57f97fc58f9be27ebca8f2de880ff2de8271ed2f05ee06e4d86e7a2d0ab093dfa1e3d8c41fca59bf522437e21b9edc53563a9fcd20551e624890e270e886db508682a0ff288fcdf107ec1e48ac7534bf192f2378e35717957b8a5e9ec9124f719e39e523fe2a19338af7c97d20814ad7aa885425f2dba7648937c9e079fb874873dec7378b6a615efdc8e3e509c4347ebdae91e6f80ebac50eafab737e764eef554336a624e893a8954b3ccbd834e19839ccecab48f2d54b0cc0643ae43a526ae394e9e03eddfce44adcea827f5fb1aceefc6f9fc4d822a21d652516fce4b91f4fc41e87b4e1e37f887a942d3df2018e9c4debd7f53efeb)
(pk 9 27 0x6b7e8ce0efed4532a110a83178ffb6610ff5bba9b14dda8a76b7597fd660db89bec58d99e714f69637c9e0b35f7ebcfd7f92b513c4a53ac094c052e2d8db7425cda9f4a88a9650d802f1c7d451b323787d677f4b55086b6be4d84ef5a3f01dbeaa8db4b07de9fae2dd2d611ea0a5c113fe677b3befe24deb25c3d8a2d967c5555fe71e70b93fcae88c733ee41e89d85e5f700c99c8861e61ea7aa90e450b8b311d3478b6be89e2a53adca78251a09069c356e5bd740c15626b57514d6176a03a0989c7877fe413d47abebfc411e9defc75626b6af2e2448afcfd2ab58781f44438b64318783febe8870ec2e411547954b58843ff631075b5052e9c798c4e67fc489c431ff057e62b74790e0fd87bce89d67adc6577f4e76a8e72aa681e2e07dfb57e10f526b14394ee6303c2e6f98c9e7ff9a55cda9f45a3cde5697ee27e09d5d718cffd54e8eba116eb448fa248a7a93cceaf2bea4d5537dfaae82d292e744caf618b6fdf33a84ca78f1fb4e039d8062a62a13505b745b43b31bdfce1edc9baa726c9)))))
(br 127
(br 115
(pk 9 24 0x3ca0ae6c951dfee882da1c0c47450e703695494fe6965f288e34aaa78a07b988f87f423cbaaeff23b099807576b88f63fe847a8d33ddc47a8af3293aa69515940f25f7762a1306ca46951053fdfe933f4ca90e8ec58d9fa430d7ff44c2ab8924d1441b47f28944a03209d5499e8e15398890d54b0dae43cfbac4bb583d1b15e27ea9854de53134c6d260bf28a51e9305ba3577bb3637934819fb2e530f2c7439236705789fb54ddd3c7f08cfdce8fe3fa7fe9fdb3b14fd434b886c971193551c1b358d3f7e6b18a8eb3252eff66cc66ee53673f88fc41a1b61ce63bb081564948693d4ca8b3a1f185e6e1fea3639cfdd73fa0b0a654ddc4f630d26b8d98437b8a685cefe895bee8a4cfe29aba094cee25f4485b2fecdd1615e7c58b163368e0d9e3a0b9d426fec673fa789f8713f8d667eaaf165343b901e618798d606feb37b84e8e09d9ff434c3f34d6224ab726ba63fc5823fe86ebf28d74dbe0d23aac1073fe8683c224e6ed8f5e89415352e25f525c4384a9a3fe14767d5510d8c970d82bf3439ecf5b368b5c9be876e305c9b)
(pk 9 28 0x13c0f3d6fe4a2fc3d6e0531189bce75217f361cf660595c1578b7477bb8a4d8a0aab929bb9228f7f82ccf66e989e7ffd3696f167badc6bc2ed9d5effe616a32b0d1e679b43cc776f8fd95d501f04df1925797e9f0437e1039fd4de509dbe2909369c4b76f85458d0e76789f547f410b151fee382abbf4037f0494afabd4782d1fb0f5b5c060704acab31be8fc4f470586716cd897d68b05bd187fc3c6784ffa53aa61a2809c31e2531a905613bf87f03e0aa9881a19ff8a279fcc937efa078cdfe2b3b09d93b4adf3fb37c68d82c3fdb9881aab741bb92aaae239bdd155826311cda225167eb394c2b894c471982a13bfdb8f4eac3055bcfd4a55ff059ac2aaf553374e0878e76631bfcfef262e21e6f73d4d5ae8f38838da8729a56f8433fb1a0a913d540a476d7fdcf7c439436e075ca3c2a090594aae47552ca9aaae0657))
(br 115
(br 155
(pk 8 26 0x6f116f5150541cc3450cd0e05aa33f08127fdea2d81ee53993f553ce13ab5c3cdee7214ffce51e3bd3814150f37330ca7d591e90f729d464d397ec3c64d5164ea35c46e0d9940fb72522c8f036de06d2adce4141fb6d98648dc82a9a823a250c5be99922533744db2d6ba8d27e47a9dd3acc6f1d33c25a71e992678ee6ddb96e14f50969e09ee870f6fa1885c222e9f1208a83b4227)
(br 171
(br 173
(pk 7 23 0x5bdf3dc0d7279a679b299eab8ae439e4cc4b46be9147967827b7378cf097d1b9be4cf741625f5d4c2fec32fddf6299e438ae47e1ca453caa7d1bafa2e444ac9225c7c8271a7ed94bec991b66c8a0d96435d15a165f819df44fe526efacaaba098a996cab8dea6de5846627310e561b5046454998a08cfc2416a6fff)
(br 83
(pk 8 20 0x14dc70eed2995544715c85a4c351b192b28ff287733c333affb8bb63cc9e5cd94b2a4ccffd0870b5bfb8521b7b82cf66890cc6c571acab97e8e5122459811ba99d14fcf2d4467db97f4a7d5a5946743632ca50c793075f28dcd5bcb65349f13b671f29336cde3bdf400f9528cec692273be590d59d37f13fe4cea16e3d040dd9459b91d0eee7e6ab7278f54d4b33da7ecc652390ebb687675595fafea5668da5ce8ff6f73a8eebf7116c068218df964d4b7fc57255c845524a76d89ccea313bbdd05bc378ea1894d6fb57)
(pk 8 23 0x4a7920878dec4e6b1cfdf9a31f735d5cf63183c4b1e1fb16dee04b448d3eafa2711bfd24474b94de409bf552ccf590b60bff30cb9069e58c4e8f4a0f3ff02eae06c746f5365ab267999c79f41b248b30ece62cf97335e5d146c7facaf358e5bc8d7d744feaba37cfc0dba8cf66cbf6c60db0ad24d4eca2c836ff5fb61f714f5aca1e794590dbd88da4d501b594ac0bb37baca49b7766dd125c3c61633fdfdb1565d166deef9a91076a81936721c7e5a62c98d575a05a4d866325556bb0fe905845721d7d5bbb6d7d6355bc3b35adde5eebcd6b98d86fe21c5aaa01a689b573287edacfe55e094fca01eb85bc22739d10f857d1ea98360b0c3d921bdd143b355f57980acd8a1cb3aef8dc9a93112c23bf1)))
(br 167
(pk 8 22 0x1bde413949e5bc5b1ea2a0b228de32b11bdcc0c34468e6cc5fab722f93da51ac0c2750c99e63dfa1e2af57103b0a4c479d8256fbcd4ec4e02cfa9368b1c8b61dadca32583ee00c545b716b509057fe45749b3e9d4e6cf1bc169d827b707806b7a68f00cd1678c6e213a90d82b88f6e82aa4a376135ced17e43088d8713ae482a5bce22442812991fac1b0f3f64fbe03b5f816dd0e0a5720da3f906db89f427313d9211fce1887973d973547475ad46c6e12a1e2ec7)
(br 179
(pk 9 27 0x58cd86678e4a47a05e3fe4f3f83cee3ddfefc8b6a3fe150814455aa85c6a6bf793fc98c95bd502a2c3bad751a9cc77ab873648b2abc9afc0b475527aca7f47e3cb1636c2afd57350217ec0cee3fdbb88e7653fe4c7fc2aa870ccfeb933cb7ef9243a2db0d26f7159284a55dac26037b82349ff8150e10e06017561992876279bfbdcf561195ccc39cc1d2fa866a4ea0af13f877cf30beb026c2f73923659aa010557d429c3019eaf2a39ee1df0dfed10ebfeaba3f00623b56b051ea8dffa69ad0e935ac40322d0e09dabf502e198692ff1d46da1dfe7704e721877a91fbfee52d613558e473a998077e18afc9fbb73092b8dd10791f968953cfe495229fb14ad2c9e5b6e66b1253d165a7518c080767e2240abd5863d6e4c3ff9e529ccca124e39cf0e1ddbb8062a797fc1388911edc64d5595054ca1b6f)
(br 173
(pk 8 25 0x30d14390aceab1c467f4d8d6ae47e624dc39694d63a04d3b3155d9380c6384e24ee5f2c9d4631c275986bbe33b1c6ec336c937a934a6c2cc53bc3adefc01f907a8c1647ef1c2fceeb7d65089cd7e4f28fc13b50dd87026204f598c1d9e5f44e13cbf99f467b50ef84c4067f3bf5725d63df8cf797d1201ba8065bdf90e5f70c43d8e1de3cbfab9d443b0d8dca3186b3643989346ecfac24893a97f867f57d53c13b09df57d4d123f21d867547a5)
(br 103
(pk 7 17 0x5b3f7fca8bfcc3a7e67fd22d6de689139794d635c4ed8114e5e4c4addce24a934ff24590c1ee39f44fab9bff546919862b28f3e9fee67fb6c736261d5cff0f00d3d6e7e8b63cc6b7547a50b639ff92ad78e61a56930eae50fa67b5929fa2539bc759a4c35223f5e39c8e4496cb43b90f0eb32539cc54ad667bf287b3c750a441e1e64a13a5ea24f59)
(pk 9 21 0x3cf2eda36b318e139e5a869e6ca38e062cf7d29fe9e6479fb57398b6c37f8d5e5fe79035951ec34a5457e8f3304e09c36f2ddc44957792c80c4fe23316dfe08962db0270e80ba2225e57124daca1b2c76327ba8e8ad5fb5346d9b18fca7bc3859c383c273abca66efd9dc757f253aadc4f36f24f7d423506eca3137c795719a06c0db7bc70cc9e60601df4bef1388d6ae2a23ec75ba1c4a0347a36256a71ce287097b604cf00e84b27ff24799e62568a3ccccf1d7b63935312a24bc439153cb8e1135f8ef2a3602fd03b33c726a5927ee7fe61cea791cd89a8e4cf23f332aefe354f391384bf60401a78cd1bcc5db5942889e840df16d8730e666ed99c93ffdf0cdc4ffe4c3c7adc7501e127aca778b12fad4cf606c0aae2cd44c55fa460d9651e2cf18dd573cd941139b3fb8dc595738d64e6c23766d1ef1c5090ecdbbe8f798b4f93)))))))
(br 103
(br 99
(pk 6 14 0x7b6f059fd0fc577d7e8ff3af6dc823a07e1bd4475eff848b7cfdaf17c864f410eb1afa4eee44f15)
(br 90
(pk 8 31 0x540620a9675ae3d66c32ac2b2a4539af8ea30300e2c03a6cf3f6cef848c731b755cf31e4a39866b7c0bc314f10658279fbede299300ccf1d157537d00c773365955c7aa16103a3d9e630c4de06d6139e40a91294da38480b15e2299300964773c7c319ef2df1e3df4152a36e31ccf47a763d55cdf2f80475ee72072a5bd86bd39a2c951e09054746f41612d5e855be0e95c826ff95f497799d85f2af042ca6d1da85cdbaca3d318be8f01f38df935f48e87)
(br 189
(pk 7 21 0x1c9e6dcd4b74555c87049d586024a034781ea452b4770eef3db81fdf39d1695a763d85588d6597aa9f56abc522dbfc2a3957af516f2ddc39d8c6302677d334df3fe4c15025bb3c15d7820b)
(br 81
(pk 6 19 0x35fbe2daae4a027bced7f040e79c316ef56a4120968099ff93b35dbc7aa55eb8e27704c68ebe9fe0f153ceea12208fce67db91d5716d42155f42419c1459157d244d5f342c45c193)
(pk 9 27 0x36dfe2fa440ef71ea4d86ef99dc4be878cae60207848a9f775e50cd6305a4dc405e70ab8d319661e0b0f30152a7d2fbddceaf4b27210d4806155bf9c529126ef94335c62c1dfff5aa5e721d7d61ba81ebd54964eaf2b9d6ee7f9c6f3b13ce873562a4d7af234b10e2d68b6dc5b9b2bea52b94d2cb7596f4fa597970e3fc690cda67715facc59195bc6fd75ea50e6b262d7276daddc337df5a2d9d8b66ee1a677958cd7319642a1e25030429391d1cc61c9f9891ed7cea117edc3a61dee83febe9dfb930e2a1ca52d796f81a415907da67536987432decd26e886691c2b22b156bcafd49b3f736719df058b704c3b7c8326dd1cd69058ae35110e0b75f38571d3ce2dbf4334df0af260237dbb99c3ae3172ecdbcae2f73d9b486157e8457d37a84870490572dbb5cefb7c731d0770c5a570128805c129b7c6f438d3ce6fef8df9362d5bbbe6f9ce37c6f82e0a511edf2b8b48b62c1cd8ddf399c8e759d8774b04efcad5bae55245ebb0c5b9b033b77fa76d75a6fc122c08757d678836e25021a1577ccf6287bc7)))))
(br 169
(pk 8 26 0x59458eff04f734e29e27f07987a655c25542a38a9aabbb85563bfcf63349cf7c5c99e8f5ea845f7225c4fe0f37530ab0e3931cacef855572b81f3b578ff04bd2550b91204efe28a51f8a4db7aa69368f713f96ede11fa46ca57815f49372649b63350f5c89409b368f2697e9c93682c398d5e8f37d6e99aaa078a8df2b99b06c5204df37057a70b6d42a07c1479fd54249325b929c5f5004d6e7f18cbe139b53c0fbfe6f31adcd41e02bf04aa8ae7bb818dc2a439944f0be626d6f9ab0c066f551c4e7f5faa0904547f0901efeb)
(pk 9 21 0x3ce821537439bf0b1ce6fd6f875e8541541a88d20e7d30db4b7310f1eddbdae93c25b83c244706dbbf90483fe19bfba984fe7350afdfecf129057a597179f0e04248ef3ae4cf0119f7e55e4c8f150e7cfa5bd950e40261ca0e48ed4cf5b83b34b3f888727fc303db408f7ed779c0c7a13db9e743aae4ab1d26c3829e336a880ce4f3848f6336af47947a3b0d7d39a791fe711dfca88acecbe8065b3bbadc18a3f9426a11cafcde49636259b49a3c2aab95ccfa0d979e96ab97287747e1dd9e3d3fd35a7edb526547fe4d868e7792133924dbc87957935a49f103d6fe703d3c6e18e47eb207bfc08b2bd6301fe463652c9e6f40df179c6f8f13fed867bb7fe36df4deb76da4c448bd06cdef2ed99f788896e8bdb7015c8dde716899364d4a5f526f2ab8b61212293ab9cc47ffe5e93f89ffc67fc79c61e49f9c7f9d8ff6e18dca4f5b8728ee7f33ccc7f25fa7))))))
(br 127
(br 136
(br 154
(pk 9 29 0x1ae0388d6ea30fb0a9eed0de75489473dffb3b5fddca244e96093cbbcc3fea459cf9d2a25f3df08744c3c22e7d49182aae24bc75d99d16238baf53c0adf02b194fdc82f7d2c6737ff437f9fec33bbfddc01eb229bd6e477ebdf8c6f2f81755dbd3946f82091bfe4fe2f878d18eb30d5e9f7ad861cee885d3c1ad7c4c91ffe561cb8cf7eda59512f8e79b38b18fb17c1eddc2f99ce7ee0d25fcb8725c2ff122a693957ecd7da6fdd83be1827f516b90d8fb339de4d18ec2323bcbed2d8729feae5cf1be4f3fc5d9e18d233de5d3dfe27c59e5b95c431deee6018ce196e756f864df3f672b886e113c159e39a66b68638ce61d89769e0f0d916e667a9852470da68e632c231c9e4d0c7051945b77f21de55c3631d2e9e4cd61da59f64d39b9e5ca9b680dd5c6b0db13699fce8be6e4b8defb22ca261b1b4b0df043c839609b1103d9e0507a5c636e9e0cb7d5c834c6e092ae638c353e9de3f60f54a6d624697070a331f705546e0f0fedf0fe3368c062bb2ddb5fb6bacfd04c5ee7b9bed2c5f55417d97a91b755dfe7685b823738990cd5cabbec8b7f6963eea9ad570e3eee4916faf)
(br 112
(pk 8 24 0xa6da546a925e5be9caed197ea0bde5bd53fa79e5dd5d8fb73cf2d8e3ede5bd49b1bebd3f897a3c602a7a38df5708b62df55ff30cdaf294a729fccf7eabc9aabbb48e1b2dcb7bd0cf44cf21cdd0a2d92e8e1e610f6f96751394cd2e4f7912c5b5dd166cfede1deae2be2d85db2699e316fff8df19c30cf68654cb52f0ea8054d7448ede62066e4e555d049aed794df4ec37b752339aaa0b4b7ea766fd78522df6477a81b55df8e8291992b3458ef672689a8ea676aa98a0925eea68bff17)
(br 98
(pk 8 27 0xc4dfb7019f608c3c973d0176e34678496e0e752dd48b6050cdba52dcdff72dcfb821e55e9ef725244f77ddb8fb8f7ea2698ebf6c3ae21b9e18edccb6ba517031d9deed75952b696eaf1287d5196fb479b6cfa750ca8cccf28908dfaafcd1019fd870c2bccf92b8573dc86dd0782a0972994fb3f97f9f5676e3176a539e75477155cb70c76e8231f94a55e3c0b8d522dd2d99515ba1984a4ce7f05d2aae75473cf123d6e1ec5b1c4a25675b8c9ad5e84cd1769791288c2ec4f2c3a6c07c538e0cfddd6f2ab7e3152058c87d85dca7537d067295e7bce50fff)
(pk 9 25 0x1fa556b4f0785c62916f3536d7a079f63fb99bcc4937ae823f97cfd1732eadbaae7185cae3f53c866d8be61eec2ebd1b73b15d57bccc31ac1b6f4d338f46f2f93f5ea5cd4db079b86418e0b5fb0f30ecf579b43d0b394b72dc3dfdae7fe1987052eb32673143b5db2c6e0f7eb8b14d6f21504276bb7c4a4523c8fe53cff19ef2df0be1632d47ebca896dcd5e48a82de7941a6336cd49e7a80c1e4a0b1be18c69a418762e30c34ee09aa3d47706c5ff70c8155f395ae6f9346f8d3f9395de238b8dfbf636f0dee33cbff3708deff795b9de47188b1d298ce39ea158dbc63c091ab705c52ccf91af307ecdb3b3fbbd41675d837633cbfa1a140a4ec5ecc38ff91c1e9daf5859efd8b1c1eff1936e19099bacd6e5f0376f7f85f893d34372ddffc60a4309b1907eea9))))
(br 116
(br 154
(pk 8 22 0x15edd3d8864ae26897da5c26b13318f94ed194161cb17d4b70f13e9be2ece73ec3ebcac3ff8327f76985bebceef0f59772b39e2be72988c5f64e57f0efc30e56332c67da27d346c18e197dbe34cf09e37dcb737c4d533f548b0ccf3774adee2fb1977046f8d6d579e9e50d7a4cfc8a4e5e23b96ea3626d25be106e295ec3eb06d44697ad6f7620ce5ab1be7db685b61d71a95cc2f74730b5ceabb4e55443c28f7f772469e27f91443fe1856f232820903afd8787abfdb97981dee6a9ca624890d6f5e30ebab2ed5e7d98e5db9fcac7f07b3cbbd700648f92bd5)
(pk 8 26 0x2bbc867840f3ce1c7eddb6d1b5f97e9e15f0818c3c31e06d3ed1ae982bb40ec1e453519a903281f197c4f61cb719bcc4da97d6076bb19abc5f18eac976a29823183d9e328dbdc0f794d7af0a272f1972b1abdf66f803f74b81ecfaa07ee8627db51f7ee07df9ef764e51a2728d4f3093db463679bf4edc6f9766385da3277847f4ca5d4d69f9c7309ad8b98bba67703c8fff4033119aa53451be19c25ba92ffb423fa6d755bcab29a3f69647309de63794288fd4c68bdc21e73ca6c23354fd0d9fafb069f6b739a99ca319be5fff063012871bac6565f18df6e15bdcd4e6fd6ea366d4ad56c7))
(br 99
(pk 6 13 0x1bcab9af0d56b758e08c77e10472e62d8eab286de9963adc0fa653ed03aaecf61b0807ee618bb7a56a31bd5731538f29aaf140e2a53055575e8136199e1fb82378061bb9ff)
(br 166
(br 115
(pk 7 18 0x2fc367be1c45b394d927d907a234d7571571df0d7ede52529731c6cf5129b3cc26380df6c6bc37b9c763a360a8dfd6b411459b629f74ca66ede0ee35cc6333c1b8b037570ae1d57459be8dbdc1632823729539319ea32e07b0e5347b8c656682cee79ad510369cb93f399b4acd09bf44ff146e6ee73d344db9)
(br 81
(pk 8 25 0x6e9395357237d0406de15532687d272bbddb0d31f19c71f345566dd69682fb1f6ab25452aee4f2fe8529f11e50a1a71fcd8b1bf7ec7d97ce21b0cc9830feb6f394c62ae72ddac72c7ed1be2c8bab8fb55b1712ae039302b395262fe72d329e1ae5dab7778e70ba426de34dc1aaba3c95ba0daf58a9da3f1be32b717c3c2696f4e72aac347a0190ecf32cdf8633d4dbe610e533c653ee094fb4823bb989d4efcfd985bc65272d58dfda61ed8a916ab1bc9eb)
(pk 8 28 0x1517e8ba321b828ca0b61dac71b1ab74403455363b9be9caabac71a0d61c8b4b4c0f35aa234cea62a3bba9ac71ab3f2cdd35828d174cf61b2cd6cb826b6f8ce1358c94883c1bd11ea08fb8b03fdd571bcddd87244be31eec47e6580376b25e4659697ca3567afc4a0db78639dca8b99c49cb4ce6bb371beae36c10da6ef22ea0bb75bf566bd055ca51e3a1c29ce51a4fd88fdb48d59ec5054360ce9b7572c5459f60ab75de1c0a3706d8ac64e5a89c7ef4d0ef3cce51741b628df3c76f73a0b18672c133b69396ac31f0eed0794d8efd80b395fa545f6b1c0ace0f2ed8d5761fdcbb2ad7276dfb7907099c163ae599664edd440d99c5d634ef0c3b86a0b147399e63768db169cae78ab9e3b7984ee7d9c69a15544be32d77879397)))
(pk 6 15 0x2917ec72c7bcc5d498ca06a9bf2c7b315d760a1717fc60f15c4bfa4f0311b036d14bf563b5)))))
(br 115
(br 136
(br 154
(pk 9 30 0x1a28fe69875cfd46591fd4a09b2d86ab8f48aa6c8b33126092ef2ce0f6a45b7f7312482e6f75361589a8b1d44d9676a38dc15aef27bdb96e8a01345864f52c462c3b9f97fc48e6a97039c708d4d917fc331ca8dc505aecb27806c4c29a118fbb71919f547dbcbee5fb5a051f46252ff08cb409ac9f8c7479ca239fd2ed7249c761b899c8a1f1353671dca9ea3d33c6e0b5180c66736badcd711925841b078e69cbfe296a31ab8eb7e1ce19c5be194759631eded8d4f20d9160da6a914ad4ca98d54fe18f3949ca340d4d47389a9f6040272cb0b631818216d4d9843c62642320d5d963165934fe320a6ffa86e27f68fa76c63806c75cd741194771f672415a89bf46a0bda417f2c8caafee08c2b61c8e07046ea08c0d577f9fa94c16b954c8ebe452e6c21dc36f)
(br 166
(pk 9 22 0x8fadc4055414456284645a5a61046809169c09984970c6d88b859c39fb1a6d42290e729e3a2d5133b44e318cce8a4a37a6c0506e9c99c6228374d169a3398b8904cdccc27d83aea33e9c0a728b05f6c7ed3adcd5876f0944695a9b459dbdb33a4c1b3b55c0aa66759561a4ddb0139b32a9846ecf132093585464a3922845ed415fbf737c0bdb32c2cf72fdd36b06dd13ed099ee3ebf6729b35669db38b3266780ad0cb1dd6e4a6f4e0202e9c7d7bbc86ee78671a3acfb39808693a992470dbdf0cd6a6030467aa1929b84d672599937c14ed4155238c77b80964c54eb30599d6dc913536b324d9c1f4a6c8b86279d5de5048f4ade21ae58804934525a603ff518e53c380709cc8f3943ec0ad29b24ceecf3c8f4db5306ce539fb15194e4cb69c0245ad0d6144cda56637218281b4716e2a687d811bacdc46b4d573ca1b1c62c1b4bbf4fb218ddde25ededa9)
(br 134
(pk 9 26 0x58b2b434631f17166253cad299e0f76cfea4d114fe709799edabdc5a7bfd437557bb5eb852e7866bbdc3a327518a0b5c52dca9b667a92adc97386725c9fac3b64829a76bb0c4c726bfb9132d8b6ac47cbdc8c90f3b84d5a630780bf472d7218dcca250f8e5aa47f4d5f9a83cf68e14a50cb09ae948eb3f315a3e46adb2fc94773aa0b5dc6326d856c46ba5b9187f2b9452ca1f4c43bdfb4c38a585668915ae11b8df98dcce136c2a6488cd73660f473566b9b972a4cf3191664aa04e44ad16858bf6cf130cd6444d69354cf6aad6ab29b243e8dc657f29965230f01bfd5f601e344ec2b9012b44a69f729ae41e6a7b35e3dad1edca67f33ae8928a5ec1e9721acc5bdb05b8d55938a4cd233b759d497b91dd275701b09eedb12292bcc583d490ef70ef0475d6cb06bdf0906132e70c52672c90409ec2314c798682f50e8a4cbddad394e4750e469942d1a8e0b6a42d836777e81bd60f2cc6f6972415b5452479491f09ed7261abae33987b929cf4876bb2d86112257787d0d13cf096e655530f9376f)
(br 174
(pk 9 22 0x17e9e64af2a46521c8e53eb9e70c16fb4ee648a48e9a18818cc61d89ec66a41e6899d9cd119c46826bf4589fac4d3ec081e4a28a56164619846bf73483b8502bd99c4d0291167f864f3413658ae333c706e3ff4293313ff44d9c60d7b05ab8abdf1d16324d44c06328a4ee393d034b387dc4f3390ef753869843dac8eab9ee08630a1c957058464899dc09fa343d372289e0ab21bba53c722f1046ce13d4d5ecc3334596abb5c4ac6a8c5051602fd4944732118639e94eb2aba3cd426c58093c22403daa46b974acb2390fa433380e669e43e8ee148b2c9da9ca773380aafee3dc286adc8e6a31c8f5266b476e1828ca26aa2b93cced968ae68bc8ee1e63be26459feae15d3cc4d2723244c2a902e581586f2aae3ca51955c154d365389e1b473582a0aaeb966024d144f67bd3cccd3cd33352bc8941dabcb81b1f554dc4f2d01f7b9)
(br 152
(pk 0 0 0x0)
(br 178
(pk 8 24 0xb2898b4678b53116ce4be549ec2ca6acc0aadad547ef1a98669445fd46835fae4e299dfdcfd5ceb873637d8537df90a2798b4dfa0ab93daaa26b319a21b5ae4f24a6a91b3acd54f6cfaa606d329853fae5aeb332fbc12ce57b99a9cab68b5cd73f9bf4cf23fb9a92fe09db198673947a4e5820d874fe2b029fd26d665c3445610ecd15f889a67d8c6b2b9f27b105fcdb5182a9b5a2ffce4e8994d88c52939546663fb5473c85a3a97ef94df195d16b8669a7f11ca5643e94f26c97674e6679cf0144c0316320aaa6e19c68297235fa92571809fb55addb299b867d3d713c866be2ba228a5cce598f0f)
(pk 8 31 0x39bb46632033f944a3ff694a5d14594df66744a04b201b13989568f3486aafd27296a4513056a6fe18a5670ca3b8e4a6a435aea3345244a523b9fdae0762833f6cd344db65a29aed61aa6c38465a3b9b49ccb27f2265aed94846f736d4668b2c06c78cc252a6c3c3f3a6b92d238f586334ae38fd9ca7f6be6763dbdec5338dc52d0e04f4b397cb5c773f9698b0ce63771bf3c98a4cf709a2555232680e79a9d56c23cd5458771f34c95c62989814462c879fa52e60698a72f933126d79d2ac7714c998ad169c634231b9cd86521b35de5052cdcc78146e1a4d531f525b3)))))))
(br 106
(br 105
(pk 8 23 0x188c4de9e753b7fc0da398a140dd5157b48e5918e33569a1342c6576c26baf68e46f3276a6681637d1ec7f52ad52fdd35da4f5f47acb195ba6549a46386556e6158dea4ee32672904c20ace5311cfb957fd91cfb1fd92b118eab37b50fbed438d1ea31e130c4a5358a9ca4b9e3c581029359e768ab8c91d48e555abf8b21f4050993e4c0bae3fbe69fe3119506acab322acee4a48bde6ff9a8f2ca68970cb7ac74d5f4d59b470b1d1eacabb72c74785eb834e446dd43596391ef68de324a7f355f6ae12264dbe6b3632a48326a7da7)
(br 99
(pk 7 15 0xfd3bf6fb429349fced84c1afdbf67ed394f84cf2e672809fa6f868c808be9aff613f6a7282a69720ab2563a5c075c1513429870e09fa77ed36cef2e42aeab52c3f65cb39be26ce538eb9ef09ec7272c9b18e137)
(br 87
(pk 8 21 0x55ebbb4df4e5458ca392947fe87fb158ffae3a89dbeee71f13f429faa7248abfd65a364ac2a7fecab6d91f165e6973386cdf30ce5f2855f91249267eb1dae8ffd37cfe9cbee71c11927d864bb40e4a392914c7fe8f453574178e4db68930be6844829fcc91eaaebf631d043ec2658e2911ffeb7a368b1259c6746d6e84d3cfe08fc969ff5fe6a3282a0d5ac8a706f8c78f6a586fa733a2ffb050bea8b1c84df9429ff58e1f6f313f06fb4e37ec4f4d38e08dfae36d4e0b58ed7195db86ef3b43d6f55b5d572098e61b3b5655730ea4db46da9aeea2aed6092ec3999873120bf1e729bffcc34ba464d7ea2cb24fe315)
(pk 8 25 0x2ad4ec26fb5c3a2cfea094efd7a242afd4ef8623f4384d16520b31624d3dde3b8b3da45f11678cf2bed4a134d273d231bbc592ac9f65ca455161ceac5314ad767ff102bc4b23f619d8bed9724f02149fe2fe684759fd1ff173948bd70168e65055929a09103ffafa927d9a93d2eb1cb27181d9693ab8068f769fe2a53fa7e81055fbf344753e6c8266514ea5e5713fbb54fac21500e1e2c7d9de8b73ce2ed30efc7e3439e50a62cb26fa71147d3ec629a37994ed3b91c628733c6f4f2aefe3bc8e5729e72b5ee40adcb0963b6ccf29cee6f3b48e3bfca4bfcd7e87549bed72acca76a3fc337))))
(br 101
(br 166
(pk 9 34 0x33311e64d8912686d7ede2ebdc7718f2c873544c53fd930cd88df57b4245afb49aef3b59ca731b58ee642ac276c1c3055f69df4e71e130b24c1b0aa0b08bb2e44e2c8985517c41d516de629a395ca669f638e0599ad3d128b30c7225358bf69c467e44dea66894cd3b533f0e50e81b151bba26ce7d8455f62c63dac63367de1c7589874a7c5930fa03ef3a62e3132279b226e7a08de1b46c5177927accdb148a76b7a266a07eda91d47794342f2deb75190e63130e47d1de1b1bee4a321c9262e63149b39f343a1a96459dfac6299f99b876be875778352c64c3b1a8e9c6bc3bfb22c37db0c70e2ea0872decfa494a6b27ec0a8eb77359dc3d7141d8b3bdae4d966fb52295aaa32a134d2336a6de2fac68b5239d5c89e7d6b3344a68de899135de1cceb3617bb3ef6c93744899f94a2d564d2c40130690b1dc1cc14bbf5849a41cd352be8eeea3decd2e3e9139952c85028b70e4514bbd845ab1dc7711987ec0553b1d320c2641328a534523e882ef0d8ee3bcddcfb0b1149a6eee78b1f0e72995559ca3a987527e874ed0d9bb9269ca793673d32a4d2268fa8da5c9957792f54ed0b7726522c28a75247ed66466e2f8917394fb37)
(br 171
(br 118
(pk 6 15 0x1de99cd7d73a2ebdc8747e19131d557768cf3a2eafa8da9a9411639be10e568c61989eb87923f4266a82cb7b8cadeb1e9a69)
(pk 9 30 0x35c728766a591dc42694c5b70e5bdee4561398c956771bf3e8ef0f29352caae0ee0d922936ab8cd4ecd4b28db3eaed54e69a295bc3b1aeef078eecb4ede4d554ca3bd2e3ba268b37138037b8ca5955ddb1ca8d960f0589fb46880cf34d2eaba08eed75535c32ae0a5da9a275b9349dfdb2cbca72df4149c89bc68b61168914bb6cdbc3bd36a82d798ef37e279188a7b6cb417b852c4ceea273b70c54bbf653328de7225c4fc891346596f7195047229374f0ca09d8e72972c31cb093ea9e4915fb19472c32693b916f2162fdc5adb1c721b4f3658cac32cb793f7ba0a99c72e06c6e8b2fac3527728906de13aa3ccf1ca9426a7ca9ee8b16cc311aac8feec394d21b93f36c7d0276f7949a5ee82328dfdabcd4d56c637a9b50dea968b96f22e9a0b0d56aa779696465351b8df769a315f7c8ed633b3f51dd026035cab2ae543a3299ec2b3f4108deeab47db88b01c4cea6716d560f55dc52ebe8c7b42c195663bcdd04647726b7a2d6fac3bd76c45b71768ce6e01b0b78a43d570eaaccbd61dd9f4167335c3007868f32bdfb61bbc5a9aad963b83c65557ba096ce533))
(pk 9 29 0x2fde495499e077bb2d86030ef846f84c650774d49874a41704140a37269cd7e4b7d14db8a51eb1d7d15ca1a6d79a3282a64291ce1d1365bdc656f42611fa94d2f315d1e2261d82611aadee32defd22d4ec714d5c6341bcd22d68a59d099353c941cad5e693345d2526e6dfa99b1f414479c929ce26a4bcdc2cb7b991284d67eab1946ec41d0690fb137b93494163786ce75cf129b96f691337cca8933ddbe263186c813731ccc8ca8229b0a2fa8dce7a2632dca08c0e94bee1113ed995c36a1a816fa7533c065f5b60f17463575fb34fdc4d9b18ac736ce42d8cc9557c3523bbdd099da17db1ea45ba80cb57d03b1b8a4cd9684dee058267a3c16e29300dbc771498af345266936058207631dee77bb6cb32e1333eb3c3e82c6ee1b22de3814ca2d393b6e78534f527358e333c749b2501a131941534a6546ed67290415426b9c3aa31d7)))
(br 167
(pk 8 31 0xae11f63a50591c9516d11b9de2d3933a08ba0f19b723f615c8b62b93b1294d8ca2edd63889404d9f5db19492bb23f15c5b36c1f4c51dbcac97438328ff22b83c8fc87c549988a68e8f01acfc577e6438079b616186881990c8c74ec74137c1e00de4f21b1937e9accf30788fe53e2b1ce4c3133a372df4e52150a627995869cd10ab7a36cfa3baa273d1362b273983d768b6b498e4150eca4fb4501e09d721ca2df921ca6572ddcc8fe5d132964e450ab0d9ea1)
(br 96
(br 166
(pk 9 23 0xceb0aa9231e7519e45a5ddf87629558c37118165be3d2e7dd33980d965daa59f8c25f3608c686786dcf6298c9125ead373b7e0fa8df174c379361aec860f558985267aceb148eda72dfa4d2f4ca6bf36d16b3798938b06eb13614e2e260fd8d550a612a233d8787521194c2a4e0867c5c6c1221b62b8e986206453794965dac33aa36ed9b4b15de7d9d111f0eb0544d3419d2e7f60f3edbc6bb68d99f4c9a3ef15ad26e759222e988ba69cae8a366e19abe9924baa98a269a4e51a47b398551073a9b9d33c399289f18637da26d61a146717ec69b58148f8646cc98c1ac918f6a09f5067843c543724c77ff713298d0791b7da0847f4cfb269cd64ced678f66412fe9c4986cb24d37a361a71ce7ee7a0bb66ad6a40a053ee9869bd14a747e0f24dcc26d3ab57)
(pk 8 31 0x5f40da46bf664a3643610fd8527206cca352da5c771ac5236c613cddecd90e2c6d81b591f69a083759bedebcd7d185bc3ea64b0cdf2c9e398d8b4d043c14eb77a2d7d325ce9ce332429f6538b2a6918ae679a8197d5246c2c6e5f48fe4d57b305218e450b2370c7737d869d39ab7afabcc17c8650caeb5453ed2371e9ca82c9cf501b9d193ecd7dc0ee32b316c3a61f238dde634b8a5965d1615f4d40c77a945aecdf6f6ba705966145379a68df4215))
(br 87
(pk 8 17 0x14c9a4e5fd2d03d492bddc9ca8f058b682ede3137de616f9c6ab41c3338fd3ddcef873c8ef4d1b3cdf9aeae4d1356a44a65d106ac6fed619be39f735b8c3b94ad5311cff846f672ca2edb8239dedc2cd73b1bffc2459dc6e8a36372cbca77aab16c7876de6668aae4a34608df6382c6f6730e3d6e61b50e6ff463abbeac59eb11dff4c82b44dfd29a93fe2e72d389cad119a8cce6aa6c5d15)
(br 95
(pk 7 20 0x1f343652778291c64cf1df3945d45aae930dedf6f8755d1e6aff3cd4b7fa6e7526498cca659ed09d848fac6f538b02deef9b1bc928713de479ac28b24fbcab87aa86cb903695855632590fa9368d92363d39da6b3cdcb781b4f2eecc5d2e672a4d829dee34d)
(pk 9 35 0xc704a5ee32532906d6e61f5ba261ecc2a3ec9b722905c205731d1264e8a3f6f0361e8d8752905b616f659cd098fa269dccfc3ad072deb75cb0b7d51015f28e532aa61f53b0ad6b1c779ca06c7a070e99e731d4545b3947261d8e31e155c5a06dbc99a9353db01569342c1dcdef284664f3a12bde1b31afda2e137ba36ce6b37bf42249e6b52cddd2b76df35394ef71acd846f3de7f00dbf58df1e4cd35c9a094f08063a55a987572722986d9c1632f7c32ae6f5bbc8f3492255948d9b1dece4cd24c4480776a695bb663195231aaefd8b46c0b18c8e6a3d21c5758e48ae5166f292576d5771bfce88df568f5956faced59209068e769a6f8de722cc999d39568bf0d99c3e9c01a4def59526f5bddd2b266934c61b41037e521d395db2395f55fb1cea4ddc638b7b84aa5f63ec2c144e5a89be825905bdd266f62ad35c6c4f0f01cd3ac95f53ed1b23a09693c1e0aa4df29e2cc97bb3814b49ad62a84d3481dff59b4153837fe3b4d6066ab7a729f0a694d8a8ff799f629d63adc2a6a829a055387d2669fc9a472e74c2df21c23355bac727a132496463b7a4d99d68d672d5))))))))
(br 103
(br 139
(br 136
(br 154
(pk 7 20 0x1f7ee82a31f60e627573a3bc8cb7c4968e305d108d460231c9f76039a96c8a4164ed7fe79d71b8cebb7fa383d198c761d0267448adaee2139d40e2d9c741970da7a33f2dfa116ba4647039335e53aa0878b43eafcd596377e98d54cbaf013ce5abf5c9f6c43931f208c44e75e47a9a03cb6744abda59aec6b3f3dc16f)
(pk 9 36 0x13c063d2474cf5229aa0f96ebce2786b5d1ee892b123d61c91277cbafc57c14d368ed12fb1b80bdec531f39eff34971cfce19a1192e48b3ab91bd9877fd36cc3ba5ca292efd559893ea89e45a6617b93c3f678e73a94f298ef9a02116ea994ea8792e0dff7759f9884615d787d012783d2e245f647a67336ae7cdb9e7bb1e521cc7271eb74f6820359c989116e171eb90cc107d6dafcb743833b753079f6fd2debc23515e689f9afea1f75e639d4f74a625798a2dfbbabb5a33e80e464718e229faf7b89aadfce6efb9ec86b93752b116888c5fa03f200b1629aacc95ae1df0a69e466873dcb4ea0718e3b8ef3693573e5793d034f49463f68ead2c649a34b296e892d088b648b75e41e075c80c16f0af3eb4cea43a0adcde41b33dc3cc2e61e8e528c3674659944a7543d6d1aebc3e9bb16826b35d9e5cfc5b5192af30cd971b90699543d68f2c6af4dff))
(br 166
(pk 9 30 0xfd47277b179184dc086d796651624c918407faa5cc979713bc07ca7eb79ad2c3b98e4533c7a3ec441d4bb11976db3cdf9bb7504b77d8eb3b0daf0fa81a601250f0d7c632df5e67507a6681afb01612cd28a2bcd16678fa1d54c393ae119f534b77f4024537af036bc047dab208a672024fc3f6e33697dbe6836f329b7c45cfa39c6fb992839abc257c594c4e3ec3fdc2aebc5d7be9b8b1473bdc0459fbab132422c4805f6313ecdf047eb8499adf0b3e3037e9bee6010f06f5e2ce0814b9152b1811abdf6abaa3598d5784abfd132a6e821a69956cfbdaaa2bf0b3cc27713edbe9a1378d5ec52283d666f92e8f499dec531f94677b1de6e3107813edb41f51abb32d147d81199b47db2cd54c778f2089b1f6de55a3efc072698d2b23a3cdc3eebcaf82979d88e637ba09bf097675aa411cf89968a9dafd5411b78dd8526df03340a5c3c540b184638b6d2ebc41116b1f5567d92e1efd1a7b845fa0fb2b09f2c97413cd15f6e3f66587d678f2e3696451f5afbb1ef3ad781d2eaa0f351456a5d312b088fa73ad)
(br 116
(pk 8 20 0x156f70cd963edc6bb218680d7e6fdb996ea1de343e981ecf069be872aabc04341e8f33c0b43fe98418e351e22fb87ec33d2d9f585fa07a1cc3fa9acf555a66db9d4479bfdf2c7d9ce4ad9eb6dd2b62b4b21b8d2e016f1f6ef5536c73886df0e35fef7661dfa05b7dfbb991c9f9d576975455584d2c668d3dc3c3eedc124719416e243719be0f2f6ec7398e5bb3c335a0cdcd766f36cc21e6cd436b8f15)
(pk 9 30 0x86356d5d86b5e1c8cb78d45d932ce097af67d8de6ae637f183c33be8c657f917477079b64604498de7b7daf576e333d846be75f408f70e1ee0905bb9de9dafa688f53c4102947b59afa64a9a46d2c1ee31456a59335e54acf282c657bbd51314da9e0aafaa8b8c069f8de953b4d22521cde8f6af2b95d93cdac204c9458de91b77ce31f1bde0f30f4c6300a69cb2bf4b1ce539dfb8032312366a69d92b74a71e649340e3d79c4d43cb9231b9b68f05af5faf2019562ac26fb4b1b8f49a4f2e5a601be8c67389a9403e75db52bdef885f81b79147bb979dd4b946fb374596975e6c57bd16d2cf24563057889f4c4f7787b478a9b526beb994d223dcac4fc24add21d7201e318773a4d36d055148dbad4de01e3e73cf3b078fa1abdd50a327bc8179e4648f8cf3dd9e6983dba79c6af607973cf3b05589be8f7c8d167a0a8cfe755b75922bdac09b6dd174872efce01e3e234af6eafae88f52e2456ebbf7079b3d26151bad))))
(br 155
(pk 9 30 0xad57b11626c24fcd412642b1bf9573f2ef2723d9ebf09c6ab3535c99e89a8c2b03e56bf1d226c2aaf50442c151bc44270558c6a111d79c12b35f9eae615e8489b09762a678cd97e42bc9928dee28703a5749afd72b331df40442d8b584e439ea15c655f90ede346a3376c6af5399284e31ccf1f6e333c9109c16220a8e8f6776bdb8397690e3bdfa09296ae5e4e676ca31d4796ae49758344e45906ecc8c73b61e8ef164bee519945a5fa26232442de10e7f718d9d1d10f33a28917147aaec1f2b2bccacb5c9763ade3d4c2dea679aa8b0ea686db7af6dca6ed678af1a47de2b8859c58744cb64c0b2e5465932c4e09ede56933d99ec367ff1db672d9d89f9e4f52ca12e54fb21c66c21e6c48f563b77bb0c3933ff9e776dcc32826789ca69476d2bc9cc66c2160cdf633f9db4b71a04ad0cc730581796c5519ebfe91aec39f239e193de76218e078bebbf38fbfd5ca8b6c37bb8b2c663ddcdac2740999ec382077f8a8b5064cf38f5a6f4499ec259c99ecb3d67f8e50d0f32d19188ab5166b918b3896090ffe93278242bdbdf)
(br 118
(pk 8 24 0x1bbbe0ebec488fac54b93cc7502599742af3b8c536af29e7b149e40b8ceff9c2a5f1a93c2a1770cedffbe6923fb853df559df7a8de573452e7b7905a854f5c8f353fe262b874877193cb9454cb7b0cc7a2bb2dd40e32cf03bda43b7424ff38887d73194a99abfd96deab854f7043cddff91fdf324b2ab9ff9677d146af635323d8e81c0e8a8485fb1ed79820a9ede722a84ea82ab80de45655efa2ba7e3bf07083147f6a0906ae1581c757fb7b3e8557daf3b4ea07412cfb95e9e3d849da872918ec22bad10ee677c876d)
(br 167
(pk 9 23 0x572fcc8691163ca586b29724d03117dfce5cb3866cc8b3721c53862697c3731dd16c19f3c7973e419f3b77f4af555cacd9f4dafb1e7821e44ca447be019bea296bb15d8acfa6463a9ae53a9dfc332801c1311948efcddb67d59518ec3ef91483e6ac438e47dabd7286a095f56b35cbce6745fb8aa64f68b31c112d44c6e7b79d9e3ec822201a455572b379cd119730a962231c24094f250c8a48356324ac60099040634397b99e324a04678c66665467849050e4595e12638f732da0486608454de40efd3c98d5b76a8127b997989f7edd88a59151e1a756118ee541219035d9ec5a63219de1abb195c896b33dcc63860730cabe41e090d05d58fb8b41066defc0c7dfbe4761625867336cfb18e64f677cca8b19b33043bd33a86b7875f2e557e8991331ce6112d41522a20e4e313368b555fd33ec4b07c987dd144f34625c2058a97e8f01bdc9fa264894b0b0cc497ce45208781f773b)
(pk 9 29 0x5ad45a67792bdee045a71c529b3846f2c451b1bb35b53f477fb7977286d2fb1be5ba5cb1044c12d7b9c7369508f5766a29bf194162e5638a47ab32c654d86a132518eaf61d535bbe77aeccf794046279a31cce6b16316ae266b77d768b05b2c01d79296b75e58806266e229287ff97602cb55cb4f77d10e45918d53c2b2cc1edff9cb2b90680a84915c8669b3496fcbff7144e887851aa1b997fc17f0d1e32c5555c93ef8e2af0e52a121c2ab95579c9ebf825d867dd68f7ab2d6ec4c4521cc49504bf390aa263253e413e277eb955432ff8cda9875559f88809f7cf070e2cde7837e76c4661cbe61c79ad6867f4b52ee46182783adef54c3a185b04c48e323d1bbf4f1dce92ec5618ea5a57e8dc0463af8e620ff399d233522a3d222193e26552d45bcfba6ebce25430793d1e02a7be38c5425efad0469edd13d4808b47b7277cdcdd29bb2e63dedbcef8634aaa25973774ac02358744c89e291d160fff27afb3b)))))
(br 169
(pk 6 24 0x166ef8033724fbe6f6f3171253505d39de01d7c4d8a97055340137439ec221bb7c15c37ea39154c9f68f251ca2d4643a857a2e82d3b37d6e973d967ce1bd341294e5)
(br 139
(br 201
(pk 7 25 0x5382a3a20f39697df0dfdf1fe8622a64fed194c657974efa66a9c7cd2e811ddcef7c5d5943ea0b5c99abcdc6328e5a580fcd230ee8f7c64a1cd5f354ec531b5f3634befadeecaf1bdda824a0232f7cd45d6bd58fb251be86da3477c956ebe8f58596a71ce95bdec5508ca1c596386cb8c72645dc82212a2c2b509a90ecb399fe2aefb8c2236a20db4b0153eb363cd19175d17b)
(br 171
(pk 8 26 0xb0fe0f3573efb8c4305837be0d4bbde335598eb25d55ec635249b3720c5db963a1c77edcd7c8b1cf50487b9009748b31c98c93dbf1efa2c73135090d21c920b16c5d76888936cd9dda7edda32b2def313e891e9df00b5598dac7ed96f2277ea32c232b14b9b86e3d54b0c7b407263141324c7161b8cc8693b1ca6436b0102ded49db546277e2d891ce95aaa9f509a4d9b22cdc3f62e80f3a0d195047388ff86526c4304f261e6b91de2c3b8ca7b24dd5ff8341a5cc9bab6e8afaa44a2c9e3d6d086da1e3683e090e62111947a4f1b8d089257a2499acb6689318caab5ca517ac43b3fa9351957d03cf7b43284ca46e4a8b49b36bb03423ad09b8d76cda4c6ffe4bd5ae4079d6f)
(pk 9 32 0xab047fc1b2e328345dbf66cab18817fe73ff5f844ed4a7f611960812d401ffa1c726b8b017fede6902e84438892addab1dba55b577c877b1a017fe394dc73a167f03824c70dcc8d5da397fc2662add26c63fdda34c6be9747ff7ddb5b984c73f9a99a6bc1b83fbe558bb09bfd9e0e759237fc5d426c48e4ef849fe227e9907e58efbfda58448ba678cbf453ed3720b1d793dd107dd811068913f039fd163cebc8254bab62468c83ccf3a26e2099e123763fd40d55bd84549762ebe6ba204a4cda393a9beac626f3a8b6c2cb29ef83d7d14d49bd1e3cd66cdabb49ff86d769b8fd8220f4f0cc3f6940936afa930fdbfd0e1bd7709925727b058f6342a320f174631102237fc8b04a4d84650895dae79d827f8ff632464d546eb907d8e047b011ba2d728f1925175260b5dac7d7)))
(br 163
(br 209
(pk 7 32 0xb4b5ec63efb107a918e67abcf53befe2ea8d76930b64b7e2684a982fbf8e6a82f9ba8c727f3bc129a43ab7c589a16cb50a762df2f705986c9f82c8a7dba81da3d9f4e38466ee1f41caa71ef62be90e11a3de52ad169eae267df9cf57aa9b8e5eecbff1bc4447b179b1c0329d4a7679c086eef3ed09846757ea3957e18ea0b04b7c526f15)
(br 99
(pk 7 31 0x7d8abbda7ae50999eb482ea8b276ce4890b4fb7ea9b7ac75f4d45390d6e2472b90c93cdc5acf563f8d69d967d94e150191542f390eab0d19914728cabc5a8e4f319a5fa156f5f563ae53b338b5fc829a472e7509ba8c733f586e7d836397b9573ec6af437b94599d9604f3b5bbccdae477d5a1308c4c7f276c4b1eac242f8fc708ac72f9c9f6a6b9c3)
(br 95
(pk 9 41 0x5f1ecdfac8705f6fefa137943d97c2fb58045f599f679add1ecbabd6295bca016f46c06676ad6566d76bcd7af3acd72433ede51753477b9e17d8f0e3fff1e2c61cbe3deb566f3bf69cd69133de516a680ae5e39e76ee1692b7d0823f13ae69ea22d0bf7eb35cd5c63e4688317506c048eb586de7fb545aaef29df5e137be2fa3d72f298def4f13c02de520915136fa37589df01b90a99ece011ed48546baf55c51ff9aeae52093a82c2b21cdebe879bc808df574e7fafc87793567ad18f0caf7dbcb265d917724f59bde66ef30fac3126bc6ff235bd027ca77c54932fb748e77c598145dc8df5e5cdeb74932f93ff1cbb3fee6ae15703265d1fec50e260515ceb059de31f38798dea69ccf5081f867da26f2157f1a8b42d57b7925e71959b168a8e73bf5a690e8b3fe4c065c898cda93bc5d30c5486c48b7dbce3da6f102c7ed5afaaf06c1297a714e626f44ca47a0921d69dcf50a8ce89a857d678c7619fcfb3bdadc564ef8ff6247ab50b2ce78c733ccec3279fc5d710a2e32ae5dc49f265db8b0e1a4327b77ca32ffc55727d9df4c7a80471ff8cc4fa1f47398c921a4f5ed590e71f164e7143794ffa7133bd2e6a7b3edaec7)
(pk 5 16 0x870da5ff3535b78ebd1426b1c9e37dca7a99b672c8ba7f38c4de5))))
(pk 7 30 0x30f7dfcc422933786ffec4ad71269426f2bdd136187daae5d04379911508bea150d17f59098116e6c5acf71534ed63ae4f549baaf72ee26778f3a099ecda76a61558f54fbef85fc32ac590fae520b))))))))
(br 139
(br 127
(br 136
(br 85
(pk 9 29 0x35ec9ee5e6b78e88f8cd049ec2512374a31cd947f2054387babdc53e9414871bf9b33ddfa96c2781a1905a966d9ed1863c8e826c9987c2c0306f955fd1bd4af44736bf431dfa1fd662ed219a83e16bd1eaa6c7163b511c574cd92bcdbc671a9e967781c25c29d41f9392bc99d7673c340e82778fb0efd59a7caf599cd4c7a6336dcebc9a83eb6a2cde07285795e6a2f2c340d8394e08660765a8d1cffacafaa6b7e91cdaf735a69794ff843bf279ee48e1dc67be24031225bd657bd5d12fc3ca48e3a91c16af04a8cc3ae232ec1e0b71abc245af96d9048f3b0f5d77a2ff58d41c8e53fe7ba09fedf9605b5d047c54d93dce7766bcfe1fb238f4d1172f9d673dfa80b3d2398a8dfe0e598cfbe51e9e977fd33c91d7a11afc6651056aa0839412820b39f849f30d3553fbbc0497fe8af47a9bd12371dd161647e1048f72c0183a92993dce85acaa8c8a14395fe0f6963d0d28b0f2e29731cfad2c34bd12a6173e4a3b89a5c436826ee0a279457fa8c2b8c864f5e83da5b899c947af448ee1a47d0730b1ea085648c7ace79b2c48d5529aaa91fb7)
(br 110
(pk 8 22 0xa3199ae2c86bb711f308c94fb0af327d8efd529d1037ba9b086c59223facddcfef783f546fb3663377e25953caa1b4ce330d32f1acf7a78f9fd4d141f27af3bd29fbdb886bd4b8fe9e19538e13985ccbd670197eeabb25438d6c24ffd6f06864346b06eab0ba896098c163e5e97a9835bbff8a8aaa98f97e875da3dfe6f520f90d848e9f41377544ea55416f153ca15197f2bb5e8f4864f8d059acee546096e9e3e697ee27bca1f58a4704837c86c6974cbc19db8f40ebf09dee754137754454d62f6f0a30eb37)
(br 109
(pk 6 19 0x2bc5e335445b3790ea6374509c0e3d4117ff8df47518c6e6524ab90180ea65237ff5056bd343ef755)
(pk 9 28 0x63d6f2878ebb7901dac29ccc6da0e5e75357afed0409cc71a6b73c1a940dd64ab933a13055e98c73fea3f51c154d050d9aebd1637a9f12be7f853bdfdabe7fed96f72030a9bd04b9335e3bc9f4dd53e31beec7789c860d8614d1a0d834c73f9334e799e1d7b6d73fabe6b8a8160d789a8facdc5dd7d7209292bd9ed61381eaafd9e53f4b7111e915a5a9857598d55f357ae23785579785f8de19a6ea032e5b70d70c79b8668f1e62785b4ef1048eafe796a956f340361544d50414c6d94b5e475fbcb0546757a677eaa90eddef1f02b9d0a90c9205a6538b5eaece6aab1c3473fb879429ebee07413fabeb9028d6e9c78c6321af5762f31699d4944f25b92e5cf6eb6917960557d966965ffa0511e666790e47b95dbfcaf15219b85e1b09c3a8cd7b5cf527a0bb48e13e132ccbaf1941192ed5fbc381c67d7c077fde831c5572e9610ffe2732cc6144396c43bc9b4ed8ab2c5b6babf847f21d1e9e30bcdb829ab2ddad703a3d17c41503ba267b5d96139e6fd4c4f71db8dcd138f64c28747a395f191e85ffa9853477413644e73790ef79a1bf2a6143b4b27a5d6df))))
(br 116
(br 143
(pk 8 20 0xe36ff4a7e492cfa052588fd1ce2e6e893c7bd7abf84c21e26a92adad5e31cfd627eb77554f8f2060fbcd23356d90ef790c26d2edd0ad7a6ee6610ffae353d70149acba61a9ff72e52e50307388630b7303afde4e346cc40fef2af75ee679543c353e3f6e559abb55f3f8f412cb292390ed66be4ec8033735a0bf6ace7aa9578a4900eecabbd00dde1a139b2a4c39975e0729d529e48293d550557d58f972aaa9cf954a43ffc0fbfc4b37bf5d6dd0fa27a6bdd5e3707e7d86c7)
(br 94
(pk 8 28 0x7c289ec21f523f01d3d32a27f189f79a6985d47f8cd5b9cd84911f01b1f658dcedb8d35e38ffa8d3d61cd8e7c0db77132a278558f59bb837c903ebcce7239aa1302992344f4d0541c1fdd2de98e66eedaacddcc713478e35a59cf7ebec07877ff5f4d6df5591fd456e7d9bbdfb3925f4e7d47dc5475b2d56f71bb4b7e82a9ec863fd36c0d1e7edba466f31879881cfd7f8a9c9433f6361a493773930980ec138fe960fe12dc09e4d335d590edf6696e48c9a5befdcfd0fa789ed2cfb31c5f8fa91bd50662a5dbdf88677a5c13c4c28fcb71f04dd9d6fb07d6fc8fc0cd971cfd5bd507cfb9f2fd6e95a46c51f523fa6518cd960379769fc91c104956a36238c7a2813aeb7150e79f555df45539d73ffc03e26b8d7d4cf0b4b0a1221698bff36ebeb78df4faf)
(br 87
(pk 8 23 0xd2c73bed2e6312f96df0e70f2befd9cf192ef06d1b5449e4d02f12982ed7e139ed2d87398c72784e0d90c1e6e0fd52916f4f64048e7e338edcb7153df4cc29a53dd16e63ec8fb1f03db3962e82776824ef21854c35f3fea207659c5a883847c26e147e5b9efb969bc73654c3ecb07896652f4cb49b3bffcb70738c7cf2d31f65d05af003b75232be8c74c2a78e5bb5658ef1f1753c34b1f2fad5d6312eaa6b942719379fca49e47768251b1755e076d91bfe847e73b89be57bec1e39a6aaa36379f15e78e03b1f323c7750dea8638cf127f35b7c1947e0836579741536ceffd4521546c06bf06dfa9a044d7ceff707d4c2ca6121aedf8bfd7a8d837b3c9)
(pk 9 27 0x28825fa98c154631dea3693652d2f595fb24329f1b744b025f60f2bdbb863af04b0f3e5791b6349b37073bec9ac27cd1be9d7853cb417dabe3e07e7c960f878b70a6f26a1c8fcbfbcce749abf0faabe32f3550d8c65b83eaf24a412e9ac75f42a6e0f96f7e4bd30ab151b413248183fdbd7b93b230ebcd5f6e491742eb53c73780c1bfd958afb723f715f9acddfac50dc3c92dd719af65cf03e6a8abd37afa7da79c46539f59bc8fc1e38bfce7a6473fbf509cc391c7ecaf0a5b998eb798e758c1509b5c17840a1b29a68bcf4baa7253e3796ffe5b8ad7836139b8e606d3d5548cb696bf68d93e98364d4f8d2c56abec9f1b85337196be12363f5ea893ce794837f34d65b9b806072dd05ef5fb26b9dff0f9248febc636ee31abd3ce7f18fb35a78dff4af2f46ef79bc06a6c511fa18c69e6a33ea9ff9bddb5e07ce761c6ee7eb42627d50ddf6f730a686b5e191f174e2aa0647e0f2a86ca75162850dc9a4f13fa639d1b39e63f9a3ec1fb1ff4bccb7a6824329b7be6ac77e9cf9f2a9d506fb7eef07d55c60dbf4ddc959f35f6ff55af57c07d64f2f))))
(br 161
(br 111
(pk 7 29 0x1515cced1b6291f836fd696a6c4989824107b0a3d7e0d8f58955713a8a7ed1f6e62a301896be84e6eb6c6a0e43a0afc2a75710b5999c004ff46aabec99a1447e6509d9357e154cc64383c5d09c2cea8daa9bbb8bf53c7380381f048b3b7536d4627706fd1e43906fd9864d98cd57d58e4f715b815f63dd6711286ebaf81e4f3eda5a9)
(br 81
(br 119
(pk 6 25 0x17a1632726dda7ede890d28764cd26926b9d4261f487355f9c9afb4b64ae5aee26311e13f9db193343ea4dc5461631ddb2ccb4a7bcc625b08c9f695eb8fb4385068e3b92b7d7165b896d69d)
(pk 9 31 0xcb8b47addae45b5cb764893e5e48caab1d5aeab4e88bb703952cc938e4ad2cc4666aff7ea5c36e0b8d581b6e23f824a073fe4d221992a3d96073a8c9922ea2cef4ad8cab2585377bfedd16e3017569d4991ffbcbb4b8ead2eacffa623f8f309348a997fa2ac7de746bd5a0db89d6969f3b036ac9ee74648745a4efa14ab132b4d6691a5d16bea4c2b8927754c7dd2d4fa0706d2b794afa88cfca7ec7584c4df9aaa05b1b2c48a690ae26eebf607612e4d267e7a9aa0cec2f3a2446acc92bb1ce8dbec696151eb74ad63a361a5c6a6bb6e856e447e1de8fc650380e7625bdeb707392b5ca976fc91d72c4a32c2193eee7391faac69af55761cec61370bf4773ab15961bc60ca6b2c47faee752e1a14e4929c70c976be38c3414c6ef55a36075dbf55fe22fc8fccca6b1e3c8725057bdae259c78b13b4ba9ac75f5defd5d9253c0757d3a0c9f7a5c9a775d8ebc6233f46d9f492fbd62527e3ece765a08448c7cea4dbf445d2c05a8a3f2992dfb3f59e02fff921f616fa12c33e48ff876ead75fb8b0e6147de9615724ee537ebfde51dc225acc65bf2788d56e6345d7c9d9f))
(br 86
(pk 8 27 0xd8b0739a59f35e38d2654a2726bec90ce2c917122ea8fab8c195c6343d8701aea724c8bac97e9a99ef9a5c7961921ed2dc935d1632d559b8d871237d1937edc6ec9facaf8cb2b06a08514f33cab21dda56d726b8c282caf9ae4f3d0687b2deec20a074599e439a82c8fd3a955576497451b2ac36e37153338693cc1e4f6290c650adee2eb7516c6069341516e492245d6e8648d47e43d6fd31bbc2df5d5f4a67b92b9554eabf65bc590ef2cd431b9858e77d1ae8b73add2492d5f5d86b8e1c289287d3ab4b13b63c384bab26c754e8ee7fb5d1f891833e65873f907a2c151fb3e6fb87bc6432782ba6e23259c927ed57a25ce9f34c9293a89fb249deabba4fb4b25bb39e5f75a08363bbec250519d90d32b517124a366739ed6bb7db4b1ddce9e3b748fc652741bc9d9)
(pk 8 25 0x1de758f1ab1c663a86c9d06a1d7d35d6fd23cef6b9c68643bf475ab498eb7d0a06c34164ea91fb878d8333275b0dd83577728f7ac76587dd6150cd5da4c353ccb57c657b8ba0f4582d2b7ef254cc382aed1b9f06b65ae43bdc5d4586709798798d873edfae791e0f6ee0d5f99f5960a0d80ca60ffe3be4c1b26c86e741519bb23ebe43997639fa652ad3a25956324312cce8b6590e0ad1ac76a0ac651905be88fbfd7aa0d38f920d4d02e7d6966b8b0699df67467d1b53827e92eb13edd2b0d41ab0fa328c6fb3bdba056757cf7a3f1f74c4e878a416112cb0faaf91fec81bae2c8b6cf2448adc2a057dbfdf348f349d23f9f0b7e4cfb773c8efe4a4c2aff06a58366eec3aacfb7eb9e27aed1b07a99569d42695869fac607cf8150ed6e634ad76d6fb219fb1645f26af1))))
(br 166
(br 111
(pk 7 17 0x4a76d1baf078f47384a6f7530df9b63288fc1f046dbf81386b0ee233c27a09d9e4558faca30f6760e5f8f4d6df58e455536d06dc0ac3a3f2449db7f58c76e4ef4b7ba56cdaa83d8a934fd304bac35856e959bb91d3447e73aa8dba5a9)
(br 96
(pk 8 21 0x293ed3e8b4d01db99e07ec0ee50a8c72c4b6392ba67f2adeee4d51b4e4bbcc706f96d65fb118e82ea4ac7d88da6b68dac6e496efe0b3ca6eefc23bca78526c55fb66c774f82aa9b44de494e2dfa15af12a57b2724054d49aaa2ebdd11e89bba7d89b56726083d9b00c2b3f764fb74a4eac3a2d5e61bcc2ae30789b4cabd929e599607252e8067dabf5aa9fa52d9534ff24ab0a345239a0894f6ac73e7cafe4af32bee5552bd574cf294eadd439d591cea55a565ec9661e9d)
(br 81
(pk 9 28 0x2c743a5279bc82dee18baee8c4fe773583b58e23f0cd15cfc174dc938c93a65d0cf33499fc16232eceada6a23f82259de12841c61fdaa12acd4c9d750592d3e3b6dfb702db6137dc07a66403d98b367eb30efd752493b04c4fb19bb643adc5d193fb2e98b97e698e268dd6e82e49f6736d9acbf0701d0eb7fd462279c125d0e9f94cc6e4aec4d86e0519fd3ed28fe3233f2ea866bf658ce10eb8736d067ca682e32512c2575c2bf36d553e55fecec73a9d55498e74593504daf9a1a77b142ed312cfb39d9f8d916ab5502c129f253e537dfb8186b6205244c72cda8b49a76e49354633863c9d8cbdcda6bbb659974c06258672b3f9ee65eb559b5bc6bbb65a1cbb157763943cd23d233b2ed0e1421e986879872a1dae56b55bb4fe639569d1a8ca5edc19d676e5f276405e329f948fdcfc9373228b676a08ceb51985a9773e1bd51be562afbb58eb4d72aac63863c36e0818df4b9b66a67f6c735f858f77daa91bbf23f5355cec82414f30715)
(pk 8 21 0xea9f55d7adf6dd5983cea47ec3868d46d73ab1e3b79cf4f987632aea8fa55072561cdd7ae347a76e498c1a1edd30f4cfd42a7cd6cf29d52aff4fd4ab0dec95457ca7688fc64dd96e23f9dbbcdd958e69d6d35a690fb3dab14b9e4eccb0e27452c2473682d06ac65bae4a1d8ba9f1a63129483a68dd63cb0cb0b5130f1aeca8d3078360474ea9c7872de7c7523f252741c6db3f7))))
(br 76
(pk 6 25 0x386f43ac755963a18ba3bf58c922e3e225a5c8f9d93bbe8540f790f0acedf351b4fbb6677bb0e0b3a20e6ee958e7f155abd4d9677887aa067253a49dd8dfd9)
(br 93
(pk 7 27 0x3c70a75aaae54caa2a8f9d93349f6ee27fe8df5f1040ebcd6f703b37d054c34feaf0a266fd57edc5f6767dd444fbd2772b1f687134ba35e17ebe69cfb77eaf709cea4a2f4ad0e21ebe1bd8e07578b77d9aae5a60dd93f64cb71501d23c4bd054fdd8d44b01ae43fe11a80cbc66dc43b79ac5ebb23f5ca9dae554cc01ced16633bfdc6a915f42acf298dd3aab)
(pk 9 32 0x3b64e85af339cf07aec356380fc92bebe01cf93ea429bf1355e31edc0e4eeb0de1a9a73cef138bececbf6add46d6ee74cee20b3250ed2b0ce4d4ac6553031febc0325ae4a41c3a9482491377b947ddfb89fc168761bfa27772b7c1df5b12dd7105049d53e1fb276df1f6160fd83f6c2cc348e6f4accebf037d9983463d6870be81a38365bb8a1cc90493b2582d2612cd67cd66a667389daa38baf9a2db4b66d7a37d0e4ee36b93775fb49922350d8cdc52b4f82dba67af849a6355357c2a71855467603de9ae5dc52b33a3f06804d33f81d06dc7abd5e6329d44b2510e76378ab7497beac7d66ee1e5e36c19e103bb71947a454ad66752760e355bdf9db0b1d74b2be874f8ed9de6716c1181a1cde754fa3d0ec8ab940e48a5657d3bc4b76885e0a0b1ba7d3b5f4644b1380e2ab9678b7d66b50d7ecaacd63558f5e4abcdcb128974146cfe7534b9f218f4657681abe02ceebdba11fd7d32f5d94dde17a760f33aef093f96534e886b78b29f24dd0d83764e7ae557ee18ca57e7d83c9e6eef703b0073b377d2c872f03ac7724fd4e95f96bb08acf73c35567ebbc43a7c1e4adf63b9ea178186a4d922258553b696bb55d3195cd5)))))))
(br 122
(br 119
(br 81
(br 172
(pk 8 28 0x1ffacd60acb248f9ff4df6246ec64c473d764844a8d426a0e9cd594cca5335975326b957bbf50f9243ae30d357d810fb0b2f35d7c0a6a0b07f5c7da57457ada193e48fc1fab50875c7458db316ba38fef5c7d9973a2f5db18d424623ec7d7eb9319c721875c625df67533ff90891a7016987c5f8fff91d160f91d42d7a462b44c4ce9154e494bc6c2568a5d8a47e919ccea6adf30976c7ce57c06e8c241637fb625cb128a215733b742f723f02d97fe55a856effa61cf486405726ab70f33986bdc6557d5673c7cb2a0976d1c05f3c58324a420cd58f9891d42252f11ffc8fc75e90caadcd41539d1f2897308feefcec9085fef20ba73303fd145965bb219aa5d4c4ace056346de7dd)
(pk 9 28 0x5312e469ff4c0a9d0f88fcbc8d90f74ffe907dcf0abf2666231ff11fd30e7a439076317f317ce15055ff4e533ea1f2ad3bac090cda80c7daad84d40647edb37cb7a11b6a3f73127e79559723e8b11feb79cabef9eedf02e8c1f6a77ebe9453647e1a972ccb43b473fc16efbdcc5974c336591cff6f85662b90110bce47ea62a3132ffd6f4e3fbbe3a6419ff8fb05bed848fc2864e48774eaf82401aba3015f6dd5e62157db4c97db5abeed824722f77d5136de88fdac348924239545472302f2c1f7a58bdadbaf2289b4cefa0fbcb1a2cff01bb6dd0592c64891e6c448d35b0b2c5ea71991fa7432dd6f807e74a27417a564b144b5cacabd1974d0842ff1d3fe9855d42383e14e6dd195180edc6d1d42b5bb6c2a323a2c720b4a315b92c62125bf48c56f4ea1d7))
(br 93
(pk 8 25 0x8e526b77c8fdfa097b8557ce7ba2be896b95e7028f1c0d9a90c79e59d72bcd2b359789102b4b435cbddccea5de707d9deebbefa519c5e1f0b0fb0abb84c17630a8845c922591b7dae54bafa535c85d1b12ca4a23edee271f61673dba6742147e63054a62d1247f1eb717b144b728fb53efae47c630a8945c8febe697e72ecce6d9ce13a88943eed9fca477f4b8f19df6fd39e4896e8bc8eddc211bebb5caddeea617ef8e8d647f515d9669f7bd05c15f343af3ae434e791c09df05c4a0a3ec4836dd79e3c6b5104ffe23f84c6aff1d0bef48e1e8291c541f19d7bc3fdf0aaf4912dd79b707c158c4b7da7)
(br 171
(pk 6 20 0x47eff0cd1d510493a33ad7ad2c78f161345d9dba8daec4a210a9ba6577e729850351f8fbdc3a63)
(br 97
(pk 8 34 0xb9491ea3c7ebdf9733afadd46c2f3aa44d576295caf27a1d395af8ca528b3be1219a74ffed3165a841cf7c0cd5cea50a9fe09cf6ac29458e5728bc12356e638a5fa8256ecb57cdf1ca06a6b9e57c7cff07cef97a531084ca7f29274ef8ea856512d968b048c70aba835b625d72adfe4acb32f1c795886a91a559836f1c3e26df4e8ff85d4c08c2623378e4e8ca392e2f5e61478de723f3cfefbd2f4861406e3c4d45fff498a8d9e57d9e5d2dfa8b068846d32e0d1f39e9a10a4b363ffbe25a368b4bb14ea4966c515cab52cc7196ea9a4bb4b9228dbf57a8b6291cdf1447d02f484d2378c7d8a2919923ead2c4b2743ea61a5e7e94e5c428fc1a2f39ebe87cd52e47fbb51)
(pk 8 35 0x7c00d5bed2be68ce43666afaaf8fb17658cf875eb8c6956430a3eea23e6909afee0ae1cfe4973afb6361219d59b7e8c3bec2ecd90cddde5ab5fb0fa3b814ca3923bb55f2765c33bef4b1e703723ec126a634caaccb9972389736b77eaf4b3c383fae3d0d544360f836434bc6ce94b9852eff62affbe324929f45c3eb360b8d59a36b921d330e0146d9bab19df70272c3eb33c7544c3d31a82551269e3bfc423ba4dbdc72ed65b4b244bec86b9326ec2680b0ed723adc5146c63bdd2b530fa5eac177463189349387748cc258fbfcddcf3dc8fb676e8cf56e79fa73e2c025e3ed7e3d1d)))))
(br 115
(br 93
(pk 9 31 0x11c099295b1452c533d55334fe3d0fbefa135383d767f4f613be4fa99ffcaa8f5861d9ac3ef5ce74acfe3d017316e0522402666b91c63aac22a41e7e12f7dd542bb4d2a42b08c8aafa53f9b6a3508f4eab9238ccc5842a425b807ca99d585424b00a9b500df471b5a5ff039e5c54ef8164ca99975d83d547a3e77c1cd7a724d815c874283e078085dd6b9534d2c54266b6483f554f7ec0a1ffd0857edbe35a3c1695924e7079fa141b4fa13628f40b3aaa5b3629f29ae08fdd60f59a130562bca1ce869f55070ea6633f0873c135d7dbe358fbec6740bdc6f8e978fb0788467164b8bd4c2faa9f66ce796facbfab7b84e1d00dfeea77d9e459294e12383aff82617fe284a3e139d5169e290fadc96291287d556299e3282c2b2784e3e4539a57ae07bfe853a0fa41a70fa13719f695844bca7ee2904fb2f03e7507b26fd9055f5156c97cd6ee10b153e2faf9cf37cf2c583e0e778d)
(br 97
(br 99
(pk 6 15 0xaf996b815f64d179fc7c10993f8754ec266a13f51c1fb017f4bdaec4ccfc862797a748f29ff49d751344d64f489d57c8ee917a92edef0d268efa89e7bee9b9)
(pk 9 23 0x9e1354d3c29d3ce9debf626902a739d4729c59d332a0d2d74e94dd2a77513bfa1de3efd5e6ff315424707bfe3d3e59409174ea445908567315172436493ca4c6c51cfd653bc9e0cd0ac94f8f9ce87c2b2e53864bbe3efd4ea52778e48e7d98f0fbc3eedd1ebf67557d4ea12923f482a64ae4962c972697943eafdb33f0891e3a19259be304b6493c5d22ffca7ec5f55fb7f67d98dc74c25ef9485e691f30ffae43b9feac1f45d39517fd33df2e1094974c3d29a3427b1bca99529fa45d2939e1f447c53c73bf1662a74e765ecce310924b7d759af3298a9df970794ed74717479efa502f94a735d1c089684472580436fa6a067851c23c7f196ee6e8acc11d3f49fa1cf4a74fd008525d1fba54cd4c295664eff86c0f0a2a48e626a0d8c9b98f973194f8a25cdbbe0da63fe656361fb87beb953350f94a850cef8efccaa5b31292c1cf32b7d2dd4e8fb2904ea47bc7151669778e99520b1b14351b0aa9a867c3fbfd24c6c4997126e41191eca2e9236323f15c623df48f0f29f7ea22dda88406822584a273f492c5595f6630794fa8f47f24e84b7f2dc944ae67f07f7d7d4f2f))
(pk 9 28 0x9a773f81cb7a6f781f4d0a679d47273c3a473e68922ed3109494d340ec51ce8b1547753051f3afe94f8c33f7ca78af7bca536829a2383a8ca7963243c0bfae74f29362c4dbf64aeab19fa028fafd91c73b1a09483ed723f3bc9aefb169b9d971fbf3534cefd24483cc6bf60760fdb241b05d23e6f9fd54a4ea472f148e873afdb9d29a686c1d32fbe2fb31d5aee7894cea5ce6c3c6c73c1f76fb1922685a70c60fdf548a63d09827e91dc0b18d4b157ef5cd7f72468e3bf36a718baf563175c36551d23f2c526bb17514c103f56779f64f3770fa31cce4d2150d2b97cd0e852ac3e794518ccc631f54231b5014a3fa35eac363bdd433fe426e945bca159373618c2e581b1da666dfa1cbec1f4f0cd59ba48ebf6752f023144a7cd2f3909c77f4c6c4ded91bf7266acacb2375f1deab2e39caf9cf022539ec64b8ff1ba13fd5698035fab2a9de1e1d6be1b767cd5594dde8e23d39fe031609dae3d39e9d9f)))
(br 187
(pk 0 0 0x0)
(br 109
(br 120
(pk 8 24 0x85798bfdee8de8f98b0eb3f109f6488d7e6cc86954612c7ad40f90dfd9562f51ba36694c576a884b0a0612a5ff51c791f8f06b5c7273df356639d9b08d7e0a67878942f528fa10bd1ec53aa8577e70bc7dddba279bd21bce33518d63cd77a95f7e4ac06c46b8aa1359083dcc8f23daf490474a6d98bc47fd3f1dd42faadd050941c7a4b9795e723bdd41efd658e93ec1c2814946836acf2cf0eaff047c268f8a6cc6d2f053cd1db1f8fff1e5facb3d7fc068b24a46afa097eafbc9ea48fb91c1e0915)
(br 140
(pk 8 25 0x1acc50f01f3bdf18cf43d0f97b9f8f7efd18fed6dc07f28af8fa79837581a77199ef540673622502138eddb8698b5c333b824e3c79df8247a7e3101957be2b2e0c5ce5dd425c77415f9b65f81db96e3e9ae9d3a9fc344a663e25d6229291c1273deb7619d28b0ebf039fca2567ba6580ed49639873f71cf5d1b6b03972a3976db0687823093fdbbfb6e91e9f9d7a448eec912291bdd2508c167a8c454dd4bb99fc19a535037499392c8476c844b0ac945e6a73a1)
(br 145
(pk 9 30 0x5782c0e9c16dcafd6539ce0fda961512ca72150eb816fb36c4d07024e6fef281d817f4579f6a69aa7015fb23bca3303b426fd73a9a46d73f0573ac3bf599f84daca39ddb32a7eb5d4e39c3e224d2cfb5fb19bde8137947380869426e740ecfe52ddc0a851395e523e83e0fd9468f47db4b53825970a07530fada01810a3df508149121795add4b76b8d7020d6d056298818f4c9e3ca7a610d08957e01ebd798718df9fab34a4757ff95f14a84247aff0536b98437d35a992c4bba94fae5b849ff8729c563d53151340ec738a42cda82d66e809badabb53104750a948f2153598565f5c112bb49be747d8c7bb1bcadd46dfa2759e29288e44b72e797a4275e973a9bb872bdc3ea84fb35055b57d12dfe31b5c84e78f4d2d3a1b9b06adc2add5945124b4b66c03669599b9750afa73c4b0f)
(pk 9 34 0x452adb91cc56db120fb11ea8ce9a177c66028f4964fd466d91da88e42bf0a87b7d29c794615ff2aa9096a6ff10ba84b2dc23970e53d497031a2433148f271cf49097ac21bb09f92497ba02be9768a01a38cdd14a53b33fdcc59c6ddacb0a2b2ffb2dee77b148af297411ce4d8db75aeb31f06b770fd9fe377e68bc7ceb5e57e6ce78ef7bd2ef9aa8af4be8fb1a85161780385b2cc72e74484ee8ba57e4bebbdec53a9d2d7059d55e8602823e6ee1f41f1a144d1dec626d7dd8066bcb9d5b412f5c2b08cda6ab77ebddd174ce97fb9d01017f5ae02958f98d7a73c5eaf21ba354be91e21dfff91cb959f5fa934e62f04a094db97ef52cd142148851bd157da9c3be9421a5fcc6eed13f8cc7c2a013f47e9c03b5edfa41573c1b9b12d420dbe873fe25609d2c34f46b856d1ce74c587be96cb57ce8bbc496d748fa2ea8ef8d39ec565aa25e7548a2591c12cdba4d6aaa473a2d429d2fa1ceb766c0a2cbe8ac10f))))
(br 97
(br 172
(pk 7 22 0x7eee928a4cd7a61737d83f1b2be9ae4a3109a2a66da781ecb851091dfd851dd46fce19d08664aaf8f58a4f50ae51b534b9cd24429e0933d46b2af58aefb74c5726fba42933354711e9a9fc8c9d1d42a8a8dd28fc1f198a8ea5239cdb048e5df62546c20f37333c33f383e391537c8e61e950879a584273973b61fbd09b11f9f62a27fba5f85636a6316a6fff894271d)
(pk 9 29 0x1ccef896212751c277be94a4b28076e5d2dfa44e87825f93f8f8ed9ffcbbea3239b49d5ba9ff96525a1208d4e4cf77ef4827eb74b7c559aa2495335ef8f3f7e9c4a99f98c5d5085129f4a7de880eddf28ae5299e7f749a8169c9df22530db92c3ee656fa744cf036e6824d13b4e47e43bd0f3dbb8cd507be3edd20f2931965cd9ffc9d37a12dbbc81efe6977a513cdf53cf40a53ff948bbda19adc8e7d867c66798bd22ea8407de90d4eaaa7dff2fab777c0ca74cfcff5f7b4498d97d125ba8d84647f2efa84546f5df55fffd3b5fa8291b14efa7d99fee376b11df7dbfd1b76afa421742e94a7bfd42d4ff3277fa50e81cc36e6ae96f8f29e8ddc8c64fa6129fe3f7ab336d0492bcd422127a9933f3547e253b61e4cfdfd8badd1984ea110f9efc07b154cc3ff7e57a2989fe8e47e2a5e6efb8dbbe57d5c9ea0351a9ca5939a294efc10df4bda4ea9897120fb13be0e251d0462a129e872e676d1f904754e03078541564897be0a8381efd630da950473992023e0eb7c9d11fd3ff3f406f38857e1f2e823fff82a7291749e4eabe0922d94ffa11e4db62af3279c710a3f7e6c9c66fcba456a379d72a645293fefa4b75))
(br 81
(pk 8 30 0x140b1fe721afaff298fd8f4347e0553c511fde8ce0a9e5fb19e7cd89647829027df7d9fa3a7185463a6f2072163e71c10e579412136bcdfa67a98ff1f489be24496e90e8507dfa258551b24a28fb25b379c4a0a6fdc87d8fbcfba0e278070be4ff02beaf4ba107dc4b079a50a7f74b8e5d54dadd015fa36fd12cdf530d0cfca63ff3dde5211f77d1cefbd38248fa166c23f431bffbdb1e42974056137c8aa133c12fde35e6b310c56f462f3e8903bc10af52fb5f3be3a2782be7b975)
(pk 8 27 0xce434b9c68f6967eb392566bd37749b0f11f92d32a5ea79f37be4275f01e149a1a5d03ca4664ff281714df0a23a11d3ee41f07f9c0a43aa19ee4860fcd84bdf26b6b36ce0feeb0e21a7b9d49b67d0e81f67268e64fb2bdce4828e38d66ce073161dfa4dd2c1f9720b183aa884bb41dbd509f341fb28757a4f2e8ea06a7216622a5ba83ba4f5198db6ec480be3823e5b8a8eb842de9f42c0e73749be757682505ee7a6963464a13244ce1a3919c434d3f35a5fe89a3903b080fefdb0e9bb850ba458d88fd2cea070fd57d80f4c751f64d0d47c1e095a97faa6145b83ea7faa704854cae967cd076e9208d6eb36471ad7c628f8687547850d0ee960766d76abeb353f75fb1a5befbe12cbdc81)))))))
(br 167
(br 146
(br 115
(br 97
(pk 8 25 0x8aab0511529c6948fe54e79b1c8700fa22e85f50a256f956f3425d995343221d63a3aaca2406a6c5d5093f19451c523c47a8abe779d45d0501b8c67d4df2ab3091fbe55bc7c9ce3114db1f26f104facd89fb50b18c6920431cb6091f85347f227e654e8203158bb4ab1d5f23f7a961950ad72a114bbcc37d47c7a9593a991f6391fcb9c641f2c232076254fce351227f939d1b1cbfafb9808eed2a8d2ef247e15895cc8287258231522c9a0de89920d26c10e514ab470517d461a76d0f505a7a65594d8e71af99b30e8ac2524ae34158ec65fa9d68a5854e31ea97edf6f)
(pk 8 24 0x7bb783f7e73d04248fe12fc0c4b2939863fd4aa114e3d6c74a02c518f0805bc1ca9a4a424a51f266a9894bab45a5cade319be944b508e48e25521ce3e8dc9a09c6ffbf34479bcb1d05e7dc5d5a1770984ab174669d79bbdc5237932514670ac9d798a582dc486823e2482c961556bf67b48d54ce375e6e232d91de5a3e63987a41f071cef56112a117472c26f3eff5345a1e96d58de146f82e9018bb4cc2fd4708a3ee2a4694615b8c8e20d583534fb2fff4779e9e6e5616f208520ad291529c049e779d47a0fada26fbb08647ca4b4a7822edc8b1d287cd494a3e2e95535c455b947309488f7e03a625a70a82f6c8d86f5623c5b509cd7273c4b8d836048f1f1ce7ebe0d2fd83df74a4113a4d1e0ab1d6816e4a68e4fd7caff102812be9a87))
(br 119
(pk 7 21 0x4aa75a378f0a8ceb57dee7d8df5e3ec098c6f79ab2e4fb399296a9e1d8a75fc794ead27ba06bec8fab11f99010a91f4e53eeabeb91f3a6841387286b098c645bf8ffa793ec27398b684d650a9ecb437efa9c12578242aac44c24a321f0aae4e6ab0b035294e23610150973eeafb8a1c4a0a4b)
(pk 9 31 0x37ba9b6376e94aa247518f472af76f11c52c0c86a32291ea5d37e134f15558e7d8b682a3794382da1c8e1615f4743a7e2955d080673293286240d2e8e1f4123dad4488bba7308be732a84efafd49fb7991edf209b836c71e7791cabca4863579bf5bab1c2d29045c9b6afcd38b3f252934b82c53baafa568fc8d8414a390b79d4252af87c695face7b74daaa4b02d787d2a5dda4a254ec221d8e9333ce3128513e8b6a1f2286ff2712887f3ac93058b64a5d17e95ea195006450b2961583943e0b7ea31ccf7b848f9a72565d0888cbf1cc2b6c82bfb900d4e65096bc3946399e930917e954956b91dec60425bf64e2d9ea0abb14c0d220769758e117197e4aaa39d6018380eff4abb91281291270a8452656f0f54f87d2ee8fdab1debb6333a5c6e79d574ea61129c28143ba50b12818f12877f22541bb611de87554589448dd9f6730ad6dd128492d692e35828146df82dc1a735f16f38d7ca7ef94e8ec20b1915)))
(br 154
(pk 9 30 0x1a0591c14ea4f6141f71b81cef55023b737cf8151b5a2dc9e3584638796e093161d64f83b2dfcbc9e90c16958c89b1b0061aded74c141b5ee5546c543b2ac44d632bf2482cc6876f7d976c14b6f9762451cfafc24fcf088dd33588ad1ccf2df7276d56876c482c657f7a7691ac4e22531ef14f9461225d6f9d271e091115aab0ba7d26af7b033491089ec151b716f16fc6fde71ce8d26b95ec1a727c249163613e91b49f2af3c85af3007577ebd76c134ee4b3c59fb98328a3ecc737753b717fca8794e0cb9dbcb92e4b87bcebd5d9bbe103ce779924b70cb9afd497e46ccb0f1046061f6f3b9bf35307c138838028af389132acfc0d0b512196f473e21cd48cdf9562b03add88624fd729d40f76d9ab938e159486d993153acfddb08c2738e1580c0ebd717364e0fa6ce3261b6fcd4c1f6ea327ead1247ef52c2b09d04ce3afd720ace3cbf91f30e6b171bc3c124f612fe8d5eb3f2fd04fddb200cb60af76237a38de6b35fe7e4f2d62b35d7c625bd1d846884a8c464f85cc5d1615db6c0729d1d0412afaaaed3ebfb918b082feeaf95f6e657bdf)
(br 134
(br 116
(pk 6 15 0x7d098d8706d5eab432ddec1f21a5cde32c2efeb06a780fa7372384edbf135ee86f7a4d)
(br 125
(pk 7 22 0x5b86f13d8db32119a21598a4b311ce3cb46e5ba3c5c6890e4f9724d56bc5b38994b710fe45b4782c1232bf54a5ba36d6322d96e4b0384fb1ea6b9048dd9e5fd087b1710e6dae6dcb98f1b6bcf33e79e32de8471f7df9726e5b88b434c376b53d26b6f)
(pk 9 28 0x399293ce38b68f748b92db725f2e35996f4ca68e7957d496eefc13be23048cb09df625cb7956013d9fd387d29df8f9f2dc5677dbc5b498e8d38966f31993dd1c48f1096861f63fd20f96a9d53a3c65b922efeb27cb967e95896b299e5a31b467edc8ea716ce25a5294a76f049df62bcd66c232e33bf729345086cda2c7ab45a16e355278562536b593c6526aa9b63e4eb8af55f614999e47748b6efbd843a716ca5ac45b777c634e8240faf9e51d84de8716e4a4321d1626546878fba4df1b95f4ce9b92d3bedf7e27c4aa75aaf98cb89f4af6254d1ed14f72d83e3da522abe3ddbd583eabd611e3eb73132a62dba715da41fe54d6bcdfab95ba38e639b1add8a8723c1a3e1e21efc8d9ed6ec52957c9a7d9cefeb583dbcbf2541359f9e43e0b3f3b3f72a531eb906fb96e8e22afc2b53607531196e5fd5b445b2add13a93ce394a08b611afd85b647a9b103cd694a50e33c954ec2f73ecc6b36f2a9d48ea66f259fef8b80e21d799cc6555d66bbf7172af75ea367444b22af6e5faaf1b51b27abccf617b2da1)))
(br 125
(pk 8 22 0x16bdc77d7aca0d9f2fdefe41f54822d72e00efd9e8d9ec67bdcca5fa54781d8c9ee9f5535878c647f135a1ae53652977ee57ea8ef9f13e3504ce8e6869592e22a30f1f069cf8eb0793ca4fefce0d9b532a092bf546f7a0f9e52b3637399745e8faedecaa0d6b00c3d7a11730d2620902cc5155e08dede5420df89750e0f8da1a4a1e7b07c72d73e57ee506c033dd2d7816397932a12fe99af64326fd22d7eaab7db951712799d42d906d4c271b81cea2508ce2645d16c4b4275d6c2aafd2ddece3871715f0f86f7a7b53049bedcb7033dfe4f25d2742f727193)
(br 178
(br 119
(pk 8 22 0x97023d74a2c3e0fbec7ddd9e423696c6dd7e91e147e36f7873df0dee44719d609f2a13cd18654a627e3fba79536963745bf357c9fa845651bccb976b94224b79c0a11de3d3e9af1777e158182274aad2f236fa82367e876f78140cd138c157e8f5c8d101acfc31c06db3a42347e47c0abd4394d9c7d243d0bcee679047d2315cafd46457976cf5194630a3e2287bd2e60e7f7ba4df1b82c8ee3ba034a2bcb9f701f7dbc3701437ac7b795a026b6d0f467d125e6e2a6f3bd412195347a7)
(br 115
(pk 9 26 0xe784bd243a845d056d0947e7c8e0d835667b23b88dc1405543f6fb13a43fe8971fef8da9fa7069b473d58da718dbddc5d5082aac2b66699d3bee94bd4465a6239f6abbb0fbb30555836fd53392adfbc626683ec6a61e14b12fbc02fd01c7c52c6398c6c2b2468a1b46fbb90c4b765d9b69a8c4ff8c970f87818a43d72bf5745d28d8dc04d159b8bf4e554a789f7627f2e55967e64cf17542e9730ef88d1556e2730d81e0da652b33a5cf76d1b0133c4dcfa7225c7ddf36808ba0d9c6cd282ede6e247298d4bb3682fd4d174836b969c4e9f64774a841e43d50dc45f79ef733df9b7ea1f48671a1c43bb07c52e9cf28dcb809e7bea33103d6359e4698725971747c9795879b4e02bb5a0d3cd3ba4875092eda74cacb4f6050253976e4f74b873f7c03c40e7b294fbf4b55f3ec9d6f)
(br 105
(pk 8 22 0x1ba03fdededd3dfb93c86fd5d11b88a5c11689485de2a9bb4847f9b74227bc11e33de1e2288d768b045f605070af5976f60ac8fa331971f1ccbaa125c4bb1398c9baf60f791f72a1ec78dd7ebcd283c85059b6bf0ac5d5554b72a7b1fb90684f1a1ecfd81eda5871746e0d7bb12244456671d78bac38563e3eeec73958a972e53662a151bd8bf177df720fafd46c4b363705a50338d895c989d60d11866afdaec1a1e08d0a1c53844dd2e8d21c083eab2780caa940b972ab794eaa046f115083e5d12aacbb4518e45bd99ea12585d438de36173774e18d39cd04cf048cb270ae5c5d25c3d3e35df98a640e03a52f3af0ba036267448ae65602145ec7b4babe363fe7)
(br 143
(pk 7 22 0xa74a4533a0f23ae54cefaa8b2be826e078ef1f1a145ec45110066ee790e0fb4b0792c3770f67d76fa41faf095c52e3ec4ab84c4bb107ebebf0787b9f44fdcf07def5e0fa44bfb4107dec6e092af7cbfe92cdbfce069730ac1a52bf55f0b)
(pk 9 25 0x36bf43c7cc51b3d9343274be76b37c6e0f57c132e113ce0f91a98d63f56319f75e7490eef86551cab6b6f1568ef7a71ef2e4ac940607df8f8344a3e7a07a283efdfc70f4dc1f5946ef2e477482408f74ac428c10f5df01c8c1f6eba5ec39fe88879afd1b37c80d5f145460fb104cb8457e47c3a99df256f00c3e470687ba69c03af26bf4ef1dfac738dddb51b3ed098f948f23e354d72018f4354cc57fe71480d55721bdf3a4e6cfa82ef9b824fedba1cf65049bea10dde3fea7b92b781f0f37429de6ba6019bae69dda25222cf5a98f7e9f38c47bfa0a29bd1c873df1575bdc720a1e3186935af52b8a6541e6eea733344b2adb754b34a9c28f8bb473ce0b2f7277c8dd5b7e961be0a83e7793a6cdfa0477a2f5f7e4032372e95892ede49451ab011f9d8c0655ab36e9655eb1f1f6f39291c06bf7bd42c40555cbf7cab05a712ebbd74c250685f3dc9f98ab48cb9d2f667a9c8e6f9ace4a7a6b9dd1f6a62231829bb513c72691b9bbaa80c1fd65e653fe889cf25db54c3d3f)))))
(br 136
(pk 8 23 0x29c5ee7c8b637d40d283cb9e30dcc82e3106d89abcf318d511e9ccf175501069943b5cac4fe831ce8a3988183cc6e3438d131c26bfcc6b17391540c1ca731d78c45c8bb463c7b81c0d7e63e729cc4a70304e22311ca8f1943b0f6ac7bf731ec82e322dbf37b95f560190e35e7552e67cc21f5f093727b71a3d160fdb59a28f36b8f658a3deaeecab4f22db3c44eb5b183c228a79f744d06b640a9)
(pk 9 33 0x359ac3554a7fd3ecfd47e7b994ab4a069341ea68d82957fb4e273f5de0601d7c0f34d5491d64b4e73508f43949d1944e087f2bfa7ee1fb568e328b66890f59259e6455f84fd8136c71b37ec6e9c639ad3aa1032ad2f729eee786384cf078f4bf03af8b8fb1f74ebc175594f5c78d607ce392923ca73889c0ec653275abe8dec82e0e0c9c63ce1f5bdce56367a977da42b12cade721e5d7987bd232e158b647ee557e4bf9d1b2566c8a061265cf574486e322af34fb375e4b87a4e9ca568334e01ad33c7a077ba081d80e9d50b8d26af8e5b252f67babe679541f55ee35dbf5c48e346e2759e3ed35233f4093c0c1bb23dc6cf2643bc6a7e3c21d69ed3e0ec2d0afd0790cf60793d157621abe991c06c4e497b99d219ec050996ecb8a374e221df2e4933afedc67aaf8e4d66c8a035875aaf0a2202bb49b955529cfb2721926f6072957f74bf00b2e068f36c8a7792e5b5648c08c51c01cbcf868cb98aafc9574c33d682d79efb34ea1b9)))))))
(br 172
(br 112
(br 146
(pk 8 31 0x12f85e576f9acdbdd1b67d14596b952b6960df79865ce79aff4d6ef0debd1cc3b20b9896fba88e238b8105618f87923dfe5bcdd1341bb2652fe703e63d394cdf0bd4f2e79dd2171af79efaa3df5e07269b90c2fdd0a3be1a5e373bd4ecb51a8516e74de0ba68caaaed890bc7dc94f35abc86530b3e374cd26970fbcb0e37f9c8aaa09d3d68315a0273b85ee35e5e557c3a3203b170fd8e55e29c045caff7a7cdc4f53abd340d9f6ee1c848eafd37729a847264d7a13144fd172194cdca6052fb22d1c8381d6f3de120718f9c28973747ab)
(br 134
(pk 7 28 0x6125cce9a3705b7492fd77cbd2b12f706df294c8d643e8f242517a711c09d33e12b7492433336d68b630e2bab7691687dc70569759f88cefdf8f28fca86d724dc1b6eaa809c708d56676f4ccfce9747dddca8c712945261bde837920b072bd296104b12933d2f02f4693749f539fb6c1717b10a467be1ff2e6311cb2c95266d8bc66de195e82e67427248e87)
(pk 9 32 0x6f4acf797d961d84ce1eb79ca93fdf525ecfdef3cf04cce8664f3a7ce6b57dfacbd9f29acd7d2073bdfa5bcfbdc9eaad11b49b2b1bd3f5e954c255da57d1e480779fa23e624acdd27f7d14719bbdc979f555db76f4cb315302744b619e6c40ef76134495bbdf33c9e6d94f2bab0668bfabbf6375d867e7144926f2ad149e2a30f2ea70486fefa9d9b5529578dfa23ea31020fb8e0ffbd695662bd0f86695daa671fc8660e8dbacc9768255f03969e8667231ccf02f23e91d1971f3a57adf36c5b53310a978e34260ccb816b5336c515536af7ce778dc6f0d96fe46fdd1bdbe434ac1a9e1998854b2b8c19b26c7d54ce8faad1d32e4f09cde218965d161f4ef0d26f2240d811bdc7169bfde2e1985fe757b0e37010029596071997e906c8a19ee90c15d30dfc85ede74b6ca7df78e1476e5c9684730734fc3afc2aed0e0a8c40abb22bca4f15724da645ebd16dd243a864c4d077cbfcabeddba3350a5e99e528244b892ae7c43d512b1233556e8512bbe33d92dc9fee629347)))
(br 102
(br 119
(pk 9 32 0x12eb53b08dcb43357d58d2af8886233a966741ceb54fda32cb7491dfa1f4da8b795c55e4d39e244da3e1cfdbd62ca724cfd4c163776b7cc65791eaffd870221f611cbddc645315a353755db8da5aaf2bd9d3579c86e317d5fa47e8b0eaacdf0a5b811ff09dc758a24d189791ca7e90e76366d5f7b9851faac1ad4d7fbe42f3275bebccd1e39ac6e5b4e61310a3937c0ae8e59cf57c0a3a21db8d635a81ca9179596f757c5b13e9252efd0e99d1155b788fdd223f05a71dbb76a1b94599af757cc61f0ebce23f4319356fdbd04356621f23810c90176bb62f06e9c2736bdebf649458f59b39e1f7e8e70d55b772f4e35e33b687d4d168dc986e596bd6e0da761dc4da37d87633a3ee579c95fd271c8c2d810f831f9d7b9cde4d4af1f015bafd83fc4ff47378e6ac358e407a2424561dd28d9cd5fe7004cd689f9ab0e91a3fbb)
(br 109
(pk 7 19 0xb73275248a9c1e53b58d14f598cbce745efb2d58e27291a8cd19856b71cbddc39a7f464a6f07895250c3d239bfd22d47e0518d283dc448d37f83524ea7448940576a32103c4d9ced58e743c26fca21fe8b5167487eb0f351fa4c7ce2499bc6a2146d239382447f5e31a4c34fb038f4120f16fa4e7e7)
(br 111
(pk 8 28 0x33ade3efa4da5df68d94872c2520ae8a5c7d8fa1834364ba6a9867ef8d42b368da98b6fdaf29f4e710fca3ed1cb7e264fe71df7df48b69c6e5396c983eafbd2bc7dad0229086ce7f879871146d2e370de9ac75a02e901e4c7d8faf48e2757c3510ad0cd4cc7fe0cd6257868516db83d5a3e07f48351dc408909ff4dd2fcc152318e24b7c3e12468781fc44d43e307c6e041f1cf7a2d1b83ff424817eadc3efb1c642a60a9711c683dc7ce2482ba62470e2881e86534fc433cd07b84c718fa44d7e8538c35fa2d491c81df61a829089f7cee258f7bdfd6352558eb71d)
(pk 9 27 0x1562192b2119ebce8f1951a63eedc68666e06e4377e74b845ef0a6277ea2ce781d76c2578cd29fbffd6e192e89cfff0ea37197fdda223412b1c9719ffc5161ccf17e344484a77f87711bf60468d5e3933eac114baad4eaf1fd60f8121bdf3bfee6f12e111ce8b5379d9b0feb58f4e958783330fdf332674448a1bbe7da4c646b2e0e9e92e6f82416e6a74336aedef3bd56633ec35c63910eb4481c2465c7d8d13ac7db6dfa12cb9e877594b7fe77d652440d90a56108eaedc653af3f1fa29338fde0f1f4e31de6b71a4d9f634c667ff836fd1b8e31bbbefdffaf0e99d1125c2218e798c53f229297e6647e61a7febb091f7d79df93351bf2704f908457b0e4bfe8bf7a5c0b731cea647e616afd79d263e19e25f9d7ea2c6473bef08241a437ea2ddf5fd383e0e1d2537c3919d7db8518d4e4325cfbef813ef29ca749b110690c7d77aec3353544fb08bdf2b49a9064ffe75884563a98681))))
(br 97
(br 146
(br 115
(br 180
(pk 7 19 0xf8d9bb14a6a4b8ddb45246ecb015193e9e533f0bea26ce921bde8b1bbca4de30cd46e39191b248f41f43519783f6d9cd8a32f5a178f5424716c6ecb51aed9b973cb37c91c71eb2c19a8dbb6a887b26cb54e527706c2d48833f2d8ca3714dcbfe7f9345a66a772464a7cb6f017f40df4b7c4923ba248a7def59499f84db36330bd69ff1b37cd6c7)
(pk 9 37 0x196da32b3e94aec2a19527e39def3ed93b66a36ff55328b32ce428b121c74aac2731bf3bf718689192ad8e13c730988e49f856fcf0e193de929eb3f57c390e5d22b19a388e7fdfd08b661539e55636efaca5db8d0c8dd8e7967011e6fd3ce99729ccf9f9425347157fd5172a3d7e6337bba86fc2a2db8e315cab29e3aa99c9e971782743852fd84b943fe5421954f8b6a31949faa43869539d4c4463a584c2a7caa8b6a77247aa1050f96aacc9f644f152fd8b507c14eabb1aecb8cf22b327527ffbb8fb333cc6f8858e3df38757cd57e127ca782a9a19a702d30f5beaa2ac231cf957d89875f529f2c4f1d16c66de79314b4c5d961dd376ef965a630fffeee1f506fbb98c9a02a3489fb54056337cb38c3f6ca7b2ab293c2b2446e67ed92535a61d9f8c4d2914b68dca239d1ba97949b1b124146e246361f5519a9cbcd9338362cda8df145))
(br 125
(pk 7 20 0x58fc89ffa8abc6e634cab0e52974faca1502b7e9e2d8a8e1a619f9c632fc8a3765a5dfe626476fa6bc22b1b3dda0d27a90c915c4952ecdbabf5de0d2bf64a499fbf4af6d115c4cf51bcd44fd3361caf79cdc37631cfffc54ffa661c04e171325975119986bc3bc627e3718e1d36a7dd95e57bfd299e09318dd68f3bfc3e527f8a865c48d04d5)
(br 73
(pk 6 29 0x22d4fde14938aaa6373a0cdef99d1b0c7a1144958712e957e289e3bf4cf46d224598ddf6247399ffa9ce8288817ceb4c26e61658cb615a724f79d5f2a5d791d7ede5268c9e7e97101)
(br 119
(pk 8 27 0xd4b869459b6f26d378e413d18566a2dabe4387cffcb3fc08013a16242bf79b7ea403d384509bf5eff1f63e1b8165992acff199562fbf5a17f9dd20dd2c5a2365956046d459442f1585e6e04e34e787cc831abefafd96022d9c6342208d947d43e04adaf750086eeae21f5a5874723d06c5f532cf1d68566a5db7c28fb3beda04d7834fa9bc5e971f7e72d07cca0fe5afc6a0497936199f68649b288fb77c3605125e3836c3abcbba8899ba59dfe91ce04a90377e04e580f18dd2843036664dbf0cd154df9b0e159aa5cc2de61f2118ffa3321f5e27181a7)
(pk 8 26 0xce352e4b8b7bee759651ba2145a227fe157c7c75256176cd59632abe395c5e51b86e9a337e1f1e8cf4645e11445a6e3cb7cb856632a58cea6661dc46f38a33d4a55f95c49a334e1fe3e81c6e2188ad7123abe32c2cf0c533a70915634146ea15da7807ff038566f886947234fb0ea34d42b19b8e1c88967d3ffb5db318ca790901c344fe8a9c5b0a4baec6742b4a71d57c649b5e696637f8dfa4a702298d46d5ea106dfb127a297012798c12049b54fa4a960446e27ff6150243472fc43e90a1ba9ba2aa662d536f89e01fed1b247889eb1c949238d3c2a04023e7cd8d8165c3a071ebec337fabec48dc8e7f8884ff2ff3173f0ac91a661453272d0ae3df2847aa7389982a2316c8fe72f)))))
(br 134
(pk 8 23 0x1711d7f4c4f112fe842f4a330665e19a55fb95527e6de5f8352932aa17bcc51b629bc5cda4e38092e218b82edf87ff30e4f0890d0e193a4472f19f95ba85fdaada8bf7f9fede15832ad4bc9a4dacb5b984c2ea370494a5d96034ceffd1e69cf9df128bb984f470e50d57c3a07659deabaf31252fed96b7048e6a95e1a25fff8d579228ffd7a021583dff1de721a4f2ea4f4a67d1ce581f5f13cf122578e09b05e669585cc4a39b712bcb53bbfd7e170ac34bf5356244dfec31dd492528d84404e4d531993beff0adb6010d8c9ab1f10c4bfe9707d57f7dfdbf51b84e22c7d8908874cc32d4df0cd9e458b87ff3a7a07317eaa167d0887c3ac483a65355b84a0e1d6139319781b2e088fa2f52658bc94a5ef610903e2f39b137e9716cda520943ad)
(br 154
(pk 8 28 0x1f65da3bf329cc6ac6bfd8aba7330625edb57c92fec9e6dee316edb0f1be3301310b991b2040e6f96b92052f3ad782355b0a9afcdaaf269cc14642e770054e117339f9983ca71581b71cdf2e04e3316d3d1ae500dfba231ab14f6c45cb53115bc3d088795e8fc13afc054c4671c454732c1c6db525c1e076a6323d0b8cd2cb32dd47251a3b9271f0ff819d9a436323d5394e1191cee53cf8e6c9c251be239e32535164d3239cc6cfa023282a7c2e0cb5fb2aff3a0aef34e740d32ea190d0a11019367242e722bec2772f0775a144f3b5e2f48915fbd518e4c7fb13cc549ca875afffbf13c48bfb936bdc380a645effaa6c8bdc6bb0508d7a1dd25869c02a7296caadfebb3bc3605e9f9998bfda96e5799865ff05796a730a48e4ff9f010b94e625edb1f)
(br 166
(br 190
(pk 9 26 0xd1f5561c3da728c5c75af079e58479e6e7ec2663ce8c721ce8d4952d4200991c651bf2c9a13f1f170c7075329f09932fb4d92a584e520433ea975311c8ca54b2508ddb04e393d13fed23b0f2a2685c9a4055e0723b2ca7379f28d2eed81cc6375caaf08cdf768f596c3c9142475ea9a90e4f5df33cdb4a3a70576b097864fed4d4be54bfc392fb34c3a7e28971cbf47e2288c452d124af44d79a41c8ba8443a2b92cf3bea637c346e2e77c2e39d16da1ca69cf13f0d948eff6f6419a6a2638334a7c70be360d07cbf0e0be594c751f1b844349299f761f525021c8c91d9647e6fd797e1157f2445a711f94d50c584bc9730e3364a36bb1c8f86929724ed1125eabdeaf0f586983f966151d394e5f8e4cd9eb4ee0f8bc1752d914a9f0845eda1c33473b652e630df8ca333468c1f39b8e3386aa929cd4ea31182347e19bb6bd1a4a73a8e6a7db9f128f584df08ce6971c74ba3667438668e9f80f43d21cb5)
(br 69
(pk 7 20 0x2bcfd4edc2af05e9cf8e02aa2388fd4d92392f1941767ae50e4a721c5b33dccde4a6a6d8ca3311956177bb8ee329cd42e31cba872118f82e0e07cbdfaa604f8473b2a4022f8d8139783dc22f3725f644ea6aba757891f7815de5371c3b8f81cdf29d48e40a1f38e0fd331aaa369766ca6eca639df61923e8bad)
(br 58
(pk 7 24 0x354652be39e391f8a2c398d54e357ad068f88bc939264f49ef72788534e1df0979ef06d0a9b8e5197b7e048dbf404115aef3646ede1ddc7d3e1bad4a6a27e5a524ac22f4f3078e34bd4ee49de9f5087956e899e026aa75184662db)
(pk 9 28 0xf9875a39eca999eab178735187a809a5724db3b93cccb1f23f71987273152e3291d963e39249e6e2643d1918e495599e4399a9a842510e3e3d538781f56a12accccf534578e1752fd5938cab94d124b951eb648ea6c23976965bbee2413366f3f6db10e6a1679bc773f23f55b8e238bc0845611769721de3af5df41301d9a33733099e8fc8e07659c730a550a7e228091d765dd1c6ca30970ca3f21ceee6070ce8d01378ea61cb7b9f9288c3c7456abf2fcdb152dc515847a4b8e5e395fd2a30783dc21fe31146165a7ec551809344ee2172a5ba69c76d3ba55e7533e991cec954b549c6e7ea34b83cf8e658f5281f1e8d8931c25ca1f19f49be67a2c652bd1c1f320707f2c6c8fb9e77ca32f1d546c4e103b2d7639b6ccf5a03b09c8ef89c8a4d088c4be9c49bafe481b16e2023976a905157bdf84ef87d03afd94abc7267ad726a9dcbb71a8c7bcc8b643b09245e075092e32acb339c723f06e9fdfad1f1c4fda92864013279a854e809988a351396b94db5591ccc5eb9a5c9433bf55ae521cd4e34be12fc1c460f823626aa16c9c8b4173ba9a886e497109b0bb92632d2bdde7e96d38975aa41f05cbeac6f9d))))
(br 194
(pk 5 18 0x1d34ce5966f57c66dc32d103924b7039784e457e9d3843352311cbb48a52225a75)
(br 125
(pk 6 18 0x6c86de90c73245e918d3c9f4b59b0387707c949a8acd81db272626f9842474990496b080e3ea75e0498c225a6a1703abd9e0fd507ef1c49899f096bceaf43864dedc5b)
(br 178
(pk 9 34 0x1e87de48e1aaf0eb36cb038283cbcd1338c776c32acfab943acb518799e4774766cc40e3309fe49e63bd339e0d9c877279bc93f6faa83e0f8099c8eb943acd9becbe91ba50e70d5291cbccf21dfa8b31a36675e8e7c40df7def5305f89530f878e6cb57c141e66aa056f13f7784d7497811226efce1dc6ea63481df090263d0a332f13ea363285e94c61ea68db559b3bd16021e61d1bd3aac642fd1e98723ea319aa928f4c55f13dbea755831c8a77238e51b013532710c49f9978e06fa7f503c3495c6e759c6d55178e58bfa1d1705f4c4a7a33090c73120fb4f3219d59285e62fec2fa8c9b3b8f996df0e4363edbc32396a19dd8666a121904b3c3ec25ef439891dd7e6a67bb60db0866134e29d22735d93d8746c0ec26e1c9d125fbeaf01eacde3718d39dcbb4fdfd85edb35f3ad0f4df0f321c1b0d310f708ca1ca57e58675f0b895d27257c72c486a39df320f4cc096a63563ed569369767d7136828caedb2d5f06d5e623e0f319a7032639af7c872bfa45ea7371f64a31a72bd2e3ebb79c8717add9)
(pk 7 23 0x15e5cb85e7751ddc4f3b2c4d3956a4d96d972abc233318c081d5f1d15aefe5806980fa71112e55f7c23195323f218458b8c0e143d9f0672c5b62556075536dc4042e0acf0f4a43a070f33be955f33c5b64e5e6c9e3bc928cc5e721b6e233bb0ca7bcebe3b509f8a17b6788e437cbfec6aed1c864cca4cf2783c953cc5adf))))))))
(br 92
(br 115
(pk 9 21 0x2fc046556e268a5c8a2d33a997fe48a7481711b9fe472fb34966919a2efcb79e4534ccf178a47dd2f7731936a916b348de9c30ffee91bd9a4c5a89b4fa95661c8e053e2ae987ea9b4df4585eb46dd9169f54892cfc26ca345717e949fef74cab448ea14a1785e0230ffd1fb89bc55637238abfc9477458c9cf1f1b99e633a98a7d9783e778100ec8cfc9538971f2ca34327fcbd555667a9db2b41364572526aa8707c1a68cff4f3a02d6a9c0b677101144ff16f92f0bea895aac5eb5d45525688a894494df7252349a29e48a21ffa4cef4ca89be7e0e554177fd274b0e4d715388e5eaba62ad698c648e976cd145c404ce7d4f22d4ae2aa28a84df0e94f963eade01179b83ebfe3148a4c626e47150b1d69e98a4cbfc9cdb18f17e61390e3fd696c655f16d0963b792e8ea484c559546a139addc54e5bf485e7ab1d2617fe563b8aac86992697438bf21014badc5ede17ad4f)
(pk 8 32 0x64a4db174b0a47e13144c6af61d639cc111366f0aadc51434b837141b167f8355e86b77459b31a2ccf32b41369a092982a86f38a26f3fd2bcbb2579b9b45aaf5b81084a36cd248dc428602870fb1b987435af791cb7ab244da02f2935de2effcfbbd3fc42ce5b97886128b6ab21c7762a8c42fcc4e6f0abc9156ef3ad5e80d38de4a7248474d9011f65fd2e21b9f610bfc09c96f393d271a73be4c21043e5e2b1cab7a0cd1111d77fe2976826acab7f9f6f3a85bd4e0fad0b4fb1f79d960b048dcdeff295088529fe1367fa54badd63a8cff73378dcbf152a34d0c3457e731f45895966d8b6bd5349afd43e709b3fd4f923753f4cf85ee94f))
(br 115
(pk 9 26 0xc93ca973beefb3491facae2325c50c5322c7ddfb3481df34a7a43efa4dd5638d9a67c596a2e8b69dfa7299c7fddf055539eab5386c5aff55925766f48dc4d97d83d63aa9b53f8a0f9781f7bc0a728b6cf91baac395fa90c5a3717d391d2bfd1561b2d7245e6d8a9569a079920fe58dcea617788ed55f291b5bc0fb1c7dd503dfae78da5e1c853f67ce8828950c2247de28bd689a37239a829686f2b62b8d59df23935fe45e2ec8862d2f2ed926d8abc72d675fb06de507b8d16fd4fa46f78152e3e7bd530e29493e9a0fdd9166707aed237958a0d935c6638dc4bada727f887d8ff48aa31c7f9257dc7679d064b38fa52e35d98a466d19c7d4c33b273b2e19df6d937ca472bb5fb5ca755539fe557c31dced59b34e0b6ef09e2ca7369b94fa4fd053cace5e0ff125c8bbb7158e379f2ca2acef326f8693529058ca3923abecef74fb88362f554d09f88785774c5b36acac551ba273d424aabc921)
(br 109
(pk 8 22 0x1fe1f58e86975d8de1e7cd10a5790dd141537ba2402a7710caf2702ecd2f2a7fd122434fc974cfc48cca8fb04dff9c793d218ae8847e50d65d22fec1643a84c4957793f9c2ed0c542423f1507a46b1c052ff3492ee483e1e3e390c6ee23ec863739b92a155b89543c809a4694ab0889b488b975f5153a4773885abe2f7955fcd279dbe0fd389556136e21aa9b5d2374910c91257247d88884d7d7fc1f4fc4373cc55621fe38ef878fab0ef24a2fb1c07a47de57b152e43bbeff07dd8e7a4ad14ba5faab3cbf8e0ab159a415f77043e53b8454e0909b2d58e5b)
(br 103
(pk 7 20 0x431f3254e6de24ef35039a7efc822de044e71df6fee5308908fd4307c443ef3a39d43bb3e695b9c6ef1de3e5e6f95593c5e0710cbad10cfb6fba5e5168a97ced783e0e6a3ff115d8d7f1d4c9e3ec95a58bcef77edc779290ad2cbd20b4479d5327b4b3bdd35e76f941b392bc4d2a71f021de4253e8fbbef38b6ff8b)
(pk 9 34 0x315c653e25781078e607a7aaedcef2dc7ca6b4026d936531129fbc39e903ec703cb49ede3a78e1c026e33d51871f671e1c78fef111981e94c6089920f7cda881f4c1f4fb4f5a7cda71109c2a4388494d14ada5bde528b0be98b58838c97e3a993cf9a7d93c3c21cb39e6ee9268920f7bd2b09d4da5934c632a2c7c1b1b7ca3eebc8e76f1126d6f246d6975f38d6eaf1c9bc923ea2d47e472565bf1cda3c76964771370f935c97955f2de9ec873ce321ff38fa26f5324b148fc9e0fac50f2566ebf6066f46bde526ba41b23b8bbc1f03ddf1e677b9d50abda58dc8e3d0393de54ac9ae257d3ab055a4ecbde24ad7e64f07add29b3c93be2b13c5426d4d9c718a371cad5627079c63e9df1f3ecabaf27bde71d6bca4d62ba41f50792243bfc42b59c8f638a65aab76ff9ff6392925d247aa8607805a597de83ea673dc6375baacff1e74a424f23d7987ef9de6d2bcd9648ab09ffd8bfa53cdadc324c90e21719df2e559bad0c53215648b6b71b90c3c324910fbfb71b36a6af04bb442b4cdb6954ef437952326d38ffaa0f5fb6cbb57a473bc44a7d257f1bb))))))))
(br 112
(br 177
(pk 8 29 0x2865de55631ccf65bb493e4f8b46d818fe1c9f112f2118594824db33d2b3f8564313bd2bd091391f2f11caf39cbf695307cba177936e01a296e27de9e51f6b16d56f62ca8fb11cefc8232b79e7153ca054bb78b416dc2a4f137a4fe25f3bde0bd31fa01b3978549a8e2de5c6f79ff67c4b818c77bd5817b1c120daa9bc9e152d198b5ef7c4bb7c98d6943aeb33cfe2e0b7b94273553bceabb6d12feaaf4f9be3fde93dc979c4a3e033de142f7264c5d4385fd798b78960b50b2c55b78742aaf9fc166fbcef2ba228ba7dc5d16afd816bd55e52684ef3bbebb438146e8e12cde9e7191c43f7c47f3896239baa978355fc9359921)
(br 197
(br 111
(pk 8 29 0x21acc210a5955161d7d145a59ec37a5325bbd113a87faf9a7e8e835247cd37e33be324df363241442cdbbe490dad27934139df4fb12b5849eda06de5fb5f6e999b4f6e929cea15c625c49484e7f613112d5f06c9a0b0da97ce93278847c0cd5fb244c4a6c8a330cd6f5a6ee21d7d2298d44fe9357dd26f885e72d9e478edef39edd246eddb2796fafa43104deb753cbb7425d305efa430a46e7ce919bce488a2c3bf4f68d90d4e4e9b92ef29fac777021174890ed2c4b269be1497bf6a6f3a364937757cfe4f4993fd34227868734a333d9354cdaa124a361b8d4f90f5a4fca41006efb36b4690dda27a6836a6d9f725c6eed087f5d2f737757cda1f0ad7e9593a79edc3a6ed94ba4b9d21d37bd)
(br 105
(pk 8 29 0x1281631c2b2498afc8a734ac3f67453b4e05f2930674f6386173253136c1b02f75c61463e49fb1d7e931f1ec543df445bcb854163e645f59f41b4a0b5612ace5d26bf37c5be1c2a35ac9a4912dd1f533a289efce93199b4f1c1b598525d8749922fec3ad66d33c2e373dac77187d59feaec4a92cd92b6703e346e0b5619c5f7ca725edcef71846bf12de4bcd0e78e4533a935d9be49544971507efa7f66cf69e05cde1176ebe8b675cfa7b0d06a49bef3d105a5bf625a1156433dbab3eb12175093f29dccf52ac0c9755a7817a2378e926165384aa239bcdf4796f313d45443a092d859b3defd948a47c84a1256425d)
(pk 8 26 0xe90de9ae60be9617d2330e5b709c5b06d333bb7a0b757d794a37874c703be771764bb55f6f39518ec41b63bc9ac96bed5855b7afcf6edd64ea56376590496b753a1075efb7afae94386d37678a57d2fbc96e9ec956e5d1b6f4134841a6d20cba2c6eddefafa7bd614f9a6ce960d676e82b2fdcd93656ec4854198bafa9417327b2793a0976eb236225a59acd62e6eeed874dc972eaf5ef4e33eb9d0fa4d338b85d6586fdf5399fadee77d3aa11b429fad586ee4b9e074dd560b50bdc14c945b921b5ebbc05664e94a36b0bf50d21f49a7f67d08cddce782d7f7d2c7ab1b4845d17696f38363e6b3cb5f7cb7e499742f733d7a37d592e3e6bd2c1b4e219f)))
(br 192
(br 146
(pk 8 27 0x95975d161def795980b4b7baa8bc30d7a380aa9d5ef625ef4db29f29b3de9852862cbb299bc9ac7438b6dd2ceaccb0a7e4bcb30a9f473f99e77bf57682e635673aab7513c1712053cd596c9f152aebe71ec949daa6e85bce491da5aad512cd4dba0929d9174c9e5269da5e21d8b6414653e1543105bde73a22aaa1bcf969569e8d84de3dd176dfe4fd719746202648c853b42add6cd31bc9e15e4843f242e737951b65ef19aad420adda887c0bf9534fb74863339b2750b9f82cc48aa35447d6c71a410cdee8e208bfeaaf06fad5f2f028f8a7af0b1512f3d5eeabed0bdd49fc48172cf22f3fbdefd3d585ad691612d902f56a6dbc83c927c150f7d)
(pk 9 24 0x64174d79ce5579d5add4c3321dada5af30d5b8dde70a6cde8ba0ab726b4b27b12bdbea994bced90b8f83703266c82addef49b4b2a9b9bef384a0437becf93fca05b6f050cefa1caa604f34015b295bcab9f4982f4dcfc8a1f518fa819597a9fe486653968462d8cbb491dac0adc1743b936396e1bde74facbed7ccf7456e6ebe90c92871bfdcbec997d2fa6f3aa4fca9e06d326bf566435f429e4eaed6f874bede9263eb1c0a1f58e4f4993ab75a24466474acc54dca8876f5b9fc3a2e66c0eb3a6e6fb5af379d63af4b6792e9789f58e35b2cb3ab584e326746658e870b8ba2da4fa421ec713f1d23bdd96d9053a6ecde01ed16ce99319559b62eafb4216f90f8a45ec412b7150036695560bc093ef3968c54a48a7de4138d1cdc5a521a4dbb10e58f4df9106af75bc67443f94fcab7bd14177453ef7db93e2476726cafa8fabdeaad2d161a146f794fd174f1b516b31b9ef565d8d7905291cedf641a3e437ddb7a625376ddd15d8153ea20bc15bab316def71b793e4c6f2efa22d988a82b7bdf))
(br 151
(pk 4 12 0x66737bb2edc3e4f50ac709d260355)
(br 136
(pk 8 31 0x1c619b157cda31f2a2c9ac261ea8e4e3b2c9e43b6f7b9341652fd588e5845ae3b126fb2c060d1f3ca1acb744064d027968d295664e6fe73584831c3a2d664fcf3209f9c8a4d48c289105a146e4f65b24c4d1861c2e4e09af0113f6734b372e2459c33dd57de555b7530281aa762de18b7a527e6d93433f271c270fa9ec95e6f79c37d5aa87d295317f78defe0ac2dc562d934c7cf2eaa453d99dc89244db535d9249e7f151bd856ed957d968e25ce76e6dbd14b64348b60cfd6391e4c0a0b91caf5db16f36d46b321)
(pk 8 26 0x3773ac5b2debd7973f27bce3e39a222b6c16b3f35db9b3960dec75782415b2d62dd185b931bc54697b32306abc9f7d02b56af4d17d268b96a8c8aa69327e0624add2b3bb80ae4998593c5be73f84ebd0176e0a1708ce39fc5415aa052524d781625174d04b6e34dbb2251cedc96932ac522e1744e0abd193b2a76259625e7e1988d46155b9fd2631c166ddf40b1b74e063ea11ccc4453a2d9e3724329cfcbcede0f974824b058072c330936474e8d5196d67705a38eaa6e48a4960905acd3c824332c6825260b59850ebb2cb598a277a0b9fa8c9e9305825e45d238975e1eee8ede8b5f43a1f398c42957c6e7ea3696af79c9eb3a721))))))
(br 177
(br 102
(pk 9 28 0xef5b9489f8fb24429d121360f249fce977bf47c078c60f8b3f8ee3fce8a6ecaa721f7cea0abc9a39e738d37c136fd5fa3f3f5bc77e9d58df57a99de73c7d8d1bb878a366252937f9c2583e15dbafc4b9ec693a0f83e64df41633a9df13947fef3a52fcd46585a553310e90839d1b48a4c352c1583e4bbc7292752b364fd834ea6383ecf37904751f37c3ed8c2de71c9fc6352678f68d99d4c73a14a5e797cd123eca4c766f0e1f614344412085df793554b7bcc43e3930e25a56970a0d7da99ceb38ea1b7e9df39c3a28dd3ea740bef3fb9d3ed8c4ec589d3ee4c6be709655f7c248bcdd7ad0a348a291f85625928668b662937bc452179cdc0ff916d666aa6af37c16f3873f20bff37cb299a46753f04aa599e521d16cc457ffbf96e5d3dbceb44a5e8d02f90484ec38b64779df61aa53109dee250bb1cb70f8956bfde79f0ff97310892f4dac7748c4e723a99b76e4b3fc3a7ffca75d4b7187ff7333cea433da7dbc78ee8909e70fd53cf2635ad14828248e82fb2a2521e22d79bc1ca94d3fc44af3ad35502fcfdf2f)
(br 92
(br 125
(pk 7 23 0x22b1dadda42e31c066b25e22d8baa17ea67a4dccb5c4c933b366306d4cdab949a29aa1685d7b5ff8061731b2cb576f632422afa2cda31c03f9ab32d372a9cdbc1537ba824a30589aa62213a4dc49ef73daf5e759a741b42c0cbf6b54d7a1bc993cea3ad082566f3a1c551cf19daf3765ddbdc4fb8f4421d6dd8baa6343767836c736816124f21)
(br 115
(pk 8 24 0x2c0d28c98b148ae27b7e96ecb3fa09b60338f90c85988ba3e0fd323928c99e6f91453c4b472779a47d46b1edc921398df8b65bd090e3f54c0c399f3d968cb7aac37fec98523e471505fb5b874fcbafc6ea631f49144ef106bd89d13ab4bc4888930ee26745ecfa3ba4cc60d4b531ce377d8d65ee9473f43484d6c587a1f417bb15c516a61ce9d6d1b6412f150bc1cc2efc4ffc8db263e9750a0956994dd41f794a7ed59639b438e953a0d8b33d554d56b42b51ff)
(pk 9 31 0x9ab32ccdc4a3716d424755937f5a58a205aec73ad4b0aba40b1afdaf458a6a8125226c26d5d337c39db8e9b74aab12d052621c7a7561ce6e34210b7857ce156f7531eba37677875f7096b1c2d3e7b8a8d2bc7484a49d5b877bb28ea2f7afc8a3fd542622d8e417b2aa1854735ebf62ea9a7cfb66d161eec75d8f7a75d15fac7af4caa995f54af972a299a57ba33e6329974684ed78964541c5299e94ff8d637ff12de4420b055ed3e7d8b2d78d2dcba0921c5fa8504fbff12cde7b5b854c729110e71c8161502e8de779313fc96b71a5fc58c652bf4a3991495167b79d3a2e8f8bb373d9fe5d5510bdc3e1bd5b3d698a7b1966d639bdad6e8b554f02c1f12d8e2d5fbdcfe63239ce8d4ffc5fac7ff3d9085af69e4f87c9e4fadf2398454a166887f0baf247729871131531683efbb1cd61f285683efbf21ce37bd03fac1a5d4fb73c8f79fb76f3ce4a5b498f3fe674f2de4309b62af5638e4228e3a55fffb0e62416f21d8a4f5aa69379d3a2e5b7150133e4eb5d52f)))
(br 125
(pk 7 25 0x7fafc3ec90d258e72438f4df3f98c2243bc9b2bebe5e98e4d519b412550c739b71a0c71a0d1f16d3efd5499e751b55e57ca432774584484ef3b88271f4f8d22d8c5f9fcee3d1955fe743ba1cbd6783ebd0a94ba8679dd179657a984dd834b3e22e7faf593afc2327acab89ed5f019ffe56e9d)
(br 115
(pk 8 23 0x551796e547be71f133acd76a60189a2f05970d5083d3e6f710a99d4d2239e1537118f39b38d666a1f597be9e0fa1c2cedd4c5b37d4639ff9d55446cb3ca1d4253d258f8a2ad766703f89cd3fe338abe5df4fb8e476ea65bbbe9e7fa1c4f5b9aaf31523f09e43bfc2a5ededb0061e7eaaffac73f67d425bf103c54a89b976e267c58a49fd226ae5a627855a89e55efb7aaefce91ffd25d854b9be999f534b1c4e15299b92f514ff298c92b7a67d82737208a934fde8806e62e9789a01b9ba563829d57ed8a344ea2cc6bf26bbe94efb9eaa3ec4e873bbfa56509ca16a2e988c85548349a2cb4c150a9f7445d2f037ef33a2ce426cbf1014fb3fa4d97ad09bd2c527bf47f325a31f941b2e3bf89ff3e3199dcf0297851153fffb1de277f6a9e4ba3f87)
(br 111
(pk 8 28 0x8fe6e527ebc5d0f9cd638dbff078036d8069fa74ff7348f21a470cadb884879183ef294731ceca273d4b119149f8f7fc11d0b27267ee957c5d7148c1e4af387432a4f753a4f2db0ca9a825231cbce0f2d82704e0571d692ea765029c91dc5d291bce0f12a7826099fe52c1aff2d36acc920d373c93f07aa279b1c6a5b508ba212dffc32a794b4fb7e29a3ac737c6f392d1cc39fd3aa9ae526ffb8bce04da7a461e1e4061393ff5d5235babe473f442bf239c989340ff3ba5052f7c0dfa6dd5e6790efd0456e3e4e8877577ef40f7f88563a5c3f54790653903471b9fd2e5b879ccb71f553a98948b6ff15)
(pk 9 31 0x7fe1c9548d1c90e61c7281fe759bf54c4d3bc36bc093fc6e58ef79d9e29aa023e95fe7d069dc779ca0a4d8f9a5a2c1eda79c39c7c87411dcf3909bcfd45566fd0544a9a6e093f70ea629f48ef5f7673aaf32fa43eea57aa9283485fa598484287353781e2affef91613a6e9f3bc667ffe037937adcc42291066ad7ebf69374c4eb50a2f6667ebfef886675363122fb13a7218d2225a84243384522975e699f5427733f7bd2ea62e89b1e6fc950e3242446564afdd58c9e889dfd0dcbaf79f6f3877151921b7cd0dd8c15cfa31aac2473870dd3b5615255b9becb2ed9eed9cd4b7224ff322e9de244ca39192129f06d9f5cebf4c673b36411d5514eba2091d79d1c99e0d320a9bc5822ff718966f7bc4e9ba2c4eb6cf78452e373bf047277b8df35178709d22b2dd51615884235f90e4fa61cbecc38a85af2913a7bd2ebb251d53a26c0a1e0d7f3ec0a109e7fd3ecce250fef9a89677d76db0e71525c1ebf7795f4d222448fc2b29a2efd489d36eca886fec2a25dcd5ee89287354ce2cc28c7e7f44e99a44ea948837ce3a9c6155133bf554a499a8b7781b7d9fc596bfdf8713483e7cbb2e8fad))))))
(br 99
(pk 0 0 0x0)
(br 105
(br 119
(pk 6 13 0x1a7f88abc2d396595b364ba1817dc7f7b1ee4c33744d47b763d812deaca7d6b45a4ce792aacfe026d1f)
(pk 9 30 0xb7456146cc97ea1d8ee3d311984ffeb377ce794eb711ff16c4faab24acc3b9bbfb3de15abdee39d7d59bfb252e82ef912c16b755bbe4afc71cfc6fd3fc77f7cd665431a25674218cfdf1b8d79def7ecaca777d49adb44ac6c581e77c273a273caf1dd9235fa8bff12d58925b33a0346ec39335dfd6ef79d2b27d1ab7c172e2181f16120b7ff35af1999d514acda0f7e8d04bec2bcddd1ff931fe0f379d544debcda39c722e94825d1bb0c382d9f43eef46ca4452b3ed26bb4590c1a19759244395879b760bef94c22bb3ed26490904eefcb8ebee03d0d1b744516d630dd76f76b57e6c2bc458965afa3315ed609bac70fbce7da5d4c34771c8fb8b24c240956088db63afab77f864b69452ef39bbd9e77fbdee312adc4b13e98a9b8c53c1339d221d16d767b03ef3cba2dfaaf0cdefafa311ebde1f0e86b9d3eca887a098c82673bf1dfa2d891a7650f677a9bbf5f265dbf4f64316cbbef8da51639dfa439725df72b104c739cea452b0d4590c6f2dcb9eca68bef94e4c7d30e6197056a88d333faf3fcdc123cdb96514587318dd2ffebe99da70e72fdf06fe8ef1d2bcfb2d8f35e0b6f8885))
(pk 8 22 0x376b649ba5049486e2581156667f65fe85ba709c8425578105a9d164305095477d376ac38deec2239056b71b2dd2637e3183e03563974a9c37d76e2f4dc07fc138ddb44a09350e9b5be256591c11ffc689c1233a5b36df9b270ad7e259aaad1f94e47e3fe9f2c05ee08d97761f2eeac8b8d827c813eb3680bdc7e9ed5b78014b57e714de7af5f5e49126f8d6ac3f264baf41aafab07fc9576e5ef4bfdee6b6f8af21f396595847af12dd2cb7ebdd1f88fdb4ff9373c112932687df35513774590d4e0ad651)))))))))
(br 143
(br 134
(br 127
(pk 8 28 0x498dde56f4c43676e9c61e4a76eb057eb489356efd4d136bfb3762ff95f3e09cdb2e22d589345258da77e9a7c1b48d1b17314446bfd0799c6edd7cd5359b8c9aef986ff6ebbec66bed3fd29ff047feb259134133d0ecd7550e77c1f160d9f22644eab58ba91adfec64f0ac946336a3b9d7457ae22536b383622d50db179f3989ec21fd205fa4f9a82abe533d7ec67e961b86c9a779d33e6975f29a27ee3ca6ffa36e18db57723185c87d6b70fa0b4acbf430d5cb7473a36a66ae225846260b98d2b3562ae52ee3fe6bd2c21dbb139f18dde2262ffa5b98cd6bd26ab06c7abc82453b72908c27edb14873c92ccec255d7cb7a3619faab12cc96db2c43ba924b70730ca56eafafcdb7eb148765ff8d6ea6655c99db27b55cd51f)
(br 117
(br 167
(pk 7 19 0x31defdf1c8a59ed6112aad10ee6a7ad8a9f3986824c54f5e83cefd5922e23e33dee6b1f93155ac44964faadc6d6949f05aaddf31251c8dd266f08b0d78558fcfb098cdf4e558922f722971a1)
(pk 9 29 0x3f41714a1b75c4da0beb19ce45a4a0b48d3cd7da2d0fef8961b83ead0586abea7795da52c5438938b0daf02f6e4abd4990e0b6194896af459dfedc2168dffe98ab61a911045faa9c2ef2b187f4ac86a68dbf376c4b619a82d6e522e3fd798c220492d59563472a7711f0ea71b7b892bf35bb752312a78af8baac351b598df58135de9fc023e1bcf9ad0c555a6355bdd5f358f82d8444ab4fd382e8bb92dd0c048ec31753a46f79ace44392a783cd6925585956be5b8f8867793d56a4d6f782ca5fe02674511bc98a42f9b3df8af459ebb92e49e3127eb4983ce695e87f078ba4cea4757d4ebd0d55f74fc0ba1a9c5bad5691b6cd62934472c37949a21c7d2b36a1b8cf8b486ab1beef7cab4f8439bd9eb78b5eb08e59b31d7df80f2dd67f57bf452ed8b6457ea4d938ee7fefbdcb71694f7dfe37b8ef7b2c8e7f94bf8bcd4e18b9acafbfb59593adc273c71dc5dc4fe1590d96dda6149fd7e2e3e115493ef4170ea2e06e402f23b62fdf57af5283e6aa17fb757a530fc99b49eaf71088dc2c5a1dffd4273278a5bc62d47f57c98fe17a63fdfc2f8601b93be96aca607dfc7a43531fc6f26c53537b0c5dba8707))
(br 115
(br 174
(pk 6 19 0xc3238f4daab7b968bc044bc38d53de509cb75b954ac6aff7ba578a678cce609dae8716bd967df2561)
(pk 9 29 0x6b2cce4394f50a2dc67b1baa9b4e6791f3a6dc1f3abf8edadc67d5eb3dabe4750eb83e50a59f24c5ef2b35b9fd6407621c96e3e4b0073fafccf39e1c04eaaa4fd960d9b68a872dc43add42fec234133c2b19bdd54b76b4c3e272ccb7d63b9fcc40b1f3ffb48c7ae25bbe50a1cd74f25cf48e0f4f9ed48c5ac3e0feb9af426d8d6acb273ddf013dad06a5fad8a678cc2f1d3ffbe0203a380ec4ff526b4f3d9e52ca1c05b5237fe597190daeef809e3afd547d49e43ad2ac97fa1cd0e14f9bf0ace323f7cdb6b8b63d3a8476d46c07590bc09d4f2331ca094875daa1d63bfe59c33b7037ef01b2f39e6d3abb7a4438b42f5d288ef617b5b5cdb72a13b2c118382cfe3e3beea0bdd514751adc71b9b466e92f017bd29dff29ad64f2a67e6e28a568dbca497bd96591642ce787d66cf74fa038da7aa138e47674863ca5e597be2c75779872a2945e826dbc8467b62012c9cf039edbb886efa9d52fdba404b223a2b3951551e9df597f76ff9043d31015521964e61b36dae6d09c8e7f83905fcbfa13dd585ad6a1769352aa91c04b24bb911daeaf87d5659079ae1))
(pk 8 31 0x1e5e50a7b89de67369ae2c73ae7ab8bca8d9a9b5feb762a082c4392d16a74f9d2b277b76990c4f7b559481e079e549fc12678fa4cf6cda84872798d4cc4de07aa6b03b89643aab53aaa4c867b5ea366e19ed6cb0d04f041d6d2be0e4fd539e4bbbca4a7590f6acdee58425eddfea73e2590cb97b49b8c25d7d63fd29ec73abdde17ee82fa7472e44b25aa10eb771a98b77eaf27b0825042b6e9bca42f47399a896cf12894bc8e390b1162f4a7b1d02c3cb20712b1ad13ef2bf3378964f0798c4107d65e0445ed))))
(br 166
(br 152
(br 174
(pk 8 29 0x31dfa8bd9f69b62596f761863bfa02682536ef9de7b1c875262f4fd38c55d75366bc0354a6d9ea65fb8ed7d46da9afda9130e56245ea6aa8271cd72772a13eef9c9684e7538e5dfacc5eaf039aead043c5a410f73082713bf550f4bf76ce48eafbdcea71cb598bc0e1e5fd794fb28273689ac7213b64f6e30e96c31f7a119eaeaacf677cf62e1ecb6d467d3b64a46dd09cc661df0d1433dab647a7544d5e02afb0d013679a099b605125bc389d26aa826e5452c19fa9b57def422ab0cda609b6d908c8ed9a71d93b447b96cd136d145ae64b)
(br 186
(pk 8 22 0xa73b6a4cb18d1c59140ae8d3abd695689b8a974abe27ecf364095451ae87462d6851ab3e144fd451727c4517cb29a849f836dd5e67314dc4d6aba6fac4fd393f50aa82c45172f14d8b838fe551717596dd2d0b7b74e2d4fc35d3bf8091e2629bd977d7a2e86aba370d85a5e0e7316d79fbb8ae8bd8a9e0ab448631357dfa915ee393589d655e8a7567c16c5eacab0bad2a979efaf204f2c31cbd7417d93992c67a1d968a68c1b17416f71eb2cc572abce7c9)
(br 160
(pk 5 23 0x6dd0a280d0137ea32e1989e38db7b59b6693f38e977b9d4feaf238bc2341)
(br 210
(pk 8 24 0x142bd4fdf9da93e9073d5ee5fad898fe6649a38a4b2b9b942fd467b1ec983d7c171fea86ce9710133c0c2ac16262c9b45d668b5edfaba77285d41705fa4bc37af01d134fabd5dcb07f536cfcb519a21cd5d3889e59ad4bdcdb0d20b5ca848eaeaf4f62e83675e30a62dad97db2e50ef56dd5e9ed720aaf82e44fb6cfa76dfc89c09b6546a4347f7524def5493cb2274e2f57e1846a5a933f580eb41b598bc3c39f1351968bd964f889ed5eb9e4803074f34a09a84075aaea7dc919bb6d973)
(pk 8 24 0x2e3f851930121df6c4c1b2bcbc28a9a4c06a851b33b69306d728be8c23aae27c603c5926ea498b75b8e9d4693624fedd73f4b9cf71aad939ea027544d691d880603d262e0f8665d74077f41f920a3547f725b625eaa7e0236e7c311dcfe112198ea85ffb1f539209dcf4f828dba300d5966c892ac1ca727131472663ba499744346dba3d0d5e8bad60f7cd2bf5d59a98fa86c08989a3137245d06f8c73f62c9c93a6d4e0fb9548c3714580ba42ea4ddd4eedbdceaaf0a72662a4745fb207556244db2f626882c3907169b92ebf713445d727f05f0d5f04e031be5873c61697879725a6b63135745a6267ae7923dc4e1474e2755b273d4162d85d5f61dca0ecd35ecb98899cfeaa96180b89c9f7178ff5e750bb461cb98e4dff6d5f39fb11a39618e68c1a1)))))
(br 177
(br 125
(pk 7 21 0x1b882912fb93fb58fdd754172ca3a8da2cfe1394b8d30b92f1784cd65551ae54c99e4a62ef73daf371af58c527f551aa7875e845c6bf3f93348a959578b149fa8c9a731fee572d7462d351a2d7208eb0bc4c39eb76ba75e26ad)
(br 127
(pk 7 18 0x2cd4c6e319cdbc7382a2cfe065271899c5bc1b149b8e3a518789a36ce53aa2e17efea47776c973e9135555bddd2a61e0bb14da0a4d696b31fd56ac1bb2a6b05dde0da8ca64c1a45bbf8fe6ebf344969b3ed79a2a15e69b681364e0b09c63bdc68c99fdcfd46064b04d66b5562a5c77171f0feceabb9)
(br 117
(pk 8 20 0xa5beb7109dee755957955f6181d8e774b37e56e0377f488a395e8959545806be29749dc931de133599de5d403146eb26af879add721676c01d6bf0f3f27494c982dddc14815ba2fb65a1f269299d632e5afbe49e58b8edaa8045f5878a33a82e8ab357b88a3261dcf4e64a6d8e7ab05c45afafc22e3578a4dc860f77c150ed6e29138010317ab21dbcab0e54766aa77d5eb5fa1f14dd5ba5fa0b5dacfcdb11956a36ec999c5207dbb78ceadd574c03438d74dc516711716e3f7d2fd0f95eb4e957c44b7519687c3d14932e8958b8baf2abb97f)
(pk 8 32 0x3b6a6c3eb9378ee78ef2b36c322bc81d8162cfe51d7d547fe900d5f76c3ccfe82a167d29a6426e7b2dd1518db7324ff56e1de7d6cc7525d4d3e905db1d29a5ce7a8eaddfc38a5b43ba8c1dedba556944ba908d56ef8bea956932921ad1fcefd51dd93adc7c23e1cb416e22d020df0f72873c3ac8b5de6ee49d30dddcc93717bf0ee79872dab1cd2ea6a6cdeda20b2e9956d6510a44d8f805699ea946f783fd2e2ab4a61cf233f4a2c16ab5db8b0e96ce36399c7748e639f95de1c39f9973d9cf3bc2f0261d4df7c0b6d05fdfaaab3770bc05d2ccfd2ece07d047ac32f76def3a68d6ecf34b726b00a167f0fa09b6a171cd4bce63fe2bde3fa91cead54ce6be923cec5ce91cd783a338b868694100d505dfcde055aab3770f))))
(br 127
(br 192
(pk 8 25 0x7255419a72c7b4c0349ba87b6632eae6d9e6367d1bf0c16ab2398948afabd0e0d8e9a6d7c961aaa7e756246389fd9ae4db05b2776d8606626a0f3f56f2aa3807565b97ef5abea5fc6f4a531295e4a07c90f5bcd4d68e250f5098a8c67a918b9372f7ed1da4fc37924a0dbdce675318a586f29c90374d55cb741764aa3e7137807addf1b65c8b6b4bc994ea986a489928f89752c40336b9fa84e6454faab5957f79257c6e521b2aa36a68b3182dee1f3a9d2520b43b21deedbb26b550fd594d568bb917)
(br 212
(pk 8 25 0xafb56182c73c9657f935484e26cd9ad9c2e57e2cc3046a83f14bf6abb946792ddf52f704b73351f0a29f871a9ab6233f2c7338df343ebfb876caf5ba375cdaccf73f7933534383e65a2a841eab76cc5d46212d16bc453988f860b10f5f0f88c01b19e428d37559391b286a92c1a1e6bdd18c6353c67e95f4db316458bb78de76ebef7658eec4828f16788bdf22ebc8b0b27e6cd0186b2d544b46cd41ee76e29f249f8cd7a1183c53c55eef9ce084defa089617257c9b9)
(pk 9 28 0x1353db737babe458d20f337562914eb3798c5c35bfb9e584b71a63dc5c0c76e2cab7f1fdbd866273af06ede1707948ca0df68b353146dc9fb506903db2c4a9b794ae5a5dca16d5e3fb9c10693bd9652a377c63935eed2c1b56af8c7fa4ed06bd282e6b637eabc35560a3e3189f7e83f7ad28ba84f79312d7c4ac4fe1b6acfe0fdeb821df73962e51757d566bcb3fec9966b76a8dd25592cc417b932cdcc3076955e67a4cfe4fd43fa88a33f2d5f1386188c0cf2c45b11b1712c777bb4b624ab3d414a208f5226ecb18d0e4133308a660693d57c43e195704220621cb6cb31c38870bc1371a6f736945836cf325d9d8a1b851fad7d99cd2f785b1364132582fb3c655847ca8e3cf32282f86cb12d04a59b2451224bdd071d05c40e09d0b78ce12e9879544a4b5599e3e61862c36f12c0dcfc17cb51b641e82b94775)))
(br 122
(br 192
(pk 8 20 0x219b3dab346c35687c1f63d653cf815bb93f872ddacfe77e26a31712f51e7e1b65cbcd6a52f6a9b233b8a6b6305af25cfe4b8fe2e899af9d02f75fd93f5e25d88525ee56c5817975eacccf629ccc6a67f0e3d68b36cb9449a27f6eb153829575e3f8d0f86c76d544fa4eda5d7a43598362eaa87c142e1e04eb43ea11eb36736181daa8740b38e6bc33f9887c5d6e09d9e397488e1d6a3d4d6d4956e62198eb0c722e90d7af2b36e9a72f)
(pk 9 29 0x1acd6ab33e7ced8e99cbb35a589a9abe25c3749df13a841dcb19e39245c6f23d43a332f3a9e5292fef27eed9633c2cceab1dd9b76a0855b5b513b367565b8cc6ed7f749e8898ab48ad03b4a4b0142f0d44d669596b42fa6cab71c4ace25878ab3d528f9165397836670bc960ef1996270976ecdaa9b6e9b90956bbe0db0eb942d2f0ebb6a35d99866ab1f0be7c0597b68944bf7a26209987a12fde791997b2c5d410cc1746658bcee2e423518f4e4f5404c1668b12cd4d160f5521a027df3bed6ce94258ee0b4f969cdcaa59709705e4eee87673ccf2088c03a350b8eea0583a5ea11744b3133d06dc189c8697699eb9552d4289a0b51ae08f4d7141cb9bf81697965ce0b6c73e917238d7d2ef8722eb74cf768cd4e827f50b165ccea4b7338e576bd38e1a8b0726b0e75a36d3174b2e8986339af0960ec176a76d487a2755769e5db4e2914f6f148b072bbea659b39c703b1762abc270eaabb4ee19a9cd44b6d84b7f7483a5e47d9))
(br 117
(br 192
(br 125
(pk 6 20 0xed2e943acaf8b8e7a90d518e4c4d41e43b578683d4694f2de3fbb76463b715faf9d14d538fe9d28b09dfaabee6b5ab9)
(br 118
(pk 6 19 0x873159803afa9256b23fe96296300f9417ef8078a3af6c7223d3bdcb935a9ab1acdebc2e85c07966b21c7ca6ed7bc06017a9dfb92c85d680402d16f)
(pk 9 29 0x2d43045663f8f8775255ec80c4971d305e378a05d0f9f914e34a3140c2ee9f245e9646cb422af55b18f84e67abe52ed0886925568266d6c8b366ccd7bc434590e4afdaa73a1407be22c4a8b395f3df435357cb26d550945c0805b605110054f8f8a360db76bde52139f564eb75b3ede32cffe4f561adc16472ad89574ee9ed80a9f0bb7a9ba55e6e11687871ceed3be924d50b367785a86af922cd91cef7198c6f5e77db484411aa0fd3314178be237a13238174ff64fee9df5545aadf35798ab435a55d7914ab032442266c087c3cc5bd3c85ee4a6e37e82809744a30f574ee748ecb57dd2213c3a929c1d82ecf05e9956a66e2d0f0d6ad3e57e9ba4a774e383e8710ec564eeda8d42c37138db8cf6d887e92be771c70f57af4e7ea376da9d26e1bcd2c44fcf5c4ab3bae5d2a3a70cf17cb32d1c4fad55bb6e9dd7f1fdad5c9141ea13533c8701957b2a6710153da0443efeab1c9482809b6a339b2cd1250f3f201f3ecf015b86f5653afa845a2e53f138c8d9ea85e548b765bc1b8108abc3e1bd32eeb)))
(pk 9 31 0x1cc45b70f2fe8750a7e45d78ffb2ab058fe1cdfc2fe5b2a4f206e20694531b6436be1150fee2bee6ea1cd48698db23f8f9d5eeaf0586955e196e7221fb4b7a714dd7adced9f0b8737fef87c160a8131dc4b62a872c3316c736baf8e406f2ed5388c76adc72b4930305abe76d4fa4d756170a3c924cffc44b0fa85a986e7eb2a7551aad966a353953bb5883bb741e5307b446fc4b439e486267177baf5bbdf05e654b2a4b5782ed645d7cedbd556348f3c9458d1886903b12c5b3d4a466ed85d8cedd3a518abef2d9ac31fcc59fb33a0fa73c765851438159ee4bb5c44466d6e399f318ee620191407e4ef289219a2c9cd466234f9e775ee138e45bb24272b33eb195f8a1b88f68cf09db655d7c0a37317945a90c3f9af5994b164ced08f24a62e3185dda55a90f2ac967baad28175a62af9a276d5944ae5375488a5b2af641e6bdf6f))
(br 192
(pk 8 35 0x4f9dbdb33d26f72c9decb0599b4b97543ad6e0b659e59e67579a56bd7942f9335ee9de6e2d1f4e61de433173ab55f7962ce7895b425f5f686c0a29baccf24af56e0b6966d2ca2f8c1dc9f5b4e3a33c7c76a5e90b4f2b7a72f377535360453adcbce437179243486d6e9aa2d521234ecb18a1bca1f3bc720daf42f59530d3b75ba404dacdaa853b662f7219b4fe1b5610d49d402efa5d903605bdc5d0f8667a5ea312fef30ccdeec461d8a3a84cf188c7be1fcb1285b2f730bf70997ba2cb0cd33ceeef79cc3e87128b6cb0ef48c6dcefbc9550efe77c1d0d99e6d8bae922bca9173f502f2e94725305c75da56ee95084ed2cbccf05dcdacb4a634ffc9)
(pk 8 28 0x1871a293f9a23905e844399f5f79017532e7f622ddff2c4bada70e4391782e630e2e6eeab1f1de1705aadec43914cf0f8e473b705ebec31cf926cd82037697833451172dd2d9aa7310eba9c92ac36a275d9086165e076f28167252af89f8eb2c8b1f036ef35f7c5d7b85f8617f24e781d2f6b6d171ef097acda2e36f242f3765bde081b36ec8da375e82fa48234d65a61874172ee90f8d204d03398b6a37919a4c5d4fdf718ec3228dce78b80d8c705973905f361fab04b31971b8e45eedba67ce90bd6d3a5)))))))
(br 174
(br 127
(pk 8 18 0x6b038dd9601d7caf88a074c0329a2b3cbb0bb2f093e26e26eeb738c2b74626e38d1f90ef33b4776e9cd57589229629e02e10f14af32586e530496435f8c76e84c9ecb6b16c8757ca4074c5dbcacb3bdaea976c64f718c615145b8e52aa9043ab4c1504ea730322bf5071108d31224b3587a7d5e088199d16d97ea5c1123f628db36296b3c537d40b84453161718fd033732ebd22734892c2454b98deee20185c39874f2cd86460f03626d7d49ac1e0e7eb5acd06ae06d55166755de4a56ec2637bec886d7bbdf)
(br 152
(pk 9 32 0x5531c1b33cdac3177958417d92a96d595609665b6e9fdd7dca99e37078b6472c9faafbfb6cb56ba0969ccea2edd61025509eab5da0b559b640eb0b4affebde756cd398cdb22d8bc980feffb8fd0b56bf62576378994dfc72328f50ed72863562710f09136a35678b671c983bf7d69669c16f7cb3175201f4ea75b745b417ba9cf9b2353754a08107e4e2cc36aa9f29f5b275094db52d6e873eec32e1cd7954876e8a85ad09b5da5aacc3d91b98c143b9b62ea45aaff7cabe32afdcab755795f84fecdb4f16b0b3c9f82f614b0cee779ab741b41616cbdc44297b0bb9d57a5c1b5947b9fe48bcd9188f4e7df3a8e493e483c7b9f0fdaaaf49cfd39b25e327c3a614cf8bdb22216df983862ab27d399e750889c0162d912233efabc0ec0e726a8690bb2733ceab4390bb93965380abe1ceca53de84745205ca44eaf8ae45618f55e397bd84c2f6e4b64ab7f6a61e4e1fcb65e3dc9872523a0bb983b964a4b)
(br 171
(pk 8 24 0x298dcb5895b8caed8b7dc25754710d1f828cf0f9f169e8e422dbaacc63723f31dd79d84ef9895212a9dd7157a1d9e7b59649b36fdc435ad73e65879974c9e169dd4a1d8a5bb61edb80694c37ebcadeacf3277e3b56a4d9b2682804f27a6e635b813f952ab2ff883eccc376c7add33d967549bdc07e73ce246152606375db59681eab5bb3d875c02ab77cab76d487bfa55f90a40f9d97e58984a2901a09964ef7ba4efd860e5f2ed87b6e625b6cb00c875633cf2175e27c623f7b3b4521577b21d)
(br 167
(pk 8 27 0x82876280c5ce667bbe9f1cb88874f551c67d6eeff9f58551703ab06f56a6e331a85763921c689fef8793e940d95606b719e72d2cef36aa8874f2579d5e9f0a0bc0ddf2571fb89f43ee942f398cdb27915e4033bd764305790b9567fb32dc3bf9d9e0bf18cf393dc779349e2eabfd9faf398d17233cfbbdf35d318c63175f1307781afe108b3e177b0438545abd5513d6bf1dc05eec2b710e89c6c941e1add55ad27ce3ad6ef24a0fe4807b9d037bcf8a7139367b0527b8c3ea0bbec25363110ea138bc8fc9489ad032987aab44c0c8e14177b00d133957b92f7610d6e845e731c1a050c7175ca55ab49a7cefb3cdb8995759689bc93cc6cefcbbf53da9)
(br 87
(pk 7 21 0x728b7b565d66dbfb18d5eed02768a7be1479ef8a58ccd5c4db057784377fb9dab39f18886d7da2b93ccefd50388d84433d61a09b8ff63ff9054fa84dbab89a360397eefb67b4db43913e494cbd04f6dd)
(pk 9 29 0x6388a4c4f0a1722c67279283c5de716a92e5af9e7d922cab6b218babed929f25ca07c5ff645ee9e5bacdacd6eafbce527f15dac791757d355e6fdf0442e9371b2f3631bb5f05c273a91c0b0c61816c96887031ef690cd622352d9e7ab5b8021750b55279c1f3e18ecfa390f53e3901823b733ee5b3c33ceea461173fd59fd98f68065386793cd7b18c47a55f966d160a5376e2da7d5f36893e71d789c40c31d3ef7828c6b27fb36cfb8d75f55aaadc1487bbdfbf044a4c2727f10e7700dd45386b2abd5625b6c2aa380d13f3a9845ba44c09df8b1bd7d4279c3cb70d9b7ac5b3bd766be4bc9ba00c4758e4eb2c8dfca8da935bd8ab1321dee1426c4dee756e8e721d683cba89d0e2388708e2609c690bce4db33cdfc2f8d818273be076e18ea444c871385f1b7bd6926b32916c0647ef2d444c934707d7d4cefa2677795f9b657c7990f866b1cb0ddf30fdc744f7b1702f130127aab12f3bf500fdc3d5a3723a84db57a9a366b5677c351fcbfc91fbce33486559f44e11619edeeaf6ec107))))))
(br 178
(br 167
(br 198
(pk 8 24 0x1682bde52f3a7c0d3b509de0bb3e4f818efe4914d62e31c0379fdc2f0a50d78153eb50e3c97a7ca43c7bb3a940714bfa2c2e9dc4ce37ed593e21ca24f9692856bccdb6b0f3193ce3c64f888bab93d8b4bc0be7a7148a446ba259b61a3b8699f5589ff27ad393c7af9c3947a9e80627114722969da90382ca7631ea0513979ec3b73bf781713252ff88bc1383948b8cf07a760b3194aac5f5f01f3e123583c9f41631d79bb8440e4bcec179fae8f9ceafcbff38ee79c366db74d7727ba50728382ee4d7c0dd6cfab2a7f0392a91caa909de77258c97ae8e7626f74bb741e0a391e928691f03e230e52b14db0894956ba44d0fe40f277663df883f8ca5e71e43e7c09fdca4283e941f1103e9)
(br 180
(pk 7 20 0xf717a8cc5ea17fb9e7def383c393d47c2f8b50b279f1c69c1f131ea3d6aa938d75c93951e81d72451c9a2be3846a359f8bc7bc7d42fd48aa30357576022e03859e439bf5c9efba6e8783b9e80e2b119ef938a1f70be904fda7ce47a6279dea0e7c8180b272261e3d54b36039b6a9db7901f59785e160f46979ae9f990984df91783c1fe97bba22e3103efe8c13df)
(br 210
(pk 8 24 0x2e4743f495f3eab59f97e06b90b94fe3ef863c668cec43ddb93e52b12308e26aeaaaedee5aefa7d99a227b13d66c3d3603fc69f7349480f88ef8ac6d88b3e8a580c03d9a23df9ed4da891ee8c74a3acfca7df0ac32a959ec43f1c9c9f2d36c16b977c2e9d978348e42e0cd2f10fc6e2959eddf113f252cfa1e6c4a8c8ef7e90bdee1f76c22a6d46625aaba71e47ddf088bdc67c62a35f81850bc11d6b283ea7145dfbd2ce760446b88087d599ae2cc71304489f105bb2eca792278238b595eeaf94dfeba4edc4b3bf55170f358dc1fab029799e44e2cab3de3f4e550297879ad69af36179650f71559f2adecefba6e40f3195755735ddd)
(br 94
(pk 0 0 0x0)
(br 192
(pk 8 21 0x5cb4d9ad73df72a03175ea7d5e33ecfaf4c9d3f5c93c1bf3b925361f5533dafad74aa48c4608c2e2f72ae901d3655bd32747d9a13c7cba2afde09728bcc7eac8e55a91ac5d5606576f47a82f56b40727888cfab523af11cbc4389e225d7241c90fef08922f7276cf344b921dfc370dc1d3b5991fa4393beff5e0c7918189f901e75631c2b36c5e68952c7a7f27d9ee91bf979e9cab3bc89bfa9d9b16aaa8e7dc4abaeba7742f4b88cafaaf5e414c6e30b8bfbe5a2d115746308a93f36bc9c9f35d50bb8ae527a9c7c31cafaabcfe116b0ff131fc441e60be21c81031545ee535979aca73f4f4d8b7a231b593f4e31a9c9ec48bc7d6746a10f)
(pk 8 27 0x3cfdf5583ecc5d0581d567790ce5faf71b6ba1dfad8955bf548f3728f95d3cf72d79ec0f9f724b49f0f889d2ef87d3ec38d2e577c04f65ae904497ee8246e8f8171f376cc3739fa41731c39679672b07e2d54c9ff4afa3a983eb5c5e78980788c52ccf17426d8789bb49ec5ea13452e0608c1409e76df5f20fc4de70bdb631c7a07f48a5824c69cef89fa715df98f416a307ebe090655ff7413b6c77fcd98ddb3e9375df376ad895093d48a5987f380d3f1ef2691c47a729cba7ff2178180a56c493eefee9edd2a1b9))))))
(br 177
(pk 9 26 0x2cf14f273037ea08ee80fd72e6ef107953afb63b9de3e749e4452b711c8d211cbdabdce9147d252fe6b8b1c9af752fdf0e4d5d2090e7b6375c8105f721608ba6ec3fc4cba3ddcdec52aab96580d2edd6b058721e14a11c8ff56ac290f9fde45373136e80de74bb11ac731321bdc16b94b80951aabb3dad039447923581e730357b757672e90d23a339ee037f3506953aa0a458235549addf6d13ee44f3fb155955efc9ae8f253db14f10115c03b138ae5e244b1a5c065a2f0b254098ba3b8e5ee19a5c4f40bae869658f9c427625317997eea11741efe063c4fbe8e6287d427907a93988da94f2fc7b4c0b2f0bd292e6d2c9fd1336ee7a403519892dd87f730f9894856f62d38a5cda1d3d8bdd3db6b02eecf24f1a5fa5255846c48ed46bc917)
(br 197
(br 127
(pk 7 17 0x61e93a7b6e2c61a6d7eae589297798b379797dfcdd3e9778dbe897ea7cf743949ea31eb7f2502ecf5d31cf2db24bd2598fa77ee40da69df71bf6fd291739277d9e5345bf889bfb587989164b3be0ec7ffd337b35e3fc1197046338fa5b267bf88aac02e2e26258c62e2e929489a67c1b04b12ab0d1f)
(br 122
(pk 8 21 0x53afc2b25049ea52ab5cf6cd622b3f4869fcf387f65160d9f13f4e0b8f94e941b9729de516dd7bbce033fa26c50425173f75887560bdcaf436f90a6b7eabd890d5e80ccf1ccb8b4c22e1e6ba72260a1b3e08de589860913ddef825ab4f8b9b44d8999edd0d57b367f45a092c25d68964f078cd35a50ba0bbf60903f125ca0cd4f6cb744b07abf3609569b59b7ea04cc69cafb1a44a735d7dfa5a6d048361f5ee0b31f9ca6b36cabe1f46c1b5c85d89313afa4736182612d7f25de57e73a104bd6ef83a5d45b65729fbd2f)
(pk 8 22 0x77c6d748ba9d28a74a170e7925edd00b809bcbde66dd5a22fa6844f6789efe82279b435843483ef78b4cdaca4349dfe950bf45c2f19d38972fdd0ef046dd90a369685dc97b172b097929227f39a9bde4bd392ef621f75765d0290e3fcf8db4ddb71d6c51de52c34d66b173b8feddc4fb90a5cff48770b02ec817160b8dbf271dc8ce9e290f02d39c67ccbdd1fc5a2ea73ce1eddd7df1e55efeafbdcddc160ac602c8a77dc463a79bb9ac3d76fd1704b643445a71f0ef1dfc6a6d946fa57a09ee4e96ee0b458bbc919e0782b35c53150e2eaf245e7459292c18f596bbe0aeda7dc60f450c76eebb05888a6c73ba8b7b92846e21764e3ff979ceffbd56a16313)))
(br 192
(pk 9 30 0x357f3cf4e522be72093b6cf7188f8a527f0bde73faaca69e8c3ff7d4fb208e154d55ba5e7f6be91dba70305e76c5f5bce3e77c2e1f73c1e61f1cb09df74bf8d01d3bb097a9e08174247ef8ba67bdc34a47a85366858742f5a6ba73bd7ad935f6d42e488750f49239f3932b29ee9d24f1c9fddf27fdec392a9cf3bb2e6b4bb74b408b4d62e3e3c8e48e8653bfbcee481dc8cf3de874acc60328ebc2f6a3fcb92e044bced7a77b8cc6f3875564393e9c72a1710880ec7cb9d9727f49f04fa23adba76ebcedf1174d772578bb566b026b1f006470fa76b966c63396caaeb79fa4d647119f850a3628c7f2f73ff6c1ec26db88ee5295b95018fe8e77d0e2e6b087ef8c757b65ac2b34593bb6fe0b1624608f943ae473c93a686260b8a260993a1d89290f8e41f357b869fd05844bba4388d8a4b81710885bbaaba7374174121cfea727af556d9718680b88444695a372372468a2e26c4aa173f914e3e92af94105142ffacdb148781fdf251adca3fd194db3db35ba5df470fe6fba41ab19e171f14b742e1f635d)
(pk 6 15 0x10ea7c4f2c43e08f6c52c6cd8a7c62ce31738d9cb9dd114a43c1382dee33d1c1e0929624c507be08a092c1f2ac5a988673171c69b5e9)))))
(br 176
(pk 7 25 0x589c1c058b8fafd4e8134114de7d577b4e3ba44e982d06fccebd2bbad4e9f6e8b67b14b179cdfc0b6205d195f02dfc0fe702ec4d3ce6a3038b662f3c902fdf4b8bde74f87d69ef843a1742e7f4b98875054e05875053d42a48987c9671d9)
(br 116
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 106
(pk 1 0 0xdd)
(br 101
(pk 5 21 0xe2eab594f501fa626091781d99e450fa9c3aed6129414fb651b)
(br 151
(pk 5 18 0x17896119cde4db13e9dbaae8dca72b8f4bff387c0e6d0e92b5)
(br 206
(pk 7 33 0x5fb6b2a82076777209dcef85a8d57659ea94821267abe523547099fa581314b09c31f28999e9e7664efe118a7414fa2cfe678bd5f9dd783b82e75ed84e11bdc97ab3c85cecabaf3ce165973050133bb8b667a04dda7f57c127a3b52d09b67362b88ae1d)
(br 210
(pk 7 33 0x2ef5c7aba81ceee2580d861a4c57c7f20b3454664f4dbce940bcb5f979b76ae3173095a897425ff69e79533cfe12ced1c6b91c1ea19d8948e6da9b07819cc0e1218cec1e67aecfe735255dbb2b03531518f597adb2eda9b01a5079ea7379ccf09cfe95cee9c5771)
(br 214
(pk 8 35 0x3092d4262ab73f122c2bb4a2dabe8990268e02e760eaebcebf36c12104e42350a53447a7f23aba6d84ebff220d5d9ed708fcb6091de77ebb4b23d09c3d09d468fc2d54258f456af87707157e52ee31ea8de73ff7c9f0f3c929fdef3bd5f55abd57c217e1b64d76199eed9fefd7679736585e133b17e96262e5469585fa13bdeaf3fd749db10312bbe3a0f496ab174fe47ebb4faba6dafe560ee29483d43ccc4126a3b83975af9ac1c756b81dccf7a94b3b79d8a1a4273f99e8b1f71)
(pk 9 32 0x5bb55fab9db135dcec9725c225a62ee76735231aebce018f9cfd9c4155c3acb049e949cd135daba4b01782525133b575cfc5b7f62b88062f0f95c76a099ea379c125e1f290edf8ab9cdcfc5b33d57042f4a618f8dde70e94ababf629fc57719f1da89d5ca4abeeaac2f7f5f8aee7e2d8769c52db082d75198b0cbc4715a26aeb2def1d41e94b0dfad62ec29116abe6b80c5d9b1a3863ad362d2c858fa0b0dfabd36b596428e3f6978d17e77e0bb107d31a7cea1a0dfbcd731d74d77bcd6e38f417520bad2086d767bd88a965e7bcc417675f9efae0597aee9b61ef85a7afbe9c0e52cca7df9e67338e0b74576c31305e35eb988f5d13ab08bc5fbe6886717a46522e9f413696689ac9647e2f345c7c0cb32ac7ca416c2bb898f7a9bd71798d38cd0e41a631f2d4bb0a2d05545d227db12c5e413145bdd869f0b0975daf30c2f396a29b0b1c7d6ab7e66aaf99e6a434838068e1c95fc30acf53bb896c2ed98d0a59d9ae3d7f1221fc50b49e8d98b74e6af87cbc4e0191db62bf90c39c71487d52cd41592fca2d46f3a56591d7eed539fc2755c6a5e538e83b426db15c457d9))))))))))))))
(br 145
(br 127
(br 116
(pk 8 29 0x551fc3e7ab08963347bdcc55f219fdbb54f79583dfa93463b5a5caa39c0f5cf73d359fd1ed41fbf05db9d48f14db42292cc42baa3ecbe37155dfac457f14989fefca61f6b6e7b8541c660332551de651c7958e3ebe89601cac7aa119848670c7e603199a814efbf7f8dddccbf7f04db94ceeabafa9589704ab8a196bb3c76d8c8e071dcc51e19e7f18edd52af90c773d55e05d94781dee1984d5309b2c4c81f3bade09ff4c36d881555b4809038b6e66a434ad541ef3c432c78e2c6dc8db8e46f147fed8d50473a3f09eb77f7f88c542fd4db81227a2b103f6fe58aa62da8c2323f50aae71ccfd7bb1fd6e0729a8199795fa8c78655d49e59edd0c8f8b77f55ed87a8f92d423f9a8c8064bbeafc153f8a5e29af1e57)
(br 161
(br 86
(pk 8 27 0x15e3b9ced2dce835345772249e19cfaf9a554ee494edee3d57b0da7ec9a9586a3ca59f4570586d0ec652097ed75db3e8f53bd2ccf3bc1f5920b1f7864d0a0563069dee743f62255f122e228b5c667d99e12a7665fe6ac6932f85f6b578361f5761a0bb20e71923589c712caa9157c16e306854ac325733ebbd727f878d75f4c579ce1b7ec0d89caac61cfdb49c9b2a82926ebec3324160567a762e8ee77fe8d61dd842259d7e6abe8964f1a61d7dee9376ccf05b5c655517)
(pk 9 36 0xef3b69631c2735c34c89673eb35b1abe0f013c4fd00d8a3dcabbcd492bebfcb7936330246813766b92ea955ae266c8efaf32864ef279af89482d72dd318caafb644b4d192c35f9886b912bcd4792949aa6554c64c9b0fdb65a5bf59f4aa73a26630a3de324e71a244366a28873bbc823f60d8f06aed4b5cc6b1cbe0777d91f93c68658d9c5b81a7767329dafc8a6a2595c0489657a28aeff5dd5268c65f106a8544ccf2b012e0d7f94799c66898beaa2b94afd9e0c7b7053ab092a266a5b8d233efd861505bfc63bbed8160371b7edf8ae89b6526e4c1ac0c2a349f055e17c696ca2663557eb3eb1735e6926a4e39a85641326fc335f12666eee0d34d81d8ca4ed04256385dbe89d8358abeb1c12bebf5cdb233c4c3345194ee5db3c3cc7990583cae479554a763b9ea2e82fb64794662e60323fc8275c20afa32d909fca9b7e645159aac744c6539aa92f147bcee6aa60f5da364f57ccf1ceedb5d55661120b3184ef0c658f2c732bee28969317))
(pk 9 28 0xbe1fcbe324ffc677e6c1a14348dc6d9fedd7e538999e338da6e2e1985d1b0345c54a7580ba3add4d5f05948d1b929f689ecbf45be6c3477af0dcb70559eb9360bc98578dc6adc31ccc2e67f149a9b76d137e9ce01839ebf59ac682d6ef71cd9c5bbfb646906cd78af285c958c825ffbabccf0bd52dc9662b36bf60f5991bd639c2ad2dfa8f6c98e763586e0a3e934b740ea6b939e7de1d5e0bcec63cdb64676ba895152aa79c381cef16cead936b08366abfc366c7394d8c070b2693f7bb745f578d5b85bbf4de32eb07ae40e6d1705f9d296e8ce175be6ce74cfaa36fb8dad75e0475161d930e59e6d3b07b5afcbefe1dc3462da1381c4b1ce619959b57c79c37558e7ea682c6d636ebdcfb0517d5e941dfadd419eb0b8d07b743da64f35c926d49af3e8344e8760cdbd1c1a0e6b0a6b7d95104ba886696294a885d1fa4cd45cbc896a175316f6d04b1b6e17c628ce95d44b78eb773f0cf0e7d8666ee78bb4ec7d00edc9e6931ce0b66c0f5e0bd5096171cff5b12e42d55266fabc197)))
(br 119
(br 163
(br 152
(pk 6 15 0x5b555d7fe11fb14fc0ecaa650b947b7ffe6618fdb30dfe1d719fc5c05b591823f73fca64c1b3b184a5866bfe1d04b0e15917be5f5ff133be89bdd2b0111)
(br 172
(pk 9 25 0x1bc6261f39a8566718998de9a71e18672e3191bb6a63923b9fa8fbe4fc76f0d2bc82e6f77d13508168d30a7e89b89dd8951ed8e4471cbf1ea8c685892bc9a04d7fadf942e3823330c51f8cd13a63bede5537a85891cbdd5f7ea9a8a19b389fb5a26f2456a42676f599ca3c21a555e50ed0266aafa5ff0c46e5a47f7e31ef8cdba7b112bcc7bcdaf2bcdd2e289f77ea430dd56e4c92f26c1b57c032a2abefd4cde7af314b851e553f0911549abfcb96f7938c6eff7b8a252ed9bc726bba17618091ca19ac31e7bcd1a619b8fb17e772286903b16c9b1a32e7fee5ffea5e698e50bdec34b9f6af51a893c8ace7ef2436a73fa6316ec443dddc21ec694772d6e3790217234cdc4145fb119bf504abd86f219aa59c7711f5bb0118a8c454d26c1d6a5f837dee3cfca651898dd4506c4cbf975c90cddcce0a033b21)
(pk 8 29 0x1860c710ebc6dca425fb5784387be5fcb8c529ac4e3be94c87baf5994404af1942723b92d2fc6372677bbb741410aedefc62fb74158a7a1e8026b4f7194a13ea47c4e750c33a1899870d1707a1ef7cfb338297e06e4652d4d0a24aa1aa8d9bad5bc5f9098b7497c80d2129019f6173334433737d12cec332e46e369bbf6f229f8e06a1193e421a307d4d0d27a44c2c8fdcfc2e26a389abf4fc6f26a506815517e6e0dfbe7bb922604bf84cbf7d87a9a7bad238bf2d92abec9c638082c0639af0d20dee6a9acde8d82c8e7f6286928947cfde48fd8894bf0a295eec5fa8693f9c732442679d82989dfb53df13fe610f4c96836f21d5576c72529d8dec48ea130ffd30cbfc446a12146c332d5e4c412174ec8e4a4b)))
(br 187
(br 99
(pk 8 25 0x6e85447908cd2876f3589519fd57498a51e2ab712c877ae125e6b791e1725f7508661f0cc1caf5096a03ac4d57d624249a17d46695ee1715cde06378d6288dd5e7d90af3093b801213f896b73edae611f5e6af0911042ef97d49abb53e8ee17d4450985dace4638f63ec7d1b6e9aafab91f6b9212d0e758b7024b3be6b2726c4d137bebb13775ee028da4c73daef4be1abf8be171dde56e02676b896626f47)
(br 115
(pk 7 28 0x12909bc6b0d4275019a423584deb955ccc21037b842d566958dc37fd1adfae7e350ed266a329cd9f4349fdee112755986f1ab7109cd6673d34c3374babfdf1d788c92d145857275218e70f935c46eabbd8f65a324cae2c62d390dc1fbf273531f573f0abdd7d3b98cde6a3295f50e9cf50a567b124dd9247711ca365f508e217cd6be1d72d637021080b77)
(br 59
(pk 8 24 0x479ac121cedd92494babe7f5f42f92c7c5228edc96d42ffb97d032eebdefd6011a7bb9e2faa4d9875f23cbe17d484d3117c7228a5d79eb433f82fb9feb14472629724bec28df4d725977fa44c2c02c64225c6b0af4e6d7018c4ae7f12c16473546cd7b7097577b1aa26af976f2c93ed0edfa9594cae35ab8d51cb51b2ed0d6e036bb78af908425f38e46c573a02fd35d7accf2b7972ed24d6fe2b9130df5a466b936476f0db697ac6e2f9ed09a192f7a3144d46390587d7a2173358bf571adbc8eabad1bcc3216bdf3be2beeda80cbb212bc345f293695f576a8a26a6b35b965d73f9df47d6016bbbf7a77c288c9afd68982b7a4322767ef70478695a3677e9aae77cae4ac96033ceb92eefdb91d42c4ef822408bec73b0843e6f93)
(pk 9 31 0x5f00eb12c2303b5facc8992cedc52b3505b14112d2eec25fa371295fadf62ed735e861f34810973176129595e05eeaf9c89a7d82513648fb1b80b0c947326c6b791a9d9b4aa2e752b1c8a2d76e837de0dc54b90d9f4fe5f034beddc84b48e2be2fb7a8c8ec327e6d837dc6f43350448f4e60337a4d9926ee2f8dc6397219ae63c638d23e8dee1ce1909870a2c46faf2b8476f1c8254c9569e4c4b7bf965219aebc136e6b1281d735b5eae31bdef86e0918921531af746c1afb2be5cb57ab773c21359315e732990988ce8f8bea936470881388d00c4c02af79526c8e6d2bd17dc4dc8649b5c86115a6700e280c7f2ec96621f00b0fba7301b5cd71137406bc198caaf5a9694220350989bc720d024216ee945ec0106a5ded4e3cb58a84cfe0dd719e26cdabd2633def7cef9a8d6990dba030041295ae8f62aa2f79cd855e4204bf8bea936354717ccf3b63))))
(br 167
(pk 8 29 0x189c652c030b31110452f67e08f2a1cafd4aa63bddde7023ef7ea020591aedf99a28a22b769db8fe7a00b1e18653cdb84972aae6caf3cdba26095dced5712c3dde6a888f4ea737ea0918f0d3b8f3dde685261563dfaaca8482dee73213cafd67e0315fe45f44fbefd4efd52779384386dd398c5ed4264aae9430c5f055ca1ca173ef55571a4958bf51e8c7ef88404c3076a6de292debe7f4ec7759508932414123e4ed5746cf67f50abebf39e3d6b0d3dd889431d6ababebb1b9a21eb8ea68db79adcf4985542a89ac84fe6b00eff41970fdf536f4ec686f6202e7867bdb87aef98e35f7d4ea894153b5a1e968282d267f1f17)
(pk 9 32 0x3af923f23856cfa732550834ffabe1f03b617bafc6a06d13063dd807fea98d7d5244c5f9081af358197ffabdce41ec258a840ed7d3d55f23bdc0657ffc3e342921076ee5602376afbdc043b56ae18afc24e62fbfc061d7babe0b2a1231d890af48ef77ea72abf7cd6ff22642754ad57227df5c8ef861c95c43148ea4ac631df90836b915e943a47d677dff4d571de760f8bb01ff8aef7718567361d5e4c227fe1ac35204b0c0ec3486a99085f1f15c21beb393b35259fe55d8cce297eac32109c2c24eaedd6b24ea8c7131c8409a6d5cfb470bee60961a907ee471755557d13cd956bcc97ea048ebddfc623fc4dbafd55e0308c0ecdb2ffb6a6337b87d654f61a4ce25db926cb435133181d8bea11230a697c7baf97242f280d86de016420a69484fb29089ca263703b19a5c4358c394e6930937bfd573fcfe6399bc30fae5ee7a17))))
(br 115
(br 167
(br 146
(br 174
(pk 8 21 0x5b11d132499e2b619ea6414b477238691fee2396c0a2b315b44a934c5a3774db1c75cfbe4034d8a2d8accd4b4fae567d46cb4a694ca29cb6d7d57271c0ed865a15bf97209c92ed929ea9ae619a114c1dd7cc37b8c9cc0c6785464e6afae4b4f432191199bb9825c9fb2e492e505c45113e92eb2e5158a9f58e6def9e45a7a1ee18b68f11cc8f79ddc5423304f3638e3e7d57c3fcb9e5355f1950a562d87addc04cdc1b9bf)
(pk 8 27 0x1cc68963fbad18e02bb48c50829deb4e67a3219a470396ee988bef4ae27f57d1e0ca2d3ae471238b68a71c060b237729d48fce6bf1e846ce69c7a39a716c2b191eb45db61bbe1cfb84d6185818271deb4e79b46e639638ef8d31d31e829b4a776394516a9a5c09faa629f5e1c078dc40205bbca96370536b8ddf5d8c77189a53bebfb91ee7abb63903b538c7014a9f36a46479d9ffc87aceddf248e42376dc41fb453be0638e7a38fef4a479b4ed9b69e2bf20d06a28f4cf36c4515d8e3dd2bb67a8f452d726d99ee203730a25cc4b4fc650e380d461a329152df82d5f3f8f8230a746d22512fd46380ad5fb4a7f712362758e374f82df2bb12d63b8a852eb16b694f8c642447294270599ee27f1f5cc120c997e0acc86549fa4d729d4069739a0e4e15))
(br 194
(pk 0 0 0x0)
(br 136
(pk 8 31 0x64f2e138287cfeabac9d81ac705abe4ee9b29b29b531f6d314073fe40fceecfc9f2c7d78707e8c5b36c02cffe47da2031ede993480c9f83e9447b1fcbf316cfe2b16f638098cb1c05b566a301a293e4309f3bd64138ef758f2e7238fde71dc40e5bc78de265336c33c4edd2e2d913bf6181c8981867b74738ffa12b6a2647557e914fe0741b9064868d3139fdee45b758fe572b2a959ef8f01823975fb100a0914cea6a33452557114b701a9d729e9f44ceaaa535b9c96ff9bf4e3a9b0395c7153b700d4c3456c32983a0aae1e5c85702b5fe9ef0efcc0db9688bcd25ce67e31aa73c0d8131a7c036d069b6c709f72e33680fb89ab1c36cc7b889ab83d00caee26362a7e09add9d2e4924f7f6bf67e8fa0f21b8cdaf74ad8a7f718981fb0b046273b782393)
(br 161
(pk 8 31 0x167e4b2e73c4d6654b33a56c3b89ef19548d1b38d34f913024b88c5465dfa02c5536d318c390f88d034da63e393913bb3de2e87db854b054a91003a6e5dc72edec7699741618c81f67e7b2482c8b63aae01dadc8aaa3273410afc896c759f9ecb795bb480c049618c62b1b68087d3a24f34bf634e78029f07a9b5a655721a73d55c7ca45fa399c758c9b1c2259c0299561d54e78669ec35244e0e76fc57e45144924bb13dbf4e391e317b4892f7ec8fc301ae66d8e405eeaac609133186cf8a82afe3193)
(pk 9 30 0x11e9f011bb89b423151ceaba3625929130dac495ef0c65c2b5f9fd79b1466cc8f3b2fc7f398693b2e85d1398b45ef1ce08576e62a296f2b0d1978f0353f6e3459245250e547b0fc4031ea7f3a99e3900ff306e8adb1b664472b8ff045b209b125c33c63c13f692a2494ecbeaf7f935a3fa61ba987886157bc94f31f7261a5eae4bbd87371ad2ddedca89f7e27a2b154ec7a70e7860761d5f5191d939151b12de64c7e8a8394195de036268a38072e1951f8f6e66d324add4977f0c85b154ac1b675db3d57e01863fa973d4729a26dc317386477e60d98a5a70f74f639fa7a028ee066304973363141826067a85563d98b90331124c5772ef79fdf9856cfa31c8b4c7f047ca9d5864b9ef82606fcc2abe38ced9f89703c397363917c87bcb855724a159cddb0cbd586b1e9c7aa6bf38f1e33a19d6e1c2ae319db31ee568201d3b70798d9871ab54c05c381299441e29ebe32fecc8db0e8ab1e9f1433a071300a9afed549e6977ea13a0b36b3226abaed872382be6b8c083647e0891a019f2cd87d74fc55f6f)))))
(br 163
(br 152
(pk 5 12 0x47ebf3fa464f0ac64942c9e3113915c44f01f7dfa9ecb5a8ff7d3fe4c5f5ed725a4b)
(br 172
(pk 9 26 0x3123f0ac5b4f91462069c159eb88ef1ec4c2dc6de5bc372da691f84d9141436f2b154c075a7c3586cb3869f2e429146ffa3586dcf2e6a8063646c871335f1ff12f7e45a10940db0dbee5ecfd4a7a6d4627bc4affc2a16f186c51c33a533097fe98dfe419b79874262f3638a6def76be229e1b54f8d015bc72c533a266a590734e1d19508f4d758d4691d69fe0233cd884f7e71cff4a25679d8b4372dc2898f7b1388e3fbc2351e11a18de69d47381d9646eb1c055f18e54b531387a31deea757fb6229c86f3b99877518ac38fee13d094d847798eafa763947035c54f0fea51a84639c7fcc53b4fa26f26fc30e7f874da88e6f1eaf346e31cb26a54b0d01618513445ff0acf602fd5761b9eaaf8b6a6391ea46ff73f793306d8e19bfc4653afc29c706aaa39e4678657c66f7afc2b50bc9c77ea13ff5c36fb921)
(br 106
(pk 6 18 0x314f1441b0aceaf70ca4b0ea8c4d4706d3986946faa0c8d255f41b41b1c6fff1cd204158583e85)
(pk 9 29 0x2d0506c8e2374d82aec3491fa9917fcb967414f8fd2c972ce0ade0dbb69d8df6661a60fef9df0d4f1bcc467c84fbf7f17237efd8e5fd08df2641be89a47411cabcc3e8c75380966e5fa8c70c2d988cdcfd79a085671c0edc6f2f9318c318d3af3144c875e5fabdc058542398982d4647e5a0aff13c4f39e4306dfa9fd32b726ee9f61d552b79404c5ee344c69cb90a19c4cc3086f29a91a362880a57720a734a7c8fdbefc841098b7acc3a5958ea68232472fefa4dc50c9bdfed47523f228569f33bfc615930c4d4ad875990c6b389b765cd307821c3f2a7c27dc8366e3be34ea4d31c338dc50cd04c3ef96842ea145a13965638c91465538d986d5bcf43162ff91cfea11087bd8a501bc8b49d8d64ef28e797f37711f154291a4c9e1d410ea1a1b359ba84a6c855f7b8082bc9bbb7842837dbf0c36f1a91ac75f463bca02a639076253fb9fa8c16020a9dafaa6b1c4e036194233fbca846e9e2d8cdbd517944f1d3cdf48fcf44763068dd79964ddd46a10597f7d014ecc9fed5565ca6324df888e9d9c7552d44c143a3d23f0069984f5aaccde4b))))
(br 179
(br 152
(pk 7 28 0x1cd7d3bae57e5cb78771358691afa6f23f0593dcd7e2a5373c6fef9df1393d86c56399e91bdd72a9c2b12c942705a4d7e3ec9509a84498d553e02245549ed61a93189be9c4cd7f7b8c4dfc4b97b1a89c1a3e5ada12c4d37ffafa6a8e1d4967212e931eb991f8ddc0ff804967b0ad7e0f0973b0753c0b4a0fbfd56fa0ff7c7ab785)
(pk 9 37 0x3f5389dc0c33bff9ed026ce4f0ee4239934853d034b2699463315135cf55129c9e43e4b01239b5426ddc97225c6cefb10c9618c7be4f4ae21502c848ea13218d8e072c83c157d1598747e5c83aa685b98faecda13bcae8b363933c1b974ca80aa8b649b91991facdda52bbebbe0f62b8a9d6392df84b61b55b8fe14e421ca63ad1b339cf59bbef293cef1fe99bb98d8aea594f86389425755334589eac34e7f7b9e57794e2a3ff59de332ca7d3468ef239ace4db7d097d6dac577c4f3471670a98e726e18213bc9e9a043950a8ccf6183bd1b4d6b05a7dd48e6d7958642c536c68d3195b92c12ce442d419232708d619dce79fc7cb93fc215b2ec5355bb08425915134967f838080699b67f9d59c4d3d085863e167673a368282e139316827dfbdd99a352b010d23be352aca1519a849716c0e14e6936ee402d4f679ff3d44b5b897612cacdc4f6358a47ef711d69a990794f4c7b4ac77f58966d8b667b3449bb934857103b5b8210a7f5db14d56ee37ef7794641e9f319eb78021b0cc6d06b79089f4e0b43b4ac3ba535a9d8819a42e78f2b6bd8424b0b615fe2c999ade81327896f79d414f4fd52e13839875381b91b40ee29739e7780d537))
(br 152
(pk 7 19 0x2d0e5860b6a7bd3d6380636dabf8fe61eb15359b8d51dee7fba8d4c814bfff3fbde4c23f5fff93c8e4995cee76d63a51b68f056377b01c3150c95c3a678b63689c327f18eff44c1b7b88edaea194abf0ff75a6c453478cc3a7519c331afcc3feff530ca6f50a0c8cee4fe5ce1b583c179d03b99473dc143589aad6f2ec2a5d)
(br 172
(pk 9 27 0x8763bbaaddfe47e2db887d70844ae4666a7362ef34a6bf55189a3e6d051acb9d44dadc466378ab4fdbd12311f648842241e3b1793bdcebd123f661d6da346dfd4cf3554b67d1ee735cb10f9a9b4caed80e63555dbc25389a442b71079a4ccf2ea7a9dda7ed1b0668c540dfbca79f433727eaef18c3b194dc6231213907c4133b83c9e6771bc8ca2b8548677a7c69d4112331dcea7293679cd81b26b188fc9471152999909ccc2594890c69f91d12d61b18cee130351f9653e02fd079def7a3662718992bcb7858e9154b0cdbcc4057ec0ff7f3a1b4c9b87449c8ca3b9e5b6e70cc3189ac86427219b389fee27f1113636e29c4c2b3996466b7257ea6ac36f1a8a9ac26d3e2334e10b44e733537d4cd86156136cec5cb8634cf31889c6608fc97ee752e7aba9e4e40451ff93d2dc85)
(pk 9 29 0x33673701253d433345d5bcc263a8d1c15eeed874e67f0580dff51d0edee679de4a0301199d417cffa27726a0fe8e13a4633b9013db89cc06ed82cd414556e457946d76a31996842f6970eaded1321b4c8ba6d846e62381bb61d3f8282c10bbe021b699b9913c0cfeed874210b73a0b13610d1b9ff00cb6dcd58832cf344cc976c89d36f3c85498de66190b2297ed4ae2e42b466d96432de8d8caa7fa894c221620f53601b99fd26b1df98951489f936c6281a4d91f9641b6f1ea0b2292847c3993f86423991ca06112345d0dbe43a33019934c325f8195cd415cca98a98f0c4aed9893461993d4164226db9de328f9fa16a7c2eb25899ddf615f98632b2a6189dc4215353fb0d2e328a979a25728f8d011e70c3e155b84e1419c319c8ea965f5359d7b602d8868cb87c4aa9605018ae45bcd3b80575efb386604648a84a143e32155cb0908c5a89409d89fdd4ca02bf5d4fe33869b3b1285cff8758a4c5d0191efcbf085df717f8ba03059652f90f93f639e69927849db6cc36a1df75f2571882db80ad4547782d539))))))
(br 113
(br 103
(br 163
(pk 7 21 0x9d8de44f8809ff3b08a9be323f74d5547fc79ec7b6f5a13b37eb1e84548a7d69de155edcee9c68356b748fc338e118566abcc3a035544c845b7d18c73929d59b1449f667fb8c34f61d5544d1e293135d64a7fdf5232dab94e89af3670b7fd67260dec7582dee47b2777d662d8564550e19ea6bc27b4129d2af52603f38f64b)
(br 152
(pk 7 23 0x61bf627b527318c5b2cb37c60ac125055a9ad7a979318455d120362a02975526c09be680db8eb0ea5c1526a5f36e749f664ec8f256a5bc06151a23a4d69fe26b798c6f9348d4695bbf131878c8a374b8a20f23f39a08ae8f499296a46916bd3979897e35a96abfed711148fafaa1)
(pk 9 33 0x566db518f5895f8361ca52e55fb123ece4c6a24f1940130e6a914e39546759f88973e9d4d6671519e3cf7744a26b2a3e06c8289b74eac6aaef8880504690e51d26a12a9ee523eb2a1a152113d661f12d9e31242039b20b7421aade08529a24712cddd1315d421a1a415621137e18c4de713741f1a898c69a0f1b83e86d32a39c9b1df55a5837366eadb761eb949e709d403ce66d8fa5c36dcb2533b1edc4ae5eb0d894ed1cf21f6eb9f99e2d9b6a3276c4f61d2921246bf619bcb7899b65a1a829d8e70f94b09645439b743ebd15e261503edfce10e760d6f6e964ce2b854cc27bcb74cf89b508631b30a9692885e4c4ceefd2eaa1933b1a7188c21dd06cb2474133ff8c4426f04d842136c4d41e316fd679fb6137cec661ff862f24b9089b9d9db33b093467c33ce8130e9d12b2a936649d57a9da56b779625e86e6c0d6f2b8c47c6f4ac9a114ba04c775baf5844f79d899d87e778cbd0f8b3e70ddd06fcd3ce430a87c4210988aebb0aa7c4c188fdbeb92e376eaaaec866379d859b2f343be24d4f56b8d06cb2b63c62919136f93a7)))
(pk 9 31 0x19e0d5e6326b33ca7be8996f767f1f00e84216f1beae37c98439b068345166f58a67c335749926c4541a215a39dc49ac3b6a5b4b3e844835cf0fa89896933feafc64fd5372ae26c0da723bb67f33dee63089275706ce786f9b058f4fb5a7f9c889836674b9cf2ca46cda93feae2dbf61f5ee7da6938c0f77f59efce06bce1a5f348a67a26aa5a6e71d5cd5fa949ad57790e9a82c72c52d44c22919f6045af3dfb00b1c261686fe71e8d58e110c789896be9a80d862dabbf57b82c72642121821f3eb3da7cceb1ddb16a9dc6ffab9842c532335b8c4b034ded0efa9f594f3e1ac647dee6eecdbbfae47198a5fddbbf134082b760fdd5d429361aa49aaaecf6ed836c5338464a8fff7cd5f4beb579ef42d27cb47c99a37aaa15f46baa4249bf70dda9da346386ffe592ef36f9af382d871b0840653d5c7a4d46ecc55613ceaade521ba505bb667ed49896ff34422f251ad58e7316b55f45701b8f3559a4cf437ab8b3ed899fd6e39068fee9464f6b61cb4c6dcfe49ba719a85e563b3e92aae25a4c19d76f35f3631de7aabe8a5a86eb233c2cab9e88fffd87053b))
(br 103
(br 163
(pk 7 26 0x91ea29abbebf1474eb41642e75baa6d66c25219bc93dc42729613f774634ede18b78a75c9831f59eaa60447f1fb8bf6f030ceefb17ba18a76f1d1bdff7d3dcc5298abd6b0d2790e7625863ff57)
(br 171
(br 152
(pk 6 18 0x38cf526f1c3250eb79fe72a31fa02db330f8df5e7fa7e4f36e87affc99262a10dbdad3b2780f6c22d7)
(pk 9 25 0x27e98fedf90dbcbfbb35fc8e42703bc7de01a313462de4261b501e7c4dbf704bb6bbb76b18faebcccf291f35de4426d94b09d4c4b78a886e3ba37c98de016ad6aabb2f5e7489af890c6ff7b743a57176c40cef1fbedd762beb9ef21087f4db0acec15351082585c64add219ac7c4da3134070ce3ef5b998a4b4649bddb1089a06fc64f149ff87fa52904df9af6ec2f215619a8678918b5ccf6f1bd7e1d2b8c37f266eb751b0c6e11bf567e4126f31948dfe73be2719b362b9e45463fe9305485859cbd246bbd7610e857d621adf8cff527fba85444af33ef1089e4846f936e874a49d849e45576138cdfec26b4c53f24d49b0d1888a9ff8a7ff3b1ce0d29fff1046a9dc62731c9157e1bad0f94b38aa2cf34f048db6a718ab5c1c9af4fc99d51872e64abf3518e11b826dcf2b733aa233ff8ded79d3c98a092799fc6a35f9abdcd6de0ab5f12135dfe9d9ff8572117a81210b11d1b66f22adc12153573f15c63e462423ff8e98a70c94d6b71f27b5eeca6c37908b5d896109c87ba39803c6de5b9b89ece9bad409cf56f2bf7484b7a891433618d29cec2a31198f9c77be78f))
(pk 6 15 0x846f679482d7642521a416e3a9aae6210d52764b15c1cea80b75c4e6dce22115156dc442193)))
(pk 9 38 0x533f6e0910a4c3234b7bb3f8f84232a603027c9ea048abce933f8fec47448427749aece69c4b15cc519fbe370d088a53526bb7131cef926c84c6744aedc49bee054cb8ac72903b3cb96b5d9eab721b886b782aef8490db2dcaf44b5b810bfc32fdcd29366d24f008d01926e54ca57eceffbcd589550dc5bc5d5ea7d8a0ccefa9d84c6af2a59abcb0d883337a16f6294b8eb048b92fccd426885604ad21612933cd49e61c30cc63720f6e94f7ca60d03558abd18a1a7dc63cc31df6f278370ee4860b7162af59c32fe1a94b74dd872629918366b1248bb62b586431ea15367fa31a92c6b571c85323be862bf4f8e63ca4feab8272588833ca4066131c3be1b950b68a43356f27fdf3bfc4c61d174120b12d42bebc9ea77da011e708844798ec4634eaf9a8c37e4a1cf1e030dc328c8fc262036719d4a7c10efd8889f8eb95e80ccec358e05c4a79305893a7ab9b8878bfe2c70a80e9377c84efdc89a91134884089608dbeb9af882b7a29ae75d0ce22112d9b19dd90ec69abfc99aef))))))
(br 136
(br 127
(br 174
(br 115
(pk 8 25 0x1efef13f648939a49a4ce99261a1b8b8c6707dfd18d555d041a2a61a668ceaa0e33fcd3b6c901d35f633c5836cc67d91ef7193c6aae9759a2ee43bd9c7177d52e5f7e5163e1e5954aa2b3e13c959c9ab95faaec3b2d3ffa862d545bbc8e0d99d9e45ba297716d06d44dcf2694d7c270890c3b973fc9861b794394ef13509cfa09b8154d7e9b4aa0347aae4d1957d7e7fc3023c323abe8f3992e18cddb229d42723d34daafe155cc3d71344d47b2a618d261bf86c3fbf436b34890c8c70fc82ac3044930e1985357e8f6baae82cf30f2c4b8a83d5f09c6690551415fd4cf47838c3bc8aa0a264a67dfb0f288d72e1934fe61b9847fd769c22e5659a2c386ea3a995b83eeb9e79dd9d603cf5639fc2a62828b48df353e4d55c0fe30d0578ae4a4da45a799c6df72f)
(br 110
(pk 8 23 0x7afd0f4bd5f57b121ef6c1f46931aab2c8715c4f1162608d5c31f999d71acbfaf5b93d55ae0ef7e23fa2f81c0c6789266aecd88648ca5c5863918cbf9233bc77fe95fabadda5923075f8fb2f79548032bcbc2b7693448759faaecf345b36827c704648c30504cc2613364846edb2daec319356fce22889f403cd9240e2f33caf4133b4586c59192357a7914e367e2bc034f2188c5ec4949cd2b765b0d569b2fdfe520acc814b616e0d5c975d888a88385da473bccf1969676eb08b85e3a268bdd)
(br 95
(pk 9 29 0xaf187d606ff350947f8982aaee35e7dc586784cb39c197f6e2e33ad78a9bac6cd866a8b96bcafdded016bd9b45bf531aae47794da4a1b0335e07ae2aeb95e4733e444d66c3a6836ed35c5516cda3cbe279966bcf584f0aabcf5346694faaae59b82319fd9b76a2d543ea90327f3bce783716c21fb76aa91c27b9052bc1522659c75e77b6814be32dfe7c9f493091eab95c8b3d65836d7d61e3c4c1b31a2d55da778be86553cc4dfacb3bf3619a4b9038217d85549eb942752cf0651661ed3f8647382fea4f37f6abd7948bfb21f4ffb2b366cd93186c8a674a52b36b885f7d8fe2245d5cc2d7ba3ec0db366d7cdb30a5facacdaedc61e6afbe68448657eae526d33de6299f0be22e1254d38d85de45bb7f4537872bfe45f1505403fdaa268ce6526ee4e24a1ef699e1dffc63d61cf13ed913369136bafa78b94d91a630d233acdbe52e5853e2b9a9fc11ddcbc3)
(pk 8 24 0xaa3f51c47318aa3d572a86c32975bdd16b9246ce0aaae8b5c853f487c4e32a936e4e2f7acc2886f78888bae260a8caaef745ae416bc30cc8392869735f6245eaba92bc8667fec0aeb828eff65b4b1ea5f38d52916c39516115e70daedd5993f585fab9ba1477b4b6590c0694b3fd458f55ba2f69655abbfc8e0a2fbe6acfdc3fb5c5b092aa8d20bdfcd48eb1dae294f611cefd4d09117851fffd96abdc985aeb940ec9e17f36f718d1cb1d178755dac739b2978caa2fb36ab93dee4a0a553bae473d783be5877d97cd26bf509cf51791da5abfca7196ea42ff261c0c2255c5473072fd3d2e06dc7165d8ef8bb930dcf3d4b3dee6ab2cb9af826c8734f1229c645dd47b6414be6723dcf11e948a4317d510d3cd9f288a2895fb261c54063d0d55d7dafb))))
(br 154
(br 186
(pk 6 15 0x5ddda7a0923c9dfea6336151b129b52b71b603f2327b9775f6595723e33f53648edcbfff297f3082d5f6580ea4125f924a50c1cb763f94bd4076f80c119b76fdb)
(br 164
(pk 7 21 0x7b6e625b988bc1f5f064cf596e8e71b6dfd8faaed857284513159d55f7e636cccc473c31e8cf905ee65bb12f8e63e31cb0d6b72882307f199d774daaa26fd4731f6bea0e2befe3b8f4db0ba09aa8c8ff9608e2c6d20e191cc1daf4d9c6ce3ea6206796b5787ddb659960ee38231b9be398bf3f308f5e4eacb2926acd8a49315db0e3133276e6b936c7371d5745)
(pk 9 30 0x62feaf82c3e67b0c1c62651336fcbf30f313b73311dd437d1e9b28c3ee619c3193da2b0c44f7f15aae123ca3adcbc19513ecd9c03bf9ccf3db07df62f9572f523fbc85e77d9a5b81247f248e26e55f9b0eb89fb270571311e8d7a51999e412eda8d4a4863824a585fabf372ac32d96ec376b276cd518c9f6d7033886545ee303b4f8beb303b668f4645b33bcc11896ee6e25bb5f3cc064becd1eefe89f918f6918aae2da89659e54904cefcd65369ec2d723a8eec55dcc167dbb55f09d13291499a9b7916c8fcfc5b99c9fc6f75ca7d54c3dd86e9da4866fc5b0ca09849f60a2b77962c9c52dd11e693d51e219bc8514d5d14e388259fbec6e959dddaddb31b997efe76dc73b69f696afb9f8bd8a2fa902ea514ab4d91ffc3fbec86558996e2ea6bb2dc28067dcf8c66bd501aa2495d86836da5236117ced8242b7695efe474161eb2278a5ba46ab89e8a825e3259ca371cea1e07a320953550f1ffc8436d92368b0ec9d66296b3fd7064563e36db4b6682b031a27e7e4dbbf339e5cedd5700c669b11f9f8e7863396d4623)))
(br 134
(br 161
(pk 7 26 0xbe181d90eb710ddb3ec92352ef2c517d566325345cd7c643836fd675780ed8c22526c61abfadde5222f5c11f6e98765785cf355ac7a0b61b081f5f5e8cfc499f4c8c7e892bcee64aae2ab8ccf1713d73b6411773afd03f5c7a653587ed863d2cff5c772482c2362aae6b1a125eb5dfebcd098e706f198cbe129543c163d5333827c8ee320db886abd574f)
(br 112
(pk 7 23 0x1c74c2f719dfe506caf9bacc2fdd3996edd1b4def52365bca8f6f94824cf413f9feea78ec2cb768e6bdaa658b8fb77b38fe33b7cc8aa1a78e6f9b49fd7ace32f78ce6e9757f44b29b34f3d14bae0dfb76d1b7ca39e57467c3173ab8679bb2d875fb7bd5e57c59de077ba7c37aa918ce9313)
(pk 9 27 0x8a57cf309ba4aac4c3637682dae04e2e26d29bb0596090dd4adf1799eaf3c73f85dfda0bfdeee3b7187fedb3273ed8af2acc13b2d2adcb2eea1cfd4370ba5629a9907736fca25634f30e278bd2bb465fe7536a398ab70f2fcb745688946b05aeaf049a35747bf3338cdca895fe8aaa7f9297aae258fd633fb8b3f26d3ed05de33e58d636db4f6d046513557bb2c8f22b3dbabc0f1a6bc8d8a08c67e347b14db4f0cf658cdb8b6e5467a2b149e82c35182d66d755c662b38c8a07a1dfc36ff9fdc5f98564576a3c124f5196eed048564f22a8ff589db19b0d04fe624143b99663243629b68f316a30e674ab736cf21e6b8f353f988cfc4d757114957ef731ff2ca47557baae0f715993cbc8f23e2d305e775e6621a58a3376c8a6a8f38deaaf82ddac31910fae732fe10be624d02fc67a9a9cd13670dd3dba31d310ea9dbf28b7e2dd795554cbcb70bde65329bbd5f21cf89a626489fea9)))
(br 166
(br 111
(pk 6 23 0x38ced19ea77e4ac9f09cd6e6a6d8f51edf388b87395ffa1e0bd5d609e09ae7c83ee23e9629d79a5abef9aabbb5fafb4f85ee46b17718381e83bec1ea43ecfef38504cf1fdbe5f)
(br 188
(pk 8 29 0x138139d55f4a0b7ba3c46876473fa083d4b847d8d9d66e3675f9432d74c2eda0db6727c318ed2c16327f57d1357bdc112f8e7b3ccfe328bdd33cf2f8cd91ec79170ece3c50becedf8c29da561d9e6a6c5112b8d134fabdcf43b62d9515e16337bb5f536d9e6eda0db8eeec243a0b988227f23f466b27190b8a24a2f55ec21abb08ecb15da5fa7347add078e8c35f3fbf0f4eda3ed869192ad36536230caacaa0bcb44af95f3244cee1382d0ed849fb2d6e43834baa08f8e676d2afd46a4399c6bf0f6ddda95e4288b8170efb2ad7a269f3ca037fad793477e19b8ce173695361def195d851e3195b9)
(pk 9 27 0x95966a25afb090e4533aaa505d0ecd8da6b678b10ecf0391c0f3207dad66cf13365d4325f69622673c14daaa2f934cf23e1b368b6966e55bf579dc1f0391f858cd2cd61e2713416f0996c24a394afde6accd6c26a4509cf47531cbf67bdd87db0d45b7c1f1f5c11be6b359bb8c6d1723b9e3d33a57da9a2c50f8dfc22389cdd09efc7587633b3c67b71b4c83d06988b557d8f40e1a0dbf4c3043b8f8373bc4c6d77dc9960f8393f5b8c8cf53d2d04ea0f97c1fc26a1630d290e473abdcab963d6101a4d74d299989a6c5b28f14d6d108aae229e8271e9868a2fa1cd98b3651d73db0cc135ed15f17238ca6aed17d8494ea0b9ea91fac5adcb7d973f09c5b10ee6f76183c22dcf92f444f38a1ddb66b5be2417070c543afd96f71ea2b6572c9d6f4c7518a8717c25b9928da972c28eab82782458ea0e32746be2fa97f)))
(br 178
(br 110
(pk 8 22 0xf589027f434167e995519913319148e037fc2614f459891ea912352fc73269b0f72fe382295792a08a647ae2ca2fd61aaf3f8bfafbcc911f7c47dd52bd567e981222af42333d7d4d3f3d4f71581cf74a2552459e8cf0907a9469d76139916aa5533dfa0abf44f5c3bafc5c176b0531caaa4aad79df6ce245b38ca09534f8c6147706d96c4b08587e69413aeaa5377e7335e8cd115d9633322bccc10d1f)
(br 102
(pk 7 18 0x312aa671f61f1f7556694d732415565b0bb632c43ee9f10a8b3b0f4d66af245858caf5cbddfc0afcfbae9f6ce362617f1f6af3fdc9c6b9144db7a250d8175c31cce7fe2736f9c6366e1a63b8dfb9193fa8dae8e3ef12d733ce6e28b058258d7a671be5f7cd2bee555ee5e195507d8b31b5e262abec8e2f413fa26322fa9)
(br 86
(pk 8 24 0x32678561dac3412621a504d733e468abc669b2bf6689e52d7540ad3dfc11fcdf8669b01f11a231bf3159656231f188e6faab8d23ed82b6d2289e788648f4d89efe0f8c4ce7d18ebea555ca68ecd118b94790e9e27a3b5f517d05b2520329bd9a32a518db72ce5377a2a9ef4d3c5f6c9480cdfc497299833e5db1be6282337f84333b65753676e3c060fdf8fb43a8c67f77302fae79d92965ba59393eaf1f03ecec609046df144d186febe241f7b94ba55e3704a8ea8f3ee717bb11b91d89659e7b676dbe09a637c31fb6e66b35b7c058bb399a5)
(pk 9 28 0x1842e30e6fb0c8cffc491de6d2c220cd43246511f755d1247ef066d9966e882bddd0464c4fef798e7612c8ca53b7eaccc3ef667ece0fc4ca617b91b489788468a5362537cdaf745a0d3369345d1bf6dde77e6a3d59fbdd1321cda4c46391a9b3dea67f3131f108ba2289af0e41fcc0352b33f37a96a6d7e9415e586d31b3ae8acd5f3b29a28cb15afc96e53c338ce2e8259bf8ce64d73e7e853cec9b2df91b98dc6b918627334061fa6c34228985f5f9b923b34891d369e821fe478cfdccd71633acffde24713358b9f618e975c8f0ad89ae3ed9cff3b129040cbc628291a777235a19f6318b95f72ae5a584587244fec21a2f65d329b4ed890d1f74d5e2f17c2283ee29b133c4a176717dc4bd7d9dbe9413b647a56f889eb624c5041b3ed16fe36c94bc673ffb998c4a66dafcd1292e5d91224b844f7f05e2627dc80ed62f9b4df193f8b44b3f947e3))))
(pk 8 28 0x2bcc87c7bae3209dbe35e9b396a5a91946607f5c5f57cdf09c2bb3f0026d72f058cf729432d15186404ff99e8ca5c20784865b6192b8c32a8f80d2ba4e39cd7ee7e159b4bdd0ecdb519a22319f2c27eb95a20e30a54703e666b97c1186631f6975d8f464283e231f66695ef12bca8e1e6c780d888ef2a3115234a144a4a781d04a64533c0ef22718818e64aa5ba7901d2a8d7a03673cde6795e99f663988fe4ae32d47d8ea67980c3efb194e39e53b82e161443c8a38e6596351e81b1f30cee0b22b988adf0461eebbb675059be7771bf72c4a8c8acb1398652af82d76c4a38f2fb40998c236583d46733376a501caf4d8a48e4f7f))))))
(br 119
(br 122
(br 140
(pk 7 28 0x16eb90555bd2dcb73dc46d6c49f8c534ed0dcb897d7662f065137bdbb99142cc649a0a62453d406954ed708f5b27210e633978f00a9446b3745beaed2512c548cbfc9c32035ca95966d8b42d86e306c798d84fb57ddae9336a4b371c858a01486f346fa55e65126d876fcccfebd239ceec59db95cb75eb5)
(br 115
(pk 8 27 0xd70264bcac55fb1ebdeb918c07e6987a6b326836cd9d4a6e79fcd78b0d1286b5c04863247671e3ae69c0a09db557aa6290d2ffa3ccb8632e94571f5229a8549773458da52e54717fc4b4cda3dffe25a71f553433fdcf1b5fab287d66c9a4b86d8a324715cc90aa46b939e8b35288513c706f44a751e310eae12c8c91f443ed715c6557b3d636a99554e5c7467239a94dd166cce210d5f75435eee752ce6794421bc6cb21a508e63e4ae0136aaa9c8ec631150ea487fcba68c91aaa027fd318b4d8c6d1f1c6511938ac398b4d65a722c42cdb585128a366abad)
(br 105
(pk 8 22 0x5d9be8b337ad2a9897dd8a471af6896ae6b2ec756f54675af098b870858c021f33a2c124d5bbcc4c6d0a250597097edd6510fb53311d0d2ab91c048e8ee2fa1dbdcd48e735e1abcc78d52adc97520535674ed3d23a263f42b18a5d5ea126dda2715d1e0a4ba38556fade4ce84216534e0cc79a77687dfdfa5bb12454d2e5baedfa975365b9d257441fff35afd652250a3fa38099)
(br 60
(pk 7 23 0xab8c5aa3ced91b5c4be4e7b141b2a908577f6b2f551e9d416c339b15eef2213fa5c3e5573d5ffe213d6da48c9316074f528c836b52d26cd58aa8af4fe7bd1cff68a46970a8afadaedf1554b1837cbd5e91bec3e620252abb5c16e953bdd1319d2c35cbf6c1652ed037160aeb8c85)
(pk 9 32 0x78e15fbcda0d91d96958413acd647bd39d7a81cbad3526cc7c66b2f82cd6e9058257afd26e6ccd8d3a7dcd419cf439af4acb3d5e44b875877a6d70bd1cc485b7c1aa47f631291dac087ad7c335abe1266fdc5b9d51fa40aeb0112b5abbecd655d4df68995ffe4a093a4082c1f527385e71bfc5835478f1ebdc4289b2cc4958609042c6a5576b8df0b0f5fccdc58d23a4166d35bb663af7bb5dbe6b2f87c6f98f4b1f6275d95f9b290a1ea140be3d48175d46649fdee12bc9982b2daedf3cf4bec1535abd5299d3c74e2bcd6ce63e343b09c3aa66bf2d7357b9fb9b17d54210a6419a55fb27190532c17a53398846471ebec64fe6aa7ff0aa27da17d5f0bc21aaed579d5aefb318fbf70c667a44b5744cbb0a8a29beced251a95e7fff658e78e8244bdadf0f896aed71f7d2a745eb1f6c66b328981b37c3a52a71944ce7a2d874ad5e632f8c61453d62be1d26961eb7491c5efb0d2976a2d4e53d7318c87d13673b4c6af027d4bd36bdd4ee95361cd55417ca40529a8cfe467aa33b8eb2b14f75958b4d2e5eeb9723ca4acaed6762bc71d5fcf28a35ab9e70e768a8674a02aa156290bec970f85f77)))))
(br 152
(pk 8 21 0xa1f7c6a584373fa286ec622f2a22b50efae0c9df59ae1b14814bf4e6b4f37b9873ec0deb0a354e62e17c34ae405843bd5358be919972a476bbdcd74e053dc5c3676f0c535f4ade5193f2944c31d74e1be3dcd84a36a350a2902d3a28da055a2ff6c8b63336d6551757c36350751755f62d148e82d72c31b9790e9def5319abec371ae544c3fd19b9554b086e64d71616d3abe2e6b4547f68a362c219528f399685cdf27fe29536035dafcbf1d14f6c48d89a849ffcfc7b451f6e6321455ed6de17ffea457239aabd766f44ce632c63174443a35f8f612e7e61d14433ea731ce8275dda9ad051d37ffaddb0535b798c134e02b7eb9fa8b0d533eca4b43e7b1715)
(br 117
(pk 9 33 0xcad53ebcb779b23922f7acc51715799cfe7bfcd4262faf57232443ed5d91ddb07b96b94fe64bb6312f862426f76cea7f3b93359b37099a6e270e7c48fc7cb76de427f283b9bbb431eda717d72bb66381f4beb94db7965e18086e01797b57a8b3cd04232667f76cdb39bc84eb14f7633a0cdbb7133af5166eaa459c9af0c1b90858af3766d167e3fbcf7f15eb17fc4709086a231589442813eb5e96bdc0472aaed9fc1628bde496288804d6371cb8bdebd7babc3e852fdc59af3605090fd9ff4b166739ccce155b9bc34ae526d7a8b7bced0499c22edfe38be218fae217c220555e4ff5f169165a15484790a2ccef77168e78c51710130ee7364583d3778e1bf3ae8a3c2d3349368c736bf12408bfaccdc3b0fda73fadd726efd5ee026dc49e5115e8e8046e7942162155f29084457ac66b35db8847c19d69a9195e1af13391cb554040a6e1a38e6d66b7e3316f322aa236d24d633b7dc9fd8841bc58991bd6efe710b092108cb7eb05adc740a1259a92def7ce2dcaf6faf8642a1d81472b2a1e63baaa47db0594bdc3e63d712827db776bdec9d8ae26731f18ae6a675516bbc92433bbe9)
(br 186
(pk 7 20 0x1eee7452b09ea5bc88f59d112f91bfbb9767d484e61b64ca27939979ed8bac86671792411a508a1d80ad11589afce047e6dc67d08d1419d7e76f1f62d17f70c7092a3842c62286fc9f9c65fd9b6637baec96f445ff)
(br 112
(br 140
(pk 7 22 0x1965a50fa6d4581d8949a91bde1997e8867dd4efedbc9f9b633de8fb192fcde33ad7a335536edc67a89d3ae0df26e9665bec3ea136b61d172e1e86cdb0a057464c0a32155bcc8f45b3f9890e7aadf592fd24fcdb731bd557602257e3935231afd2a241a167725c3619de93f12edec4bb937f66d91e3c4b9da320b62028b1bba264934d1624660daa94855db8c6f6721)
(pk 9 28 0x2be875b996944aafbb475ae5b8691e42c2937918e6587187fd1c4715a9f5897a457897c8df333ce17bdb836258b19ea925760eb78e321d4d914c5bc7bda37aac9852e94ae639b6cea05768a88e43b0b2dee4a0b1aefd891efd69a06e9984f4afcf30f4a5b2cd614d757b4af90e677bb2d1e0bc9caf91d849417e538d48df55b70bc9a4d77e3a1f399e5768a2d717fe35adc2acb06c3e21bf37b0ce68b0f7b5ee0961d85ae7b74bfbec7bbb5c67697f57fcdf5d83b2639fd2fb6b8cbfbbd15f33fe1f465618248e4a6da9cc4a6422f3f837adda18987a64b5e28accda1455f280a97f61c74edfa47f9e92a98e8941433b59eafd766dfc729d1cbbaf8da79bce87dbb7fd6e8b0491c1b618c8af59998367b1e68f2d7836c3e668faa9b368bd6747a4e96d1ec2b24a664b8d76aa7f2957c0a675cff3fc94cc64b6def45aedae154bde9b897037d3ad9b299088ece7b00da3f95feb3324dc4a74d33778b1661b4ad9b45a5c292e4bb6fe849d69a02c3652046d3a5cff7128e9ace79b6a9ceb58f9d14b829ed6610c8cce8b61cfe4d66def320f95f0c9dc1f5bc2a74484ff1fd639feefd129bdc6b34bb68d3a4aa15d116dee6fd717))
(br 82
(pk 7 29 0x1237d897fc87afaa8e5db12f69db96597088aea2284875d237cbec345a9caf25321bfc6db3fcffaf409bb68b37d625d73a58c19d0a6beb977bc8be73cefe51dd854975f94d36538653f93)
(br 77
(pk 8 29 0xafb2c3d37c629ddfa86a695f757b845555ef739e1719df9475f3ab25e43d4ad2ffc1a8e658ac3d730ef6e7e38e8733eebe1d318291ceacb617b847123fd8b78c56e163f5d66d08855d6ced2ffcff6233db9adbcfd474af0a633f5170149bdcc9c4334a2f3791dee0219f6c8cc49e732f9a470576c94e7bcbdd966315f0cc4821d664240a317f89cc6744b88728c4ca1d8672c3cc3a67437eb76edc16f7064841735adff279bdc3a4bdb4e696a413b0c4b8562cd9c6be69664167dbb68761b88bdcc65273f5c17195b94a9c14c6f715)
(br 167
(pk 7 29 0xa43efb014babc5f03fd20574d39d47739e7da2c1f469e8e4fe02c30f32abd4e8828f8b8174b0e9f27a7564e7f6104a4dbe1a22e8e3d54e1f15047e2bf4790ec47b5f03e2ed2cde0a646f0f46429b830e8fe5762117d4526d2c6f4c37c28af9b9911d6238c4291fd20b19292beedbec050edefe71f6191f63)
(pk 9 28 0xe79154671c664fc97ffb58a974585fbb1f62e139cde5a58fb1f097b43effd0d2eb4cd90d8c0bffc421f617db0f122bcb5bdec5a55ed6f8b69c1237cb467378b8099128cdb9890334a7adf57c1d092ac58094a119c85fa7378f5c35d92425c4f682ecb81303477372d36aa26fb8991230a76dbedb0c8fb45065bc2fd393f36fce71b7c12e7ea3624b8cd4e0dc98c30f984f40596a34a62310525c49bce23a0d2c4f683526d85c6af01519b4c88a71889b86492c394fd851936249bbc80a8cde512749d1050485c2b1cb7d557ec35349b458dde4bf11809ea1a5e6abcca53302867c8fa944bf313ea4671e364edb2132c76eff09b61ea1c33e432ed5e6a50cbd4171f0cb99c70f4bc37cd15336fb6cba70a2677193013f3fed39e3b8be53b7cdb067e1a4ea2befcca98655e58996ed6f17f854c3943e6d9b5162fbc9bcedcb253abec0bfa28a73dfa9bdda3739842943ec35f1cf6588b845f57c6462a7bcd390c7b408bf25ed17a2cda1a1e6a30f8beaf8693a9b6f2730be6d99c3ffd66b0bd84d69f8c24fd4ffc66826c52379efcce6b4a0e59347)))))))))
(br 117
(br 151
(pk 9 29 0x663d548e0a3dc1509a7dba06fbb262feb02d9459632ae2b8808151ece0748c9a1be70b80da91e53647518e434642e033facdaa935f1aaeb9250ccce0203dac176dd7199cddb048be3e59144bf82c9fc7ae3e434da2e3305f58bf660fcf89e73f39aef4d6671e646674f17c287f73b9059d6e2bd08f1bce33dc82999ab933a78be19f8d9d03f5cdcd6bd61c22524d052185c6ebf5c99daa35d9426d5e633bc2239290fafda7c8691972ce0bbb6e59944bf317c8e77b27bb6b0d7e69364ec26da76477943b28ccac9accdae688c29e7a3912fe39e7918347c1b8a9f0dde70a5c9e47c662e1ba6e9f0bac8e47a0a1a1f1141215a7d85258a49f1166ec5daca789d869338b8241a4e45f0549aa8cd3e37f31e1fd668739a8c7a91b892828e5e576031253c2ed41f1121)
(br 115
(br 163
(pk 8 23 0xde6ffef286edee2c50fa1b81d65ca44835977ec216307b87fa0f5bc8e637e922464f1d7edfa8a987f3416522930dbd96155fb0dfec6747b0ae443eb25186b975879aa94a9f50ec1a244e772e54e1630f5fea53f13fb09cc729c54e302b230d72ff59809febe47e58a2430a92934bbc210a8e86e47e18dea566d6d42e42a6aef6757d26c5e6fe90e2fab8acaf2b15ce8ef57dc3243f63568de5ab956661acd23710aa4dfa82c0486b97dd576585)
(br 171
(pk 9 25 0x2776d3dfa87cda27c582b5dc41eb34f9ff26599b86eb233f2cd671371d24cc548fdccfc21a451ece9d9b41d0f2c73b80377948efdb0449b8f21a2bac4d493ddad1c1f0ae589a3b949261a496b8b055a238a2279b97f99fdc83e49a7f66394fef7862b5fa1f7cd33cbf1a3ad1d098e4f51e9af5c1ff2b2c7abbc0347e19db520f93427359b91cb53b0b845f98b63db884e658ef765b59b35b67a7bac7918b63a9e484462c713a5246d409fcb78864f0799c6ef7b598b0948b372918b2dacb0f9dc27f90a39a64c76c43eeb3f33a4e3c0b3090adcd51d0e2187f5a9e4d2b3058285a9e6d2148c43afd829b62c27fea38abfbae0527c9909935567c1f1f555e22cc8eb2e25cc59171e45d445995967638b2924591cea77ad2c719aa2c7fccdb433ca4cdfaece7f925db3f91d7ed79d83e6b9679d0f11c0f6d7cd5cbb64d45bca0a6ece85a9a268278b553242248f7ecef26910a4684c10df36fdad248c9fd23a76b948c69221cfbcab9d758ff866bd7063ad1d5758e95bcaaa6e2a8dd0e7c9189a864f7f85165172638d643e09b8be387)
(br 175
(pk 9 28 0x575f9e380c87163b8c1e775f97ec6dc625b2dd1d57478636e943fdb96ecf3b2dc62abb6c06d4b1d1e19a5ed877ba97231b39b55572828ce3f2b09b03efe21b105629243349123ad22fb7fe5f99cd64c58ee27fb72be7f61ce3988392527aeab96563bfc6619aa33f2449febe93651264498afd8c714db3ac38395f459cf4d0e7e1f6c3333ed7ee519d251cb5c7a31c594cd0d07d3aa68964d98de68b2cf2bf848b5a2d3c71ca0ade2519afc02818eef1c72af8cc71af93c8cfcfe9a01806de8f591b69f3fa46c3ae404c3370d2cafec701e3cc2b2768f1e8cc0eb94abf2ca7d54fecfa3e0f8770309c6ee264af81d1e99533b1116770c76233dfc4ece7b629f62c7283cc633e3e0ab48f0fac71de1e62ba799e4c6d926631e4abf47f25b83c43ed805bc0fe261ea8deabb5ec71164c378896279311e91466d77104d9dd28abf6c4f6f49b51db55cded736d729190c9a1a9e35e2f7aa8e511554de1bfcadf36f79c67c936b5f03c73a86935b99f8b1dc7670948e7fb30de04929e3387bde4cd1bd0c03ae37cf86df9e227b8d549b3a1a249fea61d1463b9e61ac99e47373c95f7f37b0ddb2bfae931ee10dc435a07acc098cc5aa1364a4ed9ffffb)
(pk 8 21 0x1f0f7108cc5938093f6e8a5507319fd7992b09ea031fd63d9806c7c89199d3687d5980f9b92ce4c9257c452ffcb448f01f7155de24dcd8e5feb48c62c2da7edfb136ccd6af8cbfb61039e80133147ae59f43563b096645dc80eb3b86e02e3576f2c71153e4381fc57eab98808f92526161adc6bf6070782aa808f9de8b4f893662bf93f91e763781ace7a0201a3bdc952635a7d8ee238d3d2358e7bce380d5f6733d3e7f498f908a886db833b3dbc16373d079cf55d84c4572fdbd4323beb15))))
(br 109
(pk 5 14 0xc548def4994e062188a2dba37f6eca4915c9b49284c864d134dcb6abca1d)
(br 110
(pk 6 21 0x1ef45ad6137e1d6f3854dd233b71415bd058d6c91ea46ce0dfb534815d6f396b78063acb057fcdcdb0581f9d4ecd763867c9e42421e6d4bb66b9925958e1d7782b6e73)
(br 103
(pk 9 33 0x325ba77ef126c4fa9e2f8f5d6116f5e9f342c28d5219c6edba05f32de52b71ce6e744434727a2dae675ea3c16fccfcedd3b1087a9bfbc23d9af4af65fbc16671353ee4ff7bc5a8e72030cf67230b71592f91f16bb65f856debd1511c27e448f78f8be5aa4e60a89a2137316b337fbc44f7139b76a206437676ccda4f45989b96f066464d13e9d5ae6db38cec789aa53b0be7bccb119ddd2dc2a3e055cc15321627adea2bdf38373d00d57473f44437f294b887d2345ddd38de2d2cc4eb9377cfadfa7fb3a136294e42069964f2328ccacddb6bd3b145733d57238f59381d96c291a76ea538f80cd731338586bee9bf93ce79deb863d47a8dfafe7715e9c8373d108458a919de1f1c96b3a33d445ad701dbd48e65a127fd5488cc321b8deb42d3279deac918a78ef4e312101c7ec115bff1d48c7fd93aae1907d66d167a1e90b4b318c568c7fe02abeb08424a71f1994f239328ce29eb2bdebd1445a795acdc4fb931b2427b2522493fc735d5c373dfadc5e529dd0f4b3d6af2449497c3707adf66e89fbc5515eaabdd8a1a910bef7433743721110cedf23ed)
(br 175
(pk 5 15 0x9dfe033762b7a4c5a395f35e53bfb4643a735b935e7)
(br 71
(pk 2 1 0x214f)
(pk 9 33 0x5c90aa23d7e6672e46b8bdec9d5748d5e64f76c30d1678c223eae8bde9199dc44f2d496fd6f281a42bf684c8e4899d2371fd03d7975b891c73b7d98de015788f4ef2846aba8d966e2a556ea46e227e0e4b7137691b75855fadfab516cec6b1278dbcd6c70d456f4d78a1662fe1c72489c6b28f6fabdd5efd6f24b14ce27fbd63a76dd4317793963a28ced42cdd1146eae5666e1bf2adea3169453b2a22badc44afd2d5451edd4ed63a186e6f59b52e42c366929b359f6fdbc15453709b35eeaae1ea8e3cbf43a760b0ddadd82b7a91b14cc15f67ad9b7f69586bf44ae37e8ebe50ee1a2759996cdb0a56fe59186e5e5c3bb2bdceaa80b75244fc6f1543350ee32f285b89b92bf7986f4479b967721ba19aa76bd7bdc59d8bfe074c3d6bd7f6dd55c5f39eb335ad58e1275fbcdd7ec6b38e6e4327a76bd24ac755c2a6a0b7f8b0b6a815376e92257ed5e2feb0dff4d7662d8b05af46e9bf958ac6375888a2d86b0a7603115a99b0d233f8c6ae3d21c43d8e4a121bc0277758be7a53af487a6c47b12138d6459c2196bb1c5ad43a379af943d033716acd349aeae16c7acc871a372abbdd3e4c1fd97d5922fa2c6ac76e8a26377811f7eb9bbe7))))))))
(br 122
(br 166
(pk 8 18 0x31731b4b6c68b9b55952477bc674639e1dda53a8c4617dc8e3526b6679a6344db0f1a9d442df1892f5118e1d667f0781f54a8eb791b6a6c27533d96ed866987de51b13469c4d615391dbe4b87c5aa4fb0e51d960b17808fb0a437e5f9be3379038c9fce6e384b945e58ab925f8c213fb3b0e3fd9b9a983e08ce1f6df4ba8ce4a6d64ede110972c2c9c0e6bb353827190484c94c8372c22894efcafcb8463d62085694d887bdb356192b0edcaaf817465360ea471a95c8539f59d3e0f59fbc1e9ca3d7ee54a4db4e39fafd48cd93b2c7a62af8fa5)
(br 152
(pk 4 12 0x155519a83dadef4791495ae4f53)
(br 154
(pk 6 17 0x3db77f1e866922c364e3351914c988660bb4a32291c15481195df9b08f546624564ee8eb8232196f845e07594ea91a0ba2490f38e6b8fe64c449a6118fbb338e33bf)
(br 178
(pk 8 23 0x8d6bddac3f4e23dca53851ffa23fd9fb08f3554ed8e76fc628ee891913dfcaab95d211acb0cb8a5939db53b5dd12cb37d46942518b7efeedb5acbe5939be7bf48032fae359b554f7eda8e5cb286c4ab4284a4b8d4f12a9369bed7015978cc71291dfa4d73a028223c0e8f2362923631fd0d54c50a3cd2f0f4bf74e23ebba26f82a08cbdee93f9c78435559c5911d7f4c6505a8e36b65a3c1b7bbb69584cc3318a56b8517e9b4ae5d101a78bd8a6b989a26da0b66bf5465ac231118bf273533d4425338cf8d4db5d93ba4a75576d46a6d93fbb33415143bbb60b1987c4b66030114b3a5d04c6327f7313c6b4fe754e8b3b785fa3d1ce76d926bc11349783bfeac8dae37f0f082a43c3341f71d)
(pk 9 28 0x330f546a51ec31922a9c3e39a19bed73a9694a321ff6ed2119448c2b92174a98d6aa02675c0e525a81376c2ca7a383dc25e6bba865cc4562598a259667e2127ae479a4fa91bf4168b06cf73d794b43bc7ce8ad0d06dfa42470047d4ecdb18874cb32e6bd9f9233313d9c2f04faec22122a989e59674216ba38d7a6c47a7e746bd366464dcba21099c5e64b583e21d705abe4719a2f32182920fb5c33a6af82c72667ea48e6308cb486c44f06d099fa5e43538c684e9879802c6ce29e744d7e8d30eb4163387a9114bec8e1af7987331cc1ca76232b3c60694a7c7a32e31f458369199dfa820b07e9c3d61a0ac9148e29330f073fcb5f2081492b585aea6af89c0a161ca39c61e076fa5f2198ce948cdda320df3df232ed4965a8d514a82625993e9e544b504a5ac3f2398f0ac1e25191f1bf96590851d5f018743bc1128c95a260999d20754514f2e61197e6f8cb538fb44aed3448ac2a8879afce632b3f25c852b08ddb01b1c9c056651e456b6cd179f6ed91fd22288ce3867994723dbe553a8a68face7acdd12902b475cedb5f21d0395c1ddac8e641e3961bb6af865d4a7aef722b2c3a077f)))))
(br 152
(br 154
(pk 8 24 0xe6a328d46e6c4072e51b8e32d9a2f3576d4d8e282536fffe8099fe64eee59c8c277e603a71a8ace3451fd4dc44633146d416e7e328e01838c3ffbddddb53a9b537e651b548c2b41526b05536412f76dfa3771a9856477694914774f12f4e35ed8bc0e625735a08781ebfd70febf3ece3a8cfcea9596a929b6a7f6648ec9c3b9989e7966594ea4b66bdf1c3d75fdcf716e0857d456c9df98b63361c57d515aef765b129b6cd736f)
(pk 9 30 0x3a2d9ee66e44105a717a2ca7e3010d3fad0562d9cda27127a28641b61c5b5539e7f5fa0eb807fb2e55587af8395916b0ceeed915afa874fe3d5f1c16a7bb74e395eddca3dcad883e3a7e7d2a9957c5a67c12fc8a1c8f69c65caa08dd728755f75209669e6d45ae33325dc6d9a6a825b38dfa538e56986ef2e582328b7f6af8752a92a8b64f0f6f0720a326933fcb9b6b479a544fabfb522d2f13ff79cf30f4c8b7e53e2146cce8aa8d29d4f5a3c622314dd9b8a985f555a24c5ee4fda9464573114c5efb91cd27040d1bf194f4d98ae5c5bcfd530fff0560d7323ee48a7f20d994ed4b90b64e2d8b924cfee74ed6c9d4c74d10dfc63773f1bd1405ad55720fff57c66719fd89ea6cee3d38f0c4fbe39c6662db789e1ee7e55a336cb300965ef1ba2d5f23a7bf5a83bb7bf5feb30be9c136595f1f0eb9079ff4d1416a782db34ef6a188365127df8b60f1ebf319a8d728f22a7e06d5f2d17a2c3a76d3f534a279be0a92cd4c8ad6c9c666d8eeb92571a4fa451bf8d49588ee9376dc6b9ed25cd767af639fe620afcd5f08c2b47b5c9e33539291445523e03))
(br 112
(br 166
(pk 9 31 0xde768c9bfedb9564ea1a7f1beb0e8b2db7ba56cd97884d61b39849d74e11d92a76d193042f8b1da926748767bf19b68f0f87596cdaca56bcc6568b2ed8c8b292a42cad76c1b0b566cd2b4d04af2ceb7851242fed192cc65d4da734a08120963b78396659f78df2fc1a334a5d67d8fb52fd369c625d625634e256b3ed1ee60719252b41bdad2aceda244a335ee7d9879587d369108c4fa852fddb5366207a88a4e8a655fa5a7910d46fc210a71d664a0745d187786d160a1d3cf6deee30f81dbb85aa4da065c178cb367536a0eb3f63c0e17a901aa3f78c648d17e668a71cfd61d1e94537eeee3492fef34ac6d9735a5fb60d55f7821453aa092becb701d65fc2f12dfbdcd11910a09b68f625caa717c595599f8dc281b513ecc4fad31cd6652b767edef08cf7b691ef453239867e59b7aa9886542a59dc1b3bb8b67d9cc3ba919a52b08d4e29627bcc90f87782b34ad7ecfba3037db1481164bc62524539847e432f78cddb3efdd28d1070a33d82ed37737c2355438456d24903b6c4528c8a22a933534adef64e11833f67ec87109bcd136cc48ea7798f67)
(br 103
(pk 8 20 0x9188c27b6864a3ad973cb38974fb71874f33e6cd7538c94a4694674a23a8ae8f731eee4b2ee89982b5bd9842d7372df271996fe4b7278acba5691b36020d8dc5119db319a2ca5cce0dd7e92444b99edfde10a281a47a9e1eeb8ca9b1f7da5365b126e46f61a99a022b8f49ae4499d0fa415af7a9c6f2e1933168b65994435ae0727b3632a477bf46e02cb1781d54b4668ccd288ddd10d7bc82a76bcb836071a242aa910361a07551486a7a56ce1f6b2b3413244668ade3cac93770fa4889e5e19af7ba46e6748a7d965aa3ea0295d3)
(br 89
(pk 8 27 0x1e4f29453695eef2cb14db66f6bf5618f54acb57cf5bca6d280c6e7a3e3b0c6f1e66899e1f5190ea4210b64e08c212dbdd4c66490de5bf261b25514518b7c2d52a77bc1afecb326dc31520e128f5be0852ed2de5717ec30596c356e673da9a5c3fbb46a78dc57667e2a1e8b6db0354e2d89e42a77ecb33d5f2dc2d639be526d8a734546cb19df99cc4db61f91fd4e526db275b99e8715c2a8e7badde4f29e496118b0dbcf2f7d39e549ce3c1596edf10823a70a9cc913f80cb1fb4032d525b9e69cae06fe93dda5a4703bdd05bcc861d936e1e64cd1cb0d4e1df594da9d868eed2df2cb773293ddc1c067b95c077f11d0e1096c7f49e9)
(pk 9 24 0x6d1b85e72a68f3ec2f6fb0c39a3c4f6382ced81dde1be587cc3af8136f7db8ef6f41523ed1e2f1965b5811963d36dbf48d733a54a1a1d06f18798a2076f39e26ad55228bcf236699b79efe54d1518a3333448761edeccf79bd54daf621c43f689e6d15bba4db5188c25296bb793f41312b38fa87bcd16fcf354504c51e373f518de8a5b1166759695db338fab8cf66d016b9b6a312f9493ff442799ca8b69680a98161ded98a9b65a5f735c58e33d6a6cc49e1a49782de5fa9f6d513f63c3bb5cfeed99e08e9cf25efd0112f446211a9b6da097299905bc6d336e0df7063a56190e0337809d572a08386f962de3c9e6d33cfecfa52320da73a80ad4716e45e887be46f4f2b9e453d459633613aa3afc8a2a056de79a894a9b21c063caa26b43a9cde545de489fdd1477bd54a6fc6d5f98b9fa999cb6a323cda66378a914e63d21))))
(br 97
(br 172
(pk 9 31 0x718f5c7fc4a3df23469cdb3892a28294e4ad77e6e936c3c22f19913f29f8d8843210d2e2e925118c9c854efcc8a3d159fed4d77f8c8563304ed4797512e153987fd4d1134e4c3993ceb9348b2c659fe2987fc13922148587f2ff04e9e7da5dc6f79fe9224b6c5978eaf81c21b28275a96330db143349a4ee1ae1d88426327aca320a3b98b5c1e8a61c0d31908c7aeafbb5298b1465cf1d28e32afb5d86bf3576c910798bfdb4e901390afd9220da3893e50e8e7b2bf4496d53bfc6e0cd431843d13909887564b1c9f8a7f866b15230a0f2f013f94a624512845f2c332ac9dfe427f93f6c567a602a79f6488ccf774548ce7aa8dcda8b24acfdfea313e5c15f1804c8d7a27e945c64c3d731644399f4cf55394faea31995f0568eb2ae2b3f25409964df1dcdb551e8cce474f96a7309e4b4c9fb89a2c539a2863a9cd5c46664f2c40d8edb81cb2eb1c661d0ac2143238c733c8a731a34e76cc6dced327f8df0aed19751212ca8ac530e0acbf7719a653b3815a94ec6b4626d8cf19452f348bc651222d17a431c3cb759038d7f23ba480798faf6384a43863249faa998cee619932d7f8f86e0f0d1c231edff256b984c80fd77ed8e336f)
(pk 9 32 0x5b8c96e7947209958e438e6de9e7f0554d8ae5b0ae91186df16dc563b6cfd41d15193aac70187d267fa886732f7ac77e87ea8230f16f4d6388b8736cebd2790c7cadd237e87ec7414a0f3d294eda1cc5277e16dbc273c8f85baf8e94b63868dbd44b31087f895f0f9e54f6e47325f97e736e13bf47a7538fe40a513388f66c2a308f79a3d7eacc877e659b8d540e4d32ea364e674a2db89143d3a24706f8dbc91b88ee4392b0b12a2546998cd122a8cc5c5c6b355488c61f7bb989d4b59b8d24aa1f931bc5ca138c703a5379d178e2f34567e42b12a298d8e230036f0a25cf215d22d90b2758e6759a507c6e640da9d7dc4c609894a6b1efd558461fd6f24403828261e2dc0b4e82473f9c7f21f69eb95c48e62aafdbf3ab0924422db6c05196f598f2e548a0733d6ede610311a099b60ae9a4cae16d04640e475186f91b44db0565708698d1625b8f85b31bf15d72c71cdb7feed))
(pk 9 27 0x17e4a0c7bf5393edc9130dbc0f2b8196f315bfe8871f3a2954c8bee1923b0963fbb6c7485632a5117dc877182ca43252cdb2107c6ea60de1cff2919bfc2336c87318c63d4559136be7ed18b2a3c3211eeefd70dce8ff979fae61efe69b51fab27db79e4a5fec46bb9e7bbbedcc5535945e7b0dd9dc45923f194ea7ef6b90c477d8b2afb5c77bec24564148e6d0897cd3bc673275c590dfe9865fee38d67a709c4ce7953908c9451ecce92368796ec4a4526658ee64bff8f8decda56595745872398d657192b73ab348bd0d9b137ddcdf7d8b3d2720796e2c90bfce63e10fbb91ce7cf86f8c79b05139de7a81497b4623d3313494738467459bcc8871eb8e7b9efda8e1be86979f3c8865e972a29f4d73aa4211f5b1e0786f43619349157e33bd4a59b458dc9aef15c5408d1e945248df60337cc464fe7bd3edc2a752ab7b0e315939894deb4d46fff07))))))))
(br 134
(br 101
(br 113
(pk 1 0 0x93)
(br 87
(pk 2 1 0x4eb)
(br 163
(pk 8 25 0xca9d347fdcf3a290b2ae6a8a2bea54e2650b7a8cc63c2b6591ed48b84cb253512c8703b79e9164bc25b9d624df45c22af30ee315ef2b3c4d26c9e8d8bdc4fb35370cae73671de91f3e6b10856439adab157d5e9f60bd508b369f22b2c64125577abff43feae44c5f723552c22ebd629f6afb3134e7509a5d8a6afd26bb6630df724d0e836638d82f267da7c5e29a7d724f17d60b87c7acc22cdabd7a7255d72f66bdd)
(br 183
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 115
(br 151
(pk 8 26 0x721366aa18f57c8a25addfe17a3cd44294ed8e466a146ca6424559dfeb35f3a733581c7c779ad8c4a3ebccd766739950bcc784d68f1087c3acb01d66e43bd1e27b092b36b299545eb78e1c81ce67b3bc3ec28db6cb923c374e166e5bb859fd43498d26cef66ccda4dc6dcf0a4cd9e49a8ba71ec33773db1a9c8ac2b97532d4ec33a986c55245610fd8dcfb4baf32be3f5449a2a9b0ac9e5092c940d8bda9cc8bb913f47298bdb653479deae46cb2aaf725c9093d843491b6ac56d18b9b0f)
(br 175
(pk 9 26 0x1e5c386d1b39bb6c353874f1c3f722bef291e3c9f545a23d6c6d2eb23371fac1b969d63f912555c9de9706cab86753ecedeb07173ceb36166b33a47aca2cea5e19d68dc3aafa2c2716c4745ac9903607b28beacb5a46b2a56288dc928b5e6e32d06dfb26278798a47ae698de59c397eeca2ca489a63647eb7e8676621d3c353207139549a53346aff359de37b3b1fce85133b7e7f64f33b9d718b2929183f1b2cbfa73a99b261dc8761aaa9dacdc6abe84bff47898ef1dfce946d61f8f16a4491ffa12ca2fec9319d66cb79d0facc5112ddb2fc0ebeff71323c368216f3a32e327bf47d5464201dcee1c9e224a628acdfac399d2e7b3ec9f162d2c87c8abe87505165ec62c9de319275cf86ac4eaaf8cd468247e1b8ca361abece8678654d6bdb22cee2697b29cdc5b1885a7cedeb30d1c4b30e4c6a3e49a8d134acdb73f5c94ceeed8b6d636dde2594d7e8a7b0785be313f05d9987820a2ded51ffe6b3535ff82d427553be691b5a59550f1e2c1c9363e5f57)
(pk 8 24 0x138245deb34589128a693e26c38336e453b9e449177ec7576c1b2ca38c39364f350fd5c1f46d864c47d5dfe752fd1c1e5971979133a856b32ca2c99e183c8f8a1571f7b91cfb3d70c395c97875965a7507cdea73aff8393ec3a0e8b369dec619c20f8277acd8724b151ef34e632c87ce78363babe7d9681cc50387cbc5b2684d349862f3f43f4f3e2e5572fd6417f9a20f22a7d5737)))
(pk 0 0 0x0))))))))
(br 127
(br 115
(br 151
(pk 8 22 0x35c8a438ee6da3c45b779629db3fb512d7c6d4f3147d1b4fefb61a78e6b76ddab73525f20da9759dc67de487ec7773a67f7359f61a6aeda38348f5fc24ac63139b41c7d8c636cf289e9b9dd69f399bbb369a06a2cdee4b922db477f24434beb079bb93d8a9f39dfb19261e99ccc3cfa36b9278e7724ce5e3bea8c23ca774af743b1a936afa7cc327ffd0ee2cddc95878b94ae605a7cbc8617a78efaa35ab8f89e3197c7c5a60f4acabb692bb929d54f99677bcabe9f3ec864f6b079bb9e25f59726e6af70975ae58a6af7ff31aaaaee49de1b)
(pk 9 28 0x29aa8abbec359f47db1a087ede544cb28b2e2a0bde4f55e9bf62cd60d6bc53b8823d1dc16e754e5cca3e1161b8a3ff34530d6b2792cbf184a07377249cf39a56bf27a99ad8bfe53898f9ab36454d15f458f90c8a45c4ce7cf836551651f291a73c1b4ac4b71a26fd12831a4446475b948d670ac974325d3c8a4dbcc15878c235c66e037ad8b662ae2e546c6f95d1e48dee43ecb906d29e38b30d9b887ee31d097e8e29aa39cfcb80e271ce2644d148f0f43972a88fb5ca5556d350d24bfc874ac5162d331b9273458648d7e84498d16d705ae52caafb167c7c327f6a8c79b03555c97ed3f283ccda78362368bf9afb14d34fb79461d55f6b2a986feaf33fc36524f45b926770905fa62acb4dda4706fdc0fe307ecd722befb1f664ffb36631941b7691d9cd691a36fd1459b7bae44b16e8aae9f6d2f))
(br 87
(br 161
(pk 8 27 0x5e88743e496f2ebd7f64326b141e11323ebad1b5cb7462a131f47d4724be0944d8d9c32633928b2f858427ac1e958978f251b04abcdb55c0e1f50b824b9d2a6678b06ca5052b058451b5cb741fa5833d64517c942219e3c67267cd6b72f0224b05f2f828da7c73bec12f9e49942f4f00e7d6c9328df244b0cbbd3e0931e584bc26af10e0a9bfb7eb1432b77e49f6725ccd60f57dbab9219f6ce77b4b27d51accb12439481cf57b8f5a5866be7270c12718255329c9bcd2bf963ea0b3929ed4f21982f28e745be6a9a260f08bf55e8da7c2195522822fe4914832b46c7a0ece2c655f72abbb9ffc6b97f60db74fbbf)
(pk 9 29 0x2e5613fa5cdf2bfca57d44f289c36911f45a599c1ee263ff595049c93fce3b77f3b4960730b7fa758d2e984da7ad2b09cef23bec5b897e48705b2d166db0c1b3393dfdb76f47facd1faf14f79d34c1b6e9a2c52290c9762af5c766da3a50ea8c48eed048964f06c453e218ddc444b10d92972782c7cde33bce39582c1e6e7fb3b74d55e5f2f43f888bed2d7d6e9923eecce7ac39c964f72516cdabd8a0b4f97984c5affd0445e88d954b979a7bdee4a2607cf90c11aa089bb744cd19f13929f2f43cbcd9d55bb2b10c5f4c378d95f0934bfd5222686fedf357a2f17d5e97628c533fa37888326f21c4b24e125599b5d3c69ff701cfe2bd2846a32299c5e22bfbb4df0cd7cb79f1b7dccb3ea19bfff15f04df7690c65f612dc93ed85871f65eaf4f85fdbd20de8b25ff3697e9bbde0901c9630ee937e49f643e30fbaf3bea8a6b778f13b9))
(br 73
(pk 8 25 0x29957a4e274b5cf3c69934dcc463111b4b8878230410d0fae3e5e89b087d737de63ec66cc3a5048fe50e11618cf8f50aae620899355f4deb34f17dac728b6d2c73a3668abe13a26372281d9aa7c64630d58d0467c91491233e274d9b38a9e48d75e36f2403b1a99359b372cd5efb3de09ccc2112fa7ce3131bca4fb08d51cc5fff9cebce2f1cc2ddcf7c38c93efb0ca52695ed65e87d51fb71ee43eba4dfdbca2593ce48cc4dac6e4d62a5caadbfaed157a4e90cb547c12c7e0abe5b84eda6185bb41bf6c4b3fdbcc4ede4aca0b36e10da1fa7f34e918fb6cc4ff6c4c3730b3d66750587d1ce89b8b0cdb392da1f7b9f682d2f8ce3112afe84b378ddee74b693d134b98844ce595e412fea99c67fc8e89bb4cb6db9)
(pk 9 27 0x35a99ff2e6bc271f11b9fafb10eff6485fee21c248b6b27c96abd221e2612c8af76b94ff6bcc20ef85ba48a7d5fc4defd4315ed7c96b9c9094135992be637d934d65f35f184b5e7701355165e45c4c7caf318bd55134f8de360db7f683ff4cc2d4944b2f51ecedd2a824ab5f1f1143f3e7f8ff39a09bc9a46e487c7312dc944f377238d73feaf19e97259ab79723fb0895be452e54ebcdb41ff03c5ed739b92a76665a5dc6d73384ee4acacd89585eeaa25af5fdc83c9f6312b98af258362f2bf92aabccc6e30799ef7a422f4acc2b3399e7f836af39bdd56e41c8b36e26413770f10b2a0e5e31d04cf04a93a42f7da7ce90f47b74ce5f14df66f6a5c80e4b31abca54cd4de860769572cb595fe4362416648cae935c69530bc9682253b89424e497c6bd57132556729f1956263f6f2b1ba1ce6e1ce1e05bed04ddcdd1367f03ef337cdb6e224f))))
(br 125
(br 115
(pk 9 30 0xe9094bcff0733cfe47e19def710cef6b62f49d2e7c6ce9e306cd6da61439fe8a18a5e756106c652efda6df078fd3392facdf0fab8f8cef613c7509d47d7a51b7bc9e326ca438bcc60fa60dff5add29a43087163c6875fdab957bcd046ba662878caaefdd72ae0d95fed3bd1e7310b0bdd0464c6f618bda1d21c9a69954de26039576a3335c3dad8a438ca27666b8344bd94cea54f9b7a4d73231d57f66d8331f8a4583834b7d73fc10391a0bff17e3548c908d75954e7dc65e12eb94bd8e3958bc3c52aad77bb2c66ae05948c81d96335bafaab846ff35794957f131f06766fa5f347b2e46dbcc95940d8eb2cff779fce90e4378477acaa6e7873d2b09edbe3986efd7b836f277afda56d3fc3cd96db097dc3f0443985bc9aa8987158b3421d39e7792f68ff9733dee43b2cda7f5ca09e08381f1ac24d61def3fbb5d139e733d8c2426e64368feb86fff1be1f1c8437ef2073fa094b5cd710990cd951a26b9eedd6290965d66f790cf1dffd35735aae82526721c7be953753b4b313b9)
(pk 9 40 0x4f5f2dc6730f1a364f8f6589f575e6e55f341b662bcf2d947750c7a366d9148fbf5e6c5a7d2831e4a3b8c9b57d12cef1be5eb346c9a19673781c2f37edccda92d07d377b87c74d31b8c9132135cb9de6ef1666f2c8733c13bf86608d6375c1f51bcadc829aca8fa4fe5c390933cdf67d3a98c67d79cc4388cbf4f5094c3fa573adfa6b8dc7a083fae10ba6bee25a0744c5fe46d178587795171659ae5d9b57b149e67078be3567d20b4117de81fb721d5e6afd198859754c230bfc645f079cc3ecb377279651b338366d8fe97103a265aaa72a43ae5ee679bf5cc3826b370588fe937706d13059dea50c19bff71b9d1bd2f2af4326e0daba0a265b2b05f1b0483cd487219642ff16b31a3c3b8bcc68b5c8d11b5bdc8be32869713fb5fa40bab954dc5ceb66d5504cc2f7f9641eabb590d696e7fa5413799e5abd0798c0ee2aadf11f16ef3dc995e939e7f66d05ae376b318e707b8aa9d587a6cb9f04fc6cdf414bb09b4bd724aeabca4174eb2e4dedcef55dec08d9781ce4cf21cacda1a46e7f0498d06dd873a93c65136b55d963a1872cd51b229cca41243896b35cf4b5e4c06ee4ef44cc213bf5794fb586ec71e39ed))
(br 113
(pk 3 5 0x6beb5782c3ab7)
(br 115
(br 112
(br 146
(pk 9 30 0x1d1bf5f1c32aed3bb8a586683a37f93a5cbf4bb44a7caf928936c32aed31e79344665a97ccfc43967ddd67e2ff8cb664ebf4fc43b10560f4b6158cca4c59e6453c99593ddc66fca7d733cc5b1976abeb951cf247bcba2f7bcbc71305be8bab7815f96b9977e3359f8b6e397e28b0cdb1bf97442b16d9e6d9a75333f89b790e2cb3bddd2b0669d4b2c396cb999fa1b273d8cc460a3e5c74210eb237c4c3349fb8d2e2cdca05a267da84868d9b4b4f67f74b5c3a75193d5469b3a23cb39d1231d2e53c9c9f993df90e52147953ce7d59f8b71e10efe8476a5d1b16e3dc725d4e23285884344e3f3f67bd179f9e4f65465c867d4134c7cb8b66722d1845590b6870d5447d56544dccd7057424fcc5729d486c9d466d846cb410e8f48710f132583bc1cbe549b6fd1337cfe32551f426372ff0c4aeff2c38f0df9decb3c74265b0e83d454388b4213f8fe9310d72e37659fd4e6d145e5bf5544cce958b74646c8679a70e88c2d94f6a08fd0d2965abfe4c542a6c6643a0bb4c25b1eb54f23d239a243988cd05dac3ba94dfbb94eaacb50abef7708dd14ad87198b71e4ae2653643e798c51e643243a2b785384ea47f494cb50e66c461d658ca26ed21a09ee1cab95da321da73d9b359c2c4bff)
(br 117
(pk 0 0 0x0)
(br 151
(pk 8 25 0x7f90989472c21a6dc794abef70e87707193425e4d12c585f571142947eb268dd55fd9152b3dbdd296507d72dc25ff21cb74d845d32f09c8ef739e1f65aae4df294ce8bc723935e565bfb76c2c0380e17fefe30bd92487458366fa555539491dcfd57038877f07aa6338fb7509143ca5b84e9b2f00dcb979ceb24e79b4c3eb22f19356406e5d2b1780f95565926b8b2130d9dc8a6dadffddb12b8f15b5d9c33c7874871ef68ab9cc2dae6d81ca56eaa4b)
(br 111
(pk 8 26 0x29c168f617b9be19a71cfb57c5386ed10e3a368f9ee1aed37f8cf557c168131dcf45fb8f7b3b7587ac3a112bec4b53637b5b0c6ea452db23d7e5b148fac85b7f29c64eb471ec3e0e1689cfe679ea5225adc3a1f76c107b39cb9b6a1e8afcc5caabe6f12c4aa7d43eb894a5427f310e99e6d7b9bcb41d12b7d38da0b509f6ed7512d355ab80ed511b35bccc9f9fce391d6e6b16c7dd7c9f8f529aea95112c7ba98555b43d6d8df193ad163935d53b74c3bb68df7506cfec3bf66c0e552a7d426d67abb6b42cc783cd9b0e5f34e0e55caed0b1c7e54e0ded36c167f61914593df73f47c3a1b964f2decd915ac1c7d94bb416630557ff)
(pk 9 33 0x1bc19adb4e7303b5c4b1141b6b81ceaabbb54625afa71d427d80da2ff8238f165cdec39d45cf25cceff1c72ede95957735a2c9b48e2da85cfcddd4dbb67f48ce682f76bdf9ff4dac7b796b5f8675c7c0d91b7bc6b5c3bdf66e53b687d1e23d9d16d712dade46bf91f1edbc7b7d9e43359fd3ad14a9edc16869de3d674fd86a63722fde797b62971c4cadfb789fb773b6da2d379c77bc6eed9b5048f0d8a7273103e799cedb897fe6bd0cba516ded5f0ebfb594ce919481ddb5e603c5bf5aef712c671f11ca2b3249cf4ac7475c4b5a53d3268b3ac2d833cb83cfb695bdc9a661bc6896ed8a273d2b06d22948e7f0fff915e578e795f896d67f2287dee4d508b6ff25cf1c3cc5b4ad65269148ea5da8f0392fae870dc2d84b6b47a503a856e0ebd917fc7fbf6b9ae3e9583443d6593991e3ed75a2c99cf6a63722d386ee7e1c325de769ef328f593fbfd2d36d5)))))
(br 152
(pk 9 25 0x3e7f76dfa62a1769bc0d894bcdabd8947c1b862d499bc67420fc6ca72c9f66bcea26a4169edbce6331eeaa560b61a26cb36d3ba9db12f583e1cd6b59905abe53ae1ee9d87c61ef8cdca7b30794d98929aa869aadfad530d5f1cdb1dddb5284c629a689263ed6e308d044b04b49a97bb0d66e353b7bb41e89ff8b4a4f1c1b6b8dd14ff769a24536965fa41b319aa93eaaa664e973c73a3feb35e633d6255a618e8b57e7dbaa9398911154647b50793c379523a4ccddf4b3332099b9fff1aff74e7e86f8707636f60967dc7413a84e53472d3f9053d55ee73368389473c3d72ca14a373e8f36b56b12cbfff1f2f08a24e7d49df7e0be9b6ad63321a8c7dd983cbcd3c522b6b97eea532584b350fa52be1d7303e94d63c1f46d96936b8966d84da841b66dec16e84fe452ca4c1e1fe3e9)
(br 117
(pk 9 30 0xad6ec2a31984ecb57c64aaa6b75184eedb5a4c66e365c79a843c5a3c65e49e6d266bf55f6b22e9c872368e626a6bb7ad3fbaa2d3dfaf84fe2aeb990d53fe68b5cf116be1d29eb4d18d641c8e9e43b3e6a45615513cf34c3ead4b266afdb366a31f5b2cb26d6f8a7fd85b4e32cda69b596aa09f58df5f29a1dc67bf153e34a75f9288fd7326a7f1f186844be4e7a2ce622a1dac3e4b2135c8f13439326d4265382cdbdb659cf12b0acd357c3a2c82d5f351f10e4b2107e184f0c8c90b76c772124493ff35ce877cba72982c77bf07aa9cf57c0ed7e50276fa4da36edb5d161d6b26986be6e3dc4e61a729e192bfd4622da286eea4712c3a47a1ce30d39ed03be36ea7f19619162ca2dac3aaf98d8a9a22b6d314eea1dfd1be7a53f698622928e42c7757dc63432a70ea3653c79b87c841e43ff23c6643bfd48a6ff21d7e53bcacd99d3cbc787629094fb421296520f21de6b3)
(br 84
(pk 7 21 0x3a23a20ee9794b29372a378da4b5fed7e919cc7d5c674a1cc3eb99b2c8d7a43ee55c69ec3ac2d4ac3b3aed2f190e897a921c071f7e8ca9b098ce8bfcb2c3ad768b278f2666d9d971f6d6d771bca46d6584649ece1693d4c6f1b4d0e9c3ebc50b6374e0f)
(br 167
(pk 9 28 0xce6491d16971baf371a9c4307b6867215b8429172a7b21ad032a137afa93ccf2f773f3ccfc9eb48f6d96edf1b8958a9b0f69496792d9ee25d085adf07c94fb612799d55654ac0ec7fa59f83ef62d9b625abe620761a4dcab1514eda7c5b3d5294b95279ed939144b5940e3267ad62abe62c3748edd3bdd93a84cf479f6c5b7478d9fa47aa8868d8a58c8452f623db967eaa64108d4f18d9eb4c35f6183c0ede086b70e31916fd5f1b83cdb01fc71e871148da56c6c9c95b7bb49890e72b6e33f0e21e8463f7707a7d79a5d8b4cf2e302da8c79084b2f4dce9bd1ccf39988950e5f90e4348c52cc6f32febe2d2588f6e0856ee54874cce8daa85eb58c7445e61ea2628e33a518c5ffa85f79adff4439498ccdd3c53c949907d629143252a68bc7332abe2525adc7ce95e6fd0f9287eb)
(br 172
(br 97
(pk 9 30 0x2f1dcdeb3f33c6e7508c1ea106c0f8dd54354874cf86e74c36f989c65b209984a4c2525e5acb4a4372aa1499262f3121b95bf30f8a1692a94fc3e290f8bc9fb0ea89725396f9e5aff986a17f846c2db14c431ba9279b4df9732667ea46e67a85fa75f2e559390d8af77518fa98793128c9744bc9bc629a4d4bb6cb0e84615a8f0cda268bd8c519869522297bf8c754362b2ffc523935ed0683459c38e69ba243368956a8de38f7a95321b153c5347327ff3fdd46aed2d85e94cf3180ece5965a6dc226b0c6399efd6598c3a64c50daa1667c8632c557c5e3e42084212185f277e733c716c1e1f52871d468ff9938e37e77f4c84a69a1c994cf0ef463ca5129c8fb95219f987e4ca3b718723f9ed84a42637bb8756e71dcfd26791e8f90ddb519982ff772788fe5864346c2f9326bb6a4db38c8ea6434384de30394bc7fe8d90e5b30e790f8e667551a5c856e4d78e61ddb5321b9d5942336cda51b38f4230e4fa637d28b6a16a2393f14ffaa0f0846610a524893424311fb6718783e23084b6e54d4562573e9)
(pk 9 22 0x42cb3537ca39f4266d3dd964b4e2ca956e6a7361d96e93144d9fae9aa4f318e6136f63e344dc37293a47cd59c525294c4922166c273bd653fe56aa3aa3b44e610922671789b0be1327826decf76ab4193b369a95945ef378634d3a90dfbe4924f61d6524484109449599f9be4f0fc5851932caf2bb4df0f88eb25ec5a6187f2aa85642a762a5c0e297b3cb668b6de2f08497a717ad4f92ec53d8726f744b5ef3d89f8bc6b24fa9c5a65026523e7493cce9f1ba987cfa8595a37821c39f7c74cda2de892f1b148f9ed8a670fab5ff30e7b169c6cd93d65553e46dec84a6f1c71ac86cda38c85513527968beca1d3fe6acd90a2c1b27a46b294df649673a43ea72d59a59b76a7d8c3ecdb65324977bd2371a45fa6f0fd9fe6e59f83821488bcceb2594dad7c8a54eb719198eeff61bb5845ace10f48ddc66aabce8b43bb278dbdec3bb5d2c237192e9671aa7aa837d14a341f53379de9f0f))
(pk 8 24 0xa37da7dfaa376cc5283edb04dfb8a53c5b3fe842f752ca6e3bdd3547e97b1698cf749163efe12d1c1f822e501b0d26a8ffd4e1c59f9a81dc1308d7e94296e6250d1f07ea83ee94f27d26634baafe83e17ff91dfc3929ffc1d67487ce92363ebf4ada352a83e354a99ec5b05bdcc8258b2f378f6323e679fca36b658c82ccffeaa39fb8164fc8aea35475a57ccf7484e320f2d6f85fd33f9cc1ea1e9179b61d57d865a07d2697e9ff48dfa87)))))))
(pk 7 39 0x46cda3703abe91a2d861f14eb21d7a4fe2a99ad55cb9fbfc662d0b29c84d726cd8cfcb71817e51de1b98d0ecb2c357d96b72183c225a6a1f66dee3416934ad4e643b8d6423386afbf4a5faaa99e7782dee1bc993e528b0d21bde9d73da11bf5049aaf45127a36fd59b741ec512c86e21121cea0b2cbdde51cfda10cfaae075f99e4d57d4ed70f98cef49d7916ed1d))))))
(br 125
(pk 8 32 0x696e6e0cede561925dc8ae7362b8865ec7398fa406dcaf7a5862baff5894b66b77a7cd413b0a851335398c62ed14ce656eccebd21dc45b4b8d13eeb06c216d0ce260d5b90e39d5f3e19b2106e5da913d9e957cb727ce4743bcc4166a353e7b36a98f0731e32898494d24191acdd8db2bd0490e899ce3ca4c48f2b8969f3d87e4c35d62a0c9bb251943a6d01abeb735249ff5d5038194fd52a82d280df49bb8d13176dd8625d92aa4a4f5c155565a26b324874b406634acfe43a7dbc8d9fd948d50965c4c627d2f6f8a497191b7b5515cbc1a0bb3e4a0b19d735659df0457ac80c9990b2c1643824f6e28ae34b91f816ca52fadc417764383616dddc9d2efbf06ec68b23f0494b147390e7b93087663c5d12c7abd251785d15ed)
(br 119
(br 71
(pk 9 36 0x15e67485fac20d9ccd63d2e0a74ab4855eaac20dcec873896d1315c6d16c1b0247d3e8436500b389db121edcb292c37842518eabea149b39995b83653b75abca0ea9d6e1cadf2385b8ed38959b4ed2eb7144da66c2c3238366a14a74380e9e872b08c90f4913520865d161a49f771be361094978211d426b63c493690bde6744d5f317ea4d836718d0b6ee76733546e3c06258ae4391d6e29f469c896d23e2d1be27f1686bfb06c517bcd51bb291ea71ab79cf66c662babe0321d6e19f48960db8aec8f2e53aec093b3769cbc4fac53814a76f51abe2503ac773897bdc8710fd28da4d82c979dc78719bc8406bccb75a360b322591fb4ed15f76677b9cd6e10b5318e7d2093897bf43bc6e3ceafb189ad1333a36a6d3b3fdb896ddbd051a7388c42322850ac0673048748f31294adbcd4ce1a4201bd46c217d9fdda2f1500f7a2c498b7d5da59fb64e1bbac521339b48a22ba5d7a22db8c5cc8fc156b1e5bc6d4d9fc4b7b0870599cdf6e2f33a2da3d86050bdbe9c0a252fed029ec546d7443225cb99d42bb21b9)
(br 62
(pk 8 22 0x1763931d67774b94b0d0263bbdc62bdd75c857295ba9d267f1ab8a394fae05f75f8d47462061aa92f151ef7415898310b2edd9dbb41797257cec5ee219d67bd2a567a8d8bb337b1f631676bbd78923cbe47b5c2c3389db9252623727bbd2478642f5db150ecc6af76d96f7249b43b1f4e8db3653cb8576b5ddc92b7da26de16c7d92bde0d86dddd79ae5c5e49186ef89c4680dd64a33bb2488ca7126fa2c53314593a5decd6dd6b1e190eb5c2c0b899135ddca76e264f2ed78f04bdc2b01869ad89cd1335b51792497b923dec54319d1d71f265ccac6a4b21)
(pk 9 34 0x29d86024391f582403e505f18f5c92af452d4c629f5928e865166acd94c4c4a296b3b01dd6ed23e764add2937c52dab3213544c282bae23dae139bcb42bac14976a2fb70023d17cda375ba76e90a7b74434c77647338cf130a7bb0a7bbd13bbba8842150ad13674b75ddc8420adda76b3730f642c9cc6474918acd8a2b98e4c9335bdb51280464e435e7b23f338dd171e21c975c8fb95e9cc57dd1d1d69dbdddab90a978b90c9e92a2c2362c780deeed0f4af45ddacc2815a8bcc6930ca390edff8e0286c7976dbd13ca34c4abc4627399e3d7ec3eeb57d9b5e6c50352cec33aef754416631bc3f68c7d5d1544c66ee7467776e37bcda74789f6674cf1ed71685852146c575e8aa0a47f1bb04af4d48eed46c552b094136a589f4e8d5610ace619b10191c8f4395fc62884326bd12c936a95a840a5746dec36908d758b6b299c922590ecda36a115d8a150d4ad7b1309d8ae67a28992af416e423f69a854bcbb4ecc689af4ce959ed1b3fb5d724721c4b15fa4a7045f6e3f59fc4b0598856ec6bbb17cfe673dae6f4ce977517bc8f6f358d1ee367162c4cc59d9a8f65f6ec9)))
(br 151
(pk 9 38 0x7cbee554d84ed6e75fd9b6919fda8ee4d252ff8c35ae289c519825517bd4e391eb893c93af51b59349434d68da4c7894740611e8a6b267f0eaa24d7186a1c8df2a21d93c8c32e6af9083fbbd8d86d7249221587c9a4a4985dd2dc42e54960cc78797e05019319adc1f4249893d617ede3c935b8538c08966e19203052a99deeeda136315f27ac4b36da9230f0d6b95c4898a151b314b2077f6dd46c7a9199c0615c9b8acc341e17e64066a93217314e3e844b15cb63fb5c42258cdba0f46e760153858420b579653b710feb21f19bb64d53b759b749d851bcf81f42755231dcdb249eec6d6e37f61a6b0fee836767f6b7f280935c42fa76024d1dc95c5ae16f443926d4924d250d02c0a953edd73f734ec372b97445084ccce159286e9e2baf492aaddb9)
(br 101
(pk 7 22 0x10d787c1f521a373161abe165cdd326909b6bd15d6e3cd19d1ef9ba6b75e6451a98a938f6266699d59f2ade5335659d4a25315d7a52455b9cd46bf150a2674d4bfb71f0ef4d696d6f448df5cc5539d8502a9aa65da707925ba59)
(pk 9 36 0xe21c4359756363d3131a9965673e33357959b24b75c6b957818e23cdb753335619640e2f8673b1e8eed76f896dd213bc575b99388483f4e4f8e82cbf048d86ef599b55e1a47f1b796ece1fe233858774d1c6321fe3ac62c8c7461b78caa24fdfa82dad38240f7f1b7f15e6ed24a4382c064516d85cad39a9cd93ae42a0962258e35301b9545aa3c42ac9c9fafd3e4382c1f71c8c913ae71ee94e8f31e364e51215af332dbe4751a848a53b5326e96c12e548713e82b0b14e65cc198d147c673144afc2c8b4e11873b783bc378c9ad74e11b74da27377954a1aee30e7cb6f320e5bdbea891c1239b1152fc0d3e25866625f99890ede4a19fea0b1d210a74ed70d375cccf0190aa8ceda0b5089662dba443be4647adcdf26b580dbd7248874ae29f19a8ae6225a84c5108af4e159d8506f76cda2fbbd5129f8cd2f742835c63e4898d3b50ae548d62f96412478e82fd39ce0724b8a56d72106fd390d7abe9f0295ca5556e6e0df3383cfeb9a74eccef41de2dabd28248e076bae4870189642b72d36a36594fabe52a6370fb75426a1d2e83bc8f5f8e7a6671e8ae6d1b80d7a4f0a090aecda452ba718b4e0737c6e15ebabe9f2912d426f93)))))))))))
(br 120
(br 139
(br 146
(br 122
(br 167
(pk 6 16 0x2e6c90601bcbdf3e4df2af0d3da8d55f9b3a536684f28e245510a0b9e7590db35fa81c83e32cefdba15)
(br 212
(pk 4 14 0x1491c230527b8c120764edd53a8ce6bf35)
(br 154
(pk 6 18 0x13e7b2f1ecf4ea17b3b06bd22ece093f7e4182f54afa70e6cfe45797e129c0e0381e58ce7f32179e4468e7eaaf3d8280d420d846cbd9)
(br 192
(pk 6 20 0x7918bdda0bff3a96fed93942b339cce97bc68664e2e27d5f190b82dba8692a89a5fbc3271fff01850bd3de42b35)
(br 160
(pk 8 27 0x1e9a8ad4252c9d8af7895ad0eccf659eaad5f0e91ccd938492f23bfb7bfcb39d1e3094d40ea4972f4bcf63eda298b2f53e6a1450bde1c57d958707c28cfe33dbde86250ad16f2832a2c9d3cc9de4f283509a99e333e6432799ea87a092933e119124f20d32d60a41a5dfe8294ea7f0ce4193f14554fe919899b6693ca25da5483f938a5a85e3a47173c99d93897fc11cb9ff510e8a27f25dab2c3d09d927d566cb523bfcff67dd)
(br 186
(pk 4 5 0x5c2b19508f37ae6dd)
(br 180
(pk 8 28 0x148e50673e5e6b1d3d49eaf96a58a65cef1c875cc670b1ed7a1b20c6b4f97f900fdc6b520ba738c2b79d514f9ea119cc2d0b0e7a82355cb949a2f7acc6759c33a5ef78c4feb433bc164f8bfc92b3d4395ca82cef21a852e26c9e33a0c1b541ad97bc29cab3cd54830281874d9f21b2ac2f9f177bba8e54ccafb99c69f60def4bf97ba2c394c21f1706c04c6d0e57bb225cfc1988dea198ac3d0b0a5244e1ea0d543a0ec79d66d3cd520cb20a6419ac8c82b65666d278f6afd61999ef43341867ca893230393d3319c2d46afa464182cfbf3fd433a7f59871719ff1c1a86136aa0a51bd9b26551ff00c73a127d9dc6f24fd999d279061793d167b554ba19fe3a327fa84830b13e3ea10a39fbc1c9f19059de41bfc8648875544fa6b67dd)
(pk 8 23 0x23b7f9fa3c9c3a777056229f2347093f960dd909f68b12cf2d05843d9582d39acf667fd4d7d41731c7367696f2cd4b068c5ff748ec41aade542fd58f69188ab625153b64afc26883d3db164edd1a0a674fc430b82a5cf6dd795444d8fe3103f6c4bc147a1751b0ba88c1d758d2be7cf633852accaaa1d65819daa14760b55a2cef57965fa7f36bc82e8359aab74362925fceb2b668e42300c7de4f2e3675995ea1d60dcb07c72c1b2ccf54836e83879cbd668b82cb286a85c3a4194214b3f2c2a76cb8e17bce8e790520c236e99))))))))
(br 154
(pk 7 30 0x1180d66735f90679e2678caf716a93cfbc0e2dc2afeb95b11f59067f769ea6794abec4bddc5fa2f4f6f2caf5421cffa56779ff9627817056f4ca92a418275af546a107f2cce6a644fc9c3599611c9fd5f6f65bda4c660b)
(pk 9 32 0x2439ef4e36d9ec174e7946f3e3846097eabc1651d6cf6f799c680bd9ab2c8d93e3964fb37b892a6d059b8a733a56a0cf649e470599c12ab259836ccacb2b5851bd7a7f0acd5ff7e255846eef2feaa4c5a1a57ae49d478fba6b5eb31957ca4c406a17936c4b7e1ceddcdd6f0cf2587531a09426047ba9a749d5ba6e307ba930d81badb45a65eea467b5ea7d2664e16143457ffe2d4aa62512d48241f4d1bcac7b4f0357facbd3dbdee949853bc6e525a6ee959f60933aa7541ce253295092d3ea8cffbd2f0b8172df2af8c8dd871ce24a19b34c144f1107d8bb7aad944f733382e91a0c4b1c787973d88e3d9b2adb796d5b9d61744ce0a6f8240e41a7dd261d4866bee7e08c2c0b2588305c6dd3d314e2e9e672573ff2058ce23539cc837a96e7f2e6c9b4b4163705e9ba2530b7e4f89446bfe2349f0de2ee545b7e72aa55fab20c0b99971bd1c0e0b0494b27c3cfb85ab649339ed29b2fd4835579df9d3a9846f45ecf82bde4f0880cb42ea171cac25055e8577e32b282c4b51907ba93d7)))
(br 154
(br 127
(br 116
(pk 8 28 0x33769f02bbde4231b83fe22689b4763e6fe1581c073de3d04d1d856351183f0cdbdaef354513dc78e4a99a098a5b140ee8bcaf411cfb06348ece72b07b2347a56bd0d85585244ff7665d5028d1441f836db23d7aff1ae0c26c5106d2b73f0ad3f0a5b92437bcd473af4639b483b32cbdbb0b1772319bf57a1a4d3c638caf432bdc7831fff4e2911231d86a3ef718e6b8395f5754fd4a9569dd87f256ec6976a89ade94c2cca11c678f41ce6ad87dc6236583f297bc1ddce3c6b7a5e949995c05de979ac37cb4f06b0ee0e7556cae06a31b6663e7043e23769066ea1f8f2ec37083fe46167dbb6f1ae3d3c278ad4207411b93f38e6fbc80c57cb308f999de85bff0f10ca7551da8c2339b062f1a95d3f87)
(pk 9 27 0x334ec0e8f7eeb518d706023d73b2091c640ef2b14af6a14924a89f9243cd2cbb5eb0627d74566f28507b146866e7fe079bc0ebd4329a781b376c89d83b3801d05234ec2d7b6492bdff2799e560bd4d964a92239daebbaf9322d4dfa1acb7bc6ed95fb55249cf32d9d5f02d58f77d8793c83af89ee8f2923b2cbb67546bd1eba26799c1e2f2459390e7ce4b0a8c060b796ba097ffe727f4c3c615b95476e2036be2a098ae6f2ff0663eec280bc9933932b03dc40faa4f1cf5d76fb20b8a56496703cd77e0b4ed2b5227b8977acd7faaf94b50cef79f77661e76494d3f473d328d1e0fc152b1f39d9acf97abb1f7c7648b6b93f6c9b6335180f7e21aed4daeab8f57c0ae3f0976a6489b6e4afe0924734f2ed4fc8667fc165aa8696c9ea32afeb306bb3cb4d54f56b6c8ca1a55f6b5e039b63ae11980fe76578d5fc106b557ca53e5e3e2ec29d596b9492a11eabe9f6b39e4aaac2f0f176db24b2c750f57d42194d558f41c9f9c59cfe3fa3bc9e40612d72fd495cbd859b49accd6f9bdeb2ac38ae4d06c59f64f3fda273550aece15db481a1fc90360f194c4a9458726aab78342c55a6ef29d78dc1b3f5b))
(br 122
(pk 8 25 0x2ca7e84a63b7b01ebd5585960d32556582e8cc5bf1ee0e1f95e2b1cf5c1747248731f238cbb209015cd1dafde4af9f2b8fe5965aa9b6d723924a41705c15cccb08241932bf50fc73415181d84e6db5c7a1709b07fe4afbf1ece6f22ba703e0305c1c7ac2aabfff01c3f02eb91d4209118651b23e4750b09cc64124181ebe3c337f87c3c67457c0ce5db5367ec0d03c167d59f87ec481fb822bba94f46c207ea4158368e3c0fdefe40fe840481abe1ad67f416151bca851c0307c9f05820e03a920d191ece03a0f920d38a352070f1ac1f05a5965eca147ff2f)
(br 167
(pk 8 24 0x574fd30fa8ce394a0bc856c2341f83e9e490136bd7e88c443c0b8fbd83e6381f5d88e3b06abc0fe37e194065ade0af3efd4834761583f2d07844e2de5d8b93c1e3b6c8ec2a34f83f1b78320c682504dee9c9f710fb3c29f89c5f3048ae4f7243c556f5ebd906392e30f04906aa11a66703d6a3c47458dd422da3c5eb6125bc1714b110923504135b3c99d16e09bf3519ef4266eed2b628231ebf18e6787f0e13fca9b72ae7e3285d761183431c0fadaee9c0eafaf31945a655629ca5a3f8bf36f044ad88d5f290397f79a3c92fccae0aef4f34208fbb79a7e24950ab6e74f4e3599a0d856c19241ea6d76e540eaf923fcc6247a0908d38ae52c2341351af542e7ef611f4e1e4903aec24ddb99ec831fd693)
(br 97
(pk 9 25 0x78f6490b8dd3dfaaec2b9230bd5e3f6278781d9edfa88c5356296d888322f41329d5bc29ab05c28dc5ffe726f4ab57bbb82ee789bd102382092d76c577e6a1794f9cd76e48f6fc37cb14ba203544926aa60fd88c9e2f07e2787976192bba8f9c446e48ae0729624123d5a174f9854db29f2d0d15d965dd388853bf39ff91dddc08b5615faca98ae1a1583f5f9bd51719d4cc9fa7ab12a5388abdcf0b69a7d2408ffb2e8c672a33e2578aa9c708179208825c9e32ed255f4d0e7560c8388d9387bfebf0ad5f07ecb16d197617c271491f022edb0e4a992371ad79f7766d24aca906e306c67e49c42de87d8891d4241a79427fb557dc54e1f285cd4611379785a1fff028894f3e15822de0fb390630776268506d16e37f6919065933f11b692595049adeb3cd93999a5f8a458e4b4ce470485ea6935b0c756c15cef4e53e129eac527771f279942db07e8cc233118234f0f8f)
(pk 7 20 0x1554c45ef39d04fc90f85239b3567fe4e4d165762ec18fb2cabc83e205bd1b2e25a6d87eedfdb39fe6f2f0446f2f4f0b2b46e3797a48e785c6fab9f3fcce37053ed3ecf364e2fc5299bc5e8b1b8e77253ebd2dad81f5a14bad99cb26d1bbca9f28d425e56d3ce354125d8bd3e4ad39c91bc2990f)))))
(br 166
(br 122
(br 111
(pk 9 27 0x66c2f2745cc27ef669b2d4c4e3a3c7adfb0e769a6533d83ceee733f81d059e3138e0fcfd99d252088d067c7faebe6971aa8292207eebb4c329af6904809cbb3a476c2e8914d83a38d73f61a83e96050bdf8af0d06cbf0ba6826a9f4be0c0388d2894fc7730f12ed63f271a8e8613d3a8c5865ea21a6a0a6883d83255fb3f69f83284fad6854c2588cf6a89ddc96f4edb58f5791ec505c6f766cea1a7f327118cf876611f13f5a43a0d195421d4fb454e71a91aa51aacace84ad150838af8ec232841cd49f4fcb4af46881d5466030fdf9287fd6750d7bf6f450c1d20d0905557a973a9a2c18f41c537e4a21b523d7fb25f9a39fb2088ca89ec329e8740f93942eef46415f9a2ed792539aba7d93f1a29f41539053f1e3d371a655db54758073f8f4c40762333cd58bae5c6b71f44691d88e2336aca92a567310da8ff8a173ef0832cb92ffdaf4af2ca1874434b5403695850cc554fe5395bc97ad4ea5b8f3f65ebbb83ecc5916957b9d744b2113faed27ecc1f59de97a5eace7ecbd59d530ec5579690b875f30c90a8f76abab2f18376435af795e89fb545871986acd5d36d367)
(br 127
(pk 7 23 0xca3aa3ddb51b2c64e386dd8579db35e255465cfe24483e73f838071e7bb6ca46bc9f864f35514f9ff74d979d2f424fa389f55975237c916c935426d5520d653fd3036026d928fd6289f69581e5d3ebd5fb06dd250f12ebd07bdd2b9f6286aab093e3e4d20d4c66cc333567)
(pk 9 24 0x7b9d5d219d4c5954d2e2c1c4fce7238c3d9b68a5fa9c873df9a5850ea06050dbf1ad38a28259a6d7873abc8e0a4a82f99426be98f155fa1476c1c169a11239d9b01c9a469b589034e54894cc75620d749e8a5f31f32cd3f33c12be3c7c03ba255434e6545769f80efe7cc8f0dc5307a59ee1fcd9d31659d7894f9be697482c79ad2ca38b752bcd42f9e7c35195f3050460339b2767ec86a655b0dd82bf1c689741a85513ec3e82cac1ace73c558d01e7cb48c89ffd753edec3e74c141bfad668acc3629344723299d4269f36874ef05aa1ab6953e987073ed6541bc639c1b01d1c0d99d563c418e80deb29bbc2f48b8fb19d290c6d7b754c55c5eb22e7d4245e5b3e9fa9c8a2ed1fdb41a251c3fb06c28ea668a2c9464fb20c2e6d0fdf97e3a6b539f6fd5f929b54825dd3688c35e406a6cb398f4d15086c326be3c4aa8852bc2750816985d3ea30e8abbb5376829e8bbafbf27ecc62ce19291f12bdb5d9)))
(br 137
(pk 9 26 0x16afdac5e5eb083c86d6bf2da7268df830897e832fd2e2e0697c8c25657872842e3748d877199de7089b49ad6bd290dbb2f6a97ebb1b99d5e6d5520d8335ae82f616a13bceb2a6887446bb57aca6712c3ad6597952b1bd44b548c1e2d112686546668aa8a8e5aefceadb8f7417e1d2e91afc0c0188d544ae1c17a116e5afc4783b198937f8431839e60bacaab0aa232809d0bc806233383dc4508b99c1ea89912d9a8098cdc5e5225083993e5c763795b8ed5ddd60cdd11e7a6ec7661d8b7a5603769a72fd5611b8e046fcef2ad6d2b0d1797fe41637afd869c4b308f439cb8f29f51ec22e18e334116de576a4fd6879515b08abd8319a9e098efbf65b7474c1de94fa6baf3075d6590657ad00cf512d93ae56b50aa846b21945e3a1aab136ec08d55c4cabf4786b0948bb5a603be11a7d8e6adda08d6417aa5313823f39b5ac253ed4e0bc3ad3b42e6e2564ca70b8dc3a4af2935486730ec984cde6d19a9ca749bce677194b209d0978ab85061be59422fbd068a69c1b85e7458b4dc164d55dd7b)
(br 171
(pk 8 30 0xcfc5a33ec85cc87b44c7b5b3cb865d54d8e66671352551efa8d4e7960338e2cc766c9ea936f1befcbfe545f871fcfdc7a497ea826328ccafbf0f5ab797ee3af4af678f1899e3b01d38f33ad9ea0b16c19fb9576cdaaa7f76924a562f38e73255199c06bf4f8789133b4447ec8bdddc7f37423f75b2adfe6df53d41379253f9ea71c5b65a3b536d4d13a80d7ee555107a7e473f35e906f682b3)
(br 127
(pk 8 28 0xcb6b14b02c52c26c6e65594de5da95e6fd35ecacc32a544b0f5e71900fba41197932259695fa0e552a8acf598bcae55cfd654cf7bbf4fef2b34acca07f75b2526252c4fdc7353752a25e312ff3065a91dc61641038ee2f7948f277a6b64f8328efcfcc0c0f1bfce8ed5e11dfeae2730f519fabcda0a25aa9ae101b0e41b66847e77616c75cb55558cbcb3cd76826523291c0e35873f30b0cdb341a658f73f208182ca37740e6745e25fe6c9c065d91c9304e3b00dc70ccac8fa13091ef45daf567cab652b7187ca59e603192381ce559f7e30846b33f80ca40f7f832e502f08963207376fd54bf00dbc463585bb02eadad3)
(pk 9 30 0x269567516c5d7e57d086b2ce7ba2a3399f9d525016eedeed5e5513a89e6f7790cabda24eaa8fe6333bb85b196108d04c19d5193ab13f36cd7bf91ee35ab78f7e7e622da026aa32cfa4f33aaa23b865466cf4d46353a81c52c02ede3aebbe3d351e0c6fb940f051a8bb0b929e653f206c654cbed253f706b8f42046656c9ddd5b519d4669f17de8d5ee3d3bb8ee755098a8d7b2b07d85cc5455b7bbc8c50dfdf2a3291bf4775ee12edaebc75cf31b44951255e47ec6fc399e676984ad331579cf66d2361c537afd790fd519ef2d45ae67bd1df85e963c047f9b8d5eed249255f9cd478542164f8df96f64fd260171e5e91e7f476839616c9f8f51da0859be7ff307eb60deecc49fb0ad0ce0dca874c7dda088f512267fb27bcb0c397f9874f504c5134637aa833f5189b00e7d70633d6cd91f99f55a975532196ca468ed04d46aa0583f9da83c073443f3754adcfccf96ab02c756fc2aacf38fa619d3e820d9fff3057e3aa23dcad54ef679b27476ad9bcb43216f2e9b0665f2a6616c579aab71eeda1da026336295b3cc7c73bba7d760f4135e9a24fd4607bfdd)))))
(br 174
(br 118
(pk 8 25 0xdca660cc93f744b2f799639057b5a2ca7aec9d5572a9f11c1d47b53aab653c3aac641e77b2d7666e997bf3191ce7785d167572a239a9baec52c2f23a785b7e972387d385ec3b2e848f66d058756d167dabcda5a7783ceabb118b7de178dca5ec4a9aabcdaf291cef5d93cadbce6fbab487b1ecdd6ab6e4a7d5543ae1ec328bb57253e735533cef5d82b5c9d65838af3a9cd2e52575d9df5d)
(br 94
(pk 7 22 0xf794ea77bab15d5e7eeeb2d42b2bcad2b504c224f7242ed91569fa74130394a5c9eaf846b2823f241eb85232d903bd80cab84cfcf5d04c7be54e55bafccd47b527cc33b20709b79fde2d3424f3bc832964f81efc9f8f1420f5d)
(pk 9 35 0x4f82bb40280e98d2c9ccf7d51b8f9cf99e249bf5d279edfa1e23b582e1c0a426d71ea27f0465842e426324a86925e51bb5b883c1f91d690eb6cc18f7b4ab0a0d2d3236c86506f64f35df94e3d04e9c16b2d851dbc8aed7a12c99e0353a461e109bd875069d5f50a098aef23d35ccb2d7e5a308d2563ce4bbc8316917a653970681f31ab4d5923f24da6434bb0e07f69e5daaf26b0e221703d6907c63dcb21e4d03f36af5533c221720d874f3ce37d46d333d3f5d299295d15c0ca153f381bcad3a467b1ec66aefe6279ec66593171115520c2faca61a4896b8eceb62745733dac2361d7e0e00dd17b5990dc5eeb28d7cac794e147b3cc7abc9d0bba249fec952e3ea07b4e1d8f01a789f5d03b0e23cae998781d872740f5a4cf0bd0978397694b08aee24f5a4535641a7d964e82b65a815eaceac26f8d1e99ef765bdb9d5fa3c0ed73bc9d1ecdcab353bffb3ec721ecc889db5b5a689f31e584e3ca924ed4fc79a1d60c3778e2bb5eb74c9a244f615e715667649eaa299f15ba75ddd)))
(br 116
(pk 0 0 0x0)
(br 122
(br 190
(br 151
(pk 7 22 0xbfc23303c785e0757fdd1d9cd167782f470d39b149edd7d9ae5dec94b158359fa2d66d73e2392c033f6a157a645969fbb82bfbf44675da9d51b31ea72bcc8249e0fc35343ecbc3c4f8ae84d700c1c478ec2fa6e54644607a466eec3a9c9ea67793516aa7a9cdeef28528eb36cba21f9f19972cdb26cc793d8a83167efb15c03eb472ec9615c4677925661ad39720c079f17)
(pk 9 27 0x52c26abd1ea3d9b00c3cd1d60fc2475a529d9bdc2cfdac7accd16136b367d92bfb172f05f4f64ef29dd97aa713d2bdd4259af14a0cfec25976591e9c2f8ec329982e1f85f1e178aed48f39079073e2484957a5278ae9f7d88f657f68ec1e4f85f36bd670976774172bdae294e62fe895a8504f78e7daca67401d291d9d57b394e5d8321db119e9d660f5e83f518a219c79ef8a5e41b778c0f05c0cc80e01a5e9af41e2ca981d98eb12b09ca7c4a66d9259fa050f26af42b594b2c39fc23cc8ba0d66495305cae119cf253596483aa028786c0bb220cfbdd02b4a2511b2cc54e6a7f07e2b8a2492ae3d66d641b743ab68ab1b76369446d496e906738174a82a733dae2bd953e60b3e0d3e678eb347673670230fc2cc473ebd8207e07fb384d9f73dc9f4a0ecb1d69c11df9b60382b4abd59fc7855d74e3b149ea614929720cce650464fc1d9a03bf81625b501d6476fdd56573645124a5cdd416599e7a8a3ac0e7f1c9648336aa99af0ca2cc3cceea209992c0f0b0cd889564fe12fdd4e59df8943f03cd211a55eb14e6e554e333d0ea97083d4ad54cdb0e4ae71b58799b662338f2f1f))
(pk 8 30 0x25c5e431e98a8401339e33938b8cd863d5e034b90d4e36b9b0e6706d161ac216af7b8c87d55ed7a0e6498f2f12deabc127b33eb12f1f763dd58a7974188f2f0bdede75f8517a974a674afbb05f7aab4ba4a99075d29c034bacc4fa67472aa6720c157ac9d7608c7d56ed295392f1e94cf5f83edb9f09f19af53338f9e77b2d3ba2a829785de720cce47530145f2705ccce7b7467a49f19cf66ea8446bb57aad9387d1e94ab6dba4328e29ae8dd0375e4d3848e1d08d4ee8a8c8f3d0487d1452b61cda157fb21d14705979065e85193ce33a9f1e17f2a3999ef60fdd8748f25d3cbbbf19e901eac6db669cbf64e3203bd98aec9711a99690475d27ee95cab0be980fc1d4db127f5555828f94ccc9f873ba1ee12907c1412bd57aba646ebdec9bbd24b))
(pk 7 28 0x17a296a711c7a9f0579f7497c9cbd8596bb6e85ecd9b84e8b0cd3aa9c6ba1f4f95e2f659c56a7c270a2d22fbd8f0b5697b193c7d952bd5d6ebd46de48dd3d89c744f53aca8f43a737243e0a5a7b032941168ca3c032f3774f8735433875eb92521d0711c65538b954079fe9)))))))
(br 137
(br 158
(pk 9 36 0xff1757b59d419b7ba71eeaf68c70d69c5c1b3b1340abcff7a9f609fdc6fab5a29dda2f860bbc9a83f02d2aaa8405d392a84c9eb842cf0c0da70b3a8b8361d9ea0b9b80a267daac3aaf7162557fd0efa72f833f930a555ca7ff12d426f0e8b81dee0fc498b928960fde70dfa9261dd65e7684aba16416db4ac6ee54022e390ac6eab24906ed4ac64b44f7f30c96d5939bdcfeae0143b4883d2671179e92e6dfbc49b78970c6416a307e67806fdf570bdbc1f99d04c0576d6373682bed2d191db5709b379cdb6d5ec27d5c4f2f3010db09571ad4abc4de4b41e2fa4c02599645d0ec1e5e3da10b25385a4cbc41c4c6712792b942e22b83f6b595564a4199cb5e45f44c7b025384e0366daedecde2f17027b617cad66d4a793331a8938edcfc663d193ab0d5ce60f7925ff13c2f6b7b19bca17a1aad133bcfb17d762be1c13ccfe43acd90cbdef5989f6513ddeab306fb16c3b226833682f591a25ed5db133b0bc76c5ed6ae7503b123d20c9dff92333c985edb3fbde0fae95d255c4933315d3b0d71a27baa49d8830ca55d669e490bd68b74e27f6a5dca8b8242faa29377ba85ba2993276df2775d688f22f5b)
(br 166
(br 127
(pk 9 23 0xf9878bc040eaab3a114ecd284ca59af7ce4a11862977405dbf08cadf564e37c67ce49bcf2b01a8452c36edd98506aa116a30a0897fdaf5bbc61be8b2f315aecd5131358c9f68b5451e11b8c7abd6725c06a8d434a22907268ce6f80b69566719435515e81cd61f7606e1af08fad040e0b29768c80af51662bbf3834da830ca6bbb3b1161d2641a2c6edd36855c0c12f2cc0cdd476fcdfa99e8b1960d7e9505e34470fc21bf84fb01248b82f17a885e49a840c7ce9f7880649b2f71af1c5bc5e7e61399464da4776a2ea8c22f3b1bd7e02251aa41130c3d277657a082f2637991bc960e7e6711192ee26211c79c63b1dfba41d60d4b91d779e6ad9259c65a760b3380cc39f60afc0e8f23949845d160585cdf5b34a25ed00c03e2652a92afc16322738bcabd6ee0dad3)
(br 155
(pk 8 23 0xf6a6625a906dd4799e56c2e9c65da618066f966e88c47aa906dd71d6c64160327f7e35192fa8489dd9da6b3753906b4aaf3aec3ad63936a2c9a7b2a8be494aa26ef0272f9d81e6b9da26345b84e55939cd4da8c640653716a2349b8c08dbff39196895834993f5d87452c33046def787308be76534eccf20d26c2626f14ba70a580f2c8b0f78712b5034ee089d9bc921d2d27e2368984a63a9d926296dee342659892895aa85ee2f90ee771e079bca9c8b6c9dad4e678749464a74f3610be762f93f30da80c8f0bbf17)
(br 102
(pk 5 14 0x3cea7ac057a52c320c5b2620e262fbf5299cb8d3b)
(br 115
(br 122
(pk 7 21 0x137c88d6baa5c0ed7e1653b508e5e63663e6ef20d1ecb196030b20d1e642f070bd4482f75197e99ff510605d3aacefc203b0e19ac5e7a8d1042c8384a7bb553ec6482837ea3deccb2ce3b1f3671f3621358bdf68b27b20ce76edfa976f9b06435452e136d6338d152eccb32891c8f792f03a9)
(br 106
(pk 8 21 0xb62312e0e15e66a4fcb4a6a7105899eacfbc39069316c795641756f074cffa24e0991f988cc36a5dc131ab3af31bcb78c8f488c5346ea314bed052d1fda4d611b8bce6fda10392d4ba469517c10d479a8dd8661f8cde37d3977fb57069bc99fb99ca2f8d728cc8e71e3dda9302ea24fcc3ad104d070da91d9a96d5c60f0e9c01b799c675e6908b0d8def1e3c8e1a3449da06e3d28ce83124ef352c8ea9)
(br 172
(pk 6 15 0xe5584bfd9abf5237d39e57c76a7e7841dd49923e187ab5c4ee8b23b8d960b7b81c231a24c3654bf3532d31681bc2aa3289bcd093f)
(pk 9 29 0x6f168c586ede22dd3e874737e2d82bb2fc6bf32560653e839e504b51db080da807654067f4e16da234557ed0e994a7d61987f9aa21a2565432aed255d4afc323a3361c386f16eafc661cf26aa528332f67a6031e5436f52d4a9d9607637b89e8f9dd8527acb06d67e3312d2247038c99d069a49ccfcd3f24dda1a7544d55f8efd544a6c2abd9844830bfa8d9bb4c04d8a432fcc2aae2d6ec29bf1569e1d865c30b5fed3f71904717cc8249dd987975a1a39e1b8ec53133fb188be4fc8e0d81c659365bdd877e76d524d7f845207edcaca641ed658752b3f5352d5f1d04831069faa2a524f225526344bddb4f33fb4fc93bb1f32f85b5782ab0c9a94f697f86036f0365aab9ab9d08d5fab954ac94a89fda9b50e80d570cbca92608654fc6b7e68bf44629d3835bf3a8c929cf0ce5840e388ee4aaec934cea3224f953ad5c3479a6d239c94ce07519cc32aa46a524aa881c64cea339cac35ab80e086a723955374f0c06a3338c9a2237180474fb04a42d988cc656f3b4651cb5073860ecb18782757ba5a7f9c8cc33fba17e94b))))
(pk 9 32 0x1ae4ce453d655d48a5b8c861a5967704598ede99b41bca675535f6835f6035576188e95a6f393f509062fc10899d86b601322d5561038adfe3845169712ccefd2d4ec6907066f190ca05ec6b0100c9a3d7e07794bd5b0f276ef22dad8796183d66573f65bb68bbb24cc3adc4c898936a95478a584e530eeb6f398de3bfe69599e59a7ec513fbd3bb97ad114da8e779d1efed2b14b3bb93f611dd246a34fccd5fac53694a3c22971dc2c8f672b7c637a19c43a3287979260f5a1d5bc672b74c39fc7a54daa887427744cf5182d7aa4bc05ecb3194ce431905875566b6b3b298ca17b55eb88c9ed0635ba9de8b618bf76fd69c178472f29b5ad92a79dee9c1b14f265f7e8a72f526133c1b039ea1d3edfb547b7794f2ced0206d5b6117d0644eec1e82cf576cce3db7a3c3227313963da92bda251a519c0f69dabf0f18d55a5d809aae556d13398df5ebd47b0b0d5596fd40e1da137)))))
(br 110
(pk 8 30 0x17aba56ca701579bb827a701b8a908d329c3fa77e6919fc2321809995739cf61260893f8e18f5b369c5f7bc7905ea3d994a76f8913d94f651ee3c9f8e9785e56f07aef79068427a9617bd42431b80afc657bb5c695b779f6bb19076a8f7560bd9b013be981132fb85e8ef78dc6f8820634051e335bae80435132dcb6f06ff71040639cea0fdf98cb79999e79c36b9cdfa0193ae85ea46ebd5d9ec164b0a66e0376c8ef74137cf3d0b0639295d96b78df112ba951bea99cbb25977264137deccfed)
(br 122
(pk 8 25 0x29c94bdaa065944c831c8be5a778c833eb818472bb9525618ca256719e3b069281bde058bdfe9c47ae8962e7d85700d1d42328ec174a2f94f7aab3690620d69de7d81d5d7bd48a744e3c078add0571762dd85a97b4c3575130a49776c9c942307e4f23aac1790ed89a3b4967398f34cc69b19e9c03ac53db1dbc38f0375d598b82efe2b8177b6f95d2c9286fd954e12c8ea40da4758676605d1d9cc9de54e47c50963c16f6254ba3cf63a0bb58752f9b11cf612f5f441d2b91e6fc4cbda895543a02f73bd767d906dd3391c64d6b45f2ca26abaf)
(br 102
(pk 5 21 0xa6f39657ae31ca9c5f44d84376fbf4f65b26abaa92a5dae110d)
(br 82
(pk 5 16 0xa76b37c3ab308cbcfe3277b2cfed9c53da25a0ababb)
(br 118
(pk 9 30 0x4f05e1de2ab2c9ec8e898365fad14c4f57173d4e23ed5f89890319913488b65e8f0bd3f1458abb0174101a2e98ad76048f0d9240e71ad3382f0bf880d3a0aac6406f61797d48618b91d16f709c6515cbe844fdbe47b066fa0857ab8e7508c9decb0133d6cad98671a78f1a2060a7897f2a827bd717e333fb365e01c155cfb0eaac648f7b118a513578caad84ef39a229611a2cdf50bdca703ed0b2d09de4ab060daed3c4ba9c5c655755bcb4c2fc557983ad99d14e957b30fb70e2d06d8759aec9e6d44c5f4bfbc7bab74c3239cdaaf0399ddac30250f9ca596bb7beba56c6f56ccf038246537c538770c52b239c658f61c534244c465ef729d1d56479914c100cc353da2925801e283862da9cda5870bd1c6f3e66514997455629c4752f7c7bd4b5f81c7a9184f13104cab430d4c7bb505ecc3178f505843f1070ecc618f29661c0ca70ce1d1eed05aad05863a05f4cb4653dfd11ebca795ef0e372583902412f2085acc460a5818466d22f968e48ec2571701d16e9cbcdf5e0e78f76825040eb3018c84e1f359f1bf20de5578a5b0e6779c1747aeb5)
(pk 8 31 0x3f12a54013369bb9221399d4b0c79fc1b509be7a91e34bc1c9a8dc650f5287727e1874230eedf8f17308ca8b36b5d52382e64fb14c13ca0d9f66aaf55194751386537047aca7bcfb48f04eb4f535619f6ab8cfb85bda2d5276e18a6aeaf3686810138b80922c1b0e3cb1e95c4674dca7c247d5ca7cb15e9d6c61a737c61c91a697578a5b8c6ba75a4f2537fb4a79182e660bfe8db194da4750978ae06193d4adc58ee0232969b4062d477448fd653ae5394e2e0b22f4ec4ab76552b8ea660df9a50f18b6f30b75ff403c481c1b861df09a9b4a6acaa66c4d2cd5284829556c24755c68b955f601c5e2c794a698112fcd2ade637f1276d782eed2965a9dc5d155c04ddacdaef))))))))
(br 140
(br 154
(br 127
(br 121
(pk 7 21 0x79a727b54cbf6fb782bd70a49bd4a653f297a09fc0291183a6e8b17584715cbc06cc4733a9500a47c427a9b782546a101e30d46a26cb01ff13d1349028c5037948e0b1aa1048df8f1fcae61eb8352215f594c091ffe1e08c8f7a716bcf9260f23bfcc36f07c12057aed4167)
(pk 9 31 0xce93e14b0f08c95248bebe4c917949a0b0d23c08659c0688d939fdbe9a87fc2b1befcbf1995cff1be32a15fc7de60117cac413306e6a8846327f73f17a564901ff53659c6571cd0cea5856a15ff123d7e3d7252b26bdebb3393f388bccef7b7b0626cc18df5e43498ae03cae0e779da95a8d4243078ae670d20b020132f79cce20727e0b01bb658240c025dc98ff2f059b68fa6cb4f99c2b21afc577bf0e6b19d49819cc3f0162ee3d469f17bb504ca7f24ff8c97f87bdecbc53592a7abdddce806ac273fa080d7e03c4cce05e23d19628650c17b7b2d05b69f7bda8a6051e4973f4ace6c1b2d26bb4f27ccf7a07886492f15ce68f5fb647f07808242b5f8ae0fdaf3f3b06d87e17df9eb049103b0d2679ae65c6535dff9afe513fa2bd2481d1332d7e6b3e7faf59c6287e431976cce4f1de92158bd9395e666285922cb0d4581fd187852c23e2618c95c27fae03f0f67856a372ac9c66717324d4926d46d8d229c38667616d47fecb027103aab2c9332329268b0da7c349f62b395434e6c9f016a195df24ff2f8f1f))
(br 163
(pk 1 0 0x3f)
(br 117
(pk 8 24 0xbf2956dbc05a793248162313408df9607d2b0156d3cae35dffe60bf5c2f36d1e1698043dad9ba859383c70a2d5324c99fe9ccc13c9f89ede154e9cfe0924846f76a0672dbea47018246382c28bd424956c84119adcd673b01403479ad3a73f81c23ff0cef4ad9575dc652a10bdbd7aff219deab0e8c878439dcf8646f1aa781a64858a7fde83f0a7a9245707a7d2b2be76052f32e4c3717e6ed412e335b8cbc2b8529d89d7268168f24acd7a0f3f964f577d6dbe37a762fd9)
(pk 9 35 0x14db59265b2f03dc4533b8547aa8e6f62b94d24e7089d545b03b73f3f9eae2558f15c1443d1ca749d66bc3eb81554dcbfafbfd96d9106b60fdee5950bfcfe7aabe7afd33cd70d526c8e8821576591aebab0bc7aaaca7d96f05bb69333cbe365ee7cd65f9042f5d517453e3303b3d9de2b86945bf54267abe1d659fcb3c92082a9b2d3e1f2caecadd5a841633351094849ae023c37fec9b61d65bfbd64f5f9640587559aa09b25f028fa983d2621320aeafb0dea13bdd7eed8ee472d04bf40787e7b08ce609617bb0efdd721a7c6565aec167799e1d03b1ec37b9a8845e2fbfcef7eaed3e6782c2833d665be367fd4e6aa67f4f8842b079ae2bb2d4282aa6a33adde8df03f321d05fb2570e6647a19ff2c8757b4e8203f73d70bf7e3fdcd861f8f07acd4e7607))))
(br 146
(pk 8 40 0x1ffda76823d7508a583a3da5055947b118c99b3fabeacab0938c7baeed9d9af871da654ede76b5db65593e9423508cd9398876b7eb337e19bfef7643799f75aa4c0d749937c159d2b1641d9eae54671d2d60d5f0580ceb33058da6cb5099d4a296196af793c6aa703b73f3a8cd96674af747fa48102335ee99628a5abee66ecec364f5c5bf3e6d9437ec9cd69f6ea380a6a53f119b277e8ee7a9b4b21196bfd1675138680afc0619aac56192a539ebcab64fe4917abede196e93c16a67f57d3eff0ed5801a573196b1beff5c73090c80c9c4c6704f898b69359abe0b5edfebb2750989d2ef0f43407fc335975b9f8ca37e58df6aedad9569f5ea5dfe936582504a4fb219ec1c7f9be27c9)
(br 166
(br 122
(pk 8 24 0x9e9d05cddb67d54434bb46766b138e3a5cce39574e3282ed1cebafe31fd482ed539c7193288e310aed5a6c9574eed35a2ca4caa9be629ccff5d02cd93142a937d5e7a595af95d314c9944fd4e3339a2c7a5b96196a6b5daaa56a776bf53f9ecb60c7602c13db645f2bd042774a26fe6a3d1be3a2302ba9ebad9b09c72ed2ca9aaba4d43a022f969ed16cb0d97a0ea1b0b5d07acc5b3e545ecd6edab364be8987ad5281a4a16207655679be32a76a7771dcab74dd8df73ffd52b54466a30658ad16a52a99e392d37dda658f104643495efeddae8be0e37c948f258991352025969cb20f2d27c1ca1ed05a0807d6aa08c03b9a09284deb4acd69fa3cd41f032f5d2caaed306b65a6029f369f6e3629ee11a1abd5106cb25a7b0a06c4c165f2f)
(br 127
(pk 8 22 0x622d80db349f94acd469303b73f059c73fb920365d96df33c0ec27039ff8b0fbabd51a9b41308c648b1933c1f9302b3595a80f8f059b4e3829a8bd5434e6e207cae846b8324d4b6e8ca463416945165b9f976c4dde252473f308c3e3b8d7c714567e496f6cd38e05bb73f05c78fec6e1c062568387a10bdfc0b07375cfd960701a4cfe474107a86f4550259428f464fe64fba194aacc7786b5b380a6608c6f5ad3)
(pk 8 28 0x31538a16fed32dbe02c95a6aa6fa8cbd517117c53b787d6cadb39cc974fd3efd0ceec781a9f0576f74fe71c2360dcaaca0f50a9acef52b38d382dda4514ac952974fe67308cfe4fc59d39be74d3553fbad846f76ade737192a333f846bd27e4929716e8094fa70600b593f399be3cea337125432a11b8c52cfe5e002d63e98cd08df0f4f9421be9c786446733a656a32545f27e29f334ce91b54f8d028dfdd0d56c0cdbd2b38e8eff3249fce60b254c83f2cfcf662671bb20983beb06d8302813cabb24ee968d6475e7766bc4c1d6cdd27d079646cd7cf836f430f685949bea76b7eaabb667a5627d2f1c764d96b42938f545ec53079cc7aafb275098c7943da297b49aecfe0b41ab0cca1ed3f9a8bc33f2d2b44c3bd283c922655e907)))
(br 94
(pk 0 0 0x0)
(br 102
(pk 7 31 0x74987024f48cdf7bd839357af4ff5d2ca0a9c6e1a23fa4043a434e9688fae853a5acbe7b11debd9009f8ef64ea56b34bde675280fd93eb4d22660fde4ac4bd00d7abace19d0fcfe3d95c9d97156983a9d6f6a0f71)
(br 82
(pk 6 20 0xd6bf60d43262a8ce5f932b81d56e491e9d2195ec54f0f3416999d2495b7b0d0cf655d2571)
(br 106
(pk 5 14 0x3ca633b8f2c9fdc48fab11db63f9972437c2d6dfd9c90741)
(br 174
(pk 8 30 0x5adf66c9f94bfb718cc092a2b8367f746baaf2fe094fb4e575caee2805242f4e95d20aba5e614b6b64e878f4c087895166b78330e576fc1ed72740e021a91d9827b5899b68f2d0ccd58336c9501b5d069b669ca724d1f5b48d87629355e1a2f6732ca6049d53a195d095aed32ca085f4e03290e86e1a91964b40e1d29778aed6fb45f552741aab56fde203caba62b9b4345ee35d3396b92d948c872e49cf83c7a61a0b5b5514e9e53e321a5cbd3eab3bc2b8d6ba77abcc3d38feae83f3f309ba776a09797fae2c93e5c2f07089de6496a17ff60f4ba7dc98f393564c1a4f64e038a410bd3c66674fa2d54b203c7588991ed5427f36d237119505da498bf934f124c69a46aa0195eba2f3a7c38355dd7ada5dc93b67db24ebf40fef)
(pk 8 30 0x4ea9d3c7a1b989bacbdeaa7bf2e26e49f9a75eefd06d3ccb6bae808c5f789b3dc5f06d831798cac6b3717ff65765c979d9db4307eacf75590cc6471e29fa43e47014babac3d995d0df1917c9874b459d69f725571e39a1838337bdfb0e05057bdd842d6e4ccf13178095d136324a90d658f23f58f793918df0d876c9d01a04d1d824664c89e0cae47d74462de4a5c89acaae9a086291c78d19d3270be5d0cc41528d692db71)))))))))
(br 143
(br 106
(pk 9 35 0xbb19a9b36d93abed99da9c3a5da93383f0c9cbca7633b5561e3dba0968bababd4e6716c23058741fa89278ae7130c7a1dab6c85c14d90b9fcc4b64832c99eed9fb560d5acbaa6c8e8f4d961f0cabfd16cb41d391e99ea50ec5a14ddcb413fd38c556827f33c174fe1d46ae0abecb14cfcd4fe0fd04dbaf0e54fee3f3a7e33646a34feaf9574936d96820fcb34cd90cf36526679febf571b45dfa0add697547faf0769cb39b1b53cd93115786624fd4267c793e2775157520a29af83f1c837b504eaa72c9b4cf7be105ca11d07eed57c9ec25e3645a2f576e89feeed0e83f3105116f037b5523babe41aadba827f0e83bee9327ba55e0bab8394fae104824b538573b07e0733b508b0c9d978aee319a4c0cababecb7cd19cbc3c0b33e35eeab410a67dee3d16d0596c20fccf050ed3b7944b8c4b0385c5ee61b6f7336ede8de1d00e1d6ca990ea968f40611522f07a0bb4e6e9e493b1f)
(br 116
(pk 4 8 0xae9ba49541e98c75393c3a2f)
(br 101
(pk 7 31 0x2274e30e99655f538a5b7aac2726689fbd4137d21f23fb55e0503596266d23294c3e520baa8248eed09f8ba98f23df314d58de27ae97eb4592f0eb5075d44b29eaf26165acf82faed90d)
(br 174
(pk 6 25 0x5386a0707a5cfb052c874bd872d4784d85e9ef755cbc0eafa3c1b61c51579863a73cef254fb55b934c01c4d4b5e4c35ef6eb655d)
(br 160
(pk 7 28 0x43821d59b92d91baa99d132948c1576dd13e756b8ca5ae8a5578f96417ab50b14d78982e832ac4e823d6aecb35d1dda007c65e15b33b13f05b7e41f3a99ebb05eac342714b36c1edd55d964757c3a52660d7ab2e8b26b17cd7409fc846aeb957e60fc47d707c3cdb04b2cf3423ccef74ea4bd273)
(br 152
(pk 7 25 0x197b0b64167602ceddb7babe075e65297575addb5cfee493b2fe97188b17b54bb65c6bf5752b24d305f2e94da37005d65a97a9b5c919d9492aa295bdeab3bc9571aec1568d774e90f20c5771)
(br 194
(pk 5 19 0x972f434767355af5ae01cfb15661665d3d511add8b64c4f4193bae9d2072b85fc41e7f)
(br 226
(pk 6 24 0x6a1d47fb6823475cf7adf2a34aa889e1e118974aa34766ae67917e29af763514f2ebf17b274ac405a507b668299895067f9d92fba2aa7c6696ba0dd6b3b89f4b89d257)
(pk 9 34 0x27df82ca626bb6e99eed4136c2e7f60ac23976a76054ec5759486136bdc189faad68a48b1f9f307b21786c2f91993b6ce92265eaba622607e27d25aa6e4c9a4a4f3a6bc861d6caaf74319daae5e3c4ec5c8ebd7147601ba6a9cf7452e33ee8169546ab410727d1e0a34a77f72409c7e62eafa512f6b1556bb04a094b74839db649df4894061a25436eba4eee749dcdb12baa026479d57ec58260d019a2a365a0906433aa7e4eccff981f9ddd93bf7cf84a2eab5eabd041c2d252ed3c5c4f39c0ec3499e919db25cda2cfce4dda768182e4a7681aecb44992b51a87ebb3a81d99e8b0480c7e9b6e86a721a4a5a470386976d7c4c2d8f62e49fc03344171f2976afdfd906dd5dc7605e3ee90aab0f02e065282679fc8307ec5d70666a4b1e8ec060f93e6a94832f6c9fe9c17c795c27ebba2625a9f55824ea745665e1a94c3472ade84a2f761a4ab67a0bb5167f9d83c4a6d5d9dee327a9d392a4efa46e6712a0db2dd7245797f21c4178994fa48eab8f72412ed6ad9297b80c1f0f2aa7cce9504ff5d)))))))))
(br 127
(br 166
(pk 8 23 0x39f82f841107019060a97604c28ee548307bf3c330cb80e7f4b8584e62238f42705906d415d91ade87c5fc98457d79452c359390633ddb8c32b27359fc54043d486785d893aaa8ac79284fda9bc77611982d9b4ad93896e3dd128174a25bc9980cfcf9f9cfd88051cc3a138e8ec8f6a350b0da2e650540b7f071fd83015201aa339fc1a7a47dda6039fc7f5267238fe1a0b0a87c0e7cc5e766e95f3b0acecc446c1983931f72b248c266fe6ba657b68ce0f97066341bada84c8902da9266738f8b5838ad8e71b54621511187ac9a150f8b8a615caa84c38a9aaa8440381c98d7741f170699806de08d3f276a40861338dd6adaa808ea2e4a1399120ec22c2cdb4ce629abc2cedc52600f115612483c177f096226fabc1)
(br 121
(pk 7 21 0x19d347bf30f27a56114b99ca6055453336180e4ca7bac1806fc3e0b2fa0a8f0194dbc22d57a4f03037e113382de525466bd39ea66bbe67d9af1303b16606a8ca4795c477f20afc653f8d15)
(br 110
(pk 7 31 0x195f8aeaa3f30c1eb9eaed93f244ef03b151187e6764e521af2d60ad517d82d75fb0a5c073b14994152b8f9c4fcc7c3699adfcbe81fdc2fd4846813019b62aabbdd4d8ee473f9984f08c92dd08a5e081d8cd135447ccec29307fe4738ca47039fd16aa2bacd4c96458c8ce3c15c48eb88d851e259257f422fb05fa13a2c66f76ba844b3f81c5747b8a4d8406e66f)
(br 96
(pk 7 22 0x62deb333b08a5aae018fd70fd57fcc0ef7f9bb051a2ce07f4dc6490a47c22f266199dc2908dd8299e0335ea95c1187daf26028fb59b51e3b81db207601d93c0bb63d7bc7771c4c2f7e6b1acd409920736a99d64c9e671dd578261b78a755fc541f6b906637a2787e5c1fdd25)
(br 195
(pk 5 19 0x3696a2a7d8962b9ccc4920b5fbf5268a77483617180d86af)
(pk 9 35 0x2784f0fc96fac180c43e544ac2dd8ae416724ccaa6289266749054ce8f12cc494cc20df41f8a80d5fe402348338a8a59881499919d27ef24daec3250d172fd0622636e1987db08615486f0b04094eabde0b3781c06fcc8e1f09c1fa8c5714b7e8240b09494f06056bf5806260a0a879adf7e01edacc7b2600f264fc66eda3c8661b780f9ce2e9e61858348515257bc934d97e83104a40aa7eb05466864180b047c09659597e0b8fc98a5054dafc2a3d0384e49c1b645d9bd57150fb64e64a6493f7df449828fb654c7ac24b01c5762d40a8520ef41299c16d7171f0506c5200a46e307e35be9e4965445657fbc512cbd138d06011a268ab067bd9f75ccdb385008b8fc11762e2599e9a841f239d4836b9482414fbd90f9aeddb13c5865b6760946549afad4ea2e0947b5d860f86ca4936f24e84195f3d924c1c6b5e6b1a675ecb92b2fa06609b68f25023e1a4d051f3af7cd255abde68b8c64cecce37ecb0af77414a08fabf4f1908971836352fa9e06b1debbe80abd4d8eef7aa0315dae8fbccaa6a1407fae16a6288171aa782c663b47afdee0e6bfbc8ee5d7a6cbb7ba419244b3111))))))
(br 177
(pk 7 27 0x7908b744b4ec5b57c1e933107e2b8cf576b1dd32ac3004d0266bfd4536a4b313981628633b36bd9ad87c4c373c3fe769ad61a532ab49d8072e13988d1d6a9bc61bd83b0d62bfadf82bae134540ecda7b0585739eb9888a262e550929)
(br 119
(br 146
(pk 8 38 0x14e2c13ae3d19350a954fc77bf75f3566c3acb164abfb5e9f3291959b3f7270a9ba4b019fad4fb17d42f26239cce647943b1061266bf17def89a7c687438cd61b131dcf66473abea1334bb9f8ca710b3eca6e7e0b08eb81a65487d4f82811134f94e0c830234bad54ea2966d845b456615aaf121846fcf2b10cdf46a4b390dfaefe18775bfb4259a9ac6e89f4f52e6898934e381d87b862cea0be419939d7e04b752e437b9af866b9ce02751916a0ce40d8287d4b8be9f2d3d86994d41aa528837f077b42b3b073036de944b14d2b5f9277513cf114b36ce37e0d1557c2f990f5ff5c66be989e5c27ccd43aed55171fdda6f0d2aa1771ff)
(br 166
(pk 7 23 0x1abe63dc7816a5fa3303b0669da98981bdae2974785405ed637e5fc59880a94ec1b4b9ec7f471f429d6623102299d83edca0da5f366130dfa262323c72e6015fd78fe1acc77fa8a26ea18e3a19854d57e9735ee876a93b610471e7b1711f860360589d5faa5276bf251c869276d42efd4234767a3b6768f578a528742323aa85d9c4b1ec2e156f)
(br 122
(pk 7 25 0x641b15e041b25007daaf04b129ee83f0577d4b8ae5d92c7a1d02403db1e29edb514d77ac271cafcd7dbf205f354a0fc04f6c5048677d328f0587d06ddb1f176d7dc4a09d73c8370d9eae8b06ce3846034baa27ccea2ba26159cd42670e8f44b7bafc1fb5c7cca4eac26a175f7cbf87f31479537aefe330fcf60ab2a3ea30d2a135cae1cf1e579cbdc738b0185c3a4715)
(pk 9 31 0x3202faef6dd04b0987b4727f7e67f6f6e80a7d9b051c85c5b05bb43a4712848578f5198d5ca10b8e4fec21f733e7863b4640a56390ba2d8a7f7bc37a89fec3ebb583458335ddf6a8962bd5c3a7bd28deed0d9cc335e55e7e06c5cab85bd84fe863c32d9849a1a622eaec42b8ca47f69eb500896673a92f91ad236a259243add115e91e23eef5c2e2ec2faebe94bf492330fc53db1f3290585dfcab87fdc55ccdbc6f1d1aede8e3f848aba3b331c9cc3faad5d7293f37720dfa55dbd9b05f8ec7eec6f478b8a51e196fa647f6dcfc8ecae3fde82c7ad4546e844bb2fadeed94d5da8d7476754ac16c2c394af415db048cdbb761172a2b8d6ae4a3e637e3b5a8cd84759da054853af751e055f59c4b31083bfd735c3a160afb83e9476df5bd838980d19c30cee91c167f1c91fda5f6a825ec3ef255bf714ad7a11970652573f05a843f860e9eda84466bf03))))
(br 183
(pk 6 16 0x47eb82b1355f062a3b9893bf24b4eed35d3b35212af2610d094f048992cd77b0a56c3c6b7d)
(br 115
(br 167
(pk 9 31 0x310470ab7d38be1ececc846a36282c15035f896af807049d87e01d081a155383f5fb7d6c398ac4c7b07e031f15b8f4ab2bdea757c5f4590c8ed3fb34149e1599c6d66c09cf3154f1329c1fe1986ea53bf8062a0dcedfaa100eb655dbfc83465c9404f386118e739e36c4d519daaa84de0deb2ae11a5601bda85e495dfc98a725516f7bc8ae6f0d03f478042cc1dca2bddaf3532387e6669eae531cf860d8de4fad8aa5cf661b125e2413112c9542932abd9c8da5a2760760b19528d12d3277c679fd277867902e774ea3037cbf54efd4651c8a264a31cda291057f9b8abe7f27605b9d089dfbdc6e31314b36c68bdee2fd6fc3d50bf30ac5b344640ecdb57c65091031943d25018ca27619fdc55f44e99c652c89b773de68dfb3e906de06b78de33d6834674903688036fc38e46d8464b2fe850ed3b47104f58f4651b434c852f0cf2fe4fdf893132b6f2b88e77efbcf6418aa4c8447eb054c3abf911)
(br 163
(pk 7 22 0x30ccb08f43af2bf07e25a7478f61424b553818b4ee1cbab8d7d7108ab611f5b0ea118b5051d6134353f3598f2e0a4d33b00c58b5c700a45c4bbbe88ef611dd542c23d45bf94d3b899663d67ff2084d67552c80bdeb41495619b6159a8ca98754e4209d42024f116c3a7133e61edf4bbbf0ce420682b36f0e2d506fc7a0d96465ef2274c427b93)
(pk 9 28 0x3b97e2bc98cf1e53751bcbf214f3de2129629996d80489c783be107e7501a4f5bc91e6432fead94c6d8d6f1091c54c3973c9e6fc345d51e6d856c41f8ae0cf598bc9fda8d51e62352b9fcc9e4ce42108acec1507718e192b79353b33c7bfb498e41521557b1bc47633c330d1c15d30efdb018e6163ffe6a330c66ad9ec9fbb48bed46a145435c3ff0270ab79aad154552649e19c83539dda5c2b530b1dc8e35c3199d463ff3b1bd7696ae34542be856fd57e4a116194c6a9c3a24649ed63e62a76a1d69b5b0c358a1139bde4fc3825258fa4dec119ff42bf250ad6539bde4f3d8197d1387513b78b49e6f3d8df87010500cfebb53eb2716dcebde4193c643ea350afd7d3dc98041759fe61a9bfcac355fb7d6c222a2cd88be7791c1192cfe1d59ba82ca78667016b408052e73fe139b6320fd7e2509c72c2d4027cd8ac2531a14024d619fe3414397b3fe2c9267278cafc1ff18d5877d3c81a7cc96160a73dfe05d619c32fb7e02efa55f0dfc5ace3e19dec1fafa2a1061dd9c869a5922f0cd614156d3509ab42c04f37e4f028f8921a3bf099219dc1)))
(br 103
(pk 9 30 0xc34573d86937857f729bd40fd9e41c397a6fc355c3e0ace75d84c4945a4255e4c4b00d84c4e6bfff021d38f62aa11ade1f64e678f29b0896cdee8dedd12c42bf2d5996593ed01ac36f476a339bcb3603a71caf57e25885260b6a4106b7a9b9f8352b099cc44b3da56931bcaec37f9a8ca77aae333d5f4165bc54b4c41fe4fa7d7c404c6ae2ad39d43f2629a15f442628a721ff6107e11a0a3c718d0253a6806ae3e7db06c4b9d97a213d1d436b66eafa2112c44277e5765a0f1f6ea4cde07af48ee266f599e39552d792f4aeab83f3b03f8f07d0c422a0540c1a43425510868695211d72fbf40af1634a761533c1f827697c8faedfa5a0fd26059ea116249e337910b536cde126d4e6ffbf199bc5476c2c0f8e48528ae11316cdd707c43ba00cecd4de0a90d3056fd4df849d82c066b15055bc3a4b57a7157612539bfcdec30beea62fd26815033b33927832fc16c2c301f938fbce37a19a4e9d38e34ecda84db29c5403c2625d46929f74ab8885a570d0ac94a76f509ab74a71faabe8f54835f6c549ed727662a8f90a5b56e8f56fa70ec79266f56cdd212789e2d21a724c097f7a2597e1f87b4c94e32d9d94f1fdb13)
(pk 7 24 0x21a72b6ded6424fde906a15312d5f15c1faed774e5d889066f06d6c42a637c986d25f8203131957c89b791d059b5ea7c86329ce5ed78a832d38455e1e63ae37855ecd5fe73f5382abd72afd4b84e3944cf662a12579d761358f095c1df4930220315056b7ae89afa6bbd8cc3e6b5735c65354f868bfba33d4e7fc4c1f9a8cc574787c2f8a8757d3da9)))))))))))
(br 174
(br 134
(br 175
(br 136
(pk 8 21 0x27a752a6bcf93ed49e0f039f9f91adf9a2f78e4669d4fa189de3190e8c3a288a078ad1e0568af7aff0ec346cd5664a79674f175c89e6181e2e6be5ba335d10d725f13dbac181e2e7cc0e0bad4ad872571a3655d1ec386a2e8dfe6d703924cf26f7a7c5b5c8cffb0cf250f4bc0f3e7162b3056d74311bb31735dff5d350f4ccdd3775c3f27d728da9c6486aa17bedb8d43aad29e5c9eb74e26a861a83f1c85c664a2b8fed)
(br 166
(pk 8 25 0x27d9b76969a8b631c94777960caf9a93f253a8b65aae81e6dafc4b71ae427254b685db310d17dc466576dc13f68108f176af2644bde753f8f53f4e30fb61399f4c662da5645254944b311b812d5bbde6738acd23797bc94b43c7a50b8988b64512d1b933073e9d0f5c181c396799a2c28f3a8f5db0799437e0e2e5f8e51a3c4a1af8d11fefc046bb439039dcc468afc1ee2cf301479892999425f05b36d84941da3c5f35fcc038b9144b6cd2507afd3f1a8f4c495c6b922bb45fa7115c4e2db1dcd45fb72f38c63ef16b511)
(pk 9 29 0x17e4fd3ca68de0c5f30fc92a793cff6dbf262d51e62f694cee4abf24d7e372561c93675c783079e38b92779825ff6d9a4a45254fec3ccc2c86eb481d54ce8dbb70c9f9b62fcacbcf2179de67a2cfe3317ae94c178d70e9aca3b8cc5c33e317c956ba680acff42c3bc9a8be534f30d9c04bcef03f15546860c9f1e0fd5d558cd664aa36bfc314b4e8a7e59e6860079579d7ba351ad75ac8621a7788c397f86b2a688744b25236bfe54fee574cf2ce61eeb886cf89e3069d6a674d7c65a221da8f7961bb667d31a8e89e1e2e0af8c390e8934f6249df434092695164967cc317bb53f55ba5f8741d9f190d2196f117d56714e8469c21e1b8c4ed3b5d2617f797e284bc2e9f17d562b793bc2fa735a9aa9de2f80aac6b5d5d27e072db908ba72f33dc46e3babe2f969de6ea75540e023243376faab6b57542d7b7)))
(br 189
(br 127
(pk 8 18 0x17fdf7a9562e7cc7703dc7de33d9493d64a258d55e9e3f7899d0c07f135b73890c2e17e2acafe07a3de5fe8d88269effe2ef8e21fef287fb38b39c486636e71d9bc62483dfa62ff1fedc5f62b669a873979c5f337d544427b524ee96eff10e0443cb37c5e01933c9c43daeb737efc25bca368fc51153a00869ff59de4355b2c5e99ef06636b63fdbaa8440f779be2f72596172dfbeddb9)
(pk 9 23 0x27a9eb6229e4953fb4863b7be0ec4b3b4c8371ea5f5b3be9853f19790c66fcab423a8f6ac0463d1aefbab0d4e21624cce36e5989eeda73bd5f196a538ee2121ad6588625a9a856e9d0c7769449eabcd72a0fdee67bcb2d6ea749b5c5ec36f9661e908a67b4eef90c4f179af6adcf44b6706d52680969285e5af7a4c62053a2792e1833c36f819f693a233f80ba81a772d3aab6ab1c9dec33d569034ea4eb0e9df831dfe4a8ed4ef70159f69a9be64a657c84641fb15df15b217f4989eb75cb31696ef2378c1175cb68f2cfc9b7831ffddcd74a7194f4cfe2312b2f1933dbe2580dc8a710c7929b35be320fc366d3c194f8ddf013af691e7d45a3a9929d69395d7452b602ff3fd094d3c2d207e5eaf8cd36a4e8cffd89ebf1163726433b49692508cccf57cceadbfd72fcd8a27f7c9593d8b66b706b7c9d010f17))
(br 112
(br 210
(pk 8 20 0x12be31a61bf81ce3aba67abe4d13fe6cd03c767fa1c22922481deee1365a1a0f6738e362f84cfffc2b1d4840ed72be23833b55ddd1fe925a2147643989daea5b5f9515bae94e064c02477da4b38cdb3104da1cfe53a12d48c0390fbc9fa3b0108b77c815ee845e415f2ad6ff14ed114b7f3741c2f6e6eb9571a4dfe60d2494c3db809bb5d2dc95c6f2cb539a22d90e1e119699d1bef92b5bbfd573ab5d1d9efefabc873be2d90e2f59542ff12c2f50d7bf8464acaff7838ed1a2f53aacf52d30755230dd5656dd21b3)
(pk 9 24 0x330675b0781edf3d4b6799fc1e2e078add744605e431ffcc30701f5cbf51342576855d65afc0f8f7bbb9253ffc3256a24619eb424b3179e5447f2b4e0adffef21c2588bbe478bed9f7c035d12dc907846dcb71c795a9de40e6e60c1a95e18bcda55e9f010eb3ccce8d94c2eb3e305c5fc938c6eaad11beaf83908db3df1e4a2d9eaaf8c86f4d92b49395ed53bfb67996e37f256c3c4b10ebaabdd06edf1be4261c443b8845dbaaf21ddf015a15d4937c4b554ccc9590bde19678350e531be42fe56c4be541b6e1c77efe4acbff1244417ef87f0d6f843da021177cede57668c4718bbde9f087b469870d4d1d6adca895241f4e77c43ba108ea35685e71d096843d6e983795089665a4256c22a176b7c6f967da6d575caa4c1e57edc8774d9f444b74dc77edd831c8ea42ab2dc742e0e27))
(br 105
(pk 8 28 0x1eba83fd3adeb6959dde897b91c72778434f5ba85a245d749b426cdbfdad9633aa1debcd48735d3e420235e9b067f69e18c78c1df81db2cb3e4778d35edc8427a693486991250cadbe660c09ae53b3a1380d99a8b82e37da32619dc56e60e7dac87d70d07845baaf014a8ce1a435b9af7c34456e99fd260fd1e2ed6b7d7086fc1a271a26e3377cd5feaf01ab039ad9be073f83c8a21aa9371b58b6326a438cc2755b2ddf01c48be0d1ff678ee624d23b2c8b07556b8d15588baf4e27ffd4e873be21b5b123353a133a81d424386d5a4cabaa7789cefb1813b39145c26f7d4e725592cab01ddf43027f88a74dd717b90e1177c04ef1cadc43ab69a213517d891d)
(br 98
(br 217
(pk 8 29 0xad83fe3f271b7ad94fee71678963f8463a8f2f03a5ebf930d27d0e37d5b2107758777cc655f559de0ccf467b4ed026cd6ee590c71835fd8ac84a77f599c6fec42f246f16b62517b3a53b3c5b8accc0fdda873c878fc75b33cfe17a8917f4e8772a9311808b93e0e8c9082efe6cdd6ab0c9feb67bd09669fff0df3b9b4dc86e24380abe9a278279ca2dba3776b365e39d56321acb3bc874ee4b516e5e0e00ff90cce9f6e9978a012f18c1ced6a3fa1c7f37c5dc9ae9fe9f38c5d65446cbc0ed42fed40993f1e259de46dc64d56433455d23639768111e9d969d)
(br 203
(pk 8 24 0x538eadcf99641d639f27b8d5f6b98322c739f3269c6df552c94e9e5e0ef6d6c56deaff3e66a07319d5daef306cdeb35bb4df1a178100a1b2c23fb4eedd27a7cef3527f898d3a556e9972424b52cdacbd2653bf91ef23d2565adc3a3b885be32756b8ceb8d664315aae2d266cea4ad8a595a45a4beb647cf85ea7678b4e591deb87515bb5fa427943c39e4bd5b0eabe2d8ee512edc3b9511e49ffe33376661e4c78e2b6b83afe56c8f35ff49cacd743119fd9ef62f93b5a922495a19348b497a4d3c0890e969c33e61dcc8135c1c4d3fbafbc85cb86d47730c1c9408b61e661f69fdeeb71eb5d969d17)
(pk 8 26 0xd7f227cbcfeaa5a6dc0e322daad5f2b75d1aeb10987fe258e35b6be335ab6045399096b4a7c7bda0bdafb4ceb716d56028d804ce6fd7554695d1946c04429f53e583dd64399e6d9deab5742581c055d31d7add4ed7714eaae03b066aedab368798eecb6b93aae896959feaeb9268991fc3f03b6c366a7d5d0d12e4e1db6258b60fc0e32a00ed9eada849a4e8c8cd0265390e1cd157cc41f88c4f248858327e48bddc21e38d864f35d46dda4d204c38f52f0fe45630ffc664fd1d98743b2dee23b5c85ef4a122cdf939a432af705ffe8ec2b19c1326bde95809258b662cde3857ca94e3fd76ae3536edc5ca7046fe275ac777bd5f12d220f45da904f0660cc7d4b0bc564fc43b0e25998172f27e0e6b81fd3d5d9661d5e0bad2ab8193)))
(pk 7 30 0x2f93796acb01398ccd13f98bfc5b2524b061ae542ac98cc945b136112c1bfc9295a2b89c68446f8edca14324cdf27df987f79da5f05bbf0f1ad5c3fb16da97b5c2b219246a64ce81dc41fba4985c9e3a6595f76eb21))))))
(br 136
(br 146
(br 163
(pk 9 25 0x2ed57e3b8dd55c638efcbf62fe6ed7d8456cf46e551a6a27feabf86599fce38ff7e6a598890a80cc31a5e0545c6a832d6242d9b83b38964b9054f1b8e75574441aaff65fb5868284dde620c6ef989f650f4540a9ed988c1ea7aa86e2ee2c513d0633afc2965c1883d9ab3958fe670184eaa43acd8319d15c42a3fe1404dd4bf6e83edc868668fa845b34cec182e83f798338846178a808b883ad84441ee9ba6ec490e20d6aaa480dd6855ee39710d1e9d53cc3d9b7e22c5b060e4f413ad0f47d046ea150d23850df0907761e9873171afce691baa80b3ceecfd4188361c6eaa2fc30474d97e87244bf1106dc9c5546ee359fbccfb238bdc28cc5b60d84064924a29a27f0ca8568ed4db92b3d96181444bbe314b13d545d5b38cbe1a8cd8964ee38ecd91598ceaf7aec148aaa3716d066ca440a05e2aac31f556efc171eb383ab162434a9b1fd1c7ac34f2ef06020d419f3056c983d9b72050ddd4b3aac371ee990288bb2fd0f5844f11874655f6cd3063458ecb0c7376ad9c667170b6fee46a66365a99ee31dcea2f61d361270dba2b8f)
(pk 9 27 0x6b55926c0af32ecdd16aa48cbea8bde0dcbf871f317c2892c3cac9112df8ffc655dc87ace1109e644f41a7cd692e35b82a3a9eb0c5cc39b9c6a9660af397aac61f6516aa48eec3d151b99de71d13c44e25a37489c460cc9ebb2c35fb4ac7a8f53c64a4463ef2c8b709b2224f97892e3f3c79545a1579bceab6b618bec20a97a7c95fad9366cc5a4fbbbf0b415846341b990df386ef50f5fd3d660d2f13c745b6ca7ee69c5abf0dcb4f3b521deab9550fa79ccb8cfe492cc7556c3ba070aa3ed59067a976fe3ce15167f79e26e97826e7d847faf813dbba3643bfabc06e58a9f33b3f611241828e7ad8adaacf557c56c20cde2bb3d35ab60a225c9fc5ce27e8acadd501a7c158881c5b151162ed61103b778c0ae22f6b60d8abb08acd3e1720cdc6eec95e69e27ed72b5934808be075539a40503b5a7fbd5f599061156d3e01c2c8c6ee3178d0f4e383d905c57e4cebde076133ab448dc91237ea591554618d96c3252c41a1cf3a50f70e6b8f02a2f7e56c7a41e24268b8193e41dd92379f74bb1149d7))
(br 154
(br 110
(pk 8 25 0x6ed66b2af17ae0da70e8daf78e71b92abf2c86ba267170297aebf918f40cbf23991237f0afb4170e9480c63bb6a8fe65b5ea965ac17a745ab6af1b9af7e23f6dc8055e8b1b8c70c9cedf907da7a8c87e173d0f55df711cbddb19ce432bfa70c85ee4320e3fa914d5309854abb57006bac48e40f9614d77c8a4679fd56ba21cf85f5d24adaaad1230157d753ee75164a87a6eedb2d7d1ca9ca48bd72baed4f301f8b94f5b23b2c727bebec2bbab98ad76b45d52ae3d57b2c235903f2aec948cb2ed73a5e194582b170575b35f9d047da07e6e2ba2b82607f54174516ef8e3b67f4fd5ca5543d23dca0353b2c6452b3e788867bebaaf164dd165f)
(br 113
(pk 4 10 0xfdc4f99d5aee3028d3920e1f4b4e3d9)
(br 90
(br 201
(pk 7 22 0x3dc4b8b0e0a0aef3333444e31b35c08bcd62eb5d063575eb63f978bba6ce45367b4e1d188ee0a6494deb91cb22e01d9e8e55f2d21eb523b08bcebda768a78dd361f8c5db0e9d4827da724e4fe590bb2c5f7e03f4913f6cfa0aee51b3982b6207f7eaa31527334735a71cb29b6b91c1cfed11af545eaf8e4830ed5c08ebaa72481d725a7f3b592022f08aa8656557be82335eae07b3f)
(pk 9 26 0xbea90744199c8aa7fb14e25760beb1ba1dab6af91d93fae95d338a5067a296d3fb471489fd74c82f3913f535596209b3ae48372554674ff5c03a90af7972e23d14d5c275567d0152f2b8c5eed8e58853574a8aba94356d5f19f9397ec1f88c1e6f56b0e4f50881837176b320ada97ed7a76595b538ad99fae20ea213869352c8ba38edebbde470185c7fab86959f86aa9d417521e990cb565972c6bbe46a536b95f8a45e73fdbde15f6872c209ccaa95d070082eb4abe595203978adb5c8c0120c155f2332e5463aaecd95baa35d240e59ccd063ad2afaa9643aa4ab83f2f78e65a3bbe80378e076ab895cb0dc3aa5fcc4bb6ab8c875974e2396930f54635d22ae47bda2fc5d68173923bb67565abc2f5a47a1d2199d5f794a73205efa1d21acfd4dbc88cedadaec4d0471daaf5d05d4da09abaab857544776c7a3918e030b8382e1584655a6f5ffb04653d36139692caaebe875841d7f76989c47a638b218eb4abea4bcf2cae99e2f144a90729d6f3a77))
(pk 7 16 0x671214a0c023a3aaf5c98c66b92d7b21061411cfeb849b94561cf796d368b30f5d0a524af598c77f2d5391614dc525aa76bbde1145acccfc62bcc9052c96df91dc927eb91cedf48aae8b6031b9692d46f66a9b39387ed))))
(br 119
(pk 3 4 0x5f99726cc2283)
(br 118
(br 78
(pk 7 21 0x6ea2fbd3ae4a7c334b3c19fdf69ba6bca89df255c3c0455dca87a79ee95478693a9f35533a37296e8098c914f80d3ab4edb91efdd5fb896ae566fec79ac1cac46ff4fd0f33b8983b34ac5c0f03cd515725ee3)
(br 186
(pk 8 22 0x17accb40e8f6e97d1397d3cd666b0d3cbf09ccf7bb8c8562da3d492bd9a2d4e8efc2274ae43bf3199da625eefcc519fa78bc0c6586ff3d05c0b8361b08bd691690ba93b4a45a668271e00d483a2983392c193a62b2a7a7cce7f7c44552ccd5db66983958ae438be334bf47983274067bd896964cea8d381c236668d69ddd374bcc9fdca7feca7958cfce5391c4e83f4767a89d453d72464bf43b0c32a58301f9)
(br 58
(pk 7 22 0x7f27401b1275567791d1661c5d6a79c4bc2ae9ea4645e0e2df3826d04d7291d5b4ad3e37d723d691c664fcc6c3f6a7c451761a2dae073e62af6dc8bc4f01274660617aa81c2e47ad13cb53aa8999a0f95a0263f30b80d3d72675f8ad482b5c96ee89fe71f4158bddaf39ea48874b9033753a7e8ba36276cdc795)
(pk 9 26 0x59af3555ca29fbdaf38950dcc5142319a7115d49a555728f0183f0fadfc1329efa66683865fc4e87ad3083aa5656eacde75c97916e2abae376cabcdc406b946d679fb157b2ba2594c3957b2b8d6666f92c538b24f1d5b3a21e8b04cce8edf7beb744d904d7d2fc3d3f196520bd39570ab4e74bc52e3fa2df380fd6acde71580ad9259a71b992cde714b1915cc593a3d7e158ee0a37017eeb83d5a4398949c7089ed2f378e5951bddfccfcd5747b0ebf01bf5c6b90501548b9054f3cb6695b15ba27acebc4da289ded67ec0f4756c6fef0fc779cdc52f1d1b4763fa77740679c9d0717203016b5fa3d8411f1ed0e87fb9322cf9104ea8ee118cbdfae0eeb97940456030a2fd67e2b7442307967ce17f1837ed33cefde464fe0f5a3fafcc4153f148388f5af3b8d3a15c595e69d3cbb4dd86d713a08f5d1bf39e72f2ac64b2ed17a90efe69e2fab57e3316fe63ea9591d7282b0f36b58dcf7f180cf7c6cce7cc5c7d))))
(br 110
(br 115
(pk 6 18 0x1e395714a2a5426ecbcae0c7d33dc9ef62ba37e36c8c5a6dcb2e7ecb2b06c511230ca48f72c503a56022f5901d729233fe61fdcadcafca7093a9e7cc37e21ef47f155c7de3)
(pk 9 25 0x3ca8ad55e76cd4fb5aecb7119e77cd5b03c79fc06574a405767f2744e9acbca516020bfcec233c6dc26dda346f314fe695c8c14d77f49d1644fc3b35a7a74911989f23f38b97f7c8e8f9d5d08bc9490d2421c8ef30b29f59a4915df1039064915d274fe4736a7b457d21e562fdf976aa07576ae076ae9f95d07d7ebce86aad69f24ab6eddd02fadf16b3686845657ea3cc68b295ca937c62ba6b1ea747aa90ae3c20d5d5271279067f1953f9f74bb20fb4aeb5979ad5de312217eed6cae94a7eae034500635650399c5da291cc9f317d3e0241b74bcc4fbcd2499d16ab8cc1ab26bbb6e5404c1ff5c3a4aacab73253d16332c88bdac1bca4bef3776696eed118055d07ab720869e5e756bcd4adc4f9aab2d3e9d31a2d5b5a55dfaf383d3fa9f096eab9ad153a4793c8a11bf4b227d5ffb3b8a55df25fa447f24a7e30bcf5ddd09f7e0627b8a569f5a16579a7886b7b412bda76febcaf223bb6ba23b2516f7a799dc66eb5eddd120ee408836e5e48715d96aaaba7b8c7fb7369f30cfafebbce5bce89ef3869652b13eb65e2deba5f37))
(br 167
(pk 0 0 0x0)
(br 186
(pk 8 20 0x3067d7b5ef7f68b57c3aaa16e24ce0acbd86aa55c54bfccb7bee1dd2cc0c2ff220d8919d0ad61bdd83f00dfc5a45aac33122fc2ab81c22dd83f3276c3aadaabf6dd3c0a5adfcd6e91bdeafafcc5eee9d0f59398f9cab0acdd16c3915979db0fc66ed2751ebf3179de40632a48ed85daf73f8a58b6bfff47837c4a9dd08841a9bb0cf95e6fd13c0dc9ae8b566136512c2031e99c674fd5d17)
(br 226
(pk 6 23 0x2cc7bba52689883f38e5a5c51b3feae458acbeff695a3c061196a280ad4883bf5598c9fba0ad690f56bdec48fe9d555751f6e3fafb76170d)
(br 66
(pk 7 24 0x8b5ac2ed03b7d54f6ef52d3e435f82fdd55dda836cd2dfde7316d93aece3ae96ef9df4a75daba32bf7bc5f6cd290300e8376ab69f0b8680cdd5b83106639e65b96a55e67fa49235dd9ae5e7)
(pk 9 29 0x5365216fb989039a27701e3b12a570ac8deb3b42b0a5ba362e8a0ae46290fc538b8cdf8a6ae9e2294f7e15a0c2e44668b27229cc874f769253f6cd17c00d3c01a7dc8ccd116c2b245155771e0d01315f4f15cc5c46e5f572ff7f450ad665c839f3792509b358e71bafa83ae97d7be0261efe8f7d75d44f396196e5f5ef55f1a72fac321fb45227addfdfedf53fccc14234fcc2925bad79f7429efc577139b2721d3c1f84f4507e5f9bbfdfae23907da755ee8bf3445738ec9ce62da3b07ebbbe9ba669f9ba9213efbda1fedd862f8185602f6ecb07f7d5af3e798e2664391c86118bdbea5a91a74be866bf317939869b35142b525f6e5da2dc2f7d5a38a29683f5f819ef15dbedba7ef3c131fd570ac5f5f906809b669f313ecc0fa5eaeb66ab66b370520dc4ae8c6dddbffba13ddb7d3e6d9aa6d5d5d88c02f4e9e595780bdd16ed56d7989e6ec9cafbb17efab4b35ba74e291bde942f76afcab8ac875daa828a6f33e620d689fee0afdeae8beb31a71f2f3fe63897e29be81c36dcbc418bbde0b4bef1a73e6c376bdfbad9a1a07790a3453a2759c7127a9bb0a51ebcc2efd450c49fbb6f5d08a9e065d84aee93fde92f39f5))))))))))
(br 140
(br 146
(br 109
(pk 5 18 0x16e7abf7940e1564e75619731e1d7bc3eb7c0b96550cf61b2e9b7d5f6be203254bfd90d)
(br 155
(pk 8 25 0x20d4f5867871eb5db21ad3ee82b7e2794e7aaddaacc6bba5389d7ed7192984e418d71af30a88e99f4e6abf197fadc2a4d21aa66755e21467712f0e35f9b5aeaf48c28bfc4d4b2074586b5daf880c32b6ed9a7f2d369199570eb2b645b6667c532c53d51b8e81dae0333d7e2f4902816fcb23d13ea24d36909b20c31eddba0763332c7d0e99e7f2dd6a9cf517dc9b2c301cde5602aa8efb9198f2d5958b6ce9964c19796e77b3877a7a0c935b)
(pk 8 32 0x6eb675bf45f426b333a2481788eeaf0bfad0605352489d2b6291eda15594b34e1a990253d585a778517c2ab29b4b295b14062c8f19aa43b09c691e5e1796869658ad64ac6d6e558759c0cf12d010a7560c6eb296f56670835f8cb146d651bb8cce99c92dd2d65c7964157f64798afedc41f2a0759cdac56b7e964a96274acf53c48afc667aaddea5b090e3961bfdba5ae5556629aaadad2b6e9699cb2cb8f1920c18ebddcae6f126892a1db8d26d1b2a587d3aabd340bfa0eb1b0c34b27a6d24d31681468dc0b54ef06e199e7a88fa7ab014ac5f7224a2d6eb9af94eab7f03ab609eab3d51ea7b92d20eab8957580b8dba3d0f42fe211906c19661a3245a647ee82ab4281c5fd5492b75f0f48fddd9d7)))
(br 118
(pk 8 24 0x353fc1dc903b1eaff0c45838cdb5279d5655584baa1ad5a6053e9d01c4eee8dc921d2d2117efc33d53e1daf0aecd1ad395645d75551b09cb4afca49e140719ebaa715815da813200ebab97f0934e4a93bae0ad72df97f861ca13bfddb5209e9c1ce958f7b986291365f7948f118ff5e5fb74a51f3e36ad21c8574fa95533d16258382d2225a8e45709b01274287aa6623bbddfd8551b27d74c1806575393bae5e03828c89d02b42bb5b7c27b7c7a9833d2d2733a87d6b88b1e353bc0c669d542bfb83e9dc55bf0ae917f61bdcad2fcd465422b3fb37ccc09eb428bce3fec1f4b5727f2ce0c3be1d3a870e1ad39afef278faa85246a045a61b7c77cb14dfc95a487d0115ebb5b)
(br 176
(pk 6 20 0x6781dae5c9d53a66e2fead8c67a8274ce553cc9caebf0f75eba07b5d3f0f429862b96495054f93a5e7f85f7e2b82b7c4f2fb641d71d39c6ffa135)
(br 110
(pk 8 19 0x2a85e83106a112a4ec7afc5fc4ae8118a934cab7bd0cb23de349d53aa82ab76b9bec33de595b80e8788a69d03ac91abaa68fa73bc4b64e4327e95a75ee6f8ca7852ae97a444aaacffaed986e3a2bad78b6b16f5d73a434a9c564596ee7bc95574b78f371fd95c4d8922488d2238dbbbc4acef15ccf163dcb0111cb38b538663dceb5c691eb6b623d5dcd9c5be63458dd540e1b88c915fcf95b011b8694eadc9feae92a418bc7307ebf15d549fefdd)
(br 70
(pk 7 27 0x3de9e051a6db2cc69d56d7e267575b34fe02071793f7e6d92746606814c38d251997d9596bf2749afed8362abcadabd9c5f855b93afed83218bcdbc5ba275642d2076b60eca4eb75c40d306b881d06055ee023760dbb4d8ad720dfd93c86b3255b24ea48fee34202d95c4954ad5b24906d959b3cdefc311dd3b9)
(br 186
(pk 7 20 0x27cbcc67219ca786169c4ec5956f7aa53a495f54b2af64fe1d3640a8ec0ec92f56f8c33d5bd6c8f323d4656e2f525bad23753a0e1af75c53a418ff6e55d5249badf0d56caf3212d3f178bf5d0d71e034eaba8ecb2472d23262cb29d395dad95d95906d90215d2dcbdbf4c8db39062fcbe9dc90e853e245f5b4f8beab29d7428cbfca6040ed352d915)
(pk 9 30 0x2e5cc1a37d687f6dfadf12badb2b69202324f8ce8553f66d91f8abeab1de860dd6b920c7159d3bfb36d427cc9b5b4acaa925981075f2f10688eba4795b0aae9b95d2ba66e2fe195783b0047cc69976cf557d420360d4e5a4725a575fedc435747a6355add4241b587afe20c6a9c04b53bfe5753e6d9ff1ed61a5920d72bf24a901fd503b57d729f2919014c7b720c6eae9eec4913ae4fae4833deba37ffb05219ae05ac6406522ba61dece4d254c4b14b28d0a39ca6047beb9075601af96e3a01432b603ac026e5bd74e2c47fb91be0ec0af7cb294f2dc051dabe4fc7ac31ac0d3a53aa59b754a3c2a73071ff641d1267d386eb8f56fabaed9890c56e9a56cd90c341b5d0303b2b666338383d3d69d5dff1af4ebe53a543f8ee331e866df09b47dbcf96f42538106dffb076ea73fc2928562fafd4b74572dc94c4cf4e8922b74f1e520769f3f8be072d2452555dc32f)))))))
(br 137
(br 155
(pk 8 25 0x60deacb195f477b2dba670d5f78a4c872493c57183e25a630d27a4d6ea6bf637bb0bee408f0c770d509cf3a875c667236427842b1eb0ceeef5a6e8adc94bc8b610d33fbc39714f0689d7d24d0e5a0adc9ef762e246f9b8992328762f9b42277aec876eae43c05118dd765a0f744224f27e076b902b124f3fae58663f6836cbc4e4d5c83b7d08b0aecb5bb4e14fab435425fb533ae56ffed73a93c5e43a9d7d2483ebc27c988a4a49e0c9e750ac5765d324c4e3bc7d6badc591b8782fffe32983c6e923b457720de4c867785e6b4eb77f0ef24aca235bd55f4ff05019aadd89179fc660f2447f779efae39d262b5b)
(br 163
(pk 8 23 0xfa492d2fc6ab48ae8ae429c69529142f721d4ec31c9664c08034eb309b1ce4aaecb53c9338c08a8ef01aa023ab458558a5a43851a555c80429fefa011983b0ab1bfe4350aecef02fbc93021b8a9269e2b783be86e873060ec6aa6aa4aafae7434727790c5f7bd76dda7e27e80b9d5c94e912547394869de433252360c875d878c35f47ad42355628495993c2ad69823b929d5b0f00ba8a73729c3c04c1b522d3c6b7d0f45437adf114c0acaad96526f738a54ade28fa5f41efe2550e25452056c8eceac9e4cd0faf299ca74e49594b3bb355f5fa520aa54e38ae890e5a3445aeffd26f738ba9262b50bde0d4f5f403439685173fc7f0f11)
(br 99
(pk 5 22 0xb9deab1521845760ac19286903b618c8ae43b747107b5d562e2fa70e9a81cb57d)
(br 187
(pk 6 22 0x18ea177ff4cb2bed08116d38f4fea4a70f33ea9c7d29def50846290d23d6b86011529a3c2a9af70deb649eb8b9c6bdba11)
(pk 9 31 0x1fe93ad90d7d2e53c955b82fdad3a5457426f281cceb7532dc9e146e1a43520783b2f3bd7647a4cd4a73cb524ce566c2b2d32785649aa5afa1c8382b7502013b81b4e070f13cb2b55386a3cce089591adf4c92f3880429b966a747ae551255653f46b4d66e32d9329f94b3f78d5ff7716a414fefe24aacaa53436d48f2073d51b33aec0ec010f6da9393246daf8e1493be80edfea75c809f983846be9dc8f86f721c08c9e7747adc2b350dc3eb6278bd4b8ccee25ab2a076744c99d47729d922dce43c2f4718c1eef24c72f9942be853f7dc2f4385e061a4586d6c9a27170bc2f56da81cb576778dd657741c84fce46ec21a331dcb42b624d3a88bc41f9cc63e45c1e613d5caca8445424c49816af7ae439134acc0b8c9586bba6010f009dc622a4cd00bca6e1a0cc034da8552f73fd341a87238efad8bb755e111a4116a45dfa0dc5c764cb4da2f92772af6eadc86618a62e3733b74b69c5f36806f990ef7a85721e1a1514bbc5376117f15b8bab1c5264d3bc955b8faa46a17bc1e1a40c620fc31dc151249facc1e1f698e706993ad94cbfc35253e257653a1c22ddd7)))))
(br 143
(br 118
(pk 9 25 0x7eaf80ca542ab94ef1ceee8ab320c1ec18f20601c0e84713503d78ee13653adeee1aa2983a62e287ce29c506286fca71ed61e508afa1628c7eef23320c2eb4a47746d245a61c0cfd49254831dd5df78068d9a92ffc4514d3e13dca75581fad1b3bb0653febca6aa15754d939da2eafa789ff27f239d40ecb57475af8d6cd86351f5fa8a359587739ff20ca59384ec24f71ee9764f2c94f899bc9ca16d268a56495546dfa20d9d29ee965f29bb855e21dc78c1764eb4ce29306d52a35259ac287fc1ca6d73650a9d746e2968db5cce818135c0e09b2ca7dbac19adafa5993d7986dd21d5e0f4c920be11c40e913546d871f524819aeaf2c8a594d667348a59fc9ec383aae41afd9e65f87d08536159927b5ac273d2caa9fc49172582e53598182f844fa705e32f)
(br 176
(pk 6 18 0x2333c83248a6fe53e267d5bb495452990631ccf768bc4e6eec956b4d67f1ba435a11f3daae8cc5b03b2c2725a6afa847716a7e7a10627bf)
(br 110
(pk 8 20 0x23c55d148fa64320f88455985d2b3fd31688a5ae7e58b41d86715081942539fd9645a65b6ffe71534faba7bd2ab361907ba36c6792a027fff49b29de64fb0c0ce3427fd79c857f745919a3c1fbdd5e8a1380ccda0e9a9d6e5e2f32f09cd7569fff4e957e7fad19b14db1fc3f2560e4f3174f9b60712c34b5ac835dd301d3f01fc87f2519f114bb71c543ff6638e18ae3d4ad3eb353159c55ddd08a3de24ab30ad656b81a900b0d57846b2790755fe936278faf71ce29ed13c86d74c3dfc75a56f76580d6f4e50adce34e7c5271539f27ad11)
(br 98
(pk 9 32 0x928ec7f17d5c272901986e546181d9d3654bed2f3d5390ca4fe3938eae83970c17ab8dbc9c172d987ba8f12da8036da3c8625906dd958db11c5c6ac1d990c1729abb92e34ac83bf009aebd5d3bdef21aec1468d55e2fdaa48ee356db8d83c5152d287271c0eed9e5868ecfda5608d2b142701afda21a9b67b6e22b8c7208d2add1e526633c73963fb0d5e4af79c719b2c34043efe627d66fccf99dad975af3b5a23fa69575747bb671c4a66072bce4270b91cafc5295a114e3acd242fab9664b355b957c1a3dc742725c62588805daaf83767011af28d4e43e94a56aa173de920ba6b74cd89c018382ef776a8605d14ee35259da1398301c5f5979ac06bf509485dfc1c80d42043e8ee373f8978a6b11c0b9e29b700d742f55983179f13ee35d98c875eab82a3ce39f31991c0e139485c9596b47bc29e75adcb79f0111c395601e1a859647afc0645718cedb038ce88c2dfb8dd56719f5172fd576e291c89c29170555ae8809a2b06177f7da16e17a6d558abccc357dfbc19646e5ad9b3e0f4288ab7c193cdee5e77e946717abec31cb07ba23c6ecb57c06956ea16ea1f1)
(pk 7 22 0x7d4e29586477f6ed3f84431b791891f157aaa0c79a5f8b61ca4aed55fde57f935f69e8e4fe751dca40e0e4e7ab9ad1d8608abdb67be564a1e92db996d1450e5c77d4c1aac095f0f6dcc57ec3013337d4db2596e35b32f)))))
(br 146
(br 163
(pk 8 23 0x5b87077ef29234195f02c5862f8f42b328b0b6fc642b0762d5f80eb17f773e2d014fb0624a0c68059c2487a41dd99a7c7d5671d95e68f9d92ecb436e4b92d751b3761941b748779aa03172c53c6780de428920f898f0c04ea146a62c3176927798cd55b7132aa41b769815e18c19bb76e53e5dad04e1487a729b9533791dc5b4509d7d509868731351d587841dcf54d3f0cc61d3f631e027b8c8d61a652b4fe190f4e45aaa541ac23d4f92a7f24df9eec30a22c3e8d055a30e98663de369a7cd4f5e51b0317)
(pk 9 32 0x4a831e99c13004de4ef368be8d883aab30187b72d6b287d125d46e00ddd0ab64f3214cc91a772be2fbca2d4eb2ad66cdca364f1651bd33dd064f17cd9aa8767701ab61f4cb12624742fdc569dc287bc4e35c708833d35622fcd9aa65fca64561ed90e615f9d45f5986bc8257dcf5175f841ec8566ac9ccc5f56d6664067fc30d48349b0acfeaa66b76b5c829690fba6781c4f389865a070b4c7a27871ca96497abdddb1ee2da2fbd6e41d30548a7a67d36bf977422ecc9f28da3b1e99e633bcfefcc170c5c05c37de41922d668ab65bcfd31eaecf9c8c33b4c08d6b7a766dd0f4921e82b762f7e56ca25798dc0f8357ce25a1f55e2eefdfc925f8a9140557643f8d45b669b468d50501244f99e568dc4fc1b740ed9b90fe02dfa462d87ec04f98ad51eabe45c49ac24fbe9ab6bcc6e71d7e2960b9fd42a77202537cca68a53d903d7))
(br 121
(pk 8 23 0x1da2f16e27520d650133992cd9424f38ace9aae6e1e4d3192add0634ea1a6148b7f286a9da3f3a7195f857a1015a30faeababe4a988f57fc4bf3329ddb863e64abf9aebf499329d86c2d4a736cc419d1771d74f09559a78ddf9a9efce21eafbfd84d4662a0ffae6bd505d4fdc55baaf83cd42715c66a16119b7374372b99c93025fe197ec653419af6e1a0d166a11919a2c599e02495f8543c0d5bbfff89aa68b4fae942173519855bb7d)
(pk 8 31 0x188aec2fd59ae5e5da6a0319a98c3170f13d0e35053d0381ed343afeba6190edd039f35f9c6c315eba5a53ef18d09356e7576f15359a28784eb906acccf372d12c79c6ae1ee0c1eabb4eec71c30a53932ba0425577c5495ddd366a7eaa62075f804ff422d0bb51fc06dc05f7793a99e7a9cc667f01afd6e3d5169ffc00b1a76e81745c35cadc9a3d61293211d9ef693fc5da445dbee9d5571adfa858bb27b8fe67a95383cdb278c87b5e316a2a0182e719300c6e7193a67b9eec190d6e4a62034cd10a1b92579e197634aaff4e0a7c62fa2d3afd424343b6242a5ac18f43c43dc94e155baeebdba00c1f81c9fa2d74a5b3ae6c80c2ee46647733d72070194a4d8302b73a9fc1f7d))))))))
(br 102
(br 186
(br 134
(pk 8 28 0x5762c72abdf2cd9c53db13ac4034c625d0895d00d35b82d5e593e6a755d6c4f31bbe60c9e8fed5512b5b08eb0e5be3b75d6153874673f4b48f58f69fc9a55d789e22ad9bea6e26e76908015277f36aa6f807b452f9eb148ea9cd65bd3adbf4bc5eb2aaf4d2336965fd90c95553bd76cb0bfbe4395f5b6b0bc84aeb7d1d8cd97abc5d244953690d9677aec2fef90eadb19899df346b45d377d1d9899d3b3e459aeba4f9c9e69c7faa23edd4e1ceb3f8bafed1d9795d67026b632211f09f8b19e3c9fd63fd59ac1c6e1cf762553cab114e8ba02cd8843a32adad)
(br 146
(pk 9 36 0x16657ec9e98b2c8e0f56a7d5b0e96593a1c439891d966e5fbfabe0c63d3b13e854f965b209c75655980b6bd904ab677967df327393f98d4e7a558afb4034c47ec91c3a9d8f70c5ba3b14764c9876fab88dd3b0ad86bd266b582dcfc155f47a996a5087d9aa25e91d26e113d4663951b12c321c9a8b6b5b96b648f5b81d9de67b2cfe9321d4e7aada9e10f42539b32f16ed7b253dfa366cc7aa9fc7cdf05b8f36ca249d93ef7e4cc4fe395f1c0ec7c730767e3373f16cdb57cd6642251db8f488e245be4f16d0ed56afdf916ef20c1d64839c93635537c1664c789f4b43a14127bf64e3964781c9c3db30ac6bdf505a3cdf179cc53854fb2c5ec337d44a5f39acd7e76cab69f76b38f3c78dc16c9c83558287d16bb1cafd96afadcb477fa50e0e2766405830390bda59d5ef9b35f0cc7c324194e14b2c36e612f3381cdfbe96e59a56ed76d869d916ecb54c05e764e77a7c87748bcd60e7490ebb2d9356c4381c299d964b)
(br 122
(br 143
(pk 8 25 0x10d85df5fb48c917cd3bca4e99310c2f0a9e27a4eec7fd90bd26a7fe6701cba2995ee9d9039337061382bb516d2ddf13efd9f329d61c8ad4f1ef75d8465bdf8ba1ccf81d9d2348240ed901eaa56ff3f948f852d62b7b9fc2353a7dbea179feae67dff10d3f59967df2dcba674d2dc9e297cc48fbc3e3317529ac17c7abccf07eab2c124757ca51de4e7fd9989bf129742b3ff9c1e978c54b2de70f84e092584889bafbe5bec87d691651b5bcfdf4987d1e2eb644bab)
(pk 9 31 0x2bf4814a79f17cb2ac9d326c9c3a936f9a7f2441dcd97893e9d66723c8fef9280e7e383f311cc79d25730f36297f048d71e4affef9263da72f0e42cd64b658a54ebf1901d924c0933e7c64ba0a25ebf1e8ca4dfa0935bfcc52349f48755e2eb2c16d94f896144ac049a67487d2631742b07e7f0ca3c0e572501c9691879992cb05bbfcebb2cc52d9218c81c57f3adc044b028e9debb8b028e94d0512c72d948eaabd26830a55f651cef39b4168b7bcb267599fc4b19175764180a9d691acbca4c2141205749de1d33b580be6259bea6d9ed0a40935db459fd4e4fab1691ace4c54c99a7790d57668f73a326f9064d74d6ca70bea97e0b52ab02f94a7027f0bc24afd956cce3eed8beaf19a04db226c76f7a56adba2fd0a1f5346cb2b324d4afd9ff1645b13f9b24b367ce492d27ccdf3380ad))
(br 158
(pk 8 28 0x624724521e3b250496906757520f53d08c5fda138e585564cabf6cd7669fefb9f928fd5ebdb3b50c5a4563b708a5c09a9b1ebe43d17dbab61d1ea5a526a4571743d671690e82d5a719bed2d0ea7c5d08aadfc026babec82385049fc2202ab55ed2694b0db239323f8c8f80266aa678dd8976c5721dfead8f452b492c9f072ac117f15f562b91dfe64ce76c1c7aad83f260397bb6ba1c8f5c2df)
(br 166
(br 140
(pk 7 18 0xb59e0d55b26f87b4e9593a5e02cb1b67aa78ec5b016fa83a0ea6a329cc993c787b23d6ccfca61ee1598165e9587afbfbe59c3b0f6460217ad2a3620cd992c4e89dd6696d75d658c7b23dfacddc4d6b4a76fb395d1ea13fa7e9f7a980e27e958e4ce846a71e25a74f7b7c632351808be4c19e93a53a574089d0719c6fc405a74bc079f2d25d)
(pk 9 32 0x951685218ab855bdbaf2bf7d4afc9cd94fc91a69653aa7ac64faca213ac3acf7b1ae9562762c3a4ab658c7f193ddb675b09b9cffca31958c34e93f65b0aae39c3a6b620554d915613eb715753aaa3e13f73fc19b6c9cc1efaa3b257e664f4fa47bd232475619fb0e2896875beaa62229d5639d4d23477b2ae9643af287d18993bfc598c15567c2192e0c8aa35e9ac1526df359b7e6fed7a4353b32f0953ae9259bead84b418c8a44fe9c6ea65a77bdebb0be2d86015497e4eed1955ad22d35a53fa8dda51b61ab6326fb4b0eb38b556c2470e8f50e896c1ad251d9a4651ebf2ac4ea7e5a4a7dea7261065e33f6cdb3122aecedd67cc9d64e19c0a453766c167d426c3795afdad19f0ced32169f9bb53b4e7cd7ec9c8e1d7f10c8308afd5705193fa91835210d6b3acd2319c6efe769cbf4b32f8b152c32a6a8ed8b1bb087593906ed8288ec2ebf786e47a7e0cfc3a2f5d98c9916635def8a7acb59b618c828e5843eaeb645e274965d))
(br 160
(pk 5 12 0x641fa43e62cb3f8cc679e5fc64b4f5da295a4738755b)
(br 164
(pk 8 30 0x6197d3a564385f65858513b3e47a39dfe22740814efd997a3b48cfee7e3205b5f7d5e19af8f48f0a7af9c11217944c69b88f3acd3d5f3be64cee226c190587ae7e764eafbca669a58c82d66e2288f8feaf94e6e3cc2399b2f48224d65e830f6b603b47bcb06c23d0580916348cab619afae88f21dfaaaaf9ffa56556d96a73c8f8dc2432e2af7b83f6591c87049fc3e0218e9c5d1b9fcef0156c910b5a5383efe39ab2be0b1c8ba320e6180e5edf027a720d6662ab53038c9be3a29c7569)
(pk 8 25 0x1574e01ed7942ef156cc21ee4fdf29d062740b4fe7309e72eaf43e5e012ffce1f22eaeba1b85d0fb8bbe525ac29d7f02948bab494e2ded0fcc9d5b4ad7aa6b3aa77d9cdf29997e70f8385e3202a50ed9653c9c7a64e3e11d366f96ba207e29e0cbc0495f45f8ebcd067e74fbdcfcc9f0e22ecd65f9cc3ddb08f3a9e1c334ea1c537df0460fc5b17b66f9d843e3cd8d8662752b19e4f67e16dfa0c5d99a9b2721d87893f4f07e4521c72cb2d0156c1597ba217d30c8faba013cfdfc9de44f13fde372d244234e9d1e20fa0cdf5dfe6125e7bec346c95555758737c95f9c3ace4ac8dd38e5da256514e8bc74a9c8ef719aba2f1cf9f0e11ab62740867767bd06673f3e26fb18f))))))))
(br 180
(br 146
(pk 9 35 0x13fa46efd4f557c166308904acd560e87da582dfe734efceab38e2d1b27e4f1b98c91f79c5a230695fc71d27b6629f8cf839e9cf9fe9df1cfce121e7fc733a2b11926c3e9f12c3b5455ebd3067bea7b2851a5d5c274aaeec1f6b72251ec2d7418d779d162b4faadfe5115411f9dee3d4f8e7a55f7eaa60b3cf4e19ab12c3aff5f5c5246759bde453991645e1d846e39a584fd8b4ed5f7f874163d4949b09b0963e8935487ab057d21905674d60ab7b2976830c916bd7fd5a9c16e933a9594449a65dadc4b20dd33fb24f808dc83538638ead75b9cc2dac3dff3115672a77f8df64a705bbebb8f6584faab1d0a25ad106d68f5eabe1d3ce499f0e6ca3a7bffa97879cca3c3aff73f57c7aa60b20c6fd2ab07157aef78cc277129c2d5f0e96d8e5f8142d3b73f1163c79f5af5246ceb5fe5adc5b99075957641b7c55169b80d8e58e2331824832543ee3610574957bf5b)
(br 134
(pk 8 24 0xe63e575ae6f91472c22b6cd12d72fd428b8839efeb8c7fa9ae0f9eb080988d277cc82f1583e9c14707722ba2b6b3737edd5f3e5e0b09605966fbb4566237174e2ce77b5d332dc593aac6f8568abb615cbfb7eb866b2edaedcc4dff79c5ac1faedf4f28700b064ea9ce6334769593eaedf42ffed93aeddf5c93f119df794f1836bcf9875d35fc8d729ef8d2276ac1a50e1d3be646e07fbecb0e8dc9d1752b1ca79ae37fcc537d37c1c4fb5f7cd7c45d12d9b0e8c80ad3de578bce237d76115989efd60ddc6dcc6ed7e60ad66ed2f21ef41f5c59602779912ab21ccf4cb76b92cd633d312dfd8779588cefa795dbe96d6c73768bddf2896b83c7cd3a6fb065a77fdec9ccebfb49)
(br 158
(pk 5 16 0x1560515c4cd8373f6595db719fde6ccec9e615fadeb6a737c525e07)
(pk 9 31 0x17b0886b771906a457df19865254cefad19d2bc0a8b53c9b0cd059ad27beaa2591c9f2f4e8645fb2ed2adda042a8cfbe27fbfe4b24915bb5fab0a9d6cdf4ac29d3aaaaebf45a224ceb89be2f61b709d6baba2fb7523a6deccaeba5ac045eb37ea79dfc35316fae13a7c92e22aa7925acb55ee2a7ec5eaf8abdf19a323e576b67492c3c45aaabc6e2893a53df3be5e6895d65d366fbc8977a0eab62f254d737c7d297155bb40e495a4f34ea319cedef5ea56af2281dee02375cabae2039ef7157d7a9d2d1f03cc9aeacb7ad8a9786d974b5cdf3beb492b25b990ef38b74e8477569f4eaba31d30dd574e5754ea94fd227e5bda03996737c13aa7659dd5eef9c7c4f7ad13a5d3167f3867e25741c65df49b5fc8c4ef2a55807ab4eaba1f46457699db0702011f093e7e90b5db551753a9a21ca73ade81d843eaba6f83d1dbb46789da3669ef4df74aaaba0232a62be2c641d9ced8ee03d7d85966f89da719b71c6f5da32a6c4a718994f8dc391269c0eaea74c263daabdf3b6b7ac1cd784eb3ad37d5b9d8df02f6ad25313ae9070e492b9054afceed539be5a4b337cb3b7e213bc4b4b1174bc2ac698b2d2aa4bff))))
(br 198
(br 146
(pk 7 23 0x1b90fdf6161bde57fceff6596e67cee7e4536d8668bde323d1bbfc1d9399c006dc26af643255e915996b79f56c688e4123254b49b0d5f5c9140be7d710edf0dfb353b0aad46452796d8e190e8567ab6412075fb1007a4b7d7259ff7d)
(br 178
(pk 9 28 0x33c43bf89dbf2465e71c21fe47df191f49e39518b20ebf5987c1fd65aebf7be3915879809543fb26ba9f31a742221f156cefbbe678c8a092c8dca4724f5cb363fa74739dfabac918451ebf2caaab6d64e9787828878fe5e0fc3cd7e3243887e34e0f7a5ee1f0133d5b178e746c12322892c438bc4b0a5c81ca40919d3a3e2750e0f9c8a20f92c719f6b574fe1d0520f8347a3b07ebf716121fbe2e97867ae9b83e25990cfb9ac2f1fad87abfa7b1c33c348fab632020fc1f2f33a3708cfe58f4e58e87051b7d3ae22cc63fffae4a4220a9d66c2fffd76594ea3dae1d05ac7a70127ab632b42f0bca5161e85ef87a1205330589d8f56d846404278ac0fd27e95c7485958d3d830a054356dc66b9fef808bc7daf3b04b327f1ffbe1d2bbac77ebab34f2bbc53b3fc28e4b72c5ac2df15ba7048968b7f81d65193bca5aeab6582ad20274eaca8bc774766d94b087c72cbff0482de47fae8dd54df47b5c2b19d9)
(br 122
(pk 7 26 0xff4e82ba71ffd2a4042907aa29c30745b360a277cafd4e159780e2d4ed5c8fd93099ab624ffd8667039929f2c3a61848a72977c7f11ae505b0ffaaead8085656f2c3a092781d88c4ce927f956a6fa6f9feb48abe54e1d56c652b0fc1fc11947c969f3efbdc920f0ea3ce91f039beab6cbce8ecaed7)
(pk 9 35 0x3c1f7f07aa7beabafd1e32e20a07fbc0ab4ba4c2df6c833a2c51ff27de8dc1554654ebf4775607d48ac0ab7f379c71439fcedabdc59d2356c1ec2abbfafcd75473ba4f7e0c078f13ab4c365d38c843a77ce0d214a76f926cb9aeb369f0579495290fe9d0ffaebac3bcaa77eae4cee3bd1913be719c09bf16659c5496a9e3b00fdf3be1e5e1e8ce0e6353b0656fde6896b2719cc8a291a3b37de7175d2bf95ff87ff2bf7bcb4df294f1beb48d9525a4ae0fd14ef93ac4575149d310eb2c1f825e708c2b079692dae10e13afe9e2580b5b5c66d9a8f08afc4f15a97bc2356c72afcd3a21eabcaef9240e43190bcf9d6cfcd7e8f21eba3e2fb7bc4cb176adbf9afad968afcd575f51e29c7c56177f7089d10fdf12ee4d69f71015cbbeb4456fd8e13bc47f5381c53f9d5bca1d179c70622cac5d12c65e714fe7293112fa4ab1180b5eb42f5a4df93))))
(br 140
(pk 6 21 0xd10399d24b95558fbf3bb84599bfc9c43d982d8fc9c09332fe4c836b5988c64e878ec498dfc9efd669f05af4668ec83621d21174ce0f15ce92583f)
(br 204
(br 146
(pk 8 28 0xab64e3343b66c1a5df6b944d692e2055a53e186d20dee14f4abd20e50ef276c8f89dd5fe6012d88ad9af946c9d261396b89063d45b6709ac155f0e84fed32c3969f0ce980499f6d8e32d83376f9dac20920c5b4fa9915ae6fa39dae96bb0d7aaf8233323993d30a326e26f82a7db21f20cbe3c1eafcfe1d57f2734546fcd96390731011dcf4973ae8b2e6ab2cd7a30bf270e94fd69f1f35ec713f546e518d23d74d6c0482c65fb831bb7c3ff4ab63384b5b23fb5cd932a7d56c6ea70ebbf565c8db3e4feb6caca7793dc61da602ee5cfc4b519df51dfb65c613655998bc62a254cd75399e5121391cc569becb0b6e718cc5eb702d58740e6f8977d)
(br 158
(pk 8 25 0x15d175c55b53b58fec7cef551119e32c32ba01fb3cff5db70e92a9352bf01ce4534fdf1066e56f08efe12979ed2b629b79d8aeab72b61bc92c5387526c33a9795c3bebf2f24b89152aadaa8c9de0fd6908a9eb4b7174f51eabd96bf0eb58cbdc936ba7719da2bad47676b2d5ee37b968c87e3beba0a6ddfa432d19b8f6c7c2da7ad9ac444b0a58ec2df1912ddbb73a824fe67b0d5e779246e1d7eacdc472ef96b08ae9d81eac0f81d9)
(br 210
(pk 9 31 0x5558e03ebd7a4acbaad9656a8f8dc6881f5ea7d1755ba7079c6a583e58f4fa41aba4aeb65e53906bd14d746788e7f7a07f16b5949e41844b4e729ca569172a753b1c6584b5be17ceca7d90a43d4fa1f55d5cbf426db2af03d8fa55d28951b2dad4cc70617d792b6fb649d1b8da6ad93846f20392c664f20d1ee9ed2063111b8bd9b0fa959b499c3ca7b9574a78b4eaf55b6c9beed3c76e792d2142bc3ef296db89df70f45ab6e239d9662bf37c154e5a4ae6b80fae8d71363e577a48be37eacc6bd8ea4e907ebab32d2ce60c24e903c7c8318eb3fcc459b8890467f35f275994bb4bc8ae39cc68b289651f341bf41655523d71cecb1c73c42e6aeb82427712e4f5843f4f6ea6c554f1babab96258e4ec3c6ead91fac9e5bd9ae4bce914bf87a642b9dc2f6ba353662bf332c7312d6b1eba03cf4c60b1dd1e4903b3a76a6c5ceb7b81dc6c254b7153eb9ac573bdfa52bf59f4973566b15cbcaeb1164d73b4181fb1d3b7eacc5e633e9d22cb7d68f2798c835a595fa8b7bc29fa195294582bc836c7e760f19abbdb6583e4f62e33f860d4db83d63978ff665bad16d4d87eedef857c30ce4c6b559ac2a4dc65bdf3df638f35c5b2b91744b76a9ab65a42357)
(br 152
(pk 6 27 0xb32b99ea6d96073107e1a4e905529324f0660e7d56294ea2dc65bdf0beb6594973b6cbb46763b2d21171)
(br 178
(pk 9 32 0x79d60b7ea9d9b190e8ff3ead8071368364e20d830a60ccd84a33690c9a254eaa3e9939440a17d9b8c462ca025957bf4ce418e71f599665e7cdc633cf302c581fd5f7d4c2f134ef050fb2c4f1f7be2eb59166618d9daed756a60fa6b7f0e51759b534fa2ebd3a676b659fd166bdcf7d4fa33010890d12b2a1d71abcd6aa7f5c9729e8b1dfd7c75d2e6b6b32bb4c64b2f88e735e9c6bb093cfd6729ef8755e1120fab2e20239c0eb3533738c27807aac1d75af7221f19731621be6ab20d3fdf13c44a7319f30feb27f88e753599655526698c083eb0a7c0f5e9d1ac9d1f7492c53f19df4320dfaaf1448eacc3eada9978781e29d72b6156927c860f1e98bf365b0845ad563bf56b603daf0ec3259111441f62cd7fd0c93a39144ee06755b4978f83cd3e0f2189dab175734e51b5c51923b96b275db2d20fd96fdc1f7c3be63d9b83ad8fed9b4fa55d3b0b3cfb494fcfd4ca61f5380fc7df9b9f8475c5d3139c6b6d2ad92c256e54c73b2dac2f369adb881cdcd633eba276acfe576b6370be9ebec73597ecb479f9eba766312c9ed66b1110c3ea74ec9ed708897564182a74043aad9639b9695a29cadd32d19b1c22778755d71b082ba5be29ccc83d9)
(pk 7 23 0xf9af9e6ed8bc9f886e923a98f9d9ad68b64c52c46e14cec3f5cabbdf404d4c9d92c6b8f07c8f2f33b0969bea759a9acfe767f49988ae667682ad20c95cb4ababf6b83f72a070793b04d7a1171))))))
(br 164
(pk 2 1 0x2afcb3b)
(br 146
(pk 8 30 0x2d438549b2761a281dab6b1c5123925855f3f93e5ecb364caa864cc496f8df070164f5190f4e2689c298d9381d9ae66ac0d10b4eb4dd848e4fbfaa8a22f2ac1c33639be1bd33bf722e472ff5bb70b5b2873224c637279a46a761bf5089fa99b066f8bd55f997396471c8c823844fdfd4fb458f6e0aed198169bc78b69f553f81fbe8ac1b65896ee216dffa4312cad714f90e3d7ea3911556a30a19ec87b8339fdb984c8bd4dd26f81ffc59d38151c5e4f57d5b4faaddb02b45b20737c19d956d3e375573f60c51039bf6f7d)
(br 158
(pk 7 19 0xa70877f1df43b2d6b67b47f320fc8e35ec8cdb9ae7602ad24aa9fd6937cfcc748a9d824a2f2af8b6ada7c3eb09be77d25b25e56daec70ed6cb0772fe5cd59a25ba383f7e6936b0fd74576dc5b07e3919619690ebf355a4d3b2d07)
(br 206
(pk 7 28 0x72be69906275dbdf6116d5846438c876ebf7b0cd122ef4f50155aec236113a8713fe91915f7f21d84b7be3fa965f7c8723a9db202e97189daf30cad76689177a1137d24b311fdf1d957230a6f55e5e8a4ec15693bec7fcd68fb1df98b43f)
(br 118
(pk 6 21 0x74e92a2dab8caec6ebd0e9a20387584d15755bab2d2274b6980ab4bbe41aad5748d77c44520d0ffe21cba4f64ea6df983f)
(br 152
(pk 5 18 0x7f32734566ed451742eced3abb14d5ebff2d2b1d2b09dc19781eabd77e64f)
(pk 9 26 0xaebbefe52a3048c8e5968d9befcec710fdb749697107d4e4f80e77dfeba0f337b1c7f324183f566b1193d3b2d2c7358393b5c8453e53d677c3c67fb887aebf8512f4e978a291aa8e49e41a3cb45316077b87d763211b13be1452b48add3b7c0f839b6e5472471eb59bec1f4b66dc3ea5b89d76956b5fde55dfbcedbbe0e76f11fc9d0f3b5df14405832c93a77eddb639fc132293a0f689df48cdf36d511e683cbdbea9582f2881c5bdf5dcec03cf5beafe8ec10e07af453b48727fdf36dbea9d3b55eb23fa3b21c647c76edda227676026f9832f8b104da24a9ded671af574875e8b6528f6582f9daaababd7bfbe6fb7d5898359bde2d68a474c072e82f8b76cdf5a7fc439fdc4dd4c64721f712a972fe1ecf31748e577dc0fa71921fab1b6230d1d6b4df2d20a18d4a7cb4655b47b58091e7614f7fa6dc0c9e25ad66fbdec714ceedd863fa1ce24388cb707679b0952c7fe9fcc43bab675c23b45ff09fa987dd23e38bffc5b64ec4845bea68bf8ba29a8d15bea2e9a20f5ea74ef83c516d9691dfff5eb958f536d73158e9201c03dbd8e456796f4e20e76ab192d3be14b49aefe5bb7c41f4b0ceaed65b643f))))))))))))
(br 96
(br 192
(br 134
(pk 9 41 0x3c9f5a5392aae52bb33c66c35f55f3928712a3eff10fbe56c2b9388437f2815d72aeae1e6a7921b2719b0d4207109aafbf995bb7aa4f9550c164ab36ada9b8c689f6fa6686e5d19ec316df9bca497bbb098a4cf983f37c73a7d6e48ebaf58377d5f19a857d0a85f2159bfd5b35aae3d65b9be2204e5874049f0f5ad9b8d474e30f57d559394e951571d39a85f986b8c2a0f17d48a4097b6e35c54499fef83a4987d2a9e03a6e397560cba53b3656c5d4aabe56fbe1ac9109a95549acc42bd5f5df4feb724d63269d3edf2f3596eeffbd424935011ba566bbd35d53de95a1983a735a7a99ae5d336a65e7b8bad652e3934e8866f9a8845f08afa7535ffbbea70e80a4d962e99054ab9790d6e62cb1d4cb5d56e49fcc96b1d4b30b5db8fed77b8ab2ccbaa7fe1a8494cb32db72b1ee2b571ee2a9e218caddff4cb72b62adf0f0bc9e6f83c8711055fe5d0bdac873142655533e16f1645aa9228a4e87a56e33b604037aa649e6ca65e01179ce5bfb8649ed4d62f278a9ae7c932e8f8218fad73149b3e81ef9949df6b8b322f14856ea6b7f08717570f9c5e6cbf5d)
(br 146
(br 98
(pk 0 0 0x0)
(br 155
(pk 3 4 0x16eb70bc69f2d)
(br 151
(pk 5 21 0x1724c7856bb3f91d4e4cd76926bbc22eacdb2bd509cc39b8fbeb3b72ede76a43bfd83)
(br 111
(pk 5 15 0x15f3704f6e1725260a9f0decdb2f3814ba2f81c3ea1)
(pk 9 29 0x1f357af385c15e30a3357cf3ecbb437492c8933e2c97cedbb07e4c2208fed05adfbef7038be1f0d3bdc64f33c285f92c184ab8c66a6c0bff49af32c8dd431e0ba3bc854fe4a2e81c875ba7c1bf7d769f35c993ebbb35b8bb4ef7b5d685f4b2b4125decbf572b5c151f59af46e9f79fbf54a7087a75bd38ccc4b5499d4957d3927cf4f9bfc375abe0b35c2a99a051683e150bad6e8b1eb9b03b0d174241f3dfae4db31885cdc0be71335fc8f6b82f0c2f85ccb098304647dd82487013564e4f05856111758a46c30d1ffb35f7b41c9ce1534416fcd559b3d5da1ce2253c58ddfa9f2669fc645b852668ca4c87d761175e7bd14e1517bc6952d0aff59a4c222797c3d69c1207d6347b41885c290ec31a2c3f4481695a7089cf17c0eedbb03b22dfc7cd24b33709525765d07d6e171b8d12b85e719648620b39174b72ed8b270adfa9a855df3278f23d93b0999932773fed024f44b8634587fe069cfae32771bfde57ded255b850eec2c30d0ac62abad6ebe854162e81d928fa17c120539268c96bcb16114f4456287025868b60ddf196baa9776e117f2ede4d52b03b0aafa91adc3e4d259fd9ab)))))
(br 154
(pk 9 32 0x16e5b9781d1e6201e4e325265b58f9eed4a17313c2b64798260fed46f4e279e8cbb6d9be9da32095b949963dae96e5e1e791cb2c677d40fd6ec9dda4b752959cc3bf99f989e235b9a2bb03ea8b632392ae240fed20ffb93593eb85ed7f39fe1ba9333fcd516aebb452ed4f63df07cef97b5d6662bb6c89e14865f498ab8c472771917d49be17d6ddb24d5b09025da062b6777f3fc0fe40494a3d3cc6477794f3ffdca6c4bdf5c37290785dafdf5a47fad2f2f73ffb5b2d737d5b53adc3e5d1e7f75f45ed739bc8bf7a3b77602dd977dba70240cf7de6751c907763bbdcfce3c064979c626ee46626ae192beb8eddda892edee7a0bb12a85f2718ad63e6627dca1880f5db37abe9ae1e6b9b977fe3ceb93cc12322b98bdc063b9feba6b1ff6464bb1713ebad43475d4ebd5f47233613555c12635b0a46b2feb87e3b8255d56cc5fe07355f64c02625dab)
(br 167
(pk 5 16 0x1af2707e5a2747dc6370883f5b0b9e72f13b4c4d124cdb33928737d76a1)
(br 158
(pk 7 23 0x3a7685c03adefc99261e27eb1685c0f567babdfc498dc34935a7b5dbfd724ef9a97969666c9866aadad16fd0504f31583f7fbded5ef2b25029f5725c64907b0d981584edefb92559bde9db2d72764eda12b62f6f812320fcd494877241e2f038f94e1705d3d7ae49fc64dfb7)
(br 136
(pk 6 21 0x4cde4b589d7f1cea71bc5abafd7cd7943a41b36176b17cbc7f9f553b585bebfe36eec4f725cd266216c7bf364e918bed5b2b3)
(br 125
(pk 7 26 0x3a7b472b73bc0b16e957c0ecfe592492a7b9b62ed641a4c1f47396eb24d1b925a5abce792a117eb65ac5e5d0bef7fc2ea7a7413b6ee913f74c12ed0cd24b0c66730658bd3056b4eb0d26ab9cd661583f3115d15f993cee326f8bebb79)
(pk 9 33 0x2ea1c7d4e47530eb2cd9a06275144f5215cbe5371e6b11c2e1f37c8ff390e3448770193a1f17c1f9b6d1359be9103f4a79c76dcb72798ee6d9a2c9c5f7696f56cb21d575e89d7f6576c8bb2307c4f4395db7bb115240f95d1e6624dda438dc15b28a2ddfd8a224d3cc932f3bba2d32dfb4a79a433449ff6c9e56e7468b6c2f497182f5b92a43575c67fa8de94e46f7b14832dc8a1e03d175a7421d969df73597c60e4cd125719b62f6b5b97407acba6d92d48dbeb4d8a6e9b64bd2b05eae6fafbdad7a9d6a575da826e549e66d92bdd835e9addff96e07a3cbd560fc925bddacd22f8ae2ebf35eb98f7931d5daa6a4020eaf1b8e720d5516bcc1efd93658a40efe36d967533c72b51e20d0eb7027f7f78ffb260d277bfe4af38c93cd762f9bf425e81f4f7bd0e36edc09edb6457f227460c2ea754e4d1e13cd3b9394d999ff763ea15d063b54d3d0e55a28b72dab6557399be32e32579d6ec42f3950cd0bb45ddb55828e7174835d814773a9daa12eaecfec37182f91ed7b4fe50a1c2eb2477521d4bbe41fab635254bc53b5031013a1c215b95bfb53877b4fe2f1a818b592e37e60fecc4f3090a686ae2bc985e342faa35f78628f0579a6df24dcd69))))))))
(br 180
(br 152
(pk 6 28 0x1dbc1b925a1d5f48673718dc123b9060f7bd5645eb84ad56b21906022f018cd43e4d7a60ad97497da72843a3717ba414864183cbefedca85ca15a49d)
(br 110
(pk 6 25 0x1c62f6baaa2c9e62756bf4df23d3def17cefeb65db94accf7f9cae91d863937dda5ad7f71141ff95096f4c26cb4891b1d7d)
(br 134
(pk 8 22 0xbe9da5e39a7989db42616f866a956ed9f3074d6e13cbf58cfc91c9323917aaa9cbe37c847503b92d7718ba3d0b60b6fbb464bd0853cd5c6ce5a29dec5bcadc7d6cd3509c73a8442a71c9575c5e555a49d1e95d17b7caab4ada9c352317c5fa971b1c66bab7a33a7583108c1dea46076b2f15b2f6f85ed660f5e7caebbe3e66fcf8c1ded6c95370c8dfbded0675d6bbbe0b458e7178baede489e6b93ace2fa7d8303eab5de493e6e33f18377ccbc5a4b7d7a723b19ed2ac843c73760c9ee4886994eb76fe1c079a75af0e0b56c6ee48859b27dbee31756c13091aea9b8c6e2e94f069f2ba5e1960c8ebe9a9694ff687b4e13d3a2f875e55b0496955a9ce4ef8ccc2d54c5d1cf2453a76f89d5a7953178bec9d5d2745d6b77f5ce7e6f93a5ad7a11be27cbe9d564223)
(br 90
(pk 7 27 0x2f76334e62fcc83353cf7c2b1a974bbbd5f48461c857ae6cb76969019778453d5abad668b9f989abb406cb39816b63677cce0346c3aa6ae8bbfa0fd4235d4cefa99abf5175f4846efd61748bd5d37c06cbb71a3e764e2d2a49d)
(pk 9 37 0x357191e08eacef8c196d590655c8dd11187d53ecaa80ba79f7bc0a5587d3692aa7d92d7ebde590d7270e0b75eafb48639b07e9ef409fb32669f7257ab765cac19306ab725853e7bb2d6ec1170641dd99fa4c1bde05e30f586d72e81dd2e4b98dcb317466988b6b8dcc2c38d3c9e9ceac5c6a11c6c732f2f7ce6f9ee0918f1939e8ab736b384da366233d992b2f76923da89d11811b398877ab71bc732747e0de442616cc7d5875e6752d8348c5b38e95a3d9fb55bb4933f7bba7fce27d7bc5ee30b91483210b6f7f7c5ea9d1e9fd90b90e48b0ec25a6fba6ec2769abaf2ed0cd76917b59abde725228d97433a7599faac5d4784d80b2c425ef2576574cbbed60e77dcffc60c855d0cfb3566b8b8bdb3ef957ef2f4ce9d07ec9d96bb1b2be39bec2a6d9af242e554db5cd45b344049982f4ec252adbb55d35ab179df7f62b46c864eaf4bb41b2707e738f09f6bd5a2d1b17af4841f9beaac9d22169ae2ecb2d4b02ff7485b76f7f7cf7c6c6e74974da6f8bd4c849d64e9fc3a494eed0b9166762c1bc8bab481684104ef4ceac7b7d)))))
(br 198
(br 134
(pk 8 26 0x7f33cb48cfc1b92e7e4f77c922fd61e60f9b6e549e6af209cb7e6753de846a52c40b5bb2d9b3923e8707d26048a8bd9b39eba5770c8b393f55b5983d04cdb575be5bad0b7aea846592ab49a7c0be3f7a5e90eb0cb7cf245508bae7ec193c2af761dd8eac5f9eb8163307b06393173f0e88cd77d2ddae529f37c0fc8ae7e8ed79ad9ac26a52b7150f32b6b4b2d56334e5752660d567cd42bcd660f2dd616d51e6577dc39cb3365d53bf33aa74a70a81fabbaf57)
(br 146
(pk 7 25 0x1e76bbcedfe345af53dcfcfeaad9ad92f5b3ae2f4761d02f7edcea3bd5613a1cd705070cff88705f4956e90eaf40eefa4887553a5267cd7930f4c43abccf9b0cea5a6f90ed71703f4e157bc72cb1a9ebfc5e2ea84df21c0f7d)
(br 118
(pk 7 25 0xc1e0c2b230196704c1fa6d965248cfa9ef8707e8d94dc791e6beee0a9cfd4f56827fe16901ffa29f9a465d05e846a8f22b2cff077e67b9dc5d6ba746a5e81c7a1707e45abf207e1ed5f19fe7fd58cdc61753a1c3cd1ad0b921f3dd3adf53f6098ee577cb062d27d53c2b8be523b923c1bc8fa8cc1f87dc645ef84fa7276ae0f)
(pk 9 34 0x1df3515cef8f4bd099de337bd490ecb56c52122db9505cad874a56955c17322a9f6b5b8f25a95a362e9fe45566fd2d2e31b9c6fec1bb62fef976df0f74fefd5c175da1c4f0fc67f783f6e8f31a70fa98ecba41f5bb46eba279eeaea3c3aad825acfe2a21b7d6ef7acdd2d94fde91e6f90e6daab06a705d89fdb2e95757ab762ff89e5f02eada7eb8145fc9364a77b83f53ebbdfe4723d19b082e55f0c7abe313ae3d32623713c646ecd868ae332ec5eba1d03fd90394e0ad55b5f5fe27bcafa331bb6524676babad961c92a46b9c9884816a719c5dfc5419d96db075661c234ac04a58a1f77c57355451b248953ea7be3fce0b48ab561ba58321d6effa1274f38df17923171b606627b6538caac7991fc93cfae57733f13dc6ccd459de13c7d8f1fdbec19684758e77cf976e0e391e14f9224a45e338f999b6648c44e3d66b4f2db74e9e77523ff3256727b6f76b93e847f2b69f0bc9d4fa44996feedb59be59eb8bf6e43b06910061e62454e39d54b48717a2f59bed7b73ab2df9f923c95d091e9d13617ad2245dfbe89f570f1e70295cc43a0729545e596e35ea851b075690899e6a2a5d))))
(br 134
(pk 8 28 0x15b53793777d830d55c72c22f809de435daaf683da75b87424abeb29c3ab486e1d6b4fb7cab8bd485fc90dfd677b2c6e0e65bb5ad3a35d5d3e55e98756e150083d58a47f53a747c7f9b9beab7240e1d295b992dc43a614a2cac4a9f504b063063fac523ccb73fe583e230dc3f0c8a8653c8b1793c954fb2ce4d5ab853dfed27dbe2789f574732ca4277245f6b0e7c21f43916629309c2204d5191e98b1babae9aca4f553a135d92af21e62eb36cb2d2ab8cab69f0ead)
(br 146
(pk 8 33 0x165766dcb73d7682a73f0e4f7658604e4ea69f193825faddb0d854d4fda3b72773f4ad7ac29f1449ea6a7ccd39fadd938acc33729d762f1e65aed1b16d866d988edd78345964161ef9455c3a56ec514adef0d0b6ef08c9efc317c5ace15a7c6e178f183bbbdef8151c20cc828b676d391d1da7c2e074c85eaefa02c78dcf9aaabe1d3fb0cefe120c642a1f539323fce193daa755724b291a98ba374999d42be9fd0e23fbef2be9780bb29f2451d8b6419b6158babd59a46935087d4c2e43f4865be07)
(br 118
(pk 8 20 0xed3cdf7a6cf067cc4f5a2d7f71e197698a93cfff7ced19f73b4ba19a66f87b5d0f854bb6582dd217071689fdaf7717aa85d2301ffe1a127980c0e0f9e697b467eb346c0791816ba7fbb699ff0630e5127b06bd2e83117ba7064f1441fdc05fb9fdda874e83d76b07df3e6e90f8555d039be4f2f87a831df0a5397864a72eb2715f066f97b6660c145e6622e374c7937316720cc1dd8df45bb5646fb072332c289742e8af834ac2f4f0094b20c8df902ad3cbb54e3c6f9654d9fc648e07257dc5d69)
(pk 8 31 0x13c520fcce1ec5b128dbde371905d6e2ea7c7a377f5afd028ae5e7cd56b30fb64df09d15d0bd7a430a33cff9c45170132c8769da16d866cc1705db6ed5a4f382e9d5b8c877dc7bf9dbe1fd3ab4a7315b65ba3d3a11acc0e324fd5cb35a49f59a480f7a1fcbeb783a61b6fe6232f38a5b0ee7e5d17c33a953bb49519f22ba521d8b53a3c0f5641bbffe76c32edab3381cdf17eb2ac55bfaae2baa7b7e45a5dac417574dff713c17537575747f3d64ec4af45bbffbb64c5fe33ef9b2ab96976bbe5f0aba95a5eeaea3d4e3317cbca6ae8df4f3f38cebe8bc2fbd2e8a807520e59f93c7b0dd27f32fb53a0b7ba474d7a031742305c7ae93fdb9244eabaa1076155c0332f24ab59061d77ffcc1999bfc9)))))))
(br 180
(br 84
(br 134
(pk 9 29 0x3decb4c224ef6b1709b169174c408be6b33677d6d9c6185e17e5eecbaba46f792ad5c60175703760f285541ee4bc87ee4d6677bfbe2d37a19baafca1d735908ad810e8dc2e61e0d4e1f3fbff5f4d4a6ce53d610e62e4b5c6e136ab9b5ad1ba1e745ea29dc1bc6d4cba35b5bb1afbddf1be42927f96eab42612f0d4f2b3fe994dde07a540fd748ca1e487e74fff5864dc94f363e79bccb97f9566ef24ac6c7fd32e8f2a1a6d9a91ae50e23b5aae8b01195517dc9255236a4ad4cd59c31d74c579934ef6b9bead8baab725aef4b919d7b6fdf11bd7f78df21086ec68657ecb03b27452ab3921c3e5dd519d149a99dc648978d44d8ab8bac3a908d76bf477fd9877233bee2900b51f07dfe11de602cbd0e14a44da7ceba66d6509d729a35322e015509c3a32a965d96e17726e7be2dd3a8e476efadc8723eb8b9d6b723874175e356fbde1921071c6b2a135335dde4ab2cb91a2dd431dacfc8712cd4d7671711c2466ab83eb6bb274d6d756ebc5ca7577df0b2b7eb63a52595725a4c632cb55ddf174420956c0ad)
(br 146
(pk 8 31 0xaa24f48bbd960c66d6ad5765ef03e66924efc944956faff0ea0c20cccdcbba64f325d9755b4f8725bd523977d3ae29cfab6378b0bf6835eec9e7a46ea63cf7fde3323d389f45d58baada44efafa1369d874ce9cdfee327ab65581c39c9366aefc7cc3636065d27a021f2443f776a1557bcce5daac69cc2b5f5c645eb8baa68dafc29b2d745808dc9e4184eef9efaa6bc6c9d8eab63323ad17a834ecbcdf0166b4955d307a6f82b3dea7c0b237bdc68d892124af648db9afdae9d93fce557495672f3a7674978276fbfd7d07)
(br 158
(pk 5 13 0x2baedab92d691eb65a9566402d9672769a3b69f4e7bd0e0b878832f37dc9)
(br 90
(pk 6 20 0x15d0772af396803562f17d65e09f8ce34760d7abb7bd55dbdf2dd691af9cf35b4ad420f37e763cf6f4c87)
(br 125
(pk 1 0 0xe9)
(br 160
(pk 5 16 0x717d32496ae423ff56c125213bb465ae5a557)
(br 194
(pk 4 9 0x2f5e60f2f9dbceab1cda989aeec87)
(pk 9 27 0x1d4d7acb7f6af2d201707ff57d42b2b6172462b5a468c6a5ba25e3334054e83b097c260d2f5729de30720fae038bdae6f90c2eadb9874ffa77de1363b53ab427ed8317758175a583175a8532fff8b19c0f562463426dad88b7536737f6f7a366a9d06b4ffe3b0d4bc273aafc12f78e4dfedab66232d77a96e30ac0f03aac9aad988577ab955fc88a5a4c42355b593f7f66a2eae52495983307875e9245d09223357f6f7c765343ff46c245874fbdc5f27ffe8d89f4950acd4ce437f62e9796fc6d7246e6bff38afaacc4a42eed538caff584e418cd2b24ba41e1b76ef847634d5db6669dac6a6c9201044b0bb54d8eece35f74ac5c677360d1679bbef989df0f82cc5fe7f9369c0e090c7ac5d4f9cd2b36aec671718c59ad253a0e3f7d9c6867ff35edab009dfedad84fcd5762ff7d8326a2c04c44eb657aed4fb0641ab7e4efb99dfb748ea8049df383c1a52efbb6e545d24af4ffc3049355eb75a4ce522ea6c248edc7382f168d808a6a8ba275e56e13aaeb14f1b644f99fbe4ed389f8e9e7ad8246bda27fff0600f7d6907af4bc2f6f855a199d1b60c83275760b83969b35e039782e47ad85e1eabe4b49bef3a57af3b))))))))
(br 90
(br 134
(pk 9 30 0x4e87dae095512e98c8c1d95acd7e45f24a9612577677dde351d37c6bda276aca61f7e824df769df28a3649616baeabcfd4a6d6b610e3e03a9bd15ed45e1f2e9acf2d4da490db2b590ef70bd9c351f2e8c9c266eba0f992fdf68b89a2f576a85fa29abddfcb273bdfdbb7be5742f7650bcde8230bd79dfb22fb6b63bf76a66e536f89c64fe4ed43bbfc65fb56c5e11aaed6af476a15f8d70df42ac5d1a23ef7f2e301369240b3a8adae2ead874956b5d825855e3729b7c845969c16e32937d762fbbe092755eb416f9399a88dbbcd5870e8c93ba3d166335f5d6c955d965373cb6abeaa2e37c246bda1bd793a520f03fbe2fafbef0f23e39a2f7d1d8042fb395e1ca3ed4bb7bb0cb6fc6b4235e3eb677d437a8d8d5e4ba77f8cd63276a55ef37e63b8bafc95975974c8eefa1f85e021d6985ea487174165add37e99d571a7529318bcdbae47f695b1aad8d4b175e8a52a14daf5b01fec5e43a4db592b548f2997a7443878396ecad95b008b92abd5db58e521eba3cd6e9c03b3df453df47)
(br 146
(pk 7 37 0x34b4ce4add84da760b57cf50acd56eabef8558fddd53bce9bd46d23611bafd9835545fe87474b5fbe8d8df591cefd6c6750f19ccdf0378dcabbee948fce33bbe5e77ce9fd46d1e2f37dc68300a340b2f749a8ddcd7afd610fbc974d771d30073b3508c538dc733d316beac1fbcd433415c8dfa91ebf623ab1addb091c67e937c5d7d)
(br 158
(pk 6 26 0xc19489d424a97ad24d2d5c896d6adabe095d83f10f5d7b82e3eaf29f0cab32f78334ee27757ed37dc9)
(pk 9 33 0x192a8392a2f61293a3ef2383f28ef46e597f3efa99dfbf2980e038cf48c72ba3e08d9d291f57e8f72be714c5d6923e9cb4ef84ea77e83ef9cb4ba40804b51da996912d7f5b0fed9dd148d93923f7b59d10fcb9c196f7d96347bf5aca5ca3b296fabb63e3bca462b5e81fbce2334542275e7fccb9cb3beb4886cbfd3beb54ca27e9a9bea708dda7791421feb996e0449bd246b49df5a0aa677f8ce3ad89da117c831743573ab09deffbc738f80cb277b08ac34b8c7a418b81f55efab7ad4c07f7d6a845d0a4b7bea6a15e8ba0bd6d6903f56c0671d7a6d17c73b5bde03565593bda1747bcc47c5d7bb080cef17d4d5b559692d15aa8509d1f77ebc521a5560271c27192d2a1238baa60e6f8b22387bdf6738ea176b588e9d10c3f0f8ba5e17bbe2d2537df91968087c4b55b5f22956d561d190571af449f7964dff3cec749165cd5ae9df033a4e4df14d38ce3a5cf24efafc5d4c6fd789d022582eb49faf39797ab9ad95b5a327b92d31d87b8c86290a418baab958ab1ab596f7dc671cd77ec2723bf4ef02c5adcef810e9dfed07c5cdf9da8572e916caeec87))))
(br 146
(br 100
(pk 6 23 0x17d452890ad655087d4dc6136f791c5ee948cab1df6b5decb8c3ed6eefdf16c9faeef48a91bd4b61289826370b997bc1f1cd3968bd426677ffde4df)
(br 104
(pk 7 24 0x3ed58755f4ed96555a02a60b66c5a8bbb02332392d0136aaa9de76329d4cdcefeb9573fb28dab62f58e2c75db586bde1e47e3c66b5ddfa706bbd1b01986328766a77ced848eaf9f317039331a995506bbddff382d3eadaec2ed77946c4be903aada9b58ff8fcb32c669cc8f63af447a774a7daef29db7ce907)
(pk 9 33 0x6bd302c23123e4e6a135c6b9cd59ae3d43b16cff3bb2cc4023309c6ebbf2bfa74e6ba39f31708e166d6bb0c722e1e6aa169345ceeaf17b3ccd69b7c172594c179eb2cc5427336846371703aa8eabe14e61d9b595776398835ae4d7911afc04ef3e66b9c963b557dff4c5cc8ab11daf4cf509dcaafaa13512c5de55f47e100aaa541fe66f2b36439699b3d3bc351d85647613157ec735173fefd975b0193fdf35e464f95b2f018cb92efde80fa63ab02a17bcdac302e2d554ee4968bcdfd9038ebf6f9ab9503bca45ae635e873b291d361cba6b05fa3ccd54875f47a1b76fd5868bd9ab39a842b58eaf8baad9be2f091be38e3fd6839ff4d1228acb0eabf6387d3951cfbc3dd658e6ff945af98bbb1c3e89c6bf91f299be7cc9b545c29fbd147fbcd3392989ccabc58e2e71aab7d5f458c84ecb5e98eb633a04952c7093fd7ea72f1be6e55bfd428f23af5ca9aafaf2cb09c120384071b3591b2ef9cd6ab66c4b57c5a3a32f777f6e30acef1744faecdb56c2473e63319011779c09beab6bd399be2f9d86bdfe9)))
(br 134
(pk 8 31 0x60c9fdc82eed0460b2591dae6f85e7237dda3a56e3ff523ebe2bf5b1583f18307bdd9625a37da15bb6e489cedfd02ffaafc87525f90e6fa3c1f8742707358050eb437275fa529596af4babba15387def00b27db92e45fc62744f85ee4bffc17ad9af2c6664496973c6d7c1acd21587cae8f4126f93a32512d70f8f67e231c7feb9bf5397e578b2bb433f2f3e6aa5af7ff53808cb5dc93178eab93fa65c94e84ba13eb9813a6febff768c98d2b550bb9237316ba9e9dd9da60eb7ef1ffefbe8662eb5afef5142bc5ffe2ea29c73fc7c048e19df43341fb9d7f6ce7f619c4dc6c2f14de0c1f8cc13a605f8337fb71e1999c2e62ed37d4f7676f25231974eaed4e49aee4e6919691ece2f1226f5afdf)
(br 194
(pk 6 22 0x536b37c3a52375f92aae80a365aab1aa7cb46eaeb5d6c359dd7807ce4ec9d97deae4832bb76e490ee9)
(pk 9 31 0x176196d17933a8d146633ddafdef748ba81302faeba515c64a90fce1785f83353b4ba60eed9e6e75e69b13a07254864194c5d55ef09d766fbb4657e4de48a5faf7dfd86779344f55f9a8468b7a7b9e63b73a2ebfb60c17d3edad233d581f7dff15d174272dff79c65d2574e98f6715f8f2f21ca65aad9912abbf3a79208fc8a556be8cbffae9dbf217a1c643ab0d0ed3bd26f83985dbdf55c2b3b9eec4277fdd202ada36f3a026d9a158466abd792d22f47aae625f6ad3f0352f08c8765d359727218c6e4b4f78ecf795fc9fb660eec63561a9798bde11969254868df9dce95e5d27efec57a743d175dacaaa6f93427e488f68aacb4b58466a4fef57d023d6f79ab92be934d7d2bf47ab62f07e15f977f9515d5f49a5a5c917ab6efaae8d8ba628ae61757d55c96d71e4bc4310dac413f22ec49e4bdc6736710f5ddbdf12cd61d39ba37632170d369ddcda4b2e376a462fef87dc1817ef9fb8317897557a3097b66362758333d313a3d196baae5a9f7bcd176af43c00a9535e6c246da8e726aacc3eff2af5ead276b8c17432e9df35d84ed5a45ce75b021f7c5dafc89d33b5c6757c5eac5d1225e33de9aeb629b170f12c7cd90bd487efa21f9c2f79dbf3b))))))
(br 186
(br 84
(br 137
(pk 8 28 0x1d2fcde4cdaab85ca4f509b594ef2d26df53c32ffb178daf435638ec9868927ec55eab65e092d20cef3c7a60bac7c30deacefa4cc9164910783369f30d77c6e4aaf4126756dce8124c074bddf53fd92a32ab26b157aad8a81d8bbb02f830725f261458e073d42a0a5f5429932f853ffc98756390e5258f8aab9883a2a0ed32c72fffd575383f21d835f4083a3d5492fb467315b8bd7617c9af55b17e7609f4eed026d190482afabd4ec5f2d3fa4cba1feec5e76c990e012e9cced24d1ffcce053b474be050133896b56e17d8e66e7607af0bdfea703af56e152dc3a8305f4eb7269e3b2c2a0b172d0259c0a93e749332c506e3bda438bebb6f80ec3f7)
(br 134
(pk 9 26 0x2ba150b9873eac31ff262e8560251047c929c84df13a2745e322ee1cdf2b7fe0462a3a77dfe2e6162ff0ee1c1df7108bee48ba435db2ddf3ea317f8ca8a393b689146ce3eb230efff29cfa90e52ca76e0874892a23288ab5a2f790a22f1b3d0091b933feef0629a1c8d9b8be77ea9695b6f93a61cbca53c5759c655ef7b067f90e1f5754eaf65c9808fa806ecb4dfbe83943a322ea4d8726b148eca5a997d1f23b1519edc675f45629e496ec44ea1c6200d7487d61257c035daf13aae816499c8543cccf28d48566253652c5ca78a0ac8c176719e3a5e0a8e5be21070cfd67790cb596393fcb4a55d4e8c8a45386016314f7c632b0fb924d56c5c0fc9bbe0299a213597c8d89556d16d6c190ffea8a55416ab0e8cadcef21a98f55ac9149acbcb44217b2479864a472a7bb169c91717fe619f5d07d762f7d2b62f57416dfbf32cffaeab6ef823a7d313d8a4ab36ed8e75953c839790c61a953a9b1f48def0e7adafaef8b839c5d5b1745bc182fc521a2d5baa183577581278041d4e3ea7f0dbb2ed5d2f8a55792015b57)
(br 143
(pk 9 35 0x57c1d4e1c99d6555473b2d23310fb0dd261a394205bb6235599f4ffc1202c4603a4c5d33e9b4ac2b2d426273c955585da3ff0bb7a7fbce1824f466175877330cc3074929cd649854f8e7550caffaf596092385c2724f16edc933358728ef57fdf01c0755769fc12d7275d07a2b9169cab0585c1c5d575843e60c24a580e1f97e07533cff99892aab519352b3b7beaae94eee3627e8ccebcc32ad64aa9c52d1b7949a67a905c5e78ef70bc2bbe8735af42eed2f6a9e45d8d94aba5ac3a78afc1b2c720b2922bdd8a2ea86ae174bfdf5b705d6e5bad27aae77c9f765deb2686ceb9f174c57ebd03b1526432693dd263af24ea853aaff91e7d9b3dd0ddf306cd90d8a6379dd1d6ed07e4f3feaebd2f13f6e0727aa84e7fdfbbeabbc7338cc4fffa2cb58a4989f83eb2783f19aecaf77c5e45ab9eecfce98a0562f2355adc7f49f7c07671579fbb00ffeb419a1f85e39532d498f57e9e2d23b08560fc66c365d395e3fe4bb499d860de77bacaf6d87b35426b1a24087f937bbb49ac560c67d5d6e4b)
(br 136
(br 122
(pk 8 20 0x3fd065af37d7fadd1b4f924663f9e9564c640461a3adf58b8c1eb2d579b4c66b8b35c6d7a20d0d5407647f2d219351d9ad067798d55265f1065975aec438b60cbb8dbf469ee1ec764d625db73a936713ca329170728c01176b4992327df5fe49f2595577694874daad81d27830f5dae90156c929f7fc6d7a60fce15fdc769eb3807d6432f9785b99399257fb25f4bcf3d20721)
(pk 9 29 0xd65e8511c85c92ec74bbaa5daae23145e702969db57144051b4f0f7c957ae87af3965c93faae0fdccbe8b89e5e55f65d22fb573f934bef24162967324afc5e595248c0b76ae95c2ef64f52361574a5e72c85d0e108bbed291517ba42e43bce661485c66fa2107124ed0169c5ed921a34131b323bf4765387e60cae5f5850e5f54ba42e5dd7415290713d1d949fdf98cc5721c9221f22d82e046bf176ca9c340e2f21b58b649bed5cbb55dac92c5752c55efaed92a335e82b586ba55d17b658324d4506108f3570386555d45868dcea59228da7dfd8bec1b0ed95edf7de1e8740e6b76d5ffc177fa098ae59146574767ac376d4d8e442148df6924ce76ad0513dff00efc375900d7ec49783fa705c3d2f1d09ffff9c2b8250e0b99aa9dbc93fd482e0e014afe77258331bb4721746d55875f81ca7a64c1197ebe891df4b252cb2d5459c52cea59ef7a21749e5cd874f19b06ffb7))
(pk 9 29 0x1b217c26c3a5a0b6e1a4949afce642371b21f279902c315c0f5277fda2bb087d0e21eba011556cb717186033176c7c5d550d624fe9d8cbb49a211bb060bd6d4c92735bd382aa461d3aba25ff9acd6a7155f42e2e8ae0bced5b12eae556b56e9c2ba1d16af825879324e362f07ecb60c8e1a02b712c2564ac46adc998c830d0beef48d7a6fbdcf5963d7062580adc5bff0c5930d17428aecb46d6e022f1516e1548c191ca64d6f5d0169c2bf48bd5d295b808853c32b746ca4a10ba67fe7606495c9f854934efcc0b7e65eab31a7c631d3bcc1d6c9f090cd74fcd495b5acb9301033274eaf91c848773b37d6f7e6b3172495054faba675f8cf67ce57ba4356e74cede47202149783f263d658e4f3e194d9c01f3b2c1639af2ba2bfe31dd8c42926df3ce42175f55707)))))
(br 134
(br 154
(pk 8 37 0x66de53242b5f55762ad22e97afc73abeaf768be5a1489c235f97dab934348e0493aa33a5442ef84467430422f760c408b9b6c49348e431758aaf5d845deab12b5b17ea7581dedcb236bf0fc1c9de9f81d90def07ebb77d9f4222fafc1c537b90d761d7245e3ca75fb581d965a432d2122b74e7a05ddfa729558c726d6641b8b9acbc655ebf5db1422436f8a40e320918df88fdf23b1f1e8663dc962804644409cb23c2fa9659df170b3bee7e116b23b2d7e8fed9be08bf8045f5e23c26b75d)
(br 155
(pk 4 10 0xbf6590d5d5d8441f96914161d)
(br 152
(pk 7 22 0xf535f9292d28d94f1d813f8e753eafa2e1a09724951b8723c9e636ae8e7a6f9aaaf76b1b9b44587ebf6aad67f1f17254bca7c2576bc5229acbddacbd5596bb23b79c239727b42e97cb403df)
(pk 9 28 0x5c8f52e4ba2f79fc77e3cfcc3e2b61c953f8759c4235979d76a8c88864bead954631e7e6a5c91956c3ab41f0baca33a1cbcbf01c7cba319f9685d33f8d83e0b9791b4e9e6ba62794739286bf0e88617e18257e1d439affb35d797ec135b0aee28bfbc64421878f291717afcc5fd91e9caeb15fc5da60bd3a296c5174646ea730d1f9b65acb4c2714f7c7a46ddf14bc529d951ce01295a795f8ba8a77c7a6402bf46cfea3476288fb922e538e8efe1c3f5614c7848be0072f0dc946def594c67fae986bc035b9302e324356c3cdac9d1463d7ebb025df14dfa363d0381d8ca9d5d57ab6a317dc99329c64e6af46c7af7518f83cd6833c78247a5ad64eb5f551b8e38e5113a2707efc8f5747991f840efb68ec8a7f0fcf27edd95e3e752e4604fdb3e9269bbec2435db922f85ebb6708815826990c7819f90ec22e8bed6675db13f9151d8fd24fbe118f126439263e995d39c0ecc22323fde6d875c92990e426b1090e7a1bad23136ddf615d8c5690adc923c8464a75d13a8c3d450f63b075ff0e91f6954bb170ac52c5f3585cbc93bf1b8535dc383ebbc249b0fda5b7d))))
(br 118
(br 137
(pk 7 22 0x76d954ef2c19832e977fa0a9ce2b8226fa53590261a545f1dfed594061a25560a1512d4d7d5a012ca1c594140a95525e3b549b45f0a906a7536480216bc2f050a9e84bf38b28bb7c0a66cef5368efde41bdc8ebe90e25b092b5b)
(br 145
(pk 6 13 0x9574a4872758a276fcf39e95d1f13b3b2f4ae310f8a8024a85cc62edf8dd554ddaefd394f5b)
(br 160
(pk 5 17 0x198b55ae9fc275d92a3d157ce5e418e7052d0bc5d7d56c3aed)
(br 143
(pk 8 22 0x10e0f84facc6c3a767bc3e77c5faca78307d3df87638f2bcaa5ec905e0b1ba9abec196459031e2ebdc2ea1cd60e01aef9cfcddf53ad01cbcd43d94171ce2b9de37325c957bbe3e631c8dd93a842b3fafc124779cc97bf492a77d6a9ff409c7d5e473fa9deea133f2c13a360fd7a13f65af2624ac7f681f117071e5a9d83f79c155d65a8c87797b8bb84efa8415a5a9dac2cbbf1e3bfb7d26b9d91f5d029740fd6551a2c7cefad0ba0ec177977c1ce9e4a9)
(pk 9 36 0xed5a2f01d0edd2d7d5efbcc2da6c537d593b65969b3d3b5d20bc916bf85e5374e57306521367ede8467f725d103b0e060e42e9834a8de9cc197b2755bf07215df17906aa2f808a6d7f8353aabf3e92a8669d5f27ecb1f0b706131e079a6fc167780a9bbea4e9158ab1e0e3de9a04c957bd5b0e9922b8669c541185e0d215e9c2bde3d6557ca71d18c2596748cd7406a30aca6c1c1f854f429b2fe977c04ef2542acd9065a8b590ae53f4bf8573dec1c78be1bac8bc0e030f68c2b6f9df15c0e5a8b5565f27ce1be52296afb0c171e8b795ac951c9fd96a701bb42e01ae8bf1463f275957615851612b8bac40afd23d45da755279bdc1ff9c2e8392471c4dbf4b5e4a7170ba8f0ba918c24c3b7c6fd376a1c29e1d98bf323abe0763931974cf50bd4b192a25938143fbf11c95323184a2c26c2bd52870e070abbead8148752cb0bb5d3a6f8e0a8239da7e6ff9c15fede452ed169edf63b)))))
(br 158
(pk 8 26 0x77d755f2c855497ec0fc910664e484ab6d6c25fba723b35d521fb423b522eed5bdf02d78a73f7bed7db7696964ce04ed259dab2aed864256c4192a48d7acef700e1fd5cfd9df7c139ce6b592f01e61daa2fefbc9eaaf83f5b8255d21dfac30833d59e63757eae115744b5b8745f6b33acfd4232a5fc20c2f79bf4c490817ef9e987377bb060bf255d39246e46ce614382fac5e614ce091b90ed69a5dd78435b17cb7de05574036eef90e2156c2f5629e762f57c646eae8be55f590eaa03b3ab6af01169593f484221085c0214a55d7e8bd5432ce05339061710e1ed47024a47cdf)
(pk 9 31 0xa614575d8e746c3aaf5e9066fbb54e62ef9db04b0d5e7927f1daaaae2e807b4efa754cdffd2ddfc33acbe5df246a5da2e9794dd6c6bbb5a09d71eecc63c2f247e47cab92c18817b66317eec07e3e2345934345a476145d733fd39769d05ff48313b9383f5e25a982f5b2efb6ac1fecb6fe700931c9d4611f7d7602f28ec4ed5cfd2f060eda2727d7e7165c9e99d22baf4cefd7f1e69b2dda0957bcebd2d37d6912c5d04ee95ebcaec5d15d5719011f07eace937c235ebcbbe5a6b692299cbbf57624c45f7254af55b1e91b8f2ae86af8a4755e11b585fe71beef94d74574e4a923a9f932169f21200ec5b6322bb2dee2f9be48d69478f55e47d6dcc2f1f359be918895d2e892577cd581ec8d9c5d17852827dff28f5f9bf4e1df026762afdef65bc8f4ef88d745f7bbca048fabc11a17243a5a40a17c7e9cdfbb1d10fe310399b4dddafc113eaa117c2eada3631418ba6748ed9d4c11eba7f0b877bea79183bc92465ef3da2a1e85c07d0a02372380d68c88e2ac302f0dda9adc15054f523850e85617615b8637ef215d5a9d39e4048501fbc7ac9c7cbbe919dccfd2f12ce941346c9fa85ef2558a438ba6d854cebd20d7e8ff381cdf21)))))
(br 134
(pk 8 23 0x4315f7cb4119781e049fb0d1b56c23f91911144a4987422dfd4fcdee0e5d9862e4217abbc60b8cb17212743a33eba4903d309d5b263cd421156c3a0917abafd4c62d045fddf521793a52922b63ccd6237bd5d318bdccefd989d0b9cabfabafd47cd61f0705fe526e54db553bd5d7691758667874a7afa60b91d867f0ee58450bb4ebb17214380f348698babc5e1d61af5da4e6aeaec22df05aed9b6ed23188c043c86e543f3c71b7768da854656dafa9094d88ba93150e3ef8b548090dda5964705e9cf51743aa6f73b6cb5d90deea757d562a1fa3b5783e52a365a3b7b91ce75d61a86ae0c8f96a9c2f7d)
(br 146
(pk 8 25 0x43887d702bdeb4a7621fab3076e5bbf85a7fef9b8c51eeced0b9440b233c82027eff262b4ff57c7ac1556023dfdfaacb2ceddf8ec364ea11643ef280adeec1f5584df41ab32f2dcab2cbb523b95f45655aa839be0463db954566c50b8bc051b4ec510acbb1f3fadfa43d12bdf5eab65d8f9be8d80c5e1b87c5e11a86fa922acb34e3f9798c06cb03925da628f64e6f8a97d0cd2558632006070a9d4c6669f798b0c642338f56e935e464937dccf78456bd57e67f2def80e5e7337c06b7110034393cdfab06688e5843e022e32717139c7190481c2a5d0e305ab723b701d0fe753)
(br 154
(pk 8 21 0x23b1de56f14355fae49ab65e2bb545e0432adade9c2d1fbb0e9fc5e3e6781ce65a77aed1b0ea900f91894d425e6e1df5b6f976f798aba2df382bad9be2f03850e6154d5d50b2771aecdf95afa2dc0434135b5a45b83fd703aba525b94978bbb4d3f61ca2f07eed86540a1207f24753d55d96bb15f7f178e4147f476641cb71d0771428dfc79a93de1b61e5236c5357f23d624ce9db28accc67f1b5b87ef381f93ae75ca717a3b29ed02e33939fdeebb63df)
(pk 9 34 0x591681c87cb78fbec1eb7bd5b0b45eaedcf21f96917c8f2ac0ddf0a0567554593be2f2d22ec97258aaf37c22631feba0fd5b333fab2743182edafd423ef90e5956c5e1a3e01810f356e5843a526fabaabd76e0ac73de607edecc0fbbe9d37d6879df3be5a4378d79aa83f418070fd245a4ba01c9d1ef7c8afce4c3f5e5715df476e4b0d2b01844fe43969bb0b20bfe96f725a545ea320a17c98288f45c1465a5a4ecc59f78f5bb0108d38015a4fc6523ef843a7f72059d87a7224dd363aadb08445e7b87e16f7d8908a3f68ef83fedab038cbb92e6dd5b7e3b06b303d746b0bdb80c8749968f4ea0da71cb0cfe2f1f2b6dfbe81e3deaff7c055b17948caccdfd6aea56e921cadd44d772e30ea36ed26b83f769536a737cfecfd96846e3030520c5d727ce15b0f79c8305575da49d6b08b277487caf438b4974c6e3b7a60b865adef8e48fda1f574a6ca4273d42b36dda0976d464ed1dee3965a3b01f9013df5a45a2235dd2f7275f9bb48443f07276e6a7573102ed75f5c937d4fc892be9793b0f79c22e9274ae21d5663531cfa57da1)))))))))))
(br 137
(br 158
(br 151
(br 133
(pk 8 23 0x1d17bafce63b99e4b93fc9b621c7e242b91f068264a8cebb8bb64713ff55eee12ada7a3391ccc7f56f9d1b7ca56c5f3d85fc5177f2866938f6dd647885f4f27c67ee199dc49f062ee8768e1ebf8d3fcbbb22977bd8fd2b3248356c32fec623d3dac4fc7e6446b8eefcf48f15dec67647fca6d1dde691dc3b0f4a597e5fa5789689511ebca633336c7bc189ebb8abc5fcbc38d5c19ef8f2aa5495ba670f)
(pk 9 23 0x2fac6ace499793c041e28cbe26658d4bd1c6afe4ed272564f4ed1313cd493a0d651b93b673f53dac352f23458f46ee22e49a5c778bb8e0cb30f6e88b17312cf760b9131933021b9552367f78f7bfc89fa353f68cbdecd6f7b8d96bb64483ab8dd44cd14b83ff4d65e1732decfd6755ade12aa264182f268b3e6dd3d927645344fe45289f0bf93c9b91d96c8995d2ecfa44ecfcf2669581f9647a4e1f33d67d15d46335e79123c7984d1dc5f59e4523038fa9c735b9bfb28ce72b7160ffc1244cc82b32346b35d8c9273fa3bab8f984fab8cce52603bb66e64957091aeaeef2cd576d1db754a85f36a6863ab85c9e2fb899c5f161a35d5d273b665a9911273560dc5fa739f719fc49d3d131a8b92a430ca99cdd958cfef1fd060f38f4a322f7b547aec570bffcef06957fd3bd963fb6cf86697a319f9d12f19798783408cbda9))
(br 155
(pk 9 29 0xd63fdec5dee0f1c5915f99d8fd655270f320c49ffc49e7c1e4a8f2f318bbb6893ff2c85e8625c2c5cf78f6971f99124ec19b64abdedd05d455e6b25e7c3c93f703d8cc7eff6e82d1fc41b9b5a359ecdec7e751ec25682d96770b45c5e5f12879a7c8a77906d6171774f9effcdd130939c8bef73f83d5e3b9d4c6cb1ba260747b3c5dc938e8d4971724e1d21a564d036f39f20d3b0e22ebcdbc93bd8950f76c8f931dc6a1a1cc963dfef63da4f0e07a2a76b41ccdf8b18ffc8b12db17d16a899d66c192ae324a5dffc4122db6f61dfef63795d2b2520c4ac8c793e9347a281249c0e3de1b09acec61a53551a78c890ad91038753b0f2f05c5ebb26bfcb4ef13f8c869dc4d4825789fd2eb3278df0684c5e919af08771684a69f33bc5f2c85e3a17aa254c32d99e4f617b91e94fe49c351273d09c9f8567361e244f5dcb2b85967f2caeac7e61b78d07493d782d92a4e7f1dcbbabdee1e616037231d92a3d3b06bd87b9f813278c3e13561acfdd127879b78eea4f29835ae24f57b68fe55e2c61c8b3861f7389e7b24f5b)
(br 115
(br 175
(pk 9 26 0x1ac79240e195a35b1b533fd8139bc9fcce48d063721897ab805bcfec4a79da5a0e58c0914e7ac8fdab8d0df57279f528de51e33899db39fb5624773fb16562eda8b66b379248ae37972a6716cb2047744c7a93f3cabb23ef157c8bcf2ae9592b6d82c52da8bb675cdc636fc859b51b82c34577916c44ff644d1eea592bf79914311fe8943b5ce7cc5f1dcc8d44d49b6d1eb788fefb6e30d44d83793f8ffe789fb065a2d91466de494a64495f6c94e2771ac77fe19d646317d16665b3b23b711dd1e2b9bd2b1bd264181d04c168f3f5ad5c3796dd10f3732187737f6c674f16a1d808834f4760776d283b8dff3f4cbd8161ee2d2f577f81c49ffe13ffc93b89991e2167882cd479f17576b4f3b64fd289e7a2793e225467cc4ffec8ec2ce609cccd11bf1249bf91e7536cf4fed061ef93902242d2625f23d268dd861d8b4f3d2bfee72f)
(br 133
(pk 7 19 0x719767f29f33d5b0e9898f2468f4effc7f4a20d76aa950ee043dacad06b191e79758b1911cf69a0d4788f86de3fbcafde791d83035657725d2a2a5ba9293516b2ab61e632021661b09a91c4a164f333d2e3b92e6a48f8f93f8c4a6b6c7bc1874676cd3abf1c86b35f856f3cdec25a9f19935773f4ce91b065dc8a024aa56b379e47a5ff2f)
(pk 9 21 0xb31ff8455ecc2da9664f7fa48c260cbecc1ca38f2266423bf2933281f8cc261b0811ee58bb05e11a7e966b6123f23295a3f087d3af12ab899fde05bfc1597bd892de13bf576d463d39b88eec7f840e6f65afc97ed30c7465fc4f4a22a8f8bfd964716c1b5705b52cc2b1e99c16bbab6352eeff2f4131574f68841a7a497c7e30bc8e4d9d80b619b6cb47fe8aebb351eb89cc64fd2dbfdec8f353f5ec4fc2c7be545b7fa51fe5e3e7c7cf9e3d9bd7e9f22bcb58fdc2f26d9ed1e9f2f3fc0aaecb2ff89574a3247d5c886a37b5cba68bfc88d04fd86bf9cdec6735ff25dc63c38c985b1f8124dc5574b86b1f9bd2a3d82d28058546aa436b33915770048eb33b086b2058b6ff4af3c9a4197f26c18339daee05695ecde6292afed8336cf9b598c8ed4c8827598f3cf1323572f3126246e5ad)))
(br 121
(pk 6 16 0x173ebfd30e0c6791a7a7d65554acde5fa50ef26dd1a5a51ae115dec4a33bd8faae712865aae795973f3f177e309b2a8fa379771a0afc7cf9e55338272def)
(br 101
(pk 7 37 0x35c983cdb33c8a493a92739b14cef705a7d7ef22bb0630bcafdee4b911dc8ac7ec199e8cd672f3cbb849ebc89678a6705a7a5649f192a5e435db2c65995a646e72cd26fedfe15bdd1324986ae71c5149b8ae49a6b065dcb4cee32192a662cd3ef2cde44ce296e32d2790e7617a0c935e6f63cfed3dd5)
(br 111
(br 133
(pk 8 28 0x7147a979e4d1ceaac39b6f7612d1b6fe2bbdaa233bdd67c614bda49f9d18be9702d1c51929a8d2d5521b5a5c73937fc673563ff235632a8cf9f3fd69b44d1eeb19d919fa43fec6b43552d2f97e6a6fc523dec8f6723c9465417e46f72ae1ca5853ef14d6d843649c4f4f6737fc88e29e6a9f24683451ff552e52a3795f98d512547b2bacc8b831ecd42b37a09acfcb466ff1e89e9abb9916b553d99c950f)
(br 109
(pk 8 18 0x1ac09d0c136c3bdaae51b5a51ed7716676b5e533c51bd8f7266d9c4efe78f612bdafd687326952aec88e8c8aca46fed5144cc6f297760c837133d266be5fac380e94009f115dfef62d6d219ddcf9acc596b1b8226ccd6f9a2d2ef2254336bff222c869b5e52444a86633e6e78b2e24199c34c6a8a5d7ec91599f324a54597904b06430e52a266d9d8770487656a463ffd2c96a59dde7a2cbbb0695a76796745)
(pk 9 34 0x9512a6a3979e2bba3fa28925c60f7f849d7282ff51641af3e24881d48b26ed2d5e2ae15a9238b60b7f84e2bad7b2ee19b1fba2490cd2442760d16399d89382f2220dfd5455c4182d2ac7e8f24ef63a453e6b331f8e41d1fa9560cb204e3f7b5989541bfd499b3714b0ae6f1e8e77f6e354452c275f914bb9fd66c8ad931ca8b63bbcf33c2b2eeff20c271485bdacc2949e4c6367644feab843899927244677222bbfdec270e9f32ee7f5571acd0ce27f519291c224651271ce434b92a3c49d33f1edfd89eff8fc8f917f9770448cbe799121cecc8f224528f71239a9772515852159fcab84e12d578ca4717de7d3e8529393b2515afdfe5dccf5192f514a9e79a90dc57e09279271d12761aa3f95c0df8fc961335c8991c52eee360d2e09b4f7117ecc5a1ef09f99bf0c7af3cd58313f9fa93cfa312a9115cc8d989396a3848e47fc7f0f9313d5124aa9ed07ac79e15eb0739239138a792a1ca89a2cc8b68dc84d0c340e0b7ac56e3322d549e7d507293477545837171977355a1ddad060b33f9)))
(pk 7 24 0x25ea98b91d6dd3227d52b2c92f266749373def4ed9b20d686475ad524895fe544c932786a7daf88b50c371d0bba8dc443b7f2a84f46d4d6944aa38f0ebe78a5824876a5bd699e4f7b09a6e9f4ec9527be6e3)))))))
(br 166
(br 111
(br 114
(br 155
(pk 7 16 0xc5861bac1a93b9d35c139d3d195ee2cca758e8771eb0c7958ff6f7325045c17e4db0da228cee1b97c112c28695869ed163289ce91dd1e6f0e9af0e3124e6ac3e5257bd9497794c5c67b7ea7695936f48b417e9cd866d9f)
(br 175
(pk 8 19 0x6b13f432c91eda688ae5185ce40e0330ede8b498a30e5897e62b961deb0b94e2ca339e130c13e127e4533c3cd729dc5fb47a4626f2b9ad271683f91145993ab9c6fd7b08ecf4c31e4783bf4c493f9279876e70ce8c59e6a6ba3744e46b1637749c637382d9dd46bd33c1687645199ed395d2b9f09570713f43b3d1e69adfef590dc435c61bf9422e930ebde8a5d5706f7a4bd9be666e2c8b10f5dce4ba4c09f8f3b10c3cce5a5f)
(br 180
(pk 7 20 0xda0b28f5b3e9140328c2cd15f8b9c7160b9c89cad64fc0c74f3c45a93884c5de42724f4cb32cbad3ef3d221a9c789f03bd1691f46f60dc9a62450ece54797c436be66de83dc54cc3f26966771536745dfa221aaa99ee5649cbd7349ae32a10ee5bf3a22e7902019f12b688cc32a2ee49e8c042e33402e200e0d1b528e3ee7)
(pk 9 23 0xe90f06d3317eb0f594c8e6e74e6cb954ce49e601d952992e01a72d361fe809d272537cdc45c2eed73959b5fa2c5f23b0e9d8728e4775a0bafd4c8f4539a9a960d1ca13acae9078582ebf3a53f3137bf4168606a04f5b0b14c4c4cec866ee02b2a939396f4e8a4d1ec335e9b5ea763322b89ddc04f9ba67caad6823325c66862183d177e1ce6bb3e7cc4796fcc4f346efc4c243715f8d39fc799c4371a65302268874cd5fd99d04c479a48a3cbf1778eccc5ee70b36a6e1142ce63982c8b395d2771e984be0b839d3ee354780fc8e3d6932c99d54f673058e63960984274302e69739526ab991386fc1260d9bccf8c3667333a56b2aaa9ca938771cd0d0572849e72c7655c668d693a0be64fa3872f22e3bb85886591933978c16c5e4cab9777b2cda81749b503184ee2fa28b2ceb40b2d45f7e90c1e97194663961d9819271dd7e3aa25fa8b014b99d662d85cf60cfc494701e3b4f97e9398509a28aa93809b4ce2962d8f586733daca07689a87449cd6098742645030c452c0ef6e7a3))))
(br 122
(pk 8 22 0x2cc4313950ccae6145a88f9737d654c4939d13595dabb48a3651fd8d670680bfb7e96543958416af759583559f6b5fe7ec79d74c4269f55b35941dde8e3b0e9be6513604dcfb8d4cb37f6732cb8d9c6a571735878d465069ab7c1a9546f63dd441728d9ce3b333a2b8162ba3b4319e3d6524e419f19fc838ce13fd68f24ecd92b510b22f4c334a6d4d691399af8c6b4895cee7cc66471689679a3cc59b62a3b01922958096416f3ccf65079c89167ce82c3b0619a473547bdad)
(br 118
(pk 8 27 0xd63fce1d8372b4c03297b07b7b9f9c71495ca8b98d646378a58b68ec061d59f11f51cca4664fe562dab89f979af7e78f3d874d4db127373f4aefc791ce49ca5bc49ebc036ac3451db1947a72f70e719fa0bcb0ce97959556c7705a72e15fa026644b668062722bcf5dc3c95c3a2880d7724833f79ca46b8779f6507231c271dbe1d05a026470a2de1bedeb349c1bb7c0cc3f9d7e1cea5e7efa86f7b7771c46ed4b379c228966273d9c730603a63552a8bcf22de852f6bf22977790712fbeaf3dad7a6da3)
(br 234
(pk 6 19 0x6501a56138928e41b7aa4298f5a0b12a2904c68b7e08d705a5f3c8e67255ce5280998a2cc8902dac7969d407e70e4393bd5dec8f1bf3e419f305af573bcf3225771cfc97b66bf)
(br 110
(pk 7 15 0x11e293dce50199403e2b29eeb61275aeee24b39ca9771d1a27be938ba714e2256fcbb9cd8a6379e39d54cf7384ad331a3c6e426f72b0f739573839650380e01b6a5cf611b9c074360cad8d09bbd12406b5cca2ee375a470ca069aaede77779ebd23f8aaeb)
(br 106
(pk 8 23 0x96ae0347893b7fb9ee0e546f8e25c31a213f9e24e772f6e70df6fe8877df519d9ec248c3227fb6f3382c7abd41379ea48fc18df60da9f99775573f769219c7199cc06689be6a678db84b46fa8c119c07e90d19893ed127e89b0cf7d43328866b43289cf3dc73560e8c2af84068a8e23973f4b896bbb82d98afcca4fccee644c792706a451d98ad59d83f38272f9c2fcf1ccf39df098909c7647b78656f873f3b501877ab9c6b9ef43baee79c49f0fb90638a2d7c77b81de7e0e7c8e57)
(pk 9 27 0x21382c182d7af3948ee252f448867fc5e4c6c2cfd8bbcf2d61cf235a95bb29e38ee257da25eece0bf191da0af4b477791be8252d61d255e477df54186a83fc7083174764aab6d9a71dac5160d7f5109b18897cb0d24489a8c62ee320c928a43104fc9e72ee22f1d6c94043a356f8343aa46a93973a7292aca8ee521d3383a65f44904de5685383252d7bf6d54256ff888f2cbca910d7144cc57e47018750c9ca613ba3b2523bb9c6a040661c86ea72b7eab9e577177470e8b9738cabf5975dbc2d395b3bf2aafd66940637dbcce7f671e5646821beffc883070074a6f91fe65f916ae56ca416074766fb29834161796cd3155c077a11d96f9595bce3acd2b5e81d77689acf1d770d5f1ce39a2d9a3333dae1ece523927f20df3cc42eed5be7935bf2b656e72f11beabad0dd7aa449c8e6f3225e7ae54ad7e9caf398cb493ee07068d3e95b0de3f23459d03bce6f8b9e7795cfc06f21a5271dc6074ade782d7a86366affca0cf38dff78ec3a57)))))))
(br 139
(br 105
(br 106
(pk 8 23 0x6b56e68bdd16c06a367ec4fa489ba6e7b914ed21ad6ae5d9480c777f7513f4ea138653d15c066a32de19a5093eea7c830e71ad132c49eac679b8eec2a35dc4ac385956e8aa293c886e49d8493559aa920ca885a8cabbb24f225ce6b891979d2e72903370ffdc2612ade254ee4182cabc8aa2e29379e0987644915360cab6f49bce312beb803bb0d196d4aef71d52a621ec98d13ba1328f5d0497cf)
(pk 9 28 0x5595e1a7ea6f4d099c506b9c2e9f69fba705c586bcd12be566d2e317d5ce8e75e6bf5bb177e75c4180d3e172ee1619bdc7a9580d1e531ab2a6882cda47385de79cfce35a30eb2b6b9926d12a0b318a241aca6d13ed34f922526c71d705bb4aca9f7cce23e85e4cbf30aadab5c5fc48a8d3718e773a73dfad64ac84d96aac18dc166b4d73d795e830d4f8d7e556e75896bbf5654d113e84d9b48e77f64fdc776f3de612ac4d33e6533710e561bdd92b4fcdd71c32f9e0bbe5b0eedbcfa677519cc55cf9aedfdb0eb2ae7bf64c2ef4d76d9a71d8327eed92779ea339eb806172e6b4a5325f8dce9cdda4739293f4994d1546a43e74d831cea33bb82c6b0bd32bb5cd69f90d3e2279ec3a5f146ba61e2098d24ea6d4d8a4a8b4b906ac648e8a3c688988a975efd06a66837361fb45aaeb1cc33ad16a682bcd5e64af3ae31539586234a51eab761ad52c6d5c11046fda569366208a1cf95eb9c39e5c6f820d84c8bbcd5566c1b3e55e560cd416eafeed8a6621948442c6a4ad7478f34c91705d17262bf59ad8927244be6a137f695ba2cda7c866f91))
(br 121
(pk 8 33 0x2a97a7482e956ef14143b6ba6fd4598cb20b0c28ed9e9bf52ee4ae89cf51bcf3720c5f71a7c716738d317d6567ec3e90601cf9c5664c57d36ecb986114fb7461eea9ba5a82c4d82e5927e419466e136114ba7e131878ae751bcf38e182dbafd1a89b71bd84ad50afe73190653934594c5d669f288c6613769bfb3bbbce971eaaec1a4c7b6f3708b5acc2e9f491b34c1f9f8aac2e9597751eb9662eece1e0939643c66894a82d1e433517458dc83a6aaaf79d466d24a39ceee4fc13bcf195fa9ab0ae751bce4af637d9439bdde8df3eab7b311e9cd05835f9a89f5f8e73d0ec95426631bba2bd3e67775ce689e7f9c9546c2494b85c1f2b03c6e49de72cacabd7192b8aa906d69f51d98d)
(br 115
(pk 9 31 0x1e7633d834477b29e1ac836e7298837b4a94ea276c83b3097bb1ab3958c8bde2ba447644b9decddcab330c7912ee453df4cf8a7d241ae72ca08895dd4d73844b362969f0cd2573b745c6b361d1ebf64893fd27ee447bc56725c834d20e3971b4d834fbbc4fe44ef2ca99b94cc88d13f7b60c86778fa4ece9673a69aadf31221863f22bf3a92ba2d73992a9f1a419577b248f777c4e2614d1dc83248dcb2c1bcef3cbbbf4c8d33232fac20d56343c77b9f73cbf61ed1d834ec8b3e7ef9e05b79fd0379e435ce1d64bdc41d9956b20d73cbb488f78ac20392a437b86f9ca7d2c86b229fd2c73f897386be601bcea7d271166657f72fac39f9d78b234ce7b599d872ee918693f2c9064362bcf77d519c29bb9f30d649593097ab3b2f815c681cd48679bb55b5828feb59dcabfd8df069977463bd3ea4634911)
(pk 9 26 0x3140f19b2396c1b897af661a69b495c265938b066259631a9af0665b0662475f966d51606356d32207f27ba28a788f391113d8bf01fe53485b7b33b4b45819e5de07d988e9fb3efe8d4db040de9e93683712f6824bb18f69a4ac3cf9b0c636275c26f4f901d497a222383d244de20d712925d8dfdb51a2333a7dcdbd2c3746090759bd7e4fcc46ffecbb0d111fdd1a281b4694e8f112e73199157e8b08f49ed2b71678e64fd4e46e739c6c5be69648e00999e1fb369f34114635fa490fb891cfe20b61b5ce219f2b4bf4b5d4624a199c6dd6c32eec6004d3557ba239a8ae33aee5daeb33e6bf4efcf9f1c5d2c67454bcf2caf4f7267965b0e9986e926d781bd24d6297bc52a00c6aa495936b2f5b46525fcf21ae72ee5798788890cfc7ce5ef18e37b7609baa6249f27d8c8e0f3b18c44374bb4b6b86e9a596ec716d2eea31ba19c67cc54bf48c69b2cce952c3c5a7649cac5222af22d5e2769bad9b1ced2dd2c35ddce45b398695a2d5e753e6b96ae4459c98873b255adbaf231dcef38fa36b89916bd579de792a1e5f))))
(br 115
(br 122
(pk 8 21 0x20d2ec5bb20c869592e3495d3d715c62da44aa572300a52c804974fd2b2ec692a598b10647476bb74d4420c68b10cd576c963b38e5dd2b7b069e58ece7a26cd96b8d167cd7674e29d163255662c98817967068359dc6ed80bce899aec625c0928ccb2aa47b3ad18be633a5d7717717d24593f54a2e6177e95d9f353e9b4b0d2e2b8beed854b3cdc579ce3875836a3140b3635bb00d300eb8bb8b97218c5af3e4755c8834b360c513a271a7e735afec831776a599706f94c2040332a2fcee2ffbb89ac44d4b8bfdb1659c23cb8a2628ede5a88641a86edbf5510ee2eb)
(br 114
(pk 9 27 0x8ff25e6fc714a440977536f721a0b1f3a25d48fa4ba697948b7b22ca7ed26d7c7417bbca566bbcc336776ba23431cba09ef5c27f26abb5048bd8d76cbbb0d571ef5c2cbb3d803c3cb86773897932eeb9de5718893bd9b18f586393b326924dac7d21916340297d74d24c04ef4790d5706fe916f61ec6b38975bae3342d6d2f2b0c6f24469a9267d40d7b62122346699619d1866c4721df0e9b1486dfb3f52faf8a244dc635316a4977acbbba2b3426c518d9c53635dba2a31e8c9d62906e2568a5aeae2afadd153013b8359c1b065c6343006ecc4ef4f90d8a16377cc696b40497fd122b20d2cb38ce1b4c61feeb3f4dd576bd50038ec64eac33275a7c054d8eadeed92f26b9dae372e76706d355e21a2613a96c3accb2c3d72e395ce79033195682c33a8cb78c5d6d4595dc9b2cfd622af5d32294f89fa93059eeae370e691a7cc6ea6ce8e2ccbb8d35d5de4d6a48b9314f6ced3b8a4dd4d8c67940bb6ab93cc77a60d1f554bbf7e9)
(br 106
(pk 9 30 0x17779c8f731e8da63b2449447f3c1de47872469724a3e9987fecab82345ddab389788ad80977867779e4a112559559d1d9ddd87dc674fc9f27d269190fbaeed80199bcf352923b3b8cc30ebfb459b4b8c4fbe7144aa8be279ed16279c919248f4a6a8edc6ceed97738ee961dcf27d73964efa88830d22e28e775dda4abca025976cf3a4a0b365dc77f48d12d312bee48ffb06b99ce9bbca34466835d2833cf163693fbfdbb3dc923eba2e36706e28a2a8fe3b0632cd6acb24a8dc7ac3186ac945b0330c06ef71a2c723f6acee1dcd4c472d74f99c95493f55432a8eed0e99664c2a5bc309648379fc634ab96c39c77491c198d0eb38c99a25a8f354fae2571a977308bbe2928363c7a5219c58cbb5bc79e8fae71c8ff388b6d24a68f15a22b88cccf05b9f8cbcf2ac1607192ba8c0679ed106a9ab8974a8ca5993)
(pk 9 25 0x193f228cefec9af20e8bec65dc5de5c62de015db895c627f5b492bf380505c5668ecbbbfb536ed227f4fa52b495e1b52569754466d2b881645ab71a3de4867691c78d152b4aeb847d72b68b4aa492b2e74581068896a5eec666aafc611559190c94694934c60d97124dc638b5d956266b8112efec06135a3ce18a25343a52e31b92bc5bc2b80679577710e8e434a505bc329773cd22ca48ee9058ae5dd891e5dd7f864a41b5388055b0cc9184c224320ad127dc6e1d2945b8b78868bbb5925dae5244f0c3a61be6358b1448f79ec3bf5ae452eea8948aeb4abacfa4bb37930e36fe25a66a597724897a5da44ae0bcf6a352efe4e277b36495d9063cd352eefed14970dc3955230ebfb476f2906e361cbbbf4d5167f66f5b671fdb38a568a2b322af8ec187d31849c18120ac8c6bb1130d6f5d318648dadae1d619135d9249adf66932b6cf4ce9e30c66f0599d56931bab74df32b751227c41a491e6a9f57653021d544e3c695a26419b48dd164d4a84274d2ab9d2b290d3696b33ad62804b5c4442eefcc82d5e78df83a635f38668d65677716ae703bcf29cade747677771bb16a92493f545472e9f399f5))))
(br 151
(pk 9 36 0x7322fe852dd9f253f626af6a44cbecd8ce17f77cee3246bd411990689d98b36a57dda688a1bd6dac721121906529f09b5e6bb17cf9b8d66951ba6e030decd7706b273e2fcb9570f71898a29736acc0ecfd99d33d09b334e79f32490d9b07934953190624bbdadee82c1aec04234cbbb9c073533b89e7377b12f3e27ee70779d854ce79ec5f9d904bd6e8e4b9f5cf99c6bc597c9feda4cb33153ee307b6af4867b5ce499dddb1c844cea54cd7872235f59debb1bec4dd5dc02ce33e598c522284cdd6d7e9912f5911268ee72e76a4517703323799919725d7a62570739123b0360ce792a67b30cfbbfa51dd88e6febcf98ad7371918ec772eeb30f3742fcefce647088fb9daef64ee262273b1dcf2e16ea0cd6373d99e98c62fa7cf60f1b94eceb6347b35f8acadd0d44d2e228888bad9f3433a3ad8a0f20dfa075da76319f17c20d7a5d5b7167359c59d099098d19dabd9c409c714bdbb1aa7f7462c637cbe5eb587dce35b5cc58a4a459f5eb0bcead906e256d13a76635a7c1ee2abc76731baf35e9ec8b536a51a519d4d146f97c8b0201ddbb6d7c8d5)
(br 155
(pk 9 31 0x24dd593516d705aa26792aa7d7b20d7ed9b76cce11710f60cd8b25c166fd73fb84cb9d9c39f14c8d997ed68170468467c0da72373b1469de8b6e9b4166794bca6450c9520cbe3194d4c9c582d3b07bf4955fb48de5426cdacd4ccebd0b6e79717ec68ce7cb9d347b418f7260bf73afdc6a643e217dde0d714268b629bb3b079069373d2733632219add733221e09fca60dc73527decc88f6e77393477e2823f8e6450d4cb2a99ed7a910cc914abce324439f66c1fc469fdc263db3f584ec4e77b754c2f92a9380cea371a59368798950ef351a6dd603534eddb526b4d1c5492b164331a1305a4df30b45ace5ce86e2591b8d19ef4ab0353ebca7799e41a130df59b6bc7b6b39ecb61af4bb9067ccee3073e591d2ace33f131ecf99de3291713ad8f6bb66c1e3744cda2fa563da55099de01cfaf586f38ca14474396a41c8b742a35b0ea5698b7087b07b2282bb3a93568ee019ad6d9618eb7ccda6bc4c83610d17d675616e28de955e81b79ace7787b4d4ec1b911c9a875979b0d48391c30d84c0f26a777ec0dcb3087bcd8d6589f589a1a83160d3d895e29394682cb1dd84c4c89bd870c754d3238af99c54eb773d5)
(pk 9 34 0x3ca3ce38fb3437ce32d524be6bdb74d4a6f9954e738c98356737b29478566374dd09967261b131672659625faa2639426430d79d8dfae3187c52a6b88d6ca6936eb8c05061bdd94859f69b97c33b5b71015daaca45f0f2f449de90dfa6e127aaf66d9f093f6b09edfaa6671944e760d3a9e7eba3c94e60f09f62c0f6f199da4a3ba566f9772a35cd74d7b3a90676a2aae61caff987b0ccaecfd99dab5dd655999c3128d375a2d26d2b353ce48a547b9f3e6254c91a670141199667608ef3ebb0b2d837ba63d9e788b1eab8b34fa6abf1949351aee29711ef3684cce6fa679fe71ed28f61e196bf2352f8d546bf31257cd2c9bcce54656a7ba3a92a29f9e4c8eb29e5a8befec68e5895f9a0bafed375a3cef60e3113434c904d1ba3ebed7cd12776aae13105344e736592aad271c8f5572caa59acfdbb4881ba6d1b5cc84913e6c26925baabeb8b12e64a7662fed574133b7492afd69f245f3068dd56c52383c7a82594305ad1ecf9a91db553e05c424eb4ba56e2bd66e4c49f08f9f949fb31986f4cda172f95a5b3633369b86abc72f9aab613e65f3bdc7910eae7))))))
(br 174
(br 114
(br 155
(pk 8 18 0x33668f138c98f6954849ff3b305ecfc172b965f385b5dc3bd1164f6931dce22e9e0b62f822b5c45b3fad761d478dc3ce2176eaec86b2aa968bf846117747dc171a849d4a4595a2f98d6512cf93e1e11b9c4ac27b5ce175531ff1d702f8db9ccb52edb08a71fa9997542d94ad0cd85772e70697d27156e7af499fa2d59553385dec6584944af349b17d8fd04febf3ab0ca4ee1dab)
(br 163
(pk 6 16 0x6e029ab30d25ea835558fc6fac1ab44aa45dba2e5d65f10ddb07b363bea8075804cadd49f11496ce52ad396bc5a2208939468dcabedaacf85dff51906564dd55e5717b)
(br 169
(pk 5 20 0x1573a3866d028762f8c824d548e51677aed9663f1ace4bc6e4a2e010357aac17b9d55e7)
(pk 9 34 0x2e7018d633f13d8d3f4bc5c2f02790902f6d87372bfb76d26d0ec1389520bc589a64590bd1c6516fed6877193555b2cbba982516c29724e78ef70dab8ab5ce2e4b9947af372a8ecab7b00869f37ef10cc5eb9576d2af5e57416e8f61b66235099f333a3d278f9b0978b9738482f9b1edb4292f9302e5ef7acd57572e7af191655609499eda5abcdbd10bcda390d299f298bf5c6d530f3bdba295ce93021755d26b9c17a63cd48cbc3eb4b7959b05c088f1721a793f7988f8a2c80a441e17b38a62e34655e77b74dac617f7997e8e972135918998b67d26146ae618f0c6ae0f4bae7525e23bd8fe4721a9ae7013e633291a4b9ceb2e724f59bbacc630bae759164e43eb4b3f4691ef67e81aac9385f3e7782e8e326d57f10caac8e2cf100d5eef1f87b2180dc4ae55c5c5b250e6a4092936a536c5a5b2e5fd05e4d87a4a6649bed85fae24e826fd53e0947c7e55eecd70f25ddedd19371fa9f36a2c86b9cef2c9c573a5d09a7c692eb4b9c0abc326e0924e625099782f572ba0b76a87f1d11dddfc9f8fc05aea7d69613a3f5a7cc7fc4bce2a4e35714b19decb5d9ec644418fe3de4bd6655e4cbb80d4fa13eb1495cf749cef55a7d76325f4e5))))
(br 118
(pk 9 28 0x3b5680c0f7f7b491eeb6a65ab253b37bb147bf2b363bbcf97aac5ad6640197aecce9f635a2f6e9ec8abb3bd3efd79d9652c22daac52df6a2d0efc4da5c6024d5be4f39c652b68e1cb19e6bd563253ed3bd76951ec52e25f162c8f60fed57b0fbc2c9777935019792a2b9de15e7d5632da15cf6e2adbdc09e76246516c1e7ccda5a352f2f8797b5872eec206cb5d9be4d2971a7cada54ef55c4c2d87b6f8dfa6354f79e5eaf0de2602f381fda3532cb558e89e07456bf1eb0bf34a8b67f31fad076098e29f5389229ccbb92756cd651ab8c7e719f2fd73f445a5d575a197896699c78a7b25c79fda657194a54d7296d2296bc4c7bf784525fc9ffb4757b717e94b532c328b399ec5f523a0c6d5c677b362892495022facc669f39bf5ef339edae97c338b0948f6db2c8758727b0dbe370b5be7ea3bb63fd5ca64fe253289a8ae5e2e76a13293e6635d9a9de4f17cedad9cdfacb193685c5e3dacd96977ea19f3ce8bf934778b93cf797c579bd6c53032f02fc52e7f319346e4f4f8be2f24856e5455dec5f019cea4ae3cf0bbdf573d8bedd599aabd96ad80c74173561c65ae5addf3b08ed372545ab24d4f9cdfa77aec64da1717a2ce5)
(br 106
(br 155
(pk 8 23 0xf49c52dae595a6754d23426127c7e5a2ee6aaf618e71952a5e711729bbc2ee1ee29fad9c41e391dcfe71adfb8b235097b85b1ad745b1fdce27b5d29867e2d6a9b0cbaefd15ddb31256185a26bce35f1f59db6a7f032ad6c9f1ddb44aab63ba4f562aa2c6eaf16d23250caa1dae7031d3dc24eb44924f561707e9f56d14d9a45194e45bfa8e6bba094f2c4ab122f3d0e70c5ad49e04aa84e7baae183f2d43b0e755963924b5cee6d07a2ee78f0db37745a47c42e6d23c73ad03ead0991e9247b50bcb5ef5da5d8304924344a2cd585099deabed86df142649d16c2ab4316a7c1e009a1da3cceba24ffd41996d2812c24a6ea4173ddc5b24e1d24b0cd4970b69f8186696ac0bc5b59b41728d4449dfcabd17e63717e1c2caad59fc1f99d54477255aef2ba2e24f0eab637dd)
(pk 9 33 0x73d5b120fcab520f1905617ab85f4fa6d22d45d5a3c5c05841eed8f4658907e2f5dc9cb0ec476117a3cc9aa0577f2f6b2d1e8caaebb014f9b4aad272ad394ca17723979c8e38f0961895478b5273aa98c9480266287602ab4a13ffb8fd4ca4649ca939b8b67ebbc01d592704a3da8c7e5ed64abb47ae5011916cef55d78ab97927196180cef550bdfcbba729ddd56026a3a0bea1a2ed61fb21d9b94e72873e9d7949fa9bbe78b21a6b60d3517560f251774711cc5ddcc502177f3c2437272b11645d4ad13c95293905cd4bbbdc9eaf4e556cf417d46e59191c83de78f47531262fe3d1cfe607e3f1d45d835a17d42455d505ff51bb747ad634f1d2329d6c3907e041a9e8a1d4b6ac047a779349ed6533700a54a6f30235bc308e0b756d11e948c45c777370dc026b45a22033fda38c65173bd04d41f92716c1e0961abc3a4a2fb9c5a0791e94ea5e321d16d761127aa9de02b9db41c8ee3291cae19520961abc1f9b72cab13ebbba2ed80e3f2ac5abc720b994104b0d849fb9c1f8351e94da25715ced2dc6f2a9aa9785aaac347cf9b806f3e7283c5bd7))
(pk 8 23 0xb2868343955e3b8675b47accfd13874a4137739fa4a84e234d8a199fc22c5492e76b267eb3e22ca5dd7f79abc6efd219484e595a08af3712b69e7d5875a79ce434a97983cf329b6b362fa2647ad12bef55559c6e73bd3e29a5469c436ee74fbb09e34442fe36f8f3965556602bb37254aa5f292d1c8453fda06eb7955b8dd1295d92a5a56cb7de11554fce51ac75668996bf3228c896b6cb3bd56e34fbdf57))))
(br 152
(pk 7 28 0x6ab3951d0be1fe7293412059792a3295c7f1705c7a393e6809bdc66c33ae59963a05c0e999e6e7e8a3e69fc7e4ad5b0bd598fe8cf7fa9ca32f2b367792a17aade53bd96d657272f68c1b14bc5cc6898f75b14878ed7b027cff1c5672a15cbdcc0f5376b752e4965a8dcad944f53bbf3c5df8d661ae95525)
(br 182
(br 139
(pk 7 27 0x4ba1d95eacaa65ca8ccd526c31b8ab6d2f85faf164a5da171ba0a9ad13b2b8254c6e82dd61b18f7510ae15deef42b9ec743755bb6b616a5eade75c97c507a5757b1586376b8cc5f3196a29577e39914bc1e56d1c5b25)
(br 102
(pk 6 34 0x745ed655dbca6e470f309b2920df34f9b8d4c9ebd2c90dda4ef5f8d6b6898b61a9fed72aab7b928cc1e97)
(br 118
(pk 8 23 0x4fe245533ce8e2d9b9dbac2fbf718a7c5c6bf4ac15ff303174105d4df8eb2aecb57ee333bf3c7e1b93d241bf68e78b00f14158e986328745b4582f1315cce0f4fab65aaf358b61d5eaca5fca97eb315d130b87465568b16ccc0f31f94f88baf75c07e8a8203d35dc1793d5e2b5e8ae0f6594aacef191262c3a1cf0af5e9f37ed339b45b7b18fd688a8997a8d96558c8ccb457630bd2a179b817898e8b6e65332c2f8ea9fd58c1d32b879b8a2e60ded7a6d57913ad92e8e0bb0c797b6266d57824a45317c45e822db5)
(pk 9 26 0x3b45b3991e5cc573af8e67415320c3c779d866753ed7b0bf035a324a4f1445a4f4938d9cbb45126f8e176928b8a4b8acab2c92b1fb0ccef62ad341c38cae4af6031a3da3807131712a98a7c61fc8a592fff5ab688c3c7e947f073b4ca7692b8e3db3977171878fc8e2bb10162e63f621a899272ee2d83d7ae612adc19af0425c7e8999cc4177b0791d8a2bed224bb4744a474145a1316cfe8e2d98c064f1a21e4959758948e2d9fc2c0fd7051c7ecd9fdaf2b34bf73b67b9f08fcea0b0c771ca2c06496b8b892bd12b15acb8c1e86aa12bd93d6519c3c9385679c1f96c28a198fc5dcc524a036963a4f8d03afca8c4cbc6227e52fd398c8ca2e60e98c4beedb143a3d24e822f6a1fcbd86c2d9a328954654bfd7907e3da2947657ea76c563b609bcd7905bf517e1d82b39a4e1643f14721361f4159681331666705875ee59038952a6a5e418ca2d961aab5da262fae7af))))
(br 110
(pk 5 20 0x949fb239b62da3b1458546b286afc9523c3f6cd2f4fbb42b4e555)
(br 122
(pk 9 33 0x25c5cae3987e2d91d8a32b0682c357928b54d1324e5211d8ca5966a17a689589a7ccb296b8bd6802d59c5cb3f3572a454186397bb137b4976b2c8cf4f97906b9d13aa2265e7a39b118886bd019242fa990cdbc61f4048a63d6f2af3c88f99902d345a8308e2eceedc7e4bd525dabde2db9d1694209cbf698b5d8fcda8999c5ecb9799d05ee71dc0e1f9acd725f1f9ae9463c35505bb4a45c4b73956773b6f4029f898c98c7825172380cbd7649cfe662fcd42b17c517a473565aecce2d99eabd6f2a3d163b8be8982c657390617a56bfc9131d3b5ec172f4b333c182e5f28912d34136c575daadbe4fee866b9c97ab338ae4bbc736d05ba4ba0d132385e17fe8cadd44c73f9095abaf3cae7aa16cbf685fae2d17f182bb5fca277679c521913023407e4579d739cc8329558b6344c99d5ec8f913f7b545c60e65797bb0b63a5cfae0f4ae5f6e92b0b146739473017977472699cae269917d8a03891e9afb4fd8994f9177dd0e9be239a914955d9275ce57eb3c993da3b0e9beed5374c32d7c1a08a248a8f620d7c85cf6032baf49aed0e9fce60bb149a0339c4daef760cd1410ac0e1f8b63363fe9)
(pk 9 28 0xb2df048cc93bb63d6b3122dab6c8f10b63ac329b222fe95d88af38772c2761213f21fc2ed69fe91845f120249d5b049f35ca0b8e76455ebd7101b5ab69f24e31fc913594acbbf4af4f6172f7227cd661c80dfce9e259cf9c63c5dc6e939eee166b2f874bc630b82fe5682e7e92704f1cb27cb4fe25626093e61bf97ea39ed0bcc26e596ebce5a7b6b4f99ec892a49c371d6f9ad3e4f5d9640448a54e7b8a261dab2ac0b2f37dac12e2973dabd9174c595c370bcb68b7492a899c45bc3525e92744c3a6fbb40b39bf83a6648c5a05c5e76139d583a5b2914e1a8d043f05dad59b898c3ac22e0b97757b755b1e8591306f85ffa41200dd3e52a3dabd130ef9cae452951b0cc8e9298f42fa5412e932c4b2cdd2bcdeb6168ddc40e7ca69e018b97ec49770e8026bd2d2f2ba8c8a52c22dce5))))))))
(br 139
(br 122
(br 154
(br 172
(pk 7 22 0x73c881d836b0a2730d15c1fb5e44ff0f6961ac1a57464901f46b218d0ebcff2cbcf07f9c0e3584b0a5649c1f81c9217451ff473e03b3978a6990639ddaad96198c6e6af5333869241e3272cd7b9cc5d9550b81e5e290ad87cf1f)
(br 109
(pk 8 29 0x55087cf7f048c70181ca48a2b4136241586ab9e7eb8671d83af9e072933cf3dfd862b228f8f462f9e1a077694764548c1e21bf14dbdafcae18ebb9ee6d36cbb9482493afd8907e55bc7552ac28beabb995679e037b18f7638e0f37f2e58ee08d61e918d61f856f70baa8290aec57f23cf3fb3c573aaae0a5e0511987d344147be7884561a752d99a19a03399ef2303d151daee8d9132257b2396c332cca62c7638e938e704296736b7f0bd8317257738d1f3c2d8bc1c5dd1c82cb3983c9af3d835e6818e63b746fed77691f1c9f8ae472081a099a2aba9b0eae666c1bcf7bff)
(pk 8 25 0x19e5e35efd87fe736585c140b67ec485f6b1940e4936c84d6af17c5e1f8357ec8fb8daaf6441ea60fc43563d8bd7e4716c33426d54ce71c83c885d97f64ac5caf2f8fe5e10f23acc8aad9b063f9ae9ace4ac4d8861717cca47683ff0e6f5292ee0b55192381da7e4ac863d159fe28d446c9ec5f60ffc2e13609bb0c818f61e06693b2de7239c7ff1780d04c9d60c830afc8c50d4aded04d666717bc906136219cf8c1e2faa21fd18125edd50c43aa672caefde20cce79e5f0f28e070cd05bcfff36c43bd248861fb063dfcfbf3397aecd6178579eab65aeebc6d28ebee71ccfcc1d575595e15966da8c7f5ef9e7fdd83c17b9dec0bef821cc7d45)))
(br 166
(br 186
(pk 8 21 0x9c7bac97592923fce624cf470dbae9857c325d2a551ea8c372c075caa6aa47323966dc22e7aa23ddba41432989781f9d10651b0fcd7bb633c744fb2d5ed76679f4c9505f09cccb6192779ec24aa9b12752bc2dcef3c12bdac4fcbc15f9dcb36819fd325295195f3ef3bd9d2af2e76ce44c234b9ea9b23aa322eecb9c1c07593cf6cb39b2009aedef743c81cf92ae754cf6520af382e576ed58da0ba19e7d513f15d064fe4448909d5eabd20bdb391254b21720e8c55c4dce57973f485364c6a30afe7ee92ee88bd2a7db20a6ef5e3fe12509de7bc95f739647a17624c207db3aad920e5eec95d58eaa361952c8328fa5e7a93a7ce5f1566d2c92ac2552f82b7431cfbd986bc2dd33f5acdbb24b8cf91e7d7df9bea529f07bb0d12f66bb94cbdf8f83)
(br 216
(br 114
(pk 8 22 0xd97e85fbb625a58f4b9db43d76c6d2feb14af39f61c9fb3079b2ce4fe28ea6eecacca58a0f0a5367e5c1eab2a66b9556cbaf1367c270a0bf5e610acb1f1d2b09d54a6ae1e6a5d7bc8f49b460602dd6992e471092e270d11d5e060b33a9c101de40684c16ab4117209ae7c1447c238e08785faa6710e994f64bc39f9599e5173e4727c5c2f96cf3b26c85973878359c64d519da621acc169f2f2be13e9)
(pk 9 26 0x4fa8ce68232af76c95dce0af3b092aa43e965739f3255eea6c2112a33146343e909bd36614cf887672b27dcc9f0bc10ae718fbba4b936ca74b38bf4fc8455b9ebc73cda2174abdfa2cafdddd6c3b23667c86dd5327fa4f395cd97b27ebca2fe196e789b46d79f136aa9bf4da4aeacfedaef38a2a64ab09cd463b9b555edce9ad968674852e73dee9d3a58f346e8aab8dceb147743b2541564b2ba5ba42426d2ebcd6dd57b2f64d6bb36c11a35d990c95e4c4b33d5f8fe62bf74a7e4f95c82624a49c162bbddd4ce3fa7f4b1272f979ae05b9c163d293f300c1ee6777291e9f9b3973bd907d220cf8be0a28dcee71e8cd178fe01b8e34638f61a2fe1157a507ce51b2c7a864117d5d4b9c83665100e99e4a7f98865ecb3d929e4855113600e7d738be74c5bce33d34b8a27e76639a191cb35132b27cae4faca965b9d4ddbdd07))
(br 180
(pk 8 21 0xd73b723da5fd914cf95ece030ccca17deecb0e84f73991b95e7b3cce3843da68c73f386676e8c64c47a0b7f00c6247b4632ff512ec5273bb2b9c4fa3fbdaa3465465d79bba10e567b3382aa2293fcfb2257dce59e0c4fb47741c7319c6863e5ee219f0ef510be0e547060d17c1f6e7dd06979dabd01a5c6bd9af14cf9b373973ebaaf2207ddd3443bbdd9d837b1ba9f17eec43cfd89f443fc72efca215e64be4497b33232b136ea4ac0e66c5dbaa896626de72bc5e5f05f7f0d1f415910f5af3fdcf045e6af052546991b9cc8839912f8f)
(br 192
(pk 8 19 0x1fc2ce56fe079f00f3f04c43c50d19f10634bb0a2f97380c15fb2b612bf645e4ae9f482f0bf77da495d78283dbeb467481d5f1e7eaf3d84a54d5415738a3ba578df5af0717d44b303908c9a36eecaae57a68c9aa198ed9982d1e109d660f28cbd9b2e78f1d4338fa63aa9bc8c75db75488f43172e759cf833af6b478913e4fe9f0fa53522975192a797d23a8f452d5716cd7a6cbbbb5560791)
(pk 9 25 0x86bd0689ff3b739b2426596d099b4b236cf89f21c3058d2c6967dc3fecbced7af3a5460b3265d585e1787aacda172c8fe65994cf00eadaf3e0d67f210a4e3a4841dd9fd4194ce357627c33f7f0ca14d92b92705aaf7432b755136aecd62eb31fe7ccf04194fc31eb0bb4b558bc6c79544add8ae0b2cdb5565f2f55accb231d84ab5e7571973eea085cda2c853d89f1382a0b2d56175ce86fc7544f387f17dac64b37b477674a08186395cf31e0babc42ce05b0d5c1c2935ecdeb74e36eba55eb379413b77b26c6379a09aa75b2d04b624da1cac512061780d9b4ac5b6ea2d66521e17cda2f0b3659cfdaa144eb171461526d2ed60f55bb0af0b55036b49b6582af67c1d318c3d52f99c2f8518f15acd96d24d9655766d55bd6baf0b668aafbb8754193607738e695e92ed6515dde791)))))
(br 146
(pk 8 25 0x1dd0cf682674d49ff7238bc942bf3c9f353bbc8cf3c0e821f927191e7b767c675c2db75e7bb5512f8d57705c1f25757e64adcceeec2456b977e31ee4a3e9f79df9b12ab24e255205eb91c658407ee649c8efcc658852daa3b2ef2e3753e2b218c707e0af5c0baf17acd449562fd186ec3b10eceefd14a3e18f84cf03f71c950ceba8f646d07c1f6a5f644f63d4592a1701f8f97817f3e081cbba8c7438e3d5aa08ee35731f190492aa3f2e9)
(br 182
(br 161
(pk 9 32 0x6d35c9d03956da368bcfd599d0993a4347bcb19fb3f6e8bf4e7a1db093dc6341a4a675da67bdc0eea57dcea64f8965ea92fb260c15cba093ef4c5578c73f80cc8cf550f23c8639d58c9543d764b8cf55cf93c64c58f1672e516d2f93e72b73abd542eed28a06682d4483f39859af1ccc9299ee97a17d8a36cfabd6756a6aa1e6b9c945b128b62f80eeccec2289d96a1bad463aaacacc2fc12cdd4c5bd03e97cfe076592dced2ccefd249738d6c9ae67497ab7eb74d67caa1ea72b19e9f0595fb21a4f8b886a4941ce35ceabc9afd6bab1d75cd926bf42f0ecdd0fc3b8caaf0e83f43b5cf05ec0f30dc573a33acf30ceb5c57cc032b98522aa4f8d6bc1c03410fc112f60eacea0a7c1e7b228ac34174f976d6ac0bc2664f87ddd1a866f6e54af2b9db9e6f2510a21d80263d42e083a94a4d5da4535f9610654ac31e9f2f)
(pk 7 30 0x2fb118bd92f56033504aa868b3ee573e73e25c6a74175ce0f4a8d4f49ec217e1d973d327d9c2ae7e5c6373a985c8faccb792507e6b1e7b9ed3e471a8d61d902eb9d0c29b22fd185fc5086d4f33e15e3d4cf7677e9b449af0aef6251a17c56170397897158b6c55f928576aa310cbc746c95c1f8577b038f73fba7693d9c747afc1fae3341))
(br 190
(pk 9 27 0x1e7317baec2e6697e6c19063217aadaaca89f3580c5e0f1a28924f38ac31d1c665c5965d768f195cef2abdb20af1d7e455580e5c9ad917d04d73abc03324bfbb8ab1f0a23d951e95632cf6a5703e080603c16b83cdd41f8972d9ddd7ec48f42fef30d2fba3765fca07e6771c826be70becfc158f8f1e6458a50c83d561dc4fbaae747dca2f323ac2e7a8c9a8f52967ecf61330eb3edd106009b5374cc764b91c6424f39a9fc6556f7b752a479ab75b20a3d3d49f0315fb4970cd5e970563acf80e75fcc03a6c8a4fcd12befc7a94571f2391fda324b89e252f8bdfa4eae72bc28cac23e0916d04a68e01f6b500e01d36f393ed11f1d67ed9190b8febde61798cb22d12fd0b8510af785ece3245f6d02ee63338e99533af7afc0f7605d720c1f9f6cabc17f7352bdeeed93209257154612fee57a38c95d8a4fe44d62e4f9797afe25f2da8a657416293b728d555ad915cac52385de7296245e5f25c3c6a1f81c5be9)
(pk 8 23 0x11e17c036d925cc3a7b74988a24f7ba6787eae9701acc03279643f763f8e60664d96252a19b9c0b4c8a33a7b5eb95f395c5b093ee97700dede72c8bd4d1c5ea79db1d4a02cbb8f644063995c7b9725c5fdd1f13f4a5da28739f520fd782fb6a2c7449f3a9d5855e9b278fe0c7b01a3f0a8c135ce91e5fab616e986bcc25e4fbdaccdd17cea8f3d8f5738582e3a672ad28f9991e5124f8be57039d57e17ef433c18665b628572f377a4c34736cbba8c3f0be47aae4a32b092a1d2382eea99af645fda0c40c1fb9c1))))))
(br 152
(br 180
(pk 3 4 0xdd752795b0ec7bcf)
(br 154
(br 172
(pk 8 23 0x66951962aabdc77616197727bcf0d61e1f0bf0b2d3e8a7379e4fc11bb279061993a312bb271c5ad4d637b89ab9f91516b29f6445f38dd934daf3c5c71c3199063d0b70ec6fc20b519c713d154786c2779270e50386b2cd6b47a62992a5bde71c33e20b0f02e2f27f124ec20b16de785ffaa30fc981f3ea42292b26735e8bed928cb6ed9e64f17d786183e98efc493b969320c5f5eb3cce645ad861b52d172f335e21595f9120c5db9a7991bd1cc22c3047fcee4907cd586af5e99bcf0656828eebd679b0c8a15924238a6298788781251dd8ccde1707bcf2ee71f79f1162e5b5bab)
(br 164
(pk 7 23 0x76f3a29b195ec278ccbcbb7fad7bc142fcea9b5169af113f78e3593ca5b640632b2cdb55bdef60a176a9307e0dfd8eef73880cf6f78cc777692717e926a19bcf7b1e9fe06f50f533bd00c3c6db98d5568a5dcc19782e2f03b5bbb8737aebcf86eab2f67c9ed65f02b6a035f9cd4d275b03dfe730adad872aa790639de9e3837bb2f81ebba993f111a2f3c933dcfa9)
(br 166
(br 116
(pk 8 37 0x1ddec15acc3a2bfb5e96ca6a4160724e6acf31aa9bddea279d9f9de16eec3b8b86b465f3335bea7b27f043be0a8ff332265655545efd2c8dc147aa6d963e3b0c8ad5d15303968a2a8946bbc8bb49448ee1b99bddf993f29617c3bebe30293cce75eccbf71dc5f645d1718dd4c0c2ef7d4aa5f1f1ccf7ea9b59596372c915aa09a98a2bd16ca24660f2f4eef7769545f993f71cbd29eb5dc0dbb554181ea6f898a51bb67a8f4bdcb17d23454127ee20724e03689c79f8e76ed04a32f8bcb58773)
(pk 9 29 0x595a2f0582af47b0b75ef65a5dcceacab33bc95298b865bb5f9b4157b831448329bc8a3b6a60d46bbd90bc2f45b6451645aff60d572ddd797c7709fb0cc1d18c8d197ccc0e499774767d42fb0c639c727e07199be098e27d52b619065378329bbb6fab5146ed2b2a73019775eaec7b0b962f9b5ae4761946638bd840e770f746c3fcc7b27e24efc5159baf9e5d8d45b545cfcde3b87b0ec63b5f074cdcaf1783349f8ca47125abd8f799a3d92504d8a77b78feebcf6959df912b62f345cfc8351a3b4a999ac8853f3e30b99d1a8b75b8c834ad8a4ab9fbcf519446bc428c987a9fdeef3c7ae257d1adbb16aec1b5b0b99d2eee3145cf24dcc7b0b9be461795b7bbd2b65f126f509cef0d24ab6d6ccd16cbbbcf355595ba653bb51b06476835e87a93f350303bd8e79623b2cb58bf5b6b935862f713d9cdbf3704289247f1ed84da6e5249c663b06e95b30ddc73bc5f13fe20be914573f199277e91967fabd18a8a7ba31ca944bbe0c37c1bb2eea97e6389ff9e0a1e2ec0daed926b1245248eb563730db2b31bbd44fa598b9ac69aef44745b8e44935197c832fce38785a1f5b3225e1c7e26f79ea4187467aa0b89251dcff068b38efcc7440ceee52d74fcfd9319bdcc36f7b9f))
(br 174
(pk 9 27 0x5ca9f0f45386c23d6d93c149f867bd4a4dc6da4e65e6dabd93ffd833d1ee543b61192d658ddaf5e293b9cdee2f89f4716d77047048eef525466f7c382668afc2f06e7a5232b4f1c7acfbfb7b9de2fba87a39dfa3b6b4130b73663b0815b51994482afc2739bf3c327cee1ce7f5ccb476d74fb3c05371e824c9fa8fc4172540cd4db63d7ab360bff6d5ee2f8f50f1fd2732ceee31ef5d6c5dc24aef5b0e56798ee8ed8a618bfb4b956b9d45f4fbdc123d57e284da6d48eda235418d53dc4e60dbb7a86db51e9a2c4aad5bb942d979aef9662f9e2ee5bc6476cf3cf23a3b36d7c76b0b6d4147ab458667bd9977f043ab593c2e61619d5edea825dc2ef96876c2f52c273d99e0924e8edc57c7a6713a99398db0ada864af1b86984f9879a8b6994f0e049785dea5b1ec5e4f4f82e446d85d040bcedd8b5ce96570c9e67535522edea5a5f11)
(br 210
(pk 2 2 0x6138edb)
(br 121
(pk 7 27 0x5d78dd3ef724869c73bfcf3cf7506af6a8d45c5f1564d515afcdacbb8bd6aaa28aa26dbf338e78e91d33061ee320def411a83c3f9a81c1518cdef4faf4832ef7ee21fd1c7aab8ec2273)
(pk 9 46 0x2486bb29fbb60c950b91624d7946032cbb4a0993f7ea9b61255b251eb0b96f9e01b3a19baaafa3bb3cf070ccb60ad46a499594d8cdc1a3b36893b2c2e0a328c84eab30e7c48d344a2ce3d36db19d3b88fee0bcdad7953c77e6f617944c18f601fcf72a27dc188e06c89b62db51ddf9bfb2ee8ec5f544e66e5dd9873af6d50608e175781d541586fecdb6a5e8ec830f6d6ed3c36cd97b330185c9efefde0cd180c1ead61b64a25e78c7830d36923aa0a78e1839fbb17c160ae75b23e3072366c952f27d9d7f6d47226464936c563da79e7aecd17e628bde83c513c4fb6ccd9063277ff66ceb3fb5782b9dab2549ec25797eecb4f1c44375d8bba4bf37bdfda3b08d30c751878b78cfd15ef7461bcf9ccf1c5f72b2620d262f86af5237e6336c969ac3d3e17851a925b2fcc66734fa69ae997771b2227ebcdb17c39406e30bddbdf7e5363153f8eca24525f61af42b0cd257ea7c45187cab73618c71eb892adb6b95a84184ef573f36d72b12c8f2a179916afea882ff3d9159f99eb9493b12689b6f7a48f3da85cf7da4a30b85807f98f518f4c6b7f24e9f5ddf8239639f1873cdc98e6117bb2df9bdebf71a9aee6b0f05e3b02fef33f8c1)))))))
(br 161
(pk 4 9 0xddbb7e69f3d9a8ae8f6b0d)
(br 166
(br 114
(pk 9 30 0x79f3bd1697713684fef4066f4f92f76114597c6355e74feebcfd178cbe89dba352178397afd4500cc586cb3b9fd8babf5852b314de97dfa78e9176af33dabd56abac1147f14b9bb9de95a2c2fc9823778417af5d23bd983c282eab35e7c69564f8beaf518bdcc270bff8e9599b0f37af6086d0dbb0baf7dc714b9b5f3249edd21aaf05dd3585cef0524a561157af41efd3df19ad1e9336b3677b2d76dd33ad755d31b576fd35290bcd5ae11377182b5a992e375da9acdda08a4de39dc73b2e8b533c74f9a93f4985e3ccb47aac63bb67f35315351d7916973fb9fa134ac1a37bb00c5c8b0a06cbbd94e4e08193651bad871de6e346bd7ecddcaf36851440b2b458227bcd99d29c9a7d77ba19b37bb368bcbb0a112fad22cb422b371374be3cd1787aee95eb4f6d2c917f6ccd2f4bc523ea9f9fc334deb0af5dd1b88cd7a6f31826df52f4f34af78eb34acd4db3343768c06d75e4de74da14d67aa3dae35e8a8d4d9b469bb4c7796af7dcfd17d9)
(br 106
(pk 9 35 0x19406af76d566d03927238b58bfb059b2053d4da07fa01e58c548c4c714f191decd748ee4774deec31889f678cfed5585d96d4ed4f82d4dd8a4cc3f98baa0b755b57a7ccf7b813bafea9b0db21eb56b95f56de1fc4416a9d59cf2bba209dfd049574b65f8e2db55dc05adea5d40eadee85d545ec3578ebb20332ef8ee9531be0846a23100e09ba23371a981cbb92704f079f8072b8c88ef740660f3357c76cd16df8ed5145add49bb48e41365a852edb554372f0f6b6cfd8d7f1c835137719f9b266476bba099141e82b788882d40dcfdd3840b018b619573f7e633618b608aee389f09cbe3bab78aecf318927614153652cc222fc72ee177cb8edb2e941373f38eeee1d43296dbc93b091db34c331c1927ee3b7103a0989fb8e1bff382e96882f2d22bf4bb377e38b60a5217368b775b2cdb573f23a7cd1374cd5149f9e3f53e60f643718ef3d69877773f3688fe3733bb2ee45a3)
(pk 9 33 0x56cb317717c59b3bd47afc573f4ef1971ad0f3cf6a4d17b65af2ca0dbdd915ec37a2215ea256dbc2fc50ae37b5b5e2057d9614ad6571fe615fcf19aa268a8d060b5e79f556d47bb3e1a20795de78bd151d968c5bd66a44f9495cd9c2a8b149f1117ab6e359ff618b7a7dad7a2ba8cd159aa2f3e5c2e1fc76f646e59559c7ca4a9c4be64a56d4fd49b61d656b5a333f4654d911345c7bac50ba5eec09cdc0c12e068f95bfb79e52575440ee2dd379164c5593cf0641256fd608f4c457b36b5585ed6ed0302d19f9562d8b94b65aefa89511478f529b14bdf547b0bf316fcf12b56c2de0db2528ec1f67b3430656cbf7d5b255ad004d4db5be384aa79b5e02653615f9573fbf168b6006b63b269b4b2d60f08c15fdd97efccee044d4ae306d92c95d3cd04144d97e809bf3a88bf2bfb8bba48afbf76924aac5b6881de3de3b06e22d91ca40ec3197f660efd51749ee0632e3c33f3fb6ad761451b2572b6d4145b3172a93dd083acbdfa970bc5c655422044645fdc17bb3dd0603e0851145e93416103f5bc716b2ebcd7fd81d2f30a541e8b0b895aa7ccc38638e11dc831a08eb8b6ac2dc7d6c1aaf714b83dc616c44157eabba23c6ecb7d3)))
(pk 9 37 0x375ab28b4c714b7b83c49e7d4d2e4f0b8bead8ac5b2eec572abb931b8684eb2aec836c829ded6aa1d16d04dca83c5f1271e78e83f749fbdc12c33104e1b5fdec1e2db3cd04cc87b87677772a1d522fba85213baabcc72217c2e9e15d770bbbdebf56c5f289619b61593d91322dbf30bea504c440ad5b3249d04dca83d545f0516c8e095fb0d9153ab07bdd532ee5904ad6b16d505310b5266da7e49dca95c9e17cb189779f6f3953742271d96f4fbf373610b2feaec0e6e063756a7d7c772bda3f1c56fd71aee8dd23745671d7704931ea270beb8d62e2f291995b07b8824c505eeb493f3c2bfe60b38e736cb0bb5471e19aac31f0c5f57ab64779e077bb2cfee7e67af4bb9c716d847bed644e215990574615dcc16e95f80d14127d90ca63e79574ded8cfc9e17255964516dd28f05acc0652a36139b5)))))
(br 102
(br 166
(br 167
(pk 8 29 0x184115337af09d04c4e63d6126fea8b797b828f52f92246c97d8d54d96d51837d6f2434ad163d2be99b25f358d7ea4d5722323c66507ac73e3186a7f126b22cc8b197c1b5b36dce38dce114b884f61abf059276b20d269f24fcaaa98380b3e329b45fab08467d7e70af7cf22c48dc117ab648ac2519e8cd213841a7c22271bbd8c47b2655e0c7bf3c1e2567cd0d3e6f0d08b06d67b97106abe23d98b5b8d6cc215efe994dc72ed57e7029ec6750dac353e39de7a9b066f20c84596992ac1ab653af33a15dc709b0cd79c0bc4a7fd95f2660c1d3e41aefcad)
(br 172
(pk 8 20 0x1983d16f585739295b5ce38dce340e550d48de7febce71e3670442ff4dd8bb8694ec973ad14b0df9bc5295228b42aab09f9f96cb7b9f8359c3a52a67cb315dc5a0cfdf9b7d5e78652b925559e16c3363fa9e457bf1beacadb8e07a61977e5dd2a7305bc914296453d1f1c9462df5229693f059cc7a0afc721f9c6f3997ebb3d67aac2ee08eb5a12ab4da9355a6256b6af18fa44ab10f4c95c67b19fb0828c82c9a4510fce4aab5dabfcf6a6cae7551e696924bdaf02d306b5cb8630ed4648aa8be521a04da9afc355ec70a18aa23762dab28e7c19975ce1e9319fd391)
(br 177
(pk 8 21 0x5d9a2a379ed776af07846e74b873af68376b4bb884579ed6a5dc464cf8cbb9d2fd2122b414858610a9c88cb5ac33f94a1d8d445fdaf4ae579ed343190abd2e25e8cda292126e44d46dbb1495dd25f2ec57f385df064d3d9a8ae11aa6457e6af3c57a606ad71934abd76e926af554fd9f5cea6ce17ed14ad68b42bcf3bb9d12b8b5cf16b3a2d9316f123bce3bdad9c5a7bbb5e906e95537)
(br 182
(pk 8 27 0x7b2aeecf63dc131e6af35abcb952bd144b0eced3d2475114433f4119977188fcd6586aa756cbd8639ea1d8ccae13ebf6b4672b67083165ed05651eaab5df52bc7b744cec92c8f5058317ef44135670951bb52b87d0571375434f75b2bcf6626740135197ab28919189383338f565aee6c9458515a216a28d6b60ab9d042bd94c69876f58f427144a43764146517c6e9a3a8d920c16575312ad6adb3a7dd132f0aadabc8cc8232a5ceadd185771c62f6a89a32e2b68a0c6eebdadf8d9d63233a86bf20c51416faaaa4c5f3f9ec14e393f21)
(pk 9 30 0x191eda93f92a6a5792a17d9165f11bc844aabf58fec8cb9833349acf8e04fad0c77b8fbb9764ac8c17ebe560c7235e23b27ebd91da8eb63225644a9b4272b786983abb3bd2b28cdebcc2f57971b0e77b12cb0e84ebd21e44f295365a95eedfe84d95fac510fa590a067c6bc6e2895e929582cb23390a9f9c32f6439473af48305d7873cdf5934c6a6523b991c26d2c828d186f9b22e93dbdd84bb82abde77ec982bde9e76a29c882abcf65dc8a1afd53328fef392642c8a5d5e113d90649dfa288682a9d53a465d531cade4bf3e38f413e1b0844639a82346537394c837b87bc49997757bb6752e779d88f6a6a45dcc70635f22ef7e3da56129d6c689ede4a241efed5b31a328de41a5a93f6120ceeebb71ca37e6a6e28a2eea64527e328bb98c9af8e13fc1b8e197c8bbb224831e9672c21aed267b5446382b10d07ba26b91322645887a570aed47361cd52f46c1815eca34188ad)))))
(br 151
(pk 2 1 0x17c57)
(br 114
(pk 5 22 0x37bfb769536f2a33d49486bb4f9b6bd39827073d874665dd7eb9d26d7)
(br 110
(pk 4 13 0x15b478295c5f369da861d79e97555ce9f41)
(br 163
(pk 7 27 0x3aa7cc5462b27e6712b2da8c63ac8799bc867f21476b3f1277e21a39f09c7c71ef341f6d9477e2b30cc723f9527a3b00feb21909bfcf6a193837538c597b5fbfb27af52b07ef7a2834f99bc9d5dc3dc995c8ba60290c3bab05a2fa8de72df9f2e10ec83f5b2508b8b12f779)
(br 190
(pk 4 12 0x3f30c8ae64147da83f2ee3bbcf4fb5dcaa3b)
(pk 9 40 0xac66b2a71c2bb9aecceaca77a7d056bce0a4751afc946eaa0397c5b4ac71ef42baf4d73ee7e196d9d45b1e99ebb2557ed4fcd27014c8e82c03e274cf7b6acb0defd36906bb3bd6538eb4950af29561f05254ff2b269499554f95d7b2610969b55ec39aafc5b399c705ec93d73b08321f08a5c86b5b34c1bc9d6dca8b2274e8ac989b4a41fb2ccbf42cadab38e4f5eaa8da61bdd04c435b267058160e8ad265b5f9ee51be60d9726829efb2558e7d66ce10fc1f4d97f320bf651f3aa070d7e3bf4a4b4ce9f7bba8f55f94b2c79908b7f317a2ba6108561e67b0d6b4f00e8aeac2d993fa4c84575d90d3eb9cf6d47c2a990e9ed8c5b25412374151b9524bdeb60c731399965b655b4135954f8b45f61c9b56970e733536f1a87407528b6fa82bf4b2aa0b273d94be60ea20ead16e1c1a9fa09c727cb59d291fcf0f63e32c24a9ea14a4c7d769593c933249d349b07da8dc8e4abdf3d7384be7ec98749c21e2ad845147b10db22d1cd282c3f36aa894beb3f0f37e6e207f86076247ac2f7192108989bc6f3724fae19efcc7a4e989d466bd27aab2fcf1ad6c9ad77695fa3b033f3decd123845ae4f5fbde13a9b7acfc8abb95b79e351f8f)))))))
(br 97
(br 182
(br 154
(pk 9 30 0x1ceac6720c0ec3211edbc03c67e39dd9afd11ecf95704c212aded5ea6009a1d93c15a18247a4ab098e0480cc81ef1c31c28f657b98ce41cf8284d90c2180983c9e03a307ca5cc638f4fe7a977793e6f2abc133eb9d0ec75376c85cb9cc86e149e3cc1f2a242e35da993c9f8feed612ee036f5785d73828cde673f1b673195ea4f5e8423e5587e5dc5f0bbcc105b053f8a55d781c0f7f03e8c6f7e72b1e23d0584fe71d461f5b10c3796c9ee7f04a42b39a8c2dc7abd3e172f38c0e0f35e9aec5f51ff857d1a026e35990dda4de7785c564f595531fe086faf035d90485fe8e48c20c8cdb20a4bd9d4ab7cccec67e379f16ecacc865ebcab9cb2471e6d32461447558b8eda54bc1717a79548f5b246bd2f9db3d9681d73b0abc06176c8dc124f05256ec31c2f6132b647b0a3fe18075ead9467a5dd7e2fffb5)
(pk 9 27 0xaf1b87cd172af239c1092bd7918e6e2f93f0c69c1ff1ab061f19e0aadec1562b3d7b5e47a82228c741ff3dafc84e73f3e6a77aca41af8e973156d7ef23ff458cfc6b568762f95c1f309e9ff988e38fa09ec067319d70dc677687cf64233922778e701bb5f99073e2bd445590f185e60dec3c411f79532f4f515b082afc3a072387e29d983f2adcdd156cf1d8a39cbb081feb80c0e5dc1e7f7e66a532b85686768be826431edab2d0ec7a16e99645ead81e2f56c7995b323b5ecdc8ee36b92a0b7856ddb19af8ec34bb5d85bea834ffe3c07e428f411fc3c8e9e38cd4a24f63e071bb5cbfff544fe33c276b87cdb5993f2971a2b7d4450fc5ef68ad1e3d90cd4c867af414bacd1c15a5fc923795fbff951fe42bb99b4fa315e375a1698c57052c92a37c1bdb9d36c9f0f03e09b37a1717c9e1fbb))
(br 167
(br 154
(pk 9 35 0x56c0fef4b54cf629b0f030cab897a52c4f376442975161bcab60327c4da026ed262d44e3a3b269b43e21532788b7aaf20c3f1eb22736d8ea095ce3d56cb4db531927c3d249fc38437e0bbb9ae5535361fa18735f992eeadc7873d3c6536924bf211b8b8092d8f0f9ea473ddd9e45ce1e22035e6fd46548c42af219064f645c492645cd778455b9823e41c39bd4da32824275caf391df960d7e6470aec7a1e6a382186eaf50b6730fc12c231c645565adbf227eaebcd92d049cd85763d7e68387173b0fe42afca7e73064f23d6c7a845e4adbaf12ae3c03f876639ec2e4579c5f5584e0332de48c8edd50486320897748c425af346e2089eddb2d625e5911bb0ea373044bba0906e380e1e4103ba628d1ce77a71533ab0de7558ca81ec33669c724e18f0f55dd865df90a5b98b68f6f1bca33207bfff)
(pk 8 27 0x37a0aed563226a8f22ccd61824728c1cbd322ee8317701d30baacabc30b57733987c8a9b7e6ccd714ff93caf8eb3f73f413088c9c7519298657c184b7a01cf96aac32ae22d7bbb2b6176c9cd3ea32560d56e323047e938e75a6e557a2da7d577e5ceb36c97c6cb0e7c8ea6c251a08454dcfcce2daad916cff91914b366f45dd061b766ca6c97c87fc0456a0f939bcea348c9fbd36aa97b8aab7952ee24a3797a577b17c3cc255a8cf69f39af70ee93cc8cfff38564134a1ed2aad773237e2f84bff83388b91588dedb0c8dd8bbd3ff76927e51ba6fd2e05fa3372eeb2a17730e973c8916cfc0d138f30c8e10d2c199e2bbb67527e5dcde83ff89322a962296c5ae39914a53f39e6ac2b718f2b6c8a793e6d19432a41915db5190cb47c2090a8d1e943f))
(br 161
(pk 8 26 0x491243ca3c31e437694fb0c57410cdaa3b5b56c927e59279257a2fa083f3db2c42e67f769ea15cd40c671e65d19ea199923fb48a588f334d8435e753f9ed4d051d8bb76dfdb0667715ec79edd151b561c065b10267773305f33c515c0fe24f476033536c437e35f22a03c0fab74407c21df2d0454fe679ea1d76a9b7901e44c439de45b874a29970a5762ae545eed0e9ea2da9879879a5d123f0afc732b92466973d99e033125793d)
(br 169
(pk 5 20 0x3ddb6192ba44e6dbf51e9a21717c2152620fd1e7f9956c662d647ced9)
(br 180
(pk 7 25 0x19a43490cfebf76c9fc35260d6b2cb9d7716c10ccef914120de58327e6f32376ad8a7f54d8a7f324b8c78f7e76c90583345e57e061772c9a2bd6583afc2f5663fe1679182c4988cda8352a4f)
(br 172
(br 154
(pk 8 34 0xbb03d831cee0d6bfb06f19bd5ec394631c0e594327e1bb99061668eecd444199df8889b6cf3718c9224e69355e64d28b5e81f9b61a466496483338dc9aaf6ca5431e44be1893b87b0e4fc8641bfd7e5e490ccdeffa63168d3cbb6193c14798736583fa3190ace3afc21ddf1769350b6de519feed21ee547a5ff165acfccb6f38e6a67c249124ae178aecb5f8f464936b46e7335269066724b65c52a7e6c8d30eee7ac67e3e3b7d504c5751a7e0cd4f28d96070ccbdbea809bb4b6693f38ee54d43cc325b39935b6a409cc3c41fa8f2ce64f0f338f042ee33168cb462f618ae1e624b4b158785ce75b03dc50486a6dfe19a09b64507edebd398b6ec3293e8c9a4160ebd4c4f37b513f23e70c73e0a5181d34c32f9765724969c5961e26a7db4e24a82547048b1a2545a235e57d3ab)
(pk 8 27 0x15c4aa94165bce33e12f878cd6b9b3cdc4a354b7bb8e651e1ed826a5bc7395fec19aef66928c2274e159f925c51431f23cf221159e3bd308b4d2a1dd912b796452eede5f8ccf28aed2ed9ddd465df0651bcef3041bcf7ca0abca46f1e82782b4c46fa881cce2fb0dc546ed2195cceeff985f71c2d078fd85ac1d34a9cc643234a60ec37117cae29365e4cd3f0caed184cae75fdbb4bbb3c5f14b5f9c76180262d983ed98949cd9fb27ed7fc522f5f97773c14b0952f222bb2d86f39aff9346479ffc5c6a5f0bf7a053dbc8ff9143412cb5e64aa0bf42e5a2bf1ab0bd5b659b55e1741194f))
(pk 9 24 0x209887c97664545b5f8f54697748d44138e0601e1d67e5253f394b306d11876a71cfe732b8fce0c760af93ce445f32c847b27f0e019172220e46ca1c7874baa965830bc1379cbe00f0e2f8b64d2cb06ef0d723e4d120e8c5fa301f49ed2e8eed24bb8e79672cdab3f648ceec1877a6df98d4ae15dccfcc5482cb4f8558316d590aee3242df97f62108b47db2cb06822284daf37e6f3acc2ad42fa617de72b947577a32c8487610a39cc93e423e467d5129dd93ee383da3a6cc8d58b6418e38a9a8e395efffc13c428e08d582206ed807854d8f4fe3214b516ded7e512a88ab8dd2db08a5dd46a5faed968be7f51e44a34fdf80c6dbb338aeab2fc550468afd469755338aebb3bd569f62c76e24fbdff93cdb0f10442a64f36ccb471773fbf517e101a9b76c5715056fc1532a34bba43f31)))))))
(br 151
(pk 7 34 0x364c203475bdf2c6a68ec32a29684eca93cd7e8f07b9cf523fce526440cafd93bc4ae59ae9f1776c1a2f457d7a75b173965ad8d76d76cb0b9defdcd955db0d13d8dad81d9664f3c9973a09cf625f98ca0f3697c1a2f909fffcc1b507e1d)
(br 167
(br 180
(pk 7 23 0x32c88211a19c6c12bf649a0d9710469b8bb7bf3b89465fff087cab60d71c31d906dcef3cff030685991f237092425de44e3a5caff2b55b07eea7fbd465790ad4607644772296908422e7b32373991bb01b0f3e1690afdbc0fc827e7de10a792f1e06f9e5a6f0f)
(br 87
(pk 9 28 0x5aad956f68f1927c3268cc2bba7c9387a11451cd88bbe0de78a977e4b83e3d693e8e0eeb5b28fb9c471729a8dc73df88a616dbd46f527e2b9063abdd6c53073188a2dd1518dd666760c26df9a5d6977fdb1417211f310a0d7a5dcf93e1e2df3c3e64724d320eb7e410e1c8a0f1b9bde51e26debcff380abb9870191d8bc884938bb9be9807231efce8f3ca2af421bf1ed4fcfabff0f60517f3c647c5ad93a81d5b2ee8f3d87e14d818b65ddbc120f0ac938c95b47299eae38225729b2ee7fd6dcc472ee5a321f81f82bf26336de80faddf81141ad811adb0906aade435ce6d31b642e0a3dad5d9cc4241f7196d84d9f41f3c3227cbcf1eaea3e8f104f6418ece380d76b49f93c2b13eb60904e3e1c71580d055bf3cfff2f788a22e252b6c91c3f1fef2b57ad95ce0fdc6ada3b73a32b626bfc7382f6e8afca7c4837a8f27b223caf52d644651936aa90c1482f61e2d7f9081e43411f16ecf9c15bceb94f31d914224727c3f15c1c108db51bd987ff2ee5dc78cf915ad2de5711eeb64d03ef501976097b4783f3887d5b0f085772ec291f919f20969edc46faf48de7856bd478cd3ab15)
(pk 8 24 0x4f8b6e7e3755795db6681d91519f98463c54c52e108b6bfe2477abf32ee36a48ca1381cc51e2a58beb9ce391c2f83d19915fa7e4fd5a9bcffe17c3e1e6464c4f908dcc4641ebf0433297c923e4fff8e7b21f573bcef3e797ef21ee7ee7078647c1f8642a0fcc8bd47a95de4951441e5f49989ffe7a2822d3af17d3e2894e4c26c55af7b0fa9707bcfad85f4f9c4832193d4de554571b81cf3ee72beb68f3065f03e5dc220abf15ca2b9c928f79c8ae32b153de5cc1c9b22622b)))
(pk 8 31 0x865941e4305aed7e732ee0baed3f5632cfdaf4eeea332c71ad2adceaf5d99d8a97a355957c722325738c8447acb4fc5b73ab60f62abc5e48f085b62494baedbde7b65ce9860a56732eea33bbaf4ce4fd2bfe5eb9ef787cff1c52a5a16a548ac1aaabc6ed95eb3f6c888e5985cc1736a94f92316a7eee8c29cfda695e3e5db8d58b2cb57aadb399a55a49046fc25e55f9e2d0f8dc22b9c5ee35eb67140e5113c738ebf2287d7a675e6aabb7953e32e21e5585cbb9f248bd5ebd5cee794fa6257738dceed26d2af399159fb39ea3ad8a8f1c7955ffa567faee3307e14b623d058df7e4fc2ba6536db9d29ff60aa48db77702fc5cf12a15bd67ecadaac3cae2b6378442f7399c5e7152bd79e07c5eac73a3155d92a5de5da0f4f)))))))
(br 140
(br 122
(br 133
(pk 8 26 0x1a518ac3f32f220749d54fedd2508682b5272ef742aca7f0f75fb2b30f7aea9ad65e923b028f23b07ff2cc2b07ed903f8f6a017f8bb150a6a820ad56ef9e0a85afe0bfe3a6e9be5dd9bdec8856bf07ef3e5c19667a48635ff49c8a790f2ca3c158a9cc97f3d54ae169bb765d8d013bb965e95e856c97afe0db30bed5e7a3d880a7bd78fc6a018ec7c62ad53476c892abd0547b757e4af26a1d4bba4c53a3c9ecb429fcc5c892491879892b74e912a86dd5e83de54acda0d027b7ea7f59ffa5c7328ffc5a942b5f915be31f3cc19b5ba0bb20a83f1f038bb5a1f4e8e61f7fba4fe074bc1d7007fc0241ffd73fdaef62d3dbf91fef18b535c7d545c82f3cdf63f4f)
(br 115
(pk 9 29 0x7c077fa1aca6d9fe5d896ad661500b1af2c7e421f8a2254900fb48e6d8d61bfec40ace816ca159656a8645755f81583f1e9650ddbe7847ab1a1fc9b38ebb65bcf33a0319a560232ae5238abc9d11582a9279edb3cf0b2ede7a51af56c4ff4afb4d591a31547dfe1516c9153718f20ae5d4deee2d97b8d64a7513cf0b25eac9512e440dd7765db22b45db9aa24972a0a87e6239f9e159abd92ea67b1790e2cd65b65177fef3cdb5942b798942a5dffb3a1cc554dfe2cd5166adaf2b1ff09969ff56c7e1f5fb22b28a38a25087c9b647629afbc5f821ec04f25e744561d4364443a64bdd9157e35f3def2b886248ab145712bae5a12565fe9738e6af3d8a4af61eca35106c5b64a6daf653c9aafdff4cf3d85860fc92450a8cafde4e6901bb10cf7aaa679faeff16dd8bfdb306ff629af7635432ca5f3631fe29a85722536f3d7664528559d10c510f8b61a49bff7ea1d03bb59153355fb12ec2bef8f3fcd66b4bbfd9273dfa8b1ffadae329ea13a3b62988180a6558ffc8d7b60b0cad60e3174bf70e954be479a999ad4d656445f2d814c3ffda21e9)
(br 94
(pk 6 22 0xd6e96acd6562854e6bf228ca492bfcae90af91218bfacd63de2857e9219b428c60ac881d90553a824f)
(pk 9 34 0x867946e809ecff49cae79358f11c54f2bfd2eb0bf67b206bda26031610e26973d855657bfddc2be45514b86bcacd91357bcdd432bea82cce85fb2a1362a267481d90ff44432558cc531e3f0c4eeeb74b1f8f4f9afdef47f6893a5c3e15017fb69e7a7a986eeb31a2d55e5ffb26ed442a6efbcceacac50f809b566c88c9ed17d4d695e1e74acb9b2c8078aec1c4e3d4cd5fe57cb9ec6b9b00f8fd69533a478d4f6688caa7fec8bf435164f0117c42f724fd20b35f68df0cdc4da3fe1f2c8d4ae4f36857a67fa3de7856f723b06632c99ea649c546a5931d533a02bffac8e36a4e39c15aa2b893d7b361f84c1e29b063ba2ffc1fb128ec2b2383d8fc5f33af710927e9059afb495432f0c495c421d768cf592b1f9becdbdeb32187cb26bff27a983ef443ab06affd909b27a1bde1f0d02a458bffcffe33fd3f057155426def1ab3a4f4389886420d7f9af9ea89d223b7ff488417b2ed136adef3de3e1bba591abdefd1235eb4d971e44675ff4c27bfd0cd54d9108764b204144d765da44fd86693f2284d8c7ba07d45a8d7998d09857656843d9ff2478ae33fef5517bc054cb26d0d7b07c3c29ae080a2a6a496e92bcf4b92a1d3a7b5b29d))))
(br 117
(br 118
(pk 9 29 0x5c7e1d7cf375337bc8ae1baf7fcce1bfbc4ad53ff740fc064537a9bc8bd37754e89d1f1bc5edf01cf662a1492672c8dc4f2cbcf27eb37956d3a0aaac166502a339baa0f36248e4ebd583618b2a78c185b317c0eaa592494c9f5e27bcf2f1b6ce57179d78e9e79830bfe2b64f2b96554de2f8840fef0cf5b6b17c6e60ffc9221bd04217740bdb75b6fb50ae152c9fe150be99ba46e361c0fd99649571876fca7ef17059ff4ae989d0bb669b49ae31bf8a144ca0a2da6af314bc54f3ef49e7f8382bb064a855fd925e6b61f2b6739652b014ae9d290c874ce595a4d0a2040a5f008dc145c6292a9e39cbcf7eeb58f0f20b1c95d653aa3b6a0321d91edf3d7b87a3a274161d15985fcf3ca8928e2d956fc3f38f6ae6bd254161d61d8ac1867a22d99ed551594a584fe7301afc1e662f73e85cfe393a8f584df248becd4627b12281d8fdae11da94c4fef5662d9e9e4d4068a490ca6651bf852c84ddc18ce8f7b8be139fc52dca9ddd5442d7196214b73ffe9)
(br 146
(pk 8 25 0x6c9bc22509bf1d9b31bcbcf7f868923771f86ec8df376748c2fc587c1be92cee3152c8c7ecdb3d981f48ef6a93cc7e45b381365bab47ff4d3055e79783d1be999c543ee2d73d58fce6e331748e9e30dfca507a2acb3d5f8ec1b5cc7cf2f7fc323f78d7aaf19bf1dfe940fa2bf3cde48b3f7ba533df5eb429e78f4370d3983f18e6d2a33449185151b6df6b9e794b1adfb061bdaf1544f25129ff9e42b39b0afcd41fbdfd225e317)
(br 102
(pk 5 19 0x1bda99cdf7190c04c18cf7bb2ab5502d3544b3fe6758fc3e95bde4f)
(pk 9 32 0xa6df04535a77a228d03d6b8b66b79eece659dd8abd6b8772d8dec49505e567778f1876b23037d97585f06922f93fff0e55bf1e9e1f63f3fc4f598d59d2cebdc403ff0a5c8ce8a477e71a889d53496f1447fd33fb17248be6e24cad7a314bdc57a778ef4e9ad9d662752acb2b6570e8c729555590ccbff190f03cc505254b24ed6c3e56e46c382b3533b1f82c5b36cfe7a83f31c6f430def41749f78a8ff6f0fd4ce3c754f56c55b3c603b88adf1e73fd72182e0621c8cc4d116cfe8effc2f1ad6db647f11255b5447cad87d30963f8c15056b2571df82a0ad95e631c9ae2d725254c58a8ff78158535bd63ff20a6c55830fb1fbf503b8e3d3c9fbf33539a49161d2b0bbfde5cc2195652bd013fa74d4646ab231c8fd62a1d6c9142ec7efff3cff2fde5861d8f19d0ab503d9cfee469593ce6079c63cd58fc8be79874792a91af49d3fcc8740fab6cd789e0ff786be45c2f078db8ed2b7bc52c928f629cc9e35f3d0cb34ae38b3f11eaaf3f143c06ff2182bc85695a3b3cf17afda81f7a2aab250bd185f08a5711528576ac182fbea228a5b4698d50d2b30ed73f8cc7731114a5b8ca692c19ddc826d1ad9ccfcd3fe9))))
(br 157
(br 102
(pk 6 22 0xa3319b52b8a9b227541323d24727af44a861979e31d0477f48437a36fbce26e430fa993c34296451909d505d24f2fabc2542d5aec1e8f79)
(pk 9 35 0x517801ab25f043a5a2f8b927fa0233f1053df9eb35e8bf6b4ae2bd28c28a3b24256ebcbdf79267b4f2fe9aec7b2ac7b43f3ccebb0f4dcf3db6f7805d5f9ee30426c625b71d817bb24b122127bdc65b2f7a9df9e7829777e8ec2b6cbdea6d4dfa063d9249ea6677bdb2488871d8666e03ddba849dfbafe60db91aad8916d04e8d1405617cf5ce073f915c54ccebbbd20816fce61589fd322f90e686ad8df0e07e82735f9642e2d8be57fbb88caac6ebd7bcc7150794ae7e1399d2799e0b24e030e9dec5837e296bb49af55eb9f22536bb3120e1e6023dd6d5ef77310d76db5182eb44f67473a88bb170de30b22e923d893af738dc3df8b9ec98914de25edb28265e7baaf2207eecf7f98e22f825cdb2fcde7abd73ab62f2d80bfac8aec5f933670e2abd5fa98e217b67dcc61796d56fd42daac6517c2e0ffb6bd530bea33f17df82ec1aee4c54cc952ef31e0be8c24c7a0267f27e032780abf7698f039fc196b65e3d2895e6e201f9963ccd14adb8c10937ee389505015eaefcf03fed15219057e073f93d4db952299d8ec5f99e441fc55fd81defbf72aa6c89151fe47b73250f3c85fbfe9))
(br 102
(pk 8 31 0x37c852b2f449ccb06675a9ccc4b789399aa262d735da237908af6a457eb7a350f467e7b124a2da8c3a62217fff1bfb4d7313b5bc3f1e7909afd22b2bc779096a5dfdb5d99a18de8d0123b8a46ce06eb96bcafbd3799cda2f9fdad01ffbb0ae6a91cac21f7ec86c914c891947a6d5548cb22f8092b762cb5d9cab1e47d3165c4cede3dad10c157a95ba44893e8dff8e027b6bff738de24edfbf015ae621d3bdda215cfb259558dab9c42ab2f9ac0968ddd2bdc887fe92f4be0e749bc3c3e19930d7643e9d)
(br 97
(br 172
(pk 9 27 0xc194c2533fde3ab628ca08b83c9e05f88501579845e4ad7b9c6f910cb502c9bfb6f1a93eb6647a4497b1bf7a7685fcf01ee35eb1504877389560eb6e22cc99ddd54e617ab6f6173b5228cde4de432495d569f86af6e31b9240504deed81de4b46b4c5b26ce07ad3335a866a461951ddb34c58a976f1ab3b8d7aaf559cceeeab653c8bdcebddc673b9ddddb27e6d62b065ae243551725eec0d0f2fff8bb24e32e91272b8ca6a2f3fd9c1fbdbfb0eafc5f7918bc5bcf3fb44fd914a430c7fef7640a2f1f1fe7fb9a0c8d4c04ce5a6f0caa633850f06a48929e3db220f53198e704b26703f6fb2c53ff49cabe79a8db5fb06df738ad87834bd912f8145f2d323222bf22a634951ec3cda14b4afaa4976eac6f8bd0c3b9bc95bb177c43349a6daca537799fe5e6a596b643171698c5f03cbcdc5a5d8f75d89268c3996252730edeaa17218f6ce62408e66a5efec3dc88c92fec8a7fe057b278ee2fb8c0e32675d85f919315)
(br 167
(pk 8 23 0xffd67e7f0acd18214ba31ccc8d1536a6fcd270543f228bb173730ec8a8d882a45f2228f814558ab78c98df8c88c813d3ff7182649c1e7b4a7f89267adde8de57d6c6e6f9ccf6023d4857a2daacc4e38c87d46e2db01e62a55df85c2b2582fcc8a2ca2e427fd198f9e3cfff10dbd265705c25210bb09e9bcc464e3ec84a8a216c8296cef6678567f993ffc9e7222b83c9383f5f93cdbe9)
(pk 9 34 0x1eda96c5eb371248f6f527aecb9c3c517920a1964547b4a5203f49cdf5635622783c1c153df682a59978eeed25c56057327bcaac0e79e9577467f9641eed218e86e03cbd569356c6ebd368a97c1fe6ed4e6024d518bef22a6f76ec9da24c2be7aec1e4547673ff7f63b6b65f21a09dadec38bcdb3d2e720d6dc46e1d5da5d46c491db24b7e06fdb260adced93786c8af9eb9da990d9155999d73aab5054cdc6f243498ee2f93cdeab5d9640e0f7695ce23e6f8ce0fe91abfe9829726e30eba24307e7316c23979d4555415f3c937fa8de7aaac92e7a49df966155655324a6f56d8ae220f9e6f595da4a934ba8dd245bb1702a1f3db8af573bca5c95ae4419253517d9b1ade9bebfeab499472e4ff3c7f90c5e08b2ab3793d89531eb6cd9bf37c3ee921)))
(br 118
(pk 2 1 0x3fbcf)
(br 177
(pk 6 26 0x35dd2672cc26bf09ce9f26bd598aca2e77bdebd1a0fcff532b8743e6f93c9d05c1fa3c9ec524e595788fb9cbc734e856bf05fcf323e404a46e77874638a94db5078845f)
(br 167
(pk 9 29 0x840792a7b0f59477718c99cab2d7f773a9af63c6bcaecad96a9afcde2179172edc718e0e2340dfa99c6e5a2d4ab952451e73ad85c8f7b5dae78231bdaccce025a4fce3b8c8e375e95b6f0bc3d76325ddce341a2bf3cfd2f6e72d57808dc1e5997bb68629908340c64070e02fbec8a83528ce22c7999a6f2988a52c2a4ad0e46b28f7c6b32b77a3491a8dfc06d38f518ddc486029257ec8ceb429ad57c7ae75e80dd95e2f2d116b6827351e1cbd249bc27f1ee6a321cb973878a34a82fcfcf05c5b0464045e43fe02edebd059271b80c698a5c42a6c1e55f91bd2e44ff3dbdec88adaacde4f049b655e44938d195b2bf179835a0fde793b1e173b98085ddb17ab65ac8bfc7a0f1cefd4e3c068ec7b078bddb1591de1c3731c54ae156f6bf645e45eb9d5b251a970e62eafbb3a988f84160cb3a75b2b784bd62ed80a3b368bffc2e735d83f087c8566dafc9d2bf6591e9)
(pk 9 32 0x628bcb576ed0a2fa5c648912bb366d92a08bb646e0f3b6b65dff69582ed57ae92b66a4ab7a0d31dd83011842aac1e67ccd19c5cb4334174916d8ae3095b9d5b229a85ff303e5617cb95bbd3bbaed4624e5f3993f6cff832573b0dfd927ff6739e4a9de6d14486376c9fe592f2d0174bb4366dce17ff38ed9197f66d95cd49d56c1ef783f27bd87c6712a672c8cac31ce3feb6b9cbdec05f3d4faed232b0c73866acaf7de832bda4afc676f2f78c7b02194de323b8785eda579bc06a9ef55430290d67e67555e9561e5f2b67b5a379b80a3d814ce4695bfb24acd25aaa77dcebd078df220f7c6ff256e76f85e71e0d9161d65219245c0f1ee70a1c8bbfb412d6f33af4fffcdb35cfce38b637df93c1e494acf74c378b9eeec49d738b6f717ec8a8fed7602773677b51b655b60d65ff79eed228fef8e45ef5e8b64f17de57ee90fb1)))))))))
(br 133
(br 122
(br 151
(br 157
(pk 4 9 0x11e13bdc060fcc52fe4ce7f)
(br 184
(pk 3 5 0xc49be7f03bdc5b)
(br 167
(pk 7 25 0x3f32b8be2dafd84c6e7fe49038645b13a9b279ae523b120736241cebffe5ac83339ec064fe8c5fffcf90407a3190f316c8ea67f9ebf5254655cad6c49263b37c3d17dfc9d3c9fc5fd90f25fd9abb7ea676ca1dafcfe3feb038aec40d1635783b754c67fc07b33ff59eafd4df3f97727e6cd2bb64923299dc7358ac4745)
(pk 9 26 0x3992e624087a9399ce7abdee292f893b45b342bf2574764b8785f62dd1981cfe17e14bf45cfbdc8b0397c27f66e383cf619ee85b675dd655d8c66b1af35e2baccf6d5ba41b2a2697c6635bf06cac6494407353db8d4dba6757700c756a5b19cc3ad4ff502a7c1a032ed351664ebc8c760f5adbabb8bebb29624358319a8dcc734adfa0f21bdd768b4a99127e9f3d8cccb6751b15ee2f8ce9ac1a09ccca338e7af646a659ef165d8ae9760d4abc9fb31aa6547746af62f72d9d896cb11b3aca304ee6826a62c4cf99f70a9bf817d8a0eb3da56f2bf4055e1ac1070bef515c6fafd1c8b3f5d166c0ad4c64a99f58ce072c418b12b8b072542fabf5b2d4cf71d8fe3fb101f2ce632fbd5ff02b5dc956eaecaf67353fe08c63cc64b3c181e93b120df720c9e5941a93a7c26d516e83c49f2257b385f4195f7637c837cc191a9e579978591d2caf790735abd2b1f4b29777bd7641b06c5630a0938d19332ee8260718e0b128e3da5649d0ed84cee89fe1e4f20c957f18c3feb17c7fff336242765ec916671236f97ca40e2bd9ffd894267f9ed5fac292fa792b322cd20ec617c822fd7bf8ff5995fe60914570fab7d))))
(br 106
(br 143
(pk 6 16 0x7bebeb8d3de46cd99c01d2733c78523d8c863aa3cb42b79f547fd91d63b23b16daee883c8e636582c115351ab16e977)
(br 119
(pk 7 17 0x375956f53ef712b73c6517960a4883f545d17bcdd7bd4d1c40988924ffa4587d8cbea3cd62a0dff3fda9ee329381f993098ae7f74c7f626ebff5cd73519050aa3cddd7d1f04916c75e3ff2c6415098957d35051f24e57b38675e961a917fef70ac7d1909b1458a491d)
(br 115
(pk 7 25 0x2ece7aac9a1f1a5d907ae2b83f23808ceb27fe283588cedde7cd7288b39b18fde3fc2b3e71c05ef1f47bde7b3b1f9e7b18f037fd771859dd119d06ff60c338a9358fccedd80916877d057f3dfe62a18dbbe895febba3cab62fbc8bf72fb8fdb402965778b2facebb19ffcc47f1f6a11f5c9f15478fed7625dc2b9bed460c682df4ff52b41ae8d5)
(pk 9 25 0x2ee6747954546bef194920d7f6963392769639d16dac7e3d62836edaedf30a8d5115c8abe8576a913fcccbbc52ec6904574716b7cbb198a2430d2cb954ac8a8f7eaeee9393f057470cd6287d8fcd147b1189a87e48d165f51e6d0d5907e6f9ddd46c7ec5255dcc7ebe8ac5ddf5c6c55e97d5566ccfff213af123e789136890cfa22fb5ea6bd6747fd7d58d57d415547188f905be350fd8fd9cbb2d398e7228561f15d1e0387fae2fb7986b2326964b5b5ba24fc6aa6ed795ec65da280c8f0fc3e62c7ed7f78331ea999d03bddaf1e4300c86fd3a96466ab2310eec19bfe51c763de9391c2bbe80d7307e675af1e0306683f7bcf1e8d8fd9b6723de7b2ccf0454299b553a24776282d0987d7d2c8bdaa491940e1587cbb8aebe9aeb3399d39e5f7a2526798bcf9f0837614036acb66c2b2695e67d639c638a57ac85f5a8522a5673cc6d626d2e5d9eacb29369659b8b0ce0fc28d2d24814a2dd4f81))))
(br 155
(pk 7 19 0x37473219ae08d705a948d4bba4e6bd91e991dd6ea547b910a3f9aa4e03028d32227e36ac1b6546d647dc6462cbe053281556b2aecea9f5b5e02a4ed927e329499d864acb358f06b2cea524d2f6084d8ce0a6329d935c522c430a13afd9b49d4ce33a2cc6c1936f40b09893e2cac3fa50e3d7a2cda09c6a4faffe1990d7641aa8b83f)
(br 101
(br 105
(pk 5 16 0x598ae59ffaecab672396554cda914b505812ab2ceb3df412dd579270d)
(br 99
(pk 4 10 0x2ee67176eabc49d0c510d4f92a8b)
(br 97
(pk 7 20 0xd9433e6b320cce820f27b36bb4ba7dba12a0f8ac437458a0e288f5c7e0671f32ac7ebee441f092ac680f8428435327853515d7d45dca1fbaf08f1515ccd97eecaed49551857c94ca26243c638235ff15ec648c693dc71ff5e4a99d76f777cc2a7dbabe8434f8d579ce1fb329d173c1f49)
(pk 9 26 0x14f5eec830790722b34b9258909382c8d4c699148ccc4f84fe5040e2fb5068aef75910cb26a4186a9a5c93e79766a9e7f855897cc82331d18f1f91ec8b64ab5d92b67cf24acd2e0d9f1f322323ffae3fefcae159144595da917e796443c506b98c7662187924a72e06857cc9e3193f1faee19d48d96c38ae15464a332bdaa5cf28e354a8147405c88c50a340a51314cbfe3cfafc7e323ff16c4ffdd07d1ea1abb0a591d5f309b1672c3f652630fdf461d8a07db28cc2aff6cb0e48b16bcf3fae32be2c07bb2ca5920cf9a68524acdba1fb670a4cf3ee79764311f8abb6ba092a4193d872fa3486218398a512ec65d910d230319cc4660b4799b49d916c906426320726b643f7d145a8507a5c5f7224a9658c3237615048628b8dd12c83c9a056359a993c830a29524a5ebc6321eea2db41f07e3cb203ffa8c2bb51991c3e9f303f238c7fe7cc954ad883e35ff4308faf8fc3182eb87d3e62a644b266d8afd91d3c4f256fa6717))))
(br 105
(pk 7 27 0x45acabb6282e830e82f8b91e09a83dba49c39eba0852cb74349a5dcbf791534269759ffbde54b07e2b824167f20ebeaba2f3c9579a3c574fafafc70fda2cb2ee869aa9b4b269256641b141f9ff5b1f99c9d)
(br 86
(pk 7 29 0x18b5c33b3e6bdd907566a4fbf91cf7a79ef5913cbe7ee287d519f312b545cc51d24eaf6b0919fe9b91d617c871617c75ee674950632bffcf8cacd2bf7eb8cc6624fbaff824ffc899d2541fbcfbb27f067be285f0af91d718d06257fe1d556b8b886afa6f7ec86d9f8217757e7b22a6f2c4b5b646a64574763e6447ee475ee87b8d559f4e9b28fc7e0f)
(pk 9 23 0xcd4aca32af9d4135ebe446d31619c9399b9833c36ba2d28ea0339095f76baa5e8775953a80daebb45e44e6dd257c8e6fd5c73c9c73a93f6a3234dbca2fb1853226ea9f53e25591d6fea62e5d6ce6ee6441d675360e13279884f5bd4197f1fd2bee3ddea6a470a6458f645e9f359535358d0a650a6c9d6c183d6546527f5c0a3459a89b40a95599447948e6a9597724ec3426d2cc1d942b221a67268be3d4f952cfe0e23c1a3ce3d3e07147cf0a4919f221700ecb0b05ba4f90722f3c661519e3c6524b7403620ffc8c555f9ec881dba4af25f315ba7bcfa3c2bb209d4fd9133b65978ad403f38e32a56b3992507c89d6ac517c27fceb9cf3533ce7b2178ec1a585af79e8f67be82e19be90d041f9d5aec8b754d7af24ad6151aa7dbaa8afa17318a3b20f7f0298c4ebfd50e60f0a038d77bc650addf2596b533cb3b2249351cf5e23b67be9ae2e7f554f1f1916bff0388ef780c1f8542b7a893b501e2d7288e7febd9249fe0ffcf23cd514338f8786b165f0f6fa57)))))))
(br 157
(br 154
(pk 9 29 0xf1fc0ec2c30ace645c2c33980cea7cd9b3688e9f917162758f5177d76664469af0e2d1fc3fcf011289eaaf0f24856b301f0566be9d49ab49e1a2fb8bca1d4a823c1c1b8abdfb5b0447943bebcf18fee62434c3a6c671e278b60359f8091c8615a3b39bca6d7bd19face53476bf418e611644bf0fbd1e7fb9bdec246de735f86f5f43c026fbb20c6f6751c7639fbcc3a46bfa65f4cea469e37c1316819078f901c83e7e3a81fd18a5b0e5dd144f3d96c78f77a0ac66e7eb95da52b0181dc504debff3c28918d7117b22a631c5deb93c458728c337dbf1ec22e2590516c72f3c1b7d044c76f17779ece1bd1dcfce39cd46bf624da59821771a6d0b27560dea5b178f6163c5c11379a5eb79e8f519ecbe8bec617cbd7bb21c4687e716f4104ab60b604c7b791ee633d18353c19aef915f41382d861d01b13765f576c4df851bc2ee35b342b035f58747208451ebf0f35ef47b87fb207efedf)
(br 82
(pk 0 0 0x0)
(br 158
(pk 8 26 0x37b77de670085b8a9f47af759509cdb61297e6732f3c8ce0eb2850beef20cde37905778f3f34a05eedf999dacbbf9e0882eea78adfbf95177d90173b856e8b8e1b09698c8e32d919b67f3cdd6b1ce3936c8e1ad92eec21e996f0efd2246677455ef78e76b74a0dfc970391c3aad96abcc639dacbc4b766cbbc6ea58edec0aadb36e97916def3bd655d9645f2d1dfacdf0f1bc37df9ef8467c38f0bfa4642f0b12d3637ec97f1d84abf0a1ac247d94659e633b87395c503ffb12b58ca1c26038682ffd013587925b238eb067edb8ec91c132c8872e1aefe3b4f29b172f3bb33a3fc8796b2d62df9cc8a1d290cab0b95378b65e1737cf6fe1935ec8de141643dd0946765df91)
(pk 8 24 0xaf0ace17318f144861106b5acacd76dd213cd88b4b3d0458967c85c66317e6338f11e0edbaa4d72939c7b85fc9c819a95c41e25d70432434117a38bb9c7757ea6cdb358f3209985b390c7e51caf322d5907bac732f8156965ce8cc72345941177bbd7220270f71c8bcf18e477b99d338862e7b6ebf9ae1722af25268bee2634133b755b05a3cdecc5e63c7b9727aec5a1fef09c1f9f3268565aaf745c45b6135c26fd13eb6144a5f1ec5c1aea5951dbe16992110521bca28979be2fb8bde953bc527504b5c7380b58bc1ace83044ef18e258f389791fee47d96f))))
(br 102
(br 143
(pk 0 0 0x0)
(br 161
(pk 5 16 0x6ae898c17652b1ebcf56cf3dec0e023bdf49e620f)
(br 182
(pk 7 23 0xa1fc49cf5ae825901bb53bf61b2c65847af7198caa33691ae0e32a2b65a2251eeec51519692b7e38cad58ff9770c9097fe565ed36b8fe8a71c65d9672edcc1e965edbcd70f028ac6a41a783f)
(br 158
(pk 8 26 0x22e27b0a30e448e6b0cc5991625657bf4b1172c9e390a1ca94149cb34b192b279e608e5fec1bf9059c3e385b2edc73378949cfe45e1c7f6302e10cb39e81a222fabc11bb714b9b5277f6f23e3bdddc60a4325eca41817de4fc2b3306b399119a4ce02158db654f699555d7b219792b6831acfa8dfed95dc31bdaec0bef2cae44e8d947b1eb0cc6c8d7916b4ceaa4f6f37c51a4ee927e24e111e93f795fe1115770b63211257162466876a315a9b05bc428c87ed54ce0f4b8cc94df6f0cdef7f8c8ee4303aa24ae2dadd2b299dcf3a42b05089ed3e3c111770ac93cadc5b295)
(pk 9 33 0x6a1ec7a47bb22c1cce82335ea4ef771ed892b3d81cc5fc7b1ed8a7e61356f00b5b326a31bda63a7f1cb267c8845e935519046667088f72251b15dc473640ec2473208b69b35e08d19d354c5835deb322bb553195e22c91273797745916f619af715dad1a2c8964723d519bc323e3aa9647abb1df462daacc4a7d5a9fd691b9535bf254df17b165eb39bc5a459e97bc4fc72fb12e88c9670146924864a98e5645c13ea459d2f6673cd06d6c8b0211469b488965c19043db22c46cb8341646050f168115eabf5b881d910a8b33d32bcc4226bc882fb15f9ea71d1d9bc232e919ec334d3e27c689cc8b1ecebffb0eb69114554d49297010142d99a45ec7d4a7c4e3fd82419ffec832b7d52c3ca47fd7ef5c3eaf9b7a56bd519ac97028e7089dddc4a24ce99ff9c6466fa9bf5c49d2f7a0b0f6ff6f6a77bca565181c8956db0ce9b034adb9ec2c89771ad560dcfd2b0139b1216eca24fae28939d1ffbc91588ab7bf79ae08a4697717e7fe1e644f63a644d456e90df2f5c4957e3bf49295ba46a8ffc33aa0734cfd463337b5a56648dff5309b973a4092eb44ad6c3acf1e53610fcf74f)))))
(br 97
(br 167
(br 154
(pk 9 30 0x5ab2a21b0e8b04706b30f99c1b5b2d6f5999c8a735fbcf36a3f8d7a794d28d7a67af04447bdbcc0fc500a9b8e5187e31a79ec595f226adbb2f48f0f39934dab33393c8f7b06d791d76df1b4f6adaeca35a1a430391c83e74b17a2282bf47f1093c1624c48f869838f5338bd8ea0e53471ece716b0609f225edd8884ad7844822c33292703a081ab0a255ea4581fbdcf93efe09c2d6f7fc107e66d270f312b890d29851cc57bd1835e95f057e1e31d89046986bd4820fe8c83023894f04413879b1a3906cc2dc893cc6b2bcf36cf3dd12475e879acaa182f87a9b59541049bce6c379e4181e9e1f2fe9879af38f23dec1160e7cf2ff16c1e398893f1eb307eeb6475e9910bc4bce882b8af57e4979e02f9f4612b5ebf21b0de79d120a3213ff8e8991a2f8bd1e0519d2caf9fd9)
(pk 9 37 0x3891e37c4722148f9f2525f064a9fc1f80fdbef3b20507992e52f0c97d05bc2f0fd807f2627371e90880ec679973f88fa7563db7c0a9f8c906e0d4cdaf3b23dbf327e0618cbd0cbd2985bb1fa9de8c2f00c292b042f039bee99f177d245a54ce7b0f09c5e6d31d359abd7ec51923d0d799d4b3e647710888b99a5dcdf0cd399252e08a5dce8d0793f5199c2f9f02ddad17c0300fc9e4f77c49ffa403d95f1c1e88a7e3cec98e08cf8c481a68061a771168c74a8c0e08776f88b1e627441a9a6708a137ea2cccd309debde478f4cfd974fa0b2453368883d5eb35d9358a7b5f1cce9702a7e73adf45a7d056e47fc4f8c6f6bb37d653336f57e17d3127af1270f72a17ad29d59caa57fce93225ea6a89d316d9193077a5397078571e0fc7f14dffe44e90f4b92abb47aacc8f1298d29f569b615f9fec0f1f337f229e1f))
(br 182
(pk 8 25 0x15e0c663dc17923928b4470af1be9cad18de2ba281c2b8f666d455a54575dc3de0cc1a7ac82a6a73f834cafbd14d151e6a4bfe5ca3548b892a649f32bc15e376a6ce1affb11bc474f2d3d546020fd511fc8e5b83822f92405e4157aa30b77e737f8a82ad447057fe98821eff51bc949cc8a97b2815530f039ecd4ae1effd2978ab15c192ab2bcbddcafe889e577f99c7be22f8fa8d47b767fb105f1ef2628b17d777a14929705e4fc9e6f353d99e3e98d067650662a5ebd0bffcffc509f8b541a6249015ea2f8a5cb2862ca5951e65e52ab1f11c2aff79254067c109a39c4cbfdec15a5b2cc1cf92a2a1aff95cc4867fd3057c8ce3e02f876f69b7d1cebdcb82a5fd9)
(br 172
(br 161
(pk 4 12 0x1654bc14b2bfbe83f658c97daaab3531)
(br 154
(pk 8 21 0xdb2bd5b089ed049f81c34d4ab7301e7357aee1a0d7b27e44bf35a665f12097739df42924f5068d902c205d2caac9244d94fce792a5a4f24e59eade2d7f9cd7da32ee33c48e704e383f59f9bc010f1e615c2be2536a3633530877c4aca9b6091c8799bcc37d3571450a243dc47215b0d7d535f9a9bcb6072f30e0d3b9eafecaf5dd54955307a096927671edc57ac489549d0ec5f1ea995e7b4f0e70d1102ad2be2c6f73db2410ad7f4657a8c956716a8eb6df)
(br 184
(pk 2 1 0x7b31)
(br 158
(pk 7 19 0x93f495160dc6140a9e1ce1e73c66f39151829bc943e3ff9e4aea8b065e5957bbb684a5ec61277b0f614ea329241ede2f795969b03c6241c4a939becb5fb24a24c8f9134992ce79453c99322a3ffaa37984bd69d20cdec2856bb8e2976589de50ec5fd9183e20a95)
(pk 9 32 0x1fc428eab25d20cd92fcc6845eee43610f0bd924945aab89bc9398916df3897d0edfaab0f8e072208a2d833137adff3220de93ea02405ec7a876828b088be4307b08c8a3aa1ae9017cd7e38bffef3230629f1cbc9a3d410cd65927312d1f5ff22dbe32ab36f8cab0d7160c8371bfb793bc0417b78e9c2ab19abc4daa8257b101c89916a17b8b0ad5e7fe332e37c29c273ae799121ca6fb2c4ff8b06a3ff3a4be09595d914755643fb976c9bffe3df4827ab60ea217a540b52a0731415e9790d51ff459cf56c116a8767b196c93f2c9beaba60e44a186b17fd99a590a264de8f6d464f48dfc448c8f221edc41e432dff0a24317eaea9fe7facbe68faaa2a379c18c6e9046ae98f6164c8d36f71351781c865702645e4d4db5360c123280ec86fe34a850950a2b1be057b08a79911c61dd154d57226297536fcc3bb0ce6750bccd562540b3ccc1aa5abc863eac53232e19a6f8be7cd55bffc4555feca62b01edf4f38e078f8fd215d4db56cd94ab66c1ac89cf4bb64da5e75405334aaa29d21e51b7ffc648f5852e4fde5041a3d413bcdb91b2a092546cffab74cd99f2d67)))))
(pk 9 32 0x6acc9fe44fbb1f53ca90bffd8178d83339252e5f80aed1652e965a8cef4f99c2b3ca2b061e476940bd042b633fbf3522e44b619503df2bf5de451dc1305f85ea5b2ccf41361a8cce8e28d272967960cc8d44197aee74929fdecbb6fa9273fa9b60d7ee2450732fb288aaa5d462f88e7917ef5e5775d9e63b193bd17461a09f0cc49dcf2bdcb291aa8d7b560549ca67a24fc482ff910f28e7394b880cf85f051dd5130dd9deb2acd834148df9977be9e45f5f5ddc22a3b8b386b91116af82be96853bd76fec93b06f65e80ca6ce9f17d5546519063b2ee2eed132e9b1773b8d13348cb17d5505a217e255e8f911477a1797a8a4ad1476022ef4d8348df999d761e04e84d7ac97be9ff0bcbb9a9b69f2b83f022bba08e652d7a5ae22f847f2db0acf21fb0649cff30da83c79c3977bea7c93978e471cf4750895c7f17c0f05837e79307062c4265e5a7b31aed6693feac722bd5008e760c3bb0fc8e41f8f49398abb9240f7f3feed3e0600aef962a620b634b4bdf55171924bfca983c94f679678c80c1f97e6dbfaf457311f))))
(br 167
(br 161
(pk 6 16 0x1fa8d045be2596ad3e07f3de57e3cf1ac4a0d32f7222afcf3cf2ddd9761e8ec0a4787e077945153125)
(br 87
(pk 9 30 0x2ec05f3913fbcf16d69761901bd9ce857901276ac112fb7a8d7a070c92fa8dfae27b27f561fb3fbfb5da7cc8de9b41fb5ac4042fba22266d343397e5de787bc8a5d762e21c8c49c7707031e668545809ecdab34bf4fea6f2291bcf0bf2e49c2e17d6a7c952f2f42fe5b21eafc8e328f3fb093f790c8447a27137f348cc7a448848f95aab47895e217bf965289e7365dd7957166737c075daf51ebe3f4b669ff88f39d4ebc9bdfe79a671c8f4fa6d59bed9178f42253299c62202673259b62877ccd39e45ef3fd24a77e9f79ebb5a3cff27307ebf0717ede32a31bea7febb6cff6624573133e5ddef010df15eede45e5dc44a326e4482608b9c789fe79bcbe2a09c14172744378ec49882b763aa3f23560a83b645f124bcbb71c55c7aede7f905ade2a9193c92a6e23797c5be57a2255bcf79a374b6c27dbeacb63ca2415a6c9282647ff81decf7a1a8c5ef3cda024a82a22f2b2b65664fde8be2553cff9774e0c5e90eca974ac1649c8307e7fc7965f3ce6a37bc9e050b9cc5e5a493da8d662b5b)
(pk 8 27 0x1e7a7c1cf673196251e7aa8cc495d2749fc655db224d4f98cb3e908a8c865e7b1b7222bb899d2b5d926dbb88709934f2e2fd7954cc56d14b12f9e7f39ee740b5e977f6c6051ffa6fc1cc1bd7fc2f36963cd5d80e1e6485ff1e722bb3d4543f67f4b815065f01c4f3e9249ea7f39e97368e67115749c720c9e0f530ac3cccd8a28a6468cc8a1a7c670acc694be2caf11e43252f0fa7cce69584789252a56c152fb7cf3d5b4e8e94f8a26f9060af3cbe63d90457f889ec1214950563dfa8573299115acc927f1e4558336dfdf137cc8b125322ce36a790638e0dfe4a45249ffcf2bcaf45a68b3fcbe97ab)))
(br 154
(pk 9 27 0x1dca22e3902e7d3bcb4138892567e5505321e661257fd3e088ee32bf39afa3d1c8b6e2757a997b2af1f9a54927b6f8db3dcf69e8a052558aadae557a7cb48a495527405cb7b02388536b153e714fb089f42e778f8e097b1e3c132d2bc2e9f254b4db01aa4932d867e65b4cd57edfab084ce7089ab3d51616f0ebe8f4224532dbe02d9052ccc7ac26bffce887614a34eacfc571c8f448eaf9ebe84422df712013219bcf35ff2481569837bd6c017bd93133e938bda6e22d9f039792b08ade1dc59c24e80b655e37fbb120717f3af6a65ace3c70f1c478c9271c2b27ebd4ac334d4114f1a93ead8a6717a8dceaee533897ff679e2ef566f37cbe519465e159f318c5e48b985ee248afa596f38ff667ec39d46c32ee1fab1ca2d7d1799873a9af4da9f43b0596a2cce591eb12a32ee116f8bda337acaec8b2a95f11cc336f179abd8f7467cc3e2f91)
(br 98
(pk 8 30 0x456718f863baf30f8f5b166137f631ec93a3a82b7c9184969fda5d6520d5e6fb36ce05d52c77016ca541fb78cf2b0ca49569e637d3f35322ccd71b6d4d80a02024c8852b9292a624fd67e15f153671ccd30fbc929720d5b6f07e4ef902e0caafde900804b40e9127e159a86683f0f7a4affedb203e44c4bc6cd246def2809a56492baca19a6a4fc2b07e6725f3c791df0a9b31369be19a39eb2964ce2f3683f0cd2adbe7fcb9925ac8b795b493ff065524818b10c2e9e1f)
(br 182
(pk 6 26 0x1c7ab61f12ee5a3301389958a4f33a8ccb13f38eff51a46fa7f9bd29fed4716f15bd8665e19a714e9ff2ef22faca7cc3b8f83f)
(br 161
(pk 3 2 0x13cbcd97b)
(br 158
(pk 8 32 0xcedf53bbb8bde4fc2b08f49e6db062bbdbfb37c0a2b12df83361254f992aaf64abfb6f3a49f461bd8c8b827dc8a89790330ade434ad650b92ae9e31ec6f597f6f202e9645246f19f8b232e644e7b092bfe24fb2793f34a38a7e45c649127d94b991ff1495c4ade02c192a5e053a9677ab69f3ca0def2d254418f78c5134db063324a28de176c9bee2f22197914951653c446cbd85bc275051bcbd8c4f379ff85ef51afd77)
(pk 9 28 0x2feac7b7b05c21e6ccfd9e6c38be39cbb95ce2d43dfbc8639c5f3319255fb8bf8a37fddcc8888bd5b1ecc864f8e0f7bd8bf56df3e60fd5b6c8bdc49d9738d6956e2e78abee81345a1324e730ac1f9aafc095dc5f088e47a5b2cad960c83218bc9e05e2047b39b0c7a394132d17d67e73d4da518ac255ba65d2b010cd6f3a617f607556c81564f79f7198a22e901b3496692cd264b78bde388b460465cb20a435782259022ee2dc346666ff65195f85fd8be51979bec46f39d67719b5540b5ecda7cfdfec04672f999bf8e62a6d5e444f90c2e48b65d24595f226452759462b2a8df8e45670085fd9fecb34de9f51bcbbba4c46395a8c0e2c8c7a4de1717bfb3b9ac8cbd1999c8be4c20a82649cbb808bc03b20bd3f4b9f1c33fc7749b3656a3c1ff8cb19c5dd2ad96984bde45dd868ffc9d37c172f3a2ef6a3625fd93a49cd57af20356418953d2495)))))))))))
(br 158
(pk 0 0 0x0)
(br 143
(br 154
(br 177
(pk 6 18 0x11db3a9177ab07844fe659fcbbbcf930291f56ef1572606793717c4c53576b83f3b34b49d04f61d)
(br 117
(pk 9 28 0xd5e50e5345e4597137bd121e61cad2dc6f2bddefed12a22794b6bccd8f822ea7119a3c929db5d0c51a0dc4ce6f16ba8344c780cd5de33de8bb0cb5ea641acc09c41f8f5af70c6b3553d64e8d3b38de89e865daf4ea1e3ff919236ebcfe8ede4dece2548355111a81d58a3323d195c79b0ac7d6676d0cb4ef1763f5e28957ef5e806995fee7babdd43be59ee521bc4fbf0ace6d733af63cefc46e559ae3fe46bbb6cb32ed62af546ab1123e7614a309d268f1bbb6af2f2ecbb65a4c6a9547f15197ebb959dadb7903c44bbc395e4ad98b29a6bc59c4d576fec63e29064987d768f2ee92046ee4d926a4f21f5d9648348d0ce239eb8db8f795fbcf45bd46bbd4fe11052ee27d5fa4d92a43bd3cf9d886930f97cf84a99f886e1e1a47ad5947f66ee74c633895e31ef2f286a48ea5e19408f2f114404bb94b38f45873899d16249bde4dc52fde2c98a1e8ec074601bcd984ab694f0cc1e699e4d2a78e95bcf6668db91bdeb3796a1b93d66f2141b87b89abc82de89e03399a8a5bde0ae22249a0c4f03ebd7fc6794af933c978ee5920c8b78ee33c80c2829723f7a75b)
(br 152
(pk 9 31 0x3b46ecd8440b1ef715c836248a36c732ba089121270624a4ec51ac8ddb5594707cf057911b6335f99151dbd9e7d4449bf7bc79eb505913159b7f682af2297991aac3c9a7635658eeedb0dee5a8f28dcd567add82b7e6f3d164fd1d9157a1e5eb14bdc8906bbcf91eab23afc93b8c835d82b08ceb9fca3479a9143cf2f7b9f052ee7bd493ee7b2083e23ad92c8b6113186834dc49e58541318e024501d24e3d9f27965ce98d9b36bda4c6e65850139845863c02bb9c596b44993e1a632782bd8742386371b4f46dad076fd8548a5fc6d57f18a4d4eaedbdd5e64bf822f6f24684c165b7e7bdc7268bb4b0a56352716c3a7a904f9aa6835e9237a29ef3b8c2deb5ec330ebb58c6f8eccdf6cf3ef45b7e19219cfbd97891a55771ea39e79ef68f3d4571a3d978de3a0ede8781e2f055369f0da7cf7b1984fde2a3b7bc8a1115c0c0f32e08221580de7bf9178c8f3dd835eafd660376c375a025dc83f3e8c8f37eb9cc719f2d611c7f4fd3701e585e1e824fd5906417f23b3f456730187da338813f69b0f275b)
(pk 9 37 0x8b78be7c254656f2542b659245722bcf35ab3bcb43ebd519ea2f578f67ded65414938f55dc8371a993c5d9ea3d81e359b2ee19426ac67aac1f1a71de43f1b71d8f6b40f43114f62b1773d6fcbd55e4479ef2eaf76f1bdee0ac8abc5e371e8ca5a67c19f1e7cfa0c4fe4527d77687473079669e418e32361cdb4798547965dc49cfe3ba5403bf0affd99607d5998938137aef62f7a81249d9648c0cb2e66b80967334019cc66f77a6ba0ccd91e957bc5ea3089d53d66b2bb4686f3dc7bcf24bdce387f6f61b9f9c707ebf65c11bda8ce984108b790613637c86f04efe2f3d4f78ac8a418def6417559546378c3d491d5bda2d8c3b5b6c87322c7f2ff3c8ecdaa8741e4fa2823a3d89018ae7dc6bb22a4e637b0c7e7854764fdf93fe4a41c893e59fd1dafce6f27e96ddb071c568ec8af7ee0b3eab0fc55bd8592fc531aaacabb476521d2eee35fbc8299d68c182f9e2f1eb1eed8c7616594874ce3e19c28bf645fa1f686d9f39aed5463a3b228293f1e674a8f6d941cecaf5e81676ed3293))))
(br 151
(pk 6 30 0x3b74caeb348cad998370193550189cfd7331898f5474b815eb6e24a925048f4f7486bb4f9ec3a1aa3658b6072907ec892aaed5b2d7)
(br 174
(pk 9 30 0x65aecfa59375aef6671c774b2b393336d433fa4a9ef27808ddfa39c951123c19537961311cf6bde4a9c4c716c1f95b8f65c98ea862788c4c93521ad6deeab619890def033375b7f1dccf24ee35d9060ac3a5d4d865ed729ba348a2d31ca4930b493b0bb6673df16f75b8f23f5c2b713935fb5cd11c8ee7501b9529228c761c37c8f35b3d8887b193f9063cf6a938ddba3922acab31deb69318ee33a846ae57059f3cc890134504ceab3ab8e81d0f1fa5aa5965ddee49ce623d48d089a91c1f8b7b4abb953a977357b914eee7a297f7b375fa8635bf10cf7ae79e0a06018570f79edd6bc4c6ea3dec2bd5fe6803f7be661ece7c6a4347b5d572f0354844cf22b2cfeab2eef2e3536135019271976e441160aed2bb1284d8a0fd68b64724e19edbd863fb80c9f1d3a92bca26cbd941)
(br 114
(pk 5 18 0x35dfa62ab33e7d46e39d875058a117101193d8aed9)
(br 163
(pk 8 27 0x2b3aa2af8e5ac501afcf3c0556191f6af7c986efe41c4c861a49bd464572d57bc9fc3a49da9060f1b90d1d86dd8b577254b837c1965ee47cecf29516af2763e0fa1874ce033e15e59659fd7b26e21d6a4a927459241e4d2521a5c36993b47bdc9f430e83c6e419782cb55595d96451dc6aea19a32451ee3ad84ff9e2f9dbd89f1ee3d47e782bb294b8c94eeea89a2f7acd76d9ab844388ac6546bb38c4d5116d657694bf9e5580ab61f0516dd94be6aa8b2f99344a96d78b67cf3d55ed3b2763a436ae33cf4fd5c0bb24a0fdd)
(pk 9 30 0xbdf3c3efd24e418ee4fadaab8c47e7d278096afc8f0a02ad9880c0aab55296f27159007563e3d5e7cf95ccf296ae3898061f6e8dc7771838e3561a808dd9f54667bc8798b713f3def1ea9e3b94927e54e54640619018feb9e5e7aa80cf5476164245c428c6190357134781da927719495d06980b3e071d4b91e71c3b570064fa375ae49e7cab3fa7e032add5ca8b48ed4ae77733aa20fdef03bd82b003790e9067b2dadbd53e574151b8dae44c7cbc36dd8123e7d5a460f6eb12cb3386a6439407e49f5a7a9ec7d1d8b25e152e0fa275405f3c7493a2c959d8644999355524e7fcf1b9ae5e111ee323e677b0d63fc82f64c9ee2dd898bcf7e7aa8dc227724e4a80c57450bbf3c0adb8a8b33a9b74b5c61921b74d6bd545e33b5d54b5c6325289bd479fae832acd5ec9392a340643ab57ac4cad81aae4924e1d4b8bc7344dbabf6267c44dac78d41caee39325c675cd7226d46383dc6821121906fe4551b2c00ab6d627e57706a14f521d97b74abe327d0cf2c4ab5da78f85e3a5dd165249c954a028f9559d1d97724e2fd9))))))
(br 115
(br 122
(br 146
(pk 7 19 0x10c218de333a71ad544920a87c6443a322bd83fa18ab5907fe1ef5b04041fcb8b42b91164b59f5d16f25dc2aed3c8d0559cc7e94bf33ff9ac34da866192e1fb7c1aff2548348e267faa2c1925f312e45659f13ffe3cf7b1527f220d158b43f0e8e6df0527fde0d1f66ff48241f3d132d058c93ccef20ff08ceb5)
(br 106
(pk 7 17 0xfdf3c865dad19e2cbb8210fcfd707c560f90d8464ae1d469e7d18cb08148f04d76d2d1527cc37182f9ee6935c94c54d8a3fc105719229a4029f6746715d773fc9f2b8da3facd454dfa513f445ad9f6a12ad5dfbc48bfc48b50a827d733a288cfef8f)
(br 109
(pk 8 27 0xc3595644791dc5f1aff6b87c0ec7eb59b84da58d732a69ae7223fe8db862ded934cb8623ed791826dfa861aad8b3fd0620d2a9583e0402f147df306dff0ac1f9a818ae592d3146a564d20c1fbb007fdfa8b0ac0e795a2baa249218b5e6ec1f9a9cf44def39109cb87cb4e75700a2d980232a567f632d0d47b38577e8b62c7feb96487661f44cf9916b28d25e567fe28d72cb0f66627b8fbfc8bfd44f0c898e9fe7315d7707dfecfe7883868b15)
(pk 9 30 0x2ef5c6da3cc4aba7ef9a15879b66f3d5124b8dae47f9cd9e5779102a69144bb1655a3203592072c8a31ee6edeb0592a4185132406edb57e8d483fe470a22d6bc7b246a1f9a241390183ae320b9b0e5dd8fddbe7e291e6d76c164a9f34d225483674b30aec7fad513441bfe2d4a8b6ed2338c0dd4cd9069e412c905b576c72e17c15236bcaccd9b435a6dfe338f1ac767bbb1a6309ddffc94b29071e7faece66883f31f3c0746644590a05c58f253f9be2bbfff476eb4d249bbb0e9193ce7be6a5641a261ab292ab35343105a9e7c793c5f20b698d51193764a90e2c3c858f670a8a6b4e3b2883b3644ce9cc5ab2cb8d76d47dd9669a4144aa1976626cd1eed55c431f0a96977125af4c83898bb432ce463e965125a9b4bb9652e675059126972257ec8e9e5dacf58b59ccd83f255da595c75dbfcce8ccbf66a4a9b516070a33a44670b7224394726b189e59a19658b16dd91f910a89fadf302188b3f1f76b0f98f199067f5992a2c89b3bca0d5dd2b15c2bef))))
(br 117
(pk 8 33 0x2a0ab78fee993f88778ac8c4fad8df1666d1583056bb91e921f49843ed9bc8fff2eeab98b061f24a4cc482c3ef3c2722afc3efcc86633c736d9b580b83026d907864d2f9a15009261ff262c1874df55c92489b296526afc9a526c924196857fb02cf3c3eb28a25de4c864196924ffce80583aa53711a24c555b0ea5736d40a9693565536a5dc7b244f01619773156d9cff2ec7f143137662d449811f56d1f460fcf802f9e9b4cce98c943a497e9b58a62c324c7c9560cb57ee26b8bba2c692232bb4c58936d835fa466d9f068299c95e464c583612d0f8eeed7fb5d4755c6427ea9934ceb0695accda36f8b335ae73544e31e19a1b8d765d8852331256751a4d8bef)
(br 152
(br 116
(pk 5 13 0x1ef27b57fa3dc6ec067bd640a665a9735ded7ec5)
(pk 9 32 0x191318201c99eced32361b2ce38e31eadacd3e7b19345fede1f1bd1e8a3fdbccc6f7ef9e379c4f71e47998f6d15fa8dfe3da2991030fab679f2b648c5fed482416a1ad3f3d651994dbdfda8cf66bcfc59feccd4bb9fa8ce3afc6525719fc6a6f7f68a6d2689e794445ad93e061f1a27dbff516d727d2207410cd1ca4c64feaa037b7f67cc9a565710facccea5628b378a49a3d3c824b9c9fa066dab66af3c3ee616990e97765b0cfe933528951a7d2e4f599cd917166c3e3901fbc4aa08c3254510db9ba6c7e5a04eaff3693882c9b7a561f30c6d33ef62d7f388588fc33372716145269f556443eaccb57701c7f6457e73cf6a704e31e2b99b33ae3f5c5bd265dce6b3f7861b5411cf5d26a6d4d16076240934fe73c953a9ecc94f38cff30d3ef76f7b3f722599bd653571c58a29587ce26f7ea8dfd99a4f2ee345dc84c3461d771e6a9f646ded73de2880d1d9170cda46fe31bd8d7e2d5533519ceb62a3fe0835a9ae159931e45519777e92e4bcfe44c7f4c8f023547a5c7c3bf9e595264b964d5fd8cf2251082c62a539318eec8f6487c9e177712cb19deb36449a8b1ce6d2e6d39e0a809bde780d7e45ffc362eb))
(br 157
(pk 9 30 0x1346206732293c6d2d7b3d40332bb1bc3f086981c21f2c31c81f34960cdae3e7b590d515f9d5ef6267cdb66c72c3b093d4dc73f43f2679ebba3b16c5f3e66782b7afde4c59b61b587ff3cd13abf33cf6f30dcffc90ccf1d759adea73213d1264442c3afdcfc2b3b99ef262c317f0836cc71f9e6bf9476bf7bd8933cf66d8f93e7216ab6436f5361bf3033c83722d661f9e9e169ed85e7b7bdf7609ccdb8a57e79ec67213a8f73ef7a4726278273d4fe421fc110c7abd8cb893e5917d7e359b0fb0c1f9e78b2d6f3d68347c75c3914722f809098e0940fd448566b867fe7afcdb217959aee8c0d06856f664789f331b59add47bd70698afd7b07e6766dc5ad6b787c0e3961c78e20fc69771ffcf3cf71c8a158c89e06f29b6476037b5f90c10c867ff46392651247a310ee09d58718ea336bcbe407eded727a0a8c8a5dcfdc2bf8f2ec8e212f9e78be5db3905643ebccf985f6d7e892c912566512cd3c6388746f2a3c06c8a9eb19b0a47254b2b3218be2193c0e03416d1b4930ae38f6434d2218fa24b22f98c70e67c71f8b12048f0be8f2099bcf3fa8c6d6c548f11)
(br 97
(pk 9 27 0x3361a5989e2dbb33a08af17f65da48b3910879ba6355dc418cdacb918f30d0d5465272e7f872ed8fc50542bbcf33ddb226d965fac38ce425dd4c28b52d1f86e2492c811912cadb1e73cb55435fdb14f28082ab2ed557f909650ac982a43b32898a47ba80bfb624144b9137e8de7f6bc8ccea5a137e9cc2258737c57087e7ff82b9318642c8b536c3bddb120359861ddf148d910d187c516c8a487de58736c8301152ca97499bc06c1bf4d56602c4b22bbbfb9f0c61a5bc49ec2712799e1d019b50cbb8f18c34b21421aa02c9d989f8a21cb977893c80bb6e21fc89e57999bf10c15cd93c28d3250e9b6624995c2881069689b2f3e5301410fa3fd4d9fd8c54e79c5fe347f432531c325f1461c89690cfec1d1893e2df0563c1c0a8f3e61f4fafc038add96888862d169084267f3cfe530313517fc216f8df0fc8291bfb22989b60315d760ff88df4f12a986b0ce79b6935d9fc9e4531018ca3e32538f0880e0339e289553ecdc999249893e24187cdb7ea6ad1dbbb1103e072208922dc76d23cb4234ced9b7ca4f91776c8a9968d15d7)
(br 177
(pk 6 16 0x60cca2a1fb59bc983979f66cd7a660d4d0cd7f79c5be4f3108ffe6f83f79ed2c573bc9ea60a62ce5935)
(br 186
(pk 5 15 0x618a9bf0f0615afce6c8aec16c55ffce9839738f93067fbdbc98b22bb9ff8a6f8be1f)
(pk 9 34 0x7fb78cd9130d65798ca6d156293cb5ae79ec4963c8e210583f7901823ff9bec8a4aca48bde7337a462f9b5558319c48f9e22ff48b5ac1eb884628e2c995ecf9cf892c19b7365e66708b152f9b495862898b06f79ef5c06c896599ff1062f7bdb0c1fa5621419f71b069193c5b1ecd9f3971c723663fdc5ece2ce5dde4ff971938a15e10f7f7feaa96964f3e5ccef260f893ce39166ccda3c2a12edaea033bd16b29893c1555bcb26f85647834cff05922aab2d17235365a4a5ddecc4616f66ffe3d66f237f9ee33369e7fcba8d8b5b07badaab79347be7415e0d764f29b38be9fed02bf3c16ed01b0b2c535debf94bb222b98a3b3cf4a331f0b665b093c1f98b0c5776b7acfc8f2293d9b6297731537bcdf15c160ff5ced31ce34137c160ff89c70568cd7f23d90b6cc19fe1560c9a21fd769f359b087d7edc63aa7b888f152f85baef3dda1fc5054424f5db6c958c63de5c6994dfe21c8862bd8bede3379e1f51afda564fada181b5ecb4cb156f6b8f7164d60c5f5e6958f6ce0ae6d8a15e5c94731f798f106425dcc86f23eb88416ed23cc97719914c8ff98a2738857082a065d93fcf56c83bf))))))))
(br 103
(br 121
(pk 9 32 0x4e352c98af37b33b36bf27a4dbde41f82c72bd38e6eb360f27a56bd07ef271c17e7acc0649cfb8c770895c48d651a1103346bd9864c0d7b4fc378d6b98dc77491a133db448335c6545b89ef8cab8192751246539345bf6f424639610598b5c77ab929ae069322d37ea8d3ee3b30de47a44f635ba5332a4c3caf67ff0b4120f6e8449e677b127ff57ed37526df298bdfd3769c994e4d99c048371883a30d0ae9e19d165af24fc8379e1af58f08c4cdd53185bb4c91bd80d2b5e8d3194e26bf6293d0c3cf59717b5953ea3011c80c226720c86b303532af671c1f928459b6ed32782281a3c6aa253b305b0d468ed7e3787e1f4ce95b749e1e51be616a9b7b3e82dc42b3e66361cc497c8df135ee3f2cc2bb54f9647cd71ef2ca78cdfe734acd57e33cb533a71c9124181b6d64d81c999cc7e5ed3350adfa5aaba4d2a254a244e7cbd44e3c09f46f031a63ff2af5449ef3c1f81a068ec66f3ce69144cea4efe08de8a71c71c5632bf51e1e35c3c0483a329a4d8898fcabc46527a8c64ad012c86acb9187d5707b091d860305957a37191ed76155d860b79e6b049e345a22677b15)
(br 106
(pk 0 0 0x0)
(br 113
(pk 9 26 0x12a1e6749a6aff07c2a2b0d02ff599661e59432d20cce0a8672cb2462b47cce9348f76310543ff79af7a35019308eb2accce8c73520ccebb156f04a810f279bcb241a4dfe4d7cc02c627607acc913502bd1a939f35a4cd6a82a19dac681557bcb722dd2f4bdc8b7447e44693fae71a19fec8dd9912ae371f8d47c64a7837de6ec4cb32279b5e8374b257163253c4ff799bab8c977b064d1c686f3d8c8f357bc74d6f99aeabb5d517edeff3cf91819ae43289130c935d7064c439f152edef5bc4155e8ff5d965e45722f7b1f82b132d111ba343ff756473bc98b5d68b534ff021cfc4430e8c7f367c1fbccbd0db31d49d8d0efbcf3c9e2446b5acdf3087ae1b54d71ba371fb793e6f1c63ac8d0c6964d7aa4a874f98565a2a2d2ca799d8facc2a6fb516679e3a3e4a86bc9bdfe7a969ac562663f1121)
(br 146
(pk 8 26 0x664a9ea6899d7949b0faa30386b5abc6a9f1abf5881e4d891acdb678312b3b312d6ce37cf3fff741d594d679fbaf20fda80a7667073f9f3e1a3e0faccb3ff48815965dd09fcf2d24ecd2b7e906150d16f1e30543a930ffbc5e8541f81d7e7a9bef2d415d6a883fc69e63f79ede0e455a5935c4df7cd59435511ce076cab30385452f360ad51bfdee305b55339a26ff3dead71bf1f996777fd313e1fa9a3b4ac8ac37bd7e626add2d11)
(br 154
(pk 8 20 0x45dd8d5e45fb7dda56a3006873b0247aee354eca235ddc99faea6bfbd3e5dd303eb1dc865d9aff8eb3b24d2a7fd5c0fe3def1acf94d770cc3e43419fedf5e6b94c7ef4af23c7d9c735f848c3e9379ea639ddb6d94d3f2ceae0555ef6a752553ca61912de4f29fb07f5aae71a683b4e3d2633b5c1f80c9a48ef35eaaf3e13d0fc82c6f6bc4c7ef779144b406333c8acd7c551b2cabb54ac7973f797711)
(pk 9 34 0x19bc8e596c2b3291e681d892d13eba25760cf3e9b5d8fc8ad62efcf02abb8cde10c43e2b360c15fcf76d1e2d9bc0ef2d698c52a71e327e24ef4b54f74715ddecfff89fe2ce3fef714488751d9882bf12451d81d897684ac9b137d576a76cc72f4eee321a3cbd47eb99e560082bd39337d576ae347aa99d3ebb8af359309b4784e0fe8c2cd5e3a27d3680906dd66c9a0fd26de5ada96648a3b07e31daf4dc6ab8f8ea198347eec025126b06ed90695aa22b856bd2ee246343359c02674acc35e5dc51315077edae0753e3e6a1f8636aaf2ee911afe7b8e07e0143070675efd7449a5dc069592ab4cd9ada968a239d5126a574c8edafbb3b0e39de28075fef2ec1ff3c0379977530ae8ff207e0e47e7999c1f71d513cfbc73b5e0feb039770af26c1f9bf26dd2546ade9e6eb8dc4e66253d711))))))
(br 105
(pk 7 34 0x438988992a6757e821162a7ffd134fff9def3d8a95bde1d19199ceaecd99c1241aeca61e4ba98764c937fb52c934177cd8a844865f24d5b17c8347aed5e97254f61d6f94c5f5212b3ffb54020e388aeb35c89a7c69093f8fd9108676dd)
(br 106
(pk 5 16 0xe74596496f465350abcfd70f8ae5dcd432c7b093c6834c97b26716fb75c6fd)
(br 121
(pk 6 15 0x3b8abfdda32f3c3ec7eab8a653156f0a95e73c993e36a9263e48d0c9233aefd7182d860f)
(pk 9 33 0x2127b3ea1d82493b2c0e9d9913137f9b14b39a564f5eaec19c4ce72fdc712753c4d7098aa8c31d1f2e0b25c948a5dd655099252b27a8c160671f29acbb93d910f9f18f6af78c9dd18a52152f93d1edd9361bc8f1510b75f8ef2a13d7c625d4b1f83c8a68855ee6d4a923246420ae451666e089f2f92a6d9cc3c9f03794f9b06dd4327ff4826a074ed7784214d53375914783e42150fd9f32ae01c88f3f8c99911f3226f97257bc9e068add9e7ee82a22010890eb879f3e215f84e1fed353e63b7918f4ac9ef7843ba1552599672679e4201152508806c24add6fa543a109bc3e7bb26c2521a640792ae8af5164a2feb9bcd4c4114d6179ec18e22aa4ce0229ed1088b9f0127c981ed72549b3bcdaa3268099c9e1112b77fa7160cdf27c84ce4f01b30c867f5af7493a71335c11c897713226db61d7af3cb2ed0f859354afcf213cfdd01c0a5c034cf9a1d50ed52828f03824f9b5dfa1b542237ffcdd8b19b8c6f92a4d2cbb6ec921bef9af359cb8d7da977e81d5704b5e4caace9d9fe44c7390a5c929dcfa980a0c719f519068f3560c42625dd3af)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3.result
