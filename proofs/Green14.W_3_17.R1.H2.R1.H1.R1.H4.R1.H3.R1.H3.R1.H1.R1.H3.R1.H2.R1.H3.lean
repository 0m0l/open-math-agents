import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3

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

private def cellTable : Nat := 0x4002fa000fe7a9e9800479e879e0016b000428006c4003aa00029000258000ac0001200017001133baee400454edbb4779d93beec40045a00224759d53aeea1e074cf0ba4789d13c6e81e473cf2b9c799cd8005b400304e5b95000498006fc000e0e3b8c721c5392e24003020015e709c1386e01cc6fe001d10002637ade40035cddb75000c4372dc40025cdbb6d0006d800274001ecd9b646d1b136ad840015e0006d000338006ec00038d5b5500102352d41ac69cd6b4d0004534ad21ae68e001630005e8006e4000d0cfb3c6819d342ce1a266cd7b346f99980048c00152001126599532eca4002b2001d70001c322c84000dcc7b1d000da31ac64002dcc5b1464989326c440018e000870001e800844003d4c1b050002f302c04003f0bfafc6117d30abe400354bdaf4619798003ec00234bbaec5e17530eba4001be00197000e62e2b84001320014c5b96d2deb61725ae0013f000ce2d2b4400352001ed000138007bc004460020a589612c6b016457e001ff000022baae15e56e001c6569592caac4003a600044559552aeaa16654e00146549512cea816a53cb9a9c6614d8002d4000ea001db00100292a44003e2002290010328aa2400018a1a85000ef282a01464fca3a7c5293d2969e4002949da75000a48005e9384dc9ca6d0005880017400396001e7000fd80007c0006e000130000325a9612e4ac97a55001012529413049c98a4d000f124a9213248c99a444d1218005692047e000bf0003e8002411c46c8ea344791926a8c400192000e8459158002cc00342000630000a8000fc0004087a1c4410d222864003b085a15000322128411241c89a0c451058003c40017481a050006e800669003fe001383f8fd2027e1043ec8b9f5000e08001fc000d6001fd001061ea7a0f63cc7b9e43e0f1800650f03be00185000cf8002e0ec3ac769d43b8e9800284001a0739cd0004080012400058719c5000d61c2700e437e001a4378dd1ca6e0e836e00153000511b26c4002ac6b9ad000bc800278d434e000d5000ee8007a0d033e00072338cd1a2660d232e000a700075192640ca31c6a98c368c51f26214c30e000a5000771826040032600079000d917a5e0be2ec5f97500061800314000620020f000088000bc00436000ec2c8b1166580b42bc5a95c2d8ad800118ac2ae000402a8a980073c003845394c2a0a58001440011051944290a116e500b827c5c93d000738005fc002b84d934270998002dc0012e000ac2589512e4a09824c4e925000bb8006f4000b2001f30002711a464000660021c228891164408e21e001c82188511e42400118419042408180062c002743f8fd000c30fa3e0801ee0018d000d30f23c4001983b8ed000690ea3a40036e001e01c871800420701be001a30009b0da3606e1ae000c01a8690e63407a19c488cd000678003286418e0009b000a10c230400266001681785d0be2e06216e001750002b800064000842b8ac1605580082400048298a5000720a22805413e001701384d0b22640031e0016012849096244002ca000f2118458004384410c23884168418005cc0006a0005b0010a07a1e03e0ee001c40e8398001d8380de001900d83507e1a40029e0019900041062184000a81785d0005505a160320ac1985500047800184000a6002130000004a12400044118450010c0421040042e0003a0781d03e0e4003ee00220068190360c02605c1382c0a0158002501404e001660481180042c001f00781d0003d800794003e805814030098003880801c0680c040050520204000c3280430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40031000100000000000000000000000000000000, 0x4048404e44400000000000000000000000000000) ∧
    ClosedState 279 (0x31000100000000000000000000000000000000, 0x44048404e44000000000000000000000000000000) :=
⟨(br 114
(br 133
(br 135
(br 151
(pk 9 26 0x33efc553e2b86e5fed40b8b33e62b5d89aabf7855f7a1558a36b9aa5d65af43746a6a7d1962d7ea75af9d68a67b7cc97264af48ac9b9cc50e24d2b37c3751d0abb917956e3916af2d567b2d2f318f196cf18b6a46f39cdd3a8c49bca6fa3c375ea8a58abe73d2678e63c9d1ba7ecc29c37c959962af9fe9a7279eaaa23679cbfe8d62d96b322da72ef5749959d6e971398b0c56491d756baf456acb7bb12dcae0de7439dd49cc57ed96310dd7ad5dd457464eadefc473259e9fab09c8e7989e23648cac597bd33ab7722318f0a91b588f549a276f7265f882babe8c829f31af4bafd7ecf7a368662a742baf40d6338e89e6b4182a75fb75f26f865ffc78b1112eaf6acafd483d3fe65d984ee92eb286e9391c78a1c1ee7653cf1437cfb32cae2c6fdc8b1319be8b3398c21a3cc9bd0dcbb3e6f845529d2a235270dd971ea9143afdab5e25d7f93e2b98c226f86ebd62d9c165c18e4bf6978ae9591dff67d81a72978ae19aac03e28e46e651ce5ae9abcf8e717ae84b71cffe0860575ba6320e7c72f79e6f4b37ee2efcce7bf24bd55017fee94ff12f65e7fd8b7e993f32cc8e916ab3ffc46e6486fe5bb)
(br 166
(br 120
(pk 7 22 0x715f97e6bcf50cca631439bebd71425b4fb938cb97f8e58806b9bb1e1ca14f95ce3c6ce75a22bffefd76d9e9f29c7de218f52ad6c434431e946da20c85cafb328367f9668e46e20f7b6db3a232111dca8167b7)
(br 111
(pk 7 22 0x109512a318c858739de97be50c7a47fb33ff3e4cdabdf88c04bd5fec9fe3169d153fc957e27a15f8affc8e93b65db3ef3fefe97c4753a8d35454fba6e83d37c4747f2aed2538455e7fa69efa218f1b68150d3964cca735fd5779493cfa0f1630eba724bf236db7)
(pk 9 27 0x17e5467dfcb8ffc6c92e13937c574ad92849f62d1cc75f93a873ec972d4e282b7bff38b370978dd5d20ab8a448422daa1baba6f5e59e72624fa32ddc4b86fd36dff230c50a6666e73d396cc94eafd8ba24cc7f250d4b802fa632781a11da2ea2b9c5c92bb69d14ec65110c736657c8f16b7ba712e834c39fc1bc455d7fe0579e21b74e8ff11dd9f12b6ba6a7dcae47311a1750569f15d39ffa04075159768a62e881aba620d51f24b6ca0e4367c31bc757594f69e3505443239bfc4ff28fe81a62998673ea702ae9d539cc1589339bb21b3d0e91e3cc318f3c5a0447ea4560c592bf2ddc25c26a10d1ff305f4e98540a1d22be917b93e516a50d08632b5b9c59393a357c5adee91f2e63a4329c8b64a8a31f48c73e18f18c68cfd4b9164fb25a7a56b731a6697515e537c5add23a11fae7d8851e4f1cc8fc585abcada9ad0ecfb3fd5ee9314f9c54e18b7d45b32d89f9d22b502874c20ad2b61d3316ab362c7be3c01425d653c5716891e3c572459751b8b69be84bbd5d2539e2db8cae6e27b4f4f8874ea29f4b7ff35d34e5ff751ff573eb691a865bbd8d)))
(br 171
(br 110
(pk 8 27 0x210d243f120dd1ef0d4d143a3d7a39732fff455b53cea9ac4f18cbbfa7297db5357a1be7ff8cabfe307ad5a92fd6c72ce9d2da3f71aa51e5fb5dd81bd47ebb62f962e354a3dd48ad5f053596d1b5db6837f616f3aa9aada9ca438aabe57b6f171ba9ab1e31a3d6d569dd919ce5569a90e8edabfe73b701d7eaadfb4d35a7ac9b8cc446b65face27b8abe9798ffe05fffbadd22b26ec39ffe44e618cd18de51d5e7fd2a758a5fd1)
(br 200
(pk 7 32 0x8df2ce5b6c92b3cd675198d61589e07a1d5f6d0e3598a5266c5d56da5ffdffb260dbf6675e881a19e72c8fe7c9b984bd3b1066ca938474cfff3fff33ff3e676527cec40d27a38cae635cbdc6e9)
(br 190
(pk 9 26 0x6720abecf65a35fbba358a78fc14bf0d6597b9cbac57205da01176375e02e7d3c01ea1a8021bdb3f41ada4157cbc008f5747215947e8691a0763f1996efd560a8d38d797ac539b2cbdce0126bc5ba1ca9e560500f53f507e35659cd94ea0b0e95e0a71ba8eda239d42df6069940dbaea5d17ce6fdf6c23c1e53a8176d049aed9ca075c4826c40a2f8c50d750afe60d4cf1b0a236cbec4f63db64c65978146632b62cb7ec47e97e88eeac9aadfb7e8051e6d6029059c02af1efbb1b150eb6d2f3373f98aeda56056553e430077b79d29f33624720ce5b28f6789e64ee99e3cdfaa04eda9dfb39bf82f8081a15aac0de9326e198e68ca14012343506d97e82b9e60c57f2c574151fa686eab64c4708693ec15b499a801e1b9c15ac074b6fd8a814d1a9cb26fdbf42fe43f2057ed740acacb6d2561)
(pk 9 34 0x23552456cfc8b5a56e15a83cd47243743f68761dc52b7e8814799b129c9b800850aa86693318502bdeab1ef9388af881b4167a3b266d7b6fd9a9db64c3335881aae29318e376a4aab62a4e05edaab88d35d9678667eee8a8ae49ee1001f8ddc55e650d0671e64dcd8f0ce4478a64cd3511cfb0780acb5f1cabce563693373e3b93578616564ce2df88e23de755c4787fc30f7a3f51efa22fd94e2ea8ca8b0ca8e42af0f7898720447b73624ddb5c8609a0097a2fb3cca18ae0f0dd1cc272a8bf66a4aedb22b3b72711f89b1e188f6e19bf4d6205cc1b872f2ab2dc1e395ef194ab6df0daaea2aa2075fb7ee586ae48ab0e1b9cae2074e2a3bf70e93a5fb862ae2bc754e7f2dfb69a875d4337e9ac40a0f649b17ee7c5d65bc5e1baaf4e19021bafb362757322c353df3efd0d7f68f71bb19ff7d201e650ace1cf52f))))
(pk 9 33 0xffa3c1439bedad3fed2eea95a4ebb70c93f94c5156a90b3a7ef49f1ac373f657a52b217559b8662a4eb620fe9126cf433fe5b311c9ad276d59c825b539c507fec85ab1b479bf7a7dc372245624c62f99374ee48979e98a2a9f6732192631e30c879ce5928da86f2f4a7d3ae347067f28ec6f40ef4a56c72d89359bc91d75db4ee58c97ec627cffe50ebe556b91a146b4765de8a7e31f3ce836baeddb3ce47ed8ace0db64ff6782b43aafb2dfa49e5629ffee4453cf976c9394717c05da9cce966115acfa48767ff6cb76d07bca9591dff18a8649869fa4e828a92bcc7abdc6438b38c8454224d552c594978e7ff6ea23527aaf866979e59ffeba714ceca7fc2b1af3c37143cfcb3f5ca23b5c1d33d126fec2379ec07ef0a752eb306bc9a82b39485ae9ebf6cfb5eb38502977fe7e9c7b2bb9dc52fbb0bbf2fda698a1a4aba19a860acf32d9cb103a715d26b4733f952fda9b2068535817a98a422aa964dc4cafdc58330337e90c1ec586994ce99837fe62d334734efd67bb2f789384cb5279435e19ade17923d0c9dcb31d373c4267a4e6503abb7106e5dd26d11671e644df514ccc63710a0d3b3e31beb9bf))))
(br 125
(br 190
(pk 7 27 0x3a8dd3e832691eecd7d41ad569d336aee37eb72c84e649533e3ee95f4267aa8fa335e974de0202cd06f6e37a12084e9f319639c13909b1653c8e728372ad3ba57637e4a66ab5e8ed9dfcafda2ad091e2710cfb390422595bafcbfbb1bd555e0ad96dc5813bf86ef08291f7ec92c80b7f765db24fe01cfae3ac7a7d56bb5bb257a4157afd332aa5)
(pk 9 33 0x1926b8ed3ae4b7fb1662999d44a63c5a571eba9d4f8344e99827c757a8bf8969d6ab29e10cc6d765a7c779e18be827ce07f8f25b898891bd61d96958ec4e9f41e99a74fadf24e43b576e1954ceb2316d6371fd92eaa298d44df4ac47576648dd5ec7673dede343b7db8d613addc89f4761db7b8632566273eeb8504e4d09e74c6af3ea5e550562c9533675baedb4b2c74723cdb9e28acd33395c36bc79885829c4fc41261eb3cfbc40d6f1de490acd6efdb6a06a382718cbc8267a54acdf6763baf4857deb869591c1afe0b4e86e0bc6bf0d70d357cb92551db6b8bf637f22c39aa1664b9105ba8c76a9580d427d20bab6b2186ef2a57c31fb437ecb2fecc5ebfc788565c606d138d1f2f32544867c7f6d5ee2c7f6ba0fc6db37f96755c35874159be3b3eba58e597538acebf2120fc391c1ae764f947fc597e4ad73fb691d8b519f10b64b3198ed8b479fe7d088431b747f0b067b5d2622ff3d8ed562cb137b3928c544872cdbc6272a2fe7ab708739a93d1ab18ff0118b2c9dfdaadc43762c58dd2bd28315d70f2566e2da677f27a147f0b5da5e6dc599eb3ae8b))
(br 120
(br 205
(pk 8 34 0x5d9bcb77f9be3b31d62af81a6f592ef1670d54bbe205dd394fe2a7fcff0dd433fe47daafdd58b31ad8df7fdaad5dd476e2ba732c9bc0b3524cbff28fe6f1adfeca5f98f9c4e5f97e37a2da1dd74b75555abe612bfae6bf104fb455015f907fec0be02c6841395743189aec6795900b881a940d2c8aaa9437204f9e74f2fdc59fa72a1bcfecca4fa75fb7e965b5764dca7a21bb596d7eea59058ae635792b57238d41b6b831fd23807fff6466f3a05db98bb855f3ff9ef0804b77293827a186b567fff62d9ae857e1bbc2cf57d56ea1a4eaad430686eb76533a77a5c6ea3)
(br 195
(pk 9 29 0x3ea33fc370be2dacf3a3d1b3f75de53f7886aed949d5eb11673a30dd45666a80ea3965c346e7b1c221a3f51b08466f2147bab5d1b75e530844047de016bfec3f42f98dae5946a3743779566117157e2c312101eaf59845c300b1de515d1ee330bab8a8a51fe0b23ab548d71e56ffe86b4f57d2739bf67ef1635517554bf88cba9f6ce2d7a1bb8aadd51e7f63b8cff550fe47527fa56bf57ccefa3267f83739f57f7556d79d7e8ae8c49aad66c5afcde42fda4e2daaa3c948ef28fbc402a92ed799dfe61639fcbb3ad606aa494ff36283ca761cedcf8ffdd256b01a8c87867fe3c6b731d9af6d84998b8cea9fa220f86167ffca1aa747d6b63bf5444e556531c2710a5da01b9f74479c13c186ea27f46b658e6108c349573feb9faafab0c26bb40d70ce6fd387d6365554bf62371a3c078c4373989ebf379559ecb43)
(pk 9 28 0x75232139a562b98b6f0d7866fb8c7fbf46ef2a3cfd7f286c237c3b13d984981b8b2dd4849fec7e8d41589d81287c306b294308b5c0eaade5066f8ed751e6cdeacce6fdb1613952858703595cba44193de10b213a7d9fae3b64c6a6f0d7ed8b20dfb5f86e46d7678d6ca13f91bdc8631186c1d786f05abecf005ac87a98c47446d711d13a3c7d5535e3413b923d6d5646e2c62f160752d5611785315a8113cfad6631aacdfb3906c8e7fbb6cff37402d8ce427837852976831fab2bd5796c6a25f6cf2aa46c3601465dbfd9e2c476947fa1af165b8d4c5655ba23211882d5e69f6a95836cf74b3706e2217f8b2da3322830687bd0ac4b27d3f5bd667fba4222700edd64dc84b4618bbac8b9191cf0895416bb13fd7bfb164373190bf98b2d89ee95fb86bb25a0c0d89e645e16aebf4cd1b75e59eb3089c9fd28471381bfaf27ef16a29cdedf3ffc8dadb11bfe6a3913827a3b47f3292c0eaa556ff8d476af08dfd6ea932a3cffadc863477c31bdfe1b9ac09d1b5c8fc346f7fa8a3b0dc8d5b55dd10627722da3dc61109d5242cf37aad272795673b46ffd80e83447ae93aa4ff79556737e50c837f4a3fe2f89db08e358bba7f256d9d)))
(br 115
(pk 8 24 0xa77951a9fa23b71210866c1baa1d3fd6e270af6c31714ab258279d2741b49cab264ef6c2a8b7935066a214462b1b2dff62311f3d234ade566ea430671fd9fb39237bc93a2fa4fda75431a789c6ad74f9525bc245c1e09c624ebf6c9964e4d738eb1e46d0adf8619c83ef5c57645a7ce5e40d98a30aa5627275fe6ae911db855663197a38272357d9e3513c358364c42e2bb25b5d5227bf6e1f6c8347309fed93eaaccefe2105b31b28c951ec930aace447fb598fd9dd0f902c8d4bd49a732fff9d45971720acf8b)
(br 119
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 110
(br 185
(pk 7 19 0x1aa5a9fcb7d762de91ed74ab813ebbb7798e4ffebbb6317f4546e5d9f1d8c504f5e7296259fc0d628ede2a7c559b81a462a94d9021bf86f74c5731af7b7e1ca75be361c92dd6b1c8356dfec25ba4f096bd7627afea4af6b85)
(br 181
(pk 8 39 0xf7a666b90896790d42c0a369e6ede77c75fb3cec8f7cc56212ad5052eb94bd762ab5ea3cbb63184042798c8232f9394aaf1280427aeee884ed1e7334ce38eaec5164a66fafff465c3d45b4cdd55ed75e8dde55bacc10dd34e7eb239c42ca2abdff82ac69d55a3697a38cb76210b9628967ff3a0f0bebd0ddccbb115d711aed168f7956ede7febe08e99ca92abe13add1c193f8ea951)
(br 183
(pk 7 25 0xb2256de6bbf828df35a7a75aa7feceeabd452db4e5b1dc222a32287fe2cd48ecdf43c75e5605454eb55679cf2477a34e8c8516e3072a9f3847fae6e23f2233557846ec6f21b71b11e51c7eaf238a7599872606dbb14b3c751)
(br 161
(pk 5 17 0x1fdd56e27b9122ce5b29f37dc6ce0c881e8d1efda0c2aed778a855f5d88f1d44c5)
(br 189
(pk 6 26 0x33897cc5056567fdccc5429d5dadf383d7f0af533d4937460aa38f23c543d18a741b6bb1418473aac5723855be72b75ea157cbd7f5d8d7d48fa2847ff9b1628e516dea2c7)
(br 164
(pk 5 18 0x3ae7fd54a333ec928430f457259cb54de99955455b9be83)
(pk 9 28 0x35faed89cd8a75b57ec148eaf955524108a6a17500abc0c485bc3fd9b15a7abe3c8b69c8ece673de23aa2ea95432ae3f89d0a66a2b55a723b7c09cdad9c7eca79b157ca7257f347d8aecfb3948e548f5b23ea4959bc62d569ef44abdebff1be8fa237dbb8c1e2aa509524257392c3199894aeaf33dbffdd4256250db31aa508efff2a805c623ae60396ea115578f5ab55d898c477fe016f100fc5552837e98a4757ce631e9c9b8ae85e288eea863629bcd9ce9993761c856e3bde854e73f9acc86a050fc54aa1d1caa1d1ffcc8fd6d9f639f8a252ba13cf5ffadd942a5a70f48fca88e9e6662147f2bce2af8a6f194ae55de92fdbffcfeea9d12f55ef0316286aeabe34e40dd957cc29792f96ff4d9212a0685236acc7ff33d48b73fa118d9fca755ed957d57aa7ea5e9d11d5e98ae67fdbdfb458ab3fb0e9b642ba2de9d5f6c8c55229d162ba666f5b92c31457053089e836ca3a3ed0fcf16ec45bafadc96958a8f5d7fe736af2212d34644951a95c7e7ee5f549e56d7a20dfca88d0d61c02af13c958bff5b8fe31d769e3d4518f289f1c216b1544592fae8ffdb69dfa76d4f9c54f175c97906567ec1abd330abceaffce32aa6e78a9591dcc47b77546c7519f)))))))
(pk 9 34 0x83036e98afd9ac2c4341b5f6075fb3b682c98d4c8abc13c1a564d66e7edac67b3732a349e7dbba16fb6075769991ef40d6280e8363501d6513dab8077b63697485f1a89ebb41e024b1973cc6dc1907fbf39d2f1ab9ccdc27753cdd6ae4141b3c33559852f35a6f8467f95586aca97866168daee2af9cffc2b9763daa53b8647f11daed3e09c9acaca1a6bff8da5ae9dba09f39c67ce1b386c50f553521cbb2b35739ffd3c69c49e5d93a314eff8c4ff86f48271c3ebffc919dc3ff90a4f7a2335b559d431aa4ee1a74e476bd0ce1a8c4f6bf97bc714366578cbc3ab3a8ffa309d92b35ef1021deaee71da66b623066e19e73b251fffc8fd6d27cf04e2d8331eb4e2870373d3339b863b59e70cbff33dd46697b58ffb251ba8597b434eaace5165d3c8694eda836bd0cff61d7ff1f45234eae2e97ed9c3447eab18ed927fd9dda51aea317ed3a67d7d6d2711d0c97d0886cd56549594319d481a10ba57a9e8a9d2b61aafabccf340d19b8baa3c5a9cacd92fd92ffec5234ce799bff552af8dfc3d8819833077e6fd94ec3b8633d63e576bd00a664116daf397b06799a787a82d1aad66e2afb5ffe737ea2c7))))))))
(br 161
(br 115
(br 172
(pk 7 23 0x9ffe4738a4afdb16ce7fc5e47af7caa5b27d6597a8cff856d4bdea11a39e6ebcaf670d8b09d166762cff89c8e715370ce1f5119b570ffe54f57b1bef4bb9338a6e50c95f65f0e7ff78a83d52babd753d81835c5bfe0d86633c5e2702e3cd3bdb26d92eb160601b65ffbd02fec486e1f5036cf3dbecb8715fb97c7)
(br 117
(pk 6 22 0x16d9ed5ae1bab88aa4e2b5d455c368705ffd9b927c9a758b3fe163cd88df34478bebc4ddc65d8e2f63eec2a83d525363bffd241cf8a9313dd1)
(br 177
(pk 8 22 0x4d00f9390417f171fec8667de18b09b38b0a717eea744e4d12fff8724e13aeb93fe9d6ce59e6e8ac7fe3f0a7fd2fa8ba92fdd7b0c431d9a182f86693e4cba3fe2c8272866a05d42c33f171f9055e615b64fb05154bead49d87e446cbab2d5ea93ef4e94e277221b1c54e7fdbc62eacbe917b2729db53950c8cd3cd5a8739547446ffeb4e6794157a8b1f8670d371c7ab6ae97ece526eba7bbb)
(pk 9 29 0x5eeaf2ad5492c6235256762c9f5504e0ccc53e97caa4b92f9d80ae5fce15e3f398ab6a33c28aa7cf672cf8bff841fff0cad4bfff26e45bc562dede509d1f9cd4374a68ec63d41073b5ca7ff2e9cfaabe67e2d438d823bdffc62fdb2d3aa3ae91ecae9f3def14473b399c8b863157dfb64c8aca99d05430d819ffcf7b8b5d8711d09d1fbc518863d2252a5515fcdcfd866a1a75d2f28f62762ce4e62bd48ea27bd42362c5a5f70de6f8e71bb2f58baf6c8e3e1af4f7b552f9ca45ba52f710ccaa175433549c14a67bc8b18b168e4dd0e10cdd3d44dab57cd3d281496d38ae53baaf33b95b633d2fdd57adb64ce716784944b25ed9caeec8e1b082b1d9c8cdcc2a61afece667c5f931655b16e9cf9785550247e19ef1db160f3713e82de91b41201f90ff8646fe633ffa304ec5b65359379b94e48624c3d57d1))))
(br 125
(pk 7 28 0x71ba267d57f776e4a035eaf3143bc52ee9c622a42216d4474574ccf78f7dd9f5eda7636ce66f88e8445721143afedcbf2a74a53a81e796ebbd722c2f1beb424f1c23b867befc6e0df39d56eaa5d85fc64d6741479d46a139ca6f22dc6415fd1)
(br 85
(pk 5 24 0x162eaf697fe8a9284e62866fa055fe7954e4cbc75132c6e317ed3482af47b16e321)
(pk 9 37 0x33dd15f0ed2f955474c60bbf5e80e9554bea3527189763ce556d385de7ceaba51e3b548aed39ef394bc3329af7fe93a5f15715585d191620df404bbc6fd8e9479c35a29ac7214afd1548d042f38c373a8d55bdd2386e6fb789e8354ab53ee303315fb5f9fabf6ca5e97c83ff9160a2f00908039f57d10ffc6ffaa485d48c5c29c03ff4106e411885c856e01c702fffce19cd27db3657e97cd6416055f13c0f0b8c8d581a6f722f00bf67b41997fea27f05ee92abfce2caf71add7eea42ad0dde179679bc7fce179f6861ecba15fd26ec86156319686bb14624faa34de6fb6a75bf27c5e5f89c47e13adc63bf4ef533722d52f39e37c788d088e882f7ed06afb906b9ebb23ce0bf1c7d7f10fc4e65af11a45897db6ba0dc4551b7ec1a2f055dbea95dd93a96f757e8f51214a3f45e2aba13d58ca13f18611affd434eaad1b0692b88aae806a3eafaaa232ab6454df7188ebc8b37863d2e28f212876f7a0add5d91a3c857ac754b8c8b30aadfb49caa02062439d5e1ab1a3507e4c2fda74cad7753cd7c53c08275b9efe33b6656f28869c9edc494022abb8bcb))))
(br 119
(br 115
(pk 7 23 0x1beea368d086233529a5c7b6f37c49852502f94475a1ab902bcb433860e979430f66b92394de227598c950cd50782b4f5969f394bc971ce20765b5c7612b36392af4df70de54b8c7a4734b93b0792c7bba83257970c24ba724af2daba5434ad2f2744e128d8f6e02e4d1)
(br 127
(pk 8 22 0x12f0e827aaef292c631ff63d703a8a224ecd0a72ec8bb66579288aaf363558e4bd856fc0e051b8b15b33c37e90f792162c5f7dd32463679ffd71176c639b32267cd0468a653ef798d33c9b2e1592ea24bdd9e83788991749accabfe223af376214f3d6ef20b3f4bf09dac165f8dd6ea375db0ab7aec72c9d3cffef405cbaa9ff4e83d139bcaa979940eedbc96dfc2dc5c622b2e070c6892eb7c7796bd7c5376cca0d37856ed45c301)
(br 106
(pk 8 27 0xba5d678f6ba555e823b22a6f47327f4d4ba7b59b672193d15544d624933256e277481abacf3f5eccf523d8886e37c933783b460ee931289189ec767394237b41a8ba56e0e552e894a7eb3cfeb36384e64890dce2aaa26498ba7ca3581413dd37bc8c40e4aafbf4d5943192a7aa95eaec5c4022a889cb3d5f036cf09cca19dc2aae25e4166bbfe189eced5cd89c9fd7aad54a8acce19c3465db30739b1c71bb7e23bb468cade7e84f6e237744823e1e396dd55409e1a8d8bebd0961d768d31844c2ed9cdd6e31e938a8a37ca5f9c5915d1b975d44f7146d76c3893309d51d66f2aa5db41b3a8876cdc73ab9fade568dc95ec6176c785f79af9cb)
(br 91
(pk 6 22 0x59996e8925bb6b15b38cace4b3505adb0a10d5f06e06099b638244e0de892ee923315e804b60ad1a11)
(br 157
(pk 6 27 0xba941a1987aa29be1bb5a0c2f598480c1449ffc0a9deda346b111ac142c4b7ae27ecb806dead11b911e7)
(br 97
(br 120
(pk 8 30 0x2d88e059ad6c95769e7b2fedc7bc08486fd4715b2b9d5ca153373ffe6e0586a8f1ff853343f503ff0d39adc8add223fff988365311f866b01bf3fd16e749bf511c4731fde8c0d08ea07aacca697d6fffbb2fcb1a216c397e61ab759ffc498f9869ef39b897db5a88c56e534e89c18a309d9406a32b838af8353a8cf7a6623f089e752c4a88decd6a2de26e7b6d44980f1b090dd66f291d76729bda7a7739d2750ec1c4ecea22baecdedf0cad69d3eff23199fff6cb3853ffdb5fd59adc7de6569efd64c4e26e2f9faa60d8b3139a8a76d40eacd1b362b7795dbbb3fe160780e8d409c1ded9ce94ab849bc37277cb9)
(pk 9 28 0xd3c073108eeabf0f56daab770c962bb8a66bb6497ef8e8b60eb218ed9269fec5e5d4c21ade11d85f3f86a5a303417f3843784d67375f7d3ff0e28c6bff6ae9572fc321a370faadd666bffb3859ff0581a884609c556c2a2266e716f5980c141c11c932299b4ea21b82c062989d3a4b6bf13376ad52b322ca79bd443d3024df16b05787a8b1f2232d83d2af0adc6789c16a67fd8a32d14cfcea29467ffa5f05792db86a21b9b1bb04effbfbd80d463d9db21c2fe03c0b70da718ba7c96c4f01d074e9ff4fb02f0e7de8c4eb1d7d45296ede11059e9d59cdeffb7c1d907bfef7d5ae37953f4146e1bffeebd25f858966faf827757f326886fbdba4c65c07720dc35650ca8c570be2d4371953f76ed2d5fa9be09e88167ab84218c570c46e1b5c0f7b0b85c742718f57f13f7f667ffa41391e7019c89))
(pk 6 16 0xecb2781affa5096ec22fd18c18d9cbaf8073a7edc265bde2c53a3d81ec5393a9185c0ea94af0abead74b029d7e82c19bc277f0d435cb53)))))))
(br 189
(br 105
(pk 8 24 0x3c955922aa19ec6284b6bb54a6a8e73957cff83904a2b7031ec47ff5d96d45520b137c93feaa037557c2e8f157f08b1c03e28dff3fe16e28f64937309fccf3a09dc91f44616c439c900f9d0a386444ebb67cd0a90b5a4e2af56e7b04f2fa88e4d53b2f0c44d3146b705866a3430c54093761dc8aed6effacf6afd9c454fefd8c5ff38c792663af596c909fa40b64aa462c7299fc0e0374f0cb3398aa8b87e5da4d97)
(br 91
(pk 9 35 0x11e179ca882d8ece534eb89a726cae05d585723a8333c1c21b3ec2f639ff188e6e841b6c5adf38e6ee97fdbe37cb52ad764dd3a97b1621b703bab88a6f0b381d8ec089f9ed997c066ce8c86ea767c4697c637a4691b74cf97c531116af2c7871462229ebf619d0c6f18828de16c5818ba856ec963a3c41e2f29b28acff8cc06e441f74471db73438b5c2a19ef2e98a4e0a39fed2cce4b5ebaa8609d1d10317146a95da385725d2b3056a2b77ed1fc3da70d8b677fd766b511c5a19ff721b96c8cc6fe5d172accffa629ffc8cff21a7fde404bd5b86f1fe379cd2f3d3f743312e757aab67e2d7ac90508834335599b98d9f71a25f4b3de0dba47bc2d064ebfc335eaaf68afdd173ca025d53316c5427fdcaf0886b5b267daf52ff52bf360338b69c5f31889c2e9b2c63c7fdd859905bd5aea31cf5d8dc2147bfdfc6f179b49b415de7368df8f70d774406ffad38a82ffeab4e8c5b4e43ff2382d56174fb7b86ad18f3af41abfc2e8f5686e9b4ea0a885f7f2e157965)
(br 77
(pk 8 31 0x1d454b6ff64afd1eaf9623b93b061559f962f20994e4155db17f905829ca5f164b8b8ffe25f85dc51e5fe4956e992bae23bb3aed5ad39cbd88b55a2c62837567a772c1ac0abe6457a795546aa4141697994e5fb713d8a85d188d97030b6ff2a86ea2e95f9188c5e0e49d1e46fe5d67ba91b1d9217712a9fc0f4323d66bb5bae8f79cf2e4993ff7ecd889d467f0b0aa7463d20f40be2e9794df5d04f9d1c11d7a274fa347bfefdcbc13e2cc705cb8c9ab794ff6380d6641362e937d6efdf0c15a903bf6bd7562d9e8ed)
(br 70
(br 115
(pk 8 24 0x844e03974621dd1d9342bbcea93f8626fe39540aa191ca82725c7975c943e2ea23e4841e7784baff24eab64e799d4d2ec9a350887aa867371393f858473b8c58e7b5b82d1ec86e3c311e27569ed9e889d7fbf63fc2d8b50cad5551bd02d45c4533102f25c3150304e05b167cc55c4aabd23e810bff04e0e3098a4e49e7cf6c93cb76c72ae2ff9c73de54fa6c62f2afb167370bc967b26de197471e1ba9729819567fc0bf3977ed2f3e6e653018a727316f2b3af4e7776e4786227a25d019edff05722af3c96a3436f0a80e13b8943313b73ec938b86f66754a5baa38ab408ba275db86c9b89ce5f33aee2c6f54bfe4581cbaa69392dfb3feaae41889e8a3)
(pk 9 34 0x19c4b03091dfa246db01fb183b9e173ff1a7ef857d8fdcfc399e1b05f26c358b03e5d76939875daad8b08a88503dd29994c9cede01b905d2ec75d8099c07db232a99e2f0f611eea6dabffc5bf698adda5069380d5aa9517157cee0ca671382eba8d0607514cf6f317ff8b22b02f9c2de101b860a9d49c43fbf2790e3be73c97cf65b153bab5458e796f71275fb49c22ed94c0ec72362ce402ce17c19972ccb2a88ffec975050babe8f4dbf85ddd41a884463367f18f3dc33144e81d7ea366c34a60584e115da59d6f40d5ef9274df5a7ecee710318c04fdc9c072127727380dea7bb4a0efc4ea34285f4bd5ad389341834c94733a16f5e992ce2e54f2b8bb9e16035fb9ec747baa894c4e035764749eea6e7c5ee4fec6f29a0d3abd468a80d7638b5a17e20373dc4c493bfcb9540d32865cf09d53063dce99f9c07a4e532a906550594fc9c3070af110696fe09c5f96ff14c7f2a85f9c17b957ccb07328aa2237f12e950b804473743))
(pk 7 20 0x1c4e32f74e2820ef8bda09fc82762fb620f316116d4bf9376c90e0fcb6ff63fe3659d12998ae1bd85adda1c9bb0ebb722d6904edb3ed3ca662a36daba5c37eefb3162cc4f2b7ccc5e1cc3ed4cb24c82fdb860d5d994aa4e11c4e127fbc9)))))
(br 203
(br 105
(br 115
(pk 8 26 0x7f23e1acc82bcc629f7ff3baaa79a884fe67e71271394f3a6d417c302793baabe17d49966e1bef0d54fb63866a64ce86cd967b26ff8c41bf099255ffc27599074f0f6227ab6bbb743386c20184e539a30a86b6d9c0af4f19816c967039267fc8d96b770c164231e902b05fecf09c3a95d3fffb748279f3f77a534cc265e299579dc3036d97fd3424d482fda86e422d744e9f649edfb70e897a39a679c54aae33970c31a3e5)
(pk 9 34 0x23d7e6b4bdd0177635065ff6c2e09a2e905e7c137acb3d96c9b9c0b6d9394efff41dd7848b7165a8955c318a7cf6bd46aac2e01463ab8bff184cc4ee9750e24d36cf7b8ad457a2acb55b8d8b2abab8bf8392bc7548553a89c4f0bee950ee91e557f5125e696d7a7b54b8c020763b2ebe1ddff55bc2313da35524dd334fb89cabecf4b80406ea5503eae3fb3dd47700d430757c024d12c7d738c540e715e8ab868c6567c7599ffe95135e3d6e6badafcd56bb86072aba51ea1b25c472aa51ee1994aae207cb3b9569a7f2a8cdcff89c659a8c62a7f5c9acf7465c58cb9e26bc02b19835e1f6c47569d7ecafdd20d09c4b53f6fbcc5e7893891e399e34e45fc1bab2554167b719ff07411fea5e57b09d66629cd1fa8a23a2bb8c0ebb4d57d33515eabdd218b1b6399081a6d2e1ffc0e9a9a870b8c50115cd9a95e68c7f06a3f71af5355f3171611ffd6d6e8f5fbab1cc927407a33f8c98355a11feebf62155ab5d3465ea2eb296dfb4d3148ebe03b9e32e3a3c4943551addb04f3a061ae5f9))
(br 91
(br 135
(br 171
(pk 7 30 0xffb6bc374ab4e69f7c70bf797a54f7aadab506d9ff06db56abb9f6515ca3cf0d5aab2d91d04e6297cd9e257a098bda39189b5bb64bcaf5bc51554a1c6f5fe7945a262c65bf6d63c55178fea39cbf2bf86e938a4dc555ae29f316cfb4de7f2d9b543551557547c50c8c7b65567f2a89e5b8d27d1a65af8bfaf67f25145e0c67cde2e3d08345a9)
(pk 9 27 0x156d61701aec4332982b165d2ebfd7e0adae3129b2837970bcbff20dc3735ffc4f412fe0f558a1c4e1badec7018e184f07c783d195bd8fe28ca1391d3dea231725fbce78df5faac374db395db37aee733bf8374686b9de506e23c1e0d7eb3cfe6b56f903735e2412ef169799c37ba00dfef2bed55d2f7eb26199c9041a6b653f66f0ac7bd76e3d264a709bd2f311ca3f748ae4bf1338c53aafbe6e617c3349ca70567f13a2b041bf5d9e99b9949d20e2d2e874fecf04e8acc9e18975fb86cfd5a8562d84e6218d116d939cc5c6bb75e2a84e39dba8ed4f8e55e86a654f52e4167de49473c6f01ab1c95dcf817699ebf0bbf774bf31aaf3865c747bfcbe0346b1a27831fd1ba1d4bcaf86cea8e24c83c6a5557c637424ff611dcf17e2af2dae37a2704e5a9b4ff9c1ab935b2d0c38b79a96fff7ed66312bca9a1c782e312d487e3197943a238e987fdbf2ee2c7fcec5))
(pk 9 28 0x15e558b97e2f05fc908722f412ece8e5e71c5de2fe790b9ff3974fe7faa4463556b79be5e838deaa24d45e52acc4e903235740e273381407ab54bdc37ec8d6fc627eee2dd4bd16ae98f356a59b24428ee95b8aee19c33fffdd6e91a333b79e174ab86cf3545646bdec988adc937018586a734304e3de8caf7f5e9c9fea911a0f6f14e860bc0706469bd7b933fffbe3b45d2982ccf3546db5672f4358b3123db4498ad9944bd8ff28bd3fdfba2a287a95cfce82a369e9ac0782c2e24d2f3de0adfb62c83e3c1bc664f0c7fa38a61fecfb653eea156d7c47f2aebdeae9326fd6e5ea8ae31bd6262add7e471b9ae8d1be2ea280d6eeaaf0bcc91baf41e9bf3fff00c375d6d1bc5e629fd54e96d2082a75fb62cc67351b6f37679b4ff8d37dff4f91eaa22b1babd6ee35f83764b795ec580dd5d26b0bafc37378bc6f62f197))
(br 135
(pk 8 31 0x4735a97501835ce72b28e9ce27209bfc9be7920f3b2dae45abe2ae297bf0d43871a6be40610d9697553ca36486e0d4f8a9edc4df5587b64b8b4f784d59bbaa3a5d7da4ec990406e92fd9269f3e41e474f9fe56270c66b9c61c4e4988f1b0075f65ba3c9aaea4e6b7484e9e86e41f3e33c4f962c739c5752797cedeb9921b8436762955fe1662767a149ca73d8665346dc356828274f8668c53f49554449ba9531e4f856c9ed006d149dd392e274c7b0ea92dafc373167a8da1d32d7849ba41a47e2761cf6655d8466bc343b2f3a41a5d3fd9fe7f61ab572276706ecf7eb6c13b3cfb893efda366501b5d9c5c793922c8e6f8fda4c27a904ebada823784f931758ebcf2d66d0b8b)
(pk 8 30 0x372ebfdc66f1fe4790c6b86e92dafd764be7bf6cb71950391b1c770a956ff10bf85dc6c94be70a85506bb9e91bc2cebeebc3febdfb4107f97af65eb9c92f64855d2230720f95aa44e236ba0f01f0dfb0ae2c03b702e3ce5d7696ec71aba48c0e413173e0b3904edeed8a720dcbab3c13ba4e2851ce2f68637fe5b866bb2c4f314c885c77678d51a0dee8680b8bfdf1339f1d7ff933a5c47b51e64309ecc93a12cebcdbfb1bd04138688f6a23acc9304f7d8fe357ec8d9c5db921c5235f68d0698cd738aa668e7bd2f9166facdd5ae074bd5a6b7ec2e20437512080d5e97e1bd8773782ce406173fb39ed924165))))
(br 217
(br 98
(br 135
(pk 9 26 0x35075f3374d64d27299ab1670ce1aa916874df9c473e3223bdf98b0ac6ce7138833524c339af6dd40b07b2906e3cb3b6018deb3721749cd57d8394366af8a9352765bca566fcf89c37a1ce599ed9d8bc982e4fb906a4f7e11f93937d7e8d80f864d3962d96e8cbf209d767a4746fa4629eccfba65111c30358ace5567b2ce7e7f60be5b6358d76c4734330527f4f49d448de191b55cc5c6c62e34b512662dc525dec1af0d947153e4bf68205c83cd724272da4e3871bd22ab33873e41e840d6b2edf97506536523c2b32738d6cf96050e3b84f5fc94f86a859620b5a4ecebf728e1a9d77443557d0eacdc4afaa9bd274ffedfe2362cf6e18a9358b64a66c98ae708edf668f750cf47350a386c5e7d3cc924d45d3b4e1890e7bd4e5b8d15386f629cb51ad34b6bfc59965e2348cf68f20fc92da898abf9e9451f8b021a3a8afb6434ff0cc5c3a6567af)
(pk 9 26 0x26e6f21755f91ece6bcf393cbfa7c0ebbc5a4f6627eed1cad21461aad84797b77488b0ad696d1e498219747e1afb35c55742bd780c82db92109455b92649a9373c1591f8b9732739772d6e46f272272599cff6504e4272bf69a410198b7f00d1ec725e0d5f8b523c2e2a61e352716a275da7dfe5dc593f5e3fff72e47859c36505ce535a51ca8ce4c7071dc723f918598b6f1cedc059a98e8edb3c5bec9f24dd202f17fb18b0b2374b861592cbdbc4c598a4727d94c90cdf003f6b49c541e8d94ee1a4e978344086de1b6a8cb6ea7f515da5cdf038e7880c2e395fe29c9747b31d6ce3cb36f209a99649927156d48e72cf7913d2ece61e3c84a69589c716f36a36757a3edc5395211f0d1c7f230a8bf220308e1bd11eecde23db9a9c8a6e79138cb3e4f926411fed0ffbc97b))
(br 115
(pk 6 21 0x1040da3db667790b6484341f9f798ea659bfa813526fecabe902ca72f23584ab7267a5e5bc9e8620ba46605b4f5d64b391c935125fe5)
(pk 9 35 0x194aace9a0ccc448ee4b05a340e26ceef6cb35d9ce37104ebd7b65accb674e77f18fc45c7fc598a677120f1d945b1fccf5b4d2aaa51a66b746b168f5f88e0d2fff097ffe01f928cee05b8c2e06086086fe51cebf48726b3daba8a5ec7714cde6e10d6c7fd7043c58ae32b5ebe26bc62f5072b86d50ba37fe458a92d0677598ae8f3db882e420eafb8d35d403aedb26d5c6a174d656770c4946ec132e0b818544bfff3953374aed064df115464abb5cff8b99c4bf63538e2d3545c304a1478865c9f21ea0bb3c682f660701bfdd338af108a7b5484d57bdc359ffdc699a8b2d179d0670cb642e50ca86a4ce62fd8bdc97496c5dfce191d0ce1eb862aeaf5566b13c22d5cc2d97eccf9fff59b8d455f5db5d6f8b145edd21755b558b4fabc50eb76b9dc17012a877bf0277f9a365ec775fba41d1eeac703ff4afd09060c516b154a338e957386a9ed0cc95faa4e513dab844cad6171579e69763ce35fccd8ed77512750903f20cdfb1ce2c50f8b24eeea0131c0dff1c39f33aa8cb92231399ee8ab6664d133a11accb9e49d2f76d353852fb55568f2115d92ba46cfe27ee86086a245aa5c8941)))
(br 171
(pk 9 27 0x16203c0702bffed3153616ffe2fc4e0e5fed51a45b864dd3b740d557525f34c92eb6b273b8baa681d63a38270591fc8e22ae1eda182703b86f233f6c50e79bac95037423b5ef373956a1d1a534bc855f715b3552ce51fff4d50cffe5babf96efdfb05adcf631714195e0ed72ea2cd672af95f356da3d52c775177fed5398c51eebe71667056c5b89b5ed04364aab68faf70caf00feddfbaaa56ed5d5f71394d5150d9627b1c8253652bde465e1b890afdd45c3fec57b49d92a1a7dab86642bf258eec76767955962a025fae82a8eeb79c15a7ac5a5f5e2ff393715d4539dda897ecfaa67b724381a66e27a7a17d27314577ec27f2842b1e33dd57f0ce1b56862eb2a8ad52ab869f4106647da3573a899f6484ce7720abed5db433bd35729f104e29a39cdc30ccd6bd50d47a89)
(pk 9 24 0x2ddf8131ea27b41107242bdb4197e8455352f4d967b1d1e27c864cfafb4d0090dfeb864e74374cef297b5d8e6518a359743195fb7f0d3e7cc55d13d41acaaf6fc19bf8383bdfb916c0db457eb974afb2a0d2b5495f9a751127d62d750d7aaf79b893d98eafbfe0e67e708bcecf4780caf90f56b93e998391f2e53517f19d05c8ff8c6cd3e72bab89cb248f71096722c0e99a7d4e677bda270d51e47cbd448feaf2790d65bf63b966fd8669f0688ef684f2cac5804e44daaf2b9c65e188b973177eb70b15fc5d4afc5bfec9a2e18c4b6d0e728b56ab8abcbfbd67326ed06d71251189ec7711d4acf7a8a99b55ff2396cf377745b515eb88b6f69afe753271edcba2eb282d1a199edaa4b2d98a99af5c58e9a0154d7cfe84655d677946aec138f4313e422b9623bbcdd54ba80422a2bf5b904bfaf50c1cffb917))))))))
(br 110
(br 133
(br 137
(pk 9 40 0xa2618492aa667292dae9d6592a113a55aad382df84c42627fc4e50c270c8b4d2a9d86eb7eddb6caf1d7e84ba7762b84c6251ae4ced2aa7cc963506bb4e58b6d3cc8ac5ae3bea766e3286450857232b1335eb4e630682a529cb18d2568d16d4e0c4a7d346dfac8ed40bb5e29b56d5d4cdd6a90a7802e6b84c6fdd5ff8d0fdf2ee6218a9dc66904db09cb69596d9aa4495cd4ada23f5b5c9605615f3359dbfdbf7fe7bdc5017acda8c51b4fe9b9135995434fdfb7eaee269d39123bbe8fc2ae1e91b96d38c7aa83c4cfbee51d9df551c891d4ed38b134d4e94c709adabff01d7585b777ecaccb5ddaa9f733be6218921d08e6d669034a6e0d18a123a6dbf6fd65b64a76a8b78cf9aa5c6ffb4f76c697edaa5b7770a543b1a72a638536cc364c1a0ad0e69a28c2c7fe63aa299835e2a56e45da5b2bbb5d1a135d7eb68c5c855ae23a72bd18a35b56e133584f53c8d156ba7ce57ea23705a06a6bb4b5abe617cc8b5576203db229c0db5b78ad56d5afa669b9357f51bffb8cbdb7034d28c3910e9a36d510dbbf7fe6fbca34b8d66f786377259a7815b22b36aaf49b770dc28c37ebb49292ce6a4fd9f88e754309916a2c5ce27efd47c8c3e29b)
(br 132
(br 174
(pk 6 31 0x3e65506ffcac4560ba6614bd772fe75c60be946affedd56af8245bffc37c96ee55e5fd0c67c3cd0075c61f39d86e5bbf827aa89ff34a34b8ae1371)
(br 106
(pk 4 7 0x18734acc62592a8a2557e1a414551e771)
(br 125
(pk 6 19 0x1d7882508ec7142fe4d092b825b7f10473a39fa6225f7c55444f0a254257edebd63791571c95c68f6b86f63b5cd2b759)
(pk 9 38 0xd5bf6c86bdd2a999ef09bc916117f6396cf1446e70ec7ad5dae1baa533255ea163aad5e9d04adb904f1ba8e63c6f3fd134ebe215915c10ffcb111d3dee3322458aafdafd64dcc301ed5d44766b9a5aa99827992ae9581f6da0c8d72633228746a27962ab34cb155cd75ffdfbf2548ab6421b5c2b7e29c2fb3ec0ebc894340d99a3625d5c01724ad70eb84742214a5bbb803aad9ff8323374c279221a45aee357014d5e8d2627585675b0d8c31512381ab6d730e3480946a5aa0690be77f1f801350a54ac8578c2a359dce718dc1209e589cb26d946986633c8d415aad964cc695a473a7a0682abeeb093798d5683d3ffeea1a1c3739a52f30bf69dba0902ffebc1a5a684eb39699b15d056ab30bf6025926e456e61898ff4726a9f37edd6af755e80ffc3729c9b8d259b72345feaa56205e4d5036c8d0bef9b0fa606bef01f7463bd3ac1ae4d6b2b0d4282bff85675c79c7f69b983710ffdd4b29d26f6e614bd5fa4c77f387cf3843f7ca9cd0799edc017209af7ecfd187305f5b13d74355253a36d56cb0e13e0cc8abe97bf423ac654cd5e8d2fdaaffe0a9fb1cde1b84837b7467fdbe23823cad3b9c6946f29fc8ada7639d877665904f1ba9ff8f5571))))
(br 97
(br 101
(pk 6 23 0x26e0f26272376c1a9d4d9e5ac6bbf2c8438fcb32ef34d04a6b2813bcab34fb4985f2389415598611c4f22418513753f39fd2f)
(br 143
(pk 9 36 0x13c6304c8455a70f7fea2b556e216f9543189e8a6e733d1d3fffb18657754f4139959c2b8b146a5f098b4a70b4ae1effcffbf66206dcd14f7609d34574be6191dd6dc314e9a47fd4e95abe9d15cc37516f7cd5834628e13388db4f84759ba34da8a310f56e9ab611d553cde895fa1a523545d536834d358aefda7be28559c6e756aa5858bcdc58a10dcc2ab30df3754da0d3d2a2bb781195bad061385061d93756b50ddb4a4d9784b4a2dd53b7fb4bed5c7383124aa3268578a6f0dd3a9be2210dd76fdaddfad5d444b9b2e4692422e2af9cafd6ae0d328925d9912aa8a798d39c9ea19bd2f4dbf60af9a0c374b8ae41a5ccc39a3339531aec27d109d064b59045f22a38506d387aa2955aaea13837fe69c4e8462d6ea8fd3646a38349673741844c35b8736d4a4d1847546123aa28a75b2affcffb374a6ab1a86a3afd0ea968cca632bbf66f2ca8bc5f23aa54ba86a3ae2fd964de1b8ac79ff2157dd6b739b29e2d1a42a3d318aed54d07bd5450ab7d06e21ba868f120432a9588b278c4c6a29be235b4d50c961b9bc574f52f25338947b8eb8630518695453a6fb596cb2bcd3376dfa9784b5732a6d06d7af)
(br 135
(pk 8 31 0x1c425216751723a669eec2a42f2a56d3a69bec64d978a39dae144b43bf34cc69a57134144eaf804c71e671b95427a12ba6d532857279d066ccd006f3469b29669d0c69287fb09ec61bbaaa78efe9a09a6573f64b0dc62bb9e99cd27df5500496be28697893d06e59365e3295f971e1cefd3e555bbfe0681e9eaa7a5e1bbaa3cbcc04abcb468944e699066896bee22f9aa30ffe34804c2af318546052306f9605ce02e765b5c21bf4e77633a3cfb33b195f4b004965b84f2f3d2ee5e67715535d1a638f6f)
(br 125
(pk 4 11 0xdefd46ed2d967de552547abe2ad7)
(br 73
(pk 5 17 0x47aeb7a1af330dff329aec6555db914bc769a0ade6b)
(br 95
(pk 4 5 0x379253ee2213789f9c27)
(br 185
(pk 4 9 0x5beb9af5ebf2a8edc8a5e0a6b)
(br 151
(pk 7 22 0x1cf2c92555584309abcc323aec5414021a8e78726efd4215efb91098693159a88544eb75da442215a9f9c23d6298ae353d6d422e44aa0a0183196cfff2a99ba6a0d5e0a964d24804ae0aa1675d844df598697fcc75d2f)
(pk 9 36 0x1e2798c7abaaa69910dc96b2e4415473854b5aeb7394b63b252c4274781520acf4d475a1d1f9ac2724a68ede52f11d099161bcfdf8ae83750272c83d58aacfd3185f35754f6d40eb640f47b9131b59042f92225fe8074d56591a9338d18e3f76ffe185ac27497edae250d3a8d264d1744d72566343f20a2a9a4be4be4a2558ad80d0b525d3e44859f6d5a8260db97c62257313fa6136c51fbde4879993ce6d99313894cb2b162aaf1409c0d29d1af796ffe95afc694f331a869dcb1931ae9a798768295b91d53f669fdb6c81d1fbd335869cdcedc3a243ac7ac6a35c6cd3b85fbb5097a610efdbb6145fadc6925e9b4f3d898612261a502fbdebb7695893ec9576b92d1b3599435a5d3c174db2326944ac30d01d12a45db6bb26714cdd1b1ab65c7403ff5c2a1bf40f3be16a1e43dfa5ff9b54851a6af9b9ff01357e3846af6a1ce526e2d61df1c245a5fc6d9159f39b62c52472bde7cdaa3d1ffd57334e7bf56a4f9cc762710bf4274fa69ef4eb91319ce5616d11ccc43b108f41e98b26ed835df05487349df1ccd2b2168b285df3feb69d5c20105552b9ccb50daf06127ca5e27821851ba3)))))))))
(br 102
(br 135
(pk 8 23 0x4173239ac0241a691b8b5731a79dfa6c6bfd7588e139a77ea2f928a012b8dfae009523cd5c7af5f84ebcd053855ef2616ae39cd69a8aea2a4d6b4c56c9a5197db4d7e868efa7dc8d2466365834ed80827af3fd11cbf69a4b4db5d7091f5ef2eb2d20c28a9f7e477e2d9ad3f25896d9f63488c7a0a4eb59a646270c8c1b579981a9b452a7e11cd556b8c9a3412efd6fd04376cc64ae410dbf38d6a24b2f)
(br 120
(pk 6 27 0x1cafd7986e61917faaf1abbe9f54a75db00906c6311b48ed5606e396dc61b95358ff45364f8c7c9e4b49b6b9449e57289fd29e5240d2dc13c9cfcd7fb)
(br 185
(pk 4 5 0x1ac924b125289e1fb8d492d)
(pk 9 40 0x28f1d3e4fd24d6d30dc5a0c6937a593784e837f514793e21bd1649f95af53a34aa892b61550a8ac4e51d93f7e5e63581d03c0ded9d7a6d52568fdc88534ff62b4aaa7e02a6b66fdc65539a0f47e319a8714e5fab4e39aa762f3958c5df34829f3a24904b1399c687092434c7ea24f1d8c363808a74ad3ad54a27e6977f278db32627836e13be18e3fea3154c71a51a56de2a8b7ca0150968c49fefbca3b13811c98351fbb6e448e4609cb4372c8df9f2a96cde4ffcc5eadd48edff397e069fe56efbc509c226f4ebaa3d5fd7034c60a9b5e5f80f3168f5330eff6daa7341e9e10d3ccb1f62ed215bb81d322414d26cacd34af91ce6333a49a6075acc2ab7ed2abcfd96353d1835a8b1d34a6346114d7edfaa9e24835d7ec5a4c2b526b78a2159ceaa13d2c47714bf8f0ab53d9d7ede20e3c95c8e4df36392bf4f5c3bed5f28dafd4428f1b8d6216f2b8e5af5f04b2b3955b9146555b9ac2dbd3de1288eaad36630691d4f13d6c6b0a88d2a4adff64adbc27c1811235dc55fa635142ab66f9cc4ab15c39de289c4bd446b22d8b46e5b62d3f5acae4b3af5cfdc7abdfc2d9784dce8cce6ca6cd4c8928051e4b550d6fd5f3955ba8a9cf066131abc570bff))))
(br 105
(pk 0 0 0x0)
(br 82
(br 121
(pk 6 20 0xdeba1a6c2764f39861157d762baac58a86456a9e6b09c57514c6ea83f29e8fde746cb82b9c8de7fe159a50dffe452f7139)
(br 111
(pk 8 21 0x17a3b78a6f2db1c549b8c8bf9c8dd955475be21231d68ce6553a456a182bdf139c8dbafc1bdd9cac8870acaa424b6b71df593277e5bc726e723b5e9568a1be54aabb3f84857fe5bd1d4e12d92fdf0de6623512a4ecba56bbef915a866b0ddc89c50a919bce554b0213af4e508416af7e8a09ceb6bf694eb2d432a81b76e2b5dc761b9ac9e4fade8e96e342a5f884a86f3e7bcfe72bb77f8c7fdcb4cb77f5d85518d7594e93cb6122d7d3395ddf8d7fb2dcb87be7f46ce6f8eb55fbe32fc46245686bbed44663ac9bc271362750c55eb3be8dc62750ac952f6fd8131d3fe44c7bb3963)
(pk 8 28 0x1e409f279976042fbf6799f84463ffe5b914bdd60d4d2898dfb063bd12ff8c9d5f937dc6718dc13c79766f0984a8a7cbde39a79591aefcffa7c2612bf9982735a5e2bbfe595f8eebf2e7ee863f9aebc4bb7c1a58f2597ecdab19bf2dc8a5eeb06a2cf26b2aa5e66e9a5ddfcd82504a18c9a5b584e8322c6235a441ae4975f9fb2877eb7478d69b2e0d09c4896bd7f12c9ecb12ebd77e24d95048e31206a163a664ec786f2eafaed4323378a1896f3109919571adde299bf15e6f29b30db5722bb11e3b020c5bdff30ce57189ec709dfc114bac92f3e97a756dc1869dbb6a4dc266c58161c54b23177dff4f89f97fb39d7)))
(br 135
(pk 7 22 0x5fb6b5776dd5e44f4192d9c1aa24eb695339c6bd2aaf99f2ce32d4bcebb51ea26d77c1a73fb1cb2f8a34d9b5abbca6c5534d75e57b396fc614cfae35d58960d898b5a3ef5df5b9d6ed448fd79732cbf728338a5984d70d4d90418ebcd12dac970a31e713a68dd3abbb2c62a96aa3f5151e4639bf76c97f29b0a1ebddf2095e54bdced76f)
(pk 9 39 0x23d6414ce7ccc881526ecaa5dfc92cedbef19103ce667db19639d5f394f556af30957b7fea9efd9b75d474574bd1e25d11463c5affe59ff5f93716b2e7d18eb327aa5b0b463c67cc8e31322d5590c75f39df6d76c625b06abe6324fed961a686275d6c39624113c15e6f9c22f28aeb357cb62d09e8aad5e8f2a28e5f5061e7466c54751f96d6eaf4bc5abf37dc6ab5ea3c624b1b87595cf2e57e6c5ea37fcb24b5584e978e42a3cefa4abdd48ff22ceb8e4ae6bd7d3602e7553f6ce3719c2926ec47e5db8cf76e465dbc79b9525a8ab312dbe13bb481ef7e74477e497955a6caaaf8565c9b5b16c6eb775055b6775c4b4bc799dc9d6ec97af15683f2fd8350fd52644971157cbf2a8f30cf292159b0df2a49513957dfb25f6cbba5ebf2ca92bcce6aa1aee2b91613abed555bab5d1aec2e39fb0e5aedf1e1b8297a9225dfa5c5a27f1))))))))
(br 161
(br 125
(br 115
(pk 8 23 0x690ef8bab5d774bc9bdf058571a4a82fc0855ac339a5c47abb91d0c5ff8f5d8475ec2ae3c63b4e705eafa3cb711674b5792f5305fd77ecb769b4f57a7a0bf1b5175a7506fd98428c20be15371ad2f34e69a6157771c241e5bb8a6d84b614e8d2851eefa0fc2b653f60417f3bb4bc9ae788eb5735abd6dbf6c9baffc694ebade5df38e15db8d7a5eb7aa8218ff8c5df4fa164c31a276bb71adca25142f6fd99fe5813ca8bf71f746f5109c1391d3e72ba9d9adc6759a51e4255aae2b42b2193e8fce66c4168f1b4d126cfd79b1cefe741946ab93469ed27fc8d5ebfeb767348c53f23adb3d84e536f0333986ad75398c53e34bf697b26bb2a94dabb8de5b2b749)
(br 151
(pk 8 29 0x4d0bc3769c57ac8553d1a30ca6bb9a03d77309cd3b9e835577ed9608ea388fdf1a51f82bcac50873dfb0686ec9dd2eb26ed28d29abd7abb314e33f5dccfcb7eff467a586e7b64c5f33d340421cf493bee36ae1783cd34e66fb21844bf715079ecfb0f49b92d334ea356db642fa38d2c9bf738adbb2dcec4743b42212b9c6370aef7884c57a23bd8d7fafd8d3e469c37cf71818c55dadc6318621adf380431031c6077471b771d79e525544b41)
(pk 9 29 0x27c555ed3a7ec31e5d343f5ee38eddf3c80cf98e84d7ba8b034d7af47642bf0192ccde8b7c2a67cf9a63a7c7a77de58ee531e5f062857ead7948e9792aeb678d1e0f7955fbcb1e7c6e0c7ad348b6d4955455157c82a0dae9a9fff8548bbb11d456e830dc551e630571a6909ef3dae8c5ff2af508f1d7941badda4c39e7b29bf62ae5a7d09cac0ba9e6edc6ba92239ae2eb7c039ebd4ac6a9fb1c3d9f47bfe552b8271e5d68b659613cfaed6ee331574f6ff8a956be25a690bf50475df917c427f9eaa3f5578cadb76ae57e395a2747a8aec13aefa845936f8dd4775a550abde018dd1e5fa12ff1f89df7118a8a3c2700f8ceb5fa3e69c77675e4cebc0bf64b2f99ee303c032595c8d6bbf627d165786e786eea4a67a584e1dcd4be03731369e3478734bf9e3b5109d8e72b575695ccf175df933861e7aed1a616980f5b6556aea335c6673541897fa173185f0595e14eb537ee365bafd1fabd8a1163c91d619be1b8bf6192c9be4df427693de99f50d58445adc5fcf7193ecf639540d1cea35005e9a2e8bfe3109e7cf376550dcffc78ab89bfb22f)))
(br 165
(pk 9 37 0x3ac960af5e705349d752a1adb326948e01034a1ceca6990f94ba0073d56da9879d25a603ce482c99e5b4c641394f2cff330eebaa16bb64a733c62695b7ff00bb40b741a697fc4f6592996be67a98755d29de50f5a73959341b668f917034a35253ea39c55a76b98ca6f99ca2bbafe936c0c6b6d0080c92bd6ad78010550f69b74dfaea6520b784dc409ca6bda02aeed3975907feb6d43286626deafd0bc78870e998d744f2be02110520adb06abd436f854e72590543756b9b7ad6db26fd15d0b4ce4a715f423bba030ba7c4e086e9044f47c7e0b722633918b65aeaf25995fa9f250b80f8823ce92f237177a86e4580cdf47ef2dd8c980f38ae47714f9be6d496bbadb80623aedbe8a5bb14ce57cd7af50c5726ef25d29f69a6a1bcb698ab4a2db806c50a93d7a6971239c51fff3889c2bd8c576fa86f9aec8effaa46e2bc951671ba62a37f)
(br 195
(br 143
(pk 8 21 0x14506693786227ce1a768539a46213b991f5600fbfc4ea2e6d09c5e37ba9546e754a4fd1f82c1acb0bd2b0dca6ffd7b19bc1a174be4595552ffaac95c4372b88f13d682f4677c279a46d2b6c223b6380c514d26f9bf394caa1ba4867348696f6d5384c9b91925078a7f2a2b3384e6339a56d731406fdeaf549be553786eda8e2bc3741a6683f4d7a4a3b714bed26ea491251955b48f43177a94cc53185daea1a3de55495422ceaf0dfe62ef539bf7916536b844de5537d52a1bcaceda1b9e503bb)
(br 123
(pk 8 27 0xda9ef11a3dc492eb5f90e793fd450f6a62f991c1bdd82b9a547ca534f3636582dae9f57caa6f46bb6daa3dd4abda29ff48f010b92bafff815d64dc76bb0be7fd1d6d85cc6af13fcf7333cc443e535a871b33d7e3b6715c84a641ed057fc8fc5739bc54fa39b537138e28ebff46c9bf462a1a3c2eaf795453e13ec9c65134a3c0c3f73a353f490dd3337a3d4427157d79ec6d957b463fdb5d5fdf3f50424ecb3a515426c5)
(pk 9 32 0x249453e34b8ca23756bfebf177cf5d13c55ab22b09cc88e6df11b9e114d322cba925f0de79a1ce09fa813a1a194342eb2986ecb7ecc36ca6a4b8d7422bb15ebaa7d44c70667a50c484e522c95d57e99a0c6951c720d04cf2a68d798f5f34d9c8575c62e2e91ddf09c0d5f215fa87ae2b7bf762aa8c78bf77d3ebb75315978e1bb8d1e035d6bf106900f2113797df37224718bbe645aa50f3ce633d06bccd483ff20eef3b8a48aeaf89bf55169cd7af4615e16e9aca6fd9866f63b26d93a8d3454333d746a90e4bfdf7cd524f367aee61b4ebcc23a10ead06d5d52857aa9e54e3821bb4d119f344739ae29cd3e750ce55dd3f34aa415e5e327c0bdfbb06a8506aa1daaa22bb3ec157426bd4f9cae375138d3ec8142e3c3df75d6835688f64debd64de6e1ad4abf899ca2ce9b8c426efaf431138628eb6d0e124b8bfebb4781ed)))
(br 185
(br 123
(pk 8 34 0x136c858e3aab4ebc8a5a6da0d1d90d07b4e4213f144f5c2cb63df97e53bc54563b15de509e13f3d5e57c1cf96e163493e8caf4dc46621b98fdf2663c515da74cd5f5b9e4cfab1c8c37796ec46fe9fa971e50d7ef14bf99a5f0df8c493ac9ef37318ae34aed5ac73fabcde1b91a3dc71f91ed7032bdd7b43227f5c2474346a3c374fd1e642c8631069374fb8dd51fbfe259ced77c1593fd897de28edfa8d7236e04ef14a77236ff313f4213bf4dee35c2c7bf036ec47cb0dce47ca7fc2cff924373b75ed39bebf11f5aec85c71f9e52399fd611db89b2c061b82dc8a2b3fe42491d86e620c65fefa98371c57fb3f49e96f144baf77c95434111dc89bebf63a1f908b716aa72380d8ee60184750eddf3715abe966a8fc9b916e31dbc579462ef86eea46c5)
(pk 8 33 0x1bce6f794d3e72a35b661b1c6223aa91daf49b069fed7e84bf6e0af2b5db5fc6234986af4faed340cb76509aa6bae74327d6e13a486e01f7cda03e333daea9298ecc699af4377e9958e8439b5f6b90da8cde5354add2f71954372167b9b260aba7fd6efefd77ff60dcc74922dc6a1815ffe34addfd193c7fcb5f95e25f195cdfde51d9162b80d24aaa909d7639f1a86d5d1eef90afdb294af0af758a47ae92a09df17))
(br 132
(pk 0 0 0x0)
(br 190
(br 143
(pk 7 25 0x95b98ec5706aeecb56a3496baf4a777c691b134391cf78c525aa735bb4ea9379bebd35e70ee8a1701853ed5aa72b4ea93deea0315d455ea566fab42f0b2f4df13847ba3111d5e8ae4b6b9c98c2ecb29d9e3f2e85e0d8f0d35e23dcf69d576fdb399e9237)
(br 209
(pk 6 18 0x1352f905aebcc378f67179be95b43af437bb11eded3adc8e8dfdf3cdeb403139160937ebd15c8bbb09d1c1bcfaa4224a17)
(pk 9 32 0x2e91cf79b4734cd1a34b57f2af9ca48ae5d05f6d35837c85f32f99139319749e4b48715666d389986dd480bb5d630f913931a2d9325f4b9cda828cef8efed569cabef2922b87a72a66d569cf7ba9aeeccefdadb394df77f5d7a77d060b1e01e36f7ce699b4e439d4c7222fa0c97c348272a5e6b15dd7f438a4bf779c6e238939c4e6bd799ce62e67df8e404773cc685a777c2ed537c7613ab73afd16678dc7953ea06ae2b4db0b9cca663eb33f900fab75cf97c3227275b37cf9a22ebc1a68bcf41e9f42eb1a5594c96afda4bf064a028a74defb542e731d9573a3f25f1b8cf5ba4a666bbb57a0c8fce66b0bf537c4906ec99c9ceec6fc315f89c556d8fd92db057efecfd7cdb5045e47b6aeafc2a535e6e7342fda0cc329ab42f49699cb4ebd01f9c94cfd7118b975ae4a6306af42e99affaadb759048d4d6b9046929d76efa5f09d7ebd15da747ba84495b7c80974795df3c374be3bfc8dde73ca5108baf4fd13a3ccfbf69ce51cfa80f1cebe4141b4ce5aeaf652b5d413a48186b21fdd794269e7b4570080ce2952271d9b65f69d934cc1a8367248a7df2392fb7cb7ea77c6e12cec3700b3a15d81bb37bf6f)))
(pk 8 27 0x4e09d4d9cef8959dab634df1438d34952570d3e5343bbf932367c8d0b0d2d70bd7a3b4fb58cf38ad3a7ce58dd5c34cc5744aa15ce7c625f525f4947e25f64fbe46a5744694654aac8d4b6bbf68401a1faf4aa205e57535a3f8f7694c569f3ad0a798e79333a4a6e77c69ba6727d1a355f7515d1e33fce75d8a2d9346a362f3f60ca1d14bbc7ea20d19caaaff94b1fb179fd6e559fd1d764b530ff9cf2ab17f6d3a5b9b2bf4ac1a729be2b76524de2f3ce4d5f71b9235435f99b9ceb8476e49395c642ead757c7f3129a520d1e4a22116d941e39bf2376d53451e7e88924a655af28afdb5d9eca1169202419240c4ace27a8ddcb)))))))
(br 189
(br 115
(br 117
(pk 7 21 0x17be3ddbb78f65a3b8730be6f1883a4954bbc77502adf8a3c6f8c4d38f24af5ff713d99daa2d46d7756a74b77b37d2b157551188389c551fe3c4bf7e887f975d7b750b6a8385e1ebaa7d2eb6d76c867372283cf7aa462ff82cde557147)
(br 137
(pk 7 23 0x33ffcf785430cd416e74cc5656bccafb3e7ffd7a8536f24f8b6b497dff310aa6dd60ab7d6f9de554ce353499e7973d10846bff731165e72ff14cd6e79959162d42f86a4761af34fd9f6157429f09b649985a27e267fed5271ad11d127995b1a6b50c66f3326e9b717ed3e6204e569a91da6fda1f145e0537dff8f)
(br 87
(br 123
(pk 7 16 0xc217de414afaae5cde2794dfb2f329f6c822995a5a4979a186b4d2d29854042fbca3d568c5bbfe5a979f1bf9c2d569be27c4e3169838d2e201f38df2d472ddbdd44950e0c4716aa85b1e33725b3b885f0541e8f00a33515b359d2e4bb7d1)
(pk 9 32 0x5dc272575aa9e14df753fe6fbae53d74690275de5d433d955c46947aedbd52478dfca7814057688de13916d3b4f059862d974e844026f955db5489e8350d8e15d4936e38cfddb5dd75d6ffa8b99ff2a78dec227accc30a51311beb40bb72cdff0a89f8907b62235bd45cc4ba194764afa4b1e69c4ffaa916494fa0f7920dbc4ba38105a6f80f4fc150a8947658e51a1b58490ae21398e8b0b7aa7d7089394f18bcaec497b0b7bea9e7356885c5bd528e12cdea961f6f981c2d0e23d6a07e5d7348775a0ce231a1896d657f65e544b7c7462862bf32cedd079adc88d26aa337b1dc5441c9a8330af3530b44be6a3afca4a1150457aab32d18ae10704e6b732ee9c45dd82a843d5d8c4e68e153d88b0f4b4e6d3843ad3ccbaa4b74d4b94d7739bad336ca7552bb3db7c410c6ee9d6cb79aa9e69d6c92d761ea5f1c315d3d8936e6f348f9ffc54f9cbaedd634aa4aac737de50a96ab7be7968e723615c2a7483fb))
(pk 9 30 0x207e1424ec9682cbb457a1dfffa44df0be910882cf7acee9ab6ead09c09c17ff4234d0dc209d5a2f0442846ddd39a9f94305767ae563651dd9768e705a555b1e5de38531782cb82105af52f0db54a56bb7502aecb48e3485e6cc7817be21973fffd5a5da29fa869612edea2d535a5a8646a991eaa3ad2c36c547bc6909d2b5e924df3cb442f63a8653ce6216bfe1a4c56dbbebd63954e55b9b2169764d769a150585e2ae0bfb0a84506af9853d15d2f478852e6b4b79754df8a17519084e9fa89543dcefd9cab757c575ea7a97a3c14cf8f3a150384e9fb0272a2673128cba7a978aeea8f7eeee11c275d394fe0b50d2c3553210968c84febb9684ba1a7e9d5dddf3642ff6169512d7615e2f12e82a56a3d93951b2382d527f2ddbc27a109c110a16b7c939d3d5dcbb2f12c433665cf2d17b))))
(br 121
(br 143
(pk 9 33 0xfdbcea96e219ccce2acfb5dd336a9cd52070dde55b80e5a7ef8b2a86037ffd4ce15657591d43310ef8b59556540f1567fdbf3b370e6ca39e70bd438d88ddf83016ce2d1861a47ff84cfd9899b8280f30fb13d9f6fde839a32a864ac71a437515d40b2d41b885ebd551942f13d3d46ce45a4ab7cb287faf2d0ead39aac160c50cac6c1b66f0c083a845aed8281f389586021d0e716ddc2d19cd65f658ffa16f7517c61bfeed93c2dbcc7fcb5d44c4bfb0b59dd669ef6384773e20a9bdcdbe18bfeea6f3482dff8dcff88e5a1b92b55bb0a91c167fcc55a6fb8ad80bffdb8f24beaa310d5cd0abeb70ddd5c579a2f3cea037fe5a4261f89c56cfff2232989976ea1a986c65f0b7abf785a14d60b16fbe348e63718adcde458187ffc88dfdcb08a6bf6535ba15e64a212981ee2150a378dc42218cf431b1a576752d97)
(br 123
(pk 9 28 0xab33f3b884c5a8de4bf0a06cf8ffcf802141b5653351c50653ab5ba7d1b9f8189a89d566c54333dc45bd6fd94f5a93e4ff7dfb2b80b9f34c703236bf39d48fd67f104ecc73ad27cc57ee4ce7177d6e1b90bce799f34e2062f9fa33fc9aa861ab9cb2fce6ff9bea9639ca6f3621746b260d5bdd8141a456339539916a18c45aefa7d9672a1379b17101aa83509ce5c7c516a1bb910997e8c473e5fde626657be06ddb3eca6154df5dbaa661e9abbe0f336213836d3e5a50f2d45470b425fce0a84c3edfbd5f394fc66e5a531ce5869a18e789a81acfe5f9a7141019dce2d60ad595677c2aa4a63b8d2bb4f9c9a957e4539a3559f1b01d090576c7e20ee553ece30e5eb50a819ac0f0ab891b1ffab5babee2a77630f2c22337cf2aff63dee4cf6613dfad646c71c2b7ada185a7fdcb399ead625bab75429cbe554f91c5abf0189e7ff3a699b99150ce52ae76ceffffc8fdab2aff66150c833657c03d4d3f3f736349aa2759a7de4aa724135a8677d1625fbf2fe36f22b8d2729f54b558e1b81eb423ffdbb8e8fdd59ca8aa19acc40b07b20191a5)
(br 151
(pk 7 25 0x1509d2f841e57e61bffc11fffc5cd19d5ef56bcab319e5df381dcc0d5d8377c6b9d75e2aacca6f9557ccf72196ebaf8a5e7165a98cbc88e3978e4db38b906070a7efed08e6693f6d655db8efb6788d253394c6c7755dd9e5c5e706c6d8b515d777937d8e1ba5f7165bcab33de6b4bdd8270319d1ae86e7fc695bf17b)
(br 125
(pk 5 14 0x27f387a6fbab54ffcbe85062d3d8af9ebb5d71)
(br 159
(pk 6 14 0xd2535f9872315b7f765b1a4272af99091ca96195792bee6ea09d36a606cd31055e8a2986d9453990f128a4d956b)
(pk 9 37 0x12fbc52372cc6d551d5594c2ed94fd5a39e7a8a7fd345445823bf15ff8ee5fe5adc0509344cff8af6905c45e79888f332eef29b5a104acfc2b798f37f76217299e71def908d20b61d94f06da8a28710aae0f02cc42e4a72ffd669988eb446aa33d192e5aa7b565f26986df3fe67b651aee0c3de8c951a72987dbf7a86414fd9f6a2a66ad1ca54df5b06295acd7abf5b9be7bd0a668d84d767323bf79568b4fc2756a8ecfe71efea036eb585a6b08b33eeec3a305af5c8ab5e55995669254fa667288f5738e547391ea6faddecadaf801cecf6aa0dd42e0da9076f3e5baca6fda6b64cae289ea306aedd68ea7e9b10bd8ba8c5a14d6034bc6e72e267bf6652a85a6a9525f59aafff9ce5e42a8e195379dfb410d72c5b3110bacca10b2a9f525f6a836d4520bf7c405fd6b365ff905711a887d8844e406943da11a4cf560ab7717ee8635483ab1399e67ab238689686678504e4f72c14cf33d1c8c542694ffa55c5f0e5abbcc350523a1c2cfb795157e731503c2397f89cdd0f6cf35153983197c83ff5e69fc6c4779189ffea035d719a208e2ffcda7e9a6fd5854342b5f2c4e5e764fd8a1dd7ed280de2a6829772d1b6b07))))))
(br 124
(pk 7 27 0xe2cf9e9f39268bd084c8b109505f36378ddd4ce029d0399d299f1c4ccde0743e49f13839f109c8e2f33caaee9d250868c672aaa2b454269f0386e2f5fec842efa3dd48ffe97ba5f9dc4fffd4515d3f77c8cc6af8455aeac7711dd6c3b85f4419ce5091ffdc45c0eca7b)
(br 103
(pk 9 29 0x1ffcf2a82c2e5b16a66d546a8a8afefd675d89aa45d40d62b8accf798b576614d845fbab57cd323d140b764a6fd81c23bfa7217c62d5ab35545637528b4337e59459a2f0247386ea1ba81c1757b27f516b034febfde99f3a3147316a6aee72add7e070b96c84cb5508b0d62a773bf79b3d473a1a0dfb514a7fcffadcc882c97f3a686b44239e0bff57a3119d8e63f556e782c377eaf417d1459d485ca55b144b0d73bf81ea393710deb7817ab2b98ebfa28fd6f510b92ddcb8dea2eaad5f8a6e5db50c94aa2d3fec53fe2ebb82d767f8f0bf45baaec9f175ba3cb6c731e782c62a333c1d6d9c9a752eb38afb6a1954049f133ff82cc69d378bdd0aa54a5f47babca72b6534162e2d8041cd661ae86e0bb7b2ffec751650428d5a8d23a7c4a0f9c372d80e5a25a2a664b0885ae5d46faf84f635daa5b2ba54d10084ef60abff0bd0a8677)
(br 97
(pk 8 30 0x2a860d25c432399596720a9be45836d1c0d7fefdcf154be90e7bd79b7a0d09ed368f018f68f0baffa878a4262b3b79caddb2efa6ffe7bc625b06d8eea3a459ec6e5fba85cf7440db519f05a8e9f0e4dfff1a73e72075935e79db26b22c694e8ba886e15cb0725dda3596b71a45a8f2dbab55b27b189169d35a860b09c84029f06285456984c8b4cc029f5d9ec5a5b471debe1ff4262a5f515078ab64267bc2e074d8d2de2d5b96d1ebb0ad11dcae00d4b97722cfb3143777d1e2d516cc55e2b4e2a7add1a6b08ecd1509b4e5377d1e2dcf78a9f13a664bb94f78d25b50c8b5d9c8efc43ba50350b65a8aef9ad35b29d39e76ab4ebb4784dd4efaedbc62e2835507233cc037e555165f4d86ebb3932cc544b6833db8836c8b7503a3)
(br 113
(pk 7 26 0x119540e9f393546836c8b57c66e4be776192ba8ab17a7982c275dc2ea94f9c90cd9660799d43ed936f35d9349b2b4a7345e5b4692b139282f3c55651c8a818f7d13ac9b9e22677b05f1d9697)
(br 123
(pk 8 20 0x7a9757d33cf6761cdcf1891645cad6e9f5489c03b9f1b268bbab7d798df450ac782725f3c2ee2b11fbfc430ef355888af98dc4a611cf5512d2e47169cd5a16a30dedfce23f17eb14bf1372fab669dc9a352b4b52ec70dd8130c8ee2550300ccf618eed67104e2b1a130d28c8fbf191ce47b143704f6e674a4ac6918c96fc2a8b6059c4f30cbf552edbe725a2991cfe6b089cafd13c84945a62a586956a886ed55b84e77364627edbcc2ea9b1a8de31605db088b52c189552ff4553b99e0f9743)
(pk 8 34 0x9a4d3be54e55eaac0e42038dc031727f1e75fe827edb8a0dbc07c77ec219bd66194c1a998d2a95d9ed1a8f76c8372a8bf6d939a6dbd2c09e6b1c8b6c88945948f550de977e0b23658ee4a33c27077fc9642174b82c8c61a5d06427f604607ac84c0bfb19d7384b7a28feaa4637d2c971e9d621844eb17715b78a2fe031881c548e10c3d715836ce69f39403a92aab48c5b1750e682e9a1a5bcaa61b55b35619743553b929d6211dcf7a879e75aa916f28d29f569d78ea91089c375b92fa311c8c8b2d65a881eff380325a87d63ac299eefa384ebd0baa51e8d419cdbc079b2aafc1646cb25ea5da7d8e33f58868f25f8aa4c601916977f137aeac588899c5c6f679b2333aa8ee4ad633bf99dbd36af8442e8f63b8a6a88eebf6592b9))))))))
(br 182
(br 166
(br 156
(br 224
(pk 6 20 0x25f45b8a30bc62ea65a98268a1126eaf27de55e4dd6774cf0bdaa4726ece035ea8a0b5a2b824cbce2baea66ea72ad9fccede5fcb8622a65f243495eb0e84cfb4315d8f)
(pk 9 30 0x4cb905db29a0d375e17b4eab3793354f69d5afe26db78a9fc2fe2718f2b51b545c557ae24ad3a660139558a1c90e8d36c2f502d5bf26a105713fa687ece7fb84df4e84c40e1ecc9a51af0bd7e4874622d082f677f6a9c537b623f5fc25b7a3e5c84824643fed9c976740ea6e20906ce26a4bf1169f5f8365ca6d554f925c12b642f28e11921d09374be3fad99e6d98e115ca8865c477e5feabca493490de2a5e2a1261ecc8e37f1230b12b521aa98cdf395287692ead5488225e5b55eb6c643d3b853f7e96aeacb099c874db17636d0eb850e1d7a2b886b540b542a8e5f96a01ebf69c79e2afe5c4787ea28854cbf61d456d37ab52e6f8b53f90a431fc2b1a1ee1b31568c90d7aa05aa7f578ae53568b5659bea2a5d771330e5dbf29f175ff89f71479e73e5c066faa5d453ed46cca6d2a4be59441d0a93cf2179285cb62b9c2689cba7c57094cc8b2d83d424a46ea075962a636711b8a3ffe4b8ad7dd1bdd46a15ebc4f65aeea345339744380efe9953f01dcb4ba49aa243c7dfe834ffa382b5331))
(br 192
(pk 9 29 0x4db116ad494be174d2af15ae7299cc6e37e8d664da2b43b4e02fceaf47e4571188fc40617e32fcbfe3792fdc699cf32ac35fa23ce24492fde5e2a2d066ad5476eabc2ee31888b5d1175bc4bf99a8a2bfcc4bece2bd6bcaeb4e4920cb92edf11893ffa91355e259623baeb150197f2e79d776e742a57a3008eee25fb7c45f1b553304b3e9c46e37137cc52f389be2a1176de5faebcf7fc391396159725f5c135a0315f4c35519ff6a9556a4b4e72aa53a12239afde67e357921c2f2e037f3b6672a4b01a6af53a978ae6fab5c4252fb475e74b8ca0bd053a9733f3b5c49d5ccf4e8275e116afe89b49cb08334e50b8344df9fbc0c4b9a9882a82eba93886d863e44db56e7713976e3872d7806df08a6c4db191bd97d71dc942f121e5f8cd7231508a6d342f4ac053317f7738d8f6c2bd4974156fbb6bb844b159cd56a66011ddc7b44a5d9731a75db63a6c2f54e5935c6315fbb64a0d5d725d7199efc2f171b29402830bcca3b98ce5748db4fe2d53354a682bcb98f90aaeecea94e8b532a0d1)
(br 200
(pk 8 25 0x26692c9aeea3a114d0985cdf65a8ac757897882f7aea8f19ce5579bec747b8b78de53cd2efef2ef51be0d47a846fc73548d33618dfc5d524a8278c3b9cad3b54846f9febcae042fe23a99984d7aa3a4bf8e17515c604ea4e4fefd21139c57f21203f6fb4eca7af4b17522c2a85c42f47a7a97b8c57da0bcbbb49ba1d930b92896bc172b85b6065dcedafe241af2ca78033572cb2e8ee8db344a9eab00ff2ea5df698ece9a658efe4bbed3cd1b159ab5e7ea7e4b5e84da1db3d611684df7571119dc81532885e3f9564c9a575d12a48df1729b5594f0aa39b71c1a12dbd9e67dde22c5ae5324f571817ba3fed8f97)
(br 228
(pk 6 21 0x4c244c2f76c8cd3ff8352f11f8a082270e437a9fdf97482ed9fe8a04af4ce278757aefcd1e2b97f44a3b4b35157a9598737c92bf30c82da4a9d2433944c1b2e5fddc13cb75)
(br 212
(pk 9 26 0x1c54cd7e3ce703da1cbf135d11c5e035c2231725f8fb478ae233793331b64a72668e9dce029aed3946dc70311aa46f471788e31c28ee823ffd5f49109180d936f3ae7403da61abdfc4229d37ad2759c95fbdb4da6a4110cd56aed10037f04f6d11fd24ae55bf3a337d5a5da24b71abd369af2d7638ee0120975c9c6470e1124aef9afe8a3faa43d2a56c1b6cfb7188e1e937464b4ac26e472a72a66d0f2f89ba7f5a56de9b2a75147fa22ebfce9c899a8b7c264b23366f76a4312fa399eed99574a836d5621fd2ac8ee447f9a986bfebf9b40c927917250a92739b2f2b3cf2392ca2e3848e7bf04cffff7189bb63e5cce02b0ce566ffb5c2f3789abc38ae320dfa388b87e09dd143843337f0dfbae3a25d8f28b8d52ff95c511359bffb49d00f68c774db5af149d7f11afd3faf274debada41cf28b695ca9e2a5f26bfb39bce571a3e5c48eb33e7e2f2520b4db477469fc588197eca01996e8d917a58e5a289f6a959a3d335e96dae6f3f80db457f998eaf71b5ce57e6f237ccff3a3685e619be79a8abaed82b7ea998efd29836dff46b6905742e496b92b8c0bf1c926f98f5b7e5ea59b577c505f6d9ca031cb1e2bcbf1)
(pk 7 17 0x19d2e24e5aa4e5166f4d091184a6aaefc0f04f68ce25f8f8fb465dc1768772b9b65d3dff97e7151c467fa2845ed2ebcbc53292dfc8d5344094bead46122bbffdfdfbdc67fd9d2fb448ce99ea4468e1e60bd4445bfb6a8ab32fc4cfc67a8a2ce537a5c97e32bc8eb6ae813976fb5413668f157))))))
(br 156
(br 190
(pk 8 35 0x67bfe755c86f21035a67d0ea04d883cd1f67150fc972d48f5486db2c973fa9c87e92af2a54daa4861323a7cc38bbcfcb8854caa4584ca736f22af9b615124b91c926c4a63701815338bf3d2ed515d082fdaaf849336f29ce50497a292fc4035b53c8bdb65f299ca129c06553784abdc54531136e7da7bf092e44d3ba9a9f7ede41b6c6de785521b3ec69f229b6f212357b24a1aa0aeea73221172ff8a72255a041e96a0865f06d9dc5de6da49bc25e28271b77e128a8ae8f714dcf06d81e9a766f9c375698dc51e2b8485e2d5354efe4db15471fcc3cb106bc1e84c8faa2818fb19d1c90fc8cdb06d83cdaaa6698b6db197d1eaf036f5457314624b684a7cdf356fdc4aa1bde8477e4bea6033fb2daaa2f5)
(br 70
(pk 8 24 0x25c25beea53ab7cdc8e2497425da66d4f1bfb267998552ecea26f8b42653d9822ca7f374911124a6abed8867c26de1d674485d51e3123da47909548b51079a09450fc92ad714cc5ab30c7aa3c20590d09f34628b7dbc41248c554433e3d092ba54a7c88cb3547aaae451ea2dbe4cb3676a3cd9313f7a988521e43249c92de5967f37d7a1bbaccd452084c2bfa208b8770ba6ccefe035b06884484999b6bc882241a31461894c3cdc6a426eeb8a3098b490daacb750b882ea834be9a9b71490828cdf69c5ead1c45edefde65aa688932e37c78aa9f0ee4593e92977ef395a7ce676f510a894fce5e40d4cce56874d243a9079a1bf)
(pk 9 25 0x12497cafadb0b8873f8453a94ad4886fc47e4bda288c579a19c21d24029d4db5ca99fcad8cb5e5f8296dfb76c576d3fdd11db45abca4201db7d4a624849a2b6a329abf88b6caafe3c2bfcdc9a572b44832db4928f95d7972c0bca9fdb5e54d09715197c8612f5e09bba657a5eee0ac2a920597819524ad4bc8b642212085e6f2ad3857ca24dedf89209baf28320cf32a5fc20aacb8872a483b46d739972c5a810f52624b8b44282f37318b518b7cf2a7c2669dc226d94985329534cc412830e8b15d5c2f26fcd12824b7e4fda685e8349051febc550aa1da188186cb7e8cbdb608726de5af55601bf8579f37b6b55e516bdb6c403c245a9fb18db6ea1e61059f4d1b76ca6a26f970c875dc4146e741206ab0ac799f2cba62ea3aa3299bc2f5fa484dd2184a7f540325b3b2c2f5dd1ebf152094dc4932e67104de9267124b6b85e729cbab2d3a842375bf76d1fe434f651a88828457dfd595efe00fcf7711b3cf97ee4536f8cb49550485fc49f219733a373a8bfd)))
(br 226
(br 190
(pk 8 25 0x4f85e23ed4be12f9823b9438db549b57f10aa92f95c0ade6d44c6fbd2fe6d9f32aeb04f926682db3ef142633cdbc3b4e06b645e4db1738a7cc28ae5eb3dd8c3fed760a486677f69c5757bc56a977709c5da8c70b0e17d4c4762a30929720cdb5e8dc1188d161aa91dce5f24957ae9fcaaa2a5db53e6f86e9b6620325f0a94ef142ef223a7d273abc576b90e112030a91dfccf7a7144bf872d40338a370ee97c2e493126d855b)
(br 195
(pk 8 24 0x1bcba487af5585f1bd04ab492f47a548b4375143f4384dee5c3834f376f95ebffde54a6ef29524267bf5e8c4af2d78a8ed501b526f7f0c57ea32e2495c9721207e8f692fd697e5f916921119f0fd6ad57892deda4130edf5dd544dbbf5497742bf65bd00a68c4e54db01fcd2e921786ea25f8b92edf17a9b6af008ee1b80cfe17b1a8f58aa1795c7f2388137ce551090185d2f8e23da22eb410e833e36b4ef28c55284ba2eb6d2f9b56f394060b8df6fa23fde8fec73cdef42ba126dd6a310987468269)
(pk 9 28 0x5138a174b9c8de1cb78877ec07768d4f817f79e2888adfde5a04b7c8d3e02cb887ba16a485abb1bf36df36aaa53e4bcadfb11e3ed13e958be9faa55efdf960df769f24b5576fc17d1bf7fe82fb3a089f61ad97a002de62890f53e03657c68c11429b600dfad92523f1b1d3f2e25f4642973481a4918a139d8eaf6f8af54a567242461124f18b93d0092469677edd0de173155273c6c71e2f187adaaf4cbc9a6925187f2acb84b7f498cebabd97f68de6fb6495753e3f8bd12d9891cdb6ab5706a34ca2786e11cf3391dc17d5ecb6abb90817a4a56baf44774f34406677f08e7fb49fb785c146b8b97f9ed3ae9c694572a8de0667da5fec9ae491b97efd5115c372137caacf1bf645f2e0be82230c6a4372aa89bebf30f765eb55ae17ec9562f82ecf3e06abcd5ce946ce7da5eaec0d7417d040d5b60a5313d44bbe70be875740d974bc0dfd3f801e8c34e4fe6290a8a5e170502d79be2ae069bea965adb579ce4c488d914f0a237e9ec67a1bd600bf59da7bb33f68e4a703a8216aeee36d2ab64bbdb658cfe562469ea495a171bf4aa1b905567f37daeb68b)))
(br 96
(br 70
(pk 9 29 0x5d71e7108091e06724d7530c84e4e3a97ad34d2f44d5e6d8e677f0e5bacf25abee2bd255b6018d00c5a2f02fbf31455b509ba96d449b8e6516af44b5dce9b05ee46f0125145bd53c0d621a7baab12258bd5f2e9bd3405188e7117f6c094672ff8037eedaadc494065fb3bfe2f4da7a773388a74a2678ef9cbade2ae7d933530efa1ccf9726d819c8a569771a388dd4b4ab01abebb7226fbd28b90d2bbc768ce6fcf2fc4cb65f953926a3172e9ff2cd579e2c63603c2aab9ce447b5771093c21a957c55c42ffafce53f6ab91532ad4e67cf25fff836c37475dc58d5bcdc573feaa78b2b11e3ec1e603d3f3fea6afba9cad953d337f2fca7c47f23a28697133df9687f7371a45ba1c1b9c8a15b61576ccb82f6d6d57aeaa9723c61c8cbe8c8b4ade515caadaba6f37c373fb8c5a97bb49)
(pk 8 26 0x1377ece924212970b1f372ee5fac42692f5e2bcaf9aef4399c5f0b693c626f7712e542eed89e8318b7e497ec629dd765fb292c81f8aabb06d9bdfb4eac535a1c0112e3cf6d96d8de064b2dbcfb4e2da676c95254bdd021d192e17d794e01fb5665b122f637e495dcaf219db02fbf61b3844df0dc468445aa981173ac06976876f7ec2c51d1acc69216ab3f39be2b88c6e9588702216f514a69749109762f01f517a036f8f0edfcd256cbf9e9a79569715c9b68fc89295a5fb4f6e867f98ae4b329286f7421c15ab52e6bdb496d22f03cfd8cf4779acdd42b1ee29594c06bbdbff))
(br 206
(br 174
(pk 5 17 0xb685aa5d951fbf6b5b7e7f395c6da1bba89d5dba803f65a311f1256921575cfce2be69f)
(br 70
(br 190
(pk 8 26 0xb9bc21dc8af59627c438ca3c5d26c55dc942f2b569a4f0ebd0bee47380c972438080c2f08f52e886fcf628c174a6763751e6db0129b2d6c3297e2e1297aee1bb2f49baeecf621dd196d06537231b2955364b9db22b86eeaeb0bd060367ae96ddc29765a5e53492e816f49f8acf5db8a2d91a7abb87fc8b2c3437cac69e7722e2011dd18c5bd75024551bb6ea7f5b1188403745c17836d2b2c0661e5c04a2d1b92996d8a79eec5d67e74bd871dc376580d2b0bc8b5dcde9212bbf37af5773ad8b9d97ad52269ae1154bc1abb89eed98a9e8fe0efa79cde0309ba2eb9bb886e035ea5e4b2ead233a4821c48ee9785f0bda63b7a4f3db2a2a5d046c8ab3d8718bc515c828d2b752980ce5c417cbed)
(pk 9 28 0x15a61cde3124cb93fa292b464ff2c97b6c6fb140f3bf11bf79be5565a6dba890cc4a8bf2b76057392bfde9fb680c82ea67e458e5fdd83cd33007ee272239a710bf1a7c48249530fb46836dc60dd1babb69a7223a0f3007ee24169cb6ff79d625e56c2302f7e5537f398e5b7efc3950acbb89fbeee7974388db52c95e583cd7a9f65d27d16e2e37ef11cacfe671738f9117ecb22d1f504a9e72a89e0f351b6721ebcdc4742ea2a7d74c7bf31f897e25e5c6ea95ad9c8916e295b79d48b26d9c537ba92d8db0bd969992f91d69da1de6fcaa5371a57760aba9bc2f4ad1b145fb91bb6d20af445b8b7cb82e97c1509cfbf4d3e6de154aaa45706db8c3d4db4ad7b8705c8e876217cf9ca7287218a92d98a8b67d8ab2c9f64971afc1e60927f2af1401ff229f07717f10add8688ddf8d264f67f7ef2ba75f525fda5ffef5dd21b2cce62729768b2ecb954df05d8a9f13))
(br 190
(pk 9 28 0x3b777384b5c2f43a0ee21d2975040d25379c81eeb2a80dbb3d3d8c1810f9edb6596d89206da54bc02e295abcb6d0427f5887650eddfa8ad578a6f4acc7a783490cbce5ecb17c0d9a087136e9a6ca1a9785f7099c96d76d69ebab8596eb188ae6dd2617a56c981d3d885f2f36ddc6c67128bf6c90d7085e314ac3159cbacca978373c9e603db52f035c751b5312593030822e0d4bddb253b603be55a17c620d10e24dd94db4ce062bddc01eebcf4d248357ab6d2f01cb8f3ec4945b6986da5e5311ddc75f16697711cdeb11b797ec33af3ceb2ee1a2d6561111d7b1422c5e6f0ddaa5b34f6baa5618accf37c6c062ecb6762da17b3daa97a488c5f4b907641dc25ae8cfeea1dc042ecb0185e76d96170bdae0367ddbe64a00edb034c54617b5ad79d6a616f3dd1bd7e0db7565aee170bd77a4c3b99e920db65a56b855a122f88ca6492ba5c6761d7e174617a7c9593c75123705eaa835d2eefe4be7f37a48eea2a5fc81784f95dc94fe6f92fa492f95116aaea173783b9242f9c24deeb74cf97426b8bd97d2f9c2f3780dc4e52bda91)
(pk 7 23 0x1fc2a21f1dae5b7d40312179e2e715de478ab6c2ae714aa8d1639197de41b67f2fd16474179744f1afcaa8a1e9ca45955c6f2bf78bb95126cf50acd16a23af2de12bc55d5dcaa687a72baa1011d4be9b77f6da8a4a032acf6932aae94c5771bcdd806f223419d33adb20ae8ae17d3b2b0d7462b95da2493b9f2c458bb2b7ebd1ff8dc88dfc4bb9d97))))
(pk 8 23 0x3480e8b84d36d255a5c810b8a737ffd40988e3fa9b9fbc63e53ffb513f6dbf53ff986932c3197fd7ee7a379ff26ec709f318ad92997b57eee8977fe7e567cdb2fde9fbca95843dd86f311a5fbc9f92f3e4b989ffc845db25eeaed9c6fd325f893dcb249a8349f32573e6adaa2c1e6bb1572cd0fc8402de5b7571abc922b86b2e6ab293f72bf7133b3ed2f9101e539facb079b39256d2487e532ccb42204a4df34dcff924dea2bf2d469925db29a7bfa72240957ff1275490cf9f96ec299022d2da8bacde72baaf5faa59629ff5ff47d83cd772b4fb))))))
(br 105
(br 217
(br 121
(pk 9 34 0xa92a7b09bff5b3fecbffb3f6d775eaa52f29bf69ad533df9e554d6b9e7b12ba150c4be85452a8ca94ccf7664f3af89f2a0e0ba8fca103a8ab31684387bf348b10b41d7e2a9afff51e6ebf6d6163978e00e8439bdec75b90bfe66e8e6c4f418b788bbe506071516f395764cf673db55745414e515c5ae2afa6cb9fb639ad2f7663818f6e4b7207e2bd58e398b41cb614fa8c429f506d81cb648fccb1afabd34cdc231a5c4cabb6ac0fd2b05b33396dce6e1706a8d2b4bc2c262103aeca8b166e5bad8c26229ace680e8a82c97b2843184c40fba4beaa1a97635161a8bb1bdb3372e86821ddd5e35cd638cdd6c3555f622ea5f4d425b3fecdc0f9dfb12f96cb4f37ea4591c692ef103a135e821b4fce4bcc4e5777ecab931ff8db6c72edb3e580e03adb1c0c58ae906bac241857ee861088d855245b8acb6bba6a1d32abc835dd35d726af99b99ffb5e99edb517fe32aab1c0fe40c5b505bf79e2a9abd432efe32f651afd8b4b1039cb3955e5ec5ad4fe422f)
(br 124
(pk 7 22 0x359188f3844aaffb8d8e0bebad9973feb3171963ccf211ddc64734fdbfeceb64bd125dec3bb8db2bae36391d332113ab8b63579b8a8ae45ce12ed4f26d4943af469570609172ecb844abc467b644b912f9d8e021dd45c41c15a22f)
(br 109
(pk 7 17 0x3b8a7340b5f850078ee5a03395356db59c7061571a8b1cfe72cb9ff5f872bfa34ca8f138fe8ddb4edd2e85f53c3feb84bb65dafb1cc541a3db217d0f3c0635dd46bc9edc42771adb5498a5341bb69ac717)
(pk 9 39 0x4654474e55596adc969b394cefdc50609178c576bd09cb68f05e5fe74daa668d315ce17a13d824b68359b8aed1e99ffc9bae5da267e3975472ca267b5adb3932aee8d054d5491c6aed85e55675e8399c5c555d7f1a62fea2fd36866b3f9edff32af42f5f16212ab18bf666e278080e060864785c144e2baec16a26b1caff2e4be7f5e85d1a8315daed396d1eafaedd5c4f63f85e5c2da2cb549c58a058199c1c0223179c9578cce01289dcfe220ead6a2ced3df8d2422b954620b3951f2e6c8247645e1a13b2ca99eb5730bf617d773957bff1a69d03a2d774ba3dfb314aa72af5935b6fe3fbacd3a916a2021681cb600fc703df918c45cbf02f4601fff6cd3a18ffc67188c162d23a7dc6615996d5f5115daeea8b5da868f03afee9ff678c5aa2d79566836badb3946903aa7af54357d76a2a96aed94780e2eeaf616c16fd89e83397fea2bcae31a45a556381d451eeabf65b299d7ebd09c9f07513b809e5c842f05dfa3d52553542e314627a0d3afd8c5e3036e88f2667f6c0d5b33e86650ca84775d794ab2334ee8efaa23d94d2d97f6616efd57388dae9ab32da3c85abba82d48e7a8627a74cad65e85d2e655d7eeec4f9))))
(br 224
(br 124
(pk 8 25 0xbe7a7d082f7e99a15dd6da56737956613a3af4e738578cbf65751348e5d17c470b50cff89cd6928c7be27fc840469e771baabe72e29bd938e380f5e0abfe959ed7a138aeafb8a197478f374ee02cba848faa0cffe73f6e24727c4ef2a3c8d062796611d4cc548f8a7ee93e5d4bff907b26cde9fb31ddc479c637ed759d96fc6cf14cdc88d1f5e05a3d54d3232ab8f1891c534eef2acd1e0746b8dd4859d062f)
(br 106
(pk 8 22 0x38b3857ebf8bfa6b5de57ac715fcf2bf5712034ff9f9603f22095fa35abaf506a9796381caaabea7175162922e67d94782716a56ea1571d1787f47760905bc5fc2f5ea3c16dc2b9e4623adbca67a17972283ccf6e3cb9ea4cf45df9e5139c9c8817f699a115de259988ab968f57854620e7720c545747b8dd55272bb57d1a0a15ce5513c040d212fc2aacfe8d0bb38c53ac5)
(br 121
(pk 9 29 0x13cc69f9e155d6b5489779b13ca60a97974d45732bd886ad6fcaaaadb4272bb1e4bb3cca7ff2db7929e599ded6e20de50a5e5ad95d87b03d798aeaf807cf3d5355ff0712b5894faa31089f42bb2b8e7b114f1f88d6b9ec7298f2833b6aa84ff9ab8c0f9cafd9018565fa6dacc718bfebb71299ca83156c82a6cb97507ff42ca791666e999767d7ac751439e7bd88534661a660bbbc42be502d5441957fecc2a328a84d775e957fe83279ff67856bb1ffa294c62f2cf47eb60cbdb22ffe54cd01e5305ce391e20ada7aa59f6c72d8aeea0d4f4e3450982c14ffa9db81aede58b703c62ffcb9c53e97e301dd40c5d4be4705add334b88f8e7a8abd19bad810dcc6affaa80ce5391a7ffc1ae3a1c77fe720e7ffd8b8cb45dd0db6fe11f15dacc62b703b8ddb14fa85afe0b6799fd7e6bffbd8908bc32f6d9ebbfb)
(br 109
(pk 7 21 0x11afca4d9ed3314f6e34d398070963918378afc62275d2da3c3f86e585b3a2fc0f97116f25b7e9b3d9ca033faeaf42d55057184ea92fc1d8e8f4eb58bb7e999fca68318aa5c58eed84ee317)
(br 85
(pk 5 18 0x54f9395de72aa66e35eb5d1ec775714d00b2c5477)
(br 97
(pk 8 29 0x4e07279e70271ef3b0da781cc603338be99a612ca670a67bb12e2e1ae735b8a69c6c34781ac6fe0ea1dfc77d3ce66e0d47b8aed3d4d35abe1a8181d2784f3488d332df8918bc891551223526e8d56933c6a0e84f4581c07217198dff3ba85d192f2f03f9184fffc9c62358df8feaa1dc2416693cc1c588879cff8ba3dc5d407db33c17972dc2c8c2753023458d4553738435f98c2a2e0bf181d62123a6d68f7105e5c02b3d0a3dc5621635f5094bec56719fc84f697ba8f60e245ad960b23d70cfbf76f4d1ae508603aaa09b7058c442f65ff19cdc7b618165676c1f3a3dc5d4a9e170300781cf45e77e138c5e56e7b7181d1ee2ea357ce255f11c217350cdcef96122d603d70354d2f0346a0a53189af53c03d866b9710e32ddb5be701a5e973585e740bfb)
(pk 8 24 0x16e0ee6a644472bbf57caa7f11c1ccf34728b8c56d8310bd1954e55490986337139fc5d896c956fe21a91dc2f3b6aa213f83e7ff8472fc7813a14d2aaed8e7f0bc628f0bfef17e5b6516a685d1e178c78c05cf66ac54184e7f6cf51228fc21d0e85f718c55f7edd45a8f67a7a7f0b3fed65fa0ccdf2cc767a69ece5037a98a31cd4f62ee335bf72e674b892bf66abbf25d5409c4db9ca23e3034c412015b04a5f573a98a8311e73aaae9a3c4be79553445a318a10c367bfc70041c0bcb85bcfcefe33a3ed881ff6d6da688b1771a3c170163bab292ed957c0ebb8072c3141cc313dababe8371baa8ad95ba3c5a977b1b2e3a2f0137aa3a9b6785d330bd56d74e1bf479ec0e7fd9b9dc0f)))))))
(br 203
(br 124
(pk 7 24 0x1330cb748b42eafd80b432e09348263c12aa9f02d66b667e73db8c9f09a22689720bffcd6a1915aef9e4730e2746a7d9d1e99a8b1d52556aee33da3011ddcf5491c49c89eab69956fcbfa29f57855167b469dc391ffb54545d3ee375711a41c67ff93f2ee3086722a55638088cbfa22f)
(pk 9 42 0xfd8ee8d1cd74b5e576da1c2603d66725579baf4c51aa0c618bd777ec98cf6b9ad95dcca241352bccbb453e2fc4aa5068d5ea8aef528e59edff18705b65aaa20a24ab2e51037189f5ddd1af768919cbb60171548b8216cdd22c39754496234accd3bb795e6ee3bf0b9c62f1897f527b04d14b9ca7f3865eb962e6d0ec9a8b8ad03f419a6066bb1803d79aeae35b6353976caaafaa4020e05a270721674d25f8d1e553a8ab5dfb362a19ca161540d1e429aca4d463590895eaa42f7f04e382f48cb5b515cf60b23a5fd511687feafa8b8cd9973fe4752bb2a87f173df53ae399c693145e2ef3a8a0d74c7967fcea2eb63fc784601eea2fffb8d7566bd154ee9d514ba3d537e1a477a188cb375a9168842190e630bc16d5a8eed7bf4588eaf5451195c426905d7b3e757f119ad54a2e39d4c4bbc79b22d2fd95fb4fbadd8cf2d7ecc55dcca2b9559d6c8f21ba27c83588dc607e2fed91dd6e5b46a8a747f9aeddd47af57e23cb54b1d064d179775fb1450c1aed9680da6ba13050b8aebd32aeea91265a98d7e4c9b8c12bbdf8f3b2c7bd97af))
(pk 9 35 0xff8ad99cd34a726efe09377fe1705adc5700abd47454e522b4ac9ba3118950cb5527223f2d3ca3470475521724ffd408d7c89c9ca03d9af401f0fff394d6d3391382dfb50c9ac3894e8ff2b3ff6e53ad8ffabcb5662f11dd67d8e2d91d12cc475259f5169b1639441ce4aaffadc92692a5d492456d0e33b5abcd88a72a8dec5a4c161a6f5e547e471fc1b6272ecfa5daa6205154b6ec5b16d9c6939ffd04ba9f5bad43bf736c6245613a8a3fa2c6599a8609c5d7ad5db23ba3235ef143846ca9d39050bbf6a1a6b576c8ee03143cd84f85efe8dff5e844e6030bf55482f553145b2309ca8fecf0b8ee03d713cc075aa72bfa4974ee17bf662838b62b99fd57449067512823f93cd24d6f65d1509c2f970cbfbc7e218e2f5484fc5e5502456bace24838e65a1efd5ff80e8e12743adc5ab60b56b96a8a72a97956ee4469f370d547fff205358d796e21517dd82d3b80e2724d9817b303f504e1724b559c8272a68b4c5970ee0bc6997a25d255d453ded522cb11551b1dd42f33d0cf33669bad125ebc25fec57e9829940f6b1ad6c79bbaf90102f6c957516d1994696aa089bf))))
(br 203
(br 91
(br 135
(br 125
(pk 5 13 0x2dd9fc47f8f78aba4e85b396e372ea091e629f0d344e20b21c2e2ba13f52d)
(br 116
(pk 8 29 0x1da4c89476bfe9f2d91aa4aa30dae64457056da6113f3c0e8ef43169552f9bdd53ebb30d3adad743a4edb7fb1c49badb0ddcac4d7c991e6f1cdfa5f30d0eb266da92aba9876413869da49f769412f7c530caa97cdebcd3abb7515fd1aed38db649b81d64d3e0aca18685b1a46d915e62c675fa1bd788fcf13dafd61911786473f5c4f03a58a75fb7fdb20ee2f4175b18770a7ea759463ce16ba9555efdab1d4b7c9d4eb7a6f03)
(pk 9 31 0x298e49e05e77dad7478e816e970ec99e061b8e28d6ed763ba86ebf1aa8f691ff7213b6a09b41b7e6e478e28271da8f10daeb16733ad9b6ec5fb9115f88adf8ee2b82dff4689c2e9f5dc23a8c9b6c616ed4bbdea0cad236297e8203acaba50f5c2dea11dbb6386e6dce0333ada38e38717e8ef2fdae991b7722da54e7514b36296e8cbfbb512de3c11dbaff8905b5639b100d7713b3acd76a26fbab999cc4e22d75519f1545b475d9be54693699309d52a1b64aa8d85b1a5078acdeeb16b6956a97877bb986e414daebaebb0b877ce62bc962037bf4c09e3cba8cfd8305e46c567369688d064f23dbe01ad806ab5609c72c7919fb34aec8f171bf9c8fa93786e37d6c37fed442757a0882a2ead7152a91b896c5abbbf19ecd3e349ca5547babf66567f99d0e4dfa1af5ff54a3dd6af8dfcf2a995e57413ed7f)))
(br 185
(pk 8 26 0xe3baf781c63b4df3943bde954b6ea18c798c6bdd7f7e85ae552678dd7e156f3146f1701c0ccac7195047bc23cee8d32237dc85cadd32a95f31f5a197e8f3cad67de61efa1b26b6d9f62d5bc57f3e5c55378dc29aa5b73d5f56b8d3ebb35a0cafcb9543737baf58e416baa3d0c62f28d297628cf6347843750bea912affada1713cf7bf9432ae39b6ac31d139ac160620f651ae347955abb5ab1c6f41dfbf41a5314eacfe71cb936d8a0a03af3f646e86ab4689e822f)
(br 195
(pk 8 26 0x2e7ff4c8ccfbf42bcd3f5984ead517940f9c5757cc333c0d1e51bb2b46e11efc6921236f38c690f9b56b9e842771acc3d5ddf8378f2edbe2b9d66fcf8c51deac5e0bd0469d69086e0b20a3c5737afe5c1b98d1ae310a34faf416ab1bc0d3a972eee96d5a6503aa8690c519c61dc1db55dd6bca139c71e0b2f5be470007fff466f8d2bd30c27795080a8d5451ad0319f68443c6dfb45bc7)
(pk 8 28 0x1526bd9a7c066f7946f34ab5d467338b83908ee550bd5a0bc6e01eeeb85517a32b442016ff27bcde2e618aeafaecc672555e9ad521bbc83717b222fd18845c3b804c8ab45e6f5d8deba07db2f4cf17ea26d8b42d67cf461381db20302d1ea32ad68475be16deaedd76ffc6f7fdaee31696de48ebf2105e2e0be75e8f7bfe061bf9b83b9becfffa3d52533285cb61bbc9f31798a47d123afebc1ba8abb09dfaaf7ec5af2cf5d28a2ea2e347bfa7475317ec5a61adde5b479422f2a9ac311b96e0618d682fe3155b63c2ce0f7fcc5e42e2b8b53e272f4f22e536c80cf78282d5af14275b9c63716e74e837052aae8376faf5f8df5e86ea2adcaabf130debfff817a197caaeaba03718b51e5c211799ef4e2baa3e86232d90bf6651ddb5451e82c7))))
(br 84
(pk 9 31 0xde015db5d3e5b478b4272cc5affaedb2835147b8efc0ec7365ae4620dbeec245d2ee228b8d8c5a13b1c8d810dc2ee28f0930d5f397f35c27a9075609e075daa4f6462d0dcb62385da5dbcf9e5502e697516ffe97714786ec7090d2de550316d0662b3e792aeeb604c318babadb76c0411e980b297ffa1b91e3a846ae6280b1a8a74aa0bec84f2af3f2c00a1c71539cde650bbaabe22f3dfc139cbf4aa0b3fc784f0bf18370c437e311d0bf4ff859551e2adfcb854e712af95544efe4015100415ae396191b69b1a7449fc016f34c34a3c669f901c8dfac74fd45aa096f3f8372c7fdbced3af0637cbd795a72551dc8c3ba13de7cc4c8f83db2797888b0f48ee22a968276faa448c41689dcd76099f64c230a422ba7c62f3ff20d9ede048b54eb3189a40594dc8b75c16a3c29fc69971cfec3b80e04e578eb407ff8c43be79ff599cf6a7b548fdd59caa5ff422b4b4629f1dcad34aa5936d416df357b6c34d4fce14c2faed3fe579c4376aa3caaa2c1896982c0ece0d3ff09ab04fe82ef669a7557fb3f57e07719be88a9b267cf973fe97012bcfda33b99c26f45ced41)
(br 174
(pk 8 30 0x3a9555ae30382ef6fd986349192b7187a34bf662a7e04e54c50b9cbd61be72be160f72b138507bc412da75dd6b2b75c67e7f215359952b09d2f47aadaba0d9e0a171a4aae37503b5dc6fc33b0cd772dabf6ba0bda7103b717f7439b9357ca5f4fbaa0dae2ace2469cb049cb5cd75f7e9993ed7aad0ee8dc6ea34a89dbda1b93dd72bf2f2571e5f8515cda0e7181d5af66deb04aa9b7642b41deedd7603aebf92b170179fc4b73fb14db5f431e5161ab26eb75ae33d682f692b751a42954baf37eaf97)
(pk 9 25 0x1c590caaa93883bf55a5b7510cb88689fa374fa868fcff448272aa58ec86ea7bd1e6e2bd5f99c82daa26d1dca9b6bc95f93f8aaf2bb962bf885f5ea2b049ac2a311c79b57a37d1d511afc54371c4567eb6d3742691db7ea6ebaea3529c8e9585b6a3fb68f6036d738298a39ab5c5faaf4f82e5cb6ff657dfdb8ca030547e2aa9790b84b1cb6e34ac859d7e8f511382b7eea6f8d2b747b5ceaf637d0885d40ebf0a33e7d0c3f9aafd5e97ba37aa884542e0e10d28b1a6616b9cab6db26eba50c5d8a09cc533b5fe809db522c8e1742bf2aeaa29be8f2aaddcc8267ba88ff3efcdeda5f85f395a69578291eda0667aa88e371bc06c51ccced64f89c17fa5fad95aa922ce530de410efcbfce6f059553e4384d2a7120190a5d9d931547aec428f56bf80752b703936d2e636703dfe586fafd5262a7d5a131a51e2462bdadc37152a81cee671ccee67d90b8298abbfbb3))))
(br 86
(pk 0 0 0x0)
(br 210
(br 98
(br 166
(pk 7 19 0x2ce5f1ccb2aa282cf6ce03ea96c31dd6735a5dfc5bad026fdc95a12e6716f3aed13fb4fe0a173f5ad9d1875cf37ce6bd56b260aa19fc5726eda24568803e2171522dd57e22d7e24b63991abcdaff1f8242c7fce3fd12b41cb49f27c9f4b96f3cca25042d4fabc060a2bb69372fc733f672b)
(pk 9 31 0x4f4a2bb75bd192f7e65fd1cf891b5b17727b4bff9993416b6935dda64f4d5d54085bbf47315fb0d209bf9f8ea1646da7337db8062ab597e0b6d3142e468edaea8c569e0b5265fa8a7cdf6aab4372da3cdf30d2a7752fd1c0bf3ea4ce298a398b82d778fc469b8f673717ed2b37d1586900e88518712462b5186e6fba9fd441e6d373051be16238388f6e39ba96e5664ebcb43277e8e23eb2fdcc6be2a9050d6ddfa6f293bb11fa7e0b2d68722cde0ada34add1e6da80f36f5fbf50eaeec9bad4e23e432fdaccb75b682a9327ebc82fd98b661d6db9d44b4da6905bb4da0ef2fd2aafeb426d139aad7a1bbc9a57ead6f757119ecc2ce467abe9aa963ed797eb584ba2459be5503ba9bd8e637e96c375f98aba3db93fcf49eb6d79aace733158e1bafcb76e5f96cde07638aa0d5e9ea08dadf8d2d6a039dc17cabab8b1cd69ee58db9f7641b395e5a2f43))
(br 125
(pk 7 30 0x27edeb7bb5e9bed702915952edcafd85ef2a7dfb7e73750de287396df8a3f1a4172d028be0903a34ba91cfefdacdfad637859fbdff2380c572a82d3e349fdd6b41575bf38e9cabd41e9582cea2f796715d6e7f0189db4623adc577e2a2b8c4e6ea348033e569699ebbb4ba16006fcdf13d10b42e921541)
(br 135
(pk 9 29 0x2d1ddfa0befc625b0182f9cb762ae9760cda27edb3ccee7ea7cc32372bd137a28e6899d6237cc44fe86c9b2275ec80e82dd05ead410199e5fa0ad9b27571ba1733dc846d88bc6d6442882163935c5f4305c0f4ccf317ca56f7990ce62d7fd1f9b1bb2fcdeb7e2ad4da0d7a2b962ce2af2aed0d90cd88c5ffa7ccf9e69bbf7941962655dce5a6ba0316b6855cc889d8e1b9b4ad7bc77465b91afca1edaf04e6267338dc06da1e8b6eccea1aedae0b5799d86af9cad817abdb26125bca6d06ceb3755dbf0dc39ffada0a3883ff8b5e4370b6ecbbad0b44e95827316396caf37b7d93154de5b67638df1b98af78626915a8c1ef50de81ab09ecfad3964cb1bf2d89b77ffa1b97f4461553f6de618639e7d4ffcdaadb22442dd725bf6abda25e93191ce3781953dfa03650772df2123fac74db7634cd3a1e7bfebcde59315c370192d53d8e0aebceb0ad61a55a5b0dc8ce52a98af2bd67559941bdd6d7f)
(br 185
(pk 9 29 0x6c9f3ad2a8d28fd4539bf4f17fe9b6a2add1cbfe44b11a53e4139a305fa64bf7417c1af44654491b9fb7650ff637b14d311a3bf662b5cdf78a728ee870aa45c0b031f375399f32a2f2a86e032d2bde29d4e68de52a8839e6ced315fb01aec690df1ceb24836d9f6715c8bfe7215edcc51a4ad2d0aab7c50587724afc9634c96c32fc21b6bf79ec99a7fabb4d9b3562f36a6dca301d5449bd2cc69c70b46e0c8d0edc27152356bca34aadff35f6b78f17a8928d8e2e6bdd04e1cc6c5e820dc1606f784b2484e9f189c905fa8c373f6052337d525fdd8d227e78ae66ebccbfc76d2a86e2b6fcc68d55924e57564caa5a7ecd8bcdade16d799406bad66395e8d6c14ecf46b37fd5a6faa58e1b954922f23a3f5dc4f2d82bacb32a9688c27514b12d82abd814d9bdac191fd056b599beb7757eee81c47e9f5bb914610caafd7586e67dd41bf69b25b1cded7652bdd6c56d7f)
(pk 9 25 0x5c9211d3df9d6c061799d54235b5e85fa97a9596817a30b25f2dd98176e1242acc6e0bd74376b0d4618bda4de6ec5d00dd806376f04e0b2b6ed873791d1fedffa8a860c518df6f5e85f0dc14a36653a1c24dc2e62a3f5157e2d3493e7309f1d664711d19cefc06f284e4db653e7cdf548d5a8bc0e0b0f4dfff82d88db517e774675b4108e2f37c6e2fd9e03477ea8673237ef1c4737dbcffed16fa88cc544691562f27c3bada35140761f64727d88fab52eff79be05f2f8dcad59e397e1ba097e1ef5378373111d12a48d5a232d26e8fcd2288a7466954a7c2711ffdd4ad2d98892371191efcbf3cb5b771b7bc1dcb68c5a75a25681afcc74935ebe5f8dcde30c92fd3f6867581aac3136d13b8c3ce4117b5950df6d30ffebd2eee86e0ac72a85efde6f2e92c2f6382f531543517f)))))
(br 135
(pk 9 32 0x5f9a55ad55e93ef8b385de4aaca79bd335eaa42d57e97d44e515d33ad0d29591ea8e44e4ce439aa5153397c5754858576783d4e121eff8fccbd7b238696f99d6c2bb891d7e13be684431e5ed02232ee16ce6285cde68745629eb51e0aa213a6e4f8f7a39be5b7ecc5515022051e4568fc15433557ef9b9f2235dd8c86bf976d7ed44c53782a87d4ad2b5ad1f9ed74ada2bfda855458e9791d773795473bb4da3d96f23378d28eb91e691bd52bbdace7b18779bab6d2ec9a5ebbbadfa9fa6cd64b6b8a8df7ee76d548292eba72bd6f143416d3b8275fd14213d9d6cba0627fd6a1b14bf23f97515b603548d25b7e94362f51159e51ecf31575cc160bfbb321f93f4711c7292ecf3f5df58c2ebd37ed9667bb9e726a271b695730bf35eb30b266565aee876c56599c4d4f61e60199fb5ac4b38c0cc5af05fa89f4617ba23993035df621cf39a6e7b65d4bb393726554fc54d62f8f39e67b9418d696ed9e72cc56733dda18f7acc2ed0e7b2b579ad7769858060b886ce0875a5b6782c85432b7c8ff2b2fdca3c7fa2272d)
(pk 8 39 0x7f19329c0f5af9d0cdf2175722bb3659f665dd498a70b10267947381d0673350d24390c359f7ece34782db7b5fa23eb33bf9bc21ce0bbabf659579258d9db5e6717238feaf138ff6e41392bd9d3eb7058d28f3cb592c6fcf0527e68e3ad210575479bf682e8225dd9702d2a55ad65aecdf63ba9763cb60625e3d8ecb3293dfdaeec986fd932b3d93d776dfa638d2827ee6d7e1392fd6aa1c90ce5578d66f6d7f2bc5c6b2a85c6971a68195aa90b98acf2116b9286d73b8de0fc44245b68e36e6f80dbc03072dfa8d65a1a851b4dfc6bcdacf4301766eb446796b3a8aa262a338dd45c54adf680f66a2033b83fa3538a7e24dd66697b))))))))))
(br 106
(br 135
(br 133
(br 166
(pk 9 25 0x6d08466cbafb8862ca7d4d578e2632728f51d68ad87366058d91b2efcf9b6accb76e03d3eafff78b693c517fce49cfa8324e479c5720805b431cbe90c4e6e232d95d31b1ad844345409879d28f50d97e2a2ba5e0a8e3f4c437f3e99adf3750be0a93ba57e9eb88d51fe491b3384d1c1a8f65968e2648f4a9ef7cd40a69e50e7cbc6fc739d05b312aa73f8ab8a0d7f92f153a0d058d596998b5795be5f96d1c310c4ac782b7f872fe561f67a5f9cd2b50397d230ee6a3adaa66013192a3ce2c24560d239c4ab25e4a72da56713f9adbe5a08f90e7f7315de29be6f3ef069efe247795d6dc8f3896a882182ce51f7e2bba6cf3c23e2b338969c5be631f7a8ae6f4687dc9a24a4b02a63939c47d26733a34216c79faf2e44691d79faf0bcaac4263ae57f4f33df47cc628d54fe24f3ad1cb047c7e695ba4623f5f4e35eb74ac7d726379503966b9f6ccc27ccd40b57ce8170e4b3fb267a28858ae4b672312e3f4790a0dd)
(br 174
(pk 7 18 0x20c4711ead6d351aba2332cadae46be92b4686cabdabf3ab86bd6d2a86fe4c3e78368d16a23fcd875b2ae57d4df3975a6b0e349cb4469eabcf2786ebabf17fd4696d44f256b6550dd37c89854f37ec52fce1f91a5aadb9c37c8f3de52b308c5979c59446e2a3ce37f8133c6fb59f4e6ab46af402556d67b3)
(br 102
(pk 8 21 0x3f6e7aeafba8fbf2bf38288f6d8e58fe53f73423ce82638435b6cf395d795f43edfabe4ad616d1a4175c87445155f9434f285f0c4998ee27ed6d5ef29c6715bbf09ae835bfa223b2ddb7ecd67f0dc15a68d4efd23650387eb107aa5d519f30b7ebf624cc4a2ba832c535e4e48dd7b5dc5fa6399e8320fc7bf3218554e72d126dd20e3431fd7d03535e5fa7dffb2bd75bc758d4297b53f38e46fde53955abefd5782df3502539ad0724463edfbf55646dd792431efb6dae0879663b9007f6e23ead815748f5e11e492e7197aa8d859c493b7)
(pk 9 39 0x7877e95827b5cf394e554388d059f642979a8b53246e4ad72591baf2fc558f961b4fb9e1bb2cd5ababddb5151bd3cba729052fb31199ba8a6fb8cb79cce0da8a6780b5dc482af6f0facb352edbb8cb6999937fd670edb33dea3a8bf66b1882c2aba0b5ef48d21c5475d11f0c5a86e4b006f4e509a6da666f51394f5fb71188d2b374abd8a19bf4c94cd9eead72db5e9939c3339bf1f72d1aab1ab6e166498855540bc40b5e133bfb721c702d04ce41e30b5648c57a018f2be5e5bed09ee792e3617dfa41418872c8ddd675b7d270cc965dfb58c95dbfa22f59c058be51fd3d4bda7836e22c5180d96d373aab3d5f3088e02162c5eb236ad75fb65847cb7255a35e5c665fe9fb93ae0cc8d05e79926bfd517d1182dd2bd59855cfdbf5d6706c72334ed796e67c932fa57544930fa556baee59ac94bfaf25a8909fbc67ec968c7d7ee49d27ed1b4d92bb9c5892d06fdaeb8ad3d69e636aa3dd59fe4bb56314959ebaf203b50d))))
(br 119
(br 157
(pk 7 19 0x38735741793efceda531dc38312988bb9237359c3ad17e5b20b0efd468c6375e24cbd055302aee73257e5d29f50dc44cf2dab4df795c65e5d5fa74df6abab6ae2f29a4ceaf2fc971dfaad26995c35b5db704fb7670dcd6adb31d473815b2d)
(pk 9 24 0x5785e468a6159171756b86627b4efcf2d1086516fa6edd7ea2834d91ea8e1c6fab5d964d3533b24af7f1127a5ac64691808278cd45c95e7f4a751f3d7bf2513d345b5f12897aab590ce61bba57ee224c820a61b24365fcbc138b7691c6f9d427babada7158daccc34aca65a13b7d6c69196c60d586d7604fd9bc409cb724e209cb42d9acb27809f8cd51d0685d21d5e998589a4f7226d8d4c719ac8df8a6af7b05313c732d05df9c87a311a78a3027afda05a2a90edfc941e37efde29ec570b82c8e88bf0a43b5e8d16ae139298096f064b9e09c34b5708d6cf295639ca4175398ddfa6d1ad723639f5cd17f1b004660a9b350346b9a622bcc3b4e72013256efe365a0b82e734c1a944a6af5f46bf4fe10d9e086c706ca757eb2c1398a6609fa4696779553cc90b41b5d6e35cd3ed3a74d06bca998a883aad5c4102c4e20a3c18f78dc460205ba596017e84fd43a91c8767d92a0c3370f89a682daa5601afdf8e3d5c37956e836bb3b43a663488fd2fe0a89c8f662cf4e70ca9fdd5be20f46f635c56fcd3b3fab24fe95968826489c2a5a349beb3a26588efdcdd))
(br 105
(br 217
(pk 8 29 0x2699cee55308689fe4ce22af82fab866f2ba956d606e78d65a83baad9ed77ecc227abe1a010b2acc227852aebcf27ee6abed5c5aabf1c5b137117e96259471c345e22d8ee3392aa3c26e2748bc6924c1712cee8210e98a833a28f3933df9d392471feccafe206e781a93b58d69a4755acce5e49e2708e06c3786998d2e2ea413ef2adac0da26157b28058bd5544fdcd02cb5047a86306e332cbce9093e3b4e197a23d5f2d39e50a66eb09ce63fd9bca75a28f06b61d559df9d47fb35b1b5568d546a84fc9a4014acfe54b32d99227af0d7565be2037ca56b323a1d1dc5e5a1a6c88668242614d89ed741babcdd)
(br 224
(pk 8 21 0x17059e43556baa90a553f86b56d3f38b52a5d5a7955c6f41798993b5fb57a5e059264bd9e825f9442cfddeb592f16d56628ee1abae20a414657afb1ab4f239052f7135b2853b286ae2ea93b3db5748287566f29ac628e267934d947158a19ae8f21b9eb33f9c9546c4cad6679ae2648bcd3e74abaf11b8baaabaf5a78efb4b4f28b439b31363b68aea291b8d2705bb5450b5ac394b6bdc7c51e20fbf47d119e5a83c0b69ee2410beffa944c441f7f7a6491e738b299de5ba27)
(pk 8 26 0x20d3ad3255cfe66e279cce22d4cf6877ab1cdac61b1a6b1cfd99ba088d355e35795db41b6aa9b4ae195afa90649f3bf62782d8e0d3290735e505208cc650cebe108b445dfa7a613babe2876384f6b4791a66ea235520f9116ea06e497e770ba6672a901004dafd9b6ade4b40deb0b68a0d529ac725e8206b28cdebf3c58a3d453421bacb6eab3396788e8aabee253bf60a312aabd8a20bc82dd3ca1689cf2139dc95b4f10c1398817a48e2d55eeb7ecc5179d48d060eba65be4c923ce672a0d45f1ce6fc65af9e45a2279729e6e9a7349aaad70d48caa0a2f0d7888bab26da56eafd8c58fb41705af0b5c3599cde518b4d3552c9639f7b590e8d5041a96ecd569d208588d9e2d3fb1db5331ac45ed20aa4cbc431a21888f275dea2713)))
(br 113
(pk 0 0 0x0)
(br 124
(pk 6 18 0x2f1a4337191fc3f2ae828bcd60daeaab826c227791da4271b35a8e9f941b25d7ba4479ad9a7669f7b4f016bd3df7e278d5569d512aa0d364b978cf1a89985c4e594cffb)
(br 102
(pk 5 17 0x326adad5fa631306e730c3371679c974c40daf76dd661)
(br 98
(pk 9 27 0x139dc29551ae3ce46db6af84bebcf0774b31ba4697516cd4f4db9609f1cbf676afe43b98bae61ff47f1704d96ced7ab04e2d7e8887709e6c630d67d3a0d1eafb86e31537c697574b889355a6992273f92d1b06dd05b9dd44b231189dc7b419bf8e1e9d8a368876d85a49bf5360d73ee97faee44ea69748fecf0d958f267c6a89a7db960d64996aaa95fbf5c82d89e733d984ee95577e8aee442e8f2582a7a0d63d787dee90589de413ebb2d6d835acd355b5dfb2f12d9c2cf69685b35e5375667af1fc4ec77e896ab0d0ee22034279e85d8e9b13d9e16f96b3a6e82d8d7233db67bae677ee984f156ba1143a6b9e5b718de46c3b871e2a719dd9d52d3cafaa8e6fc3bf491a1a46edb63967fa559a72c4f73cc55d6991baefd9784b55e77547922e9710ef2f6bbc827af4f4690a3d)
(pk 8 24 0xee64afc4e715d66147a0c6a0d71021e72db8954c575ab20d4477631ef6d2d0ef2f20ebe4bf3dfb16dfaab6b3028dcf5577b15b6c770c375eaad5f59b58b32dfdbb6830b8d41ae431e767f902cc7f14c93102e886e14cb58f035a67711ca9c4b45313d7d86eea0a61985e5ef179561b8e546353789f7447648b8d231f245eb770d5f23713c5eaeb8d8c22dc6cb566579fb1b6b34c5aab5512cd30c44e2f72f204e1dc2c6d66d725ed20cc09dc2208ed09f5f2f5d47f116299cc6af8b8a63ba582f1dfc8270aec07e10fc50ba35c5abbad58278bdc9a81427ba0af665f89e563904e6996aa56e348ab8635dfaa78d63669b0bf4c529806d1ad6fd055f6644c217c6cc07e966393cc52bd4994d53d670ebcaee78b7fb13))))))))
(br 165
(br 119
(br 102
(pk 9 22 0x32415732fad1c157c3a53c0a05d3796720866fd34c179134f0ee6e055d965a27192fd1bedc3725557737f28e6e2da2243b2d9294f5120babacd25795ede072ef565aab96e15703f969e1874de55a592498ff42b2b02adb4bd7da56d3d288de4364409e16a555dae469cadde523b7924d30776d2b95a990e6c0d90241e18a7699d792622d82905d4074710295a0f34ff4a91a6db38f2261fac271bf24c6312bce2a8bf4a746b5c377597724e19688165b9bc3a34e5696b869b63483936cbbd6a9ea23bb0c6978523a6dbc13c3a675d4933db6258d01d040a03dd4df93ae8883614dbad9d77fa6ae19a81c2dd39648c9836f02a496f52bb55718a5619fa60e4abb4ad52b605af136c5a2b83b5cdea93586e34b261d2a46b1a0ec59262b71699237f12e96abc7fad68715d1c47bb503d604e07d31186b6e9553e41a5c52b6f37ca9e2a0e4aa95385bafa230a083879e53e9dd0ba8921b3a34820aebfd13)
(br 120
(pk 6 17 0x9c08a989e09c0f756c13a3512dc27f288cd23035a33fa9189d7a3496db84efd04e55a7b657aa2278276f6d407a9396d04f5f3d04e94ba7213b5c462bbb65a1bf9)
(br 111
(pk 7 15 0x2b55223b876d8eccf619682731072a4df5dc93866908e931aa25b8dc189be276f35ff424aeabf25c35b8dfa75686e2df286a09f4c8d4a46924375d7e96c331a462249ab5c0fd61a512341)
(pk 9 27 0x46b43faece5c6364909d87fd00dfd10c1cc8977c9465e14c4ffd75c6974eaad099cad95c379a96634edccdd928e3879fe557a3fba5d2362708b652b2375e0990253af4925a1fcb45c9e80b8d843d3d71d4925b1a2ed740e2d23acd3a46d63a6645e43769f060b42f76a92c91d111a22d75788130c92839784f4bbb72d8daccd997bd88d402fdeb0d5e55ba9852db01ee9d89d76c9059b1d30da74f5b6a26af5e03a496e3720f6449e7b264b7822491fdbfca1aa0c27a90a09ff42dee86e5b5123750a1724a56a94f5fa2065e6bc680e1ac609922eb16d9295ba89ceb97bc988e18538ecbca70c055ea20092433795796835fabb361079e2784f11e36cfb5499b8080e279575b5cb2f285aa6337a214e5b297ed2fb0666305a33460a6d7f831b4b592eba204f524f0465e13d8635fc82d8319936d8616889c9ad2f6ae0e2360d46bc23d3dd524a2822cda6af8dcf0fe277501c270c78b3cfbd2f46bb1d7d724ead6750b1a4b2a24bd0413d7dd0c4ea1f4d5eeb16827bece47f8d12233066022c9fef48d2786a5))))
(br 161
(pk 8 24 0x1e50ba8a8ae4abb339e5e1a1357ec54a7daeb10fe9aefdcbcabaf25679ea62b5d5e3f7e43575d6b77ea33c8b9b53ca539a55f4475a49e7a9bdb272ca125191c6fb77bc6f5123de9e5043b0a1dd4d2498cf421adb9beba3494e24c1a657e85cf7904c5e22adae1125ad43cf36c8543d6b8ae534957daa21e2cfb37dd55e7253a8a1713801a2ad39252983342f2a2bf662b86fd25fb75d756583482655dc78e1bf7a7257b57dabc54621a51af5c42b1e23654bcd64789dfc46ce37)
(br 105
(br 217
(pk 8 32 0x35877729168d57dd4841d335ba5ef28aed557c695ebabf60a4141a799ca2a278b1035d613aecf36ab5a89e7919baeadc275889e0782a5efd95f23415849e6b169e336781ae3a09c31076b0d2828c3154f120eece5255657c47754571157952f4682eb844549de889eb4f15c6a1ae78c5524234b88aa5efd9e68b5d19620ab333d241624de5da069da66e42e2d715469be30ab6a0d1ee2ab5996ebc5b0bbc6a299b54b6b3797860cca8b1a9116779c0e1157daeda9795ed513984af6b7f)
(pk 9 28 0x95b8793c6a2a3dc4f7a88c449bca72916eaa9599662a3ff18863daec9752cfc9ac4f51552272bd94ab0b314e374b62d96627675102fcae9dc09dd5664713de501f648d52e1a8a5fb4c332abcc55d6bc68a903a308f39add50badc5a67223af99c2d455609c6964a5f2f78697aa4a925627477ec49bca1a688270b33de149da1c50a0f7ed25e449cb13da60cdad6e0b4eaad466ca925fb5fcecbaf2c9759848d5f71756b9935e2e36f936a336d11afca09ea4170d09eca69f39e42cb71171a6c040722ce5548edc40234985d425f4922d1aa42d34aec77e434d9abccfad4cff0a7407ab01de4ee0ec4e5e8ec8b5d9cac972270cd231548ab619502aaf3827af0293d1bf7b416d2b45baaccb6885bae710b05fca3689ccad609ce5315fb517948d2b7916add666de23b338385a6930bf8999d9295ba8fbf86a224f952f41))
(br 102
(pk 5 18 0x769e71266ce5a735126f44942ea83127ca8956117f12504d667e5a5e0d)
(br 166
(pk 7 23 0x1fc0f9dc66fa3dd5c4d6711da3c23cad1fadc9dea04d1d158662f4eeccb372966a711dfcb76b2d74f79684d529b37a3cfe6b0f4a6a2b3dc99daf5e41338b822b2d03cad244754abc826b24bf7e488e0205a8e28769dfa6aad7564b8aa56fe508f2c42a97948eb3ce6f4bd4531)
(pk 9 33 0x54b2422136432381a0eb30581b7ad39aaa7e725904df750dc49bcaa25e80e8ef2b880f664ad099e49ea1afef68234921ce0b794d6415175796583b9ab8bca493941619ed9b192b775b4cd4d6fdb2c5566a2a8ba905bc1a87a729ef7137d767628f359ba93655b8ed37c02a2ae8ee8e6dbd0dde536d120f0b0e29ab7904289233a4f903b4c7940e21b335da5bfec32f3a486849f2e43541359b48404379a844df65a8904021b9ca42eabafd4b17c7926c1cdf5e862690992d456e6f7ed926a03926e211599cb14ce05d9369b5fb5e8b7655f75d5976b606fe822c50d9ab6f058b5c5e5459b3ce59ace5fc6d314d4777e904d617e5e26db21771588ec3659a7e447e33c9df38de9665c6d5f750885acfb2d775b25c6ad5f599fd1e2342168ae8fc08264999c3616c6a899dc69655f504c44ab6f05bb3e45b9a72d69909a8ee8f648935686b66f2a39e1a48ccf4b79598cc17b47f18e347f5b1dd5f751d92ee84b2d65b91b74f0cd275d0b835ac63053153d2d9aed75e0f40366ae3da96eb69d74c52d85e5e59b87fa419d))))))
(br 120
(br 205
(br 133
(pk 8 23 0x1b4556d5d2a72eaab035fc8cd909c3f8bfe55d7ecb6ab6de9085aebf3fa8e723d0ef99c37ec275d16a895c27cd812ae8df789cc2d3c6a5554f91e5153feb89316b6a8b6a3b9e8aae25b16c47b74623d712bab791b892793b6bf51a647460d672d02746492c8ab3edcf3ca23138c3e4cf13f5c2af3a78c8d581bd274c6b1846a3e4e1bf8b4857acab757dc5e176d1abc85d6b6da79c844fe2d84e72af469712a90baafc35b4c2d734f3b9749e3fbca6eacca9406f4b865b1d52b0d5f84e3bb7099c37323666238e2f0ca8679ca38ee6a1ecd446911d9c84aa5f9a5b4a242555bc6ed455a442632fcc6ace736d797efec1a5956647c864cc543738a4988e24da7bca8bf6ce6bb0cdbc7)
(pk 9 31 0xb4ab13e7bb6d3d1abf516984437319c836fd25f15da11711389dcf4706ce57e632ad24f2aa8cf138bd6db4f76dfb05ffa24c237551392abf7b57e5fa7739e46e4e8385e5a9b3b125448ee8b751da09f1cc61244e0bdd4b48db876e2dc4ede348932ffca16d15d2adc4ee762ed24defdaeb389ed3af4b658b1c776aee9151bec849cf785c661b4e5b517e84556ba1245e11ce1c8bcaa1ba898d817eb4eeabd1dcb6ab71aeec9fbab82f074d869f35984c5aaae6330b4d7e8d7e8356deb8e196ccf6e8e74f94cf45fb338ec936bbfabc0ef39aabeb6c3b7486abda7b8cf2aa87646692bc1da3b8d24c2d3b6bcb4f39417c333927570378a8a04e476e34b8b98e6fc550edc4694d8699d46b30699d6d5e5a15214e9cd529b06a8a5b3fb86bfea0c44e550705acf03ed5f96d8f4435a1ba512776aacee2bd5f48b4dd52716bc21399e6ce5ae3b8d5d6d5c5e03aeb6544b6ab27a5174d9f26f49651d22f7ec62348ece1dd8ae2a09f8c139fef4b7ab3864adc37541ef2bbe97ec4984c0d35711a57a2a316dc73ad101a37add1c491392f8a8bc8d4dbf21ab0baa8e7a74ceaa844974aa4aae36d791885e8cfd89ed725516511dd59))
(br 185
(pk 9 28 0x863524fa4eb786ebd2ad54d7251de0b0269e8dc630c76313ead8b77e70d538e2d88d6cd98571d0eb4f1a4aa28bb36e1a5bb9926678387d0bf65d469b6c1274f5d86c6c60c69188f8ebf2c896ac69af16f21bf423783faab1d929ae4a531da15f91f5e7d05fc7e50eb5b91c69678e8dbd8a1d03bf66bb44947abc372303aaee8ee3f7864971aec62b730cb6d38ecc12d90e785bfef86477955efe723503956948d34d8e0720d841ab767a36237edc2643edf0c539a4499c331795f4776533c0b71a3d56fe63568dba792519c9b75c7faf2ac6eba3b9d5f4ea57d1925c6b616f041b96f3c4fc0afc2f2d0a8defd11b8c84aaace704c333cecb39d33d29b41c6fa299453039dc4a25f59cf4db645e0bcb4356ca0f69da64b47a74c31dcd7af92abee9577e34ddb0691fa38b546d70bec86fd5981ea341e45653acd7a3b03be67bc479d56ad89e2317aa417a377e5ff94bbd2fa14e46e64191aec78fb5a592eb68b5088c4c472ca9877450ec1c51637d267918eec151d5eba47359aa54f7f6e478628daead2bfd45459fcff4ab8fcb33e9beab54ab4a75ef29b508a72d11df91b1785854cf734be154227a8a492cefccb8e27)
(br 195
(br 166
(pk 7 25 0x8ce397cc55a9591593ed0fd7a8d5d474db47ef372571a1f91aa43d60a11186a8555dcc478f35f840f4bb67187a7148adfbd5a311a9be132ca5697d7e2527a9ca23b212d084b5d6ed81d3f54a3f9d2ad8ee969cc18f75099f43d03886a44abdf99e1b5d2dd98311663ebd5f1f41c5abf22b23e9811cc56df4deca1b20d3e9957a8cb27dee947995aa73159a748ade5fd)
(pk 9 27 0x5eb7c428f349f331abe59a51d965d352bf719f35503460f0d66e337c69cd7e8e7e9dc8dc862db288e8f3dee32ab0e317cc266c48d90c3d398d31e6478fe69adbf9528c37c1e18ca0e60f1afd5a733f4d270eec7f67593f4ee1a434de964e61b9677efa0fabad751039bee356ad96469e1c6cbf23e9538e90dd1ed7189956c93035fa2f6d01dcad1ad816df6baec770f57e2a7df81df4bf1261e845822b962e1abda6cf5d9555ad74ab85ee339b68d25a238fffbe51f33eb8ccdc233613298953673d946db44ab23533cda94de9b3ea7fd624fec4a49d7125db67a36fdb5c5567afced8c47743e81cec8d4aca25512312f5b69957e7491bebf6ba67b79fbaf820b3839edb3bd46d33dfd9d5aaf1a4b582593a816f595a34795eaae303f0c0d3111fa44ac34b2317183b5b4724c5f83d98afc11b8598f2ab8d7fe50ff9e555fa11fc43e5fd07655cf7475bfabd96ac9587624a35986f52d7125bc474220f47ea7d568ca0e731a6ca6cbf9a44ac34cb7e0b6428fe6fd274aa49311edc7))
(pk 8 26 0x17acce4a6d3155fbfe6478df1a656752aae928b2691e9b12375fe50d2266bbc9240eca6d5f467f0d18e59d5655718ee9108c266924b69bc8f551d908760e70fa8691bacf1cda88f04c2b37569c76135b16c76550493547d4df6d4e655aebcb0fb60cacdeea9981b5f2a8ee1dedb5eb4f4233d94f5157a3b9f656178ae3711d79b105766eafaf55e3bf1bca13d74773eabd9e456d36516c4d1ceac76b9fa2f3ef48a2d999426498afe0abd7ad50394c77128976582cfda124eefd178779c53ea675b2a5f44267aa58e67b79da382f399f4848e53bad68978c4beeb2539582cfb54a151c2ea655da6bd71abccaa2abefd59369cfa467f513174cf73ea427515d5f8208eb9e3876a675179d7540bd0e71963cabe9304ca97d1ea21a23dcd46b4f9c798faa74627))))
(br 185
(br 115
(pk 9 24 0xc723caadcc74bc4bcf422babf86e905f6e63a36ba363b8a70992429926785398eeaf6bba56607212a3c50bc68e12f861a85c096ec92171ae1478b578a3879eed9fd5e96d7ab02f2ab3dae8e64e3a982c3318f1e31ef60c26c90284d4dc64184cbb9a29d7fa95f608d4857b27066afd59c315257182d78e1aa50d9f9453adc158e2bfb09acf46156626e7a1c2b75eb07a95625b5d1cd80ab32dd4e16130bc8efe11f53fbe82053a479a53af5ac059a759d5eb4e7d59d684723ea56c7b8ccf4217f58febdaf2d0f7b4e61eb4768e7f3e8930cde559b3d28e2a3a3641a586a1b04c661ac9d6612edc954ec0b1c762744ca749fe651d23627aee63f9ae0b463b638a749d2e98961361c8d4a0b06da70795e9a46c4dd20b312cc6fbdead41e3157a669b759dc4a0dabcc22790b021de79b32f5982da67d1dea4c70730e53b3d0683cd931129a84971a54bd3f5c227a36f1476af6bf58951e5921a914e830a0983951ca6dae8f30cc3bf58c3e78511c14ec0b3aa627)
(br 137
(pk 5 19 0x139a61a5266840b9e1117995fb05fb25b105ac76bd0dc92c0bf5829d)
(br 100
(br 123
(pk 7 22 0x97833352c86a4fe6964e91651e3422ea077d4d9ac62b349c765781c7631715a9e79278744e6292f14eb313e3896490894e349f4b362b082d13907d9afccf7d0dd8e59b1434492c9bd54610d66cfa14c909adcd6b32583459bffd096273e843126bb7ed6db4cc32aa5e470506a5)
(pk 9 31 0x1d57ac709c2e3feb8557a8d6661df8c44ae6b84b854dd267d69c99f811744e4f1775fc51d964ea2e6f038b31a55e732dd5c1a968457ead419cd7a5311c0a5ad3ce62bc6d7089866e167e4ff1c07176dd1964e6a91b8b16b92b575c2538d08f9eaa578c2274d9a695ec4c9832bef40b1a41dd863d44abf2dc4e1aadd1b5c6f578b95e83ad6872e95cb77302715bfc3839dd09ab5922731473255e9786e072d9184f8eed9924aba2b84ebb0d651744e61cb56609e346b0d298cc0d34c1a275b697b54610a63a19b5a99bbd8b219aca6044c6369dfd7d0ec2c4ef3d7aea7ef1dd2bf29b574198a279643075d1c479787a1333d94fede1a45ad917055c0aba310cd84ca93b3d5ec7395fb6bb57394a0cc460a3696aec0b4f8338e86e64e79d59570afc8ddd7b113c65d6a7213dac8da375cb264e394dfafa1a98afd2137835aeb371588f8e65753ecd88c7609995876aecf748edae95669f9645ab75f9cb1ca627490d7d3068b52b52eec97b7e1bf7e0a2e5d66ec731e0cc18d2980bb2531d9556627835062208b5a748319bea6cc64b397ecc55592cd))
(pk 9 28 0x69e5512fb2827059946a19b8996c841a5ea9cb42daf0b40eb7578357aed81a33837f495f897a4e398faed3558650725a085bd4b2e911d34d1b0e3fa4abc4e3b15eb6595f956aa9ed766e25e5f9add0a75551941d5202b29560c0a19de86a59579196d3d8d0ab938e1974f2abb6bd34f9e90641e981c219653a158e41c6993530e97e3486a2d42705a374af51a09f25042eb2e9e8d63965d2492e859555262fa16c1c09df4e456dd2734be32a08938e8c4966eab32556a8d22c7d550580a3e83a322d2f955576e31efdadc63ed492c849e0aab149086bacf036dd5eab6be098a248b7f660cd2343652aefe9a8d30cfa42d32d3b60a2c4668d4d3ec19a67f9c23644e4f187ab97e9a83c723473131696a08abd2c3fc6afd8e63cbc3516e9e24c0b0d3596554550589316a9a1984c039a89d05fb1ef2302bfba58a2f))))
(br 103
(pk 6 21 0x2392449b8f38d21983964d886a957ad93b0f426ea34ba4a608f0c35d3827599580ea4c1189b4e594da7a03e713d488f6d8998669e66a9b6960333566e9b08aad9e9b681fb4f04fa4f75dfb)
(br 200
(pk 9 27 0x11bb263e70991aab29e49a877332f4eee92355abd67da5f69dc62bf249756591da5638bd246d9a668f2acde424dc736213e19926cd9a6d874ce8f941a84f1df30733982478d2c87152bf2b3d1efd8694b5699accbda238aab4f346250753821d5f67866cfb4205ac4c2bda2519b68fc592a337d7256a61673f388dc6a5e2ccee8f609666dcd1b50af66473b6bb5769db3d628e0d7879419a5c6c7b5d9c7759a66d3d688455a7e3235824a4729da73395462a52c162d57ad760a6b4fd41be76d3aa7399c5ea2d71ddb2538a8385a898d91a8ee9b9aea93b549ed782371dbe2667c1cf05ea4cfbda78769139a9b69f5cea42941ef9a7f143b3edaaeaad13a93ac3cc1375f9e485953b05ae20f3ec8d3e74a9f82d1f8ec2b67d227015c15e89c951e792b32ce5e63b7ab5a72c8167609fa91a69094d51c0e498c913a5e30c194dd2f1416b37d)
(pk 8 25 0x192cf20f95922bb6b964e605e919246d92842617ca098ad35216bc68846695965aa64f0dfbc719dcd5293af5fb63881b338d665599992f2f53248566690d5f4e9070590a69648ce69648cd66ad1ddd416bda25e82e3c9a6c8b39c3555e1907f586a2f3879e7374b5d18fe69e8fb22b61e89842f6a81c958d57ae364857503844a8d67d90ec5b1e19cc4cc2d146119d89024ad92071a44f5927f24f0f653337d4e256d91c5ea8d7a7f7cd1c4776424d5ebafec2a85d98aafd4d8abd872aef5ac460ae36499f566b478d3d611b8e7407cebb3fbca72a3d4484fa17bf63b59d696863f580b83dd6cf9e8fda66fb055284b3077533c7659569caa97963c95b054e2116baf8cc391c4c1323ba82d1e8fd07b04768c23c7f9227)))))))
(br 102
(br 135
(br 133
(br 111
(pk 8 17 0x9d138330ac891a6d2a96c90ac41454fd9d3759a75e7fe3193c7c56322af3f74d1815546c82a8a56d52ac0bc5213df4740a2109f4caaf15ae7f112f415c8270af224609fb6eb3b6fad72c4218083690ad123acfbba63087573575d6b53570a8cbd30ea7936aa793f8b663464ab9ad36b131b6f2c187931bf9628cb655959c8eda33926e99a082afe0aa3d3026fe2ae0db1188d0afd3ccd6d5c03ff34d073a4eb913a5)
(br 116
(pk 8 26 0x211c5bf47aa79cd2f67b2667be84e15f8da5f7f345b30dcb3ce48d1e15b5507a3596d31cbfc11011a5fb7594f4408e594ef15936a8ab3c0880c3a46beb4fe182b35fb3fc9609e8a3cb463d151ee261b8ca2033663d580214d3d35288d836d931a353f5f6bd4f330ff651874c74fde9e3ffc56a9fb112be8d4b64cfa3925ecf30cd47b5496a24a99dfa08fd9f5444d6db2c72222d4d92ce8a7fd79)
(br 105
(pk 4 13 0x1558584e834cdd698ad9371394d30d394d)
(br 119
(pk 8 21 0x26b89ef4bd47421d3848acb157dfa95b9126badd1ce3b5f648295937a9caa5817ea356d9cd3f2d814b6020058dc4e4ba960595b56afd20aec49a3dbf004018de3a32ffbe870bfe77ee8c4bf47cf11d477e6a28af4d76e378e23979ef08e856e843e233e36e4edbfeba0adfa95b4d6e1446c74fd5f3bf70b8bf447978c670896fe2718db23aa3afb54824cf8de8d9bf3be54287e2b726f0d3369b5536d738e7827010288c4f744b5fb7c9d6c8d2d511cfc16893f558311c4f1b3de95baa5e73255dc3288551b25474e69dba5d0d42e9e512b9c4022ba0f0239db935456c05bbc89a75e8d1ca6be65b4ea349d419a9ef51410b0271be1eadabe97bacfbe3609eea661a9ab753f605d69a4de2bd39bfe9dbf01d9599ee4a3b1a71832d)
(pk 8 26 0x145191f1ad5de4bf39d72884e4163af08d575e5a0b11bfe2a7317da389d5695bcd7aa72ca348db1c88704eff0ba2763d5d1a18ee85ba9bf3c6f832aff639e44ba14a22bc2b3efca9e572fe7c72e3aa9558af5586bad74a9ead6a72f28c4fc34e556f29b75eb9625d212ea38d0da553cc7d7bd3b67f845e4edbad8d9ed55d0555c1974bf832fe89e5197dcfc2bb91feb65dfb6163b6160d2163a3d527946ebfd8ea7374f9bf6ff98fdf10ddda6959dbeaf27579ba79ab0d2fd1eefcccba2a276f042c6466af2bafd83495a2ca733c2c0695ff99ec97142163231a91c475e58122d3f39b6dd65a021622734bb2f)))))
(br 119
(br 109
(pk 8 32 0xcfbf784fe9d70ce42e0b4db4be10d9f6030dc50ed556a62b0f5d43bb4ae94ce53659e2ae1a07e10d2b7e8c62b84e6ab9dd2c4d9a92fcb51a0b1cf06ddfbcddfa4140fd1ab60564a538c596ba8d39a9a30c37ef2aa3856a1d33126b716ab40628778aafb3c5fb0d6c3d76920aeb03ab846a6bd7b3b494c823484f8e48720f1393e71dbf168d25d95b860311ad88d62414bf4405609b233a31397fc9daaecf2f5c552feba323e170e688dabe2dbd1886ead02f125675d6aeaa2d99e46f57bf3d8c4bf530dc9a8dad2ff8609e8936e91baadf)
(pk 9 33 0x2fc7bc1dcf69843a74bbf63757a5fad804e4e22e0b92fea0da7490ee6a2d7c06df98cd65c22fa797534c60b359501d01dcf2eaf536d73cdd74e6ad9a01eb512d38809fae7dd3a8f57a6f9629570bb9e275eab53f3585ce4da41700ea889ee9cf6c2db581775547bc6a81f8c6274a5d510370c5d5baec62f28d2e1b552a6e7268c68ce59c1610c94f7b5dc88ae7b0dcab53c9a08cd5a731df8c27f9b74554d58baa6c28ea8dda503f5571880d361a85b2cdf679cb5c1aa600abe13a6d9e033574b52174aae55a751bf18aa55a7f139465624c373d954070616a8c685fdd0a4d39ae118ca843aa52f1396c06b6ce4a69fb3af55a57c5cd7fa136bed3358da5ab7ea2030092e390633b4e94ce551b236c77e8d338c8e7aab9ca6cc183710e699f5711813dfb245705ffdab956e8c65fb3e6b5770d6db1c370533d6cd69f954b17ea37a9d5ec09cdf9aea715ab86eef8d2c93daed141))
(br 182
(br 117
(pk 7 21 0x9a2a45abe7f57ad937169cae222f8c53ea72058ddd63aa69c85dd155c6de0df8357bcbaf271cbb1e38c829a1416eba21bf92a269b667c9fab1625731d1dff28bc52b3269fb65c94506fe41f927c55752b3fcbe71ea27)
(br 185
(pk 4 12 0x106beeaac4e9f8b41a0aeb419fdd5fb)
(br 113
(pk 7 18 0x5919bc2e13f53f73f3aeac61a9b5dc706458aee2b6a90b9167a3c146d241cffc9e4c4d357c0d8d7add055a6141a6c58e5d136582c63e517deb91bb6dd75e753add09c5deed141abecbed375b606d7cebfb0c49e6b19f81ace47ddf20340b77aadb75b39cffc0aeb3fe345891d781a4596de602fc9e7aa5)
(pk 9 28 0x2fd969f88da3aacfe273fecb057267eb8667fa6cbba6958339d5dc5a837eca635253fe45b5c84d3391f2ffde9aeb6057fbf6311be160156e79951ff9302a31a75e1ca43e4553529fe15c93938d1ae1138e485ad534271564c8c8d134102aa7a6e252d36411b655ad5e54d9cb9104f56417edaf74d9027af51d304ef29d01f55c6a4d4a5b7ec9a22ff8a9bc11792d82bfce3ab4ac1a68b9364e556e3795044afd559ae22846f93f7e5ff1dd1a669c2dfb8dfbbb17ce34c288e270dcfe67ba5b4690bf669d11699c14332a05bb99eb44b34e36f3fd56d74bd9fd63245c97ff9cde57df60bc69ff138372d91d141bfce7e195e0789688b44a13c1863cea612b0d7d9bca64efea0d9e9b4d7ed5f2a874a9e4a9a875fa8f4bd3a224d6592d595ef23b9be138560413f1811a5f24f89d56357b6c2bf6115f60bbfc639c13c6c61dc25357dfacf4bd160c472a34a6f5daad37ac22f659e8f3fe94ceff1269d4d7182e62c08b54656658ffc6f37434534d250551c775))))
(br 203
(br 91
(pk 8 29 0xee0ad91af37cc641ceaf9c95e0a0620a1d0bf14bcaaeac74788caaafb89c8b5766a01f84a906c18d90ac6b44035798870f2603b9dd570bc8b834170a41e3a5e6457eff19e36d7eb6797697815e3aa7b3dec497a3d8eaaeea6330f15f60afd43a474e93706a348dd7322ceab796b3c955d4d6946791b53d7dbadacc6c775308a74a837859306aed3a9f9b22ef3fb00c039d75b657e6448c955e0d7ed9f7446138aeb747986c71ab8955fb37dfc06dd918d5fb53)
(pk 9 34 0x7be1a0c278d3fd5a95abefd1a4e18dce6792d2aafdc4574bd9e8f153398c6ab115f9d4d8e09c835d37d5e2e2a0bac4830a721b9442c692a9bc0c46e763abe8cc9b254504d37e94de7a86ff3fb082c88ee58b236dd6a3ae205012d95eff005078e41d7c41ab146341bc18198ecec30a95c7f9bebf1060e3c09ebcb40aaa0ba0c17bf23478aec7f211f809fe2ffb01a8d01559befd152a919c80ae36bea780246ffaaddb0182dfb02c1a99da5e51a619faff8c5fb75986bcde55c27331b56a1baff39ad5fe2b99ca94c8303ba008031aa9e0bf9ea01962833954f5f82c1b2f06b755ea902b1a9871b30bade4a69d7ee7ddc0aba1beebabb4afcb6a97840b064133b0d9e559cbb4bfc571bf1d1e97dddfa19c35fbbb907c9754c6fcb42005a77e72916fd97e5fa355831b0ebd6cd91e8d4abe2b2111f90acf8e451aadca18de79151d09c2ef2d48c9d4d4f11a08369235df955a8c18475efe3fbb4906ee757c0bea72550195ea694322014add6bb3fb8bc2634fc5df1d1b48b1721a62e47bba7ef35e675363a5ecf6599f675c4a2af59c804de0346894f2ac7cb5c7261afb6765c6dfac0ae16b))
(br 105
(pk 9 29 0x71feca4d7e352fc4c6970c63d9414acbef1d56f28b5e46bb6ce5a4c8e0a13aebb60d03d578356d3cdaabb16c28c775e511f18b685061a643db0746276f8676c62b11dda0f10de3a3693d8dbb3ec46c6f2f90b655c608a1a3a0f666119dbd3f2412aa5f729c9c6a9eff9c7062a5b08d62baa95b98d53ebc229a557f1ff76d18fe84132a7227243850eb67fa22f50a5672552adfd5e11fb64dcbbdd2f65614f2e9aa311df65f9189c22c342d4df2cfb51d5488e79b1b6e30885d335bad92b5e88ebc0d554cde528704ebfa235a81e9a7fe8af297dc870cc5bedae8b17f2be07e831a909ef2a2fd54849e68ce507e79ce302d83ed81a41837b79c695155ff25f950982fad481ff9544045fbfe1163add93fda6aaddb16bc827d69d6935b60d7948e0a13f51c752eaf095fa2bb22d5e9c2eb09954e4d6061579d92e347b1ebcaa310bb8a0dd46a0b679c90bf60153)
(pk 8 26 0x1caab153c8ff750606418ccc21a504d46ce700eeb88474c73962afcfec7fa99b27fae86854ae1caff69856782f8e7edac5d6be9d79bf3bae3a360aff233f8ffaf8b613d5806e4c7e2755f968d753c63f2676441b80ee8abcf2b33a7e5f6142f5e5782b3584615e74119c15855d0b9bc3fc5f1e0c63b5fecaf0b855b9739fb5e13abe630d68b885755d0284e734ff4c351995e4fc5d5f08bf46915de5c8987bb9304f8e0503364e375e82fd8c9e491d767ecd213a7cab31f90ccbf411fe5aaaed73a2bc8f3807dd9ca98065379cb135ac96eaab698aa6dfaeb5d2775de596a2356ca0ca6bbe7899765e01))))))
(br 165
(br 119
(br 120
(pk 7 23 0x2e84988c2707cf2e8a9a82767f6c9ff5af418aa44e941392b901d749e3fc2caf25030a86a2fbcf634dbe603a57baa9267760581b574fc13b8bfdfaad5ef50d21546b223babcfa8d25b514cd2f9fd5227af43756964839b6af6053f5c21e9ffe47f96e4f6f)
(br 105
(pk 8 28 0xce7fd4757aa90711f111ae9a4515c35ea35796edccf920304e27c3351891c072d0d3d6087d364bfe3c8ed078c40fc367d4a3578f403ad80fc311f11c6e965aa31348b649b2406012a33d4aeccc50e3ca370c5af370f593a7127572dc926371168b75f1a279adae965e5c66d9339c25b8b5c3274812bf260ccf18ee974d406eda99ff3b7537634f8634d13ad5e61ee91c690b9645b497141bcb265f1c57c3118f5e1678a9927fdc3793ff1f8d53a2d0680e15f34603f84c9dd8075242767df588ee182c3dd33860a70d26dc46b374b6cb3446abe7ff412ea9f500e92e461ae9ff465d1e95e590587a73db7979402a30741881019641673c301ced1ac97f)
(br 95
(pk 8 23 0xba75aee98d5b2007ac280c15c1dc97497aa6453a0384ffa0384e0b9c7f8b82f3cc81f9feeb6870f7dd2bab5ad3ba6bb027e3aae19ca7e6b3a85ab471badea2ce09c9e2301dfe6f1a51a2b91d0b82a438058c18dffc4474375140e4681fd48b65d46ea6f056a28210fca96d9227670d4c2a9395b858b4c9cfd1a1982834877f4c30d403ff5e5648b503f3fd6eff9ca98142b33c17acba823f73dadae9264816ba6b5146138ff2d7524f9)
(pk 9 30 0xa21451de80447eb52327ff5bdd321839d4a81a93f86d71cdef506ea075459346aa5bc0711f512c2aa57ab6d5a174fc5ba3fa5d03b4382cb2ad23bca24c2e4b0a5b7bc6fbd46a6da0d44a353453a8aadb4fd440ea95e9cb886e5b5682c0c2781dff2de73f56e1b8ae072d815ef6f8154edd07379c89d2a8c2ac333f242e7915279ff238354970fe89c5b80e7774e59d455a1737cb4c097b9c2e139a72d03a5e672ddc276d9d3afd25dd2a4270b82d44b39e41e95ab9105a5e038320fcd78f7947a856f4625b16c2ca35a0bf13a85edce4baad13945793f8d22bb3ce41cba377f99e649ff0925727888e7c2b2fa56231b9937661e8ad7018588509d6ccf18accfd30af2f0d39f7741391c22c6dcc9170695b81c90d3effa5775b261adb25b5d1abd791372389c9e9f9744623ba1506279920257dd85ccf6489e3b00abc140eba9201c07c968920d0b8549e620524965761b8b1c91882706a3cff4d5c0c075b00e17438b6011987fc917ce34c1d46c6f969d5659e313584990347ac8253))))
(br 161
(pk 7 21 0x1be4db34819cb889e1a6e845fb670d3036f22cdf3957a41a500babf6ebb7678699a689ac5cfd9fdc341a56bd395aecb471aeb3def08a1cf23730c22af9d59e2bfeceb65a34226fa5e1bebbc5394cea6052a0339714919d25048f1399fe52a7e922489d3e1e9cbf6bd20e778ad34e9ffcb299ca6b41baa1)
(br 105
(pk 9 35 0xa93fe673b077ed6ee182cc35e9ca34824a1ce13126dce52dcd2214101dac1a41da72d15174796de484943c6e2afaec4757ebceb9c26727bcf186807dd16ac4283bcbb66a69305133cb08339c279278c6d6af3cdda4977acbac309f5f6ca7556f099c829c219b653cde14eaaf3ce5a67967fda8ad3a319ed670c161382b3ed2f99cb4691d8a85dc44f392308a1209dc3957c2261bb6af0767a9892f9e58578b82c8f3c18bbe40c5ee4a0d9e9b3957c55abb2c2234abcf2728d2414ad9e72ba46534dabe1141908bd10791539516b699b4e2d6a85de554f3260d1a09838d3b1f0cc90a0bd4992162ddb952f79f307a316affca9797fc4d1a9989fc9d3adc13071384587be57a9d4f8aa11185c0e9b6edadd2b4cdd66a89cebbbc654abdc60711ce418282ce40d1e57aef119ef5067211233b11e5bf809e6c7b1f258b3ca671d6b54661a4977e62394d0b25a74e141bb61175aecbba6a3d40eed3b3f3f908fcfec07ea720b151d99cb62a9c243ab80d361113ca6e301)
(br 120
(pk 5 14 0x9589cde473fce82d5a1acef3dd6464969c02af)
(br 109
(pk 5 23 0x51e53a0618af73e4a8bf53a0756b8adc3234adc45c13cbd53d9e8fd38277f8448249)
(br 85
(pk 7 34 0x8dcf092015330b262799f4c1a7239075bb888d35635c2ff3389202ab9b00e020b319bdd78accfda470dfeb10060ccfe4eccf45d6410664970d3a1baf4ec1642e2b84c6278025886efd1894d76e3ab55687a72fdb577f855c41c7ff58255cedff3602f56be4677fb799e8906ee97b64fe8f0b8ee04dfefd80492baced6d7)
(pk 9 32 0x2a4c90337bc272eda35ae168b85d6b6fc80b8b266f9cbb642e33adc371babc2af9bddb3907174bc01cf3acae8f2a4068f0b9a6d513a5661bb6fefd005675ddc166ddb2effa6306986ab5e6e189e939d7aea83510020227bb9ee26357d45394dea215bb41e9817d5e2a565b99e2764b8a892dd4dfd6fd005369225debfcba0ff0bbabb7e9bd3664492ed977eb0a06678ffe180c5aa97503a8aa2bb379192537e407234290b3d2b7526d24ad0111d193f0ac0ac217ba6fd0579c8d564f41869a3c88ff5137cbc6f722cf7f3b2ec159b54f0183414c79c9601c1a89749e05afafb14f6d81427fd0feb17eb27db6b806e4f2c3174855b9c1a9f84e4868fc5aff15a9f7229782d3840c2b04e0b568d227b8c8d5f039dd1b9d275c60737af5d48c277389ea92598d1e34f95b9527775baabe9b67a7e61bf45d799c84c9d7f927f60ff7593019c6bbd67963ceafaacabcf2593bae0bcdba99e0cf2771e4c305ce171de8815c817fbd90e74e4901a08ce028e5feb72ee13fea4a755f9b41b3c02ed9fcedc6d969c03baa6107387f85c8daea913677ec339d1dc02496b)))))))
(br 120
(br 195
(pk 9 32 0xa35ede071dd3a1d4ff0bf0b05f4139d5f4ff08eb9e109d65564fc0c13baf59820308946bdfbb6cba943fe8d9efa77dfcb20ae4afbd556073fcaf1fefa4a0713afc3fdf6b4af09dbdc6008b753d367d5e62d93c5f7d73c46ea94cfabf98696d52af514df30447753a275e9d552942049e751b84a8c377eaedd5aba7eafe9e05a9df47d8d0895efe57d59845bad2bfac840d070ed5eff1f4af13b7bf604fec47faf53144deeafa02039dc59479df138b4b6e338c1c0d8c6f00dc11ac1965196cc1a26089c13bfc7d9b00445fb2bd4d563ea53f80f1c3f6e9d627469fe5b5c2adcf01b8cde7f00f646084f75c753c13ac8b31ebd63aacbbfb0881ad35e67f47a6d8ee37ed56618475c773040431beb3cfeeb4a55b044984e2d3fadb7ec776b8b60355b1c274fbf6ff9d6b050e7bd5af080dbc857e530bfc7c10dcb663a101eb953ca6d79b0a7f315c2726f04372c485c566301b3c16bad9efb8c3b2d1fcd4af359fa6ae6aa6ff14d369406cdbf556ad76d7089e7fa36fdb8cded70749)
(br 205
(pk 7 23 0x1d66aeff6b256b7b156adb4fccf63784fe2527892b2d7305bfc8163b532acded36bb8aa4e4a62719e4be4a6d7a24e839e5444f469c51b481c940413b5de437af0375b2484e3b3b87f4ad71283818036093d7e531dc429228735cff2aaecb23b729aee3217f08a35e2ba91abef449785566ba7c23c153a757d885b118b596ea629868b2bfaf1266089c539b0193606a4a5c7)
(br 185
(pk 8 32 0x13f13ba8d5ae7e84eeda5f5795d1bf6532caa4afad559c5211adfe29b78deaf54bbefd96caf46ab568d4b2538f1f46e04e7fe0de82ddd3fddf1ab65ae728fcf5fa34b223f5fbeb64b22755909bdd61baf5fb29b188413c79dc1b9831efe60b3c272782775213957e3531bbe5338ad70386ebd490ae77dfe7d0318da4d198d3aeb16221cbb3856d8d45ba9e23836ae031d954b28d7d54a3d7a1111d7b8c49751abadfc4f1fd0aac772af04e5288e2989c69398345fb7be8d53a4a7f13c49032fdac4935f589317eb3fbc7)
(pk 9 29 0x12d5a8da6d6e7bcae5b69341b655a3b94d7eaf2109c497f834530dfbf9e1195f5c2b8ed657a031e5fcff0a705bef47e2dc6cc382394ac4e29f7c69abf05d61b1e16eebad53d5ebd35fc80c277d33c760e09d7eaf4cc2fb47469cd5eeb7d76d060110297c774641e080e968fe84a717ddd09d934daac2242eb0d1093ce4534da481a0e0594d8460bfc7a500b16c4ead37df5d6ab79cf1cbf8ee032e8ae6fa8ad6af04e1a9efcf493cc695e7dd90ecd61388849cf3eacb8c1916b6073c224b06804e55e236aef2fa9b394cfd771908277fa0f04073ede87fc1043824f6b4fddf5694cb20175abca9a23fc4eba3ff82efa0cc24ddd613aad5e535153f1dd1975c8e75c09d9375e0cd8fe233ff929a8c7e3fc363c6c47f8ffe57a47440dea4756924e6751aa5f831242757a984913fef165dffd8b249e38f62eb678eec1ba27827423eaed788c4f0718d4c618a6fe9214c2d846bc715e537d75aac021171b1d82490d394a629d))))
(br 105
(br 167
(pk 0 0 0x0)
(br 190
(br 143
(br 89
(pk 5 19 0x2d91b8a340ef09ca68ec846a27985e51e11756099c5dfb)
(br 117
(pk 5 8 0xb624a995eb2152bde56dc6e863eb1e5a5b18d1dc33e8ecd60e03b9)
(br 83
(pk 6 20 0x2ec351fa6663eacf6711cadc484423bc10899ebc54053d1a8b82ba273a8395f34ea2e728f)
(br 121
(pk 8 25 0xb68ee2429b3930baae8efde954c29c2bb33be64219b265dbbad8c395ba993875c48741d2ed145b47ef9fecbab221b73ca1d103c33f6874bbf92d0d2a4617ec331029b39460ac077be5d423df6ebd0b11cbec354cfd9857a4f2eaabbafbe8fc6263ae210e95908668c7d9c221279c884344ad1d4cefa0f1515d7a13757130c4f0ac67cf5b14e68b75e6759186dd451771aaf51a3ec26eb4cc55409689c3d8a3899f79c8ba0eb09ca24c4f76ca716b86315b63b217ec1a0e3e60d835fb03dd21087515765b7909c5a09df32794ee1adb6b)
(pk 8 29 0xf203481fbde8eee0adb6b12ef5db307acc1a9e95bc2a905889d18ae99d780691eebe8388e840db9a59390b856ebc29b35853db2351747a069ef58af7c9df07457bbfab51889c2d48b01a5a27d53be7695eadbcdca857ac56cd77d97b351aa79c8850eefb8699a2d45307557da8e138a2a9b1a111c8a303d13e08459203b9e2a845b35b4ed53e844f996a6671545153b2675217045ade43792104fa7068385a2342e1b25df0b8aaa42c5b55029e8d74499ef08aecaab759ce5d04f9d4c16f04b2bec0e1a874aa533582ff66782db86ed28fd1dd759551afa591f666b6d53c156aaedc34be2d080fdcaba34cc0ea9e594686aa5368f1daf5342efdf5)))))
(br 117
(pk 5 16 0x9c5a5315558d2313596caf552caed34a777d928f)
(br 163
(pk 7 22 0xa908d6e8faa725317e8e14efd6c17a88139bacebe44f16b382b36436d19cbea68d567a393cebe23e705672278b5fb49338e525091f868d397cfa5b514c418c26fa73714cd351c2e09c8ee4469a0462ab06d786169a661769eaf3905624e70a057576ce51a45aac8242d3d1d9e34f7d6b0680786393ef0566b1ad841aa719ed677)
(br 119
(pk 8 25 0x1dfeb2f3494196a1c23aef0cb224ea80f7bd48db4e141976efcb3c0b5e7961f62bd5f4d94c0eb3cc661ba4f3497b1784d6f269e4f5dad8d377c36de1309ac4e16526563591f5a815c95ac4342c6abf84b6bb1ab57ba1c75196c92c6170e6eb15db4dd43850b2fbe340d1641d053cf860ced36d899dd4f8296c922726c1a4970c2e5946e79748e1686f59aa2d33fe6e18296d76d7d457d24d5ea592be276aeaf2d88c7563af90606dabfd4278752b57955d6ee830a4dd67cf2fdca09df01fe5a6eaaf1557de5e18939e7275bb0aa99d44e24d2fa8a7573104d27564a5f67b70939fac733b716ae55a9)
(pk 9 34 0xcf1339e6babb7b11ef2c5acc9e79ec43443fb4969aad5e57ca1da77850605be611d5656720a790962e4469e9e7e5aabb67a4a0c0d3b9c93cde765e135b5aa32fc8c16a8d45c1d38b13b686fb08d79a6ead5455eb653ed53549fef88524c8a0cd6369515e5c13be3696cbca83c9f6ca8a8ef2459dce44e4cc277149588c8e27784d609e0d46db64af3ba8af2aecaa54425ef0c621377c555ecf1dcd6d505b4e153b38a998efa489ea446bb41fec06e7b4d822c6bf0492d0e9ad5c4f2bd79b18d49e63304f9e2c59138629ed6a074a91265fd92bfc24f36b576d0a30939e23e0af4ec45dd9c9ad455b034a57e433463df9ebb5b84eb23f72f9cb5667858a3f46cf199ad56d93b6e4b2839d1e2d904e4c2fd9ac3d515b2eaa9248b80dbf213cbf1df653f4f46ed22a0a644d3ebce552dbf78206d9b4a5672bb3073cf22e75eb505fa8455f514040682b04c9af34fb544e20f95579d1e230b6407e09d74e4078ab4c160a4b7945c6d216f3db8a4c9ea2b65d4ba27b58050661abe3bcd976215553)))))
(br 137
(pk 0 0 0x0)
(pk 9 32 0x6b139c8380e14c31689e832082c1ad3047742808db0777ee89cd30b648c736732c96f4dc35b7d57aa93aaa8eab2923542cb3ad457d4c278d02c0c70d271c46e45f8ae6364d76f2b8634b25ab8ecaa188396c0775ac5d2a57cd6eb0d776fd18ed7a8d395b604f749e032a9680e31b4c1b75c301a358e2caac191f80cd73a0d775ab8981d6d82c15384e4d5cd44706592aaa41382bc9124b38e82fa4f3418b9dffdb8c359e535e3a491c6beb4e16785cb2baab16a0e699e2223639a61a8fc16998c59eeb05794d3d92fcb4eda48a75203af18f36858201b74260bd4eac63996a32cb24aa3b7d2146b8d36a9ea933e6af413aa4e645addc6d52e83964a64f08bf6170d58fc61087eb5b80e85baa957cb7052dc752b5fd576d4c468fc571da6697ce508aa4b1214ab9abc30b1ba1a213e91a8e6d9755f6195209a9de8c354a9cea13cd2340761d1ae79e6e2b98d385c61982b364a66a2d5b26c5b0dfda4853f0c0dfdb3cb2176aa3ddf09f1c6b057ee7413174ba144ebd63b25f536bd5647bbec90f48b54b8609df45abd2348d534906753c07af3a85810f75a6a99b0b8180e46c71a8c7d4aaeb30d333ac14330d18ea78c62efdb8c22c14d837f))))
(pk 9 26 0x3fc0a061ac5961a681b3c848db37447e5a4f268cc1a04efec15691cd99ede3fff63589ec14bc93ae0ec0c1c4d53e39927f8b5a73792d837e0ff032d2c91afc5c569091b59dc16a481ebd0635f04aad935efccf2a6088caa15cf2d2788c971a0d433bf54ab4ff17379691b5c27b94622c41dbbb651a0abd4d1709e331a8bf5bb848dfb11a7adeb50ec2e0b21c75cf237f49343ab40ffa06b7e2e5f93c2d4563b26e3113896616ca6834c885d767bc13cf992c86d6348678e06613a36386e553781f5408fd41dbf3b4c6915bf49a05d1efc4ee62589eb23792e6c4b57c4b26f8a90ed529d76cf2c8b81bfa2c42c184b0ac703936d7a830d0b6342198ede46a4bf41b92d6ebc1ef479e3697b104e9609c431da51fe8a3a27152679e2d0dde6e0595a9d9366cf37557248da4e7d435924aeb88fc14fe9f4695a9ac3711b3b491244eb77413dadc885ddf6382759037d)))))
(br 135
(br 166
(br 156
(pk 9 32 0x3bec975712db8c1a8c6a033d96c85c6ea2bd4b2695a5dfaf2bf13fe47a15489925f84ce298cd48382d70173b6b5e4f8d5f47de649a8b8066d710f5937e98cd5e57e97cf33e5e36904af853560a5d9e1abeabc06946d9ad3d2b5fdd0e64d53a3ec8ad1f93f8707b664220bcdf9aabc81066c96b749079a7cfaa53364a8a477cd5af2d3b6853cfa0d52ade32fd19be717b27d92b6ea27d28ae2a6fab5b6896684dac925353896c0c235396c97c926ea3ad258ac4878769c55a1c916d49bacfbe41e8fcdafdfdf7142bc7bc57e7d37d2b2dba90a4ead69ddfe914e29d67b52b793596cf40327ebc45a514e9f67bdb5ad2ce2ae92fc2afdce036d37b4ea25fb257aa9465dea43078e94f9eddf235153315d1f6c86a7a04e9da8b646dacead2177d1c2ccd53ea713057c929cdf750a78731ef4a2b0efbaaea666bf37140acf929cabd69c5723239cd4e4137c2bf13ebf59e2da88199d5e037e9bf75b415c8c264739a9d5be6e77ea485678717eda26edafb30ee29280cb47359be65fa9ddf0a7836fd2d4471f7a7afd15c5a47028184fe67164fa63add5f6c115ccfb4f37ea91ade5b7a56dbf5dfcb)
(br 216
(pk 9 32 0x15e0664a09bc2b60b8c8c1315678566f55a0fddb2315c8f929f3db8c17685b6609aa7aaea5dae1af915f92e2947b4fe3cf2db0791b1aaeb3d07bcdfba4c12fcfaba8d89e7fb5db60f26ec38250310c03bbb3c967fb5cc9da5fbea5636d9c7890e0d54a8ecf9f7a43ed18d38bd882d90ccff2cc0cf68d47b5c7a3e96a9c4fc280e5c5b6d2ceffccf45dde53f7cd74e6c3aac8e1989a0f59ba41ab7c8e1738081b33583d2b16a5c82c3ba5088ccf1a0d4bdd544fa632571a3c16bfd45db22dd55e4b6aeda4aa90b6cc27a88da55e4aba732444caf7d1a7637b06b939cde7116f1818e2558759e38a29f9a4de3638da494dece0d41cbafcb33241a465a975f84fc894b369f3a1eb08552fbc33d0afeccd4d3f12306a9fbb7a764367949afb51d7ccff15da71b6c263c96ad883dbe13e9d242b3ce39a20dcb)
(br 212
(br 174
(pk 6 17 0x38d5aa76b48daada38d6e2b695a9f7b1ca94fa4fe09c519a714fa7df847ad5f8997f2b17e551e99b04ff6611d69fe1e9fd2b4fd10aa1)
(pk 9 35 0x1b4552f3e4f58d9e0a4ce352f3ef39a9c969f8bd39a9d7e1177e4b9f19fbe958e77c2e8cefad877f3aeafc8ac57239cd2ea77146d3948e7353fcf4ca983ccf668f07ad3424688ebf15ce9f92d1e4283d664740f55b9df359bde25ebc5b4b4104baf53bac3d1ab3c955243ed7a83e23f67dd297907f5b59d79cff58ad9e63ad267de1ffdf4bfa51ebabf41ec991dc4e6a72085f43a0d873db3d056354fcdb669783f116e323921f8a3ca9ce4b4fce983cb6b3030de4677f3bcdc1e919be24ca9ad5267bf3a56cbb1e959cd4e4747d99e7e4fbde83f4e2d93f7ec10ae735ce68947684f7bc69f7eb566fa7b063d3c1b1af7ca29a7a467cf68fb41e471f7e93054fc4c25cd707a0cc2cf01b6b4e42ad512392fdf27d067ac989f77cd72e72a9232141827b4e6af38effacf62ef496da4c8e15ef99131aac1b05ce08b6b3d3d20a34c66b76c61a9ce487482edd13aec566d9783674fc74c7737eb260a158159e28cfa3c0ce66b1b3ac94afa0cfbc4260d82aa43881f5cfcb61752d7efc03cf397927bae259bc577930c82d66396e345105efed3d8fed7ce77e5651d42158f39a43))
(br 220
(pk 8 28 0x5737a66a9153faf490dc646e9155f67fe701a7a6f549ca5f6d6da57b245688e70e9d2e3962ffe7408619ca57d7d9ed77939bf51b3119ca2a83b6cda72cea04060f56c578d84721ce52db27ac2b918ae9cf9a8affacf8e6ce86bd453574b36b6ba5d3343c74fe51d691cc798a1cbaf7b4e6091f147d872df9189346fe612672e48b7409ec17ea23da037d15255d29b9c446e66b64c1b69b2415d68fb1526e2645647)
(br 186
(pk 5 11 0x10a6e14feb3f9e29577c930ad14f799d21d6d6677c8e56a067c8adb5)
(br 240
(pk 5 14 0x8e5a53f7d2eba456424dc8e2a14f459ccf79eca2b5ce53deba7315bf)
(pk 9 32 0x4259ed3922d5a7d32fbe1165af677d829395c7bf5a47f15d745b15d276f9bcf673151310d48e6fc6754f7d7e8c7cd8ecf134b9d6915f89748db615a93f7defd1221a4111dac13d3c5fcfd9e0672ba0d5f98d9fade5a7afb209adfbc5a9290220a4eda7d6b504fac0e12392a366a049c1f91cf6d0e486a075a5fad26938817514f0beed85f856cf1b154ac1aba14f479b438b564323ddcdabec6ace63caccf1f6fd69e6b0d82acf275fb4ed76792bf79228fb34f4736bbe267d06d77d304d1b0ad56d97ec9c77185c1b15c55cc1502b8ac6d9e6369e4bd640bcafd07fdf68739bf7be73d0b63d2d0f65a14f126fdef9a8e8aeef881b30b6c6bf6d2cdaceb0d34f38fde54b4bf739624e83378b4a8ec5a779550e71976d39ae921c578cda618aa32e8b5c9b45a5b4ad52f39e38d21a56a3b5a67bd849916b50ea38429e0db78a97df36088b4ac70799fe9b6e30b9ccf7d131c821711be9b2eda6654cf96679a4867ee799f5cad7265f9bf3883d2ad39ed5aa9399acae5111609d146d39a75b12f18f7d4af4870a6d951ef69dccf9b781b65b7cddf24cc70ad14498b4ff1dd44b6bf71d68036dbbb5dc6571bd5abd4b0aef792a79f05b66ce4a2b9cc2645918848e1356955fa2b)))))))
(br 174
(br 117
(pk 7 17 0xedb6950af1d6ba9a61ea5055a7a45ac47135564feb05c6c2a2798d273fcd451ad717222b628ab9e07ae71e0f6ea5e1ca3c47fd68367c97faeabc3ff26882a3de31eff27187a7fa2c5c1ebad9eea8f15cb)
(pk 9 30 0x6f9a5c484373151ecf721ac9d34cbad1cf584fbec49b24a617cc60d3fc65f195484df649fefd85527adce9b321d9a5c2e0c9eda4eb6c1e6959bf5e317adc624c2e7f81babe7396ba6ad830ca9091b5d345b7d6af9bee18d2c906d5e9ac9a4e13da2ad9d5b58ba4756ad3fcebda9abf3ac5fa81a0b0b9adf47ecc947b8cc6fdf592f47ed29cfd96dcb594d755e6d22cff958d72e3fcc95b1be2edac1ce23676d5ee583d0ddfb2d9477a85c2c6fbf782f2b1afad9c6843aaefb865de74634b86b331b4e836ba663273a1750660d6b3aa0daebb2e9443967f96dcd2cdc81ee4d68f7b68373c6b24cce59b3a2c5c1eb3ccf177b128dadfb8a21cb12f512e08d21b8c63b9285cd79ee61936b67c9557658d441af51b5d66ad75bf19cd5475ae7f5da3f599ed3f43aef8d32b3fc4bd66939a67926252b6fc5c37131928caae31269b4ccfe1bab4f75e1167fbace6c39557eb3ce1a86ba8d2c509596b37cd9ec1394e12db27b5a569a6369ed37ec6aaf3a8bc7f9))
(br 182
(br 185
(pk 6 22 0x1f225b16ac3a7c693fc1a05cbba5768f315c6699045c536d5dba5f4af4637a5fac90ee43ea5d667158f5e3ea36b95ee4c6ddd129aba9fe39ebbf0a82ff639cb)
(br 195
(pk 8 21 0x340d4774e9e175b4f42f74f38d260be94c2897ceff14f6625fd8fa0d3515f838e11e09fe6f87574d95150417ea2328edeba9051e23e9da61d76e1b3c696baeb6bab1f2c0a20a382f9c9566eae94796c8ead0abcdf2a9b68884e2e496d7e9b33df4c9ba64b788c85a70dd665bab0694dae2f7259efd8d484a72efd14f2c57ade70b1293f6f670dc6f4f88672882fa0bddb26ba37f5ba596a28f03)
(pk 9 29 0xfd6b96c74902064669dd23945dc66f232502f5cf26aa71caa61bf4fa807d642fd885921ba7cdee938cf14f3d3a1d820685086ab3cdd46052ffa5ca46840a1b316c0cc94fb65d2a93f9193ea73a6eef4af54b4e42619be59dd7e858df57b25e4c6c13144f0ee151b55a57af9c38a5537c2cde38a53a4e030d6db6baf4bdfd8ffc9ce38f87d23a739261aa4e1ab7a99d3d7b41c52de431279c1672b5db57501b6b8670f24828e0c76fad756092b5786e45741e8ee05bd2f71d452be9575d5191a47766729cb9923718217f446230b453334eb6c98ff30d76d537ab506d751754b92b26462e36a385df4bd793aa3502796f6ba8a4a972a40c479c47fab333bcad859929998a48af566d3afb6b9f5d61702feb260b3cdd3af1efc0a2d82c0dfa6f4100f2482d5d5f0aa052eda9a78e141fa3ec1e687e9f2d9f7ac56aaed0e70f4cc7eb34d1d76d7af2896c93130fdebfe94ac8e205742b9aa2d0e99c8fd6399f9d21a15cd53ff484dd7f447a9e79cf1e7f46a8d8e8fcb)))
(br 206
(br 70
(pk 9 36 0x19badb6c94d355f09985d6458ee232ab651b76cf6aab7c8aaacdf10bd855658eed515d83e78cf2715079bebb75aef22057f9e71dd41e9750907f5099d74e003f45aa4afcccc76fb54435bb49a6f759fe175fb1f88e1e79734e0abd4bdd6f9ba8ae3719c94df22dc7c309abe112a7cd152ffadd442a6e21767b4eb6609c38d3056df46f24c1eb2c94af99f7e62b8c94ff75aa41ed6a682daa1b85fc9a72ae26dea6dc77ccc77d731e7860a4a821c3ce5320ad818de25cf4d5d84db27f86783f27942cfbf2feb4bf5563997c5d4f23734ef621972fc161737b3ce541aeb8a5db54e67a09f4ce07662d9e4e1aa986e33de70dcf7bab1d7a019d71a7fb7937883db781dd3cb3828a94d5f4b845a78599d2975f4f2ebc119bb05aa2aab63baae94d9eafa33882d9e67852992ab46f9e6ceeb14d563bb5519f49b7472ba0affda3c8b9f55f089c954645fe793b8c51ba3610dd59ec75dbfc9)
(pk 8 28 0xc914e3d31574fa1a9382df0f24debae2bab1c16cd91e8a83db3ce1aeac73159e5fbeaeaafac391c970d07aed7d8f56642359bc16c390ef0ca75fa56b3d3cb8b606416d09fadb83f126d3ceb7142f836629d7272eed3d69177eb59a9ceb49eab927874345dcfc320b6e08415b21718c5e19f72181bf311b9c96ea7d4bb6921c0c48df6c39caad90d6dc6c715c65391883c3733ad8ed3c5f86cb91b6f0c56e44c64a0d90b3dd28754752f9758ad276d599cdace30320be6ed9d6d769b3efb1cdf67a0ad4a79f16c5b24d2e7d69ce575579613))
(br 210
(pk 0 0 0x0)
(br 224
(pk 6 20 0x24c14d5752b7ed3e15cbce1275e4fc9c49ca70d6b1be0f61c157ec813da3daaad7535f22339266b5141e42bfb301905fa736436d)
(pk 9 38 0x4dc75784bfbbec0de872ad4ed7057902c3fdd64af27dfb55997637da4ed65d89dcc506cdae7bb73d02f4d74e47f4e4a6649d7e4191e1e4864f0dd7b54fad8f52b3cdd907df62a09353bf614c975aa42079122cc506c2df493724c21815be95a7f4e4aff43ff49bd757e4255b31fb126ebf210d3e949387abb579ceb60bf47fa9ae919ce581a63d761063d5a35ed379165375bd14ead378dde292c60a37a437e300dec17a249b86fd9783b7b2e91dd6641f9260daee74bcc5d313f9d7634a7fd605cf4a4c5f70794ed6fd3a576a61a769ed5870f59325a7eff29957e43357c959eba34949845dbfd8b3cee1e59a790ca28269c0c53dba799275e73ad5f07b2cc95313d658e7f671abfac345a81b2e57a982c386d792af5682ca7e476aba5d81b0eda412c566923f732ef21c6c3576ca668d84322d476ad5211dd5a6f8a8f44f30cab30dfeba93bace191c688eedfa1be7386a60b1ce83daa7a9a93a351b314b3eb67ae992a6eac77ee9c353ec39cc696432080db4d431453fd17e4624d92e1b1f6bd208694f675e7b886a7cb3ba032cd0590db4697d)))))))
(br 165
(br 166
(pk 9 27 0x9459851f7c829e955ec389ebd09e4b01b793e7695cb87d4a0e6d8fb70ed6c0aef33eb641394b89ed76d41916595eb552b549be3f25d0817b44991653b4cfabd5b9feccff099c56d42eaf61cdf37a7f38063fcf9f51b13cde834bb39878f10ed2a0b92f18e21329c55870b91695aa55af25b9f75214606a6f5d758985c1b4bd9ef3729c5713c6f97e214f6d4e35a4af2de59d4cd396e230c6c37d3fc168e9963d1547643369d47bf33af6a7cc97f4e569264595b3e4f96a3947a2a22ce546a707a65fcef42784fcb0569ebe6bd29d3703b838c7c6e26bad6a9219f4e55d38bfce31e8e249916c8672cfacf0e6aba9fe01d9bc9ad9c0e90e24c8b6d4e57a2aad133a81b9675bf94e7205dab335a70e2383b3c7e8f07a72b0e8424d5aeae289fb326e28723216d454e28fa7fa5e6f9168e76174fa0e7623a2c50e2b9fd1e27db7d8723ca8934be03cfb8d5f2b2d025f7f943c7eea2647e3d1feb64567143978fcde48b03d7f79d38ff410aa33893c09f16f9c4ec97c97fe7aa8742ba66a8da173e9be655c54d36faf209aa3d538aeea7fcf839e2af8fd4708fecab919c769ac8ff388e4f69f591fa1c9)
(br 174
(pk 8 34 0x156f20e015c69582ab455f3cf564ad2b89ab4f688fdb6b9ef38ce33bdb60d15be5fd5e5b3cbe9b7a9b5d7f61a8372c693dad68c55ed3fab4b66f8d7d52e0359f58d632518d29f59e761d960372945c72b536a13fc15da6d71d5a8aeea1b44c66fdadb57dac4f7ccb84427f6c5be482a56134beb486db6f651e978d7ac1e83dc949de4c613677f98a116c9ed5b9dcda6b757d3ad56061c36d3fd7776da6b731e434ad3d47db647cb04eb47fb4e3b0dbd19fb4fab37512833af0a67ed8447d06dd029dc35034b9fe1ae5df61fe072530fd6b645add560a6aab7c87fe73b86aa628e4d79a6eb56f1827d435bfdc72e7518fc992b33976de5aec39917fbe8b8ad37f4e348ae9f71aed74ff250f4268f711ff24cf45d4af3abcbfc06c3aeb68d2077d4ac93)
(br 116
(pk 6 25 0x34f3875e7dc91dd9e7f3f7767eb279c8e5ebf6693f74f13c9edddab2d27cea29b3e90992ff67866c0ae96da1ca4c0e037eb4feb3f440d995e4729da7bf46965ae80e36da4161c269f643)
(br 156
(pk 8 26 0xcfe52729abeda9f4ac4080c2614fc9860375da423badd450b8072e710dcb6117f1c541e6f9bdc62ddd01adf3803e1cac43663fcf9e5c46fba2ab32a46e718449656a7472a43367b69bdf4da4b54cbce19026a0ac790dfc371dab35488eb66abec71ed3b80c40e58e1a3f6aab796d0184c4081b3daf17db2c1594984c2e7f4bb91959ef5e96dae2376beadb4f80da7a5f1b7ebf641)
(br 171
(pk 8 25 0x64be9c899d928e317a8cf4709866cfc31fdc8fea64b3510223853c8b9affa3f5f6bc595d34a5efd8e19c3ce13edcf3929792cd5ae0a55df6e2ebb45bed5481d2f76cf78d2205d6fd2db5cee6ab248b4be42e2e31bfa828ee00f2bd39f4b297c8b4fa6dbe672b5574cfb3b216984dc493f5daafc861939cd6acf7baa8a2a67ba533798a173f9f51d5e5b6b8d297bf6fd8d8daeaa9353e8a8ee5b5b79641)
(pk 9 28 0xfa5b18a172cb3dd6fd8fa94c90af0cb67fab48d34876372ea110ace718a6fc082e5dfd845d63bd5868ff5d598193f411ff960d2b2b70d367b4251b51775909fe5b75b9c8fd64cf5675fe8457fad33b10d1ff964101b68d74f024fcb7bf5a1d5a3b9fe5dda06a534c0cda82c91bcec41feab79ce12e4a9d6e9f4b869fb5349c822e37e584c5f71b22de10d812c98c8496ab13c30f3b90d57c83115f64b93dfd0381afa17af49c24d4ddb33abd280c93a3fda5796504261422b6f59adc2f90c164b36d739a5d5c4b6423b85cd3e4849e58680d90c82dae1a7d8c90a114fbb65b5d33f5b2dd4e1b254c9e819d790c8223f34adf684c7631b2a417ea67019ca5eea8ab5ceaff15cf22e7392ad15a90ee1a8a3b6f3e8dc6fb300f8817131d916d70ddd43d05df422b6794a3785ebc00f4ec9cfc669c17eb423784fc949d2b4facdd5c4ce545725052138bb4da369ae76b8de06d3c350b1b1b4957b6eab1d86eea5b8196ce290cbc6f3f8df3f9c36f15da1275e6df2ce3b0dd643e9fd6464375b76f5f65bcb47))))))
(br 185
(br 115
(br 166
(pk 8 24 0x16496237ae417faa4765681884ab8cfa0736518ea078e6386ca66c981d71dc947f595d2089fef8191eff1860e6492cfbdaba5cff06d2f599290b4c8ddfc7938473e75968ec2d0b38a02d2fa4d78744626c96b3be1fe7a17772b58137d5297039080d8e594194f3c47e0b5bcbaa55a24ca710acc563cb7477188e7d608edf354e492e4f09918b74623e49688cee0700eb72325058ee6aa612efe0b46ca69f91cc713c3b8c8ddb75ef8520cbd971df48ae134fa66e377d92d5ca747e8f234b76c9fd702c9a97b24dba6bddccf5331fadbc35cb10896ff6c81c06a956953066f63b9)
(pk 8 25 0x82951cfb5c47ad283c260a02e0c57b765a38df1efdaec53adcd243a0a0305904698d807924b92f2fd3c029a80d1d4c26d1952c88cd27fa7d76d0eeb259772ecb5980c0b2363acd962d4aa24c698f71f7c6f12d648c55964bc0ee875714d4a709904fa2ce39fe0720fe311c6d7db25661c5a36dbc06d765f0c4b23639d77aef9c3105c36f47f3f018739785a0f65b27a414eeb4fe3c0e4991b21b864105216b096127ae7d2597b1d9242468d904145de1b8c26b741ee96583b3529d5b665b81b5c13c2c6c0bc977d1dc807af79ca7d25b3c8b0a559f49b37d55eeb3593556e68c1ca942dfcefc780a1699a7d0b2c46bd7255955fe050304c068fb32d))
(br 120
(pk 8 31 0xb57e2bbbe27a0c96fa3555af55a8f0dc138190a5cb2c700c8d09c06e35f9081d563e86b597f8e1ab18970d9b7ed07d600c1affd934d1a8c161ffd6e19180c169b53034a67d231a86ac672de3180cd73f04e3784eef88eb8073789c84376391b5c17fa38e80c1b6c84556fd086b6d1b7ecc377d8ec082d36d7236e41a7ff6c46b5b1c5bd72501aac6a592305bf5fc53187ae772ac9506fd09c6b72d7c1)
(br 101
(pk 5 21 0x748ddf49496d6e303b1d7ec1237e8ee16d7b863fff611213782a0dae41)
(br 99
(pk 6 24 0x4f24275fd7e4bbe1e8a7bfc727bd4131727b5616fec16278757fcf5fb9a5fac97f824f40c965dc63ff6c9ea123039bc4f5fefa53)
(br 90
(pk 3 2 0x97a5849a5)
(br 125
(pk 7 28 0xb14d4fd813bf34c6bd7faee3b46ba4ebc722cfa1b9be552c818fb7e0b718ea966346b78358d0a830037d71dd1655528ffc131d048f0ff37c681f6bb4fd53c7fd69c741bac4afcda0f19bbe9fc2badaba0c2a96bc25f59c516a1)
(pk 9 29 0x8d3e80eaf6aee309efa077f3e9fe4b71866eff8f6390a0fac4ee184fbf09e8cbba79fe8d214b03b1d276c974c75eab7e92f9a08f7ff592f9a56cd969160770dc63f9643703dd03061a53ae353643741b64c1ed63adf51b6ae9a0d9fe1a4f55616027635b67330dc32a82d2f7d410fa9a6481b59644b61bb646efb86833ad9210cfbd1b5f91bf534c3631ad044b0d05e78fa208185013a6c0d8c848c160a7fa6a98b20e31381e4e33df4aa1bdd1681bf5a79087d13b24c37f41f58349e85afc634106c8c7d0a6a165f4fd46c51758c7f757181bf43b4104f38413ba8be25bf0b6a787d63b6d814fc03b95a7bf57e90e4110cc3175d69ad5c4efd0d213af1cba4727648475ee3210b23dfe2085d303bba93a0d2a694d5675414d908298a221872d7f91c4f418faa6593aefcc9af1ff5675461278e169ff36fd00cff70c5a17c4f49c8c96537e82c226a00d2757bfc8c4b7e251113c4b8e271286807df0506682e3211700cee1f427056aefefd77d06d3208446a9a7fa6f0477efd27558aae8d41acf6f)))))))
(br 125
(br 205
(br 115
(pk 7 23 0x38d8134ef7be7370d921e8066a349feb7027d74277d55d4bd37e38a3df33cd476b21a8ed8ecf9786feffed33325fb6b09e6b89c859e5a211bfacfe2a3bfc60621c73be165089dc538e6677e89c699827a35e7195ee36f954b4ff03b714b7e315639a85bfb57d5e75d)
(pk 9 32 0x2f4b2bb98ae18d206dfaed375f45d2c14ccad69c55c3511a46a6be4aed3658e395ea663abec63b0dcaa27c27a2c92a85b3dd485d60d51ca662b7ae8af6f7f85c254684e1e8a8b9be6f29bacc651bb568d2e95b96fab82cea3b74a386e3ce9f8c156f55030c7172cf92a986bf154bcc642cf17f8e95047f7199e0bbfd10997ec71382cd71b9fb9f8bda25a11e0f09dd6847f7eaea7ee3cb32c7f4a03af9d6cf796f034eb4aaa7197a5b76d660bc8c6bf1085a76a3e4f3821b8276f8764a1bdf79e9397ee51a76ffa60eb8deebe326da66a21b8b6bc1bf56fd79cf517f98e3058cdf4209d8e0af985da75e6f2bf323441bd14c6d8f46198a947f92e79fb1a84e93b5d7ef3560bbac1eafebdfb56f1e48841ee4928dfc61be84ff63ed40df260f690a9262d551bd815690b4e77f3c7627bca6d1ab7133eb5b8c88f40dafe30376fb8d1c8da291bc562350bad29542a357caef1a72a6dabb5f046fab7f25664a3b8d5e77fac7f969286ab274e0dde7))
(br 210
(br 116
(pk 5 17 0xa8ec4ee1827bf387d58e591a4aa1b85a4993f965fc9c82bed55dfb)
(br 166
(pk 7 21 0x174ab7fbe4a1d8f5455e9df514a1c1375d6fab7befe1d96a4d0b1bf8703d3fca8d63f41e37d45733be8e23f0f68f50773f6e4acc751b6a3aa0594f253dec3cfa8abd69cefa3a3f41e2df6f539ac815ced77ee78fa6fae8df2a69d792ab5d67ccec9bed7a5785d04afafdf83569e7995725fc9abe77c9efd5f6bdcb0c9eb444f69a8aad598b5151d8aeb74ac8fd1d872d)
(pk 9 39 0x234dfc347d9c57ef7cccf764b92ba6f8dfb596036ab0e412fb062a3e398ed7379c3bdbf6ae497ed716adadf343e1fbe154db8f9276218b9cdee55c7158eda857cdfbd0792b5d3ec9b61760be6d5255dae905b5967d456639935b1f95ae45fc6f17f938e032089557218de479f1bddf47f6611f1d642535959a73fdb863bcb6be98eb72c81a390597d43ff7c2c02eb58e9fc959b219652b31d054e050bdce37d7a8ad3eef9a9d6fa8d95615664157a39646e671ff8e6933abc3725bd8bac2f95e16d72cb2ff437b7c35af8ff6302a7eb217167cae86a164acb5780adf5fb274f02d924ac15d599502f5cfd3ff502f2637f5d13987287af392172ab04ebea028f7e4b4eff609e7a9e528ffaf65df9920357b4d5f658ae7f2a92bae4d75b47f0b2d1443b34babe62d5c8a0f2578e9f6168dcb20ddd63f4fadda1c93)))
(br 166
(pk 8 26 0x676da2c74be671ea8db05f7cc3cad1f944b47623a128dbbf338b9c7d51e27f1cfa94efd14c76d3795c4ff6852bdb5820aad059fe1751574daeb8f3bf3ee9257547efe1fcff6391dfae92cb8d7e6d11dfec7d367a9c85d75c37d82efb21afd1fcfb5545748b416eada9c526e429f8291591f2467a10f4e3c934f3e4fbe8ecce42afbf2881ba87fd9c7987215983c33f39f67dd4162bae9ac065333e3fcb)
(pk 9 34 0x1bc371d346beacf37c94c9eb2cb2d1e64aa91e0dd44aa874b28f06ebc3367a4e9a15746f030d3b40d34fb596ebc664b39280d967f0dcafe36dabc947b04df5d4d750186e2b9552b0b8d59683cb2da737ccc99f0598fd26bb6f19d7878d870d5437c97546ce624df36aa7dd297a8e8ecb2cb59a3856e4a3df8de474131c67b572a92e72f704b28db5dc68eaf8e2c9c22102d663ed0cccfba6d06929ae352f20a1025ce0b20a17559a5624ce6539653ee90d78cd6af471a5b57ed451ecbc860595335472535b8dae036d57a8a3eeccb1fbc951469c767b5c94477d08b6aea6927722065f9579c3737d8247250a5fac9b6cc05bbea1bc280cb344ce2e59b68581642474117adf8f2efa7be1ff9cda5fbf6c14f955b5fe6a7f10eb9b5f405ed9e99f264a64d784991d5f1a9085ce2e9ae895b7a97e1bd992b7336818037fe599d977d8bb167032f5fdb41a7d5ff5969ae74bbf9cb21736a162ca7ad6bb842ab9641e53c6dd4c94157c6bcf15cefa9ae8456e941ee4437acc77529aeecb5d0dd5f67965d2bf7d02e7ccbbb15469628c1efbac8ad74c55d8d29f209aa5e03fd))))
(br 120
(br 195
(pk 8 23 0xe18de277496c0e7d5f8d21b8c7df3befe33cfff09683fed0b5f81dd6429447c7369bf5c535d0d195761cb2bd2376b8caa9faadaec73f9bd19b5667f80cee256be0a155a5f126ad30c0ec754b5d769f84e7e98ccfab1910333ee956843bde81a47557f8abc65884980dbc6f33c1d06d75e92a35f420f74dfaa54556adaf4de97d5645b8d8ed5d18065b257f119dfa22d2eaa96cfdbf11dcd3f1474dfe4f89c5b1cf1c272ce79e6eb316f5974aa16ff49e46cfc275f953a609f3cff632884fc7821d66a6f473be2774893718d215547656d71a5767f2d1fc77ad04e2d74ab5fe7492b2d1e85a0fb738ff01b1a71db7d6d7093c7037fa7edd1fec1719089c64edb5d0be9f836cf46d52bed8fb455036b)
(pk 9 27 0x25378937ed44ff4db5f044686e4fa339556e32cdc3426aec75ebfdae8e29cd39c0d5335867a1355e8816434db5c499ac0e770ff5f79c8c857ee1aef48a759a5634b5ff48d1dba819877cd3e34a569f91ce95d1a58155b8c40c6c4f82c69c171aac34570409aa57ecebc310b5cee53288197e5d9cf4bfc46c15fa88eca6b271927df02c4737daa3b59aed3e9e9ccd46747e193d6f1a5d2719261af526de3a3f35ed11a56477578427b1addd66782d088c6e9b6b88c6d76e7b6c1085b21abe9b29b5f3c94ee4adb5d536d7becda06070edfe233fefc39db6d63fc347f9a60e499693e76bd074fa56065aa936eb94c53f4a7e8fd0797a8d4500f54ad4fad95a8e25f28db6bab55f4bf3fb4161e847be593be2b80c3d7e82d07a3f39ba5afc66c96e06de34c0d7df51281d9eb736969dc2394cc69b37b5c8ce5539ea273636c3d1b51facb383c478fdd2fd426701877d2a2bf4daa78e6bdf8949f1e97f9eeaa2ab0885f784c6fd6ba369f91ff4abe0f59ee4ba234a572fd7ad39bd4e33f39ca4f11b58c7b721db8227))
(br 166
(pk 8 26 0x33d1b6f3737d52037526e7f8b56649a6d857efaa4ce9babe127665ef5232cdac6b4aad1a79fe316d1355158ed1e4221c2ba6f3ded556b4e6b759f2159324851ee90a77c855aab052430b118388e46ad4f9fdd2432b2890a3c5769965df56b8a216789546cda708ea380d92132311b567e0f3a422d4e97cdf088487d353d7a8db4fc03cf00fac37e79a1a99faee86aa36d52a628dbc747bfc4a532b884a68d9e6f9f5fbe75a3f8c13b334e45919f4e560909686d2422ba884da747c1f87)
(pk 9 28 0x23ddf5dc26ce59869ab464a7f75679fe7ed0aee64dd89bd126a1d8db1b4b7c37dbc9662b1be66549dc645f4bd04ebeceb6c955e035dd76b3df41ee30a0f67c76219ceecf353780cbd7181d2bad4f83b8501a0b1c8deb97bd40a6f01cbc379ab1ccfea6fb8d5ad701ac9df1dbaa7dd64986ae667b3471282a0f2159aeb5d3eaf04bd536ad467d1dd759e6f9fc41a229e3ca36642cfdf3a84faf916426f2ab0e6fa7d55d5ed767204ef87741756caeb268dd3cd5c8e4130d367bd9eceb3237571a0fab0a3bc36ca7aea8d07cace6164bd775e88c72926debec1654a16741ec9e927dd28f63b8646429f82dac46750a42364e355b26ce8dd57a6ad79586aa36ddb6bbf647674f839fe326f41672abeb4045ef5e9ca476badb4ad6d295a927199fe14e629e01fb64ebdf9a05bad980e499c6715440ccfd614e7fd5a366485557028567539b8ad3dd6b36b2d))))))))))),
(br 166
(br 118
(br 137
(br 135
(br 115
(pk 9 28 0x27a9ecd3084cf6938192aad07e42aae2ef3ba63112f97fc568fa8a3c0e9193cf3b4c699850fd810369e42077e3ada928da5e403ae9cf07d6012ac9b3d6cb5703ac09779382b18bfeaf806bc3e7073aafcb2ef2f33827cd69aac6d2af5e6ed2013dcfde51681d6052f79c59ab969021a54bd345a9d3da3649e7eaf957964e86d3d79169a193596221a73f0d89de909babcacc5211ef93f01e0dd580da0f23cfc52eb25f8b71cd01be9da93ff291f8a415bbf1b0edd36e74a7ac5a5eff8a5b55bbca9119eb49ab17ef5e8e2ad2b8ec3e8db50ee8bc99f8c528fa188c8452a23b4a34c0e86dc5ff79452fdeb74fdec4ebbeee3a53d08ce80f2d214612574a7469aeeab9dce748579044b4b17744ef6931779a0d2f1ec2b2d77879d250d666130d2804abf217cf69f57cb38d12888976579b1667268575a4f3a3dcbd0f6b)
(br 171
(pk 9 32 0x7bfbc1b657099bb0241468734b357627797e03d8605bccf730cc21e9aeecce77ad883bff370a1f490bbe31cedfb0277d487c82c5cd46a0d9349ccddabaeeeb0506d9de4227b02f7588c6735dddf4e836dab87abd20b02ba9b5600f4da1905df4eb8b026318eea589aa1e980f30b02416b52ffc2ab5d9b2e98c3ffa3ddff18994bbd242e2ced94d4a572fe7ead2865898579a7d3f46b02ff98b4fcef61aeab497fbe023282a759cb48841f4ebdc8fdf4fa6cc2a18b4efdf8b48ef734783f5abb71e3061b0996fc63ba0a9f9de9a1f56b8c5a4d6fd87977af93ead7bb8aa57e6cb8cb497e23c1e06fbaa4cf5a71e39d0978ab5528f2c57f4323c9de9715d5fb8e69c45a477f1af5e6e34e6352a25b3a6b49f2d317ff478e6ff834b77ef783d4e8aba078c7c0d55af576bec910516b4e8f5f96d5f5e6ffa35b205fd674f8aff4a7e7497c3dac035e0c35b1338d0c769fbf5d2a274bf43d3107abb765e65a5813bce3df57c3ead71f5)
(br 164
(pk 8 23 0xd33b4cebbd7e7971e334f9c61d5bfe30c078ef67795c78c5ad31f34e8e7bc830fbc26346b8ee9457e7297f7452e2f230ea47bf8de528e8f9a72d20f8f9a748ed164ff4d57d223d98952274debf53a4f8afab9abdd16e34f27bea79a796a2cfae5e15dfe74808f15573f718527c1594ffa7cb4907ba566e241eca79715ef58b48063c7323a74b43fcb480f2fa84d73bf71469d2b6293bcea7eb9a5f43d5f1e7947c1f4ddc6259d6b)
(br 94
(pk 8 28 0x9a30f5818299422bf3d8b89bc26b16cecf6833944c62ffadd7ee37955a54b5f904de187e30dd4dabc9f2d1d476d3a6e7977aad36758d01ec09053f1e1a7718bad9ca99a0d5e2d00ddf35b0e6fd1794f6ad18b624e93c02319a69d784144d282d47cea14bc030a7039d4dac5683f06a5ef09ef3ad29feba0aaf06d296487031852e991fffc4b7e01e5921c047e854eb5908b7a4d3a0cf3d493b2e749d42214a7fc2969)
(pk 9 29 0x2cc0c8e27afd2f9acb26ddce90a71bdd8dfa74cd835062d2a19fe75328ed25a4ca01f5b64f38b2ae3611170fb8cef4f5b547ba4c5cecd34f0ff8461ba0d3a93a828d9bebf23a6bb48457596a3ab9e7de7c3173d510fbf5b57932aad2f034b4d9e4f306475dcbbb29779a61a5e8dbf5fe69d45526af1f5e579fe14ea02a1d7c1dada86bf718b45a5df78556b12fd52f726eaee365bac4f757bc0fd7827e5ac94a9016a5345a0d8350fccb3f2438999c9a96033a42a3ce609b2feaacfd75057cccac38b5ace9169957738f9521d8413043c3b8c5ad90f9caad6d51e3b3bc6230f4afb3afe6487ef9b50d9f1c6539ed851c5d30d45c6e21b13f3549be64727cec5b7b478265a7327eea730564d949f01b9f71e97841ad3d062d27d94438f3350674f262c5b54dea512e73d8768e5b9680686236745dd960c9d9a731685273fd21ce7cc431fd6c74cf2e24b4691c3e7b168ed9d5671bba1)))))
(br 127
(pk 8 22 0xe21f791692cdaa66512c4ce665f35dd70af457056d93930d3ea2dae736989ccc623f88bbcced5d274723e7323aed3e7fc2b039ce2c205631cd97acd96d32a4ed3845799b674857ace312d211fc57417a8b93a0b8f906a64e8ec719d87a652c4b61af5274fda669a1e9d72492ee708675371e2ee77ac4e9ca5bca9fa6c928f651a79eee4eaefb72cbb91e72834b15d2f1ce58b499463d3b65b577dc3b672136ecadce42d2879e67d9c0bb4e4da82433a5dd6fad49d6b0276f1b02d2851f96eb3a8996e779694ef2bfe3114ed40a2d3fbc2d098b4b293a65671da5effbca423105d3179c3c9d65045ca6d1aced3fd7b)
(br 115
(br 175
(pk 8 26 0x5ba7dac5a68dbbe8d13f8fad23facab466990f195aeb4894e14f69f2b764003f298eda1c1b21e9bb9567852f41a4f3f34fd20d9228d843b5a50e171b540cd320ff9a516614abcfe4e367255df2c05f2724aeb0acced3a9715998b2d0329d768fd332cfe68d869d021b7789fc7f7c30fb3a60f0a8cefcc85a59dbbd8e546f438ad59b540cf6f9cf81477bbff306d29f34f4f9f7d8bbb8435b9632d19df0a1bfd206d3c5a75a6ec59ef8e7405ce5686fe71da8ba859d6cbd892896e112fccce7b12dbf91ee3c4abaaf2cb799a191e3b5ddc6999ed3246f2c243cf0d9b39f781cb8e818ecf64ff5783569ded95d43d973a4ecd8999f8881599c283ad6a4ea982fd0cab978767b5ba130969128a5e546d567b7fc0e894452718bac4a48cf97dcbcc2d362cc3d0d0f6b)
(pk 9 28 0x8c721143d2aad5aba23e3794d91a465e7b25a42d3ff11cd5dd439fddca7e95b8a45a28dba93b05650eb4df3a6cca1a2d8b27f799775d41a0f13279a0f645a53b9c063e66246f705a61e06bb8629534c2257ba6d0e893f6716959b548eab4e8b5ff30a873221e9b3101aea745a4428bea4d2869f01ea906d2b16115e687a75ac42e909b8d3f081fa0f9d04eeeeb62dfff779ba868c529ab33a7397df501adc5a532141cac33374be130c30bee737541aeb649518ecefcd91a5a4bcea407c42d213585af28c6868fca714be602a156b8c52218db65c51ef29b778a1a179362f984d79a6ff78766c67cc215ecc0606eeef602f52b45a78a4e5e606734f8ad0372f201815edd5434c96bc2ff80648659ffdb59a3151269485a47b27e59c65e2332ea445f579b8b4527b3ff332c45a4a1fcc81f852adfff2a2940a2d4fab545f326ce8a5ac1893ae42df0add2a36f9b029a7bd455a84e93091b0b7707))
(br 111
(pk 8 28 0x13e2350a7d8b7ebcb917fa737c4c399d7293a8e21eb4daec65ba5cbad5a9b107d3c6394aa1974b48d3a0f4c849bbfec5bcab33a686fd169f269a6c9543af34e5a2511677763e50c391f9d31b8c5a4f2429442b11c95c728e497b109d3df69dff39174b4a532896860a253b62ca1bfe65051dd49fa25a18b4a7e8d13186ba2782f5a74999b25b2eea4e27b57419774e6b6aaee0ad375bcdd5a256185a78ce332ee929aca1f5adfa477b2c97be25c58f85a53aa92875e8d30dd6da89e0b8117f7732a865de7a0aeb4911c85ff2538ee925ed19d269a546c4ad69d26e7e6f88f8cbba3a71f593344758f9cddf7ef4f9daf5b527c5c572390cd)
(pk 9 26 0xef4f87a4b1493d27b3ad31f27f6a2d2698b9434fde91a9f1d91d269c71af793495a6621df590f0bf50d64a3f8b076835b92ce55157e0bcd149adb59f131ab8b9954335a6605e7c06b127f16da98c157a8b07cb4570ad463e2d2c5bdcafcb5dc72f65bb1933749f011c81e6599b4cc601e8c3d2744c9f1f64c639396f436ae4e8507d6601f3354e1cb711b1b99a615c5a4e68f88c606036752750dec465bce9932d293c3ca18b4b92e9ffd35dd3aca942d27b81bf41543007ee1f59f4851135df4cd30ad3a7359a862e035d294c4179f9331116ebf50d29ff2d09b4ebb98c06fd0555a753fbd3ddc8759d29c4c725a49b9fffd0b498a8655d981594bd84a26b3749ca75efd64fa749d87e2fc8067fc69b0cfa88a5669402f226ffe9f2d1cdc5d2d380533760c528b936e4e2220ff5896f66839d2d95eb4e174bc4f71137a60692479cba45a3b4223e75a6317522c262b8ec2fdf)))))
(br 127
(br 98
(br 120
(pk 8 28 0x1868331e9962d5cf6bd2acc631dd03ab576f083f9cb37b7bf927b7d82e035deb23d9f5cea13c0855bc77a1e841706a6dfabbb5d3f79604e6a61f6312ad21f2797b4fd6d8436ae2aed2bb4dbdcde11559864b784421ad7af817c5caf8680d753ebb31962b30969f12e81dd56e8f4d9098667f09747d56ad57c96677b717bb0211da186db8e8f6c98c0e71636c3d4271eb044c37bcb77b187a63dd7ef2d90d96dda4c7fbd7553c421131b26d37bcf42e3bd6e3e01b7b93893ec6fd7cd2b47ef0aeca631b0cc7725bb7b28afa932eafb3ceb9de6ba9c365d9e8c60be1b764fb27e9e90f0d9b1036e6b397dad417531b30f5992c23930ef87a3f7cdd2849f652eed2af3969)
(br 100
(pk 8 26 0x4ff3827a425f1f691b4256c1a6a34c76316b6a673973108854c5cd5fe3a46eee0e66f46fb19f94d2e63676d7be5dce6c748dd95d4b302da9136fb99cc65481f9bc6f31e383d37b4f1e1f0df2713335abb65da587162df9f8919c2d3d37b5e113f6d6f5dcda4db9c48b4dc9c412de2e02185f894dd3d4973ded3964d3669ddf02f716272dad3ba06379774ba340d813d9addf25df51eda8b52dee81fed0896ec66dd3cbbbef64cdabbafd06422d0fbdc226b58bc8342e6d5d604b1ce4dbf89603733d)
(br 80
(pk 8 28 0xf7c0a0cb81bc76cbd89622a81f8566477bded36635ab8485d753d7918e2a7b469bf68b10a016b4363909e25b2de6db507ca8edefd2c9818af8543d7422f28dd3c1306a69cfe813e58c06fcddc5897449abd2ad08663391eedf38c3819c987efa7d7e25ddc9fce391304eddccefba8445536bbaa79d6dc3ec99cce4fe8f6b57bb289f6f5d43cfe724fed4b9edee4739b621ef67e933b29cb6b4f5b87c4739b63764f98e0a35acba3c36f708815cb6574544106c0c61a9fb42e4fc1bf206f498960db18c661e9e083e67deebb2582ddc8f730e9c8640f7c73fa54f0f9ec7b170531e7b3)
(br 125
(pk 9 33 0x171308643af6f715769715d379864b2f64e614f5868844773430cdaf9366dabae90b1cd7d9234070601b7815ec9fb0d561c643af461c73db43cf51e061b79e99147cd6b583c848debaadee61b575d4b3a427b50296841e38a85214c226422d038566d747aad0ed8acd707c2c1f93fd3c4f90cf45ad64fe1e0271a71d57d811dcd63829bc0b0677b4f09615864283f43d561bda056e9bb10f05f224c60d7539528e91214ad8774cf49e8be2a1c2dc4c3d15479ec3e4258a815d29ce3a6d9a7f1dcf58e8f9c1e61714b713fb7e2140ad275264f434b7bb23448a0c3c0af26f7327b51c668a763b5757d81da6d55a813daf631a6dd18d357eba42a2fe0d27baeab43c365a474b1d06ca73bdf302bb31de9114e69d5b3e4ff481bb3121acdcc7fda8ff7ee3a4231d06fe3a3fd138db9c51c9f8793417c93dd70b4dd9adee61853cd4db575d69e1143c219add2e24ff1df1d24ef601e042d2510573422ab17c41c7a4e51d993daf337b1dc740383f264a30784421b1cf69b43d5653eb90ea1fb57b9860f8278e6f907cc986dabdc6fa66893f8f31ec564dbd815c1f8507d0ed20413153d985b506dfa0d0269f856140d83f2380b3fef8277db498de06d0e057a7908b5d2d753)
(br 94
(pk 4 12 0x13617d1b77c5a2601a44a672117bb266b)
(br 60
(pk 8 30 0x6d7c824912d26f26ece2b443550ed55100fcdc3c1e53a8b94034893fb5044e9ad1696d58f6e43b41060fe93eb1c84e913720b183f687cecadbb1d3767d1b63d7725afc229b5393709b98ba24964f96967391e9328f63aee4b3e8ec85778118dfa72135ba36568494e3ff3368b68f539ca7ea05b57b0e54ff1121d142aea055a26f60db6afde95a3f02a9daad3b0ebf1ee658e3b39aece2908aa39815d4d9ccb46d21e9f714e2b47699670a8192c4c9fc0806916d577095dda6330e1f31ae8273e9947fcc09a7e3b38ad951da635d4d90bc56d59c3f2b35fdd77df)
(pk 9 32 0xbef696a11b37eb0e4dcca71417e7cce4b5f6e60a5ef6a0508b91f58c2d2da3bf560edbc3b4b0ec538e1dcc815ac5bb7893fb5368de08736d361e948b4b6bf2afd1afb59c17644b1bf8a64b15fb3d4893f1171458337d2b35b3b65665b1696e96f606d5f3582aa59c76c6559edfd359dae4b3f9be10e06bf64dfaa90f5329b35a5f37b02d90b98e89c411d126755a43a6c436c85b44d656bbe8da589b9a6b3b2c768439b5ec01ed7f1f23661d7a2a0fb1c77c5b24fe07e12153ec99adfa65318883e4fa7e52bf3fbbe83c15877c75b5329acefe4d041810dcdda66ed93f92c6d265299ad36fd37aa7844c67b0bb27741211a5a6685a52df1d0e33f10d2740fc29272b90eeced2985c0ad601b28f79c13937ebc98c657f0632d264553e7ec9bf55f4ccd8910832d3b4cace1b793184536794135bf4ff3e4fcc603677de15811dc71d8224ceb44bd730d798b78b397aad7b35d5b34e61061d5ec0ff6994d783f7eb261772264ddd8146d0309469ace6054b31bc99574dbd226d75da3c5a7dd77)))))))
(br 114
(pk 9 27 0x9f11acf96116bb020372eecc8a6d6cba15bbbf0562eddcf424389ba114dab552ce53b717e2504836bf13f81cab27ee9771b0ea7a9fcb83b6bcbf514d2c97131fd9127f364167790a7ff0a0977a1e59891315d8a7a9b13e1a315382a0f09d5713d971114c3be2414bd0f21e029e8c53ece15cd1fc074cca552eaced55bbd85b8c215b1d55c8eab5b6d99a0a0573f0590b2cf6a64b674f81d4bd0fda15f71570f61c144fbbcc2b36b5052100f06aaf8aff5c87ea817e3defe1549af7643dc5e66877ffd3d06dfc9f01d10ecfb2c361ac3a7a615993dbb211aa1afee206cd1f79fa1a16e93d2ec2b5d525df901bffc3c15984276e43d6fb4502875fc7fc3aed965bed32c360882f34964db77694dbc9fc2b5321e06cfa5c1b6d411660dd954a641b20a690e71f12c6d0ad3229dda5ea27ff5cb3315fcb8a7d6a5bbf67a4f39f096a7e17b8153f7b15fe21a36bd8de2efefa3ddf4184360ac4cd65)
(br 186
(br 66
(pk 8 27 0x4ff5bf878faee8fd6e733acfe5935fd765d9513fd52c2265e04cbf713777d343a9e8b761c21b5fb4aefaceb069f4e404ea1f7b85364039a1d60bd703a642d732dae3e245365854625b5dc0cfa12f7393fb0cb30c7bfc4cbce0984a7d048f23f890935de5315137ac849106d3d6ca5e0b15d0f6729824eb09e1da71b281cb28a6256bd8cf8f81b7de4cbe8637726addccd93ac7cb47146206d5214f84a664d4b67eb3bc2248725bdd5f089de959fe8a8326eb85f25de157d5a117d1870a024bc154db26c805369f6b9c755a77844170f3af2c7f29b9ef8adeb4791f8737d53d66d9559d6a61157d361287805876884052a25b9f7c0e8f26eb9d79cd777f6425f1698059d6c67d3779b2735be58dbdf05e6b912d2ed77d6f)
(br 101
(pk 3 4 0x8535aeef1f)
(br 111
(pk 5 18 0x36ab4e6c3af36aafd6e77aef4cbbab213592d52f217f77fa241f5deb)
(br 116
(pk 7 21 0x7e82b6897d675a44bd30f64eb9b269d9d72f03e1146d8757c1b4d82b6bae0b1db65fbe6477b19e44b93bdec20d962afebbf5e66862761ddd9faef35c5f36be83f8e1f6fb9b04d8fa9e107d5f5d8f7c3d36f3344b3b71597dbf45f2687ef312dde24820fa130febf582abe7f699def2259d9af0fba01)
(pk 9 29 0xc030289bfbaeb6da78ef0d4bdfc5b2e6325a7d7741f92e3bc2aefa61854eec7790b5c9ed7c17dc5dc0cdfd66b9caab6ca43986f74bc76f08e6bbbc2ab6a90b4f1bedfacefda04c5b358141b5487af69f79f416f72480f7842e6357de4feef83415221376834c7d6d30be10e4277bbef2af8289125c51ebf210fa7da79605fca3d32637ba5e114d8cbf206318be10b4dee41f29625ff75c4bf94dcd3dd9777123d6da83f879d67d01177da126ef966bf127c2c2e87834e2c614dd7770a6d054be9883dbee77c033b6192e7bddc040a01ec8902b8b1d3e3108aee58b4c060ecc532e27bc842b8e2d6ced0b975b53d06dfa0d699ef1334d731dae0718ed7d41af36c80c8476d315f69b6357722b47e310a6ebb5df088ed8f356efd0842b4d8e0bfaf0f35e7c53b84b135c49b72cea2e15c349fa91f2687d74d71777cc69eb4d0f14c2bf9b506fb)))))
(br 194
(br 82
(pk 7 28 0x12dcaedde9faf5e54cb1c2e0512c49a91daec62f2ae1f29fe98efed2114be2af72ebfe1318894f80cc36bb02874de392e89ce79bb8d3bb961c8ff11ff8f0ba7e3104856580cfe2ae297f5)
(br 116
(pk 5 10 0x3389b4c15805e4e49673f998eae143f056ce2784c17acef)
(br 58
(pk 7 22 0x243ebcd564fc1cbdf039f099371da7827cfb4d3c75814f3213fddc63ae22e4fd9d2f0a16334bbab69e27b8acff6fd604ceb9fbba5c5af73d8366d099bd745ab731984c354a7e6b380861978fe4f0baacad2aae97032ab89f580f6731d33fef61c1b312dda697e587bbb8be3be02fa136db67d4985f055b9dfff9df7d41e1f7acc22629307407836c98161d677b986cbd7003df0d)
(br 50
(pk 7 24 0xf60304e77ba6db4965262deb21ff7c269b03a378531d01e8d06cef09fe48206c84f79912489f9cff34790a2f91e0239b829cc8f3efadb794620fe77cc5a30cc22779cfc0a7ac285de462ffbdcf6b85a4c540a02fde18b9b4f5b98df4efcbc0dcb)
(pk 9 28 0x1779f9ec9620cd2edcc22494d81b0a975bf97be9a0fcd3875962ed3fa79dc4bb72053e87c72fbd32120369e4dceb6c62d97b15dda659ef5672b6d2fae2efe4bbe7008b56e83f391a7b41b4bc3a69e9eb6e4e39978c713d9339d34bd1f855dfbd0fd6e39cb2dc2ae8b43424e9a9cd3ff85d84b785a8fb704b885a84fbe7dfb4f98c3efbe7609716123f266aeed23e056caacc3c565b49fdf4e6f3f2da6ee02e26b1588165cfd5a49f86996bb7be177321ffb11df35c4b6b8b492e2b526d5e68c74b797d2e104d8764da0e8a4f3cfcd9cb11fcfeee27e30ddc55df2b4848de29eaae83d4994ef6287e2db6c38aeeed5cfaefcfdf78c2dad3a3c4f687169f52fc09c4e44f6936d3bf708bbcfedb16b2eda47277f386cfae974bada6f9f13d81053ee9e1b74fbb9cd8e801e390a5c9a25a710fb9bcf66701950aa6ed3dc1b66d277c76268b8b55a27d4526b865e0a0992f16cdc3cfc0afa5df4f31d5d61f586269cf855ab6e1c529580f0a1577ef34fbe18db498eadd6da5ecb2ab84a6c54151f855dfbd6e87ed74bd96ba2d0d04d4eff887)))))
(br 82
(pk 9 29 0x10af47d6535ae9963eaae6f30cc6092ab85d92584463653c2c27525c2b9a6addd3677eae1e5d4d8d831ef9873f2ae1d131ac0ad86d8818b998cb11d8a3cf8bc90984d8eb843ca7cb367dcf67d4b80ae1ed69b71136ba7e8767c6b9e88d4b65984f6032147994c3379ee057b7d21f374c6b04b294cefe59beec557977977d334f82b05dec153d36263479accad37f07cf6656b9bc8535c834ab02631056ea9fbfa0f69eefabf2ebb32962631eeee6b2bebb09b1fdc32d574d2aba6d4e1e4da587f971fe6cb114eec0b0f364c49bbba6818d60f85632ddaeb64ef57c49aee26f794c60b41e310ae84b690d1bea51ebbe58971f0ed5f5d90fe2b03a4b8bffd564915f8f7f0e3a15a9c21f35de621120ff71f1d87849623b4fc920708abebb2783ef777c4cf70909a8bbe43748f0f90e592e1625e0f65a694f8fe4ea79ff827df54b026f30dc4633d302219b30cde9ae5371de1f07eea7c14b6133d909ce7)
(pk 9 31 0x32cd72ff640b5fcd8c7cbbba3c2e7d21d9aa60ac0bf14bdd5ae9b23b02114f9cb6a59b67a2efc8914c04abce65aad36129aca5dc726f79479dfdf4d6cb3a5db74c0125f2aca648f126d96691b00f8ddc61f84fa69c5c032989956429a922ef34c7a630c17c0e59aefece3eb931d1e9e9c836cdf49d2f6875dc9120fd726be95624fbd3335f659639cfb4dbefd669a08ca13f3fbb9ffadeeda2fcbbc6ce6e5dd8ea1f92f7d0f56e61f59acbb713fb2cd1a7235acb14bcc6eaa948724e9d8e0113ccb52f035fb577932cd1765e2a49d925df47d1723dfc3deb488158be29bbcda4fc7d653ac7cdb773bf1cd79b18eebc9a6d602b12d74ba4e6baf89bc577248c5ff7854c4d655dea781fe26d2759ecc6fe63873c7bb8189f00cd7b5065b00dfd6e31fa8ff5815d7c02f2911ac4b0a42b2ac0dae13e5d53cff341b1974e1e1b4a84f031698e8776fd613c2b4daa7836535c2d3de57725ec831d343a976b865634b9ccfef25d1feb1952cf6778eb657d07c440339aee3de7318bfe3b08ae19753171304334b16abc26b8ab1de197eb7b84425e55f25dfc2e2ee9b4bb1d06260639e98eb6cadf6cbc48a351e7f093eb1c22d3d2f6b06e7ac20d05))))))
(br 117
(br 114
(br 60
(pk 8 30 0x24e3ef085c1b0392ae8d959ed36f846d9dbb06f707fe7c5ee890d50b5e84d5a59605e57fe0c967b7b8c48e6ff225d72da6c1fe3f4e1355778421add3f4dbfe4b1d965eec6319beec12972c94ec75125836b667dd21307ce8f84bda53d795f939b4da3e0729d5e2603a894ec701e6f5dd77913fda8346bc2635d5129e6cb64efcc974703f07dd8c5ff259a0faddc566fb1c8e5bf492273daed27f64e74417b7901ec0ae9bc8b3196dff4d8c5eee46d1ed8f66ff99179833191c830726eb9b5bd36fd6c8b31f7f23c49875bd11fc8e7b5b7b9f78513e4fc192d369580f39aed4e2cfe824311f4ffa48e715e575e314f2f)
(br 50
(pk 8 29 0x6ca1e266b54fef089b8c0be402073d9c9b2053e73343e7e4f3a4ff84165693b3e7372d3c9a0780b3a2f80b27b302ffcafa6c6893a0db2ff8993ab2d6a7f786bc0ddf63fc7b8f687f37a5c16b7135e6d5784767b797181c9659419cb1810c2e71d598982c0272f09fd7db8d35283cd113c3805e159b6a939b2079c92ce7933ffee0418fed0d843b0287ce99303d8e31c0e015d9919f82c0798d5e878536a59b5bdef07839ceed4bbdc079e58d4c0db02f7054fce5c66f25a6b2984d9469cd6e6f39054d35757a1e730be77b26e3835f66cb0a7e6c3c9edb54dbfc3db4965900a0df34d599c585ad5e106ca66221fff0bf2f)
(pk 8 32 0x23a5d1ef7090f956ba01419274affaedae9728b5755a5cfbd814fd4ce4960ffb9fb364ea6d2f35c60f81b610ac9cf6ab14eb674a5e52dfa57085f01e52623fcc1f53843b4f3ef5f69b75da27c3e262386d04fd97c3a3efaae29cc27fe0d2705a568fd2f3bf26184fe121fd85956e9ada26949caddaa41fcf9ecb637b18c212942fb264b14e6df37bcec3a29e3c0bed58743ef29dee9394fa3df329d55c8e830787858d2f55922c20d92dfa20bf6f36ca68a6c9c1f8ff27037b4c4b711d6fb51ac99939b0fbdd2e4a14e07bef87809daf28369db6a5b9d392766d444cfbc96b6da785f29146752b7cde51f5d81b53c3aaae637ebdd2ed90a26ffd274bd3ef730b68364a9db3)))
(br 98
(br 210
(br 115
(br 175
(pk 8 22 0xbed66ad9fd5d337528e1de45dfc21606dc8836c8ad5a7df0ede6dce969f58e7b49564fe9aeed9786be675bfcc40fe0d774ca7cadab25b64ab590af7cdf9f9444895d84d330aef0f27ce33d7943ab769c9cf986fd13a7a903f9fad5bb1e68b23bf87151da7eb42ae7eb7e699b1e361d8a7748e2573bc52c3aa5675a4b3e7b639bfa1c6fb54b7a2b88de219ca3ccfd64719f2afbe2d51795d0b97)
(pk 9 27 0xb2ad4dcab0b4db4cd2f8ab10dbf8e26f44e2732aafb7b8aac54599f38e82d8125dc60e79a3575323bec72b8df5e6c7590861d95165ca5bc0fe68a74ff84734cd36f38052b45164c8a92e998aa3f4fe3965e1ea27e836fb93a53e0b7175cb3bc1561e8968cb58a81398a1daada965e5451fb0ead3bd1b0731c0a0e97cb36f3905b6a2a77afb20a36ad7b0834f34c56d515c7714cd1bdf03af5b27b3be76b378507a3f3bdd3ee49c6fcfdeebd7849493a5615a74faea345ae2613d8c8e7122883b8a64b29f7b9c9ec939279fadd2ec390506418578e1f7c9cf6afaad770a6ca992762c5f3acc8db9a17deef0b08a68d6ca7c4f0d8bbf582ed449d5b358e0ad7784e3a729b5d30a355753c1527f1c910d90621cfbc2f907c6c58ab67e4fbd98fa1e1d0aee2972d3ac2415a502d9fa34960c1b2084f929))
(pk 9 26 0x77c6f3b25c5425d7c49be1eaad44df12654f6692e9475a29a2a1229ba2512add7a64f2b232839342c9b8b3c8b695ee7c69bc2973296413355b3e57e4e074da7ebb176920828f8b4971219347c433d81c8ff0203bae389b5ecb46858eb5f10e57cec1377895f4f81d452fae0389beb16f2dbd4494f22e796bcb977af710df3f1f3c93f79630acd76060c5b34e1f64d1a578bb7843a88b50624d263ccfd1adee2d934993c973479519f94c46e692295891b725b570ee6fac48a57ef3bdfa0b938c61b26de426e87de10c3671d3d770f8de259305610e378ba4fa63c856830f16c75cf8f9744b161dbbcf64fa3ab45b9c87849ec3ec73bfdc81fbc8364f496ab01d8ce6a396d75eb0265418280fee4dc731f896ef6412573dfbbc4249f974cc4af64163ab553c6338c1d793f7cc7c7bc090614bae2b516d4252e1f6ae10e6c7bd7028147d8fe127c3e654ccb6127bf262c3eb23d9363e37e5c4f78463f262cae3ded5336f3bf7a2d95e2181cb2598fb026fe90122bd68a7ef0b02e90f55a073d82e3e087c4b46f03add8e2d56ba4f79cba7962c7d3f29ab4159d7a0fa0abdaec0b1cde7b0b09e4174b97f))
(br 186
(pk 9 28 0x12e7141e2a9fba92ce5122507ad3bc921f8a3c0863d83c964a2d1277f1c4b6fa6639df12764b8b6242dae698556c162d69c779c0e3c2fe10c9576229f4d77258166d8e072c9e5a6de4dc9cd39a57b8e7ed726f38ec3fb961e3e53390737c386cf1521edce2e671bd5d8c86e2526fde7329c3693cf95e41d3d7707c77c87d266c49eced26415eafb093887e69d42d360587c281bc091bb6c839f91b47f273094094547b1dc66f9ceb42aea3ac0b55df728e5bbcf49a3960f5ea34b2d3970ce9b0a734fa3495774875d02cbe99744b641687aad161ca2f6a15a1caa4d4fdf69f4cd31f2ce0f2a7120f1f605aac747e2a1283f3b1de5bb477cdb8e83c3fa7ee2daf53641eb7478571f6f71078e1751321f8cd3da89eb792cb17222f022d03bdc1f77c7623b4e15e64dd3091ab8d367cb4f251624defa584ccf66f84efddc5a15d5243ac8778113f1f69b91ced5efb412071be3e83d8139ce22c0e1f36dddc5ee7377acad398bb072da2c5495ae3bc779c2d47ed38fbe13d647ea2f1cb32af68aea92c8f9df29c2c87fb80fc441a7a0db65c6ba6f3193dc8f2250647c1e37ed63b881c5a7169c95b5df395d52e8359db827dcb31fd3cb)
(br 218
(pk 8 29 0xef22c1ea3ca81cef9dfd4fd7343a159eb8cfe77ca4f63bc592a45f7c07e283cd0f1ef987a62e5638b9611b65f7c8b2d581687293779ee739e8a79042bc647858537a2beef47a7ac7447e58a86c71c7e1c8fb73dcfc2a12ce874e2a88a58734382b5e82d0eb0f07a7ae34ff4f02d597df14f5d9bed5149c561dd4f63b7ea3f5b8f81b0e5765abe6959deda97ca4d7ac3836cb3da7a4147f3fb323c47a8aec0e7f7cc3d397bb99c6dc2f96f2748976a79d5448b391718b48a511fa7d693c8f93fd3dfbcc9ed5665b8506c3943c3647cb2d0fde3bf6ba79ca6c7b8c3eb7257df43ac5a7a7320fb3538e273962965)
(br 165
(pk 6 20 0xc763ac714cfdc45a0b9f479937263949a513e8f9fd020a59fe82dcb41e474f4365ba9d1b27d949127bb5036ef)
(br 226
(pk 8 29 0xb2652aa042413a1dfbd87253af4f6d4a4153d65865b1d9f75969226d63854765ae61da1ed3f70b6567bfe85d89e297195c4deb43cc22e4aad153ae4ec3852c753d0a71637fe8fea716cf9223e6bb698d36d1aba414d75cfb262979b88e91c53cc7f75e8eb4fb2d9314f7b905fbca8e2c9c4fd335149f94bdc2bd6a4ec9bcdc475fbc5a8a7902157308b9f0b7e93fd33af0e37b5deed6a53055dcfeca53f7c63b033e0a4129d07bf40f9be7f4fb3)
(pk 9 33 0xeeee698ba3c53d49b8ada471d639f604521036e0a6164c0d96883c36b69053696c1fbe3a2c6db0815b8560a98db9f6052e4f8964cc3a7d1036e416b3cfb029b4bb1c95c42eb74d0530a4e7f3964d8e84fc1e29eb6df39e8d0e41f772f72c9603d5a345ba7a69ca4ec9f59b44ae3dc67c713b4795c241447f978e7131c7d522920a57a1c122ae471683e54ef9f85a23c8fcb9f98c52c7049dbcdd1fbf7be64ff43ab453c8e206811a640e1c9a69b2cef2d52bef8c75d631dbb89fddd814d17c63b3d07e3f02e1c6fc993ec26dd0e47bbd75a65278b0b5df1da6d27758aa0f09f732da7fa0ad83d1e6bb4da3f5024566f8b577b43a7af9badc614921c2fc449b5c66f03b1c8b75d39c82e7e69815a45a74f5f3da9d4e537cde76388ac7e589bc5940dd9872673e777acdb96f2c08efe34c8568a44c9b281b6074cb47f1a771cb59bc539540be69725b5552834d3b31eb4528fb731c77ed718aaeb8a7a4a3bf72882a3fbcdb73f4bbf495b537a883672526571addeeb232b69b456a4a17394f42a13963bdd5c7c4e21638a8b1c522d1e65604e416dfdf7336a3bd225b7cda75b853c3bd3e5925adcffb5710a7c78408f82d40bbea7))))))
(br 186
(br 58
(pk 9 28 0x31827bee2cfb16a64e62c71d776712838278ceb2dcd318f7c7cef893aca89fc3ffc8adc4487eb4dcbb81f682c767327dd028330c558e50225c5759ca71b3ac161d23d3e09502d72b8f4979b4dfd6ff81dae9b30c135b7601ab32c878dfd6bbb382ed1daecefc8734d860fa57b84b6e0eb203b6bf7b8b1c25ae870b49a7a0d915bc25dd649bb0eb734e1efd29b08da03f133add7449b76431e9aedbe43bf5eead34c7ecc4dc62d33bdc45ecff6ae9765a6185a94bd533885b2d1a25832ad3415069b2c5fbdb539add77aefd9738c6fbbc475ff0f5a71dbaadd061359928a8b4e3ad7bb891f8e6def98f2faa01d2aee12a6e87ffcafef964d5c0e35c7a95068d1f46c5ddc7506ab18a1e5349f6895ccc60555b4d777ea1e4931d68148def892ee0a2d03916b709c0883bada129739adca6c22ce77f)
(br 66
(pk 9 37 0x61d90f4c40b5a4910aba3ece2a01fa568fd334781307e6b5aa78eb4c4c26dcc98ab90790209b9b940db4a1f9b1055e3f61ecc138db8c91398e700ffac4b87c4dc65b4bce67a5b8be123b5159a7fa71bb9d7aa5dc3f9611707b0e8f7bb8eec09e1dfc71d34ba6d9dae01390fa4e97855d76f621cdf4ff4e69f30bbc1c8fadcfbd1f87157159007aca4e0a4106d55cfed51d9debbc3c48709ed6babc02728365a6d9c25aad38363b3bc1fbb8decb0b23f3e0fadbdc249f8fc1f07a0412807e3b3ef0083eded5971778f737e9fcc409b2c135ddf7d02bb0bea62dc1f3798672793b7ba43a45364b6716757ac145917cef01f6147e2ace12ad7b8c4e507ed6bd60a261884ff407edd672c0707f654c0a1b04d97667eddc2d47bfa6e1872ade72cec0b88b3b4ef16d16379889bf18eb8e7f3bdc66f731bc549b9b78ddc7315cb04a7cef69d814d8c51e45b8d77f70ae5033ec865b02d37479be9599f6b24bc3842bb93bde5ee3e759651a56f91dbc243c4bddc50679c7164c7966d724d011b4526b76feb009c9de487af7ee983ec7bb8622ba0de100aece4b645ab4243f9c77a7f540a4f8489a1eff450c5c68d4cd36589cd5ad525721c1fcf33df)
(pk 8 27 0x2086ffd9707e35ec40ebb98e1f71ae82fb9375e0a787b8b8c551b5dde155acbbe9bcb9f2c5df055d96d522a0fbfb8925c6ab5781defb2059a4bb1cde5de5abe65d5a6eb80e5dc3f77395ee939274e7d56972efaa5dcb40ddbb0e731fd4dae61b8d298ef7010e3bd506ab398a985e100a6893fe1fce0fa3c61b78b5c646f0eb70943fac65807a915fc987f48d129a65cbaaccbce5dd2a360125d565de6bcaa4b16af5a44f77204b9392cf6ee55b89228d46ce69b61fad7448907ddd0f1a78f90e253b9a75a9824b769e1039bc0297605faaf658977f255dbc2a64b25c29c91e3bfbeba2d71fb8144b3b6887)))
(br 194
(br 110
(pk 9 30 0x2ec1829440f31b4d75e54fbbefec31dbad816c8c2de05569028165eb85aad910e55c686185d7258bcdfdaffa27f5eee419860aeb490c6fe8f13efe947fbb8287e6cbb829777fce0501e6f25adce6b848eab5ddb3b47f722beebab6b5515b97dcf4ad2efbe607f69f303b1f8aa5d6ce6191c96d26bb94e321aef2f61ddf43f0866187eec97f945dda30b0de55199d31df10c282daf5bd5727abbfe9ccd2ee1f699ca7a4adaeb057de5d2dcb7da2947b887c2e5ea59a278dedb563f66eb8c79631e4d8e10e6bbf803cb42cb807db625c289b2e0769c3ecef9b692bac167aaf099d60afe795d675bf8b4ef61028be6ae59e5c99c8564d5dd6e5e6ad4ac13fa7b169c8e47cbcedcc29f39bf9fbf3659779e8c3eb15e3118fc575f7d6e610f9cdb49fb709fa5dd8dd6b76d05d52ee09dba396e30d563e778ed96c9a7c9efe985384fdbb977737bb5725a6daa0783e9a56b784357b4e83056b956b118b6986f75139d92add6e2bb63b5757c6f8930a34ea2e5163185bcdafe0fbbcd7fd659c726f79716263b39fdb4de633e707858aadc6f37b02a2c8fbaf07dc84d976e087778de2faefa73f)
(br 100
(pk 8 23 0x1a630cba95851a5881fbed3d2530c1497b2129f90eec186df4c5a1574ad5da4d3c0986bb9a4d3e64aab65b218c226d3d9c610ac533e0bb4f99855204e7ad3149cbd90e7c1593a0424ec2497946ada53cd9f4f4bde134f4bf4c737aae87e5f65a3fe04c3bb9a6254d61c390fcc75a69f35cfe157055dd0fe5eabef977175b549b02aaeb69bece6e2943f77cc373390137bcb8c76402dabcd8e724ac6f09b2cc326e5aa5fdf4d31f88c3177511e0fc619d840a0fbccd5d90567de61038de61a439fd2b103a1c293218fbbe2606d9b66df15cf82edaea77dbc15164d051bc5f4e36c7b98b5498764d13cc36c881c86d75b4855da768743f168f08ba7a4ca8b1e5cc7d569990ea4e4fe49c291c4c3bef9b3976f3f)
(pk 9 26 0x267e9a2f9dfbcd2e014bd564d08136df6ce723e31e7e01120fb6953ccb9dfbb2ececda0791ef7a604fcd21cfe589ed2ed7fd0f736757f478f78ea25b8fbc2087564e1ef8047f5d970b4f601d3d2f126f5ae12944ddf64a4db8b68c34ba6970939ff88f90e69bd9340f36631fe5c61f56b92ec91e0fbda5daea7bb7b8f2db1c90f9c521f33892a562d6a0fcfc12c70ff133aeed1758d9d8e9787d274fd5f79f9863abbe6f730d1a836d24e9a56bb149cfde7be7963a16c49ded3ab59d06f2c76d06c9f2d470c7e59c8e97aea588f2d81c92af2bfbef21f6706c526f33fd300cd0509ffa25d71ec03b1a89166fa5e6f57dd0fbf5b2d731d2427e72eed365df0afe6bbc98c02175b697abc4ded9a12090fb552937fa4b057bf845d12cd6d3f976bc92ce4bd309e0dcfc15aefdab3be6986cbbfd0abf8438e65a61148c51f91cbd1691d1f8a5eee22a26d3fff77)))
(br 202
(br 163
(pk 7 19 0x27c4a6a9760136cfd56b3d6719b0f4ef2925e7635e7fee71d31b74e77a7e4ffdcb4dab70b7ad4462f7bedfa3b37977cf765918565a76aa6faf68c21593ffd0b977c716688b29f729e9b6fb0aeffdb8c694fd71d30b5ff16cb)
(pk 9 28 0xde14d28a5b2fe12f0bc8a615a4e26fdc2595b4c704b1e3cad21316bcaddc4ca0ad452f34c71944964fe6f196dcc898e6f7784d27d302443fbbcbefa7cefdb9de2919789575f35d36bb8b13dc59954537347bddb39bdff18a8962b234e6cb8eb8b4bb8925e574b2fe63abe6f3fa9fe8c6da4bc87e9132a348f512d31d1e692f32976c7e1048b97732e9852922cbff595a6bfba6c29e2e46f1fb9369badb53379c722d32e36725e885c41bc89d323b8d96d384c8b51308a49bbadd497890a738b5c76bdc6f77f5469896d69c82e3a920c55a775827dc27f96bddddcc724a8b8cdeca15da755b5cef568a53e2d3aca85c1212ceddf6f354aa5d771ef73902f8a6764e3368ab4e293971c90f4482388c42643f5316de01673e7ae75f842ed07e3c8756b8c5a8e4ca0f71b6928b691cde9967d938b16e47353cbbf206fccf5b4c25c601790b90689de6f06e5ce2c7154dbc3fa63b02e36bbcb380f419c9bd36cb3437b0272f2976def893d6fe35f169704ceb1e29558ae75b1ca9776fda6d53268add9b51ea2e4924bf9027d5e2dfcaf25b4c9272f3fa5135fbe6369d7a3b15f70af19c6dc9acab33f))
(br 210
(br 82
(pk 8 21 0x136b38bb79f3dbddae125b317570f78430a1e4b792c8c207b16ba17e7f4c9955965e132cd31e7a0a49cf2a66355ae82af346a6a7a2a469bf16d7971866aa5faabc62ff936c5b7b39df1265839f34d5b3bcc767097cddf188ed362cccbdc7ea4536bbfe9fb166f18e6d359de10955a1d2935d748b79699bde146a6cf6e4316b30f78557772bc5be2e6828c3d703bdcd39b1654cc5cb80ee497d55de21bd756c5eb7de6629b11d5157506f993f2ee28d7939058a47c79ea9ff29776b8163ee26505299c8b1d967d38723e0e3bc15eceb8e1ed8f8b28eb962ce2905597f)
(pk 9 31 0x12bca7ed39bead784558724861a56cf5aeed74d00fc5a5cc7f70c7ef44f27b12093ae6c6c2943ff78360ff94a57f097ba4e4b4d62e1d4f4c3e98297f3552fa8eb4eafbddd4aea96874cd5a97094f5a7c47162dfd3361dd6ad12bda36d393e76f092d35ae26ae8ede137e7eac4d474871215a2b61a775058c55a77a6d3d3da39fd7a99ada438a964c5eaa8a5dbc62de55a7f2931cec9f15712340a664deaa2a9e41a52effbde129b4d3d06f69b429a2e25362c3d6a8ec2bb1daa176f5dc9ab85941756d4bc2157f36cccbb85a4e35e5c6f596d25cedc4b615f4e61f54da4f638a865f2820ae0ea70c5fc8786c0acf3d6c5948544fad9f1f3acafa8a5e6935b5649102f2e4b8a71d362ced0907ef38798e1b1654c2785dfc319a7361e4b43a8d6b8be0f8294fa6d4477d64b2494cb1c74cf160f810fac5db4258bd93681cfeebc426fd65398e8ed39ea6d5f4d5eb1a56121f14a65e563a70bc29f5c2a9e10e03c2f8c67f5175a6e98fea651938e22e2198e920b3ca6da69a533b4f463c5b6a5b7))
(pk 8 25 0x79cb32cec7ddef29bdd4f6e31898fdf9e7aa5deb817fcb64551abcd06c0a6cc72e6be2c5931697059b25f5d068753d9fb5a9071b23c628da340ec79a62c0e975bf131dae1d8a9ed8b54b7d7cc743d2eaf9bd7756548a9e66996ab4d92c1764bb7998baf32aee245deaf38b747aca8b90df96f74b848a42ca6dee2bdd82d1e99ff8c7c211a3ea6650c5361592e140b772de7a3935d445d812498cb167c59443e5d37836131eea62ce6eced52a0fb2f7cbbe39e53fee22b93597f)))))))
(br 97
(br 167
(br 115
(pk 8 29 0xd36b53fdddb259784961770db4f4f77c5236943a69f91699d62c239d0f4185f10f2d2e4d903abbb385831236b95dee124bc088e84ceb0e465954f57de14785f05a36b8402c0aaba1d378c532d703ac5a452f3092f1852b5ca65dc4c31d4eaad570f592f10c4ba4c9d0d977aae47c6c1f4e9cc549920f2a9706c4c1630a39e8076ee8d4bcd9d734d3b8b2fb13125f6bbb8db21fce5dea78ebd75c20b086a9ebba4409b094cb4cd007e98da553c9103a2ad7675f60d79e908a4760753ac3d64b0beb301eaaebed0fde5086a9e62f4d9e6a6c22da9343687b582d09a0c22d3c71d4a10e15eef6617c8c16f2add0f46c912585)
(br 143
(pk 8 29 0x9d6f85e5dbe5a7c2c581d4504f1964de150d604d673318a3a2f7f3e0fa127cc595ce2105d0c90e0f952743e4745737d1af141486cc172689f2b8fa5e1e89b704afe660fad81215d66549f971304c2897134dcf9ccc4b89a750f06829de4a1625caa7f6a15653579789d132573ef8846f893aca4b43bcd92aeb4bd6e6150c5a4945a4225182bb8c59a43cd4e8941a57e88cb4825f46249bb54b695662a63d45f90f6afa76992a3536d52fcdf3deeb1692b4e69c684565cca595dd3a46a19be3ce407e3ff4ca612550c5a4c69991f9)
(pk 9 34 0x61c7cc62d77e5c2a122d32ec821aca5e72575e6bb9975e7eb0c13a602c48b4abe761e099b4681c976f04fba0d34e6b3108ef39f4f095e57a9c5d53dd4c2097bcaf6190f0b6a8638d04cc6da5ea37ebc9df20b9712f58e5c0977f72c8357972d3d55e1a0be0dc3c2603d7d984b4bca5e654f577604e60b0bbad67ae34d8b2fe4380f65ba8a9641a95e5eed543e0c698943d770fb571557a666c13dd34afd5dd06d931b5c483648a6c1a9d4bc5a4cb340beb98596b10edac46cbbadbcd7071a6c6990c2c6978c29dd30387dd6d73ada6d64e8592f734a09b5d34b4be9c89443fcb097184495d63117274c654fd7d04b98a4916b8b4e79f07d0bceb4e313bc8477fbb029a0d10969057e826ef9df5e2596589cb5cde0144dfe779461de423b3e94e589bdae72f2cb46231767a18cb23d737a6d9c611272f777cfaa1809d60d1844a682bf47d6f3def2af3c849f407bbef2abcb3bedfa7265056b49c5d30fdd3139c6b2cc28ef87b4d7730bac52a70face6712073b4c91826fc69f67ee39f58a60f3dc94d78f659b11853afd2be916041a878905c585a4c20225674c91a3d1a4b62d9743bb)))
(br 177
(br 135
(pk 8 25 0x1af23f8a45cf7909d3a675631e7f7be730c7fad326dfeee3bec6ca69a1149be2ac6b371069fd0e99421bc33a069d80dfd32d8f16eb1e7670259bcb4dd2141f4e8e3ba6e90ecb4a1e656107d663b1898c5a656b9fe867bb574be9c2f08ff3e98ac06efbd301e06dc206eb98b8789ba30b53ec227fa4431fd069d2d24eb285b432ee1528bf316e6943ee32eff326e48bbe20f4a35fa6516946d56d74ecd0c69a4a5a52f6ad53abb168fef66b9ff16af3f7cb4f759fa25bef4c3f9691db4ce50b4cd5e642eb4e8b91a165c05bb80859b0abc8db3351a0a2d2879678b2ee69c3f6605427f0b4fcf4385aa6ee30b4f48e57196b2ccb4d9d3dbced)
(pk 8 31 0x5f8beeccc20e8612d2bcd7e1f749d33e6b3105f29a1e4d2d3f1d0b4a34f642ea6b62da7b55a7fa62dd614bf18862df62c2cf0929ed1a218160bdf7f01dbb135fc2e2d62c9687aece51daeeeb32bcceabecb32d19c9a66f883d377399bdb2bcd2e5f7e1579079854c31c5cd14c2c21d0f4ccebcb4dbc9973a39b93d9348d6118be677a64b2d73d92aabbfe0b03a9796905a5aa6f9bc8d1abbe90b48b5d6b739b31517debbae5ca73db8de4284ea363e30accaeefbe673169055579a96097ad8414e66f69e0d9d29675e9bc93b0f4db5ed26cbbacd3ecb6f25994f62d21739013be72214ce74f64b57995ae0a2a0d31bf5770ffb95f43))
(br 172
(br 114
(pk 8 27 0x3a24c25892d1a1141fa1eab1306c63d91ca1e4653174d1f405b4474259fcc7daae3d8532db564b61f7e985f484b29a1757804f609e2115576583e124b3db2c84de0146a685de52faf8ca262523c3c3bb311cfae4e272f2428d4d37aed36a606f690e85ff82479434f6e9ff84c0dc3cbb6132f5c3b42db2e1f59d3f0792d06074265899c2a3422af7e95f9711d2e7b4fbef4bc0dcb25c5c42e5b67a6d6593d6581b1f6b536a84f6533285e1d04c4395fbed0f9d)
(br 106
(pk 7 19 0x4710928a5d23b12477d598ed2f23448637d7b4c87692036bcfa4ef58141207e98fa923b2d0ae7cdf4d37306d5eaaeca1aafeea42942f89c52ce91487f38faf991cc6f27374b1649bb35576e3960112ba48db25b1d964f2f62e65b9)
(br 100
(pk 7 30 0x1732a648c0e3b4d894e66f9bde10b8a566240232be8245fdce5e15ce663bb18d2cfbc7d068ed81784c66f4d8051ad7588940eed1be75841403b36e5c92fece7d13d335da36098506a5e09b9a647d465980e89f158156278e119c1df9922efa74762531a6576469f77d1a9d05d30974d9c8d3a2785c43bedb535c25977d0ba340e9b37824046fdacb11e7e939)
(br 110
(pk 7 17 0x3a90a6a481c46943e4b056babc57cbc26d369343ca64bd33611ec2bf8f79d969795d5e4aaf9c8b50f054ba44598bec86f26325ff3670577cd262609a450f1259808739794f68c2979d)
(br 115
(pk 5 20 0x6043e7b2ba0c22f9816940da59cdc4c29b3a977fc240eb5c152f)
(pk 9 27 0x978289092beecc2423b0e9a74135f04df85a9fd0e1f493c540a5e0a0d5d908eddf4615c7d0f388487c8da1ebc0b9d284bdfecce4259d1f584960aafa1e72ce8d1fc5d8c131100967a1c25ed7d9ec4d53d79bca0b4f92c7f9d46a690a6c1a5deb9bcbed1a0b7953e879bebca72e1ccee581240f4ba74969eb094c52efb5d96ce12b31303aaae0be4120a69e014ae268d4f98c0effdf6979a7a9c12973eb08c3ffd4c69898787fbef43a5343bff9c12024e84837c9c82fa772fa4ea9f4bc85df38a53bfe87e53196fb03a0d69c769ad7557217b15c21f4bd3d43f0344a529f1395da1e8dfcc65176fa7b1f788c2ca57e5d28440d121f67a145305aae1ecc21686a54d9d2249df2f2892ffa982612ca74d577f2abc3c092480556f3d265cb32dca6e06ccaceff92ec232e9aab9f789448a72f599cb981a97328cec6836b9f4240df29a650341d036e667bb7c746103d55c146197a543cbec259c9203cca97e59ca44d3671f5fc8c571fe5d341f2385e119c577bd74bc1f69a340e8feed39d5f09844d905f267bcd2f34e1e06be9cc493a77c5d9411c33d9b0df2e42c081ce6279241a469254d6697abd9c473d09f3b960bba5c52f20c2b9fd))))))
(br 114
(pk 5 22 0x9b617d634e836fd3787d53dae6441534030eaab85d1abb08a1ecb)
(br 105
(pk 8 26 0x4dbfebba693624f6f987cc3a86493599130d364b7843e0af9aeefa9d186eca1c1fbca1e249ecf2127bcb2bf0fbca2b9cd40a7cfe074c70be68789a7414ff8be9aabb2c0ff904f847f977121d6334fdc6d1fcb193cfd67586bea66d74dae106b6a6df70b924851a97274498db2ee269d39badfc255dc7d2736a8ec8e8d3ad3bb7393ece03c9f6fde4dcef06e1f8ce9abf751dbde7a18893ebac923d04c95abf85bff7d85f7a6251af2d76d05245970f34f1646b69f534c6979792f4fba5aaf70f9cd3308707c1a87e97cb97d95c9ff20f9ff39c4ec8d42749365fb4bfbb4cd99a6cbdf)
(br 98
(pk 7 32 0x1c9069a722e7f3688f2d8115a7179cfd631bcff2ebec4dd66d0fe9d1a3b39aed069a42ea958a99d8db50f71099de24fd4b04d59b7499041307e65c3ac09b7ac63f705e5fa4f3b51b3af2661e75dabe5927a7f6f36d4f4c85f419e45ce90d3ae69b61e3fb904c1fabc823fe2d817104fb99d8d0ea5d2227ad312977975be825a6cbdf)
(pk 9 41 0xfe2a59c5e75dabe879cb8abc0ea1fe9852f009f5b4ea958a416e2ff9def29222d71bc91bf4f6145dd3253da493e85de4c7d20ba5bdcfd9712e9b5ef9bc2ab2c9083697c4f5db6a0a4b29a66e979088545d7724b3fe9f42bed3c567eb32f7c1f6fbef91cc8fbeef28b543308faf7ae3ebc80af5efef2bf71ba431879c78b4cff4793fa1ffba674a11d37e4366f980be99709bf28cec7ef4a66d371919fb772eefa4b7cc77c433f4bfe87acd8bfdbb33f5804d304eabb291c4215ecf6f7d4312054bf43fce73fa3b06d2f329f5d6da33b8df7d22ac4bac7613749b7391ccb7718fdd3211fe85f7de5168d313431952c3ff5b09fb2ee604c63df5daeeeb0f9f52f57c7de2b33f42a860143d5e7ecbbdc2bb4fde9d503e04a7a7bdaaaf6b95748ef174bd1bdd2e1d227bf0f3bfc7f4b26f039cb6a87963e805e44cf48ae318943c2e15c4dff3fb16f99943f85cfabba67a459d743c92ff9cb16657cc173e6ab121f08924e536f70abeba4de2606dd22b2e25c4c0b8f89598ed3257fdef87485efb208efbf2f1df4f55e6f7130aee833e9edaaf707e5cd7faeb00b6a584961739f)))))))
(br 186
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 114
(pk 8 36 0x9b04beb5aaadee43d0801cfa97ab2b39d80396724dbfa7a17c7d7b4b8844345eeb218bbdc47d0972e124fbeaee892e139683c7dff8973aac7c0fa5c141fbb08a1e73fa83dc5ff23a0fc1592cd06153eb3a01d01583b365925a1e97a7efd4d08a0f4e89b7d4ea9b2807e59974349d3d4bdb93a05621d31a29e89089d789354e4f65ce50f1672cebff04a1e0257bd8e7dc365125e7a4f73adc8d0f392560411670ac7d071f789ecd532e5815b543ee365bc29e965564acfe407c21c8e8fe8a50784d3a9a83f4f49415904f60750dc5ffaf25fdf644faa68afc82a19bc8cc5aa42ea3b14bca730b9ee8159a1f9844082b7fd5603a941b4f56e5912fc6a963aed364150de4dee246832c85d66ffadd564b5e9d04c1e7225018f)
(br 102
(br 106
(pk 8 28 0x75a358130f4dd6c703a4bf506e3379c92dae3fcd08abc7d308945d1b1f67008fe1f7ad1bead6a0555cd20bf407836515d697a0f61dacebe51867d7157ab43fa624e23eadc85e59d28ed640acce3e26e2413a052b75826367297d571c48dc624226f25b5c9201874f2879d3b77e8a5f469f9673fa5e958a90a5059d71fa817b025f4f1534841b66983afb162e6e71644e23e0f91836d57f2813999175a4a57cdfa979d691317b8503a6f2836972c6112f900c79347947d7a6f03b8d1b4adaa8f5f9bed77f6cbc84afb52af009a7ee7bdd824d6013e948fa97b965d1)
(br 124
(pk 6 20 0x6b259aab719bd8108b09ece61d51790614da369780fea9f82be91e4ad6c2bed1b4bd3f1fc1d41a6d0f0557a8890c5ec2b327df67557)
(br 98
(pk 8 26 0x3a9a7b26d6a95937134ff33ab1b5aab42b12b0ac293f07ebb98449c822af673be95a6ad391f27d1ce295ab5aa1f2d07c2a467f0bb5730b5476a2de57d2844e59e1d0d361a5b72dd0e88eeba612ad7b131f4ef89fe4c1b04497a89aecd39f212be3c61d10ab58530783dab5dc6f6112e634cdf3e2d23319cc9ba1d0472074fbe727b6c43edbabf0277cd3128f6bfb99330f2c56cf8abaa3cf7b8985817bb5a4f64dc522de3)
(br 202
(pk 8 37 0x2d5dcf7845da58426c0ab452424df16c8265ed731facbb017ccb20712be859612a23172ec55c4b322169f7c61fb885ee25bb54d101242bf230abf52cb8b0a56efabd9dfc01e3ef163bdd816157b3bbfaa3eb91163f924b20637ec237ca5914cf57b9c8a05848f76f9899612387ad3abdeebb473e1f48b61116240d8abbe606fbf6e57855b293967b849fd97c60fbd524255e57d126c92c3365d7c230ea79c8fe4f3c81d44f089cb6732dd677c45c567203c5c45b66dcf2644079becee272af2481d29cd04a6a668fc52f982c5af2bdc02d54fb38aa89c5e33dd3422ceb33f196d72b7be3de4b76258eff965c4e412031e11b1d5ae337de514a7d336ae831547bfef09ac85d49ff22497a39342b31e6c915f6d75dc0261392c9fcfa496f)
(pk 9 31 0xbaddf59d5e0bfb1ff844b7492df2dee33bc8908b027cebc93df0ffff958decf44ea621be6cd912df4af0a7858cf790ed59355654f3363cf54f8ab58fa6b4dbca53c9bd7120efa8898ee46aa2c8cd7ee18997df491fd36d5188448f389b2dd3615aeef715234ad3718bd8f2071d96506bb80423a60926df5b2c6d71fc27ac6c9f45e7e8744a75b0d0ecd1a78e46991d8c461809edac3acda569b01f8edb248f5568a1d79965fad3a6b0d56d7759ff17490463e87f503a0cfed55ddae5905c05361aa966dae7f495688709a1122c5c4b54f649343f156f690f2fa9a2e296b82fc4229b43c02adc08927d2787b1761cf22449e295b79d41f2db4e4581cb218bebffe4eb0e9edaae257ca5a1c5709681495689e24817e25718849f4137e5b96fd7e4bfad47062fa12d53f8aead1489e15cf861ba89318b4eafe46c09be88e2c39344a7c4afa191122ae24cc8c3f9ba6c7faab4a8948bf76113044f0d785e3c238fe3)))))
(pk 9 34 0x77cb2c77948cb6c0adcc88a4857eeae30547b65fda6cb38c6fcf861fef27ddefe97c0ad7eba2c849ad63fb5c3d3bc3ead14908ece34b5dce8fe9f9b1c7771e02dbe428fa18bfaf47a3751232c5ea4a60934e75776ba86536a964df54be8bd5f69b35835b2635dc957699f416bc9d3bde127a1417d312dac7fa1a0c85d44aa4a75f02ec58f9fc8fc97ea902a74d64b230980f2157d4313ee0498b7f3635ed3cc5d5749c1b1bcef01e61baaa7836938444cc5e99af3623c4b165908a6dc6ea61b5c853b9609853584df8fdca697c3ceac5bc25708a6cf22ec0c3c21a7a0daf346849b15998cd7af4bcfa7904a5dd80d878c53d3c854bd36128b3bed7730573e84a598bbb6b0e777c6059d378af1dedfd74d9bc3ec71cf8dd407f8d7faf1e6b7f06f4b05b653ae3f27d4bcc64fc6abebe1ad0f098282cc31da6dd52d8e059d1531abd2f378fb335235dfc7f635da98d7af299653aa9790598b1712dbf2e5c1d8bbdcc69a4fa7bae42468f3fb9)))))))))
(br 114
(br 137
(br 133
(pk 9 33 0x420fe9c9f99ab506253547df7496af49ce4e3bff4f3318e637165b41b6442b146b30ae8b51287e14fd3a5e63e76eecc5bf4570c866edbc25a80d43f61d7d804e4a6199952750d6eaf4ea341865473c9e6cf210628c3e74dd8a703db22c71775272edb34329a7e722dcee581a1401e6cbb658a3432adffa0d766ce794d3a0a1332e8605dba316ebd3f10b949c8b79471190e4e7065fe81b75db57ba519e1bb2c53fce9d4cabe87916c947b3dee4baeeaab119ff9927465d2c95b9e18f14b4e7fc32ad718a51eb70a61276798335b95f9d7b93a3213cc688079ef5e6617307d8b30abead57a87aa3b68dce93b24c2ad796ba5ec5a1e849930e3f5623324764231cec5b652faade55a87a8a8e210c8a5c6bd4ca3cce1b22cab67a5e6114a3ddb39ff99fc8859c7c61a2b753267aed00b534ea35157a724ed690f12dc1fffb894d9eeaad25b29e635d64ccddfabd7b8881a429d3594d56518d00947c82d7432298564906a264a13b35c848e194fb29ebd64aade57402226be78728a57acfb4bef0854789e4253ab5454bdb28d39a4eaf51da20fc2d381675aa47216bab57ac9ceff)
(br 105
(br 135
(pk 7 18 0xd70cebd17562ccaed904e284430f46a242295987dc5aed3aeee99242bbf23593ccf5d9cc193e06996e99fdb11b37391ef70c9dc55e5b13cf2d62110d1c73b432f957a1eda46bb3a5f9080f5e77552834d87cbb9d4620d1d6223af36d1279a89096a01e3d3c2b66b39ce08f3edab)
(pk 9 36 0x1d75e89eed3afb9f5b838a5e50c84ddb4d9aec66bc687d3a65258d3c0ea887d66e976c3362dd4320e2e0fbd8f684163bba6b8078cc6a4b5590bb6e63181d0beedabd56a282753a83accbde96a90f4283c8e1f1d9ee865d51115486bcfe2066ea867bdee494407cf832a41f03977ff55a0cd3e49ce7c96e9058eccf1917f9e8e01e7d1e8d0f92c169d1dc3c19422e1ff87fa9efc90f4e864ef64cd70772167e1679cb7552e949c22a18f0ebd1359c905573203a98d66d4bf64a86791f6af9e853e03366fabb165b03ac99628c1e83fff2ee9d56a9ed21087f3c8e34cf8309f8d1f2323dd976235b2388cc5aba86b314864478322cede9cd62dd111f253b5e739ccf1db81f819c9c1b33fb68d4183376e07ebcd0e719ef2868638a2edcf0cc895767a1e72f1580e9c51ebcaf3feb72d4e5aab6c7c4eccb253cd7acf7905abc444267eda655e3951a1ee29794d0611baf703319478a5921f3c343235c93b6e39f7a2636d3347af3710fbfec93d91f52f5eec20185345327b29ae83ed))
(br 175
(br 98
(pk 8 29 0x5d1699a5f0caa57e61e0d451d99f540e7b03297f3ed27e3cad9911f926ef27d9d6c84bfe295876b7515492c4127a0d356790786d7d92d9cd6875db9f04b68cc8fc26c3cc96e1acfe59eecc28e72580cd6179f3da0f6a80f2f92fa2a3cf9a3c323b7ef7782ea9bf2de64b795908263b5b81f88872fc12728ec4d328c5fa656e0da1d83c32130673de906a1b530339f34e32f76d479a3edd2714a6a28360f37efc910f088489c9ca28f2ea6d1e419045c41469389f3e01cbee933ced8877e533d8f7326d04ecd4536466d97daa27b165bce3952d4e3693c8fecd7d856ad6910293a56c39de36a4343c51c33f2725acc48c7e111341e5332e3d9265bb)
(br 63
(pk 8 25 0xda46834ccca0d67bdc43e5367bd5e4b47b54ba6d468d29994f091736af25a0dabbc88f160ef699347aa64ade73c94c1c065585c760367f2dee8f7f827a3baf39d36f1552e2afbdc228f43d9e4122c845daf071d2848dc4499642ffbf11fb4f7bab8b4e464cc1e6441b6f844732b362c1aaf962d5d1a0311a59b7a9e1f22872641da729d14f9a7d2fb3c0607794d936f7bdd32c5b4e8fa227c4a3c4f55b3c963b4bebf54f04eae04098aecef515d2c91dbc375188fa84532076b)
(pk 9 26 0x47825368fea7b04d591fa8bdc1cba8c7f93c1206239911b3d325db26e91be412ff6b550d379c37dcb4e9781de5db28d0ccf3848d8b30ed05e89c9caa2a4e8f659ec24bbb48fc26049e11f86fc73320509ce2e849967c8c16e344e725a64a1aeb3edab1329f3dbdebf23329e1ce120d89e1588cceda117ed59577eea0701e654551c58ff093f527ce97d7ed5c4fe9d181d32d66d62daaf703350235650f55459c1af622d4160c073950de4149662c321703d106d4534e8c9f3fc820aeda86f29fdf9aba8ba81ff4ab836b53a81906d555ed0176a8a1ee2464b6581e645f31667338691833b47fb3aa781d06cf990c39a81e0d92c33539b4238bab2642e93bb6a1a8a0c0e037925b2d38555c5f2d82b7b130a99b59c355ba355f7b9d85c3b127ed49fe6543dc57e8fc3361cc3f4a1)))
(br 98
(pk 9 30 0x1fe67a36cb3c8544652f0cf68ff47889320e4b33e4c9b6d2103f11c55aa20ded721fe19b277db3eb8e3069f5fa892ce9cec932db656a8819b4cf7a420accf966508f6ca9938ed82ed32b278b0bdf9d13fdaacf1cd0f908b426d0762c06f36601f2eec7fb2cda1b790ce1e298151e1c070293ee769447ab308a4ebf23dfec3a0814ff0276fc4da32b335d94995b39018a7e53e5baee771a3d92036ef42f64da897a4e1a211099957da677f99587af0a6ff1ff2724e0553da4b34f74467fbd9aea20e6d76c0c3b650a68c7342650cc226da24f2fbaff70867a5f91a7375221306ae5c6f76ae9b6bb6bb7965d86844d6c9829d483f0cdfba484c21b2fc433d885d2190f4c7739c426331fef24fe4ad83506e7cc27b5d7cc84e69ea3c91748672720cf73fdb53f7552cea71c8ffdaf9992e33bd56acf30ee319b29e034beb4ce9f57afdab845aedae2c3883bf8f56ba5d41da15db253e0d94f74cef7661cb3e7188e7c642319198c99fbf106a76f90aec57eef53dc27664f9c9d8e432ea463b0982ed1ef1e4fdfe1e88f21b4f9c9ad1f844332097fdb2eedb3cb9bdca35ec9b289)
(pk 9 34 0x5db851a666f916a2ab4c63125bb49e4ba27380c62fdc5e715ccf7add3e99b4e83daabb098a462ad5142f62e34c58ca3cbf5da996dc4f7395fe59eef6796acd8a6f35204f96a80cf6429bea234be99985437511d0c94d9c62e27b4daa40617c1a642113444be23b9bdd0a7d524fbd96fd447192b4e62623a2937c4a9c90e686cc10d851e9925607dd1da5f85e9936d1412fcb609a2ad0bca336677b29b88a7ee7116e1e845df72ec4e4907a7c62137105b323f515c532a297a1fb5fe0b9e17b16d3cd52ea24e6549deea6dce8cdabbc4ce2d89e34799c260c5d477e35d568cf7bf3cbfd061223ce11179e51e292daa7a8a7b469ded762dc422eabad633c6419469f710c5c7ddd28fcb66b0705e065e1258aed3aa55e0acc8bbd565dcb5dbfc06cf320999213b47deeada320d0651b5c47ee14ff30565b0683815995435d672bf2c26f2076b2fc7f897be9cf7c59eec2791ed1d9)))))
(br 127
(br 120
(br 133
(pk 8 27 0x8f1c60ccb9e0cd4f15de18f604e531ab57aa284ac4cfab6ae4199556bd56afdabd7a8b1c65996c88378553d4533752c834227d930d3790eb8d70d05639a3cfc8fd27f26babcded79f15cb64ab8c746a6249d1da782ffcdaba341eb5d1a6f2396ebdaa9e61a0375d5ef0b2696069767df1d39b9f7b4998e85f6d45b472114f936b11ca76b81e29c428fe46349c078561504dd4cd59566b65878e374f2bae33e9e96cc988855ae57514cce865cf3f49dd76f795318d77380d4191c6a17eeaac0dd73c30f7921f3a4c92d753ad67ecbcfd5323dcc088915daa3b51754cb186bba112ad8dd40f2757d94edcb7716fbb14c4b9d2159ed)
(br 119
(pk 7 25 0x67b5c32ffdd29c2e0d79f274f7fea2c9a65a4ee8bffff1089ffbb255c357a7eb3d4ccfa95d88a729bfee24a78c453d9adc1591c96c9b576ba4e0793f3f3995f25fbb3a785fabb54b881ad6f629f82b0ba759463f229ed)
(br 230
(pk 7 20 0x3587b894c8346dd195997eb606fa4de1133ed388ab6adb59ba53da3e18782ffaad319ad270697a40acc155be977aff6406c12db3aab718794c9d6bb1c0edb5f7ccce078c7fa03adafe56a4dbc92d75937115cde116d8f25daa734caad664729b1cdbc52f49cd70fc5ec3d2e736d35b38335a95728aa4b64f3c376034ab5567ff)
(br 175
(pk 8 25 0x2e11f7c3c1683299579d328fd27a04af652f3152f31884f93a7b3e7ff3a0f10f7eddbb20ebc85521aa9a6cc9b2869d57e99a6de135fcdaf3e03c1b794ac26e95494c498be5db73a428dd32ba8ec4816aab4fbdd33ea95d84d29e0d683a06f30d70f4cb394ccad5d933bd8127bfa1bec4152d85f16a93dc2af6ba6d3f57df34ac626b4fba976fd49c969fb5c348449d9857b963f5b92f45214cafca60ac2e6509f13e606ecc266574ce93ab308ed)
(pk 8 31 0xba2ef51dba49f0b81da05debf67b3ad92ffab326f023bf8858bbdaefdea32736a3b536a9742363d9eaba05c455667659c19073215e5c2f0352cbbce3f6cd2f54df876bf533500ac3d6d8ed1dded381b486357eb8ec8438c90f422e90afecd76e67506acedc16f9cd4ef6bd8801edb0fd92985639b9aa5dbb712ead90ffdec0c1fa3f067c81b8f69314086c40a5e8746ac9bbc1310e0ca2b7493f660aa3a14e133764d53d79865b2bf514ca0d2f4fde12588ec6ce41d49a9816f5b648b993ef37a5f6433d326225d084379d32137574b8aef698e71bd1d97beecf1d581130cbcbde5f34e8421cf76e5d8dfb57ae953175b5e146a0d2f068be9ea1eb6fe73a55a74bb3e1da53c077893ad69fabdfa8786a15bd89930d65)))))
(br 135
(br 98
(br 102
(pk 5 19 0xd574192f3834686cd5d576684384419b6c1a4147e0d60c2b4bcaf8cc0b9e6b2eb0f93)
(br 180
(pk 7 18 0xe210d1d9273388a47364cbcfc85ee4f97d86db6893eaf8b834afcd74b686d2f21ba04d7a1b52625e299a87bc20dc981b4fd3e97c8306f6947dca4e81050ed44664b90feaf60a5be6305ce0cce2e6a04559c851583364aea6c2f833a243f3)
(br 240
(pk 7 20 0xa76a2614f4fc60e1dcc538219530edf4be2bbbc13675dcccdabd85340940cacb66a1b5b48539ab0e87856c12db387d45935b6c906a813d9ad1fa5e6a87a56c74355f8ab259c2827d218e538264c7e0d037a56da5ef9a573d)
(pk 9 28 0x2ac3b6b4e97b3a4e04df7853c4094e938352f43d3f5d131cf1d276737d90c2bb0ea71ce814cc499a86c7ef0d9d8e661e7bd20d4a540a3be6958e613b31ccb527ab38fcc3bd81f7515d33102a9675ea0f61cb642718f14ef66a2d5d2ef27a910ef3524349cf6b37483cca7036fbc5a8cfb58ea1e39d4a3f0ac41f3d1c452c864711efcb6c96aed6ad3c97c262923a896d92d5ecc4084386dad247f3ddad5d34550f57d9ee20acfbc9a2606daca4c8785f6d73733b4f0bf2f8d5e375a89b5f037b58e5b715faad4f6a70430be53ae957b48da3273521e9edb48daa75d35abecf09a1e8224e410ac8e10e0d5f683d220798b6afeae97dad2e961d66bb43dad415949a7f6d8352a7c9c22635f89b3c82c96b503842f95a56d2d6930a7a5984dcc9169e0d8767c27c87df9be29eb429e41c791e46d6c1e099d8e7d484f65b350d8c75fadb1d9aca4c40be6e64295a3cb6e943cf6d6a0b7d8c941e99a3476ea8fbb29cf629ca5932da56c3a431751a8f5e8270606dac1484b67b3564c5f4bcce3b61d07e57cc3c1ebf3d8ed773ee99e90784eda49f8ff6a4f37128ed102bf49cf68793e26bace5b7f1d0a4edeecf59a5e33))))
(br 133
(pk 8 26 0x6b97a85af935ec90d57cd70a43e4e06888b1615d8ff82a3434c39e31828460c6a31afc4c0bc56644df2e2ad4978d0cdac8df0814c90fcb84c4f1dadc325b211aa1f5611d76265b47af50f5f8aa7c1ab84219ccb12101015c1b285fc3d9e136ccbcd0970f33decf148a7bb7bcf8de0a2647b081a0affa5e19d98a2afcbd573dcae57d56a43c1ad72bf357ed9e2043bf4bd1cca49ceb36acab0c835aecf27c435f8f82286e80d6b418ca84e6abf251da24e4f3bb761935ff484cada19e7)
(pk 9 31 0xd903bf092fdeb5aa79bdcd6cfb34487db9b39e25edd9cef6494f76da329cd1cb741a7b567932d4bfe149952f5a6f82f648ec17880bc5bdd228ec866cf35e4ef2ab2adb31a5eeaee95b1771a17b68aa4e8782c7897f4f1ed959cf93fd40d3b2acd5e2976881b2f25ef48f9fa0cd7132abae852ad6cc97fdd23b0ca0c33ce4be6cf630f1ad76ca3bd274f422136c81b2e835d8ba8665dcd9629f955f6af55a0a6f2da1fe125cbbceba8e1513cf5e8e381367a28313d274b8567eb3f99a3cdddef15272cdd5b375ecfd358663b238430500906ca35aec173abcbb13e2683712ad65d9da7ba69d9e58a0c14c609af65db2d5c2f6757f86fcaf1b29b2ef72d934455635ee12acf086bcd06f080db4134d0374f26fbacd55ee82f9ef36fe7cd730bab6afd2755cfc93850143306f84d71a3665dec9f9759376db9c6b0ac67ab4fcf69382b309367c9bad5067376ae6b7b9a8d6559779c346b0ad94c933e3f5ba66eaa90543deea2affc8f8ca00bcb25b4d435ce733da1)))
(br 125
(br 70
(br 104
(pk 8 23 0xf082336abdad9056ef2398e80f5ebdc620b9a75bf24e96056bb5261f7682b753ddb822848f21ba50213399ec2faebb485c73a9e9791f1ad5c629fbef133b453c7afc842e9fa4e7b4bdab91e3b1885e698ede23e69345dcf88153f4ee4846cdd903a111b49099b82cf6c92936123d821f4e8151a1b3dbf86b59fcd469fcabda6d032164b1d2f3d82ebe4d06d6e0b670d2e8c3363fcd558359d3f6b5fd)
(br 82
(pk 7 21 0xbce0dbc849f1fffb64bcd1afe03cea830b94ed95899f8710e9c67fff06e8735574bd798f71b75ab909ff10e5dab4a79d4851ad5d9efbc1f033fefa187a9098d76ab7696af2b517086a6d2d7a27801e9613096fe2e0d82c9e6760333d637533353f)
(pk 9 29 0x46899de9b69c1a421de7b3a3d7a054b016ae836c9f4878173e687cfe0fed7114e47c91ed853e2681d23cf9b54e1334f4d09bdc3623c681a0b3ef59aecb12ad421b684d448579aaba36dc03a290d46add2c8785f31d4680f3f836db27324feff9091d8447032dcfbc7f477841a538a82c2904305c1fa3de57fd90f6a557610a11ded6787ba7323c419f6d3ea567784c133e9df7ad3b38368f69cef53ba9c5675d92c0dcc91f8e61a206decdaba1486d347c6d9f29c7309a814fb4393f1f0db941572a3d8e39d169efc77815a949b58e99ea741e8f347b99272ae69345f0a79067c1f479ece740a933e65022939b1537ca51e83ce6763a8ed3ef992be2d393f764f8fb0e6f853444ce2db8dac76db0aa3fdcf71da10ef3d8e69b3e6f857a8ed07e1b0e707f6e04edfdcbd428ff6a3ef2693f18ecf9561b938993fa1d407e6938749fd6a4fc1e09e4ce31f82682289547ee65b8527c29c36264b3d9066d8721b309f1c52a1583c0614bfa3ce7acf63a456b311fcdc9829ed0f7cd7677b6b933a256a4f51a0dcd69304341089bc76ea433affcbc4d88ee20b26cfe7abe8d26d627f6d18e197dd18e113036ab98417986cfdd93bb489ea92ee4b0e7331)))
(br 60
(br 82
(pk 7 34 0x46ce16ae5d3247dabba485d583ae1a18898439bd625d1980c134b14e6bcd1881e4f8c4a409bffb103428ec0d2c5f587548a7bb14fa79af9c7f5c3f1d1fc3f365f75f058eb8c433605d26f750db6d762af4fd2f)
(pk 9 36 0x6674fa1f648edf79482d6e95ba5e54f81d6b4853da7a6a5e014f2460fe7c1583dcdb54bda1c2fcebcae903a0ddb65b61a204a0726150cbe67f403f6b48ec50fdfbdb506de541fa3cdd295a5ea05c53240b8fbc423d9f92d9dcc1e636b9a69c55b4a1f853deeaae2ae6da05f32db7d197ef6d40e8da321b0360d979c53f6e8e6491d6e14210d0f89ea938ab74adec41581e6111c7311f25373a17cc751e60ac152b795d261502526d3e3f27eb6d93b84293987b184919d9f398438e7933a40f7f0a4d7af198f68fad3a5f5aa1113a335792d2f239f4e6e87536ba3ef03cc3b403d4495ea8a48e610a3997a330f80f13ebea70155f87c84f73a332c4feaf6729301e73738a87e3f857942fdb62054091c0e9821b55714ec24ecbf0e19edb9f92da783653dd81b2f41b2392283f152523313c1570bef4f8fbd4e69e0788ec229f0e9a64cbaa7087056af23d5711a0afbdc4a730bca9f253da7dd80b4094e01f55d3549955d3a822603452979cdc5d21305538e68e4f906fc297149f03d3f5d90bca3685b79384753405e6b0725aa7d9f716d4e6e961cbb360741b6ae1154b69b738c29630d7cbeebcda0d9791d2731))
(br 50
(pk 9 30 0x69c1d8a99da2f705b024b1985f03a320d49c3983632075f30ce6db4c27fc297d9de8744bb6d4c530cb267de4b43df34eb8a4e9f3536d38a4566164edc7cffe9a0783f6629ca6020529e726acd3f8120b6b524ff4bb49ded3d367decea059e0b3b6dee337cc828767768c761e5383629c3e734fb3c1b69dff24472fcc0dbbd375eb847317caf5b8667f0d01e5780984539842e526f092d3a0d0be7f034a79a9fb4f5383c39c1e0bea6c1182338795e0e93a1b01e01670115383c02af3ea6d934ebbc73aae97e1c7fd2ca74e8055e8783f9d3f7620dc59f5e60c3d1a173bc2f80c767d258c620c9da4cd658af367b3b025260a05d3c2f92b5c99cc1b6d40ddf73a34f43e766c2a021364b87ce9fdb56603d55fa93ab70cc82cf713dc7d36bed32b32932340f6706e69842fb295b9ca4b69c93cd5f866817136aa76aed3cfe9d5313)
(br 40
(pk 9 27 0xe60d853b05e1194f9c5840b525efcc7de0ac385f4dbfa7e3b4d27eecc1b6ff4d77ce5e0ca39ee0f90a0ffd5164844fa6b3f726759399e1df537b4ea2424164c1b0a4a93e4d0dc1e6b92d1c25cd1714e1664f26e87f5dfd6491dc43ec131d7ef533f419da850d01b349fa997f7602298353efdce26b43fe8ed7a2ae273b301b93a685c9a82d75e89f3e5371584435364fcfd92a93faf361ce6305cd70b5a94e3fc9c7f9a03a07a7e27ffebd4fdc56c99279adaa0f54869063783b2f2be8d4fd7986c4b3d8ec1652683d5f64b597080d9b275f6bcce6d6bf33e6c95575335c58a341aafe0db6298fb766c5e9094d5f35e0beffd0369f0114f3b6988b335d9d3383ff2ceec5f1d5491cd7313ef4fd5f5daad36db5e24329cb6d2f2447de1b7374a7c820a537ce7400f9a1a5d29be69f03abcc7d57ca72714edbffabd7d96ded11e7ec999e39f137daaa929a88edd29f9db7)
(br 180
(br 30
(pk 7 26 0x1aeafa1e58a35c4fd778338f03a6c8be3b35d9f05064be690babd88a70c4352f03abec2faa54c29dad7c98a9deea424a7adb7fc029a0a17db57da7e8303aaf7b14899309b250f83f14ed741f804ef39b8a5ad53f5b6415785f9f1b207a3890edc29cc5ad4a6136085f5b88711cfa0157b8b3b249617d34cea773)
(pk 9 25 0x9adac3d40b556dabd9d6e0cc0e8360517c06c0f9a5ebe9af6d8689101efbc6aa3e4c7de19df6e911cc10d8667df62069050f1091b34fec13ef6d74ebb38055e622b410dec7675e28ed6a1d9b119833c91068949833b6c840d0be7b516484c336710ee9059d036088021a9a07adb4bd3f4e81b503b40d94a9852266693f4d535d57bc26305a7c828ee636b3a9fb3cea5eaf6bbc2837b8440e82815051c41e10f3a470be077e62381e4e815f7a993a97be8facffa2754d9287853d3e4a7bd8adc7ce212e756eba8f931cd0f6498e828364ea5e0a87a64168f34530f83f7e621881d12b54ffcc11a9efd2a6dc83e8106c9aba8e07907e1f78a29de806fc9b9c53291f4a07f429af6dabc1f879350410e310cf2606db55bce86935064b00b3abc9a46a6bfeb8827d7ea6e787b0d879cc0a43f5ca66f67c1028358e7d4719364b9a1e53054f81b0d9d0364ed4f3ea0c3343d3fb54f62b))
(pk 9 31 0x93bd8f6292107cab6a8f11c2dd2bd089af1a1a1ff6aa63d898ba760b56af552428f795b557ba4276e05b996f875d987ce0ecf7757a23d79fc54e677b4384d7767069a6faf4f6279f798cbb1a5884415bb5f5491e211fe20fcd91c3192c4f1346be8fe99c1109d91e66e1f4be427b0358d823b4888fc187860a14d13d7bfac3bbc9a479f993036ff459e4b5760834664fef321e0ea5e7e84c44b858487dd0910d089ccc3273aa393f0cf21935272eb04669b43c8efe3ef2380f53d708fc7c11047d327b4dd79740bf748e9a03c34475311e6c3be1edaafb7e94f5c47cfba50fc26d7611fc7fd70a1f8b4e6f56a6daaaf9835ea935c5f2fd1ca054d4e0cc76290990b98994760db91f69f1ed1f0e0effd64309bfa645477663089905ab484a735a79bd36334bc8e17cef259361e05d7ed27d5eb75fddffcc74d01177fa59ed29e7aae55711e61c38a56e61d1f685f6c8777653977fa0d30e93e783661e1e54ed4286c86e1e2448e07be69b67050676643ec94f69e238995f43e68337d2cc62a4dad4477372cd041569e1a0ad88210d098ce3f00fb6c03d6df481ae95327c5f39c1e9d))))))
(br 145
(pk 9 26 0xd75d8359fe49f17a6da666531d0aa417e48a8c6d9d387cc9d73eb8df864435de8d0e776e33a24c8fda47cd8cf35f8a105b4e9e8ae130367ca70193b1a7197c9998da7bf27f248feedb33ebbcf8fafc3a87865aaf085f3c2cdd55cfa3507d1e853a3371963cec0d219e84f8fb591d3a066b9091c63650080cd632ce9f7eb52bfb2540fb592c167323b25aa9fa2992d74793e3e193e8aef6214cc267b3eb650f05ed09fd77101c7a34574ccfa9d0c84db297d453998c767b58dd27e1f00c77e39cc7fceedeec2ab629d3b1e14e1313df30185e617e9f780f356ae488e621cf893f8f1911cafbfe9d6164aa508e6b711fc55d69d337fd36a924f5a55a14bf69b5ec0ac8e0747dd3c2fa8129dad49e6fbd56d949d2f4ee7821da8ed567bf5e132584a72685616191cf7ef5570569a93854454099e9a334fc0c85ec88455f6cfe91b6e4edd80785e99a4e20540adcd4354cd391e6263898a97a7787c6503478042a8f5db66e90f5deb8073606aee7a4fadb588f4bf92655eade74156be4b8a2753ff31923c01d3a5fa915f798f01a6d7faa2f4c509e14e864876d1)
(br 115
(br 96
(pk 8 28 0x3787992663c9630e5485d2ffe7121f52cdff8feac0dcd9854460e1e0c9d9380eb0efa26ceabef0aab9933f03a613e9ffbec8313513381e4dba28b5df7ae8c9a7c9c663b01e2182d1a7b0f8762f8e283aaae281470137dfb5c1190f622420b9b5b4949992c753f0cc8773d277850631d9a61067ff3e91a9ace9b6b9ede130ba59e839d1327863c21889fc069d0ad4c1351cd54de11f66c3333c21e745361418ba13d4cd59c3eaaf273fe7d69d82133080c96278a7061583e0cced125f6742878329d0fbfe8d4f4c3560fa3cf699b3b7)
(br 151
(pk 8 32 0x33877564fdf79a8769d9a645e1214cd4d798a79e412ae6d3d3da8a084d4f69d53110ed9d2c2a536112e881d19b94c660992d6ecf272dc539d97804349eae741c299df15153351d388325a4f3a9b13d45f44f86485279d8f013a2556ee9215e67ce3dc4c3bd92d6653bfe3101eaae33e740ee2317fc9101e074f67193a3df3353edd14d270cf5cce0889d788e1ac9d55da76babd3f056274a55e428f6b93a76561e2743618e7df561b5151fae129c15a8a6c530313c9a225187bc293a6697acc966a4eb0883c1586d36af25a1f064edb48a4d049b55956421b4bc96b303c53074faef)
(pk 9 29 0x24ea6d715598a6992367ed901a0d9e6a5ba7b6dcebd8907907ce90453b6d367f0ac31eac06cf4be744f3ea9327a911073ab84269b1991a079665b73bae4c80f4bc33ba099feab953d9eb30b9a31d05586d1a94f5d43a717383d9e93ada553db231c368d6bb3d755a428304c35539f93f48ce96e1734199793be103a381588246aea89f48e6a83d9ed704349daf6dce89f3e0cdec0edb2075ba7e0743e93d5b05ae60e786667856f0937d8af35334fba5db30ecd533eea6974668336704a8870208745134ade9b3ab8564e7b4caf39d07d4094c84ef4d2dd1eabe72ab864d3d55c3374739d3bc19132ea08270e82b24e8e0ce6c2f96a0677592a28313c62469a932c708a991a15a6d841aaeb6495713da7c9d7085f30bfe190d405fba6ac74f6d5d6d86649c45827d4bca4e7a1a87d0556672d40e927d74d80f5574b30416a03955d6b92d271f0af491c07aae4ee4adc9d1967847385f3bd2f4dd79563535e6462ffaababc93a651c0789e9b03a21ba7df0f)))
(br 111
(pk 3 4 0x873cab65ae99)
(br 95
(br 165
(pk 8 25 0x413b5980cc2b84a60d0bdd6ae27e351ed26d5dfbde2b0e6ac1bbd52ad6b88e2999e5b4ad94ec1a8f27e3e43fc2542eb0ef09512f023e63717f0ed08c3cfaccef6ba7e878b68f6485313294acef599520822333ad569f4564a561999124367a3d1a5899496d5c1183056b905e49e2d83185ee9493a84b655e4baa66cdc241ac4539f8c62a4f0ac7cbe154e8f0ddd91439b272a752fbc52772483cf2089e6a589fbae07e8a6b6d45310d3a63070cd4e1aee844b17d01ae496d5254ed5f568669f8298c84045690ff551dfae2039495b330cd8730e1e951ae9d57cb1eab6b73a8f8a6832761eaf15359621fa917581cf7d99)
(pk 9 21 0x28e53370cc0ed627909766b64220d4191fae46d584feaaedf33de1ad1034c63de1213c24f9532b24e55da0cb34e8be2ad4349d9a69e84f09fd4c310694e17745c03f84ca7b5b655e0313ca76b82b568294f3ca251354b00c2ecf2583788311d94cb774ceaef11ad94cfa933d37c243dd42e641543cfecf3e9ad1e9b744cc5c55064f2154a8a43f8a653f6b92efc06db8288709eca1790f42e28f33502b2e887d9036687f210ad450fb021ca4cfb79d23cc9d3bc43a2b302c91dab5321e92c22379dfc59e0b5321f83ed8952759322b5bbf4cfa05f44866d67545ccf085dc463650810d299aa530876b9940f3790b2443c2b09cd2efb13e9897e33efd9276a285552e22e0a9d9de1e81c24b3ecc8ca6486dcc11531cc2c78b32da8343d0bd1a0b01e7f4f94e68a6ba030bb782d5cd0817e36e8e018073471238c5aa1f2a2e2c5f44dba2b804cdd8cd505e8a2607cfb3f7e47e790f054d2793a27eb91a1353268bccf08187cc90696a719))
(pk 7 18 0x3525abdaf0f298d6bbb2f24e94f3c9f64b02fa57b5c273f2bcfb5233df4a64f1bea29f41b6d7568560d810b908f9e14e87d06b1ba017e866c3b571503adca6afabccfd7149afc4131dce87a1f99))))))))
(br 117
(br 115
(br 96
(pk 8 23 0xbed750659a3dec26b31f07e8ba462ffee9ea0b1230f02b558cf0e679d95661e0d0f03bdc6ab2938f65382fb60a51eb357e1d271dde966c58d4163b49c1591c3207987354f7c3cba3d33036355327f1fa8aa29380dcffb657d0f83007bef5d19966174081301c526baa1982deee90679214ac827798b31eebfbc61e75ff0646606ebc10c4c07ae92730d5743c9d4f30beffaea6cb113d5661c5bde680e06cb2ffba99f2e12074cbd93a335574d058190ba28ff6a043af9850693a592e49dec534ed5a1eed9c60d3459795d2cf63a4f324bf7a0b24e10e9d4ad761974bc525ef416e28539d598ee6643f07ca566bba208725e4e0ff176d56afa592e41986eab54483e75f30cb8827661660d4c8f45b7)
(br 151
(pk 9 32 0x7b5baadae522983abd8b25b4e72b2999aa2c9d84dae959ce8ab357c3b9d0e62be1190ad48337a3d89fd557d33293bc96b36f8b210d3eaf54bfeafd68520cdba7e7e01d4d275b9c9af4556abe0b4d92ef314c6ab7c701c3253f48b21969c97c647e3539ab462bd6394f242925e9d0533a939ab17757aa956acd8e71e4ae11cede693a4d38e76e94c736e4f156f082674ec9f25bc51554acabcf14969d9a6aa6af49e0cca70562ca9a7a2ccec9e3c98ad1e3c2ffc7e9b29b24e419bd9a79a3fd782c878992ee93e9a4f25eeda6a7e27a1e1b1e1ba5e7348b18ab5aa73737d6dcbe354268f37d9f74a9ef6b853f5b6278a6ffc9c319a54537fd3e06cabbc7c9f1649aa77cd5e02fc3746453c3c19b92752ccf458a79393e1591f662c98862a64ebb78b13466f40fa43b56745a8c48ad8b298eca9e90e456b254cf1ab16879364e49d2c4e8830cdedb253e4d61c3e10cf6354bc964bddb4f67daa958ab9b6e4d0dce8b293ac4bb812a59106b275d8789b2743dd21f3bd8701e3221b30a5e67f6cb11df573f33d3a5bd5a993a0faecd27b55c8d0ac194b188cc9b361cfc50d5ec16134faf4d3cfbd379fe197)
(br 110
(pk 7 22 0x2dd32baa29b4badd2d06bd4ca79be6af152ea389e9b0860b244bec2f848c1aea65b256d160453b0cf4e6e1abb6778ab3d3f87413c4367a939d13d594ba35ee9d3b6972f00f4bdc207fb69f807cbd8e1325ec741fb856e9756d5cd11d4d0f)
(pk 9 27 0xfa2b329815988bac22c8cc8f315033718c506b2cf4a4b4cd66977842b793c96fdb67aad4d3a3b6a77b82c61837cc6287ecf55acc07b24d64e0b5a2fbc9d5e72f041418573e15701ef20b5e64ed02c95b8b5878152e67b2584d6e52cf7bbcac96f8e9984ab64e3b0cb8d928e5492ee2990653a87cfc168d6ad42b5e3e0cb9883bcfa9069966e49f3c5683979cb8bc4b8faab93f9939aa426f7366bd9eb74f3f0871950fce891323315f4c8cd9e0dbb60b43a93ce8a70982f5f1c27b3a19a1ea70584caf5b61580f14f664ecbc0c96bf327a63446124f3a87a580d9860deeafbc241952ae34591313d0f4ca5274339b0e621b7d0671e322b09a0f2a46c7b02b757cab54b91ac20b2be9676d27bcc0c95f72cd2741e6105cc9292203cd40868d9781c6113559220869c24886607d8b530a3674354b12ea355c6a10d564fcea6fb64e858251c0fcbe7dd9a091f7a1e35bac724e4ea4f7980f2f39795721d373243d79ac8275a15a0ec74ccea393612a3d5a993aba1f4d80f25a1efe26dd1ce64a755c29c667deb30b587a768b9))))
(br 124
(pk 8 31 0x15f5793a0cc4a6d9e6301e58a1f74970a5d3b2e826be89378e352c9069723aa51a1f502fdedab0e19ce92f0f18b3d45929b124b0525f76684fa0f0564c24648e7f55a7a1349c63a6aaf9d26cdb78de0249c6faa57ae325829668b9027a87ddb12e261e9d21f36a22c6bc13ba72cf059ed1a940f496e91b440789da33417c82415e45e1373e13195c2b36aba4b68fc9bff8fe4a9a5937dc4e4147cffc9c9b7b5ea7e0e15515d1c9c6c66b714a23ffcde20f8d8eea8fd38570bc96dff0393b455e8d37cd2c873064edd7cc8387928f8949b8337bb60fcd27855ed944a727b99)
(br 109
(pk 8 29 0x3f4c6d52cb1e89af0f5591c0ead54a0c87cd25f7604fde1d0b219a33f38c2b12783649adfc2a5fcc9634d18b8d298e15b573375155a1fe205e79bc2f27c87b3e8a7e6489a0f268c8b753de5ab93a9b74a22f328917416e95ba8a94b61f47b02ad0bcde5d13ff02eff8e756edb5e7cde0fcfcfd9a5c3b20b03efe36925830525cd89432755abbf927d72a8f050ab7bdd6ef212f6327069f604837f559fa979ec965b7143eeb3c97b593fb732937b60bc2c675067fa241a7e8f2d9532bf58c48ae85c598b03a8abe179649b1f5d93b75c64a7b99274bb365df08df2733f5467a6dd09ab3c2b243d2937e40b35ec8245e4d8c78b838d)
(br 103
(pk 8 24 0x2b58f0782b09916b72d826c72768977c20726c0efed393aa664be9449e32590365da758d0f2898aab807a1eca0c93c87aca68ffe15c26b16e173d1ce4e94bb1facc8d3b73f43cd65d8332829c92d5f6cb3c4b34b213d364e03bf54c9d75123e065351acafd76e7d9e30e48c3ae3bc333a4783ec9f85193fa9db313e336ed5a229eae5d8bc24064af457a45acdaac7398380e2ec1d4cec070ff498e0747f7166d571aa68a9f6bbcdd5a077528beef618d29c89e3e3a960c15a714eedeed74d2ee4e29dd8936b157d9e23c3c653fa1e72bb56ba462b32d94e1f359ec1cf71794513ff)
(br 97
(br 135
(pk 8 20 0x9ae4c21ad5cfa6d0f678ab1f8d13e3e879525c21a6c553cf888d97e33e93676e698de105d5c05ab06d9408657e34364886619328a44684c7dc95fcf0523eb36c5ef3a149be6f471aba4e0ac98fbf4e5fc3fe9c9dea7d4bef6036ca2a8d23c65afaed332391e1eaed8b23957124ee54515f2bc67b31cf9a7b718f3e0c3c22b5f8f11b3bc63c33afbc32a7e3dc91f9e154a7ffa8df7f099f5cc57dfaedbdcfbc9d72bb1ce2e7cbb651cc3c9d25e6be67392394df7f33fa98b0cdb82d1)
(br 143
(pk 8 25 0x3d3a86cd89960c63199d73c637d20ccb2b33dac41b2ac47847c167b605c4e511fd58ce66cea8b05f35eae0f9ef4e0a58ca697a1eeda0c58acb49b3d29ec633571d0b62ee22199f44198f8e69d6b3ab78cf5931c9c14e41cff94ebecc265fd18497f850f0beb3d702dd44dadbf58cb231eaecf275ac1f7293ab11cbc4ea63c09c43f064fb93ab4e2aa2736796263165bc963c55a5e3e6571d735c2e2c47f3afd6b8d6398d756b8f81c59736f89f8f05b89166fb4e6305f573781fc9bd8e792679eebe3da3ce645ba98cfbd8b69c6a6ffd05cd8a56e26b22da73da5511ff9f12e3dab85f22ce7ae258d97)
(pk 9 26 0x19451f75dacd3d7fd33749465d325937df443a9a26d707678fa4a4f4b1099953b7619268d631a523be8053a83558c72e6442ee3af8b21799935708a8055666e644d69d1ae6f3e7c37cec3d395456aa0cb24711d15d1ee37ba589d9f2d8fb442c3acd839653a65557188d432af9631a1ac219d6edf44bdf496697736678592e07aae128386556832ca6d35943b4b46b278936534c8a46a17c321af36ee89629d2c82c14c68367e2c538caf70b964941c9fc5b3e1e1f4f0a9a5c3e8d62dee0b4cb273c6387a8aafbd83dcf83b91763f2e19b567d3d557086650c2bce6b5771a678b0c81f35cda4f0f3fee50033e10ccba725c5b9b8d2390f0631b8b2dba41c55bf52703b5b3dc99e51454ec3ef65da5c6a3db94ef84c593e137fc3231159a5db92c429472da3d0f0059127dec7b0ff84e51ec1ebe51d719f358b6ab4e655dd272a6667956b9d5ec7deb17199e32c981cc869f3d9cac38c44f4707dca3d64519ad3baba43283c8eb72db5c0e999edf42695e5cc8b544dcd1f4692fc64d9d96c5b8f326f6d7c96f)))
(pk 5 12 0x28b247dfae9e64a0728ac8264e5164b169981d36e99d28db91c5be2c5ed5))))))
(br 167
(br 97
(br 110
(pk 9 33 0x1ef1e0b0f96c76195f834c61b1ed8c70f9767b4e133def7120b2ca0c979a4103807cf4133657ea96260f93dc5427699f9e7c8f0a3df68ed9d09969927de42283676d67ce8e6a64143c141ae40d12aeb20757d9daac39629a43d0fe8ebe487eba69c81d329b676b05d82426b6507798b5aa10c44b6abc9d5388b9f2d8e77e61fd88861f93a2626d0937f4ec1de700f12ca18fb84287f962a6f4d67a6daeaf6b0c7aa30773ec9995e2a660ace0b61c1fd54e94d3246cb04b92cbdc336e0f99dac634783e3b5c2637eb657e172354c1f6f099a4fb588f9b832e6acc8d6f74635b3a50c3db26b384d22654bd0f3935cedd8e6d501d09e28f42a5a88b591cf8c8d1f21fd98b30ce09b44c7847fba1c2a9d0f8591eb37ea5f6a8ae61c2dbe039cc4cb60a1ecefc47fe842d58d25e1d7eaf09bc5f28326703ddb3583415342adf4eb280f47c94c71f76093c8c82fa89581d355e32999caed871184cb37e28b7e408b52fc5f358243ef1753b0e099a7295a8c4737ef26b1f0b52fc4d98543e9b1e5b9f7f)
(br 120
(pk 9 31 0xf98c8ec87e31879bec865b7508ff44d7e8f150ab81bb5054fd4632bf539409450db90c63f21f3a367b6637eb4f4bcd617d3d33d9d2e43ca7128323d7091aa62b756d50fcfbddb674f7c29e613d6267ac8686b1b1014f435b2a4c5b2c8cde3dd57ed54a78a713035c826741201337039499cfb119e486fbd7f7d8fd5380953b19ae1e97ba8fa0e4a785d273903e7c727ce1e3f51f3eaf750c9158ab261a13effca11f2700afd450992c570b84b6494766abc31f97e7d539db5b395d53b3e436627c9f5f90be73a6aaae03d0fdccca4e9cbddd4252e5b0f570a6416436e1514ecdce55eea591c98862a6f713681ff6db2938c4e52b25e7da2e1b36bbab550f069c543f7196df329d1f906fd6d57b5455f347e7eb9c7856648db5329aa2fd4e97009bfc283253c6ae73184cb68fb333ac4ca097ba1e1a3ea5c267407da21fb22e00b9194e407a7a53b5cf83ef137cc5a9f3d6a3e1e9af2e733bdc69937c546bebe5bb)
(br 180
(br 102
(pk 6 18 0x13e2724524a413dc362a1ddb0508712ce9340f277d8be6649fd4c127d14cd80781d72392c4450f)
(br 230
(pk 8 27 0x3333bbca9e99a7477a8af7af255dafdb208660f32430baad59d1a1261f07230ab50d28b5f1e06b633e325de3d082019f7b93e218c5e5b43d674bfaa068ef9f69c2c01f3bbc49950e27b3eda8362a1cef189e5ef40b68263656578aa1e312cb55ee7d4bfe83d11d024db785aa4305a89f778a0f724d3cbe69c9335592626ab8c3ef15b10030f21f92cf33bf87a466fd72bfb4da3e95077de233627bd2b7eb5c0fb7ba5ca28901c443d01fc50502e9efcfd25606d8ddb1024be633ec1325e2b6881362336118d7e0737854270413d2bbc9d2345f3bcb525d3a164e9ef038884087b3612e0a5fd51c8491fb89ac3b5cc9e86669db43d60a5dee9dd5131fdeeda974b)
(pk 9 27 0x2430b59d0c8648aad40e8b55570d21f6234438669a55a85f2932089da2b55b59e8d16bdb01a0fb4198d1a110ccde0879d7ecf7e60cc82ed836bed0f019f13a0dbf521866267e950e0cd84098cd921fe342188e9c516a24cd88a876da051e635731db4efcc3304868128c0419b9118f4f0a772431325ded56d678abf9db06889cf385453c6a77a1f89339a74de75632abcd6757cf908fe0e6a8080e03c6c3c4dbfa1e112c94393ee49d6730ed0f46ab9ba89948da9db1218ce7c0ea1e8d3c2af81e1efcc2f98e93e5201e9127436fd1db83f01ef16dd55c7de87d984614e8ec5344fd8826991fc5d1e0d1523531f5b4432e50dfa30a57325d4d9d2c3987ebef10c4e8105331a04e61ec68e65a91bb506b2413198121e77de1116a17d0f64867fbf3035ee9609dba2b20fc0784392ee68d1f34a2a8d3621339eaa3ec419d2761e1139047692b4239a2b0b)))
(br 70
(pk 8 24 0x533e42c910fdf7e74fbf4cf9d0b987bf358987a09e483bda9f4cb25fa1761478f99f041f7f1fc2a9f9a42c904cfe3d61c9a957e4f92df51f2e23f70e3b3ec9293d691284b6ae837f797bc792e767bb90ba648c61dace47f0f3112d2e25fb909fc8c348f210892b6a1f13a3e267287e46878621a16010c29d1327e561d85599677093efe1e8e508b3134e87b9dee757b82792e31490956b48351e247ed992b03ec409bd373e2562e4a27b3cc60b37d827d4793a24a83d5b0b68f9b7e113049a24024b5fc189b3bb40be7071bf320f4ca7dfa30b28d9f234144a5c0e47ed26a5fba9c648f826246b017cd0f1cdd93f9c618f365)
(br 115
(pk 6 15 0x6770964de99058c6fb2083393bb67201c9dedcf415373908e54c0cd3b3e17ce4e290b43adc5acbd0f)
(br 98
(pk 6 21 0x46844a62a298fbef319f496ce8f23406899f67d3c22f2991fc2cc971476b739235dbde7a4fc9c19cbd0f)
(br 230
(pk 8 25 0x244a5a71fcde7f9f48e4b0e074ac0727c52070f4e69137eec97d508987099b27d6cd54bfcc287bf13e07ccc4e15fcf89656af2cc787ecb87e7ebe468345f26672a5811b6971f0b27dc8e29be25c940784869844a37e3c25f3393f8f3eefbcb6243170494d5707c1cd0f0ecf990d2c6f9cb7e7ccd6bf2c857549677a3e660912a7f12697c8b514a2df83e833e09ce50f4385abbcbf4b16e67664fafc2cc4010a61fa1e97d874d2d849cafc2a110b87f52f92d7ec3a365e7a072d857dd9c9ea506d07e10e4dc3a0987cf89a64311f3129eb3a6de534b66137cf9de7d6aa3)
(pk 9 25 0x171dcf5334cb3b3ce49f3e8aa4e249f4a5b3dc2476066fdafb4f25dfd9c97bb9e896143b534c82c7cca12893fb5518298751fe4a1e094bda78e67d2e30fe8241521c909b300985320b0133fe127e5d1a0b212cd7eab83ecacf2988d09393bc3b4b09a6416cffa784c9974cb3e096494a64fb2c3a1f39707cafcbd57fd41fa7a5307e86658f312848548f4a596a91f7e0127c494eab854261d23f3c965576521f727e1e2591fe485448a5e1d2508713c61120edc283f08ada429e8fc1257e5cde5979674be7be78c88092f3cdaa1193936123b6b9ef3e965b5198252e827e9e1419e92ef76b01dee93b261f3e64bbc12e434c178a1cb3c0277bc521f0a34a2e7127d6aa303e5413829f3903bc9675e0b84cd819cfcd2cfe64bbbc654699825cd5fb570cdab2e4a2aa1a1e65392566fb8d7e4a6512f31e3efce597f31))))))))
(br 87
(br 120
(pk 9 26 0x36fc231ea8191791863b51e5b092ba438a1c13dc82f87b58f2f73908abd3e620257a86721a6a940bf4e6b323752b815acafd6e0d45615d3eceb0fc179187cb2843efda87805661f392cdf4f2d917abea4b850f01e830894c94f479b21b287687bb61f09c588792d7cb98cd5e12335b5cd70d832c9bdd1fa87db0372712e332f305ee1a21fbbc9e7be2c8b37c00cf84efc9f2cafff784f60fe887f4362dcc016d27da1fd99822401eb3a1b05f477ada9c7786497d93089b6a5cd3e5332ce8f207a86ceb697e8a76b3902b00cfc36afbd834083a1b61e07c9c4a0ace65e7eb04e494f49db54cfd29a5e76e7c94f10293a931fb5e0bf435e61a7eb6a3d836659a3cd0fca722dee6d97afc021253734e80e80f76ca6f74eb2fcc1f2500bdc6f95266d3c78df7bbbcbf466d7950c8b358cb7efd7328100f5305b4f712659d3f55ef75b0df5ea1868faf2da17b384abc952e7901b3bb)
(br 110
(pk 7 18 0x212be5c28dec66df20bc041ff733a530ed03d5fdb038b142d6ab85faf334ca12137682f6def3a2c87dfc17b91e7dd76af29d3434af6b25d5f4dbc9fddb0bc24e59c0daf0380d9a029904a512b3b2a0801eedcba66d6a97ed05ffa7f53)
(br 180
(pk 8 23 0xac050ac1d0cc4b8ce74ca0cd288f9f4102b17c412862fb957790d27c31cfa5c5ac1f92dfbdb3c56a99496d723f7015de6c5e5424da5c94a18569af2da059d531e7dc879ee1b359c84823666c5e7bb2982fa1f7a9ed0b21a4a06fb9f5822088729b69cc2620b08cc531065dfcc41999d28fb520cc29e7d1a8699c43309c89445b44d7343f4b866075a782a1e260b5f2893099b10864eb988705f0cd2c5925f357e720700a6d5e0d2352f0f368879f28619a983ffa60b2948cde10374378a9f259bd9300f0a4da093be4c6fd3904fdb9cf7af068b29b25b3809b45e76dfabf60bddf49b0ae0bf8de069361f5e9d25bdc43e7769efae3ef06e721ffb2ea723c653c7dd48b29c2191f8206b1cf9352943578987a1fd2f8a27e27ee60b289)
(br 70
(pk 8 23 0xf2f737a6c8cf0cd27496b759a7defb4026d1952a10cdd2b599d0431179fcda414e9cde282c953efd7ba3e5c63b6a9931fdc9454fbc94f35d0cfe6d9712182bb5cd1fce9b67c0fd9a7f219ee7f0565307f405db36266d009ad3697649b53a834d804c66b3f8ef971527e1b130967c3497f14311782ccb0f0c2ca8d64d0cdf13479bf4b86cd367961e9f7ba5c84979d76c9dda2740226f776d43253dfa8f3d691624efba0d5f0bd2e63f141a4112673e834da419d01e310bc02670a276698c3d1220b9026240ded36e74c82e8678a834bfe8fa47ed9b0b3b7c9924fed2c93b2e5b03fb9b57e9b37bc82c9df76746a7)
(pk 8 28 0x7d14c042f674f8a6c3b2abdb50a1b28908804ded70bc16ce72a91667cb39f81a8250e6c419727daa6f2cb4f6b535b26bed433f81b3faf312860bb43dff414a6611329c16ceda9b4baf30be0d2869482fbddb1b529e273fa1a3f087d3c4fd0f7ef5be9e2b52875ec9b5a500fcb70949c03e7cafc9d0261f3863b5392995e6d0557a7c1119819b09fc24d617d0fa18981319d9bef12bdaaf9fc24133e0764e3cc1840f137144a120cc135e0101e72739391e6f92d2eda93a7d849f17c9f0d89f129713efc290aa72bc35bfd0cfaca3790fc1067b4a4cfa725338a8741b30ace68a1989ffc8af25c150c3429ed10b694e66e24027d4bfbbb615853c1305ee1f039f41b01e159bc2f3065d43209f350c8277868a6a1b0833db2f21e116d06dee5305799d)))))
(br 102
(pk 8 30 0x1f793f864cfbc87aa198485d455fc4dc146729b1fc5c359075ff2fa210380970c3d293a275ff3b5c41720120e863fa7c34224ee4ae123ff62fd047822619610648dfa2a0578757cdf64d78fd06e0c839a60b584411af64ca1b4f479abdf37b17e884349ad770988fe0c5fee187891835f230086260a3a18d646240d729d76d5e2349f0f325c5f70253ef627337cdec9154ebdc4eecf73ea66a6792ee865dc3d709159cc166adb96e8c2695864f2836b849ef4357bf422625bce94f2c9f7faf751d9089ad77f12635ba6c0d4a15ca49a07a74416b088ffe483f1965987ed829e49e990ff839cf2025789a6201c179054ebabb647c3f37add1841bfd7d48bf09afbb0270485529b5dfb822a78b)
(br 92
(br 180
(pk 9 30 0x8781fad83f69db4fe2a568023dd64fa1f0d6d236767c2439fb73696ad696c454d6baa7d8972b8f4a90f30f9921cf8a9023b1da8b76d47628f33de29f90c251f1d9f48707f9257bdc96179187a01486d7396d5a74f3210ae17b3ac907e95433e869881067dd5431514f0d87e6b56493b3f43f05697bf40e8a41e643ec29da8384243a1853cb27d5790fb60b6f94c9362070c7d8d8cacbecf9c3c4c9d61149862bd611daa5a7126a1a56461d8a744c5aadb390f592e635dcc738f345636af6bce57e0757cda1413934be57c1f12820107a410980529824f0292929eed82b579b674447dffa20cd9db7d0c2fe4bc82bf06d9339b82b293099d02b9b13c26aae5f857ecd1fc8cfa4a20b90d18df35e824cae9c3e1ebf487f2b27c4c6220b06ab821bc2d3af5537e60bfc3cc1a1894019b05df47d6f36a599308e70bc4eed47aa60b69365c4a024bf8a4f8927d193ae4db7a4bf7539ee97069f38f32553)
(br 200
(pk 8 23 0x827852b048d3e84a7d51d5fe3e0fba1e728346bcad726f51cb1ff3410bd0583337564cd70d105831a4d20a3d363b752873eb5b3a7e4fe8661126487d099c0217d49825789268b9bc9afa8c0fa5d51ee1ab223dab9185e286af53cd13d069b6bb3bca42ea24129453ccc0e597f1af5eea03d798ec53f1becc76c123529059cfe610b94cfb2e2368642597ba69430a72b66913eafb1bd841fc7d4eb34d3ebd89642b27c11b6d32ad751d839ee7b89cd87f1f0a7a1985ef3d71a3c8cec49eed453cbd0f643da79590c5fe081f66f208edd455aa0e7e6408f8a400fb85cfb92b3040c3cf9d7cfb2f3e64b081f216abca15ba9cd2e687c96432cbf93dda7ba38f3)
(pk 8 28 0x1822c95f2fb4b614f2757a6c0e8369f949bcad6adae453bf8c28d3a15f71e50efa8ee3fb34adf34fab4b2f7da5c2e4fe46c902ce8fbd21853c7dee60510e59e4cb3fd07d67a78fbf6a13f1ed567057cc8bda7f049cfc3f2be4f5e84c9f5787a113eabebd09829c89edf39a862453e5b62787e35fa9b2564cbd0d0ba5fc91932f7e3f983355ea1892bd5a0f8ac7afe5604cfafd18549f1f27f24227d5b28650c2603eaa644b3bb4db3605128f25d3b8ed3caf09e3e134d7f30726fd36b92953cf45382bf2533102bf3ea681d5f4697a87e8fda137ea9e7de550d2b7bcf47642456b7d693dc4a9b09233fa9e1e41)))
(pk 9 29 0xcb649caccd65917a9a8f62d1b8ce472b2211110cfd92b3f21535dd8e5323e213672d709bc159293c3cd731f27dc38e98c640eaf8aa1efe286b34182a6e6bb6bcd96237d4f908ed9d8b6c8907c5e60b4db84c8a6617b1c8c96bd673183e324deca4efe49e3499112f4df76cc68f08a0fe64d9e605c7f54f0e58fe2a2947ab51a25b2e7c22c3ac82535acd9769f7af07c54b24576abbd7e4c8f8438a7193b4b5f16bb256b3d3b4e59eed5ed8ad0cb25661f778982f6bac83214df5e6ba59846a3b3e94e5cc929c4b1e81f60a5b4ffdc47e13dd671a2975193ee849a42223ef231921eb20c9df924e8f23af3160d6f34e42ea3e2c91c189aeda9d70bf9eed3a0dd43e46fa62ca8538ca3570acc1a6f90abc3d56adcb62950c1422c91d87c1972479cd565cc91a1115756b550c04ecdcb8cc61967059a09fb126a0f1657cf30c58b424d4191a1a6b06cc62782c3c43db658923c4658fb8ec55329382abe83298430584b088f78b0f65aec760b4f9bc0a3bce6af8e4dea43d096257d7d324d674b97c1)))))
(br 172
(br 97
(br 135
(pk 8 23 0x139f7b8434ac5abca83d066fa6619bf1493e5f84cbfcb7bc220a11dfa388f3867c26f32cca8f69ed5d9cc391d90d21d9695a3754210b9bb7b441f1e233b211bf0432e975ab3d9b49f237fdd4f62bb6a3cdf308a487c23e5d91e1e27cca59e59298dcd2709893aae7d1c14f9aac76322386ba4f7c4bf0f9bd66734d32dff4799e266fb858718c152747e9c57f4f1a4fa3976478783ed39bc577b2197)
(br 151
(pk 8 31 0x33cda9ac59ca1e8cb3af9f13ef62c8e7bdd20db2747aa1bc2428c259d919f7b0e293de1e9b71672c78e444c1f2193fec6e609bca9f74a66198641ab3118f4b79c4792cc66567730ca7de291d5e99baac976dac5a68f84d733b299b51be87d463963dd43fae369ab387a8f2ca0c8dae87bd8e2e639b3ea9ca2bbca1ecf2dbc272428f0fa35d55f363991808020fe58b89f187ffb4da8f7cc1a9b0fc50e3dbc2573b75e0ff498bd733cd93f0f1ef6be583f76471aa761e96272bb0ed65a73de9aaf071cad83e8dd44dda8f4191b969b0fabdff6bf10ed8cd726e7c13fe0217a2857121e9c029d4d126da4566d97ce32b0a68a6134ee667f949a6d7bb320c5dd215dc70e4bef2a7cf78f6322bb69f5351c174bedacf51450f7625864c61767da197)
(br 163
(pk 8 26 0x33ffe6ab2dd519f78657091c9a940ac3b4c9d99b5ec64ca69e96c45e797c534a0d0f9be6d7fe7bdae46610c88d1dd5f42b9f4a4cf5e59a8eba8a5f33de476ba1e46af6c9ed343e592517297cc1a6348757a69ef4e92b4e4743c9f592d8f7e5bdc023917181da1f32c5eec9f464cc2fd4da4a9ad7e20085cfa334520fe90a47de2591ef55d441f6641e94bbcb2c8ae4ef136b08350f329dabcdacfd235738b9d476323967c58d57d0199)
(pk 9 36 0x36829f7834c2fb2ec5ba44f07d298c4a6abcbd5667bd2b22ce57b468fa59d711d2d9e50282cf78aec3c0fe3c7df141671e4a4db84dfda1e9ecda163f4536cd830ed62d666d9d317aecb0881694b63f3215f6ab8ed4d59ba497e3ccacb5d8fb6a710b07e7c77a70a7b7c934bbead5daf7e27dd27114f522b61d327b6d7d59b17332efdc05cb92d9684cb3acbe08175e010b83694a647cedff0111f3b3d9be655f6c9bf4e5c582dd276c6437f6cf87a5b25f24349cb6e9598ef4ebf0693efa5db6a866555dc2010be718b1f103f1f4e83ed5d274e89ece9a6a4cbeae1da6367a6d5e017b85dc9359cc24d8f0f5ae016085ce432e602c7fdeccdde58bcf4d97ce55f3988ebdc64d21cba8a9f5d8ae174ca384be2c7c1f72b852723c3c6d55a68ece574909cb0e39cdabf8b39b754021df90f46a8edcd3a9584dd29f7501d99659f5c7044cf57b0f98701a477d07dcbaa729a42ea97c155e0162c777e609e59f2fa6fb8e6ea3b674d61d3315d2fabc02e97b87da7a285c42cfae369e1f7f29d715785cc1013297e9d7d32db664c1396dab2671a7bd14ffe71ef2f8fdda3))))
(br 87
(br 153
(pk 7 28 0xce17895f58b04d9c9a25ac8f9c7fe4cf4e7bb34a6a0ad2f43cc2a193ed21d0fcce2189579f86b8113d79816755f4d043af070676a25be9b5464d91ba8bc461f0bda4b809940ee86ce3ebb0691cda8db511cfa167205cd2660d3fe8fa99371234bc1a733f3a83227ae65c1)
(br 125
(pk 7 23 0x1064dd71edbd2f8ec6af370b3ee6f598bd3a7d7502e2d22d96a8d4e33a7d164c3e2d3af08afd47b27817a79b79f6691a3bce1ab224bfee71ab165be1da75a78f12ff13d8fed02f71afbf15f0fc99811be1e1a1d964c6a3a23a1ab8aad378ae4aff99625359c7dd38b31a63e4c9a1a1db5f881ae2db1f820334b0e2c1f9d27da1dd991a161f4db06aa7b2d935f92a1)
(pk 9 31 0x238a6354a59475998c33ce65258975d9309707890e8d6741961069b5e50ac3547cd823edc12c92d3a6306847dce4ceda71d0456593069ff93a1d39418c7369d258a782e2351ef2c95f433e5e090b8987f4f7136328e2ced17819a18099db668c29f8d7164cc6d714324725593964c1638a2f32c7a90e0d266dbee8f30407c8484bb4ce326d318bd1e1af84ed8667e3280a6c3b127eb936f136fb867dbff939fa12072cbe807f738a4aed836b3670914e5e328b5308c8e26b27a18a6f71acd7343c32be9431a89210d4261eab4e82484026442243c9fae7ba8613db24f34420bdf54c9d0060c6317a4e658354d57e4398914927f7795c532cf0897504a30887c647cc8e25aa192987cb29d216bb8b2cfa9423cb2d90a685f9c50c5e12ceea9d41cd832f7054d09c5df98b5f865ee4fb43f3280413121f674daf)))
(br 92
(pk 9 27 0xfcc98c2f258041426729382fc73e99441f334313c979b25d092f7e3e8c3b53cd36974a6d0bfdc4b8f91b1cdef6578936abc48787e78b1e6617bb997e526d486a197fe5368455e9aa1b905bb8490e1f9847607996876d5d24c99eabb89edee39cb940a4369e261f305daa1abc26a04e60f14f3dd55d2f10e10bef0e973b6f6b4f0a7a5f3a7cc9d7309908e732f7473d3a48791b88999d1e7f347da5693915eb495eda9737dd2ad1d896d667bc83f8b4f06994da8483e741cd649fb3aae479a53dec429e3b1308353a97cf45fc1ee59c8117988a5c024a6325a6c2f25e6bdddb069cb890a98830bd2fa6a8bc54088497391a7227a73f99220b6b9ae725aa6c1415927af1ce5f67b483d21815a0c079625b03baa5f7b1676d9f15e1a8c4c8570f2bfdc4bb6d9a3cc8d1f6daba50fc3932725260934176b5cb873afb7e919c9d61e65131af274ba7c22652666b0846f74cf041bddb4d5690fcf69842b6433df0ea7ff1293e070853e5c408a68792650f3b6824e5ce5524ddb3a2993a49e4300daf4879fda95a6c4a77e392bc37fe0a7cc82f4c8fbd659d00fcbed4dfa3b1711319)
(pk 8 27 0x7d0976daa9d733eb1c739613e8a99c114362f07380dc13d81db8465bed491e63e09f073e639ca985262e0d7094d32d53d9f5361965fe99c1c19673537382c9a8aeda7c4f4dbaa640ebf5488873433b6a6d7307389e074c8089d76daa8d398a7c43ea29dba18439d70bab1c24440767c0127e0a649afa7b4dfccc14ad3ad508a6d96c39ece51cd16ea1f07c26fc3b2b88f522903a8a41bef90487d3aa294d9dc4f6cb172fc35ce0ac9e78b47baa74123ee29929dd899c7316de60f9673d84d790699878727d53f7))))
(br 111
(pk 0 0 0x0)
(br 119
(pk 8 40 0xbf058332e869b64c2418cd6c253253ffe6b4bef9929e8fcb2cfb4f8edda5a7794160ea66edb24329401eeda5f62bb3fec8b026f4e87aa193a50e6f2c6b1f6b846c0bb48eefc3d6ae24e2597fc2596658a7b69d64c321a0b742a070cbd8e27872c21dd67d9409da6d3a294bea187dabb5c16173d9967b14b88c55f76c142e1f2a23c979b8a64b76daed5c52f20a0b502c90bdfb04256c0718fcd48c14fe59cde537fa57d82f31a11d366b25b5d3b743329cd)
(br 153
(pk 6 24 0xd725c4dbc7754b78574a7157fc660b4d98712e75e112d52b2cf0c42cbac5ffc7cef6d41bdad9316ca59e5ab63c2e752367a6d5a1e94e117fc32d38bc0207)
(br 177
(br 97
(br 135
(br 91
(pk 7 20 0x30f1f987ffb937cdebf395d5db308c3b40d9d1eff76af3e5d8a594654fd79833cc32fb8646a875457507f1694c5b88fe626daf1493f663dede4ef54f334e95cc7867ca8b3d5ccf97c14522abb395ab522b9703406e5f6ae466aafbb69382b6a5e654ad465d736950cdb2afab)
(pk 9 24 0xe24b953fa660f45deaf3ee3d437c3ea1c6abc73ee2aeabfd38335580518d3bf98594ea974a18c6bb6837fcc10d32cf8a706bbc733d27d842f81a6a18a5f08ca12653cfa8164ba49fbf9d3fe7f5f99574cd474e51a3b2907de29dfe7caaec20d4f30c71b2e3fbbcc48d874733d286948d5d8869d3573f94f690c4eaf9b4e97e7dc576c583f564f9287c2ebb6c82cb822cbae62c1b25f00518e515ff8ef291ca2a29bf2fdef0a7b4817c5d072e2337c68f7d79d3a7983ab957ef3e1ef0d3f845abb16974a3ff0fc6262e347f735d96b7083eea354e95fc5ec95b5c0d18c4b7e218ecbf55a82f1a4adc9bc1e73e67e4ca2bd856bc2d4f7ee3dffecc7b4fabc2a59d59ff66e90e313dede4efb85a8525da7925712745579c2874325ab90b587a5d5439edb4c5a3119542598a061f2e170eb9947662bb0d0473d8b25c5f287ad48463e260a31c74f9f85c82b9ca7d2fafc548f057650207acfd888c86799d2d9ab3c9ca5dc53cca7608fdc5acd08852ea36c90c557ef77de6a06ae5d6ccc9f15dafc22f099456746f57edcb))
(br 181
(pk 6 25 0x2875144bb327fa88e8641452e34e8a83f772ed5792c99533316d546724ffb805e28455ecb)
(br 113
(pk 5 10 0xb3cb2a7bc22c9259ed36c5e0a5f71995757c229b3df94d)
(br 115
(pk 8 23 0x1811f1ff0b5f103f6162ce6e9753fb2daeb262ebcd58d6b9091843abccfafb7b2da786a590a8792b7de5985f843f82a5f75594cd967deb337da702cac16cdcf0ec8cdd5ec59059e359d029cfb92c9d4a0f8dec59be972350b6462b3167db0b3168325850b530bfffc19cac19a430d54c1b13e6a2a1c96b69079922526ed86631d06d21ce896198d91cac26f8362a3e6f5f6350eecffeaf2cc2cc5e79218df3b2f20ff710cdcd61f98cdb299ac5683f186fb24357b3c628753a259a94de414310db4f277dd0f13e0dfffd89679727)
(pk 9 27 0x6be5bdd3a7369d2fa56bb2983ffae28c632505b3c7fd2c0fc90dfce2d3a0c972e65bfee4d386be47f4ac94b96676cf119972c1fd72986f47f838b72b582bc2cf59a5d36ffe4ad3f50e4bb7dc6f78d1fc8de12a717b88ffe5911e5a5ccb23397bfe8e5be7e93c7f37e78952fae3f957187c7a3f41496d525f0f8fe3d4a97c1119565b5dc6f73959b8946360964de2da33f6cdc7fe4b8cb5c46b3cb4ef518c66e637e94c2539ffbfbdc7cdca7bccda723f3b3ccbe83550e0f72c0a32d512f10c5bd18de552f825967a10a9be315a8714ba876ae66ee307c2c1f4ef5514f79aba72117091c5b5c3335b54c89d5ff2ca56d5cde721f7f1fff5ef5f3892e27c337ecb88d2c6989923ee21962d4742e486d5a98263a72150c8dd4b61606ed41f25dc662faa865b310376a0b234b129cc52a2b253a6f887a86594c58867fdc8c753ade2af79a679642faf3559f7a743e725167d0fd9267cdaf1cb25e4440cdcc47da74e8a495f1cb8aec93565f514b2cb088c6d8fa557dc53339485d4e5eef2f626cbb2497c098cb6af8c6d95578baed333948476f72339799b)))))
(br 196
(pk 0 0 0x0)
(br 109
(pk 8 26 0x1512319f97124092f52bb3931f2411e9502999cc8c0af68c1c77de25f1ecd8b0660cb6cb96d0eb173a36b9ac883c92cbc5143bfed3a66a9395d9185d8b65df82443f04b32e1943a7b4684596c5fe98b38ed096f03d19a6b68442e6f128632706bf42ed39bebf5d84954692c7c6d979b00ae4e7fe5c660ce38cb7e1971c24dee62ce5a1d3ef62f3de4594b84bfe0b259bc222f)
(br 135
(pk 9 28 0x637e42567f05e5e543656bb98459241f76879e4042f286e55606d8665ff9412376c189f10d434d9c9293cc115215e63562d565fb9bca6ff4c1714d973046325650085e976d18e3757083069aab151840119b25289e9b20f5ccdc2f2ffcbdc2bb473fa0ce34edcbaad45990f977ba86727319aa8762c9390543793fe1b29d0ebf53d62d2ed3df85f3c26a8db849a21e9a63086bf49c23824a4617b69c828959466f2153562f6434e32fd067041998c1a7a18c68c641970b5d0e4e9a93f2701dc5cfc399e675e143d35562a64de5aba500acd761797ee60c4fe0cbb88626ae94c29d93827dfb8fb8ca21190be7377bbf53d1a99bacca713e8650c9b6576e7d94309434c69aab469ae14ca7211dfd0c834bb99367a49db52f798cc15732ba52eb34135cca259a879c90682a18632743a2467a17c36390520b4f2308aacca6d4bb2309a92e4be0a4e72c990fbf64ce831ba75c669382a86874c88446aab0bff4fdc58a77ffdcadf37a3b6942f397e9e1a1bdc22f2da1970422daf2f77e94eb33ef3374eb9a69ae4f35e5d931ce34ed9ab179e76d77967b)
(pk 9 39 0x64bf86cb8cbcd57cab4b88bc202ce8c5ff59b660d33166864b25fdcff9ff5393ed0e23fb66c3dcee866dd725d64822f35efc66136862f0ca1d7fc6a7b65b16cf3fa0c3ffa046db0bc6a93b26b306b2d8b4ea1e417bbf59ebf721f32993a4b5949d31585953ffa6d92246a66e76a6c66cb62c3d7eb7849c534be6861531559b3ffe4ae8650c64e768cdee9e650e6687b260d4dafd2805e47fc969a3331b166d1c5954fc60d2f0361b342f979b1979ac48366edaf0a354343dfcfbd666b3ff2e31e4cdb3314c7dabafd29c5c9b7dc18894e32e326dff8cd764b8f935b519b6be6d4df73b64b06a18458bd7235c5457fd7eaf98ccdc9699a1d322352308b169bfa7b90615c9c29ed4b92f0f392d90422fd064cb349b0e8d527cf0469415e5188646a9f99143d9367a5cd6593fec6fe0f64ec911cd59bddfac5afca943cb0640499f900e8e6d553c59fff22a2906d9e53acc62c999ba4edf8200a5cde2e1afff32a6afc4b8b20bcbf5e167e0804f61137a8617394db2deeda4f)))))
(pk 8 28 0xbf3fa74c6735eb1fc8a96496d70f797e24df0890966eaf5c43ea283e23bbae0f9fa24a81ff2cf5152ccbc708d97aea7823c892c8baa5341cccf7bc1b7f18fc9e4c62ab1066751b6431e7a984453e31af5724396e3418ffc52e3065904a1274537f4d1f2869be109a3212c9c10875c2e2c990555de71d0f2ab88dfc845c830154a532c1cf61f30d06d36fc4aacd6d5baf377eaa42edfd53d816a8a4326bba3d0ed096c7fe308825bdb2cb4e92cf6c703b5c3e539b))))))))))
(br 110
(br 137
(br 106
(br 172
(pk 9 28 0x94766d12762117afc0e6da29967b343c1dcbea43df34d54a8c1de9ec9b6747383c9903a89267b81d5aeaa2da9f9662412e3a729f0e658c8a40903af4142fd3817d9a5e94a665cca3819a3827b07699daa91f07c9f8b6719f9c81d520bb35d70fb29a143cc3e9a0f07c930ca37a1c1ded22b06d9291d0e114a0f38a69e6d87aa90683b422051b6cab4327b0fb573c1fc133e9a1fe50ec30a7e3215a6a79973a7ba560a43a38da323e5584616567676d9fc96861da726a9c4b67f667cc69d1e7ea62961c0be69db4a76f04cf3a8f13a3d4d25b05f3090be7e01ea3fa4fd4dd6e619e99179dbce4f1d0a4cfc7522d56594fca5590e874dcab7527f7e67c16591624453d52214a5b12ea8f79d889b8ab9eea2535d25b2e5e7b053c7c4b5397eea95fcc0b47b6d9966f988eff4380bb485a687918346a97a56612daccec27b9f3cda575facd1e4a076582bb6bb3b40814479e4b2fc4ae932769b7955b3956525b6a81419d34a61c9bacdef445119717536eb81def3a23c133d446f9639de40eea724b231f3387c8e12c105e765bcb13)
(br 202
(br 52
(pk 8 23 0x5e24a6c221955b4d7764f7a2d5c2426c5e7613b45299718cbcfbf1b767a8c2f2905099e659b22f3b54baa659f8ac9fb4c1db5ac6afd548ec2d0b5af3c82bf76c2e2fc4d7a41548767be8a5ef71782f532b54665753603bdfc8041967e73392c326214f3de53672010c8c425ad4221da0887f4267ee71065e9955cfe685aa21928fbae80407cb76c61088bd329b3caee74a6733edc1)
(pk 9 25 0x617e88d85a2f6175bb65ee9a1f8430ed5a8e4f5a612fd639a0bc8dbcaf7131105a471792556d357ae81d36f3b211c49375c778ec8b7bbe61318b55d62f11e708d67e094e1ce6c829e8f9601f690465ee4febc2653a3d879e85c22b33bda62571bcb792939d1c4ec5eaf510baea7e079ad31af5dd4849246da34f3ac2354dcbc4727e308bc574c8ec9fa3b6cd23647b8447cb0771b979a71e3c5fd42d5aae712379f04121c58545e55272849a534ca3a6d384222f0d76933aa0d4ec5abca291884494f9783b97b59b2fdcb270b6bcabd973ac132f382453d6c74b8417cf552cb4c81d36f2ce114a358cb125f8bd7a5571c8bcd745520ccc953e5563d11e76d0d6da4acb123de458c7384fbd2ab83955e642d671a62532a9bf9c22bf34945e4ffac9c207274d625b65e8e91))
(br 167
(pk 7 23 0x16c4b5a439be87ba9d52aa4f77ea1676d21daad26e95acc090b25b59164a2178bee294c9d55a5a07b5a82f8d97e7614ef2bde42394dc64d9cb0d78737c768dba908f826fe559a135b2cf79e58d9b4298dab4df5f898d395e5e3abf6687d970fc97f78148ff76592bf7042d59bddb5961933b2ff67425ea058f14a36548f93fa059619157)
(pk 9 33 0x1f09e7119d94d33fa24c8acfd6ca9c0e13f43cc0fcf416ab83f3f10207e816782a6e0f949fb2f0ec0efdf56039de5a4cb684c785a07470ed08cffa7ef672311898bcfd97aea641796abc02f2da5e83cd26a810fc3f36804157492a94dbc935187fa92f8292dfef48701eadc626e8c3e8f137a052b0cbe71b358ab91e9967b304c0721fdfaa5155653936fd3239486157087714882dda04f3fece9322f887049406b9a4f6bdf896d31d12ccb6536f219bcd75bf4fd9e6616a8445e168f92c1f0a5695a3e0a04a46fc9adfce793ca959ee94cba16cd54b3891d933ed368f9bee28f29bbcdacf8209ba9ee85b26d8f0b68abd69d523137c257b96ab5337eaa5367781f88bd1684fdd5245bab8813cf9e6a66ce76a99c2d4af60a45f324cb38b42e3e26646f21f16b5556260a958a52f3cb66f157a8f6c95b329b04e703df86247820782788f5c0efd5d3af3a442d172cd2984224b1de15a1c2d97a573b87))))
(br 98
(pk 9 33 0x1445e80e6477c0a77444f88646a13cae072d7185abcdc6e21303d69387a99e842d47e77bb64dd18efaddd687a644c039fc6c13270d19f1449101acc2a7c19990b0c345cca26166e51264291b2d43c0ae75c278148e64ef4790a7daef67582a1f770d65fb4c616a1e6367b5994961733d2afcf7cb01d04cbba2fd07c848a5ee4619ad5ef74a5e60631afc20de734afefa6dd73f12f41612bf5de4af186d65a5e6f735a7ea97571afcbac3cb09faf9a65af2c2471aef325e160fdd77c477247ddf688dd78aed74dafcc631a5790bad84e15e6d74be36e5946d8da5e1448c3bd88464254743e5f97757237cbf45c23a109d48843335ae2e95d184fea4e5466facc9f9bebba10fa8ed11bcb3d29932374c8cd6bbb5d94259c2425b22ce5b7045f65b8fed7ef22c24da916c9b70eed885ed7732afc2e7)
(br 194
(pk 8 24 0x2480fcf30d82af25892412793ceebbefd4daa416a1ce5dea75cc8133f440921cf1f13e9e6bf12cc84d52a39e1f4daf41c10e78bcbef3a6dd7546b6bcd615d0592406ceb74f3051ac4d874d844ba0aef19d08f8ce3faa05216be0886ee2105a64cf07fdfda0bc1f57baf3c05f36641769b509af75e40a5d61124d76f3bf6aca2121f3d85d1e11720bd9c0e056724ed54885837e3a8cdd096b2d9d827b472ee7920e7b2c220d7236cbce4cbbb82d11099f443ee29fef9459cf7fa3bf3ce64018f9cd7ececb0bc2df72ee0a25fb573f)
(br 175
(pk 6 34 0x5a14a3b44cf10d7091b534fdee05eb36ddddf4f844966565905e582234aa912df814060e9957853c7cc48b89834e401b6b0b2c1a72a33669f3a5e428f)
(br 202
(br 66
(pk 8 21 0xaf6d3dcdf7908a644745afce5961275d79d6c61bee496f2839e3ce7394fb8dc4a6bd01ba81d24ebdaa23203578efa1d74f85242d507357dc1925a6deea94ca89d904a26a99f6a1f21491fa95f9619fae9bda6525a6788f39cc2bd4bcdf14bab88ecc624ae6733a326f6e085fa098de4494485327bf6b0536794b34c0d96d58f136a903a98775a99bca8f20bca7ca68d1e9b6aaacc64b4fbac8235cf27d56e4cf1235f692479719ad3a999ee4c65a3931cc89a2532f290e63a2394da37967975bf738bc17827ab8ddf3bc077521496c8d49941673af917)
(pk 8 31 0x7ff6bdc8d3e45ab4c376c7bed0389eed916ef4d92c066dc09a694178f5c57e65026690a09774ff589a8c948374435656b8cc8f7b680fc5ff6055aeaab14899d7aa2991d753290e99995a6eaa24a129b6abc9d9b704da4a23ba67905eeea1eaa48ba29912b473b04ddec16b17708909deed98d36a6d35d67b040692718ca820733fc8868882b108e23a1716a8cbbc5c1705e2be2f53491241de547abc030be899e643b61092e3cf745369f908406f28f47617c03cd5329a0bdd2b6adeeaf26d24e25fa34cb58a71ee417a8888118f6ee77556abe97a70984229b51dc1fd))
(pk 8 26 0x423d92425b39c8cd5338bd14038f125ff7b8bc5355a9c10a480ddf97cd613c4af9904b681da617125ec4d4ca3fba651f9bea75d2d91b5545249774e14ed7911bbc29c668cf9158f69b93ccd60b45eda073ad7f4427ffcdb327feac87fb9ff539a75b1d6ae1c69e36a2070c918526974edc492ca11a8aaf682c96f2634d9457eab12496adb974ba242f514a2ea329819a9a2ea2354d153211cdbf2a4a4535f84f11259eee0bc77aa6ab399d2fa3ef8eb17bcaeece135612518078bc178895ef70cd173fa262302d5187a61515d4ae67a28d22c22f751d71fd4fa6d2fc1))))))
(br 117
(br 98
(br 115
(br 210
(pk 8 25 0x8d840840b1d12d1ac20a4a79f7a7e23857d93f7379e9a4dccd97202e7887339acf44709da41c35833bd407e18adabae843abdaed2654391b31d39bb5ac3a39db480e7372d2931ccaf0a9130eef8ece69e3a87487d95a5407e9f2a67a725f6b113da4f4c039de19469aa7e5f7df4f9cd0e821dd4c9c96ea4da6b692445f43c2a13c9fe7962a3abaab2ad4324b46cd1466e390fc08a2d95f6e2c2f732266eba30de6596aeaf82b25b3cae27e8d9eb3ca4c5a6a4e1725d25e72eb3d0f13f4facbd2f5bc6d210e17da61cb4facc75ab82c9e4ccf4c20b77)
(pk 8 28 0x9e8c76688d9a30a59652e6f67a6d5e7beb97aeece0a3b4f5a6d1a6f1d7776b962f7d955891d34187195cecfd5ca959236164dcbd5e478432ca6495ac1a34eb087c55f0aee6ecf2372f1cdca8e75677e6c734f49e39a8a5fde685f1071b2451f82b30a814bd9ebb8512b83f61cef14acd40a7cab52c423850fb30b3d6ed6abba5e17c6c51b8fd8e93e3be8ebcc2f82dba3f699acfda7515d4cdd40e598fb55f35027f6048e69cae26e9e7c1f514cedc969b67025cb4d3697ddd9fd6779a66a0b2ccd8a5ebba6c296823cd14bbe7de99867499de9f54f31d236e42f8d416d3878eb28cd056d36aef75dce4073db886540b574fabc73777bc6cb31f07db134c6a47b74d9685f150e5269ebbfdb))
(br 109
(pk 7 22 0x9a54e3173945df8f5c9c381698e7c458cca6d06a9147020eed8252fba4cac9342c1f5d46da6653375684bf9da5db5d41aa4f64dad6040ec60fe47ef8a45771956a81cb6b71fc65527b47b78edd13fa6c280e5112f73d85a3ead76d1e337d70507d75bca3336638cd2bfdbc7)
(br 99
(pk 0 0 0x0)
(br 159
(pk 5 18 0x514ca1ed330922a24ad67e0f4dfed335771d52f6f37dc75719ca83947dfac21d06ed9de65)
(br 97
(pk 8 27 0x72ce09d30be353096263ab74f9699325993392b96238e9543a6375cf46abecf79cc22d28892bebb5bbdc966315a41f2dd4944c11b7626d0fa7a4c34dd6dea24d7226125ddf6ed8c25b03968c3ef9e1374e916ae9e98f89938309ebb23424de077151727b327811c758cc26b33ac5064aca09326327344917765bb0a62b3ef0be154713c9bc59e4d83604c6074fcbc569678d4cae2eda5f363a864df47a7c162ecf024decf7596dc569f03b99792c724f03d17d84a3a4c970cac5c4837291a27962c61ce7b58c6979ae6c6164d946f2d9935b8b40e72b7f3bf996b77ea340e247266f604ad20984e93699ada1d370f)
(pk 8 30 0x3be03872cf30d10deb1ce911264defa4689edaa9985cb6de9f3f81c9ae646e34bb9abe7e74d9576f3f18c15139a5b22cf6fd5dd564d5f79e679b713a8927e48aad771f9e80e4f13f236e20eb39e9a832294fa68c36e679707eadc55a439d18f19d64c6bd57dc5df3da3cdf23c570bacc0efd6fd0eed8ce478aa7c4cfcd8a6cea2b5e316ddb3a8fa7d6e75076719e3e8b1a80f771ac3ed391c5739e32de6cb44893f244b7dca27192c6a2c58cde256efd4f81ce39e7f5ddee278df36732f0339cf6d52dbbee266e27a3d2f37ce5152c5d5c6679b33d665))))))
(br 194
(br 58
(br 105
(pk 6 13 0x58813340e9baf389466a3d8eefebb5492179dbab04cb8a2db80fd5df63855d553451e0b8f8924f125ad2effa6071682cf63b63aa49217a6daa47f7)
(pk 9 27 0x8d6ae04f7ee87beac749126bee25bb383a3c5d072d16e0e8f0d5be4f25ec27e9258626fbe49f73be75e701e0b4798667ba55b7987699f5c67ba3505fd6a9038b9453b77492ab4cd79ac5defbb6d94c9ac5f36add322ac39dfed81dd65daf3be2f9ec078b42955d2f2e8dab1972eeac24563a62c5bc9f89e1785f3fad0617c5684b1eafb637b658ece832ee9e4cc9b0c733696b08c7eb37dc42f2d91ce20f32714bbfe2a17855bf5cad2ef4c8ec7f704c3b97b5974ebceab491bc90f45335e5d4b9cdee17b1d526b6724a7ffa359759eaceb4be666c2d144b44c2cddbaf8e5b30d47454dea2971f303dd54b1c0f25c5daa69bf9af060ee6e7835cf6d9b64c36cba0e694556df3f27d84a251ebed8976f5d031b84b59a3576fbe15759d777385aaa4c2ab5b6fde07359fdc55ead41e95aec76146f4d5d713fa3c14f0a4796db95e6f5dfd136d7ee3e059df7beb81c3ec7099ecc7c98e6764be6c8e3b7872d025b6e91cefbf89e2f9452e17c8e2d13c2e631a9852fd92ee5826d60981c2d1f639ecd614f1d851ed24ab7107dfc8eb6ef))
(br 82
(pk 8 25 0xdeb15e986d356f7dfc83975592407a7e75b3849ba915c22bfd6c624843a0c3f3f2ea580f2ee4cd49eb3eb8bafece61b571ffad8e17b90d4e7dca237eba6c07b26f70bd07b25584b3b5f2c7589bab585b01e8bfbab653612f74f355ddc7361c235feef7deec75e84a7e4b4cb576c85ebb979eb8be1dfbafef9a7998c87e73d533baeac767cfca6afb9ef2fdb1bc2f317efdd41d78921edfd9eeaec1f1dd126ea4099ed8e17bdd3f3572bb9afb2ef0121f132449ecbdd3ca2f857b6732ed572ae5e7ff5dee5df980fc55249390277476f2ba96c916b5dcce6f9fcd)
(br 74
(pk 8 27 0x17616e9a5eed07db81cbbc74d85e5bb786bfbc21c2e3a890bdae9b3792cef0bb892b9940dd88a335366f2c43e3503ceb5dbf79dec730cde1f6b02e24de35cf12ea8765d378384b1d1c3582b03a6eb01e1776dfc99a91744d2f3f82cd6a9e636935b6076430be359f1af2e23a5d1e17a6d8e0fd17b82643cd26d4a709fd3e6f13e7e30e38b9cbc16139a09cf81c315a6c3e7f5e610e17cc6259adc24d0d49e6acc829166fbb826b70fa881f5bcd972dc970a9eaee17d811a91c5521cec1adbaf48ebb8872dd38754bbdc2148ed1ede3c54c91c557a352dcb6682a5b3e45b88a5aae639b9cd777797532b75684c5a2934d1c3e971ab644bcd04f4e7aeda6daa079775e6ffb403957365aad3fadd8e6f49)
(pk 9 22 0xe69641a4483f0af7c284f3b06b6f361a8be5782adf6405efb89ed244bd2cdb061acdb5c4baf6586ba6cf3988701a854885b6e1a887366e1dacb0bec98f86a499f0b40e1f514e139b8438aadb6ba5fdc3b69c3d31abeef82abd03f6bb2634edb737bddc975dd348ef76a9259e9f318b570a6ce76d203fd51f874f83f361d9cc97770b5353673b7659c7261aec8c8abfae6df75c207805da16bfa69bccb03cd4d3b84b164c27fb9773f80f47b3d960a1764e0cc6a2e49a0c70edeaf22c4f6d30c523be272e2ac71f28e7d91fd140e13e629e40fe668d3a9d63cb4efde854c79d222474e638a254358fefb540e4714b99ec6d7177d07a5d222947e6f0f9d99cf9a5c9bb42e72afa4496ab4d9b45e0fd7925aa4d079928876f77111ecdc7c8e5a0ae5b9d7a0fbd933c70b66499f7c0777c3bf7730b43fa725c5a7f0fb3c1455c9a490f40eda7f379ec3e0ba1edc1f098352a1dd4b6619d8ffdf5c23147f3e177aacf396d052d9bc3e313fa45a777eb))))
(br 202
(br 66
(pk 9 31 0x2fb1fd37fa71c1a7a1660c2faaf266bec84896599a41b2906323afa664d6e652d0d324e6ccba898c51ef987a473aacbdced3c556fd05f7726ec8d4324d3e73253c712fee7616a8b1a6ce4c7ce0ed1ccf596aa6c61dd9a70996b0269fb9ee59b726dc8b23b0c98f88392b5dbdc8ece244fcad32d33e7769be338ebc3b338ca6d5ee30914add165129bf8c69a99267ab3916e338c493579d14cd5e7feff59566aa6e9c3512eee367b4a5fd601ee5655a2cf1be63ae6968077bb8dc6eed5391aabdde2efd7a6639cb657a99849fc9b445aab30306cef9b8ccfad6a8c89cbbd5e9128965c62d25a43f50c8b5464255aa2f99d8b263baa668e26f599d5fd94cdaa55c675bacc9566bdf0a9849a964beb84a6cfe6455ed529a70c7803f11498e8f5934f5a9b57cd77ce42f8ec07a7094edc9a4d63ccb380f67a6c2f94d2ed53fde64db5c96c384afb46add5646e5e67d312d2f9a25aae5dbf686dc70cb3fbe61a7cefcd854b42dad31d1657d9445db832e49bcb31c2ff736b3d776f1578e59e203b54b24de78313f5a99670c857af18b2537f49)
(br 74
(pk 9 35 0x37eec52310c85d79d1394c8a643d717b916e34cdaabb91d522eebb35e9c8b1d8bc0bfad77070618beed64ef1344e7957365db7935d41b6476a8ec8b4b94f1c4882f43ab763b3d062a26b84eb6bddc4f15b07d58b32f1682d13a9e5dedb0b6fb3ac83c4cd490e54f97a3903f20fcddde30e6f681905601e2735931a99ffa47fbb01f8bbeb92cdfda45a9b29b549ac626dd3b358be758eba2e32c99bb1cc79901dae6a0d36b84a617d7730dfa6f3bc07b3f6463259d63d53c2f3940eab67a0dab986b754b6bf974d3aecb2c743f1332fbacf235752cbbbf789b5de6af3734a7db2888d41b18ca2efe3b47bdc17129991bc69b4a129863b0bdd6d54d194caee55cd94c9b29066a47f0bd475e5712cd6932530876e164645a99568edb2295dd35942476b4f1cbbe30ba65196cb1cc30bd77596f49)
(pk 8 25 0x246789972bc2eb24bb7abe4bb195faa0bd488d595dd7a6354a4497f72eb58cf636a964d7d626f02f72c574c697aae26b7b1d96830975e9877eec3f39462d3ab58e3b0cadda1d37ff75a8abd3bd32314b8643d65aabaee45b1ce5095689aa73807bb515b8c51e1954bdd36122cb5b8b1d9459338b5ba9ae36b85ec737b9338de075956aa7859ba3235ec6c0bca9f2b40f6e03f11663cbae4d6fe6383259071bedc8b757bb899ce207ba5331eddfc72ab1782ab332639741d33366385f346fe349)))
(br 78
(pk 0 0 0x0)
(br 210
(br 74
(pk 8 27 0x148b5525b47e3b0ff5318cdeddaa152cd113c1f4590f9b0566892685e58cb83efe07f0ede5ba98d7619acc6353545e9b09f7187a2e2970bd33255b895169b6a9fd079301e33d8caf8ba6fe9de1a9772e162b7979f558264393ebb5916cb28e4fa660a7b16864cf470701f5459e255cd86d215050718c5c07a36fd3596407a23192b4e7c6b053192bbc1f6f7fba03f6d295a8513f324fd14b922054b85f810fa3f29f5935d69fea4fb4c14d4b775ea835b74ad53d5dc550ebadbcab4ad483c7f0e4d12235510b53c0b7d8bbd327b6e9b08747e290be46eee5303c9ac715d930e051f999aa568fb5a80f02cb84aacfeea5bb40aeb36e1d8e75cfa6cca7f3aadadc9a83a28b61d83a669b74ba196f49)
(pk 8 30 0x1537cce6d25b3da7c5216bd57a63559572f855621789ee24be0fd163a6cf6ab07ca839aeaf9668a468b20e588a9d80fb7eae17b5cb32e14d8fdc0799eb0be833bc2bba8fe9f754d8b8a8a4b1289d8b15d965bc0b4f8b3475c7237c54f6d759165fcbb58e703e55aee8d526d1b7f3fea62793ee5562cccbdfacb61377193d327def2e5d489a76e69f52e8be836c84fab25f8aa5364cb9122d62ef7ce50f56e3141e194fb5d5aa97571090bd8e2d5218e6ab890d953f5de68292a1bf4ccf1631b7f37cc329a6e8944c658b884a8b74592c669da6ac599928b59814d83af1767f531ffbcc62193d8a4c363a6b3c8d039fee169e726d569a7f1782f8327cfee42796532cf65a6dd49))
(pk 7 15 0x2bd6459baafb3ba907c492f994c15af37aea0d9c0749d5056bdae126f1eeeb3d59c4ead7674fddb2ba6cb99e5c30f3bf870bbfe7149358b39c5973d63924b2944c69f8a35e3ddd2ea4b8ad641f6b2ecbe06455db59ce57b3ddc03ddd4ca25d595dcd65dd4d9dde6bcb97701c7ca6795645f7f))))))
(br 97
(br 106
(pk 8 29 0x128df1f9604dba31a7231ea56ef16e8d823b18ea8d51ddbbd9965447eac38c391c78f89247e5fe83d4ac5a7246470982c3c2d1cdcd2f6f752355a74b31e9b2499b986cf048fafdaaeb4d61c1494826be2304c6d70c47c8e611575a74944a6b5417dc47e5abcd6011524b8bdeece20e3d896d6497f08c4b0497825ce5b6536d50ec04139d0575a69829d796f03b5c2a193bde57ed5ce0a89e3b2dafdd5ae8d1eaf59abef2a5ecf0bfe81733e5b3d2f2529bac960ab73b7514a3eecb25faddfaaf7f007dc7f65bdcc69915394d986cf6bb5d1)
(br 98
(br 102
(pk 7 32 0xc9968a53e194f346c8e6995db2bcc3e048bff6da6b77b14d58aac6ae3a52631b77753c46c32fb64c9e0bb9ceea8f710ec69aa7e72a9f7547891937faf0738de36d8c6985d7de7cf34ded2f05d1e63cb30976c9abe46cbc08fed6f7)
(br 177
(pk 6 20 0x26cbaf37b82d3e4b97887cb8e5cd6e279692f82094a112d92fe536464bdbd8157820cbc91159bb47f6b)
(pk 9 34 0x6a608a858b067c761da32383db733c5491db3d3d81cdbd66096908ef8d5fbf3d16898d8c681d3471deb76ce5b48437c4c65ff399312af09f46b6a59645ac0899ee5c69890ba09ac318913e551a1716a1d76d9f9cefcd9bd7d90a5c0f964c91b2c0e7b1502fe5a689ea0c985c1661e7d33d899f7a0c85c4fe17d9eafbdd0f753bf2eaf21e241512c9a0984d6074a3fb681f6112db4e9b13d82f2992501ee09bd773d6d759fd7de715a44e870727789759beb305dc4edee2a9905f7daa59b2d8cc19b4fb02af04a8e8a907681e5e03e2e191fcaafb5df7c9b3e7781c32eabf09f6fa667154667991fdb2b7bcd5f41844658be78ff810d5d6bec2ec62457d8d5b266eafa6d9e8308a51fb966367afb6185f30a1e6782eff2ef70bb2b9ccb75cb8c694c22446994d679fc9f4af76b1302ee485d50666ed30385f2dabe0cbf9199e6de4226143c21ced357ce704c3db89b821f6b7b82e9a2b92b26f77975b026b5bcb968835e33cf44f30ed0d262f2e30ed3693d5e3fa564d324d192343c243fcf5933583f9d5eda1169a1e5af74b0b7da8d08617d36f71abf5936085d76097f9a991513d5e4ba56599ee58197d1)))
(br 82
(br 210
(pk 9 32 0x3b17e54ce37b19cf3b5462547fa3a17db243fc111d463fac88cefbe1ccad1418920e1f305ac2303e7f518c77e4cf7b33cc892e439aad97df5bbabcebabc9611bfabcf78a5f30cbc9caddd44bdc148c624a9ec764b604d6837924cb99624f7c07bff9ee088bd732cc4ef59bca33a4a6b5ca8a5321d839be6aac8d57f9f12789acf6678fe54f699ea0ae735baa7c7c153de71209f75796e132e0cbbe779cab32ca7d53d766f87cb66b14baa655f0673d0f57a5dae699fd2e67d743d9e240e23f739a25717e34c35a23b9f1f3be3246e79fc9adf067ac37fbfaa9b0a87c33931763e590c8ec1b7560abfffc8d727b28956fe27380cd10fe76f31ba89a253d03da3aecb46bc8dfea3fb790f593dcb93e12150aacf7d7ec098c076694cf6eaca27d6d07b0e95acc162926e722de54c9de973d8652417c6f3fa0cf6193bd352519dfaf17)
(br 218
(pk 7 25 0x8f087e48f197129b27be5346f6b1e59524cf27b8201e87e5739df171942e5943c1c21ce03c2eaf0932603ddf68703b0f4d57e8854b703d9e87fdf467790fc4b4385c121651f2bc9df4b0aebb8983d4f6af0be8f0f8f2922c2c0925df31abe61a34128fcf1523dee5c0c81d1b244f69b9d6417dadfcc135b9)
(pk 9 28 0x1526e7017cea298c969987e7f7b82e0fcbabdef44d37972cce0f3e4be087f97af82bdf2b81ff283e54df5fa640e5bbb1fccb9fea4b87f8897f284708764b088a90b05d4c63fdff942f82ee129c97305fcd79b55c04cd970bd79be3c6323e6a66f76a9af3e01dd76b52113cc34d99141d135c43abe17c0f2f34ddf721221a72634d687b7032cf5d950c9dfdf5b8a57eff88e64639c763fe8732e7c1095233cb3e3bce17cc669e8757d9e25d4638f4bdc5ee4d6b8a8ae595573791a2e7b8841ebf84cbcefa3eab91f6e96c099f962cf99712287e4e1a2e4d94d60d7b98fe12235ae58856f3ce721754f4c8efbe3fdbb6427ca8a5db5fa65aa739f044735c5ee97a3dd58157b299c7f137e63c0e2923fab8b99cb3c39d19729c8ff72b490feabb5823195fccfbb26ba95c32c7db1bcf7c0e32918ba7a60bbf9672f2b98f2a3acb1ff8a681dcc3bf294ebf4bdb82cdfcab8a7c320f51f7ce40f0fd327b49)))
(br 74
(br 210
(pk 9 28 0x3fa5c92a29dbdc6c857b36ccc1f2799e0215cb4c3165fd7e3fe0db876e667876596ca68a4b64652623010abf64cc6f760a58973e2a00cda646d9a71239941627b0e7b234cc52a2a3f1559851217127c803bf9eccf2cb4c22d5d063f96f53372dc2a6a569b4c87776925f62f8caa6977b87cb7051287a518c497f6b08c26dc3e779d52bcb0533008a85cd7ae1367bb476bf7967afb29a1ef77ef0900b040a45ab343c02760ca32cdb8a96cd61469cd03c7997054a35e64c6973a89255982d76bfc382a4bda154ba44c68792a663b0382cb6bf60536f201099f1d72e9e9b164cc64ba7b7e9b25dbc48a527d192fe44881e071fdcc5c17093fb2d10c9a0c499aca4b43d1a9e87fa99babef76b8049a7f34d8e5c26a4905934ca70a353d6bf50711b975313f2e2f801fa7347627bddb217c6a87ed21e03ce6074caf713cdeda26e1)
(pk 9 27 0x8f69e6ed3184b4a7922150823f1ec087a7b3b4e9e7cde6397122026be09249f0d5c4cfb048689fdee2fe7c5c2f81c9294da141efca3b0aba7c1c20160b5c96f29a6326423a4716a278936b3d324ac16bafc28243e0701e1af29b01cfe9224b058c099ea584a922f968d7096095e5f6e0b74c152b6871265e077791e2582ea10c963fcbe5c9717d33237935ae10ec5d810268108730dc576cf6053eb77bb2a6c69a3c4b64ca47ae6f008cae3155fa7c22edc3bc1153785c62354666eeb4d4ca483b27de29a8b494f51d0be1e9bd322a92d7070f2ca920cbfbdc2e975926a5dde4d092dd2c9bb2259ab54c3f53bc93b4753bd6e424d1e98d7e2cf4eeb3f2e0117631127609d925fc9aeb24d05f13824be049aca194abdd323b6b0b31e99153ddde3b35c4ed195e2b7d173))
(pk 9 24 0x34c53c4d2256924835f325c826348b03a6c9b498952e0b4d9bc9a02c9dc200a5c35db21f850b60afe92051dbddd68f4fa6edef83ed58fc35e7cd78fb859303aed81614710b1f9a66c4b695b3edb40e1f1474c14078985af6cd39f2b8702b5c76631b3ae1663a4682dee3b6784ed0288616a9f4a4997863c392bd8b607052fca2fe515b03a65ff14909df1f23a44b86ab8271f9fff99ef386d9799c267c77df31d64cd60750fc13eb76c0b0a7b5b4e8712b381d448f318923e66712b93e2e9927c4a4fb3d187e075f8eca9aecfd6e661db5a74f8ef0f83efe29a251bcc2f93e02051302849d8977fc105757a56fe23a47769674a510d24968de9f2567039447c8f9600f1ed1c81f907e0f843e7488910a17d5e6780e999fac9f2472c4d9376c1aaae070a3ceaa209ce993da7cce3e0ae499f3b1087e3c0b5f10a884e582495822d44f4c829ede2a66ea9b248afc4b44b2fb7)))))
(br 102
(br 177
(pk 8 31 0x1573f64c82ed9ef5dcb2ffb8b9a7427052b5d87c22e30ba1f965a6ab67b2dcafb20f5c1a0a6b95274b4c981d0fbbe9f54afd56f2f28c5777fc550fd37340127802c14eb88b5760d054d7eb0882c9bb6cb2c82ce5341a94091577dcdfcc79904f5827dc0d53025777303acf65b5deed343f1694c02591875ddcd0fc5a5300bca7f05335e3c8a24f7f54b3d569b7537a65cdaeeb6b)
(br 124
(pk 6 16 0xbbce9db4fc6c9457bf92d1604d60d134edbfd7aadaa4b4dbcba8b8c71df5490d692599941b7d19d15c9dcf4c929ac07ae103a074d925c88c924f67)
(br 116
(pk 6 27 0x249fd53d2f05828b63661908ed5f7fce6c2074dbf5d67b5592c943e6f79093c88426462d14997e53b8267bb6bd1)
(br 98
(pk 7 34 0x1294122ec0abe67635e66fef82e528fc5a37db9ec9fefa7eb741e4709e9bc8b476c991b8c5bafdab9d8c71a39a34cc9f7c8cd363ce236f4fcaeab25a6cce1f721fd6ed51fe7ce73a5604c297835278513739bb9dbafb8e0861ce123a689e9fabe614d8ab8cc9c4444bd44beeaf)
(br 202
(pk 8 29 0x5303a08bf8914d2981d935dc25b3fa5df6d560167a5e7e8b82ec2002278fe22abceaf92232cf309bdd42e6389f2e20938e0e58f2c7ee14f8cd55b26d33de45b3eecbf5dbf88e3f26948613fa6f1da63295983964dff89bc7b71d669fe34ea5a26c62cb3fe38a893678b43d2c8388eea9b5b916cb7fdf33ded39905c8f543b63f931c9b46de69c8b33c2a90efe1fcafe8fecfd38b3ff1fe68c395bb0eeb42a9b77e99efb8cffbbe37b64ab8d7e9991615cc45a8c0e17ce23750ae3a659e7c6122d2ffba497e2d4f9098f82f7093073befeffa88920267e58485dc8de12a21125b3dd64fff4b27f248b532239a175debc1e2cdea076c98d775d892d06a623f755b26d367a7c25e44f514ca5)
(pk 9 35 0x1126efe9ad955aa576cf0b81c61cfb8cc38c4cfff3d8a5c6e2ea0705ca2a371188ec140eea2e177c659f1cf63f9239cd4cf8ec1468ce9bdf55b0de571149840e5507e158d8c17f03ba91d560a61cda3f130e22affcd01ff44d9c26c4daac2fe09d5a980e5a925ba681dc85579aee532c9edc40ee36785dd508e47c964ac3e77d65329a0760556bb7185f5c152ed9ec12d81cf62bbcb9c23cf450af53bee35696c85c5777941661babf987058f7d9375fd13058933d91de59f98e2acf23bca293db629277f5c96729a8346d1fb7982025c206e0a6dae99051db655f0fa69185a2ebb259cd112537dc29e733b9ed8fe4d1375123bf366f514184e593cc537f7baec3eab4fa659ed34184a8a509fce97c8476a904fcae376ccfff8cfa2620cdf98f06172ec7cf6f7fd0941fa3f752dc04c1512d28a504e5f9124d3a299af))))))
(br 167
(br 82
(br 123
(pk 8 29 0x8fcf026e50fccf38d07b8d2f94fca7c96079e6fdd66f72b250e5e29ea44f87ab3df00fb9f97193cd989f972a50bca3c9c74cdd799851a97195941e620ec857de7ea99ed64fcfc9f4d2a0c90a36bf4c9ad18f28cb3965f891652e9b15089de9afe05565cc26a91ef15bd76d43234c9063d34f7e46dbe22eb5872b6dca19663c4658afdc6ed88beb395494de53fdf0ad997e591fe6bb72e2ca7c8f544fb9d9af0c98cadc537aef8ec0e81e81c544d7eb2426b0e44c0f25fa8b29f91afddf069ac872c57b7c79be990bcd64df188a8b2c67bd2e6b0b2e57d89e9fa5cb14889f58fed52c83297c70f)
(pk 9 27 0x23d3f71996c6678a8efc7052ef92c84445cc376c7ff28963ecb34cff43116634dbb2444b1218dfd197e0cbf98c7f2a4ff18554c769950c9b762652d1e094338fc92c2a13766f98cc70c8ae08966379467907d9ce150c8ecd6cb4e84c3d2354f63a651eafb3e6c87e9f93f43ee35c3c678b8136b120d088abb6a1baca6074da6a75773fd7824323c9df9e7c21abc848c9f9947abecf43defae0d624fee6bbbb6eb33713c9570b9914194d372f10fd727c6f95059c54c8ec4f35cae87a62b23674a734bb4dce6b869ae0deb0445ccede1bf5746b1d5f520aeaf00f9b0f0b844166f6746a6e32206e393f9e0c87e3c6f9d165370efbbf727dd4c367d735cd78f8782609cfafdd4debb1733aef8cd70ba1ebb213782cd68f7bb8f2fc871f96ae9ea5a34a6116053aed9ac914bc13d6f769c555e63afd4f673951aead391f82534e84c9137ca9e2eafa8e99fad8e5eb1a5e61b3c97892f4a934e317f5c67cdaf7f970de166ab8f5db01ea9e4ce396c1711ce4883d60a6417eb599fc7ccf9e978974304cd31fdcc9c7a1eaf6bb9))
(br 106
(pk 9 36 0x135f87c2c84409bcf7aeda6bf1dedf78ad0e4591a1f88eb4e1e9c84c9a248db1e1c37c4cec02f0fb4268105e1f9907fc824625376daa17c2a135991612d5502ad17809349d56ed75e72699c7c5c2b85d07ac8af18f0e8f12fe2cabd7796048987a5b5fbc87c0247ee19008ed2d04dfd52df06213da9647f8a171bee48f193672c8dcc9b674d709f77912c6a0235f6aa564354fc2e7fce67259ad1e42eda5e1376f9693449fc19590af8a00fb9b396078de4cd7bc9b23d3fa34079059d3a010b8b3ee094ee5a45cc1d87f6a64b21123008aca6e999cf6bb60d16abcdaf7915a5ea91ab4c64e4c60cec832129104dd65355a322f007908445e6fe58761f15d7e422961d76d959919becbd5167dccea94bd76c38a5666f98c291f6bbc9cb2e7412ff6e1fc48ec852b03b3afd5261c5d6eed86402f765a5)
(br 98
(pk 7 27 0x9b72e3098f6f2eef8509e912bfdb6c814abb491e9f8892fae056bfbed25dbcf7bb815d6d667f28799f2c2afe793796c22614d82b5d8c6bcb8b9d72f25d048f57c9658b64c683054dbdc482e37c4b904da6ce72635f60708bb62d7ba5)
(br 62
(pk 7 25 0x6bf5af30440e2f54f22d770be10e03c6a0a0105b2d9d7d9de6f359342438bd7d85a97344b6b24403e5e0bc0eb725c3c24bec280a5a5bc3cd48ff76160490fd60b16739342bda72ed904c6af)
(br 74
(pk 8 31 0x5bd99d8a40e42011af3e6218e39164dc9a3299ab4992a46236f00f4bc78b3efb41a631224b98eb207aee0d1a98fc8290cb0e8f298293721da2f21f7d83fdb07d0459027e58f2e9791a6d28329f3fe51e2d37cb9a71926e460a098bc85db038b895fc0bd98925c7952f5b89eafed2440e3bf5d7ed92c5e45a2094e5c3de270ecd064d57d897db04d1618b5a6c9abf4a27cb3e45cfe3bfdc34f6cd2a25126373)
(pk 8 27 0x7f04880953bf8e0d37c1fb75fcb9521616c78d79703c2abf47bde4b9de7f7365935966302c5f2f3afdc0a0b76eba11fe6c75e9cf9d7aa13cb14f9d92e941b207a5e6ed4d99cd91866d9a99a44c88931aa6ca96d222bbaf3eb35aa5d36de4be59eee400ac8b9342f7f33ac403c01da7f4bcc6975ba992e252fae7bc572347b54fe295faa5e53672530b84cf4c4d52f29b3929a342fdf1645ecb31d25aef5e2bdaf2e1731a5ed6abb82d5787c551e3554937976989ace97cdf47cbaee1725c4a47ac9a05da023af5db7dcefa58af9763a1370e15aee2b00bddaba0c2faee6f03caf9b177458de542ecb0f84bdcc684eb724b8918f7f0c335213192feeda7ff3673f3c523c2f08b6abe9900b54552f663fa58e72f4dbbe4aeda0a1e6b))))))
(br 106
(pk 9 35 0x1da6bb6ce2399da8f39b1d323b4799bb38b508a1eeded2c402264599a96ed05a9955bdf6cf32c42a583b67da99713983835abd398c2448e07da114c8298da763eca0c83979bcda13676b5319cc96a66df272bf38a3dee291dacd2f502538468f7e7514c5a764229e9c8d8087622f79e5459c4268f1db98471399419326ca665fd527b9c5e09bdc321f4c9caade507ae339b4ecd40a2f9cb5cf791dec1783f325b37b1d7d9edee4d5300aad7ed541d797e00afcecde5b053e63e24122d17f1b1794e4757e59c53363a3d2f4dabce5e556459ed06fe4bd24a0485e52f8da0a32014dc73e20fbd8970f13d5ed73920c5e7f29c17df93ff73caa67972c0ccbe69b9b3bca39c702fe2df548977e63e597fee638ecdeea5229decce3e7f1323dae2058e7b658d5b5332f5908416d59d9a4d8e8dee6487d912c5f0ee699d221deb52665e878dfd712facab618c74440a1643d3f83014b7df698da6edafce5973a1ec329d588d4c2a9795d50f55b887d35aeaf4bcab12993fa5)
(br 96
(pk 8 33 0x13af282cd45dce9692f3f50259f1581335ab0888c04615977c9dcfb4e5ae7f090b45e0fdf9374181f35becb349125b1077b59dff4be0177d7e53b4cfe1207842478bc0f666f6384921a749dce8dcd25c1f4eafb395dbfe470098d2e1796aa5e530b4393fc70c91cc85f735b53a1577ef41f66ef96407a37db36a742f090fbbef2bad7fee368fd78de2d6b82cfebf6384c3c4b98cff0f53)
(br 115
(pk 6 27 0x19c76999fa5eab37826de9a0b7ba5e61ce85f58ac916981d35339bc5ebcc221210e0ac07abd0f083134b4bd36c24ef6ccea643c9bd6d326cbcf60b0874eeb82f49)
(pk 9 31 0x4baf317a7f2f343e9b123e417d7979a70ac9d52c59a3e72da4b2224d57a65c96c3b676feb17da440494eb18734b2924fc5f794123d63546c5e5b3792c965e4fc0f12e9227a0d326300afb4db5c229f81d6102d3530e680f02f2d9e830cf402ced32d4a25af0d7ca2fb63aa65c7cdeef8680d25af01e21cce758bcc2a6097bfa51d84bbef76385a2f0929afe8f1d84bdc2f77d8e91b33780427f93cf951b4d94ce497db06a674b6659cb05906b645e049bdc56f21124f596334c33f0beed849ed8484d2f4a8304efb3ae6c17a5e6417b91284d7826a6068089fabcdee6ed8352c4b961584cc738d38afdf3d643068e69161fca396581c9f088bc4bbcc17fb84f4cb3a4afb30848976998dfbfcb5d7da0deec384a64735e9a97c39e76b96fadd4af10e911326b38f8e61ce5f29e0f3ce8770fb097b8d797af12e640e997df47dbad373ca986f974d07ddf06d9181dc569b5e09bf2693c6f8303664d34d49137b4845d79c7324d99e42f4b9acfc65916357329a643f2ffd00e98e5c65a6e015329c5ad264a9976dd648c3c043593da653e8d47bb6e22d3f82e5d566143c8c0e0cb90be9b254bdaef79d)))))))))
(br 106
(br 137
(br 135
(br 105
(pk 8 29 0x41aeda6dae39ed0073ca2332ad7dc42cf089da6fc0295728a0f4cdbd4f70a9d55904bf22c0da898efb991679464eea4de9e41ce82aac82c302d06dbe4f70bc8eab5fcd1cb6f8a478a221882f70b036c3bf3bc4edff5170d1f1556f2d61f3a844cdc3e96255ce44787b4dc4e25574df6906141f4b11e9eabb708cd745c56f5e19bb6bca19a15b8769b88f87514bfd39acda26214653ba41375b34d47887f6e3e327a8768d6c47af149273587f89697e7860dc53482af653a4d5f4d922a74d6fe5660cc3b83da799d077b49e2df6a6cc6079e669b43ec932d5e72bc07bcdd)
(br 91
(pk 8 26 0x3916e7836d76b34fb4c26442246c2aaca30fde50987c76dab5ba5c465fd238d6a22877533f4ed72d196ac2e510adf15c2928a0ada6d7416b5a598c20fafd30f80f1d89eba05c7eac5771a89d29e65b4664c78e863d39b34e7423a8e984301ee313cc3da4bce6d09e1536635f904ca4b5d55d7cab2748c285c474b4d9841a87b8a3d74e482f0a5f06390984888f8858457a9e6d63586a7e13d1cbf3b3229b1444fc271a5819c08d4269b0ccb46b11e05d5b51f9cd529b7bbbc16a3a57067485178e3ced335f9)
(pk 9 34 0x1e59657c2ed2391ee6512bb242d612be0a2267fd0f41fa936fb96cdbc66d67f26d5e59cc60a13bf36eae674b4d8caad2da885c159c960236908ff1007a847428361dc5d44743f2ee96e16a386552a055a5b61d186f8535a9cd41f4111d7b5c23f919641f48b55a7b4787c8d8773eed3d27045384eb735149c5774aa52fda9b11ee92cd3d784755f50f9ccf198f3aeaf5b33b0e72af65fe8c75274d98daebf5d517e836c26b92de5d5274196c85c56614bf395d419d0e4b5e4c29b08cb5c52f9caa937d2d44145e02966d6da73355785ece523118776dfbda65a8fd7093a47a887c36eb969f996c64b054d9efae0b48dabbab8e747a4111d1b010b45e05af1d227ce8143e8f393b526733ceb8ba85e93fe835cb3182b0ecefd6b9055f749d3df2c02178b531b5c22af672086b27047b6e60fabdd53693bcb680f3dcec7374144b412be0261e5635fe9ee2f548beef)))
(br 123
(pk 9 26 0x388e71b4619187465ab374ba9b59744479c528f0b5ad3231169cdb29e85f69d07fb9b396132b423b3fdc92fdd946218337cad23d49b5e165cd8c3d61ae7084d59667aed187a72ce65f5df85a25ecf51091c9bbf1936cc8cb5baf59d66ebda0b44ec39cfca21b7e82888e2c3014cde56b15b01f88f76f15d3ee19176c3eb322168d900c6c4c627369cef32275a980785ac287acc6a0a19edcf032778ad2d14acce513f7757599bf840ceda904ccdd76cff27bab5ac5ffb888e706059d55223a075eafc6421a7e0c8887a4b78abba225fdabf56846644f3db9c0c89bde6e68320eeffdc47d41d8c968192d458e6bf8f4c85ab708a6b243d5fd1063452f29023b6cca97bbcafcd611d50c3a906a6d457e1135e597a232d6587abf18838c92354dfa6c0e6da2ea998783b46836add88b20b9109af8a5)
(br 163
(pk 8 24 0x1e49b790caa4bd832acb642a974e58333200d15f8b6a29951452eb767bcd0fa57135ebc26db922878535c40fc33999ac61d4f0f96c6c132dd4d666a3d8645f11b9ae60fb3e4e3102d141b6ab722de2866734f48ea9679bee91971355ec7b13992887c05b706c6452b326b9b3c632f36acf230c5ef2c5ed12f432557ea5a6ad4b0eb7064663dd984627d221748f966e9990a4ab42f29b9ee29769b4f20d43cf78deb895372f12d78194b442dba0abf0b47ca2c69932ec93af27b216c87dae2e3d803368249)
(br 167
(pk 8 31 0x77936f352bf12f945a2926e49835ab337c01f7ab9863ba945e75d98426a54ee72164b2c7c0fe75b08abeea879c84aeaad71b3e5829bec9794eeb86b8f235784cca879bec9568641536a9f70469464041d8fa7484df3999b92a6c57718a566babb64baabe8f7b8444ad601309cf598257d84779da66617ba56f2af4f9bca61a96b8cb8ca9b75db0e065de19a1f8ed873def28b63c3bc65091edf35fa8a566141930ec8a69967795eabce5b29795fae8b0e64ddd45232b34a184b74c9093d5e16ccc99afb0e14ad8f256eb674cd5e07da512cbc7cbd2f43e294ccdf992cc4a171e47a11107c0fb6b0453f3def5921f67479889575b8764ad74c96f82af7b99dbe1f754bc1f6daa75d797b41941)
(br 116
(pk 5 17 0x71abcb39916ea1ea6ab42dd7758c5eefd3192ccababf)
(br 124
(pk 0 0 0x0)
(br 187
(pk 6 20 0xc3b74abd9ccb5ce6254ca4301b694f6aff9b8ef0fcd83f33264f63157ea5e41f5485b6e876925fababf0b98cca4b)
(br 99
(pk 7 25 0x196d321059caf376d42e0ac9ce7b4d4d85f795666f91611717b92f4925b539653d92f29dea2af48b10e711b2175f15333b0c97eac7850f19ec53afa6c77f91eecc0b6f82d4ad18e9e2daa7426af9bee67296eab64acde5394df4ebae5f515e48b3dd68f72d75864629b6c8463c23a6f8cced)
(br 93
(pk 6 22 0x2db2c3ea95581e5b469d4e10f7d7929f93f9a26a30a2371aa55ab337d1cebbb15e3547379d5f43ce422f771)
(br 121
(pk 6 24 0xfd46b7750e6f9cd7e45a709873c32a9ee93b0ef04152f0be117bb8860e7467b1082fbb8c35eb0eea5384cf6108ed1ed94cb17)
(br 115
(pk 9 27 0x9d9905a143202f1992b4a6d97b39b72665e3d80ac3994cc62c9110671f9a726e64e5e68a02cfc275e169336ee272a6694532cdc66669c4cf09aa54541e293d932a6e216a5b702b940a993bdc5d29ad9958165e0ce66c9612dd97d641e143343f143aa7a87394df39ba6b4e8fc5269c64b7c38814db3bd5e5bcc807ccc99a6a36d379e918b27386185af799bad294cb71f56899969be4cc2934af9e559debd1da661f4e9976eeb050c9cc1fc10b71f71c1e87ea915d333d93cb74cc3b9e677bc96f821d854d47ce168734af27bc62ad6096a0b1e25169ec450899968c4f61cc8e32427b6aa74a930d2aace511cef39871f3ad55d0f4d94db2ad0c4940f4ea7e1f15a5b53d3d07d6e779610b4f3c5323dbabeeb4e9ca6a7a9b0cd8733730cf6a289fc401fc47620540a6a74c35694c3f2f478f72d0fb08ef5eaa4cfaa54aaf2e642bf57392b2d25f9f92fdb99c5b1f8bbce672da28a9190fcc85064d52d29c65a9dcc733113f0b9ca9995df4a3)
(pk 8 24 0x108b7922d4ca7e3e2a5fa84d3e34ad6ef63d943ab4a62fd0b2454bad6e3fa62875d61896bcc9d920fc502cdb043d431fb4e0709def28645a1a87102c38f99e5a897c55682af5333454a52b95254e7a38959ebb965eb2c01f9782251f569ec1fa932f8c5dcbfd38c3fd610a59a2512b2d1ebc0a4d834ccd9b29b3d928ae4daf07f545d7b0a65e0d572bd7eb68c1f0b54d7481f64769ce6999ddde7))))))))))))
(br 167
(br 87
(br 135
(pk 9 35 0x253ea68ae4b3dd0b941803d4545a4e10fab476d3b04c3089f5faea2aafcb0c895d74fad5c8506ea2aafa09849a2f304298e29dbe4ad6613941eaf9371378a2ba1c2a04c790e837bae99147e087f30a8ca7e35a08d6965d8d15e1f7bbbdf30c9695e4a2a7d0120dae2d20c785a8f1785a84bf35cee48b701653c572593a6baf8a89b5a1a8757c761941e2182180643bac9a1125d78323222d9d04ca90fb876adcfb1f4df30e574870b0472c78669835eeb058f30e8f4d15d3a93a0c969768f794e07d929ccc25d252085e0157b6b4ca8c2af01f408cb2bee157de1d9895eb657dfac96b3ddb6b41052f569c132dabf5a359d9e12b5de0d30c6a66e9bee26f84769b89674ad73f9982cb274ac78ea7bd5eedb4da722dde958c70e7ba107a3b03ed6e734872106985a74e94e1961efd198ec1254cc524660ba95306744a8527129ca564b4d5fbf51a3e6447216a58f02dd5e292d050669dd7f)
(br 143
(pk 0 0 0x0)
(br 145
(pk 7 19 0x9b03909be0a2aaf6b92f93a25d57cc3334c292c64cbb704c9d6a95da63de5b92159a143ab564d7b30a496df184b2876982ca0a8c826b36ae4afc135936ccce552077d03ed77d2b66a66af0390bc92c5723f1416bbd2c95a6cb6b567d997e14e1dafd5d396b9943d0fbc58f)
(br 115
(br 195
(pk 8 21 0x67165349780fd346e348d279095e2d0fe1c878cccb8f08e9363c5e254ed7c08ecd8d9909a262d253c26b1a024ceb8a90048cd5ef0f9833ad505a07e4ec785a84afad0b46419e775a641360ac853791bc21f54854870f785f1b4e19aeb6c817c2d7c076b016dfd735e6469dc295b555f57a799d6fbc46cdd0694d94d1ae73aac81f59cb1298411d70bcb32f09e852ae2be226f8fa02d92575964eb42cec9166bf4f)
(pk 9 27 0x3ef05e6aeb479a3c162d0bed725a68225369a64910be0769c61833168569e0b13c0636269be3607af0ec97b22a4764632fa13700214a71b43c62320ca58231e605afabf0405167046a311909ec3e7164175aea17c46fa42c916b65ae8f3458b71157e58317de088ca50023ef4baa058f3791ed6cb25f1492feaaa5640e45a9c110231e0b03b3ba908a42662eb04d4e0adf06f4b6586a1c0fb2a5be61fa876521d8998f92622d055b8561bc113b102629905b304f15b6ed711192303222ef37903f8f23c52845a198ef4d7364acc116f92b0f3a25045683edc4cef4fd409cc2d178c46413114bc054dd9f653aa53f9918fd4de234656e97bcab3213b153328cb799a6d8025a9608eb9522d8f035d0e96df610ed3d255c4fb74ac0fb69d526b996ad45702d7c0d42b39de7d9943f0425a6cc81d85d6d9266bc51d4bb8596044675c11269d8ae830ec1f6ce9469e53fcab40cccac876de06cde57856bb4e1910257c664d4a25b0897d6cb8f1f))
(pk 9 27 0x1f47dd6eb5d8ea90ec69d4a798babcb60bdda533c6c1f4674daa73168a566d775992bc4dd2a330edf4789b79d50123c026988f3a5c126cfa2f05e5b5d9be0bc47c21d87d0932af251280aeb253a33a557e096d766fbde251524694d3651026137b5dd6324b15f9b79670f99b977f51eaf41e2bbac2207d50045e0cf843b426f988ea1fc94ca3c8cde6f8ae4ed48331b3de2be6dfa959f705e1212a3eac86a05c052b5d1b2ca761e08876b64241378ca6180bc2baf2af4eb04df72608e52a1e2d649bc574792de5ac1dc786f3b47b4cef3de879bebf08baacb1c8c94076508beb746f919661f8b217951bc1907ce1f0442f31877757e4646a5639bde51f766391afcde4b478af5e58b3b54fa8d361f63ab4df2ca3c6595929c96c163e5470b555a8d9b88b1134f5e18950f7b3dd0683294d65b59964df87e63b39651e4af2afbf2ee1e15c9f8234f5e0707a2f47afcbf5b32ba8b82cb92337dd5520717a1cb)))))
(br 97
(pk 9 32 0x2bd7efb962534c644f337c921107e70a9299736c3a65f4614113c151825afc965c692d1e0c99c7ab337c768f4bc1496959963b46ea66e570ec0c9860ace420d30a547a30f92c82c9f2673ecd02abcd3bc90e4919bc5ceac91132cb2422bb275c7d25071f4479bf2d3241c17211ba976ced737d662ac3e9b2cb272fa678d15d1e4beb355ae232515d929a9b1557e0fb88c82d3c4f7d7971afd337b96daebb4d1d97e3ef090965288e64e45747a34149617af97e4665794524b478c447929aaf9ee1de08f9ee0e64d791ae5acaf2ffdcc21130c1482d787869a37d60a3c2e3b3debe5943d764b01140c3c674dbc5ed2d5cbf729a655067ea114a5f75c13e646d78f99e74d305618c9d39a01e94c9d70ef05b0e8f0f8ecdf4bd06ea66eb3469ce990a749687a08520091d7d7c1764888cac230f21cd377a5e999a77e113e614cf666f8a47672fa24672a670b3598c5713654a4224272f2ea8f257f)
(br 102
(pk 9 33 0x3187346323dd2e5816b5826fbea3ccb5fc3c46190d304067df55287dd5465f9bf768f0111b1dc8466b7d47953dc1c5d91f96055f30cb66100a1e722a5d9878e073b097052c46cb02bd338e9ef1f5ade1d934c3d4bcb60b5e579ac197d6f2a56435becd34f5c3b0cb06643ed7a0cde351d9ef2125a6935acb22ba3c14c9018d9ca3b7537d8156bea5669dfaddb2fd578191890a5998bb4b1a879ca8e8aef746d34de8f6b92c7c9a0cfbb2c446abea080d61f4d8e2a4dcbf23c1214fd769a11479bc25946f38051963be8a9f37316adc571f51a3f4ad871483f764dc4a151912fb8ae47aa9a7bde1212cb2fac2acb2dadc5a9591b550f3947964211f153b2bdcdd4022e07d8d95c947997f1e649931b43f09b7c7bd37057050885a79c2a15c9190face47b5b0636978a937140b584d2f26f70d68017dea46c9a3ececb3e9d9d455ec4764dcce850f4a095af2402644f7a56d36bb099c9596af904c27d3261e9b061ef6ae02a2a3d7a4af09055a9a756b65b38a997ee60d7a3120d6df120ae0e76b985e4955209ea35f5b55b2597f)
(br 82
(pk 8 28 0x7cf3bdd2b188c89df72125e382d323b47992d61d908bd2f02e3257339345ec3b04d63b461c73b9c24f3a479f053a3272a7992dae9ab849ec6d6667bf14b1ebc57a8aad5fbe6b33398e4ba9089ee2bd334fdd5f4bce42b89ed63c5c926dfb8c5e69cd6835c31e1c8bcec4890e55eeafa660b4c8ed2f4785cd63e2ffdce6979efe543f4c9185d1eaf15bb26c698cb8d66c9258baecdf638c51e5957ce5e4c64d8bdee390b35d48117d31b391e99c11f51bc2bd307dd1b1ad2c9b17982844b1210cda9967d6591d617cd69eacd6297b6b3a5d85faf960539c843e248d7e17394bd8e0f45e9b05f5f71a3dd5e5b2597f)
(br 135
(pk 8 30 0xf7a74762d02cade169c0a3eeb54f39671536b585c08ed1696d7f5e8f4d8c22f13c82488c2024ebc2f7209ad1b34c62693ce0d2724ec26b0ced20a512aece0c962151b1685d1a01359844f319074cda08eed4afa6097eaf835287a9aaf0c505eead4683d2fced2c2a1431755b461876a356e6fa69d5345e414d8873afce4c318edfaf7f36abda68346c4f00a75eec0904d69fa34ed2dad34eabd819b0f)
(br 143
(pk 6 27 0x387caf0a6f44d45794621ea56074a0bd9d64b6258f07d08b38254c319cc55e0b35e4164aa55e84303b1d814d69e879866fabdac8d72460be6c2e18a5904c6bf)
(br 81
(pk 6 31 0x445ed38a81d8e836cabdad51b1932674d68f15c02d30642986ce6aa3339d895644b3582174fcde4b339aa469fbe88c5e72f08b6d7361557dad5a6af25a74d659eb)
(br 145
(pk 6 20 0x1331f2418efb937a0b4a8c833332360aa768640e72919c965369ab300898a9c93ed7a54fc10efc4604d1b8fb6b4ad0c96d929634e94ad05c18f04d3462df)
(br 115
(pk 9 25 0x46932fa9e64dc12c4c314d3444d556a76dcc3d78af991f041eb23214194795c6157e3aa42bb1c022696066643e8b0ec19c161c968c0e15c1946c7f59345a87ec38812130fd59269fd60387d2b47908872446d4a8db598b27bd7ad54cd571cd219075e0720f204c9dabca5223a5721af48b4cb1c8d3af9a0f4cc0ed0ecfb69add2b61c962d539d4842c1369e9eae179465286a611224ac4d5e53864daabc33385276877944098496940e625bb055ae318aa4b253acda69e81d3a2b4645c79254321511231be1969e3853324dc09bebcd3056080f37965e58ec0908ed1ab110fc652cb72abd7a50834a551bd79c33745a7e8da7080f795db56a5f37db26f2be25f5b08961e2c5c8442b9a7950704c314dca761c31b32169d1ba914e8ddb8e54c4aad37d675e0f7b096405b2879c92b312f4d6597852ae055c35e2ca52361635968628457ace79a2f)
(pk 7 26 0x15f2fc768da6484b28f1710a6476c27d208fafbda79372c4c9f28ec5528d5c9e330c7d6f1f41c34f7d4a223ea36594ed78b246f4db29e9da40eaae6f4dabebfd6128aba8b8f800f5e79f8a464379d87d66e45792afd1f9247821d89b3c2d5179640b27abc6401c14ea537a7f0f0462f1d9c8cb04b2af37a5864bea537a6a1e2d6b))))))))))
(br 177
(br 97
(pk 7 30 0x7cde6fb90898c9d0f8b545f2bf15309c6bd87148c5922414b295e468369c8d4257c3dd4cff2d3c6f5313f2c47aa09c9168e67704350a090096c622e0f995046f4b1966f514521115c157b588dd5efb215d6412941fbb11a25364b34e2fe216f14398d7e66ecf250f8def79f346589834099129983e5e135e58dfb20b55964f6eb4d5db242e7fd7)
(br 174
(pk 7 24 0x33f8bc8aa5daf71acece2b2c3d15d76c90576b8ce2b5dfc12f5895859233179c45c0cc4d7817848cc04126d4af61c5f711d0b9ec945764ef38e09d612e9c54df36d9b55922b42dfde57b8cdaecb0b8f8d67f7babc575d8253765)
(br 116
(pk 6 25 0x5f37699466ab3debd7b8c5fabf259c9ef364d7ebdd7e3e257f37bc88c9eaf0089446ca24f77b6bb2cef)
(br 124
(pk 5 16 0x3285e9eb4d875985c24838d9c51362f378ca25e44b273bcb262d926c9e1f31e64fe7b)
(br 102
(pk 6 27 0x7912426fba8ac1b8ce44f579bdeed96b84889fae9b42e64af2f29e7e697d5e03d714dd1e6456978d5cc49b7a3f67a8a39e9a1e0d04809645215236b915b0e292cdfe087d329a7f)
(br 135
(pk 5 13 0x6d43ef596bf578557e29f2d9277c9dfad75ee9c3d4f33fa7ed5dfae2b0be3b3bc5e7b)
(pk 9 31 0x5250d51912fdc02a629ac844592a2ca696a33d929646b36a8adf906940cf8cc8321614f1ef45e8cdeed905855283399165b29939fdd39de2f1ee2f13d5f965f9cd33ae7b31c7c12c7daa6087f8cc9085e25b7bdde28154cf60555af50646e09e5148c45564839a4cce93217a6e3d9a7b0abc43274f416bd794a0bc1f4b315819834d29d3ada816653f489e494169d05e9173267a4f28461732e910e9e25831654c2f4dcf13d4ab9cd2c0be3415f3244b111b333f0660caf0b185ec59d6a265652c3daca98b3831ce8125a1165ad5821f3da3f3092c55c3ef985ea9eb301ebed332324455373226464294ef08964e9ea6f55c3cb324210d8755774a55ea7f0f02937234537117cd02d229995f1f2f70417c9c597b07d829698ac4cac87d3f052ae6a3582879a7338320d333b1b199324c850f93cbd6a92dd6ab0f9ec834ad3d9004468fb5462c741a5604a6bd07dec8d4b31c95ccc7ad34fc9be8a0ca6567ae14ea6e959b4d5eab252c93ef2cefda0b22a52a6706b7da251f718b19a0bd4c9b82cf19a5e4d630976ec85d3672f2fd3894d34f7bf5453d87d2daebf7f)))))))
(br 172
(br 87
(br 153
(pk 8 28 0x717b14bcae912df92d9c0239eaa5f469d758436d4e5d26fbca3b5780496ce59197526f1d34e20c96a1dbd845b0a7407a323421be87bd87ae0ce7354dfc73548d2c37f4ed0ea9e4b16a66e95491ed417b4d53db89b528887dd571170edc5b5058d5c7ea72234b825b06a4de2ea0763abd70bc2d754d9966f29485a575f86fbd9a1d2b5df3593287629ce51d0b2307ae4462e5b0c8f9d45a8fa11e29b05b3a6671462f)
(br 181
(pk 8 25 0x758c37d05a1e3eb912d4b4e3b7907f38e648732eab5dd261461db1d5e22670643efb361f51e1c7d9a2c918093419111788e8463dd8a5e56637c77965b6aab496c3a1e010ec5e4247ee3e996d33296fab4eba1f07f5c9672af24aacb205a57b9350ab583c416f5986da82de574b1dfcd360abd8734fa4fad3238355bc66a56717f007f13091de2bcb9b1de550241ae91d353f25b5abc84339750beccb35b05f3cc6ff8483fdcea0254be695a66f2ad502193f8f966d3b8a51485a84a900ab4ec0bf894ef7796087c475b55020a399d8355ea965ba5189)
(br 174
(pk 9 31 0x476b0521c13e27337d9650ee936c3da7753b0f4e3ee6dd76c98d755e717d6d4e294ca78766aad57dd982e40200a6a3825ce99abd76d7658faeba80521c3d397b95ce2d739bcaeabaf20123aec5c9204d9aa7b64f7b055edabc88ea6c57674cdfc30c32d5487eada892afad1dbdd0f39558aef26d1f2b5fd9dec9a197b8bc251f4651ce442adf70bc1915ce67639b8a0ca9c0beb61e15fa423bd8644c7211cb339b4ec7c251e921c3e760af9921e56ea47bb3f8395ae256986e2c24582ce42f0e2eab68511c16a8f5bee0082925367d0938a7bda8324dd4e05faa30b9e1cc1243a2ce6013d81d2f84bdd3587130288f5b76713dc2f487624ad852fbdce596ad1f0add94707a1319097965aed3305f507a07c4dee145a83cd1f6eb1d88351e642daab4e612d365b439d838fbed26ee624ea95a7ba6f96bb07dcba47bdaba82780e21eab6a177b84c872136cd26c4292122d4fa763c85e71ef345e396aab40e7b2b493eee91f643921fab6a05e70bc4fb3de769bb207a3)
(pk 9 34 0x3b25bcb5c23196d6b42ec38cb093b36d1d1de588eca6b8939e209ead5b532cae41b56bd34da942e7f02cd5093b23e385ae1c0574e84e6d8ef8a66f9b0e8cfbcc27f4d1fc1c2f75cc3b4bedf31fa98e13df5ec6f8f8a6dacbf282483f1c13b477d226e231909b0e53ba5d4f6027948e6d7176cf78ae45b5d52ad37c3d32bca9a5373393f85c3b250161d08fbc9fcbe0b795d209a9d2708848df96237d1784bdae27d266238ec540835d55a3b534fc53e91aa7a2f0512c45a64a7bb28ff74daf62390e58323eb275ad81361c46f6b5c4dc5e9b253e8d7888d949fbde1122c0737dd7945332e382f7de1ab087602e6472dba87eec19308771b05fb47df7056c72933ef49054856bae8d5e597c2f1329d1aaf24804ca4a129e94815c2af967623a7bca4d0789e3e9aa1fb1c536674b6a352323bca732430d3d4e8d52074e10891c2f4d0b26f89355be7b5748973ac14fccaf2d68b2de4e82fad42324bed52506ba566aa1d7642a90b8f8f6b60f9be520a4e6458456a1c50e03dda660d0bcb69a7d6098d6659bca73216f8b352ba4a010f65f23749de7))))
(br 97
(pk 9 36 0x1337dd33fa74b534b25b41e2938bd827ca0f96624c7d23e7a6d51902de29b34decb627be907e51f75d351c1f3b35e651a4226443029d8b53330c1c0adeda9a657790238674c3faa3b4ad36faaf9ccebd73f84b6a2ba751a39925d5a784ab9ff8a75abbc23de3239d7c7d9b13ce20e0cf90fea8fa7639894a1da14609056d4b1234ce08322e4b064c354f78aab4698207bac0e728edb50bba4b25b149be11795661cbd229139c7291b6a9d30cb2190656612d5727a178bcada80a97a429ce9b7d025fe7080eb61ff3b7d783e07ecdaef20729d455791a504ca5324739bca087d28d258ae6f26c5d827fbb1c74c97dc6aa3091d964f6023e89ee4473eacc23f1319edd4e2fa422442964904ba75cd33d93c3bda846e2fb320a746f258964b6077d3dabc7d1f795662ba349223a17ba53643e2e2523897aa8af29663e4b4c9c83d2b9bd1aaf6b86fe29217bb1aa9d4ac1cb2f29bc84327b0911a3e7cb118492b5cfe091f28adf0f)
(br 102
(pk 8 26 0x468d29bef2843a70a66eab8552c771379ca6cc72ee365fa39bc0e0b4f727b98643e0b5a6984ee12d8c6b211c4c469b81c3b26f766f63ea8d3df96670babe82ebf2d844de8d4daf047aabb4d785e57d87e6589f8224bf8195f90965ab95af6c1279bc040cdf596c715cb60a241f290e25a737b907aff1c63d731c49ec192ff8849ed768c464bb238a3aec9b866d91483eb28dac5f53f01593737c5a1da3f72b449ec0423f9093eb6af2a8a29c11661e23965c42e9a1f03afd76e405df5ccf6bf0f81c229a6f00d79c4e6c7149edfe0c0db498662381ea93f92189346d7626fe541ed31486846926992b2c3ea90057faaf28ed8e71bb7d12f531f05366430c078934adae9a114d82cde070921568c87c1909afcb47ff28f6523b0d6eceb3fb9e7)
(br 111
(pk 7 20 0x2b4add3dd2328daa2d09844423e07633aa95e52c96c5205d9813465b2c8a566f60c8439f9a63a4855ba63e7b729d20c85256a9bc8acd5c70c1ad25194ea9cf9a750b0e295982237d324a158e5926ec9bc6feab571f04b6432f63ef28139ba6369d0959966e53795af659ba51b41e77a637877d3d7b4da731d844a75faa4e94a2f1ec52429b759285e137f)
(br 123
(pk 7 18 0x1983468ec199922cad0a502eb36a6e0d39b8a54c9a221e9366cd5d90e634f782be9354e6d2cbf8eaa9398c88d24fa93abd8e7274abd52d3dfc0e7876932b2941af59aae29484ff7e36b64a60f4d5cd0f0d4b41916851ef539aab34a26f8df844637df70453552da749f5fcf75fa7e9af25a6f1f4e2951884a1c1926b0fa89)
(pk 9 26 0x119ee024283d5e711f26ea4dec70a7f609cc0131f045710c7eac5a832c4c3308920175089843efa1233276f7132faa05ecc14b26410e3646d5d8e76214f329ad39d0819393355725a69fca4da78985265f326789bdcc0b6cc9732191480a5ad3d4e0d9b513514227337a0cd768b3997bdf8010a246f63967ac9a237d3fa74b2879c9cdd62e268ca7e48aac85a737abcfe3f890fa8c0582594ebdd0f3939bad8c462cc7cf646d530825fc9572175867688def7e1716402becf6177bafc8cfe191ac18352dab1848c61359e97f823a8ece47cf60b230385c1a8313e64f2c70c84336fb9c9fd24c39c4dbaa422043d75844b4b2a90bb1c497f4d89ef760aff4f0b5333a389696c4abb5763cc80b097943283f4d7b7e3d8f10ca304ed4e2f6237141e194e8d41ebf89e3f888a4b6592cd24431aafe1af711a35cbe80ff12cafc1a9b23aae7b038496d270caacf8ee9e87bdd36bd28a724b0e297943e7b37a6cdb53dd2d931883dafa46927c9c8335e1f49221a6c97822b47dd5dac12c8a4e50f7498c040a4f1f45ce6eb53))))))
(br 124
(pk 5 17 0xd6fbc4ff7424158d4e6e02897906c2f3552198b3068d0abd8443e99)
(pk 9 31 0x842b061af831b69e58ec333de1719101785aa0afa4b558c73659bf1a6fa941ebf8278cbf6bb888832de062d5148296466fc84ded7468442e7ff20d3831965bcbe84355aa7a66d93fa3422d7070197d096b96bd8aaeed25b4db5c24b2fa3e5f8bfd30fb2d1a07caafdc4327b05af82ede7f07f3db2737198c2306ab2595fd7eb19f820779f7efad608fdf51df339968c552c75d986ab7959659149bd82923efe865a535cdbadfabb0555a0d92d3804da929360f52bacdfafb5733c3116a3d3c63c09a614cffd0325b4b92658627341a30511838a4ec4a57f3dc52f4cc145297cdf69d9224cb794e7760ca3f7b7d0193e9df5b781900e78e67be2b21dc3c122e0496df40e6b69c8d1a11258faf60daa78ae17d732c71bf7eb574180557a66b2137a343e9dcd8ae4b088292e08920702be964d60111f04cb1704fe84a321a23f07094be5918bdf908c48461297adc61146a6c5711a4bc92c2e597f32dd62d149ac5432a3ae315c2e3f742fc485cb297819eb31dd05f64138efd3ae35064f39b7d5d87d564b0892bccd05949194ccd60b47ec387cf62999))))))
(br 98
(br 117
(br 210
(br 94
(br 120
(pk 7 21 0x3ab3cc7d4079fbbf2f9d655ab8c71a3aac51ad5c7975b370701f8a7d86f1710c07f71bc2cf2947fb26d62c82d4494d6634c92ef41f31aeafb831ac5bae4fed077d177c9e59715e65b57dab81ca2cddae75ccae9fee4244e4c7e49454c0ed7eb5f4c173923b88a8e769ac5a631cad89)
(br 100
(pk 8 25 0xc630f1b05c66ef8a335ab88e0e4f03317352ccfdfa13d8163a64c2e9999397c718c8d91b1909e71b9b2ec747f3f7eb78cf9a538b433da186682e6a63b3236749bc8aabd36ab5d9bcd272e4b18747da07ed3c6b3fcf7eab485ba6510ba66ee0b5b58f7736ccb4dc858d116b1dac19af346d322ac927e3ec5ad309fc6e7c4a6db5df7e98e9f78563f05d0fb646dc9c9718dab965b67ed30baee6b3936cc9b492e63a94604ff3f9c9376b24b5fa59639bc29efcf319d92c58ed3d799fc6f84af327abcff36b2246f932432c637cdf9e3b9b5292b526edf730ec98fe89276d64bf4b2f777cdec76056e19c07e60454fec76d3937bd82949de5d2486f986493db984a2d55baadab9cdf0e6d1567a708ce7e5bb3decda2192cb84da3b4e48b9919e5432da2dbba441749c076936353)
(br 50
(pk 8 22 0x2dc095b16acf75a204cfc664dbdcb217ca9acf75302d799359e9995da2efb4b619990a655eda6154d57d6e9e3ac9bc98c591ecb8bd2ca8b3e7e54f4d67ed393585f25d4cc64fe6da6de678de25ee99693106f7ef8d54c978daeeda4169e9e08636f7ce493cfddd28552e534d3969fe95a576b4d9e1764cd6630aa53f8f32724fda4adc992b19b4c48649fa36f307d5ecf6387af70c85894e5ecda82237c8b3b65cda9b3249d934b87b810576d9747e6b3d82d5ecf0be6d67956f3dc37ed2a1e9d56c93a5209b666ee91)
(pk 9 27 0xc989d320b029ada6baec9cdb7ae2c07e6d2549cb42d7b36c6c30896989e6ae8d2c4e6e84766fb463c09a6de8da4e1b289ed9edb068fc0e43693b03a7b55acf0bcc980fc2187c21dae9949d5edb36037b4ded26c99ec9983f9f8bac6175317a596bbc5037a664497c84337cff25891ba3266a7ecfda06d4c1963970252ec99c7522a2175d13c96c09c8dad39a122d0b945339313d7482324ba992ecf7b34e6c93a556918c634a4b6d18cf7e74f0944331f68914b92c6936f6fd1dfdad575419ec5b272a638489e67a0c3330cba6a64132728836e40d953ef02d28c098f4f39ba49d37682fa683343ec4314e363c9c84f0783f4d30b4d1b501fab492c2c98c33e49a37dbf68e74cf22e2d2da6c175318d2985cdc4bb1d23843b0ebecef0cbbe17d1b69a09353fda7debcd1a2d9398cdb9e7917d32a9e154aba31d8db4f4193f4127e2e4ff2631e9987499a92711606cf33849aff354719bb909268faf305fa26d2d4da55742d394a5de91d2e495b40db1a440de9e06d87dcbb31871d6363a64b16b86db405c96c56da2f8366f16a6c64db811c9edeecf6dbcd1fa4f773576b))))
(br 62
(br 115
(pk 9 29 0x919ace41852eb0a5ca636954f0bed6abb8733de2b9b3d46aeac4f60b7ba8937248d0acf6ee3a56224e2965dcb12d25f1f1d391b66f30b5d7993d4b091b492b50a7de9fa670e825b096299e46dbe6d6a2a90e0577757c189661559fe4f47c541fe99726df7270910587553d7781f93e58815c19caebc2d3daeab5dcc28d1982d0a6f46aac169f21dc754f670be19e1cf087161876b59d5617d2ed6a19aef9e77c6f7376b529af40a335ddd2f98c80dcd278ba4f52d85b2cee2b27a4f43a2b4b4985f0a66d59de12dc7659e72956a0c8ff29ab0d907eb5133297ccfbc569ab938d99aab40fdc56ba17d8713d1acf3ef7babfdf33c18146630e48998503753cb40da99a86a6f5dc5a8fff091ce3525f70e8e7dc735f4ff2c6716a93de613d1d8e33dd2aea1d8757c6a15198e6acd9611b34592ef821d58646af0953272647fcbf4ae8c33842a74a9e342bb523819cfc8f8e63a36f31bf9cab13cb46163a5cd1bec94dcf1924b948668b1d760cd69fe5d3b7492255aee27a66ba4b357cf1af7cc3ea9d37a5ddd210cc8aaf6adfd60b33d0ce39bcf6ab31e6441f34323e2ca661d389ed525937d3f4f87c93e4a65e6e542a7b38eaeec95e65dc285605683af1bccf9a0e39b91279edd41)
(br 124
(pk 4 11 0xbaca3567893fa4e727b03a7a99)
(br 127
(pk 7 17 0x1cb2da4d3d4fd1a7b5f65db88665eb930f9e6ba2350c9819949d74df349a97d67ba0d9f5f191d70a99f96c387d35275de725f2ee6858cdc90512d849ade49f5c0da98c69acab9fa41f1bd57d765c5ee4d7934b1653881bc94fe6b1d564b1b4b3f58d553c14739e67a6dd26d7c06cd4159439a8c6d7893881c3e7b08672e96ba0c14c6657f)
(pk 9 36 0x4ac0f9ce72cc8a34cecaba6b0eea293d80f66bdc7d446d2293d8aba894b9fc1f0b71d07cfde14e11dd1a593022785acfdf4ed3eebcc9fab4a7a999a4dd5c7d071f4b62a58b64a6c9b4f34f6b24c31584d1f5d99bb02fa18adb2d5c252c6bfd5dcc992cb103c9ced272af576ad0ae64e3d1289f51b8119337572c98e995e65b173ab24664f41dfabbcad49fa2c077f07ca392074f58e4772639fce6ac074c832dfce4d1fc25e12b4bf634f60ce78ff564b33ce6ee6b52becf48df63a87cf303774b92d56769f0a4fa4cab6783e272c35b3bfaee13a78fabb8e6e7dee8655eeeab679d53ec5f7abcbe7539592aef419072eaaf54ba9729e1c1913d5f2db24df5152f87d7b443ecba58398d4892caf9a1fbe599fb1d9f35bc56933ccf6b3785d562ec73fc25d4c9f5c956fbd279e937240ceae2a9a2964e726f7cd5c48b4d7ac2785d94ba6f3994d53c6fce6f829923b9d3d6b6c74c9641258d13579e89ee4ba58e0a472cfb99c1c4f9fcdf087398b5da48e1eab4158ee2ba25de0bb3e04f74fbdd78249ed7c193fd7))))
(br 38
(br 115
(pk 9 39 0x25eacf6b6993a56e249cab0e9f827e7cf02d4e63a290c5655db9498cf9e06c47b71ddd5df57dad58764d59a8e71f86a538cb4f0d54c69c9c5f2fb27fa78131ccf03b78a8eef7719b24e5a93fbcc06cf9aedcefb1bc5f14b6a63a18acd35277712764df68fca7792567a355f1ab4f198335dc7629794fc4ccaba8487dc49c3ee7b7cd1f82d6f276059e158bed4f2c56911c22ba64ab52516abcd3f65b640cebd756fa635643325328e67cf32f8ada797db49ac5773dc9fe12eebeda6c25f64f5a6bbc9ddf785cdc37ddc378e656ef9c58964665de6ca637e792729d58334bd677d7dbaadd81257957dc4e95ea6da6f32e29c9e49d8493928a68a5f693d124f330c9270ac93864c75c6ee1ab0f1f9775327a35cf0a33b8a6d744f16aa03f6934b8646ad6ba6f99caab2eb3edc699af9056cb24eb7d924f7775823a74e1c282b058b52ef59c448cc37f3b9817325a09e33749db5715aef7eee3502ebb0e23f472eb782d5815cddc82963a24f7d86d9e49c29740b270584316acf5dd1a33036d3353bead2056bed49b4f3ae580de9db88719b81b5bc9d3205bec95a83f7d84a895fa79c16d59cd32baa2bcdb2e61d)
(br 127
(pk 8 21 0x15e38ee757d53dd74cb161de4e4ea15ce93bc9cbd99e2aa9e0a69d7bccd9d796235e149d3d4be7beb579d72e533af39fb9673742a677b0c9d65a71730d54c5d1fa267aee64d375e58382183b8f59ca733ae5c5885cdece0705d38aacc15ebbb33d9f0e648f93e2dcb2ed7ceb29b3817a5a7fe93e46f10fc9efb1878df725d369957dee93b026f3965b0fae790672463e27b3aebc7bafb2c7b724b8f7ae142bef7a51359a79ccf3f319ecde49f1c146f589d79e3aac4dea210d9ce55d46cb9c89)
(br 99
(pk 5 17 0xcecb1528a7c7d0eb0e97d325313c7bbecc99b7137c0e64cbbdd81)
(br 109
(pk 6 14 0xa7d28a7f392821bd9c7b482d7a607dc0bf21231892acfb04bbe3e5e6e57cd53dc4bd7b0ae39751c172403bd9747cb2a2736f)
(pk 9 26 0x2d4f8ee5f1949c1d2e5ec6929ab953d8de219ca31f133b92f5dfc901d7afa5eafb65f1582197adee3d4bdaf9c494df8726d9cde3b3901e347c26c2f2ede8d6761ce45a19a89cdc56241757da4cc0e7a5cc6bb936bbb79874c3dd1544d3592984f4a6ae1bd9f4dd31b2e164ea974ea23b97c7708d5dd9346be0a64494eb960cb1b572d9815902bdde86ac9929977a97d27299a72fa4ca2a353e3bba85a9f991784e4de66e27a8ace4face98f8f6c99cc94a78704f4be9cd38f92b1ce63374b8a47754af7a89f23f4d4159ec0b1d2e123195f70b70ba656259ea8d338f9d4b2e2764693cea2446e9855eddf398647b970a93d2f91a25bc7b721171a3fb39c8ae3e58a6474e9bacb1086cecb5f6958b6cab89e97c1f12de757dd39773a8732f264aebd274f58e72fb0e1213cc986d7749d5a4eb64d77d3c65e4cbbf5a3f39a5c947b1275b1aacd393a475707fdcc3ba99254c3dbaec4f33f2ce497dca26fad762b9c7494559673a61dba891cbef444dcbe192cb54b1065fd5f25318a990f89c51c0fba4cabb8b37bb065bceb2717741fa6e431a4fa4c6a5251c381931ed42192bd9c4b2472ddca8fb83dd)))))
(br 101
(pk 7 26 0xce4f67b0e9387c7b1983abe6d6347bfd712506c14ce255605559969f93f6833ee6d55bfcd313db4947f89067d65a653500735337cb7bb89fe7f33c49edb5d374da8213c1293bce385c1713c7a32dd28b1f264a32a082ffa2d4915dc15d30615c7deb71209fe4fc5ca2b7857daa9e4ca8905b22d4df8e1afeb4c73515d1204b1cd4bce65d6d37ba9323522e99ad7)
(br 164
(pk 7 24 0x3f838a5df37eeb6aa97b82b106fdf2537f89eddd38bb470bbee2f761ca6bd09056d3a2cbb0e96b0ea2475696c5231a9bc22a526efbf4d69feb036cf927bc7e0907eeb2c65dd6382a2cbbc4f37629f976be3fe0c0afdc95942dda3bead55a6d92486732a1234f1a3e5b8392fd229ed6f3f75c4a31afb2a996bd7936133527)
(br 54
(br 174
(pk 7 16 0x1fc2fadbbdcbb9e3b511770de986b1f657b4d45ee3fdf63315fc7f79756e0ac74d311c333575ed2bdc46133e4de5770cd1f6cbba0a61f6a44250d73db57d86d6e19a8ed4e295bdc6a75f2ca5123fea65c9)
(br 230
(pk 7 20 0x2c4a4335d2a49e97c8251c72db6a3f2ae27b1ddd2092a098303a5fa275f130fb525fb777cef96dc43fd246815eb633386c4a7a7bc906b9f69e5b4076733ed35b8f5843e936584dfee1e1d36b2476282672096c2e7c12972c987a27cc7cb75b3bd96e24b9d34755aa9729c5ec4f8b866efbe6ce0b92512ee757984a4c2f4cc92656cdabdd92526f3ddb41de55a4147)
(pk 9 29 0x3a5a6267e659cbf7506cb4b84f35a583f2ec7dba4758f8936bdf1abf5bfcefb2cf8f6135e4fbbc6577f261f35bbab765a5dd68e75849ed2e8323ba4efa91f43bc9949b2ce6e64c7cd3418288709f9eceeb27c1dd3e49709291ac03c1f954b82f118dc4d7ee0ce4a6b9e7375d89fd779e83ebb984c79fba48e10d93d6af0bebd0564dee672c532835e928ff74ebf70b1ebe24f6bc6611d8703b2ae10c16a3849f67faf59357a7ebb82bdebe65193f20ad577eb4c83531f593c35afbf789595eee2159772e3f06633887056ba64dcefa3821fa5d497e20cc49cdc53c9feb5e9dec382c19cfd93b50e83e973fd96f714fe9fa51af817241b0292b5fd7f8fff7389fe7e7e9fbd75e2acd76aee61c9f93f3cf231f5bddc4fdaf2efb42b11cc6c905b641553d06bba4c3dbfb28e28f96a633c660a7ae91bdf9f06792da056cadab0e9905a1d41)))
(br 186
(pk 0 0 0x0)
(br 124
(pk 7 28 0xdf3ec0bc2834c82cb617cef0ca0f61d5f31853cf669fd93358660a5fe6f2d87cf627a6d9365699b5498f9ed1fe653185d9e27a7a0749ca471db33bda6190596e7e4fcb2da5690c9940e5bf22579c920ebc915d)
(br 109
(pk 5 11 0x959363e996dc45aba4b92537b864f70a32381)
(br 145
(pk 7 25 0xb727e19a7bc41b54bc84f25c2d2a30d19a5304f93f965a67b5fa6535b29de2d13d7aa937c8e532515716a93d7f86ac7633d9acfdeb6b8576e49b56fd6278ae3b679deb37e8ee103e5b56e28731d1dae48cd0369552516b1958529e1ab692d9e3983f2e15e8a1d5e865741734cfcb5dc916ba93144eff2cf03916c0b5c99ed0a648798297cf24f6b75481e0f)
(br 97
(pk 8 32 0xabcb6994c1f7f0c9ecc389ecb55a69e106d964bfb53425c73c95a89e9f30bf60f33e6c1d8125b261985f753081b58a4e6b12ebe6318f899f0633d56aab4d89e0b69364cd66dcf340d9d735064ddafdc9127279b499665f96d41d4f3ad9db5fc279e1cf1213c074dcf49c55fac90ccfe83091743ec16e4f0f85c3d157eab49ff9dad535e131b8ac967d49dd66164f4c0db6803a3e78ab0e730fb240de4f385f1b4a4e19bac2e5a65a99a67f1b489e9a6b299c5621918ded94d49e82d9258b4c1b1fd943e1983332b5807659a8662e0f8927bd6da64c9d299667d34883377)
(br 91
(pk 8 34 0xaf985273fd7a2ac07e0b349a4e976faaf6add8107e6db266d1998e3d784fa37d6cdaff9f8c2cfbcc9fb199ec70ca4e30ed4b7e86fab0d8ea1f69bc2e7d64dfa6140fd816787aad227bb4278cd53c10c371a63956560ccf0b84fa9e5a0ab7c971ea6d9f50e85f64cd90d9d79ea9e24eb0b9f5069c23babe6330e995f20f614db0cd56146165351b435152d91d661221b5aaa59ea3adf0f45b994b8df5927f36cc64cd5b8ac99c99a677a7db4b16052e9c2a36d36c52cf31b8adff9c21f7d6ea9733749dac181eb03bacfd8e27a7a77984de0a6ac940fd76213f6b8ae6dae07f252ea36cebd37ea4ecf1dd3663715f9)
(br 174
(pk 6 18 0x3247b678eeab4c89ea203a504e499e8b017cacc7cdf658ab888e0aeddda493bfc365ba5658157db3e7e2a05199ccb7f093f9598593b4173999ca587253598c8ec9693eb35)
(pk 9 33 0x6f1628341e7175d59876956cf7f32a1f6379acc75f33d5614db9237fea34d536cf714c81d2e95a8c3664dd4f71592b640b5f419a85cc6cb49cfad74f5937ee9aeed5c4f4abda4b7840ae99b357b4b6efe73e994778519bd8aca66a25b3d841e61ac1ec9aee67feab4861f68df668fb36c1ec9162cdd961e96c40984d59eafada415abaeec9bf72199e0d96c0e67c69bcca63052dded7732671599567389ee7f58569976d36e764d774d8839f6dcb07a2463eb6b93cdad3938c6a7e4cb1ef26910159ff429e63cca3f2982e558b167febaf39fdc42f8ad2d675b1abe20fda99aa7b576c9f4d6630a28d7cc7e454f43ed1f683531aca6ceca6a309620b2704a45fe1620393c93b182a355603a8e7a0c633be7f4bac8efe403a938fc59530b1ebe20cf2431f5a66be47ea29e65d96e2995f62ac74f2cf31aac555f0d86f49eac6f9b2ad2c0d85338549fdf2ac66834c98f7984f53da41b29acfc4bbca0cf2c7ce38e9527d64218c7c44fd4983727029c6dd5af0a3f38f7c93a98dfce67190a73cdc7ac37ced67693f49c9394c576abe38ee7a0d1fbc83994d425ef81bda7f9de538ee8ff24da079947))))))))))))))
(br 120
(br 218
(br 102
(pk 5 15 0x5d7f9f5aec703bdc555a9fbc9acbaa660465526f)
(br 54
(pk 6 18 0xbadd8d461e83d1f81c630387c25de79b311d64bac0bacff5883f7622c738ef23857bfb4baf74187d762dbe13ad6e5b96a8fcef9f9db5d31bf5e42c71fd6b2dc478ba7f0f6f)
(pk 9 25 0xef8a3d73f0cf3f6b9cdfbe77843836c993ce9bd2efef0e73fd260362bd37d8f68f47eea57dd5aeef2a6fb065ccbbe903976e93bdffb52a7f67e14f4bee2f7391ffdf09f745aa651f96f4454c0fef144de4f1a4c645d53c7fdf62a7bda9e7f46f5115631bcb701c9fd29f62eb94bbf4c651da2483f3be191712695b89d2e5fad26da98d1f9df2d743897e96b879b4cf5baadd2efaebb674ddcd648c3cce54cffbdd6b31b67ee609fd23ab48731503a887daaad58ae36f8eb2663a6d711905accc9cac7f848aa386d0d85f0564f7531b49afb51b72d236ad75639ecb20b675116a39779bc098d91b2bab57a39e243c36f2321f59897e9107ee544a6ebdadb8ce321f57dd552e28f0b9521ffa94f107a3f4ac8b75878bcdc9dfcfb495ba7ac0e39bdc13b43b83c72ff36a0f37dd40f7a3233edfde6d3fcbbed51c8790f1560769f30f57d9292cc6194afac2a8e5a244cf3f05fda98eba577e447a5d1aa923af4c6af94f6afdede7943c14fed91c5a92fb9a654476d228798ca7b52588ded82db42e632db73a4546387b43897c7f6db)))
(br 226
(pk 8 32 0x3be5936957e946e849b5ec3e077188e5a63db82931f4fe7c9fbbf6e095694acc08c84f9780fb52cd226051c15c7c1659da4bc2ed5239ec33c62eb6f7d2f2a27db4a915a0f1d81ca7395db02a2a3f71f48d629f38abad2b29a1e2d7f4e9599db519f2d36b1c7619038a947ac1374ff739c2dad37196576a28eed551243393f65e9f8f94c3b895ebdc54169594e27e5e3259a44197317dcfaecb4c7470676a1d82d4eecd8e604c61f5f65367ad2eef5ad269e5c9f7b07a3251592887d67aa47b7264bace3ea2d3db5288583276679f84f5931d4c8d1733952eb8d8fbf7988b2e93fce87b4d1aad5b821ff52e958f94cb7e9152dd4e2c8e74464b72de5e8e1db54f6191547ed3f6ade09fdb5d2ee4ca6a965)
(br 186
(pk 8 23 0x2a1f0b55283dc66b1e8ad070fb896ded5e687e99a6faea77cbb817f8a6a2b79798dfb45754fd126d3b4980737d4eef3780f1b4aca62d47e9f627c1cdead169feeab638f6a90e734ac2b078ece57bb8a7e1feb01c54071901f8b8c760b5b81907f7754aef48fc1f418f4545a3b0b6b48ad8eed91ab63bfa9c5acde257d9f5e5ae0e6b6aa0db4d3e75496edea2bbe594795bc6c70acb80fc42df71bdeeff0547a758f1696db44dd883c7283b6e747bddc4539511efbe5c3e14f41a0fd2b2fb2d3bc12bee3fb3)
(pk 9 26 0x29f3bdcbed299d5a4d6d72ea65c8259f2668747fe479c9c1f8a76d265cafb1df63b771cab4977bb6767f58c7ce53f6caf94e77f6db487b07c5656a2077b82c1edb86d4093ec751faf5db27d2beb699de53be65a3d85c3ea9713585aa2c1667f5be683cef37b69b7f7a3f0b7b69111fe59c914bff452627a6a97b892f16c53fad5f4bb4cd27db77e7dee0b3aedc35832441b9f9d63add38faceb9fb5ca3b47fcc95065c4571cba3195f7177a87651d72f69976cbfa69fcadc05f8aad8d81bb4fda6ad7f93fa272ced71cbb472e3bb62796e8b31c33e456ed5d471b6887bc636b931946e8b48e2a7d6398e17ef38456974aa6ccaf7790ef68a1cb55253a0f0cb8839a76aab45b839db5ceff507aad2d11ca82f8e03f138cc9e42cd718c4f180e722a139c3b63b8d9f680ed7799b4a23254f18563c25d5bdcd0f))))
(br 100
(br 115
(br 151
(pk 8 20 0x13ebd4bfbfc6f983276ad678ae4be0c9d9493fc927fa422cef1c77c65d29f8f23dc6241947ba424c9e383c3a4af7d1eb3c38a697b72eb3d9c558747bd8323b070652f079a813969aecd0ea72383295b8cdf54922e9efb0e72975ec19b7592b4191984f67152cd1fb94df2670f63cf9763cc7938c77251b2cfa4687c3a6e530abc56390f195d832b39f0652fd2687c9ef9a627b39850f29b1d568fb71f)
(pk 9 27 0xe53f29b1d2e3d92f3b3dd52f78535c678a77e5c4f9eb993c6ff18e66d2644a3df78a9b67aee73be14faa1cce9f9e1bd636f3ecf71abdb6af43d1b9e3a5a9dfd3c4d94af576c9784942ae95c9c099fb0ebd74bc210d2fcf9d23b0fa7cbbdf458d359478b55ea7da75692689e9f6ab4f6994d5e4acf0cd3699cbc518d67da8b31f69ce6f095e27cf1d395c51e4a5a2cbd950da43698dddc03952eba5df794dceaf9d327604e46a159fbe60aee55f55a35a4d475e15e8a9c6f23be73f9341c07e92792c26c6c5ae62af8e9f7bae9c5213dee9b664b36bdf5f6d268796af0ba63ccee37525a393f7925b43a3c5aac8352ba79450f1651f3c16a997296708e4ba27ddc3a5cc3e4e5dfbe2683ee6487cfc71a3ac40709e248101f78e16a5e9487ac90f2ad3c1f38ca9777b2c81d339c3d9e11f2ce743d5f25a6d1e4a97b1ebccf2e38f3a9de605447f79791ef74693c9771a6cff4cf113fa703a899badc137b3d27e2d698f8d95e63e96599d31b55a82796ba5676d2265467e15a88e15b8d4a4d0f83ca919bd15928e38472d0abfc4f2cd9b8b51fe1266ed35d8d4f579b1cb21d87c5aaec1e919abb92b4f61))
(br 163
(pk 9 26 0x2eed368741eceb761c56652f48737c7761d339fa883ec2bd27ebd24e53aeebde248bc5677323f1561d7acfa7853b50547cfe4a2915d0f5d8932d03d1dcfb38ae4a998a5457ac386d89f968a4df1be32c71f4afb86a195d0e777894d9c1b68e1767c7dfa99af43b2ab6155d47e49d9e9924dec08e54a51f92aedf361da7598c0cca6f8856eb98335aa04b6717b2042a3f465cfa87b1e8ecb3b70e6ccb4c21dd024a2051b750556464d0e9b5d69fc42d5b0aed7b61c8faf379266692a56aed2204e6bd18dabee2a126325b0647d726349d352f51dba548b31eb95e62a204e6d55de775e9269457994d9dfa0c926e959b0eb7edb4f33dd33decf27b4a549cfb8b7e2c23eb8bcdd8323ffa4d5a047c478786f8cadb5e97beee92f739efa79533274f13899c7deeba93cf4bedef029b8f6ced55d8a48ebba5e83f49ca747ec3a7d665b6f)
(br 91
(br 78
(pk 7 17 0xb37b87cc727a7098e85bc656bbed8927e911f024db8f01f9277f83d71af32d91c352a614dc68cdc5521ce5524747ed946c2566de0d96c5936f711becce6399a86a5b3f970d48e31a35bcc2e37ba58769c27d066896ca2242b2711cb50f0af4855bcb31f0678fa809afb3cdef0a5a6cc9abe2193cc9e8d3c27d4ad5cdd)
(br 70
(pk 6 21 0x13c74a947e24198f9cb3e4fb9d993fc6715a1c19de668751c907f0e5efb9ad25a71b705466320667d1cb329325c559dcc27c9fbf3f09f1b31d)
(br 97
(pk 4 7 0x1eee6352225be9d584b167)
(br 187
(pk 7 21 0x2be0b4a85b92e959980fe5ccf83d8e748f91b32913a52ca4c1576cb4322587e5cb274f19dbb37d2ae6ecf7845b7fa91b6590f83e2ae2f0adc32c2236fa5aaf324e963eb97b4a6c0ccb967c8c22baf3156059b9562ade992671c1764b3c969e966b6a97907dbd36c7a33f)
(pk 9 25 0x5d9db3eb8cff37c6dee0fb96041f27ca8b1318ef9c19c1e0fb370dfa6322db904e1c8ff0274f1192c2672aab149893e82edf2e71cc824b4158f549bd9ce527b3b4ef0af325bdf8cc97fb1d3264d1325f46f23e046727b3c53c37f48b42dc08f8afb7bdce60e385cdf312efe4b027fb1d32cebcd9e7dd0e639bcad37f184378533571b10ec870f8132f6dbbeb31bf8e0cfdc1ef1a6c7df25b79cde37d5833c9f6e7e77c0bdb72741e0c8de4bfc633327be16a2b7370a72646f570ae39a4f0263a592ec0fba661e3964b1d24e76cde55c9cdf3998feee33f1036e0ccedc6f6a51103fa3c6477121f2e51ed90f2d177c6e69938cbb1fce1ee83e3d9dc61f8d8ee6f5177f256eb323cb3067bf441e969db3b38d653277d6dc4ced38b42d8fe904bb6d31f33e056e39bdc21b5777cc6d36d53842becbfcc97d33e3944ff2ad5b50865b63a3ccdd6e8d0f865bedb1a7d2b70cb89d2219a7b53952691)))))
(br 75
(pk 9 25 0x1cd443fe889064c91f2d2fb5333da6f6bd4c944b699faeb3db5065220fa7d9c65a7ebd8de7dbd03d2d39a43e1c73992ad0e3c3a627b0293b8c40a815e84f398b440af6cce3132f0643ec9e902e3ef29413f2521cb27d1df1390ce9bcaf33fc2d6fb752c96c13d9578f10f9f195719170673c9f8b70e61c6f655fa4d313e5e7499c66644583fd2514a8edf41f0b8aa4e48a50430ca0f5da43b6a471da7d9563febd9eba0875a63392c8edc7c4b74fb8ba494d8acd337a5d0f9bc8e4ddd5877b0c774f61f13cb6ce31d7ce55264f93a87d31cdebcced3fb674b785afa274e79153960496e976d9e9b1691d7424dffee0b8f7a90b59fa269bfc7fcc96c7f955d1cabe7d6f2391fa7c57246f4bdec1d907f4afb51d151f64af4b1ce28b92709f4e41f6f7be9d3cccfe4df2392c2d1f5ccbd52169cbbe4fe49be6f13c970f2cd45846f5dd312e5)
(pk 8 25 0x6327dba48b35b8dd4fd8e5da23fe6527578c97bce35a531cab53792d2767325ee5caf3fef437a4ed94d8b4964bd55ecea2246faf91fe4674fb5928b1dc57a2d278ce24f6597977dc78c6bf7392e9ad9de13183d47b79f4b647b25ec9435379abe16786aff67479ac37b9432bb64f7c7c9f9db1716b3b983e6f1bf551e127764ddc497dcc8e0990e676b6d494c7c6f71bdee5deeb3d644fc7cab790bb7a56ac08564ee2603f6b3d9576d8df7a35f19758c7d5925cafdd3596495325310c64b78439b053c48969cc48c9dfa9b4ce9f5393cb4f33e7e72990860c8e59ec9121e98faf5b53f9ec6fc7ce04fb774a7ccf79afb308f9ccb6ea5a675dc944ba64ccfcbb9efa678dee65e39e23efb9774fc47634cb396c3e60443394e5ee6f7fe9f57)))))
(br 180
(br 218
(br 102
(pk 7 18 0x1e574bed934a46bfd5a5937b0205ce9a1f43d1d92daa1f79c99baf3fd9c7624d361f0f5e5c3ed5ac0bbe959ec2b26bcbf40fee154cb394d2b3f9055e4d91b352b37babdcff16b26267e07aad12d70392b9)
(pk 9 30 0x37a35cbdc48aba81cfe648364b5dd0607af4fd2ed73dd4c5df6a8757a10e7bf4a345a9b5ce5eea977b1597deae76d45aaea99969b503655abb4985f73725ed13dd0e61150523bbe0b02f6abb8e47a075ea083fc251d2b643da99577141e6d726d0ebd4fc82f63f977a4ef5dd2b299ece9f7fd3026043d4cd5a831503abef49679f74be796f20ff688fbd4beda82b3fc2ec73d92ba574dee4efa09d24a4123b6ddc8d16858ad222fddddb270e4c8de93107e5ae94b86c720dcfc47da6f124ba8baadc5a9e453c97da94664da2192b11edcb446e7e97346361879b437a7b6f7a3793cda29e16f93a6bc2b8faee3fdb42da2530b5cfb9d22ace7f8b5957056f5fc3022dda2a29e0709df2f99d2ea224c7478aeed98dc4723d093094ee6c90b5ecf8eb24f6d264720fe1ebba512f3d0efdaf7718daff813dbb4cfd7738e4a0f2516987438efcf5d4f65303850e9debb9cd93fa039b592cf353316aa7abed94cd817cdaad5d2bdb1b3d84ff72525f39f20acf2fa5325c27261b66e4df639adc1ee4e9308d9bb6bc2791f7b4a392b132407ed946bcff7f162b1253bb8df1574bdc73c9655c8d866ed94dfa2783383f74c3f6a192ef23ed506db05a1716a7b31c1f9b52a615ddfae99b))
(br 178
(pk 7 19 0xb5c616d116b1f6a3b0b5ec3eea1b0ac7947439b123c2da24bf98a724c2d198de2d145526ffcc770f493478a92d94ade91feebc469fa5c7f4f9934d8a1efd4f5524dcfe89a7aada9730cf853e387ada8ecff3a63d9dd544d3b79c4d4e24b676528d022d73)
(br 226
(pk 9 23 0x2eb6a7cce0e7b8fa65c64a71951dca3a1f36be6459f754cb4423dbd1415c552b0fa7c58ae56a7ad0ecb548737c930b43b487b5076c1c24b6b4c7f1532a2b8d749f2a3d090e7ca736dba8a19ac8f7076d51194936d4a7530cb3e4fcbff44cc1dcb4de199fe998387d8e9916a83eb5522a15d537dfa8ac99b57a4daa20aed71a88a7d57e87a6501e7cd54af737d65cc596b8e7ee472b41c50e4bcd104ca9b3637c48ff153b055cdaaad15c8b54a66471671d0fda25f3eda83c24c7651f291bee94ad3e37c2e5337ed41a67a4577b93f45928e6e9ed95eda549e92641b6c958ae4313e2a29e486fd5d64ca7699d249c3c12690f6a43c9725c964bc6cd4cc4f5dce49b325b6a7b4db0eb26fd0e5fdb6e9f1d419796d9a7d214f1441aefb4965eba1ea659e7de39a5eba7def15cb219461e1f05be6daa4456b78aa5f12d49fcdb327d3fcf7128e4d05f438de71d4fcbc53f9b83faedab02e9e33c537975ca6daec0bdca6cbdf)
(br 224
(pk 0 0 0x0)
(br 174
(pk 4 7 0x11ce41d44fae2523b)
(br 202
(br 230
(pk 8 28 0x4a1246da46dbdac0b3e9b43b6f1a3dc40e993e8dfc7512db512b3d107fdb5dd9c21d4992ee6e4b8562f5230e85b7e535c7a584070d89174bfcf09b597c989a6f67da4729a7ebcd364d2e6d65fba69b6b365e9ca69c73dfd00e7fa886d529b6a94cd4f224689f448ed6391c966985fb8e9da9741abcc69a9b413b633ed97d1afd36a7a0b675d69364c6b34c9fb94ce29b5e15a65f470ad3b54bb265357a35fafe6d6ee4d655ca99f2ee831b010cab3d813f81c964f5844b6f20ef32db97da39bb9b66c20ed714bdd0b94cd7394a57b1cbce30b58f79bbc537a89be5e953f91c10e5d9ca3b54f89)
(pk 8 25 0x14e3a3c0e59cf51da9b544f228b7ed97d5f9f99e358d827ed4dcd5b697abcda4bc6b3506f09642e9b31abd04e4da074cca61ea8fb80ecab92f7a1bc7bd2329ee78ba97b06f15c6d54729936c629cb99e2e750b1de47ce639c7abc52d43bca407596f1bf439aae23d0d38d25a70aef2f1651ee333fa94d2f713935722cdf3fd5f714d43aea9b2a44f35da4db4f5f3f36fbf7c75714c71ea81e938b55d4168af02149365e63354ff6aec9abe655c8ac5271d20cfd6d92277e8af5eee9356bca9366d4bc828eba4563510743ba58430e99c904723d7976ca6afb39fd940707a0730f933d8deee36d3957a506551defe9c1ecd37de2a8ba8cff32ee3318a9bc2961673f89))
(pk 7 22 0x36a3b48775b6c959dae9fe5efb866b76d4fd8fb27e53d027987cb9caee28aa70b057538caba99c8f471b1c0f52af5d1de9fb1cd5e56287da9b3fe7339657490f2f07831dcb6aa7da0b4d907bfd1f7324c96ef79761354287714c87d5a8fbef8eca9359c97a59fb77093685a2b)))))))
(br 220
(br 60
(br 124
(pk 6 19 0x27d929915713d993b51e64fa9df31cd371cc53da69b325282b3e736d7a48da3987b3369a83ec959a7edb)
(pk 9 31 0x2de9caa3f248db24ec1653829735691a8531f8930ee56c3845a9e7f6a0b766a04498ad429e4b1a9ec8ff2a9038a96d6d2e2b6c15ab8d7bad9b438a540985927f97da439f46d764dc8e39038ab3946bce314ed1dba82c48adb14f107b78a6dcc2a5b73f871cc90dc4f647b79f95e59ed26e8d8dbb530b9cc83b28e49ed6efd2da651e4b058934ac6a9f61f6b74671f04fb6cff59ba8946daae26b33b90b747cbaeebd3ef4f34cd7d85398815d9bdaa61da0fb8ca83e0e150fac8b2fa2db974a71ad8720b1f0f4fae376e641f33956d362589f506ea7fbf415a83adcb64b4dba6738cb60747b892a64e690f6d8e7756ed52db7d0547cb6d58daecb209dad781b3983f6f360f91e24dafff7e90244f03840fccb65b65209ea769ed427fb107b7a619f2ce56bb38a0b04933470a8a655c418f4c91f2d81c547ddaa9cb73b23ef4b223c43ddf491ca26c52f9b5ad47daa5c4da81fa476f989314e870666493e3f02b590e74d6af44ab63944a3cd1ea2205b53da564714e1c4b2dd8772bdc762a97d773daf42ae95b43a8aeba8a592474dc2bfd225ee0569fda6b7863616e0af07e97e7d7747f665bc7dbdcff14f6d48ebb26ec905b0efdbef4f))
(br 50
(pk 9 30 0x15f66da77a1e4f92e335da56083b5935b69bb35dc7e77b4d8706cc948675711049e6d8f7308fb6dcfdc0da9833649de24e1f3f02780ee71fa0c8adf329d7697da6fdeb77bbf5352b61c56a77a446794c6cb34a36b4fa2071dd52ea590a85ab9c795b4523e6614c7e993d8ec45db8df4087b2067c49a565b362c3ed4b6c522b5ded38b505be63b8da812db8b0eb319f3f159f0fb4f36a946c5ed0f5690f694ff22b5028f754d5d8937b89f834d23fdf252b656d03afb61d2b75b77eb3c1b5dc15c61f3d8a855cef0b58da6c949172ae878efd3ce2af414f2964a6e389de8fd063b1536d9ba90f6d4dcadc91f07cd5dade0e47e64541c1ddb9b47d6405973fcfe055303ec97f26f39c78592bb536bb6644fe6335aee8d7eb267d039c94c8b2db279b5768d57aee073eb573226343efb8d83fee25675be9)
(br 70
(pk 8 27 0x9725c48a9939d90cc74b64569591d6ec394e7e1f3d8545709479a78ba6d9a6fae241fb99f14f61c7151b6a975038a56dcfb3b9b266b18ea085bd39f4db9c9f9edb40fe4da3e337e8243bce087b48ee376cc7b7564a3d1b7ea1eba1f0b147240dbfc5723dec0e95b0e1f13d6eca053c63b664573f08729b0e295b647c6cf65391cd6479e9ead21951ef994ee314a660746ddb2b49ded3dfa411577ef61d6e144fca4a27b1bc8b6aa8b2e4be664c6c14cfc53dfaa94b81d2b0772f6e32ab48cba787dc51a7c79c4a469e126b06d74e7926522c7329713da8154b0e72cf8281d2bd0e1ec33b36d23b0eeda1e415e95295adc0eca94cf02eca247b971963cea94d3d160cc2b6a815481d2b61d6fb5)
(pk 9 33 0x5bc99f05a65ee7b4cd5256964347981c2d5151dbab883cd1f6456a056e24c56a7c7ce21f970b23f9c6727e5d4e241ff71de5b6d7b964761f4cd348add4151f657a4fd0a7b55d5c4e282a81127f34fc07ee9773a8bdcbd97b7153daee515b669f21c4ac629fb6673b39b907ead274ddd92729a419f2dc29faef12fd2995106c2ced8dfb53414b6127b154f836af20a819f84fe9e3e8cc1b14f0576c827375dcad2fd8f3b323859121c56aa77b9fead038a7992b56e3e25d4f1e0ad56c31b6a78d086720b8782f86683f41a659d0eafb0df492e7792d9c15327b43a9fa05d497b32db7148e9fe1c244bc767dd25953992b6073a6dcf63b5dbaed45de487dff39f4861d82b6dcfbaa3c49aedeeb7714cb286fb7266f142a0f44f18ed323fdb9c41d5bd2d396f45660ad4fdf77921da3c54ef718496a12a46ee8f30e207b6dc6538ad495fa5699f38bdc253ef9928a8a79928e5e3a51e32ef1e19adc53cb891474fed49fd0e3a6fb5b86c76d8cbae4dece996573))))
(br 230
(br 60
(pk 9 29 0x58acf9a373e66e9a3ebd02b1a4b67ef87e5da615631b74fb76392f8f0ab6b389a227ca904d6bd254b84886471f30fcfa568fdfc122cef309a340962b086f647bbee50979f61da695954784b98251a7b720b07a5903bf7b4ee34ac16f99c92add5214edda825964e7687cf63989719b5065e0be202976d93718ae54167b47eb7daace3ed370c26aeda36b6d932bff41b26e24c8ed507fcf90224fbe59f123f15ae4829da932dad554a359f6d37cc164ae6c387dc566912dddf2d8da28a17a7c3a3ecd39265938a0737d66a926e3e4f9ca76261cc39fbf4e16e347d9be5b126b326fc40fed8d8252e1f978fedb1f9e40e1263a659c0e9f71ed90e27c12d8b8c9bacd1fc870935b0f951c7df2d9640e8f5bed405b39f57725a7c59b6d2f718ff064a3e097303e2b9be24de3d1b40f9cfa1ea3f7192905165b7219c7e7c5575aa7f379fe4dce68f639c571c9e9)
(br 84
(pk 6 21 0x2a3bf66e2dab242bd2878ef7ccb7336dae82fb38ae4c8e122e94bd9c0e7f9bedb36f15d732ea1eb6fbeef16a2b91d8ec95ea653e77dcdc0e199fcf683411d2615d03cf969a79b5221b)
(br 80
(br 178
(pk 6 17 0xa2ce2a83d3dc4945272ef73f7853d9ee1eb8accb45e8abe6e3efbf45aa2b1b67de2ba440b6c42d472c564980bb6dcc63b8c3ea22d2d9edae9b3e33)
(br 202
(pk 7 22 0x971bfa461ce3e947936652723a4634bdf991aa33e4fbc5b71c70e77949aa57494f55a92e39db9c97ed24351257bb26f252693ae9f78b57cc97dba47498a4cdfa1cf70d8d47123cbd2c23fbed4c3bddc424ef77c5a856aa29f6870b)
(br 72
(pk 5 16 0x69361dab336cfb6443dff0243dcdc15907fa7b383e10fc7d25262c4d4d3c77f4eb538a3a1d)
(pk 9 33 0x36210c6dc38932db1eb521ce50a7adc66d26f705d34c7df38ae2da9b5267688655a92c4f3032e4bc485bee8d59915bb6ba93b5a92f4f85633191ce56925c0fe971f25b9b852b4b6a17d07e8d5e6eda7d0fda6fb725e526b34fe93e91056e5abe66b564d0f066b74b69346956ace409d271affd2cc97149a1e61da0f9696c94c651121031e419f36f1395faf76d40387ebc4b6e0ff9258156e9fda066252e1fce22c558e6f43c140e72b8fe9fa2df7e9d3c379ca3e7dec05fa47ce9e35147b89ca612f3da96c57a68d5b2d5daaf217ce6f6d984762a92085598b57cc29e30e87adcb7d25691a9027b0b087cbd93e943ad2624d66efb5aadcf99abf417408160571f0396c9521cfe3f796f134e1647deb57a70e14f1c571f98ff37af4df22cb51d32e5174d9fb850fb5121fa5c55438b56aa3c5ae32a5bbd833e9e5aba6cea5221676f5a2a155268e03f1e12cfb0596c54ffe90a78eea2ad68716a31cde1f38aa05ee2c4a8f7e99702cb548b43f7c992a1c1474a5ce5f371a81550ead16a57fea444325c4bed6b9ca81510b52636ae962a4d5e961323ee303965aa2bd2da96c408d540e726bf416733e3f969ec8eef))))
(pk 8 30 0x13e4081cc3a7893153bd34394b4f645aa5666bc977a5cb2d5710cc521b0feef8d8db3f2b5b8c28e4f81ba27b0cdb51ef73bd1f8a793ecffa4ff7cdabaced2627a5d2f8668fc8fb514559a7d6e290da1f62b07cf70f867662b81c49a7df347eb7a0416cfadda1dfaefab488ead73128725eb7cfb438b4176a6cb15af5dff73d8fbddf12fd12709da8d270a5899e36efd733597aa687cbd8709b3e73da8782de4e4c751b41))))
(br 165
(pk 4 11 0x34dde32c7e198b561c529eb5a52b4f937)
(br 60
(pk 7 21 0x543f4b3a81b761f4df351093a7be5e6d397bf792ede05a3848b8aa7befd2ae649eecbbc926e151b4a91de6f429ed0ec75023b6731d2911cdedacace91f7153e1ca1db6221d771cb66f723b6a4dc5295e9e8fd1b)
(br 175
(pk 7 26 0x30e657cd3316a97853d90cd3c359783687866c393ee949c1c22939faec16c93280e1a0490c8125ec3ba57693b54087205ab6ea930f4527f2566d691db623a5a79de526f98435ba5e0f67e6ae9714c9c52451e87a8a2a778a796e5a91f76a04cee9c92049f4864fb2c1f8d896e98a42b547e95937)
(pk 9 29 0x45cb8b5397ba34141b244ef2082c1574e9e2d5c5877b95a4e443a812ddb14798b610e8e34f2569cef61c91b374a53c4b0d53f16aa05d307ebbcbc9fdab2497a43043b289f9fb0e5790574c245b8e5e27bc211da2bb8a255d5bc977bb18f79f8595e0971baca39155dc16e332916f0ccb393f92e602db1087043e4b8cb674f1090864b8793eb33622dfcc8adfbc5a923271816de91439dece999fea93fba848e7df3dddfa26f30ea239e39b12a15991ccef8f36a24f246c42d5d9561d1cef9de1cfbfeeb267329056cefa0ccaba4767169bd32ea5b2b68859365e593fb4381d79b258e5b6c6e67de5b055dd0f06dfa2d1cd8e16d3c2de1c0e568a7a4fd23fd94c94cd874732429ebaea48bf4ca2d5f3bbe23bc56bbe54bcd16ed85450e2b9cb780ded05abe4a6b76f3c97bdf024d06c7a0525b2fba4b83df7f277f24bbfa61e3641733098f8ead711d905ccdf0398e915bf7b0eaa1cb6991ccb4070929337de82c0bf9a3f46d1c1ee8e12c71d9486cdefd1028f2596c168fd875bbe6efa81da871efb996cf28e3b10a453ce2409bdf30581d6ea04472ef139f701d16097f20b285aef88eef0a238b5f31268ff4f35289dfc7478a9be564ddc5))))))))))
(br 115
(br 137
(br 96
(pk 8 35 0x218cbe707f9d2f89bd1056bb4ad07aeefde7b76c53d409dbb761c1b43a1037d9f789f8c8999ef4a5f1d7a42b69f1b087d937b6c914860a7d9842338fc3bf9ce3ad6af49ecced51235ab34d096b8a7bb676e896dadd66e20d9ee1d5383b47e6f9ded52393743aed9feb7ce0941e4725683ddb12647a29df6c464844de8ed4b797944c38cd1b3bee232474103fa67b1dbaa369593713f4dca246e2e3840e1754d8caece90ac19a041b3bc19df6b32d3c8717a74e4e41fa4e8751b5324e30969a824e19a93a282dad710cdeca9ea5df7cd413cd67ed74186a3ff5d0786d243baeab08c6c2dd3ce913d879f85a0e0ff17527f0641b3a36f64acef5dc9efb0660f8f7a66aa70ef358fc4da29df9f80fd47111edcd57741bd95bd2d73236f3de432a64113)
(br 111
(pk 7 20 0x32cb365bbcdf77ce69a7bd082bf7d474e68d3da151c2af5ba69c66a84cefd3fbed7da9339f1d91613dbe325493873cdf064aecb3950eb8c8b46a8ed684f117d744b735defc99eff2b51a19a0cdf0ae13efacd44853f16a6897c891be7b4c84c2795c8eac8daf3605563505abad2e9e3b4f5923e2fb2b87c2074ef299e9)
(pk 9 27 0x49deec09222bba5c4edb5d3d08a4ed37588d11b6c11359a5d9d9ec1154f4f5c80fb4d059845ab0379b4f04ce46115c5a8d51e5a5e6f6d3d9b92730cbc1129c87a7b442d7498e3b2f0362f9499eef6eb67b4f30a50245b3d0452f3501c076154bdd2944b52bd9e15897adacf08949e866b4849e874d6938d4c971442e37503a5f4cd2f636d8179569fee64d14ed79e0c93dd71aa5f1b04bdcf6b3c38169a7b134da3808625330fb3c33794aab1286d5e4116a87a36d3d3f51604c29b06288b4eb69bca0c331a69e6a948d9a67cbd8139ba053b98d07ded28cf8d0b07f4f1ac3f569fb02519b32398d728e2393c77bd9a73e5a8fcbae606a8feeafe7a6c394ccb5760c73eb1db736d8e4e62faa78e7024bc84e65a8d7733274cfc8f67a0ddb7bd11afdb874cf5682626ac354cae89e87b4d7dada5db111d22fa5e2acd67a43cb56b99e1b21f79bddac6b418453f4f92aaf4fcb2be235749e41257265cbd53d2702fc9e44427d58e47353a0f0472cf6c98f23fac03a5095d15dae0bfee4148b4f2f3088b40eeb4c9e75e7e47e0472cb56bac7647d2cf30ddc354d53)))
(br 127
(br 111
(pk 8 24 0x34f2befb07dd283c93b3eca72a6f0c8153583d0893839ca4b77c777a09cbab1cd157982b7a37e34c0d58d4e99c249ea7b3d9102b7a0fc6b223b39eb07c0ebb8ed566f4d21036d30fe78df2743a238a9a857bcc6f58dd028cdbbb4aa43310f7ce6c3a6664544253ed93a40ede41e5a8168a21bcc834b9579f6d928a8a4252782cb5dc1423b5a559d93d072a07dbe052b53edb1b21f6f850e76558edef5130e84d7057491f041f11d7255de8a5450652cbd972f6a71c06f1c193bec7e916a6693852f30702de81754a2f798e8f3233ee8294c3e57957b)
(br 96
(br 70
(pk 7 21 0xa27b7b2dcf039927bc7390c987a241e9646d49898973331e4e41ec390b4da7864a32b1981b531df1e4698e96ab29a67df0e2265699755a3c9753826541990b0e5b6618f66efa6a345a63a995fa2f755898f7b50408b44e7e428fb724e24c3a0f990372f)
(pk 9 31 0x19a3cf5376d5fbc52bb30a88978712c87ddb9872d5b4accc76db47e2c462b065875b9844b5dcf6a05924759b3d4491d310e204c7168fbe5c244cb6ca7b1584be985a336d85b92cf31d5b4acc27060986cd35ba7a4a796efbd6683f678438815b484c2d0986e1d01f5dd4fd2a2c93bd6617cc211f6ec3f4b274d1f833becc74260dc1e5de6b5c96bbb5723cb57d85a849f8903987a2c74c832f671d606db50220426f08366135c3272e2b2ad4c2ab1029738a53a0f69e9f92cf69e85b71e836392e5c5af08366109f4956259e9987457c3a83f187e99eb4f10f1b0cdc25a7f384cdd864bcdb6d3672f0aad9e7de29eee0d96dc6c268fc21d49907808cb92d3634bd990967bc225b0d77e93da897756906c21c91168c716a6d06c1096afc44da785625d33a7a7e6127f441919833d325ddf30da6ad209d0269ed89df7deb312ea747a8126edaaccef7538a9f84d07a3fe90f646c4e5cc29fba4257734e65668fce5228277c83f198651f98e8b56e0ac1b46e5e0331b06efb056b741ea6098b12a5d32e9929f7c5a35c8ebbe3efe9fde27f2e47298b53325dec8d95d5a526ab47acc117ded34c90db9a6334bd3727))
(br 120
(pk 6 15 0x5dc6a6b5b63955c3cbcd9b94520ded1c2d06d1be10d68426e8f08935b78a9733f10a34de3378f0f8647b8377ca9798453f604a26ba63da98d69b30d776ba7e4fc45ee2dbecbd99)
(br 71
(pk 5 16 0x155dda71e1f3da5e9ad915d7aa299b9ca4ea2f7)
(br 186
(pk 7 22 0x93ebb8acb1102617bcf66afb03ead0ccd1343c9a827ba4f07e5eaf303edc88349d5a964f4b4489625b0e982215aee23ce27612c9214b09ba58cb5d450394dbe35b2369603f6aeaf30d385560ad0f5dc8dd3ccdd6da7ec09c9bc0fbeb24e14e83ca6bcedb9a87a352f03a64bd1954f37904760add654d709299d6d625a088556074fb028f156baea0dbd77cf)
(pk 9 26 0x49d4553777b9ad353579c7b3d752728ea3e5c411f0365a33d0fb9c6667ba3dac0d977f7da8826b1235b3eac9f8b5c8e26047e6a4f320b43fd6416d5a635d3d2c190f8268e8985a39b794d449f8f86b25dbd2d6610cc323e88e68ebce5e4bc5ba7827dc322244cf70ced40e0fccaef1a0b53d04f02d60da0d1fa8a995dd3f7badc12e4a6f62f3084332ede644979a8dae8613b398653f086afa3cc35ea6f0269e5a125df755a5aee099bdc94d325726ae9ca4447899cd439819f93ef892f1fb6a4fd5a5a7946db7dd5454b5120f3c6f23a4bbac1b49cb11ab5947dc299925c7c13209270d505d6e6cf1cf02f629c20c8f897b512c3671f712706e6634572c43355923347d7b29e39775d2ad4e55ea8883272a33c36488447699391a939da44d2f4ccd4ad424857d8560f045c8567e49c5f25e29dcf0e9b9e8f749c866ab592cf30af36ae115f67b0873ef0999be993293c3c0cc1b4bd53e5d0f69abea24b2f764b6dcaee10e114d99b8c94c53512bc64e50f6fd7))))))
(br 97
(br 167
(pk 8 29 0x218d57d1b0be72d34d49c27b7769e9fd675df6469a9d67fc91b4e74785f43cc9938850f6b4d2a058d796cf9e678afce5506729b0e92ccf8103296beddb0cd77785273b6158d26c1d0e87c9636949c27e041faf0acd0c8e9f9f9c39a5c7b799d3851e4be4cb6787d77394792e5e69a4e9ea0a5c4a3595f725e12e5f6e1367a1e66ebb92209c9c55844b0ac6b4f1ac2d77396765cc816cf32dac4447ce11499d79cab3d344b617b89)
(pk 9 33 0x11b452a1161a8fe741a1e4b7988b66e9789fa2a38f29f7aa759d8cdd08d89546e799b54fb385e42fb02278ed270af50e9791d1d255be5e6cbf70f0a3f714f9ce42c4293aee3665ee6be05b3bf89597c404de642362e945bce749d2ee2afbdd2fe30a8ed640fe749c4f4be7d658e7ae64ce66f9e3af38d5eeb39a0aafb066352707984aad2b2ae6b3c3bc0bce743dc52f6f1bcd9464bd091afe67da9050f1b1d3d2c460ae339cfe591bef6213b26fdc0b6709e571f11c8c964a7d43f3cce0e2f31311dbe42259791bdc810279daa9923109db88e47d2707d88c84ffb511bb7d20ef54b37b0af452133ed50f4bdc49acedab994c8d976fb71089734b207da6d9609e91503aefd493b3c4bc09c81cb76f69ebb8a8488875e04fef79a999ec21aade59e48b4f61358941f4ccffe15ba4e3fac83e969b3c39e67e048dcd26bb6c957afb75a4ede78579904cbc0bdd36cf9793e55b7893aeee6d464ddd874d74addbdc9a667cbcc24b12dac4b9ada82d25b9905a79df1b43c979dfdab4f148c96a39118f))
(br 92
(br 167
(pk 9 28 0x2cc3ef351316a87907e9814810391fd677ca8ef89b9855bc124a72739795e6b15aa6bcb02f74bf5a36169aa0f088d69677f5a42d0a4fc4bcfcd5324a6127f4f3ae366782a59d49f4867346b4fd343c4c27f9facc29b848659969cc4cbecb541f86a4093776c36251ad84165e1025f627ae16a7ce64a833ae64afce054b0b65e8d84b130510e67edb5ceb4dc5989b6a9f10297e98eb169560416db9e833cfa65ee0a296c4b48780e6fadf4f08b5c2b3d05133b60a1b02c15df34d865e151b11f6d4811a697f7dcc2d8f5389b95e552edf873df2432212569f0c88b05058a7f7c52eab73be3e05c788fca937c934f0a7a3d2c97b31296e32e611afbd295eb70381f64b1b4a4ef39d77604e4bec94289453ccf347d4fc96d3c2bb09a9b515111cc3c4cd6921e0ccdb15134792f9209b4f4dc134bc71c84ad884c6aaf0a4bf70d60ab32ca54d4fc072b8e71e05a9ec75dd9e6f97d49d616a97b09ee555e8326e784b8f0fa5de5b522c55a7b793705777842a8d67e727e4fd2f59bc916cedee49f88f69)
(pk 8 33 0x2680ae0f0c9a6a76b887e3a432a73c73f379912bda5605f71371c75c824dc1f1943db334bcea49bee05f24685643f3e5c30853575873d60b27028e2de356d52f69e0b067b7bbac93aa7cb897eb6b2a5ca58126c3a9d2b1aafb1f212d0a72d24f060a49fa4498e246f334e5cd3ce2d00fbd331d5b626e33d269e15893836832caf59ca4cb534fa7a512cbcce6a6b92a5e4b7b9092e173d1a71e47bdef39a3b65a82b4bd3d57d82352592e793584971df732ae5f3a4e67eb29cd7a2a3d2f6f1bc944411bbd7b92c9157cf6618d6db39b9841b4fc5ac1e2d58ac52ef9d232269a8983284264d7ce6b49692c57c3a43986b32660f53a4ef7b6fa426cf2933d8266a4861afcce90b16a204b6c6497daa7e4fc361ae9e97e985b7))
(pk 9 28 0x3667a26da8b5812934bc3ef71529836beddb1ae1e43f5cd920a4669ee11f0895b5a5135ccd681fbdea49c3d6337cb0c8b6670b8aca6bbb02c125e702d8db4e6f89846ebe26206fb3b69b82b5b33624ba36910b35f7be9e26e57c4f1359a7e1b2ee13ca77df84350d7bf2b237ae4d5f6223628277c2659097ba58502b2cc3bc2941caf88f354b6592fd62c838a91faece4648b787496a5f05652615a613259e1cb253ce702a1eced30998494971aab25f026b82c3a09bc29e827cf4a4cc2b306d3f0ba785a4b4c8edc51eafa7a4a6727a1ecb5e6f755f58a9e150f9a75cbc5173658ab6f9911da898637cde1b4ccab594ce709e22bcd0f3e984ce8f4c9913ebdc0e4696a5f35db34f389df9714aacb2715389bdc37c4e8a3d329f90851c4ec8db516b1d1e994d7ba0de13eb2db2074bc23a63a8761f3a535b7)))))
(br 119
(br 127
(pk 8 30 0xa4fe4ed5c2a64c89cda789bf52f29d07e56a5cdfd61991bd712e7a4b844d44b679cdaefd19053e2645edfc0ab117732157baf0527324b0a830abd81f4c69a5a6d7c19864b169cfd25dfa9b08cd5d89ed9e08ebabc19afa98d48275e98b8f7744f75da64b0cbdd06ba3567a6d358cd77bb91cb5c0af6e90fabeba1775a6c5eeba7c3e7b5d1d85e5fc85eba6bed74d92d2fa9aebad9e9fb4d3ef26334dce5812d4c5c61e9e582ef66320bca69c80e632d87cc26f4c9629b744165cbcc96b18cf77720c6641821d073614c9a5e6b7931a7ce59ed6b384ba64f3e360fb5cbaf7ee30724c6af4fb4cf699c765)
(br 167
(br 97
(pk 8 25 0x34c4a64b2c092d930ccde65fd64d324b1972da6c081c642f8566a7a938d3135eeb08a5c656b04f1930446bbcb2a2909ce38a122c4330f40ecf090acdce32cc976965dcbc7c4bf2c4625c8ca9b41064c64b5d9ca2c72c2bab84c58e734f124e11f2fc3f53c2a1981b9671d5b18709e9eb2039db630f89e17cb619d7c1632c3ec9867a7aedad274a4cc322c519ca5fc8c92a9a0739f7)
(pk 9 24 0x4bab849866f49d8f9c224bd0441726307f0257ddc57a50a46cb882eb9a4d579c91e0932096f8c3971a72e1239086df028f92d7734e9917af34ccf2eb24695e542e4b2bd1ba81d346a090ac65dc4425e9cd8174b35d7ceb0644cbff457e3977394a2df729848a51692f3ec75d91a6d3f32263fb98fc819cbbdf5cfd2bc5b4a30f99f4ac9f76de518f989733242eaf5b81dd51f97d89bf534e75232464f9cfa3f38a821cc487ca883d1813133f87304af2a57b05361f2577f24766faa5373395f1f0ca6ca40b5c72512172fc289ed5d526f6b81c3ee441e94d672ad31bf4dec0a6a6c6aea23a9937eec57dda6683c12f2322d2989e9792aa5afeeca34c57f5d61f549f7afc0ebb129b5c953f194b61f25f2117b9ce58ebcebb64861f5e992ed663b7cebfd57cce4f5f625a5e698d365d853ac9448941f9741304139f235daa507adcb219653ac548c972c416707182a64beed7cf))
(br 172
(pk 8 28 0xb4cd78cba681ff901be417b666e94652576f57379e65c4bd60cf5ceb4b01cc6220cebe6be092e4a472324e5ae24b3cf5f50c72e75a5ebff4eb254b845aec110cf336793c89fa7960fdd8def2c134dd75e4ae4eb1cb0596bb23cf1b25c22eb3430595cb4dc7dcce634b9ed38461a52641d7982c657232fb98534239e2fbeb3292af5346a35f3fdc4b5e32e5bca9819cf0a5ec196f6aacc65ea308f86f1f25864ffd232d4cdec99c86693a6a7aebe225cbceb67af0884ff29734f13dd6becc23530c63cf3aac84316c7ccfc986a2fabe74994c697121f913c6a1a230b18e5e06c9d285d839dfbdd)
(pk 9 38 0x2912ed92a7ec0a68669785d8e0a8d17e5b8d8b6949b9770e059b46a08e2a6b0e979cd330b8660a132d12d7e02d052b02353f482036e8c9bc6a31e0b029f97f3435edb283257898518d3496cdc4abf278c983326e8945c4f37b029f82a34667eaef2712f58067a4a29576d36d814775065f9db5415abaf46fadaa40fee548725acd7ad5548a4ef76cb75fa7a0cc34aad34dbd1ac72cb3f389667be77f5cce650ba358e4b4c8292a66d737b57722bdd5953f2efea984b740cb2bb62974afdaaa9232abb14fd06c0b1c142e59ce5d3243d75e7209a78cc1528264e9a192bbba479c142ffa33a5469051b750e9fb1c330b82a684e7b5c67baeb56a4e19b4d1ad70bb1dd43b55360aea6f4b02a6dd5db49d1a3f950cf07be74896fdc9763f19496649a5a12dd531f2ee1f14c399a4189c176c1fbad711c659553ee3dd2aee220fbab026f4d3f94e5cbaf60f975a7b296c51dba26bd1944ab552d71285d9e8fd3fd45a779a7d9ba446cea95698607730efdd8e8d3b623ce17fd378472c2d0cdac2788c16dc1f5654a8d7e866721119357f7094cbdf1f07c5ccbd71171f82e5a939edd6534bf9))))
(br 120
(br 127
(pk 9 28 0x2f4d38da89cf2acad4774aa579b196fc8ba24324775b021130d564b4f98e3446c3dbc54530721e8d0b73efb27fc42da52e1efd4bd76ab6781b97c345323f57ebc9b1502bbc3d76216bcd7d2f1ab95fa44b7333d4989752d6a502f6b34fca963425f64be2efd10f678b4f6a68497eed2f599cddf4f84834c7365595fbd5ddb2bab121eafba8707d6ca32e644e6bcf4cba4fcd6a1b31a7a215693529343c2d07510b70fbb977bd5b6e4d3679c84afbd73b482485da4de53351ed6c832a37c54f61ea8a994fb21e3887a5a65daebce9ed71871a69e04ab0f9ece4558103908d6db1be13ab885e473d2558f4de476394c56f46f96c96bb394c8ef52394fd813039fd63a634a9d3dd77d813748df9e9863bacd774d9ed3c84f7fb9c2cc1d7f2f9e635ab857392f5f21f7a1ec1dc85a169cdde3be0f74a126efb33c2263559778106ada4a4d7dacd3d794f92264e1e6fd76b12d932c4e3753e64eec9f5154aefc86426ea61a35eb8a73f23699632eb965)
(br 137
(pk 6 22 0x13d8156aee9b4c5dc83f7630f3e709826ff4afd52ab0b5fd0271a127b5bce2341cd81f1379a1eafba844b3077b80fae65)
(br 102
(pk 5 14 0x34e3d8de1069c81d8e978aa651b3ce4ca64a17)
(br 116
(pk 5 18 0x166d3bcdd9fb525381c848c9415cf3391feb26bec870417e1e4bfbb5c87b9a24dc8ee9)
(br 99
(pk 3 3 0x3dd826f09)
(br 145
(pk 6 27 0x19fd287b543ecf8f0c9f4f7c49d3fa5dd3d7a5d3b3d9d297cadb28cfd81784a38e8d94cb24b758a81c1a97)
(pk 9 31 0x33a5f72afb37cb6195fabe7b17bad93384bf74b3e4c62d4fca2e5d27b558be9c227ef5a5e5363b88a374ba37f39abd19734dc8473c5d0faa53308bf5c4de97db98f45d27b4213d7d8441a5142ab25c3c4fe9b3ca8e6edacdaaa3a99514b2bcc8b153b7564fbd9a7e53f5483869dd4add6a94bf9c7b472e955f615bf719798399eb6afb89ca1e278452918cf11d2b1b02974cd324b5f61f7841a23063cf46574ac5aad5fbbe37a5f472528ad99f1a5d23655dd21d9ca2b93f39073611044cf385d21f37e3895fa28adbcf3e97ca8a39ca2deb323a7ead42176df4d3f6d41b6c92d8e97ba51b4ca56a67bbe4ae2b2c5d27346d6da7cc3cee5c704165765dd6a93df9235592f2f98628f9837841a4b2de6c17fd5f607ea3a7043eb307ba77563aac9637cdaed525d46eb34e2e7b712d8a9e52c782197cf7a23c43c8dc9bf44f06c5acfe5367bcdf1e908dee669d13db8dd0e59eab30dc687a36835eb8f7ef32368e5b2fca81edded9e65c42220543d09aeffa47794fdd39d1e879bc2215977155abf820f7a8bb768feb5489)))))))
(br 104
(pk 7 27 0x2edfe23a4ebd2ae6bfc1ab6c7f98e339243b6f2eed8ff5f75e5df90c99abec4f69c865dad4d4772dc774d11c9b2f3f5e65b1526af4bd974cbfd8731d0ff37b0f3f1d8b47c6af2ffa4b9fe95aaf5f1d7e8eed3eefac1531e785c42771aabdeccf19e32c7693649cd1b6c8b53feb3dba4b20c8d4b382fe75abc3e7f054660a5304648cbfa7ecb9c9ff11ff5f5d08bdd0f)
(br 116
(br 100
(pk 8 26 0x7dfede4a968d4c8c32d12f6a717322c8d7b26fbaac7f8cc8c0e511edfe46fe46cd8c37247f928d78f74b5f9ecee2a25c10cff61a5aac5536af790d63c72c64793c1989e9497a2cbf259dc0fc1e29c90b51fc625b792f16c9c4825d1973fee872ff4ad8755b02e337aeabcaf0937ae8cdee3ba44fd01b34573ccf69e336a92a34f224cf47326e97ae32592ba53576ecf607cf6ff2513dc99e46bd8a7e96ae12bb3b83e0e1ecee1f46097192bfe7)
(br 70
(pk 8 26 0x4ace0ff092d187c8948120cf99340bf5875393ee5b533dfe2d33fc99d1699237514e7715a444cfa4c829b20f4a19aeed4c6e65d252082593c15f89e1f4cb292e13ad26d42bdc4d127932bfdaa938a80b56c779322512a55e7994e4b39c279dc65f71ff323fe6ccf7b1474ec70914bdd7e2a77b8a51fe654104a305b2eab4d713d9051b49c7f7f8efd467cd92b4e99231ff9dab8ee7225f74d4bdd1326e5e04bfd743e939282688263ce2c7f707f714a532e0b44c737fce39fcc1604b999544a7959192f4b87f210fbfc8d1fe5eeef1cdd5c5ee770cf2e1344777b91a948eec73235e80e42479d747769e8f05994817150f)
(br 105
(pk 7 19 0x33d7409cbb251e7374b8bf844ca12f74bdfd667323ba9472419cbaece5c4c3678ca93890675e392309cf8227b1e53cf8245a7a9dd4e52716994676d99c84253ee2d749dd48ce40daf5b6771473c33098ee729381d2f41)
(pk 9 28 0xf615048ed7f68a7cf79d5f970cc225f71eb6ce4777b829f76534f749cbf44896c88ca231b28956aa7c8d9dd7d855ec3bc9ccf32c1f89e992666cbee5c4b1a79725c37fa2464e1feb19a39198c963468a5932ca68b4defe15652ed927f234bb22cf2666cf79c4cc98e4f6970acc293a08970f0242bea048569e9b15c8d8e279465cfdf72363cf765f205b1b5d8b3893c6d9b9ec227f67a6536ffd726d9eea5e17667245cc6fc904d9fe9a1f2625cbcaf2d02ebd135c259fc8fdcf12c662239df609f749dc449fcb392c128c53f1210b5e47c12223b03b3d81609dcfd1ddeccf1dd272040add9fc8d3e46f2477a22667908ec8dc4164ddf35da568f23ba425c5027e7a99e09ce3389bb2bd2c40a4e7f38a979c907b7b020b725ec8d6767a689824af7be20a41a13c957dc43e4f96a652f46d27d735de7dcce4b15f93c0857b4a6835929f49cde97a36498e614899ffabfc4beb82b3b3e6c63a4892e15274bd04d3d2ef7bb3d))))
(br 111
(br 135
(br 137
(pk 8 21 0xbb09f5b5125afe7e2e424fcb41655bd8c975cffa4e92367eab4604c8e7e140bd13a6b5df192bd29b27f9b246c30ae171be1439587d274d6d7816689120d2f6c6190a6bb6cdcf146fb948c8507c62574f58e3f15a76b9ffda4b6dda52c8d2374f79b8dd439caf29c26f91c46b75e75a58e5a9e43a7894d4c7a631b6f2fd11c6ce1ba791df1e8f9ecdf2a42bad457eed8ae026ef8f995571a6fafee81457337472ea302af3599bea2ed82c5abf086a9e17af01587ae4ae4465b1bf385fa75a169cfbce5ae9aab055e64f)
(br 89
(pk 6 20 0x6c9abbe295e91cf7828ab0e09dd9088592af83c35619ccc9197fbb61abf52743a83ddb32dd3f833c67b)
(br 127
(pk 6 19 0xa285b76917976987a69d78672466e7ee995c6a7ea59fa54a2e0b2215da6c623f15849c5d5e1f8d608d4963693244351d324a8af3f1d25bbdf24fdd3f4c8b5cbcd8dc9d21563bb05)
(pk 9 33 0xc8fbf4d18d426bb9a707d0f94d095c51026f84c9f0c953956b29da577eb05d6d3f357145bf056ee4cfd2875dcd3eb0f5528d762a9e5d1f0c77764c1bd2d9bcc32ef951d194a4f3069f963a795e4a146985c846b74d327a68dfd6ad5488704475e23475e69731af4b60b1a3bdd26f9cabb75b65069aa9569bcbcc7d76258b5d3f2d82f19751a427930ef3151386e94e61bacbb798a74f3a485bc3fdde312ada7e390aa9568cc5e87c8464ca5b5687f18c32429bc1fd15db263c12dab4843d126958648b3bd36d976c6a93eae60b0c131f1dfc660a3f9a57cfcc11988593ba546fb257e1f598c92a269fab537acc90c9dead2d1d83e3ac324b09a37f57706c48b1b650eae855945b5ebf0cafd7cc76136c57553c6346aa7e9d0695aff4f0fd2b3326d869de0f316a2d3f5942b752b5fe09d73f9f14528aefcf4c32ea11d8e59b6f372a7e93c58cd2edf82a7e8d462edfab4b62a7ef18ef9509b4e2045a8a4bd172db8d0e87d3f5f8b6bc27e09c616ec0aaf108b98c4f722fb0a5869b3bd675e81f90aeb26352ed4f41a4e30fadab976ece52d1))))
(br 125
(pk 9 29 0x6f2673c69d5a0da7e596045a3337b8acb155a0c428fe4637f37cbcefccf9a678527c17047fd734f3fd7aec13d3e37c9b73fa67793f871daeff5a4d3f1860a89eb13985c9fcf5db4f5716b49a7e67e058fd6319dbfd9a93afc6c9fcbde3d382735a4c953f16f9162191139a10da7851fae61f5f848fe9287abf49c4c13ff49579f90d899fd5e982bcc653f3b654c0f58b72619f079a78ced419c70ad5a6b34fc29e64968ed09c7ae6496de9828aec3b43849c15a443254139e91b9b7a4f6641b0c8a7aeb5fde965338e3bc3427ab1319563b26d5c1533a7d79933247683cd330e7cfe197159df59f28d8c939452bf568ae3b4f9fd53cb21ff24f3d5c260ba789ad5daa1f37caed3c5a6b8525769af1bcd3f9cf18fd6a9e8d69b5ca8fd2a9f678566a64778233a21912f5913bd0795d36a8b56e292c43344c97b568ec57b05b546c33bd1de247be19d34d7e8d4c36306f8ae9b222ee91a6542b8ea2a8df97ac916ba508de439e1ecd5c9f9eb1c32159b92c3992846ff4b223de7a8a3d3247c216ff158282b99e6a748569fa697d8269b0dae7b23cc9aa31951d97f4541e1fbb3a46f93d83bb67af49a326f46992853356ff)
(br 165
(pk 8 26 0x239db5c9fc94c92d0663718b4958776c32ad69cb2421d9c6a94253b0e2dcfa7ead3fdae770ff64b8cb123cf8b432ad69cb35e291fead1db2477211036671a3064b34afe017d38f864ee2907f25066fabc19075e62a2d04d5a3b5487c84ba54da90e4bfc1364e399ec758826c91d96cb2190fb4ede460cf1852ffd661c97c7fb9217eb0ea914907d98c895d798872443c613d6dbf9bccf2a3fd63d6066b4851fb0e2a778b518feca9b838e8391dd9b)
(br 175
(pk 9 25 0x4c9756ee337c85063b9fe48b90b577d3eb06ddf2c46f05bad4845beddd790cc773aeec4527fb674f1701e8b8ff1dd6c7fde62373f8713e77bb38dbddfeb55cfc64ad964853f599a640adc764dddf0772103bb63d15d922dbfd79b926dbfa4366e9649b9086536ef94725d27f9be2eab2a3ff1c13e7d933e421dfa47658a0c5b0705e693724d55b95c5b61c570ca6458cfbfc7f9865a246ecd6ab76f3a547457efb1facb75916eac573c75f4a3174ae08774caac6ac94d230a5d1564aee1eb5d569fa8aad5491b1d323b82b28e9831a7d3a76aeab14709446669ceeaf0670634f470ba60f06f4ca964a7d93f6e5d2c5577d8a476e7c9b8afefe48a5943bcbe75e78b83693b99ba10b69fa2197490aac3d071866574bb66ce4851a7033c92ae9af27f3cd5edd7e8321c13557615c1559761518419d28cefa64190ac41ed14c9295b6077599bde62105fadca5)
(pk 9 25 0x2744cf7f98eadc914909aa69caa693f7ee32137d5a77bfba4288abf8edd3d69b87f9f3bcdf0cc9b9cca226f27ff7c6a8abfb258e1beb319cc8ac7f94bc947be0cc9eed83642e95b8afeb7f326f355cfc2aca2134cfdc963b5d7ee92b8267839cdf7d9ebf152c84c0f75e45890bfc179fb251c5ebfadc5e8cda4dabb674d36153fe7ef21e8c619f19d652471ff9e71a6e64cb522a73d926fb05d2bf33d1cff6b9dc9b3acdadb97f449e750e774fcef9799dfa46abadbd5207cf10b29df2a51f25171d828cef9a6770a608471cc77b8e12dc9fdb337217482e0a8ad971a30b873a246633371571b1ea463e9f58a434ee98dbedb8e866235388fc651a928f5944abf8793b9fe709df51c111eff3cbccba548ebf7488e76460e2a57a0f670d1050ef7991dd23b5fe4a50392b8c3d14857d3b1c8ebf37d5a4ffbee910bfcbcd62832ea3eb0ff4a7d79d64713dae770ff9fe9b041b3282b9)))))
(pk 9 35 0xf71b1c429aefed537a7cc930f1e2d37c2af6bb4e13f98cc9ad16225821f5faf4ab4d0f5da7e8d3bc575697a7b5e6c146f10a89043c731c7a31b227eb7c0a716308a4ec0af38f02a708feb87b8d47a0855a7568ad3dc6896f7f8166cb927170f727bb80b1fee236543303af34691a478b19fa708aeff26bf843169fa191478da5fe7f2ca4e54229a2446636ac3aeef42b438d30d05569059ab8fe337b969a6fd1fc644c489fe1dd70218cd273fde4df87b4f35c197f7e91ae69eaee5f2f449a234d7908d1039dc24fabafd041b0be0d3181de118f5d6e7f30d1a9b4a0668d2c971af8ee28f06c0ebcc1a61a4e6f51784e42ebbbfe0c050343247b0e635be993f9f5102dd962a920bfc7fc3cd38331c672e4b4d5dce42e4607251de640938d85721bbe0711d238c87fa7d7725bf13419ed947f8d33f89b6552f4677d94474b0ae772f38f4111c69e1a9e748ae9c4b9abb065c9fefd43c481dee6fba79eb))))))))
(br 178
(br 135
(br 111
(pk 9 32 0x1064ff7c5a7b143bbf3e6b55a364dc8e0b78abd47ed5a8ae77ced46d93f079ec97dfddb465df95ae69bbe31421915e9a8360904d6190882a515c3d46c9b90d12eeb53f2edfefd37c0613fa638aa95f855d56ad7f0c70bfa6906ea1c235efa0f3be84168fc32055e89054554afd5e5206bde18a2b3f445d78ed34f79bdc61f0f552ab4dcfd20b59c67f030de157efa3857eba79bc2355e69fa0f4c22578aba68ec5b1f034da4d3ab009adfe1f689fea9238ec5d4739937126a2f7cdea9e251f5596dc77623bf7a3f795078642953f78c4ff47ef99ec5a3b1a75e7faebb68747f9a9df296ccf8df5efe95e1f517144f3a24de0f07fe9cff91a7dfab2106254ab130eeed07bb6e66b8a8b48ac9ba3f3d8a5769a47211df59567f3e9628338e691c0c7b22c97c5a3ea2f0aa4d3d0975912ef5d5e7717)
(br 97
(pk 8 23 0x1fabb9cbb4891ea69c691afebb57bac23b5655eae55708e8502d782afdf1ff9e19123aeda0dc856ec67a47b4853e15e602053f4ce576eda1d75af30d3acd5dfdd4bbe9984547db264d5734d34a0c5ca0c0eb641a612108a09d44751f7c9b9ef69c8ef28a5766f976762d71269ef08db2a148f83e327cc0cf625319ce8be8c983a9a411938d8dbbe46facab616c83b190286453d6a2637d048f53de51cf7d33c17afbdc05fa30f902a6bfca05df23b9350882a62a2bb2ee2e1ac782c613b8bb98cfb263e8ed7624fbe18bbf820506f902ec8efbe80ebf4c4720dfc52af478ee9a411ab264a784703613de429721817f08c6064dccf7d0691ee5b239c100d28068201cd9b)
(br 124
(pk 7 22 0x11b57a2ed91ebc720def90626426b1d88dd784d52423e41c3acf07d8242831178454f7856bb123a0f365913582dd7c6cc8ae14e13f91dcb3d0e9062601bfd1a619aab20d2c039b0f0bab237e8d01a0f5787d4536faf241a5)
(pk 9 33 0x19a7f31fe60949f53618a7c2b02b1684d07aefadac03ef847a75e8fc0357835fceb42018c885372bccfaf0bdfa7caf2aa9e644eb8e5f6c60a1f7d4782e0103136be1e3ebde4211c0cbb5bab1f4d9bfd71df0741a77c0414c343d578247b4db2af9ccde61a35d50e8d53e0310e5587cbfc100a7c52c22fc5d53c143e2a42d714a1e8fed95e2219fd77e467bd56426360fb91ecf6cad43a5f549866f0f90bdddb4d01b911f5e7701b77392ff0431efb4d564b3bfab856bd1a9af14abbb0fb5dfe168eebb0265a8f05bfc2d3b30462bb7d3e606d67ccff1898414227cc1b76188291feb04eed9ed6ed86ccd036785d1f9370cabe1e1f1d9a0a064dc2e6376c1acf5dddf57f840fb3dacfae47fbde43d34fae3322191577d5e4df04cf5f87ad77f07d08af7bc0d90e115ddd4afd7036d09825277c522aeed95fd660be9ac068c6cc73185d37f5e4a048791b8d16f942ae1775aec795086bbe4dd7d9846d23bf0f75a3d777992cd3055115031fe18f7c6a2d0b8540ccf0abe0a39e7c53c269f9714a7923cf36c88f34eb6cb3d3e7b01bb6fa4d797f1ee7fbc29a2a063e1cce5db57dc61fa03f6092bdcc2f22d4dab83))))
(br 145
(pk 9 35 0x15d175375c1b76c6b1b4fcc881b4d06bb829358cd3a6e9b2377cbb86806c772037cc873df44c73cbbeab05150fa3f23a3c10d64f6b8ed5af1534551f7e06bca6d79e5df4221793b944b4c15313615775bce3be603699ade2abd3e3b8b52403d50558e735157a39c6d7ed6398991c72960add3b5dc55ddf7c6b422d418df34e765d955696c5aba2bb576a808544742f635aed1e5c2a2723e557f24734f7a7b1af1c329b69b05dfd709ef140f94aedaa6aa6e492af99347a4d0a69ca7ab8a3375cba1f35f10c5ecf99af1c3b7147037f90634fe49babd76ef97a84e688a9df464900d4d28ef92477d0bfc434413721abd80bacefd7b6534951e1fcf28846f4d061f37dc7e78ebd5d96c94f1cd85356d8a4612a2b53e6f8a92a6a3fa2535d41b3c321a3fcec7331d76bf2db6a0dd3f849b855f3ef9ae149cd2f9bee283c621e98416a2bca1978b8e39dd0ecb5525b470e78ec10530de4029b2d8b552ba1f7bc2d7b1e40744529f06db3de11438ecdf3de05836c7c9251a90ad68c68e653fbee2bfd57d)
(br 165
(pk 8 25 0x3e33f58311a91c1f29d531bfc1f3ff4ca8032ae50a88977541e6d33e9c57cc9b96dc55297cb17f8658e764182b29a50faff0c521cf78ae131f8fc8c2a844a2ba727c9b9848e465b2d0a87c2b9e16eaaac843edd9b3559edeafbc93e3e98e99062218e3864eebeaad8e948227ee82dac4918e935f53035312bfa24d4f50df745a0d75208622aff0b8058f1e27ca94629ce7f892768f6b9d685d406e277)
(br 175
(pk 9 32 0xa85c039f1dbab1ca31e15ef9a70f7157c966106b3c4b7f8356ce9836e97562462308ee952ed7c05f9e7b5cea2e5de237e3bcbe89fcf1f8b6c0e680d7f977abde3fd085a019445c36c7f953de297f02a6d58ff3f8fb5e4b7171bc90aad1f0619c5e7c3246613b87d0add47728aa7bb63b049f7c0f46195173ecf8623227fbfab855158ef3e981a15cf742abb5f0ef7d9a7354a9ca191d918192aaf7d47f850f10ff0a0877237bcba3ec18199dca6877ab3be84cf8e063ab9f04eb1065ac99cbe946bd0f0a8c51a8f0b866eb0535fcf09d6158e3bb04829ac294c13c2faa615f2a62154d671f469a3c49b1c15dc21bd6158d7e894f2067c0d7510e0b0ee3113c4c7ef61bb33855da1d372fb2bebb6c9aff325a1eeae206a28ee259b4b3c91233eb1e361021326e5ad61817fb05adfa831445cff5590e7111df0563fe0c879533eba6819dfc12810bbe8548dd49683479fde5d61a0bb1ebe5142018ff4deac2d6767b5c0646eac715253c26ba4ddac057f02b6b3ea09c47fc7aad7534a6c12090835847d4d396706b052876779b)
(pk 9 28 0x3be27a4855caa6fac39a6e3855d0fcebd0e63f8a78bf3469766daa5b7d1dce30315de511cc2736ab04775320f150b1d8ff20c78ff63a10ab79a65a418479e27856f58e69d1677d1dc314d03478ba7f80406fa8f1913f89b8547b3d8e6a951ef26e51317d3548d1f4f7711d8e7600ee97f8e8fe20928ea6d3515d0fa8ec21251d911867de1209fc0af38ee7f8fa0631b39bc96c115dc6e23b80f54d58f0aba9bd8e765688e88c4366cce638abe93e063ba3c24c2d791ec725b5d3482f149b3ff3abc44615f98b8bad5e189f30da23b0f5f5c60b15e15851abd5372ebde729abed563a81bf91f823eafc47824a7e71f1c231df904560c221e828edc5825300eeb8ce5359d5e8e3551ba9dc3eae952ffd4765ff847fd3bca7c4f71b3a4a5193a8c475d6b0406d13137c76e200d3746c76e6124e68d83aa17ed7a2f2eb799b10f67c3b6383ece30f5e6ec863b3625426faa4804d5399c509b6a0af2ab4475c57a3b6389efaaf6771a38a3822232253b897be420194a2c2a8db5d82535782a8eb68d4db8c162bbcaab26e42311da3c7d3adfce57184c76a90568303089bc823bc7e1cee9d77ebd5489ead639bc1af28fb0653bb)))))
(br 202
(br 66
(br 124
(pk 4 11 0xea035790aacc884483edb263b7967)
(br 135
(pk 7 22 0x3ea81c17ee98a91bef909fd56f0bac3abec6c5c23746bdc6060b844d41739217f8ff0b30e01d19a1f6684584ab2176d96f771984230608bb617046bdd6418197ec1718d4ff9a8e08b78a27f2a7faa48477559bdc672479c4f8ec2382ce1701b8adb2bccc2679aeaaf3ff9)
(pk 9 25 0xea5fa48a4ff7d1aaf3478edc615ef8ee634c934a3a298a7dfc714ca9340d244f0fac355b548d06c10104f4683f20778e939c75038f004df9e6f5e69a0748b71a8a0c773fb07be3ee9bca3c9a2a063e80ce4ff2ffd02b3eb4d9e47610a9364b55b8cc36cbfa643551125f51a5e610acd12b9b3e63898c71e238abbed5213b00f88497d7546d349a7dea1f3fac64e23ea659fbf5e305d6329a24e78eeaf4bd1ef217308887f9aea6a2eb4db8ef320fc89e29b5f6449421a808a68c3b3b811836cabc845c0e1ab79b2535581dc56833fe360b916a29b4beeaf23ffacd50705c0f26dc832de7bdf4769836aa79bf556633e64344ed2edc6c9f712993c4fe3a484f99c1cb05664feaf6767afd52427855efae3009a76b9081d817501a65251e638bac81266a5935d8f1c8454539a46eb18642b72c9df466149269f4b43b33d4d1663df8fd0efbefa63e591a3f05c6216b84d3e4d01ac9ef236ad1f7)))
(br 74
(br 145
(pk 7 18 0x1f430f4dc40dadfbd7e428f2cd7c31bea2c218f4df201e395f532ed74d642bb13ea513ed60269a3c840352165ac248e9b711df8cbba317e294bc94fad78226bfd44848c7747845e73c4beff0185afa460749)
(pk 9 38 0xfa0751a176c866bbaac1dda58dabb020985dd5d6a3a1eb5757e6d5aa937dfaa9e0b00d766826eb134c32cb3c337f029075dabe267d7866c7d4aba500e651b13c30dfaab1dbad768cdf24383a6aa6dd5a92106c6f08ba49ea9553d813acd06dbf7bedf9747fea84712c90b4fa89e97d56eb46c436e83128be39763c3e83afc768f63aa7aa536882fc617591ea4d72a880c079fd7661b3c16e33194f5c8301b78322564dbfa5236318dbcb2eb00c5d76cf1773feb716b8ce6fa6d93e86695faeb63a4906c7c0a6f91fd76ff0b3d485a6afa5e2798d774c8ed8ecf12cd6b9bcff11006327725e157faadae2bb024b22dc66187504d1ffee977ace38447484e2d3af476bf39b908b41c96ab71a6aa52859038f23c9e713b844dea2d62527c8cfa2ac66b09e92cf089bd76ba7f8096e4db894d6ed341afdfd5a249543a29e3805fad73798efa3ba8b027fe088da751d38a2bb8b04d60ac6aa963a3d06ad2146c4f0b844773540d44de7f9fd04010eeee11eee2c669bdc606d76c8d694fe35e78477fe08d67f412ef9177b4982bb87306888c8ea6c9bfa67968072b5488e2e8315f9a95f5be89))
(pk 9 24 0x1fec42ecf714dbebdc52424de38a9fe7d5488bf739530bb3d32927f02f366795ce5bdd8a6cb11950bffc67c15dabc447b10bbeb3fac18fbac87ffb965d6f29f5132f0446594d396b532d3e478e990b893a675f0893d67f7d1962f063dd4c448312793b8c754f09a21df3cde2a097fe70ac3557c782afa9b2efc23dd65aaaf9bc2b2ee7c72325b893aa0c9699d32bebbab1f5fc0c0365abe0b5f0e786a1c55c4fe425dacbaccf1ae54315e79e2d72dd65d12bb128a35fc38afa2ad5559fc776081e65ccb1807a67bb9012067f55b922dc6eb65b047a07af73fd4de4f247755e63819ae9b9900dfd2410e5a4abc4409f279494da6b8dd5527259213f825c535789386bccb111749678c8f94caacb2a9e03d3576bf3fd363ad36559e59ba112eff782705c63f8b84f72c7ce0924aa4febb6fef847ee035160aac26cf4d8990ad7e9b3ee5bfe479969171bace69896b)))
(br 210
(br 74
(br 117
(pk 9 27 0xfa55363e0bc6c155a2979378d31fc731c0e323e9bc0ec7797b28a4aad3fc82f29b6393c2a6f3b055e74e0c75abf320aa29bc4f20dd883226cc60e7fe99bd343bf28d03c1f37c7e2dee8926ae8aed52496841bfd8e072c92789042c9ef8cccfc4ca51274dd66f0914d48ba545bee174c5d4de8fb318b85acde52c79f47e58adc9b8b43344afa99441abacdeb239e41d74a6833ddd615856642bae35b223fe349a835d794c8b9aeb20a47dbcd75dd334c3e3fc3e9f2a597b1a62f363568b88a87ca69955a6a6d28321f11b19a253209bf1e1e01c7cd641fff69d0622c4827dc1f97c45ec9475cb2162bb15c2ad4d80f792cac56aaf2fcd35c929ac729fef07cc37f8df094d2cb1dbeec7f815fa35e984a6c0a2f75ae5d07639ae1927895e60c4df9a9e759f8243d8a91ff12cdd13c2432fd71d37d452e986196ca8aed2f3d601c668a36a93fd8c0fd139432ad35a2cba9b0cb78d603a50963886094134c5462924d8556c96879f506a21f6bb57379fefd639ed3f537f)
(br 119
(pk 8 27 0x8c99bc5bfa3a2792c516ea5f01ced21a3f4ad28945dae231f34dc51c52c462f63da0cd546d70b9d7ca681c475b568a4b414dd7583e2f3224bc89f1a250b1ba92fd5687dd60aa9e6f4d13d3f9b1d4e2dfbf5454faa78b48d8b9ac4f56ad4c37fc96d74682bf42534e28d3dfbf52faa53e761f13cf602dd4d8fcbad5a87e642f9e016e8913dab821cb1b1266c624a7bc703563bad5c15368d4fd82fd4d531648d34d62c8f829376083f534404d1d4a9b5e9c56385d1b2eb22ad469ed041e5126a7b11b63df9ba65aa3af9b8f88fff128c70afdae6f4d3db187dd73e5120924660fcad5a5401edc939e189e4a4933fee07c5c177b3ada6925d2a75e3b04026331cf6d7f731ebeff)
(pk 8 27 0x33e1e23b1a56d503bacf6a95dd3e09bb25a64f709154646cf78e23cfc223060cd527b1cc34ca53dd641ff1b8d04887c6f05e7a9e5183b098d962ff91a7d561f2ad92c815ee3b918acd1edfc870944eaff7528fe15cb31beb1fc7b7fb1c549e0b5fe7b996b0146a76c19b02ac79ad6a9ed95b8eecf0cb4c227b4daee59d7298d67f5ba3f5129bc84865bcc7165c4ea61947455e14ceea6a56fe03e9aecaf85a8fdfcc32ca6b1f3d2970aebdbacffb5a367593c35bdbfc7fa6f5c9b0a5fec713cba556e9fabec12329aec04278ff53f701cee2dc19a2afca2cf9ff8fd76d705bafd75bdd8e7f8ee3d80f90ed6e9b0cb7a48fe5312bdbad76d720c3bba2453314c8ffb2c71531f89d669bcb2a21f3fc5c495d41)))
(br 182
(pk 8 24 0x3e82e060b744398d347743c72487825d1901df7043d78c7d620fadb29a171dd824f1aeeb7d02c6b4d8217590886f9534ced3457794fb3c97fac8b1fcb1188a476d967addad6eb1ca3ada848c98c2ab39c2a7fbae646f67264bf4c8abe9d79d1aaf6cbdd2184754cf560cf4531e644f468cafc22af7ba43491a6e6e7903c9949cb15e2e49064194cf5bdcc7830a8934e89362e0baef2df42a4df5a64d7173571254fab392ae688bf72e9cc18182189a549b4774772493617ab0a88a642baab8c9ff0cac8b38e63ed73dc2638c3f7355aead46a6552ea5b2f327e6b96ff2e8f8fb827cdc8928d44038798f5e6f6753)
(pk 9 25 0xa2ce24147585e8a0ac6cf0f99c17a2b233c1919dcc9abc444f8be59aceb49006c7eb249fe486fdecb1ffd49b82bb991fe1dd9e7fce1723757b121fb814e59e3fc2ecf6587e6d0f609643b88892fea64185cfe5b6cb4d32723b9accb49089061129a3477ce2e1ce4943c96726bbf19f2fcd047047b464f28b36ce4da99ece2d5459866fc71bc6f53cb1ef3fc68fe4926f3e780ca4b2d29e7849b7faafe516ec7191bce337ec5ee6b10e1229b2d9c5a9bd9e43a22beda7823ad4d603b931fc4950e15faca2ce59579f57621263e5dc223ec7f15d9ef7535c2cb195484aef6a24329a64ffff9c4591f089ec72d452b1707f194bebb4ad441b4fd4c29708b518a8bcacf056382c8be5b3e6453c01cd84899ea62117bb2cc67feed2b712a3c2539b67097957badb2590aa653659055159e72a2fa644191120f14f35948771be899e6c92879454614dbb04f0f539288decfe14d8ef061f6887dff3da34921113e79b88c1d5f71817d6778664ceb75143d82b241e31514925bf972c11117ee234965a1e23c13f8566a98878876b0ad37)))
(br 104
(pk 7 20 0x13cd567b0caee6d96929a11279aad35fe27e927d7ccf6310cf84d97bdd898df42e114db1c776bbb66f4dcf21d7201c3c6f55e08f9e59bcabf7af0ff57eaa6b04194914bdde5125cb8b0f4511bcaf0d11bc6f490fb3d0f1dd442e60bfd088cffce7f)
(pk 9 25 0x61cfe0e17147ba8f8ecc3e09feef8af198747f7d0668abb3dc1af620ddb92471391d838576c3dd149ac030c889ce83df35b89e77f2dee2b824eeea5142c51845d57655966b7cc15ec6e8ce6b5ba83df35b8ee0e1795dcc39e8fff9df1f72e5651311ef01a1b7972db2c9a07e0a1135b8e643279c4a649202a3ed0f797379b04cfcc8863ae6e1b501f9367d09bba1d09bc1ce7fbc8ff0570609af26df46f1660d1eebd67fcd0e0d98b5a1f633a8a1f6fdec1469d6d64f289f5826bf73d8bc242ea63a9b64c2e497fcd61120c4386215adde56c8372cfa120eb38438c4e5eebb3fa1e83c060a03a87929e63a48ddc48b583448bad7da1d6108a340772c7fc1d18b2d079af260cf96ea4307f0bd570573647fb8ee0bb3bfc0e9367ff3891fc06920444d7887f9f4e5926c62fa5e66a8aa8afa06cdaac24b9bcc9ec46291327b2ef90e59b29a4de73e9642ae7bf7f0e01f0d6fce1dcc4d9ed230e6f61b6b44cfc099e6d561537c1933d427f1819497bbe3a127fb880d5f33f2cfa1531ba18c0e3c018fb2c5faee1))))))))))
(br 118
(br 174
(br 98
(br 120
(br 102
(pk 5 17 0x4cdb62efef2d6aa3a5515d36d74792bdc55811142d76d323)
(br 42
(pk 8 27 0xf62128fc0e173bde4c2d5cc341976ff713cc3c7fd7dee0b8f6fdbbebb512ae7717bb91fefe390b07b61e70d10f7fa981ba18774a21f74ff9701f5c3b928ab22a640ed5dd683ce7b5ba3c3b2a83d77ba5069e8ab8986167bd6896899dfe4cf550cc3b40f7650eb8bca1e72604366d5dd0fd2605d7cce71ddcfe55b9718d1810b87e5d8acbe71aec494cabeb3d9b2e3ce7f4f35e666ee27b62da78ae2abbb5729baeac21cbbe05d6b43fb97917c7f5505635f6df638c0fb5451ea9e17c6dad779b4a8e6eba99c16a2c80fd3cdabafbc09ee0cc22db8d8151758aaee7f977071703)
(br 106
(pk 5 16 0x1568308a3da6ceb356ba7699d6ccf8b04f936b96b88efe17)
(pk 9 26 0x6762db477a7ad3d8b7521e257f6b9d2605fee427ed0d9162a1b1a53d7cc9bd127ad88fee9130e67efcea777b83945183f1fb891d1e1dc7fb92ee06c591ba836ec063ba8ad73fdb3d259dfba9fc84ea8d328f0feff1dc5c467f13715162d2f6e69f481a3f5177d7e1b91c8c031f3fbabddb20d4b84a3c7771e319e1f9b566d3cfe9f0ffea6fb6ab5c6468e8f0db64876db0369b9a7b7077ce1a6c4170b163ad3cf8b7b8ff037b0ef2acee6dbabf15093fc7f80eef3914720367ae35e80de5815baac17dc645a513f3a3d544ced1ec56ded3fe7478777ba5cfe07bf07ac0a8bfc3bb1977ac458128d1dd554c2115775a3f8b80e471f8b377b6862b7b15b67f7177c8ebb309b14ca3f2a81b982ae915d8bce1708b2e04bca8b386c456ba6d9325a0c0c6ae55cee48ca2973c8ab2fbf9180645b710fc8eeaf09d40c365339b8a6d0f11e1f237eeafbebed447852a3e0c222a9e987b4f241ed393fb16efd695604951ced5575748e71e6d530bb02ad30a5c57eac478331872637deb6c15c3df1d037a7ada4cf7db5718d85ee06c58970dbddaee55c371506bf6b6964dc43e47dfd90b))))
(br 110
(br 132
(pk 8 30 0x319ecb157ddd35584417eee48a7ed905cec31a361b5c21877d9b0f44ad5dd5e063d80e0610d4497d60bdf8af7f086030a03b09e494c2d360406d78785b135f33849480735ee0eeab5dd0f6ae1f7ba35199c292dae2b84df359abe03228453ff11197738c7e50f7204fbf34d06633555e738ca42959afc299dfce449bdc0bd5543b8c30a07419fc2ef70892c21d1ebaaf93d30d2b893daf18d84e5af43)
(pk 9 28 0x29c98e213b67af74b82464ead6e352dd8cc3cef74b825851e11b1d4198617deefd85c252d0fbad357891bb82b5c613901c5c0388a9a577782fab52ee1730aa7b8a0989e526c46d29b3ff5a1e3f8bbbe77eee7b2a952effbc33aee4f0ba44c69bb50ed930f42f1e0b858075dc5d9ccec64b4d17ccfa788343a9b149df7375dc9b9e7e558be10ed3dfbdb5318505c57eeec767c0b3509f85aecc6d2614e66159dbb4c0c63058c2d6efa1e72032ebf6556b9cb38be67bb9b29f677c2b4d6e0183d0b5db3bf9756ef6942a950cfb67f654092c457ef47e13e863f6aa2baeeafb4dcc31d64f3a87b557a3c672a8ec3e8c28c76e9b5de0c749155ce99bf15bb5c873554f9ca1e9412052af38f45731b8cc2c09deadc395a0e671702f772535f915bb40c12dad35b88c2bc85d5ae33bfbe77))
(br 210
(br 157
(pk 8 25 0x7150c371ad5e7f81d8c69eadcc9b79c132e097ed9c71d6bf20914fb8e2afcd0333edc5c87de272cf810b77a634b87d9cae1373eca57e1b92dd4f763670a75afce7f33ace61eeaa19c9caba523bbe317f7b6bdc4dbc085046dbcdf6a04b196a1140ece9ada5708712cb934143d672503f0c7fc3dfb29157cdca036d67351d2448b3626299fe6da4dd0f77ce6561d92d9edc3947abaea256132815f4355b2c47df2eb1957aa2aebcdb8db5781049b42fb8f245d912c3c4abaf77913da715d3d05604e55ec68c4b9a84b5586d8db46a7e25d575774f4ea1efb9b2572564563e050d52b39528e92d6e0ad568d1508a1e60522bbe9e09bcae7ac2717badcc60f449852ffb0b)
(pk 9 28 0xae750300c156ea19ada617a205c3d7e3e76efe1156c05a2735a5ba1e2885b86e925308a8486e5b3a48a0605f156a4401b3dba3822dd397bb9867b7149ad34551a7355915ee994602ade8bfc70d6e6be6e77ba49bbaacc911de5756be68d36d101915e50f3196d87393b87d5fadcff01ba9159447d62b4a1dd4fa631ddee472dc61cee57029491dca1f8a39dfc0dd0d7e5b8b9d57af746569fc8dcc7f6510f2943f6991c7732afd4322839453d23ecaba4375fa1e5b7107a255a83f5b480ba2ce290adcabbf67f8ee6569bad0eacfbe0ba86c50ca03e18d295ba8fdbfce4278814fed65686c1556b15448b31b8948b7e2d3aea8bdc06cef28fd4088a070f9fc6906e1f8473fc0606e7efee1a1fae8eefdbabbc1f5105dff4c3bc5e1e1f6dcd7eaad1a47d0ad5d56d916f9cee7f194488f1f9de297ba30959adbbe6977938b588e9104adc9775ee0529057381ed7b))
(br 194
(pk 0 0 0x0)
(br 240
(br 100
(pk 7 20 0x77cdf39afc8cc509f94b0e8e73711eba8eda716bcabb65cc067d11d287c9f68adf312fe7759599dfe12356d6aa30ee625f73187d760e1be73030f9188a9592dfbe91febb88afdcc8daa56910fc7e77cc5670185cd6297ec035dc072abbe520d50d2201cc85344c3ddb4ee84dcd8e7d3c7f83e067f3eba85d2f6e11c47eb2b47ea0406ad7b)
(pk 9 30 0x3a51dba1e7f037aaea2a5b148ae9b5da5c24159fe0b512a98e99402859187cd42e232a7bb7c4992bb77483ee9751543c573183a3f3021ebbc029943ee55d270b06cd4ef126e943bdf0142fe6bb1df3296d766a07990061b6187e2ab0e55ee468ac556530ab4f763a15da9a7778b54f44b2b0d68a3f049942c039702fe64afbe05dbaee4bccb98461b755fb89545a8935dbe6117b54b8b55fdb9cc8a6c56d24dc913a431f481d875d0db87e18fa5edcc9bbc522fc3bbbd6f76ad1496cffef9b4f748b620b21fadd40b699fbe729fe2d4526c449afd5443f5b8453a5d6dd370bf0c498b508aef14bbe990d814f2aeaa55839b5228d6293bd328ac078fcf36e173938fb82dcc09555d82fc4e4ea3ef765fd8bf2287c49a7af9b0eefa56b71c346c088ae26c554c2290b8e189a19c8aad3a24dd8a3621dfa6874498a1d3d37daa72be68e489fee28f755ba5609e7563466f94cfee2070c36c687ed5de486655b80f4c37c9656f79e9ca8fb03ba3b4e8d456d403f4be7245b95743a654f41e64fba04257d4df5b81c8eda1732b8f0cff01de96e3e6c4e2498eff9a3e1f8ca1f1dab5c5d415f36b5da3f149377b))
(pk 9 34 0xb622c2fe4d704f961050aaffc09c9df6bfb9a7ad13fe92285226e1b7b1274fbbc9bfcc6722b882d74c24b6b9ec2f6e4f9270d93ec7bb70d30e90ffe6d9362ef82bdd289f12ce4d67ef8bb891f1d5751aa1a65767b115c4b68c52bf0a5fd2e1774b4f4a4b3be095563a06fb803b26c3afbe930ecaee554fcd3914fe7b149876c495d42e0626e363df0bd101bb507fa5df14d023fd777d069cee2755d46116fc22f499e8609c388e52f72863eefb145507cba0312619c79cfa397f82a941d22c08919919d34c67242bf5574a5fc99c06453ca3dec8747ff925a3c4ad2206d3d43a21148acf66746a1a5edc1fe2472f60348ad9871224ae7dc9f3f9c919f3555f8aa29e32ddc745871568611915cc47d223670711a87ee4ac7d8a4d3147491d95f7c56bd60b9b123c2f3f3582d946d786474fa7e4a61315cfcf54bb89cb682d1faec1b3bdc32578718b3e4af9575eaac456ff1cfdc95d0d1ea2ef8ad44ac56abf0585f298376ef6235c3a3fc2895df3b8d6ca08a1f64ff7408c5d301b4f35))))))
(br 106
(br 137
(br 105
(pk 8 22 0x1183cdaa88fdd372d845350ec9bdd8458f1d137618f71daaa661f30fc9e41b2ae99e4bf0facc2a3cf3eecb2db17c562303bd8e93d83a2c3ddd96c3f322661f03914b62ab2c0fb57b916b73da6508b67b62c5b46f70f85e88551365984cdc2181c22995d890eaa3e6196c07458c3f71550dd88c3804f9e98549c1151aaedc46c21108ae606fdf6862ef452f283dbf2cd6c4dfa8528b552100891d29b9de2921faabe6e1893a3cd1835c3ed1e3b0bafc521596f6606b86b3bb2df4c0db2fecbf3164538eb64cdd66999ed76834d9f35b6de255b9)
(pk 8 33 0x8a46375dba5b559b2c2295364aed5c026f96d6ea23bdec0b06423f7560bb41bf1e708c7d2c32dd83e6be4e435e225944833b0efc93ec02c0916491496f3aa9c4771e05014e6b722937569ed660162cbb3145f07fc845da96cbb23a2439d1ee27255d3828db1fab28e2f3b8d1e0fbdb88449672832dbddd443288554676c6170c3579941b25834c6ad21ce56a371752d9c80664ce07f38abe402a2778aa4571a1f9aabcb6e22477a642e0e1debf25ba51e62b8c7cceaa670fba576af06d2f3292c57afdb50601ce995d81bd30a8f228148c1cda55ea1731847b7896c5525b8ba96cc5d78908a55dd98c27c9b5ccd))
(br 132
(pk 7 25 0x8b1944d56c5a546a6aa9be23e330cf6114269220c8a0e24bbc4a57516b82912677b7f1fc7c62d5694767b0dd5a0a1f6bf107c31cbc1b7faf0aa074fcc6ad785561ba49dea2c587caf7bd908c1dc312893bcf6e31144a491357a8b16d771f7049373984764971170957157cfb84d9c2e25120275b9)
(br 157
(pk 9 30 0x19f2c229fb4e97bf672633fabdee230ae28f01a229cbadfb6d711e99756716d7f02c1bc207a8d7eda72459e1f730be9e5fb41aacfe45aff39b5364dfb9fdc7528c73439afc8ad535bc20a8f0ddc52cb3148e44bfbf2ea70c3448cd04a6db98cf7013f7a736807026d8d0dcf2fe65a9abcfda49a6fdb8ac22af4d69e0115ce2cd2b4ef724ad9c5e5f40ec8afacea242fda6b682ce2fe2911fdc286c016f7d9f3c3711a421b573957e2a09d98481bea0ac58f8f3a6af5c2eb3c859fd8146aadfb6596db22312a2ce5fb419fc37493cbe83ee058b22b4eaf4792850c3b6a95e10372dfb4906c3751115a74d339282c1b70d6624a88d667f058f8f2952caf9f4b1114840e8d119f7c9cfb9ee0375d492f731d69e1dd5a386ea211259fceb12d94d2447cc4f888e5412d68f08197850fec4d39372a1c9af70dc55762b81cfec089e8f6c8931a833ddf402c20454a7a3a3c37512af39c805b2af1a669854a9a1bb3be8a877144da509cb33813c3658d2114a4b12cd0c22574224b0dc6915c02d93eb59a73f244130a8ff232d371f7ec6986cd60123525d6c0bdc4f26be826149111e6e7f32feec2b65)
(pk 9 32 0x1c31a40e421aacce64512716751d3a70dc84148b17f2bd51f7aaaedc22954659adcecb79a0268edce69b55a358b7ec540470dd5e5ed345c5582d1baaccf67d126980711524b68f2dee8f08a2dc48f6fe94477d04d9aac76995d96defc4e4d30144dd6d73998683f6cb5aa56610965a3814bb3ee9f926eda8fa30b2dc5d6717d210882aad2892465daf48df5a6ab009e562f77b14afd29a685c67b9ed3f070dcf2cb1149b9da3977324b1b3e45cebd7128ec4f50eb6169a557b3b2c2e0a9fb6689c895a67d716705a884bf845099a366acd89c828d5a6543bf64db11f905ab4257a3b1c6947d3d84a3793ff523cd5e0af7a2759fc47fbd3845f98f7d31d82b87761db9014969b2de7efda644dee05eb5db2ce53704cd0ac131eca09ba30d42a5e12eb7d559e45cf202b4d7eadb77d5db288f39a6cb56a7b5e09c5bdc131e5d091abaab5b2ce7d7bd1391f6d))))
(br 90
(br 137
(br 102
(pk 5 13 0x3a928d62536ced6e1987351a09f9269ee7e09b8777118f9c3b6c9ff7c5b2784ff7)
(br 72
(pk 8 22 0x2aeb5f79240226d0e35157c8930944de49217659e415e737cae056e45161205c4099166461d18176b8893392a85c5ab6b0fc2b84c70c2b2f68389fb09d2147215b6a2d449db8967cbf1483eef00eed1edac25bf14aa8961f89887e6b2d4811d3b51e12070b92cab3f1ae7c55e23de5d982d5c6cc34671489f7cea5501d6b3923e34f2c30b136e74a2572f2ef851861e14a89d5185ddf2a926ea6e5021fe3)
(br 42
(pk 8 18 0x550fec98f38966bdc0ef22587abe0521ed6ab4dda67e324804dac5aadeef29ae37239256733d59b7166d0fb17df3d9e12539071ad9e7cf0c196dee008d56ead719ed5f3185dd2ce2492219b41356f2cb7146abe726071661b8ccbf74cb98da148d961143edaf24b9ccb7b3099d863a738933a49b55f3180458e709399a15c5ee8550aea6b3bce627abe8f5d3931842ef7b0385d32e2ff)
(pk 9 22 0x38d66a2619de718a41a77a8e5b6bdd5a77ba8ef16f3bd92c5be323c944924495df33ea4c235587e151546bda46f761dc661be6a4cef737487b33a50f9376a937b82867d5d49f9149bff8743f1187c37721579fbee1d99df23397327d24515b59b5dd895d48c525b62de4920e229e46b16f39254985d7ee91140eff1c32af7155fe6712e2d37cdd2263ef2689ba527c7c159e5cdcdceadb663a6cde41529e3685749f79257e099fb2daa1f1302a7a1a33ac4aa469fa1e72f22fb8c04c7c2ba7be3ce701c5cab46492af64cf962ec7c947b36cd0bd99e5f78f6762c74d0f0a74f7c6d6ac498aa9b9cb8d35e11a93ff32cd7a8434a87186456b311f5391c3457b53e69b9895846fba87c7645f49f322cf9edd0e7530c3474ddf7c7bf8d49815344695b217ce78bb7))))
(br 127
(pk 8 24 0xf21629039ac0735f65c9867319c7c773e0fcc83eca0fbdd3e5bef8ef43eee5dc8a46cd2deadb20acf7ba9852f13d0f4d8ef67d70735c2c1f05848abc549dd24b41b6668b7ce452680944551ee959948b3778ed6ef6559edcbdf687b5db7399ae7b0d82cf3810d6f4c305eee796501d1e1bf528cd3af7c075b7f2df881454025b1484d9c636b02c48274e1addcf2139a32b3a5e9a27a496f7e1f55)
(br 97
(pk 9 32 0x1f5569cef47cd358287ad39c87cb64902a343f719fbe8946813d853c30b8a3b5de14b861a1027785f9f137cb0274664161b25c2492d3b2df33bd35b10a4ce5b67c27ee5d8fe1be90fdeef2307596d34f57e8fc58a245077d1bb71b89240f3e29314aabdc16e63f9ec163d916cb392311430b597654f672cbda671243c5cc585d10eeac13d205f70169fa27f713daedee46bf74b38f84bb4d63ef05493f99d56240bee398153d67c585aa84afe495b05f30e7ded69f058e7dcb6093ff4b6a1b1443b295f8b6ef2c67c9234845e90d488122e09011fd25a7699c87c13ee3fb5b299cc2091f4d62cfe0d76b904df8e45c170105e5c34c2b0cf642072a9c985aeab26e92733a5b42edcf2231279056bb6a6ddaccf24b7e157f3164b2e4b848894ac6714bdb8aa7f15dc536cb1784eae932fdf698cc5cb858588500b907e64b605a48245ccb09214684c558b0bea2778360a5888dfc2ab6990b8b6179cea39f769b281f469924b8afcef0bba4e7c7df)
(pk 8 25 0x6b4d670504cb9ee57d9c9631fb9c6b6256ec5a0c454d8293692099701d6d7f4a13dee87b91c9cefc12ce095ed5acc73efb534ed20e834f3c61ab2235cbafc64fca4ba8dbeeea97013540bd5d934d614acb025b51a9fb0226d96d52f4b9df730f08af22ae4e9bb4286c550b81dae14a48d7353f3960435ce1a80e2e9ad3f90129a87b5fab59c89462b3a95d9ceb6da7f1f9d7be25f712425eeea55672d858a2c3096c41555115c532722bb4e490b9edeecbe31fc24f7d37c9293d94129a3696c229b06c5225ee8d77c9b2e4b7910b900828da9b85aaab42ea31e794f8ca9bb6a5ec5add4536d7391efce670a8f4b99efd5a7517598fba4ef))))
(br 120
(pk 8 33 0x6c8aad73db1692d31ffd622addb506de4bbd754f49578bbddcd807cbc15b4d8b09336c64b03012c6c2f0c3cd9a23ff0f03b8abd66eb4c9ec5c550d35d321705df89f073fcee1d98b3ba31a736128785d44aa4774133a40de57775857281e94ac7bb371698358b2357ae8b8f86a1542d1d942488aaa3f8aabb155fc8b71abe3530c1b1ffca4922a20c2c6270f758fe0b173282e636b88ae32ad5818177e114ab747961465d0d1dd2b685dcf73e4d81e836b819777f8d494772458706d6e4b79559d21a46bb2ab179ce5df)
(br 186
(pk 9 31 0x7c613feda3de143ef26b39713b9b5fc0d7969eaae6b0ef3d1294d34b12fffd736f590f3fa6bc97d8fb14ffe719cee9792daee2976d9f9aa2e7fca53370d5a1e91677a7e0e721f5991dee790f850ab1f39bfe7783e74b84b883e37031d60d18bff1dc3bda4f8f806f7b302a383a5dc6ee098f02b388f696c769aad2b47d3f3591d1e1b90a5dc6641f1fdc326e6162acc8e72bb097bb6a7efa0913f77ace42b57938ace093b975fc03dbdf25dc479bb0185c96ce62cfcbb8792fb539217fc03039d85207613ac5224b31f0afb9d62bbdd6c1f3080473bec4cef7f803f775a5c25c78ceb1f768491d9282a44efbb15a279dc671815c775276a96de496734fd196e3b9fe0a033af688c155a074b89a98c2d6249ac8c14ef01e0d8ee9ecbc5d3f7916773bdc65df56abac29851e6b39e985d7fedefb27f40bf7a3c342fde5a6f70ff5a3257ff3bdd41fe30384d8a13762aaba7aa05668fdc32d9c501e0d9deeada9fe503ff0457d6e6d3bb4788cee70c8c4c0bc5c77709ba314a4e5b8691d3f18bd6714061335c3c8a1f788933bdd5c612e1dda0147c4dfcd687a5e0d0b)
(br 74
(br 210
(pk 8 25 0x15f0e0d94ce2a8e85594fa61ba9de921f513585492f6bf1ae0765517926ceec5b6a311cc8aa246b32a583f6e2a8367fcf48792d3d6b8596e1fedcb6169a459de0587c0ef2778a5ee8c53d5c03d92aa7a9398bbb853d60d81605dbc3c5deb6b1cc77b5a1e7b5ba4e77045564931a1e834d9867f3d987a2011dc096b24cd4c8ab18ac1cd3fdc18ac0d6eca149aca6b7da9407121c4cd11402d72af16958ff24846d9164b6ba577ed35b986ad15689de8787c72bdb141f43ef6297fc776507c0cff314473dbf8ca878911c0f6e3fb988e2b85946647397598eaf67ff117)
(pk 9 32 0xd65526d242100dc5fc7a3b22c3e5ebe89ecd568900e646b3b87724bd8771fc1c5c03ed6291576c5771cb90dfbc207aab52ba33e01df5fe0b925a6ad316456bb1406f58d42fb4edc70edffe24bfe61a5eda296b9ad3d0561b0373b9081c25da55bc23b6d1215449c54fde1f2634609b312cd944a414a57f4b934952fae2575c9c297f8ea8d8b6280dee46cbd566e30dd1e42a2d6bb944a40e257f49c55c5ee09da973fdae031ad8d337a114cae2124a554698a634cbdcc3e9be8d76b314527dad11929fe6556a3c3beaa62acd78b3fcc53fa64ab79469398c8b59bdd2eef06a944b7446b5a7eca3ea2cc301c204afa724f4744ad94fabb464d8feaaf38b3167f779ee77057adfe32b4e3700fd647ae2a8d40e619def76283b839fe0371422d1edc3faa98607e331622cca487f62cef4c838bb99c67fedd44ff4fc29554f52f0b))
(br 156
(pk 5 25 0x1e2a994d55eec39deb77b100f7ce48d5e03d271ff770492f6a5607555c455026b6b9374f5c5)
(br 66
(pk 9 24 0x3fe2cfa1f1259c0c6a0f8988a0bccb8857bb4780e0faec571173926dc22ed1fcadda99715da3cfb8727ca4bb0fb685dee5b24f7d7e09753f869d476e2122a3526e1da70fa3ddf12fcf98a137e6ced5baa896eb6b0ecda3e4fb6432b6dc75559a3dcc89fc5d12ee550707ddebb1c9551fbdcef35b6c9c150bdf3b8144755092c57b84a6a652b1142aedaef86aaa6b61d6e262a86a3c2ed70d8aab727fac10293d4139a5db8956fc3e09a7c0ec3836b7ad1c9fdde3f956a79df61d6e2adfa3f148498d3e0d3501db65e8f1edc45c97b0ed630ddf5d9de63a03d3e0ddddfe515db8c24372eeeb466308a23a3a1225beaa85701fb85700c8a0e0dc779de70ec8d45df03898490981b8cbd553af4ed31dc47bf3beca32be8ec4d6546018935dac3501803c0f16d73e936ef718aaaddb9ca829ce49157dd5a61b8cef2eeeb57bbe114ec22be81d1825fc29195278b14f76d6b81dc8ff3285206cf32713bc767bc45699ae3c071773)
(pk 8 26 0x3e976fc8b0687d2e036ba9245a5106ab4d20587bd19efc051e4d8933d7aab5c2a073f86e0a22b4e121fbb133e2bb3f8ec3e8f0903db96f323aeeeb41174c15de03ed1de69ed75d11a601ed1dcffce1f755b98c7de20d57d76f612b3a3fac7701e0ac1b4bc47e07a5e6a6287f1fe886aaa2b98c7fcba6c0225afbac4c13ef9b15d85290811de12d733a5c92eb741a458367f805ec5ca280a1b569fed7ce0515e4aaa47fb5a1c9f663a7f4bcef1df6a52e214a4a4e14b987b94aa9fd874acef6299cff31434c3f58024a55b718a035b8bffc228ed244a0e9fce2ab15df338fa0d45ee97479a4c48aa0661893c4d3993db5d5a1708e09aadd3d98601d177dfc257b6724bbc779ec77c294ed095541f7f516d095eab407778b)))))))))
(br 182
(br 98
(br 145
(pk 9 32 0x239decfb71a8bf43774bcb1cc565b5c30ebc85d476ab258ee11dda509962d76052e362ff019f55ada11aaf128c0ded755d90aa8f28c7913231fe34ed3f6a73c8198a43a356562f1cef2911ada3c0994bf6f2e450fce3ad73bcc7ad1b88f8c3baf7a49eb88ee035dccaad62dc69b8518af30f2edd20db3f030a1dfe5214f92557852fa0d4a46e8d0a7f4c0b14df1ca3e5de5995a735eff1dc63ca8986e3b5d24115d5ee30ee4f1cf1cab53192dfa6286e654622d096dc8c981890e066a2a09651cebd3364f69628792c1a634d9cbd8b1699abdfa41464680ce447b7c80d35279ed62dfa1f3957ec806af391b8a975464ab638edc09be06df90887e8dfa652d87e3c01ed971541abbbe9e58677826fdb1627a3d96c0a6ccaaf7480cfb75ae16107b5d5444f2438531bc2060b00c6ead0f986639961bd1f2553f5f5fb3a8e75d94dbb2ba51999b4ecf2d7e931c3f7663a8b5efc85c62a897455a8cc559)
(br 175
(br 186
(pk 8 33 0x1c903f12e3904967a129b46a1df2bb92c527a62a0600f2ff4c7209be45849f5fa779fe5d660594e28770de6e63d148b3f8aebf39717284159aa1ccb7590e3fb6ac44165bab1d6eb601977cb7816bb32618b25b4bfec63b7f584acb4cb916ad53606ea5be318e6f599dee448217055dd1a4b0dd352e9b3577f32c2dd69903097edc71e3af93acbbfc5bf520a56e309550e2a61bf69959d682e95849bd1853acb1477)
(br 210
(pk 9 26 0x77251057564c5029525de40d66ea37ad86b6e37b8e9863f414061ca153e3d1b1f2b76f2506a06b2618258a186d8a3149a0ba9ff8e3878e463b815bd753eb775170281495a359add542e13ecaaffb2c9c857e9071c599f7530ce3a37b140a77938728196d7e629863b9febafdf58176c6b4979912e2bcdb255f848d88b96d321eab5d567441266a6d2a38e819fc8c695b82a1ea767dafd2f964372d80d348d54db5254b9155166add00d3e5b5d0dcde2a656aa098b63b0c2a55a22c5e4570dcaaeb1263f9a7a95262d5544374fd998e21e54aee2f37239927eb4a4ad2bf8e5b2431264dd442fc89b5ae1715448248ce3a6fa66990bb5d6fd4552ea3413abe94532ab2ccb8de4aeaa2b8b16a920e3936cdb8e5b31e0d1aea4a2ba6b9102904b3b2f3725f26879c34f8af03f3a9057736287bf40a6a9be40cea99ad0b)
(br 234
(br 100
(pk 5 14 0xc7c5ac91b8db12da3dc8adc773fd7555dd527)
(br 217
(pk 7 36 0x7cd774d2434ca3cc50ba1d4b9cac711bf52e1717c1b699bca79f15c99e35130eb2bb39193828c5a0817b4a771d48e520ea9c8db952691336f24cc761ca883c3ec0b321a35b96c0b72aecde593626f8d29f63622a4fb233915be186d0ae1916162453e82cb4dc1b12a8f5bb7d98cae21fc5f2daae19648c8287bc53eb29efdf5)
(br 226
(pk 4 10 0x2b8a9188e7c695db4c6f93ef1dad2714ef)
(pk 9 29 0xc5bbc0196c8c5a9bdc624c0dbbd0f5dc8162eda4673901a1ed739127b548d1e9f5dc2da6e329ff50e93d27bfb7562da6821772e9fbd67a97c58594d7d8161b0178be1f687427a40b2c2c1b43bfb02c340d27bfb01a0883c69105cefb323cc5acf91bb0e442d5432fc9fab10b43a41aaec58efd334fe6533f60b3ccf522636c6f4fb0bbabf6c59a8160d3fe5cd362e381a27d8412d8186e2a55722c71551a9eabb4c1ab4c0b4755c35c86d729844e7f4ff02c4afe7ee99c5391dc8c5cc52ec0b02f6554c578a1b8aae4e45fc22173787771d6ba5cfffd8500b0a6ae316af9aec6923126d6afd43a1a74c9ba7d7daee67fdb282efd8359648801e2d772058e353fcc5675981796778e29f7a66598a1b3aa371d32b2d7737b39fe466526e2a62b87daed6e34b878db126d6a0db4cefd692988c0de45c50365df17caba1d04fb3bc81da97019fe1702d2d0e8c5d334dc50dc315986651bc6a629950e8efd30d67a6dce7fa648dfb1ddc6bb71d0b3f06ad36cb5dfa62cdb3299ff64db0d150b56be36d6406f91121a9c02eda49155599de9713ecee20bfff6fd14fad27ed650e89f7a6059c88eeb316abb26ef98d2149171ba9e5de4f40c123b95765ec477bfc0b4143a37fe8414fbd3aaf27))))
(pk 8 29 0x1952cb4c778b98a4fcac779bf1cca5b05e6da5677a35b1314aa6f478b569f18efa056667e45d40a79dd8671babc9bcc50d316173157732f1d0ea81068369eb4c9f6c6d96dd75a4c5b1cff06ce453ec56a75c9c2adb261a88ee9914f2cb8f16650a2330cef750ad51ee2801ccd5a4632629e61f5e2c375020d9fe6538a52266cb2338a9b98bd92d83661955d42e7e31d3529c1b9c576cc29ea5d9dc1b3fce46642e8f1374626f6e4ff19d4ef59164aa8262c821b82bcb3b9102fa6f742ce299420414ed20bfc6f553686d1eb702858d40b9762f1cb31dd8a673fc77057221738ab7fb))))
(br 185
(pk 9 34 0x951eba61b5c8b37c299b620b7a7d5a958da4aab6ebb0a4493f0d5f8feef0df1f0fc6fe303b7f5920b8ce54db1dcdfd22ab91a74aeedfe5b8e5120347d98941b94ad861ac9bcefea578b8ba247771afd36cde176bba4c52d904af7f46019d6ff990c59773b5d5775685cfe7d6b84a6c4d5e4a0d8a913033a87abfc59d71e30ff53e27c4b28267f856ac86f374f9d94aedc88b27f8063b29e915efa8c3ab16659f9485c15c3ed2b1a45a84dc8834df27da432fc94693978aaf379198ad39def3715d6c1be8e34ad93edb4e6ea31519debb87e2d98a8fb30c6726d0a3934acc1a87ef9b914f9be77afc2ed365bfff64d78a4726d48d275f504cb5068e2c786e6fbe69f70fb27da1fb4e2a3b4adc8aed66ab8e2dabce55b85c35759a72d73eb026184412debf04ee8b7fb0a6ab2e5b9576825de36dbb996e134dc4ac74bb5d3d5fab454377ed640305369551ad3a6e1fb5ce51df74df1e7b17ed198b04954fe7273035b8b32ffa02b2625941246b7cb196065be90b)
(br 195
(br 125
(pk 7 20 0x176d7c747b68deb28d3f9fe996981bf60d5792b2c2e0b1befcaa3ac2f32592557ae9742cbd3fdfcd5add89575b406d31a5d5542b668182d7730dab9f55efd9fd36df4405e592b6a1)
(pk 9 44 0xdb2ceab5d6f2beb5aa3b15f7aab6ab98aef9a7c39406ef597238b49c1a470dcbbb3829495e690c6036c86f8b458dfd61feeabd353e6185dae4123b7c29ea0b8888efc6ffd95685d201ad94c034a21fbbd660d052523964af46e95fbf7761acc8056f08abc3d6394c953f1abab65c8ab5d693836891cb646aa652e91b4cee5d8238eff0a2fe87a7e0afde2dd4e6e932858362bd70c155a26d37221eb576a8d2ab0323bf6ea322aa111dcd3814ee8c3be59289f23a33234f391c6a477601a67a43fecb385814d89bc6f29749cc0375cf55aaf8455677aec8d641dd5508aabb7cce68748ee97562dfb25268590acc0b41bbb4fa4cc4a16c9aaceabf0d1566c2541a0aac69ba6ced398ab34af3bacc2daaaf4266530d66d3e7034233bed5fd695ea22e231dd9dde51255d2902db5095f7eaebe98b62945fe659fe62995b75c732f6a4ef5f99120ae9086eb33fdd4df6f28921cde52062d9ccc55d15d5a47d2399dead37aac469b8777ecffe92cca4abeb055fdcf9651032888f0ff17762462c35391d30387e4a3bafcbb1262db5370d3d625417ed320b329b72cff2eeccb6558f))
(br 205
(pk 9 29 0x6d69d55ae3b31b4d0f3fc0b99751b431d1ea16d397b44377ed9d2f859d834ef6bb4c4f3fcce0b9923e58550aaf6f264dfc611a16da95d137b5c97995989e473928e714cf817d2379ff7e6d2ee751255997b7e9582897a8a4cf8bbb338aadb2ed75909e4ae95b1647f36e76b85ba4b63ba1369282d187f81b287284ca42a9be1b84ca67cb6069e4135d27f8f393dc3b69f4c59055f5ee7d8d8a9cab6f11cd25592855502b2895cd18522aa339b8d0fdae9f75758ceab3da22cd0fc2f22235137d969f9fe033911b904e6b32dbbc6f18bbb25477e42329abd108c26c74d50f12ed46cdf12956aa8d4f52eaf0d8821aed6e8c69f96d1a0b8b6b8e2b9109fe88d08b7963aadb6b550f0308e7dc888179bb55c33bce539ab5331d86e035fb6b5cdf2127858daf191b5c84b61329fa47f4fba9bec6da56b36a9f5d2d354918ae2e24c5)
(pk 9 35 0xeaaa043baab5353f55bad452949d376d5ddc568d64c4f0a5055661abce54877e87b5f37c20e8adaaa6fb7e391ba71bf4ceb0f34ead722bf9f137578ab6f7e816bcaf6502ecaa89e4b02d2a302821cb6afa6aa9befa18c2dd536e9b4ee3ae3bfc5794a6b14d5c0610c29eaab3992d0f3a85ae88ebcfa14b14773fcc76f8b85da052b3780d560a72aa8a4e623bd37ca06b53369c499869faccff9cc731e7f5c3aaabf58b0b57b4e7fa56348177e059cc57653d5a293b69a1e9f1910a5b6bf3405a5463b86ac605e715b7a4980b0ac3368ca0bc77696c4dbae14b14ea2e0bb91bb442937aa5a71b80a0b57a6da71da1e4b28a6fda23ad70523b54d140f1c1d9d4e6514eca5fb5fe3a3596d7091e80694a28aae44576bdb8dcb725298b9be3fe65b29a638ed646fba126ea0525ed4d2f586056de3f964ec31857f8ff170ee1e2aa512e98eaaa591b837ba99a22a82c40921b5d742ed396734df4ac699f134c7289da7d33da834681b575f9864131c4ae928f345ae5dbf171471dfe6c9ff322a8ddb1972dcc38a4b790ed386e05bfb91257eb2dc3c72dab53e37b7cb7bf393147723e9))))))
(br 90
(br 226
(br 132
(pk 6 19 0x51bc5d21d27c778ad5469a7f391fe3ed918916bae33a4921b98c6287ae9fc2eb24a991ddff)
(br 102
(pk 7 21 0x2e1670528294d5f729cc7eb11ac99c7c2a27804941d0b7bbad70918271dc35b02cf99fcaab844b8659a220db60f84e4da64d30cb33f04bdf8c005196d75b2e312176f1ccc81745893210f986e3cb)
(pk 9 29 0x576b8cfeb36053f4d759bc4b2ec983414374d96c37890dfcaa9e45dae722349145fc1f12dd67f6b82c2e249eed559b52b2f642bdd8ab5530db429273ba532010976834fe9727c351afb37c85331262d2e761dd984c04ed519488c5c2f88c28da51448ae23a6f84f6bd21979d2f36dd6e91b8db8b1651950a504ce526496d0b00a2426cb6a86e4297155260b149ac817b4f2e42ffb89e86848fe6d564db3dc5826343739558fe97094101bb5bb0576bbc4a1216167c8b94576142ca0f49774bcb3960344955b416976bfba44e3316aa62eec4b0dfc85c1679e96f02b3ba455fa1b85e641b91a34c9915dda6ab30de1759c9bd1a9b792538ae90dc2336cfece172ecaa1b84d98f99c7fff87d6ee8d52cf96043ed767c7179ba413c7f2cb0b9962972eb157392f34c33dee952554d9c8f82b8fb4daa0a424d4102ef4bd977bab5d2bcd776824a3b5bc05ed16dbc52d502c7f6472177f053b59e65fe3bcbd62f388d6263188c73ef23551949275b0f96623551b83ebf2af999d08479c2402f2fd22eb420a3e31555a1f16d1cd11647d22aa4852ff0b81721a33277)))
(br 186
(pk 7 30 0x2698e7f548f9cd6e2daee8b7f805d60d9648c01e3150823f9c940fe39653f2e65dd8bb976f1ffc53e11ba2920acd7a135b86ee318b89096c13c702c7d2eeb1fe2e5d856b8ff9d1e0d8919cea824b00af34ba35ee4792c942c17eee38af4e688e6eeaf5665d6f07f1f68ff16417b664125d6bbdd67b45959e74cec9b4f74617249c79dc426315696cff0f909dcc5)
(br 218
(br 102
(pk 7 19 0x124ff04c3f8e6f07d1b8cc7a253a52444f47a6db269f83e4b8e2ee3e122e63809242c292c8e51b8d47dcc79917db27567fbb07cab293fc77e25d96459077ac7159670a6e9bce6e2c8fa1e618168237894d5c21ff714a5c3087bbfb131cc35dcb01b0b32615baa0fc21c7624fb5c2eb6d6db)
(pk 9 28 0x6f2a0f37fdee2cc7b8b2c557ef1a45ac7d9963e43fbae32edd95a7705d8e4292166e8047693ab57a128f71b1c9249d198f3275bb25f64f3fa6d3920b642e7f56a7ebd63976273893b7925fe672485cee153e36ac87db2ce0d92ab4de6d47cbaccbb325d175e80dba24c52ed24da15a2f77147b8d8b79569085c3e770f762a30bb8b55964abb674bb687d1f8e4b99f1dfeef073da72f2bccf24f2502bdde5fabd9711dbdd8de973924a6b3aa99e64670f9743e9768298cbb9713cdade23174fdfa2aa4ac92e0fa5c95571ca04c5aca88ee87928b3c6c535cdb2e9f7100a692ede72ff155748cbb9cd9054a677eac97629272517f98afe527f784414a170539916af9fb5344972913f75bee1aadaa20a1fa1568ecbb1ee228c3f720a936c7ce441552518b2bb213a29398bbb94436d52f6ac163ec15d2e6d55416b85c417f5b84bb6f4147ffd24ac9e57544927e89460366f67515962ac59258100a6d54e51ee2516f9ccefc73c9162a9b6b87cfdc58285cfd0f89248067e2ac4828252be64201322d54b9258fee37ce1ed3c3448b3f8e6dc01396dbd33957fc79bcfdca3b2ff0b))
(br 164
(pk 8 28 0xf9febbc9415e454992540a7d974a5322b8ff4449b0f667ecf9c50a89f0fcb37e9c8ee87e17db25975cbd3d1cc527620973bcb86493bb176d233d106e52bf1d8930a22ff7b916bba85fba0a4b5ea88ae99b0e9f6d248934cab4efda8e45cc93eec7118e6543f1e1bddec59c8d16763adb72ae2d5227fdc48c370fdb91e7997150a73bac45a57b9c9b3b40b0fc026ca4966ba9743c576ae1f43f0dedc9f2e9db8b1dd455476fc9f5f9dc9170cb2aa65)
(br 169
(pk 3 3 0x71591df3255)
(br 194
(pk 8 26 0x973fe88340272c5bdd931a4621f55812ea261ba3c57398abdd471d331bd3f2e365fcb52971054171d246f28e3829c71f61dc4929f61fb2769f1cdecbad03f8e722e1d8829c751395f924964a09174db1330fff7130daecbb71c933db321bc2e37bfd147b8b2c6f3b0dd325b24b29f74b77cd567718ee5e492126f7b99c370a71dfeffb8bbcf2791f6c916317fc55eee29924804f772ba4ac5)
(br 86
(pk 0 0 0x0)
(br 132
(pk 5 10 0x12291cf162c0255cf9ff1c652ca65d61bbc516a8c7725)
(br 137
(pk 5 13 0x4614daf23ea22c42deb161f65e71321554796c9217)
(br 210
(pk 9 22 0xc736574925df700a66e2173fa3603f32211a249e72e2345aab8a66176d6dc4939671b893dbbfcbf236d58b0b96ede590fd10bd12de0dd6459671f07cfee259c705d6c93a48a91724b8ae9fdfe1cd11d86ee35a2a91bb519d895f28c3cea92230baa494570149c5999316e21f00a5f1c979f8af91b28912762e1e476e25165aa553699dacada1ba1eb70bebaf20a1f0b9079d3663cca6b64e4feff38aad6c4623d5549290536d7e208fba9fea25b16dfc372f53e098dc724388b539b757dc72a0db56fc44fed5d3f86e6325b89d524de9fac8c72531dfeba165d54a4c5b384601ea974db0be43f65bc92b38b283b44613ee0baddd25eec4cefbcfd317b5eeb76baf58e4a7dee4303d769e402e1a7d562459f75e96d8f0f4fc13dda4231f41da12b733918aad8fffa1536f1c736b1ef4f0b6fb82487ecaac2faf58ee1bdd93538969e6ce8d6c84bf5939391ac891a45aebabdcb29b7aa5e65931a6c94b6b767013c99312d925209665d5475556c9749e990bb39bd9330dae9216fcaa596cec7157fcabda6dea512dbf82ab6822d8e7685620baea87357ee2da76954fbe5c15c4a7c96ce02ff0b)
(pk 8 30 0x23c3fdd65539a236b8a99658d2f9b9116bc429f718b173f23441313fd56ff9465dc5aac77bc3f21c299f222bb1c55c4fbc944afed7197f59c826733b8a24ce65717eac9b31e995119404d90f30b62d187fbde8bbcfd0a5fff1d3a8f626585ed0b924b13fa302c6e232a2921fbef3900ebbf1614f0fdc4374b9fe2ad514fb8ed7e188abde3c763744672e27eace9839c754a8de94e2cccde28ac7d9325146f7426d2325ee45271d8b892aa8ed3299a885c46b2bac7b7)))))))))))
(br 82
(br 186
(pk 7 29 0x16625334da6db8df86eea495eb1ca64b0987c163f83f8e2a0663c79083ee27d22c54227f5904949752e625f96453ee7b96576b77213efff22ba3c063169925ae2af72e1e263d7b38ff72096f0af6e05b19f56c597ba3164fe037147a6ce447ee6fe325dc7320aa2dd4b646e25339098c4843e77)
(br 218
(pk 9 22 0x155c6f1e65d567f4fd772902f5d9cf22e464b091fc43ed65944c4bd121e2c8f9ee16152be7ae2539702d189a649bbb389180b0ac5287575fd7624bde30a778ef750af5a3b217ba7c65291c30a2a0b559fcf727925181f0b1325e64bd174786f9759ff89ff2aee465343c9b656c4593f9ccc6b2ea18cab790b91a22cf190f259be5cce979925c2f8e674bdb99d5497e26048d5f105544dce17baea5df22ab788be3126391fb87fba9211fec487965f1db696b5723e518e2faa90faae8fb4f4ce9b0937a3c8b07dfdc647aa99cb29a554fa3d817234471eb9bc241d1ccf67e28fb104a44def8e93ecfe8fbda8ceb30fc594bdb98e7f28acaeee2d91c9fedcd7532a858189fb5555e4ef8b05cff1dd75e531b899e651e0b83e17ce22e4ef72135e5cbb8175590ee92b727d542cbf85c1fce3b9fe2355752da54c3426650c346c7511958b55a4e8f67797f1940f11a99fe23ba5123550bcb)
(br 210
(br 156
(pk 8 24 0x1241750f827c84536d96992d846833cc696c4b3b2622f2dd536ce4454b775549be1b5cbacb491fc5cfeb737d52adda9057aea8792dc4142ec70fabd6487a998b7209154b2d747ee31c2cb98e79171fc1f5b31ead329b8b7226b8535d765ce18e541aef15332d8b5916d6f9c1f2c96dc5c93671d722d751bee066385bf23e7bb9673fbfe977f974c5cbbaaa5e527316971f43c6440e819b33ccbdf092cc59747e6c0faeec9bc20ad97f8d85df32ecfc34c9d52eb235f167fa6d2ef0b86e44f38f9609467cc06a662dcd1)
(pk 9 25 0x19fedcb23bbfebae2465b90fc4326d1ab4b2f2aa151131dcb6a63967dcb73b35ca9f70f8a8b2aa6f1d91d11185c10dbc47c5ae7f9959ce4b77f78a4bc9d5a2a2ca5c976f19448aafece4b8b8f8a61f7b954976f670923a276213ef1cfe46b66d46f3fe38fadf8e37d15528d68ae63955193e3cdd54967315c7747aa37b1f8635c293c9b15dc86f05036a9fe7d5e83e8daf3d31c44a2623168ffe6391fb85517d2423c77ef7fdc35d088d241173161f0df8b5d032989e62d9131692173e994a222b2639756664151fd6738c3636042e2799f1dfbf2c31e8ac9e4a6af090dd8ede29bfc378184aa904932e11aa8a85c82fded72982e49019f5658f276c4090a2a02aacb92487ccbfe72e2f7057a2999057a497554b8919f42223ce4bb16aa7f593161f3f955273fd36974c9beac6f5b156243e0a35797851a112bfdcf33657a304be9259c59721f5bc6939281034beaa6aba994b36e7bd112de4921f43dae113eb39cbfc7efd5411e7a90f5357b5e5c3e892c9257755b5d9ce424f9357fc729))
(pk 9 28 0x9722ff9085c14371c8dd1dd5a03511f21f8298b90ed715c6961d3ea9569443e34bfec3a7dfdf333a12eb6229cd7a32e541f7782b7e03e24f853771e3f98b9769bcb916715df3095f9de624bb173223d553e423b0b8a856fd3237949deb65dfb80d3beecfe27a5ef29385cb6428f71cb354397e6eaf29b06afd21cfa3e293fb6a00c7c9a5254c5a1089e65c5569e3c12ff157dcf22481e59d68e38aa01e3b8a6497d1b709e17638ab924a76aa6535766717136ff5e3b945fe7d165a60654e49663f13cb2e3c467fff877a39380625b17442f2e54aec8dc78c7d1cd123f718ebb462ad711f223be4ef288e890a3cf7e30b895b8a2625d559bd6eeae33f7aca6497a2478b7fca423519f8e2e3b3a685cde8f557056e2990e5c5355bb9110253bfebb650aa2536d724945fcf28c5ee58a9fd453d18845375e7529672ad04716ee11951ae39463c8f0ae3cb9c363a3c067fb57dcc759390b73))))
(br 186
(pk 9 29 0x3add6ed7ada3e80a53c71ca28f9b7dca2ddc1bcf8c382a9804a94515779d60b325b825ee9fbb6d2485cf39699d307e5655a12fd771e310aed300bcad98e1f79ce07d2bcfb724dba29de9a3e18f5da015e9d4ef1b82721c973b5959aeceaff355a6e2546f4badc3efe07cbbcdbda2786e9a013fcde16f706e2ae28f0f891bc7f1f75ad8dbd612e452b37c3ee19d659394169eacdc885dc304dbd2b47cb8f23fa615bb07dde1deda3ed3248ed9cdf2c4e62aeb75cb0da3f2e136e5dd6ca954f4adc8aedc33bd1ed35bbc87e6e381918eafab85c620a7c27b4b60116d5e01208592499eb3adbc374d9b65cdb76b30b96e6f057378142cfeb275e38fa345b85cd91f7675a2c58ad8976fe307ca818311f590369d5a1b8edb5251505af41a2959afc848cb6c75be7027743ec7f702976eb0327e160586cebd706b38c4497663b6a3b09b4cbbbf4c98c07d65b8598fee8f21104571f3ad6d9c62ffbec1d6f214024622f38929b2c96bb97e7b957f92b6893c6ecb6421f098c4ee3f825617ad647cde2a8d6d566f25b7b84b14a7)
(br 94
(pk 0 0 0x0)
(br 66
(br 145
(pk 7 22 0x629150197cef22d18a577478520601ed36ecb8c46da217277d136e2c65018902df4772ec92a2ff730ffc70d05961d3e52478e2a952ee591dc9e4927d87cb6e448e262c9243ea2c505)
(br 194
(pk 8 30 0x29368ab939bcb5c7291ff64b69f5f9c88f3c71f25e644c512074c1297bb3adb13bcd33f9ca5e1a63a352ee2a8f2dbad8e06b90b84f2c6d0a7f4796d76078cba213149c86cda0d0bf110aadaa7703794b3b56669aab052c75370a72614cbcb6728d1bc5c6a5dcd89ca34ab9bd61be3dde4971031bc529f795f85c92725b6dd9216983407e2c6f3163e5b3eb911bc1f3b13fa5ca23b294f937133161a0f848a51603edf8bbb316af6de262c2913723683ebb09a8a7dc3ec762de40b17a60aeb692aa12f818a5bd9da6429eafcaa491bc5cbb95dc8989449f0a5fc490a3cef188fe3e9931dc8efe2c5029da6298cdf5fb3924a91f390a49272ceeb55c70683f32bb13ed2e8b15788ffcbb7)
(pk 9 29 0x1bdc43d8d7bc9020b007b53663770884f265ae035ba4b3a7a8f00161bcde611096dc71945c8d711dc06da77b385cd4472739cb35c632e23dd6ef6d216a3fd1e6262cac594b84a35567f3971658d41b5f8a56ed31308d9536127d258207d8e9a6b5cef148446c45235753fc17b52f2f1542b8ea20b9888dca652b02d9655e237b6271e32cc3a006aa5e78ee2593e83a130914a5d34773292c9a4b0ac6a35e892c8ee25be3b8cdab225aa918ee6382d94136c57618d5545767973970e831468f517163cacbb2377a998e653142ae381b8ca5aa4965b8a420c55518d2f997b6ea2995d996d89d7c8075540662987bb4ca2c03a7172d451e3b115721fb1c486c78d7700fc472d418a33632b72237c08aca8a813fdaa1bbc84a5cc7552965afd9d6e4913eb097b52e727f2bf1c024931c5c15d54e56f9d32bb65a8b5c177da738e354bcdf4c91615775243aaaf4a4188aac9ca56cb094dd12678cfebb0ab1d1cc7b70315459b7d31b4c7e206e447f4dd1659240345afc84e3c646ef049aa5544ef8b)))
(pk 8 20 0x5500dfd524a6c4a8d88a55689771e2aad85251139f176fe92511b833ed54a4da9a029b6b92f444d7ec58d5eb628371c030168e2d2712baca4552053e37988aae456c1f14e3855055b49979765125c777976da98bc701cc8b6a3b58b5484955c5ff7596ca2262d8dc1277b1eed3ede4a9987e6398e12fe993578a7d1e296c8ee7fae8b8da55510a3e744aa27deaa7cb654626c4550d0576bf8529451293624fb6a909de240d990afff380537b544c9f62ba65767693aa50fc1f154a52f254d84b5db50698abbc72ef892f149fc811bd33ffb7)))))))
(br 156
(br 127
(pk 8 27 0xa284b548ffb1f6b2c4762b9366c7f3f6f746f64b491c1406b60fffd2e41f91552bcc1690bb47782be8757f1f04f69b48a124b531ae3ee1bc529a5c456ab4e3b3eaa6fc476d0102e73f628735a364dc8ee18ec626339af308bc541bfe7d4db6b91ef3e7f4236a7aba3e42d570dee1e8c4ef8f3dc4749222adc02bd4cce62be3e87e2874fd14df750dd7e8f69ce1bbc7b8fbab6a8f7950b541f5b08a9ea380bb5f71c343e1d6d5a11d6cc62ba1c24dc47a2a5dc367d9549b3b5799538e5b8dca70e47efc3bf0e85aa30f6f1e73cb10f3f8fbcada80c553d1152e8d9cc8eda050129bff77)
(br 117
(pk 9 24 0x21d3f487ac93fc69f9c6e4aafb5c325d6e4ff1c3b409ff3fea6132ca6e2c9ff36acb38fa6c1e04fee388788b4094d6c312dffe8e46d4e157b61d3fb54ffa536cba367784ddff1f7ea5d9c3747ac853cfd993554ee1b8c28257de53d02f763a5dc5b46dffa6f7709b7f18a99629ac29d057f1e7d6e3ef2b54499bea9756d4bb9aa17fe114b332391b9ccbbf0c1f095dc49ad9c48f102999843712672b25b7ef6d4456a8f78298cb69b672da89322c0261adb3efb716d36ee6ff93a254e57c4a837f313a89b39be1ea5edc22e39c564e69f22cde2d89397fc375ddee311da3822d331eaee4896d368f5b86e31539288af75f6715aafd4fcb3c73d04dc7edc4ddbd9c251b2df1c37753fe8e2be93bf6dd0f229871fedce56c8f312a51e472cf18cfb53970278d5ece3bd50ae6ca770e4566c590d0fde55491c73b5e18910deea22f1b1e75cc2046f38c4bdc26831158e5947cea4e8754e2c96daef75d2493bb4e4452ae4e7371a5cb)
(pk 7 32 0x7fd96fd46bc92984998ed3722b099bd364ae643733a396eb64adccb7bf02cb848a80bb48a61ff612a1ecbb71553b86753fe3e1b88a973922b37dc37945424e6525b96c47ed2284b862bb509f1fda826b92bc85d43308340222989093d7ec8494b6ea0122c37150b9259c8e1218cfb89678deed5)))
(br 164
(br 137
(pk 9 35 0x8d797fd35285b2aeabd793ab43bc50554acc57792299d97c6395c68b354940c4fcdfb806471eef03d7bdefc45fa3ce45a4c665a57ecc34fbbcb6992371a3a3c53df2c2d295180d66bd2c45247f93cdbed0573bfc03b708074352b8cff43db67d1a032fb01579cc07acd1b7929bf4fd0a4f99c1545ff9693f68dcfc9f9d7793b0e970cf4ce235fa7a539dcb5b8a44813b4cb9b3fd37ac9d6cadcea22a504f1a640671e737ce2b6293908aff4b28101c8dd70e61359fb0d59b869d14e46ea101fb540efef33bff1b7104b94e46e2336acf388d6de4ceff338dc47eee28f4f5d62905bb85deee7759cc0eeaf2f7713c89396d35a64bb9fa25c5b4280cbf359be7fc7adc2ef9ce631539abc0e7fbdcf3d63191e59cb8996cfb4063927f9cb4ce84550db409f74661b548b038ab89e59d6c6bea2d91e591fe54a0936a732de778aba05eaa180d32399516d18450733ed9ba72fd32bd01bc9287ef906dfaa8751d41987da697686778aa667ef8a6fa6d66f7468ef4b3fe52cb018dfdaa9711ef465ef5228ff5b5b8bfce4b3a8523253cb98d7c4ff948b76e17f9c8a8b6d47893b)
(br 127
(pk 9 29 0x6f34d06ab30daec775114140f5bcbb7e2402e3a74bb6a3c04c796d3f69bf59c0222e9dac22a480f75c915fb38451ef2fd059d7216e37ee1b637c4253ed34b274067331a643725b5c02ff828b7c4229b4d4b88a8f6dbb9a794845750cfb3f73915aab729ffa7ad378a277a98ede9b69c8b154c80224e4639173df8c3df839ffe226ed757b84c7825c56c832efd4bf2dcebddc48d1206915b51f96764697e3bea01390397f8e5f9c8a5d7c499638a5fa453f6cc22f931fdcf7258b4adbe9962fd9db63672986f722b249ce1d66c9b38be0aa05273583cd3a619caf1562b3ea686ef29cfe8b69f9fa3cfd069ad1e979e429f5b403a67ba5c453900b68ab807b2dad5273ea3da4d874bda1c5a7f7824ded335924028f78ada994b88a073e8b6f14cb4cfaa64cfa7038f3fa4b2285a7877fb52fcfdd37332c376d00bf7b39cc21d1e4dd6683f63a7e94cab9d4d489a6c26594c96878c3d74d4684414029b7b88ae2da9d39a3eeeef)
(pk 9 28 0x3fffd2e1db7abd66e26591454ef009b7dc23dd53a01461a11398ede2b5c528d5993f34485a5f47fbb83fc79866f0916946db31afd0a23051693e88abba755e0102ed35bdcef50d2cb334e249211425f46e0485119dbcbad43559be3e83a74f201cb04bf93a3771e72dcfe2a03f15b003a52587a0171afcfa636bf975aac45baa3338512cdb4ca3edde288f8aee1b8abdd64eb01e6d76efff77b7adcb6e75334fd6d07969396e759d1227c53db8939cd4c82577c73aae9141ecb876f0ed1fd34ef2a5b88a77bff9c972d88a49268dcef255dc54299634c9d9f94e8b4d7edbb90ed8eda97154cdaa122286e77f115a6f10c493970f2c966d974fd8ef159d65ee116ab7e88eb8a0d3536e479f7714bbcdcf78da6f9f79545d35b92d6459d50810a4913f979c5eacf524389186f77122c5a4e5b57eb384b8a151b88a08a639d5f6f62614fce47622ae25dd24c303a4a590e73a0f32588a27e774c8138a1023704fb997d49bbbc7304e5921fac9ff73905670dc455ba9f8cda72f7758f0024bcfd3a6f1d92c9dbd36ffd9cea2a24e23730e45eb327b508a1297fd3c54f96918eb23b3f88a120a94731da3c377bb92903)))
(br 172
(br 169
(pk 5 20 0x338183a2cc36436ca68ee629ca9938d4a5c59ad2ebf8d3035d6f750dc2445)
(br 155
(pk 8 32 0x5fa36981dc5d4ff5d63a35526d6bb3b8ae85a519e58a267124ba8dc2d2da6f0327edacebaf253234b04cebb65c033ac3859f6e19cef4c36589e9e9bed369de5aaad47ed38b7bf55214b141abf1dd4302d214ee8cdb2e87f3a4c8f3751b6ba896de5d12c711b6eba8604c2e77d05e84e681a3dbc7720fdc32926a378abacb06c3c0a5f98be45747a66b35e827896c0ec70ee8da912575322d3d4460513879d5745a5436d7d4b9b40d285d7946b354beaac7bcb4a7e16903d5a2b9fe65c3c4581890efade1be1f2eea053793af2d3cea191589699ac5b24781ba9fb2c71c72d689914bde487a283a3fcae3fc072e61ed1f)
(br 135
(pk 5 14 0x368ecde5b56b544a3d7e8a1da73fbaa86467d)
(br 159
(pk 7 28 0x13eff6bb695f6f30ffb5f9fdfa0d249522879f92b0272470dc026f8993b90c171e80fe11864e39bf1cadab5fa01e7069272c6f1bdd5ffa70f3968b24c1e9a3fcde038b4956af94a799285a6744b6f792449d8dda12cff51bf4e4cb0cb63e69d3ef29ef479cdaaad37c1f75a93fbc55905a47df48d43)
(br 163
(pk 9 27 0x34e74972dc98cff8b86e31b7a6c5a4140c1a6a1aacb28b7eeea7ebd0696f2f38a72caecd006cfb55e0d053900cb485f64cb75466d128b7ff03054d757f36803f620741a0afd91b68effe7359b86022529dd5240300c768bfd027aacb4e9dcbd6b86ecefd1d8c24a073214bf6c516de57a1b9cb4dfa0afa274e18bb5ce3abcc7706804529b37a64142ae48a2cfaff026f7ab43d2cb2c372b42ad7ad1ac304ca43d78aba728e5399b26c6e636581924de1be4398c1aa1a6bfeaa1ce54fb2c92fdbf87f4ab6549fcc57fd3201de9d872069d1d9fd4337d981403da991d8b4924deff3692bebf7880b88ea2dfe5d6fb89f4955e251d9773ed1662e467711736cce9fa34374fb8bcdcb29b67fcc8e57136acafb30ab40eb1b69b64fc9fbef36b0b0cf3663b1c39e96934e9b99032bc22d4e06c867d08fe8524659722ce79eb628373881806b2f27f56b398bff08ceebb432e83d06d845fb57b5c94ff726f9fc2b85a40cfa8b05d8a3ba861df15b1f)
(pk 8 22 0x3e87ce4c6af75849ea2180449cb07c285c174b7e9b65c8f6f1292cdf5f9ccc6b8536d5e497ea7d9697e269c549d9a71fda99ab48e34e4b6bbcdc7dca0ccb29fc51bfa8eb96fe0f8e6b52e998ec929b7c41f4a7907f68b492a6db1b6977534fc67c7f6dda81823b5e539a869d1db4def4acde6fafc799d30dd60639ad0085dfa7f3ee700d9c7f754a01628977fdc51edeadbd))))))
(br 161
(pk 8 26 0xce013fa3c0b7ac718bd5e52e2a4691887cc70e9293f2ee71f19af09346f6387d3f3f05da187db3f37d330dc3ee4c3a7d83fe4303c41ef49d39ce1266f5e93cc5eb36a317f3918bc29f5e9fde43e2781d31c3a4ea530ac5683f0dd2f43cb49d60214f687d7a619fd33792575b3aee48ffc0c21fd6c5113c90e9c8283a740de2ba8ec96f78060fb785063c838ae3b151300f0f1b8c7d71f01ee909d68d7da867d7ffdc6f3efe9b5e52ffb)
(br 169
(pk 5 16 0x67569bdd42201797b919fc2efd074b8ee674f8eeea3e8f)
(br 119
(pk 6 19 0x70dd32039bfac25ff6c986f712d04623fd6dfaa1aeaa4ffa314758aff8ec4984d07aa5436d07f1c8a638c5b4defe3af6f5)
(br 159
(pk 8 24 0xda02195da55f110e83b92746975832a4b6c3131b7a9d8711ded8748a43bee0f65ceb83f27cc3f58f81151c4c246fe20d2a49f8f53e39a7f8cdfda65870edbdc3da169637967133abf6690de03dacfd627e7e8d31b89230f1cdcce813d4ea4539c1e7edd6720e27cfd86d2fb552e272f377936a1e7282f77947dfe7583d031144d0324abf88f79f1f27d042287fa9a1c061f4d94de59d3f3b00c3e3b7b82d7c8cff773aa7c0f3a8267246e27f8758130c82a1bcabbfe8761dd480d3f1e3ae7cc261a5)
(pk 8 37 0x369b4ee9b6b9bde57df598de170ca6af00a862287581ed57c3a2d2ba112485d9c4cd5203da83f4a7582a864aa918bad570285d3ffd9c44a06c536ea9d519b495c9ff43afd925fc4cda815caab469dab32da860aa93f899d6dbc48746e27e87899ff5c7f6bb3ed0f37c37ea6323397908abc62a50bce9c3fd0ce34ba93ef69bd32261b85d74c687a6d872175bfc4a3bb68aab5fa1b906f287986bb9853e317fcc607ee3147f80eabbc9b44fcd8198b0e9be2740d280dff9263fc44032287bf6f58e47f41315b552b355a7c4749f994d1ffc48c97f63ac0d86a182d2ad4106dfa7ef912ad9c3032b7fe629dc46d74ffb8f839b4ec6f8f))))))))))
(br 161
(pk 0 0 0x0)
(br 174
(br 106
(br 157
(br 171
(br 218
(pk 9 47 0x3c8715e6f1f6d6935a5e6ed898d0f38ada9cd1c90c1ed15e3aaa1cf78407e63841b61cc7ad5cc3e30fa8f55c1e804c50bebc6747c16431823de1eaa5f4cc4cd1fa9c30711d7b3473204e183ec73752d438ae68465fb47e5e80f72754651f81c5272898ec02fb74757c02fdb05d590cd8bf7af1d6d5543a660b399efd50390a3f5e8ed161de1c399d9a44a0ca3897162912dea8a1dce8c59dcd3cb098b6b36f533ebeaf04c62a517832fa24d91ef7cd874ef54cd922892f24760761ce52f6ddfb6780786115cfdc238f44081f6a297ce53ddcc0e23f50ecd243f07a8ef9a8eb059e4243cecbdea19e1e5819e18f8f393a720c268d009b7a85e0bebe3b658328e42458b57ef3df0ec59d59261d091df37315fc59a49a12f984c859247d39ee3e0cb1782114693e64773099ac761f69ceb87eb38670fa8d2d38395)
(br 178
(br 188
(pk 8 19 0x38b6faa24bb623afd94e19bd21055caba8f28ef99b226728e2de819d906cd8925e7682af452f7abb6cfbf3711fa9243bd5aaf1d515f32373bee38a8447b7da85256d1a4c24746b5a4849f6af855c4dbb748706da5f4d5143d1a57be4bd2ba7338ec85d447179cad5515a7628bdda845d3a8a132dbac7e5e95faaa28ecf372a46fe65ec7e628ccf70c8f81152f9cad3b54f72a15125e3b5ee28f7bc754e7ba1da8daa9f4f0f93ec26ef)
(pk 9 40 0x79baf1d60ea916eb4d197b98aca7ed5451d89ca610450cad9508dfcf55b5ee9a2299e57f557ea2a693ecf797e55de4db0987a7bd2f8373d1aa94c53de97d219aa62f5a38ef0ae8e3be8aebfde2d9aa337a2d88f7e133dd3edb4171e60988e1efcdfbdeebd7ee3ec7bc6e35a9f30d30a539447a2896f5eec14d3586efdeca04d6cd25e3a47d39f31a594f1986d778c8bd7796c693deca7a9da7759ae897edac7e17e8e3234f50ef11dc55148a650969c33315fb755e9d9f33046545cc730d5d62a8ec169daafda135413191f0a3a951c1a9fa8a2528e866cf4fdb122bad36bc75543a88944829e6a62892dabc75543a8ec9ef1f41f60ac478daab826c232c17ed1e61f49d0d1dc47451d4afda8a62a885e1223e71dc7a2437bc1b6326dab1f71b6c104e6d916a714f0fc191f5242f1b9ca24de9e7f78ef55a72f5c5217bb6a73b7))
(br 234
(pk 9 35 0xbc454aa28998c85fe5df5f4e83344cace61f6833d601efac13563eca28ae5215e69ef1df7a1985a86ad1d5eb39ef4db4719730474db42ef5ea3ec16293df2f8572d9f32b5e243b148ea71dfa7135ee1922834a70cccac13deeb4be458e697d1c6e16c8eafb6a2a6b6d69dde0e6d4d573794d60b4ec3f182f60b6b957636db579b94e0b148667bd7a2a7d728f37470af6a1dd6d5cc303ec16bc75543a888e377edb4e53dec3db8eb4a9d5ea5f57c4745535fb2dc8afde19bddb55114a8a7bc1bb99ada761ce51206ef7c387a4760b6a653dd2b6bcdc2433149ef8fc21faa329988e8b7cce526652d38a8983b9f590c26115de99ad8573174e61e898730fa73295028ccbd731de1ea66520c83adcd21dec151414e51cef4d65299b55fb0c547eb7ef16a8fc293de6b4eb16837ed450bc144d9651f9852138711cd22386440b218e7f367d8aebd1a5163281ca8ef5bea7ccef3151f6f7157533e1c7c3501e914ed89bd349c50af533839b6dc0cc4fdcce3e098c83d0c84f54dab0eb76c4351298c2f49c27ee7bcd093aa8ad3a662bde3a1a8f93ec84d8abdde0243665750cb6b076a3485e1982adff608b7a07bec7cba9d7ddf33628fcef57c3397c3)
(br 226
(br 188
(pk 7 24 0x2685edb9ca42e30a4526f960802496d395fb25a6d96c18d05ea2cf3eaf1dd3b5476422a72914490aaf14a52f4497b5f7b9ee0e1a56cc38350f214fd4565bf61377807d5394d61cef7b8f8b622b141f19)
(br 176
(pk 6 26 0x266a67bc658287b1415a7485fbc1961267873dcedde133de7a3dee6e3394697ed27123d625213983378eb04e5038ef54f7067ad9433)
(pk 9 32 0x61cd37a0a539f53a7150f1327db5a590c0e10aba3ec9d199940e62b4efde2d51e622f0e61d0824ef540e7a734bdef99163b210f95077873debf6c87ca75157a13f70656c62d6f6a0518ad3539cd1e661f2da77ec8440b6a055cbf14ebfd34882b32efb3c9a403d09b3a798f0e63ae1f69f93f6294c62b0b43837211d8d29a534fd9f61dfcc5ab99f30f333e09973afd829303f0e30a9d5f1aaa7489ad3fb0cb6a5b00c3f16ef13377860d7c3d38aeff5457ddf334be325fe1ce569d7a9397a97ca3ab62bb2ce669028751d5d4bd36c3ece6e319514d507d869998a797c24e50d3a72f72c62cd1474650cf45fea845d38dcf21961ce6e3328aed5a832ef217bc2eb66dc025be36d825bcebf785ab99cada22ea94e676515c0ec3b4e425b4be7bd7a8b136bed903a5f4eb68486fee2f70ed3822d1d2177892264be2bb4e736dd9038e7c6c16a982ca459ca5445bdc85275ebc536aef093eb053a1143cdaa768e2dbe61b8d23b60a1e7d4ebf7bf6cb21133194bea3a12714f98dc34e9cd30977927f7355a74222cef2a22f04779da387c330d3161872dee1f00f0af09961598b9ebf6eb07c4c2dd59a4348cf0e514e63dfaa43fbc1ada9963f)))
(br 86
(pk 0 0 0x0)
(br 202
(pk 8 34 0xc9a77cd7e55330dde4197d05817a3db8f781e3f055eef72d42f15d330bf7855d49a74762d0e403f0acc5e583cc229a9e63cdfb0ae1c3952cbec862b8451b81b8ae2ebc265f86e97c3d7b8c81dde36a8ec6d82d6e6101f78711d6715515a709b54fa11449d81bea8643d31c22aa2b21a5f03de83d6a8edb50cd13557ecb0c8ae97c0ef7ea4e9aa9b67bc54a3d4f7bf60b4f8b32c64d5422042ad5dac7d9d45476daaf4d21de8e0f7555ebd3095e371b2eff74cdfb359e4d22283d75a129)
(pk 9 27 0xf7df8b77a2ba661146eda26da3fb9ca2d951dedaea811b627a86979b836f75e9ef6a86f4434b29871f136e66d56432431d88ae8fb0f86e6aa2d7aea9e8c8fdfaa095142f4ea6bdfa82c3e72a8832cbf30f982d218ae940595d4754e32bd11c55c0f59e322fd57ef3de3b1479b0e7281d2f847d51bbdce2b6b6e1a74e2fc697581d1dcab925d5a75bbe61a689d8d52431969d33514e48b7b10dd1f66b479b0e2a3b3e63ba2330fa614ede84a8ea8a5bb95d5332d807ded4d20f54749b90c9f6f992194eaf114a96ed91ef34849d8faea2b81d9c920aca1a5a79ca23dbe58642a3e5bbaea8e294e31a4b4c9160b2d0e9ef7503b6aefe1829e77abc5a83672a3a5b4be72baccfea073dd1630eef754d03bad8237116ca57af48b7b85e242d521d90ca74f55eeb0f51f61bb863222dd4660c9169b94f0ef1979baf5d582eb999d6afd529)))))))
(br 156
(br 145
(pk 8 28 0x7bc945e49026278bcef06d560157924a85317cd93601e154bb5aa843bf2ba25d93648666084aed3957ce809fb22f46d66ba728362a9d77908dcca6597a6a9163351452e267d7de7ca8ae29ae1b4cc2afa6e340206a9abc5e3b36529961b3add328960cc394d753a124f46e3deca95aaa7b2ceb3379f1430cf4281768ea2f0972be8f15f4ef155b108ec94e18de3c42179be24c575153a99bcaca79caf4e66509b64e53e8f4f2a8ea8a3eea8ae4b394d4da3c858b15791f)
(pk 9 32 0xa20dc49fc6d9d0dd1ad93f8565a3c9dc59ac0249128bc8d090fbe8ce543212b60cb4e35666146c8de2c19fd9b7c25b6044be521e8aad367ed87422db1d0d3a17bf88e32aa7136c15a272cf73af51e72e2f33a236fd9bfb5fce3479cd575e55b587795608dcf2887386e2a19babc8f877653e819729b6d2598d5e4695f53de4d62f5d251aead9ca9e541984c9eb9b0f6679fd9875986e192d9ac520dc5899a45877e2c3251d0aa53f88566ef17a7417e5817043e512d87dd5f47d7934f96eaaf2cdd58b79178a9752891fe3ebe093ebf68f1da0d34942f1873bd3304cd4408914ba9fbf8b67162519813ea32151b9941bb98d64a293fb386e7df21dd583deef2a204e54cde59284423f7e3164acf00ed6ae8d41a4399ec8abc4ac5a8baa25f14c222b06a6dbe73449967e505ea71961e8b89ca09e4aace3a728f19927fbf34f1e08b644fe93a54e9c56d4df653d7e456c39e5d54cd1ea3a9a72b25a74235485873b1f31653a3c3e511921cb06453f959237b7))
(br 175
(pk 7 25 0x77210ee093deef9a2c6bf3866073957dd604503a8adaef43cfdcdb26f8746dac436e1ac4bf7adcc57ed560afe39c10280b677ee212fa0efb33df9d4582373eb8d2fbc564bf6a2a887a4b4cc8ada2b91624c9b90b86321df871a51f6bb06c5fabf16f797640a1fb864df2c0911485a771316fdc62ba3cd6e532832e2b3f775)
(br 176
(br 145
(pk 8 28 0x2fdef1dedb4751e115ca493b36eca34db7aaf318ef099e159afd1ce6f2b5a50e14871efe19bebd0efcb88ef8f0f4679da1108a67bd27f3e283347b944245b67545e30c02ab0f5aa5b211a82ff20e03bf7866af13126c594d8129d2f51d1023bdb1314321de261844d1d66758ccdf9a0cd08ef87e06626e62f47ae994e46e1d90fd66137efabcae9c8c5af12cd4b6ab12049ef46a5314caaf15d3cd1b31b3c0fb08bc52d9bec59086f44754a9a7bc14e51145703bc537dc5744a133b1ef51d4be8378aa29ada2b81f3cf2a8cf3389220af62b33bdad5e53946e0cb559f66d51dc4e53de9382648cf4cfeb067ad45efa114f2940e08a95f5758b46d447d121b98a639d)
(br 135
(pk 7 28 0xf14d6517bca711d71a3cdf719a38735cb5556baaf3aad8d7e4eb35269474d8a693704dcc33795661978556af76dd695748b228d8abc2faeb02728d998ea2f7f13d6298d1e3726c188d6f88ea8a48b88fee4cabafa791f52ce93545d6af37cfe4d1b9567655cf4fb9c4da38233d5a34778bc95827d728332567b16f24d3bed)
(pk 9 27 0x1565ef0c1c4992c6aa2c5ee35fb89be0384b7a2bbc5398992fa82f9e603491179e10341d2bbc5ea66daeabf3943cdf074f36a92cd46567eb46d563204d282feafe03bcb8d5e6f96c3df7ab33996e899c05566b3f832fa72cd0a27789b55fbc8b61c945e3555b3e2c41b6b3a561cc751b314d64b1adfd34c6c5ce96dabf824cc4880e0db9992d9f6e2e1b0e93b54ce57394df1e8338235ce88eafd094744dc58bcc6714b05f4463ce3be36e190aac773f99f04ab6b1ae746e60c78d508b42e1d1190dd3ac1419f5b4e537cf3775f51a417df9fcec6b671ac5da50eef2e7afe69d877d912a4adb4ccea3c296665b5fa8e8ee6b00b3c8b073cc682bed4dbc2ab0eed68d78a99a58921d80a36be43c973a5fd78923b1b84b7e7841c8b398ed8cbbc0bfb710650807e2c0ae18edc4e73cc2bd78bd77b86e31b358bc179de3b5fc799c371a7acba0673cde1398673b895fbd0efa8075fbab89ef75ada511a0a96742517a34ca9a1b8d7c817af5294ed6fa45)))
(br 181
(br 119
(pk 8 25 0x1dbcad5394c29d33de854bd5f69d9e675b22847199b01173e9311b6721b9b5edd99fc5d22f54cc122956d7448c316c7781cb04a0d333fb0273c4cf71396d55f6ca6671ea7f0dd96122f05ee6115aa045d90acf04fa823c5aa2f392ccb66188e8ed9e94bb6a94e19b6a204b6e26fa8a979cd66bd0d84f9d05e099172c1b837229cb8b654559dd1ab1fadce66129d5f37d455ea0cb6e2bb65073e3d4b66c6664185ee516c944fb8d3c27f6ef47676ec566569354f5d394ccfe1bf9)
(br 105
(pk 8 27 0x4181c3de92323e6b362c9577bc439dab84db22f10cda7417b59f37bea82fe2b33829debd2d9877638acab24265b0cf569cce28ebb7e52484768780fed8cfc8ecf0b141142978ab8ad5f0ed36e6cd9618f7eae2f33ce89217b5906cf5e9a4d986023c966336c8bd5f769009cd94f4bce54dba9b255069a9df71e5157ba6ceeafcf0c37a00b0d5e23a9d4d30f9eb676def1e450285e31716429bc46b4d3558b0673a4f20c2f3164f3974c6b16fb6c3317d4d6ac215f728ebdfc2715bb70f3175e24d3b9136f5ee1dcab5775395c55ed3a3cd607ab)
(pk 9 29 0xbd47a662a6c9da4bd619153311c1cd6afae925d4e4ec228098b249506c493b1b88a6458d33127aa5e0bd5f11d4ccdfcf478f7a580f7521cd7b20bface42b5e2480dd84551d0387602ddaac178381ed6929a3ce4c8a0dd764026b4cfc829d87491b97b2f81f65e943bab3c962f45ef7844df4cf5430cc8a8a99b2524219ca5e279add496cb5b32cf2954205508bd0672a66b310cbe6f9663708b9697cdf515d4737bd7a4861317a36ab0ed6696c6d85ad1d02f22dd88e8c31e9982f2a5b5dd939f723633c5f66243b7e42619a0ccafdaadd5335d479add607d9093900b54b643a717692a3a4b5bbc9c98a65210cc696cbfb899c59fbadc3bd67763b2aa28498a7286675e22f09eb66457412e35e598f42d8e7c4c512af32bc2bba714cc3670af233abd1e3b322eaf0897b91434fa66747784df5b9acec055608aef75599ca8fdeef3769cb323b25a73986a1c1b6f79917592ccfe2b70ec8ea6d081917839c4e2d90cd3642bb17bfcd3c89ee71561c22f94d3575b4cc84f21be7a1e7757ccbbb2bdfcc098b7f31625e4158d2f33a5b4eea8f32dace473c40ef79d)))
(br 121
(br 201
(pk 7 21 0x2f70d5f59877828bc6fe4e55eab75b6ec832670645ef730ec8c2f7b2c1dc603ad8450b6331913de22f9670771abd9245a515619355ef357dce539071e96eea99aadd6718bf4e1178841a50771b4e29c6ec97157dd4a9c4148dda72f2ab3286ecec5bf837c112bdc22d7da76d7957832e1ba88a5b0dc1ce4eb7f7d)
(br 133
(pk 4 8 0x166ea2a8e32d7cfaf2196d)
(br 172
(pk 5 13 0xf6667bd0b4ec9098d23ef138ecbcae312bf83237)
(br 196
(pk 8 25 0x266077423d178cbcf3a8ef551b23ec9b345354aef148da10d6cc87fdb394421b951274210d28bc87f76250d9e463179e49e23a0db6a4262bc515c548a0a9a67647178260a0dea67c6c22dd8c31176a1dd9284e506d562f936b7eece00ff700f4a9389153155583574dae70c38bf65fb4bd56da914e514cb3191166c0bd4d8e88d4a13fdcf72a530ddfb0d8f762c32cfd92539428b6736a90b4e29d2b1463133d9a3acfb393944c2a25ead39f33bda06dfb1dc1a16296eb3e59aa67ecb4e42e196e360e18ace9556678dd9672618370bf244bc6f14cb72b4f5e0396d5efe670ec454a7cc470ba8cb4e1ab948b03627d7cc740b1b5d7d)
(pk 8 28 0x33ec2f22cf7907f346c3b6281b5d130b66107114f7c68074a1413650a8ede58c178349e03a9aac7b838dc0db11d150d433f34205e253b46fdd862cc32779c43c4f7cb1332508676ce67ba65339151b55f580e0a88e838933b03ecea2f794cef79d4f78932db861367a3a1597cf7c91a417a2c17e5b8e7936003d4ef3c266c914d8b384bdb67b394d36ab0526d9a83ed20d8b30d9ceb3b3af69b10ddfc4cc1de57198ac39ef70ce51a4ff5e679ca13d6618ecccedd694a6ab12e712ecbcaaf2d99efe3d18603bae7bc24588a5b790df4e7101c99f54a79b93c99e9d925b3896d660db0e3738b94652529b6cd8376d796d4b6d5c3d395c516ce2cd5f9c0ee2ea457d)))))
(pk 9 36 0x3d127267024ee0b4413a71cad9e52b8f7c78229dde2a387690cf2fe1bba8e684a24191769d6ee698bf370da12af9cef341b036c50dddeea2548625f37469a7bf95128ce131271ed46837c5a3c096b46c1b73315de9ed783cacdde19828d6a74d92d11ad098bc09915dba921bcdd5e8d31668bc124a8b11fed3198a62c8443fb653d1f93746c8eba9d22ce566af0dcb6d63166ceafe0e2a8706f36ebcd881d75a6357ec76912111a92b4f57bf6c90d1098c0ed50d8d8f94640ae7c5a341490dd5e51fbcdc8b0ce098be259997acaf0ec8a193150f075108b36999915d19c5e941145e645335d6af905718cf799a644226333e2ca2329b37dc69992abcee1152c195b69d1e31734cf5ebaf24b43c6e790a9d8647743d1615c175779fd5f758c3e273b21fc0a62a3d8b1e86e42ea5b3922c0e17bbcab199941382e50c2670bc32941c1a678d93724379b99ed8aeb29e4711ebc516d3f916f2eaefd93c81c333a6539582ebcb02f2c49a3ba9b0536b6d579d5e021148d052663203ea9fc3701dbe6c424d6737512f977b6b8badf56ef7)))))))
(br 137
(br 164
(br 145
(pk 8 27 0x343a54d84ad2f536f497bc34665129498dc4cb5b259ed1ebf3a636470681f6ca787a2bbbd6ef28a5666f86a737bdaa3dfc364897b99c531adc3deae204d66e97bdc36ab8adcece98f179b26cbde30d29d258ed1df331ef9a4cc7a71af26ca492451d5d2d5648edc4f68f599be22ed41aea6d34155e4b31afe740befc3d55a3daac936525c302645b74ea5f3da665bf270cf99ef67acd926fa3d3bb68877821f)
(pk 8 27 0x3bce450f9ac292dc6b7e654e93a8d8f9bec15792503f0a671572569b2516a1e98422fd86ec103abc3ffbcce7b116dc8b7ec8ac0e998a9be151e6b14a6db25d3b4da3283bb70a6a11524da0e7255ebabcd604c8a2f07d16029ae873dbde5781c22a49be573a5929b612e7bf630ec3bbd7305769cc014ccd956f69987c96179afa82f2500b248b795c305ec947a561ba5f0bbcae19176ea26b05e92da2f4f7914d64af6a5f24adcecce8f9ac11fb22afc529986ea26b2585e35ea1df9c958b9ac7c655b6eae7e4129e5efbf4e91645149ca6622cece9da90ee1b24df47845ea248dce1d1399b5c31a8f814a9aecc6b5b3388f696c475ed74cc57915d46e7b338f87beac3efd838f61b07d95442fcb01f14ed329d66c2925966b39f1))
(br 155
(br 171
(pk 9 29 0xda98a6556a8e92d2f2fc1a73ed6988faa9b51d090ddd215eb6adfb00f2fd2e58ef97c77a563e6d316ab8e36bed6120c94cf5e2ba6d5f2a0fabdacaf9d82b567852de8042f2fd2b490765fa9dc69d46f399cd46cdf8983e9b8c3bd0ec3e69b0cf6993192f025b7ae0c92daee34aebccf36d5cbfaf8324a2f5e8d51fa8ac38f495e130c8536294cdc4d38c9c72b6a96e3e3b1ef0c836ef19c7a1f07a96bc77abc0f39d0fcdb07c763de69fde26dea669b64255b5def97f697ead1dfc663e92be921439fcc253690e5389b2b6d1ae9dc44e8ec4c2e6af0501e62a88d88bdde033a7e387e11d2b48700b0e3d69c2f3499601675d4cabd28f9b6a25d50d2fd85e56fcef0dc17d6898e61e895b9af4574dab547503f57c6976cf784d1cbff99d899d380be36d675875e90ae8ec9537355873147c57bbc94c30dd74c51d94936ce938b01ee49d8d305607984327cc810e7b31b16a0d6d40be6d805b51c19629b35f77876bf6d43339cac4abf1d851520c3725b29e2ba8a1eabd5f337156d7124eb86bdebbc555a009dafcca4b5798e6826d90bd475921951536bf0dd5ae9b7279b3d069b31b5d5f648aafc3725ce95bc61ff7)
(pk 9 37 0x6bbddd2ab5d32abc024b092118b074ad53557aa3ad3b3d334acef1570d1c13e94a1ba3d444745b0203d6ae8566827a9ad5eab8784b6e16797b96f1e23a1b8a916abc911e129ebc2ab3166994144f30d369985fc643d933a4e9e14af67bf112897887b4a8ead71b0212af85f9657afde2a662a2956af58b099086ea24a7bce4d147cd7cece31f24934990f6f40a26d3d8106999c59478ac85e2a66d94d93be429356a9a7134af5b9d92e2569dfc63bc77ccfec4da2219978ae39e33f4e9b1aa5f514cc78eba72b6f52b35d3aef0f4922964bf6f62af38f8d9bd24ab52f1ab8fdcce27b3a0bab7ec3ef747e5803bc298afc8534469bd57a6944858679ab653ceb32cf3aeaa3cfd8fb2477e7713d9e535ad282bd682ba52b2668592d501c66b769ccdd1ee2e357c5e1283d09a751b47bbc9ba3ece7448b605562d4692b51dc5921f7b9ded))
(br 156
(br 171
(pk 8 26 0x2fc911b17d6fbabd7aef2495b824acec77a502e769c372f4bd4ceb49be319197c335b08767be4a10eedd7e70c2f1d92b249d619c3613986e0dea4d92ea9eecf399085e9b65b023b255f924d61bf1132ce9b9d2b495e1def35aa713b25c58320cdfb256c0a15e1b2cb66c4e6c09b54eb74be4de8870c3dc0aae696c538665b5147d9ef875fadce6e2d569df35d4a3bd9c35a7856cd3e695de193dedc40e2ce18e62bb5371b73dee72ce619d3397e96bc25cef1891ac207867329)
(pk 8 27 0x269b5194be156fed39bc9160437b666fa6c655ee96aab6dd1e153c95f8c16f8b179be90ee1abc168ecafc1caba555897481f69b57b8d1ed9b756e48ea6fd16b0dc920a27b8cdf5690ff5ce7458155aebc98ce42413929b5f86e4b9d3684e58242f098cb67afd8b30b54276697dc0f688a1ce6f7090066ca3e5b2173199496ba289ced1562d2a3d92bf0dcd6493b048f73b64a15d256ca6c13ad154cd5e1b9ac93c4ea35e4b8cef0cbdd369d6c86e424915d96b61974e42af24b682a65c699877442dacc9724a95f9e17b160bf6421b7368bd36995d71aac92af2d95cabcb0df3813ea7b8dfbcca6f8a1d0687eea90e6b659cd12daadeec97136f9c1))
(br 185
(pk 5 16 0xf5d518448b37d757e5b7b86e4960a687c942f)
(br 163
(pk 9 37 0x504dd58739b0295ba50fd7af08a566e18ad6836d36d8143f74a56bd7530de159b86a2054735a79099e2356cd37c37749a6571df6643ee2890863cff79a50ed51791b6b136879ca3a1fba516baaf558733683068e716926795a6b49d67ae0db86e91cc616b95a144d7aea46d869b33f1656d15997a84d734197bbf76d827fb829ab4f1fb17b3f02568ae8b136b6ad2f4ced00ad6cdd769ec0a6645a67699b85f1aae804c6493174e13ded961edee1962dd4e632f0e6b9ec29f3fde978d8db856cd366b86cd71e9cc33ad0a887dfa42b447b9933daf6afc370b98cc59d1872169cf79e0bf69ace4020be6bf7e4ca008e69df769b5484266e9bd51d213bc57f717acc9bc58c5cd90e788dc93756d390faf1cb582e162d6f6eae9f23bc2f587ee5891619f0ce674ea9d2524ccd27ba13c214eaf90a464f2d7b45efbb16cb6985c327345284a196c916959be779c92bcb3590a8acccb28774ed790dd7e177b98a651f)
(pk 9 36 0x16e1c30f9c395ed09649a7471514908557a6907f8cab25722775469149092e2c121fea2f7862921d70cdf38ab5dd6e96c3b07a99cbe4213b55f4ef0cc6c59c92d75ae292db8d361ff7077ee12028ded8223af3a9b475c3b6a57c998afee7bec9a1d4e1f387c66c8ced1280a311a75b21f65c6d66f611fb5edb26fb05d5c6c595f12520fb14e6ef19eafbf6d362ce5c6ea1f64bbca3efe40675fda2a7ceb5c8f6e33acdd5ef6413e41335274ae277dc9df2c58ed32ce1137dc61f59be744e60160b243d57d699d9225011774877bd84574df6cb058b36f90f812d92cc7d1b3c8cc19b5c1ec6c1b9d7b07ca9a6b66500b06beaf39b5afc6d70dd4659d5f21fe997aa70644c221756a6d5e879be6b2d9ccd11a486e1cd0a438d287b866b3dead6c9c9be2f))))))
(br 132
(br 133
(pk 0 0 0x0)
(br 175
(pk 1 0 0x17)
(br 143
(pk 6 22 0x1573ad9715991252c5edaf9d6d9861203adc474b7c603b8fad5f0b694ce8c72d986e9b0bec5d78f60ac5b8c6b45d2bf754d71)
(br 101
(pk 0 0 0x0)
(br 185
(pk 2 1 0x2f09)
(br 121
(pk 7 29 0x14e1ef0fc8a6a0c9ec99b5aa6c58e757984c367845f73dddfc34a3db0ef9a1036ad1b469f8ec4a22f584c1941d286ef9aada746c2f14fd5aae1ae138e9ecf799b92ae610bc0dce42326181a3234b86af038aa670fc87f2f00b0eea1ab9a36ef12c3a01d2e786903a6eaae799e894843756a7ba708b3f74a305e353b0d724f088aab0ddae03e7f58cf3b251347)
(pk 9 30 0x32a30a46f99e3200cd8374d4cc57215e8229a760157fdd1dd23168d8ede170dde148cb5518bc9a46d76cf588c5c2a2688ea8a2a634cce632bd4db4708b5f399f4e677b0705fc6673dc45bb6778c8bd7e34ba5d63b2ad6c3b7b461311e1e784ae1de2d9ce60e3383e9c007dcf6c5afda72daac1c2ecf2a7b9ef0f5d5fa3dc619d55999ee95f8aabe85299c760c83d112a51a519169fb3c762546de4f27653c5833c56eb3dc1bdf8aee1ab4d41db192898974e43d1b1101e8a3c960cf514a8fddab92d1ed3808956cf6748d517b868edcbf00e75d0d57851ad775b6452959d74f7aac6974ab51f18cf3b5ea88af35d48a0329575a726ee955a3519165b59a1f8a1c263df512b86ea7312b16350dd5a53a384c50e8db7517b9be2405fca51d84e487b89bb662deeef6a845459c463375a0c025b55a6cf60e121eb4eb36488c5ebcb705c8c85740ecf5bbda692afca2459d)))))))
(br 167
(br 97
(pk 8 29 0x3e8646a117ede534cddd601719be9905c1cbb22ba83f8b18b1775bae590abe72795db25acbb2900445054e92dfb2505bf57d1dbaf54b67bce55f2bdac85ecc0e74be9a1145402729a959ef3db951ac5a33396f778262e1e0f88a240ec328d9f2cc22a0a8d6ba6abe230108bf61d914ea24f2e4d6e337c723ec5acc842e16056bd6c2415e43ee303ba83e0771bca6facc85fbce6bb47baa6adc2716fe23f7)
(br 87
(br 171
(pk 8 22 0x3a854cadce603cc26b1a4427f1a4e69d67c583dbb2d83d390b9fd9cc645bd8c10112cb1f5b4769a6322899c190e00e48af77b24c266e75b72bcaa685f4be9b0b9fdae1222a515bb56f82729b329cc5297d96d7150b9f46424f66198dd65b23a1b58402d7670be95b29d0061e6305328358b0b96cfe17a6f91de4d259cd2b2b727699521cad2de59ef12a10afd4371d5b3b52f7ef39abc1a652a6d12fae2cafd709f7)
(pk 9 26 0x5e56a1fadc4b2bbabdcc8805342a0fb417b180219322afa1fa35f4f7720ccc9ee3bdec6b2a3b1ac5e7bd2b70c373685fd6ec39d925a1c29b143bf6d735bd8ecc3c7d695b320db7943f1f30e729439fb87cca010c8ae08fa240bc94f3a7bbc77e2cc65b26be8b7d6114041a199956f9d328f1d92c84eb7b2447bfdc4b9d26aee1e150731613af18b0bfb3cb9c3543d94f4bb46d9a8f4c85f22c012bbc8ef228bcca7b8cbaa0d2db866b7d01dc83bda90ec39c9959cd62b82143892907c241582cefe12c02009f43e87bc2d34eb0428442babf8b006bde443f0e976825e5fc179fd8c6d1f07c8a87c79663fe2dbe3160fcca3c5433b4024f07c327d723fbaad859b5664dce116b43ec1757b997242bc22d762c85ec0e7294b7329cc376bab42f4d2dbcdd8fa020ccc9fc1f128f17))
(br 110
(pk 0 0 0x0)
(br 196
(pk 0 0 0x0)
(br 102
(pk 7 20 0x3e5b4d75b022a3d85090388a19391d82c5257a333bf9e7dd960d21906445c94588fab2c0a5bf9bb2ec7caf72756f83ed65784cd3c839abeefa33a5092d84c84d6eb0fbdd36af9cb2446fa7fc1)
(pk 9 35 0xb81a235d5f53f6ae61abef6fd98d1845d6994d119147d648d5d6af8f602fdb949611f559bf63b088bc24e47cd28a7dcdf718027b56b65a71d82d1a6b0b84a761e648f86fd7b651a9ae305fd5fc178380b2740df95393d2f4f67d238d759ab255e944f4d52cf232468f96ef6bed3592bd4a114a413071f64e46d7c470649cfa221a8c8229957c324dc3ea6618619aa580bd3af274d3990fa0e80fc2805b4e948cabc88a19c8600a666c4b17a7b15c8ca4c2953536f9fb8589afec148a9c91a5f4f57d90ce87dd6d34d4c9f5a1dfb15e3643f17a52b337d4e25d334ebd1b7ed92eb8f01ea57d70e9aaf75a3d66bd132293ea546d5f55d36fdb5830a5c68dfcef74d3ea6eb4f7ed21230fc6b72123648d26fab5d5da4a645a6d1a0c919d8a848bc37dd5663ebd00919ece4354b75865ee00fedb2138123caf0a2a17857f708804eb08ee4908d5fb0ca536403363da6415f459a56bd3c098cdd27089842b4a0d93a454c84b029f82f1987ed))))))
(br 173
(pk 6 35 0x1a9374337eda71252804d7f73943b69fc8a55abf0ba1ee21eef6cb9264cd211f4480efe77a758222d2b0985ba5661283f1f50cabd8b4c823f56505925d2bd4e9de464567)
(br 172
(br 97
(br 121
(pk 8 34 0x94d546917ca6f4d3335664b17ec8b237d26af5845348140265959cd1822a3c5acdd4df0b8aecf38c51d4af549be183d22a31188dd40fb46c225985c96d4c37d11b94df0bbd862fca5e0d674610f2c115e17d0b12f15f4ce537dc367ba46e658d2f29cdd2bf4c82c576486e130cacced5646c6ba546195d85dfb6586e72ba5b2228384542324f63b67b4f4f30a0d02b2b2dfb30d36428d55b17c44abbc1316fe3eb9)
(pk 9 32 0x1779c245c4aeedd29903b4eea723e420b1091e49348a4d0107b3b01f7326fce56ae83678aeebaa3b1abd5eca29ec7ca28ddae6acc825190526e4561b8ed9eeac3b2c2224f542c7bc32e63488fe56d4df0147f8605d982291f4e1eb54e66f8ed322bacd964beefa4327a48ae192fcd0f54508a07b29e72abe01418ae1f06e167bf7065c84523393d92ba449a623ea728d2a3a722bb6a732388acf6b9477dcdf59b38641df4228242c374bc3e9947aec15b29d15c0f8b2ec57eaa362c12025dfb8fa3e6ae706e8e9970d1e43821188a75d3a6c991f6b54eb2df4327b9192cf7bf66f9ca37478ece424605eec3bea8a9b66fa56b375479f305464a05af0f85a355609c590b8cf7c47d3547c21bca7359b24e35e421ba3cdf71aad1a72176082d7e9b7ed8b33897f))
(br 87
(br 156
(pk 9 24 0xab8db1656e99090e12b50d989729fb42e09c132d67aac930425f343d355efe2561deefa57aac858b1f49ee4c3bdd1e422f1fd9617bdd8b0cab1429261c9bf4992e55c2f0d25613794e6c3acc573f81bd5e4920bf16ab3179c7f4241fb4d8b39ed1953f0698bb34bd2706704139a1b8334dc1324d8739fccb50ea269a6f87d5bf347da3cc9204f8cace6f2ba4d5c388dbdec3b3a3de5371f4f7914d755bf82f420fb01294d5c14d46757d478e6e3731609e5bf8faad1f07ce3ee4512a11f582f2c5909e5fd366a0f45aceb08e2da5a8afda3e4acb0ae020fb9b937a4766136a499f247f7d185b42f3e915acc94d430beb3ce8991be3e1aa509bcbb5d2d50b9d5fce22f248fefa3d9c227bee351188a9b09f56c3bcae9da6d69fec9b6511eb9b7c85c26f1b60809b6bcad598644b22b55a60131b5d5ed9c59a726fb8bc137487e1e6ab052417bf8504a35334c97e2f4786e1f275eed70bc024926e6546d0a5e06e95916da22babe9b4ec26175792495824adaa3fc4097d6102fe2130fa3dc83e01f2090559bcabd9d369d7f11fb532530dde5397900b385f8b11)
(br 155
(pk 7 22 0x1f71d53987da730d66bf57c02fa993d9b7388e32325f7e6c597fb511c7b7d1267ad0031e7ed2a667b4cbdc7a089ef7e038046a159c3d179b455eaab5c521c3e3d4db3dd1634afcc936a32fa4d121a7f617a3)
(br 164
(pk 8 19 0x60caca1db5ae45a651e7b69d36cad6583925d40276e1b164adaa2620490ce536d7ead75659a1dcdfb4600afbd5ec374702eaf231f55b16fe568edd4927d179665686fc7a7c545f53b56a30ef55e51f51c010995c2389f93911d78ea2f3641c8e2ba48fbae04cee6611de7682b5d6611319cafc579d11d5af601cecfac95fa5386ad37de559bf6e9578ae4acb6a8470456be8f8f2b552b3b4eabc9582738ff7)
(pk 9 30 0x12ed099eaa36c8ec22faf2a3cdf3ad68fa87e6a098775bee6d879a75692b16bed1e6337c233a356ac6d4deb47c4a6d3b7955a28700802fa6fbf79c00a35687c5ce90fb5ae1b16d39c31f6b5ecad9a4a8e253b0d72c3b32fa61e1eda7ad0dd9dfb55b2c76568295b9cf7a676b29e13252872b50856bda38b8e9da3e0d6ade4943ded014cd21dfb319c3172b58b0c8ed56921795a1ff7069ad73460e05c7df70779214cb042f47b93db552f8d4df22d94f57ab4027d2b465d27b80432ad9983bf6cb2b45e7bcd124ed824e9ec26c10edf49623eb92877d224c3f0bf680e3e0cba6651f662ac7cfa1e9c85c22b30051cc66df7478907a3b0b8fa92729b611045bfc4569be791f7b02be86e8f7490a6b05d42f24b8bf81346eb72ae97cf7bf7b891582ea74db36f0d1e7f126dabdcdf795fb1dacc2392bf))))
(br 110
(pk 0 0 0x0)
(br 92
(br 155
(pk 8 24 0x17ba725c369d568d9857a4dbca4ab4244abb0abebd2c506799b096706a35352894048b57aac13f7463554ec3a6893066561d8de9cde5127860d57c6078d98494629d95c300b57143be62b86eb3f222dec0e4f7a817f105f77d0f7a733a39d4fc76d1916f2babdc22ab47bf64b1f0b14ef902f3986239a54f9b3547cd90fd696da48d3d344d6646c2b25b55d7d23ca5f702d9c85aae1b4f24ab4a67b231a415a37fb266f22f01536a7a36fbb4278340242ab7cc3ed346d3a634fc24cb0f)
(pk 9 29 0x129a6e183e386fa94e18bd1817ab7de1e70c047d653ddc84695b2926dce050fb49ba344f1a4373de6343eb4ca464a320bc8795d089270d1b942e0e87ec97109ba33c8fb574ae930c17d686e997d1f5aa9937d1ea2b8da763122925f83769c9b8355a2f7546d3a1f39e225b305ec94207df4945d5607fdebc4b0f34e46df40425468bd32e347a1e1e804267cfa87cca4222234b12829663d3eb655ae313746ead691cf0ee9166948129ce959c78945e21e942f78556f77913da0f84c0a8ff6108cbe699b8d7ed509884d31361ce63b461be70b02f25795abb48536999c877e4c6af0986e175f91805bab8ea8fafc3737d5a1798df47d496d59dd6e370dfc7d1b429daade521c0ac33024f08ded0ba625fd9ca1e36f5e23689e480a8c3e4bee03ab4e536ce253c89b4f75bdc95834655a8dfb55a48ad7d1926a1373b11329ce1ce9162d4321d9a51ed41a5295ad50aab64bca6fbf8c3b6ad37eca71a51ab5ca7503d983f1e08925e55eab25bf67284c4a020767177b0e68c766d230bc0f00fe912d7816226d1f044041799555df436a10dc2d9dd2bf06abc02717d4d9c275e336b083e694789))
(pk 8 33 0xce463b7e49ebb22dc63b266f69903e75c20ac17a687985fb03602117aaad29474d41143b4695c56ad237b2724b0dc27dd2f478f62ed74d711edfcd3115ae9785c25068f37c3756b8ae146c15bdc035e1de5895e73f8d4247c4709e67bf04ded2f813d18ca2d06348ec46e50078ccac4b966f803e563e1223ea69839922faa0810faf47609b2d5ef6128f8602a32480f5f797cc6a12bf3987eb42522a69d42dad7881b93fdce215dc57af28ecdf0387c66643d85238159245118fb5ddb37cd3eb08b7e0d6597fee115960e39d69b2f2bfeb7601dee69c693dc92b5c275f212cefefa1cdee163fd5bc8059c12ce7dd50991dc321c1)))))
(pk 8 39 0x568f787c6bd794696a95f2939ba5f33decf7babd35c4d3a10b8042f1d93a2400be7bebd86ecb471f432fda8a736bab4d67ef2df31514afd18ad4d92a38a57ecb23f7213247c7be34d1187c2d0f6091b61c8e2430e16fa4921e3d471ea7b39bfabc4f676507d70d33477ec55960e03ecb5d0f65399caf75fba47d293bd3416e30f9aa24e1e08734792095241d08bf7de29dea7205bfabd9ee8330fd9b163ddb5d2eb30d287db2d73d86596ceba124923f88251d9e7784c767d1f55a0ec5919143888a3efb9ad3365846c6caebaf4961cefe0d1e3e8dd5a24a1fa3077eecb41838fa55c1a3c07a9ef344f11fec497f118f84d95661762d82af6d0bd9eec1149261b655acb6b86e458648fc6ba24839ec8c2f673eacd8b99)))))))
(br 98
(br 94
(pk 9 21 0x14b957806d6cf7bae827a4d7e4567377582d5e23ba359a40bfdebf3be61bb1232c4a3d44c6d7f2790702f872abacc3e792b0b5fbf7bf8248daea2fde994dc359dd2f3e1dc8a090182da7b5220bb5c396b2ac5cc0c18182faee58dbd63bb5e7e18e17377369863bae95596d77b9de46bfcf05f1aeeb1861827dc5f7ef0b05fedc6c488266b035f85c23652064617eb0be0b43f557013a207df04503fde4fd8c17d2d3e01e9cd02f81d5f3ec98d63bb26ebc382e9f64fe691b4dc17fde23ef9ee160b9addb2312294ed8582f985e57ec776da4729ada31a3b70d6c62a80ca22304ddcfe4b793df2f6ae5824f1ad3fcf122729439039901d3241eb92d96724ad9791dc5c17c072e1fc72c60757a7d82618a473e52eda6b48dd3693f03b700ccf77d7d918d6542e9109e960b00edda735b10455e9a9b1493ff2e269322afcaa7246c5)
(br 202
(br 116
(pk 8 25 0x12f688a07810b9c8ab9d5601b189133aaf1f591b7169c76d5cee3ad0eaab0c1de0309b573f9566929864bc9d7830fae363b8874d9347717c221dd9fe497e08fe64d9d2374eb674c85cc60733dd40eafb6a342eb1350cf3375db266a58abe9bbaf396659cabccf2e4a9b6b85cfe072e99b86b9622d119f27f1d046ebd6aad75d03ec975d69135e7e08bae778ed1a2a12d9679546a6ca34c3ce07397688b6592844fe9fe0b1d33cc6af08760a3661a6d3422bb6d2fd85417030965)
(br 141
(pk 5 18 0x135fc29194c90b2d1e3b86e0f477a2e332d76114d72ead700eff5e5d30892328f971)
(br 111
(pk 8 23 0x1b4a4ca423b31438f6bb452650938d8a2ba325119507a526292a33f9ca55742ba2a1bbe6b3049d655a1d6647ef88b5e9d936c9b2eef551fdbe0a949b59e1b8a92bbde4bbb156ecb07036cef0ef126fbf78a5330dce5154b90aab8c0e720abbda72371bfbbf7e6d18c8db545db1dd9e15349b7d885f228a4e4fe6fd68066d4eecf8fcab2a8a4df328df0a6f4a852605df742aa29be2bb3cb525bb0a48ebb1751b147713c528ccabbb5db5e29ca9986e437a2ab7c3d3578d1f83d7796e955abfc127a1a48f3d5abf0be25c199)
(pk 8 27 0xe4553147a9b7ede462eb995db157be30892504e080f773ab8b545519b5359377b4c722333c251aaa66962a076b80c77da09f621b855132ef29b3fa3b66881845974f94af55eafbd88eec10dcef3976d36d3793fe042681948453b84995327f60bca5eb4e3bf28877ba9be2b81e69a4dcafda6cc9b8eb9b203af25790c33594a28d9f65dc1295f88edeec2889d260701e584b04d8299ba523bb5c8ebb929941e81b2d7f1f803554cadc940e9b6bab477796098abbb4cfe03e59e518be1864d13b40e228d53667a31cdbbf6d700fae770ee0367a1d778061176d687701d788ca80e22b142251f204ece08ab7e659f825fbe6fa8ea65c6afeb039dec12132aee52464ad77963))))
(br 214
(pk 8 24 0x1a4cc3cd8d949debb22b47ed37b14fcced8a1f93f9b36f4ef4cdaa459ae14a5c5d61f699fd5a2fbb693952b755dbbef9ae2aa7e4ff59df9dc4970ac5077ad092bc0d94e30560db9db1fd1b26ebd56a5c7730d2b0acd26e0e75799c2addc45f026e80ddb32877914779503a3677edc2b824a62853d79c6281c2a386a08bd607293f8447ff2cb163a61dfb85f1dc94bb2ae091b315ded75782b18a25210e43f978efcf252b63d6e3b99d94bb9662b91f3ce9aa2990947baabe46c4714f5bb6ea832c5934d0903088f6c9cbb5c3973b2fc8d79faf713ac65bb763bcd8f7c5c61c1c454fdc412aaf2bb194a59edaaf6d5d697a1f9de9eb8ce4fe551e9ca61a817cc76c109515687de576af4fcd8cfbf60ab696b)
(br 226
(br 116
(pk 4 7 0x195360bcfaed6d217c15fb)
(br 120
(pk 6 21 0x123935b97987b7daef3abe01838edcf915069b089db7374c2348772a80c4530aed5f6b9fd1c17e1d326eff97b80bbac665)
(br 103
(pk 5 14 0x64c2e473372aafdd669e785f058ee0be97398a61)
(br 10
(pk 7 18 0x1aa81407b57e2935cc6ede799c64f380cab022c73ee984678be1df75b452d268375e4d5f61cc221da4ddb4d56b5f3b3d7e8357c22615dda6ca257201cbcbec9a069fb4c8d725de730aee0a1175a7cce72ca462aee9ed7e65cf2e9dc5cd375b5c0e033921f653a5ebbbbec5)
(br 58
(pk 9 34 0x5d9e0a4e34c88a29da3bc0eab9c2eaf82c9eb1abd223fabedc03bb15eaab7bf0a427dc4fd5a030be74c88aaf095df58ef5fe08daedab532bb319ec2b470e568c88a9b687093ac48dd69bb6af98cfebbef8fe16f76babc2e8ca2efadc2e5d9eb04ba94c37ed5f08985ae6d5d3185f25699855f08986d709cf57cf8ef9cbb4454c8ab3d1ea567b5fadd4455619078217d9f9dabb029f05bdca35f250885cc66157bad8e8ceda976b82badc7df17522eb11425a1cc7422cfb3183f3e6dad2ebfbdc54f747456eaf6082937d7abf5d27a8e619de0b123a617f399e154ff380ccf0f30dc4abcc277c2aa9752e2f34ce9ae30386ecf568f9b046971a369bdd5f08bb6d726b385ab7be67fde1ae8e68ae95abf3e61c0cba940ad7af016cfcf6e5d2adf98c2e771833f3d9fd9ef757cc33bc2f928ceab2eba610382b5ddf57b14676787cc6f7eda7e0730d361222844baaa0a6157daeaf65)
(pk 8 33 0x1de0ec13bfd6958668dd0ab4d7732aa82f382845ee3902a3d7ed1b752b30d776aecf0582a7d839cc7581089dccfae76d28eb5505096baa7cb8bb3da88a59f66103dd39416af844145cbb5ec9dd3943a9b25b5cb16b57ef67bac3295bd8a3f5dd3e556aeafa5e0ac17151140e97b0ecfb29162ca5d617b82c155e0667817740ee1143e91eda5d8234e732bf60ac9e6d4b30a5e02c9ec98199f02115788facafbf38a394ad702cddb816e61e9348dd39baef9c155e2f829cec5))))))
(br 218
(pk 0 0 0x0)
(br 88
(pk 6 24 0x1e4abce028ef61c0d9cf64a0765c3f5fadd82af02d1a8133c2a44ca83f75df6723bc5c3cc21d1b)
(br 242
(pk 7 33 0x8c62bbd1fa3611a159c453dbbce4af17328698fcce01ef1dc3be6bb4cdf6efabef707777a30d36fb4c605af392532844c55f85caf4f6e89a7c245de3533d1fcfd5e72173153f665f646650be4d966d6b27a65f2bb8c52dcd7ac3cc87e43f77887)
(br 64
(pk 6 15 0x2ccca16f8748975b52fb296727abcb15fbc92aa8993f6558ac2d4e2b438ee1fef8ca9eb9195ac3cc3589887)
(br 84
(pk 0 0 0x0)
(br 116
(pk 6 18 0x9b1b31844ef0bed3cc36080de5d6ab4fcc7465cf5467c9452117922b5d9860af9b04261e70fcc2b3)
(pk 9 39 0x10fc064be08c111f1f5aaaec8ada6b767e747e3b84f034bc007e2e0bd7ccad3ceb01d592feef626a0b1a4c3ad8d1c52d3d820f30ba3f5da7d6f9c4709a4c0cca6a693d34bee9282eeb14b0b5c0aaa9ec3ea222bf675c3fce073fa6dae4a8fc16c33ac4434e7e56a1fe935be711c21118a2e61f202c0ebc77d839c43800fc169a2ae7af261dd722fbce874249603795d9cbf6676b8ee036d4052abdf47e462a619e81cd52b87e3be9f9aba036d5226be98aa21c4d0b395d922d3ddf7ed3f8d81605e7b7da2305f49806520bb15843f62803f08aedee9f60abc8ce5df6d05bbc08a007e030930844fe77994c30b3543ac121fe93cb035293977c064fb18aef34c2c6195807355bf587993db6965b49843d980bd3197b577d0fcc5038c7ee4bf932e7c34db862a7ea200fc24c330a5e3bbdc067335666a4f5a663af74d88708b0448d78be04f391bda58986bf3188ab312e8d9180e77308d467d104c7cef4afbe09ed5a623648e7a64e61d19dcdd328d8187636e83fda02f6b89c85c52bf116cc63337af26b15b21e6077acf6add8387088d4c2ce1ab1507e1e68d94f62b09e1110e60b285)))))))))))
(br 90
(br 94
(pk 9 23 0x29a23b85e6780b6b026cb94fb044be78a57d90b2734bf3bd2e290b9fda6c98773f8a5b6eed4ffc7aee911b4c3e0b6a9103bfed6244ad6b2053f00592e4ddac10ae6e6d6b41fa7f0ec9a45db03abba7e8fa045e6f71dc7c242a8eec9ed4f98ced224968f3f85e69342e833f9b6f3720ab9e8f4f9ae68bccf769010e5de9f5dddc04cd0555c18d99e32f64dad51f4623729777a5d4a05bf4fdb8008582b5c4d2e996d0eee4842e7f2898eeb8c29bb4f9dfdf0aa2604d82d661c2c07537b88104ff78396f34d6096dfbdcdd07e17c2bb60bf7748853b54fbff0fc0bee45d0bd79b5715c7713f6b05acab462363853f2e8a4da17848779a012ea52ef94889a91c1c3975b22e0866a440e89a916b0b80a91ba194ff3c6b3642e2939ac12eb5a4577da9e59e0ad71ced56b8d742e5199077f21df68949304ea859b5ffbe1b5df467731b2dae6d1223f20f82dd02ea8e6b4ef979e7809759e94fe3faee5eddb1)
(br 116
(pk 0 0 0x0)
(br 58
(pk 9 30 0x1b4ef038490b7b85cfbd5f093bf2edaea734f8c881cef74efeab2c24b685c8b715e7753f4b85f321773a36d0bce67f4f9d975b5348a6d7b125df6dbb338d9ce5576278932e4d17805962485551fc979adb1e02c27aaaed5f1dc026cde69f33a3659376dda25102a48176b8ac24f6229540ece531df2146f69ef2e234fdeec311ac40adb7669aa92e0b09aed4c6d0a25c2949a440a168f7bcd76d9f2e85f4c9b75c2ebb7335c73476e0b9cdfc1cddfc2f03b68569a4cd369266f3c2a9fc92bf092ec5d3e4774b707088042f04961a3086836cb570894c61cf955579c298f2fceef74a1ff7f77ce6134f9ed76071488a922c41d7b805ae12cb650ca8835f34f9cf396263257185595d4551ba0deeaf99e6a5dc536ab093fab5aebf11926ed1f821fd7619757fc0b8f2add0903ab536463b82a2ba32cd639cba1ef9ae30caf30b59b549bd40ead1dc551dd1a3d93da4bcfc4f6e86895827b718ae8f5da8abeb3039fc22ad6d9f30405dd970ee8d3f56db817ee67651f)
(br 64
(pk 8 24 0x194a4c26730374c910247e3a978fb3969a3c1a2f9662e52665ba32a7994821496514cfc1fda67090886e656d4ba7ed8a6aa90b439498349724c6c5fc796c52e9b44409743cfbe2a9ff61c267f468fd7f8204ca636119298dcdc4d0be981cf6205ff22b3bb3b87d83cca70c56b334d745f068a5de0d8bbea4cefb984977aa843bfe6bb6bc86e072300b3843b54efde6493929127aa3cfe65ba39cfcffdbacd77bb)
(pk 9 23 0x2366781d1c752e6117d3cdad4febb5ddb25b49222494b68871ad58432bbd020be4b5d8db98e6ca4bfbadc47dd8adaa1623ec3b0f8be0b02eee23b74dc1e661df7b4c733296dd43f0fcbbf32df685266569e9ec7daee8d85c874e9903aecefff935ec5def987c9fd9391dfaaf8e83cd4989f23cf6d42f6c8ee2fa1fb4c26e16ad3d9cdc6bf57d1fb6bf853775d99e03cd0ae0be973abe1154c2e25724d7f1dfb44a17e644bb23beec778b57ef4ba3f43f22b3f96faaa219149370b12ddd221fc936e3b8d3cf74d3f76c85e5d4ced4f9cc52776e3ef83b8590817df01dd34fb2b627923f4c8bedb82369296f35b14790a1f89eae85f6c7bed90938db04aa145260a4d3642bfe730bebd25d8d770c37528d317dcbdd2203bbebf3daedff7799ebf512a986dc7fc2eb63a62d6dd223b8811be51daf75f8af7cd97debb858ab82135cd22632d8ab04159c27f7c0b674c99d540ebb3daf6dd771c85e7749b3)))))
(br 194
(br 58
(br 121
(pk 8 26 0x3b473de1913e0619da9ff7f7b8cf7fb70ef7e1b877a3bb645b3bfeda8369dd4fe2f2bc8ae236cd9926cba146b76751156c10ffc54520d48a7c7f9c261028bc771ce6cf703c5d7f75af454079cd3e22b68ba370306f360d0aae9ef6ae6789a6c9bed222e71de69330dc45d955081362af0dcef0b3bce645baa0d5e72af4194dba29552deed330641736f701687682f3f8196f5ad94cf7c7fdfc2f5fb38eeefb88fe165d99267693576452ecbde603bdb2c429e60d77c1416d313ef385ebb176dc76dd42c0bba0aaa175e88e0a0e3ff8739bbceab7ef8543277bfeef8687603bb7f33caa97d926ded289affa0d2eb725ce67255fbfab59699c1)
(br 141
(pk 6 20 0x3f765c4581835964affb642fbb37cb6ea471dc194d032064344cf01cfb649f3bba817fe1126f2cff8bc1cce4a7f7b175fc2c4ac571)
(pk 9 31 0x3be0728e9fee8aaa2254abaad5e96c4a062a11af2eb7dfc7fea57cdbdc5bf1228aa025d2ea501985db25def4fdd449c48e761602ee9744a8975fcf6bb039345ebd2f3add5c27985d79dc1bb153e4d015af759e9fabebcc572389f2e9b4fa64773d81c550b0345e520aae29b1debcc08bc2c0662a7c0fb223862b1b5c269b4c81ccf17dfbdc9712af5e91603eb18704e8bad7ad902f5da7153952b7fd3697c0655894c8dfbb4f81cff34187a335d6e2b5e67bf3c8eab3fbf7b8909ca459edff03a7c77adda1fda1f0f440b3ba6576a05fbdff0ef0bdaab4f6b70a075fb64249a9405b0c5205b0b1806dbee67868520267e59df1799e296d6cf5a7cd425c38f89fd73b79e61315d6e65d8268e084cd6affaceb5faa9b68aac16d70be618ee2dcab7e4a34fb77fc450dcb6958ff7e165ff597f97743fe1dc8b87399860314b499a4cd6e98e85e9faad36d765bbc4a551f1158ee0b5b97402ab6ae1797544eed3289de065d7f9a568f877bcc554a14ba5d553da889e79e775eab4ef0d09aef5b8ca562512ad5f97e3e3cdd54a8567fbe2ea7efcef088ae7f77d7996c94f6d74fd7aa2ad628770530daed96d150fa7d5ab75fe0e7)))
(br 132
(pk 6 27 0x13f778dce56084dc48b2169c3e633c868a99dec79ceab2143ad331a69026722baae82822b4e8d39aaf5ab4011702fd622a9308a55b73388a035b029c9af55a21c2f45ff)
(br 66
(br 133
(pk 4 6 0x3b925542b8efe424fed7)
(br 70
(pk 8 26 0x3acc64bc61c29df294898763a6b0b818c742ea3d6ef9862a2909e40add9c1677897c385488073c0b81955384ebb7ed217c6b5b25ed91cddc0f1c87d9d9e13eee2ad93b853ee2eecfda9f3984877ced93931804d6bf0b8366c178559b150338ac2aaa141a37fac0f3131cceb03099ef4e059dfdf08415555a8b2653eab75a5fa8ab9b0184f0a773ac779dc069f4be6f8aae6995dbacd49007ae13b95421b26bf02eddab85c1af7698895a61c0d3e5be72eee614e4da6eb5f85c774b0ee02f0b81cf6bcc7a47cf1dc55095b48936963be4091edc220cdcee555130c573be2f0ab7777b264086f9)
(pk 8 19 0xd88aa2ad16cdddcc2a06c74034b0ef1cfbfb4554901c0c4bd3c0f1244db9a6e4dcdc490d0da420befa8eddd1e6b03be4da496115442770a1dc03c0a77efbc9861d698551792c08e21cee556c40f1cc0c10e2f9b21e624cd69bce1c1df381ad65dd2406ea9a03879cf979976e6bfeb3dc00e755339dcebc385ec98e40caf56a88ef2933c5cd605eaa921573984926b0bf90ee39554d094788bab9d675670dd35067f30d24527782f5e6b03732fddf2a8f9df2eeaa3bb4c0215226d2ec07090bf64efcd6c41a870f308b6c4812eec5639b948e5e616132fd5e723e8f75b7)))
(pk 9 29 0x3bdd9f12a49ae0ef730dfbce6e295dddb01b68aa03eb37d827784aba3bb5b6582fdecb149a692eb0da07cbc0cc6515f81cc3148ee012485ecb0d1177717e1f9f6d3fa5fb6a4c550a0922f0f892453d892c356a8bdd82f212cb01893d6910be07d352b5d88aa240ab57a07983bdc4b8042f204937e07cd69a40bb62f81ac746b291d4a4ed879f352563caa81e130b045496d608d449125fdaeda21c103744500c7ad380421c7f490b0818f0fdb8d36ba65d51eeb3d80dad5ae2bb149db894345217c9812aa03d6ed38aa7f31a565a8646ad6fc2f8fc8fb0d5dc3eeb60aec0a496087c9f68f347b43bbc49bd3cb04efad0d769a6d61714ffc3b87f66e17bc88abb69b499e49e920bf6853475d625d3a5e6aae9d8137c8b7fdc5761ebdc7700b498ede57e9725a8eb684dd1a749991ef8f33c2f0dde4fee2122e0be9f14d10ef821d9deba3fa4807e08078d7c86a0bc24fe07d601db4bfe996b1c5fdb44a45b773))))
(br 74
(br 202
(br 121
(pk 8 25 0x60bd18ec2e7677a368369bb6eabcc376791b4e4da9b2de57446ca72838bb657f0d3dd81c2fbdd2e83ea77a6c842f4a4d80c0e1b929ff8c21796988a976c99403f96b4a033ccd0ab4e019dbadff09af42acabf7f08aff8a8ddb49abb8d635cf41b6494feeb00e6c5e19f7e5751c0eda22833747f277098953603e7e1c07bb196362532a6f668e80bfe417eef9e63a3b80cafcd9951b29e5aa82281ccfd3aabb499167bf917c26da9e99422cfd96bbb7118aa654b825b96f36dac199)
(pk 9 34 0x1e4a429c13ac4cfe97174a5d63b233faecf2243b03a649baedc6296c80c5e3aaacb89bd68f718ef7a3f9764f7561d1a3ba670460a465e5d4b85ec103f696b084a5837704d744b291a62612ab4b909fc8faebbadc08b3417aa81d768cd72935edf4980c6bc1da11a657734eadabbb8c0c2a3b4bb2daa461245bdd77a2b7315835a01e5d55236dc3a7d767f76913d1b6b0082b348b0ca0dee11318bd6d24b0129a88e91ce53fb5e1dd36b7b86403708fe43b7081a6d55c0e92fd261efbb536c9a4fb6bb89784b46def33f5d1e3baea6c22a1da04c0ff26b9a00a52eec6d5296588d8a0bd74a6ed98cfe9b796aa5d7765e04f27fc1778bbf691deba4bdaf3cc74f3aacb2ecbadc9762853324d14e092f0317c7b948056e1eeef794db8c3d0ee0e07a6429135b84b575e610ed3b076b43b4cc6628d3b65b55a996aebb519a8df581e6063580d967e07b443b0aaec0c2f790cb2c1dc4bb8f25f8cc517))
(br 132
(pk 6 17 0x2975cd1c7ac5ed300f5cb64a1701dfd5a1f2e8900ded6e7bd112c2e3b31b89ec2422d756a885f2ec1)
(br 102
(pk 7 19 0x3c84915ac0e175f67f7baee26949ad7d82afc8fad975f7fcd6e23badc8d327b01efb6931489b764522cba25c9badeebb8eeb74df292135ac0c7cba0b9480a7e0fbfe475f6cb1556afc02d7c1)
(br 172
(pk 7 18 0x75097146d74cbc81cd57924915e537c05494b812453f8281a65330140c7cdf0b3cde88caa25bd37c13aa99bf0a7d561ce51a43737d7b440a7f1e70e1676056ab8bcaff87de6ecbf2ae08bb6d8780c933f)
(pk 9 24 0x3aca4eb1d8384381daa87993727a5210e149b0f0d6ec5dd250f7b0f8771713714955b68944777b9542c138212f3d457aad1565c0535ab61e06231f658a334358798c047bcbdf9709ad2e635f8921e51030b057972e818b8cfda9239b8559bb53d02a4a8bac5e7fcba8d7a5b64d5f4c9ecf2daaf85f4fceebb2bf440ef7156aa7785c946b9723b4dee43d3f34bf79453f6c4a4cf33d5f7348dbfebf0ba98d3032aa481e4d2e93769869faf356b5c2596633665c3e1716d2140e3646c2cd88ee4ac7428a503dae1382134b6f730db42557c9357e46077b805b42e12076e8048b45e6e0b5fab4c6558bcbb2ed70b925079e4a141785c25e4bad6da49d90aba6bf149181deeda1700849345eab65e4c1f0bd2e874d880f5326f580bff0f8b616473fe2f02e88e6e21d3f356ecd880f3fe2e7ff5ca605e52228482f6b01c5cc0bbcd5db0f0312e08aa1ef3fcae85dff039aebba6d533c7c020326a57b82e0b5314d24d70ef685609dd2387)))))
(br 157
(pk 9 28 0xd92ac3bce924d8fe46765dddeafe78459799e5201b92ee773c9ca6efc03db2d6398f00cebcf2fca89048e7a498ea36efafd9301e17ce55e8a4ef045327b293363b99e493bdc88fcf397b9ee92b74df9179e5d6bb8882f0ee8c452beef479c5acf3ee5dc0c22634b05e5ddc9aebc216adf9373955e297bba8a91b8b143f8ec8b234911447f7125ca6b090adea5e4d81afc528325844c5479cabd943badccec515c54ef5d92f49c105e5ddc84c032a2b9caea79229e5debf47a5c5f9df9e03c922aaf01b582406a63bf9ecac111c198ba73dfb5c57a7f0dcc69b79394b8a92449a3ccf0aec8bdc604a3818eb03234be9c46c560824f3f388efc64d8292ca00f2657cdb3b048df279cf5f68fc02ef04535790bcd9daaf679d493d6015575300f01abd53ce4da976059c485303c62b00d5f9339b806ce3b90a58ef629d4f762abd56bb4bf908d8b821240d9d7ebbebbb9e52e3b718645445699fc023bf3b68eec13288cd)
(pk 9 27 0x37e69ac047694c8f9e725685533b4c639490a8bc2ad64fb2818388e65094b8b8032aa27bdaefebf7105eab0dc5726e42bba88cfda52e3ee49713581a5c227f39091aa880e2e1dfb8a449bf3a81e5dddf764bddd34c3510f4bb89b698c0c07c9b4dd61b9fce4d6e2bfaf1be3594baafe3c5e88a92bfb70eccf3aceedc9b44a3b4eb772edde8ca2458487f49654acea990dcfe062dd7f762609e2da19ef8d3ed5798d328f77d7e177126a33f80ee4d611e325e9908d24d71485c8b07236a2abaf097126fbddc5794899ac4ce4d7e9f31be6133592422cf25afbd31ae8c9612cf6e114ec9acaef9dc2b7ac24f544080f37d6e8e0db2b65f7536275f184c85c5df7b8a47f779cb1442bb26927dd2e134d58aeb329248a31492078458f01d34a67726995b477314ef3583a678f70717848451ddabe76caec2e8fbb944cbdff26dc1)))))))
(br 78
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 80
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 178
(br 102
(br 70
(br 98
(pk 8 32 0x134062e0b96fdbce10ecf57c29e29c201c6cd63fdf5931bd2c37f99b059db278067d0b89e14cf79f72fdd4ff2c53cdb2c0aad1e6f5bb8d06e20b13c96f3824d0509608a8899d9eaf9bd6ee351710f9f422c508a1209ab76cf6af896220305bdd4c519a8372326ede7314cf635dbdc637d57dc5e13929a53b753d1b5f655aa1d4e147a8e7845760daac2e8fc3e06dad1a3babe7f6087757c2e7d3fa53904312114b70c82d82e2e3093f98d1d760de9e3b6166b031acab25a34061708ac4776099e9424fe6304b9d6a00c76452371aec22859a4fc8131ded4138753e23b5bd8263e3b7a4d6fa798a52326faf27f88a10da7be7ee3fa9dd)
(br 206
(br 62
(pk 7 26 0xebaa737fb8a0cec523b98a54dbaf4fe1723157430b9acde258e2d9ccc52ab1d062267ec822e47bcb79c3b02c7612831dcfe629bf3db211190184b5d322fa8329976ac8db27f0b87d0a6b5592e867691ff762203625c98a039a1d5fe293143276467203878aacf17e25066f7d25b38ee3ebfcb7c9aeb55c45b0bc133f187f9bdd6e94d56d93a88abe62b8c7df77b)
(pk 9 30 0x1d4d65bba7f7955a6f43d7a2af9bb1f49e4dba8dc0746412dddd612985c3b0b1ef2daf5c4375d07627a82c1dddb8908c432557957a1bfb85dfe129e76e62a8ae0809cf31aad0f60aa9bc54cf2db389ec10bcd1554c622eaaafd9cfe25c14bfff54845f74650c2512729b0553c7056e818674b82bad3f18ba2a1481af754a75c23ef0da771bdd523fd4c424f50dec12b654e6b3ddb797fde143c296150c530a1764c613fc6318d3585f43d85059bf4e25bb0068625c1bace33a5379c82a6cbafa533fd0f076dc75232297448f6ff2edd8d743088a1e7d933fb6c17194cee7950cde016058e72074ff671ec5cba9a7fb39bdf4d6a1737a86035d1fdfe099a3df1950e0641d0b26a79a86baeb765d03aedc68551272e2195bb8d342e3b9282c44757963bfc028d674db3c206452be58b3d56c2155db12bb5d0599d29ed4e0c14e70cb498050f76c94f3fd3f088ee099f45da74d05f1c3b4d3d8926a984624b6c7c17ba86c5))
(pk 9 28 0x4587483cf67fb2648615738a520cfba1e643150931951067dcf9c7e714a3e50a794329f05b21a3f0abeb48320b4fa3f04b8ae55ce65dc9b438a4d60cc1fc31a4c938fb119ac81a1bdc32cf6a9e51f0080cff1f5ee16ab0a41782b85f34f9eec9c3a3903ca22970c3ee55cc712cee32881b5845531ef937fc454fa0d567bdc2a1c7e3fc1382874811fe1feaaa23e4b009b2fa7f063b07e523696ae6f0481e1125b8f0422f941614727d07b75eef6a71c8f6ea8fb16fdee83a040e3b581d47ee304556036c9cabd7b43c326263937dd7a117fcf616dfea19f5ee724b0a3bdd839a2b63bcaa746dfa5d0a713c9807fbaabb4384424a263a9c2ae0709cdad30e8631f643a52bb0a77b5d84b1d158a75d14b1d77e56b1ae3f69e190247b5389864457e50fb0545078bfe1bcae373711a1d3798e8a7f4131a6433593c22f22f2f72e9aeeca1cd8505374c86141d1937fbaa86c52fd3e19693155db86c1ffa0c295300373bafd50cff5ba7c4f43f7ef41a01f8281d7228fc2d85db)))
(br 180
(br 40
(pk 8 26 0x4d79559d62b8dae8d94d44a29d7f99c2892dcec3b4b1fef61fece117e89ba673b99cf6bcdae3b18bf8240c020455f069058ef9a7f3a017901e07420ce859b11fb9e46c73918f8ce24ba03b3ce6c647dcfefa091dc06e755549edd43ee31f6bec76ae9a033fefebec62b08f7ee4108a51f5fa8d08a6c95c93af255512ad04d27745b6f7e8273bdc3e1104d6b8f043fd5734c248b8acf69b391dc024d031dbbafa7f0c6c20d03a947ff20fff7bafd796741e08237376d4e0d7fefc2c2efebeb04165d7bd9c4dea91b611551c237e3b3547c06d1e69fb5611a53b98b43)
(br 30
(pk 8 27 0x6746c827de73757d0f3089187c93aff0180407825f4419b0ad6a05074411988f262fb115ae033e962f33b6d8d3ddb9d37922074c203c12fa9b3f66b261a70c8c47db1f17506159dc687b95718a8bf704114288c767d553dfb81a46d1cf69d724d8c31a0a87be61993c760cbb1f60cc0f08a740e8afa1f7445ed96e7f847388d1b82163dd3631890f9caebe826bc770883300f138343)
(br 10
(pk 8 23 0x174aa1f519d077a255ce7f0192ca35b3aba538d20c131b8e0373ae4ba16a18156ad06a97ee7276e8e54c480cc20b3fcd2b57e0b239d8c611635f429e385b46aae367c111a88a2de120b5d18c6905437b09aff63abc2c8c02c114d7e7b7d4fc625d7255d0c46257a4dad5d8fb81fce1ddf93afbc8ad7a6150c164700977056ee327537dcf62208c36af8688e835f83a03be14d3f80dc1eb52be0742c82bec0dc980dce331cdd06c276cce1af701aaccec664e7088e89cdd82416b5418661130ce943727b983354d282bdedee9a5546a1a751c76d1efc9b5f71a8bf4a1b093a220afce81d098eda7a86615d4712dec5)
(pk 9 26 0x154bf7d259434a117dc22854e8453b8229b57dc59e4b7f9fca1957ab045701934ec57862292b4e09a27f7ba6d52316788e8a8ae4b018ed6cad725102846fd36ce5ba569c4ae431687ef8e34f463c5b3ff9c7c9d69f8cf676c0d152d8f6c9fcea360d98db73098aef98d8c7de4318a623621e64fb154b764412fa5ee0ba89e5308b7447705db559055e01e250f03a53394d69d8e2a94c1e331dfc532f52b04ee5688a7b75f701355ba87a86f994e6d1c013e9fde5829d20a1e12d6ad261c303c37b6128691ca6d89ee0dc981a3151f1c06d0c4ee4f4994e6d4e1f4343fff0cf35443ea95d124e914f60128be89f7ff26e7bf50a8c475596ca704fcdc6a2253e6c6c45b47638d89db3151df3298914c1a22199c88e073a21e2428146a8956a8a6db11f00935fcc98df8d7d1f5574308d1d7ec994e0b82de33d0ccf357e7301bdd3effb055ef2ba4712191d9d07be69f4fdc39d1294f064ea0a1e278eaaa3c49b86145e919b19de55c2283a03a0d530b))))
(br 98
(pk 6 13 0x1c89494cff8de4d07918536f34bee6c94f60541090c36093de4ca708852471a14d17cee99c220af73141bf29f)
(br 190
(pk 9 27 0x2504b0462473d88f65345b7837a2a9fd82f74a1a2ab868b83ede41e4743eec077f4e6e6c80a9b742ebd8d08e1ebbf764c1f11579045391decfac18d87b0d4fc3a43e6c3da1d03a242e4147744b3b5cfe3ecd0aa8dee9a3bf9338f894b62e250bdd8ab1e75c105dfe410d01abb2983a5439db1d85c445367154457f5a674194d1fbca8f4fb548cf6de083c0fba87570b4f0513d0619869057dcd89a8e5329c3376dfa7d3da6c948bf32ab82955d1d84d260d43a4be6f0baecaac1343f0fe76e2911f9ddd51e46f0d931287c447b8da1d085379f722516dd36161dc83f322d5794a6a28098d83f723b501d4a2a1c470e812a7e191b62852d88e4434aae339f11b0aa8cfe5d41406728d955f644b5e87904453fcdef608a8c7b127d5eab7dc7d0352857dc554711e8a43af753356fc7be4430a5e185825ce1a3e87a8f1d86ef99c85cdf4512e091b1b09316dc116355e8daebdeed2208a70decd68dba111edfeaf60b54ea763b88c15f324351576b770d550f1508162904486bb717ba6c94766385cabb5a507976e2be60057b2ad57b78dbdd36ad254fb14543ded1c3e28bf36aab57a612a8799470c7e67185ae7c14bdb153713)
(br 28
(pk 5 12 0x279b4f2991b9f82a867f237443e9f349bd9aca7)
(br 230
(pk 7 18 0x46555fa88b6c75122a3611634a60a35a0a7ca582486f77cca2b123e18a68915c49f7b1f51c22ea9fc90e3ea3517169cf608bdd8e9b6b3fc3a11c8a7b5b007378c9a0f8681af64743fe647e64c4c48d6a21382081c9bf583b2079984f6fde62a7c2ac7795c67f3ddecc54fc3a43bf3094f0da8a7c3370cc5245f329e9e87a531044aa7f4d904078aa15458262bddf3157)
(pk 9 30 0x2886b754608d7b8c2e87845616aaf721803d9cff5785d0f20b8662e437b148031dd436ca1ef61104ca43badb8d351c2389b044f718ee8f687398a54449adb06e4c57f9160b4efd38a23c6ce45370fa1fa86f757d357e113fc7f3155421c2284b7822a3bcc833171c9b3f04e0828f6a68e3df94e626f44311f304aa22b54557d04d111fddc47156c3b11f2ebdc6c4c617ef31dc8a38698ea24861577227b24c4fc4e7c3ad176d5f315e51afde511c79d4571cfdfad2517143ef54d39a3612bf1708bc40d9f11f188cec31dac1b6a98b5a4e4e29158d69bb8d9ef31ac8e0a536708e08f37475511afd3edf90c46fd4f94c221f4d50d451b1ac837edc25fa9bf78688ede23aa88cde9f8576fe62ac299e68e0a1c8ff0b3545aa0753f121e8a7dc57e07704f71b7edb82c64d84a60d8d6295696db57942feeaa9eef69f8536e2ae70f6c66f2a8645566a344b9e8a2a816dc52b84063b93c12f74d8a92e382494fb065b95704a662a389b91d1587d3e262e9542ae0709cc52833149bb0864477254da3da1d90dee1f723436aadb794f61b4fadd29e06466a39ec3e4a734fab5437944fe629b27c6ed87d7b71a7d821a0b83e1d)))))))
(br 94
(br 90
(br 105
(pk 5 11 0x551c8a9dcabec53708cee2e4b31b3c0dcd1ed8a0b)
(pk 9 32 0x4dc7bb90b9bd3ea1b04e6e15586dde09bb0ac7e17403f3c8c56a1a6ef99b4a464d3717c82343a6e7370aed872252e097ecd6b3e6bb0748d82fb59176a4f8dc167b23cd76727b1f08e3cd767b43ecc73fc02d771bdd76fbc3fee805937e98a9b7949f4f2ecbb70ced7e4b64d34f98b8d60dd0cbb7143bc1e36a553b290a8f8477f7b2182c62629a8458ab05f30cb864de361571ac8db1c1b4dc3b290373417bef3fe7cc174b14a28582e099882f4e49835cfaa53432ff8c1723fdd157188a5d0adbb51544982d063605a186d5d098d9ecff5f82f17da86e4d70dab3e1b2369176d2700ec6d8bb2392eeb9af2e43f1791b6a860b2360b86c15e47c3d92d36973fcd7b500bc9a93fdb357c9956554f9fad60fe25d21bb900b5c2ae7f9be36233b9d393326960bc149c37fe97417aa904031b36a2eed802b6c299ed60537a7cd6c9bfc4fc6c410d9dd3718ea1e0833935d69e630bb3c967fb55e536ab74a4e976282866b12e9721ba7cc64b0b92ae35eb85e22a5c0200e79b2ff2082c6de41693cd13543315369e6f085d52bf6a9fdd21b1dc050dbfd740dfe817dc161fed7b85ac0be4d9edb4f49ff7a9c3936b43057cd2e9f25cd3dbb69381db7))
(br 70
(br 98
(pk 7 26 0x63b93429d265d1706bdc433dd19a4e0fc368d55725a7e4d9381b15c323d7547e115d54a6a3afcaa2949c9a8c77609365dc37b92b143b106e8ada77ba5d76f9bb6ad5f918641a8f364327d91edc164fdac086f7239cdcd26293bd3ce3600e37f1ddabc86e0b33dacf8e8aba34fbc8ac87db4f47e9f893c980db19466b868fcc53582efb)
(br 206
(pk 8 23 0x3d9c86fc82cff0c9daaa4ec14d98240a0c552a2acb837bec1eee82cec8d270bb1c2f41f51d4f677bfcde7217af58e46e3794fc040a0d970c6e68c70c82dc33b4d2d819746ced4fe29bf710cb6b040dc9d074328646cb6030f7ef75e76ad3c079dcf73c893bd82112ebfd2e8db140d88c52aa034b82d8e93b4f18a0ea5127f74db68489e4a1b85c7701bfe31d62a0c0eae9ec16973efb7)
(pk 9 25 0xb86c27853dc2f8a4166bc14fa5ce18f9b4f2fbae82c9747b1d7a1b85e9b7631f6807862582ffe1576b97118806a18de76017b08d4e315150cf676206cf639db3e3fd34c9809cb5a590c3b183de55dbff6e0030b74ecd63d8087fc6e0a68aa0b435c2249b61bd766f89aa5e569d36c960bdaa7dff5b88118b89146084c7bddeab41a9d6e2a06f869f058c465742919fdb51e69f7fd2e83752d8c42ae0db1d76e1a6a86191f8d8126f05a6b1fc9b57941ae9bcbf7f15710c92d549f07dec96ff21f84b1d1a9a831127c8a0efe66cf22f13e3f2e3905794ec49fae92c04f2db87fbca441de14abb5ba830ec6dcb74569381d126193b33c761ec77dac1e17db2e55c13825b8ca4e1f18d0c34cf08df21a7760a69e112da30435fd2e034a31a368fddb50cde834d4fd2703ac5)))
(br 30
(pk 9 31 0x3c76c73da8bb6779287d069d3b633e190fb68708747eb85fa748c403dde47066aa0709ad3a26d15d2d9eda1d1f8a53a240b7fbdc2f70c0297189ca68cb68fd19e0803c35067c05b87b500a0d34281981e264a4bdc27e818011ffb2032aa69fd2e83188c8664dc3e4b93538ee182487457434773d9284d1f92fa78f7f301c9c11440bdc8c8ea717aef257b3de1f7fee3babd88ef456bec0efef047d3e753ee36872754e8fdd22914f44d7977b87caaa192a6982f621f0cdc6a24b276284ea3b14a4da1c16fde0d7ea7c311de9d7b2300f0b23f1ca1b154e0c547114658e1fea4f9dc472d89c1e34f4703a19a8a7edc1bc333e456553d855c16e9c8601fc30633ff30b677b539b8339d043db93ac5148e18ca39f3315284c935d9ec4daa9d820596c4dc8a8fb1756fe6291887f4af60cd83c31edfe1a29eec539b21b2e26e295d0b82edc4a8e3957ba4ef5e6d75b9fe6f6089bcd326a7628133ef73de6f793f90ab5c4620aa296dc3115763fff)
(br 232
(pk 0 0 0x0)
(br 206
(pk 8 30 0x2dc3fefc1543777b4e8dd56ec5250bdb41780c8a232a325178c2de742f8ed823277cbae1304542c03d46aa7f8c80cd6e911476e33bf868fc526a82f3a7fb29e03cb61347db26324ac56d05edc77fcc065d72a182c7519e1829ac523b49c55ec0dc12dabac99fef63b5e63203d7085f14b8c82037cc16c735828d3bd92ab4b67285e42e18a9bebf6d148a1dc60b7786282bda3f14919d45f1317f6e975c26b0514b8e69d7060f12988eebb)
(pk 8 33 0xd55dd0b95a56db1cfbd4e8d2ab3dc34d3969e8d82c170d853858ccf983b3e4fb093a182ba40ccf6e1c7a3ec0b099de3b2db06e8a702e36ed9de0d916aa749fe9b97f2e1377785e6d26c6aa5827f7ba35145d778b8abaab4332431266d258933d85e866c44fb8fb5f943e1d1da85dda859bc552e0660ab52ebf63836569ed2ea2afd8ee37177819a9db174f9419989d2778ff6935b69f70c62ea24decd896de4c0eb14628ad4dc66070a36c860d91afdc37482c060a77cfc8fb13724edc1ddfae9edc34b974d9d3db8aac5188c52da9c14cd3145b3d85dd2bf7b11d8c449b2169b2be5cdeef08d75542ddd3780cc57939515c37b054d1147c20d54333798a7f46bf08a5f0409b9dbff6a7780ce5e2af47770c55ec42aaa8f30acd0dc3f77ff))))))
(br 86
(br 222
(br 180
(pk 9 24 0x33d3e7f978e8cfb05cd5b1fe89b22251e328bdd56472de388ceed53ddedde33d13578dd21778a17b1c3375378df6f2e4d3d85dd2b70ccdffb11f0ca29f386ff228ced93fccfe2aa85dd22c74e673fc776b92297779040dade7c77abef61ddc84f20a695424d3cfb388dcdd155fc6f3f936aa167225d7791baf7b8a7f263a488931a7edcf89f46826c48ddbb8744ce67f2fdabe67278434ba688ddd4b2096f1a670b2453e53cf9d155e6f9c968d52e95bb3ec4616afb1c5b7b11bf85c46a33daa42e0b91b62b71febf44f22aa3fd81622720cc242ebb34baf3ee1ecee2a8963ba43ba585c1619d0ca694112a9e292d346755127b8dabe50d28abdb08be13c3e536257937c229a12c79d3f8f72e75115453402ad74b3caa2aff289feb70cd666af0e7cbf74fb8ff3db55d49ab7462a43b430b7d12f8e7b7511482173b)
(br 190
(pk 8 29 0x23c4a45461225116683bbfbb17ef15aab770eedfe269153e0b6f2ddf41556909dd1eef0ed3e3ba3c957af73fad857e67597307ca31dd1ace6bf2244559b4e6f9e6b4f284fe239b0bc1efb8951f6b3e4422a29e422aac8494173bdd1ac14f8531f9d81382540af9c4845364b4fae82bdcfead37ebc3b79097f9e4d9ce4a7f14bcdde29be4b569ca42ea6f1154504e9c025d7d04311e704953790e099dfeb60a9df942dbbc027f88f04771e69cde436e973c88fdd1e16aa11dd386ba5367362d39bc8c529f3c5a2be93e54bbf7119dc3bbbca727cd394cee3e85adc2e5d46727fd91ca2a6f114cf7d2bfd4149de420b7f888eff75d891b4faa3fbddd528454112d78458f7b)
(br 90
(pk 9 28 0xd764c151aaf804a67b9a92dfebb13fa6ce48dc6bb06a2402a2bf3ddffe409f27725f3c7fb1c55f39c55154bdd2e8115d7f9d9b154b5a440a3c3226b6e1bfcae91b06d2ef83f54bdcd66a4b4b92227cebd89e896c9162a8d9de17dc6467955155c8f620ffc8a2c1e77bd8ef2aa21b3ce0a3f350ecff709365cbad61feabee27b3ac147e6b4b9def70beaae409ad20ecf99e0efe5ec225d552ecbb65289d7f8ff79cf230bc7703d9f551eeec3bdd8a349625f76c8aac75da1d3b1fe2206c95f78c7cee28ff1dc21bdcd68d845b36d9143879e4a9eb8dab8aa77124b5c206d1bee1add6c9c33384dd5133ea4253ba9cdef633daaba25ae536c8eeb85c64b37e0d0c488948a113fcde330a823b20bfdda705231ef8c3b2299f34cec721d7b1937b7780de75526c6aab9b21496198e4023bae8664b4be08f460aa93e450cdb2aae294692dc7799741d41)
(br 70
(br 230
(pk 8 29 0x155451e9bdf322da7ce1112a937d665170fdccfaa4b1f42422f6693ed8efba3da7be5058cffaf754af4bd46aae682ca8f7a2133e4f8aaa48cfa7b7f1e44aed708d6f6f14960b8f288b82344d0d544517807b9d9eafa8db5528cf895c2ba4ff8ad52eb798e960bc108a091174e00952ea30bd82fd3b974aa9af797045f2533bc46b5ae9efdcbb2e51006ec28fa961496f04970bcd91a11739ed3e58a6c4824551e7b3fabe5325ae8448dcb8f7ef3aff)
(pk 9 27 0x1ab87a25e6e8fd360b5c24b009f429bb697555c229bd95f1146d35fa9e8fa1ec45ce9a17bb126afa5d934d81e2766827cac4feff3267f4a0ff22f941e7adbc98cdf79566bb6788e8a8b3086bb556789210596eff3f85c0bea5dc79b3c6759720fd9e7f57c55fa70c240f359de8f3a8742f64f9556e605f41687490d1fa364b27a22979d0aafa96e8ad234fbf47f94afd6e4b8ab7b1d9e2704609aaff0ffe1db85e48611ecd12ef547e1412b6c75e88c852d340bf72dd741b4b8931ed1c27b35ef1b5d05adc96ab3a176ff156ac96078f775ee460b5331cce25c974a2b77b9b33c13752944ff41bca459cad389323b3c4ea32171b1cf6ea247fadde5f71fe167bc7fe5c511adc12515ecbf3b2991c1e3fca81d20f33895b02fddfa23f2989edb04ee6788e3df0c482d1f64568fdf36c96f7423b711a1b5d3c522b8dd5aafd128f2582c5b9f6ebdc1e036f7a4c6722a8eb4825ac06dad3d3b91a7b6c8ee24de547ef992c1605b567bef43))
(pk 8 25 0x4aaadc229ef5e297496e6844559b718b62de75547ba956a10dee8d2591448f1866940be68edc9fc3b973c567c117e9755115ee2aa3c70ce1b3fc5449ba5c8a7daa8f7189115bc78ba7608591f8455b4782c54c1f725c26e9350ec73b6ad996e7f8777b9fd2bd824bd04e75574baa3c9609253b897ee08a76f7ba257bbb03676c718a4b6244555259ece7866cc6c836cdd89c8a367743a3dbf8773fe3f11d668264f06741548cbf5b7844f4aa91dc3bd0c14ff63a34d3d120892ecbb260516dfe3d1ae8b8c8d74c75f39f5d88df1492dc6ba46825b6773943a3fc45364a0d9c3c9ce93a14bfd523badb20a865b71b163937b1fd2e330493f75abb86725d9750ff46ae8d5d6ad59cd5caa86d53268cbbe912f149f1ce392919be89af708660b258ef82a7)))))
(br 190
(pk 8 32 0x8fc8ff218f662f28937cc69d7a5b46c15d5b6abc8ae6f9c9f416bd11b3a9c767286e211f1142ade7f391211dbdefde516c943e3b2129550528fa9041f093957c222df97b0ab563c2a9f56c2f0dda71168a0abd9cabd2aa5f515b27d7485cdeaf08842f7363d8947ebf4d3548ac169dfe0eef6bd3def74d3eba9bd1e8fd45312bda7394de355587d36cba82eb2f3ebb23d66e444986eaf23864453cbe826ec3b46f9878a453626faa68a3bb3b3c24e50ddd46fcfb2cd7a5272ab7b85d5e46f633d1484f667974a3fc761b92fa75503756cb92849091aef04489aad8b4e4fb5991c499d5edf35d8f62fc3b7)
(br 214
(pk 9 27 0x1bd663ebd9452929c8dc7e722aa83c470b1e4d4affbf1fef70cb6c70c8f299f6325b1500495edaa3ba3c1f0b41e3370c8ff304a2afcc641482c99fde13eaf5e3842e7b254bf6c8ad1f60ccf5fbc70fe71fa0f1998ea1d1a836477222ae17cc727a058f93d5508724320a1d6082fe430366b3583cba83f8cc1a230426cc1ff20cebc2af6579140b5d2d9cba7dc0d98ed60b37866ff57a6c940212cf2a22abeab5ebdde50e98e83617c07e9e3f7f3410bd4e14e7f9ec1762b46dad23b143afa791143e1e8deb651175e928479b63f33957ac86f637f18ff290a4ee62638ff4d1158e2dd149b928594476deea8f28aaa3dc7eb57ae3199f022dd7ec1b43f31fa54e3bba8a706d1b107cfb593fa1c8ee4555c5ee1ff3d7b3f6510dba41ef0c2ae456f720eb496d8c9c59d28a6c559d5d3380785a88a4d3aabfc9a2f1544b8c1dcd4ea6dbce18a7893a37bfd5ea1bd8fdbd82c19e3a5037ce451546fba67d150c3359be819ce7169c2f7968a67229745c479760a1f833fb47d883e7de5293e6e29f3a26b4f0dee78a939c514d0cf2a7c32c14b8a5a1dc3b335b7)
(br 90
(pk 0 0 0x0)
(br 180
(pk 8 34 0x2683dce010bd7ba73ddec95452ea304f195b8e4baadfbc9ca6bcaea172dab5526f06c21817ee8d155fe69ef47fe391ba199ef646c9dbb9df41e97e94ee8e568f98e622a0c65de10b92f1b5eb29e459fcf791585f1ab9169c1ba24dfd3bc6c477b4e6123dbe8a0f5e85e7c19d986f20acdaa3172ae4862ba0f0f4454f4339f1be3e0a1707cee514a4f838431e347ba5430596c8d3a0f3538edc3)
(br 220
(pk 8 25 0x3d9fbdfe5b237e9dec997abb0a7a82ca70a88aad211e9663ee326a315a3ee39f1bc2f1e486c98461b714729c62294f82dc7fbc15665b4bb1d1f7e055d919bd665b63e088cfae461d22b28af68e0a12a3a98a7caba8623e0837e2722162cd9e0a8f2e715c343f4fdb8ff5b8f6975bf564d665eadb1cb856e8fd5455cd40dbcb6d241048b86dc0f48aeae963f94fe9447748a5ab9ed8f2e7efa28458fcb723c6ccffa17c173d8f8c71f5b91dfe5b646ede74bf2b51897a455c26ddbaa6d66fdfded54be4a970fb1cb68f4f890edcece35be0846d1d751e64a53a3dfa1f059eef69ffdec12ae1cf49f2f5ed6e33)
(pk 9 35 0x14b913b9de0a44f5eff7a7d4e939aabca5c8a3f1f5fab48f6f27d1e1bcd3ed99de3dde9438d86a14315fab7dd821150688547d0fbdf514ed39de8ff1c7f288451f3da6d5a188bb21cf982de517d1d97aef722ff25c229161f06c3d057bd1558aa3d547d1df451e6e45eee285541114f7f184fe3a531c8d559738a9b1ffd4290a189140bc6335d9776e274bd5bbaa86e229d1b8ceaf6229159a877317959fef4d92814ef66a2ae447d312fc52b7eae9fde0f56e3b229bc67235b8a4b60ab311413c89a853de578aaae1b1c368e0353ddac8a0f305a2415e818a2b7b9abd945faaa4d1ae38660f81f290aa3ec1250903ec12217d62a7206883f3f31c95fcc7f79f72214eb1163e41494e4fe12bd7bfef129ef7bf1872af54ef6471dcf43e6b19e8c57e77b04aa3b3baefca9d0057b6431dc3e4af73bd2703a03cd446e33105aed1ffef70dc55bd8ac5e8aa7fbdc15c503a2af5114d566412db1c55c11b8a3ba6d4322b59b1dad2f26a310c4aac705ba7a92d57)))))))
(br 190
(br 54
(pk 9 31 0x6e469718dd47e2ae1afdb47d27c8a76234a53821ba16ad5eabdf367b304a45b7da897b7c12b5de3fd1e4ab636bfaaf217976d2730945b723f29256777865079beeae271485a7250ccd8a5d4547e9b89b94e1988af26168769d2ea2a3f1194bdc06eb3e232379d6c672b660ca3bca29c6e5fc786aeca305089f52e162326e2a47514ed5446338a905d5182c852f3e3e12abca737ab51a23bbc2297ce7fa3da71499df566b72997704423e0bf1b122337ed8a3c98a9fce4757a5c82d501adc8d7a03df369c599d892bdfd5f36a0bb45db73fdee7f4f98adafa6c92918ab68ee537edfa9f18b1b18a3ef62613e80d1eef07ce5354ede402ce42790fe9dee2a4fa096fb42bd5c30a9dc9faf1b277778e58f0b184a2d99fdb4969f1776962ea62a6c8df43fd15fb752af698be42ea39ae72cdd42f8f804db1e316bdbdec07a25fd94e7149b84fbd38cb6a8db148d8ef3e4113e3eff751d47e3c156ef63b67fbdbe80c5c0aedbf6531ee36ad7494e3d8bbd8883ecc9b85e6c4dad3a357afacef288aad74db88e3733a50f96e1be09b505308a94e4749d5a1baa82b75d213bfbb)
(br 192
(pk 7 19 0x825e6aa3b82c6a0d8edb45bfdbda5d35ee12938f6450ee127efddd4f693805180ee80322b6a5dfb209ec661ecef0be9a72a3f675f82c8eebe87ed551b6abdaf831b76cf2a29fe413dbdf6ce52147db91189aa3f0cd7e057b68fc626a8c8203a8dbc928eff774fd0cd3706a072ec26731406bf137af4b90b54af31114c2d7790592bb76d89394921b4398afd6431abe66c5dbb7)
(br 156
(pk 7 34 0x5db354b055a1b85eda23ba85ed3aa55a5d2286e553df453c57223a9bc9c5b72cd07bcb6b9c7b04e5c13a2b5a5b527d921929e7374dc917502a98e4d4ba523f6a71a11cd7698393121d588e0e8918fb25ccf53610456d5e9ef670a2993db904b7fd8d94523e5c660c955f9b58fcd6977822c6f861b554ff018ee9e822fac164f6a4a7bf647308a52776c954e1f)
(pk 9 28 0xde8eb6c9f6ad00d4dc33868c46079c929e687ce2902aece2a3ece4f67d59b1d0ef1daf5aa0bef6117501a5c87ed63d83a8fd6e07bb7b502ecff2f75d349c9ca7098a4ef60a6b1429056d7f60a44b238a48d8263074c570edcda32bb16785f11c7e0ca9cef6d4c74e4d603ca870bf150add92d708d57d1caef7228f757bda8242ff72e8a48b661f23314a7fa06437238a5546d5a77537d9bd85245098358a7f6470b864ef5fd99d9e529fb938dfdb0f91b04629ca986c13ec2a3ec326f795c88f68e4a9714d29f6ece3159966e462f6c461b7ec7b170bebf359de53c7997e6c97a831dd9c544521d539137293942ef65d5b0f9b28d34c26a9376d39258a4af0b7bee42f992c2f00cd099f5188a97722f28a7190cc3e610dd54079b58a4bdbb47ee9208f64569c3e5bea3868cf71e8f323874cd75bb26949f42ebd06e239157a4ddfb21ce198515f4291c52f611518de7d1daa86aa37d69d76da85f876e235d433086f2aa864963ba5dc57e42d7578443728a3a46e1997b736c78f176ab64136bee1fc111adc1b47e9386ee19ec8e609a88ff64b6bbdd8b1b))))
(br 90
(pk 0 0 0x0)
(br 198
(br 70
(br 74
(pk 8 26 0x16dfe9491cb7ed81d69319ee61331c9c4724347a3f46a894ebb2dc45290f9de140792747851ddb94e77b1c06b84228d5eab5b4e6313680ca6365d87d8e2e5b9a4e6a4e1757c07a6c22f2733dfb60216775db790a3edbb6876b30c91dbc07bd87d22aec761f095e8ea03fd5ebdb1c9a02b85276b022b59ec2faf432d69fd3bd07833c6f763adb5b955b4025d6d93a3f9f2dd442ebd7bb141729bca51c6bb517313dbbab23cedc8453d9944c43baeac49394c7d8d98ea3877da5d7f007dd71379540afabb115b985f1dd1afdcf1bd764ab30f9ed8ed631fdd8b43)
(br 194
(pk 7 28 0x3d9fa4d0953af7f449a8eb0476520f76a03df341e06f9123ab57e0c68e381d33f6ff79bc3d88aa7190657eaa29c6ba21941e7b0384aa9fae19f01462a75d7ce4e41e22907e381d4f9ed455176edc93c7e0a70aa2f75bed5520f350d2710229bb)
(br 62
(pk 8 33 0xc86f6eda88a19711571b55d51e7b5101abe71aec1729c52bf14eb77bc8eabeeb74eab70c88abb2f54f90c42e44bb6e1151dfbcb7298f32e848be11d41ff35489eddfd0a051f0913eb570f80d7e17854d72149c53b11ace4f6ce4b54add6d9df3e62975358e1973152f7b1ca70947af4072719eacd53b510f8ec4fbb439bbfc0ebf4fa17b54f6195b87fdd8ab6e0106c62229edc660d13e87c3208a5e726b947ba98d271dc062a96e53749762a98a6e3515dae13d92cc539a7c6bf98a7fd189cb6fb82911689f5b24b0cae9476aac8e0c88b6ee221f708f6faa69cfaf63bcee0ec6dcec77b078cb7ea513dc78ef1ad27128f1ddc5c6ba6f47ee45079aa32f7731c529c0553ed7e629c7ca263fe988297bdb9d768ef76037358b43)
(pk 8 21 0x7bdd07d54068f1dcc52efef1ef747f4b80df764098df20faebc8154c1f72bfc12977b8bc296933f78550f688d120c8531fdc0dedc13b62aa1a5084536e0c99c86dc52aab77fbdd5242d3929cbd8b72a9fc2e796ebfea5b818ff6b1c61b710935a3f15755d9ecc153a191f86e422afde0cf1974a77f8c5c47fbd97fd4060799d5abf358edc6bb3b83276cabb56f048a76e0d92b151c17bb61125399f0bfb74d47170b8c86fc369f9ad1f88ffbc629f7e9cca61f0fd37db5c4772394d56fbc3e553f67d4e9ab72911eb47645129e628536f27))))
(pk 9 30 0x2ab1e86f9a5ce6e9028fa7c8e098314d53bbe885e41019fe976d4fb3af71c2ee941e516f09753bbdc8850e2b5c06415d6d3794e260a1571ff785f6d4a48e288cb6f1c3a050fb3a0f719ccaa0987c64fd14cf91db52288e4db0bba5c8ae8564dfa715430cedc474fbe676287345277b06ec60db87d3e4b4fdf34798c40eb8f643bf65ecd769d9c97359be89841be6fccc217db29e7b49a827e80f6c9cb3b682653741f0cc774f35da19743ee9f70fd7ce6b549ad65dbf36d0cbf56e9c1fbce8ba48a4725edc83d436d4e291db40e8360a0bdbdd814e388a264724efdbb3b03e3293af5eee44dadd8a78cd9135d5d37507976bcbbeece19208fde3f4302774eff41f0741b07ae95d8a4de3b03a7ec9c26bcdb5c9b28ee6e090a70aa1d12b78d6e3e624960f35b9c508a861fbb279b5cb70a263ff88367cc66053438dda51f7c1023aa9398d13d5e6b4b8cd0e91d765dabd5615c560cee8a1cd632be0c83d91f30a479f953ab9cdc0a21c0e8e3855217cc662c9cab4135d85223f7949ca7f91c335ebdcf46d6dd45937d))
(br 132
(pk 8 22 0x19b85d52ff5d3c8b8f696bf15231dc3d89ce37e9e74551ecef155b8941b8818042a85d7abf9d977f98cfead2369ce50dd52bf5bb885c25f469c49fe4b0184c372108b8893159a67055edd5febf0ba69d89aa657c3d55a3c11fe639faa535db5bc6a0d9e1e90bfc8dc1086797b2b5f448ff6f8047bce311ed2c9bc49b76e5f1c233ce3ce92c627b5bc9c7f00df99a3b57c4877171ec255fba6171a18321dcfe728f46293845d55f01a6b8a5c46249d7d5f8b646762a952999f05289dd9559de4a0113c629b0dcf14f69abd6a84c19b72596ec1150884c965bad6c8ef4301a5cfff7)
(br 172
(br 180
(pk 8 25 0x3eeab8acd52bd56b1c46de9f85c1be733bd85e5d120fb743d9d9b391b3aab325feaad03bb40b823780da73d936eb058ebf531c9a4cff01afc16e982f76d39be9ef3ce269ce664f3b1c373681a6d936ff9d38e085c9bbf2fd821e888dba4df40ec19aa019bc739c773fc2e7d9d25f5b33d982704530a13a453dcfc162afe49d33cfda4c22dd3d8fa8c630b1f7c23fc5cb32437146bc571adb2a85e69aa912593a21cce142a1fe641f81d14f29f6ced8aa0dceb89ca6817b529747d5559b553cd367de61784679147d550ba79a6d56147dd6a5fe0a7a4ae33d8ef43)
(pk 8 23 0x14c2669ec9d5d467f87fa992d6d82c7223bae6ecf0181b9d25c240f1ed9e9d46862b5f92c53b6c1661d6ac9be8e639e9d2e37234bd6a855c7fe389722c9b8e086ce7bf14ba9ecdea9722bdbaabeece5b5d8fa456d713d88e6ce55694f3ef308fde1b03c774f4f7089546e46bb70d7afa7f97a529b26f6b89457b0b99c2c0b5fcb99c25760bc12e92f27030a75638ff9a1b8ee4603531d46e115bed55e8fff73dd1b6b8890dfbc8dd42c46555d9bee2bfe188c3705b1d4e744c5b63b69088a8d673988d754d5207479e1ceacdc88abaae20b4a2cdb573722bf1e75ab910dedb4fd2ece0a5d7de530a877233bdb))
(br 202
(pk 8 28 0x2594e37bc8ee0f55accff1520f37e389337c4a6c8b386717dc969755048dc7bed0b08db59a7faa4161e9483de21dbdd8e2a1bba82c948a3eb041645bdde286e2a778c8c11954bdd9f62905ea8c4553fccf0b4680f211147fe7790dc22ed9dcbb08fc51fefcd6aa7fae120f10c00518aaaa98de3725f0b148c6e816191c30946ad4bb55c47705aaafd77c6154657a2af7189def99f4ff1d80f03)
(br 96
(pk 7 27 0x25f97fa85a6c2402a95ebb6f20db697a2a52e184f9d390bb3bdb8d4360a6afc8ce30dc5d12178a95a2b36c6b5e98c3755df9776805191611dd60bcbb69b4698c16116d0092aee31923f7f807d7cf37e216c25b3b50586e17a4e033fcfbee4d97550a848069711416f9a0f6434df501ef73de397e5f802bb9dd57a1792c52aa5b71852f617bb)
(br 232
(pk 8 19 0x123d150a6fc9bc4a1fbaa9b4870897f9ece3ba09286f6a93fcee3db3ea8e451b1c773d914539ef1b5980dc43749c269d1163f07754bd9fe7158e074c4296a9ec48bfdc6cf1dcc2f21635955f98eff0f4d65fb91afdd6646e86469148da580d8911d37dc60752ec71baa83735a87d42e2a8451b88e8abdd67aaf33a8d4d277aabe1e9840e92d2e63a48a36537bdd286f776790a4ef274eea733e3bdc061edc5ebdb)
(br 88
(pk 5 13 0x1ad7c9622aff7de10db58e5dead6a03121b7e933cc6bdc5d01956af24af75546cd)
(pk 9 29 0xefb417de47fe70d92c94636f3e08443be4c9ad6a19b634e4363fc45366357c32a925b8c8c9477286f67d05a9894f5f61739251142269f435c2298eec981d36aec2e4b35bfe364e950e6703f64dac99ac229aa1e78ea1d4c0222a6d99329aeceec74235554c0272192541b26af9ec451dd227906669197bc6298588ac993ca29fe631dc4f31db3435d9ec463baec85cb3d93036d7ee05c8129bddc67b4d9298f9e5c78a23190657ad38ec2f10d70bdd55d4554b4b9ee3ff3a5d7d9224b767950c8a08a8663ab840e9239e75c171df804ca6373a060ee8ccf76486297539298778d64d5f14fdc9d4b0b9222599d6e86031578c6d46b337cde172514b4e7d7b0970788a0db5da5f37c5350c21b39bf36d932433fdc73431a9921b8c770bba1e556a286d9dec2222ab42e29bfc729125b0447e7609ad515a7653c856611d68ec64fe292b445e35d9beaa4d0bf50365b0b9ac52bb114f6cfc70bd4612aac15db8efc533dcb8533bb8c8d8bafc5bce35b792229d0de292d3407dd25c1b5d030a734dace7b4ba444525790ba0d9e6b0b1e8ceaf8a66b7fbda5cc74910ff486532a91dd64c477e364ffbf64d524514fdcbb2af18537b0315f530bd5)))))))))))))
(pk 0 0 0x0))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3.result
