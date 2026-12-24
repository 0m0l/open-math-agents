import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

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

private def cellTable : Nat := 0x4002b200055000fb800854004460021a7b9ed80003c00014f5bd47b1e93def41f079cf8bcd000e73caf2400328f1bc47c9e1800319e077e001730003e800321dc76ceebb4779d980061c0028cebbad000cb800231d474e000fa749d13aae81d873e000cb0007f39ae64002ce001a5000dd8000dc004260020a719c5800819c470ce3b84721c1800759c06fe001b06f9bd392de1ca6ece5b75000be800529b86de000be6d9b58003740016e001906c9b1366d81b46bcdcb5c739ad8003d4003ba001ca6a9a9800711a869e001bc699a58004d9a468cd5b4500060800601a067cd0b3d000f68001799c66e00184669998005d19865e0015a659958004fc00298c9b246519133ac840011e0007f000ff8000a98c62e00188629898007198861cc6b0c639858003318460e001b9000458007cc003e8bfafd000f12fabe1805ecc0af5000c72f2bc1825de000ed000542eaba4001120019f000622e2b81725be001190003a2dab64003b20005a5a9692d6b44002f4b3acc5b9652e6b217658cc7ac46b16180047c001f0afabd000b48005715c56caeab5000678005c40009a002030001380087c0000ca9aa5001102a2a815453caaa9d0001829aa6400064a5a9455949800124000c0a3a8c521458003a14450caba84561412b2a040014e000f24f93d80043c001749da744f13980062c0037e0016e4d9358008740000499a650000d2629840043097a5d0000f8008912c4ac96a5500027252944003b493a4d0006924a9213448c9ba45000998006492047c90a3c4e11d27e8e40022e001af0003d80011c003f60002c459158001291444c8ba24461112328811a43e00093000d18001d90c42c86a14439098005fc0010083a0d000d98003c4004220020c40901206804000860020500014800090fc3ec7e9f43f8f91fe7c4001787b9ec410f520a7a4002c6001ad000f48001c0f03bc789dc3c8ed1e6761083ae0014f0005a800390e839c749cd000bb800264001ec719c4390e11ca700ea37c8d9bc580dd8007040012a00045000f21b26c0da35c6d9ad000418001cc0036a00050348d11a6680d433c6a99d000ce800258cc32c66995000af800240c831e000d4318c580029400392001d1000f3800748c02fc6097c308bd1865e0c42ec6497500043800630b82de001a900100800070b42ce000382c8b1800160b02bc5a95c2d8ad800590ac2ae0009f0004e8001b0a829c5494d000a98006640028451944290a114a500aa27c5c93d000cd8002809c26e000850002b8007f4000784b92d001078000040001849925001161224840044e002162388d11e4640002e00010228898008a08821c4590c250858007a88420c4a90426081800380801fc4c8fc2687d8005240027a001aa1e8790f63c40015c3b8ec1f0758002c400304398e50003180075400042002081b86d0de360701ae001b70002e0d23406a19e00140198650e23240025e000aa188618002b4000d200053000fc8001005c16c2e8b50001f8000540000a0022a158550ae2a400074298a4160518007805013e001df0003209a2604e12c2c894178490be2406011c3188c1d04513a22400186000d810841800434003401f87d0007507a1e0400ee001a7000b60721c4002241b86d0007106a1a4002f20013900037062184001341785c0c82d0661603a0ae0016b000680521440005e00022098258000640001011844090218007b82007e00035000f803a0e01e06e0006a068198001e01805e000a2058158005581404c13825000598002e01003e001cd0003301a0640038405815000b0012044001b40380c038050220202a00c2180437001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40020200500000000000000000000000000000000, 0x20059540a00010000000000000000000000000000) ∧
    ClosedState 279 (0x24200500000040000000000000000000000000, 0x40059440a00000000000000000000000000000000) ∧
    ClosedState 279 (0x24200580000000000000000000000000000000, 0x40059440a00000040000000000000000000000000) :=
⟨(br 105
(br 139
(br 124
(br 113
(pk 6 17 0x17d1da20816b5052e6445c4b8c3688cdcb5462b23974a29e11c8d0e2fa9e331dab229aede981ec1a1f662b23907057482e4f0dae9f78633d613a72c8ea3b68b)
(br 114
(pk 8 32 0xb50f71058899ee63d8387d9b2593ec3ac5e0fb750dfe71b92ce02ffa2a6967ed0f60e8436756a30f5d667238cc496687af5ed3755a8c162bb9c59f5d0e59833b9fa62d55849530f6e77ae75886ac454431d9aac8e70437a6a1625468f5e8ad0f44887f1796590f33d8bc122b4f00e27c3c895cec6bf5461bc190718cf51e0927c149f8b387ba36c790cd5e9f883ad338952562f13ef3d290fe2829baa69c53c1305299d895e8ac8abea3c87f938267d98250519c848b0e4fafd51f1b04a92a98cc075d06d75bdac393e1e88eceab9fa3988506124fe8fbc5a4fb5e2b114fc4a8d437fd1667b9)
(br 92
(pk 0 0 0x0)
(br 110
(br 102
(pk 8 28 0x1362f6619b093e45c78c5d34abd6fb0bac2b564f31db1114d2a6bb0989c3da819d7c5c3dd333cb56998c5587615f16a3978b9f666e6eb56f44376a8d75f748d3054c4dc4feac3ccf2fd1b0e8f1c0a2cd170f61ca5432ae342a5a9cfe2f625aadf8793d852f5a0d787ad253897faa6609641782d2f15543b7ded01c9e5f0beab5ae7ad45ad750e3d11e839369e03d7a662508e59ec95c68d18a7e5f4cc9e039116b093e455af4c414d72a4dad749cf35ce974d6c9f7a09854bd1c65f113a51a159b34c4ad5613ac6d3a7b24fef)
(br 101
(pk 5 18 0x3d5f25a7f940e6a1c12c390f72039b166a5d228be871654f6f4ce9c730da39c2154f)
(br 89
(pk 5 16 0x4f5f625160b54dead933ca8d39f4096e85d2a9b45288fed22b950f)
(br 97
(pk 7 20 0x380a09df6cd1cc5ce6e9e59bd7048d1199064ff6966e0ad89fa1f6279e257b54deb0ad1b605355145605e0d4d1296b4eeff5fa4f87989112d4da348781346b259674d4599e86b64515b919e5fae536882d34dd11159a2ba0df9e04c9e41c3ca5)
(pk 9 31 0xb5b63d137971acd1d16026cf013228689404d05aa13d79cab55d9ba8625716233f6d0cb46029b83753766c48956a099676c0e63743ab23a2b6be74a82d1b18b951437712b54f847af2b16d1789cc96455e887dc5e745aa67e05009d99c88b546e199149f0fd34b6e56248abb224278e8899f678dc04ffa5b2b6ab8207edf3c45dcc16679c6ccbef52d73ce5d512c18825a9c512411edb2bdcf7049f60c9f2fd2b20f5447a697e5e0e8f11993eb8b1325afd1a2e51a306e089fd3ad94d09f885e2c0b715cc45c0527d9f6365af96b7d29a53466252f96afac3b65c81faf4fd165f2bdd118f2d064faf5165f67cfeddf147879875993e41b752f229c9cbc56c5667c6e05f10130bc3e7f6f4834a761cbd25095ae2b4713e8320912e29f456374bc3e4d749892befd5e8b3e9f456b6be825d6c66e9d22df12de31133cbe26e598d149fa7d06ba540b630af2c87b25bd5d604caf4533d1adf433d75ce2685756a1c0134734e4fc3ccf432a15705aaa6f29745d6efb42e87cafa61d1832e9823d31473313ca01bfe0d1d6ded159a6d90da2950f4f)))))
(pk 9 34 0x28bacba2771b51ad9d73f147fe4fcbf584eb2ecfd8145d9ac38dca22cf891cd11b8f9878d8ac7588384b44e4f8bb558c54c5c162b59a7c196d3b4a2d535dba1f8eda32cdff6258dc43f27f4659a79c70e2ef1b192d44e94bf47d9e47a69a582f6d8cb68e2730c18d359a78dc560b8fc8ae8951c49f5e6f56644bddca21b69a6094d3729a835b669ae256344accbed383f332a4cc2cb37696c4c2abb93f6e94d678ac2a8e34536678acba6ee1ca694a005fe85d4187e4951792281cc8927cbeb35f463697891b91ca283eb2ae9e7cb6027e4b44effb8d9a29f4dd2283fc23707e449f5193d1ae22bd90c33f59c182c56e9adaecf2098015c6c2b46156eb7ccf11f6452ba44730cfcbe5fb7a5faed7fcc4b74a2b30029878d8a56c83e9f228bb4615b9cbf592c864ee99e73456e097393e83fc7d6c4a34c1d4667b8d89d176e3afcc3cff8cf14433caa224fcdefd5eaedc6ce921cccd6e93ff22e3a28a29a959543db2a3002adc9f62b50bf3f43d162b3b4baff93fa3039b64d94530e3fef)))))
(br 125
(br 108
(pk 8 29 0x5facdff9d2cfa9ac60bf6e76e19ae7f366698567e4727eb2430ba37ac15e1c2c75acfcb74b763e99d76e62cfb7c46705465195f22b239129f9a66351469d376157f187f2c69ee23cb12e2345137e856e766ae94ebcd0ab74c4b4c826c05b735c6ea39643f278aed94ad42ced72c89635cebf4b746a6afa2a4fa1085ebafab70ccfe1f8d1cd5d16f8bfe9f5be515ceaf4196c7ea693d1a3e4bcdc20b8cf5d5f08ef222af432254d12958f)
(pk 9 30 0xba1e5d432f8ac335cea99eb3e20eeb6960b3f9669f344a90ac48e59fb4b3633d3c94ae25f21e43f4b2b3cbf9a6156eb0bac125db1220ae209a349f12a1d74a2b625851de4dd0551d0c442ef26e5aeadb2e715214c6cc1269b88951a865f7591d860c8519ed447a610d0eb0917896d954498cd55adb43cd56eaec796dc51adf5797cb3a69891222d561289745b6965fe22d53393ec3bda1ed35e63cb77398848b3bb625251a5d6abff7351de936375d894be592d7542a378338859770d46428956d672d70a4bfe43439769279ffb120b2123a78268860abf6d8660b325b54a2375d85d8442d5238dca2ffb089456bb4f2ce3d067f43c8791912b9cc548f366236e21598fc51d9b0e9f4d3534a21fb083074702669b126eb0e670aecc863f08c2b3561b65cf06898ce9f0939e10e76ecd125b08b3a9ab761418ccb9fda6387e386e0496e31eb0a34bef69babb05abd7ad515cd))
(br 87
(pk 0 0 0x0)
(br 118
(pk 9 31 0x168b372f58aceb82a1e275cc3a4dd8804fad0f13ae63316e24bd1cb7fc5cc3f4c451110e70f5189d7315db27d2adedb5c205d0d53115b14a886ee91a6c5ae758f58708b161cd4b3b6e69d68e6cd5b4fe8b8d89c473eb7b49f5b7827f444ec3968676666e1b702fca61cf6e24d117cf417c79aff93ea32dac76e7fc14f6e4bc5c9a5b5538b1398e1fde66b651a8f55b9e4f8b3c66c9b327893fb681ee79336c8cce7e96638d2377c072fad0665ad5a345501d66df2fba2632ae48f46d2af0989496596455436345f4c0636cf7772668a0395693c56a2d532727e7451e8b0a73fdcc2b039adaac26a76da96a55696e7bda23535c6cce5a9e96a566232c1790476cd1b8ae4c1619b3665108f0a749ff2b5a33a7cab8361d467105eaf94268e37b2271598c90da3bbadaa6073ab27c67e526f89279e33aff01d076e7fcb63709a85deeedf305c4bfd57243f24b8b9edf0e71ba876c9245daf1a32d1d4d27d1a8541c7910ff6e277589f5b9e96fb26270e638fef09)
(br 96
(pk 0 0 0x0)
(br 89
(pk 5 22 0xe797c4e4f5b716a9eba7d6772936a0d1e624487ea1cb75310743d162eb9)
(br 164
(pk 3 3 0xa2e8bfe27c9)
(br 114
(pk 9 29 0xe21204dd64f8aaf5415ff35c06db0e426374ca45699b7caf867a214f43c177ae5eaf87a873e987f68ceaf8f08e84cedd1c4249e42073acc65574d6d0c077fd33f25b67c075b2df57bdaeb678cf3398d56d91e50f54c16df01cce8db695e47ab8f3711ccf46bd72ad1224e32f928e5c7892ae1a6253cabc3bfe3123dede5578a561cdd5191aa2638780916ec170bb3d17c605d3ebccf05ee627a8aad0867ec91ae5159149f8fa1c5a3d79e985070487abe4fa270a63f27f15a3569146ea888f7ea8d0fb766012178f64acc0f313749e4221813293d1cb05b66e0bc186e5624908ba0d465d43024860a749ba763fbfffae0fedb68bfebea9af6bac82bfe516759c94190abcc59e0dc33598cf5ded84f42aae4a39bc8cea2af158b8a37d0333d27f6dd31075593deab21b83c041787a0cdd21471665a7481e1a3259e3728a8c765db6e2f7b506430d0d1b68221833b7ff3a48eafc388ec3c79108a5de35e88a127a8e610e31705eac09d90ab67478fef2bd1e318b8b35e6ea33ce1d1d05c2c8e79863d77f13ed8a257a147a34450c16efd930e51744b68f9f8f5cbaf2dd3bcac8f67b9)
(pk 8 26 0x2eabeb50eb9bbdd373c56039e69c53c5f0b10b0ced67c564f5a89dc4cdc394a0b9a3ff672246891dff4f842b4477249e07308b370e425adfac490a3747b62db3b34cdffa7da3067065ac3cc38afcd288dc56f690bac85d97288391d9ddfe5d778fc2682ecf8dc85dae50fc1fc4c42e53d07fed43d0663137bc4b66624cd11138959cb537135050dad96e8b43323b0e8b57bbeecab3d70f5a2273956d17defbb08b3b35cf12a0f1a8c7f8659de82e4d2e7436eb117e9fc7ae8e2ee4b377bdaa68acc4e38f)))))))))
(br 135
(br 224
(br 169
(br 122
(br 67
(pk 7 27 0x5d0cdd448ec9f4fcce0735197439de905888ca0c44855f399d7a204d76a0e5dc165bf3d3fdf3128becde9312bbbd108e70249c51f3e184eba45e139eeb22f679dfc625ec2e8654f0b9ed53fa0da634c47a3cd3ddd5559a3af22a9ed366bb54b465eaf057e0b696e990e4877d61d913fffcf241bdc791622dbbfe0b75a3cd34fd46832ef1)
(pk 9 26 0xf6df0db25730cc39cb374d0745614f5e1155fd6b982c649f555c0523988ad1f3f34bc22becc891545619eb696637ff385611faedd46b9a7ec28f832bdd30586650f9a9d344fdba51134d42253487acb38304bd94a6fe79ee6451ff80a3f85fec0975abd1d7df215fd7c4c1345d2b08ffe456223f8cdc055d1ede70585c651e85216154dd2b80ab366a237389c4926abc5b8b813849f99834d844646d09aa0542c142b1bbd68e0ba15479a90dc382e29c237d05e2c23aa0ccb3afbb16e8ec4aed0aa6b352e98a876a9aeff9b859a22b39091ce8974c76697bff198ffe6f01483a4e45d7913be8638fe4498e79a888a9c5bf883cd0697fe6b909d2455e81ed39efc1115555eabd7ebb03da73fee9353d9744e9b44ff34c51cd87210731da9299af57e22d7f12488aed1142cba50f06079897fdae34c9c0b624f64721073e6d0ac29c707ed1639c797ffce83139757fd33c917ff7d8aa2b03989fa50ade098e2735cc734baf266913f99b5e229efa666bef0e6229fcf7a5925895db4ebf2a8f6e895f73a24cd86c3))
(pk 9 26 0x1247b6ccc284b4b32d7f19ab9cfd4d41accf644363de309bf60141db8124a5990c58bf7b026d4b1b71b05914b7fb11a3089d30dd7bc988b34356809d9a49bf8d4d7dabbd23edfd1315ae779ee6f274ed9e91713807a8cb68ff62b3c17f535e618ae87cac3849f6f2f3b1216bf1c06d08ed747b2eadcdd3f9e71c05738f69eb68604910debdf71e2cc25e701b8f6145b1a4bce6efb5875b1101d52d4cd1ae173efff0d896fa0a6fadc72d7daf2b305d08848b551e4f429759c2870b0bfd9687382f06df47966f6bd2bcc717bf4597baabb112e90f595e34c3fdd61357bbf9affad17b6a3b449d60b1bfa4ebd2cc4a83a268e82ccef39ca6e75a0edc7b436616a78cf9a157cecd587369604f3855aff2214dc745a30cbf59db31c539f5cdf370ddae24b5dff5563a51b360c37339d8f741cffe4d4ff89a5519c539e7795b02440df7d9c92c931d6242a858ceb5d322f554a333abea99))
(br 181
(br 109
(pk 7 21 0x5b10d6c282c239f2e8ed2d69d0ab38f0ae0d8ca8b6fa2dc2a3d064641a791fe48517089ebad8470e84a5314437247ac5db88a110c1d66a15bf01d159644a8b0ed4387055093adaf4b48333f0f7a467b36f88c7857c844553c2baaf60ba5d0d4d33a3f1c7b1ed44dd5dadc6ec793c8a4742b1)
(br 103
(pk 8 26 0x13f066b567415ed433f88adc5be7f3f24dd3b469e58ed6acd870efac5a4611b3e398eb53721f2876449fea849897288a6d76d534c78d9675b8ad891347f4772a8d1e87e4f223badcace2b22a8c12b77b11cc8d3c92b351adcdd5cd7a9782cfe2b5aae845aa745734bacdd350e5d433fa92cd080b96bda5159c7b967e5d129fcd379519502411d69ec25cb3f1196a232561d66128ec4d61d053d822b61bda8f3b49ff2909504eb5ba7b4feba2d50a9b73cd77fd737a4dd9f95d43b5416c38dc4ed2b70d3cd50561c29c7657229af8e1b)
(pk 9 31 0x4d9b316b99d2f67f34cc506eb0ca7d57bcb8f495b8d3ed37546c6f3a1484155eaec9f42addd71e92b4eeeb34b89dbe869b39fa5947aa74bfef6c71ed68ec621995a143de59d2b72d1ef55d69bc3884c6ecb763bac5c9733f0c2e8315b1cc4febb9f87b2d5cf2ded5b9a596b4acc338f0f776ffdefb87b9b5db558dd6b57b4dd494290adf9457250896e34cdd61c550deceb422b23c6df751ae93c4227d20e4227437b47918926e23addffb70ba7e8505ec49ae7aebb92a36aad5cd5e2b43cce23b65d605c9a47e724bd9ed82af44e2a30f463d95987093fadc360dc36840dae988ceb705c9abb3130e1991d9a98787c316f596eb69aefe75ae8ffd18135db7daabd3a4890ba7d2d630da66b661bb9a98b553eb19d1419767e6270e090242b16c390a7d635980e97466a6860b1d7a7ef3a1fd675fa5efdd14670f672a14decd0f0dacfb7c4a8e907aa9f86f1ebb234374a339523d89072f21b89158afb3473f8478e16e3db9ff5d9ed111d68efe87db847857fc1f4ba04d7ac3abc849f418b847179f98941c78ba578abaf129b495b8dcaf2b4fabb3ad1c85efdc2347ecf929)))
(br 187
(br 160
(pk 7 26 0xfb0b849ae97058ad8941808aa879f61aeb71c76c4bff84c44731c6bb21e85de5dae81262cd7b1518de874d692e0455059565a480718b5fdde21576386c2b8ab0c3c162bf7990e91395c5550e9b35d760293336582c0795c5dffb64ba979)
(pk 9 32 0xf609496121058ec422264ae1904df9e63c239ef9f161ba4b9b516c2424505a0c8cfb7b91ce4e38c7f701c488a47bdfc14189c89669071cd77de24b138ebb2e9088ad9f6468f076440806fcf77f77884d70147846ceb641e3bcc3c63ab99a985d3dc3de4f2cec2e50871bec760487bcc788a3b4dafc062c8ba1c12b654a42f54c7f9daa35e9d2e9914d73381e8343444079b83627125f3ca3112b177a58ed85f604375d9eed8ce6f9da5ecf925bd4bfdcdb24b661ea614e0de39ce725f272c3751b1d259a979ae275b159544739e6f5e1f75e7b5d9ba04555bbf2d5495374c76df4bd7a5fe6b86ea57eae0d7572ff5ee9d2f5d94afd96f5150aa05ee14e15f3895a011d83601924532d7f8e43fd492c72ff50fe474c8bc9aee73b123724b2a88c79fdc057e79caf012a335bb34c4030a832ea399eee080bfbbdf911405fc07e380d9081217dcc4f7cd3f953c7b51c17a9bbfd92e4bfb9ef352f4f609924561e13e581bef3dad711c58af2a990cf8ecd7788cb5d2afc655c57048761b28e5cf6f36cc711521da5dee9217ff))
(pk 9 34 0x1ff037af4358903c1b7fd69ff5b39f5eb56162649f6c5768b638664e13ea88e7654dff9705846fcffab82a8ddea4e445492c23f057ad979df63bf25bd2d43a6645e79cf8668784f1ec74bafc168b292b8b8707dd140dbf8b42bd325632dd5e1d9251cdd33aed0ab713ad0ee6633e67c99f9b06639e3248ed36b63312eb56ec6fe5991e85610aa566722f4cd96b56df6c6d2d5367f1c7fd1e457f0f09caf3fe44cb5576bf4dad82f9e278a31ec2bf217b0aa7b308ade905e395f8cf3f91badb3e31fa8449c16f30f09fe57e19a0c87ec7b7942a493c231e542a42fe2e1161cd066ba15f6c4139cf7bff81e89bca871db4b7abed2e999d245ed554dd367d8e2c65cb928f6bed6643fcb3e83a874564d8dc890f6706785a585501d339398f7eb4c4877c08ffb4d42e45844a2dc749eb))))
(br 217
(br 169
(br 171
(pk 7 19 0x9259c306d0a5d2795d188ec96af93ebe96b9df67d7196ac7337dc5c13c811e7097d747e391cd88f61edaf1d1ae2eb747af7aceb3da57066382f03c465a4f599d2434c9e0a1b24c719b641f581b8f3b01e863d918363b3100e3a3c529fb4c8df92768edd2de7555f6f4f5865e7317da79c5a5a83de99a8fd537)
(br 99
(pk 7 27 0x137efd2c6e9b7cf4c9f711dba44bda0bf92e924ed0d765cc0fe1c921ddb7cbb168f16ff61b01bb70fdff50e0bbd036fb2ba1df87672a3ad11e5edba8dfff72d69649eb5fe248f5b91257437b60c73c9baa112aefb72e107ef284e231b431dbdad521b6419191e0d81)
(pk 9 35 0x6bc902715e0c45b9d075c46386c481e277aba65d718b7a648539afed50e0cee6492dffed4735ccf6f9cc1026f5058539be4e64d5ae6170419dce80521e37a7342abda39c437fdc467da79caa6bf9249ed03e2c5794e35d13434769b71b317e9ed13710e769d763bf6a3cc479c3b8245ae87ec37bee06c159a27af6ab31be1b92bdf697b73df9be34e2a8fd715eb29c09fb9bf7e1ced9eb10c07e141d05bd576d2d66a050a7f779cd75cc39d7a8f45b64460df1796606f34085986de77c46575cd857a7059a329e630aa1353c042734b1547ea0eb18739ae1d86ce9958573324df83301d903713366abeddf2baf56976b35e8add3696205010a74190e2cae79ee68be1b1bd4dd5bb0e470ce199d3319f1b9e7fcadeabfcd0538487f461d0e04c190c334204e964379ed8db943f13887c5e0e633d8bca3238dc2eb715b94dd21a10fc4e89219ef9af505a2f26fa53ac335d2c5f6623335ff5343f15add7381033090d8063990c1245eb9b1a66f513ba607374a2306d1cd6602b71ce8f27bcfd87bfb492f68f554aa9ed8f190d9edb9c931649b9efaf4aefbd50046603b09c72187f62319005470fdad5795996db)))
(br 181
(pk 9 32 0x33e43c8d0a118b89f48c6d61c5bc9c72ba5c11e7ed8ae8a7ba4ad50f5d88d6e190f45ef84f118da85023d95041f1cb5451518e564f0203a8b1eecca1faccfea84512e02967ed3f83832441e185390f2daac603ab999f2267d0e1e22d146643ecc232e437ff702bcbd52d010beff9ceb8f0f4c9017b1199fb35fb80af680eb182e02448b0cde959dccf6abb7cbb13566fe5ecb9e63c57495fe3823d67f05ad456bf4be596a35ecc4782b94855d6a9ecc3953da0486d83375ae67f4379d0a7593edcc8647dcbd022be31ee4908337591b7ceb2bcb87b8f63c5c3e7e1179fd0e7eb9b549f27a92dc76c4b7d76878b4450947535465b672db1c88d204037e8053c3f311a63c9fa2d8143f5ba8c8af398825d67591d46b70fcdd8e6f65f886056c8a10eb85239151ee52790db0100bda2e0a7a48bcd750e83be4eb53b227e3316c91287ea32a8335c09cb3e4b2dd299e7d2cdd5cc5b9f11c308bd6afd4380bcefe5fdce0ce2ccfe32b90602f6ea94892cbfd160b5cd43b195cf6c3add73bce37693a67f67fd23f8ad993cf68ab4e8b51917bd225634200c9066ed67cae8e64469458f613be1b)
(br 187
(pk 9 26 0x4665ef0f08f950e269fd9a2b9542774917ed1d23b2a45e249111909ece967ed83b9205131da07af4f62715593544d9f3a42f35cf777bec6e3b35e6cb9beefcbf4dcb8f592df3b446b98179da76e7a66974bd1335cae0794e322c04640f295b615f9ef8eec31b6331d8e1ea33666de407a6c079baaa979114a652b6868dfddc05c10c6c8afb5b151b8262706e15f4cc6d5cf2fe1b941d5d1ef70fd06c5536cb017979c376b941f180f970aa944c37aa95565a4bc94ddfb497a8382cce3b0fd5549bd9295e95c0f45e5ddfad0ed251607b64a55522ef41b65aff12076330d96a8cae150977a1e673112e03f6ef2300e697afe3ec252f8e2b997929250c71cf7f2d95e8ec29c3bcb32daeef066540bc97b1a604ba20cdc8c198ec1264869281d9ba5e44d7779fd06250d8330af2c06fd7a6fb03e5cc751a9086481e86af4555da6c1b4b989aa9553b08466567b5742a7bcb11a1e5203d5503161d8767afed2ff41d4d8b01492d9353d89d4398bdcfe50f8f7fff)
(pk 8 34 0x3ac030f32c3b5ddff0151ad4fa5979d06173671de5f62d9b82f67f2c1dcda389b5ae9f53101f24d38f36e7e1b49fe384d9b1ffc7d924de8f6c4021b272da39a5e3b3d467730ec022e66b971dd77e00befd4924faa4589058cd51b2dd6c7f57f1fd0fbb3d5962d0b05f3f8c7d8892614c52e6708a106d8422640d938d37e0589df009550bad91f3f2b7591df60bbffead53ee7d2e67613b3436f38b5ab8ccb5ebca4aec2e9fb26a111ce0b34bbf43de775b0a87f6827ffbdaa1ce92c925a5e0b5db7d36bf7a7a62d7f6279e153da0cc456b17bac4e6fe34507dc3cc77f023b77bafd5e92531c584d57))))
(br 210
(br 181
(br 113
(pk 4 7 0x47bf4897ead0abfb64217f69109b81bd5)
(br 122
(pk 8 25 0x189458dde92d2fdd36261887a7d0c12375eba71e2281d1131e96115ee94c7442c5b7a855b5aaa682d7e866c70f4589a03a45bb10f11cf98203aaf2be2de99202dce714489eba877b74ce8abc7455e8bd643d76199e51454ce61d75050fce9b12b1ec8a43ff88abedcd2d8d735d96cb828c39faedff5723ceb79157b34cebbb048667bbe34b95eccf390f9fb548acb15e4abdfcf4bfe67758dd3e9e7971db1b12bb2b9fd096e1770e14ef05d68ad55d829d77965b8670f11ef4d32be3d2fed)
(pk 9 29 0x85b2d52d5eb121f8f6db5eb0e3b1a7b6c3a2c2a8a9b473072b8857f216910bd96d3f1f884f61fb0eba8309f9a82d76f695cfea536a855eb90d34b553576576fd986c1993de787804c226da39520e9a154fae75f4d308254e887ea6de9112ef646e20e2b27c3c7b9f4b7aa3e8abecc9fa0fda2ec2b1c78ba16a560a3da394d5d5986f8cf4ea9872527a0c364d75854838f626248fe41fc4a23b2851b89a04c9b41f4451effc31a6f6c393d050fc36eb79b6f3a0c9f2131090af58dbca8da3a5eea946e1a631e370fde7166330bada10491e8e0ba29759c45e1c8e575982485ab4679637b5467f75824d28f5bb7066431a56accf6f95f5168ea3535e741820e84a3ad4574a3496f24972543878b587acc08170967085b60da3e19c16fabdd6835354602d30ae5962536ff8487e60e3b4dd165ac28b5a6bebce02798f0268d0687a9afe3ae0a87b1c7)))
(br 113
(pk 4 5 0x10c3b5238cfff229257)
(br 173
(pk 6 15 0x18e7b9eec4a4f82252cc333ed2420d98ef747c598e7b3fbcebf8b06cc4122ab8be1ffc5ce1afac773dd8dbfe135304c81766d5)
(br 187
(pk 8 28 0x113febff706c0f6399d27fecd536e9b3efb4bb2db2048b457179f645492e836022b3324b125a9988a1e62ef10ffffbb64ecfb317b8598f1e7fc246cad51a94dc5ecb05b3455323f91654b598bdc5ef5478c9ff3da4b64aa0163e7c5b94e7fc8bf6ef7bd782c6d88576fff09e66127feaff7625133a536cf904c5ed764ce3caf32d9f2029d7e766742b2c338eb4f5d8414e122d0b212fe49ede6d80f4b9ff8b31dd25fd79b276794117009f619bb1bae70086c0f57b9e20c95a8bc633e428b49135ff2086c199910c3cff9540dd1833fb0ab39890d42ba6c4a4836f6e39f78cffb1d1612f2ef25)
(pk 8 30 0x13f18f9f0b59665aa7b215faf42ef2fb22c27a4d20b696bfe9db31ebc22af8f31492bf7c8a7f3c9851e79f6bff8e7b2102dbeb5921fec4f3e7cb68f87aec3defaed6de767d0f1b8662af045d3318b2e5caf1557e23d31256b850af3e399cf6f2cd6bd96e98ddaa6f9131f3e6fc3c236c2ab123fefd4ff82ec49966bc9d9eae9a0cc5be03ac207b8bc5505aed25cf3ff7fa59fc08444796e9e643f5b8c5fb3e749fdbee9aed2ec6062c7497f1622674bbad46ba02f3d7af02f9b7dfb8831063b5adff50fdcf6244d534089d6e25d6c0b7d8d9fc7212fe2d46090d88527bacfea6975466242f2ffa498ca9eddebd4589fd5e925)))))
(br 172
(pk 0 0 0x0)
(br 182
(pk 9 24 0x2244978e0ab24882c8e706bf4b917905d68b632b88941889249ccebf5b267e5164957b0a1446832082f1e19242b634361f07d263153731d49360be3a1e99badce732dea6ea3249f5c88dc9c34e3974f68f1bbebadcce168a022343dcf3d94bca661cef05136fc324ab933975f817370ab0d2718437b228541a7d24b5a8ac16bf633fada57415a5fea8fb1155e1bd423c6f263c5847de192a012b2925023679208e49b8b63dd324c3405d9cd9377e4108e9b6708c92f4dcba338124da97add19ebc258e8127b61cba563304441020b7b42494782ded23a5c7bcb0670f1bad45683518f6c4ffaa239a5484357bd8acba838f18767025dd8d3ebda2192853f8badd5aa8ca8f5cf4bd85ce88b3e72dc4ef6a0e94caffae4de6c6d8747a5c375733637963dc32bd1790c2c4983a575ec3c7b49d5f7e212bdd5e863276713c917258e7bcd9088c6469cbfe4ad21aa1c166f5ef04afe98c7ee22734cef050d34c17b881e32236388f36b63b8633a18cbda626e90873aec098f7e79250dc1ba3bce86fb9ae89a14f6dd989ee765d0ec8cc78301217f1edeed3afd84044e32bbd52d9362e7b013ce9d6ef5478f7f5c463b19169b873918d)
(br 181
(pk 9 31 0x1e44fe582434bce289a6fa2b28a2fcb59b19aa86aeb7218782423f2d6e430feb2e63374fdc65fbaf488440e90f21f36b334c440771c9baf21e865a275e974c4f5a28942388ebdf5a1fee2de989cba24bbf05b123de1e7bf5994f7e5faba622204d5f6ed51ff24c7b9c248b889cbf73debc2c9d9da6bb4e89a1b7a256a88aaf5705bf8d2671db1292f3915e764f249d50a771b432bb80ab9c768788a9a274788390afc4a829fc8c87ae727f66eb1593f21f1ee9b1acd873d72288b5e2281d146f7dc57fbae6864d196f6af22af485744a1daf60b039bcc92a3daf416571d856bdaa1b291a4d52a03ab7036b566c63eb95af0eef1d5b9107e7633918330bbf90fc70207e5ce198a94a94e48162efae76ad4757344c41d470d907712499b23c41d5a8ec393e7b62754198a938496b4ac34cfc46c78785b3f435719d66139d6166759da812569b21797d762764bf6a9d8f5de50f290cc5546b535ced2d15b648db)
(pk 8 29 0xb9c9c8c915beb925b12493b0ce3b26cdd8903e19f7764cf9e593dd17933d2de9c631c668784e05143b113ce06bcaf1db1c2c5d8edb30d0645115ecb90cf74da0d6eaf35d83a3d4d625ca04e394bfb7ccb43def767b3fb354341f86c566bb0af40bcb03c597ad7b9e5dc9053e24a61b7cf4933976115b4b29304d3d30f70f2239e548725aac4925aec8a97275a153ced2c0a2c16f4d998e28d69127fe5245505b12d55db2ed8165da6cfbb5c68b3a67663df598c6b7d25dba64e11f794928fe43af2ecb58738789cbb7bb1da59a62cb7e92d91048b6cdbea331bf087a668ac3994c32ddf88abd76d559ab864bf17eb)))))))
(br 143
(br 125
(br 121
(pk 9 24 0x108ba2123a7b070f5eb9d2f58dce58e8f20c86dc5b86eb0b1976e8c2fb4cc6c47e78f5cd5b6472eafaf3bd5bec389a0b5ce8d1f8450d1a1f97d06c44f0ba5e0b696f487a89177ac3faf11c25b67fda63d3a54d07e2e4f92f1e5462252dd3e8323af5cf3a4b53f5350aa36387e23c78c6d9ac3c5fa7254b7476f93c662d953127b7d5e87e698c7bd8dae6e9b4b65380e853cbc8bcec6cede90ed7f925a3a4347127fe28797b1219b97fb4b220fc85ffccc47748947f618afc7470fe34dfa9f917c8ea32893c6eb744cc5e41787b9e27ad2bc2c3d8d0123d45afa4f31534a2bf698be8e0b252df9c30ed33d5b1ba9a2142a1e8e5d793cdf4f398a8ce08dc3d470921e3311dd2899439447f0c5b42cd4696d30961c9e55aa21ffc8504c2edf2d1bb1cc42ca389f9aafabe3352a3f37f565c12a383014ddcf1146bce9daa17158f30e4f9447ad50260268ee2f11e3c19db89ec4622e23f911c7e4d67)
(pk 9 35 0x6387ecd5d68f317fc97b93a44a21b927bac69a3acd0aa311f9e2cf1e39ea3f21b9e2b0bc784a34e3d9cc7c267db0c1de4168f866727b7c3f3facd5eba57b7c39d3305ba60395e4f614282dd301c2e7aeb5f8952e7f7a51667e69a74cc92d1d1baa64642bcadc455ebe81b21553f30c78212af115fe536fd28db4c9f02d73b316c36cd5c5e04d4d519a7b74153f61cddcf90a2e35d9cc43f8130a4f5faa35bdb7fd4d3749f59abc538d123ba4cd8b31d6eaf1167ce9278ac8e3d8318f250c8daa3f8d304c3c230fe5081b24db7599ce959adcb3175d24b3e79af45b54c4e9bb2156cfe5d63b09a71e54d6dc8b612f23f8d2143d233fa3c83a54ed5ce2b08d8e4a8b5f8ce535088a0d6d5b87ec71734ebb5b6e953ff8f24ad54dbfebb0f16971c76135395ce7058766a448f4a2eb27b0711f9e3fb15354618ddbb4b339963f093e4b59863666b073398fcf30be4b66a5bd9d8bcc3ea42c790bd28e4e94287ea69457393eeb1eafa83696855e0b9190c511a6846369fa0d66a99187ea361d6eb6238de3ddfe11b1b759a635d21dac3c8d176ce7d5f))
(br 109
(br 122
(br 166
(pk 9 24 0x8d3a51cc783759757e9c988868d4759bc8ac3327cb6956691f0a269741f66dff234335b4675f96a6dc13af09cbeb927fe7a59e66bf8ff9f4b98e1e248664d73c888e8bea61a79b4fa150667a839a23b5b4dd33a34737b871d6871abd1139cf45eaf26d157bb80e7ff66a5f288fc3b127ad689d96631dcd92fff26c889fc390f49f2438d37d7c7aef2c6673741f58745a0dd23d75abfa13c8cfc3f18ed165fedf3fa35d6cdbbc2549a316777fbc866e363394a31cd26d6368519da67934f1cba418ac78c50142141c3792c8acba37118e99a1f4312ea134ffe34e8e26a6c87e3bfe63c7480a4dad4ba7681e7683c3906214268998b4d1e5d5d85e314b9da749691cb257c91b95f1a2123b4fe922f188bb857cbbc663cf95e92445d198ce496242d32da2a8d5bfc4ecf689765da121f06dd1150a47ad59b34bafffd)
(pk 8 30 0x6681e6ba6c8e0bcbb8a586bb11654be5de48be76155fe2ff4caf5a58bc9c3fabe1ddef7fbd2c73d724b3b57e160cd9e419eb90fa6cd33cbe5a9f6345bbe2f98e7c2fe6a0d8cd75f974b5e4a1e344edf7a4fecfde57ede9772d41b1c17b7ced1db191cfeaf82cfecd8cfd2b8d8e52fd392ff778627cb73f872f50a0bdcf7f489858de971b34c4434cc5066b9cffcdd05b3e3730e3b5f63215cfbb865ff0f05533c169bc243498d0b286ec45b3935d21ff34b22836382f238ee1ada749ddd9634f1e1d9f6fa48dcbb99e4369c17af5251cd969f59f156fb185d4c8316c3c47345677641dce46d34dd338b487e37971b50e225d2b1e42969a63b7914a5d415fc97876160bc455369cc135c627fd7fd4f554d68bee9abd97be7f545161be308fea315f65dd8b6d4dd2bf97))
(br 121
(pk 9 28 0x9fae553058bf5afd5f48a8328ac5e2e8176caae7534470b8fc31172d20a0d7a8573c1b43aa6b1cba276e8b6254262df5fe63974fa63cd063a995323b1578b96bb2854d5fa4bc2b356696b1e1e18d5e974fa5f46b9428563ba44ba17aee36d523a9b0f3824bdb74d1a79d7c441719b7c9757c583fbe8b70a42dfa53364c50a2d472bd7fbfa74b55bf872150d0fd248eb6453749f5f44a7070282f8ece5b0b9753c27de728b357edb2df59d2af5ce4f1089454e9afb359710d35be7616c7ebf49f2f05cc5b21fa12d86cb574854ec74ef8867d1c98b76ec066ce4488bad06bb8531bce3b1f8be1b6f9153eafd278cedd639893487ad4f5cc4ceb69f48e511128a8e643f3573db90f33ad86f3f1119cbaa6b1cb7d72f0a8cf2f748255b339534dbe5d1711d889edd13b556e8d8f)
(br 118
(pk 7 18 0x473d707d87b7566a68cd47312093eb55134c19db88f6efeb3e199d241675ce0b5bc3b748e23e107d34c369056a23e1c622247b7537ce79cd34b82959dba0fd79c388f6f0d21effb3ee9a350d3f27c454d3742543d3ee1e145b209a6b36766adcdd42b0f05215e77f06d1e83)
(pk 9 35 0x468eb9d0d0f16687ad8ec8c8e749e59c0b91d0bbfd0500293d6da675b071d64620e06da33f216d5fe8f9c47a532296cf2f5d0f512d9097c5784612315bcbad6ab77eb341730a39a6854149e9f0572f060e8c3d0983afd27d6a679f43ada6b9d6675bad6dd89d739465d0ad90427ec3d09b87ae859f13b1b3c174fa0a2dd525e0c74cfabf4673bf93c1b7910ffc56dd0c2868444fe0d9a6f2474d0d320c1f546c9e9f4dd5b4d31723268698b93d7e93eb55344d414d141b55e4fe9b7fd9aba114bbfeaf73d9a5d1354d9790d2e5d41889257d5e8b792a17c8c23295b29b7fd1ab6b566a0de57ea9a9793ee44fed99e2b57877ff46afae78fc1d97667f90d95f16273377ce92ef3e43f49641615b6419d2be798d0b9c10dfbb171075b2797fac412fa7ea6a5d05419d6b4bacfa10a92b0a1f873119a66c2f9535176e13e8e10c17c5eb4be1b21d784a5f5bdd9d20974e2e06d76dd20c1b5bf48e9431291416475b8d17e6c879396f081b13a1e15cfbfa74a6f54f32f8f))))
(br 210
(br 163
(pk 8 22 0x23c8f865d176487e542b1327eb9d692f3eadc5d20b8fdc42151da4bdd2e8f7d08fef465faf747adc9e4d07f9a9d615b642b75996a8c8a268664fd7471b5d79d2ed2d13395bada82a8d93e8921e6a12213959024af87e392409c76717ab4aea6bac84ba3b208bbff4daed136392abc82e79d2923b672b8bb135fa434fc7e22424a327fdd81468f580967238823f61c878149e7a75974ce2e136ecb6e51e0499f1da644c1e81c8272921747a7d61d6ea33ae1e04a2aec07acb1c321ece705d253c20a4b39290b1)
(br 160
(pk 7 20 0xffc2bc842af2e0795de59cbfc8be1e43c7393d438ce749dabf41b395da6c85e6d80feb4921ea997fa1439c4392ff80e26a1a2dbeb3ada4f759e90c2fea4321c3caea1dd61ce162109b7d04a4bcb7f1869c310f8607cb0850d65a48771649a306d76eb398644acca863b39e18af9a8ec3b2ab682c39c3b7489a5a03912b36fb2d77d3)
(pk 9 28 0x8bc3d7581e457178775e4fb2485f25f6dc830c897a422f4a78f5cb03eec864e57df833c304a1d2fd3b22f579c6e42f913db1694b762e2f20c31fea327bd2ae1ea5cd319e9a34e7eb70f1a2b7c7066998678b86344ec199521f9d4633db0ed5f2e2eeb99cb2d7e573fc3d7b99f1cb76222e18497a85bb0638f0c870f155132cbfc075f90d5de927cd5bc295f36bb03dff44ccd371d8afe7215056a23905135b8ed9c9f75419db3dc7aba2b8886c474f479ee5d06c7a3b3ca1e8e44baca90aeb63653abc547e238e8c1d1109112529db90583a84a35ab0e68dce1383febffeb4a8f6960b5d90a8fe788fdf51ea9470f09a8543d6d7d1f833437e8270db9ec3bfeed2dde4af4496ef38e9fb35134b7672bf0e2ffb6432abf3ac8a3c1f83667975decad18f1d2bc76599b65886d2c4e4f41df4260f5074e57df8b2aee787aeb2cb2cdc1a6858ed3a089a476721e97ff8d39b81e0cdc90c7ecb2d32c0f14e1be964dc7488afe798245e14e374cd2e7585b2d7e092dbb1c8dc17a3a76a26d95d98fa70f72d8dbe7fd3f2aa1c09971d93c03e1bff36431db2facc686e98b17)))
(br 224
(br 134
(pk 7 24 0x1ff61de92143c9a926bafacb61c92b2498b3a4a38d15c9c3b11b3097196b390c97ff96950256c543643d1affcd84a862763a351cc76d16e858e8f15eb24aece935c6ecb4d89c2c920b3749eb7fa0e91791c0b1a6c5ff428eaed1e2ab68b90c3dc3a1abb06c8ed2cb9f1adbe4675b5d62227df)
(br 104
(pk 8 22 0x8412eb7ae6ea0c63670576422779cdc04ad2c3213d05c948e432150ea301d96bf2bacd8c2c9e49df10db4e513c85ca6e85b9eb35f10bd22283a1ce433d418843ebbfcbeb761d8e2bc79c82e8ea38782eff86fe6bc82a1e438334d9a2ff1b46bc8be9f2d4244ff9c3ba321a349f79de49a1d8dd175da1a6ba1f718e7458760550e1e849cf4f79c8baf39f0a43c8390f272bcaee090c9bff1a603a84d1ac64f2c89543888b8e0a34a9888ba8792df67)
(pk 8 27 0x863741964e093eb50c6c249e0d812aeb64968ebcee79cf3cd7c281246db85a1e43d472e43f0e4282cf41dd1950c9613ca7fdc90a924f71b535cac3b541711b322f18764a027ff8ece3ce0da12168c17c73931ce6d99b4b6ce5078f10ff392867e949ab72488bac1b7b8776e5070b5d90f5f2ed8fcf095cf2694626d795ee7cd9ee9f5eac76fa34cf1ed121faa3347bee0931fc8ab95533959c5b6675888b9165a382bec70f1c9e59ed8ce57f91523cedbe5a47fbb54af8be79b854ce45a24864a43d7c120b3de0c672161f8ed597471744f4482d8150674bd64f8dd02da3eec391c5d853de8c216891cebb5b675a4c3ca693ee47284e3a3c828f5beb657a3b0e1163385c0a0f7ffee71bc72bd4692e36a532ca1a705875b428f3ffaa7fd8722ced3)))
(br 217
(br 163
(pk 8 22 0x16d3d4351d3a56d3d45e8799cc14931a8ed9099b9be3722f4f90f4fab9dd3ca737e8734b37c87953c3b23ad1969e63a1ca9364ddfaba37c166fa2f8643ccfca4314fa720c8677ff1c6e871bb1cc499f5a8150f1e8ecb4673121d2aa0c7fa1e4d8ecb54d4233fb87e81786d332c8f83bf4878aba5ba22399c37e5314f11ce977702c41e545e06e2611dca1a05c911feb9256d1e9722f209da7c0b33a4a26ba0f0f467239506cf3dfa8793c675719e3c4fb1210c61c925)
(pk 9 31 0x2ea5c6988bc262c1b50ea326ed9c122e480feb2e6770c3a79b2e27966c59d2482db2e68eae867b7e44da1dcb83ccd31135a77a9da8518b3db83f30f0c6fcf1d2dcc7fadfddc8857b735c4d758a9053ad749ef543eddf9b286024896d3cdd7e9774796d30743e5cfaf8d7e39ee899bbe114f01c86aba1ebf3b5a92d95e9fff2a35ce89bd4c5165dced05ed2ce08ab0c92e923a922a82f416a8ecff81f361de32e7bf0f5d3df50e31efa79bfd692cc601e9742748930fc6bf06e7ab6ae37f190f8b704706871838dc77d673d9abf7a95619ff492c9a70fc128e6f81e49bf19684815cf0ccec592684a7cb43134aa7ffeb80f5fcd88ee43a292676bc7407b2d1d63287ca72a632f57e768bc8876c6822e6f841eb03cc73d861cefae2a8ff5cdcf74cae2d4f22f3101d438593610b38af0d06d690f6fb1ba4428222d0d15e5dd36735d97ff10e5d0d21ab9d812339e883bef490b2d1e4de3283a7e9a922118f0d9cbfda5a1350750e8ebeb8aa3b5b49e2e21f0c7bd643ce09d175bfe6bb2d249edfbf25))
(pk 9 22 0x3d2ca705b4b43c972aa1d1663a2c0f20b4b8601e630f9e51ef97303c82d2c8e92bf6f8497e77e0abc44b25abb23b55240f058dd13696df5fe591d65cdb198c20813670838592e339076ee2ba3b1e190f7c573b49250170c9cff98e9203efde510dca7d9a8ffc3f721c14e7c4c861ce3fd8ecb57ad38dae88e3072a87929461da394d254212bfebb9711d0e88e55eec71d93ed35ba1bba167ece435def91307e5d3b63a7e5b6e80f268172ef7479259cbde797625ffb4c1eabadcdd6fb2cf7869747a7e879d68489b3924958af80b8312e37c733459eb5982edd1c277263c4c60eaf74a975f3dc8f0f2e90f8f2dd3e15ee87a6c9e26a3d0c9b9711c2cbaf3a26b53d0dd162223b0f5782e6d469f82ee44a8422cdde774d6d3961a9a54ba3974869348289b39bebbd5394bb8d129d816bb6aa6de744c4a4731721a097233e384b1e4326c5fdda612b9e2f8b96afd5e224133b54304ee48be6e54671344a499b658ce451bb2e9))))))
(br 159
(br 103
(br 160
(pk 9 25 0x1dace7bbd1947d6375a3cff86c7bbf2ab30ce979d27b21a0afcaacc075d91d8c73827ea5ed615f95238ac92c9cbbf530ec605463b0f88c17c7cfbd274c01cdaca59c560f5ad0fb56380f7489e1accfe3fb4827da49d0c122b05ad43f9f19c8546e54282f5d85c76436b8364bc4d2c873bda4e64ff8ce3ef49d2bf67c86a39d6d22cde9ed766e8cf0519c4ed7211a70866cc1b0386706d7a8f036d24f1a7096d74da811fc6743d7eeb2e836d60dbac4d72b4b2e8e8a913a8d3fe2c2449a606cc9847b0d81036770c2ca90587f3e21e04acaad169b227f4836e2ae1681de721017105e6b8bb8f2ea3a852179c8ee10fb1d6663858436d67e98160f07b6721979ae236383682214bf2c3d9506c46c72fde9aeffe0af4cba47e5a6c1b43a413a4ece989aaebe1a41b27a382e550f2ea8c5a8f836848e9915b9)
(br 163
(pk 8 26 0x375a863a50cc7ccd4c1fe7c04aa8a734fa8a9faa8769d8274e6c3b7ad18cb078586ee900fff96af4e90581c3b3a4d75bfc92d4382d0c5c4e32cc96ad38e16af46b2276a1d0c4e6b80e74b4eb7f9506e0d87c44b27603facf66083fa73a44ec7435461799624b112df53d85b531f39411655c1f01c0b8634b974c1f748365715dea7633e396666338088f12f5eae255fd638ff0fbceb71342b55105964422b211427483e0f23c367c78245fd03c16bde995c26968a81c0ae58f50584b24e05396767b0f89a07c31feb331c9d3657ff85b47dc4c2cf4a6feadd1e82af484459632c7cd6f63fc54dc1ceeb1d8ff63bfa9b61032f097f15a017587d3367c7a293be9904e91533b078e99519038748fb911ce96b90f3fc2b4651ab8d727bb)
(br 166
(pk 8 23 0x2d1d89c4e86a9e7c733350e397682f19ea07db584373b72d7a4d9da1ccd83f223e0227bf07e2dc6d71365a440e54ce40715b0afe3e8f4e31ae6c726b1f615eac86e1f7492f00e597b7e74adbc41527659c84ee9229eb535e83f7e0eca73fd611dc81003a4f9f5ea13039eb074cfc7d3fa3d71c301304fe03a1f15b0af434fadf80eb4d61bf1bb2186e597113a13374e92dedab4d9222dc39db8e7f52f4332c0fff097a7e030db20bd6d1b9c96568ad858e3b599dacb41)
(br 172
(pk 8 31 0x738e9d4ced6ff3da1d6960e797992cce2b1ea6d43a0e81ce54126927bad8e3264b3381d967186bfa1ce4341e6e97f97735c46b75d86c6c67e99dab41f2b0a9e807ad92990d1ba165ef4cece20fa081c03fc115e9c4274c822335c8776569da7f6f46b079b9c72c2b75b92d4ce3223358ce4ccd72f61cd429cb0b134d715d196b8f0c659665ed2cb4d71eba63acca14cdb72e9ac467211b74337e83e1b0832f65bfa841f00e6446cb35e8fd4563383f553b5b2fe81e2b01fe71d8f61fcb3ad4877d303319978ae8e192f5ba14560de3910ede226664bd6b11b3b646737176aa64b2171cf38738590cac7a4e07e18b666376389c97f159adfee980e6b9d3d5f48d77157)
(pk 9 27 0xd6c233de8ec46522b1ac4d1b99c1fec81b017f4ec0be1e22fcd4ba5db5c4bf6564415dafc072e9ae7faf5849b30a9208ae8e7e5a99a9fc36199ae26a8d6e3a5ecce5d294788ee486d6209eabf45645e3f2211b32a67a3e4d9047f9144d2cacc04860f3b423c36b97f83eeee18618eced1ff53426b6f4c86440fc301110c5e03a84cdc298746609763fc0e574498c6e03a60a6645e0388bfd50d5e9d257f497a0586cc346191f224afaa3d429d5302f07fb61ade66609d20fd03d2fa9a39daa3339040dfa43703c88455c6b81d05e3354d541bd15884ce027a03b0afc9cb73ce0402114347bd20b0c8fba7531d8ddabed2ecd90fcbd642cc379e1d02641d723d8fd84a7ac0ccfe6e3b41d22f5db54410a80dd54b25d7f3960e2b06746ca371e3723d9ced1f109121f3b4d73d5641f4f79d966977e4419b55d3658257e04c82bb2b87ef65dd187fd53df588c2ac2cb79cdd41d104a1cdc4ef387f0c2a44c9611673054874ac82d55759ca0eba62765b0837362793f6352f388db2eb61878c66e2dd56588cc1392b9afe909f86de71143ce97f5693e8f1193f25fd6f64f6103c4bf16a14d26bb092fb52bafd1c5ac28242705659d6691f87a1bc7)))))
(br 99
(br 174
(pk 9 26 0x473e27b8884454297dc0807da71d92ed9f829ef8e190d6beee7ba3a6d8e2347add7e07af4e9abdc5ef6d2e74f025a8aa95a5f8056b1ca4945cc0e6af52b75fa2c660cad4d894dd310fca403ee2d6c989487e6ee3a8c63609b320a1f836ba1571e50048feef69ba2a695193c1b0f84549d209cd2b843cc87d6966a41f06ca566571986f5e14e54e1b89660b0cc240db1c099b9674d0cb5c536f387c1b04910ddd27582de7293361e5ac707e0423ad8f3febb5d3fec482a12d417d1fb8b4522daf0d989745bee097151b0955f036cb01d21fc4ae52a372ea96a5cef5de93122f6facc1f911b3530f9756ec1c42e934b0ccc1c8e64573076e83f31878b4c6daa2016f4f3f4c3f5cc33288aadcba43ee21af9eba5b1a2caf5ed6005eb99f2fb4b72b487eb70d88d8412c745)
(br 66
(pk 9 29 0x14c787e42c22163d693f6dcf3e38a489a6f6c30cbfe63afd687ebd71023d1085887ad6abda636109480ed95b666e9c9740b9fd37025231a99b34caed5174c546cd7fe2163866c2a32bfb4e2f480e326890adad52bb1a8e5eb321c17dcff9efd64f2bd48c4a95f34f77fdd6d22bb1dff1e974166eacc8454e4945550a76b3e4bc94e34d288f57d27e41d9a04e23f0094d69831a575caa36395ca436090d31e26b085d0f71450f9161582882c5fb916074b48a22d0a0ae890531b1ce6916079d25ac7e53dc87fd12e88b42cdb71cb168e3656975caae4590b5536b9cf445cbc94862da320a9fb16833cf8e06f949792990dd7d7b9d226915062ba3989cae89ba3d7b4161f27e6a63bfe6eb35418ff7296b8894f56216dba1109ed9b59845dad2e98a0cd2cb5bb7c3ec74dcbc2a166e8cda31b2502533d0c8f51e1234b907ce566ff8aa9a25422168c66c2c59259ae8f0585ce94d8088f8e5def966ae0daba43e3ee0c8fc8a42025fe74a9ae54744abb63989c83682314d87a8220efae6e27b47ce41b2201eaf318645f2867ac87c4e5521f3df1ce90f56e311a6dfdce404338e0d87f34c70fa66df375c48412526fb4ad375f)
(pk 8 28 0x6385a697ee056657afe132fe1d2eeda079a61683604074fd719b34b8e802660cd2d5183b1d0d5e6998f36638379a81bd50cc1fa87d1c0275b1d1cc7d2c63662a34195c3e16011770a514714a04d6e2f9951a9a720db643ec701c7e31c0c4c01df543084335a2fddb1bd443f78b5f889c905b313d64bb03d5c1f94506749c98db551c42f5dac710db547a43ca23a93dd761bac64da9212baecf7028b18e19559b974e9f989660ffdd37c462851eb598deed321d1a39c75482ffc3c0211b4a28a482de97d76b6fba1ef695cdd00b48a8249e623aecd533d752d94731e0c8234ffc3e451ca8e62d60d8d7aa739a214be097b566b743fdd742a3272ffafcbde202036565e5d11b1c3e196b25)))
(br 91
(br 121
(pk 8 23 0x1c4dd76bf01c4ecd24b38efabaaa364a219b398d0ad1ed57f393f9b37c5d0cf390c17f720accc7e91048ba24372038455d06b99be415f9eb9ef7ad9519b244af53d2c26e5e038dc29cafa5a0eafce95dbb1baf2bf351e78622577a6e70944f4357ad00569baecd2e6c251bb5daa6cabcd7c63d91d7e8ec4abf13b556ff8335427f3a1a9a72d9a35ccc81728e0ed7adfe05a2f3cf0c5bb2832cf0e625224332a01cf4d99259c8ab26a223b1ba1ffc2157977b2a323ef4ab7c2a42e4724a6fa79e9d58b1a58c731999effa412abc7ceaf3dac11e79789c4abfc45e9037bed781c05d7be89c5338050eee6572790c9e9f9baca72f507ed2f794bd25326ab993c4e03d99ee3f516722b530e8d4cdfb9995f)
(br 109
(pk 9 30 0x1a216e17b66c4aff93d7ee9d8c4783107a7422fafd8c9c44dd9eabf3711e7e0656b8dd7c79ff5bde82f9633f96af5e912fd2b6a7d7624797f6d43576411161dff216994de25d2bccf84fb3ff3977faaf2a38d795e2f7e711d133fe762c6441baee7e9162e698512ac46244dd13fe7197b6f42ff169efa2fc5cd32e97f5e1fe513b5691d1fd62f9da3a31e638b2e9890723dd24f7b041c2e653f4182f16417fc17250df186e54161bb12d5ba374adc5c89b05dd3e74733d7630a836a1af17763cf82f6d38df99f399faf44b9caf5f07313f84627d75f078bed338a2f33ea24d81e3baa9e96970d3198f89bebf766965f38cbc2e850c6f1cd73ebddb4fff219aebf1b9d65f4fd77c4bbdf3a4af03d12cfde90d7e5546fc4bf670dae366999f57e30cb0c19378effadf717a1712a7e8e2b231c57f074e3be41224e2c58476c6cfb0e68bd5)
(br 164
(pk 3 4 0x37cf65abd63)
(br 137
(pk 8 24 0x19a5dad0b577be6b99a7f56a2cdc57af3df9cff5c35febe58df5aaf698ce8f0fccb34de0afa5a6bbafdd177a61c39a6f2cb20bd7a2735d8732ff72a1a8b209d297aec4a998a726c62f6869d6821ba5fff227b9eac5ca528f2a23bad163732e0cc5730978dabc25c2e4c73dcd778257df5f429d06275cd36cb3cecb3d9137c4725727ad7a2caf2ba72ecbb47339e7c74fa5dfb8ec468c4745)
(br 117
(pk 8 20 0x2267a5be1be7ea62706e8223ea255d9684af567d8e071500e8baf0cca9ab9beaf13b042514e1059f3372d4b94f6608453d7654ef55ef5b986bd4cfe953575ab9abca9e587629cdf721bc5e104a41ad86abca34d8b495c6d1d7b13f5f45b1dd6ce3df2d5ebd1f87b411d8951e54c6bf3718da6413a51d0bb90be52c2519dddcb80aeb49620e8e9177e5ff1b1d98c4a8b31b2fc8e3b479533e213b371697fdeeceb37635f99af9c556a0cc64a1ff1d3ad9d363bbe960be582ae8af874afd555dd4da599c7e4bebc25faaa0799c5f8bb0ba62d5fa728c97929ae831db6596af18d8bfea37391cb2dd667618bffc3)
(pk 9 29 0x6f7a63554e4d3ba7fab7f97b2f2ec5382fb24bf2c5a8251947ee416103c87fe3121534e42a330562d1c74dfa2a3289467631b252aa87adec33979aeb6a1a573a4516e8474e64b2790d17969c904c109c5b7a4a08e5efb647ba7d8784c7364ccf7cb152088f8caf77c4f711637f418bcaae78730cdaa8dd3ea6d9f07ff9c1ed93a4f3a090c35ccaeeee2108a7f73209691795de7151db8d7a256cd98410ed2ab444e3ee74866df23cbc6e726eb3e9b32c1eb99ffbb2ec53897f1c75e4327dcb20d76423d1646e7607bacebd39859ac387f8e7d7fffb966d10bb9665c3669a2bd227bd8bccb231124f6e9beb17b349e51128cb9f839b915ecbb9bfe41d41113a4d3c31381e3bbaa69989e2cd3e7c63e733e4a3a2a2542a70c0767dbe579799faf3741657945ee1fe590751d4d219d207a1acfbacd76fb887ed393cdd23912d39a35f))))))
(pk 9 24 0x2a690d2f603a448f6223192cfd4324a139e8e2af02b3158b5187c332b8ce5fa84f3ab841f6d19464e08abea809e78304426e707c466c6af12a2c968091cb3222e039ecc4e998ec67d4b3a980b37fe319681ce077fe575d8074decc33668ae890b8cd78672bf3476aa91202836a91dca425722c4570fb5412b9cf442322b161690efa2d074645495ac31a3bd269cdd163b322550e62e2e52eacc460933b64d21feb290ec89946f65186d84abac042ac41eeccddff8328cb7119b837ea35c28d6af5d1744a4706d3e9a4a33262eb29b511d062334ca37b3494bac04ba1ae5e3baf0ae15a085ecce514cd0a470ccc4d36b2cc8506b55d1ed483632cb1f0c83644a66e51cf0747d5e5713bad334582ca6d54386424dd0a714836a1dca9982c4e6e8241ccbacb013498e68d6e57ab880bac0766a0c673cef6ff80ee2855988f2c320f25e5a323e9b28c363af34f6a497bd405c4ae748d7cb5d222aa1b8f87e8082f34332eb89ba422a04d9b95f))))
(br 163
(br 103
(br 108
(pk 8 20 0x9f8ba3807928d2e886d47f89b37478f8861e049288c2a9f518920b8f9af6a2aa3238ff1283664251b83623e30fd25e775a8d2f44c65a40b334ddd6e2bb32e1e69aa83ebd08e2f3f51b0708eb534b1b344a1fcfc7bf393d841b0208729cbd97b2d363d8b9067ee36aa89b42c2eb43cd2c39bacd2944fd088cd26e9041204cc1d3eb72e8d7a31ec3fdecfd1ec2230fa8d4d5d217e8badc8e4fa8c7c1b1507e3c460fb5bac1665d542302cf)
(br 171
(pk 8 26 0x64ec84d71fea365d519d64965cfd9c9e879ec37998e7c9608a37444484dcc424e04c79d67f39e33b9f96b9a8ccb0e87a3f1c60e321b1ca76a375e7c7b4da1f11ec1267a1c0ce7e1ff028f6d4dd59a1e4f1478946843b35d64421733dc4cb87d63d91d1da1c421b5265badea3388141b4793c0743decfe6584924073ddfa339d2f5a0df2c071ce8d25e7b72c0746c30ce7675b93ca5ed199eee01d5cd0567ded653902ba675b39c9e5a8d32048128e04a64919b38ce82238cda813ff3fedd214528e6e4d33ee999f7a9901e073a43311e876b8f88ec399dd6a31fd1522343cf643e700d9da9758eb9f99eba75d0e1f94384812ce0fcf7463a61b2e9edd11824e24d1b0e4f96aa6f52c81f9f0dc3b1f992a43c38a16b79e7eb721e46710d93d8e65991381)
(br 178
(br 66
(pk 9 24 0x3d92f1f5d91c76fe83674dfccfb3ce91d31f658cb330f51b009ae1b07d96c1c547a59f3583dea1665bd88e4a67c3ec6ce1398e6be7d9e47c66b013a5360383b5dd07e9bfa09d0576ff873c3c744a855ec6b0b89c7fa8d8cd24371e0143701c4ee9bffe93a6172f2a89f9287c1b0f64a1f9541f15505460fffce0de87f010f81b4209152a80ee38524c74791e7a30b487eb7224baa335bdbce63885ac7c3d0d8f612349343465e42f699a5310b8e4fd8f1e6b79c9e35848d62542318586c2563991ad8e8f5e9ec559c276381c671e8d7423e34d8e4710bdd18eff4fd8efee3125b1dfde9bf864038e493d2e90485f5c4d15749e90f49d9f0743d0f5a492495e8ee7e04a689612a349afac696104a3dd6fea313430b481c728d2f25f255541d1358e657f82943f0209129ac9e7493e0fe14699edae34e39849a33c7c1fb751a3ee713c7a4286684bfc646eb39c70789ff02533b5d9ae0b79d663ff10ce3a8f1bfc3d5924bfece03a9)
(pk 9 28 0x217acfe0a52a93ebf50a5d1da1382210d93dc5248e74a65eaff79c7f095ce3fc1d319902da436bf44a1de127fdfe4f9839450f37461c4b1eeff7d74bcc1d2417421fbd8f64d00b38f7d65d3da3b3f91c4e02d606ee72a5ce336e21e64fe465eb0ee527b090a15e74908e549f84a61b23fac2a4d2cc129bad743f11966cea419b31d16b23bceb9c9ec346c7146843f190ced60d90763c651c76478cb4d7eb341251dce3e2a79f7a824168d34b9e1561a66c7017664ecf025d6248a7119ac9a6bbda137087add08cec5d11c9aa48f63974d66ebdaf39384ae21b185464e860db3c27119ba040da11ce7bd6106d3301d0746b39e1b0ed740f01758aa6ef4c4eb9c256789aa32a1f0c88dca2386cba8f3dbda1eb7447426b21b890cf47c85213ddce154a9d6071884eb4794b35a204d6e2eb4c5ea4b270abda234726fce4fc05ec47a320ee3817ff169f494e1175ed135d603a9b63c389e3ece33))
(pk 8 29 0x433f27f1a4fa3c9ecd26cff918a5ec9eb747885ac671f8cfedeb0c9ec36758ecfe121180dce097a16b0fc2ef6b9d9a210d81b359345923b34d76332125998d21f1e3e7123d3f50eaa81f777a4fcdd9a2397abb7e9042e92c297bff167877fd9c8fc633a11c44767eb3478f04f6a84259799ef6a461ca24a0413b8b357ebfe514bccf03c4d73c76a4b5bd14b0b3824929c2c909c89d3ae727e018f2a87e02c9b049a79e13c791d25c6e203ef4cf21505557fc7b67e1fb180e253b0d873c3f9b7a82f189f93f1fe3bb02f769b92bd555ff036490ba1e09b53b3a49f321ecff974dd34c74528e43616f58d248455190ffac6733ecf30e7b9f99a76b9c550fe8ce20967e1733d8720aeef40de313f5ce6f25a70664e0cee62e8ec9f1284a154dd1c091fa249fd1b595))))
(br 95
(br 224
(pk 9 27 0x23cabdad51a4f9656e3d96e7b426991dac43ff832bef53e87b59b94dd3eadfac8b5d23c945aad238f91e7b05d09113ebdd19462ac41f059ed46b73f8ebb362358aaeb084823decdc1bbd952bed5ac7b5a41a3b958512cd16966f61f058f4ba8587966025d230249f55404ae87a3dc8e5b328ce28e5489146f63307e1ebd5a9c9fde76166a9109efbc8308f0b95e0d6987947f61448ae17cd372d62c37bd3da0206e0b4d036534e9fb49f374fa7d15070cc7ac396e8e8534d1e43de4743b0d906a4893ebadec83253ad16e52308bdacd1f1555e87cdc8e2a0947b902cb5beef4bc468cc8aab9106648ecd5c4555c819fae78248327ee18f211cb110f328f449dfca4fdcd3f8642f428e574495d3942b2c8cb50da3d8fd1ea3c1788d7a7f42b94554872a447e769)
(br 210
(pk 8 27 0x3701cc5ab826ee444ce2491693258f4b57f57991c81ccf6139a8f21108b56a48edcf42a3fd57a673b2c7a22b991e3b69d7a418fd05e1fa991f9a93f62cc8b43e69678787b695d0f68e6d2094790f10b9b48d25dcd92bd0a747f78f65433974e548a826cc091cb4f9c370ff06df1fe3d328537e3de71eca8e49476b31cc5b89753e811ed844eef1534a3d896e418ce3eb4268c9c59dec7beb3ae151616f13fd183b830fa8dff049a67147b515eb5667b33c7867608cb22eb41a2c39f8ae8378e64737b0b91e64a87be24a51a2ded2c8ed8c4a3d05aec056a44a150657f38a3b316a450b16b)
(br 217
(pk 8 25 0x196d2b53914b399ce0942906690b6dcd2b9d1e0fd7233fb492467e9170a5bbd325ffe73af516091fe448ecf66e10682b412cb3a6744885e6471b44918d27be229f38a5fc1bbda3d42e6a3d8d16e26e9086c744121175fb41b224feba3343fe5ae4b1350ab9d438f4dd7b484ded4332ea3a671f149749f4dc122695d6e7f4790a1b66d980b33b8a3fda54cd47b106e1947830660c6d037160db8c4a77d194766eb1fdd7c419bbda4b5c263ca16f132cf6eb371d14f9c6c1b079c6d744a20c1cc89196345dcc5b131688de83b0d8f51ec3983950dcb30df9c049b87b233e89588c47a828dc8e198aa2d9c3d9bbad0f382699fda5866c6e2a1c8e06ff5b1b41d1f6b)
(pk 8 22 0x22c67a302f89c6877fce7b943ef49bb5b346b44bd446092d7a5ad5ea014e364e7b3d48990ddc4a2c3912a4526b32c8c3c153f91d9a095b95c46326b37c60a26b7b458c85d34aeb671831d1baf3950cfead274d67c47ba1c3dbb2dc3e851ec8c8eb543d1acd7103e2eb427c20b9138b1aba2cdce98a9dba403980e29cd39a45543974a55fea29f3886cd1e190dae7de3d432dfcd374dde7212eb8acc54d27f725b96e173711a2cba25390217b35189aaa8ec8eb57aa35060247a3b41db34fb959a0b8108b482c731e23611577b1))))
(br 167
(pk 9 29 0xa686c84ae174bc7a625d11b1d24c7524503f013285478321b867f73429bca1b22f78645ce923d8853ca45012319a655cf5c7036d67599bde74aed0a6ea188cd68f8d17e90d9a3e8015ed374e942a3cd286c701b7371addfe7192c89b332850cb5b9e5141bacba212363889ef0ca94d49d6d277a290f1190b6e457296e84ba109e8130d8cc5285659758eef3593477a15bfb4af348371e2d71d96b37b4b5190d9d76f9a5b836dd2dfce334c914242241606fbfdfd3252f3955a0ddcf1a38e3b4140987e641e88f3f9215af42659669ba2a8b892771d21a5e65dcd266c213df387aba2e8c992dd3212cbce1f8ec7a69b716e333673cdc03bfacd17218cdcd2f7a96fc43a32574331b41c3d2114d0264323d2d46a838ec071f84d5d07a3f3151f9c50ed65979d163db7bb39ed38dd13432d24c6ab8497765da263c67c8e54da648179da5e6e87a8d8e807a0e8f2e9255e865b7631cb0f5a79b0d702bb69689b35ea8df383fdc43f746a26574979c460d81b6b0b809759ae4197ab890ad47a1e43dfd12d5126e9ac331f)
(br 191
(pk 8 30 0x237785a5704b4fb485d662f723889c81bb72e78346a180402b44a31b317588ad341a340728bd31eb30b9fda1b42bac8446157581327b5665984bace4e5691f8b407ce7b96655488a51015d067db8e14ab829b54bcd20e6222a0923acdee1f8839676e6477b49e96e32b3a30aed38145bb4543992ccf377ac52c40420e6e94566096395ca7ce739a2114e6888f85aba2643ee26243f39c973abb58327468dcf293274a9a2268f2866f3945d6851a5888c073c72e99a3e34f132d060da15e76b0361f77db9eedd183a344ae577add088df734d79c831b326933d168d2ee108925b2cf6948943b0dd4d5e99974dd39712186149babdeee254f6c78b531691358e2352984b1e72b7375662a868a89)
(pk 8 26 0x3d7334a4a0a0db94d2c87ad1283664ba5cdac59937ac6b6786635d0ef3951c61ee506c5a87bdcc8956ff3587ef3866a340282487da2bcb44aa37fda5156e3acfec78673e51d2d7d0cccf3a42e29500af4adc08a50f2cc3f3599129751a1f22855c5a46b42b74495c0fcae11e8bb173dcbe83624db837de57a8d7a233f46aa66575534cc16aa945965751add7d6937405abd461fafa6454c0517d1ba9bf4c40b28eccc1dde9999ec71146b7d0c2e1373062537369a1c0ba93dedfce29eb287038a5d22de870272391fcd)))))
(br 167
(br 99
(br 169
(pk 8 28 0xb4bb0c8ff936db6c9313a5366e04cae25cf9159a1ce05d4c926f99d519f336ff2dfb4dd16f3e121d925a872ff1b9d276b7ce8b4b458fa191e3a6d5c8bad6219b99f0baf3540fead4f12238d7490b34cc462375dcd99f3b6ab12a9fb9aa6b59873bdee6239096e056d0616ed619fb95c7a092dbd20b332439c925533f6d06ef39699b372974c5aa012499598241633eddd537101d5430d8b3f705b88ecae3d5b5b55306ee61ad3603ee5d7b5ca6eafaf2831e9093cc41b1bd7892daa3e29b6ee7fa638570b15429d332dcd4326def)
(br 181
(pk 9 26 0x82dbb581b05b5dee7ae595f40d93487a8b5b1c86124122da85d06ed5a41734bda1f974dd11535062333fee20a86dd8e042d5acdd8fca7a50fc854b79e06d0a1705db28553573acde9135ad8e4a7ba48364163897ccdd350ee782ce97937572d836b31a66db2578f056da0d6626abd1e255216c7ada1e5d534b7caf222e7ea8453619acc54b707417725cdae67c2c1167ce45fdcb62692f5a92c1710e5e6bad251444b1e0bb3ef74781c860117af00756c44896b5b49ef3b658e8f3c86c161f2d84b94f769b726635cb7f7fe8dcf762a6a134d8a2e4ae427b28fbb16e6de404afaa8e39036727f4851ed88f1e5b691d1092d9c80acfc8ed4133ec9643c051e52b32ba5ecbf739e8fd523c39c963a107619057652e5ed1eb9fd52cd5ccfe9a90a8f5d35648866e8f2e8b9e9478b36ecfb54a4afee2eb1f941ce4b89)
(br 189
(pk 6 15 0x15303f0c3e452416d67bb3ee46eef763a90c5aecc87074f711349aea64fd1486c488ef8d6f7af1721fded5)
(br 178
(br 121
(pk 7 19 0x33c8206cedaa3915a0e456383e9cda97df20ffb4579daff2db74eb5b26927dce796e1f90509cbc85c73259968835c36d14957166d2d6da25757a4888b81b63b9edf3742a8e2690fdccf21fa924835fe73ce577496c2e32bb2db3d6e64bb178e7fabd26960fdac300eef90ebcfee590d5c8e37c0ed299c9d20b37)
(pk 9 30 0x24b3214aa482170dd2f223547385a8391cd139f3f5d944365943c4246111708c9a06dc905749744199b73663c8f2159b9e5d41add051d85d0fa981b47fb40db7406c2ca90f174e7d7dcd91290fb6e38105388467d2238de3c336e66a0a0e9eba5d78a405eecf00803beae7b7cedee723d72cbbdf57a1e6e6fbd33305f29c63bdda28e1daee5db3c0217690321b026b9141df2571ae02193d0a807dc97f96ca388cf70b3ddc04ec8ff68e799cd2b882a420c9ef08fea978eebc4780adccf8fcca7e6ebdaa995c136a23b917396e723302696e8b94aec7669486c0fd48a4a8d139e8e42bb5b95cd71d12a15171ae3f3215016e9c825e6d91eb61f95cb2c767c3004033fb626a1eb9d668316da63c46a375b1d6e5777825e514b52dd1e0d87fc276c87a080e6128320d05c761ccbaf2e7bfd15ce5ba5314a240972d5092cb2222adb1987aef5329fcdb54c9eb9dabe9196876a4359325b9e67afa5141e9607ea463db39578a75cec39bfd179cd1f))
(pk 8 29 0x2cdb2921e8b0482dd607e74fbada43425d2789409156cae1574b23ad3a491007dffa9782618dda5afd31728a96f6c3f2eba25988ec9b2231e11233dd8e2a935300b4ae6110fc63fba3c46370fcc423ca836970f12846cd49760b6539a5e58911b4b294bebc08c0bd75badb904619c948959a5feca741d57b7d89458e42c7c2dcefdcc51312904f5434bcdc921f208fc1f8dcaada1ba5ea1cb2c39addda0e86eb9a49d2e472f73a4ae1654d76738934baf6b170655ea4d304837ded5)))))
(br 171
(pk 9 25 0xe51e5e2a9eccf2449677683f4f5694cf1772c82ab64938f7d333e7b6b92f078d6764bd24c99f34feae989c6492f699b64cf35c76e907e4dcbd244e6e25e6e23f3f545a079c79ed9570bbaa7252f73d3325ea9ab84ff829336f52a79f1447f730dcf513996ce7ae9d3374c7f9265e4bf9e283cbc1e1d953b4d725e573725fc56897f3ce43f35da77a95d7e965338ec306e937367c93b276a18360706e19d1d271e91795d833f191823e30553e2f480f5cfd48ed0e9986e5ccaec8eb521f782c71d87e73e70bbfd7d7431d90e699bd2bf4e51f492b43f0eea62ae59eaca704bad53157111ca43f5107c856e5d11fb5438ef3e1b9ca86d719a379255b2e931c3f3965cbc7f7ce920fc7d960fd249a7a9d9e7190f9d2926e49235923af39d6f68f358f733085ee7e3b0fc47727f46e4491d7bd391d03e5e3d8dd33cb022e4bc1357bbd0733ce941)
(br 207
(pk 4 7 0x6aeaeafa4cf11dc9afac3e27)
(br 187
(pk 8 23 0x7bb54bc12850f99ce21b4783dcfd249c3f06c179f76365dd4c038925e82717483728b35d66752a981c76009bb3e0d87e64276b1242cb9954d775a6f29ccf19c4906c66a322455389adc10fc2ac3ca203605d12af38cf091ac1667f580fbdc79050d88c84f4bf4679e99f473a4ce978bbfd66b6548541bb9c06c4d669a6510399151ec73d10b583f023a56b00cfc9fba23dff4a24fd9e3a276a921f460398f81b6982a86cf645714490f1f9511c55d2149e9159a1989a026b63d2983f06c4d518854a3d8eb7b9c6b09b502abc9e9ae1ee58a715058547e3a245e26a4cbc79d9629d44744d76b029e49ec3f83a63e538aecb5df3c3d21e543f5b88cb5670265680449705ac335cde71196bb2b9c1b0371e06d6a3e47b3dc9538d)
(pk 9 26 0x35492d7387b9ee9b2d0e87ea991799e9b491550747a7f4d73a40fd249fa3d8f6a573d0c86ce08327b0f7b55309a3e01d516a041b43ccf2c95c4ed3e90aae77a50778ad3540e182543b7fa3cea40754033311fedb9cf3e2407e21533d2f79c7f9dac4ae66ee551b85bd34972b4e678ff3a46e76b9eb99bbb12039e85415f6b2daa49629673cecb679da5a8f6e72b85788551af739db0f5a5ce0d8d297b8a1e67a14a824375480e9827af395c94e3892715302769ae6781e2543d731d82d9657715cfe9024eb59f4cd70f409c169687b2cae0b5b99168e9adf543a92d3a0e80e1fdbb495a03939246754e2e09b24a1da255dadd6b8ae720ec75cf6abdae7363a60b5a878fe7c5af48b5eb7b06c3ee45e8daa5ec48ed0a38e5c799c3f527b5aace3de41226a143f5bec9a634e388c878ccf5322983a43c4795416556e850201f38123e5cfe9cf832b4195be904bc864666ccccd274a19b0453e75bfc0297c1d2d4d35324ab996073daf49a49e03c3d731ed27012a1a2b4335d9056e3e7a7a5c8b9ce71522f13aec7639ce0f951ceb4cf4db2c5a67c1d74c072b85daceb0b4f4044e64317adfeb99ac3e33e5d3d713b60e83fed398d)))))
(br 125
(pk 9 26 0xe9bb2efdf28626b6594e6b867437e091534ee9e23b33e4aaa658aa998f4cf5e8a5591af8712f3b50da58fa3278afc0e1ba183c2abf3b476e78ddea0397e7d11b9645c76994324964070bba467079ae49d59b2081b3da7b27ed4d93db38560a73cceba33f91fe3e854f43fa66aa9b73cd747d0b87fea1e8d63a30d7f954371ed7b2f43af547d73d7ebcaaa2ad0e7a86ef64ce8776832ce34cfe07bc8257ecbf4b2d45f93e6469b3fa87be475956b18dbd23b2e825963ae66cb3e897f9d1863da781c723d86cac1586cfff83f1ed7315b29e485c763d1b81e31b33f3e26660ff52404dfdf5e981f9d3978dc2fea01e18f4d73d72d9f717a4e32460a5ecf83c97f3c97ba4563b33d68c7324d80df82658eff934321ce865ffd300f376e9cf0cdccbb9028f061d74864cfb3dff83a0cd9a836c750e07813ff339fc8bf648b909ff5cdae24ff75406c9a3f8d)
(br 121
(pk 9 30 0x43d9624a1191a5ad979242e0f74a65909df5996cf0b4c87ef69ba8f46e38f5c9c7b46dcc47c38f665a1a31268d9cb53dbfabf543f18e92f3fc864ed5739dea716af3c7bfae34b9276066543beb43d9a5abd877e48613ff19cd1e987ae19b3bac12cdb179c4f7c6cb98f7ff7a5873a50daacd3d31d9e21a5f9fea1debfd5e99eaac68f2cb7a8dd3be941e38c919efc930d2493a34d724ea9264a63d431dbd40f09fa65cdd602e99ae5533e6c09411092492e989f2d8217ffff899eb42394aff90acebf43f212fd0c1e8fa7581cebcb2e6ae2c8e701fd31cd54f4c7a6c871a4282f2573ad379f8474d9ef886675f4c4e54ee626b8d9d6053cf2b716e965b91c074bd66795bcf047e7a6ee7c4557c9e6158383371c0a1d347f27aeb7215abd873869a3adf1c44a786c6968793ded5fa3bb521e436e1d84dd2d3f0931d83b951e4147e183e39e8170946b4b0dd69089a8e00f17b38a3d9c6bbfe59b3d18a33b51b5a8361fef6273395d9)
(br 117
(pk 9 25 0xfe9ce74bd9f06e7fec9e7f205e7bfead5fb9e6c81e1b3ea07ad674343f73d7ec79b3fb1d39f7a09d8e23bc8b9e7eb0785b0f9e75dfc910f4b474edaa31d6fea2723aa37913adcf3ce773cb73b496726654c9c772f3afd274db37e493aedd1d118ff26c7623c71978e3f3937ff86ce689a2333e390d2fa379b99a5bc877363d5f86cec6c844276c706f2f03ce4fa214e6bb3ee787f9603c67c1eb5cf74e498e3b74d9ae36cfdf8bfdea9e7fc9c1b25e75e6a726b98e2e49bf24be887e0d89e7e0402bf7ad4c3f638a2050cec60ebfcf5fea8d8467a54c4de787b62f16b24878d80ffae72477fe66a7aed12e6e9bced724b9ee903623c97b3ac04439bac0615ce73acec9e0963bc804d779b36709a6bbdac72247a3b09a1b5faf3d28c71d8cda599ac747f967fd3b546c4392ce497b21f3c4e74833f2726b9ddcdc8ebac8e721f83637d58d)
(pk 7 26 0x840e7b33fb57182867d6b327e549facb54e8b39469f9087ef3bd8549243c479fafd3fc471ff593c0adc9f99d74673d28d9e2b39007ac8c7142890a4a8661b141d2419f67349e6e90b8afd3f88ffe416aa91476a04d05279056fe77a48919aa436760fc1542b37b2ebce8f00b3e3b3899e689764adccb8f7a7acc39d14488764e4462e428eb7b431a7fd0507fd78e0979))))))))))
(br 182
(br 63
(br 192
(br 166
(br 124
(pk 8 27 0x97d7de7a1ebe91ccc126eb085553a110ef8acf3a4a91e886955e31529e225c0f59336f97ce8b8acca51a49c5830f887c847ca016b2db1bca0cbf1e314acbec423b197d0662851f3f18ca94bd21f6fa5c466f97ccbcb909f3aa35fd21c513557ee478c549c97bee5f72f98dd5b98af4d6312ae50f45c8251e063180ebef249222b01846acdf6795c72f3e6395ba7ed6e5cd)
(br 108
(pk 9 26 0x8e79e14e87c979824bc7da74741605dd99eb24d2c3a0fba8c63c023a81faea8e074c28f115f8a53afec9cf896d2927fc9c6e817c1494cc579cfc5f622127cea3e2f8f4467acc2609a99e13ecda3e0b29315fdf40fdfc766cf36297d449e6f14a8f05a73358f81319ec1c513346dfb27586d4be90985a814636d79c1354f88150e80db8e0c3c0b1a537466d4793e52792c34aea1f4e215c0ebf84c1631a1d9f21ddf4d29d6f44718b144d4679143dbe0b5b4568d13fa73ac91bc14fe6524f01bec84c4e139163717997ca9af051bc22a74559aa9dc6c7c0589240d1efb193ac19763cf4efb0fa6d7943a2c9e4c1e66329cd284dba72b3d63c7a22c809a3cbf4fc262cba87d1ae2b8284cfedbc0743ef22095c18a4eafb2c87c26ac6092246017dbc82d8a79f338afa3ecd4d708dba83f1e05954b8eaa48e0199d9)
(br 180
(pk 6 15 0xb72ad9478ac6b628d134f363230871a137981316a662cb99fbf113f3df11d8a6382b7d49e6cf)
(br 72
(pk 7 28 0x4260e2315a14da0966a260327c23b713f3a1f15136b110c6823a7f28e8c72748dc6eda219f93d6e4fa7ea144447d3c198f46c2ad1060e46843e9850a0fa8ea26bd019d56fee316b43ae530af546db26b475e56e6887c062b8f08efee7af4c49f7da261f5588cd15b80e0a3111a3c6d)
(br 188
(pk 8 22 0x2af64cf3142822c5ac03ef3a8ac03a90d68f3f11520928bbcd21f1583ed10ac0967e67b5bcd96371419bdfd29ab33e03b7cbe644741fd9d5dff8e1b45241992696c051a577a47af9a13c66f1ea840c4693b1d59e6fb01cae26f93ddcbfde0a7053a922112fef843eee55ccd8eb4c6ab1a57d6403e537ef48c32c741a8d86d1ad887cbd8280c6232a4fe98936d47f31379d56e012b291493e22fb14af20fa83729a2850a799340629abf7)
(br 228
(pk 6 17 0x142b893af4332bb880fe4beb65973c4711afc0267c68ade65f43a212269d36875057f4be1fb78e2fd06465973c7a222cd4d99fde2a23fb82b42f7e511d8eb61f27da86b478f)
(br 104
(pk 5 18 0x3ca358a8e079063ec69d3a29f8a99afebd3199e8dd9316fcc52963ef4b8d7ca03)
(br 54
(pk 6 24 0xb19979297d9be46ef2f91eda2a3fda93d40acd7987e87de49d524fa7e8572bde0d6db23d1)
(br 220
(pk 8 33 0x11ddf8a094151a6f3b1bb6f2466171bf04b36b01884236c9a284f1e7401c20a7d9eff364a538db650996b353aef7900500ecfd1d5d11854d626212363fb8f0a3d6d9fde5b33629a8da6ca7c5410e147f705b8454c75284c9f476ca751aef27a262361b6d4cd63f2847061bc0e9ea31e6dd457fd37e1326d863447236c857caf31e08dde3d42094698edecd1fd145601f700af91e550a2103729afec63a1238eb3a014f79158a527d36b511d13f7046876403e511c476c42f711c2f9c1d5fd06b6853451314a4f8a86d4da11f001dcfcdafc17b7ccb88c204458a6f47e384e8137e3fd9f6d61839aed46d1ad8f0510eca0c6cc5b9e85759ad1e061f44cc55f4b289b95e56d55b8d93e7db15e4f23e8d27db27459b4b5cf4791985fd21f7b7)
(pk 8 28 0x23c6f14f7a380c7a229aa13ef159ae535a3cdf9a134bafcbe0fa6104d9a7dc1b7d8aef415cb8e7d9ad3c30723f25a88cebe70129c18faf4230ae3cea9b2cec91f46ccfa5c47a1cd703d8a9a5415b247f2af4cf0fdb109965e50b9edf5599e58d93c098f5cab69fa2a978ad367547f7f98c45fb2fbcc476f31eac549b63993ef3423c53ef94420601f9cc71f5e90996ec99ed126d6a4252575e965cbee468178c59f480d56272fb7c57e2f3d5c5eb4d94183d8a636f95c1f834796af48ccfb70b2f048d3713))))))))))
(br 151
(pk 9 22 0x6fa1c1ee7bd5be03bed7eaf0a847cf136ecbb11c4c4299119049cc7e2119cad4d925eaf4a1d73cbbaa9da5a9b63bede5adee73dc441275788a93bce48446bf6fe9c0944dcf67cb60cc6e2f6138d7aac032229b6618745262f6f739e645dc94cc3e13b1715f0bec44465acfb0faf5aaf496b655ee40b4351317fa6cf16fc4d23d71aa6e7b59ec6272ab0e7139124fb84f8eaf14b3e5eb254cef234690dc71587c63af84d8db663b118b59068d2c8bfd30ab77026e4df7aea8b2d5bd235ae631941016e4f62667be9afb3e5a3dfbb1d9e493b59f0cad520d7df0b69d775e3da34dd7b824567f54de4d26b579113b2f04a355334b3178aa667f49217911ad925ef8bbb8624e31e29b208b7a65f378c83e07579be163117edb59c4658e9b2fa5e62b6457f0cea832bf76bf97)
(br 169
(pk 8 27 0x2faf27aa6b6f5d3bcca9f2f5b9ef699e54eedea3f90825ba0fe6862f226bbaf249af6c234f19f1ff333ef3450b0098dcaa6899f74393cc56c638e67fcd365dbcebda701a539acb705bdcd6f61be496a26f57bb093c4d55536f6aa6e7993cd9f03c8bbd7aa66a9af9e94daa6e7bd4363603a09795b01bcda7ab326afb67d5fd311713eefc28754fda6254cf66532ff05a6776cf929d8ee9b8a0de91135c9ce7b3eaf01ebe5bbb5599ff313c65df16e223e2ef4bd7db580f6bafd5c119c8f84606579339d8f34976d60a7cc5e79bec4598bdd32b07a31fe403ef01726d9ca8f6b984af92ae635b7b1e957c903cde377cf97fb9e67d12646b95f9a9999f571119fd331adb9f8f0e8feef57bcc8a22e995c06425789b7633cacf5327bf7777)
(br 163
(pk 9 27 0x34ef71055eb189b9e612dd88a573c733f217bbd885efca5aa671e479ef133b1048c027b1ec8c9a311d91d1d2172a1ad39d344cf6db57a3773b429d34960beec3d1875cf33c99911835e73d27d231b04c7336699e1f0898b199f6c99f99aef6b20cbbedcb63d1237b8071e11b916ee446f335dde32f6424cf355ce254cb76b24ccccf42b9eb269728e7a4ac919d38f20ad63872b44a7f544cf67b79a7dc2ef349bc3e85026f69fc65ca7a23dc3a612d7d2323014ae44a14ff9a1a6d63c156b05e419991f167a96464d25a6b44cf7ee3f88f1f8e09d8da4b69edac69c773c3e428b57bcc6bfb49663909266646612ee26573fadbdc6b628342ad46be500919c4538662d1e3fe391e32b419df74fd46b3d89c46875f692759996d138c88d0eb9ebd2267a25bbda1e5a6b82f1bf34338ed3fd249a469c632577179c2ad6be8c1456f909c5bf85d65b879cf678cffb0c8f96fcc73f7dbcc66fddc5a8bbb84dbf92d0f0fd39d3ad1d8e62644c9b97db4c407b4fca8ea1a44dbf7609ad78843e322ae2af7b97)
(pk 9 34 0x57b1d1cea41919449f798f66e3496ab94c484fb2137e100f4c0113fe68e7779b2bef404e74e4231ec7770fc1ad4d936c71ff5c4294eb50de46f2727a489ddd8e1f3ddb926147f3498263ab54cde671d6d43d3ae5311905a1a4223393dad47b9202a1dcf1e90bb75e9bc0761b663bb4580bf31150eef44c656d0abd572bc05bf2e0fbecdd7bb1cfb63c180c8592f25bbf9486fb772d6799bdb20fc1a085b8f60482b78cb6f918eda098d9b6da90634a0135c3441f35a62c745852c924c2aec9c833dbd44ebb729caf56addcd75f8c12dc5727ef6769bcfeb68b6ee429bfd8e2ddedaa7f5b0bd0a8f1ed065e3def93f557e4df57a3c131679e13f2ef3ed3da69379fd39fa8f77a7a4518f359ed5e036fa66971f137fbfb1ec711f2f7b44cb7d943482b48fe512f63ac853968135aa14d71eedaf4ae233cfd5cb245744dca7b24e33587cabb6637f4bb9e16bf1092e4272b416426828e8ec9739d5164b5ddcbf57349a72b8acc51d5b50d3d53e0344dbc476af2854e7d037b1d3f51388caf25e70f1)))))
(br 160
(br 108
(br 165
(pk 7 25 0xc5e77b5e909fc36a8734c8ef23db4801f4d267689a9fc7c76cd9d33161a9759eb53907be0f85809061f49c6292b17d8a034dba89d0307f1945e407ccf269fd83e7d8a5634327cf495bbd4616df0ccbe02036f)
(br 93
(pk 6 17 0x8ecfc8e0de72753e9cdde436fa9348239737bcc0813b4ef9157efb8793a977b1bef6c2452747c9e1b57e69beca50a5208028a49e235b27e8c9d5b2ce5c93f3b537c931f8f)
(pk 9 27 0x6297ceaa9de767c4efb27bcc4d5be930143c835226d7b04f8ac90c81bd5029278d96403765279b7caefb7107f19c619d45d4605f4e930634ef65adda0cbcc0a462f4eafb1070e79f94801482183a3916d4475aa49da3e5f68d7e2327c741738d93ec497ff5a6a7b2487cd37da75a6b0689aa713eea439a8d1d00288cca660523aea392dfd415769d6b83e879494a21e5394e8e87ceab527c79f6327b430fd1f67981d17477f403c5c7c24b3594a3c99b20c9d170a9245d1d7d7194d1efb24cdbfa4cc7c4da60eeaa31d4497fd6b97a8e97de66bbd90f05e749f14a4f51ba2494be0c5f4eb1d6fa5e9b27cf4427e1e299dcd05d0a39eb131d49b48ca34da0836a7e83b523637747af5adbef3055bd1f0144c9e423292358c87dbbdaa8cea2310f9fa1a26083c6a4d7f94e329b5c87f1b1bd09bcca43e42752d465d686ddc54469f0eb06f63775dcd28478791b0c85be75a363f8ddd093a527b34cd2326f7da0d1d49ca72794a3d87d04fb9b0c47ca45203a8e750acd98b246247c60ffd8fe475d49b48c4726d6b0248ef6759861e645c6f2790f27f9bec87993edac067d0b)))
(br 124
(pk 6 22 0x174777904b5dfe5f021f29419ae4fc3acffbc9fa127c3e4667884dd2b134d6159a5e4eb1e118188e1f3a2d11d4b5df7a0aa91e6a7c80ccf3597e8c2b3a2927e54d68f13b1)
(br 118
(pk 8 26 0x232f9bcd686ab51a3d2f0b324858a5b87bed1e4e46f93134e560f5a215a1ef0b3decf0c94a69efc216b82dba21bbd2fa70bc7617d474790c2bbc0546c16b40149b15562b797a4bedf71b5b11bbdcaa30bd7d2ca5e75b68275c50d66845281059d3c29fd9f98390c7eb66d8651d8f47729f7e4cf34ee26788eb6eb7572c93108df7805e51eef9f7d524d6b69153ab346909fdf6df5f516028f729f7e497f78fecf313d07586436ceb02df0f94a3cc4977f7796d561f2cacccfc52b17016dd4105a24e1f9a9fc555fdb6fbacbe1f1befa3fc582ec432bf020ffd8693798ff5aea347202bbc822376a1d5f687bac33518d7328e3b77806fd1e6387)
(pk 9 36 0x77a3865eabf711393cc43e450c5471f2b77a347119435da3a8e6789cc53b8c5a272799e62b6be23f990502c67efdbf6d2d7799e5eb11ff4ea9d1ca22751b6f7908eefd91ba6275791f830f69947c3c788efebe866e98f4a2eb228ab644e6e98bcc78ac9ef388f0f778670e83296379811fc2b43dd62a5f3052ee958a8e517943011393ddec3fd8bd4bb0edf637993ea4c1da215920fa10aa7e9dab0a509babd2d7da4bda9b30727da74e9d4640cefa309e6f01c7bcefb07d795b3ab356a7f495190f2800f1dd3b7d3f05ebb3befde72da3a29ef31794ea7f330b36dd13086fb6efd398bca75f5d3f6ba38d13b07a9d07d59db60c3b5fa1134ef378756fbf62b64ac0bcfae56b45a3e0185532003ba994eacedb7d0655a7bcc06305bcc5e49cb5cda23a1920060a8375266b4594e4a1169085e77908e73bd636216e80566ef0498b951e329a751cb69e88de337e20dfd24c47c1e8f7dd858022b208591da71823d07ccfdfa5cae3d2095c7486f292ca33b3745dc3d17f0927d1e91de4be2702cfe92da715a117d3cf6a182e8e19d585f03de3781fd91905018cbc948a8f52f69df643ca405f62a7f476b))))
(br 164
(br 151
(pk 8 28 0xb54f80d893fc41ff57a445f5d066b90456df1066c0b8d26d9ebf7210725de2a03159ed893428e0e4967dc8d3d1cb9f760faee5c0fb12356dc83e82cfbbc06595dd54a3e52751f4547a6f67d6d0f01a8d557f49e2b779d6142f77cdebf72f25977b9b47a4130c2ad21ef68f49e527f428e65cc88e73e74624ec2636f33e7a237c692eb4bb15f90f4d74cc3e85762f37de91123ade03744c65a9732464d88c0622effb17ec267818f51a9d2380377cbc0362c667b793de41638bf8c48a5d8dbe395bcf8c6aa03526ffd985ac5b0300d88f8bd9d42bc8f4451a5aa36412303f8cc83e87bcb3ec23d2790fb6ab139fdde562df78f)
(pk 8 22 0x3f858ec567b358cfa388c53567b1d82c2b4ec3cf5736c0fc7873b7847947f47f4c979bf7c97e11ee5ccfaacdf1317f6d0f38bfb35e456e501009900b3cd64780ee6d49138adcafaede5e9bdc83e196f55a090a6f25e0fdd696c67c78b5ddc27322d7b118f6c476e55db340d1fbe27278e7a6ab16bd8cd75031efce6b83f240bc9f9b00e1431030271a30bd7f9d518ace4f31e67c569b7b2d1d7da6ea93139379680f100c1f932a50fcf149efa63d048bbf91d926cf23de54716cdc200ee135fddca63bbf304756726b73cab2dd548b3ec2bb7bbacc6de05b3e92e9aafcccd37991893ddee999e071a479691abb2c8f4ce859180d2e6bfb))
(br 176
(pk 9 27 0x5b45697479bcd6233d80767d08b2f2df355aede46f0b0af1c7a678aaef1dae985e63df85581d0250e436d4fec569dc8b59e268ac6fbf5d84ed7df06f2715f33057ec508c8e85c3018e48bd45abecbc712d97aec2bc501bd8c57c115f15d6847ccb5173d33c00bdd029692fd3a133891adabb05efde8df74eec84ed0601c15e2910a65d699ee985b849f5ad7c6788856b4aa74c84558e943b7ef4762d79858177e17f7c7a635a0b1717eec7c69158f833104915052dad6f20aad1f158d262a4b7b620e3da7791e8ac4d11b00dbce90d5f91ed1e50c61a6f8187da76e8b6f4bf0cacdd8b48cc534c569b729693ef69a464c501df790ac8c7a282f79df4637d697c89e4cf1e8ad4063f94a1e69eb976c1c2ba9ddeb6150b43cf30181149198ad22fadccb925c39d0dde220e759558aa1e81a74048f19e06be395ae510562d63932f61fe0dd6b65262911fc6d15906c483a363fc15e5df8fb210c46e98893e68944556a2b13a1378142b954601ef2ff14e411e30310d231f2a66f5f1d84f0b6bfb)
(br 184
(br 166
(br 118
(pk 9 31 0x97e6d97f82f24267a3a2c2feddb4cfb29963634d1b24a90fbbfc46c11e5e29d16b53787d6d594d25cba7779a76888e6794a3deeef313ddd4fb126af38f524fb490b1fd7cfbeb16dc6da3f45261e79cd1f3029298228e50f6d2fb7c79c0a3fec479725f9f2dbdfe2367bd1b0bc2113ada3a8596bcec204d66f2dc7dee5ff7b948d8f08a925eb6da9256f46d2531a52da22078d116a1b33fb6a4bfb8a59e69cfe1ffb1a3df40a1693afc0773c168740b92df0f8171a8b84c3ca3cbc673c95b4637d5fbec6fefe738028e00534c936ae50f925a23696cdf13959ea5b6d5111cd65f1fc5bcd2d47b0db945de5bfd8d36a7dcfc43ed7bbc810d28f9a83f91475223c58847c5b49fcd25804239edb7924a6fe736df9bfeee739fd6f497782cc96d4780e1c437902b6b9ce0b43a5a8d54e8f1e83f53f6cdb3c8d1420966a52beb9cef7925b6f34ef7479911de59e5b2da61929d7d8175bdc1267a2cdf6f56790899aa35d5e40a158700fbbec2102520787d16fe21ef2ca3dcb1d)
(br 75
(pk 5 9 0x6b62028f23f4e10f79911dedf62b3dc631e7b21b7)
(pk 9 25 0x8479c57ee5b2dd5bd824d25b62bf7da388ed102feff189a29f8256d9a88ed2778acc4c1d7e54753145a7c8d8c67411b1edf4bc56feb65113a8db0eab476dade21850f96d6b3dcd1e518d259a7b471edd462f7f2bcafd161f5b4ea14c87f52024d2d40c11e2b559a50bee92c12b603a3a74de00ec7bddcafb4923f355fc747ba1678a62cf70a51cfef78f7282f4fae780e3df39d257e6f33ca87cd60308bc2af42bcee5793fbee8ed90ab256c3e644dd38df058a9901ef5b0da86bf616c98e3c166b97a8da0ae24bfc91e6bc391e33163ddac4589247c06358064b3c8f10a488bee148f0262c380da20ca4b058ea05ec576e19fc689710fa265b7d4f59205b3d2e37d26c63e0fb780cd6493233f0e192923f94693a50f253e3d89d890f61d5ec28e9d7df3538df8711f2b43ddef74fa52324f2283ecf38df9e69dc38cf6b19e064765cb699ea254af6149188fadc84c1c9f778dfee7bf99ecf3524f0ae5c6f3233d269f51a1f035fdf42152867994d78fecf5f9e644a2b74ea359a6b18db378c89f29f2312a7e60657b8cb89e4708feaa4d67b25f1d7be31ad5e6f8592f60ebf5ba7eef3a93fec0b9)))
(br 96
(br 108
(pk 7 20 0x10f6cada7e4ebd6d71b03379ac00a31a7d6dec67f824fb3c4f8fb3e273f9bcd632b6541f3d9d58393a4f94a6fabe183db3cad196df65633fdc15e28d7954e236be8ad0e3cdf97316aa62b3e866f26655c5be8d010b)
(pk 9 27 0x3bc6b8684d1372864022703e5e898e989dbf2f37dae5c473d23cac496b205eaf86a35a7a89dbe5f5b52e8980cd6bfe231d0b3c1f479bc2c4bcc87c169d55aa7793cdb159accf5180f14e53b0b5def75fdb5e55603195b4302dde22f2fb43031a478dfee6b019a21f6cb8db106f8f5a8d2fa752e1d5bcc131431166a748556d38126ff879578a31dbdfc9e01d0fd279bc1200ead97a668b17cedd3629931c776c17f1c762af2ab45a134b8b176471978c8ec0c612d33c453af2b68e2dd93fb591e47bfb649e6b617da74063f99311f86886022941797755a8cab0fe3ad15897db6f33cddd8a62aac9eb69337a2d1a3d158082fbc76e26b0b38e6942bac1235902b149ebe8a87c8807ec01978ec0c47358ab10a531137de48126f34b149ef6aaaab2147457bb950de59a60e8527d3a07d7dac8f6880d8711ed86b4bc1604de60e850fbde4c144713ccf1eb4ee53aa1e4754eb6443eeb7919fde77858adee5aa37b))
(pk 9 30 0x2b927f85c7293063c857f0b33e8ac7c2dbfcb6646ffb2dd4e63270adf69e5bf222c2fef4731de57efbab025df4613afd886d0c6160a030fe32a3626db0da4f61c0662fb6b31dde920431d468e1692976fb9ee36efb6a74b5e5017db7d867bcea62a36f328e487c3185527adb4540684c71057f3044ea55623e14aca3f21b546c65ca42a15b404c7dc5787d0eaade62a914be6f27dde8d4ebcb951c4efb5182c04b4066b5b7eb9c9256d07efdf6a3642e36f70dfb6bed1a38c7966c40a5c536d1c8d6291b164c40c8d32415ac5b5ee8e3b49752493f9a0854bdd8adb4611b8985746c79859f7d31101c4ecf982623041ee24f316fd2e02f14030f7c65c91a6f4792674654662a36b35fadafb7788da278e11dbec796d447688c40faca2f1c865416bf7d93dde7963994b9be2b639ae3e15bb9ea5b92a36f761c63b441bfd2697167d1d118f7b9ee64b233f7d0c0cc2db5e880149e9fa0a8b13455df244763cd7f68e17926d40672098435660e269e68caf693a9b254066b7b8cb9546d3a2731397b)))
(br 180
(br 151
(pk 7 22 0x17a0b31ec42f0197a19cf97c061ce8d728649c496bd8fef34f4651b58063e194dfdd3cbcddd1e3d14fc39d465a8738a71bd814d64f65380d884ed717dd303c7c920fac9aea30a7bd2dc54d38f9815ae6eebd31f94da434695aaae41f39f1a7f1fc0cf2d6e5fb15efb430bc077a8739882cf23e07d65c89a05ba2272315e86e44ee7aad6c0667a4d5546f99ea0bdf33edfbf)
(br 163
(pk 8 26 0x67effbb3f02a2661f36683e8ae51c953da8cc0a0635c3cf71ed9fde019acde97624f1c83f816d9f67a0fb02919814c88e77c68f71303d0c7b1d3ec5b9931479ea89fbe0543dbe765b2719e33c771e35fda744ea3119343b0127b94473242271e8dff68b13dde461f23d1a7b27b58bd3bb61368fda2d80db865ca3ca9f99538647855ee8f163954c7c8f226e5ac32f544c85a613f7da300a2c8b8f599a4879cb587d88936e1f5189de6f77b978179d33b6f89c39da751bcc3f55)
(br 166
(pk 8 30 0x16eab0b1ca4b0f8d7f603afcfebcf6433fd019af1807846b698078fabd22709806cf33e17a5d331afec15f37b33e971f5fcbc3234f0e5e6e90adde64beac071621dbc939ef34fd33eb7928f45fb8f2bd5a9bc06cd27437f417816cf0fa5df6bf45b9e858eb943979a3919e43eaf2dd5becfeb783fe64264bd6589a7f718f2956f37b11de6463fbea6ce7d1303dcf311182ccfb9ef646b36bc62de1ff1a2de61f31699cf35f295eb394e33c0c5bef37a346ffb459ade67b814626788cd6524d1afbe1fc0aac0667bc9bc3e23a9193ee74fec29ded33cf94477ec3edf0f42cdef3230a8571db0466f8b009387effda33d16e739824f3daacf752975f97ec5de1f3dcc4fb236f22679274334cf7bee52b)
(pk 8 29 0x28b934f8140b492bda70e7c0a034351367c679f75633dbe1c698140367ac9817eb8ddcf421c6e053b21bddf61ce592ba4da73cf3e9701dd38ea1e605a9352d82d1347406592702c233fa18dfee6989f1f1a47acba6e55b779eca55687b7d2e56b711814fd6a854e892d3d467bbfaac1d818f79b95099ed0f31db0f9ac64b253ed23411c5fd9eec5566780cf632b65214a0462b3cf33e624f5b5589efc8f34e69e3d3b0534d5eb61dd583e88e6be5518de561591bcca4f659268a3f7aa8e780a490fb98cbc635ec301c4eaf4591e76930f95))))
(br 165
(pk 8 35 0x18a9799bb9e6dd5645de7569cd17b9685b634b543b1db9d66f17058f4a22b7921fb93a8e3da935811cf3121534609a94c29eea3e511ed87cbec66b37bc9fd5edf5a6ee1771b4eb4d56ad3bfa829ae831ae04b7d97296db3de10db42bbd3ae56990cb2763f87cd2f5235bca556c46ba768cef129fbfdfd3b4de16344a4b7ef01f7c70098e7f170198eb2e7a15caa32bb14be1f3bdbfec0b05c7ca40623bee0cc3b27505dec7b1ee66b429bd868a1c5d09a100d1a86755b4161b42f957b2d35bacff6e1517d0c169f21343ee3da1969bc0bbd2bd181f44bd6589a6d46ee2aaa643d3a876fbd5f65a57feb9)
(br 174
(pk 5 9 0x37e1d8b35c317fd4a45ff7164c9be55790042cf7f58d)
(br 201
(pk 8 28 0x9f15d6b772b9e15febeefe6b09ed8acc62a9bc4603ad83d9f317a6138aab6cf9e7cf4fa156fa2b860b9eec62ccd571142719f58d1e64ec54f18f1487e67f58beee99af7cb51f15e2e8d67d8caec503c64a6ac7b810ab0cab6f267be2b09da402573953de2349d6d8221fb95e5e9339e13a34656e6f01d5b11a2dcff54bdbe594985ef4292a233930427ab3fb3ef49ac3e2b4bf89a6a6b2b8460272de3223a974db21c83f14c54f33e63e301d00af5139bd0dd34263491db3d286bea0dd60919278d3dea329153bfdeaca32ac8dec6f34d40bdc57cca3bd5a1eade2a4f7bbfb3486cd46b3e14e052f6fa1e21ab3da12e507d698fde37e280e6bfb)
(br 114
(pk 8 26 0x16d0f4ea3a35d3192ae1a871c51f3e9f47b42eb579fc03f655bda6f11f9f1d0187ce7f9933f526686b7017aaf855ab11477369d13b58ca4c17aa74d255f179aea1cf5422fb90fabcd3fd9fc067258ab225bc6452f87cfe018e8be8efd9f73ebbf1c5708c3d8d261f29349ae7f2780c4f5fdf00e4e96892d48ca1e421f472d819fcc6349058e83deac7ef3785f497f67d958b647751141adcd22b7d98ba201f317f7c4d3d)
(br 210
(pk 8 21 0xef5f43459aca5c5335e8bd34d7b92163a1a45b11655c7201bdf334e5f5e98299a8715f880ecf8ac538e7e29cc989e2fb9639c40bcc03262cb495dee3d818f6c7ab21b15fc0301ef1ca1aac7a3fdb5180ea45dd6e572fbdcd6cd3fbcd0c046b608a7220f97b8a21c7fb0a58f0dee7ab93d9547286a0c9ef27f7f5ee0bf6ebd322b34f78b227cc9ad8e9feca8c5eb915bfaae5b269a6a39bd5223aee13e0c7a5dcde473444d3490a7ef70224f1de089a83016996e178a39fbdad)
(pk 9 25 0x470fad9bed6b73ab9798a5a4deef558e51d329fa031fc23a134741f505079a29db66ff79d56efbc72d964579e0f9ac6d11cb30cd6afb2c8cbbf1cdf15b92d5d4479d1d56fcf026fabc43c65574cbe8b714ccd746967d432093aa75caef474e4845f591664c864472af0d0cad93403cd26fa95b89a35df469e7380964095ad59139e8e8f9bc17ef0f28edb2b9137b046bf5018ab11856ed66990981315480c72c701438e8c89a4696bd4d7177e7929d6eb58688e9374dea86572d2f80d67dc34dcf426875ea47547cdad3b7cdddca59c71de2e36afd111b053ee022a9d6fa3a1165ee85155587c06a300a169c4752df2bb44dfd911c4e1986beddfedf51bdc44d61f01db9be02524d056ddc06ef7abdc2b173dedc5589c455721534cd43a4b6f83c94ef772bb4e5937bd2f3712faadaffd0e50f0f89e647b8a02f20cdb9c9ae236cc51d1501bcc0222b6f7ab7b))))))))))))
(br 91
(br 160
(br 108
(br 102
(pk 7 20 0x9c061734de44ee5b14c9fc3dcb812db59bc5965a3a42c52465bdc9817977ab89a59f3f974d69297a4e6ccb1732425acf98b8809fd26c53580e26433d8653f9701a2c8eb1492ebca4f09267bf309ef65d21ac92f6261898de56bea5d5c9214ab40362aeff4491fa5dc6226d64101a5c56cbfb)
(pk 9 28 0x32cbe5709a86958d0cb22a905f68e9bced490cff57258fb1724aec82fb633ed0d8cc45c036fb5036b10b93df62367506d4fde913a3637c1cbc173190a1da9fcdd418c63a416596d7d2ed67f5493a8313e4dec176b84fded765734d85f66f9f574325288c24ad5f89d8a4627a95a835f191ff4c59b6131b59045720ad65cb544ef42366b0271bbc9e41fb0d6dec4209ae6ca50cad904179725d6e192e05de4bb5b0bcdec2c1a508dfd1385e3a7f6ed843f40bfb69c4db0998ae4b1066e3cc2fe91e32118b8de9f25decd2ea8fa02d658a8e9a4d6f32f9bf27965d85c97cbb502e6396fb4fc16928e9be0c4745c8675596592ed71be49971f49306e2ddcf320d7cd6c6fb37cbc2d5f190bafc04ae0b9eda75d9ba692f8655d6e5c8f9317c6d17ed4977f14f98ea8eb7996d62d53a2abe933167dc4fe0286526b79cbc6bfbbd168aa6b45a5ee26f6379bfa35fd97c9d939b470707edbdbecd628a561cdd08e5de601933adeccd7f149510425de24c8ed8de97690d32ef33048afb8f2b))
(br 124
(pk 8 27 0x4725e47a95ed2cb088d96b4c8ce9f109e8a3215a9b658f4dd27c069e4965b0a7d5d04f6cd22949f0dabf23ba8b6642cb319c0e3c4701bcd5656834e84f326933817322371b35d3a5d5d9040667428f022ccdd632f80b0b2d6b5957e45a5f1f064d2b447f24fa74f31ec5520fb1089623740824844fd487a6728e481ae8a5ac9d27e3c4bc780efc013a8676de4a51c6723b153a8320a4de6ab2b2fc8e523e28ed992a2919715be2a8f0111aacab3395ca49e23499324ed8ae5f473158618c1559585d9379858d23a91bdab66203498eaa4825d47e317b8ad9bfef)
(br 68
(pk 8 31 0x67328e17dc747b34fd2cda6f32786d79010ce4267644db3ace3c6935e5833ab05d1ef2ea5aa3ccf1d12f328b5b01639d7bc704cf56a9c7a294099ead66ba7e9056b8e6986d6c8251e4f779bfec5a35d9d7d27a4d96bda331c6f32a311b79904ecb50308f6b4751b345de0304a5e75375e54632544f77a91d4ac47bb38d946d964f79a5ef5f5c9f37735cbf1747b0aacce426b5a9bd8ec4019beed748f83)
(br 106
(pk 7 24 0x1dcfd7ed13a22b4748a6e88d8a55199d39a6cea21158eb46a49cc6d10ad15fecd361308b416ef3ecf5850aec36a5d46c0b528e977e49256b67d9d456de4bdf8de764611fd8b81bcd269cd53b349e5f08e4a10da8eaec757f158660bcdad56cc4a57a3e8f)
(br 180
(pk 7 21 0x1663299a758d9a4f4779290109b63fbd5603519ba02feda73ed3af3ed3f9e4f4c486976fbc9588ef6bed1d15afc7663de4620af476e551989a526e3652f26b19cb28c5644cbc62193797d8c4e4f77aad468ef3729a22b4bed4d392e561f7dbccde02ab19019aca83216d394a1)
(br 188
(pk 8 26 0x958ccd68b0595452529e96731ed42b67d166bb322d948acb31f7c27693180c16076284669c8fde40551b14ab36ca6c0223fb0da0cba909a2ef3398f40ac53ee2d9645ef90145dbb8ae29c6c468a6d46c3691c69d1d233056a9b6f9a7673101c5d97cda08c856a670daa3605965a2d35c6628b15b2ccad70c71951560311b75e2930a4c6670b2a55708f7cdf038ba5e5f49a8d6802528e337a119f6ef1771b6297d8c334bc8ee29359968aa8c1f59ab52183)
(br 44
(pk 7 23 0x18e6f20a0df611d029379a3bbcde41230468e8ed59014476e87cd6032d7daf5def2f390a39046f836c9a68980cd6e530737446fe63af5e76689c974f62bccde510f9014dd345562b1ea2603b551a5fa7)
(br 92
(pk 8 25 0x3f8c247f6e365f48a3d7b5c6c772e3ed0c5c82e257498eefcc36c5b96632f8f820ff6f6b6526274d9fddf8a7162a4cbe571393de5de97b3097fdc332b65be571db8a4d96b319ab03ba05336af30347da9fb8db391a18c8ca6b659cda5e3b0316a3b195c82f04ff8ee36e28980db2698fb672367ddf8ed6a4f19d5332f2d623bbd48d9ef6208db5949531c8e3945d073f5028a93eb575)
(pk 9 33 0x1eba75a20fa745131d9015ca2a6e8d1d3a8d9ae3697ad47fd3a6c168b32a4c6bdf9921ad59f329ff14dd4ebc867bc23c654a55f65e9063fadfb51d27bbd8c6533ee6d263b8f00e6b81e276f918cfe723cfe9fa15e5deea22d9aff58df64fadaa727baed5bc3fb1c7a1b15f6f27b59f642aa4f2cb62d4d82d84d702efd9d263e1bd9fcc617f9796cde56431977d582efa72d3a91846bee2ef022f53f4ecb97dd6f21f12e2e236cbce4f0af2bade43e573cadd391fe647e33cb36a92cc328ccbb7c9e329a6d971e339dbac04b3f392fc467c6197f25ed5e4a5acfebedb2bd3494ad4d7462c808abed3a9bcd0b5f66f8523cfead7d8b98f14fb63d905e2c3ecb3292fe22dc2af8df47ad8fa32c5e4cfbbf32dfd7d87e6cbf7d8cf8bcbb8964be5dc2f18fecfedf94b5c3adb013397e64d6013bf49e13efce5f97fac173ad4c177f40751ad0ac178094a2d527d8fdb71d1c4f0ce6b63fb4d22d3215a979778099e45c8c532f472f68d134d9014d1a360ad068e173756a689bd36ab2080c04d6230af8db1)))))))))
(br 151
(br 164
(pk 8 23 0x54f9e272662ee4f24cfbbb9cf1f07eaa13cb91615f82c19975abb1ec46f71fdea9298171d67d76a4de8f0ddd48f80c7599e316a3eab0758da6a23145644e00d9f093c5ddfc23ab16675e4596f1577ef39f00e4862f31fee5b05b49972e475ee233915b3e755e9ecd2b641d5937c56c10a8fd492756c7c729e4bfca9e220ef14939717bdc4e3bbe5af59f1e99f0b1914bacc5972ef55db298c8f6ffb)
(br 176
(pk 8 30 0x314dadfe83a39591d70d52b6aedeaa2060389d7ebb319790bd8a4037b37073c7d467311befafa4505ea31fa394cd467b4d99edc7a3d8a958391bbdde8cc4db922a8ca4563d0cdd76c43b51069bb503d848549157e199c4dc7a6751bf93c7275a979da4b30adeeac6583d7e28afce40d465a3d233888f90b239297b0baeef49fdf88059fc790a0de6f2abef38aa57829982f23f0e9b41b78999952683a65a672f46f242b68463abb3bccb4b910bcb5c22fa5cdccb185a8456a331bd8ca795abd235bad8463d763daeefc7c2a17dcb48d2ed17d95e407bfafd6e4bc83b50318edb38cf5615dd8067a32afc7c6e79392337de4b71f349bab667118dd6ec893030ffd86e5ab66261d6a622cd9c345b6d5f86307b22fb6547de215bfbc7)
(br 184
(pk 9 23 0x1ee72673192f476482c6e6472f75d3fade49ab195330300edfe618f31fd87b671f089cc34ab7aa1d59a5e5740362fe864f6c6231e27b922f305cf18d9cf5e21102ec91ff6555fd579179448ade32856ce71f006e4452e51159fd486f6738ce77ae35b1ca9798ac061f0786433eab62b018c445c841d4baceb4f0f5ec8a1901995127b914caf505949880c560f0cd59f63f9aac83e8f0b42d4806bf6205f26fb139be1f43998e50df26ff99be5fe20bc94772c5286862f61f15ec43e8eb77d8f78de63ce2f73718c914bdd088e8196ef6fb795d0c8f6a68c1f57a7e86a4aa751988dde779217bb38622e0b2e925bc62c60b71521169115bb9c6fde5e6e4a81725ebaf64f18b38a51cf7e2c6347c82cf765bf98da4638f6f23c9d7b1f1b8a42f246755a1249ec853af755aa751b893cfe37059a5e48f6f7d)
(br 180
(pk 7 25 0x16568c6e5e9931c78ad5647b7946c6066323431381ebd97974690398c2c6945e634f31a29ea83a174750c16276502e8cd755456e4520bd53f2328a42fccf579e586f2e6305e27932bd96031bef8a34795118f83eb665f901fd82e67f7c4963efb5554627bf)
(br 188
(pk 8 24 0x7f1ca231654992f0b229c74e1bfa9ca0f145a50600c233349efad987d5e4560b34b91ed0c638fcf37cc1c895f4163d22a8d0d3db1fdc188fe3ad915de7b4734c9e57b48f58d8ebe1ba13a2860349a660b1123765085eedc22af4982d7b0d069ec6dca9f486a6654cd5e0b79ce8a4d3c4f634e98da6d8a2b6f532b0a0c8902feae55f9f0a3663e59f937cb769797f322cc7cf6630311d909b4ca7eb3e172102e8734fc85ecbd9d3fb0ae523b8e2b2182d8484f70d11f887c3d8f96db11efa083b95d11dc7348a8ad7d4e9cb442778af93ad22b10db395ed88c55ec6935f5c462d144864321761215a975ca7a93896bc9145d69612dc982ccaf543ab)
(pk 8 23 0x46568682f1d7b86d3196d32fb382f743ad39957e69c8abc972b02532f8ad1d5f88b89189b45b0be587d7b331e8b353a74489475f66246cb696afd5e168e7682e06df5f87de51d6323b3aaf1bfa732abc16b69908ac9be3178eefc48c0b9674e8e18391bcecaac679723b6c47579d57efbf723ac46bc35088989db20979633298e66038b9bcd26365bc9937ebcc6164cc166501c8be63782f898cd36cc25a29cd44c4644b896a64df4f01db2595b971befdc85217720b918cf9660ccb951d00d9d56bf0f98c3ee36c1917091cc7d25e5793bb4231172add7f3a5794b282e526badd062b002a74ce42ab0fb119ce5473a9bab731f77b))))))
(br 139
(br 135
(pk 7 24 0x37adb32ea6cb692ea62d538bf927dcb3f48aeca719f45596226388c0bc8aeaaec7a47289fcdd20a8c852446019130b14ebce898b51e5d022dab42f8e2efb8deb337596227bf326049bd768b7ab3536022a6ff9ef2662bacc2d26036ce3)
(br 127
(pk 7 20 0x9cce6297a78235a8a9b1068b8e3fe157823471f02ee7dc1f5d26ce5cb1e2bdc87d1791e05e3f515e6e9b2ddf1ca08039b2bdc9757a83c38b2792cbd4eeee7b3f1faa2144672a35d72a2ccaf5bb)
(pk 9 28 0xcaa9900a13c5876cabb16ab89f5e9f5ed6abdc0c45e1357a81c9f42c354ce069b57b940f73c46757b93c996d537a9f447af715bce443295c9d5fde08befacfbd5e70ccf5c9c03ee13f782ca9d665f25b49e3966fe111f3d5535fe9341d0e71d82d2f019179f44ca89aa57b53deebb73cf5397b57d192fce0b9072768ce08aca31d48d6af68acf4f5f75d9e79e27a249cf573ca2704fe2b4faf6f116fd4af9f1cf3259ed3d7b99606704a24eb17a7d5f2d8fa906207267b0ec8dee28b9396cc6e9f5ea5b49812daedcf7ba8ce44ef527a7d7595c2ddef21ba6c6bbd9447657a3b54d57b9cbf9aa821fa4e80ce6498e6227014793e5d3d8c68c3f55e7a4f1ec9f3b56607974b4824649d908cf5d954a1c9bad51b9e3b6488e3e3bf2a718e4750b9443f576f3b655e4487c9ec72be36582472066500fd22b33bbc5734f21cb258e4e2f69e796227da9dfed52015d0e70f4f6474251277358ef73bcbabb1db5584e405eef69eb81a3c29f2561ece53cbae57b4f5ceee02f2cecf89e1cef77789fed13d48529fe4937ae01d50deed1e49949a84504bf00a073abb0a4d00af767cf5de7090b50eb09751e4e7b04b2d9a2957449fc231fdf)))
(br 163
(br 180
(pk 8 24 0xc5467b2a4babd7492c7601f735916644632e539c88b274cd9f5eb95ea6e13c925e628e1b9ee8f39615e8dd0991669af34e5e5700ae995fc25f0dcad7f659933012a692b9c893eaca05549bbea6904bad44d63494e102ebd4997bce024960bc5d3b2bb0b046bfb1cb5ed96c3665e4e55de4bd1492dee7a9a4d7333d42f25c54ec72457f39cff77258af1ce39191ba493a5dcafb4f31bec7dbe519def7613d8192e64464f1ffec3e11a73375ca425d522baccc30dd6fb0fdbf69eedf02fb64cc9c3f55)
(br 176
(pk 7 22 0x3653d8446aa908dde0b2d8e26d49ed84ce5eb5b1cdf1af651d232e1b85e6fbf879c0c9d7f8a93363adb6c86af78807cbb8a1af4ec035b7134948a84ebfc86e39fc27322ff3bf563108f76c7c21237a9ace7ec5fe2716cb90ddf32c4e84874dcb317fefa66f66cc742737d3fbccb7a9518a1a4cf7c76e37a03dc6da47427b6e31ac89bd50fd8fbc63f2f)
(br 184
(pk 8 20 0x634750c2a8b88b8a498dec4f03d7732d25845fce53d9b86e8a03c6f0d05e633b1ccb8ce1b87e811d806da2054343b92d924c59098df2f7ce78f84fb5fd96ec399cc59a874bba5d6d7ba3c2e4f37c63d7b8ad82fd396cb648d7f627e1a2c8f86f168e117da3cd2f75d44c5d35adbdc646b8627982a4fb1ee3806be8fb7c871684af458c1d94fc89ada5d4377ce3842ee392fb721e806014029993a5dc43ef72f)
(pk 9 24 0x75695d65a7adfed3b3ebda955e8e80f6b952a3a44cd3af3c52018bfa864efe73a38a97ce549cf49845fed6b32934996a50c117018e840aef2d5738a1a4b15f9e211fb6164cabfcf586df1133e86626522950fb9eaf66cbc7523ad9ddcb2af437167c5d039bfea31b53f8b5528b35818078e88ee4b7396ccbf1854b644ec0fa3fd7f7101cc13d9893e2767f1fb83b8e98261a9bbc175b9991d6b153900fb95fec27152d6693c59fb49459948b493d93ebc0f055591164eca72ff05e69f5c64bcf5c6e78898e017882acfb8b2d6532539f46db1a3afb3b1fcd751b11df00c6f94a7b77305c56ff38aff6137dfc936d5e102de826bf66bab89e27e331ed87c2331139988fd17f13b358e8756a0fa0d2f2fac907d5335997eccba3665ef84e45e5bec5b243e7dad919f6df13929d169cf4f09b9e194feac6da8e9c46b7252f738c78c89e462934e3085969fbe0fde78647c278ebd8b9a734e7172b47613e86efa2d5e3b89a732276d21a89cbd1d3116ffa9b29cdf4965ff9a3114e3294a668f3380b897ad6af7b04d497a78cdb9737))))
(br 166
(br 180
(pk 8 29 0x226237bbbc55b2628eb3e0bd9a0ccb929cbf2ad33292f5e4ba26b21bf2854e5ac6f4f25ea70dc7c9781877adc47a742665253965cb17f643b61a70c5406cd253897c5c4d6c65ee59ab37d0fc91624b230fa3ca4056cc48f2602f32f7d3e2325e7ef25fea9c3eab49bd8726f0198c33d80f240b55925afc06038dd6fd43252024bdcb95be5902fda39496b113105659f66cbc9c39ca77b11cd3fb4b26289fb88e9cda6aef25ee4c4f6cd0ffd719f01adfefb3593a4b7c03ca73739b55321a6d6f03e8dc4e6f54c467b6ff9149fc06979646e1f359be3a7b95e554913aee3)
(br 188
(pk 8 29 0x11692cfa28052ff2799c4e07bd22b312a9f61f35b04ae14a06cb2197f89c0f3167d94609ac88dea977c868a3ee1804a5094e52efbd42c07b48cef62b81c21e387c1e6505914de626901dea7bb600c8bedea039b845bf8fe16e5f514a2e19ea87f643226f9fdf5316b1640444dc5bf54f16ea5382e2f57bd23d35c45e5be4e145140c238cd366722b79fd3589c0644b35bef26f4d81c672cc0dec0382c3e34b4c471d046db7ca2fb6387c852301f3f182d6b6394aa65dd1f56d2c975eee6d67ccf81da73957a6cde6ba3b8c478833790a205ec562162c0c86ca3d80e7308c7afec2289955c124db790c4404c9d661a9ed98c47dc34b1b0813295c676f41b64fe43b671f5c7ab)
(br 184
(pk 9 42 0x47d01e1393aac7af05ce77ab29c5406eb44de9112ee07c315fd806c1578ded2933ec2f1e95faa7f66e66f3f4e4101cca0b0cf819ac858e35fb975cf42fd99dcb1d116c7f62a60692c2784d3322efc4be5c2f7a4c6bf373dd8f276d1c8d684c75ef573d7e21ab9f8157d51cb56d05806bcca8e916ab779bfecc6e5d40bc68e38e58f1663b5728af6413913fada65499bcd24bc7ff549b9e65af2088424072af67c8d2d96208a0604731697df0ba57fa9cac99517c469c5fe7778b502bbe192fe957bd56c975ae2620fddf149c8195f0995eab5909ce6dad92dcfef49ad5e689cbc80c6e3d54d27f78405ef5791b8ce83a734e58f5113a82f5fb9ffd6fabc1693612af899f8e95eca719721abdeae7869526a9d33792d5bcb7b16cf4c4065d47948a994d62ea782c566f1f)
(pk 8 26 0x65932b090757c484b6b137d0c553581e6577f596dc77925fecfb933ed6d02cf662724e039099f182342c71a6e63a2d6f8f82acbe585b475b5e97dfa8d3faf139426bf0061afed6b657e1f15e9c1f4d2442294e6212f84d160389b74e7772b82f18aa657a62634e477c52f7119a7015a012ab3e2d835b2c98cb8fb03eb5b9874874840f8e92e23e3149180c67dc71aff29cc456bd6588f28f2461103104c95dee8f779c61315c9c89db3283ea3ac28757b5619789556d4bcea4f69d53a0dd662bd659959ff538dfb9e5eaa541b2f7cc6ae7f445b2c6c22ad598e3a63f21547decdc5afb44c1bfdb8b7d2f72620fa5b5a61f4361cbadeaf))))
(br 180
(pk 0 0 0x0)
(br 178
(br 164
(pk 7 20 0x1fde241d6f30db37f3e9b1540b558cb7e49be93cf10764f2c11d59271882658493cb104f40cdf058f8ce93fb25e8dc4c12997a0d52b2d6ce5cf7abca487c0605c9b28ca6b4190553df7197965cf7ab2de5243ea94064be4c0e139492e6fdf49959967b67ce4ba97bf)
(br 176
(pk 7 19 0x45c6f46b99de90d272f789d6065cfe11b8996ace38404aaf6455470643f225dc5fb38e073e1caede34d5edbf8d078ce356f57941d3f98c0d554d81e03994975737db457418888fec0fd715fcb88d8cf6229780d08e4ab3d97ee5d70de5663705887edbf963dbed6d1f)
(br 184
(pk 8 30 0x7a59e4aac85676f0165b0a8d8cf6e4f138a6d8558698e4c0224b296ac295e9fb47159be6e6fb1cc7ab0b0190cb214ecb61328a9144eb67bfd82d0d49a11770396c8617837856fb58d32da3d6e2b43d3bdc05fa7670243039266be6d221950daf5f45556f046bfb37ffa0583e5c57a3d37f82f23db80f6d0f55b52f25eb217a3b7c23e38ff1f0a1b596fae099f5c9f721bf1c5b999234f6f8c2b72633716f8feb86fc755b2ca22aef159499ce70e63d1da817a4cd649c60b4babc06a361f297d7728668d2f19d56099cbd844510332b0986bcf76937948063e3dc78de1657b19965d74430bde9bf)
(pk 9 31 0x145bd2fbd3d82df6c611813ab0cb49fc3d031587c528e5ac69521102e3639d90648cfec3061929f720f1c753941b4484b6721923bd867945968847cdafe8ab2c04858e4a7670cf88c04564f35a3e9c16378859f88ce127f13f6d46710ada21f4d388c076fbdc36bc9fd466787419f288ac783365c8cef76e01909af76526af7f4428efb0fb1949a76a1d1231e82dee420269ad8ac231f559a4a4b62131ba81303059a456f6ba2392e8343a97b944617817fbb1cdf7ba0ce2f234225cc797a39656d0ebdcf660e899c5e6f792cb0ad89d8c8c9771b6db8c731e3e0c6942ca5c2f63d1b0594ba385e1b5b2faea364da0fa8982605e22079955edf92005eedd1e94e5787e1a38bdf6840f55456cb3280eaf6fb9e869c65c2c32ab63b7c44a5de04d1eae20df5cc6051372b1eded438c1a6697b2cb22af511fae5b9ef193d247bb6f26f726e43424d5bc9da07ac95c8dee29831089b51d078e69c2c925a0c6684c94f24d276afcc9243e96c470bd7708cbbe9a897a5382f729a65707d0d2894ff5cbbaf7fa11a1315ae98e6707d972138f44e1587))))
(pk 9 28 0x6f114b93756f7708ac8f6ae2bcdf973749873a1a8eaf56cb2cf8ac4c9b14e0a755acc9eb623cf174ece7967190667213ca0cdf6e79b68f746c00dba3d6d3751c2679578889e04dedc8e6d40be3a227370a3dde9fd111eebc3e655b516ba4dabd2eb517449a8ed06575ea270d9783de367c60d7acb4d5d8d8e7dcafb68b30d55584cb83a3b4ec270b45faa192606694eb1cd6523ddb632214e0b433f91500af73cb78452f371149f5e00e19ec460b37af47c279122b1b922cc12708f28860b39c67b1d147329cdcd75eaad3363fac90dd562a5579715cbba5c889d0efc13bdac711a0e9080cb88f2ac7ab6f9576ac2292fedb90d70ca416df41d557d403e5790e6f52ede431f12f738d0472147a7ab1065ef6527a8f917cf3f857c9ebca01ae91ede3dc4c978936fd59f55a3f19567b37df88aeee2e956f7be2ad9d3eaa75a91d4672f77ab94d65d3f8adbeaaa2cca5216c25fa2c6fdf2c9ecdfbd32d958c7bab97d5))))))))
(br 77
(br 117
(br 103
(pk 8 28 0x272b8e789f1b65771a6303af5ed54d962d4e675d4cc7493d35c76eaef41d5d97fc6885ace9a2f1081c44952a796358f5d3dcaf87a162dd0ac127a66eb378ec5fef358ab54b5956613e345a0726637f04ec69fa5e35f1daa26a45e441d88c958e5c225dc69d454cb0c228d1398ede036adf825672a74f15356149d42bb3dadd678a2fcf6a38d27a4dc320b0f8e7b21929398191bd63bab11d0a129aee9b3513447e7aee3472551bc0e62e589faa63862a08d9df84d5b9822a80e59659c80cde5f6a8ae050fefe89950d7e1612aa726971f)
(pk 9 33 0x314861f9d5ea3988c0f71b7f2d13b0e924eeab15bc5f22a311b1e41ad43116289f1bce0dc65bf7f6a93cb5472e2763c0c9f7b89e0b72058de9782d3b6dcd0be3d7b58edea220d8ade69b9ef72a4696edfca628a94476415aa1452a0c7ac7758b6e6afa1194fe9f97f85f4fc567de7635f455ca197140d0c163d1ff1cc15f83757129bea9afb1a34938e4f37fce46b05bc66a7ecf78cd27e2b1a732111a347625ab19aef155f7ba8c85e73171b0a182c7af6bad1a2355bd93a4fb949d470cc45667292cb1d1e7a7e8660ef3b350a01a11cf588f463d1085bdd8e7b6b3bcf6d1a4c2e1ee8f15cf1ddd8a93c24e95c457d32f4a51ce6c0a6996aef79d9ab0ba535d4e7b4befe2fdfd467bb30febe934bafe7e2fb1618254f3b3344ee99ac06e7afcae936aa1c599ac58d1261a7367c07563f93c7c117f1ee38be4ebfacd2eabc63153d44c62230ebe65cd01f5865c5e567))
(br 121
(br 108
(pk 7 21 0x6eb6bf615f50e5d210ae330fd944e0a8c7cbfcd3377c47860cc036137317b0de7d334cd03452d84d49f3da8ca3622be710add46df22f58beeb4fade37bacf7e410da6b2545f914ad4d4634f089cc17a4422abe6165bce06492389d667bbe97e45cd11674cddf337cb38b7b68b79cae9722b889dbec67de10b)
(pk 9 28 0x355bd6c6737c33881a2c4fc0caa344f5bc50ae316d20b1373dc40bc956a2d1d38da4939babb1d9a6be5b96afda427faa9242ce03519a4032fd4e442e85c22b2bb2b8f78c0ce09c7cecd728951a38265c5238074659b784ea7dbafacd562f61d53909ed769ebe9bd8d8a8522f12982a9c0de77291c9ba328af9aa8d3d2d61b102e376cb196b143ee02a79ab465100c88664fca96e8ef6f58e206c60b7588d8ed1a62ef8f516572fa5c8e6f2dcdd14031ba4a1b97d88ed76b700e2cbbc6056df09ec16a9d8c27d983218aa38cea9c558c2e445f3958d069d310339455969d4734158c896adb9f89e1eba7dba7417d62cc07841669aa76aa7e5175ad8ab79a73d9150575aed06d5378fc788f3a2b17b35382451eb35e7213387ac70fb85ad4aa1d2587b6b30da82b198a7d38222bea0dee8f2d9e9448aa3c710a60a175a6d6a4d9ab135d1825505108aa0b24cb339b8a3e951cca73db6fce0dd478516a9d36eb23fb92e89c196d9d2181aefecb75b08e9d27a1a26f3fdb39b31e5bb13df9))
(br 123
(br 110
(pk 8 21 0x10d6f3a454154ea36e78e6ec4da9d5db44c507a7e98a67394f8e61d104e43e8eab52521914462503d6a3b27c94ea9cea87537053dd37ca62aacb6929123b1537846dd50ab72793ee7b960c71411d66d689fbbfdde4fa1ac43332c9a3b713aad536ba36569b8cb19f6a653788bd65b1f20b1ad315d96cb7cf5999c8a5b7772247f6fc5169df8b062c9539fdd49e269d12da4f2ce7dd87d7754673295d7e273082667bda75558cbde865163394bd67c52e8d70959c8a374cc895faa720b94ea74ac2e504c7a2943d5d0f5458ed875ef75b2d844a5d175ba672b7b)
(br 114
(pk 8 33 0x8f12bf141d2cb9ea9bda0789ceeee5492e894e4b5997e98bc253d132a0cc6cf195178df3e8debb8f699a1a22515f81e4186c384a65bb17f0d096cec25109d101d2eea1d66f4e12247a595d2aeccf0cc899f4376f6330e7637ccc44375119e2d7c752ee378cabe9cdd645999cbd285c84e8afafb0cd84f4e98aff633e1889663321dd9ec84ac5b24f7ab86fc4cec63b33d5324c9893930d0f475b6bd22a73079b2824faef1986e4442b67fb32cc5cefc38c6a37633c5f98de2db6c622bbd5)
(br 106
(pk 8 22 0x17eed36b533cf5d5399d6d168cf590bb1536c726bb9fb895cbe86f048736609aa178edbeca5d899e5f3cc96b51d9ebaa75b4cffd19776e2d5bf13ec396dc87b2b3f51b94766b9297a79a7b54df1621976f68bcb73e1a22776a9dfd632d67cca6773c4a0f1def63d2cc4f51145eed96e195dd4cfb7c5be28ed8e4cbe2dc9f13cd3c759f4cfa4efa2bb89d4458ded1eadb3f5388a77f9c58e9d9e69bea9cb689a9762a80e86570dacabe89f7b04d5bf1673e4d88566ac585d0ca259db74a688c77dd122cde2b4991436ad4cf66b064856b3713fb9e83249350c9b251d98aec75d5354f47c397f67daa4ffb)
(pk 8 27 0x16784c5539bc454f22e6cb6e68a84a9bb65b6ecb7aa4fc9f7b2dc4925f6d15172dcfd5527d893a369b2ead517c2ec20be697f3f637b18dbe2f360da63d93dad37041e7462db764b44a6f002bdd550da3079f9d4d92ccdb55fcb3b642f3b2d24ca2b8a59dba8c0e62a74361f0af967deeb2dafe12a296d12223dbce5fc335d9acb6a95f7c3de2cfa2cfd96d53895bd7d2fe66c64e96ded842efb2da2c9b3c095645409bed1784c57f1156f896ded34a2d0fa4ea7cb34f277bcb6ae13b85156d7d865fe68cbdf5187c4a32b7dec17455f4ea279955c0cf0adb0534ac674e66868b24b115f67))))
(br 125
(br 114
(pk 8 24 0xcce48e7af697eb4e407fb6aaccbbdf49989e7ccbf287f3227979b559c27a0c85aabb7166aba07abbf7ed6f858df1e1ee11f62ebe17d3ce456f61ebcef693d260b33e86699da5905a8701c4527f65f45a0f18bb5d3dcb8de59634197de6620bc70bf85168d1e89fe60b4317e5d7ef6a4d14097dbf6469102d6892d15d31a2afc45d54b9f7760dd15c98d0de7e4722ed77c6495a2b2666ed50e6670679144f40e5de124e3907463b6f7f)
(br 124
(pk 6 20 0x1d69f23edaec5f9f8bf1a66b3d3ae484b667288ad7ec52637c9f8baa47ad21952d9e85fa35b4fcea42452ff4349b09681767971eae857ed2731ba57e65bc615f9)
(br 118
(pk 7 23 0x3c96e9319f2c40a0badcac938687a598520886b3a15ae0dc4a8e67b510adc40a6bc159adb289f6bbff788acd13b45defc46c856983ebc96b0db61b492379d08b745dc168459413fa2eb77f41886f2fe2b5b439c5505846fd8883462dab45622418f)
(br 108
(pk 9 25 0x66cffaccd5f6a8899a54c46782f082beb2098b1b0a9a96e3c0b60e7d8cdbd6cb75a9b54e12cfc00a37b077d9268d619d27e459cdc6c1be39c4c6f7197274573641ad171bc0bbe89d9fa2e3734172f67ebe20e7eba60522058beb6aafe4b8d375d904f37ecfad6cf4c69d4c42d5397cc1c636c0ae94332197f09444715e48f4fcd76aadc5661158b82f06a322974b7553afc8a8fb8d1a6df174b89ce7ebe5da4c0e25d6f11891daa67975c718be87765fc2ee5eebd93a8a6b554d983bc9753eda5b08974848acd7502d3c7057cc1de4c53e1770a2d8c337d9458a2546a4d9f47a750c7174c07c2a9ccf631b352c68ac45aacd5276c19f9066452a46bcf589e6fe2a8cc56e976349b0a742c0afc82ecf77f9dade69a2c8b54e5c8b1be0d45852637ba667bd2e31a01cdf17fb236aa49912753f2d5f116bfb2fe26a5b11fad26a325f08c2c9633632888a719716b1a34babeeb1a68e5117d3dfc4f21db74a445f3ff9c0b9749f4fad32b0ff8ca2c59d1fc8e4f81ea31ff1f918d1ced85c36bcfd96cb6fe5111759567)
(pk 7 19 0xf3c54e7ab6be67b65d7e4bddbacd53cd685d7e74f9eff6c255d8ab8b9f0c9b31754890c22e2fea0527c76629f413288d53adb62ae8372d12bfacc8962a2ca25d5f16f55c467c5f222e5e0c7f23754c58a5119fcacd778c5f7963b706e8625792d1e7565e79bb05d431282ed4776c1f5e516b741e11a2c65a2efeb36f)))))
(br 127
(br 118
(pk 7 22 0xc57f79cea06efe1fa436373e147f9bb63a95b95e49b86a8d6e4bc469b22afa756fa8fecbf62f74777b7d8f7a7d8db8d71b5a721ab47a34d4556c22cd6a34a28e598ac8c33d6cd88e11b5c8d2b22a0dca1b5d4475b8ac47e42dbaacc41d1d06ef7298e6a311ffbefa5b8c1d8fb8369d45747247112dbc390d20fbcc5043f96b140e8fe86251388dff5ca41345def2838f)
(br 110
(pk 8 23 0x9d03bd3c36c374f8d13bac8ad3ad80eb3e05cb89c95d77e12b17b8a807137fd7f866aa7d873544bde6a85495c90a0b985e609ad48954e1bc2aad1c9f75b0eef27904e5683b495aaea31b67cf5dcf2247a0b1feacc49ec6ebc535567ca3a267aed742a75176cd06372d3911b77b0eeb72db93321b6e7223f211d6bcc474530ceb148d5b27b1105abef18a7cba0ee0a47b72dadf0e5b726a9743e8be6e2deaf296a5a72ef138ab95871ea8d8ec94b739f21a3aab54fd16a183ed588d6e5903c13b92575bd)
(pk 9 39 0x2ddd9e5ca1a7d93ef4473acac44fb4098f49eaa89a4f9fc6b96a39b19fc2e26db4e60bc9f92bf0da869c9253dd447451cae8e589a6414c48fca2e9ce1d771d4e60de71b8850b4fe575f50645829751668ba8ec8f24e447c61d37592e51dde84733c16bd7b56aadbe83f39e6ecc4724755476bb2ea796ce4ac3d9f47fbf61e660953ecea2686bcdc5e7311b93dca5a82344cf6f9046eeb03ded192f0968ea8a698fe46d46c374f27d7eb3391596d742b0ccd233dd46e9745afd67ca3b07585095ae60eaaa748b6c9dc28b15b951d3e9cfc38e588eb06e88d313eba2bb395d55fb8e476830fa39175ff344f9c950fbbb2d39267064f1eb0e46c2471cb76f76186846377bb0797ec423973ed059a2a0fb4618ddda892e7bc231e50a09afba960a15f5a8c82a7c0f165c9182b238b38d9d83eb3648e50411c96254cfb8d4589ccaf3b9e863b3ecbabe45c29e447845962c5bb08dd67f5a93dc6e0cb3471514aefb702ee66c2b037e799f6d7646b52edcb7c75974db15def3d5)))
(br 122
(pk 0 0 0x0)
(br 143
(pk 5 19 0x2a53f9089a595db2c2386974990f3e118dc891a7645acfbcb34f41b5455462b)
(br 118
(pk 8 29 0x238450d36cd79a95e0b0bfa9b11d6476231b9859ccd545e4d26324472badd3693b690a28a4dd32c99f358e9261b564150b0e6bbce052b09451c475655939158c675f1afe634e92a9d9a1988eac87849b4d1632fbccd704d6af389255bfb9aa3936a0a28e5b197c47f344c8a9b8511b9a9aeb68f4ce6911909595667a1db985e4cf877523881536898ec5546a1afeb353f35ead87213a89c199179c275fc13d922f16a6d4389c9f4565b1d999a80ebad0d977e315656a0b428afbcd941b683)
(pk 8 36 0x9cdde22a292f954d46b7ef3c9b93c79f9f9edf46b89c15fbaded1a6448b798cc49b607a14b67451ecc11ef3dce904efc3926513bd268bf2744ef4f75afdbeaabdacb46dd8d379883e742c216db3bc6ed1026415fbc96776fe16b8c2b9e4f39eef04d2ea36bb6f9c507548c47c55a81b8e883da77f576d908dc82d2fc66799476bf236acb73aead2f4789d7e3be219d7c9427fac7b8a12cb872ef8d3284d4291cfebe27128e7152ec56b6dbe22d251a2c92230d6a2762bae0c3d31ea8c67aea0faef62846cfca309189d6ac53fa5c2372ba20813047f331b675432297d863de741b956e5d215193ca8f25d118edc4e4fe22f3b656cd)))))))))
(br 84
(br 160
(br 143
(pk 8 30 0x4ebad9f0f9eb27c86460397cf2fe6e8d79d22db30953a2c791eeb11b8274a5291e936a47c18f255a89952fb6a9d670a63cb93a23e50476fce42a137d2e0bc342867c29196c7d1679269e7486236b845871d5d81768f916bda9d79473cf9ed6f3090d9d2ebb4eaf8d3c2c7a0d6a34452a74d75a97d1e5b65d06bb3abf8130a3dc85b8533ef3b4d4fed72295d16be89ade35d9cdd4ba756d14ab5213941d18bef3a796c9f40f7961cb52ecd2127aac0b7c52914dd0ccfe56306f49d5b00e45671bcad8c3929509fd834da149d15a1409f9017db5691eb676428ac8cf3a78f92e2b4e9949e5f017966b955642c65430c31e717422fc2b38e42cc7a9c216167df2a7eb2d9c8c1a95674661f48be429ef2d617c8c23eb3f8aad5e4859a3def)
(br 108
(pk 9 24 0x4bb7d1f52f79cbf2f4960520cafe613958de529772e8f2d49e2b7915c213e29edbbb2c9fad4999ceb3d8ca3d2e19271bc664c32f36f89cbe975b33e125fde5b4682c8a2b793fbbcded2190202dfdac5b27bce2a05cfd247ccef251779a553bacd602c6f40b9b34e1d665bcb51e7b62a5ea361993152d6499f7a9b11ba92679a4ca501152f982f50fbaccd6297abeb33cfe68f5a6b19c5501d2f51b215f44e9d158613b7b8acf5da917c67f4c5665396d4632d9f4ecf19c54cc074593c5f8d50e5df1791a4ebf713cc3f2619629188d750f8e4b67d264fc8c2b62de47cbb5c1ec64decfba9c5247c107fef9cf77a9351c96932491a3c65369a98b5cb53697e335bfad9124f9d4f6a9456ef43010a938ce75c662a798fc8ff3a3fc792eeb3224e32325fd22676dbf9f23dd6754bc65bc293ff9c9e27dbd9ac550e8d155b2dc799e7bf317)
(br 101
(pk 8 26 0x3face13b3f0dd349926fe038050c4f8cf35f09f14859c7980bc90be8a7a96128ed8a5824e9e7814cec6751d4f485e7279196c9ec71e2194d593cfef32256ca9e6563cd4a1bad24851a75afbc9149e2a5188ed9125b02c2c4b6ab3f9e7c6038becf1ff351af4b4afc8ea663fbab784f5f335cac6fef2ab11bfdbceb60ad9334e91990616f6fdb49ef363154bd9a85307013abfaadb292d38adcaa321b5)
(br 178
(pk 9 33 0x6f33c56feab492d99249edbdd3b087d7e88de031ee6d3349a9b3602f8254a3f59601ffaa34929494ea054bc4f14af637840afe03f5ca34da8149f7d70f9140494f34a25cb602a4938de64f37bf8a7c99e6b13e3c8f452cdecf313e11714929da7490a5f2faea33072cdac13670a566f367378caf449e2be51ed1e59bcbce745ca2b2cd4914338add408cecb7b13f1e2e9fa8c8c7f3cfcc191e559bcf61ee738f175e891ebd34d3f4bdf5ddfe00519c2f35bc82604a6c1c674f97700e68ca0c56546719d0d8acf94b2db22ef22b13c8d2423f32fa8d09cda675e81565c8dbe5f1d5a58596c528dfde62b3073774ef2375e5662b669feac0b42828a8cda53759fd7f1549b692134f46712abd24a7098ad497a923e83066a53d7278464a7674197747d54f1e0aace9b30754e4f796fbac697f05a8da6ad70a17b6d7f418aed40cd56fe17725382cb30acb0c92f4fdbc048509b2c5c2b3f965d301cbf6db633c663c528537e48ea0546e98df17e6d192b9578c52ffe4a532dbfd34f244614b361f2cf2c05e3f56546929bc167c7)
(pk 9 36 0x9d7e05d0d9b7e3b5ecbbc85f628ecaa4caea5762962df0feafb8a3476574985c52ad5bea3bd7f37cbd8f4f0be02ea462d9d455d6e512f7e04471e4b83c0762b7d1f4ae9333cfea26fd53e9c3f43391b270da2fa78175e977318f3fa75cb3f41bc984fe3e3ad1b34b68b3fa8f75c71d536170103ca974e679838ed0a1f66a0eb94c52f51aa7b5309880958ce2be70077f11a8eedbca312f8efe62bb1ea1a3de4be52d618a563cbe235198a6bbf7927bd8f04f497d1dfe9ec8937ba88dca8f6caed0662b5c61ae4613c9d1ece84d9a7f5aaed3a627b0ff98cfb3ba63799d1a2b27989382f5d9ecb646b541d5800a1b39828fadee9a2ccaf535a354627119a4d389ed86b974f3ddfb1aac7a2a15c5234ae8f4b99dd66f4e9fd763b5f0af9321944ebb7a48a632e59b588dbe3d2fe1b14855f2ed4bcd561f5aa10862af4e3272782735ed86d62b950d2f315d99ebedf75807cc271138e230da67d58c727ba8089a9b6699d2f0da67b95d662de830aed43e6b3fc9)))))
(br 164
(br 151
(pk 8 29 0xcfeb729ddd1ab52eebf0ab1b615c275cb9cf4f229a497316b0a65f7c0bd9a6bfb4525631114baaad3968ac9e83ab0a49a724d852e6a14369a6ce29348a52d5dc72dd18cfded7db0bf8377299e6b35d476fc91af27a4b9ade4c4cbee396f14f78feb6ab616f82cbb93ce8949bee4b6732e0da3eaa9beca646ee293959bb3c8e89770f8c80e7cf04cf2893da9b43104dbcf6a297f067977fd73c9c6dc297b767b459233a113cc2b770e8b2bedae465b136eb27b770f9bcb5a74fdb5374d70547cadf5cb5a36618505e07e664f616711a0c6fef3cce2fe8af714f298c3ed60f998f)
(pk 9 27 0x19e1259edad5cfc66b7b9ca0d9603afc6b5597a25ebbad8f0a70b217aaf1859f59b24a5380fcbe3ce5eeddd0624e315a6d064f0f8599f799d32d7bcbc4ca05a145dc2f559d3bd253c68b6716eebdcf938526f497f5e71535a0c3e9d66ad4e71b2ccae2eee33ebbf11da4a0de5565aacbdc7f6b0139294599e3d05f4f08469d1511f1af499ede11f2a8c5ddcaacd69bfb0dcc697f4cab0b458ec97c9b2c071fefcca6471ab7d85bc5bde77c1f1aca4fea346aaa93c5069b1cf91ea1d2d9191ff679e52d9ac55dddeecd17767cc910e2ce6eea459e799e65029d6ccae7a9636f99eb4c6e49d8d14c18b51447aee2745b7ccf49994b207ed9951ab456de1875aa5ba23d6bbd96874162293632a2d54e68a7945edbf23fa3556a333b3409a15e7dfcc05a3e3422eee2347fcd9f631bb938cb7dae31f3cddc4eab1d3e789d465259f331396fdd8d3a0f884604a4eee9d389396cc9c794e2d66ee55ac853c429d068b65b29c68c026ff7069dead7219bf5d690b1e874e66cc47622bb97))
(br 192
(br 118
(br 110
(pk 7 25 0x3d406dcd3995b1717f55bb2c44b41646991bd3bed34edd05cb65e5afbbf82e3fb7a28646fb78516e355c99a5e66bbf2e9a51a75b5bad2538ecc4ddd641700e575ad90fb9eaf8745a692b2ad3e8688d86b5cf6bcf951d)
(br 166
(pk 9 26 0x4148d9b13bf6beb95e7349f64dad72b396d09ca7f78252d6b730fb99f79a5dfd2fa0c088dc2c464fe9fcaeda1081378c98ad8ac8c441fdf04d7b6fb339e4bb6a4a6c5194deee4a74150e88dd4525b6d98adc450eec936d94147eb2c7a9101cf5c6cf89cd9df3d4be02455f5438a74b8cfe6f68d27a7ab8912274b8f467090514e6f9cf54a7159b28315bef15ca2cd4a5dbe22fb0881192fb14c584dfccd6f1d7d8d9a464bec53fbecde0ac0ecbc94e235a45eab7f873aa57a4075cf7179a871556ecfa2d7e2b17c0bc9a44efbcb1e62233d7dc44ee7a3a6ef36d91a4fe79d5c146979c262d6f165578a414b48ccd292b3144a75a6f7d80e511d6dafd16574ea6d0ae0c32c5e57446759b7c053622e7bddd660e35f656a8536548bedf6c8aa44a2c07715fbaf2daf4e7f44eafb7c4462a694dc47ad29f99ead229198fe550ab56118d2adf64634bacfe646b6f1a734efb799bdaecd509c14fb5922aaed80f01e464a7426838e807abb8b7cac474ca4cd6613316ca35fd67c9)
(pk 8 24 0x3ee499f1a03b189d1d5f88a13214354397c4a7d3849a8df5f9700fc4b71bd2f1f56817cf34eae1122e2f617b8b6bdb2cb32b953a0395d8f4efb474112de6cc42f475d32ba759eb513b9e125685f0a86adab2495b15b2dc43d7b3c2753d564b3f6afc452f237dcc64ef24199e677ba14d15ab974e5b46990f57ed3b7d56ae21357e79c51b36017ab95f6be14db74c4ecf99ef357bdc45be18bcbe59874c5328d3e2afcbb77)))
(br 53
(br 103
(pk 8 21 0xe32e69dfc69c0e0bc6bf33c767132c692e0be991a63178e832fb4b8bb0b905c1659874bd2d37a5cd78698de955b15ecf4952e36598f8ba69799f24c64e4bdd95c933f62bed1d73c5cf5c6b3469c6ac5962e99c65c176795c7bbf1d8647c7152724495d7e5a1f0391318ce7f32fb61728e59267b9e46b508eb3a9998477619d4a114f119cc665ac9781ebb33c7a31e19efe6093cb3236237a2976527f1f2663b9738b19f620ece8f1d9156ab74b98815f18d48a6746f8f059caecae678ac04c3561159e5909ec54f095f3)
(br 181
(pk 7 20 0x7ace80a935faa3a276f8c5e60afe39b3a9217abacc4fef7476ac7f453cf942c9828b6fa5c62f72b784e37c73118d1697ed67b5714a39e287c5b41fb25496d6f4351d329e62d526572e9cc72e01eb19dec5f4bb58b77d7e1bf0ab8163dcbc7d7f844a5e6df73dea8056cba63de28de3f530b5562b021f2b857b26be94527af28f58f6f7582cd207)
(pk 9 25 0x2b80aed1ac6972d53cf7cd2dcffca7b2cd1a3e00db84635ca2339320f9e62cbfe34baad08648f5263720fcb89ef6bf0384f72adcc8df1e10f9a5c9e9d395237b486fcd6343ab7c52a67f1f2de0c32f6279199a62a9ab74a4794958de37c7acc7ff71071eb0aad145f17c5cdee998eed1abf2360a221ef4a47cb9539b23dec098d85fef52d1174dd6c6024201d4f3ddfa25218dbad1e7b79dd313b0b933b1462525f91cccec292def395f8c4484c6c636627f598dec638a18db918bdd2bedac8d578895df6c6cd2ddec841f7a9ed76ab4d9920dc8e7144f5ba148cf5578461788afc0f7a50ea6c087b6762b7d5383ea5e6457288c09ad506728f5a2cb5c65579ae0bcdf832c9ed9603aec44ae2755b1a2d7f2e08fab2d680bd5cf4795d7e9e79f28ac324e47d5866348a37f1b5853e6e421522bc53fa8d00ad62b7827c6427be92a9d57f635ec80467f337aa7231aca51ef600c7a35e6cd62b94de5227b98317d3823e53188d2ea456153eb5a045101f30440d587c418135c68d6f60aa9279ec46abc505d8a595d889ad3995f258d3a638d479ec03e61f720f91efe27a97981dc1)))
(br 209
(br 166
(pk 9 27 0x2972922b1391479f18103a11bd277645fcb19fda2fb2a34678eb8fcbac5f5fec517e5df62498db58e453b2fe2a3237c82c3a84ce40eaf506fb62aedbc55f5d1a6f0e74bc9de915516eb09c548df32bb173e7794ec84ebe7f3fbd8dafc1133c0aa52bbc135d169b636caff7c233d71b640e629b24e01ffa1cebf6b1bc7a2b2bafc44073fa0ad98f0bea593513e58be72c5cb8be47b787ad6f2e54eb9e7b9fd8f6777b64ec6c8d57f7a71e7a707eabada37afa48bfcf329ae8eaff882b7b119a53a7f0a719cfee7bcf14c5fb08e34eb77a6c4d016f114044a79b6f98af683f755a5c11c1bcdb8d66f99ea5cf5d80a6deec4fb37aae3c305bea47f62691588c8979bef96873d287462fa88aca5d8c043391aa731aacc8ad7e08e4f9d3867297555cd8f2ce449fdde2b015aa3457cc234157e9b6f0b2cf1d3d6f42367eec234db912eb292e282ec84633ca79017b4bee2eb79a10454b10dffd6c9957e84cc736bd729a4c49bcb8f3fabd0b2a64a3aef4eb64792e3d7662449157f3f0be8e9190b2c55cad94daffec47489fd7644b65d6b731395fb5852be2777866a9ce46b0122f2e78feba88e324e298e5c53b255f9bddb)
(pk 9 27 0x3cd7afbbd72889eca58c4e5fe2a02e9af8c8fed665ba76c07e0fcfc96c72e7adabb11faed3c68579bfc572705809a77775d8cf2d5909cb28d3bb81ebb03a69dc5e7775dfa875c62feff3c5946bd37b6e3d95d6e33d6afd1abb65089f5d6a0a5f39313ef95e6bdb510684cd6f497aeeebee7925f5d69891a169717eec928d7a52e0b73d05fe91b1d0b29b57b0d8509cae11e2f492ff74d2e6505d0e3ebafa5e7b7ab18c96eef797d8c9392edee782ccabf4696d9e73e87c508bdce52e1f2d4351d16bd452bd22779b9ef6920b5f97b37ff116c46717775a3b1eccb9ebf33c5a163bbc68461d19f2423015f23e3a7da5f7633c76bb478cb1a3a1ed7d8e1d0becf6505b9e63e2f34fc52eb2178d637cb2178048929de6e2f489d6a126a2cfba6ffd39881f59b68b7b6beb85852a163a86b2ce66c2246ab99ed7))
(br 79
(pk 9 32 0x60e183fb92efeafe58bbcf4e79e747fb6414739acfe80f92b64492feb3cc6164bd7a90da7b85fecf74db797a7673c4e5aae4bec9261acebb0a867b7dc5e0bc09802a1d05cf4a1efa6ba15fc4e4f8c6fed6f73796d0286b121b067b958cef6291f079deb8b99e2abd2fafea4671527ce6448a675f67918e37db5a8d84fb5db13e3e04cefb507c060c1f555bc37a7cc57bf70f6a5166f634dfefae0b4babdf6b627fdcd6aa87e6dc82e1fc5de6f690e6835a81313a97ba34df5618ad4fb8533806d9edad5619bdedc27efe3b5f35a3456b63d4bbcd55135f6bf378839148927adcf7ca6f99c4db3bf875c66501c39c60d7afc0bafef9495fe45fcb19ccb8a3feca487f4e4935c066cb9bd3912d9170269fa757ae46f3bce4769e1f214fd4fefd13d57e546fbf964c15ffb9de0bc76f7296fd58767a7195d2e2794911eafc3eabb62dd3ca2f39099c047a9f8aa5cd6f227db5f87d56f60daf7394fe0cf39675e2ad9554c7eeb69ff299)
(br 190
(pk 0 0 0x0)
(br 232
(pk 0 0 0x0)
(br 124
(pk 5 10 0xb635e32fdb013255f92df13c8f8059e1952f3)
(br 88
(pk 5 15 0xf335acc5fdd7e6fcb93e449156c4e5a5bb73602a7bec32de2b)
(br 92
(pk 8 25 0xb8eb5b315fdbbbcafaf31572975582e465e8aec179ce2bed56f37145bbc731ad979173da4655965357bcc4652e60a7935ab8d72e4ba282ef32955cee9c8287182b5b1b96ca1a234d29143eb4792df59fd051e9143e6735e9ded71b70976b5b594c9eab4ee9d760bfabcc175b918c96f34a7585a1a3b0cf90211b15e467b5c678b8f4b96b14bebad14a1a732f274ceb75635baedcf516b5abd766531f9112237957e2a5cc7568b1d9959315e4755bc67f489bfe62cd79e616013bbfd8a6ac97b1a3abf972dc7c69d9cefaf7dc28768d86cd8e4af290f82fe5fc9f1e99d6e61294badf5bbc8a292a2737f1ebca788de65ad580b10fee334e5f225e4d7f6c51396456622e759feecae27cf56e3f964c8065c52df62f99e68a29abf7)
(pk 8 22 0x1849cc87d962cf4c17fb33c457e0b32bcd569b07f8873e6652f88f9d34888cbfa93cd6cdebb0155b13893e1cef488b58be1f34e833fb7872dde4a6ce9f178336e8fc641936de2e4db820f911bc17836317e6d88ea1ff30de2ac7d5c691a6b294b8a80bed5632017f14d4569b44facfb83957b1bfdfd6e5bdb7db596cc9d48a5bfbb8bccb72a579bfbc729f5d64fbdad38c93ddeb6f75271ab15e2936197fdb72ce9ca53e20bb9158d22aa48315c91ceca1af30fad15cd3ad5d8c1fd55390d0b0cd591ea4bb8296e33251d2df14eff785))))))))))
(br 184
(br 166
(br 124
(pk 6 12 0x720b15924659c5f978e59e975f8cfbe47b7c8731599e66b53a1d58670273e467478ac04a4e7dc42b3f3)
(br 188
(pk 8 20 0xfb27bd4c1798de035652d399f8b2acc86f07adaf0417b4e8eade295fcf055673598a1e33d417c4c727a34ac675f0550ab9f8eadcc4e49e5939cf43911fc16677a4f532b8bd2f37ba3ef39cde5ac5038af0bdf31ca45662296b0f5be8d65e282abf990ad15c47fe73845e08e7d6d943b043213e38aa71a055b7d8cfee715967c22e3bdc658f7c8717566fa875f496290c7de1817e699b2c29d8a32af8058bbe6397fecdf22cf)
(br 220
(pk 8 27 0xa05fe853e773c027d7cb672362979d8c26ab6bbc07477c15bbc8cb11feb7de4c99f2fbdc3f59d2f2ee2b25ef2429f03a7f10da96e1403ad20081d1e9fccf15b8a2ddf6e4bc7a81d5f99ece60a19fd438d283f4653f46c6d6ff1f5c94e557b86c6ffa630af9c7915d4f3a8151f5619002ce0752f432cba9c8accf6f3fa3cf2c64de8f7901f161337c53968b7787e96a185e430abdffad613de4dfc552694badbbd564b9900eb79ac8f2d010bcb6f3216292f6f359be17bbc7ee119c4eb6a3ea1b9e630bccfef912a9c97f10a73fe639e17ac9acdf65a1ad16c26715f08dbdcde5637b3ebc6b7598fdccf559efe7ec2ddf03dc516b65f67c0725c0ebfa2dcb2bfdcf5a1cdf01d2d83d9f0cf39d168ee32197c0556f222af2732dac5af57965ba57281e8f7bb3ff62d435b6fc7)
(pk 8 25 0x2d91ace726937bcc7f3d3ce676b3eeacf3458e7ca5d8a85c2e522e3e3a32ef9883d5e3ccfeb64a70a7435fb9191c5ce11afec34a3ae38cffd30ad97940a59cb1e64bebdc83f6180ee6d2caadfd65c7d33e77c30bc32f7cd6e4c4554305e39651d71d9ef573cf373e4c0f059cbdf3e4f7aa2c55758b63479e3feaad2e3aaf9acfe2d628a7cdeeef31378b5eefe33b59eaf70bebc4bf3ee7f12874997deacf09d8b7e57b8bc8aa7262a1d3333d16ca25c0ebd55646ff628555f5fef8053af725e8eb35eede7267e2dbec572916d62a4f33ef7f26798fbc57f76d))))
(br 96
(pk 9 26 0x1f62a6ff55bec6080b2f1cbf6265b3b0abdde253c78b42ab78defbb6715dcdf03dcf5f4683e6bc503a47d7dfb92e5de870160744e8faab1df824690c14e07568cf5f7b8478996c4972f9d85e00e384e4f4b9051f3a9a456025b1e4ed598fe438812fe3db0efbc609fcc72e9d155fafadf55bdd8a3f8fbce6479dbc05c47fbf77ad87d8db43f93dbe02ab00bcbac5633d59bd96bee3ad17ca8eaddcd631c0b14d2be8a87c2ce7cd2648a873d7886b22c435b1f70075bc16c618bc7aa1cbe8b75f7855ad2c6f1cfe9d41455849eb535a4a62b7bbbfee48549e5be09770bcb46797ac89f7d348eb96359524daa746b8f3242bf860ad028b1af888f015a27377c716b16fc1f8d31cd6329d34b2cbebf4589dc432b6496bc5496479acc73581fb0c8defe35d4ef3ee2756d1cde4c16f990be649fd613635163d01ef03337e3958ce9bfcc702cfd38eb4f07edbda971e8df038dee4ed596fc8ceb663655d0e016b717b)
(br 66
(pk 7 17 0x639598e3204c9e62fe79e9dde378c8893da7b63143ee863b235ac8dc73bf347b83c2c6b591fd48a4de6594a4fb93fcc521163ca4be5c4bd7cc9e6cb495599416277def8777ee233e44e31e2281caba1c2287bec20b1be340b116796efc939635fde2b77)
(br 108
(pk 0 0 0x0)
(br 104
(pk 5 16 0x4385215adde8f0bcddcb29d63bf8ad5642a3434853d17d7)
(br 216
(pk 9 24 0x26b49dfe4751d585e59a864d6705934feef2ee97437f51e59e1579907cde3258dabd259a40a558b45ddd6de3982e269b633a934e64caef4b80bb71e84c871d315279e38b3bdac9ea102b056ff59a10c11dde3e91f5a59c6534b986fd46d621ade38c9e58255bd841fbcde4f3bcef4e6fe2b27bce3c7f6b16df85b56325b6cc97bf359dede4fc2048f00949948fef6293ce356df3142d7ece5b5bd2e015dc7b6b15c14f346c598b960b4bef24f81f70f9ac038ea30ad4b343059c16c77b889a4851d434be642dcf92fe99a7e78b61a6b0599509a3a42b377b2ed8e2df7e2bdbefae0b2cad4765c8fa9c8f2fdd4053e145a4930ea51ece2b2a7ba3de44763d8acd22b95e4bbaa751b43617bba579dbc59ab16953dcac9e6b77fd88f5f933b622ef79dfcb6f64f49358c9cab6f759996c1cc532192966d2dc7d0cacc4648ded6ce4ccd39961d84b7c85b6f65bacc1d0af2f39ad25fc657739ee51d5bce8b8b2cbb9ad848a97a3669eabe8b4977f597bb2d6d47844cafd178e639651d6297c9ef39ad27ec13)
(pk 8 23 0x51631bbf5b029a53f63cd6ce8b4954e22d9f092eb78e639bcac8f31c8a0a5a4fb35247c674f07fc90cd3db423d63cde2727d9af25a0bfae1d5840f79974616a3cffcdad38cfdeb311e1f60fd72db4afc44a34587d6d8e5c5b8e33a2d7e8d790159a1153147f97f73231a8d051535a2c3ece92e2c24facc5661f28f18ccf9127a0a67a66ce2abbed864ff8e219173699ac1793ca7822ddc9c5533e3a3f8feb3c797751b1c87cd487f8f27df5c54844f1d5fc84098b24c2922735855bc66d867c8de2b217bfd91fde2db777d93df5e8e6ff85)))))))
(br 180
(br 166
(pk 8 28 0x4585f6fe282784f1bccf32b0ceca5ceb6f7233e143284ce5fd15b7de68d8f27e398f2105eb77b0ac84c1c8c8fe51ebe68f6f9a5164501151544e4f7f556b6699e67f4a8563ded0ae525e7f75b0291652b64cf15a3edcc62b13697f29c9e4621c7bca48adbe596f137bc63725f3493c462a2b1adbd2e1c9eafe67a9379adbf8a4a746a197bca35816223f4e6f21372f2b7558c92429c56b215b121e5a5c60e3262cd13912b715a3f944d3dfb9e5e48d8d9f4b9c146a75849b4d377a1379ce88a9fc0806d8c60509c78b36a3c81ab62b3443468133d055b4225dc9a6df6b72fd869dbe2dea6b426c5313daa75bbf)
(br 185
(pk 4 5 0x99b28c988fb7c3b7f)
(br 151
(pk 7 21 0x1cc946b3ed732beb925bb98ddeab2772b9e8f166134285bc7a7b71df5e39c3f8ac5487bce7cc72c6460ca3cd391f79bbb2cd61cef30bc3be4a97d7165ca3d8cf217adcde6b62df0d77a13f0af855488d6635d958c658d05e855bb9e3e2347ccf6310afb7dca5b4f1c91f6dacfeeffb)
(pk 9 30 0xf69eee7e31c959a737f7b944e3d2787047cd6f74780a871ad7f83e35da78f7f07cd7d28d3b7e7c8fe5fb23ddef75191fa7269dea3479505e99a8751b7c8a62396f0f88dcda2dc3e6f6ef052d9d846cf73c33cbea391db9e2950a2a98a8cb2499cc84b63ef6adc64d6fe39077ea64d68287d29cef7289cd6724f909eb6e33ee47933f50ffd897b79ea64b685cf1258f929c54d6d30a5c8c9df6e26a8ded14809cfb8e7ecd3cd3dc86b663c62d6a3138dee473f635db04d77c461658b3ecf12f32d7aaafb4282f5b88dcdae78f854c5ca1ce275187c4672a4f72dc788d6e770c01231931b973d6ee53defa13c789a605627d99e3e7b62c771abe06927afa8f497de726796f2f5f15a5c5f1f6fbcbddecf7ab00186b3eeb32921394267bfa8529335d66877d721db51899c3375ed499d121599190c4673a716d64ddda76520af708f4ebe397bb9b546f774266f4a71c8a5bb8df6db23b4266527bca8cc4469f274e4856627fdf34ef3bc56cd6f6991e87ca73cbe11826422fb97b1cc68e4736a93289493c9d5f598d765269588e5ed46c2a09b9e422305e851ff3))))
(br 166
(br 165
(pk 8 22 0xaac1655c6b7d9f6294a6c4be5b693bdbdb20172652db58d65ee29976c56998aacfaacbd0b329571a46d79564601394e88fec5f690aceacd63bdade60285639c563add5eab34b65de55919e755f989d02f762b6457ecfebddde26af5bfbffca188b2dcac219bda015b677780509fc03ee75ad59a7f72f9c6f5b7263ce989e721db55a908b49d6f696e39b5a8867ab419e7f32934bdd8af67d8df5ade22b52ad0bdc03e71562b35ca11b93d98ed611ce829d7a235b111562d90088fbcd289)
(br 237
(pk 7 19 0xce392a6998abbe6b0ab7d7110af98a7afe3ceb769cfa2078161276fa3d67c57f66f9ac9c2b393fa285513929dcf5eb9ce4cc8b887b09b2d9f1fdf55f7dbc169ed9966591a4e44aee2e796d7d9f1957b0433e456744c167cf39aa2c8bef02eb30a921b387bf3050c948cc7b6ded4f2c77f21311b611a344433759fc7a2b5badfd8fe19eff7ab)
(br 219
(pk 9 23 0x39015b16d6bca2407938df8a1e857bf0c5b5a42597bb040b4271a6318bc02f66393a47cf3c8c9a5332255d0e77f98b7dac2d591d5a672427b7bfa96ec7219ee162b07a748d6907a0f5591ad2642703a13b045faf1d4d207659f7439253579f44d2c5138170cbe038ce4d4cd97ea0135982231577b115c4e862b115bfd1ea27eff0b7d7fbc407943fab9e4f9129d02af62aac23326900b79098f34feffb6192a65b90cadc0989ab563ba885565af631fbffdc235b8517fb9ffdc9a8d7672afbf4e8e982ea4da77b489a7f2d659ece7958b789ae2231ead6cde0f08e74c4028372adcd27b31f72bd5622cb34409ab4fa91bfcde27f3cf760990adc8ea11af988af7c7503fa4c701ef05f604156acc9e0b4826ad6431eb78debec52adfc875ae2b826b0c46d14c50393332b2c565755a2f7c3271159a4feb535aafc131394f05539c68b135336584ebfea31013496eaccf9913dbc6f67d680e62fa80f15b99cc86576327b8a35e46fc71101cc5ea7bf351)
(pk 9 29 0x155d428786ea46b55b012f9181e6b65fd968abdc6b6388c4ecb50e5dc891ae422a1c9df49ac894f1c98e468a3911f7f8ab2af1e3a72b732b2d6d4a72ad4395846d3f8269ab2de94cdee324a7f50ffa6af55abec5404e46456f735b5c725811272b995965f57d0f0998e73b21939799ae33d58adec14fa9a4dec565a89e645e95781cca711305885590dbca56d330af988a759caae2d391647549bdf62b2ff11a1c4f6b38e587ad7f39c0e00f1d594c54d62b05ef56594b04078aa045207b111d2757b2d4398b1456d7fe84ff375abd9f6374af232fb1cb79ef7c322acde6028adde4f3dadc089f2301cae6243522870232526218bcb5be705fc15409158e526b0a73798a87139a4c1c60c5f8a129cdf5e074a1c2b9a5f30d346c3e79c804e73e778f7c76f9ec095ec6e4feab865eb1a63f3c751bffa47dfe7dbd486628d22aacae4e7f6280e609dfeb6d98ac627be89826f5b4cd1a7be7cfb9d3dd8865c9ecc7cf138677c07f49fd13943d796ae49e609bd9fe2bd0b))))
(br 178
(br 216
(pk 8 28 0x794299cd2496465b5205c7d00e995c51f58b37f8ca61a521d02b9b4023f499990eee17e08f773dccf4e46fa81e3db3d2f1c7d5be07a5e4c5e3233b3ffa5bb58a4fe993dfb832526b345a741454eafebedcace33fb96cd169edc579a348be643e7b35b0b894ec8d3dbb9456016b297b852d1a0c0990ea19ada74d2a0a8305c28a7641949637966a53d977058ac22d2832374414d02c7d69c523f5cda6782c8af04f252852db80bdcb6d21659e874440f6fb4ee78ca1b388386e6dfea5e14bb38e35bfadf192bd6feaf040f69cf3234bc677b6ca1)
(pk 9 27 0x49b4c8071edcd37290ad5f6f3278ad461a4d50572f36db2d8b765b7f9b71c549e9298f96e4281339a56ae57f394f3cdbde21a8534aa4298519494deeefe4b5e8a8d9cdbdfee5b8267b9fc9e1f2935b1e0c677b3ddcb7012163f36b4d53341918167159e7a42c6791a1316e3edbf36b4d42cb3da6afea4b337ddce3e096ea51ea16577f5a6b6d2dccce2cfbddcc16fbc15b509c58e5befda8b28511d581fa19aa58569a83e814e4bb8a9406dc69e1a1d6c86f86cf2b9a48759c03ea5795599cc918a50beee6d08c84f4e67ba62a89dead901d64a94cf1592588b7c045932e41624b2c9775be69cf1b356294becdb298a7cc29c16f61c88a19149b5ed6f8aeca6e6d35965caabb515bd00233098058e69ff50569ac2af4409a0c570598f09bcbdcce865921ff49b5e09df076e15af5055e8a0d6aa402bb96ef77994a0d46f63797fba62a502a2492cced35732f))
(br 151
(pk 8 30 0x3c94b928c3f84450c7ca5be792d09af6d5cae6d73d062ee590bd0a275ade57d33dbeeb344562bf65b4f165f6454eaf49e2666bb6e5e91caf70b38e5841f35b9ef5228aed96f1d06c42263aef5615b4e4d348bd869346b9e693f98aadc42cc76f18e07b9f5e6b6311271463ec27f3589d06bd3493c54f49def1c54a14de61677789a73ee236d8fe0b1393df6b6929ba569d7d6b1bda467ab2faea2aefb727e526714e6b9417908849d06e7bdc72d6ab5bbd8ab73c895654cfcbcab676f9bcf75ebf8e56cca672ca78d32613a1adb9e3a99fafbd9298fe4bd7cf7929ad88a77199)
(br 139
(pk 7 16 0x16c9c83722211f96697dca0899c9ebd058fb189b1a63af7098eae11b6c89d6ac026bad44d558ff0bee11adf79e5def60af0fbcf641b905ee55ea4c7613989e8ace4b27b0538fa8786e56f912757a72675f2d89fcf717a82f55cd283dc6cd38d5fb80f6ba9)
(pk 9 28 0x1438fafa83f2b73493cbd6b613d82cae4557886440ba62af9f8dca6f1150d57ee5b232a557938ebb75b3d30d2f5efa8bd97b939e4298b3edeb777bddc5e91381e3edbcf4e7bef19f68a73d3c87a7182ae77b4846377723e1ebbcc820501b6424f77bdc62d667cc9a48885022943319da657418c13269313f9bc67f7ab1bc450bf50895605deaf05bd4e4b78deef71a0a7432f42c7a2701e76559ddc4d4ccd66794bdc76179df3a05d78e4c95cf60a7596fb29f6f569c4ea1dd31bcc96c89d3679eccacfb7cb2d707f230e9ddc6b86705c56e2a1afee72e55ed0e33953d3af5ecdf7aaff1e77f0fc68455c7f3dc09153a6b0fb1cae23313910bde31c8c8bb8135938d7052cf86cb3af955396443c71f599ec03c7cc8f68d4f3da67a75448bd467c62919ef18b3e276918edcc4a80407b5c99b38aa7596b68cecf32dacf63772c99e5ee6d8ae3ab4e8314af77262e5135dede31c3f6c7a726727a0cb263e696fd41f7f21ab8a807dc23e50cf0c84f6c6adc9ed621effb5f))))))))))
(br 164
(br 151
(pk 8 28 0x7580d3eb92fa45276ce3c4ec38541379ca233f79df061363e9f50d20a0c09b9a3009b95dc5dbb23e15ca01b11eeacf3f247b7bdc1e9580de5561501aee01ba2cd51e12d8ba565c7b495f51a6e82d874bbed6de5769d1ea7e89ded6177aad3cb6d213e3d2e75acaec75cf9bf566133ea95a6d88966abef1ec0c8c6fb188d29bede454e46f03274eb650a81a35edb654ea3395ad65b1d7ac0b3947bcf9b35d311018477c4fbc42a16c641317280c56f65a816cef2f7275c8a8ada701f9c4faf6890ebcd67315b37441c22d2f7970c42723e356058ac9ef77444e92ece233258dc672be24125fe455560366e126dbe2c9ed959e6301dda9)
(pk 9 26 0xba72e9bd4ddf1a3c03e67a7ec67e6d31b0497d59eabb8bb9663d392f7a6f4f4b2ad4e9ec823b3d26524e337750e7b4e9bcd63774d9e8b1bcd665973ec4e0719f7e479d627f98ce236f1cb592ec7f67db3d68e7c80c6b019a6f7293979bbb9ed3bbe0f9075ec884df9b383e56f48ce442b5dc05f9994a59f419a405e5c817849b79df02d822c87d1379b9456de2759266ce1f51b1809050a5d2d11b4fa2b3185919e7ee02ed965ac63591b82f34556c3a144662a3375ca064bd8de4de625d44c60ac889e988dddc226b5595606654972bccbb8448dee33e10af7d47a732c165d27b0ba77e0130aaea0c67e9bdcd2ab4e9065e67e814dd00cdd8c69612ee520b79fa99f65df805d3df7b0dfd675959ba4f51a7454dfab2da9358b2446ff797e2bb017aeefb09ef494e89a6ccef31ece5d3435ea679267deaeee5f9bdf6276519f763bb8eadddc4044e89aac94ebf1be0cdcfb7a5e6e2c6f75db3e270b8d))
(br 124
(br 139
(pk 7 29 0x13c3e559af0456cee4df8684a17aac1f62be89a6886895c259b0b7c4a86afacd14a92519f966ab28afa5f5b3af7b95ed5d8099ccea8cb33a9ca1abb129194672a4726cf798ad8475682118aca4259cdba478ae0c778197d84a43d6112aa63eba291254b34acd322fb905779dfee751b98a1)
(br 122
(pk 4 11 0xefab2fbacaba331714b8ad768d01)
(br 151
(pk 9 32 0x1e9b81b8a3526c6f39c14e915d6415e89d5ecf87dca68a8d89d6cc5633b09a49ef697cb23d8f294186ebe9d40683292319cc897b5835c920bce9e6913c7dcace5b375fa0eb3eab1881bac3752668f4a26eaad9e01959d475b39189e3495c791234eb99b645666d2a59f9156d5e7547b0b94fea66538ca36233ae8cf24a305ebb8673405f465d20a13ced9615589f25464eb3c7a42b62b31b7ef13c9dcd57e175bb34eb67166ceb63e5b66a0b4ea1993599a8182b4f8313d6d3a8a15b3dc85244a750d778193dd65f57888062e05e314b493ad63a59f4ce6b15a091f563199f46abbb1acd34193c847c6751b5dc90f3cbcf4c8ce4f1587ddf6e5b2137149decf5b358cbac2eb3c0c652983a4befc924e0b159264c491f71af0cf922e3594a4f186e67b36ec4bef4d3c90593c2e321f2cefc4e1395a4c95c95)
(br 135
(pk 7 22 0x1bd9bbc7500f8db6f9dea3253bcad062dbafb4b6ef192a6331b3c78450f34c4422a6f49955fde273759c492ac76e2241df9df3a8d27b792e2862167a7d77a6d3a5928a1abd2eada7e252ddbaea5b9748d37436b1894660d3c63176fc783782b8aed881)
(br 123
(pk 8 30 0x335464ad9488afa338df5f01cddad3a2a3099407374e8a9afd492b2499984e674e9643799ab8c6bc2bd30dfad46451088be7d11a8c7a9b85d9c9f5126eb7c72ae013933bc52606e4feab645ea9843b33375fc61178ad9582eef51b198caa66933d194ae933b5e967d5edf4e80ba6cf02f33c2733f8dc49e5774cde345d50e2705e4ec6bad7a89b7dc5a786806fc28e49880af8f69b85cb2269771b2dbebfbb2ec922e225922bac67c62b25fc4e2ea49868be22cf46afe18c4ce5bc919facea19ebdc8851211a37b45f329324c5f6bc60dd7ce99169d9ebf125afcd3fd71e97c6e67c68ce6788db7502b175aa715cecd9d34924c2f4bcae77af9d44db3b905d06cf017b39a767e30f44f6333fdece68988accf01d5d25)
(pk 8 26 0x1942932b58ab369d20baded1ac94d2751196e0425720bdd86e645166bd53a3147add3a42d3bd488436e049b5d3927d2a69dca42a36154cce64196725004236d26eea3951b1b7cdd4788c3726dd8e472e5370dcca95f00acc7af687a464967ef1ad771a1100f12b958aa52622e42691925c7d461bbb497ac867e23719caa431732a0834bd361097da0965cf41757498256905cf4ce111fc6115f95d1f5de273aaf55287a6e658d105370d19ff50584687349957b244937434beec469154d9e1192f3399e544bd9cdc234db659ac2373172a3c87bcc607eccddde64ef29415e7026628f119ba1f612799e4a5ba5e33c8c4aea3aca9bacb3a86e643e8d7220adc469b5d93cb76225612133c0af84a690f95db))))))
(br 188
(br 52
(br 114
(pk 8 24 0x455b032188b336717719dd15201ad93c4a04b7ed214cf6f81ebb714262573696983bda0bcbb3f2df93880a16acf5129dae244a7d5d8ec1659fd81c9d18948ceea720b33dfd658addfe5d2f8ba8d8519d85017b7cc15aded95d7d55e3a0c6e9d7aaec4a3b7b47aa9d3cb72ef8443b745a28ea3ebe9a622ede1467688b56e529fd958060cc3e4e472c4b7c76f05d3355829d1b76e2571169)
(pk 9 25 0x2d82daed912f8add6c5f6f33abbd560451e89d6c09addf370d53818d6331882f2d77ad9a29d1be108aacb337c7008cf3154a60e0b5ebc82f35c363ac6c02c73441646b596f08dcec3a2b62b62c2fb3a8c7bcef5bc72d69d5cb71506e2abed0c4addda703bb0ba2eadd9c02c40c9a2d5c99c6d0876c06d6111f79b895ebeef1582ab4e5ddc842ce4f6b6f80e628582f9b32cd6b1b089753a83347fa1bb49df84ea54f562696ede2e39426b605cdaec1ca19b15aeddec2371e8be03288ad89fd4f146d8ba0d0a10cd98ae8e53ac23742aed6a832a2105dcbc86fe6a3604c17a1556b1b2f4ba85418b709a53a51153adcb458ea4c7026bebcec2bd75a0d5eef00619db97709a9015d6f31bb0adaec098fed288cf2bc0c05c8d7e42ac1cc715ab2bc9a27b48e54ec842549e16a84ce5d72511f1e8e40b1d84b1b05ea360bddbbd0a26aacead307aba9b293aa14d32b86d19cc4eabb269ad8e37b9f7))
(br 60
(br 125
(pk 6 16 0x1b2b719150a85e2904d06436f4cdf214dae111846836f186dfecc2f35b05e83196308ffa1c91b798bb22e14ac2ba1511c2856c743295b5ab0b1)
(br 35
(pk 8 26 0xf2137dc54a2523223189453b330ed7a1716ccdb8a5750a01b1266ef232d7dcc29d119c9d1f3237c864b6cef30cb78ef34af7b968b5ee671fd45d02c0bdca203fb3ecac893dc324cdbd163395d4bcd7dcdaf20b81d5e1bdd8acaf00f094b14646637b48d217bf6e2b3959a8d5311aa73ce89758a9d166806666500f095fe46281a9274df6c0bb2badee52ce18db018acb7537d933f33cb795f1bfd11b0ca5da5b11858c246eb15bcb48be2b79117dbccd2a2cf146c2a5ee6999a656e6f007856d0c656e05e4c2fb2319c47d67975e384ac42319bb0662385ab)
(pk 9 24 0x31becbec1113900d782d8a79f3348cede24b2f9ca914a895394a24bd05e0117112643b59eaca93511264296aedc9b3911a2876ba3ed0e396e699f6470b129864f55591bcc062d3d4bc5d2a037fb39668b844da34f3af10ec8ec16435dafbf514a89122eb78ed231644777de638ede46428531013772f88bccef830cda636de76a2a00e3fd80423b7310302c5c32377677f4de1b4d320c8d8e63c2a7e6356725d19c36a133b480a3702e1a5d2940b3b10813310de14556a72f30ed743b4289a94e399d53e09768632275ab4e84cddcae72172eaf4c7dc019de43b22bb7799c887ac868da5205eb1b2ddbc4d21bee852e8baf220d7d0a5115bc91204d21eb7adaac8ac4b6ab02fee6f05ebb4eada15b2ab288115b4c5b8a82cc98ae456678642f4297cb56205fe6fb2ecd870549d88c8534aade48405ea4fe91a733b53ace558f41617c508dbc536a55b7dd311498de072ada4c97a5401db0bae9de5f0ccbac521fb08ceff3a6dc58a11c291664de625db705cf3b119f79981787a5befb731013eb2d9bb86db53be14c58302ff703ef98b702abfbc7135)))
(br 108
(pk 9 30 0x159ad6e9324b7954a693780c4d5650deebd16ecf231b89ea34357bbdbe2af70b0d36a3732358cbfab1b2d46d2d97df6f30188465d75fb22e966ec23778de6406b6d957109d7a8c8a0b4fc6b6934dee423f4536c4231587dde0379152c6c36a6ff4d988c9296a9b15778ac52869459894c7e88ca694d30dad3bfa2305896743bedcc564526a2b2b983a182e0c629a405062a2571979636a94aefb4fa2d50f640cd39b909b15d86e465b936eaef5d9a4acd90b07c5407e608e1964aeaf0da97aec0632376683eb7864a9446d989f73abb33c52b4cb57d8176d063701bced62bfbb7703eba698abce693793ddecd012b96c0c876f5ee4daf4c963662ce01314d886758d4867f98c47afe63e9d5b96e5679b627af885d65122bc8aabdac9bef12599ef3b8b18ad3998857e6a424b7a59cc56eaf01c8a5154a83031d553a7d0268331279e47ca48c2d82d9e6c9e2a3732658a80665e483522b0dedec89e312b69c23678c6130dc6d2c6c236983ebbd9a2a676f17)
(pk 9 33 0x8aef2d79cea894cbe9f584765b26c7753a7d44a6d3a744f01aaf641664058cc1a1d007668dab1593d082f64e36fb3b18eae6c3bb646ad8edde5f7de39b20b9d0262b4884d7e43b6f0d3a1a6f7dba23b307024d00c7edc66d013edac1f35a6fd26a695d04d4d82f86a920cfd10b5746d016b369ae6ff0fd0b9bbae82f9b349bdb27da8cec64673bbc762b0f8c9a4a2f3729bc3694937478e1d96fb2e28742e1b4a4dce52926d1b07521a069f40a8edc0332559d8671416a9c7af338a787cc7f2eb7294ac6cd30ddd08dd46f2570b8330d26fb8c71378e9b419990f8f4be60f6e4051fa26296eed05fd50cb5fd0bc0ba95b8cb3ee2f75ab0d1b03ba3736ba2c9366bc286570bb4e33e921a3682fca1d9b89b4356c3ea9c7a4f15b721bc4ed5194b94e086d38aebdc3e894b569b382d4ce2b7929559117c2e8d15bcb94dd0a8e133489a2a82f6200819ac3eeb0bbfa1b5b252f74291b1d4eb6f79bbde4c299fd9df8e7962461a78b5b435e5468579b1509bb8ec4a52518d76e3f4417b118ae8137288d89a31231de465d1569dd8040362f7bd))))
(br 180
(br 160
(pk 7 19 0x3748f0b65961605fd80bc2f19452ea9c6fcf9538caf8dfe61d9bf5381884cba35fdb9736cbc2708c642cf46f01959e4733a678e714dd194b8ec678190b0b2d4843688ec841627174ac46c67bd6b560a68c8556fb729d9c95)
(br 166
(pk 8 25 0xf71b9447a4f4e82c09a4030593dacde0bd3f50a2ab6b72dc064d1bd6c9789d64738de6bf04d4571661269e7966994589ef56e5394d3320c65f5ebf24b1b82df631c239b6025169dcda2aab158cc785ff30193d6d56c2329fa2af769d48e88578596999740b29722fb4b19df5ef686ff637cdfc90d9e6332461e98cdde4c4af67ddf6a496232ad9e2b0c858a99b86e07be427e630ec41f5a739792c2331431915a92132c88ca417983f36846d3d9)
(pk 8 28 0x17a6ea1d9f24b2e8df0d7e54e67fd8ee34552f329642bda24f03213bc766fc4ecd9a32f39bb96dc6f1bf4ecd75946d48ff351826aba57bbc8c37195189b6caf25f7a5d72358ecdf23fb2135e946c7dcbd54e5d57a19eff627994967da66d38370bc979db7bcccacf5f25e1354672779193c765d5f0ed940367bdd4883a4657b933c546ff369813d9989b86ff6bf23618eeac57a34ddfccc47607b95f6934bafdd31384f0994a2dbe592b19f3cc2f8684deee03aaa95df66ee438b213eb83c0774d7e4681e76df2cf36850efb84d8c6ef0d9f8d1a6f2589ef319e5155fb7cb216297be59de1357446cb10be4dcefbd02fed7e2e88de6e40be1a358cb0b2d562b6986e72ca713417b08ac03f33cf2c1bac9bbde97d829a6bf62dfc5)))
(br 204
(br 76
(pk 6 21 0x20d5908c87dd350eaf4bbecf2d603379e62bb3e0bdbd56af3a8880f8ccdc4c437f2f503c528871cde20df82f3a82ccf57a4f142787442b737afa35ee5d)
(br 92
(pk 8 25 0x2bd263b33d7ee2221f1af1c6388b3989dfe68231c4eef9b22d58b5e6dd17477e3813161b7156826e2095d2ed9579adc9bed684d96af114cde4d37596e8ddf8e83a2a9315fd9f602e3ee4b89cc817988a59e339ac8afc636efb1b859412aefab6679d4178e05fee2cb932d360f14adbec53269bfc8abe9d416af33cbaaba949b4cc6e2779b64ae28ba5ba181614eb141f40f312926c0e7b99374ae0609c656e6cb7194118cb83ed31753c5f58bbcbb8aab7f45be3abd16ef4980d56f7fb850ce8263fd8c80c6772209480bdab77d89de60367f2c52550a33ae9beea20949babd16be0120ec354a8b7b9747dcd8589deee4dad2bc69e633db01bddfd3ab65f64fe5)
(pk 9 33 0x5a33d1ec2e2df378be652e0ae1ddf0c528796df4cddece628f782399d97987fb1a63e29f34104167f2035b2798a8d161fb71a653538b767babdc8f1054c284dcbc17a26f3410788633dca08ab9bdf67c67f58e5be9b67018827a61fccbb8e9b3c2f13519edf79b8a5d2faf10dc43ed05c5d66267c3393a93de967156df3a81eb57e72fb49e28cf9f2aebf0e3381883e619fdabe6e9de733af7496364cecb39c384eae1f7da5e18f6e52e54e9c99c67698ae47872ddca72a9d925e3ef074e6c847873b51f4d3a53a133118f283eb446398a66e38733db25f0cf873b43eef113152b22cb4f13a946cc4a662a3684ed4712fcd88deee761a6de9757bec25df697a093652bd2cfabc8a03a66b5e78737471419d26cc8975a0f19f15ee1661c61d564f6711715b523b34cc3cbbed6e2a390319c7d1e62f75d34e16994fd2934e574e8cfc4d30597c8f0e898ecc6f4277be8c6b1972e5579ba104de4f1d8acd6237d80b89ca1dc380de654e3ece1cacb10cdaa3cc3aebdcea3690a306dce4beb519d753af70fc68af4d8c8ab882edcb7b5374b79d2933bdc1070fb7a6ee6d)))
(br 174
(pk 0 0 0x0)
(br 216
(pk 7 23 0x590dc3f5f5c5dac643ec71554f6ea32fe1a5d552dd770658e8689905966b675350dca6a4f3a87d538a8cf7f86766d00edc052e338fd7d71997946025619e052f158f4b7c729aa0f6441698be653b456c75b2ee5919ccdac777ad87d539335dde7b74b8cf5b158f4bea9cb7c7d934d1384c66d6398fde974300b1d96a9d2e9a515d934cbad105281b74d907996d934c9437f7)
(br 108
(br 122
(pk 6 16 0x9b6fc62ec53cf2e13518af172a31fe9470cae37cb8c805ebd1f09cdbce1b5460679b4c004561342698b95d1e833380fec4d8bbebaf4a5d4171a5)
(br 244
(pk 9 31 0x12e65fd79a8d8642c565777abc10e59445c26aeb0595d06fea3d3aaf056436bdfec42b231bb96456af5556a79b165e20f37f89d119156d9a226e8ba0fec5457a1d62b68985c55f61982edcf232ff4416388595ccafb018b94ec955f51a8b41d43ae2f2dc83a8cbb82ca2df15bcbce107eb2796e09bbc31b70319d4803b78f3496c073a314176e5a8d32190fc9817e63acb444bf8a2750e4bf195fbe65c592f79e22799da64bb18117c4404076c2a1f23ed7a77ccc5158176de68f0194ec8cf5b0197c05de2b15fb179b1054e95c1f62647db9e9112ff74d6cca976296e4560ec5f60bb151afb09a918c5da43a1355912f6f33944a57c56f44220e1071f0eb1f9b172d811a664324e00ec40c3590ff4061f07cac629bcb1a6bb6a0599e8d8c5972632c3ef398bbd7a2a2b33b4d1f546ca35f79946071319b406c1ccb3ad8a90eb17673127a8c5294bfa0baeac6c1f0def31f0b02cc913190330719fe4d602368baa32325)
(pk 8 29 0xeb1313508db398381e8f579482e3acb85f0ece0ba0ad9acd233a125f464a715e2e675b9d094a51f62ebb8668ba2cbeeb27a3ea8d9cd276a4b08d8260bdb9f63594e5994ed679129896d47501e4ab78f00c176733364d85fc10ea417d9da26a34d9d3eabca42970f529870daf3a735b95d6cd297017d9bcd32b2d45661d4ec8c73614b87591c7c80bec660cd93a94bc8cabc8c11b0a4d5d4545d2e572c9f684ddc237459ab508f2c75fe826ac1cf0626412754826a2db05d52f7f46943accca457063abac54a484838829b6719b6f5ed937)))
(pk 8 28 0xdc5cddde6678ac2fe380c086d3c100ca9fac3ec779c2619535415876731e142b4655b1d0b37f82e33ee195a91632c727bade604038f86ed660e75d934cf0546750daf33b5eea9cd35d7368cdaa5e7ab113098896a8dd69faf201f7866a71742eabcb2dfec677500d9ef30c8f946a45b8ed90cb4d63654cc7d933a7eb9b5e6521b4d35183caf4dfedd20286b5d4d92a0c7ba1337419014dd2ee69a8c4ac72ec4c19b7012da955849a9014d3375e63741)))))))))))))
(br 189
(br 91
(br 117
(br 151
(br 137
(pk 8 23 0x1ea755dadd5e63ef83fc2feaf5960cea63fc7693e1e8bb1e498e3cc6fe54a931e929eaa99dc9e32a398ca7ac24f554ea22a98abde1dd24f5df37fbcfe976154ec71ce7d269cee7126732bd959c6f87e3d5fae88ee4f67dde67a337c7f9daf057a63dcccb2505e48ea3d4d9fc45aa276fe31873c663ca7cf8afdf2085d36bb402b3ea9d841219b1895a5e4d4a999f5ccf43dc6255db4b18d91cedd1ffd19cc6e423d8d8850596af3fa4cc655479dc752e677112d49aa7696a228d8f1ce5ecc4d82eea3fc4a6b93d478d76ef54abd659df265ac74bdb)
(pk 9 27 0xcf39f6f99e6c4a274fa175557a920a701aa51396505eaa997c921701a0eaa563a0d9f7bb55e7098c2c0367dbe925f2c8c6d3ea14feef59ba9ab2e0374f6399ca384df12b8bceebe4101ad82c0bcf817ee0731553ea5d334e67baccbb99fcad1046e1713bfaf75e9daaa968a751908ff6387cfe1f8dc2e0799d8d36cd5075e409b6775d889971d73e0b862ceed94a3168dceff97a0d97099829a567cf38c0dc7ddac3bdf4b1dcf33e8caa977c31d94e9d1dcb7bff26b240cd9ab2b0ee94d7658a980a0ffcc5ec39ff43797af239a3cd2d3c3ef2091cf4a3bb7d2e198f50759f3f99d94eef062fb69f4347cd4d5e4461d130fcf476db57a4a6665304b67b157b8668f5bbbce5855ebb49e95a5897dcd5e07af5e0a4b2c7744f7ce94b692a38b33d2da943d0f77e74df37d94ceb6d2d8544e94a2c2d2d8d33c4973066bddf11778a206b9c9cf183f3d1470e654b891dcfe892f56c45253a9e61d8489917bb4a2c61993c774ef993))
(br 164
(pk 5 25 0x8f9713adcbc7f82d52ad73da5afc9775615cc3bc9418b66d76930196c88b5ac761f63)
(br 163
(pk 8 25 0x358547e726328e73494f67dc8aa5c4aa58e4bc8fbe3593edc5135b19d8653a7a92ff639f4dfb31459c52c67a01f787afe6c9253c76ca02582eb07aa7a52d53c6738ab289f5313c6635b97abbccc5f6614a5cb57a14feaa995d963b63278248935c73b620d3a89a7aecce2799cdc8e9f8754bc965d5eeb1d71c52673b37fdc41a79eaccbfcfeefc21eb08ff9bb0a913d7731f7af5ee279396c1ccb772587ab66365bb9c5fe3d2a39cd34b9f4f56531f4a27b599b8e1614e35b27aa69cdeaeb0e55c94139b97775ad0a719d96f1d5e770a53cf92c0e68609479fcbfdd29956608a95d96db1f)
(br 166
(pk 8 31 0xecc76fd4f5bbd97fcb4c68254b2449b6a95ff5fe294488297bd65869b634e3271a55d8413b1d1d3b41645e8facb03d332bc3a983b3bb2d3ebfe691e9125ca964894b74b14d78a40d26216cd6d7395c06a9a190825d6c2cb13912d63589c415da4966a7be09d2ed9225d29ac270e7c66bb2ed87b76d2c6ba946b037fd84ae9357b7d821534855acd71ac0c679709f2d9a5754a934fac28357b7efc9cce896a8f4bb5abd84e553a4d069e0ecee92bf2cc9d9a5757fa4396395d668f624ce232735b4bf231a96128b34fef2bf7a49e3e07ebd6cc797652481ef049b2be4efaec2751145aec9abfe27ff4af1f068d79af677e1ebc951d77aaf151b9d5fd976f)
(br 160
(pk 8 29 0xee2d14b933c331c91cabaa54de31195d53bfebb2d14a24a964c72ce4ed2d1ec2cd0b482775dbfe57696b9b0cb87dbe6fa39b58499ded95c76cd479afd22bb198213efbd4a5e9033d4d67541aa5696df019ca4d3a8f4f37c777f10c078fbcb99fc16a95ff33acda58edde5734b0327a4d4c0a73b8ed535cda5aa501b7efc2b93968eccea95de83a2abade9669ac9fe43d4d78e6e5e0aa5418f455de16c4d3c49ef95efc3ede7d74187d36ff8ec16c49ae924165)
(pk 8 30 0x2fd52b79853c7a5fe6b43194de671f0f5ed975ef719dd61f222fd26e78ff278ec6e27cbc89bc220f0fde9659ad24cb6c932725ec27a9bbdd96273043fd3e5c03431395f2eae35c9e3295f7c4f35ebd738ed25962a4ddf851a7e0b63acea554e5fefb26ab92ebc0b8e664d5ae14e57cb8afe09be4e57c3156f21a4abcf4df499313d5ecf9eabfc88979965c7a6baa56251211279472e031d98233dfa4db104b20ba9594e9b3a982999fd7ef0454d75db79124f66853aa6515b29433d488fad3121ff0cc7978a6668324edcfe8f0fcceaf61266bd976f99ab2d3c3e3b3b8d158bdd61f6693dc6d76d2c4fdf7fc4bc609ff65cd5bd00ad2dee751e8ef652a37c1ae735ca526aab2cbfebc5a379b114ef963))))))
(br 123
(br 174
(pk 8 25 0xe52befc449f20add5f766f79b7d8c9e5b9b89b2a5b7dd7d4fd2f03c9efaf6a5b60c6fbf0aacc89064b1e0fd6dd42d45d874b0a732bd47affc93191e45ffd52ec8b2792bfef7fb094832a5d849fdabde6a9be8c372d1281efeb34841bb563c9f73c0f44d9a2551d073b4fb47adb36da5ae1d25ff18dbbbdeece49bfecb492b893935e2cedaf933c63ff33492277c59fffb15c94937166afa8b637ff545dadd9914125145afacbbf5d041c688261749a4b5446d88622efedf5348ff733574e23f3dcc5c13bcba5763a36127a9025968367cbeb9933373a9678c616fd54331912cefc8eaefec0922f117781e454fdeabfb638a4d7ed51163b377afa86fb6723)
(br 102
(br 108
(pk 9 27 0x13697d478f5c5dacfbc220cd8d6c65fcb1ad737fdc6665785d8e2cb989c5ee2abc5efc20fd7637145bed2539b7984d627dfdb05d5e5bbf4cd74df1af19757e6f57318be0f86933d4237d6c8eb7bb32cc2e8f2bbadffbf137735f4949b8b22fec74b8af32f8aa42fb2f45d6d0d749b43c2316ff2c171283e3bc48bc0f05ebd8ce8a668676ba535a3cd75f596599ad6996823fe9f9317596867f9e961cba845cf2c833a5cf082e26d155ea4dec41cb1281ebe9c6e649c4c92ba9d136c798bab7a20bdf8bafb5711412bf6335b65964f51dba9449b2c9e2a04c93096cbd97ac3c32f51493410253f7db589cd5c66cfc9e8faf61f44f93ed8bab6d9423ac550ded9a4535afa4f215b2bde896a22f933a2f55f8128a5e8b5adbae74865ac55e9057d03cbe20e1d371e3d761cb6129d66bad4dc25f8ed5fa081e8fa1078afde68bff882bf07d8f10cda262f2f)
(pk 8 23 0xaf24813ff729137967c5aa3d05d5df611861eaf8c7f64a20882ca20f7b54c5bf3547c69953df8fdf607c7f84c286fbf498a575fff4bf07985aa7db2afcdce2c6d54d97cb57efb6b1368f7364b1e4798cdc8af4b35ff1284bf663f56f87d7f1677a7cde573d775a1adcfd364f2cd16beafdd12279a4924f7d797d779bc9e36966c3fd8f6cdbd113f097dbbd1427b55a68b7da1bcd6e3e5f9ed3f72b2d0d5e048da43fb5b8139a1738dc4d0868b88bbbdf686d5852fc3eb6feba10c924ebd8d3345886fc937d03cbf4106f7e8bcb38b1b175462df91196f6bf45ba53785cae99afa865bd5ff91817926eadd9ad5611bbcd466ab1f7))
(br 192
(br 66
(pk 8 26 0x88de359538e3166e6150fc5daaf38f1fd08aee2dd1ed1f3a6aa3cdd8505f948f49633d915a70fd6d6d225e76e2beccbeeb7abcd94177fcae04c30789f07f0fdc65ef1a2866342637b59b0b342fe3799eb55532e79631712fa2e3d7bb4e47bf9534e420f27a910ebc63ff2b9ee2c158f65bcd5345bfe5f27b1b156daa423e3fec6fcaf8fc6754fccafb669bad97fcf6bf612798d0968c57aee25f7dd4ccbb60b89f22fb62953bf2d09189ad7ede7118fab1b65367b31e9ccaeb8657b19bd7afb5fc59e6ffa2c60af93d7e5aae54ecd615b5353f3d8fcc55eeab9)
(pk 8 33 0x4f5fbd48a04d4ee5d6d53ab09fce89856afd42a73729ec998fcb3ef30d343d8f798e6bc0fdaf18f60ab13d0fd39b0a745b1e6372a463f65fe297e8b6f14933ef554ead537ad9188b7260adb0b14caef0fa1afc7b6b2f7549cd8a868b21998553b066f5fa85729e604f7b087d166b3d29a3f392c5f045ac3d5f37a158b54ea8b7d8a6196b15d6325f98c47f3472bf4cd0de6c6be9443d53ee1067b27b55c5e9b65bed16bf8f99bfe922744cdd0b8e4b1d12aaaf9d47bec295d4d56e8b70bbda3ef4c1dc91efb6f16f1fcf1ee9a16c7c2933230c4f67541a9a4f950ac788c9ea415315fc78fc2a75778179d722308f14bf5ec736d6e29a696a1194a553acd7ebbd0a3d316fce31ea690fb91b))
(br 75
(pk 9 27 0x32a1a3daab3579bd8d9613849756a849bcc6c3e2efd91ed561dffb31747e7db12cfbe4c5d1afff2a6aacd0cbf532d5deb7c2379fffb6ac587dffdaabadd3ee746f6ab5925fff71ba92688d173d25edaaa47fc9d5e4144d9649bd23fec9268a3d697b5518fbb549337a779e7fd2657254053bc2a2a78e6cda92b7f9269e4e919179f273d72184ecdab3b982766d1571410cdbbd9b719242a8f66d6f05dc56145b3695dfffb19b5ff610c59b64fb852c5ba13a2c636c6510fd6645f79fff761146e5490bbdda72a5d524f28cf73a20b78baf76e96a5db6778248cbb0963d27ec131264e155f669269eb6b309fdcffb791ff61824fe921e7c5ce4c935cc3ec2cfb65258e29049b0fcdefb7b9bb8c5d555f641632dd991f7f9de459515fec5257c62ffbb156ffa2bb5b563abb5d27da75b56d249e511a36e757fc3463f54d5a34186d11e12b35ba2c86b762f60ba113726b345bfe1b48483f60babb8b090da835b90d346f98d81ccca8f195165566b7de1eeee745d10b1f72142b1e5ed1a9ab66f211f98a5fc21ff576f0baccbeb74ead968ab5884172fb1b10fcb3ef7b973cd3be749ed5532f)
(br 210
(pk 9 33 0x37a0a0d534cdaa5ab6f4bd43eaf104b75a9fabf8936ca329f46fa5718b26e30d16f32f8124d952d426fe8b936869fa0d41cff0d17b768ddc237363fcb24f86d50707c78ed92490b9ed9a5ad609b62f6418ac363e7462a6928baaa85ffe2f4253ad5554eabf51361cde9fb6482830fd0b463585d362577aaa8553482fb422ee753b525ff5ea27ee1395ef67fd736331c920912d3a98fbc7ba6bdd842afe6331958f1ebea91e7ae5a3f27a938d8e38a1cec6af45bd50f64099f8b7b2f66c85ef49fa0c949b44cd39d06d75a0c4e45ec6a9d3f4fbd931ff59a704d32793f423fe9a3ec948fad9459743f4cd57dbd92e369f1162ee2f34910d797df65dffe630bb4b4cd3628f17f4d64edb32abcbef37a96a2c9e4f8ff7dc79248f593b5fff73fe5cce24f0ccbc55b50986d6c9ff5a1fbdeaa20a496bffaa43213bd4da2c4a8997aed27cbd177fcffd7b7b9)
(pk 8 23 0x7952fb156d7e172d779bc6f0aafcbd6f43534a9e5a0a763c1fdb82aa649de845bd57fcf6ea28dc7a74b4e948d9a292a6b9546ff928a7dc924f9245c92b4c5d52483c6feac7afc5ade6e887dc5dcbfff169db5544d75b38abf4e6b9bfef536619f66ca176809c4c92c5637d8a551928d324caee2af6337509b144d3e7fdea3fda75b4b2fe894d39d2bdbcd9497db153fbd1069a44d74659bd8c788292172ebd4897fd6cb57ef67103cc56392ffb65d4bf49b16aa05d8fb82d6fe2ffeab9))))))
(br 125
(br 114
(pk 7 22 0xdf54ee6ae31eb910f5d0dfb80a44899f9b9cc7ea2d257a5ff3546e65059eca2633b85f88332cf19087382cf39620e654cd53f32ddd4d59338bf88ebb8679848af8f0eb5f842e2cebefd265fb1754753d10619278d16de19f1447f2af65afde6b73158c88ea2e863abdbfe259d1ebb1452b58d7c415790d9cea5d1d9256b5526222d7f186a6655ffb)
(br 106
(pk 5 16 0x1aac527f5ef31dc895b2f88b19ecdd216693df667)
(br 118
(pk 8 30 0x2d8c714be45dfb8a753f66a7d928cb366d9129f8496ff604a7d9a9ae855f506475a61798ee5f3fa12fe9a4791ff6a21fed9098afcb3c52244c6b1b4c3bfe5f12fd966441fa765b9b25eff8ecd73f81e6f6fb9e25798eee264b4db1045ad7d37b0dccc51296a2efcff9ff222ece1afed6d624554582c4125c6346ddf5cddc09b385d6a17f2d8b190d46c82de33a882f3f4e800b8900160c0053b554b5d94296e3f534f38f16ff6b56131b7aaa85479ba8e37bed16bf637f3731566cb31f25a8fff6865f239c11df34fb5fa1d18d9b70fd9aea5aa9)
(pk 9 31 0x4fd22c6c48ebb1553ab769d9ac2bd0cc9e6f59b54529f1dc31b6f63df90d6c45245a70cc5c7d99ab396e9f3d859fb9f976dd1dd89d12ee19bd4fecd5f798ff9ed892946ea11bf6284371b99529758aa9345877b9ce3a5b357a5be38b7bcbcebcf3226249425448cd49f37c6435f33512db097ec6fc51bd5e3fdcf1145bec6e9fa74d6b77e7b33ee23cb895bd37886e2772d7cd331eedbd26f3721ac48ccc48cb5ec2c78a10714c5af35df98d7c507629565905a5a6cbeb6c64afb6732d7e2a22bb9be32e28aa7122bf498ffe4bb9ea76bb55516fbd58f04bc559e0147ae5dda81389059d56ce08f5aa2befd5f4a80e6599547c54998a442a8917b6e5f1babdabf6162f2b6652cbf32ecc38ab39efc84526bf1dd531daa735bcdce00bbf6dd0d61c98bc8bd7f5e0934ca286b6f21f9e6829b35daa935db79770876a3b97f0994bf514190ca86376e1dd4bcbfc7a8d9a4f5a089fcb7fb62510fd26f24493cf6d3afd738eef3669d54d62968aa1))))
(br 121
(br 108
(pk 8 22 0x37bad2fc516bb2ec5d7e44bcd782e34cfc1219aef7caf224bdb0b22f8c9792a6c4b9bbfe5711555367b4bc4ab6df5f17d7f9622d00ac9a912b7fcfc458c337922afa52424e15d5f2e4cffeaa883364fd09be4e2bc311194dfc4236d96224d2a4c4b8b7cf686af2ee256591452ed25e3c09b78ee6115dafcfef57fcb44af48b77ca4095f9243218491cd2cd4875eb99ecafcd4962439d96eb79c22b860b1dd909ae9fa499d96575f2a657b9904879a7a6fdea220029da7aef714a4fd9fa6dd61fa5dffed5fb)
(br 87
(pk 7 25 0xb7fb5f2d712debc4ff8a2f2664a7b58bc6f11692d5c135573090972c5f61add963b6372bec7e2253f7ae3d67e972fb2d7e3db62fafab7225aa6f0fa69c123b7dad5977ebc9493f5dd9a92425ba3)
(br 59
(pk 6 19 0xc2bf22f325bd25f25ebd24e2b752a2dbecd27d349f71ebf049eb88fa9c9799b7b34cd12e325fbe47b657e864336ce71d523c86cec633fdb3488de674f2fa6f7f23eaa5227f9)
(br 102
(pk 8 24 0x59690c45c4a9b25fc1716f1be19eeb4cd424629b714966b5cb5b604925ebade33fe2be32215ec44a927abef57a4958c8e37495f8edcf5788ad8a99eaf96a67f6437dae6c77d1317bed7e7d914ba66cd44dea37ffc41c636a3ef0e7b624f5d0a177fdbe6bb888d92ad96a79c7c8f547366afa4ffb1385d8dc4bedf4dc5841c228b79890ffe7d92a6c57d9df90edb8a2cc2bef221c62f9f6aec664b6fafc2466fd91c70b5ff6fafabcf622c2b67de3b35eeb9a1917aff2c216122cbbc985bcd2bf128bf0a9d2d5b7f08e76abef16379278ca8bdff66a492ff6cbd5)
(pk 8 29 0x7bb8b1a496877be7b912f8c6bd969d2d4cd7bcb98d0c8b5e9231c2cb30aa76f02ec4dd519bf94df5a11b66faf9bf3abf25c95fcc2b365b34be22523fe361d6dd69f4b6d29d04e389f6cbd8fe107234d2edff1529284a488dad976765b1f85a84b2d8af8bf3a8323afa5bf68f16d96bf6269617b9f7ff4782edee27fc6cb147bd7edcf0bb8b2dbe5b22b247f28be9f47e5b617d97d9aa35a3378db8a3cf65b0672df47a4bfb25f5ef5e6f5187eb6c76f95ed22bafdca5a63fd91dbe1fe19715f671605efac21fbfdb8b7222ee8fecf444f689abc8ab9cdd6328b0aaa477292eb9cdd7cfbbf4782e696e29f6f10826da7451d9a3f9e4bad534a49f47e854f03fe5e8c766f2d47bed8f541ebfbad4d291151f9)))))
(br 124
(pk 9 34 0x112f575eeff97d73b552ebba693e713bb0e76a8dd6c62a8ff7fc4a0ba69730a86f2e4fa7525498edc67702ffe9f2ed2f8e8bd9794d5de349f9aa518e9b8974ac2e49d0774ba7dcb55e45589e49f53b2fb279f28bd5f128ee9b794712ed23f367bc970ee4fa5e8dde9d2fa789e7692f4d29b665d3748c7bf98eec48ddaa62efe7812b938cdb55849e572fabdcf154b47f9dc7044ee3721cf9b9c897bf984f5cc4ac4b09dd442fb1a18448264b633bb92d0fd6a696f9749e9f47a97cbc793325d364157bfe92515d8553fe9f28b4ec292bbf76585483882cfa196b655e926bbfe575db4b75b2847e41dee6bb9792ec6be5cf1263df0aa5d255e60b4b6589cbee73b7d6af34499a9e937269171e5de2e8431b90eecabb2247abf2916cbaa657690e77a44e4b8cec513b2d267754a1dfd267eecae2947e319dba4ae79d68f37735c82e7b6539b1afd27a398554883aa7228b9da7089f0ab3ad57eb942452c52fc44fc37fc47616287ef0552b1912a9ddebf4eae543311719d87659c119f158dde52325ba8f55398b0a1afd5d1d15f13e448446f3b6b7)
(br 127
(br 118
(pk 8 27 0xb65e896d987e7bf589c6ece71feb645e6096d14af2bd146608e673bf98386d564c67a3dfd6e657841c7fe4d148153e8f7ec7fd9c40bde512dd19d2acdbe454fa51790cc8c237502efc47598ffff7bbad871fc7edf30f7bc8c3f7b1228bbf0ad841fad9c0928b0dc967d866460bbbdd73511c629b5ca3f98b3bc88f1e5bef44d36518cf847e7528c9b4ea23fd99c8c92507c4d7b5cc28f2b8ed6e3d2888dca864fbfef3713a9160cbf4bb7c4ec6758b)
(br 114
(pk 8 26 0x189d6e8a9a27c7a14ce9fd9ae4b036a7a0d0aeb0fa3ffc6c776692fb4c5e0b45874755897fd3cd55dc8e2d7fc4ba77175a0f09539774189e98bc6745238cc74566fb4fc164dae4ff973d52dd689c4f728bdd28c2b4ed7fd0d5e60bd44f7234b4f45e37f21e8dc9fe15f82d399473e91dd2ba833494fc7afb998f4abb89178967dff05917bcd0cdfc63acb8fe7ae9466df222dd53eaa79987f744dc248f37f89c6f4ebc55b8e62c836a89c6eea2d86107c241a2fec9f8defd2ea233ed704b88a38d2e1fa28ff45a923b27e11b926ffea8a293fb1aea96fc936127b39ce9585f79adb)
(pk 9 29 0x1844f8aee576617117145fd7fdf02dc48e41c868bcf2c1053aeda5bd5331394587bf30cb8737e5def8e6f4e8a49ba20ec2c4725407f85fe7316afe7a3a88399c3f14a205b730e8ac4a1aed5ca2b74da0de68b4bb8bd45a8233e3dbd2ac5309382eeff12b89d8baaeb016e2693a8ddfc4a3b49a18feae2779dcc69efd23999e7e6ae1208a866eb7162f93c8ea5134bfe32cde57361312df1510735d52a0fdcc11b9668a5debc0816dd76515a474d81e61d579b1a784a675b93ee57a9a2c3a4cb43f37c624f7aeb5b1fca8b6bc6ed573c3fdcf16fc5ce571db11fe4dad0b3be4a59c187f25a695fd62b939bfe433a3c32cfcc9f5e4a987c64fef4fc6378a86971d52f8e620e3fde632c5badc56c41f50b61a8a798b495c58bfd24cb59b43adfbadc46ef50fa4ff190df24f37c6fb282ed4d2c6bf1fed2c1f4ea37433153dc5e6bc5ae2696feddaee791d7152ec64f1ffaa239dccbf172fe4c82156775995164bdda5afae3727cd8ea3fc5badfd6a8e32f6d5e832cfccf54362a0c4a471bb11c5d66dd1731e15cb55e376aa6cc5938f45bfff679a3)))
(br 143
(pk 0 0 0x0)
(br 102
(pk 1 0 0x61)
(br 151
(pk 1 0 0xb7)
(br 113
(br 114
(pk 8 20 0xfe8a3c36f8f5672ef36abbc721b9e894dd6a974251ec7719de6337b178ead52b8ff0f12624c7aa250f7bed844b4a9a7372d559e5884f3733e9964eb54f4dd6f9d644725ad5972cc46c5e9e5b0f7ce4c38211db34f3df36113f8a186739dae51e99b1ddf738663944b54ffe4b64eb1a3ce7cdc4ffc327451b6be635b0b57b0d4a086cc4433493a912b9c4339b8f9a19fc8f3bb553f615b3b)
(br 108
(pk 8 27 0x3fb3f23caafe8895c978b82f13224e26e07cfcef732d23d7c9b3192ff98c8f7f769c4bf3989f8ea2ec4dccedc38b4624a9debc17cb38a269cd3c5109c45244f7ae6965a4d39a751c895d9fd5ed53b4c6f4b9905ff6588aec93afaa8697fd9045ff0de4925c4b43f4708961e7f36383131705c4f7a637555462bd798f3cb36bc54a238d76dfcb2be4c61f8db8a1a8f4f08b897d4d478839fd9f2243f9daf5cea0ba2552b124f1451c62af8f5371a4c59b9e7331ecf99731eb93c9f080951efa60b559f0debcab0ad5532a6477598a2c0b2b929dc712a9bf711cc5a49e57ae78c37d9658472abedf97)
(pk 8 29 0x6891ff905131872b0d4dba55b5a70dad530ed50b41968b47e59a39bb2e0c4ee4fb2db2139e8babeff951891624b48e1fdb3648e1b6741a2c4ab548392eea1993b8e03d9657ffdaa92c3fb844cdf7f33ccb53a2231f993f918e74332e87e9359ae74fa69797babfbc1c4828327ec4a88a733cf99dd26efb9b6596bb612f8493b95266443b8f56bcc5b399ba6923c95a5b1ed87766d78f359154d7f711791fe9b1508ce9fd5792b6653c30458ec8847e11cb08d79eeea107ef32e3c7b989aff51dd979353cc3bf165b64ea8f5b5da2e70d1243256ae305ff759bce332bcda5b54b585c77cbe97ffe2d26ceed559ae6274ee7aebb6cb0b7d8c2ac773e210c36a90fdd66a33d0f4877dff9aa2dffb4984d36c5a4acb37d7e5dfccd4f)))
(pk 2 2 0x2c8eecb)))))))))))
(br 70
(br 123
(br 174
(pk 8 24 0x55de23115bdcb766551a7ecd3a99cb75d0c4debf48a752d8283f46366828c6deec62ce1f49a78bf8717eaaabac38dd85de84c222f7c306f17e609aa36221519d15b8123eba696461bba97a82b08dd9cb4b8712db3bc89bed265779a127b94cd4ca4fcadb128d18f2ff0e831bc26109122b25481f0dd9d4644c97788d9f10c3379a65bc4dca522533f1ec3a0cc9d32a7bde271b2d8fd08d88ba714f1b90b0d54b377a4c0f3a88d7e1fa379f8c764f352fbff9a5888bbca76f496688fe24f6b778deca2effcbb62713729d5)
(br 192
(pk 8 26 0x14b96aafd8ae888ad605daca58b9546c430a04c214c592c8aa9d094585aa6167118ff7988db1db08ae4c60cb67bef478de47b598bc4843e77b1428a2468b5f8cea4c53299117fe3782446c513d943e53e6145c8cb1a3d7effadc463d7987edccc6b16edcb34f7983ea2452db586f4f8b13fadc95f847a2131616aa154a9af72dcaecf9a779df8d9ac5f6f5cb47b867dc3562f27a0c0e609151ee3d8a27a28c526d9bc524487d8ab63bb1bbd7e57d527455dfff19c86c1b94f619b35e61f77968ab4eff916dc4363fdc49675cd0c2e3fd36d39457eff8ca515f9adeccd1f7594a3cc916cd4e9676eb6d55f8beae8666992dec88af66b1eb9ad4b9b5)
(br 102
(pk 8 24 0xf171ccd9acb525eee19a0e699ff49fe846dbb93665a815dafb5a503cead396fd7248fd27e3200a4fc94462dd51ecdd4fca4e45288daa894d46fc11aa7b1ac7b21b6eb668f65e528607b0f3f0b93d6e9b3b574451921aefb937133549b173dc7871f4a3dea27117b5fbebad288d1343afeb2c7f9aab286c381e17bd141dec7fffab4bdd532c5c2a74abf34666e54ebac9e3a22ef72df09496e64af71768e45d5eb4d842af6b7b5927124bb4a4cb9f15f052fb0eff83cfe96dca8dad2a3eadd082f1317dc5e63fd2607a1895ff2962b1a945cfd2f75fb54ffaba19aab5845d524dfe7f8b53966d4fdee64937a2c381e89a3d370d)
(pk 9 30 0x16ca25b42a6a733744d3a5b70260c89e68f6d4d6bb42b945b2175abd076a6e9450a7b2bc4f2272fb6b1aeedcac53f1891371092cceacd5196ed56f039a0bc6cfbac052dc7a846adb4507bc6c2e4521ef10de888614756ad54d56e89fd6bf4ef2290cfc397aea446d7493027548cef295f9bcdd5b8e44aaa85d34a3fcb1b4d992cefb711b4e72f3581342b949e24a8c6951f50d5544a682a83cbcb2174d96edc6b857292f4f1ebebda9ba2561d8aecff91ce8ba53ee2b94abd26ffaec333a96bedeeef11e115fde5b755f57eacd3f2927eaf6b356aa5bb71a7f61f6c85d7dafd5597c4c77909ec28d69e1efbb0a75ca7254ef26c9392220796e2992d39842f6b74e96eea9f87d7edb7596e14b6729e2ded734ef525ab79279576f71199140a1527bedaa5db15b2b9e9760f202cbc466e936e45d5fa855dad729776e2cc19da258f))))
(br 117
(br 127
(pk 8 23 0x4d5fa2057adb2d89a2052503dbe43b9a7e2daf3af08ea3369d5d6b4754f30e1c9fc143bbd1670b6cf350ceb4bd1c2cd5c6c3f41285b51d32549791897537436f4f55782c29d46e5338c6cc127859675aadc7657a3ef9bf5298eb9b83de11a5dbef25eb39eec5a8b6ccf5de975b9386bebbf17ca89e5f5fc1836b0e63a382ceaa9506b99df7e250666089c2f8930bac9d1b4bba667453c79199c14eb35288abac7cc67a27b95e59e3c57add66eb2a9f56a5f66a473ef25d9c79af832ddf8cdaf20d7d3c473ef27efb9)
(br 101
(pk 6 15 0x155ce631d5b245e97593ff53d73547332db2cefc2b5e28a39b02fa93c4f51b6c54fa832dcfdd28a4aabd7d5f3ce1)
(br 103
(pk 9 27 0x2b73cb554e56607ffd9f5d8ff136b23b5d917e3107a6bd1c928467e8aab2cd39fab5244e6198cf6a42e39449209a9155b9caf859afc7317cf573278599f63690bfd33d96f760790427aff6962ef52f65c4fc6225cae6d60b8ed8ee98955567cb526fc3abc13751b1c4a3a9da5d735e904b59486225662ff5a1d915f0df1b35395cd7eae1eb1c86926967c178cc11f92c448b87aca1ed998dac7f8ddf1d7c3d4fd67d0c89b9afc9c65cbc0f67c8e923b6257abb5f894ca179307ac7339ade43e453f4735d8d367c3eb4b30faf96e544f738a0f8b38c1f5a868ff1d9364e7b28cbf67211d88c945b8e4ddcc574d994eb4c9ad4c410ed695d264be6c29c891fa349ec1657f49532324a9bcafc163b119ed2672239631d46e8aa728af4587338aafd4fde50a791f0593f1492276253626fd4924f8c724a4ce1476e5338d324e748c2696b271cb77958bc89210ef1c54cb27b92dd433ad0dc2ce5962a3b09aa2be77)
(pk 8 24 0x4ff254f3a37057149db705a0cbe6b724be5cf2274e919d10776e83049450dd28f6d45dc8ec48ee9384f346479ca91478a5f7b1ada61c85e5e224708a5cdc129d4f5f1eb1286f23b35a158735ee3962a1069914f625d2a731dcea19bc8238b3ae513dec9762b9435fbdd9c1c953b8ff6f9689584d675f90cc7acd291d88ccf661ca0c3ebe42694e9ed6e2a8511a735fa4ffec7))))
(br 121
(br 108
(pk 8 36 0x9f82b3f4497edb0ab3988dde8c8e5ae2b72231f2a1ca275dcee99671cd9a651f0da2246992f223e0b13fd8560c0fc36f45aecae3eb8b2e2f49b8faec36ae6fb05cb811673db31b19a3e428e662575cea32890707fa8c3eb554a45e415b98a0de94d91bf02254ce3e9f441ca2470a9bfd5962ce285d2bf662bf59bd39a90efa3ef1aec4e5ae21ceaaba6be86d6aae7497a566bf2bb35451bccdf2a3314b9088b2d8c1702e3fe539a5cf615b77b99c2aeb8f3ad8e2afa33e6a8b0af1af2f45f6b6c9354735ab3533855449fb7ae7312df587d7ccddf29)
(br 90
(pk 8 26 0x24bad3a6741b0b8da7adca9976de674191d3a7a31865d99d14eb379a2c38c3e1b313568baafbf25c88d34de9c1e97cae475d82d6a256304916cdec41fd91c8398712712fdce18912baec765baa61527de3802f2ea75cd9a3ebb7a93d1ccfb3d435ce136732891cd491ccbe3d105bc76c4aeecd7e2975ea897f4b48fb6fcd6d81eb3e171f7125c48a1884f6d3888ecc3b39157db2711f2a61357fec0e69d1a2dec48bd5daeb0e9763117da74835ef72a1bedf9)
(pk 9 33 0x832ecedbcfb92e20ce3d894965d789dbe8e6cd5f4a2b9c7a8b23eccdd4d9ed2e9e59a3c24d21c5f71e3d2be2d7c97c9209f637f1b493b624fb2fd4a1e8f8ba8bc8f37b3562f65a66427b54afb624821f1ce542fb64aa2c8b1dfd9ee18777e38c34823d37552b34844f923b229d2bfc85f1f0efeed884a9c665b3d6fafd5e45612cdf68b418ed9a92bf6fc70198f6a78f114d8ba848fc50da66a7876d323c4a626669f90b0a391f4871f6a15e3fcca27432ae25f8f6117d3d16257b1e957bca79bc237e374e845e929b72427eb441b63bc2522fa1c731dc44516795d2f824a7dc925eb4c86a08dc8e8f5f516268be545d3b61fec9b1d94904575baa0f7ed87239ec4d63382224162536275fb2cc6254f13e3c3bd5711bea71bc8ec48ed36bf65908271cfbf731824668b337cefb3884b719cd1224d320532c3b6296ace25205b3308dac386f1683134a27a7da2b88829be6a06f6e7ae2570dabb57a7ebf58d06094eb0a1b948af601ccd35137441df6866884fcd26d4371289ed844d45afb6e830cff68a17edc2c732e728df90d3db82115eea8447aa1d7ecd4e0b551de4b5f72962eb)))
(br 125
(br 103
(pk 8 23 0xc4f9c7f32a3d72219962f75b72f9e7ac1bf97049e328ab1d08438e8e3d1276a65594dce77d7154bb1346102c29f6753b2754b8b958bc12cd4e0bd23b7fcb475eb42bec7a5b8ef8e6f430b33565915f6b310289a3d6aae8d5b31097c09a5d48a5e6ea74b3f61ca9d3c12228a995a66271cf3b723bcb389fb3927f654e54be852398e1077724497cba5a84bfe22e950d3331213126793617b044828554f14556e19988ecbaff9c1499befc6a8b5457f712c2865f1130f5a6ce5874cd9c379cdadf98549677e97ea6fc9891cba858f)
(pk 9 32 0x2753dbecf889e4448ae369e65325b89c12fe960dd3cca5f5feb9c930eebc4d4597d6abf17cdc27dea7e8facede3957888e7cccf8c7ffcce8b9e58a6f3d22d66167fd43ba62791a96a98a59059dc8e2ec289ec52dfc9157e85418f50877a30462a7599153d758a83048ba148e0f5bd96094194536f3b71c889d7c8df739e69d5bb15896fa2d7e51238ec7aa3cd334eed5b99ff2ffd83d6f4eb557e5f1ddf6b52166e11bceb04d6e85212e8f58441b7b19d48c456afb86229759f418f446f4bd4448e4142a8d3ab75fb547727dc513f082d8d0cdf2e2ccf5c171dc9d7fce0b0f9a590cfc95e1634d04125229866723b9317ecb74227cba156a268f584a812a58acfb55c6cc5975fac5e75b3039ba523a0c6295449c15ceb7149119d7d3a3d17e6549b3ae739235ab35847743217b0f2b72ee0fa9e9d7279228551909488af622cb9757e3b851738a4b82f54b320e86b50f5d169d0594b351dd7ee4f38a29869761cf65123b547a3b2ee69668bfb13df78588b33d0b36654a562f6a8a6e710f888a7476f34299fac16744b75dc6f626270ad4ba473da5cbefb8f21bc97c8ab7086b5464d6f47a5d7efbc7))
(br 127
(br 114
(pk 8 31 0xfbc2574cc166549a5d739c13136659aa73d07b6c24b6a2135668a270f552b4efb4993f54c20f3142f732ddf9f65ddf1683357630bb153f71f223e924c5c52f7baa269c1059aa8bd8e1724aee89925da5b83d7f050d5ebb6ea598bff6373151a661eb4bc84f3d7ff54df754fc2ee7aa35cef297c279c7187ce7d7e3a7845f2a74fb3795ff5b39cf22b96e13282e19e4205c28617712d7a883912976f9148bd8e79eb5cf5e6a9c10cde5c85b750ce4b0e475d81efeabd3f5e9cf986719d85745d5f4798b54829ea7ae7354839738cd46599756dabf61d1b6e4c3538eafbc7cd45df5977e6079da3b5fbecbeffa1c591cc57d583)
(pk 9 30 0x5d9874cd6a8a23989f2e50549f5e09225cab9edca257862f4b5ef30669856757ae473333c9ca0c6d19c8a0fa62d2e7e1a7b772a2eedf6bb88e5dda8ae117322b3ad5f6d3aed7f6c33b91c91d8576b9afedadd06e89e56c5a2bf7b911cb4bba4e1a2d69926ef792ef842dc49cbb5d63c23f92ff0f9a2fd31f3ff0e51b4eac3afd9c8922a9a5bffd9d3981344c72bce3ee24cd44ad4b17d34eff7268ec8e79a93ad34599ac49f60c5f8517ee72ddba61514b876eb2f96fe76c2fdb66a8b5fa0c4a3b47066f38fc723cb7b6798b1028c49a5bb530fbb354193f2a7a3930fa9efd6855f989122fa78f57430f18f635f905734995d76923b1cb8a5f7cbaffa1754779850d1ebad1304a138fae378e2fadf82f3669e0b4c61da70a3138e8e796123c18ed162abb5e93d7e989753fa3))
(br 143
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 137
(pk 8 36 0x19c5fc855abd78ddec2bd4ba74473e2a58ecb03c733611b1c4a823b54de93ad6bfe67d948925fa6b98a64cae62bd37e2711c511d1e5791e918ead319dec712333ad50ac4b140f5fd19098867625725bd93cb573992cbb91de4856a745c847965a8e5476423b72df1c7505ae72eea332582ef697669098ad5662b84ee5999fbf74ddeb989d5299fc6e099f1dc26a08ed761df552e4bfa5842314ab441c765bfee98e704664b1eb08468e278ab2c76f2ce77382bb31a963c7db05c8b7ce35ef7)
(br 155
(pk 7 18 0x13b5e922e973cc782ae52e9dbf483269e4675fc23b38ea8a372f6339e8e4ce8e61234e662d167d52d2f894894fd8e6a925758f466ab11953ff20b82f3a2a8e32b1a7f872491d0ab52c8cfaaea4fd08553f7bb62dc35ee394233a39896ded5e3b11c30ebe56627967e5c987868baa213fba0c67e5428e68c237bf3)
(pk 9 41 0x20f266cbd719b3a5749ae4b2174c9b5ff066ef5a96d9cf4b6ef39b6365beb2a641c39294a223be9a701fe4a547d5551eb6a3209da86af50a97916f8ff6ca2d76a1dea65276bc3b931cdb1b4d90aea250a55a89a78449d9321394375f1f34b84e67f70453a4dac36d1693129861995e57d3957953aca944f677147946f62179b620ebe886e7f34b846b6e54ba399beef51476db2af2a27b9b32dbc895c5d697c70dcb34d88cb3e2af92c3a0c23bb3be193f2511d0642ea2151aedc7dca37b13f544f13f8b35c89f2e19ceb6cab7f19de11db63a3d3f06fdf8cba27ada113c179d41aa574a9cd1ee44f13ae71947ac27a15b6e96cecc30c237f44732e1eed50c8ef7478dca93f16bff1f4168627cba3dee491fa79b93ff5e7bbfe86e1c5fe8f729a2b6c3a1b4e2a3bbd675f12f07abf6a3b79d19df5e756a8dc4f7222f86399313d6c4637713a8e4aba51cce61bb7476976ae33cf343bf289))))))))))
(br 84
(br 117
(br 151
(pk 9 28 0x27e2f8de91fb9e499341aaa07c7eb5ee3fc4aa3638360f45dcf5549334e382ee5461fb611ceddce6f1e9182a3f66a6aa7c78d6840f9dd7d3d76a875b63722f139959a5f3d24f1bdc934f672a63d17edf79def49099c7a1ba7b1c3b8fd786f3d2f8eecddf0955e0fddbddab2e2d9dce5de866b4b97c97cd1cfb6b4dec215448d75e155ba9ce7ade0c2a93329773a31e611f2bd3bbe77ad8ef660eeb71c663d7180f93554552f927536f9372ecf9249e4237779459abd554cea347369319453ea5d1cd7d6f9a67e24edacd9f556a7219af1c3e440acccee86224e8233b330f64d0a5a4e93cf5dca772747ed9f92dbe0cdbcca2ef5ebb09d086f9db308a4d85eeafc710d8ed9bc9e656fe6f928fd325d319cee9377fa9ab7037de8f5545411fee331a6fdc930611e781e7a71220ffaa35ea3c16c2aa994b754fe97d6b39fe9779bcc050a3d55a9b9725cbec77606c9d8f308fc855507f46890ce8541c973d2ebbaf0ce330661b4d2a735f4be8fcc2bbb3489f2496fae6febdc5b1eeff12912e781ec297c7047c8bf8d76c23a2c38e7a54a6ec6de477af126bd94d297377f)
(br 163
(pk 8 26 0x2ab6d3bfd527ac393aaf2ccdd739dc3d652d8fbd23d5de97aec4a7334aa2d2c516f1943e891fca77ceb2dbad4b042acdbe86f3e8857784eb4e9bdadd10fdde1b8fe89e9ae721639d47fcd3a65452359eb9e1ff766528bbc2545f6c672eedb7e014cb493a75573e6c6f2ddd8b8b5d3613bafa74ebc6f5b1f1fc3ebe9459a98e5bd7a587f529ccde6bc616db2baeccacd66a4e28c65cd35bffb9ea7ab7cce7be9916899a578eb51926f224579be335cd2968b66e3ea36f8ed844a9e15c9497dd8dd8e57fab029531f19512d2cde37e10ff5f5ac3591df970247f60a1f54eb3529f4890f5adbe835cebeb0bdc429e912c2199ad2ebe951bf3508a8bbfa5)
(pk 9 24 0xae037b60b3d6fc33ddff190e4de931d795e97bf2dbd887536fbd29b223f93645896fa1b64d71df6eed84c9ad78ddd0c45cf5da5d7a35d7ff5e925effd41343bc64d910dd5edb7d5e7706b2cdbf522f57c9796fa66515f912bb0ffe9572ff5536de3395cd60b2954af3533d27a1a3d354d9ac9ba51bd89861263f6d24884e6c38d1f23b6aafce9ad6cdca510ec7e4dcbfa9e4ded96d12e79dce787e6f4f7acde3836cb74ed93d257d1d8f59aa9d0644a4cae2263efabda5683e3fc97b8dfaa6b8ec7a371be1886b64c877616d7f3c979b5cc51cbdb6509779696b374a57b6b4573a7e96f430ee553a2bdd845fbe1de1c98ec97c672a5c895db4b6f9fcae9341a759ac68f54da46f275ffbc57652506fe50d9f6aaed7e97089f22ba9349ae937a9bc9ebf5db56d8336b32b7c5fee53d9adea86745a5a4c8bcd2df4b911cf22f54ba1912beafcb7791ebdc36a3d0d0677696df5a1539dd075e9b60977936d24f615faa6beb7ccab335da84524166561cc14b90d6847d237ef9a48776be912bfcd27)))
(br 121
(br 99
(pk 8 28 0x9fa2cc5f2cd273c6b6987dd06de64b1562a748bd33116366b38015462d708fc671f1eadc59e3afd5bdb2df58b3674730fb4467691db6460f0a4f18a2f9bd7909f1213f50dcff38b5c978c5e4901ebeae0c5f0c05fbdd844ecb692ecebf431b04d6e850fcd95e3fcb9912bdf8222e49af4308c756d5d93c3f9a33a7eb6c2e439bb1d8deaec64a33eab11ee2227e17f7376ab1715b2787c851997eb4579e636f93c55c052ccb7347a57b48446fea4ef92fbc4370839115b6349eadf43712f8971b0a8a920cd30dc76effd52d952df3425b30a9488da98c4b4d2f50ad38aa572eedf4fc444a5abe02641e16e96e669be165cb3d91bf1c19bcacc55b22542721b)
(pk 9 29 0x2185c769b4fcc67da8d857c2e57df96f3539e49b6449b70588c50f8812e7afdd642b4f60f71fdc3d4506671f7f207b6c92446e04cfb61d7e5ac5b7335457d22bcbdcc403c975757aff0b0e7059adf8e013fb4f670576762b7dbf122d91d515188de6707ed8d3dbaf989449ec4b541ff4b7c671b44f62adeccccc5af0368bbd25b26d778acda32f13157719d7d1783354ea69bc3e236a1770cdbcd28784d57045f9a23b629504ba5317297739788c53face2eb4b9a57d5cec565e3c796c856735c47bed9cbeb5d651e35f9ede454950a44aa2d8f6ec2b5713156dc4c1e398b50857d4b73a69a0cb6f6cd0dc57b6e30d7edf239b1c89af28855142fdb22b3506229e15f2d5129c10d8ce0fdbc450928b7cbe0db0988de628ffac1999f342bf6a35a8eb177da1088130cc607ec6198faf889227aeac798412b3107170aa8c3f61b995c1733dfdb7231b8accd36cb6beeb5a92faaaf7b9ca9))
(br 127
(br 118
(pk 8 28 0x1e63e9e416e7b181f0acd728463d3afef097a28aaf4995dc5e56e5f79b7c3e8b854dadaaf66bac8aea2d7822df2c3b3886ad217ed87624c2f2af61c36b3b9e174d87d9a9d72cfd067d8fc6185b53ed8819914afc21ef5b39450a09f706d1e7159967d6117fb5e853d3f61bc5973499a5498c2c48ffbeff3dd847f883866c631b3091146efb513de5cc36cb30d9121afd6f043f42ada7eb52cc36fb4994497c26fba6f3e2b4fb128fbf8fe2dc95af50f89dcf0fef056a4c76853aa8c946e23bf)
(br 116
(pk 8 25 0x24e1afd3ab3696a31da2dca83236aad454b76eaf033b735d07decd04bdee47077c725fa688fb67a0bfc63d6d463d4ea789ff78edc51ed51e93485710dd85f269915ca134dc5de9a42da86f9a7bbc18b42cae136cca6c590a61f283690a28b615f5fb897ead1a7aa507bd3b0965c937101b67ea27782694c44a2f084bf5cdd1b8aa282b17064e65168acce2f532b7d5ed2c58f7f)
(br 79
(pk 3 3 0x17af5c5c9e9d)
(br 90
(pk 5 16 0x76254fce5895f919179a6e54d8eed87e7f7789ab5)
(br 114
(pk 7 20 0x22f9cd6d368dc4da86e8894f2d579e966a907138be3dfb34d7e5fb4be516a29668bb72e4b3c8cd3c8f793ce96fb59a7ea6b91f645095d6b4c70c256334af51793c5beabfb6b76aabd1672ea796a8f96d1f3a83)
(pk 9 29 0x1fc7e670f81775fbaee294f79f8a93d3ab62293e8bd9f47eca7798df9c64c458b3496eebe944e7336717719d3f089ec227ddb4c7d8fc7baa7799c942ff79775aae7616a8f5f73a06726eb3af09a57ef3b63cdd17d86d2ee79d7b0adecc6bb9e3b1b89533136fd86f860c76bb6aabf08b55f0d3d53af18b3fa2e1d85efcca5eb9e759997a07c989f92beceaa25fa75122f85f3505cae6b8eccad51bb9eaf874bb317157b1c37598d5e092ba4c0f4da1d21a66bebf1f8c30c3b2528b9ee3060945d178bd25690944363766af11d7193ad2672748a4c5e6bd795e8bcc7d657c18be9305a0c5532afe678a7a97cae1732b9e7d9d98e18a3c5ab6c250261b8b1bbfcc28dfacce3aa1a525c7e96d3b11b25ce9f1fe84bf6713739eae61af798d359bbc9ec56fabda56bf9de79a29123d5c9645ed2d06af09a9eb3e50bf3ac6bdfad7db570a94c259999425517f1460c8b45ea9c8b744c25425155fb555e97ce8458b0954553b397fd2a7d1957f66c51f8f13f172db3f9))))))
(br 137
(pk 8 33 0x19f24cdb547b5a0da4c8931675e918f171c7fd2c2ce33b0b27b3bae6c6cb35d7611fa4a94dc5ae439c5bab5316b142ecb6c2372a5e2562adc77528a94db2ddce7ad0e1dc738a466be9ab730ee3cb6e08a7a64496e1b004c1b34d069d62b09dffa0950e5169629c633ea96dc8c6cf520ecd57d27bf8c97e931bd245eb9afb8ef7e2759d78bde570517588fd5960dae79f5faa69d31cee7a952246bbd21712a6c1b5cd7d27aa70481eca6055731ca735841ea97f970895a8f06ce500a1b59abc90b3671b73dbdc97d53cb82bf62939c4f645be71af)
(br 113
(br 139
(pk 9 25 0xeb27b3546b657b5c5b66b388ce4f611e516b74b7767799fdf0e3959a2e577f431fe75cf7798f6c4ad910c29ef189cb67262254ebbcdda32de1c729e7293c8c2766aa72739d129699b3e9cb1c337b93bde273c7e5374e5b3479ea0fc32b96acc4a9f70e63c5b3ff40665289ce566cee53da0cc3b34fe828b34d8dce6270134e6bb32cd2a0d6a1177f7fa8c86e674b3f70fdeb826f9ffdef0cd39a0d0a625dd6642624e7a1ff44ae9918b3629f90a1400aa35f476bb7f21a770e111bba574c84fe4f752cd69cff7275c8371eb36909382e3ff219a1feae9b2eebbc6252d329ee4a19ee0e72227555167b328ee634faae609eb9fb993ef4cc6d1276e711cf1db0539ed0d7a1ded93f8916c72d5a9ed09ba219ba4ba64f77f96a7d3756ac4ae7129a27b21750ddc546bb1dae7393d96ec9663ea25b7932aa6e787ea1c4eeff24e34e9c93a9ef793)
(pk 9 32 0x4eb548bc841b61537c8a89ae78ed3dca853bad50d1ecf9a26297778bec387e97f92ee277479e61bbdcace338fc9b58e33d98f26e0c6c717f51df34f5dc05696b99368be6894bfd17c7e630c677fa8f615ed99a5928882be78852b8b1d6773968e53c3d7f75ce7241a13e245e71b9895aa5b398547ae5de3feae6c245eaf17cee228f49f4cb9b287ae3d79cd7d672efe59f4a354d5238706cd971972f9e587b35a85fc3a5e8c2fe1fbc23d9dd4943b8a3339dc129e1cc77f3bfd7d2e2a87eb4b324bcb3fc4224f7aeaa844aa1ce0a7bd39edd74d0c67c49aa763aabaec26955e2426e27e2ed55ace82f8eef31c1dca563f16a95d76e789d34a1cee55a3fd0e0f61cb886472c5a71c6bb65a5cfe3b599293aa35ffe8c47adaf13289cb47f18fa89ccb6659c291eea0be4d467705ca013b34b9071fd0876b53142a5d2576704c15f274f45f08dcee1cf6710dbbcadb06363949ffadb674fa3f929056ead71b55264faca5a38e32fcb99a84cd727f443b90567128f433394b90bbccd5b112137596636087cb4cb971dd7deb87a3177aa75196db6fa0c3ecb5ce7b4fa97b316e6d969f4f7d6f751))
(pk 9 32 0x3099c76c693329444d4551adc85e6229d10f1abc7626a4c459d27588e60ccab76aafc4449872be938b453292f84a2bf6a88c792e5133b9e5f2257e655a42fe6a9e8aab96a889189e3b87be6221edb9e68bfcba50ee0dd98865da6d77344ffe5060b2fa5c9e11a2f213a2b547f58998e59b7c89e3f2fa8d2e28e289f856e42b547836f6339fd3bf63fadcf6e94c516bf59b1473e734674bb34c58d7305a751e22fdafde78e5be29fdea86aa87ee981e45e6cd5a894ca791d71d6aa9de67973da76291302950fd6941d6f7a111dbccf2aabcdd35cea1d7a2bc44b66bb0fe7755596078aabb74a22998dd8b1e710b17708e38ed762acd478950f18cbf63c917dacd8ac4653992ceec3a8727aed8b8410ad62adea66098b188a66c766af93f61dec615ab76388b1cb936cdd5184eb3b8ab1467198a54d98baa2fb822ff9f117d881334a49ce987ecb330da97d33972d44be109e9417e3ed4dd5dafd224ca60e2953f54ecd38d986c44f32fa184b6b8c153fae7382c49bbaabc4859a9df2e4eb3cc29cad53a626e9ee8c1163e2aec1b228ed9a250cb238bd2dfdb))))))
(br 121
(br 123
(pk 8 25 0x3be2250b9690b146596d9338d5bf2789dc6da2c8559af9ab8d0c9f99a86c51e44627fd13129edaa9e448f4b46d19a5f7ae575b12b0b145fbe98bbe7ff54c572adc45450c7a12a0d690716b559a42331d3114feb18d3d148f1d9876754ee52134d06c29fb8a26cd2a2b9eba731eadd735daa7225a5b2cca868b6aacd8dd69b11fb041c52d7fc46fcbf1b95239df5d65f99334a36cfbe0da8928cce8a3ff87edc97e9f889b64f75a187b4f225be3be238c97f449f87636b11ab24f4314ffb27f135d)
(br 143
(pk 8 26 0x7299598bca26087dbebe6743228ce4a42cea33b442c144dcf4da2c2fffe5d7e27e36aae90ee717d465486a98dd3aa9da5b94896e331742a47342eaf8bece3f1757ab7116a866b6bb8cea30598eece081ee9b5433669bd7e415348a5de115c507e7fcb6bf6edf229c11286cb6657fdbee78bf7625430fd3f7ba9a4515eb10d2a4370ad2b557eb7cc5769b37e26b9cdeeb06686afd4d82cdeeb76977722e86754d75cf5f54e19b345722cb435d8dc223d2fdb5fbad69be86316759ab99457ee7a15d76d4dc7)
(br 127
(pk 7 29 0x2aba0db9ec503d9a45ec74ebd20f70a4dbbc856da2c1f722dfa61ce457a4c1dcf739c8bd43a2d8af2335cc4e0f836c30c198f55c151cea3402bd2b61f17ed1989eae72e7593d0445c6067849e2aa6b351cd1a5c825763b3573b36aafc2ed1bdd7ed5df3349ee08543f5cde92089caedf15dbe19acd69cb35aac67057e2ff599)
(pk 9 26 0x31977590d9a3d4d728f4baa334d7d8d7e1749f5ca97b3b7338bf1e57191757e9a68f82836453d0ce451ec81bc53057eb9974233f437598abf199275b90b9f148a18f9516fb2168f909744f336ac64488fd92a1e9396a6742cfc08d8bd7ecc670fea81feb5b82d7333883b12e427b39ba9d5b97eaeb1daa69989cae71cccb7584716fc5f2dcf43ea9d66d5391ca46e6bf0ddb0882ac7375e2e6864be4f45a757389f1eeb2d58b1d53b34eb86e0828c1b8e662168fb38f5438ca7ad98ae45df3516e9fd32ecc4ce72e9ad858ce3d60908b6c5ec75fc211f767192ba5dc5161575a254d3667566832e96e7e8f182e41ddb19bf3aefa510da5fe108afa97c6cd274e7f596c363d1763cc58519ecd8e8321e6a9a511f198be0badc8b8867a9cb98b5295c271ce3b50e3ae3cc8b34fc6bb6259a8619bdce77c2798edd7cc5463d63b351419c6633b9b6be914ca4f6f95dee8b51f9))))
(br 125
(br 117
(pk 5 23 0x12a26cfaf50cfe4f289eda5ba65abec513cdeb17acccee970b545487269982d8d2e22bf)
(br 103
(pk 9 36 0x8c99757e8aabd5d87e9d31375f6d524dc8dd89668b45fa844d3a8e5ae325a2d9b356a9bdf686ca390b0bee44597d6673ae754e639e83f8f0d37282a8d87ecd317991e066f21115b953d29324f1cc14cc3366aeb478770b5cea9c7b4a63280d3cfe0eeca2eaf835d09140d05658bbb52ac48eb8ec6d5197ec5a464c0b63e2822ff3a32e6e0502e6f73cb286bb5a6eafd66a5cc53afb6a8e940df69763114fcde5f629759ae473891c9b82c19ccc6e9fe3c034f31b0ed8f63bfa99b120b0816de141f93cb3b758bd538e4d32a7566a4286f31ea66f63f88a197c3610ea6e2fe199c576d574d4a743b3ecd589325996c12a6326ac97c4ee2ffd877932785f0de1905ff598adab34528edaa85030069d0fcf66750e624103d76a5354f6a854b8a8365d66a64b63e2e10ff1ebb62b344d31375cf225ff14ac3908f47f5d1ce24117fc73d886fe1b18efede4e99cecb3aa14f6672edbbcfc93622cfbd2a9aecb52e397b12aa51c85b123b7fcebc716e106d267fbf)
(pk 8 25 0x8ae9153a44b14f313cff738df8b1889d4c49ea3c5f227d998af67580e19e734861609e07c403c5c2390ce2c3bb159b8e27914eb67bf03baedaa0b519efaf15ff1da3c463d4999be60345b2916937015874fa5166a60e6534d7effacd9a22114f2a5cec50d8fe6ff90cccfe379b147a2a0b458bb7fc5554a5d06c4a3d1d88e2e18b71ce3d2a7d1d3e385662ee2c76c219dfb78ffb7b1b317b54253393d9b857d150b9df5178a7d34b51225d2acc0bc597314fe2297fb0bb251745d0d1e22f19d3e5c59a78dd3f6f13d44f6166ef15c88c864f0d8fff61baa78cfb3d05ea53ecec27d4cc206973d836863baaacf89f33007863d7d5ac7115f)))
(br 123
(br 102
(pk 8 20 0x6128d7cc3ad93f88ca7661ff85b84848c13ea784c876df577d96e1a66138ee235cd96fb43be88b1bcc3b03c728a2effdcae5b67f73dff27992ce745b3be233f0fddd6ef70953f8f3147aef4e93dd2e1c9b49157fd3be635413233158c981ddbe25711635f5e68661c5fe8e5ff2f8bab72a8f3d85d2b0d8df716248aa422e4dbdbdd6e49ae9688c65163b7fcaefbbf)
(br 174
(pk 7 16 0xdcdf1e2dabd8f45177cb6c6f5b32b9e37d51168cd52d91b116edd169379c4c63ff114470c84b74198fbab8eec65f79afd435bb2c7554d26b486155fafe75f710ed91195169374daa6af13a787432ec1e3a24b7a59fdae9ff2a7d3bf3a5192da2236375b61cd)
(br 114
(pk 5 18 0x4f9cd6dd595aac6a9ba50ddabcaeb266de42fb229e9fd66bf7161)
(br 192
(pk 7 23 0x3a3169e455cefb62ba55f58dd76a305445f20f150cf60fa9fb288a5baab66662748aeefc9d248bb7b90d97b554aab8ce83e9550051d16f212d69ae5e6395fdb14b6ee7a141eed788b6f6be4f113ad6917e62db322dbd7f1e23d6affa2b5446cc57e33ee45aff94170c15b175f2d62acc448b3bafc8b9997a7f955eb728e50bcdcf14a85cd23dca453d)
(br 185
(pk 5 12 0xba6c7fe282e44b4416f26c1e4dea98bee13990e49c95ff)
(pk 9 30 0x49936ba5f6693c49c7d98d12545a49c6ffe27cea154642779de8bb311ebe9e49db66916de27ada889ff61de7e5be95c8276ab7cb372c5538bae3a596dd4ae86fb1942eb41d53f8b79e6936088276c4c4249db6295ca39f2d9145d2ad113cc5aa704b35aeb54e750cdf6874a6478c48ad3135b28551bac9f3a3abd916514330513629045193ef0772293fb3b7d2d4a6a944931baa24f213029514553babed748b4514581485ecbd3ab67a50455da96dc45c7f289f3a7a71334bb6f79c58aa4cb3b6598e64d9aa37589c9e3da2dd699d4a7767398a17dfc22c4731367cc149bcc52b144f8f3da747b6b7d2d98a1edb37dab34a96ccc8175d2b8ee8551b348497b91e9de8f62b34b536beacd46428ae55d8cfb915cb544d34c2ea36b337ea75fa6ebad87307275eca9d0885d67b515347f322295116fa0ef6d88c4f45b0a5b22983b9e26a9a9d3d9ba16b944cf75298a78e68c365cbd9d452aaa8545a9a8f28aed46dcfb71ce699bee46c188436654ed8539ddff2df4a934e64545a8c7a714f7b8e55566dba165f6a6f0a8f536b64f304ae5f54ee52d5da2c4b1e0953c7a9d72887c48b6ce3538e62c55f67dfb9bcb33352e1))))))
(br 127
(br 117
(pk 6 19 0x6af4a6aa7bbce44ac5288aad86649eb3f80759fb35cd39a6627351c63fcb8977f058ddcf7fc29c4eebbf)
(br 114
(pk 7 23 0x1d329a511747bfa7e9f546e457432fa5d68e89d85a8a333ffaa2721a666e3a2254311b6247f28bd999e727c811b7fbf1fdcb5417f2275dc5716ea9882cd25f4b9e87a1d15afe6245df89c6e9d4fa8379c2214b5d14efd97e6246e8fac397ceab71cb98a3e611be23a3d639863cad3d15fec2502c8daf86f2e11b4bdfdb)
(br 116
(pk 8 30 0xc2be1cafdb117c99ae08ba7aa9fd3abc4f4ad3281e9b73c45fb5b2f8dc16415d8d5f4a6c6cc241cf4e4d4571073014e2ed1164168c3116ae3b157db54825adf9a53ca2cf46fad5bb49c573c51778ab31d82cbe8bc615e197dc7fe1abc62c7ae7bed8cae6559a78be1ec32797734d84c31eb68334883a8bf8fb3b6a905cf0aad5b54a2727bff7e12a8c9f44ac6a34538245e20e4498262df8b77c7f5f97)
(pk 9 28 0x6127b34335ceeb49314b97d6a7446366bf13c33ef0c5df2b85cbe199179147a2aa1afc4a7154ef3759a4c4aefcad8f7fecd8ae9a26172d4311b2bbcc75715df916b85897a8bcc52dbf30ffc75cd18e3fb89e62df9c7558f060c6c57bf1075d27a746e3686e6fb126fafb8917de48ea63abf7bf81d56bfa2afdca6162d52e912eb492faa73049e2e9e8b73d5177db07ae9ef31eef3ae486ec491ec65affba96f24a9d3dfc3691e5127afb907a73daa9b1e945d4d34fa3b313cd4e54fd6448c6d46e3d0a793a87e854bbfee220eef392291f8e63eee508ab5ca8513bbcc11fefc89b61eb125171633053abf4fa236b7267e16e3bfe60afdca2562a1817debb63279ca2fecc538af89d2e5ea2bbc458647ba98512307eb01fe65ffd8f47324a8c72457fba3))))
(br 139
(pk 0 0 0x0)
(br 143
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 114
(pk 7 27 0x9ee725ca45ed2de903caeea72d2bb128772d9375a8716910f7c9b2ca1dbd2c60b32b9ea1d76b9a75d311d57fc2372e31bf2fdb38ae687429daa657a5ff22f12a0da5a1afadf5fa8727a5dfcbfb30c97d065d21ef)
(pk 9 43 0x2fceb3b994d9c71d82a507c39aa6d2370a75eb9506a34fabe97a54dcf76a7e5b754ea265ee1c9ffa46f667a72cee15d2d762dcd88aedd2aa625b985566bb18d86d74b9a8697f704b349a5de95bfd5354e3318158e7354e14e109dfa547a7d5f5467a4e60745995cf854c7630ce735134b1556cd29e0b24d8ecb8affbac1562888eca2971eb02df5d2b1dd35b599533bb1af84edae29eb866b9ce4a23d27efafcc97397d1e6286d463d638ec28db62b2a245984292ba53ba5cc6d2236cc994b6be3a5321faa70ccbea20fe0c2b1e34894be238e15a345b7dee4e0f49312b0e67f3b98f53529a5d8eda0cbf7ac16650fe65beafa7d6fc323d88775d05b66b9c7e7059a9127b0cc4a9d3389d0c7ae5279cade11a5665b6faf81ccb7d2a3cc4ce19eb17f1bdceb7f2ef782d13d7daae9ad997f2cc89edd67227cfa5f71cc1614588398b7e61df09cee11f7312ee688962f911ecd5398dd0ab5288c97aa269ae3abc8ff73cd720af5ab5298974767f3bf1))))))))))))
(br 91
(br 203
(br 160
(br 113
(pk 8 27 0x556c2d9def42e1cf26c503d16ef15596df316ec7224b9782c579c3efea15b2c7471c105f79c48d2677db28c0cb75283e39cbb2d8ba4d27138c5cd960b611ddc866bd32adbbd16df15f9885bb638ebb22ef7abe2fa1af65c2710c35717b8a5f013dbd51e1f1e912a9473a589c69b6f388f7f2a6f95994ae930a9258558a5647b49ec461f11ce509dd7a1763ad99552e2a263d3b5843ebb05b7de7659a526570abf9ef12212bf990c0c63a5f0de72b9955282db32eb43b988ba2b9763ae6f388de5e6033b)
(br 123
(pk 8 29 0x935f5663d535b2176fb0924aa6cc42efe87db265e94675fe2a925b08d30b857765cefd3db6536638aa948fb9efcb6ae2d64dbeb3f382ea4c9a3d897f5b30caeb36f83c09ca8ba4e2c078af9886cea9d39ad8aca2bb7111724ad588f0796a4812ba2b310ff2bf7926ec936627ee4b9d4ac395d777ede2da9a1bf12ba5fb16cb0a8cc4b3c32159a6cca07ada4fc0fdf79cbdab3b1730bc32d1bd5cef670f9e7d91d78a480bc34993c590eac752b9e96cec8c24c744f26498b9d2df96aa224e4b0e27978a25655df43dbb2fcedbe04435dbd2f554cde7f4e9bb16a94b2ef4bc5667139ae92725bf61e711dccea8f4fd56021ce5b26498fa66d97de3)
(br 125
(pk 7 19 0x43c71e99982fb00e7f61649e13d4aa71b34598d885dc324cedbd5371626fc47fd958df7a2dc9ae6773ed94c63398d0c8c33c1dbf151259dd2f5a63638a309bd6b154d4188c8524c7cc86cb32af96cb78cbe92425d28ae75d9d456c57b)
(br 127
(pk 8 26 0x9b4b6ad79b12fe5dd1d4d51b5cd768318241df91b0e2b9277e5fdebacb4ce16baff5be97b924c07ad920edfe8c47ab81fe4f6f9c3bfb3ecbe945e48e46b693c67f4bbbf08d857f7325ef4b6aefb4bd25564e4905efd2e3d5d88f0a3b56a9a671d87ebecac23126b7121fa6715856e5f6bd61d6aba62a4dc57a545dab9fd4fdd609bf5b6326fefbcfe9265cd5cfe96df9ae8e62a4ceb2468f788eef3b15d7e9b5f517877d9de5b47ad3ae3c7)
(pk 9 34 0x2196aa52389cdd4e92576337a8ee977163696cb0f4552d751e0a839bb9ae3b64b90ba9ad96908e8c47dbc518aab7b2b2ecec0ea2ba5cbec73f4ea3baddf6dca1b585a484c41255b393a46c4e39de8bf3127bc5467b62a92bf4466ba0d528f4560b779cbdad24f7c0aad3bcd9de23bb2add4722724fbd333a9471854835aefd902ac976efc2a5d15b7d7e23631edc9950a8908c8e3682b7b33aede745a1416651ef2e5c13c9f98235ac2ef3aaede6831ecae3c5d5a9b38d2ebb5f1d956971dbd5d6e262c242670cdb234e319d7c979d77e3810571ebf5b2c2e2930b76ab524ba44aec562fa3d773ab65738a8124d88ba67ab1d68c76f78beae47e2bcef42a7792646a9477712d63bad8915d5af51ef31daccaec5f201069d6812397628cebeb345a5ea6906b6aedde7601f26200a15d5a8f4678f4d8acbb9d5182454e7ec3ce84fb2345bbd2604ae8f5b599897576638490f09f7e4abf3624d272bd157f)))))
(br 139
(br 167
(pk 8 26 0x121182cdd261fb8c78f96ac5d29e7dd3a276a8fee4ba05813ceb3ab2a6f65787d56bb1381bacbe05ab8e50b15efa5f01f78065cecd5339011ddea6089ddf6c035b3d724b717b9e377a8aa77713bfa575cdb26f5115de4fe5101a6db2b6939984632c5cdd2d629ae5d05b1227c39efae464bf239b306e85c12bfbc472723de754720b624feb349b5441ea51ecfe3e3913b9e9b3834634f3a8f3d9ae6e86f7699a4d46577173c175a3b6a818beae6feb54ba89a5ee45781f55fa7abf84e771ee8ca33b2e6161babfba9)
(br 163
(pk 5 15 0x304a6db4b4cd1607aeccaaf2b82dbe37d4bd72ff15)
(br 181
(pk 7 18 0x65953b6b995352f76f8895396b9d36455f4564efb45ff5e99e29969d7f1489e4cd513afb560155866bebdca849b6cb3dea75631b2eb7ccab9b15857d45848e44e39575b49b555ec2618f00c468fe511fabea55bd666c72ac79f564d5e39bebd56b78bb49151ed8fc5419ec805b35ab9a6d5361292ff1f)
(pk 9 33 0x4d83f9607dbd7ad2c896fe1291258b483f214e47b5dbd7d3825fecb1141fb32cdf45e75ce18bcc5ca7ae69883ba5224e0a8ce4a9ee2b267a8839149c22d9f78df8483a65696b9b29dce707d7f9f441662d19968949a926c3066d964ef3995cf09c8cca75d2e629c2ab4cb52075e658b5363f6c102b2d7d79e6de6acf48ab5dad3dc46bb6f0fa74f6bd153b4e64ceee277a8de9b7aae63713bdd76ca63f7aa652e7b1649962d923b3291782dbe65d5ea95e3fdaa9262651d84d48bd562373dbe6f7977b1c16f53d54c582349d596b55335363d46b74187e2754d169332ae6236f1bc062e5bd91bdeb8930344abcc2d554c3f3d70bdce37f9cd577abc6fe4f27781b10bbde7b2bd6912513a85fdc978b4dccab9aa6e437aed6b9e930789fc72da9571944da7c754fdeef69ba45e6bb2d7d5abd57c9816fa22d1cea99399526e2cabf255ae84fea15e7b7c0849d5975893284bc8a82c2e375cdcf154e5eedf6289daa5277))))
(br 151
(br 180
(br 66
(pk 7 24 0xde2a5f1687f5edf92b63fce434cbf198e3d3642d1aaa0ff2cc953862b4b96f895ec48f5d18c41c6b85d8bace08f66485a7721975f79be5619a328c7ca30f856c48464aa923cc46efb0399eb97ddec66e85cd2c2aa9753a0937adefa6f994531e89aaa6f77b0bef547b5b65b4b6a8ab0add7d4951bbefc8f71ab)
(br 92
(pk 6 24 0x3923a97922afaef150fd24f65d1eadc0b2f92596b713685bce332e2bf2cc7c5b1308f65550cd5becc63d0308ca9995840cb31f05d4847cb89)
(pk 9 31 0x6715f48a5486163d155a332ab5b0495f2e01df95e236f7d95e57e24b4122755afc8e819bca3321594f78f58d2e0b8f679326e5d02c6e8fa46c5d1977a8ef57e5fb1819a7233c88cf43acaefc463d4b846be0590777bcc78553954c4e86bf454d3f95fb896e24f441ea2f2fe3cc616bd1b8ca5cca93aa3788c07f762f18dec3e5fb19fe0ae242f5ba4a8c3f310ccb8ca7525a5637deb5e92c64961f0e72d590ff31b915c7423fb2aa8fd507cd7155f148a455c9a65a5799378a40c5a3e4780efdf65fea91b1462b528651955f8251eb723c7d566f0ad8cbfb75f4ca6098a8ca40c8f5b9e93a72461cafabdbeb7624f5c68f324bfed9b4b72e8f6e4655388c721fe464363717b69d0abf4d3dbe242ffd51552ebd2fb4e3d5fbc9942e8528dba5d8e8592b622ea3d465f9bdc9a4647ad30ac0652321ec747e624abbf2920e15fdd8bd7751a25ea6bb54d3712d18da141619acdca20e625757d1e87e712b389891adc5215df5bfe4336d7eab1c8cb797e29863e634b955721229a5faee2446d6685728de46b70fa8c3f31630aa9192fcdc7a065b05fd87d)))
(br 178
(br 156
(pk 7 25 0x232134edecb390aa91fe920941a8c83f229ef14f2985a56d560ff1f0300c46d33fab25fc321b1d33796598265139a5be77184a2653b57e8f97723b9411c7a934f7e29860f8597d23d15bc3b9bdc8a5a5562fc0d5669b61187da7c43ca914cccbfc170cca69320ef530a74cc3eaf05aacd22259451df898e245037977aacdea31eaf4ca320bd5)
(pk 9 29 0x34d71c471742adcc87beed95588dbfabe8ee455f9565674a3ef26f05dc9740fdca8617471dc334672bf5b2bea928c21692f8d36c3e3fde4c97f6e5b2b14ae96c56e4292b39d94963642e336a2e95818772173d7e5d018bb6cb4a2e211f21b6abd11de0e3b659cd94fd0aaa9dae7afabf47ab6c708e538e1731edcaadfa0bb93b4c8a4775b2b228c2645f523e32c7e19b7561087c47515abcaccc8aa2b11ed96ae52e76b659c86b640caf1e4c8cd841f865f05dc82d2e2b033f36e6cb1cff2298dba21673beac6703378e6d919ba3d8711c167dccd7eb62b594c33ccccbbf1f17d0d631fe72f751cbc0fc7d7d5b632fb09a596a377aac294cbdf4e2da66d432670fa134e0bfae17cdff20b323fcd276a1aab6c9b817bf6303214f22e1f1940e48d11ca7ebe87c3f4707fb21fe06975b6151a99b197c4c3be3b92f3227cf53655c91a6f452567b9a42cdf6523efdf697d5))
(br 171
(pk 9 31 0xb518d1cca8d4afafb0faac06e78c12b25f6615ec9333d266ce24bbf14b8b65e556d2275eec6e7bbd6ccef6df63bcadc69325dc34b8cbe66bf2666599ab0b8cb327a4bd6cacf2c7a9879a997d2f6f99288ee2b65afc33335b0c8fb897435cee594db9e76b8bc5dcdf6bccd96a94b51f0ee5639e2d95292c5fe5fbfa92d36272ca74a4653303052e4eebf558b67b38e5dfb29d069cca55606f72de38f73a3d2a6ab65a66514bd361a6a77332267c47c07cf6838a7053df4196954dddc0eea4cb88afcc7649caad3abf456b70fd7a6714a625992d91643b83d4953faebe945556314db0f9240c9994fa899e33bbb8bdeeef797d8f553fd9b3d58d53cb1ed0de783fc0c2e1fbf21a7b07f4ee7919b35e6e0e7b4d99d5ea9b323da9791185dd4bbe3c519731f116aa6d8477e34ece8f1ae56e7982235e9644e39374d8c948196a9b49f392666fbd5)
(br 159
(pk 3 4 0x37f64dd466f)
(br 118
(pk 6 20 0x17df658aa20e10752307d4c8ac923751db8646e4e0fc7d7e77c79246fb277c4c67635e49fb1de32c35e54a6e8f11a1afcbfc7adeab5b)
(pk 9 33 0x3dd74c51e1f8df03b500dbe61ce269782dc98436a751ece47a38369580736f21a57349312eafaf3b8b2e6c7691cab962e99a15133bdda19bf4ba1bb117fb7e3dc5467f65e933647e2548526533493499fc99794e24ba99f5c2c34b9d90e7880ede300cf6bc80d6c9f5cf548c7ba26e788d331565397fa5e0639929bbf025e6adf66faddc40686b12c2a98dd5519119957e2b6f173497d72a9dafb0785cccb5fe29c8bd337de314954998539751eb71599d89be9147a4db782d5341d55b09957f0cdf711f3ec6f47907e4452a44b2a19bf96f53137d24b23ced4335c92cb39b0b07f18dfc47f91e32f60fe123c3ec43289c7f8aa66486095594e14ea9c374d90b291416eb3115b2dc57d225a4f71e99d467b11ae8cbdf18dffbe4722f653982c6627cb9598a8ca72a8c5821fdf49352855201573fa917c1d2fb399be162cde5c8ad8c3337ee705a1afa27b983fdca49071731ef7dc81ef26e69d09e7093a37139091952b0e76a3d96f260beb9be6e496107c491cda41664bd624463ea44d8ff37a181e3e6baa7312ea8d06697ba49c90afa37bfaf))))))
(br 163
(br 143
(pk 5 14 0x3da863d3f92590e6643094d888ab1952d9bbd6d53)
(br 159
(pk 7 18 0x348d3ee07cd8dcc9ead72be2c330c69ea6755219dea2a765d31b9a662ed5fee7a9b9aeca4d969bea7ce2dd937c6f7a2932db066ed8e4e1da6d7335c88762dad372ed953322ab8df9bcb)
(br 223
(pk 7 24 0x15352771fe2dd63d5fefa696157877e286aec8a2d1f32d1699b8a1abb2298289077523260cd8feae24b8914571a198b0afb738b35272a94c12bb0e7b5b99d8417e70e75e98c9c3b98e1abd9645613482cc10222df)
(br 239
(pk 5 12 0xcbc2692a552b3328d7571cf11ddb41afa8b)
(br 103
(pk 8 22 0x266bfc92c1657527a4dc592cc552a645713524975eac10ec83872cb361bb5c3b3b968d7c72e7c48a328ab89a4d7638ec5505a6c5145304093634c9cb1737abad94ee260a9221bb881e2a82553435d995332d1f124c17ab4855529ae6096a92bb8886a49216e22a9c9072ce6c2efaa88c12caa6b30595dc46b8ac9013b9b28a165a5528f48af54328b8dcc1e944fe645405c4122a9c8eea9e5bce518fe3)
(pk 9 34 0xd22717d7f5fe55c446c75ceef45a6602456f87c4e664107929b1c3f20ea31fe72e25761d1e05dd8f5d76067e8fe4679cdca21dc41f3574a1ce39b3389eb52a269b4cd5305983398e4fec5488f86149ddc88d5e456fb1e2c297f1fdbe4487e656e622d72c744c2aa662ae336d214c94ccced38a40967162d6944d3e4913f364e1454b0e835a523a3d33638664fbfa04b3988332319e3a2d54e9c53761ce1fc7f5fedf058a97746a4ce60addd29a6693154e998664fa3fdc551893f2869c5c6549d4e516a9c122abe8a41609394ce1914ae22bd63c697a8aa451edcd67de44cb454ae3d0fcceb7729a780a3f91ea990ba8f892d2e50fcc154d3359846a57419df4cc16cb0f88d162a977717b1bed29ccae1dc2c3be3ba571229880806fa19609fd999ed8728aa773e3))))))
(br 166
(br 156
(pk 8 32 0xbf612ea2ca4dc4e07af469c9696b6b52b8ecf5bf6105866998aeeaf21d8778cee3c93ad2a6bf156e70c721539294581b9e5fad2fc8de7883b86cb196064f2624c0d7e0b0a94f1af04e649387e90a88be2d8c8b7b3e896807ea5cd4a668050ccf5b7de38a919690a71a4bd4b57e3b49abf1c0195e7634c662ca88d3375bc9a56d8ecadf09ff1419fe3d160ee3c5554c46d06f7217aacd53ad9696ad9e260bce06327bc9177acb9ef90f1c22f6394618ce30cf9ab2bdc47c4fc0fc62eddb4b759a5cf328dd0cb4feae7c4575bc257f931cccfec595e76de90e9658dde674183ebde48463e1515eac3e64f223adc70cab2c71a6b45d2aa2d06233b6f)
(br 184
(br 124
(pk 8 25 0x22c79cbc6bf3149b7d1e5d718b6bc328a5e0b396f994458ab8f657e1a5533baff8aed26632204f51dd48a6e60143c23163af04455e5b204a4b4acc7de2ec87e78b2d7130456226549b2d5e47b3aa775b7c0c865a2a976f97345948ce0679ceedf6ce38fa2dc74ce47739ce427432a994b616df57c93196c88f98c34e302faec20905a4d1e459dcbbbf6f99403a9dd6498a87ef3bad8cce097bf100bad53dbab)
(br 137
(pk 7 28 0x3b2b6c99d5ecb1554e1fad00ccdde9345b198add1d72a264f95fe42b5d16b1c90bb1e3bbd5ca42fe617abc80b655ecbbb00a5c551e7f0fddea9d768b613d71abcca6432c7792237bdc044788777132a9)
(br 59
(pk 8 24 0x32ef6fbd4cae2027f718df249f7298fc832051ec2bf4b9dcf71dd746f71211dc0468a3c9d8777e386402776f994e57e6e2fafebf79b986fe30244c73fb0e8b6f99526e2ef57a919c5493325cd49276ec6736c31dfdbde48403eff6169fd5357b7ded49a9af3b8bbd3aa4acb62da3c7bdc87de3467e96cce6532194fa26e523d74bbc39eac74fd72975098ff75604f16c260b8adafc088ae6657dabcb7ab77b951e522b5dec8fbbb1f)
(br 46
(pk 9 25 0x1576d6c9915a15873beec1f8f80d3be08dd1cd16f71136db7b58715824b6cec78ab4747bbc5603020fe9a3796d9cd6c653ae2fb7066da6f04c370ee8e81e7698ed5970c4ee206f16bf716ff8207fa8de43c75787c063d16cb0e09aef4e008ee8556cb71630266f4587e48c747671091d3c18692ef1f98eedc4b503ee2c88e3285c75f4478f0cf7b8bdcbb493b5eec3b78640e7e83f5b2161c569d7ba934e29b6a3a998662df66f01392219b81b8b91dff6e07edc7eef0ddc83ece2bdd57355bedde8e0fa9f24e657ad277ec06095b8ac53e5def723a8447672dab6d3a3ab9b89bdb2fb7b8ac06e477a3a65c4a51ef73780c3e19bb11cae7ec7d0b55e3b4707e4b64938c45c5e5de19794263e1ce2438b033c90a75b2c3bbdc44406a477a3ed4bf67f716b8e9d238ea79d0991133bbcc7453ef352919fdc0ff472782647692f2be81787664bb034902b988ea43e9f)
(pk 9 28 0xe6fd17ea6ca924b289d266f3edb2018f49fdf99cf5c2ab018b2ffacc677866131c9e23281e11923b94ae926e213e331cb88807ece50fd0f6467c390fbcdf8e154c124aa6457611fb4999585b3e4373eefca5c467223e379566fc76307e49b7fd83e44c66e22ff70571fde31bbde47fb6de1fbb144ea438f725b77ec8df6738a19bc17b7ccf2f4746e07ebabb3b38e3174ce3e0637b1d8dca624fa38c449fdaebceb9cc15b112fd0fa7d8ee5058cf398ee973deac8e55bfbca12bc2a80f184ee2771111ed8ac169753732d3ee3d53bad855e1f3381a663ba5c727d87d693f62dbc9fa84b539b60fb1491883f7f3396ed5df8e392bd6a3b89f604c733e6a0586fc793711dfdc5b677da7455def7289091eac00cbc0e2615395aadded55bbcc3814282c569f99d1e62c27da7e62853ab0eb7f75d124065186973bceafb1501bf99d563bad974c742f72666fc634442035a04f761d16b68243ebb63cd4a9aff8ff411b028f1dca2c2a9d2eb64700cfcc43e9f45)))))
(br 180
(pk 9 26 0xc618e7ec32cb8b758defbfae29f27f64837fdabcada5bd59632705258fb57959480dea42cb79c55fcafdf22672ef69637e1db25a425216317d810064cc2e1f11bcd3494798788c9870177c5909a4a51c7babc3edef569cb5c5876cbbcd202cb4929b52bc23fb2d7bbceb98a8c965c404a5be760187c83a0b35d2653c6d93aa7759ae8b615eb2ded04a75a6a5af75b374651e236fbef943d59bbdec7b29a841f4b2e55987e7f1daa7758f76c0f0ec8d26fb3bfdc6f71031ed266f7b88cf4f73d825de07958cd58924e0fdbdcf2cb2dbe6e2ee2339348f5df021dcccd9271eebbb11670e57a90bba3eadb7ede1881fb149b8323f3f989741ffbad8088cb2521d9bbec1e0c9bceccab65c8b26629be89dddd333900fee2c474beacf5b9c321e9601e2f598a7c87dc47f291969329ebdbe43714bc4f962da934b0403c9e4c07ae956e7bfab987d6c2c05f3d1350747a5ed95b4b20790ebdbe760122adcf6236f90eac34a6db9b2c06f25b43459d87ea622da6a3f497f41f51300d756e26d722306fa5a483eba97acb7e3)
(br 177
(pk 0 0 0x0)
(br 192
(pk 8 26 0x525a874f645df9cb4f0c4ec7348771f22cbfc55f2ef7d80c2d1f4e3bae67297a83adaa9454ddcc12c9ec522cccc9cb9c74195ad28b73f190cf6d7329f2dbe6587d6ca4d7791dc8b4bae66bc301a1d2c9ed6d650df8cd70ed858ef25fdcca58e19e6da7f5a75a1161afd84c2b4ee5f82c766269019e44f16a9aa52cec8b77cab3780d94d2c8babbd5718fa735d7a62f2272a6ca77179ae0b01bee4ada2d69305167dc75cf65b7cca43bf022938bc795333127ca5ee799270f8ec3bbf019ddd7d1edea799cdd61dcc101aaefa32975b2d9fd534ba973c763d2f77e04b63ddf8ed26cc92635a54ca7cb9e3b2b9fd7ed2da4bf2fd44d27771f91)
(pk 9 27 0x2542cfee7b4b5cc7b4329b7c4640f1259543bba3a0b3b81eb98a49f198d0ed28e2c7ab5cc0f34b69a94b6c62a697b9d9e45b0fbc5a3e54cabbf0321fd80582005dad93ff13881bbc01bffb35cc10fb1a1d03c64e62c150ec4f0dda13e303dde525a632a8b4f415718d3313df10bcc122dae5f8aa274588053b635cda73903e1a3a609da6b9fde2777dfa8bf792889c07c4ed39305731540f1da2cc7f6de5ead2bd5a5982b99ed6d5b139ae5a874b2078eeca6338bfd5a5ae7be21846df7e2fbf62a05be5ccaa5f8cc0332d987c6f69f1c8794e1bd75ead3b04716f157b858c1327b1736fc624bf2653a918eded35e1ed0da5b4e737fd2afa1f13f17938fa982322ab9e0794bdced2fced16df77bee6655bbd6c02643e138cb64a8a6ccfe032ddf8b9c0b4b3fb8b48e35655d4ea507702ab5b0c9cabced65a90fb7cc101e3067f62cb1ad9d91))))))
(br 181
(br 156
(pk 8 34 0x1fc92cbfdca6514fa914e96fc1b49c2e9edee12d306d834921eca14c75e158b54e5bc27af58184ed2be8e53971a93b8e68c5b639fabca2a9d46be8eece0484ebf69dcf2d4599e1866be93a772318d4b0afa5abf138ff0edfe22a48edcf6a926b4895f477f3854e57e5627e514735ba0d33239945ad2eb0db1e0b459fc85eebeb1d5877f21dda7c72ff7c697911d5e5745c31195e6549b93dc92ca25d16ff77c5a39caf270739e7df18068b3289dcfd523c4775ab1641f5eb24ab28b1a4e66790b31eab4fc39c1286bf88d6d06b9e3b795ec62a05b1975e576936ce9c465feb99eca42a771f)
(br 164
(pk 8 24 0x2ddf511d99c8fc206f38ad7d496f152fc8a74bf6fbd8f64e0e73e5dfaa6e029bd1cccac206f522db792fc082cd22d71a93fa8bc6717f816fbc973a91d8acfe49c62907d231efce65fb8cf733b8278f28a482576bebca4caea940649224947a29bd6ff9980b3abad7351b198bd8123db387e6e808197d1b423f39fdea7abcede00df82e66118af942ee467b9233b4807c93ff726713ab)
(pk 9 27 0xa83fb7637905806ac8e6916ebb9eb83ea15bcb73b97e5b8e13a90ac06449328afd6c8e48cc74721fa9261628b2846776310974e6cc510cc17ca2d15522e96b487f5ae39a4a47f6c73ee348ab63b559b94065d229989fb9115593f02b48e012b499175e2bcd70491f65771680919d7e476a97b8d20332964a5737aa2d5282c2301d5a4d5f7a3aa66f729abbf3dec33ad1dc1fa3bdb2947417846f01b651d2bd9d6c0bc8f97b9e23b5cedc6df0dfee8fab0ee1657958773b139d5abcab6fbf3d4a9a93c163cccf37300773931d8a765bebf09fbd8147b496dae63af23378d6d07584d75cd96e7acc2229d94ea9995be860b0e757afc06635d02c8cafbd0335b2ec96f1d8f95c79d7eaa8a9682dbf9fdeb7956f63dc16df247b5fa3c08a202a345afab33fbc8adef962dc25591d3af3b20f747965bde77bbcfe1995cf4db2db2b3615b9d8bfd1631b3289d856672930aa4dd75606397b80d265722f5e8ec4e2b5223dbc7c8f3d8de56c21f6cb2c0652b3dfbb)))
(br 127
(pk 9 24 0x42b1c475a99c7e39f258769e1a2b0cdb86943c7b6bdb6aaafc0be496e1541d87195b9ba16490324fb87f83fc77f406f734d7715381ae86557aa03dbe6adeabc8cbd2bd551da1a0f859ae5fdb5ab3654be4fb0fdb66904c7869af2bdbeb792e492197ab7c29dca6934cdf34aca1d783e8f15446326b9dae7858a3aab6abc487286efa1abdfd35dcf5f81eae31d37a743432abfae091195ee5f692b66e24ccadcf246b6033964d4a20fc790d3313a6c121fa323fec86df6ab0dfb9e37ef4eca9ff5d77624cf427fb63a7324ed9fd3235d39bc8dc557a8cacc7c93f4976ef1bbfa92f37d146195c5994adf34d870a5bb4cd1324a2859a40b34d7933499457692e7187f8d3bebf6154e595bb7cecae277179af761fa0b1b88d8178e0ffc20f31dd46b87ecd8ba8f3919af3dcca672e866bd8f469987f6905e397)
(br 187
(pk 8 26 0x1e4d2d48c74cd25938a900a3ecb1b2f78cc66bb0bd2e4520629d39860e9375e11785e275fe6502f1ddf8179af2624b0ee4fecaf0dfecf616bd5e992af1c84babebc8eab6f63df7846fef77d9c87ca47204c0c1fe2f15461fbaf1774cd7e83ae7b8bdf64e1770bdc5f8cab017daf5cf5f8cb64e4a42e498d5cd391428e3aa6526e329fe33bdb64760582f86af65ccb31ec87d56fb491f442dcf03d5532af5843b119c807eefcab931ae9303bb00d46f38caa3ab5f4ab92eb34bf21552559ce5926bd7789)
(pk 9 35 0x1366bb9e44b63d8b6a64995b50749cb623b27f65d7d229e6ac326ba0cbaef4bd6a3d1d8ad567f69141e4a5efc3bde8693199b65d5e94eab08d255e39cdfa0d6ee94f6be9c11e96456271bbce77793f847d58cccd6e3495bd5d655a89eafe507b644228f525bc213b08ed7ebd973ad8c4e97d5023193b2c0247ec28db0f78d4b0afc0c92160b724092541d1339555f5c179ae5d3b4fe8f32c763f4670b7bcd89b0599f1dde1f975ee7b395bfdaabd51a0cfe22b363690081fa64c5b4bf1bede556032fc76079aeef0194a4bc8f7d5967bb9bb9e49f178ac17764cc06633b97fa015a5aad8dfeb735ca260af5877ce2f5eab811dfa4a3cb23bb6375da660b79ddedf4980ca71230416cb18233ea3b73c60c92901b7caeca725efd46c4d780401b1cf2588de5ee7b92c4d59ddcae370ad787fadfd877d524dd84ea46babc55466fde9aa7663cdaedf72eca0de3c3bdb6f888471965537a58437f2bb1f)))))))))
(br 117
(br 151
(br 177
(pk 8 30 0x28928e505731fe7b7b84b769b534a6e30b5464b9e28db9557f4283fc714f92f4c7518f1d5563bd990c8bfbc653915b60b03f5b11513d57996df16b2ae6d2cf33657951a64a538512d65608a26320da8d35ebdd474d5557ea3d0a49b73f818bd20da9fd6d2d64b9e64b1eaaa8f7942b1dda16d453f42e6ac2ef019c5e0305a66af32cd8b406602b390d12aecb2af636f8b282769ec2b3787)
(pk 9 27 0xa4b2b779c4e89b357bad8dccecb1066e0f91ea439d69462a5e87dc5eb5fd1544b0c37270c35386cb3d896261510568baf9be65a4d4ecc41f244dda294787eb69a79e2cbd66ce7b04df0b166ec1b933df5a3fa6f133ccdb8bc39fefab9e01dd88299b2c1dd4ad624cbbb862edbea50c7c5ad32edbe86178c5a2eea70e5c5f6523cc70bb9e3fd94ed344ed9286b0e6507b34e6079956ae95492674b98661fc498e52328ab26a53187d464fbb17f2c7b4103f52650fc4c31f7d9453243e6e2a5df155dcb8166fad3cfeeef1ba5f097a495ea39da03e2620cdefd7f4e7bd82c3dc487b766f8ab965da2f24cd87a0b0aa0bc69cce0994a8e4ce776913c7a0fc7d8582057347b0659b39c41cb3fae76f8efe6bc675cd1eb7f87eaa6f2f50fa4b2dcf31dd97616c2bd557540df2f7c550fd5cc5131d498e3fda54d34d7e9da0a754f9f24e7ea8837a65939a717318dd3996451777799b1d58fea2e6a57a97797f4d34d9f4618c71ec7ea453e4d14eb7c7a8f338f83bd9d791))
(br 163
(pk 9 31 0x1530a48a9fd76af658e5ef131ebe39bfa59be4a6fdce649ac3324d49ee6135007a5fa84e89227beb9d539ec6ec712a3cfafde704cd09b9abd3996bd439c41d165cf4bff44a0e89c730cdd60636fea4f58b3bc4e0799cd31ba2657c580824f487d29173e8b985b4917360196ef9171cc2a65b05ac6929252a70fd47185bbe524782ca4f53b20a2d378c27bd611685c2a4f9639af3b87f525fed2dc5ef4b7d73b08aaa9994774e982bd3398dd47c579d4dc13d79978dbe4132cff364caa292e4371bf16e708ef92f6392515fa5a8c3edf6303e6e857582c8ea352b449026319b581654cfe8ef9556524dd84e332d4e55ca980a2f088396d26580bd4df27220f9d5df3a9e31cc773e490f64815fd2398faf420d9e5976c119ceea639b1d8ae54a4eb441512a629b9913d49e2732da57a9b32ae6161c809c686eb5ae79072c552b994b54f8e78daa732ecc41c336b32c6e9b491ed94450cef392528d49502ccaeb3adac7f2ff3b81b601e829b1b87e95ccabd1060146560b2c65af0771cca900a4444b2c5577730b77ccabb4f97)
(br 166
(pk 8 23 0x5f8ec5fc3bb15f9e5fcdbad8ef25fc98e7197e3e2be6c9b973b4cb8990e83adafcbf3b2ba3a1dde97e3e1cc3659da0fbbce6fca96d63d9267ff01e54f2d2776822d2dfad9371adb244c7840adc7164ec68f780f8520a3abb0f90e2c85cd4b7f25b52b49f03c766989f9b20aecc4b1bf8df3995e1bc1f92ad8d5fd296d2beed1d3b4cb2e4d918f3ce65793cf1669d657a1f6710aac04a7346247db28ec4cbd4377a83a3a41625162a835d929de139dd5622375fa1dc7cbf7cffc45e31111b5da4d06256157994dee4662daac16ef45c34bafcffb28bf8b5582f6967aef493dd60655c99076e5595fc8835e6f913c11f97e3ef613827bf7a9dab57a9313e6e571ac88779647626bb73d160fec2eb2aa2c84099f34f64d928bbaf54acaef69)
(br 160
(pk 7 22 0xda5d072d5775c315f7c1fb8715ea54db3948deabb654a593793d137263ba9566f832ac08df1649392a1def7565a72c74232e583fdb29458b683b4b5ccae9d3aa4c762dab2e6b65619dc7693692ced95b4d9c38b51cea5a9071c2a82639273bdbb8b42f625062abbc64cc0cdad84a61a0cea2781eca2d9b0fd5cd76cb219597)
(br 172
(pk 9 30 0x3350cb7e608dd33615faa9c7a151f5b6f3ddfa6f058ec37f53da75e9668539a4c12c9974b1955387de0a790f2daa0fe0c3e8c95074cdaa3b2e645ee42fe021eefc230c04fe83534caaf5fe4d87f163bd7f7354e449ebae71d83fe77a40f9fe4edbac9e11f51fec20266a1bac76d66968e97e7fbd299b55bc7b6087b87160632b4b0c10354e830fdf5c8905bd62c9c593388845fc05968345bdc36e39333d8ff31dbd16d527ab80276c764d56ff2ba01553bd44e3fc274f75d58f7af11418331feb44ec2372bccb8ecb5b3da668b3d43322dec825207c32bd5e5c1f2788dff268b3fb2daa23e45bf4a661f79d738aabc4e27c5a7d6133ae6019700a8c3ea265d98d21634bfbc84549064972293b25e2d0a670fb1d3e92f84bfab0824fe61956398643637fdb65c984ff2b6ae19c09a67f45acdaa6aa4bdbdc8b72f2d677)
(br 137
(pk 7 24 0x1ed6d9dc5e0b117a48e527f157baa71da0dde3fc787e61c046cdb853dbdd068f24a0c7ecb6b0eef427b58ee8315a32d8820bc6e43bb1917bbd530fd96931124ef4b7e92ba0eacd52b9fcdfaf3941b2d7eca5b1fe652b9ed2789)
(pk 9 34 0x31c306488f8e84cbba5da700cefc6af1103d2f41e14c783354a89cd5fae49bb0878e83bbd3f116cabe3c835db9283855af2baed2536d9370dd76af0bc6f55e24bf21e1cd5327a83abcb25fb04166ca9778e7c81fa97f0089d6d5b5faa6065aabc4e9b2bc0cb8cb63b60bb309f545fa0659db319561668ced99719d85fdaa4f6b17ed7b9b58d0e9cb4e4969a6c97bd2bc7daade83ea608738ff22f41d3e8acd56eb24b4cc892b90d7fbd24f11082bda965ca4236c32d7a4ef9255e673b936609da37426a94aeb7f9d5853349995be4d88a3eacdeb6a5fc10cb2faa5598f6c097a699384e6ff25786f2ee78edaaab8315f184e2bb7a733bbbd4972ab54546bc6ef1bd07e46b7f21d584e4f55811ad34a594ddb2fcceb6f3665b53fd23c5fdb55a5c6e47c75999c6b3b3d719c8554457f25265d92fcca5962576d541944a5be3ba4c447c66046df59532c82f971049d84549e21ef29012ac7e5aa39d449d9224e44e1f8a8082f11b51db893d60bc82022b7a22cd9fc9b2a376bdcb7bf455d1b6af3d891ca7f061f7b)))))))
(br 113
(br 108
(br 78
(pk 8 22 0x4485425328578dcdfd2e724ee5ceec477f0efaa151b89c8f36d93d7cc2a41c227c4ee712723aede61c6e6f61fdeaaa668b84e44f57f0a9076cd79c6de64771f38891549113c5e709c83b64feeb51af8f57f7111cee1f88b1ddfd128ff5dbfa4cd9749cc08ebaaa3c6208831303c55257acb610fd46a950626dda12de8ed9222a32e796782a0e254d82c7f994ed8985dec13f90ba1888aec9b240a1149d527d47323cee1b48ec6b4a5dc4c6e9b0bbdc93aa23eb8a3ceed44ccb3de2f13b4ba925f4da2c04fed22500e78be4413fe33c9ed13cd1ec2aa08baaa17f144f8417713b4bd3b44a4faaa17634105e6e74078dd36414943be1e41cc572abd93334a39e6ec7f9aaa21990987e36aa82f1e21b5108127dc2834f)
(br 151
(pk 8 29 0x2d55fb222374da4ded9b3e9649b20e3f7d734151a497744d7b3f71b18947cfe189fface660e5d107093e29b239d63e749d0b27fee47d549b0898f3b587412d0581e92d90b6abef849b09d36c6891a4ade48e0b3c9bb044133537d046e45e20b39c49dff7305362eeb2f57b083858ed89aaa1078f20fca7c20ef98d3a6e7693b364183cdfd38b9364fa5f1ba0994167aa4acc2e078dde6bd553d63cb4e0a4c2be2548f3d8dc259d630ba263abb4c41632cd89d417aa1a0b1b99454b56555167098910d41837f5ee375eaaa875e3b649dc4723da5853c2a415abc82e1ba0bfb3a1f9742b467ac93ca798765de973aadd841591541647ad32a2692bb63d5)
(pk 9 28 0x6fa090d4fc32fde91c17af37d5d84aff31fe9b4909d71bcd6144d367776aed961dc2e4527737a97a5e88e9bf3175da8cf6c2694f1aa935717eed0c56aa055e4eb3f711d6e7b9aaac2fe0fae2e47325f9bdcd69371b99a50c549d4ff9c57f915d9182544af34cc0f495ab2c636575f444668baec4af35efd7b9bd5261be9dc58955584c4eca8c9bf7278186255062bd96bd2a1ced5115f78bd483f74e64e93fe49fad75b7de71e1da414781e771c4eef721b51056b54ca20cdaec1a50c8d85ad6bc3ba6cbeaf15225790c0f3b8838f5557657fe9a4dccdcb610af9cf3c982d547e74f894777794674b48e425df30ee155ce8ea32eaf48965bcfe445de9eb8a8563daa32be8a261ce76aa69379d5534b2cac23f9ec8613bf94f270893b45cb541c0f51aec863705dda5d97f2cae252ee89a8d89d525ee0fcf339ec909bcd6d2ca4cd9e21b5a70fcb40f3aaed898f23c8fa7687e8ed414740f17499b16acb716cb1c38782845d761fa8cd28f41a7803d890409bdd460bc19756b7313f1ec4809dcd93fa0d3bfd6a93f4e9071e3ba8de73aabc9f4e6c38be9ed57f4f2d94796bdc7ff99735d8ffc4a4a3e3)))
(br 123
(pk 8 23 0x8284ae21a1b569ceb36ffaf456f773dc5254d5d6a89f534a8ecaee2b36aae973f720dd8efc3c36c9d4b49f41ba566974ad19879ccfe213fa7315f3404eed4d4faf6b64d11f8832179d76f6ffc3f4e65a2e534e213a13118db66d47a705aaef18d18a363e729bbe5a8fcf3fb456f61ed885cbad5495d8f73e8ac3ef6b7d734e67f0ff145aa9a7f42c5c23447ba68b50b09ff1210dd96276836d55cf26c5c426ec67f06ec48446d55835d9d45685624d1536748e9d58904f06376247ac1ad03c59bb534346ee6c9f2ed7471270aebd8abe8f5eca87e34fb215c4a1a1f9efbcc5d52e65cf12d55dafd15fb8bf70ee0c783f4f)
(br 95
(pk 5 12 0x9f5e4765aaaa15c6c09ad52e20e34b652e85755b)
(br 90
(pk 9 37 0x3db14ddc0f4faef631dcc1d3a0fa23654ef1b41789b1eb132b7d16e257634ff0e317689b755cf2d4f6c3afd05ea369f53425f175614331aac5744ea149f2a1dcba76b7d3689cbbcdb219a732b89f5356a5bd97b082df4dbad66576ab9ef7ded113f5d4bbccaeb61b5c6c09a15b2ea42ad0f7c8b5b2d563c4868b0e557ea4dbe19abc3358ffc829b79d6d12cbb54eac65a5777b6589799d96a8e792b1376ac3969071c6cb15db54b6548579625665a9b4ea257f1891d5ef152f06317cc7e4b8c6be5dcbabc7e5a2715bc939b2fcc97a958727c558ad50cceaef07ef67fd2f0662e24c55cc56c6d54b9dfdc5d1dde766b155edf158662a91c3def69d067527ec518906ff1ea0c5511b779515bd8256c8aa9af6d2dff1ea767d79315fc638cb4d51ebfe5a3f6394d1dcbe07b2c762b7fc7a7f6313fb8beae24e2b54497b9d358ed8c7a7f03dff222bd6bdd1632eab18897796419769)
(br 93
(pk 8 26 0x2ed6cd9054d6a8772dd2d89195a63d39bfe89895e45a9761d7469d979c63cbb0ef275cd0d31ef623c183b8edb2475f43dffefd6961dda2550a89b54ba9cc4af24fb1778f7977f3c98f99ee23cb8ff432d0b9046aefb4a9a3f11c41173f9d44116ddaf40f3a97b893cc3e83ef632eabbe3d736fa7315f7d5ab54636ef493ab7c77691a38e153ab1da74fad5719734ef2a6bbded1fe282eed97b4d947e2e36bf63d0a92d38ee1502ff89447171d5fdde5cfe61563e2506cd9d)
(pk 9 26 0x83036ce9083eafd26d10a760ccdb3b52d74e43bd277da18b3b071e251ed8f5a47525ff12af5774d116f84d443ea1fa921f5cde763a3d9aaf59a4ff16d54d1d8fc5ac7aed25161f44dea04c76b69cc4af38ccc54788da7ea4bfeef4312b35d49d2771ea89cd8ac29d42b459a19f91a26c96989d53f420dabc9da07c19e4b4de3c2fcbe69b3244a09506d14ebbffe3117212a1b841f963b7daaa6e28dcae9d0df18b7ccc5b9c7e243351fc7a733b5cf4963989ff83f3b2d792f441f5850b57dc629d7789b6245aabd0c1cac293a17875ee0b9c66f1c0bacf7f98c63f75bc734bbcf7348dd24c1d87174e31cdbbfcbe1f79ad18b8ec29d0cfc8be5ac5669c59af59cc9734a3c0f4dfd7610b8f7efff2d55b1f98e3117424d983accea1f96846fdc8469bd5113f63ac9a43ed5066b5e485e63fd0ee242d1562c7a49b38ed50fd85e60c15bd2547))))))
(br 118
(br 135
(pk 8 31 0x83b7b2c87324d127f1d514cd5447ab74ea3bed3ebfe4216a3b0ece8b1d6fa1b47ffec8e3b7149bce9d10476cbc233da8ead2aa8d2475ad908e570a0416cdbec9bd3a3c78b7752d830c5a44e3ab7bec847e6296e249d33a490ae65100b9e852dfb7587ef3aa7221599cfecd63116cafa8b62506c396ff61b4246723a3d6fee01348ff0fdee41624cfe46c938eef4b3549bdc57fb6f8af2e225bbf5f516c68319fcd98052485f61ddfd6609625ef4d0ceb3b64eec8250af7a3)
(br 127
(pk 8 28 0x2fa1f5b04bdd0b539d43459d4d4ea48135b9d43fcd0cef7715fa4a7f36b69d429d53f7090aef7f2dadf1210287ebf0b48207bdc7eb77f28a74eb1e3ee6e2c3708142d9cd8a4d96902bf81eeb8f23f0e92f22d7bb3894e2626d99e7e47b887d6b1633f9c5b0a10287c3f57a75e4fe8ba33a90cad1c7f5b99de59ac512b4e4fa74d153546ef899662b5bc19ff3ecae6e9b5551e9f82fbf68a8d97703dc4fffb99d8cb7c39ea8e2dfff0d3ee486ec39fe4bbde3a7ba27e6497de297e615bc1a0924945adf5849cdee567bbed8396b6d247f7d89d3ea4aaad161c7e1a2fec3f7b1)
(br 101
(pk 5 17 0x856d84033aa681341bcd7e575ccea8f62b0e1fb12a3)
(br 90
(pk 5 14 0x335ad1d3a22ff99c12cd79bc9ff2c091f62506f7)
(br 125
(pk 8 28 0x5a98867b2f354e930fd739fcb3c271b21fb312c1edd0a474fd9a98cc6fa6289674bf8b23cb4c36aa221f690e9a3ee3ea268647d078958a5a5345de761c2ff8fac5102a2c2ef3b18ccfb1fa12da8b70d4d817fbff91e7ece599c6d0a9fa2d850c13f63be68c487e836691f14775f47aaf08cea1a4d16562395319e1bd299bd5be9332591ccab9ce0b8a3a3fd551dc56c50a8f0df64b7cd3edffc8b656477975)
(pk 9 35 0x9d97211e0cb81ee2d957a4c46d8d09a4c677276d4107ed0c7d5545f456c39a4eb64fd61365d475b7ed077f7e41d4a24561c7a2b5a905a741eca7d6dba7e41c282d977961691fe9d492c6dc0510721632f8bff68e4ea73f322cc65f48e8bfb42fe5ae2462794751fdc08561216ac4b685e70b96bacfb0ba26623d3456b3f26cec374702f76730ad47e027e5cbe2336d286514e9fd8de5b2cb03c8219bec0b128330f987f1e7fc4fffec493a15ee25793fbee9a339c7dffd06472f987e2229fac53f42866515342e727fedc56cbf6eaab091de74fdd6850234c78fe8347fb87e19cf6cfb02ff96e3f66b12854fca221477bad18e6a5ba3df7e4b30899b3f2d412de48b75b7a40f8fa5a3b69ffe1a31f4c1d8d4d2c91d3a7f5b4d85cdc1993e4fd1c1313ffb59e9a8636e04c433fe3605e7f6a717d8fd1bb866df7fe5fb72d2485feece05cc536cec4a156aa692b58825abfc5))))))
(br 110
(br 123
(br 102
(pk 8 21 0xb51a6b4760fbaac3ad2afccaaf73d36d95347e209cb4e02fe82f866ab117d360f1866e749d37136c459d54f98ad55795ca68fc0f1b86e09db4c39883f6357cd969c4ec9ff538841635e1bdb7597f538ff38c3196ac4feff14aff33157f260af12f8ff49c5882ae5073150754a6f3cb5ecf05cf1db1526079e9d5316f49324f0e827a53e2d26d3e9d42b58d5c26bfe8c38a5b7e0ff57daa4cd36f96ac5e64fa6cb5cf7b8683fb7)
(br 127
(pk 8 23 0x24d777736ca76b7c5d5541b54bf411b95d53bfa20d793ff315d5e2a9b1bbfa8be254e515a1d95f7ee24830fde60906acfd763739b9df58bfa854eb8a2dfcc38a23f38ea9c90e2d0604d4e7af9d34b52b9c71a4d5e9f4b55a45e25d4744af62eb0aa836e155f65ab707f6a3d459cf5da2994ed083be769d94d079aa41d38dd89bd09f7a9b8d1458ff2ba1a27cd47a07bccafc49c66ce2af5a2d6fea9c57e71d55d8f714b56ab12bbe1)
(br 122
(pk 6 27 0x1ccdbfaaab2c0f71b07ed34fcfb4f8132b939de98a8a4da0bd0a377c3936ed6a9aa9ba69f676e78e6ecc5631dbccbec2ebb71ca1ae78ed6ea6c181b4dc7673892d)
(br 87
(pk 8 18 0xaadfba5015d968730c4f26d3aa724d7d145ea029d3b5de3799ae78cc620f656809ed7ed649f998aca7d769d3632f99acbbd7a0aec8ac6be9827ae3d4d86e3d6b3ab4eaf0ed95e6be431d6fcc59f91573147a55bfcb265adff26073ad31434762237bd1eb89d73af27e017af8c653a8af8f5d9428adc41c12f5c05af88931154d332bd95aba5ad90fed8c3d7414d994b48abb636247b8a025469a3e1c6bc9d0d00a0795ed2d7c8e62e0e7ab6a82ecbc60bb2d5503cbe3b6a8138d06c387e71befa690c7c4345fb8b)
(pk 8 24 0x31b95fb4e9b47476415fa31add5158f45b0a39b716c345fab35fb54825ad142adeec07f1a0d8aa76ae1ce21de3c48d2dcbbdab4d0c6e74b1060d85ded543a3d625e69e1116e318dd6dfe3aa4f5bae976c496a6c82d545badbe832d6fd535e6f62dcea2d868538b12df0e69a6ed4e27ba688d59c4cbd50e4e3b3061f116aa081e13dda014bb189e2e7acc293f324d678c75ef1c8837e65625f4b2d59b354f4d505d05364361973bb27f26ef3dbccbef595e28b9aec5dbeaa8e5370d0a3fcbee79050613adaad0eb9ebb4fb0d5b4ab7b38958f47b63c48e7cc727f159edd4c6fb5bef0ef28ac9da39bf154be82c6229b3befae78f49b753298fef14627f2d952b7ccafb4de2b1afae4c7de65b1f98c78a44ea77f3ce217370dd7cef3df59d)))))
(br 127
(br 151
(pk 7 24 0x34baf615356ee2c3968bd61d8d98f77fc601efff6614f1df8e7d1860f1234bc3563571baf7bfb2afd74a1fed6bc3334d3e98d1c9b75356f5847a5a32f138e24df7155af69a3ffdcfc6541b1a893e9457d61624ab47eb165f63e312bd95de517d9d4b31f2a4dbec336a85decdfdd673e46511ecdc40bf54d5eb3c1868c6f447e79dac2fb67)
(pk 9 24 0x20af576f2750a7151d5e47c652bd58565c76ce6554ddd7a6987eb6873afda71d9fc7f97773d375e312b66ebb0ec3ebd47d2ba0b1c307e63d55dae8878c657dc9b7cbf32ea9f66e272abfd0dd5c6b9712e335bde84f8925c97bd692f5bee4bd2b9da37635a54da0964eedde50d4266543b891d43e9747fa140fb7e87e5fa594107ecee36079a69baf5a3c83cb5cf4e609e6df78c1fdebfa39176edbea948b5e5737d045abb370b2e53e2dc48b7af0df1afc0f20b0f7e875f306066feb993e41396984fd78b55f76419ba3a8e57bcb895c6ec62b83c3b410ddc9762a277d9daf49cb1862e4db12a94e48e60a5cd3354ec34d7a5c3f5e09ca6c6e0e4baf415b57a618b6a89f57c4df5eb295e8bc374db9e8b6ae33cfd83ebd7d9951733f5168afcf631db362de271fe9e673157a8655a395bf92ed79aa27f18bf3))
(br 125
(pk 8 31 0x7daf46e3bb2aa565d7889a631b74ac25145aa6bf2ec3f6134d067b2397f9040f118611caceae73590f89a584bd2df1bf894303ca6acde504e3763d2f56a5fb8b9e9b3a96d99771e8569ae96bc179d16f3644bb1e8839647fbad3303d3622b30adfa38beddb2ce0ba534fecb5059d2dfaed3a3dd516baa9d22f1dc7a8699a0c8e2aa2c38a43277edfcb37d8dd893f96fe53acd5178c0922f1af85447c56faa662df9e7a5613597e7b9d13bf7263bb197fda328137e937aa197df699b19aed84d9120b1b0db3185a4c230cb9b2a2cc68b7f2d4336aaf7d2df356fcd2d8cb33bd78b57c1fa6c2e5fea8552ff65ec515f16b29dae796b098178d848f8a6a97d8bf62096f0eb7310daaf792d5fde60f67)
(pk 9 32 0x9f813e616f15fb0e543bb1ab19f095647198b618775f38b44f5dd6f693f17ceb17c9f37e2eb6732f54eaf72eb9c17ab25d770dd84d5f49c5d4ba9d2ef1620ec9d6172f856c4ea22f6db354ec4fcce477b5a1ee1b64be1cf7615f30261c562ad89523e281e83047799c62dee416fa75d6837babc48416779a9be4bd312b96b9637dadcc6b523a75061dd3f37612d9edbe3b45bad069f03dee1df548953573abc8b11d3ec62387eb417bfa8e9dab68ecb59fae65bcd86e57209691655ec4107ec45476c68b173650c1e4ff54d5711d1476c91283534bbe19719d163b4eb550dfb00bc7f6693165badc6ec7d7fbf2630275b6acfee676af4ee2abb0dcd395d0d5bb2ccf0d7ed5fb18ceeb43be10eef6637dafa07995762acbf217feebdc8c6b6173b99516bb578ef12d62d09f4db5b196b5516ce9cd56c579975e404e53c2b8249fb4bc96e4c7b865a9a40f794eacc6d1ecf57393b53907b279953657e562bd34ea4332b562eace58d5efb2ff78c6044da675a57026c579aa7315b9c87ef2015d7f))))
(br 109
(br 121
(pk 9 36 0xe8dbb12d50cde738b1a663fdbe924f97cf6998ff625a6a68cebc15bb7dddc3f4179fb544fd55069fae54d5fa4f22427c33b7534c6319fb4b5348913e1fb13614918db93fb5555c8c5ecc6032fc182f89422fa5c559a39b6d20b82a2f6ee79ed1c0abeedd0d8cbe85aa9f9d8fb9d2394477344331ea5d4d5fa397a866df27a5d0c5805dcc332a17fdc477495b05b123b2382f1ea0dbebf57a4f1ce14b928335b79d3a257f0c627db3076e23651624cda4729aa7e6372844ab4106be457fa284076ec3bed6c8e86b9c7a514e8abce21c2e369f9fdaa8b12fb4632d49f668dd4d8fa410078df6ff97d7d9d19cf7ab9daac489faaa0dc9ec8e27d4d69095449ef6f59f63bb1a5c87dd0a02e453ef350b5525ed617ae511a69a2147136e1cff93f1dd0a49cb8b093fa687d355f6704e454a219db30a5fdc0253394105e2364701cfd7af75aa7c7bcb9ea749d631f6845dab16084ee15036fa2e7ed95e88a5deef610734af45b097fec4ae2668eeaf73c6e51458e57d271b545fe163d1f7ff6a9ecd24325973ffeec47db1b767)
(br 123
(pk 9 25 0x1a25e8b9534c3ba96b6e77bce9f09f13b13ab1355868324cf5dec3941d567e63498b9fdcf27ed13cf4d9d1f6c6df9f8f4bab761c86f6bea8906aa955626e753557845fa4caae966522b654d6113b92edd854e49f2749f4e6449ecd1636c2a7b05e2cba92d927c0ba74ab55073f2497d5ec3a2eec17fb6254d1d6fac37e96bd60f58b12b6835f5856b0a31aeb0e9df69ff2fc178b8955579b888be92fb7c30f9d0ed4896cb353332afc2b1645fd9388b17c61ed7db561ab428e3161b953cf0bac73f63dd5d34c641db8ba559a8e9054d55afd42e24b72df8dafac6704ec9d7f1eb8cbf66ce35554d3d8f7d6a26c84b86da1214bd154289417afc9dbe42bbd8505aa31221264be74730889d26f4995cf4db7d88cbc6ac7b5d2d472d511f3e690d0af5c61e36e2762daa411112fd95611fb1e9d90f18e7cc8b3ff7a89a6c277b26e3e8884fc44fe309df62ac42161da70a45af8b8f32fe1b60bb188b8f5b38be51308f4a28a39bbf7)
(pk 9 38 0x3d08ec37fc365aa6437f95174ced32e513949a4bc8d2659a57f09f63317e517149c34525eec2f65d3f4455fb64459af3ba5eb458f48ec2ce20e17d09519c665fa33aef3ab1227ed59a62af5f47a8b49a7d616710714674178664b9511262af3824222215a459e8ce54bb938b57a0bf6427752d51c9dc48c25af59c888ab397b169f5ed07ea1782d93a8b9dc2b065ce23675492242ae8ad96f66dc97617598a4add74637e9c4547fdc6d485965b2e932392f46d3305ebb6252507ee3919cf7c8157bb39df9e1a7ac4a1984e77772c242b734d25b2b9d7ed34eb19c1478cbbff6a9338fbb173c8e9d3ae9a72199d5b22579492b0bee5b29e0adbb0e4189f2a8462314fb3bc927bfcbd9d0f36ece7bf43b889a6bb19f8bbfc2a46d6cc3dfae79f82b16b9cca3fd76b67a510a9d4ac22bb4fd1c9faef12ad0459c82b719fbcea178825b98dfcb8d905e54ea79225b9613afd36ef65877e25ab9cbb9949e8985e4c5ea4add9f9e24956ca75cf613659d6f4d08db0e69a6d1373d893aa0dbe4ef1d5ab7b25f1987cc31c761bfdf65af37925d7c42d2457f)))
(br 108
(br 93
(pk 5 26 0x63732e866a9d9a9faaf7922b54d3ff904b4896fa6ddef34e895b2173f888eec5)
(br 139
(pk 7 24 0x30ad994b6175796dee4cafbb16b26bb7177ab88ac2426e59dcc5d32b3525df533d48adf3a8cecb8b859eda744eef2257d32588dba524b4191516515f145166264ca8a24493c61db6a236bd1ef12ef555b245b3b2e667122abdde2a41288c64c4fc22e73b8a499126693c73e93310e15baabee060b79)
(br 123
(br 102
(pk 8 29 0x668026c5aa122aa6bad360fd047fe1c4fa2af44fe2bec939d4eb35e8c934dc4d62513b65873a227fcea9d165af7914f38260ab4654454f09f7aaf5d364ff38b7cfa2cd44c6e412d58cfc8b4fe9a62997adec62da9744faba3ebddd64de1c9e1f4a330e4f3fb648ae9426d96c554d0da8b75b34c5b2845aa7d45df917abde7328be1562fbc7b6b3ae9a9317dd69f23a7f8cdab2b73a61c3db1279bbda99b3f5e96a3f229f7538559d2a7b631c5317ad4dc2208aabea3ad3968dc376fa7c7beb5b49fdb1da4a5904ef71657a4d16411283cbd3dabcb4b234c1ec28e9067e8ffc7d12a127f8c8fa61dec6d22e6d1317)
(br 156
(pk 8 28 0x21c3f040f20b0a13496698c94caff9697e652d49ad285f14411ba4a13df04fc5ff11b2dfe8c55deccdfe4fc89ece9a82ee3e2c549895ff491fa62c7d1837a21a0c9e84f8a2dff0256d54c2751ba4c7af8d39ae73173499a7cfa5e9d42e92d92a493ab79857a1be3d52ec2ed9617febc20a4c2fc42ac195dff2d3b51f57a3b4955ea9c376f95c7f8962dec25715dbad8ac63daf58d056942e933a34cc3aa92bdf7)
(br 57
(pk 8 21 0xdc62f598a08aa2e1d544a922ba7c2b765d8c61a8394dfe9d56a09818ceb358741aac18a6deae8c776ffeaa6c2bc4c9d629b2d769c51343a1f96a0c5483378aaec8a9f4da9ac76e34cca6b2ee923fcc57a28b59df3b4a96f4be8b3288625620f2e6c6eee5a5cb2e6ae1297d179a5da6c6d18b8b195d84ba5ac53b597098413bb97d8a2caecb698e3e7af00f9b8e8a6a9b3368cb3f5351d615eb2e3e97e5f433b4b55e9b69d1d01f76e37131135db4c0e61b57a8a2e5e85154e0735ce3741b353b4d9fa2ca6e1779893feb37d16faed3bbfc894ead57df397b7a213e12a6bad858a2e4f7b266570ab2d7f76752126645d620f15793f5a4ccbe8bc62ed6e121763c50258b8422c5994c40992998fffbd9)
(br 122
(pk 5 11 0x8aaee2df75b16aaa32e9683786c5632c96a4cfd764e69f)
(br 66
(pk 9 29 0x1b8e3647d9b34e753f59a5d26c971945a750766a1a0caecb5e97d3e71b1fa1666e9a7b1729bfd13a82feb4d6263fc3d762a4c6169a0acd898b06eb45b7d3f56daa90631cd62936a9a1f974517b12a7ecfc27493d2d8bad5e5745b7d3f4df5faa964f6657112a6e1a2a689a9a2e0f26d6917244742e7b20965d6836313e4ac5535139d2d277fa78336ed2a686c3b2f64215564d94ecd1466662b28d16b7dad9d429d1d1c4d3c521c908ffc71cb11b2db634f8a4eeb05fec84ea54ddf8c3be28ccd7c1079fa4ac8b3df45e2ddcd822e953ad66895f69e05c9d8e2c5355b9eb8bf552e7b24fbe865629449fdb75ecbd8b75530f0cff24ccd6fc60ea20696e77d1edacd91075f183ef91f5da5986d6c992cd375aa704de73ff5541906ea427163fdc6d3e0b765ff32f4a257597c2e7f3cf66c66b5f417c24f5b451d28399093e75bd73259d67ae4f5bb0c735549ff9d39d342457c36fb1bed6e591697fefb1762969ff3fd3a3141a09558993a4f92a9a71b2a7a6cd89f7518cfdbcff9059a652c96b7cf6c2fb1ee269b63d5)
(pk 7 29 0xf056e11b4faddbebe84a3eabd8d132cf65dfe60ebd115626ca10c40fabe91b08da12d152e73f5b22e9286909bd965330a79f8174fb0813451fe4ea093f2dc8dbac8adf1fed3a2eaa4ea6eda3176b543f3a95382ef69cd84eab76687e15434d13faa9daa6b8d94d60c236416f))))))
(pk 9 31 0x5f9045a5f5cdff382d55cea978a2caebb49aaa5f61b8db358d4d57b7c44a9d8c243f13fd633cfd465557ac469c7331f9d892397edabc5f61afc458f344fc1884aaec4fa1ad5634d99c5eaee1bfe899e776a6cce471bb54bbaf636233c96f2aa27ebdd660e5f18de86db706d4dd344593fb6f267382df7589b8fab7c6771aa62b761c8eeb4fb796d7e746a95dff13f64b315fe382b5075739dccdf73369abb336bc3b911575bd833db4ea9a255ce772e79a21df09ebde48f85accbd917a2a9dacb5ccb9cee5f5d81ebf1396b1abc45be44a9aaab4a1e28b4d2ff89444bed9ef10cbd2fa4a08bfff45889775e5db299a6ea6a75acb54713abf1329b6ed5498ffbb66c92415db4b1fe8b2ef7e5d62b65dff653584f33ac504a737d9d5ded97f0c66e4743213bf5a5117fced2d5d84a82bd1275879bfc5489a19dabb7fda634eda5d96c7d21c5845e2af2088d8897c6e27fc133a7e66b6d17d87ff32e2d895ee24fdf6b60b5f8897d532143d2ce254fb9997e3b888490f096987df3ec95173615e2d9aa13712d615d88ad8a8eecbbd16f2d9abeabc55edacead9778b804d9cbeeff4f))))
(br 104
(br 87
(pk 6 24 0x2bd0a92515fa2b2ee7e4fcedf658d8777a07894429eadd1d026fb1fe1ecfffe42a6d147549fbd8847eeff07e3ef8d8bda90cf6fb3a2cd59afca2b53b56cd15bd18a3677ee4296a7756f269)
(br 135
(pk 3 3 0x51afd1ed3e85)
(br 124
(pk 7 28 0x27ffd9d3f20d997d6593a0d1627ed93bab91211b9de75d8a33bea846d9752613a079ab6bb20912f3c3117ff495d8dc4fe29b107498cf0d73d795e3e2504fa9ea9d876b3487cb7b766cd19d45469d5f7919ab3fb8768bd0ff2cd4f88953604a6ffa86af6710eca0c09217fcce6caca6deebf56eddad972ef377b14032b)
(br 137
(pk 6 20 0x34baf6b1149a26df637124a7c3bd182ece7fc77f23d4aafbffc8e516fafc9f51b2ccf2e13e4afa7362ad895de2b)
(pk 9 34 0xe799a1f9a29fa71037a976df6a6759a74bf111c6f352fb41d6d7d4fdb9afd4e851d56e6031f9f6bf6a5187e2e1accf7874bb3fffe33a106768daa2d3e1bda21f85e344575fb1b2d6c9b7ec3f1240d162137ae7715fb1b353e97f2e0361b586b34ec297ecd24aef3528fd56637a3610daa75ef066127c8643cb0ffcd0fc8bd77f69d419fdc5043fc341bd566cd5aa38c38b2aece1b58c673a10b9c357031da6d762bc59168e4a0bf66899050cdd96bf1143a71b834e9bc00ee77dcd4fd3ffeb6e5cc8bfb2fb6ec6831fe854ef900d7e3d65bed8d8732a74c76ca3bb38cd807cf19d1c977fd52d443095b215faf75ba6c4a13ef1b1075b84916def74f819eebe1ec2bcae8035bb5844ce01fdbcae759b4b2093aa3ff086d77e22fb04a75e5fc6b33af9668e08286d6977fcdf6e37bf86ebf768b418b93eb195e84de7f3dd7d6de587bc3bc9ffbb7acee6b6d511088f95ff60fe3a43a32fa4a346149fcb8eef25651827c25a227e8cff731fe5b852f82d2eb76179c50f56ef761790b9eedfe617642836d19e9448e2763fb6c0561c3df75fafad63d74221c23596576fbd54ea0cff8badc9d4f3fa7362bcc56b6ef45)))))
(br 159
(pk 4 7 0xac7ec388d97ee30cceaeb)
(br 137
(pk 4 9 0x30adc561dbf86d21111dcbe497b)
(br 123
(br 153
(pk 6 19 0x100aaf1449dcf1d95cb2bfbc75570fb0ecd49758ce9e7ae2fada938daa3ff0c3b253ffd95e22b1abfee73025aaf4aa73ab7ca357636f)
(pk 9 22 0xf6e8bed4d2ac395c7aea1f27bacb538b19da2d3b11688f74d27aec3b2a159cc75b72e7ee12637daddbede43332487fd7bcc4a5a609f455305d73799bcab89c72ca215e92d11da39bd53eb8957ba26be278fb545cc8a3d4d84bbdee2a8050ba181f8a1a6a9d076589cfa2c544d37f6ca10e485f899417c544c7642eaaece2b417df317ec7ae15c4d7827ff93e8f45244553f12d5dab9eefb0b90caa281fdfaa374a6775db82e6ad3493be1522b70b5b39fa6d9d7d2fa9b5d9dab5279d68c71c52b889098bd7d289ff175d79d671a328a7deefc2b5ab8d946ce212513c7c89e24e36a694dc396d0b56fd095ec1ce27f24cadf13b54777327dc67fa29ea30b87f88a6a2429cea3d214fd7b4de86ff32599d3e915476e1e0cda1ad5e361e9febe99cc70a3b354650bbeca95d9aacd5e43be96dc5bf4d57b08db790b46d10a2437dba2ef42d561d6ea3318faf54d2fd5343ef6ba96d8b7e9a6fb1ee9bfe89ebbbfc1753561d8c69f1b215ba8c68b38497d3ab793f11bf7e941f3daec8a5aa1378a93ee5bdd5e2bf31e6be84a8c1785145d55e3ab7bdddeb77f93))
(pk 6 18 0x61759ec69cfc567f575ab0b8824a21ab87611eb3c74e3760fd36987a693ebf4c38ccc3e24b575219529b6ede5f))))))))))))
(br 118
(br 156
(pk 8 23 0x1d6615f5d692fe42f383e1d95d27d333edad0c8de47bfadaf15cb6b49c9f95d66eb1db4d57a2ce73d33117858feae3d4999f0c15dbcc31e74a322bd9b8db2bfcad45b191e77562d69f1ab2d61894d7b665f4a3b66a2df688d268d6f89c8aaf19bf01ff26774d0d34a32573c154acb1916e9cd722b8df90caa250c858b31f05965958cb593b6233b833db27fe50a718fab532ad47b1a917d22acdfd738f596f39950c4e4f90b155638e119f2053f95283158efee0cf0cc7cf5710cdbc19b39088c675229af5a9df3)
(br 160
(pk 8 27 0x10aa36cb7c552bba8eeb54dbce5f17f6da41b210147988772b2df59be8d437f26e5c5701f2756378f92e763a9a446f699d1e17658d24d3b9fc16f69ba74c2f33c26cb9643ff9a958c199a5490a84d708f693f8f4ee040bc967b679633388c7c21df05fd6fbfb4d4b217119ae97a8d25e73a9d335d24c30cd20ccf6d847e4c2ce03cedbc7f3799cd7494780af9e40bc922eb6db519093f6b87c75671be3d738ac9207ac2ca3d6a6f3299fcab0ee178a55b4a4fe6f495ddfc966b8eccf0d5a1561f2cdb4350a558b867b6a492d77290a8c46b5e71a5462d6715a3a8feb13856de638a17eb6d8b6b4b28b4bb1b64c5fcb74632ef9251d434b26bf4c0bda706d1e630c5b015602bfa3d0cc43f3604d596d3bfb)
(br 184
(br 143
(pk 6 19 0x125962ec66b87eda34b63f4280b09c17b5ee8f498369732ad1ebc690bce096124d1b6c8d625cc7c5a1646808f416514b87d8389d8f5b0faf81bab72bf8978fa8d1d825eeaba3)
(br 122
(pk 7 23 0xb99595ea43374d7e37f119fd2499e9150a8f16d8d2d57b8b2dfc172935c843d14e625a37c34686645c6221fc5cc57c79ba9dc2fa9a3234b5e6177fa216379d6651142a37cb487f5f6588b193f2e25c2e7adb51a44a7e48afee989d8724f08106661497fb7185fde75ccf3cba349f1fecded1399)
(br 73
(pk 7 27 0x3795e636f118d2c8ee47d58457a3e44e46bcc282c3ba7c8f71e508a165d553951be6976f636f8ee868560be1272299444368463475f2af3c81291a7af04bf90d557ce0cdb1f96f2c3b813478f9a743614854223ed827cc855b923c16f0d9e0b3ad)
(pk 9 27 0x3ca34320db09490d15be22af5abea2dc4ca459956e5c4bb7df9851e9f158ced237a49957e8eb4e2b06dcaaf714793886b2512979cfee557afac6614545d58eb7f42836a313824c43f0c8eb3f994b97e12b444c6a76d984b26b866cd546de707f735b8b4acc41b4e89dbc6f04857ed4ea29250d4f8fe63ca4b80b971dd6a344e8e8dd8c770c46990c2fe2b5b5a2ab796e4e4bb4a74ddcc6aa6137bd788eb3fb08ad6b94caa47b4cbad7327cd227009a596b9db4e9897352bf6a7a96cdeb4ca198d25efd163e2db799d1abe87d96024233a9f30295e56e9cde75f866eb320db78653f695b82cca1216e350fe4320b9379926562d3b7116c6955bf01343d80a210237e6a06fd43bbcd2efae3b50754ecd4569f064d209853368acdef3217356c0571169374e42de892eb72fbccdecd4b9e34cb9fae4b024ad439c1b547db08a931dde634815a0febd8d6e4263578dcddd4d5bf93ccec5a3242f24babedcc1d1d06eaa34bcb1a8390add3e21048aca78d58522df30b4638cfc04777abceeb69c1b5074b97e52e30a8d51adcbe8f2224869558b84cfcddc04db28f9809f5a1a026f4b90e66ba83b4e705e75b86d6775))))
(br 188
(br 134
(pk 7 24 0x1e548fd122966629e6acb38287e2b5b6c5f4349abd5674c89916957d2a8c8a7f4e964777b3b51a43e86429d62836622abc83e930583665b32d993b96c175cc3e0be96fc2d1159db8d219951a4484bcf6c8543b7ce094432447a5beb228c1c7d5e5bc65cebe34e2b4c6bb888a34bec5270b5276c523fe6fb)
(pk 9 26 0xb4756f2fc1326f21dd94befb2a58db637bcbade63762797591212ddd6177d9d5847a0437db41556f37f2cceaa45f2a704915fa4d8cb38d5791afe645b31639994997d5ee266b1ac25faac08adf6f331b53ac829d78a657ab8965aea9c9f17d6cff6e3dadefb6097d419fe3475865af98f899afccf28aa75f5d6b4b7c58af3558b594845a56868d578fe1b5ba0c670a0a5cf69aa0de0a1568cc460da74c43f0676b82f6288cb5ab1a4aca5cf06d6a3a2d93166e72fdb0c8117fc41f9d6c2f36d697c6eaf07f1a5122ad5a2e6ee8d2fbcbda37139ae70409325137b38cf4224d0ed959e44e3b82f6c56874aa34c3633a15848c55ce6b51ea14b2f205d41a7576c3f13a35caf262a9013104f6de75fa4ca2eb46a0c32060a5b5f0090532fe55b488db65bf2e5198336e7488b60bd593ef6812cee541ad3fa77cc7f012196db578f4a1e4c1b046dd5fdcfc7af39d352e2bf22bf9e77351b116d43f0cd198c89954389c3ff4c4e3384f3c500959a4af2d0cd7e931dbcdc48b5621fb34b27dd3058177f516f0b58de9f3833ccd2b98f5f6c555b18056416b53fb10f4fe7599b7f7))
(br 178
(pk 8 37 0x7ed288d5aca6cb7b6d8aca41f995bbc88d9ba1937866705e4dd04aaa4d27caaa6da0e01e3f059655ef36346a5caff5c69ca456f2690fd65a3eb64dd05e3fe83c14690cb7f1789dee283f82fe4b194d052cafae7c3a05fca0cbfbee0c52aaff4fb3cefbb4af320b6d6e045a941eaa69158fca5e49f4fc2f8fccb2cbcb8bd6e83aa8ae15fd2aa179694089def40a34997a72fa5d8af37d80bd3b7869d9392cb746c045c8f02f37934ecd3b390ab70b90bb2840bc65da5a0ed905f9403b065700ed582d5e7832e72ff4e09640b6ce9dcfb6803c5f4e0bf91382f77faaa2ceca69506875ca674fc8c69216aa329824dd2d41e7da6d23edf40469cb382837b83f4ee1a083e9d6ac2b765acd1e47f290ada0c36025e47e6f13bede652024186c0dff5cf33bdc84e7c3446d7)
(pk 8 23 0x2341f09dbcaff37dad88a35d331541effd22fedaf045cae11578f92d7c69d5e195ff65bbf1cf5f8f5bcbf86c5012bfec1f994c6fe5118d0aec5a5a1d3abfad38b8f92cf787550a52af9e0d9d82efeba6de571391405e71a1daf9736b91b5e46f91bba7c867f82fa72bf14c50b9120c371cc47403ad388c7a3e0b771fe57fd71d83f170ec36b1b078ab3f85df71ef2fe9a70131468370a319f81b6ba3e8335fee43c523e9196d69d3a598e9e091c65f82f0c535e3fc4e35fcc1f8d34e64fefbd9))))))
(br 209
(br 125
(pk 9 29 0x23cfe3f934f68697a5362964f6849b9114bb5d1a85e94fe0ccfefb1122ad49a35d1be75bdb05ad733dc444be7b27d739cc7a885afe7b1bd460cfb13609db37f92ab0cbe67a4c6ffb8f7588b12f327d4642c3add247779d8a7b4ebcdf445236d944f45a7db798ba622bf058dee4be453aa3d2e7b3dbe72308dfb6f374122ab89c977553ecddbe37f4ccf1bc09455f213ee74468487f6f19df8b4e4ee5b227b2d8a2ff2e74b8a1b0defe275bd93561de922543c68ee395f17fda7b11bae2cf27d86c7f8f3c83ce25a7774d2e398b3cd896c8823e7157e54923d1ec882ccf6f8e7db05a3d3a86f4ce336c4994226e33b95d83f97287f31edb69d79aece57d489b8d2d54dcf41bacb23f9dd7d16a0ec337b7c161bd6b2944237e8b624739dbd89151de4c8d11236d9d9d3bb4b99)
(br 127
(br 116
(pk 8 23 0x5fa2f6a39afafb3546e271e96fec2ab4afcf2fa860446eafbbad40283492b5afebebc8aa83494be7e26907aa377d96e46765b5f5463df38563ec0a5dfc546553824474d0c9363312f78478a3fad9cf7516957178e7cffbde0a9a375f47d3938869b956a6d16fe74e35be273c91bce1581066e42a7fef418df8d3738e293f41afd54ab118a277a2808a2891d6fa05ce604afdbe0b6971afe9d2df28caa700db86e252bba55f553b960c0cc636ab7f8b3bf143fc3a652bafaf515f4d4d39bb7dcab7144edc47316835f8f)
(pk 8 28 0x7b8ac725b22cfd895b9cb4a2d1a5749bf93e9cc027f555e6e2934bb547e5be9402feb3aa779c511bb12d53945bad53adc8d4611bacadd428a8c12ea3fd4a672c5153f990ce64e7c8fe3a997b4258f151e6ea2554e8b1db1aed2e09529b0ea379451148d3ae541df412afb1e479545bda3d42aad6e3b27de6a311bad53bc8217cbabd4a3fd1545a4d2ec555afcca75ca8319875015b348ff5f6358a5f2ba4c3379807dfbcf7623f96b7c752d325df4c3bd513866ac8d01f3066dfbc321779b924c942b0cdd6f27f2fdcbd44d4ef10ce29e6c439f76fa357e48561f9cbbdbe3d1d36349afdbf1ee515807ca0dfc673b23c7a022b6f82c460747bb3f9d462fdb31fb))
(br 117
(pk 8 27 0x5b144f53dba9827b9dce71cdb64c7568334b92493b6248776430b1cf13dbbf09e2cc726796cabb7cb9c1b19dfcaf8d1cc1bab289cf0dcfc16691a5a6bf51adfe1f80e84f25267f07a4e46d84e3d0201432180c9291eb6da56ff0081deb06655811b4865283024eeeb3fec843510a5f547341d2ff54b6d26574e649d4cfe0b41b7d7d55f9d697e0ccf53b402ba6930100954190facee575f413db6cb55ee0264b5cfe516dff6886771ea0c2af95f4164489c0fedafa83791b9122706c88a4e55a2269224539a951e5476fdadfc5328c39bd228939b8884fd300ef3ded1d6fc0207c908ec8077d553291787b8a871a16db1381ebb6fa2dd6650d38c5d061f8d37f97)
(br 113
(pk 9 36 0x67f562aa662720186013d414b8c9c9cfcc2722421291994cfb620a59b62531cdbbc5612d1b1f3d362505a8c84d733dee3d7f396fff40df1bfc331d0e166da3c47a6b7f84673739399957e88dd6ef1584d7f39f3833f3eda3f15d4c1c675b1daecb7de3d51bca7c3f8946734db1941e60e4fbaadfe86575daf96dec5fe53ce0c22f245e2732a4dc456f33147f13995dfef3416da4cf6a23f318049f32877c5d4864e5773d7693ab2d98c4eb687de41cbe7477aac08f58a1e7febbc0813673130741a74e4f673f94ef09a0e7e4a9739763c8b9a409e97ca1c4fed5298fee7ce8fe2a169cc155a9cf140b9ddeaab434db9e4feed26d50b3537911a8d43a4c88179d87733d075aa5a236ca3a946fd3888f9ed8b4a1c5d7660b7cbfe60bb1455ee48fe12db6a89c4446a68adca0b57cec4ed3dd9cb5657628579e55ce9ece43662b184e1f8a895d5bf2e0fc1fb38d716ba6d2c51119cadb419ba499d498553b7655f127427c62a9371f27b09dc556df3cfdeb5f32752789d9)
(br 71
(pk 7 27 0x7537fccc43f5b908ad5926566533c9355dd877eb24877c716499d81156b43655957e66550fc444638b28af9eebb49afa5111fb423b6436058d23457ec4e63f4154a6c0aeb46894848bb714aa3225e657393141b953a2b7f6c8258a97)
(br 122
(pk 6 26 0x7da171ae7213915b80a4fa8dad5c44e3b91283798e983fc6b9dd7adde7b020162198252ec53bc6d)
(br 104
(pk 4 11 0x2e8d6ab15c5062b1dde6252d9139)
(pk 9 36 0x6306c76921de3dca06dedb29b628945416f1430941b9486932724f895d3637116282cca0cdde69bf556da0dcf0d81b34895d6456e82b6dd61a7886d8d0b1e365256af55973d0a1ca7a121b1d789df050ccca455120d8dc5d68fb7036e222df639d0962eac3aadd6a2a133998cc6e26ee4faaaeb2ae40d9ca14ea269ae8b4697d066ed18b61988a4756728442c96ca193e8d3d97cb745459c8aaa77284b1ece6caac7e5542e2ef3f12ad546421f9ec55b28ff6821c99ed5b1866d506ceaf68889b4a8dddcb9e570ffc8329dc9c0eed86eac3f6fa35d6225614457ef4ea0c8c56c62be622df4f21112a2fbc3f6ffd8a204a76d947db111e98157d2e0beb5aa85b6897b44d72adc56d2868d51a2de539a9aaab9ebea0dfc1edb069ab3d0b995beb9c46a5331db5f99e228def2e72b08b0d9ffbc8514114373af242a211e94f246aad73b480e88f02a731fdbe2715fb460508fbce4c122b48107c0ad23d7f4e65133d7c23be8f36e7f5f55667fb0658fb67207adc6e92aab9ef286157b0da3d01d0761b0f5fd164f97cb2e785d6e82a1a734e8aca2f28533c732d8ac8cee3d8ceb9dcf1588d0a7f93d655f981))))))))
(br 66
(br 117
(br 151
(pk 6 24 0x17bd1f4da5dca7b27d55b634aab6e63f71fe5b42555c841fbc8e77d289122fe105eac7b48d1b7c2b06158f0570acdca3fca2a3394191cc33ef6f)
(pk 9 30 0x76376a9d539bce091528bd5361dd4e576307edd4666bde8b06ce43375acc9f05353faaed6e44bbc7fa143e07cef0c7a9da14d23fd555bbfab9cd953a7c8e6e43b1981fc37f2a7394239eb2f49f213fd1892b5d7564fc890d83f651ebed759fdbed95f064e6c611254a25fdb3354fd6128afab74969c363fc1a15690e2cbef596d853e0fdc9d6868b1542115bab020b836df5591204d875f5de0a45ed8aa1a8dbe8345afa653fe6aa69edc2eb5993ef7e517e9307e045d5e860bdea2c423e8351b7c7f96d954d7b03e09a04e6a453ab9ccaddc85d50eea65ce06d806ec224eaf22f6f8fe6f80add1cf08662731d79063e6fa8a8ccd5c8e7ac7fb6de0ec3ede7f871a2f447e1137d22f7b8a8d27774d1adf25f0866093a829fda1f02675fc44c62aa402840159bf87c9f7b547d627289c83e289107efe4f81b9707fac925a3bb73adc8468c4e29c60fdce4fc892a11277362d02533b2a58e8aa512bae7390fa8cef6cc60afadbef30abcbee32f62c862e0ee1cdb7c3e50769dd6bb5193e720d80b1adacd695ebd8d6f5f))
(br 113
(pk 8 27 0xbfb4ca1ff527c3354ee5310a21dfdb3f06c9b1380b10fdb5f417314eafae56287fde4eaa7312b056752e4f9ba8345b187c2b6227c1cd7d14a1f91fede949d015bf3a7338bdb66145fd3f77a18ad067abbc9f029cc52bdbd6710b96a1364774607ef38161c0e6576100cbbbdd2acc4eabf7188b5ca9d394cf5b4efb506ef66a00e052a1f31df52e7bce623a2ed92db37f27c638abe28fbdec0ee9d029729b66d97f72335c6ab9d172b8a3a59df5387f17e520a3fc9fb9c0a7e5b3277147f2b395ba59e1418733ab3428127f3990e3cab704331caffd63cfeec513fb41dc5d56849d01c39d61fbd8e5ef51db1cadf3)
(br 109
(pk 9 34 0x2cc4ab6897f2dcfdf5c4efb2893f7da3fc2a2c558456da482d764fdf6abcbe29427edf67e26d1129fc784a52a4b4bd2f3bf98383b5a5169807aaca99e93d38b37f79c169312e30a8777d8600f97252faaac3aae2c2b2d831815a4b9ead665179c26a73befa89ccac37aaed97c97091eb6579fda57a5fef166f6983bfadc6885c63fc1b74363bc6ed3bf89506a36c22a2e5ce7ff311ccafbebfa94cbefb1577bcd16c23f09c8f34aaa5406cafb50541db95527e22b7b0c7bcd7d0fd25e75bce87fc69d14aa6a6d1a9fa8b2dc7f9cc3b958893ffb5353f55676845bf34f91ccc356c44ef1216372468ddaa2545944b6ebd611ffd65ba692af2eef5fc4731138dfd163f07fe7111d4ee57a1419893e126fe6f8632fabcfe627cf3f9e133574caf6f58d8f51774d4d42888ed1fde15e1c5dde97ab0eb36fa0cc49f6114587ae5c45c6fd83f00f2b9fa9ccafb8bbe2c6374b9ba428d12a0c5b77b19541b7c4a6e8b97c22565efb5d672f77b)
(br 110
(br 83
(pk 6 24 0x77b0a34c573a9a4f939d5b18254a68b41d59b8bc54a53af2d8f855ec6fc5429df6e59fbbda2b)
(pk 9 35 0x15c2f60a8b7cc0f374d35fb152e8b7da755e1f8f615f3372b110de340e65f6329a23ead117aaff884a8924da6fb2fa34e21f82cc6c5f8b302958636dd2346373a15af28bf92e27ebf97ceffc2bf11469bb6c7f9f8fe56448af9d19bede64fb91f6a9c4f73679f78c2d333d0d624aea9a75760789dd33774d84b2e71c62959aa733d86c2e8d27c0d9583fc51eeaedb7d6e8b54e62d22fbcc14ed52e78b25ce6fa44a64167ed343307e741de14488969052a2cfc9d799cbd7235440bb32757eef7d98e344ac487565f7357f0332192eb5fdeae384b3720d75afe2dab4e6d259d29939a885be7aa3f87e86bf1385e35539e79adb14d27e8a6ebfaccc53a69886fe40a396b88a4d2cf3542bcd53aaebcf3558ff3f4d2a75ea03d8a2cbe8f90e9a2292ba51fc66a9d8766a66bdec52a1fc0982dce9cd8cd27ae3fd9a94c3361d53912636e0c6c7dbe8e630140e620e094eb197ea2e954a6b366a61f362aa7f693a1a7576d3f4ef594598894a2f687d3ede2fbed6e6b895c4c5e6171db14d21cb4fde558ff5e6e7786ded0ec6ff6578fc0b1f6f076dfaa225ee0c57915f67507f85ed61d664fb15bc567bf7))
(pk 9 43 0x16cbee2be84a0a6ee869ba9d4199683372c89524d77d751bed3f0bb6f46bce3ba5cbe69888ddfd061ffde26e1a3726cff377394e3c5e0957d2a5d2f7d929bbaa62237496aa6ed987ef9f92e6adb294e54dfd70a5b30945f92db268d23eedbfc691a59bfbdb46778692b6d7c12b7c19d8deabb737f1412b895c8734fd2e2ac3aa76f08afe56c546d343b0aae7159bd4d5f4a269c4569e10ec9afea31be0d8ab35b8f8a6dece87fbc137703cd72d2ab169fa6d258d46557bdf66912b90d98a7f715b9ca7f1a654b2a9c45054ebdab7b65ba300fc951db728b7d9ba834eaf84637641bffa4aab374558d3f4251ba56d35556e9b85759d7e6228274da9ccbe3774a5aa9d3a54ed31c8fa6953f4249ae5c140d94a415ae8d51add376d55535093996cb6bb499bbb8b1426aa3f165893a9f0ab2aeb376d8253f1fe834e9568b1fedf46b1bacbfde6cd196daef6adde6a6a6c3f7b3acffee6243f17)))))
(br 92
(br 109
(pk 8 30 0x10a339e4af9cde7779a6fe27614691bf6622e395dc7b5fc9405dffdcc53f12bddd0534c9fbb3ef0e055c93e9cc8b671705b4b50ee9b0f98bf539b0e00505e6b96505f74fd4d2b1fca5f6f39d8e089f417cc4b46c67ab085679f9d6d9399c157b0ec2b9d2e1dfcd0aab294b33da5bf04cf6fa48aabf19e1652873f57888dca6aef7f3b39096ada77961094e4b3f4c1c36399d0bf6daff6e2f81b3b93e829640f11317975bcd575522cce3cefe976145947adbeaa8a6db99dd62260bdcede5566430eb56fe679ba8725b95fbbcb73ba5c45f68d2322dc44ac65f4b8a277759dece79678366ba9af77b)
(pk 8 33 0x1b3de7aaa8ecea468534d367b06c59a745d8942836cb04adcc8ade70cc524b5662972d3cf114bf87c1da9f33be34eb2919722979bac3ebe06dd69d5b8f3f247ed3ad9caa8dcd21286dc44e5f4b8ee6bafcb456f7394507fec7254d90ddf1964ce9d31346854fde4469e8f8bff532a1a35e7eb327047f0fece3e17594c891381693867b33d3ad70be22a9d9c41ccf599774e89d490d84e09ec567f33ca4a8933263437937727495c4d7d9290fa6c3619636250af20da8fbdf6227cc06e4cae594d93e6785ccf560d39fbd207a5d8d36ef27ebe22377914a1b2ca8d1a4fbce8285cec3b1739029fc54005eb5fa5c5a3e153b02714cb8aade76e05d48ed880d9da8dc556f331aadb))
(br 222
(br 1
(br 156
(pk 8 28 0x315685daaeee8f1dafd262334c691a61f4973f8a74362b08dca1d1a64ccf7a42b0cef6cbfeb08f94521f7b38939d289edcae0fc69e7dc3b75b151a647aa919af0d359948fadd3a23f318aa7bce2374523fb4bd58a8f1a7cb3f27ef61b27c259d6f84b66a9d5eeb11f0fbc53e6b72d997bbcd584a1f0ff1fe6231c8fe3ed5f211c2ba51e70938b6ac11b92b29a8f15bcc54f339f2adcf27b4667f0d872ab3aaa78f799e6f28d62d7bad0a17ef16fda7f75993caaa8ff76f)
(br 160
(pk 8 21 0xb65347b8f34ce6176c8ecb6a4b7de7785739b10031ea61477704cb7f63abec761f03cd7492fcd77204c2ede4ed58f74624d1fdfcaf20b54cddcaefb716101ab3ecea02eb05e6bb7a3cc4ef522d9732a74fbbf149e5bdc8a47c8c0eed9dd3a1fefe5dbe49b5df65f11a8c7f6f32d53a8dca4559bec12df37aeeadde1383c015a295464579006144776e54e9cbbd26b4a269ee480f38d5a4f6486b6ae1b)
(br 164
(pk 8 22 0x89b694fa7f28f7a949e5fcf5699bfca72b5cab0b79f133c0dbcbbcd77baba5d0a2b6cd30ae3de46fe53dbbeef00b4ee57f25e8c5947b908e0a291f8936ff33951e73eeb4f216abf99c98a4bad4d27d7e799dcbd977ac3a2d91c6804a4ae445a3b8777f23fac44c854dff67174a293b9ae35dd3233aefdcf6f99e47917b91e4e1f96da61dcc96e34ef7b5bc53e6fbc5)
(br 188
(pk 8 26 0x14876a4d33f7959bec69025fe4fdb759880339fba34f7f314837de2acfed38a51dcbe02a5f65585bee047eb68d173caa7297b0d2236d53a1d3db0beded2f8481b5b9d3ec7c04d76c26b97afba6a751aef0114a7cb42e3ffb836e4c53dbad561f1efc825ed7d8374634aaedc7f1518a44ee0ef34ab526021db4827f6b041717d822202bef5877df2cc7743bf57877335c509fc80d5992ac754285c3b4f8b4664da0cd7f5679d99d7de1934afa3493468cf5202443b99ebb46a4c3244bd59290135de60dbd9b3cb6cabfb0f91823f2b71954e119d9a5f299a958e526d13b880dbf68ebe639436fe118363e11c140dbace59ff790a3b5d87c657d35ddf4627c8e816462ee466a55e4d22b3fa8df63fb97175bcc7e72bcd88177285f76f)
(pk 8 24 0x57aaded5fbdd1eb33afcd2e8d2297c053a320dbec4b8117f0836b9abcc4f3ab228e47c1fe255f97da35fcc555acf2c4e35c673b66ac3ebf6581f5f797985dc83e4d3c86c8f39fb468c4098a75af8ed568d69b61951ad8ad6e622c8764975e5f5fd6c599f876663c5af22b69c8caf72188157fd8c44773066fa723e0ff695258ca6b9b943e2d43989af777d773c2e50f5ed704ed72aba70db792f1d9cf0df902fe7b397d773c4ecb15b15ed75ad0dfc64c93fb38b5c853917077561762c7454cec7faf8b6b43ec52fb3c8e8ec07cc5f0bbcd8a7b4981bf23fb1ef0f34555c787eb602629d555b24f81b679edee17b70bede32b4ae67b17cff7949b14c95)))))
(br 160
(pk 8 28 0x146fdb71e9797e0f01ed70da3e8c6ea3e0182847db5af346bbc070983a489c7509b4d202eafe82acd1b0a0263cc1ded625269a16bbc510185612b96e5dfc4e77d9debc97e8d79fb2f674bf65a1400aa68ee5747a751af375a3ea0a562fc37b24f92e06eda90adec7fa30b805a4dd4ca8d237ededb679027b00a2807ac5ab65679ef05e7414aef037e2cec98de5490a3e46779bc6ffb55b89a4058809b63350d88cc5462b0149795eb79d63e24bf89d4b9)
(br 156
(pk 7 23 0x1aa46271913686fc9ec29f20795c76e793e2334cee07dcf9869238508fda379e8476e3906dfc5233ee3f8fedf1e06d1f5646959df54875a441d856667bad7eef233f8df1e6354fa734f8a0c5ec6bd1f144c6eb0cd05231977b907c1f198fff308cb549a7ab0eefc4362ecc9483686956698f1fe55f3c8f6bbd8650ac68d55b4e1f13ef6f369db)
(br 164
(pk 7 23 0x2f24993a7f3c51abf0279e69cadea558ac059e11d1b16d8a90afe699cf2dc2948abd404857f0268c76f2648549f710b6dae29b7a4fb9069233955cfca4fec4b693e63785a17b5d2f02f8685ad7e793eb9bcd1abb1fe3b3162c7811c6b7fd8144089ce5cdae7e31d8fe6469d9ad31e2948df5383b5bde08f4fe5461b)
(br 188
(pk 8 25 0x2fd0929790cdb914332d80b4b0807ade60fdbc2d1f8f8b6c644a4ca86ab799bcd76c8b43e5255fc26954adcde1f1fe9c1f9d0d21759bac7ec2454eb14f77e2754f1149597b4634f6cfe0217fdb2951acc8af24dab4b6f61bedf11fe9a3b0d84e5f62fd8de3efca7ecb35c6959b6452cd0a0420e1b168cc6fa31f6de566966f1eaac651aa9d46d3a9aea1f10fcb08aceaa4c2a35b8ac9f7b0b5bde53be65b934a6f34db798afac8c05c09ed8a32ab74cd2b71f9aea693fee0c8b8a5519a61f865ec6bb487d2f3ac2e294132906c04ca82efe1ec1343b4d722361d1fe8eaacd20bf11ca287e5b0239f300fbb1)
(pk 8 22 0x655f9bedbad8df66f5198fbcc6c42367e285569f9e5ffb91e6b8aa15cf02f5eac85646ef5190ba70de1f8f55949356865a7b7017ad4ea1988ecd317036c66f0f876150d8cbf9485c1f237da75463bbdb926c44dbef398025edb597d8ad3a1727588abdc2c8bb951adda74f8e2028f3d15075542e011d876179fadcb78f3158ac81b015185da67e885af57dfb8d36ca0f1e29546c55b9f63e0ff2e766f5b21cdbec5428547d8cc89f8bb91f9846f0fc78b48cf71f8478a7bd4c5b5953e6150eee3f5a6bbbd694bdd3b647ffea741f9586fb63b2300f3fd29cb6fbb847cf16b93134f6e07ea57e656fb8a74d705e2331178280ba4b1a78adc560ddb798a91ef31f23eaf4c62f1d1685c1b479647fcbdec1da743b1f811934cf61f8d))))))
(br 156
(pk 7 20 0x250da0c9d1f1bcc8ecb406e768c77d5bd8dfee2323432f7d637bcfda4e8cb398aa45a449a4de1d92b88471a1f3d84b56f3f2791da8d538ad3a2d52292516e2877c45a256f149efccf6595a93194e9bd8d5573d7a2b519c8f98cd2f3629bd448f3cd4d597e13919c84667642b6e712eef44e932f5bcd2aab6556713b0ddb)
(br 160
(pk 7 23 0x767a06ad0534ece8f11824e43efb1ddc4337b47f5f46957e647f58f2cef6bd8a714658653270d964ddd669b27c2e7b10aa59d462962349fe3c5a0dde81b77df8a57a01b7575adabb5afe2b3d8117aeaf2bb0485dae25ca569ed8cc5e47c230ffd81b736cef35c7fa6d0a832d8fa5e3b07c053983f0acebb4fd56599450635fbc36235181b119581bf28fa35d469dbd6f)
(br 164
(pk 7 23 0x21568b5ae3cabde8471af3498783be0b795a5779a1a8fad351fe1e6b55ef59c1f995cf379d8660c1b5cf5566cc6ab1dbcee679babbdfd69aad62b7d168d2147e3fc8db99153a97418ee3c3d625cd56f346bc8ab141657e2048dde7fee31b8d596cee1ee2b7c3bfb52e34d36de3fc6a8c362caecca0b4b9e40a2cc4e46f8dfb)
(pk 9 25 0x3b029d3114aa3009977bcc9f13b195ef37bd5a34338a012317a3dea3193be7e77811ebd82a641252c7ed2ac46c515ae6bf4128f451ecfeeb7b4e99579824658c1f9ce598e4c0f08ced55b66594812df659a62bab2adeded5f8d2e4a37f2dbacd31da8d1e6429695ff1027cd1bb2153979b9e6baf416c51fecd1a77a3405d73f2888cc497db8ac23b639f76f0b71ede230cc7ac534c0357f634dc4c76eaa84def3be2c4bf4efe459581e39a327e32a68089a973b0d9cf154932d2ac362b74dc63d7ea7e3b9277e2db2faf31b88cb5ea3338c93988d766af375bc809ec9f4fcdddc9265af3cb27f1f48f55fd98ed97fb7dd6972fa2ca263e08b4ad8ab757a3473e5e6792dfb1f23403f6478acde6703776594343f5a763919f716e3d2e3d2d5582f5d96ee647d787c1b522f88f2a04028a973bda47a29c50cf1e7bb677abe94d6e1d40b94e9d6368ecf35b2ff69d46c762a2b6f2bcdec47534bdc5b8f6f1da7512317b5ee8d2280bfaf3224d26f5b67e3791f6c24c6cb758eb6d563b0ad79916dbfec5c3cedade3c0464b73a71273bd73f2138fc0dd1988dddc96fef559b))))))))))))),
(br 156
(br 160
(br 178
(pk 9 27 0x16cb6cb0f1dc562b0c16bf33cb37f2e80d4549b7c3d2cc8a47194997a8bd531a975be063bd1c353faa6c759bcb0edf1df3e5593c3b966da900ebfa06a962963b8c8f8a5ff44c3e03b3e3064f885fe1fe0d191ea1eef7581b1c933ae413bb7c08642b938ee0652c6561ab3ceabc727835e209e1b26f267ed89e3e84cf051c873fe258ca039dae27f4367c3e1a82cbd1de1a09633532ae2633dd76fa4f2c3bb58b4a07d2aced2686aa0e93fd86359fe5913a269309684c9e1fee9dd1491c4eee8f6f40727c1221d0f2eb3e12c471a91326806db058f8a4070e2cef97aeb8068be610e328aed67f99eee87f7bb0ef43bbdb9f15c4b3baea1f9700d2263534fa61a60d22a4904595715456f04099da9298bba3c315f7c61288d5135be26fa961d6db7c55df9f30ae9e63e01c4e1bb0d1a94b0fc3c1a95e5cbd1050d96353a94b5b0f80cba0201ffecfbae2bb590c02d7dd38bcbceb6df159d60d3fa1344c430f21b89aecb472d73e59c9847c22b27d9f2b8ed86c390a1e93ee98719efc76f)
(br 172
(pk 8 25 0x655f9c9e4de619fab60b1a9e475ca8d5e7f335a358eab279bcae550cb0c8a2abcda6c663a875ff741dcc9cb1d8c8719556ef878551c9667e8536cbba827744b15d8cdec779afc0e1dc17c4e28613f9977034df2628c1a1fe2ad48347a8ea4cfe0935914650278e298a40ed38e4871d352c7868066f69d568d75a4de95f887434fe3b992ade62582980eebb5c69abae2eaba4cd32a70d27df5c826b0a682b1c650381e0356443bbad926864d652030d429b1d4b)
(br 176
(pk 7 19 0x10f0a7e89bbac64f018a5dd04b1c258a6931af2c21dcf83b2cd31ac0e65e34986ae48724cb1f10e2965ce1a4c34ef77764e50ca970f75c26c34ef21c21cee3d2e6299a63281dca612c87ecbbadf38386a03c310f89e3938327f86a9332c35494d1a2b716fbbaedbf)
(br 188
(pk 8 25 0x3ba5e8de2700c873fbdd5770767e19df1374c1def4d65486e53f315d0d4b1bc1a0d61b647a47ef3ae8987cd67f0127ad8cad556bf8d02c4f662cb5c43dca6037ac7304d71e87bde576c97fe6038de644d930ef032676964a2321dddeae75cbf52c326f273ce342b567f80359fbd7f4ddc0f1544e3bbba8e9fa592137684e4d1e747f773ba571a96dddab0ff75c2aa96438d0ff89b9113ee89f2cbf2bf1)
(pk 9 30 0x141cc713782874cf23b5c8637aa6eeba71a034b8ee138d72cbba553771fe97c7fd14b774ebb3ea0e874ca861a99e8ed0e1542f31e9c0b7ddc62a78e350e8eee98f44ebb5c219544e875ae1f61328a70739fffd69db2ed5b4358f049abea839ac56f7787fd599c1c53096d9729ab8eb87fabc346337bd425bccd73585375c75dd10fd5cd3f10e270f81a07165ddcb1ad8e3d0faa6c276ada86bbc64b989c561fa86c36ca26d3995960383c1ce2700c03359484b69aa87d386b93aca3a21ca58d621c3529638e76c95f1ada86f10f440f69e4c5bee8ee75dc5e40522aa621daf8d1a728e827fe87ea26a0e7f8b275c8ac71fe84d1d44dda46c3a0bd6d1bd0d5db221baf0d383b3fa70cb19ae31baf0c0d1ae770386a2972609d4b1832686926299dfdd0538e84f8ed944c1f69400db3a8ca6d39e6b287aaccf3789c0686c33ae32c999f2ce38b7279612c8d32431dd5cb68d6f40335886ab03406679d76bde9dd2ab2da70f852c05ae4e177fe9d7e212cba6f3bc0d60569d7a0382509ad2a26868079327c25b6794ce2352a1dc0679e7ddd71bf)))))
(br 172
(br 161
(pk 8 25 0xef578aa929805c816c17a58d660741cd774d964593a3e8ff2e72674c0e01ad01eca16c332d782996a4a643ef79999d34332c341f7d16f03da0ede43b654f50ab6e7474ed50efc8b1e9baa35b63ee854de5a275b3047f8ed8e1e50e56430900e5bdabca8704a35dd2d825ae2fd7fa876580ecd35c6fc6af0b43eac86652a5eeb1b3c678e5693e1f01d0d1d9bcbd2d392f6acbd5947d1347f80e8e8d414f1c8aee84b143c3522d3d2d84bb7f3)
(br 123
(pk 8 27 0xfe8d307d962b5aa9de6c7534757d79c45f56696e19493c26a190d5aae169d33ba4c7f3b154a6aa1ea68e8ff4594b0ee67ae652cde3fd5f0837873a06aa6a33487094b57b1a7e688a9d5168a54e747a39358ff4355d1d21c6980ad855297fd6993b0d276acbf3b3362ca9de75bf51abdca47a37bacc8e5ac6b9fbbc8b1d8c87d66458494da8b7532796c24bfc777a96efcb6099cb64d6eb296e8569ac3853bd0c8b476a1cf3d599a64b6b54e9bd5c2d61198da2daff54c050c033a2dc23b458cba8d429a7c66a7379deb535594b15ebc9f2eb1c3c0119fe99bb2bf1b8ec56ef798ab1c1402a1edc0f)
(br 175
(pk 8 29 0xb3fd14f987b96af2081e3a8d6cc535f49eb98876cee432acd03d488727c7aef0490ce7dc296ee38abc2259ea3e43344fed77a181408355282aaef487eeddc35e1e31a5d59fd264f1dc4e3ff980e14e7f86b14c14dfc9eef07f14dee851e8264f66a92f5a61fe3527d5c0278e498d40f1fe571bb783fd6452ae2cc75743b86ea1c0757bbc4ebf6335acc7d0d7025d578f5732bb640f2087c4e374ea3e94d5f5cddce4fee3934097561fb7)
(br 155
(pk 8 22 0xcaa52d995b28d58e094b1f2d8c90e2ff2a7577e5bcd1a87502852130a2cc9743efe3c8d464245b0500201c36c438d59a9fa02c6afed903cd7723d1e4cf58f3b69e4fc8bc29d0fa1548d32dc34a4ab5709a02653f4c0a4f2ff3bb51e7c827676d3a6987fa9a8d445b993f549082d1d43a5d61c7a82adca8537b943b1acc5a76d62d8056ca2599b9c8ecc8d41a8f8352a6b35c29bdd6f0f)
(pk 9 27 0x711d8ab7a181c049e9f32ef49b1a8d168579c549e6b0139879e76c6f7a8c7eb0f79c9e2a3b390135abd6d7f95cf6d4d7a13e57bbfd45feea63d99deae2a705ed6f21f99e7531a9e0bceaf3ab2cbbb64ba720252bd54fac5713e5732bd2be3412ea63795f0e652f321f0c12cba7559bcabc12d6e657bba7de6bd29ef30e76c278add5c50f1b8eb7379d66f68aad4765a302e6fa8d415c9f4a63579c320994badeee4af6c95f73410ad735796d14a9b820d7cde720bbc85875b83587b08f408d3bddd62589a0a6a50c843500e838f56579563501ad5ff7895f439577a8d15cb6875c5ec2f7ab0f9ad7f9d329a9807931be2c7178d476f7c64346f9bf86f87948093e726b2a76c93c7156a5de8b2fe860f153ab04b46f9bac9e879cbbc1abf974d6f70f84804baf7a12c3e5a4529682b1c7fe9adc825747d291eb19aef73598fad9e0a5a1bcee9b8a4f2d8fcc8257578c9ac077a8edb24382f61b2c438dc6a12dd3a9a1d27abd4d498655ef32b93bdcd2c7ca580e6bbf)))))
(br 178
(br 159
(pk 8 26 0x3594ade13bb5e3f986a65d05bac1abaef53ba03a0a661ceaf296651567ced79fba75d4660b5945bc1aba81a9450f3941021e7eeadab9c824259da52dd3579d50dbd104b6097dd1a8f8aeaf32825b5990357756e84dca472c82c259b9ac8701f6fee9c86a5232af0695322f32b8bbb7e558870ee351bf7c57f70f9be2580dbf0deda020d7d57706ab621c12138fabc5284b678ec54dd75f9758ebd2adcbdc02bfee9566b51d79dd6f03902ed51b3e3d5e946d8241a3587ffebceabee8ddbe99b89641abaee9a930abf4e0d44381a3737b4ec7327740e0d4041fa43948533ae5fd7a0c3)
(br 189
(pk 6 36 0x1df0deb9eba6cd138336b22b4b3aa1b4ecf9bf56654cdbc87b0cfa0921f910eae12c86f212da7af758a9fbadf7935a782c3e3243f55f89e7721e6f3b1bedf2652c5487e6cb71)
(br 105
(pk 5 14 0x1badb2c66adc47652dd602198d1e8a93ccf)
(br 161
(pk 7 33 0x1a876c343fbacfb78aa3b495b50d28bce02437ccd7b62b1dd6fef06ac11baab0b2ad0efcb686cf19f2655d18c3de03ee5b7255809cade1c6f3d3ba02720bc5535c76eb434a59822aa999ea349a91bc7cf69902681b6327af4ca9b756e74ecc330f219bade7a9bccfab29606019bda5bad46c75b89d9f43cf32b7919af)
(pk 9 32 0x7758ec200ed9cb3e43abc2775c4533efebce019b86502772cdba22a969324c3bafd25adfe6176b3e04d5b2d46a9de43f5332fbac7b6351ddc73d3bb8700ca36e29f714585d2acc6b99416c36c65ef229fde906bc5be0870a1f0c1667c7fdf81bc90c07dc7b67f6b2aebc13994f1afba308dc8fdd0dccac232c31fe59db4cc6a34c8e875255686b4ed737c0c1a996f0ff2ae199e86bc80d9f1dc299ad745fee989cdf2619638b269885eec3ccf69c6626cd1dfdc713bb7d9f5e8357740d6d927bb56d3bcedf86032db5bdcb726a55c0fd639da434ff1dd33e4c4d6940744f86adf6f0a6ae1f57b2d04cf9beab135dd5b4646aeb0139359ddf77a412af10f1a07c5f938166ef2c0b6cb219b89bcc27f8d56e00d9f2643ee9ddc390cf50f29f31538601dfa48d4298a546bcacd5dde878a93d0994b79953326f00ca455741797eb2af0f9ac9360835f5017bb2ddd3b)))))
(br 169
(pk 8 26 0x3dcee9c1c05ae768f463e12193abc056e3d026821f3589fe531ef0c1a0d57464930d73ede1bdae413ae9372b3ee0e12ed81a8aa3d59bfa744d61f5e9dadef7d381eb7b5cfe3219e0e6b3aedb3e7b9d8870d7198d3cf710e1e9a7e0e651d05e84dca07974ddc3ecf9ac350efbaea18fbedeeef7b83b781229efe40f33c29ded8637bfa4ceb0d2b37779013ae3fdbdee7bf4ccf4e77ab71e84306b7a4d9a0910fca6775ac3e12cef55992aed806d49f245cc654391c16df70703ccf75b94e181a9300d86d77bbbc3e6b67dc856350587381adec3ad56ef24f55ad8ed665d3a9df8ce4ebb8a4da73ba3ee53f3156ddd0e9829d74c82af50e84ca5b4e6b825fbb3e4fbf)
(br 220
(pk 6 20 0x87d2e34b8ee2b8dd1f5049f72889a0b2c9c97f52eb4b21c584e8b6f0876515c25905d30fd78837e93e267af59f)
(br 194
(pk 5 16 0x4b06ac6ed0a6b74354cdd04eaf713ef23bab9139243bf2e8bfcb01cef89c64ccf)
(br 175
(br 174
(pk 6 25 0x39a52cd72eb3e07a997f77927bcc1565dbc3327cea436b74c3e35853036d86a2dac87d1d3f93d0f5cc17bccd74970703efc1fb77790c87eeb30966b0d56f191393)
(br 176
(pk 7 23 0xb2e465cb8e71a91671ced72994a1abd0f428ff65cb93cae65048d4259663e2932d5889e3ef25ccbc6af27029b58299bad287c352a7dee5332b78720d70c4c14d96a404f1c87f7995a6778d6c629c261ca913ec8ab89b0adb3c97bf)
(br 202
(pk 7 26 0x37835de2a89d7e8eba607a48dd3ad7632c8b3ca4fbcb4b2e821dfc4787524c744d25bc775765a4cc731ceee9b94cde21c0f631bfbc8b0292931503457bf2f4aeb98e41a2b4905e768dc35da6c63789a0bef0c21d5bcd840d5f89dae9343d3a3b8a65cba12cd6cb0feca1308eae69ad2bccb235)
(pk 9 31 0xb763bdcd317627df8ea990bddc89da5729a1d2e87f5df76f0df3487b95f8bad64f096525fdb3dd1d5c55b1c4d5187ccf6f84b2901476267bbb48e72bf068de009559e7f0961f2906a6fe63b4ee0effcd876877901a33c79a9779bc1a3bff414d5cf6b94c53941ccfa9b4a35829d59bf1e18d301bfd2b853929c65363bc1792c437694b1f9b4864581073d0e16413525b4538ae550b209bf87c86d667b838ae122709713024729715d48df8eb28292ef25bc10a72180abcde7b8343e21e1d13afc9a8e86b6f927b88756f2b2f3335e5056b37b1cdcc731dbc4d474f04126e92273a99ebf0f84b35f292e6f21b4d24cf0343e12d1dae2adae02bf1dc77a9f32ea1fb21e6b2cf638eebf23b672c74e180d6bc98b25b46e7514ce5eee1b86ee6839daef15c53b9b4e5277298b3ee07d736f838c899cadeb9c2650e35dbd7e37782768775781b2e1ab2c37c663d9253a137bb9bbc7d0a425b94c555b58ec6f04ed0fb5c52f7701d908740d86d70fd194c2cc376bc147dfeb2d26b71b9bba260f))))
(pk 7 35 0x6e30e3021f018d4e0f963fc4058687bddc5fed303c6b03a4a086eeacfc4cdf1b9e4b01c032772bd5ae12cc61bd4cc79fd92bceba6a20c2615cde1a0d5bc00f83949a612d5c07427ee6301c94ef5435246e1aa399f319384b37727c27e0e3714c262987f90d06fc2e8960b2357b9acbfe5efcec3793e210e1ab3c1ade83587443b2442e981f5e3fd7377994a5be0d))))))))
(br 160
(br 120
(pk 8 24 0xf3c90dfdd1bd5ccf498337b5d652ddd748040ceee7ceeafb1f7868bcfdf6a61dde4273f44d11b3a4d326d05e6e98c7300f053a22da8421c3242186553ab6325b8297c52e3427c633c5c1a35bbc246cf798af63a192121c0985f275b3744d4baf464d14344b14b00c0e5dcd77980a3ab6a0ad926ddd10a7ddfe4dba41217158349e0104c6f6b10cb8d67498bbc871dc2592ef495d52a18130484b1dd6ccdf90c85264d1be6cd01caee2413cea593cbe2081abf275d25d015993d6c21e4c0c77087c677fa923ab6868995c7727907ba6b043c98ba5c5590e64eb96cb6330dd6b3329271a5138297792e9ac6b3b8d7dd7784b9)
(br 204
(br 127
(pk 9 26 0x7682abb5dabf21f073756c169d61c9a1db7eeb91c6a00e768d577016eba5fa70ed61c6beee7fd88c3987fe2bcd9d7491a8f4b4b6cff1d46ef0789877a3a6c57039dab53746ac3b2cd37fcc4ebde9ae2fafe1a33a753ff84c7bcef4229693c390c21fbe1e473ac8be47a10e6eb6f1c2fd7b0e4dff00e8243dae3d2f8f8873082a595c03b7ecefd2f14b6b90c1a472fe349d75cbe01c99a96bf21efa2f6bad1a7f17f1361d0c0f5e91c7fa6cebef8579315e1d07043c6af8a5834df60f797e608a59049cbfff0872ac93bfde593aeebf39930e1ae4e1cee2ef7697705af5be4f91c2d8dc37154d1a8990c9a6cbf1a905be279275c552cbfe5f0218e61ecc4d990d44ed35e0e1f43bf3aee2f4bd33412fcb803a095c97757f52f2fad51ad6129cb33b5090e4f9770873fcc3960874315a6c8f2f0f37fda43f3e33f8e1f933340c0d18e826b52c03ffc54c3ae807034a9b7cc90487ff17f3ef3864e21f87267fd3c934bab8871a8cf8fd717a2659799ac4e75cbe5792638ff49bfe52c879f6b886cf8d4825f2b99f9701a3e21c5f6b24e265efbb9ae034cbfb6c67c93516fc32097c5f32593ae3acb843bb40ad)
(br 177
(pk 9 29 0x50e3746affa7e06a2a8c024383f0a51b6136060dc2f233e07be00d840db65159b7e1e11dff33fc6dbf8f4f35d1d372a467c0d36068f4cfad52c21ca25252d7ee982d0f4eae6ffa8727f84ee146da78279fd4c01b93b57a9b495ff0704ebd59f9fbc0710c0543807e6852110e51b1fb62d49c27637732d93909d4c1f14d40acde5364527c43cfcffa963cc0d6e7421d0fef1e96c355d1fc9f520181c3081a494b861fe0e54271eafddef6a875b2e94b09ddeb63559bc8eeae1380a8774cea7f01d7ef493ccab309c0db68d3215dde35217143c0632b910e4cea6196b8e54b2a724b686b41a926d96858b9977059a2923574c84d7cf9e669b0a1e7f77ae95335c64ba67eda912f2123b2b3e5223c92d21e7ac213969048719025b2ee03497fc8adf54d333cc2c1b560c9dc5a1c1abcfba9fc3e52f7701d7eef707c7)
(br 172
(pk 8 27 0x306aaf0c036b81e7b6fce2fe98e986594bb9651d03069733af0f2a69ee22b8bf9ae206afc0e33c4b0ae720621c9793e82e9b2d7ed935cb425a96136d909665e83a875c5ef6bd543bd2eb1eb08cba64352dc452e1e6b88a25a340dab1880306afc87087eff27d6d03d9675c12329695cbe3574c7a4f15c0e3280e07ba66bb0a36ac5f8783512cbd2ba915d4b07c738517ccbf01c4f8e2f5ae5dc7f835756c9d77bb8a96aa677)
(pk 8 30 0x8254c075f5fb3e3b8651ebadeaa9bbc073f9fe01f3539887759fe26e5c8f0f4bd3a1fe5772c73fa875eadaf8bfd312f413b88f561397c7779d56fea5e470201069d4c92e2d5f679141dccf90b56cbfd734935c82a1d2f74cff1dd7e031ca96755eb5897dfe255c684fe67825cc03b961196d4d6a9a0a6db229277146b1cbb82703de81a35ca597779aac2c06bb46ca0ef9de6b292c80b1cd710e06ad59e35de091c43a1d138ff32b3ec76c9774bced4daf65ce23b97c2aa96274d91c0d2eed93b57a54296d71c95ca4d6cf20b1c272962ffb66baf9840357edfbb8d652cee3ae6ca088733e5cc704b0e607a6687b8aa62700e823bd5ad0cf294cc163567c67bb45a85be3fc52e5e3ba1e9b707034758d7120c91697300c35707b6a1dd33aecf46dfc3))))
(br 198
(br 140
(pk 8 28 0x2d9decb3ebf75e0b794b43dde8651202b3ef38aaded3af4d71d5d2e2410199eeb8e9388cc3725fb2cee0b852ba94b714bbc15b65e31d701b09513f45d742588237f74417740652e6d6a66d27eb933c7c26ecfbaf2b6c777a7ea909c37741bf15714374dfd44c0d01937dd3ebe3202a3a7227d9e04cf9378c03069c926ae4f3298ed964cf1dede67c4c7fe980d42f9b2029ba725290dd718e26a597452cac2587ca452c4e8667a4d538aa6501c710fbc04cf296932939ee82a81138acee05c0d8d7e3ba4f881a996a405d744d8e2b9937c77412fed281736c72e4d0df26ee995e4cf1380605d37130ab9c54b38a78a8ee27d48a4de57639728c2e352fe6c25b1)
(br 108
(pk 8 29 0x17e78434aa05229ad9f5b468ca1edf2bba44ee221374a96195a171dc0343dfd79c3209dd6b8ff3ddc35313a64c9315c0e3a43d0c4d1fe521acb82e6b18a2948c86adf2bb2c4dc65e95d730fa1d74d257e33dd28298c679076167d7a32949ac4ee2cfba6f31fec6ae3a6131dc67c938cfd417fa43ed28071a70f33c04a4268d43ecb1feb4ab8d498b4d692e20284d051fe8ea874699f1302f0f624bbbcd687b5f4e21fe727bad399159a620bbf8a90caec60690eba48244c5c0ddd0f90cc4dd18c265159bca9acb63f331cb826e9d0d09da51bb1d0c85d2e6e8d487)
(pk 8 23 0x13646c21da613a8146477d906aeb8eb6535a569c03de9ac06c73bc86ae2ca70de9935fb1cd6e28d20b2cbf4332798ab2c829335b8b1d36a58530d26c713f748e933297de2879bbf07d154a94a5a3a02069ac3551b1589af5bc5fc99dc862e19f0dd76881f1a6baebb64a546d4d27c6b6c9d75a54fd16bba21cde1792e6b33d1a93d3956258cb6b62191f025ad52234a74e6219019d409393f41f42f25a26faa61900dd7688ebc95b0962ed1b2a6a468b580601ef6280a03eadad169ceb84b828359943cb5dd0969368806ba3aea55c599d74961da2a3682ad9d5578e0cdb6532d2ae5c17b45dd07d3ae6b8694a5cd880a6b499741732931074140425b1f2de749594c4e21c6b2a75202e9dde03549dfb246d09b23029929296c75add)))
(br 186
(br 140
(pk 8 25 0x82238648ef2c7ef7fcaa63e7c6f926fa36fc6332ffb1c8263ef3a63566cb01b885513e349b3eb6ffb79853c9a0165104e9717fd0d6402c415954a5994b2cfb2c124133dd7008ca4d8cc4ee5b3ae6ea4d0c77ee84119bf973c96b8e87acd538cf971f0ee5486026777fc0632a49712c24e181a5c033ae593129191384d417493ccb8781a3a50f1883e493e207dd3dd46b9)
(br 172
(pk 8 27 0x43c0988d80c7a829de309d40d6dcaca6688c7de647bfd1cd1b1d710eeebddd7b694bd5352f5bc268f901443c724380e6b498f40c3e8a28d9371c068d332e25356380d63b44723e3aed6b1b3cc4b1cafc3e651e8eb9dde629aadaf505033fb6a5f296414e5693f3fc25b751d2f47aee9694b7f5d604badb6344a643cee7f77e38c709c0a04819a602a051d71d20183702b88ad3a32424f724bc0d450ac4053906bce4571774073580b1e8d8c3afb84a360d1baea45153f93c1263cfcc7236098e40332413aed3914d6c74760a375c4abe9456258a62090c1a3b80c9e4213dc45312c43fd1e825f79fcd1153910c870506b4d48dd01ae50f49886a4073593c2d0a7f0090e29272ada279048ee7fb33d7028077e2a61ef096452acbeef3471c52727763b3a2ca1b7b1)
(pk 9 30 0xb634e12dacef7f534074710c0ada5d08068d9a21f1688def0ff5a9392155256cca52d2e3b8e954c0d68ff4b4a89de9530bc21ef75c75ca5df875474b88e971f6114c6375c29e1cc8b60bc0a5c3e8a5fa24716decd9133ae932609759e4b0d28aa652968d502b2d0ccf10c9d7d1d36c634c532fe5d8716c3cefa0eab0aa5a2d6f1dd0f7788e4396c475aef1de4aad0e390cd6c41d3a7474312e8ec60734ee994b49b184b67a839260d20bbaa4dd248a85309603aac3fdbc0d2fb1b8b2dfd4da2662ee904b2978e83a40ebfa935ce5e7ae5389a2b00eea2dcb630e94fe3b46c3ab081f7897451f24cb4a59ad1c0963498cb4f8146b2099ec6931a769b4d4c7fd23b02819ea3e9f90e74a031ad2e86b4afe93ce921d8d46d3f17d271d2970513f033596a5ceb99e879f24c655b77c3ee85b5b41cfeda533c43988248ec0a450692e327637a720bd5dd3a5a0ea41f49aac930343d7310403933a50f46993bb1d6f8d6feafc77296412d13a284db4a75e4b9)))
(pk 8 20 0x21c0d23b188a5731bfed600dd252f082e7730bba4103eac0e0be58088e5f0a6ff990c807849040c04a42e6ff07507268826bb603d41c0bfeb7c8206eead80ba4d601ccb838822f0cffb88c9e56d042e3e3bad3bd2839c1dd2c6d3b2c3eff8a5f75e713af5d72266fba452fff240227328c9e6ae3bbba3a47d0c57191dca7fe2bad5332123b7dd367c7fda50efa590d4b04eae1f70765b1acc05c5041a77a0652f4a2652c82ee87cabe25721cdff07d2ec9930ef477f1878394b7fc74e349bbcd335869e1313290ec3e766982f5535e959b189ca598a3974b60d03006e91716c0c54fe3e7fd265f426cb2db2b7c4e14ca585d1363774c4ebf9b3c75c67c3a5d4fd44c5d688e9171d32621c3aae90e6934341563621374cfc7fa4874e1d056a35)))))
(br 172
(br 174
(br 166
(pk 8 23 0xc6af2a67779ccbba6212c9b66b5bcc1ab1b7867839debf27d14371f3bc55dadf9ac0ccd57b8bcddd096626b1dc3e542a37344aad29014ea6e8aa375b4b68dc55194038bb4a405a36f771a835e0e038eac6641aaf41b4c908abdf0c02cd4bcd361c0d09611b1a901412e3a51b6e8a377bc1cd61fa906e076e09627ccbbe0a06b7a61d7e46c074743f211a67f2a9d487052029bab70f8076b5d0c99e2ab0e623754877998569a3aae84b27abc121f799bcd7e4f50f9ea7772d480cba1b80cdabccd03bcc2901ac80e12d56f32660459f3c401374bdeacb15404d8140c077bbc324bba5d6590a1e4f01d7cb61f3109687b89a203e0e82806dcc64f55855f399220357a75ce20723bc1d65300e59520788bcb55340a775acee84988126409229b80db73344bf7)
(br 155
(pk 8 28 0xc90e1d4b5b300e0527db0ccd82c1fc9e06b4dd2894b7919c25b1b7122351e843db81a81a663afc5e612c36d566ea2cbeb63621c03e63d21758350943ca59e761455bc3309164586eb27bca1d21058f56e21ca8f25b4350f5a52c6a1baff111f0202b0afc6a6ef1b63d5b80ae8532dfdc86c4979880825814ba5ad660526ca9ba59db1b11525e9d74581eb9ad8d824bd6b1d47f521a9b96d815ba18e0545df87f8bf73dc52e6c8adfba5b1943289dd97bcc5556b687c0f3ae5d7bc143751651520537ba97f43c06bf5b804f36cc9167b824cf9c032b112960162e207a234a6e7aa182d0f712f8adebca5e92079d71af07)
(pk 9 35 0x3cc0d48acf3d47cca5d43b679a88068197709bc202b3f180d797780b188b446f6e8067a03809976dcf4994c9360381e75d24cabd5f8871e6048d0706a6e3f81a0d7ce4c6699af278020dee9ea650680ed82c9e420979cebbbcde7f774d11b83586021fc057d79d9e42eb7985337bbd155e33f180e878670d585acf37808f56e113274f1c680d2bcc9bc6e7f707f771035ab3f81ab7625b1943c03e64f12cc21a5aa53af56fea7c2a350580d2f5ccb6f48342596f83b3d8cb7364f717980e32a4a58169a60660b0e752e8d51a02515a853c23d1fc075193fbc03ee798962210e1bba80d46227989614d41ed9e65137c14e36b76e79c8aeb1b945c1ceba0aa0e3d0967f0a6b71f16b747f01c1a91296eeb181bc39cc0d096a0e7ab3c65d9e6b18aad6d8cdc3a5bccc69e5d2d5218d820f00cff8733296e0701f1a21ce91832f13fd45b06c1403b194a34fe7486af586657c5cd2f5f0498d75ea4f37bca35ac088580a75d6d03ea45e7ba2e33058465c37a9d74980e2206dccb99178068a2b3057f8beca1f096ee8be2f992ea798dadc419f92e6c71a52c031d702304c8870d4563735b894b46b78df7e0968dab8b)))
(br 186
(br 155
(pk 8 30 0x6746ef4b1bce5ea0bee0904c9e793d30c057ec76cc486ae1c993fb190da2ee95c8a1f31878d35dc82ec90fcd01ab82457c3b0291409f3bd57ecb7b4879e99a8150ee98e0e31353a4f29058c866d9d539a0a036b18808c20372223d0f90cccbdb26cfa90e79049e61e3f9ba86bad4389ceab70de6875560b1910f8e089b804c89e4d7f50c58d951fc7f03ee091eebf330f31008c81f072d)
(br 161
(pk 8 20 0x5b237cd734980ecb329ea162d31ed93807439e7dd1ea07332db63fd7ef56ca6d0d09d43bcd36ef2d01d64b71aee93315a36e65bc62a7a9681989100d332d4cb79dd2d878304caa55070a77580e2a03c39a5ef53143c166f2d5f79ad2e60603a870cff36514f82c0a119b228471c0329c679964fa21ce2763978b63d525bc2ef00f187a558e457b9a2be618b0e40e1e0f952dccfa264f7e0e518c49c637300fb8a9143e5ae0ede0fa8711eec3)
(pk 9 32 0x1dd117991618438166bcebf153bae5de13994b9d4d5622060aa12031acf00cae01bfbd2b355957dd7127bcd9a8dc677b1fb821d840dd3774ebb0ef6adb1d7e3d27a35ac3fb8c094b3749fc1c0aa5977a8774af386277132acc8231c3211fe1f495abbd84539afbaa9a736693c06a4ab0181c01c33265808c887878047521c298aafd85bc1cf4cc7ab153177bdc4ee97993d7350e52ca479296699d152577b9098bbd9bdd01358c9bc43c3a305d751bce9252cbb9d2d356c98a1a72f705a359a4577b3c9781b8387c72d6324f01cde87fa98eb4c6f346b8809882dee6b2b8c93d0f12c21025e95d8c16f7774d3a74990e708aacc7a8a2f40b1184665ed643f70c8f98f1cc6a1c24199cc87d4cd69d0598e43db25e6b08d9ba688dc3f0e0a1259fd6d9ac30cb7eac775bdc3ecf2901329aa0a093595fba79cb6f3e6988aa1e25973013587c131a74ddd096c607234a5ee87bba0203f996cd9495e853f55a775de5a8d7b8534d9d76f5f)))
(br 192
(br 155
(pk 9 24 0x66d4435c96ec9669f5300910dac6136d8064fb72dcb732ea2a4388b33364d8e6f5d72d8a647310e3e08732030aaeb9c8b843908ab100d66cd16c3c636a43f30cd59e71f2d6da5e4f429562b335fcbb9682cc36c027f2d5b0300d5cc2649eea014ead910bdab5f4c4127f864facc16032a1128acc10f6cae894db24f7507caa17c8b4b69f15f350b9e764ab19154ca865350b9a5cd966ae8b0fd4ccd1d566221702f05e60927a7e95c7f321f978556ca58b7e71f45b349e7f17f9fca581e1a36026be807ce573825b6e93c4380c86650f09b6a10d26ba9d77832f1ba2e44a73ae46a01f706d0f5e39b45534fcb5853139523a8c40ca999798bbad15828a57a04c3148b88743c1f302baeb98d40a8ba5e9b1a93452c40d5d7196dec83e26d482705053571d72ba6fdc795352968fa3fcc13a8531ead812c37ac0a3fcda871890e8298d484d4f2f765ad6fdd116322a041175c5549c42cb3570cc30cfb97a326e88a6cff3f42a3ae392c34a8fafea7e8cde95c6a00e6a1aee4963150d4e2aecd22fdccbe475c5dcc93e9b278532682aa58f07)
(br 163
(pk 9 24 0x3cf843e35134842993302314505c2cae6112d6e29eb43dee27990c85c05bcf3e3857d2c16656321d5ee5836ad6bce0e43825b83bdd5ecbe9996a5817242bcbc0e00fe0a5fa7133bd490781aa0a1e5fe43b366501c438b8d2c0d259e43a1727cbfc4399e095b995850f09629f35beee697a11cd5b1ba066f0f89a696644f81c21e733935c1410e13503994d39d7af33c67d4d772f52f07dfd1d54ce539a93bfdf5d05164537a664e9bc0eeb88216b70ff01cc8652f52cfae97b13bb05490070300f39949fccb392d7a33c9e03dd10e2e4bc5feebaefea668894409a1e8b335c8355b17337dccdc7334c90f01e6a74ebc9fad61cf9c7ce0e7f1521f6cf3e385c12c60799f398c36d8dd6b73448412ef1d78b3143dee1f2d9121e658e9f22cfe326b06abfdbc26a2e0a1adbc0e0af6e5e1701c87860d43e21d96f701d5e87524c1194cc707ad)
(br 165
(pk 8 26 0x148d13bbde8fbdd2e70d8e4282badd7334667761314e1ab02ca71852fe22c46e88949fd845fe8b0d16c9f522996f8386ecfd08aa761297590add05778da17310a6062ad145f81db7742999424782eea7eb090d5866eb0a60372006f4859a725b57b20d4e42e26bbac7637921c53ee117747c0198bbab643b584422a44b21a21b7a0190ed913bbafec30a6c6cb146c6a2abae15c6b9a1d7bd2bf93ba2e0d58e922599a1f874b6b45743f7f3)
(pk 9 29 0xdbde94315015cc8603e0e21cc556527823509626dbba8713abd6ef4f74345dd9cc9cc6416998f55c21e0a12c10e7bce70d964f9398d5e425b121aac9c72452a2de3495f9ca1e03f516dc525f5d3310eeeff57ecb4bea637de99aeec260cff4e404b28eb1d7ebd2252792b809c81e3d109684d1d2ca4f9992a813749e3444b0f9ac26db06ade03013097e62081200a9f00e9a359129c387860937d44fb1d0884355212f27c6b46cb7dd093506b1d7ba1e43d0ce6109fa29780e1a8e4b42627e8dbebaf4cda9b4a36e4f3026999ac529f8289f1d68dc3a0e61bceb3030c8d40321024f267e4abee98fdc9cd578e04b590c7c0301f321e04c2a8d5bd05025e625cfd035225b32c69cc099156ea69ba55a1d215347aeb3fba94d6f2a71f018afe66b1dd43ee36bae1506946a5cdeae2e2f3ae301d297a53306a44a367a24bea65584956c6fae03af54cc440e0d4af7a111f057a98d41a909653301d01e5e6bbf06a0d65ebf43adef3335e6c22589f66e5cd8ba1ad92d))))
(br 204
(br 127
(pk 5 17 0x168d41a87ae61399793ae8652d1a01df44d602937bbce2b71)
(br 165
(pk 9 28 0xc202f6acca40ce94eba6f2513f839a981db0257543804894b006a69f00db8ee034a5668faf28d3289dd322d5886f311033289cbbae64fd721681834022fa9b601b71dcfe39313a426f40180ea7cbe7f79a873975cb6026acb645d2ef1394b29c71445ababce19822fdcc4575c1622beb02926a402fe592da96570ab0e592b9e75eb9599d203488453e15bae2fba652dea59229074b30475cc206f9cf5d39b4b153a4a5ad16d82ba06146d94e3861fcc0f7885b62a6968d792d7560563af57d6c88bde22f9cef2fa8ac70204adbf97ac4b677815356353cc13f99fe1824abf38eeb9fb86579958babd138ef84b70a513ce341a88f900c5f1af9cf3c0a7996ef41a1cacce9bd522ebf81ace6c721cc7b71f0a59d2e9a8759f9cc7b62af2d62960b61152f95dd300f9c4b)
(pk 9 33 0x21b2c651f5a581e99cbce988697919298cbbc1559606fa29d14b1eb101a864e097531129034a6ad92eb09ca748b6d66eff52d9fe1839be6be35d78653aca430345547d305d31feb70be2797acae6072a612d846081cd6629e03552d964174c4e00e06e99ac7f8257f84b54d6c0d5f0b17c24a7ea8fa455e9053611b9a1af9acca0bb71a00c648fb8fa22ee7d1048877bb8c1068cbca348b4e2a0b01c5faf32bcd68e90d4071943c161eb0abc172f22bf80743bf2d8b2124dbbbae652a5305996acb719430c94cc92fb7e71ad7fa74a57e4e85ae62962a5bddcc104aa6770b7cc9d865b615b98b1c457ef72907c8752c25aa68d2b1332d10747e197f97ad6a5a756e657bb82553e21c843db015fc31ea74c56e54d4b1dee0689f3fc5eb2aee0340c069938dccba8d1101e4c8627b5b4e2975e609fde6030482d563fd36b332975debf2d74ce90968d1881d5c157a9dc3ba4caeaf433fa564561778c8d59a119d50ee982ce90968d01dd7)))
(pk 9 26 0x1dd09ca58880e8bcd0b97460522bae5f0a655c5807265e9106a932fb185317c240d19e3eee9aedb0414d6ccf57bbabf20a4d264a60a675d260389a64172f8875ea489dfd35ad8ee52d262eb3d5c14ceb8a575ee1f2b0eb9dc07174a5c582e4443f10ae6b7a9a261bd1445f34a40989a45624cc0369ae2ba61879464d21eae2b66a01ad9ac24433f4176234c6a79cc88753521e09f398deb88885d8dfd059dd008256d4d59e51934175d14734eeab926ebb02996fe9d729197987c0e2b139818ca4d6942e1f21c698cd6052b1175cbd52c0745b1a1e5ec94cbe7d129a8d445e61f37f4ba79ed80e0d3ccc4062ae2c62b5b0342e43dd7458607731c2320fab4a2690eab5b0535d0cfc23081adc3053321710e0d1317baf0516c88ee2bc9905171d76896c09d1829d3433eafa5088ef8d160a6a598c0e0d4ae17f315cad0f10e79aac1a61d8f9)))))
(br 176
(br 163
(br 140
(pk 8 34 0x183840d0f279fd2e4fbbd3300f43dde2ae6194b1116544370b1d21f5649eb5534dd5999e174ba8c7aeb7b4773f93ee6d32c466946e434b33a2cdb3347242b4a6f0e905430faa42911874ec230983fd487c762acd886a93285d363b15011f88a01952893d2e8781b736da6c2a9f112d47d0521beee17089854416e26542666cd85c553b334a22a93d5e21d85fc9d30954bd96c3a15369fa0453de350472f94031a0a62be680bbc9e2583ee510e12c29bbf1c0334e6f8c3ae749bac71da49bbad2a2614cdc6e8187d1aa36f)
(br 175
(pk 6 18 0x72e5cad6524fb34b6ad778e4086f41c73873289fe53490fe85bc271f884e977b94c4b0ab3472049f729bc258d47491)
(br 182
(pk 8 26 0x6bcbe5d6bd4c135c0f868a58a7468d789860ad6790dbb85c1cb5dbe27b6c3a2db708886dd6d25e8a3aeb4ae07ac90e6c14c0f91869db94425a1ce84c869121acf4da5ee53ae170bc2a96b35ea35d8212ca49f328d3b315367bd1a3b10d46a6da645ca8768145a3fb3ca5a666513889873b096434fea5a227dcac3f299135b434aa054bd0e9b92f8290f17fcbc44cbfe1e4ba7c34c39cdb31d9e30e57b646c2ee5114b29b3ae678c982170bc4de1edc4fe533d4cf2172b1d6edf0b90e25cc94b449733d6e13134b3a4d2bae6e39289ae4f8290d0a601b91c8f81321a3529638dd36fe4b85335dbcd354bdb29bb6e9c729785dc4ca12c3e84c29a6c76869399cc4d1b1d)
(pk 8 33 0x2d875dc9b8ecb92c7e878765536ef0dc37864437c600d87ef06a570badb91ce581dd198262ef428d49e092214c926e61c7a9134735de2a4566a259336384b8784f61320b15291a235630a69f0aee5051ea48e4dc9e12d66432ad64310dcb582ca673978e433e71dd96d6cd729890e678ec9b14c4403ef087998e47d66194f8d76c6b19c70440dd6ef59f2983e326ba1c031b8a858d6cac38647e5208a91b996060dd37722e1b9d8a7bc1d9b8f876ca3509f1a9ac2998b4e39f053c1f8d21a1be461a923721e6b6b995ca665ca8d3fc053336c6e4575887210ce1778853cc455ca2584e722ab64357787e538ea643431e266e979533b92f7747469a4e9cef1ce1d9543f03d6ac38536f))))
(br 159
(br 174
(pk 6 20 0x19a6f43c55cb2da5986eb2cc87279886f4317420f89637b58b2e92bb94c29b18cd426ee86a19b94b11)
(pk 9 29 0x1bd56699fc25b0e1befccc35a7711bc6aaf4145569497eb32d10e7f212a664a40888641a81723838d553c61bb184b39296581c72b6b955ed3a8747410eb4ddac72b69528fee234f7c35395b0d1172b2dc1dd21ac5fadb6b7c3b1ad28dc43a3ae5d9164075f835164b61f1ab4e749841ec3984439677c21f64c3fb56e2110f8f0d00f5eb4a0f050dd0fe0e230c039d2c474b838b5c8a6113bf86adaf547439d0506a6f2f055423358f0f026828e4877686b87e1c2588a3569c329f0df942a3aee7838ebc32261bb957ad170869bf883eada12d9ab4a8eaca0a22e52b94be530727fe28792f2ab3009986ad2b64d60384b729804885c29b18fc4bc6f433a61a12f090cfe3e2db686fb38ea0a43e0ecb0e30d1ad785ade86b4aaf5cd1d4bc54350fc2e57f2982e55b5110a7364358d0dbe14d36c769d8707fb24303abca5ae06ae94eb356deac393ee57b41a810dc76ba49ef50fe35149ddca9b89853e0e018610e44dcbc1dae21f071badcb56d0161c71cc3c61639ba6cd70a642be8ed02c398ada5ade10c6ae6ac507724db793dac29cd978b6c3e530137074268eacc35658fcc3897dd))
(pk 9 31 0xee8a0e2db8fbae5a7096cf19437101c2ac74eef071d7319d7134b5960ff8ca5ba5a6e1bc31d7875c8eb87d7298da663626315cd61be37103abcd306e025b1305e4384bd38ede0e27443989d2ab53485be0343dc83eb96da3ae749a6c3a1357b4ee0ecb729b3c5c7684fc14dcb4d35b4356f3ba190559dc6a9d639136f82877229da03b7d9a879fda2036c14ef09b4e149df940396a350321d726ee0e2e33da6978ff6cc902ec6e29214cdf2f1f843c3296380b9509a3a8fa6f0874fb8abc351e5cb2886e70e748b87e43e0e14c771fe93264bdc1ddd37a4a960ca1a92f863b98df8df7790e01c6a6e4332ad8aa3aaf930964bd53c62e6fb3ce90a6761dedfbe0bc7ab649861ce12c7f9d2e989da7578cfe530a65aeec68776dacf475a701c2587c6524766f01a35ae318cb04988a93c25ada7603a8757addf9264e37f299ca63f1dc5c03e9cb5dd0a652cd79b0770e95a9332d5b3e1a0e975ce56956ea9db1d75a5706a77630ccd80d7e8d49a191)))
(br 166
(br 140
(pk 9 30 0x1d738c30127af56958da75b4c401c695de37c3c05e564259493d6d1d7f5a75ebbc4e4b917175cae7750f186f43bf1395dde1ffbf18bf864422a492c0bfde6c6886a63ee81e6e99a65eae27b9bd361a813be198c9c6f4f2fc66d865c92e2587f97431f2900949dceeabc4c66c3630300875e1b4b54ec63af96b4a21c29dbce49eee8886d29930088d80c84b2515e88df8e01a900cee12d880f72a194ad2bfa3b95c076d768fe034732d0e485201811dcca9376b3c5e8666e5cb67733d1a5732abde4077100c34143bbab95dd0deaf3751d10eeea48ef7e51b5e8d28d4023bbba75d2406860fa8750572fb90c97f75203cbefb95ddd6f995c4e2a42a070e71343e6eaf93c1a90c0c077bb94a7bc199207bddc51a4f221bc6a2380c3627764c00e8ee17b7c0f3774bd6d1e893cd104ad98cd8886b8c9232259d8b642eba26e9)
(br 188
(br 174
(pk 9 32 0x378896d7c657ad599344bfd7327b3454baaf775ca0eec22a04cab66e4701779a6be1de262b469333b5bcb77e8905659bc69422d15783b87cdcdfdd2269b4227577aac6d0a8caadde2366880c9e593fa1e026f26d439b3e658d3775bccb3bdb469da9746a775368281ecd0493cba68a2d1a6980ccf2bafc77729e7755aabdac1bd1d6aab278d47e2f807baaf558cfb8ed1bb94eaef2888a665dc6794cdf0badebef2af1dde6214f5581c6fbba55e051dd6c9e2a8e7b81d4d195aac5e2b026591e7be3f4da93d5565f00cd604ba2dee8a9dd2ffb87c1ff29847ee977018eeb17a262b211b97d496d5c472b96ff2b813699fcbf3215030ea3f2395dde21d0fab10504f3e027dd1a68787eef10eb5b697403087021f0fd85a2350ae35458d3cf97fcda8d20287ebfaf73aeaf2d9086bdd6f866597d56df0df97dd0686e238c95d1b6cd602b69a2af79bdc4b)
(br 120
(pk 7 25 0x12c9bf7404c2f3ce3407689df8e0d37f5bc3f6888991a2544faf9aca4ee9dc7481864ba124f5b1da32b69fb943f3aa10c9090e12c01a7c64de8612dd71d2f78e8450dee5f13a340d5ccde76ad2a3a3b93d6c25b2e6c33c9ed32167ceb8890145903a3a1fa137bad281ae4860688746abc2591b69577)
(br 100
(pk 0 0 0x0)
(br 189
(pk 7 23 0xbe5275c3e12de5c53a453590fc70cb7b94351c489ea475f5f98e796fee8eea38960493cea6ee899a2321f3b98fe629f70050d4af56451dcb3525f28adc3e0fa59798b3ee2cd1b63a0a4d08710c153a2686ae411334d372e9a69b)
(br 184
(pk 5 15 0x82917a81eb298eeb767e1a4b51b096df37b2d1d)
(br 228
(pk 7 26 0x1a8828d40b1de66b7a44ed39d221d1d9f1482305eebcfc88fc6d89db687306a1f457774773ae551d76887575c7c35ba4368cd1b1d7a69dd335d2843ae035a8d477f51df135be507af74471b56ae5712ee9d1a9da89908028e522060d47c0287307d63bccd632a69bffa6e67ce90dc4bf7)
(br 192
(br 78
(pk 4 7 0x414b2e51fd480c439c82599)
(br 84
(pk 8 28 0x501884d56f33fb4ecf194ee6f7117c1eb4198d40f37a8732afae6294773580a2d3a20a3514eb763a1f9a197b909d23a7cfd41dc6a23e4e37e377795b494e6f494c3f56535a50d2a87502a2ce95738ad845d3ca06a2eeae8b11049080de95f8029adee61cc4556df3255f296c695c4e58f0c58d8e4660a43825885ca3b8695695c4005745be12d48250cde02f70fd5bb1cd673dd5e8ab37ad2c140465ea8746c749fd14d6adbe7480c6a3af7a6f1d8d8d5815fd792c865127a74eba2ce425bdcd68a6fdf8725a75011d1605ee8e9451a80cd76d6e17e94f1c558d40621cb5e665379d272ff45b1a9d216ae599dd436f2748bcc22a237e393a7731ddd117636723bbbc9ef3018cafc1486eea876faf425954326f3a4a53c7421ce7ceb8ee320287afcae21c25e9e1d)
(pk 8 35 0x1bc066b2d5399487cd6751b41237dd275cc8644b6388427cc83e86aeb8351a50015bda721536b4475d45163252c706dab1dc45e44ee2b32c6c9e2a9f93f40146a66c280d6ab73596c4b06b9f799a2775093a439bee9828de12d0cfe792c34a8741219a59421b5d79fa21ce9a363479437b3e3b8d56e9984b112dc355f2ce7eb572a744e3af8ef3713ba0aa1f00566b946a7f44b2fbcc4393ed17b9342d8d4091dc065f359159ab61d2eeba8d4cd2371328a134fe1d0874207d4ec3c7746b694861a56893b9f69d055ab9)))
(pk 7 15 0x10cab87051aaca61a551b426aeb29856f56629ef4690c8ade2cabb68b3bf34e55bcab54a6f037dcf32268a34ebad2806841279834abeec309654dddcb678861a8c82f1dcdee212ffa160af6dfeb2d01414bae3535bdc16b4ad3a131943c0d7165b9))))))))
(br 192
(br 108
(pk 9 29 0x873ba82b189c6a4da07968352756c55470265a0398b51f89052d4ea1d2942d475f09d898da04415c51ca2cda23849e56a2acd878351f03f56ad4d14e81e04f4e3a53f07ea7e8ea0e66d1e8af536c2634e4386b34a27487269c421dd2eefa807864996c6a865715f4e69d41d36984cf80f96eead0f8f46d29f5c75a1669d2e2bd4fde6130113412878d6454fd04aa743c09a6d035476ea6956a9d3443e7750e6a6db4748e984d668795d0cb43a613ee83681d2f4fd1ba0f1e89f5eda1f4109d4d2f5cd438694854d58144ec645318fd1b4eeb1ab8f45be21cedab27f4fd1a9bacd04acc0743c5526d0926addfae23611ba0ee533bfd0a18351650b442cc3d9b46ed0290fb689cd0d08c8aa51a68351f06b0521fa7141dd49a16c6a36a1ea6936a1adad3a0ae539d21d1ae0a1a9144d7110a1af56605e50f0267429505512fa5521a6d2f4075e412cb3a813a36168d7eb877a6a3bae374124f77a0a21c9cd9a0652b50a60a8e359059d134a409ad74e777cb1)
(br 175
(pk 7 23 0x850f29ba590cd1cc54cfb689a03969ee25b588f6c3511d016110eb68f56f30d6a6a133f80889d51c46cb6ac99f8e3a61d218f86d39794c1694dcd067de436d7965809bcecf951115fdd0ccda0d5caf72111c70968e87436a9)
(br 92
(br 210
(pk 8 24 0x4f80f1374888c6e9cf9da0d2c319b6fc872600c4f89695fd5711c89cdafd26870e88fa590c47748fd11665a59da6f43c4e21c9b0265a9cd0cd434771fe8552f95d9f74afc9b4873779d7c71a21fa2366b11bfffa6790ca86bc2a482e3a1436a9a9771a5e68874377948d625b2c56da105d394a384766917fa03acb0384b21dfad2a4e838ebac98427da26b0696d4b3118290f12c12d4b1f4e595cd88ebb1a4d736587e8a5d23d167c553296541d0ec264d9d29f87d)
(pk 9 25 0x4e23af3b193fd6739b2fc8700fc4ae12d2654c3bb1e7d68075f8f44bfd41cc53675ccf09663cfc264e70e8f59ccb4565910e227565a1d0da67ba4621226d7e85374b201d89ba4b5eab98e9fe8ee5cf181341d979a3f84b0f80c3698bdca79401295b2ee768ca870fe7cc4128999edf3af0c9f0a9ba50ae950e7e82a964ca2cae5a222f81d3e66c14c2cda55f7f9ea879f30808f397c74aad7e3dc2651d9b3368b502864567d161690c0e34a8ecdbbccd2363684539ada1404fd187ae63a5132f9da34a84c129f5cdfd09bf54f8014ea8574a9b4c2cda82b3ed2d0f94dca458e9ab5cd9f525b15229ac7c30db02ab27bccc30542b944b129d7a2438cf50e274b8074895c03c4679affab98b5c44505096ab45ae6a1d39a3a2b8d260cad6f3fba5812e6944fcd8d10cd7322e7c00ad2d39fb996072a66b01d48752dcfc31d42d6f94a648747019689d2236ef9fa439cd9d729ab0a1d30847cf80eb343cd1619cd9a66d0f8e9874a52c847f56104a1d26d77a1f7f8ca74bcd9bd688716d568ee9421c8bcc56ef828ffcb8e279bd0c616b1ebbe1e9cccf1bd0f7580c9e67a3bcc5449c5812732227d489e25996475163a7))
(pk 8 22 0x5fef51566ca99d3cab7e70cccf5e917c4e579ca9cb4d499bf7e14ba30cfae02878eee2b6eb04b2d7ec79fa1306be451035cb32cee12ce903c01568b566628b29ae53787ebc977434bcaafebbc7486a6898a7e510962bf5f08a4392e6ccd005097ee3cc265afae4396659bdc4b42677fef9d7d2788ccc4ea9a8cc74ba874baf932f94e529ae3b351d24cae434bcde2275ce9fe8075fd7519e229b5fe58e9e514d63a6fb2c0f7d747569543a1afc3a3597c0622ef63279d40e3a42ae5b3ecda37aac554b829f2c112b99ecbcfff4f3896033cf0f31c0f7f425e12947112ceb80e2aa6c34b730cfff4b61d26d377426438630eaee0963799ef5cb474ae09699e7ccbe53940e67ee6096df79f4b794333eea00ba7))))
(pk 9 26 0x21e06a4d162a0282812f75d283dfa3406c3aa1c2592f11d03a4c93978357a971123a477cc4be5326d0264f91d6d0d42d28fd937f4f737cc88f7a558480d134740f2e8647c5f994cc12e54583406b108e0d475482d0bc3fcf99f0b45964630be1ee26f477fa01f7e1fcbeda4f996e2ef5fbccbe2588b2f81adf7ab8bd2f4740fb699f570b4651db69e4b7a5098f44131968e8781d27ccb092791ab64f2ba133b5978cf312caa711dc0e1960d6fdb4ab21e7d266f291f90ffa11d6e32da6b5aadb957d61cd1152e80c3c01f189610c7ea26845d0c835c412ab291f987e533189676fb93f41c65df8aaab4cc9e970ccdec604e8d9636439a1d20b0dbe6f84bef4756a68976da353d5bea0e44ecbf1113b351ae90a45a57c9a0a4bd5ef767d0505b94e19d5da1f1ce703e589fa1c276fbbd5e220d2f9cea5bcb748875db1d394de71955b08964742b68447fa7))))
(br 82
(pk 0 0 0x0)
(br 182
(br 169
(pk 6 19 0x2dba601e0eaf1d752c52c2c9b8ea8713bba0a70da701eed39499c1e2c878c2267d592465ae57)
(br 175
(pk 8 30 0x2266e843577af4f722cc189b94092aafdde0d5bc17f071c1f9489ca9f1ca899bbbdee707224bf0e23de82f03c5396e1d4588a3a1f5fbbcc4de1af072da85ca6fe8f417c1d0b69b8a6f65dde00783cbfbb088b94dddc036e4bb3c67fa8729bcb97d65e4ab5d2dd572472b6bd252c80afae4bf178be17ba6935eb7c45875a19676b252d7ea1dd3328ff13af48e1f0d4ed79a0adf638b31d3903c1a16d5a6f8c43cca76ab729afcd69b3fb2e25f2edec7034d703ce6186edf57)
(br 193
(pk 7 30 0x7074f6f8ca1bd52f778534dbdce0f2e75c375916464aa1cebe52ced43aacf4b882f19d383b920d37dc1da750ee98137686ee9af50f94c4e2a6cf7113a4b925e860b3ae52d571669ce0ebf5e0caf92fc1c0d4589cb275d0dca6769c83d262ef6d)
(br 199
(pk 6 28 0x978697dc48b2c5dfd4dd5e069bea5a0e9a62fc33aee6d728beb2c38972fc34553ae3fdfd9b0586e070874cd5c8751790d76bc15b526bf63)
(br 202
(pk 2 2 0x24a5d6d)
(br 220
(pk 7 25 0x2bced2a6faecb7aa66f2609154a0bd055b5c4ebba64052eec67227b199e5276fa5534ccae61e32eb72dccf42cb2ad6417ba67a5e66fe2f196cfb6632f990720750eabd7ced55b656d96e2f07900ae99bd9f637bb7db276aafd4df54ccf55bc9c95cb2e2f563222f95c6649b81fa89917bce62f67d0d96a95e6f715579daab71788a481cf4aa726bf)
(br 178
(pk 8 32 0x1d3136a28a580ee9f4d6dc4de1a87381ef494b55fab3e2b717db4441158e1a89a4055b494feabeaf03c4649baf53614b37bfa1a8c88b65c5e474d9ba5da27a95e92cf4d85e1b858064d0cae0686e22b1d9e75cb2c0a43bd21b3eae0fa10d1d9e576144d0f71ab0dc1e768e357266381b5e03844a9b9972ad3c079776f5b835195b83e80e932ba1ef371034de7aafb444763a960fe3260bd326db89bc070359f579da2fa96932b85fb6c740293c8a5d081561d7d755aca64960b05ecb2ba38dd27367a59f0580e899dacb49a2f8685b59e920b3d32663ab9bcdc0f430360a434be0bdd3182470e0059e7275579b81ef7c617c45372e52c235637c90bf242f72a0ac3bc149b19dbbe2da0dbf)
(pk 8 25 0x25de99b43adf03d16f272f074316492ef11304ea22687a6b65721d9737127d51c232f3a6cfc31bb950a624f4c8bca591fdc779777cae494340765c321aca26e59b1647382ba1a165af46f36f50d4eb82f2cb94aa25d1c1e5b86b34d9bb9197495a9ddc39d84974f5225c461d37155ee87bbcb36f81837875d75b8a55ca9b7f075f16c0f4455b70eb95ee6e8614c3925bac95de6beab4bb3c7070366f18de523214c14c5f976317d82ab27975bed93aa1a2930406ab03c8bd66c877ddc4fef33cb2bf035e5e787))))))))
(br 186
(br 140
(pk 4 8 0x14a1cd99e32f774908c684b)
(br 178
(pk 9 31 0x8e392ef255e1fe4abce6838f792aef777f4cb49678887e499346812b60d37c67c21dbd7e4917bc1321fecbbf15392cb43468bf6d07867c90c834b2574bc3467edb8c9703596e57999eb6b18963a66e12d0f3a72eaf5f81e1fbdd26ab63d38bedf2b9dd3fc0e49249169d85fd2b99ec6ee9dd871337ff7805cb1bb0e271dca582f52591fd5dd29da7b9127a4ccbc61440c3c128d045482f068afe64bd58d606b7816970ff0c7e8d2c9bc7c470325c773c1359fcf04eed95ea26652ba5eda1dd6363734497f5278770387725394b2c9bc0d0fd08cd07a4cae37a9aac3bdf469beb6bd44b3b4c85ec33787c06f706a26093048a3b089dcd667d6d1fe375f4680e1912caf0d10d7cf506a4c772bbba4347701ebedf77447f05dfdfe3c10fcea8e12dbed121a6e0441a03dea64aef737965ddbd1b96d14de935a0516dee8ea1f84b32f0f9f49926125070683ea6d4688f8c1fa11827d73b97d9665ef81c1df3e21f56fbbacda434b2bd899ce75b5f5c4d7828d29637fe8cf9dddb8e6325fba72a18349e03266ae0b44cb2093ba258263d6a6038efa79b)
(pk 8 22 0x7299b91d65240d111ad7c088fe6c38bb8fc52ca67cebe586fe4eedb74f1b2cde29792c8aad60395d3310f298266c6b729c34c657930dc1ff74b287bfb3686bbac2a999e4dcba2687408870490de5386219bb3e03f10be06346f65b1b94d1a5913726ef068dc1275c1e00cd6977abcb89641635abcd9360f1081dca621ed6030921f1325c1a8d10ec4ee98cdc4b088870e9bb1b0e7780e8ebdd8c6e06a1a07a1d0968d117acdbc9904b11f77)))
(br 175
(pk 9 32 0xb775c426e44d3cd57242fc90bde98992686b73b96d14c93d34da8392e67f82477d703e652935cbba69bd93716d3733f189737228d03587234a4b61a93612c5a149ae6fdcde8e76cb835678b36533ae0dd96bf296769665d6aef136861ee9c31cade0bc1a33e4d1b6d00db86102cf01cd6f743cc2fe296de2aafc451a2faaed8bf6e7baf66c74d7e2c2277108364852a33b6d80e43c0a75dca6df77addee1a81f8ce53167dd261f31c325c6a5a079da2387218dded01dd333d0d4bddd247afe6ee053536ccabf0351af25b220d789e61e4f7789ef27f4681a8b2f8f87743d88b31baf5246a5f778f429bca345ff76f49b1adf839d8591fdbc175fe6c2ac344d2f712ca3a378d4a59955e75e5c5f37aac25afc8386f59436054db0e975a4ba8c1a433dcf48adc87163781c67c68cb973b80d933b50e7b96a2deee6ee8fafae405394bc39d43a4ccf4744e75f18ff1f8726e44e4b18df6958709d1de55e655f807e2f67c6fe98ff43468eef4af43f57)
(br 174
(br 140
(pk 8 30 0x7874dfd4cd95d6e75d0d296b61f096ef41509afb1829b2a1e4f3785cc37b607b2d6951ae55f0358cae979b7bb8d57e1b825e5ca84ced01d7af774585346a19368bf7097c4a995c880403ea6f38c143f06b131ea351f210a4febeef0fcae6f8612de5ca8d148028546e474d87ee51557e12d6f254d636ee9322654fea6bac550490a346fef02fe526d1d3986e8a829d42a27dbdd642470277db47f0dd2ea7dd7c4337fb9957e0d6d8ee14c7e294f1bc549e22bf0a6c43712d6e309ba356e470a612c7d0f49c3a19a357bb81e875137a873994075f15dc56edf01cdc8bf77788b9437713f994ed6580e9cca590d22a9accae4f526133dca775f8041a9363030899)
(br 188
(pk 8 30 0x1e5b6ca47b9f77bdc452f6f9d3f516e13cd955e52cd6b99d72b8dd0c2d21cd186453fbbca207314a84c6ef2043ad115adb0243f52c8d486845b4751ad5e4123f2d8f8b574a5ca66b7b84b32c1ae9b3c3aa4edc68b68356664b987f03b79851d0f1bca94b0964f04be3637a28dfe711c65ca5967cfe352a6e94c179c54b29b019119f82aa6b50960920a845ade8788514a58465e03c1b6c8d3ae01d6f43c042588b4404936b0e666dc3b8de3501c452f7bab8b675d6936829922add7a3f9bfdcae3f008877298fa27f15cdd9f1a83db66401b3c241aef8336e1e292252c22778d41aa3cbc6ff786be1501bdd6e3212c2a9eef43ca581a01910c9dc54ef66d2657558aabf8b)
(br 165
(pk 6 23 0x33e352fbd4cacb4143e97502b1a136fadd6a83825ca62d21cd6f72ca260d44b1bb9647f443ada3ad79c3)
(br 192
(pk 8 26 0x2a643a4b9bc576f84d5368eaf8d45fa0e4bf2936851ced0cac8268d719942fa126f184b3289b5b5086aab5365c5f8e8beddc5f6f21e5f5916c9e7c3bb3e10c357d1d0d4870352f8852e6eeeb10f9f3b513108976d828258a5397615b929c5505e8e84b3770ef565f4732a265925c876883ba18b6c83ea6426b477907d415ca653b5166ee4a744d6e59426a0e8e9bc26c8681513790f964ed35bfa2f084b7ba4f88be1dceb9643be35cde65749b8bedaab5f81e2207)
(pk 8 23 0x350b5f83573b69da5fc7425b7cca3a6ab2d28a5c1a32c796979e60710d9752c19f732d6a1aef33f7a10e5a1b8702c0e9781adb5b2ef2d860aab6ba686871af9de1abdd8cb45f8eaad7eae438b0bd99af8cb5fa988e16f516efa2ced32d4b798b347c6630395d1d5f9dcf767d6cdfbf37f1318476f0d429cfe8b27aacb41212c5351f1db57f1a00835e6f75ccca5745a3ae28d930a51c5f86b7d2f5cdc5de8d3bd5c06a2db2cb74c774be30355aef7501b268e80d45b2d277ed103e073dd1acb069ee53e6ab432dc3c87cb98c4b1bf880f1bf41f1aac0732a1a5b7d51a57435a0961906df83297471ad6e1ee2bf3b843a3bc370e97594c070ee1795c16b7e8a53c358786a32396d8d426c68e8d4bf932fd1b163f28386a8e91)))))
(br 216
(pk 8 29 0x2229433e3e775dd098661eaf3df1d6d17c44873b5132bc53009caa7b279c9822af32a4ceed944e48f51ae109235b4abbb1abd0984f3329b61f57b194bcfb7d1cd3b440d55ebbe12cbeb9c9da3ccebc9426431330ec8530ebe3dbb3cf30ebb3d1d36df2da9e59217baac4b01ac911359cb3c0f7b8f4650f57ba652c47c642b70096cfc76d84d8e9b37ff4491dd7c84eba4d6eab039b81ac387e058c398351e70367edb1c4710ec356af06be6228341fdbc31167c92790dbc9307806c99919fbe430390d5e7f84b2960678d618eed92ee595782d136f98207a1e068c93c2580f257e1a8d)
(br 200
(pk 7 25 0xc2bfa765a1d07df04dc653436c87832ec71dc65351b5b4dd0c0d1aa0a1fb0e036262960d57fde873e0a028030682c7f9ba8290156d392ff3af26f770dc230d6944d1fe6935194d13921dde6dda0ff4ba6de0af43f2276ff406e77d3ff5535781b8d1a59)
(br 161
(pk 6 18 0x4e6780d6959e22a4c4cbb94b6619ba433fcf30384e97f525dda13d797c5ec92c8c8ff49918694b63)
(br 169
(pk 1 0 0x49)
(br 155
(pk 9 29 0xbe2719f0c5b11c44085feafb4abe11e2bb875d7cc8d4230f06ad115f9432d7fb8e9d6e8747fa4dd31911f042981a9d72fc989a6ced0cc262ff717ba687b88c8af534ddb4e989c111ab949038b66403c3426ec387e4265f19b259e22512932a4edb655ebf5e927eee2b8fd0745777710f5fef494b8c31a8f4930bb97cdd2635322fa96c387f8dd962b3617d5c52d3c0e3c99b72d9258eab67b4b75e1a71f7029e2038d4e4ca02e9abcdd871d7866b00eed0fdef2e1d4dda71ca3e30f2cb54c0a4de6274b936d65211d2e043e27293b59e34ecf8674dee521f0d44ea9db449948ff01dbe1fabfc29d0f74c65e992653734c1a8ca6cd60d49ca5a1301c273d4bc342743de91fe6549a1bdc065269ca55b4d35eab9178cf21b378e63c3b8936678fc65db0de18ff635b96753155bebf9f)
(pk 9 38 0xcfa3e9c9f04afa5fe593b4565c4e84c06cf74c9e65711c5fbe6791035225b7f11c7ebd2e2f63995c5d327bd50f44e48cf2fa131921c33d7dd310cb9da6e9a22594b19e7bc4ced6ca6eda2f888cb7dfd5b50f2105b8ba6f7cb087995f4903812c2324847a455bb3d0fcc8606a043ec3e7262fa5cf31ad78470386aaf6f1acdef3490199f5f4db64235304b7698203ab8ae23ad847329aa622f4e7c9f42614c1227617bb64b221d9e7bfd76f9da8984396c2797191ab908c3c5712c07ab3761c3f06a2f8031ab95b9089235b62f87c7e1090e9f61c5f06a5dc84a27f2935bccfa2feb3f0d6ec73455e797980a130f9ac135935b89b71c439c9ba3956a59da3c9494b1ab0e3d5b916784eaf3587ec395d56feef807dc9e09cdcc87ac9a9c3c44d94eaf376f33ee2f7f4df228997fbd40f8d59e2731fde5c0cf37475f2be5cd942c387e11cb518a9da13d5adaf312c5f9b02c6e45ebd67ca5b4e86ab7b8ab2d265717e6c0f0d067d075b472020b791910e2389633edbc5e19fd386beadf79aff1ea67b8983a7f703502279337d7c97ab3761deeea9e324c0180975bef482d2645e59713b61a33f1de6ef3cd773587e1bdc650f0963fc073794bbf)))))))))))))))),
(br 120
(br 122
(br 109
(pk 8 26 0x6fc6aaa34ea1dc471b5426efaeb4aaf09a4589f183b1d39949d1366d3f4742dd84d9223c74ba3d74e662ef2ef0a148a3d491f8b4a60e8e8997426a7c2ee8eb4a295eee512e9d48539c2f21b4a0bc56f3beb9773abfa5a575c7a8334c4d2ef7f80739f9d88e2738fdbe8b1e9d71d944b2851b9d4ba098b9ae1d22e23a17ab19743f9738cbc0b10c590a4d5351aaa9aebe79bb4bb1645c0f11c8bb9c7ae98c77d8dde2a0b8fd00a3af7ea7389cf6d1738bc935c2965c3b9b2f57ea6d1a3325cff2ff748d5d977122d45d6d4340b9d91c853aa1dd34da9a9ce920ab114d53f3a5251cf30a28ae9a5b045d0316b3a2a854d2cfa60b9d994876d31a6c3f328a5ee99abba03efbb2e732b0986be34bb7751ad703d17bb972ed0cbba5e768ed6d43486aa1e94df25115c4916be0d)
(pk 9 29 0xc2178df6958ecd30cfba6eaa73a944ee8131be43d97b956e235862cd3579d5d243797b47a0d10cecea49837ccee9e613c461cbbcf982920d9b13e3a9eb1207066037bf187609976172a778195e3c8b9f94f8ec1ae78a5519159a2b7603309595c0f1ba6dc4238f7086ebb60c0f7cee6af49a35f5cbbf92bc073741274bad7edf450dedc5352a32c554e74694d4097690abcac455b8568e2399eadc5cfe68e4494a7d7e42b54e60e3d42792e8af085687311b1e7192cf585d7e6731d70c0d9a30fe41f412ef0266e8ac129a7e90e6a3642cd2e95bb03c19a9fc2cf81ab70377456d4862381aaf2be0d39c064398a5668a90809b073b176221424273f745def6204cfd8c1d9750a45af068620d3d01bed35c7e2e90fbac4cb86269ee7037bd7c668ecbf36e5418f52e2f8fc239b9da2e2383d6d13e39e0d470cded75ba652dbe971d90a7eb5669ba03535eaa37295eec3b97b1355))
(br 101
(br 163
(pk 7 18 0x377486f84df5711dae0b114eaf5038a38c06e07473b0d855b98775e1df741bdce868261435a70fc642e6990e0ecae6bdce65334c9453674a8cd2c0e5d92611d2824a1d9d31a0bafa454901c39d550684a12c6a4985054b)
(br 192
(pk 6 28 0x23874a859f4cc128ec2453b536bb5ac3498cca2b3b6a6a1415b8203b154ec73ba0487e91261ef9136ffb430d5bdab331b623815f8240749030679a30526439e31706ca5abd0d)
(br 160
(pk 9 24 0x41708c8258906ce081a039be2aa0ef24510ee56138260bce6f86d05bb10bed026247234cfb7c5c820bf741787421cff3ae414828d2fc26b3f2ec5c8d8681af04570f5874efa105452efceb982f51385d3305bc94526b9914eed5b1e7ed95c22b7d7e63465d10fd69b01dd26ba4c74a110e396e7e10e4341c7061445cf874dbf0493aa9d647325d8556221dd6a0ecd41795ced3aecf80e2e79c845535c1b296c286a4a34f394a2b4fceb94a629c2ad0729b9f2b80ebbada177455caeb4154d41b3421e7e97727ed310a7c122695533e2e8d632ba9a034cbad0a03a397a7685da22150bae5554b3cee9198bd9b3a5fd61313ae8697750742aaa327fc3169420ec44d4fa7e51093876d66f6a49d711d4b35dbf46a6b94935d5ce2d837180d0914d5a9d2df429f9d7492e8b93f1fe61620727e4713eeb04acdbe835db1296e52b80ea6c1474a088e74908acd15348703)
(pk 9 35 0x4f8263486432199f9f81ea956a4e744cb2b9f74ed63db5e9019775e43eff312ee9650e1d2dd6f1973320d2bd8d08eedeab96d42e9c57aee34fee37a4eb95d0cc48e21c069b2721bbaa1efc5ee264c5dc9b87552096d0381645506ddd7b1d6d52afca9539cbbc675c06997a5265767c829b01c06df748ed31886193e153430d1c97aedda3a8993fbd73ceb8760f418335e3f10ac8bbef899aeea1cca93502b3497de88f7e0690e43ee9a78741fa0bc84d695be7510eb9bd240503d73bfa0901aaf13d0ec60b44d773ae9783f61d24cec4f31d4c5de872a876b216d1c474326df5710d76857acd57e0b6fccc77454ec54d06a141a39b1cea5d10e26bb539c9f8bb87e830ec9ce844f0dc6cea5a5d3c91774313aa679931774e7087033aec744ccfc971b344c72e93ec536ee81cb29a4d7a2a4561d874eaab9b58bc1007cf85e5efbb9a24da27387d0da4bda640521bbaa95f5d2f50292fd39a668bd29982ffa03a46c743c97760f43a3fa9ce99b2a2675c47219b11d5cbb594184d92e90640e3a6ec7609490fd045c50734fba21c8e74a6cff))))
(br 98
(pk 8 29 0x257a4253448e0d8b77a03a17ba2eced885deda4afd579387682cd2ae781b208ecbaeef9854dc5d573cdb5351c7a7696482df578acd320aba4f12a3a920c406db2ee61a6c159b769254b6cd01c826227ebbc147e0fe2649688528aa1171276d2e9f59a3d28abdbe038acd135c4b8e2aecc4a9f407239d794b035be0d9057e9906b4e7426eb71214b964ed34eda4ba82b5d31437113cde2cbb0c6871706c7f8950ca5a4c3f45c680ddb41406cd23af84e7fee3)
(br 185
(br 169
(pk 6 22 0x3d64e75187ecd048bb9081e50eedb667cff215aeec3fcac9e9212db4ba79b3e174d8add354a5d7489ce82ee8f692a967537ced55)
(br 80
(pk 6 21 0x639be134c055e8b6f9da68a269d4193c37066d94a97a26b73b4eb93d0887350a039745d0d35c1b)
(br 73
(pk 8 30 0x77467ccfa7e4ddd09cfdd37492ecec0715fdd6b668b84326cd4560950eb69d20b9db35ca039ac823fc6f365df4c038af7c658081e37176fae6776bdca0ba08672e1da9f3a48bc2f6d73930497fb94d62b2e964eb873a5ddd3bad763927e93cd040704f2fbe4a0bfd8f753c57a132775cf5e9cf3b0d9ed01976c5d64f638c836e58b1576d5c414dbd5ca3b2b995cf279741b1d2252ba4c6f7755)
(pk 9 33 0x21ac45d06ae5929785ed66bac82108bf742b8b849da28f0a2b3e24c5e7e68a1401dc355534bbb73ad7381c278bc582e62f6b3e8b01cd72964526eddd6eea9a68afa854183417215190585be579711d4475add1cd120b3edf7b59ae541e38066baf025dd0347e1da4a1b22de62e74261b6eb0fd1cc2eb669640f12d3474a799fb75b47f82e9f35c43c26e5df11d23b497ba41025b617588e9e0d95c07321139b3b2738e941278c887053166a874ebbba18ddba51350e2ddd92e05130fe73491156e9f00818d35b7694d27cecee9b88a4fb3e41278bbb3e064c01b1038b8599721dd939f892f9a037942ee2e75d7ea6d0d2961f8bb8ed372e5dba4d11feba10e6c6e2e41474baa366b949e1f94b434775516d3b73d249ceaa86c5d8bada3fc54e4c8a61dc67e857e8ad4d33f3a9f4a2018530fdd7299682cd16f0d18028457249e7757489987ee86c0303804c9295))))
(br 192
(pk 8 33 0x43403dd414a2c74ea15a74bd06cd4fa9abe2f8269b29a8e576968621cf82576e533539cea4f498c42bb0b7d39c57864375c9e8e5f71490a5154740f49ee8bbbd2eeaeca2931501ba44f939c556e854268eaf5734fa927a7ba07c4c14b6c876e640217d95d39a2e418be411d91c898ba1278257624c5f4b00c372d545f0cae92fa83a3a3223cd9d7658ec5d5542a1a926977652ceec32bb88258ee58b2182ebe070f3bb75904ca60e8e9d74d8eba711e18bb953ae152462ae5bd3486eee39dd3a848ea631677788b857175d90452a2d3e939d9ae994b199e6072acc89f2b9d20398ba676aff223bba038043b9b5f0d94d29a9f04bcbba82b1cf326a74a6bae68a0c0742e3)
(br 189
(pk 6 20 0x12ee93c5c7fadaf30fc763592ae99a9905ce8afd278252e332cc36548682611d9140cae8b6258d8e5f)
(pk 9 27 0x2ee778d88abbb107f3675c7675175fa6b80d3ad34d14340786c06c97113a29aa4d777149bb5b4a59ae3b06d9ae55fa8e5aa748e0b27b89d74943aa6928ff00d3cfacec9d171fe0364ca3e27512cfc4e7316681e52dfd44ceba1abf5c47fa1de798727f46925d4149e4728d8ba47741a2b03c9787eedb252e9dd6e92eca4bf10b9d47fa7c61068ba2e0d8ff3294b1d87ee35510d85e773dd7dd79bc8c9d75554d57adc9f891ae9252d26eeaaa75dc5367980d9325195d9893cae04abbb340f3ae926bae735a5caa387e6325e5dd13933ae7693cb2df45bba07a4988630c06321774701a73b36ec755a9a6979daf2b70344d1903cc53e2e3a85d74317759f57aa779d7d289542b940bb1f26b278c836155d10e25ba534c48352f6d087893106a5de901b7d5e75c3f4595d8d5546c3a12aaac49fe57a084e7177918bba01a18ba2675cba9b0350d0950ad73bad6599ae5cf29dbe82e64474f2a0babb1a35d24e3587ee980373e2761b643dd382329582fe64109ce4e2e8bba8f3b66bfa45d4f2dbba9f5882a5d06ef516412ba34576634f7c12956303638172a64c4f909)))))))
(br 156
(br 112
(br 122
(pk 8 30 0x2e352e309dab8713b4b9c15f4ebc1ae8760625e4e1e203abd43a4d5dfc469db2cba47874548a513ae6eed389c7fdfa650ae34cbaa343c56cd41e1229d8ff3af0de73a85cebd3aefe5722bce87e1ff8ed373fe8dc71da9f00b4bbfe8d3b5f50d8e0263b63ab90bf93ef3ad0ae1450ef6aad6a5685150cce0a1e42617f28f791af6a5c331b9fc0d637fc46d7ead4c2840821d8d65a2c0988db371dfd0a023fa89d7558aa5c0d633756aa39d)
(br 101
(pk 8 26 0x15516e3af5cf1db4e5a3754d0f57432b0dcae6364ebd703326a94c838b564a588b7395e9d9f426f4a4e9dd7f238ec1f57382fbe9940daab46344a757fd46ddfe425d5ce5cf3f2e73b1fd1c2688eb53e2715fed6f954a1ced52c0d08aae07c279bbb6c136aa4f895ff5ce03b1af476eb8c31a5b9d12ad4823701dff139640d635113c4a543b289e60d01b3a7fab235e686ab5a9ddaf55426ffd8c5cef69049a50e8e19ab81a612a03c28869982c0d01cb4e092b9ecfbda651da34c13f93deaaf1b80d73eac97e331c8385ff99)
(pk 9 28 0x4f1bae544d5d240d12ba9ff2a4980e9252ef4d11d51ddd4680a1a5c12c99e742a732153e252eb1ffe9724f181b1b91b2388ab3195704f47dd21c6db248aa4cbdffa7e8d51974ac321bdb2ea7e2b4231dff214fd3ae9743711ff7579d547feaa548e926ea34fdfc55619d8ffb1e5ea33f8aa768a5273af4c734d3e474fc4a3b46da89f55c6546be80e87bcc20ffebcffd595f1a01a88e9ce68797723d98cb89beeb84936f836ae8050eed4dfa94a2ab7f774af7772c4f89f25554a9ff0edfdcf54c54a252ddd03564999da7fcee196a3fa7825424481aadc48adf77408aa8edfe5cc261308ccea972798795cf7f15288fe7f987bfc572366ea0a035d3da1dc90a37fb31fd749f81bcd5e52c7582e12cc08ff2e3f8ed2e51b525e184d2a5600d22f3cb298bd00a71f5129e348da987f9644a453aee2b68a5ffc9f43ab39e6e7b44e86251b94b713aeed3da7f1161f07235042530c3573d40d9715d2e3746a4fba0351aa0e22f29616253a675e4c93ee90dda1839aab96413a3f2977bd01a5ac696487d58ffff49bcd0ddd01b2e573bb632d844726a191b7d4cdff49bf96a879588f050ad444264474379c2e3ad)))
(br 109
(pk 8 28 0x14c7606f16930db9e7fedc528dc3e9178ff273a9be5135b13f1a5bb1ce9768e2393e9207b2cacb75d2d0574d252bc0dd4e5c83dd2888b14c0cffa9a4f8417fe651544c0d8c4e20a4d039aa57a44eaf155a4714cb722ffe40a74be4035d174ff0c1a696afd23afa76ad58fdc1d81975a25b5356e2a4513e1b4213cea344a13f752e0d1fff73dd1cfeab229cfb785085fdeeffb0bbfdd29744e96bfdced6029aa70d8406bd00edc85d60d1b894c88d1fa46aff3b5cf4cce98350c8d7f7789c6e413bb8c5403b51fdad6e21c69912f07)
(br 106
(pk 8 27 0x1456acc1a377fee2df1296ced2f3fe25a683661da2a312f12aed1ab3095b134335cd56af574bbba77708846e86660ad93c257eb4ed6048ae1b79bad0ff2053475bef37593e8cffa7ca23fd0f03855ed019d730e9ce1551db0a81d0fef05300fbcaceea1efe0539790f06db829f0710a1252d7357a4c9f50eab3761376c977fa5efaef777825dd4d3ae4e755b3eae658a670751018b61e069de5484c43fd2bdd7774d1bb3bacb0365c03c60356e26ffc159ffba7fe1ea9b7cb487ace5dde6b01a0643f19855c4e7027bb1a762d0b5266b6e82c46cd13b7fcef0680dc29746d57dc6b7fd7ea0a06a1e6ea9a1fefeb71f)
(br 123
(pk 6 20 0x10f0a58a6f6a0d8d0d7d06a3a60e9faa60a6ae0a70aeaa5ffd3f79cc11e99f424f2b904b73b02f1bd452dac0356c298ecedb83b353a25)
(br 103
(br 140
(pk 5 23 0x8e4dee89584a2d3b9e2aaf414e3543829c31394b65a5c0d77b1e39d5caa37115)
(pk 9 31 0x63bcd52a1e47611127aa7c8f9f05e0b214aca5b0e7693eab0342b898f547323ad1c124fa4a4edc25869055adfa5b7bdff27e4f82f193050e393d68a25abacc9ed026473a2124990711fce28bf813dd11fd4eb23f92dc41e1e192d79cb9e7d090f777bc475eb5876bb7fd3e1e9d12b27b08a621e6e8a6ff93d0a4346468938673d683414d0895d447167cfc7774d63e17ac2b714d0d2387d271dc4eaf33700dcfa5c0f54a7f20894cfc9951cf7781ac626945278e1346479e1837fe2531c7c32d6e32f7296669cc3dd71b72bfbbcef9d33e46a3d5812ff90a0aab4e945849e2996e3f8a6ab41447432f1f5c5328ad4d3434bba7484fff3d553b5d47f196dceecb95125a6499db1add7eb9e4da642ad73ad2968d35c4a06ffcfb8d914cff958bcee99fab7fca87b3a2d8615c225e9d13f99aec293775edef33ea22d16c37a56ee369d77894c9dd16dd99f6bb0b1cb8347f112471fe35d2a4d87ba45279586c08f1a03526979fc9a64b2c2cb10e7a72353ef3a1ef37177443cc9b8ac53034a29908ad1f50db509e8c5777484566b9acb234e0d2bbce933ab093cd7358adeaee8a63b3b4d3912e791429bfad05324d6a35ed496112bcddd15f799f2a4681a3ee54e7))
(br 91
(pk 5 22 0x156b50629a8cea7f10290afaf2eff3d74ebcc4aee8aa9af7728acd1)
(br 196
(pk 6 26 0xa5b1ac5e3b35d7651612afa51ba1806824cffdc6cfef39539d14dbeee97395894269ff9414e9a868e0e57eef315)
(br 101
(br 118
(pk 7 24 0x106299da3b79e7fd05267fd69ff5ddbe8d067733ac12f30b0251aff6e3db6eae4691b73958075100db9cc884ffc1cb55b96f653c38eea5e66d4fd73d6b6e42ffa9a5cfca856893bdfe2816dc43b737128ff7fdd6852109a569f0ae123ff0721a893e134c84a0d53587699244bffe256f81c42ff0d)
(pk 9 28 0xffaf547e6155941a776e73ba77675c11ff87263cffd6d3bb0cec14dc055990de7cdab43b5eb951c296331d9da0b4cde7550dde8d5c575e8dc7fb80a5179a3b9af823b1fe9f9d5133b5cf35c8657ad0690c73a153a64ff8dc76f3555241675d3ac6168cc8b5e318ccc905cd6a50ae07df1e4d75f5662dc1ab4cbe6a1cd7491d8dca5a4c4e836bfba321b66a63df2bddd57cf9dd5b4b7f3208dc7fb7c06ffcafed0073bb2f3bb738c86d9ab95534ebdacf8e9436456699f6099fb9ded2964361ca5f74b6b4433131fe15709e73a0d19ff314b5ce7505afb0ceef3d9abdb8c867b73eae29c2efcc9d43eeafa1b2cd1451b9c9e777dadf1955c24ff9ff06f595f06774eedb8cafa512dc657d418ff4721e695d738b72ba0c662b8a76687e9775ce41af2787fef99feb8d2265a27ee734c8e61aaa7ee50a67fd0d533201d5c47705be5bfb40daa55f573a0e350857477fca28d614ebf8ca2dfba97b351cac2af697a6456e501b133351dff3fbc12ee4a27d0a3be0ef7))
(pk 7 19 0x29bfeb4ff96672bc8a69ccb7ba6e2d9f98e14e5d551dd5a76024534271a1ba363485cf3756ec22b43a971bb1c4be3a4a4d96e7f7566755a8e555dd28ffe5475c475a4a234768ec6ffda51ff091ffa7)))))))))
(br 174
(br 96
(br 117
(pk 7 25 0xc14b85c1f5f2a789ae6f5437fc89ba6db349e037083f2dcbbd49eaf6fc3c4f75e303f06acc6eaf0cc362fa5d0f66bf936178d1fc814bf8301b1679c03b65f3a4fe6f8c1bf1ba9b8486298be9e034360417037c826faa5ea0ecfa3455733058de72e60d0defc87c1fbcb627dffbf5bef3945d68785c17ef2c89a4741406e1278fe0487)
(pk 9 32 0x5fa091ffba7942748a6f9c2049593cae498d007f727af9678c0575e710808ade7469d24743576e0eeb85487006879ffee8875345ce946f117e8c5d09a2f6ccff79dfc6cbfb51d6b6475fa7f2d7bcaef70314c5f4117ca6a6e77406f9419ef25c6c09cf812e900f4a037ad0d03d3642776fcc3738ac6e4779c9e878878b05c06afbbaa9de584ff813ff1d3ffc6d1a0083417f746a8dc6d6a6edd91c85c1c82373dc8e4566a35478dde21d8812bf5074350ea496a0d7e8ac4f422dfe06a11457d2443817288a5b42c24f199ffb517fbcae9f0adeee3f2bc572e1f16d3f8249f67c7f510fc0d5f0df896d27d68ade437c6422185e0443761b9693e4c5e8602bb41d49a5e034fec1795e94b7115ffc456e976b6bfe6e843de8a26e867f01a4d4bed8be5167c84ed374fedf49a1c68b5023fe304a19879456f2574687e06c585dc5dfdb9f57b2c071593cdd2bb7d0c6e7fbf1fc774090e166914a22b67d6c375a3741ad354bc3f9713640a25c073745f7f8877bbb9e8e1b))
(br 90
(br 122
(pk 7 29 0x139cdd3825143c0f3179c7f974746a4378d8355f1e9a28303515e151b11b47541ddd43ffe09b2fc1d4d00d6a9779c8a0fcaca33f3ae556ec237080c6a5f774ebbce975dc58fe97c64b8a69206b0ef2ef)
(br 185
(pk 7 31 0x1856aadd29a260bac9eefb69fd7379974e949bfea0e2b3fec40686d5ee2eeb7ceba19ac5abb3083d130fa0c9f7283f6c4381b358fc05e4d69652cca979773afc1d4d06aba23a1b0e90e81e665cb6a08979b573cc6b23a350343fff4691dde7fcc8feb442df0d9762ee3f4bf3f55)
(pk 9 25 0x1346406b2d0de7798657d1315905c1c539fa2c14c561f8577eae7ff8415fb67fddf0ea5c26fbccbfee9175ba3cc1a84150697c0c3521a73279a206ad5cacd5fa0a65f375e707e54095f79cabd4a5bca1acddfff44cc9ff0c9de87ffb29b88ac8e4389ce1a85303443aee3febed6036838eeb580c7ac3bbc3eba7fd0d3597c5f32eb893deae43c0d79b7caeeea36ec59ae8c9a316970d6c21ab0e5715bcf1139eaaee9ba2fffd1a5564d130dde8eeaf884555e5561e8d2ad85e757b7fbc4e77075dbf955860fe839778c1fc4cc8543359bba2b10e7f971dd977fd551533245792ea5c1a273a7c14af05ca14e6d1ce54b93e5d834870d8baf6bfe476310e06554badd087066b577cfc2980dff8ede0e6ebba04c5d0361b65544e79787479d6d7de9296df14d4092688de7c03ed9fed4d100fe0f13717758c5dc665cb605e1210cc9e9f1592eeb9beae4bc32da07bfe273bae69aaee865743a1fd546a3cd9f0690b839cfc6eea195cebc9ad0c2beb6b4a5d14c6b8b0fc4381a1ceeff213839a235633ffde9749b1)))
(br 84
(br 117
(pk 8 27 0xd26fbd26cb06b8c1b3beaa4dbbd7c8d7481986bdeb606b187ac14e68b0a6aa83d14e34efcd16c5fcafd0331aa83a12f40887368d0d829be8f4a07e5fbd9709a5a8366b43c9e9f273bca9a6fbd41b7790e7acd80714d5537035ef1b81a87a2d552f47eb60df9c46887494dad9d30c1ae683f6b59bd41b0a6aa81b7e9fdd83ccf85eac0510280fef33f36bf44eb89cfdfe3f134b51ffbc6a43c0e10e034fe87e7de46620a4da0e0d61d2aadd08779d080d57b7d0d8d6a1b24af84380f17554dc6bb300dd6af61cd1ac6874b517432fa1e6b794f807aaabb9a514ce985d0f043c9ef8c1c61bd794b16c5e19271a6f853435f17c7ad7d283f2fc870dc046a14caf4e72678caf06cbad)
(br 121
(pk 7 16 0x1d62f966b46e8a72efe3fc596b8497172fe35e48b2d5fd1a21d882f05ee97dcf43abf25d6b950527b349f790b9509a60e69b9429fb93f22bca0ca21f5f5854d0a63f0d85cdd414e9210cd1a0943dd293de77931153d)
(br 116
(pk 7 23 0x16d5b4166573f3ea9887bb7740f16a73bc92e357784ff179cbcbd0d62c9b01f2fbf0b65f0d66e0ec687fee80e6e2d2f8a95d2f2738be4d4686af24f8b6ab845a3727bc86ab657349a984aba579c555f93e2b922d93029bbdd3f354af4a355e0d134a298dd26e796e3)
(br 125
(pk 1 0 0xb3)
(br 98
(pk 2 1 0x11617)
(br 180
(pk 6 23 0xb68fcc52f69692653ae03155de15f757e373dd09dd8d3a6038b4b9efc1ceeba403c62241a0a7eee4f)
(br 94
(pk 4 11 0x4371775c1d6aef00d7d6d1a77835564f)
(br 78
(pk 1 0 0x3)
(br 135
(pk 7 21 0xcfc9939c5d5ee237139e5c172781af76530725cb6fd09aeb96d860361a5cd7eaf5d359abd5c8637315f90a7c5aa589f2daaebd74c037a5b660e4f3ba6f24288bacd2606e31fcb47fbf318d05b7bae9983c914a62fe4f05ed50f6586f2ec606c58d555)
(pk 9 31 0x3f8ff3f01acc0bc9a2ee981fbfe305d7c4fdfc858cbf1a51188342e7dd79b35be75dd3579c179d8d07ee3fcb984c6e72881a8904e7f73aea6b5509b3300f0e2949f27826fbf78dd459966eaa9444fc9ce139c1fdd139f7c5cbdaa86f8ddeaf7f15d7cb6afccbf75796cb89ffb8b6cfd66f5d552539778e84d13ebca85757b1b88ddfcc64567dd3210127a7f161357c9ce3a065f96af51b0d3dc158b21b528a7eefc3821ad4aeda078dd0751d5fa0539b9553a1e2a5cec49f4343f2795cc1f38041a0d126a19d767dfdca02879a6423447e134aba579c268ffee02b3153ae1fba645212b3bca53071453e3fa781b24e20305cd1775feda5b65d1684c9b86a4a0ae54693f2251abeb9566c3ba53ae8787e9ce52d06f38093f59bda0941bcee50fcadde43ee7baf9d328a0a4f79c051aaadfa294f301bda6e93c334f81b846a3f8629ce07a4d40a84c9f4fdd287ee2cf8c72d1d1727f8c0d038be8fcf43f9ba2b16d9ad58cbe0fe34a243fbc6a06db))))))))))
(br 78
(pk 9 24 0xb8a83606f09eb8f5873be1e38818a601ac206040bde78740685de727982e202eea36ac0bc3d250eb83bba14c04ff8ed1706a36fc02436beee939ca22a776edc1d5543c2e6e21eba154a252d87bd7ee5011ba2dc1ddd46959c429bbb2e0a8f49ceba68b08dc970b97d0c0a60703c04aaaa8d7f707383f2a1ed6150bb349f75b948a4f159ebb0b0e06b83a1edd0122a29dabc80d017748b2b3ae03b19857cae7765cc3c3c6e6b5cee0fee10ecd2fc362aef555870b9841a06eacf5c7a71e94ef2b27bc825c1d0f4201beebae5cbe03aaaef630bb83a1e068fc5d0299b829848ab83a1e177f1f01a0fc5c7f8d01a43c542a14c0dbf7a8fd8d367786f3e37f3f5513ecfaf8ef5dffcbb3be190157eb093e0dde906cd8e8171f8e711b10d99def6c69f47a50038a68357f7a2dd606d3d36e0e87aaa6e0ffc99a0df9c7fc1adf6379d66370b810dcbf2e6e99)
(pk 8 33 0x2e7f02539d7e9dd26958130d441c33155f9a2835d06d6b79c7fc23fa7897635605cbd2aeb4157576c20d6d555ffbc854c4d69779ed9eeb6bb27f943e1757e35611b93eb50d84e70d9ad0987358a6217fcc8552e0d9ac152d06d3f05efd2e3509eb5ad9afe3d0adb06a3e150dd689aff993fe2990e176ec8a5147526f24f4143fdfffd87210f8c81c0d5dd4751313e0f67ceb994ae5b568b8ddc4938d27bc85b196fc5dd329a90ee28d03d0d14a37236d6f5ca14defc1c5a10e9ebf421c66eb41914e0feee521197961c0b99b6f38f4f714c1bc63f8540365b98bd6dfc9f473228f5dd3703f0b3ee0e7075106efe4104c1a9070f820ebf86c872104b8393ed6334871733588532ebdd7c0d8ed0d4173b4a90aa775b0829a256acd05fca0ccaccc5ee0d)))))
(br 112
(pk 0 0 0x0)
(br 90
(br 122
(pk 4 11 0xc376cd57a1a4fb19da4730f751a8b)
(br 116
(pk 7 21 0xa69fdd71dd9f8a646ffcbee7aaa5d8a582d6ecd1554a9705e29894ed4263d06b9ef04bea0525d774755514cd12ec2f2177f809aaa5cbf739176e923f10e899551764d06addc52e5f869ff129d57eb73f8ade0a26b512f762989712dd8262fad0cd5497c34bb55539e6d7e8aa8b9e18344e57bba42ae8d634ba2eeca369d2d43a299d49e6e88747)
(pk 9 36 0xbb5771b43aee95ea593e8d73c8227397d2e2a776df66a1e03b3e1ff06b34076bad24fc88efec3a2cbe6506e0e2987489a6416034e68b0352e2ceecd6417fc54eb6c329f1a74d0cbb4fe4387767d6b5d16a2ad6a969d06a5d0eb95ff775067f4598db877994681a779da77d5575dd1762d3ea5eecd70ca391b00d5a14cbe9d01bff0cc59040b27391eaa5d5b8fc06955f67daeeb1f87ebbfd0e90a269d5ce4f9d25dcdd05e972280c5f1ad754b5993d6c17dac8ab32ee0bc2d0a4f9763681a4286a4d88c5da21c32335b865d41f9d51cf4073b3ea5d55c1c0710e0bc0d79905dd0ce30a5dd8c929776e3581b0d0cafc74195f03526a68531771f939de6e7b8bba037fe192545aaa5da94094cffd66e9b7dcf6367cca5757bcd36e2ee8d6beb517c534598ddeba5dcb8bebb41053aa8aa8550697d7e91ccbca5ddfe9f9747e2ebb4af2095dc4e93b4bb9779df88eea26de44eee836de5e2e81a6b90a5c82ee97c3359bc93c439da2daff909da4f9d2a956a35e6e20a6beaa905ddb6752eedc7c252b)))
(br 96
(br 116
(pk 6 20 0x9789bbab4eaef598ade71da6af7778231e5dda2d01d694ed43a5dd8effbbef4fff3c2d972fe7cff95e1a9316bbaff83406bff2f16aed7b245df796b7cfe5f8d)
(br 106
(pk 7 25 0x3ddc1c5c4e5afe9d72bbbb768b0cd2536bb152ee3454d4ae21c85da6e8ddff9e8178c269d72bb190afd979d47765e2982bbb4bcb536a6cb8032685dd25d90f11b069d53e01bba9715a965d81b1a0a675630201c34be1f)
(br 100
(pk 4 10 0x1ff87b3ec68d2362dd697775def7)
(br 122
(pk 5 20 0x6effbc81a2edf058ac179d2e9a3ac43723a49d32652cbba352e97a1a5a5f)
(br 169
(pk 4 6 0x1699bb0a68688fde8b)
(br 176
(pk 6 17 0x4bd8e036fa4c422eee86e92eb867839cfff9a741995c57e1bb83b2d256bff0d0cabea58eb81cef9b017eea1ee9abcdca5a1a4f90e5c438ab131c7c748a6bb)
(pk 9 37 0x5d3601a9f3a853414e90daf5470be6e21d688e5b330df8386eed11ed4170346fff2748f0d176b416152251c86051d376ec074199bff4fa4988e066e57fb49e1bef8b97617e0e05e5f0f1680ebe05cdd6c0d54d330585386f8d39afd2603a1bfe76ba4857fced869248e5f435da1aff90e01c02b7d4c6cf97c0d7a85343417bb8b32458e9175b4439d53a1bffc2986f067ae508fd7e4238875d8b8497917375a54756a5dc17a5e42a153429bbc098b4245acd0a77649ffc93e0e86b09943cc6071ebf84d276ecacbf5d8dd16ffa9611c5d769b414ea14d0d0535fe23a5614fa14d66b990ddf5793d0f2cdfdd32196b085373d9a4f70743cfeb9ba75321f8cdca5bca2d76ae03576ff9262e3e00351eec2137748b94b01cd3d780d868b55d06e0e654d72b1b8cb9ff45973175aa1a669b8e95f10ec5dd185ff5f0c44337efee8c4ebad57e3d038c6732d24cd8b61e2e1d44386d1357e9b6960786eb456832ee5b8eb7c162ec394b45ad73e2d1d64a2d4d41b951d4716d5b2e3fe6f0d3bcb35b3bbde2a7669bbaa1d10ec396d1c5d1d494365e197e4be4fb95ea89a7ea6ced37495fa2d0d749de9714c920dc7)))))))
(br 176
(pk 0 0 0x0)
(br 192
(pk 7 21 0x8e774ee81972d73c4e7aa80c6414dae23f9867bc0945ffc1d2a6a094d362688f4d02855a8b89b02be632d8535fc72aa5daab6d268b01bfef32fbdc2edd27345a5d7ae9b5983a150527c56af01ec7dd25d5de6aab96eddeab2fb1)
(br 204
(pk 6 22 0x3f5a0df3d2e4237486aa0d27deef3159fc0ff5a8dbb5745989adc42aac6ec95e0806bceedd209c952f8e315f)
(br 104
(pk 7 29 0xb8cb15bbac393e6bb96ed6d634d95c5dcfd4e93693e8326b1fdcbbe0e0697c273e385c955298e2b8e9770505ca94b0d7762b2f13bbc8fabf249a99400a9b77f9aee7983bdcc3e68edd8ac172abf443a1417a362182e25936342ddabce897713f2f4588726812ef880e52caeb52f81893efab)
(br 100
(pk 8 31 0x25ddd614ebc144d6d8cb4eae797d557f25f1c4e177794b0138e8549049d7a4a750f1e807cb035be8e77db4851a2e75cef14c172ce309c55ff95cffc58ef477fee9873b7d9faa89791e6dea57469a6cf8cd1735caf6d4b908ff15e8e2a039951d49a2caeffaee75c29df839c2abbaaaeff73c07414cf887b6ad01a8d4bc075795dff73d16a5dd93f751775b57cc8eb17154994b01c9ce574e8534bc0d45aaa66cbfb9e747614fa52d2675c3e69b35c6d05151ea5e577fc43b0e97037dd3449fadbb43dc1ceaef5b63959562b5d)
(pk 9 26 0x4e60a7871eb09eefe7fe2ddd017171a15cb82bfe8b82695da22bc15dd70700c2f873ae25614bcbc2360b270adc53caaa344a6414d0ad4ee84d21c0f01ceebae4f93665cf0a614b320d459dd9763067bc9c36774547c632fdfd75ac558ad77c985de7790e9f4a20a664548db5043bff7414e3a75c8d2b022497721dc1c856d01a9ce75c0dcd8df42bebf2b8874681a07aca6255a5dc4d3aeeff4eb83f8206cac138c977b606cb72e49253745dd39dc1c0b03a3452d2e0d5a2df38e5f8091bdee515748329cfcf25fdd16029ad3a45b55578162e2524c0d57afdf5d161b5c51d21c0c21c29a5efe0ba4b5aa5ddd46a78530533d7b50f304d10877f2df9c21fa6af6f95d360a72e2fa29810538b01b553210bf829fb8ab082e65ac2145dcff75a8a96af48dee9a5cb93cd3129598ddea59cf46a4d55128fb9493219fccf99fb69d75abd6f94b71aa8fe072aa9ce7d721c872e2da5c05be7f5ab68ca626a75c4535784a4ff74eec580dc6035dd2de780f0cadbdf1a1bbb47))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.result
