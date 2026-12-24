import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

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

private def cellTable : Nat := 0x40032e000987a9e9800351e879e0016f0008c8001e1e478cf2bc5000c43c2f01e677e00143000ca8003d1dc76ceebb50005c80024c0012cebbac761d53b2ea1de74e000a50003480082c00038e7b9d0001a39ae640005a001fb00017392e41ca71ce5b8d0002638ae2400096001ee709c1800159c06fce1b7c741bd800669bc6ece8b75000ab8002ec0014cdbb6c6e1b5372da4001b20004f0001b8007e4003e0d7b5c6c1ad362d640038cd5b55000dd800689a869cd4b4d0009834ad21b268e000c900078800714003d0cfb3d000ec33ace1a066cd0b350009b80070c00360cbb2c66195332ca1a264cd9b247499180057c00194c7b1d000c380064400392001c062989316c418c61cc6b0d000b98002a18460e000890005a302c04003060010c5f97d2febe1825ecc2af5000c780044c003ce000445d9758008540004a000225c971800841705bcb9add001038000e96c5ae002045a9692dab417459e0005a599652eeb2400120b1ac45e16180039c002fcafabc5815d80054c000da00076569598004f95855cadaad000ad8003715454caaaa4571512f2a819053e000c50003f80073c003be001ca529498001a94851ca5a8c5314529aa24002eca1a85000a4800511404fe000f90009e27a9e4000f6001b500101800079384de001fe4d935800141344ce001ec4c9312729813a4bc9da5c4f92d2829640011e0014a4a9298006b4001da000630002180009c000420022d001142429012247c91a3d0001423a8e4003e88da344911924a8c12645c93a2d000c522a8a12844e000ad000438003a11043c88a1d000c98006010c42c86a144490925684400116000ea419058005e90440e000af00055202801023fe0015d000eb800730fc3ee0005e3e8f98006a0f83de001383d8f51fa7a0fe3ce000c30007f8003c8f03bc789dd000c28002c8ec3ac769d5000b68005a0e839c749cc3c8e520e7214e38e000db000248000cc0044200216378dd8000640002c6d9b4370d91be6c0e035e00060358d5800208d434e0006e348d1800690d033c7099d000ba800598cc32e000d10002e800788c831e000fb000f28008040006061985000fb182600c42fc6297c318bd80042c000ea001250001c1725c4003a45b96c2e8b51765a0bc2cc64964328b119a584002820014e2b8ad800560ac2ae000e1000de8006c8a829c5494d0005e8006e4000aa00058288a18001c0a027c5193c2909d14a4e0aa26c57935000a680028c003384b92c26095800664003aa00066248918006809023c4991d000428003b88c22c46914250898001f40036e001eb000f98001008420e001fc2088110a4040022c3f8fc2187d10e3e4001c43d8f5000600f23c40034e0009a1d87580067c00160398e41d0710ee380881bc4c8dd000508002706c1ae000d21a86980058c00198338cc1a0658002fc002f8318c50005b8002040023c2f8bd000c60ba2e06016c308b41905980051c002682b8ad0004f80014c003c2001dc148510a62840007e000641384d8000f40044e002241284980088c0043c2388c12045800874004342188500109800050400fc2087c1103d80004c000201d87500007800028380dc1c86d00003800008340ce0020c0c83106a1803c0be000050000005a1640041015855000158000682809c1484c0b8250961204c08c27845000df0421005407c2a83d000bc8002340035c0d8340701903a0c4002d6000c6058158001cc0012809825000d580076c0008c0781d000e801a0601002c08815000b88003900801c0480c0500502e0205800c3680438801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x220000508000000000000000000000000000000, 0x59648a00000000000000000000000000000000) ∧
    ClosedState 279 (0x220000501000000000000000000000000000000, 0x59648a08000000000000000000000000000000) ∧
    ClosedState 279 (0x220010500040000000000000000000000000000, 0x59648a09000000000000000000000000000000) ∧
    ClosedState 279 (0x220080500040000000000000000000000000000, 0x59658a09000000000000000000000000000000) :=
⟨(br 139
(br 156
(br 127
(pk 9 30 0x1ce23698de83d964235fa27bb416064a6da34db0fb48cb8f0d5126d4caaa151f137f5ff45c3fdb34f6acc3375c23affd08ce791bde2788c4823319073ea557016a0fd15ad03bd2690717e8b7f8b5d3f27910a4103658251f2d230c1658d48c0d160976a996b298fde6d93d2a5bfd1f3a5fc5b3e692d593277e7e685bf5ac59072d5abbdd6a23f51e29138629101e3d79341ed562a147e6b0199cb1a5a4b7bc9a0f6ad17351bfe807f6d4d34f8b56507e7bfe2f40fedb2967da7dc26f77c250b34ed966cd4783316adb7fd928fb74ac5de17bebe79e0c6343bc5658bf41e8b1dffc56b45a0b73baacc844e8a1de901d68154d948d2987ced64b307b6cdeef8a3a54d9f9a05b5b89c746616709cb7ffe7e157c3d3ff3b3407712904fdbf919fd4fc0fef84e6f3e414c2df2577c6ac4ff99eea091fa7d9a32a6498deafa2d464fda6dbaa2964c36b660cdda0519b2cd8f8a7bf170876cb7cd1bd628d7691984160318b15172958b7d6c9)
(br 152
(pk 9 32 0xb328beb6c436bc9ad5bb62a15641636d484177a153db23c16c5dd14e90135fce292a9b74609f6e495f379b6771726cba14bb8115da71398acd5a88c65457b7fced4fce53ee9c811297618b4b9d258ad5428abb62e89dce16af8deb636ca5d8120d2452ba4db9d17d715f6677032ebfe0b58b4a2ee72884b6c9b3f07fae216d81d9b02847ff3ebf846fb667d8672446570282f491b321988e9ccb643f1dfaec592ff8de296504a6e3107ff6221fbebfe52ec7641ff4370fe7b042efd63bb9f6d0add29329356200e524f64bd08a7b11688376e95eeceeffa9dcf55aacb9759a7a1a097fdab14757d182d1f5046a75e70085e4acd2bdb7f45366f90fddcebba66d6c9b1bc0dbeaf8a8d529eb14947d7f6ff9ce529f9214fdc2865f65675a1248ff482deb57fd1b47d2a9218a459b137346b91d8802d23347962ca1da939e8f62894470a6bbe9fa540207213ef49d7655e2ebb9969c08a1754a7cd6299547ef9ae691585e9faf5ab7d3daca4b36775edc9a455688f80aee2b8326974463309ec4ec27d22bc2bfe2efc95e53f60aad3efbc33a974e692d6173403155a8371f9a7ae54f6c53b42abcb24ec8fdbc7)
(br 162
(br 87
(pk 8 31 0xeb38de66c84f4ee4a92aea9bb82e0965a14a56205309dc1c562efcd1f04509960b4501f6c520ccaf0f50ad46c8bbf437c90de3171309cebafe30b88d53710d926ed49275e115174ec0e429f193fbaaa79140dac2ea9dd81aa781c8a2b12918440a38bbc0ac480749867c4b6a19867a4953e07cf2ca10ce480c46d60479fb6057681ddcfa2b5f8116ad759e08ad515922a9a82db0459f629f02894edfc6b188cf08c1dd896c4cf7f610692358a93e2d4a8d88ed4a66f3e949bd7fd859f4fbe46cefb51ab9cdfcf2296bf29503dc97d029accb3581c16a695329f3f8479bcd)
(pk 9 26 0x4924b8e78ee0ba5eb5ed96050c50a072101ce2ee29eafa82ed6a33429362b01f1c0d64ca93a42767ef9be4b627c8e2ee17bd3d9e64c46923d26c312d216fa140ff45209f3e4e6c7d4b478ff997739e67d7e02889d74e2317aa764d0a32dec93f2df1d8ef7ec406b761753262b591529c174957e173edb34a4be59b2f5620f74bf8ffd661ea3bad0ac77270b014fe01a3c39e71bdd4e20bfa138e42c53d0d26d375046a2b5332df46a0b515338ed8a8db57e0dd5f2b711b1484e5ac7213bbefa2924eb588460e18a4ed80472ca75888b1493e91a1aefaff3c0577fc80acdac5254d29a562fe14914db767269ea09749f7c08ef84f5f83eed35ba96b4b1cf5bde4c53ce5dcb11282d9ed35f9de1409c172e9f4dd44b565be2b329e56217a366d87c16d2920349cd92be454c96a5ab3c847fa4749a64918c97a2c73fbc06a391b11c7c5ed63b6ef1fff20e03a4ca861589197a5907db35974b52aef04a7f2c0765996474e01f6d6a4972fe1f326f62db153a14ff9b27d27e99b15cd))
(br 112
(pk 9 36 0xcf10a9b1d4bb059689a2b029bd2ebca9152d24d31f4f9e4c7b10632fcc57a3fa5fe15d6ba615ce153e6cceffa77a29de6b6da3ec7533269fb390cbc2b2a5220936d96b1505ff1aa6d8f63796b9eed37aa76fb5ccb5d36d4dbebdcf6b33c88d81582f2bbd22d5589e50a0976b7cba0b11359a568bdad35b1cb3b66274b3c79a7f653294f60df40131760b35acb1cb5f5845f95cb5bdb936cc8d7a64dadc126f4aabbd1f63a9d22e3a6b2b82e7ced5392392ccf8acff69e72308c2742ef7c96acd0a2bdb6b25aca3508d0b5caf0351f70567a41102be50a8dbc88da1451afb665f613fd0564ec25ad32423e7071940d74d308a15f377a3eb722a2eed73acc16fa0e715aa7e540b383e97d80e22e742abe157caccc7b57f35c4657d92e859a94aa9de568a5ad9eed26c6558bb4b5c8478f9b)
(br 172
(pk 9 33 0x13e8d0bd04c4fb0a9ece24fcab41e86d9b658ad9e40e920ef8238ac751e0714f22660342b4219f388bf5876b3a7e74f6d758a9618b1c850a27c46eb68e79a75793fcec72c68f4acb312ff6989a3fa785367f32d57a51acddcd52907035cf232b1d49bf7ecd701c5d7719cd7cf52c842f2f584cd6a2339feac41f6285707c91f4b3be7dd5b3436259111bb4420ecd9ff927d2bcd6d51abb59b07fac0e71e70cfed627d83c35d9959f7bd8a75d1e8a39c3f53d9fd07d1b66c27d1b7cc1ffb1fd39be03aa25ff94f8a19919c4d792b165895f623073ea151ec7bd9f659e78e20eaf5a87dd9bb67a9d0ac58ea3d2749a446774952d9e2b326df08b9329f5972ccee2b4a1f818ce8fede0fa36c758b36351516724df727df58a7e8660275bee8f37e14ffbea48a9d666ecddc768473da0ab2962eb35e3892e7499)
(pk 9 26 0x1f62967bbbe8a4d6afbace105377785ea209df19ff6df85023befb0bd850aba118ed5dfb009fd47f386da9df705227d75a2814fecf06ea3c858a2baf37ec40fadd94fbc76910aa4eba60576bbd5e13e38acef11a881b2b380756e8571d616506785220108f1d453e104baa6edd22bfad8e86bb420e79b7cf5f866d26de11cad884f1a75fadf32c668d113bb9124a2fff4ed9ca0ab957ec731ecb715df055be8fa140eb3e6239ff9097b6f91994153b4efe9dadb3323648ac3afd157f1caf7cc473e511bd6cad73ad09d6d723194e525e4dafff273ac0bd9a34160a7f3a9158a5d4543ff957cba75a9c062acf328f5877ceb0a87ce702a9c8c15a28b8ea17ed3abb5842b4c57b905e39f525f642657c9cbd3ca4ba75150551575e57ef8bded7b265bd137ebe57fb4a0d302e29e760b3b423bae4f3e2e948a7a822aa9ebc56927e157c86744d7a63d2bf0fbb40bd7c651b1da67bced071cfd997db119c74d9))))))
(br 161
(br 127
(br 165
(pk 6 15 0x433f9158f6117d8b67cb6570dc0c649b67a7e74957de4826ba046423d930e26ad74aed1f53)
(br 177
(pk 7 25 0x7e1572aa78ac04c43165bc96f62bed8f66bfe7fdbd147a251ecc59ade4ab764ead8894ab83c771b2321594bd36c9ac21f969c58453d8a8da04b618867b494fe765e90b4b1fe35bc23eb01f270314f154313b769a9513111a4103ec1b1b68d40f9375c7d6608dda483ae327f32a368fbc996ce2ebfffd)
(pk 9 31 0x48bff9ec537a4b7b56c237b1e05228642da3d849b13bc4cbdb9d46c59d3e4a8d7db7409924963c0f9d82b2ce0cc95c924e2d868d8b5fe49c219f136fec325ca07d6d6b0a36054a8d071be4b351b9268151028fd8f2547c9b2d9471bc9759a553e01dda4b24b6114283e4b9917d1aa3e99d7ac790481da919ae021384fb6019bdafff4aa189efe5e82203d77fc6502c227fb69a2e1af1b6a6aa9e3c676c9045a06bd3b7c50784e8b9209bc7fc6c51e3237836ba9ab95aa9542a2d4c1260be53e4dbedfc537f76838647ea3d165a608de0900e59da17778ae26e7d0c7fdb7d93c8d038468b03ad6da0507bbd0dc408bb434316ade27f40bc982e523789d840c5bae9465a0f5992a043effa18de6103a6b64304f8f11a7c0f9906c503f0216dba8f63b8562bfeb47f1287e9bc42359a0f8b254013cd319d965329cfaba749fa3c9f2bbbd8f69128e8faf635321fa513c8b6eadd7ebf417c1bc1a9b2d3e324b9473c5da0a710494e543e4e76ffc537fe904ce5c519eaf9c4b64e957fc443f6db2c0a53073889f0a08ad2f4fffc83222ffa7cbd4e83222b426edbe42f408deec718d3ae165)))
(br 143
(br 177
(pk 7 24 0xea47c6adcf529c8fb98118ec294f5f5b16d7e51e7e7f26b7a966cdb31d762da5585c9263a83d6e7f2953b36956777bd1fd6d5f95d4d0dab6d8bf0a29ed75780fc2a96d734f0c41ed72abcc89455deeb20fb353a4a3d8afe9f088da78d89a33c8c7a721fd1e154905c56cd71)
(pk 9 30 0x24c50d465f747d351ed51e127f8478d41bacd96cf768db36076e8074d48525a64070d4ecf62b554f6c774fb99e0ddba04db66d6a83daa5a9fc204a528fef2bf296b0ef6c52b5dea3ebcfa9d39add4502af53ac42f22b7402cb493b9cb6c0ee203432dea6da48aa3f75409fe7122a1a8f2b012db060143cd36d9b10f6c95020915f57f2185c6f1ea9daa0903b36053714f7fca71757e11ecac19f696e088ae639da827eac82269cd8a096a88903b639d984545c9d4e52a26b5991857729e0d9a7a0414781ead673b72dc27a75f3aadc22e27585077062bead53889a2aa056a2d41feb1b80f83b94fe7f92b20be99747a55f2ec0de2a8a79cd5f45ca4c9ad6a0d0ac83ba19398b3ae5779bd46dd677a1ed39fea677f0566b551e2569d4d478bef9b358f0aa156618ac48afb174913aef3550a331776463939a4badc106065de75664291855f347cb17245490f8efe4d0780e736b128c914ac0f87a1bae56aa811d95a9d27aad5b))
(br 119
(pk 9 31 0x6b80cbe8157cfe617780ca5964ba2e4a5f3596ad8b66776985e2afa34770649a63bad7cb5d5e64edb22db886b2d9966cb4a42fbcb54aea3c67db004645f12bd50d6da7c67597c80a5f5b51f1f05786528b8249ac56414284d3501da93e09af7c9cc72b4afb22d97d4793cdb2b2bd1a9d17ddeeb4f9b6d77c8befe8fd88644f1cd2c5e4a825aaaf3c936ef3880494b74aabc9ea64fad35ec96e955953615b35a3e2bb32993a0f34278fedb7699614ab5437b6d5d9a0313e7c874c8bc509eb34a1fad08dd57b431192945be4955e46edb2ce3478b34341a55de17d6fd54ce4d65ab7f4074b050143e7237a2ceaae7fad4971585e4367ce64d8111bcbe874c87da028be091f936673ead6ca49d568b62ff78b70637d0453ed26d1b8d27f362d76f35f201ed96824c754d1b1bebcef710af775ca498be0636e3f59065bd88446aa08eafe56c542969fe4d0bd6a7247b31d7d2bd026f236e64f65)
(br 191
(br 63
(pk 7 18 0x1b619a3c47f40acd92eb67d51c5294fbd647c075b921cb2c9e170cfc907a8f6dd795e4ffa4babf497cbb54ca3cca820f96e7cea8ff796a4a5b1975a4809b6b76515f998d0ca1f46c3c83757789e5b03e4653fb46c9f33fd038c86f6be58cafafb4ea996718f236592e32904074a5f)
(pk 9 28 0x3797d4140b6cfea65d1342f33c672bb87ccabddacdb1ed3da82c51fb823dcb7a2c6707b3a9bd47a55db9b76a01a8f57c9a2b66c94ec474b0ec8ec83fcf5ac7c16ddd64120533240c96d5fb719d47a362b253b591bdfd142fabf0cc92298ea98ad2ad85655e8f85e3788d47cf96e5b0107f0657c122a8febd8b6e3fae8befb590bd478de23278868b1f8b726edf52e9b62eadbb3b6c8811fb6fac1e04853c2687daa825176e22aaa192cecf4f6298c359ca1bdb64a32ec18ce5db1fb5412869b765f220d5d47d4b2784824faf0bf3ff44558059e63c3e4d04f0fb1e9f5bfd03f9040241bba82c82c3d4fa76ba32de1fe08905f63e07c8c26b291f2b110be17c63d6ce2c4be594a3bed9eb51fcecba23c2fce8eacaf165cf87c17c1cb38471aef1ff34a7ae178766f720af6de2c82851351b7c929749e6da345f8f8e51f4ab05dd627a0f77a7c5faf05fd7a352adde9f7583da2dc13aa9a1a27be53e468db5c8db2c901c37b945b1))
(br 207
(pk 8 33 0x195692ad774aed53fb34ba5a9969b3c2ddb5b1aeb51f3fcf8663476ba9bcbd4e8b3bfe1bef7a268f31b33d2be6537f09a8dae99f1f2297c83d3e8b532513ebc6bb355f6bde19256799f8f6ba55aa3f46a7dd56d3776b5d3a83ca6a4127fbedaaafc53c7e4b9295c27808ef3c5b5a2dabf2b805233e3f82bb87f0707cae0158a293e560389e6f12c7c5b53cd1fe65bd0c1f6b98ea9bb89a32cf47c8a170cb6cb4ff1fa541719c3294773e6eaf4534c0116f02f9e253cea93eae2903eedd53e8b82df4cb4311bd6fe9644eadf045b53678b79170dadc7d5b00ca9f75427a2e758b0bdad9a8f)
(br 171
(pk 7 24 0x3adaa1fddc0f6c11d6efd1952f1408d6a786039ecfacd67cfbbc947f6e94f0c9f66c507622322ce6b2953b30b8ef5fa8f2bf176dd94a7329e5c85366e23344f72a657e4d17dde5a8d9c4bd47c8a566dd9)
(br 89
(pk 8 29 0x2d989035b6dfd6b37a65e6a349d4b9f71e63aafbed1ef4ffa9e993eae77038ef9e359912eb8eb76a7e0837d7c52ee7f8ce4579175aea38ecd61729f899e074eb351633b2c9f2db585f0f9172a1eae9c9963b5b32ef1ad156a679171dc1c7fd38ac6f1dffe451ffb60b7b1f96b55b2b89d5bcd1de0ecd3229fa32c1c974f83ecf3fd1ac21afd33e9de6cc614353704ffd41037836706c6f4583e6b45c6b5395b140f87b4e573b9ad72bb228c920f596a32170ed6b282b05ecfc4442b3ea9c955d27f5d64faaef13a87c52d635ac85ecccb6e2d9f42e6f45bcbbda8f)
(pk 9 29 0x881f12a4ca8a7b0829f6a914128157d4cba4d81c95fde2cd0c84acb06815bb6cb70fb0bc4afaaef03abf38ba8db7629c59fad69753e81613587f4de200c338a927f37e8a648a75ab50cbf9ccba455f8b8278a2a7b75495b9bd1fc0311765d4340adddc9e175160ffd3edb8de57f08af9a6b83c7f088225d5ba558deff9d80623f49e3f6785c75a9a36a5d52a7d197f28ee62e082e4537b64005ac767a45504e6b4fe37adc5d81705ba3fe183ea2278a4c7be80d2751464cfef3139a4aed0283d6e051bd4e0c3583e9ba7b5bbb028dea713d450287d56a255df0ac8234cb592b605b4b7c6de0d883dff08b60229865aee3789acdf980635f5845d45a4f07c17433ff656a0c4b6eb6e6ae112ba89e8a29f1fa920537a17c7c560d56563a2ceede22dd7511cb9bad168b84db70fe72ed16b75145dae8f9ae9cff9c96c4d45e9966a3a041694d6e9cc7541116b9477313264a2ce8dbe68b9bd47d75242f43b1))))))))
(br 166
(br 101
(br 152
(pk 8 33 0x3adc224515672bc46623d199ccedce4fc3bbc8493a5ba19b2992f58f0a4552b5c152facccdad18e6520d914b79f69199356677d60a5dfd96a36d759855dbf47235d0ff417398158e154a7e328a42e19977f0856e8943a7314151fd78bf213749cddf11ff5c5aecfa870b9cc0b95c2fc0f8643c70131e5be39461c409905acc222aae573a49cc8a8705de33e788ff8f3d21d264f808c715cd98f43dd5b)
(br 122
(pk 7 23 0x3ec7e71b3435b38adabc44d6a722ae75f303e6495f6454f90827572974ea47d11b32cfc4fbc70b668e64d70c9b7feb1c56659e7b5d8e4aed2d188b3fb1fc29da38adb982fc14ed0bf7f5b03fb780fbfcf822a36a04da2b68358f3fc7e63d5df6ef252d1506be707d6ecaceed660723)
(pk 9 28 0x653fe867f5be39909c448a04d39327f39b4b56a76163ca545dd30c80b9c2a1a5df6a0544f203c7a012f42b0a4a0b388222d4a8c7caf78b43e5d3e9f59cdf5bc7f66e882a22ae5a24898f9311b156b2544e17137157ade658141f7f77a54019d2680a95904b40be6d8f67d3446054f3e539c2ed3c737fc6bb721e1b300a2ae4154eb3c1711ae5c739c92a6ffd13171c87b739032d4499b0556f447aff96bb53711912c7850c74484584e6c569e628925f8a9d7970cc459e43448149a4922a96e44649c8251850cc75e19528b9cd90d4407d65167f68159b11d982ab4c8efa28728a287fd16412473c7ac7b09ae18bd72795a5cd9b7637a638ab9ca384e0e926fe24969e739ce4d639a7b3de25a817054162b58d3ecd4e35b1d847a8728ffedc1573041be2a7461487697041f769ac94cacee606012241252f14dc0ba65aa71129c8c3f8bf3ca9a82c4b3c47e51935ba254ed2e4730cc04d60b7958354c858932b361133dc88dd98e49010bcfad93e9b1085a668fbe866ae721566c0a2d923fa290ecd4cc74a94994ae7dd34a5b976676c00a93f)))
(br 106
(br 105
(pk 7 20 0x2c48922be6c2b2a584e1f2cc9db66d3efb2505c9b36c3213c35ab6fdd78a04a5d79abc74f93c27ab785fac92a1a498aa7fc9e40e3bb4a9ed65983dab19d256c07cf4920fad81889330bcd6f9e785289a7)
(br 113
(pk 6 20 0x6ab6db1fbfecb7b829d7940fcfb2c2ac78154b27cce6d96c0e0504a96a724b35e36fad3e0f9cdab7fcade4f04f07c6664bea7)
(pk 9 29 0x735928e126cd6ff8e719c925197fc2f599ad8ec7b0a242249e3056db7ac47e068b6278a9a55bc949e6b53408240c926561562fd3a8551ea2c215d716c05e4cfe7822c90342a8f5368e663f0aed826d11f97ac2c7b6d9e32849219b1e9f495993fec0b9a64847a0f1f80d17eff90ac4a68aeb7d94c57e6432ce49ac7e1fa258e2b7eb93e1726c9227ed887ecaca3ebc4fe1a716c27da94f6c1f4fa9d22cf1926dda5f21d256584a3e2851eb3d4eaf2ceba8cb3b6110be7e17fec1726cc7912db21d6d478bea77d93c911ac5f2113d8f68e448056d4e86c92c7b2cbd5a90acc89db0cc9f939e4f85df70fe8bd29c9e5b02a7c644d10becfb2f8d7334f9ad16a3d4e9d2187f495d22f5cc8619dbc2037de24fb8f7634908bf27e4b6f03012181f20efd4fb47fb29c97a792654eb6f5c126d8f01a37ad1c06a1a550e7b2c9f678cf667d94f3d23aa681a49cc9b13de4fb436b04fd206867da445ecf4eb1e7de5d1e29b3ed572a4c40698514020692e0825479ad2a2fa521a4b1e9d251150bfe83c226f566279ac06a1d6c6453495be117fe763)))
(br 96
(pk 9 36 0x5f2113b6f02a054b58b4966b6e2d743818a4cec71c6f67923489cdde92451ce276963ddee34784e0233d0ab7f467919cdf67ce49264117156d66d22375a1a811bca70e8b5b818b685855e6b6395c7ed7448e4543ca4b4e78b62a2d9da250d884fc158b28a951e2d912022db9b1cae736a436198be56a3ca7ec0aadae5532d1c9c4aca4ae0b439cca3cfc2ffda8daf64a23f738ac3f7683a8dd3ec78c926868b62b358ee2c3b8b3f0e3f6451f0c471b51adcde2b401571c5488992b70a4fc930596a6f658411ffc1b5d8f6323e48b3d2ab36ac2f0c4458d949f7a51f490cce60e1260ed20f91833cfb163d8d8f12a7e024f9ce74cd866e6b6019cc7e9f4ed8d5c5b2bb1e8fb0b6f7127c48bbfae44958febefbc0c56e8f3ed785c335963a14895987eb4e7a9e58e7b29f4bc51f1389a22d12811394f64b3662da3de3f4fb246aa016ea04161d3cb7fee0a541c07c79f64fa8f63ecb4993ed26bcfab196b1c5f63c85160fa8fb53e8a9642ab6690cd082c2ae61fa7c315963ca35a3265bba2db50ad2603c923ea40ad1e9f19ca71c0b5b724f)
(br 86
(pk 9 31 0xca4fff80ff58ed217f090e749d06aeb94123377968dbfbd74dc7a2fdde3781584332b6394923d3a8151bee1824cd818dee757acc8902826499195ccc7ac40da44313cddb26e9e96ed9083bede5722ba6cb3039f15c65327219c777a7c122a07ef26afbac20577a449b199cce53a5a95a70fdac877105c13feb5c65de335ece6dbd8ecd814fb2432cad207488545ae221a72ce74042dc4f08edbe938db33ce439f6934864175c3272c7359cd3e2ce13ebec4fa12434f9cf8f7d97c7db9c9e72fa7340b0d394e9129ebd8564d673048be9d7d5a390286594542d87de15f6c127300becdb4e88ce6fb6ba16928f630325f59691eed804853a56f58dde5aa70747871fa054f80d695ec33ad17c07d6a18394ee6151ced407cf465949103c90c88a0ca7a29b89eb5496172358088dda618568f5b)
(br 81
(br 162
(pk 7 27 0xe2a2814375e94ebfe58f2e2f88c2fe3de5cf13c08f3cb41f19a6eb35171ef2906f712f4f23363ddbf411fdbd90767c4f97d159b34a7d4b22acc6f58b37247d9f66d478a8c7b6f46d62e2f29e4674fb4a499ef177b0b1d7b11bed8cb19d0ab289fcd8deed3b11866892163da562911a915c81133f1f7273b28296692539f01)
(pk 9 31 0xb223215ec193cf4209c11db76b734f2dec9142f21f68dbfacf610c55eb3ce5ed1e5ef1cb28918f77b3ce3479125ec292acf04bed4e7cc7a7d6266732f96749dbba9210bef3c1695b30be2a0517b2b9cfa3982c1a112f406bbc574d9cc17c78e20a2888cc9a15e51abfe5f2108a37f4bdad19d3a794948b48559476817ef06ecdcfa89c40435fb5842251cbd78b1cedd660ac41726d5c0b3547cf2ce52b79cd2585da3e724c1d58afd63837474b1f9e69b3197bccf2f9b77b36e8f0afda44aa7b0bc565b60bb4759b568d83ff417b49cc8367932de8fb0b1da58f17e7da3805083ffa8a11b7fcf4834c14959b2eb12d5375a8bc422efcf7d2285e2fb89f48c36f7313d6fb11991bfbd7dcf5bb39566093097d479f7bd25aed1c4646c46a3de4a58ffbb184ed2e472bd8028dfd489b64613a14910a242a00e97d8db9500eeacd9b3bc1652f29f7478bf2d63a4566338242a5f194020a4f))
(pk 9 28 0x149ba0bab968329369a6060101ad9141c43f68150889c78e674cd9c9bd4ab734f89f27fb47e06892d59fac213fc42db18ae640aeb4e816b6a23f1129d05dc175e6c45c258e3d4b19d3f1f0698da189e460e2b6122bc5d615dda64845f97acb9996948673658ec47e050cf1e7d9d3491242e467db0d5f78ca7c1f317b4ccc4ad0cdaeb71c6c7c103ed90bca2b01d6da624ff59cce29db2382b66f02f333f16acb2615e6c273b512460ac9fc45b959209bd07d3e188fdda732c70ed7f9866bd0b782e7236e7320b9bd78a7d834bdd211ac69f79423ed8f9e36259739e0dea2da7a446b7b82f9a7b0c51f002cf334fffc91f1613ef59f485e28a19b2e7de797a0f68f83f1b32673ceac40b6605d64fa66bcc787a3b63719817736acc5b119ccb95969a70a8d8c5b76cf8b7e242695ee7a962780127d7b284f0cadbed8f15))))))
(br 171
(br 152
(pk 8 23 0x1ea19aa2b06704656a54123b01002a74da0f3937654578dc4ddaa559f865dd8105cdb0d605fc19397757d6a3f6a936db2d0040e72cd054c830ff2080d6a6f0ce3c4dbfe39fe4096ed732ee8ce5777b559b1bc12011fc91e4ca0903a48bea7154ff1bdcedd229d8ca9b1d9fff42c63b49fe18247a65d3a3e4535fe854160bd1e19d4e5a1577b82c82b35a82e8b739d8078eaefa05a296ff6dd494a6e96a040cfb0b21c6e1dd8f0c772166a3eb564163df45f9c9820b9246e052ad5c72874626dba15ce83c22fb15b35ae379cac56612deeeb17f2063613bafeb855af6640b28cfe2a943d036680a2b167d329f6668ff1)
(pk 9 28 0x353f90de685507b15460baee5f01e3d5292011d67e42761643c71972c8600c9668a4018b32833c98a82acd11126cf3c9fa6b45a037f66cac5276072d05b36e4193d30a8fd2afb43195d8ca972bac8cb968f915463ffd6ebad479dcfaed22ca5ad715b3d463bbe83a8f08a99f422418380d51ea3532c5fd45c8f48643658d98eeb6140b34547616fb1fc0b24b33fe6cc8ee4953cd8716657760b596ea8f51bad9bb51ce772142823662776bd9f454c27a51a328a19d96e1578b082d8e1b832c7ec7fcd23656072fed853fd5a7f778ac7f154a1c825b177ad794305782a58ed1401eb17c859e64ff538a6cc3f920ff5aeecf408ca1c945dcdb2d0e7c39f1b53ac5f0cd13fcd34d4b07b794675aa7c225d5ed622b6501c64caa6873b4f9ad8f9a212d32a8ca4536b6422ad3b7384d7e538de9aa5f53ac5a4a58a8759494202e685f1eabe8543596295d9b963e64a1402eb519dbbd94563b72a3dc417))
(br 106
(br 181
(pk 8 31 0x8739a05f56a450aac8cb0dc569f3359b43782a706b643bb0571ce49507237478873b17d9ee09c8249b5b51ef9225ae5d66c0ed5cbbec0ad139b756ed75978c3518fd1632f9e26f4a7c8a03772197c17d6c5477661be2cc7f89a69c69e539aa1acdf27aa362a14333b9cbe41c35d52901f5c69fa3becba44d300ec9d6ee4dad72e5eb2c8495921790f4dc1538ccb57d3bb154e5ec6c4a9e8ce6c770ad9ad8b646ccac97cb38501beb7572a9d8c190f6b1b83460c97d9b42c58b5d2ec354a69bb66cfc7d15a3c1ce2ab3975363c1a147a950cb35da8b919ba566dd19c4363458be448399bf64a8aafb225aea3458bf16c65bab35346d8f517d997cd770f6c399a7947c094ad56d4e2fb5c7e44bed287e17)
(br 191
(br 160
(pk 8 30 0x590c9ba4f92d7398bf4e96cebcf36d1a9f45b5d8e5b867dff864b6c99a50bec42f12f887eb49eb65bdcecbb36db16e1da62fa4d16cbea590e7eff9cd8efb6b9a7bb8659417b90122fd951a986b387df2b7595b2c93d0259d70bed786114ca9b485fc3f12cb5dc93e5b17f1c5401533c824b632cf3934f3e6965a628da74e664c22d743532ea2de22ac292ac1ccd75b125b531917e3d7fcca86421bc8afbfa64cc4b97600ee56dce2f88b0ec72114e1c5427fd84fdb4094e193e2781d46cdb6d0e485fd766a24cf2149e3976862fa364519d880bcb39d7a4761f17d94768ad77da0f4e82ffa69279241cd74363)
(br 134
(pk 3 5 0x26c1a34895192c7)
(pk 9 37 0x1905dc353b45d461883734a3aa85f69e9529fc8773b0695e73351221cd20ddb2dec7addf4a7e283ce08899bae43b3fec7397c64cc16fad9e0ddcb18cd0c57276cdb064ce1912fb6bffca20303f96f63c0e2aa8d9b49db19df46f57dced77204d455b08b36d30e4b7b559a29e095ba8d16a4e4d3dae8601126e5d25a54517e28d6b8315a3663a37a2e85251516363dd963d515a2e850aa49cb5c5525c07b36b7433f006b637bb2c70e03f1811ba01048cdaaa5022fbec7e5ad8c5ba3d4c6fc71e53b837314dd94a2d0a2b2db6d0c5b1539639cca9e038822b17dcf9a9b00dc227286d1a8b94bca4d34f0644a1456047d376cdac617f1ce73f29e69e5d77dcf89b24a19919ccd76fa5897ce51a2903a24818739bed8e3f5d0aa8773a2e86a6061cd15273148a8fdaf64a2dd51bec6f2db1e3d02a0a93422d1e7e4a330e6dffc5f66bec4586a40d774b7b65277ad5254326e04b1728ba54d5a18fdf6769568117d16ba4394eb9cc8683c7611e8dd0e4a8ba254402dd5bbfe86818bea34a8fdaf645936e8f52292fac6eb25008b78f1bf1c2f8a0db8cda6269e8539326d2c7771c80d4b340fc301dba1516d5db39e55afe24f)))
(pk 8 26 0x22ee43735bf88aac622da98e8fc18ee98f20e8b0cc916d49b702229580f5c323d3b531f94912a3641d97f6d1673359dea8bc56e816deff8ad0c676bfd864ef9b2cc06b6ba01a2a50b66bffa99d91267d8d025d43870547e736ac0286449b6edff36e1c872c83520376bbd0050f2a49d735e2cba4d15d5ac68564154f1a8de0ac59081c9456037341ed76de6d97df295f17da9c9e1dcbe871fa18ac6753ac5a484ba76b2b57cc66a6b1e39b6b2a325112f12792418edac3da709f6a52f1dc8020617)))
(br 79
(pk 0 0 0x0)
(br 177
(pk 5 17 0xcec0e091381add7e8d599495d4c16a34dd6329a2417)
(br 181
(pk 9 31 0xb30599fa51b94af70ad2e77fce68dc1c4eef494eae50be5a8a77c394f3e17e2ceb5724990656c04c7d1e10e0bafc328151ebaa6cf1da1dc56cae111ffd7d8654efb389a56b92245391824a46f2bf429ff0637d35b97a72d275ade38b62a31c2cfb3e42c79c547805161997df67db92bda8112f50effbadceb61729814e2070317d9b63bece42a0bb5fc40657e57f0ab7c76bb9cdb2734c1e112290accdb435253f13884e293aedf6d0a0aaf5661381d34f9750e5a29d729b8909b61f9da962a7dce872d0a88a9cbe05fb31d838ec9cca06c702ed804953e9272a736c559b31e1cbaef78b4ea82e2bfcf39b1286625da966ae3e67bfd3a7934fbbc04793334523724c72de1c543af47778f21d1b2bf34f0bcba7139c9c874d46cc9bbfa02d4655b68103252de9a0a03497219beacc8c6dbb2d0379357e7292050723e5e85ecab288c2f5996e26c92cc1c073324e7816325eb900b839b04ae2afc0e01d2a6ffb2de237954b17cb898a7b429de81d9b00be669e73e739a75b1a5f6a58547aa36ace64502a18242292fa6476a5de3f59804e2d505d4e89771cd46c6cd)
(pk 9 28 0x1da02cf0a4b3fa9bbb16e3814afcafda927276809cdae29f1326d805f6812542ea844e3e29b65aca6963c38afe19ff54f118f5f7b62aa6ea2f15b9ca041692736b938d65a52117fdceb743b14e62d65228fdaed5151cae88b76e20b9967143409cc3b44c38178e09f1d0c22b764139b6ca732a1addf58f62c39ac3e63c288ba4068763b362a46cece27342adc6b869bd98b4356bf12cc3a7ae85d66c2cb64cdc46b36da15ce8b80cd70ce6f1148aa88efb589408ed1b1130eb4a22080f8ae6c0a832d8f82a13bb3af3607c7019ad0e7607050a61e492aba64c71122a6b72b61abf65700d9abf39398540a27628ed9433c736f565d3b7c41738a9e999eb3252d9ceca7378b1d0a874e9da5213e3994d3dae8764142bec541ffd7d8b73a0545038d667f38cc858e272315fa18d4ca8776c70aa75e2ef573ee9ced5d2f8e7fa0508974d2cacd9d9e276b50782c7e19fb15e9ce4db29449f6329525c552d2563c5f779950d25a4030e017c50dce0b6db363f4a8a5128514f04a2e2a4f)))))))))
(br 140
(br 163
(br 146
(pk 8 36 0x4ebadf26485c53fd6a92772179596fb4e92734f246155acf0aaa35b9ac4e06d4e3bd72bb5616c2af65d0daa522383fc8e51bb0b6f93eba7365d0d17315a55e15a2329de3d90e040f9dad27c460518cca1507c23d9753a2e498f584e63573786a24fd1846b45b665176812b16b9e67b296a46d1d2baa1e4e44e5f217d855f53acd52538bf0fa63e8ff16c0b28ecce195d67b35859617e1a9dab294f95c2fbc29a6da1ae6c05a5596b4c106deb1988ee53e5388e851b0288cbe21b308e1e3391433ef6b8e70854869918354a544ed58d46da69122ed77389d6f0f61fa17d0d03ca38643ca6a58a86dab598b5546e35213966c0788f3a3ca350f53a1b9e0be6a6b3b51d6289d5ec29f65b56523286556aa5)
(br 121
(pk 8 32 0x1f486bf497215d394e9dc1ed6ccdd116dec5ab34530f5b1c5b4893b96a6817ab57c0e25c3ea9e8d35f790a5de75194ced07a1ec7436af8d5d63d4f6e729d1c59d78a25c96bc4bc085b4e9a8b6980f7ca355ea38639cee8d35519670c5da69f39e8966079675ec20c0629ece9b68a70b57214da1ad9a2c07b1502af51a7f3c66c0b11c2b76aa9a862a9ad8ee729c5b15468157b894c52b77c599145dfa6d0363bac9763cb3cd9dc9d66e7c8fb91deeeca08b4d85669b81bb4301a03cb9281f3cb3251173d85aa8d60b06c766e8ad90fe51aa357a049cb30d73df68d6fa2c07b37da5329db)
(br 167
(pk 4 8 0x3c832fa82cf51d22ad4d3d0d)
(br 160
(pk 5 22 0x18f0a110a88e4559d31ea1b491cd171556daea25d41e87b550384d6cd2d)
(br 161
(pk 6 22 0x5a03a9c6f4ab591e49a92c71584772714e0f9b4d45decd8aa65bb0bedb03ca7aa812cdc4cd53cf0ed680f2501b57c5b9946f53a939eb41e9f4f6c7b0df62f06cd3c4d6a83)
(pk 9 32 0x14efa2a85a1a9ba2caea31cb8beca73a3e85839674423f7875adbb23da74c9af6cda2c0f8ed216c0eba9ba894f1cc8faff45248a85f4fa9a2d8fcf357ae190132ea60b512ba2daa9ba8c180b53b6cb32334f691ad3009959b6bbe40eef4366da981e1b5405d35b3e4aa8116c534daa9bb5d46cb793061b7d65f59fd8b63345dd9a3bc94a306a2b363c0a2d32d32f40efb67a9ca773a96638a97acf0397ddc63c2d4ec52af998252d5d4ec497d9b69029f60e433bbfdb665794671eb3d1f72518ff7c994574d6281439f0cd1d054853e72a759823ca42aca4fbfca3a328b704a602959f240388e0652ca4fd1d00e68ebcb85f4a7f8ad475259a4923b36078cacd094ecbea3afb6902bca4519d9b155463d6da05c92e01710a41adcae8b428e216b33bb089c87450203c7223ede58470adcb36ef039481a1422fb22a8e9ad4403ab5e03791e992ed251d65cd4f82a94931010e0d9b3d2a1e3fe6ed746a8d5f40a18f5b78477a4b9614c8e11cd1ab4746c0eb35166e5467bb468efea3e7d9102b3607296468b7dbb95c1fb5))))))
(br 154
(br 122
(pk 9 28 0x94a0abd2bca1b6d4a54675981d5f48b123badd39959ac79feb545c6b1dd6fe9849c02c4ac4d3af76b6ccafa5b3bcaeee23a747c2a44abeb545c4e84ef48becba6fe1cf21d85ce5a2310a55a8daeeafa4479ed39d6c23db42ac4893311aa64e83c06d9051b91ed1639850380beb5d33d1287254774cf3458cee767addb75e578a9acdb8e37d28ce3f13b555e57588355a43af6dbec4a0e16613d0ab34df63fee58fa85de07119dc94317fdce7da9fb4b14691bd6a0a9d0a75fda9cb6d5bbdd6edb10c5372ea134f09f9dd8b76e7d3eadc5ca7df1ab45f5acebc219929dff53739d75f68d5b8b7850d9aecc13c3b9e8c309f3cefa3545d22b6bab216355dacaddf7b6538ee9d7854a2cd4dddeaf4881c55739741683d5f7da347edb6d309586ae8b54b686926a6abf0e75bb29d90d41ca3ce23615b996ba21510b2ced8774ebce742a1cf32b81c855f3edfe3b7715ac82d44955e15a3c713)
(br 117
(br 167
(pk 8 22 0x954c28e164aa59a773b45cd3c2a05a653a3a3bda0a45e44bf4777d57c4c29a60941e8b84f123cc363b8096e0add86e51d1703713303b5f25d4741349011d8286383d4dd96a1b5babe5381435129eaa51d1f45c45fa69e86a826f1dabf750863cf39ddeafb35a4856e8b8de7728c392ec79473c87dd22f648beda1ad9161321d48635928e4b81ceb3f79dd44fb0b3fd8fdd3773d2a6ec315cf20b18d9a7fb1f4c7925e5594416f31fd1dc3e3b8dd77eb8f9a4d2ef1bc7)
(pk 9 32 0xf213056f23d5327b13dd4931d49a524cf038f54c26635b2cb3fe8177b02c5b69458fddafb31888130c78eafb769d8a4bb358f7d51d0094750517494234f3bed5f408fd0aa6b28b492d76d98d781d2c96c11cfdf328ee9208dde9cb51618bff8ea28143a1974255b40a1a2cb648ee2dfceb1374ba8b9ec939e3bd9a1b174ad8a1654d9ef8b2c735ee9750ea62b59bc9d65bfa4f60b40a1a2c7e5aed16fe9adb6a3ac7505087792cdb1e116fb28db526559c28b4d6d2e753e075d85447b211bd66cb7a454ca3a1e69816959a86135229011484e1b04d4c77ba5d40a7b43669b20c619689ef4a495b350b3c6f6469c189e4f485d42a3b36a08a6c50ae76259e91319f6e70c422cf63c8a77592d18ceb2bc51d6958f0450a8ec7c2a18c29a6b3b1a85d8bbc853bda7705290e7b148a79c4c4b9394cd0105620d304bd6e5f7d67163a71e31fa636679cb36ef66b1e017940a60963961351d7dbe631016c8e4179934b4b0262f8f83142251522d4d0df61577c7087258f53099481d156cd81286a6e4ff6dedf2108bb42855667765af))
(br 112
(pk 8 25 0x218cbd303c95b84537af768f94b9d1719c16cb2d9ac6bfa6fbeda49747d96114389c46fb84ef01198ff08cdbfb77a9c2a3cf39de0325a40b6dabccb844979cf28a9e1ca711848a7256e3515acdce8bb6c172a5afd30ad74702c87db28ed3ac423b357be9e72c6911e143a8a9ac54e9557b913194039b15ee704c25030e85598ce3bb2afb7cda5a0b43658959494ecfef33f2ecb66f03a1e4baef36c4623dc7d48a7e5167cd15389946559ea6874dcb50c9765d9bc7)
(br 162
(pk 9 32 0x9fc89768e7054d014aa96ed155dd1f53814460f524daed4c5543059f54f85ce6b9d01cefa43caa76582c4c1ec8939a1969ac460ec492e27426fe3c07cd94d4aac5892163c97319f522cf18da39bb0d0bb62b27069c5317670569626609a149072752e2d6b4a248c66ad580db9d6e86dd3749cda678c6d1e371184f9b04ed6b971c6b13c38d644b3d7419e3752739d8dec7845db84520ba672173ad18c4e6a1ad1679e89dcb738544e1a9546622ee794c58f305e50c60e6e96d88c82ba9beaca2d66d04edd2ac30b349b484caf2a44a748b2d177ca8abeed156cb1c92fac747d84fb4e230ee6a55534f253f950d94e0e0212ae85814a2ddcf3570e27de3b8dd531319a988d4b50d840416ede551d12ad8416eed596f998269071081d96a3af982c675abfc424636a988f7c774b9f2eb07cd69528e0b7790881dcf3052829eef4b1d8cf3a6d8283311c5e3e03e6c7709b090fdad5827776dd2cb23112e6c13d95136a1674cf659e8941c1891fd014054ae453df449f4738454fadf45c89433ead73d89daa2522a84d0d7382c6add433b7090fb66fad09f366345)
(pk 8 36 0x1f77ca7af2518cdd33124042a970ad1209aa40e01cf2d39985bc7e777d4366329c622340f4e05425387c97148a6996a1b57b7dd85257a70480431e5c9707dd69183cd291028db132d1fb03a66a77d83e51ccf8d25cf29fe02157933d4f89374dd31c1c4cae4b8f422af0822aa451a156c975f2b3136ac6f02bad963f14f658e958f3e9120209c9398baec2a2ece94749c77be3b53976bcb34413c0ea908bd9523d86c86c0eb46af773cdf2917ec0eb2e0425298b12ee92e922261b1495402af3b87de778f2070b57dab535e522a5497374246700a1b3901d6b6f363747689c703a35246f73abcdd3d7da0581d0830eda0ce1b22494baa7858ad5)))))
(br 160
(br 156
(pk 9 35 0xa337d8e57691181525e50bf4b2486ffb3e453c9d924e2bfe42d3acd91f4c9d6637a2eb157dab395abc99dd25a591e5b155ff77823c1c29f46df09dac2bba31ecc69f75c6eadace10b6f27735a1d1aafa7c7fce0389d476e42d105dc779b085562855ff59a354d61922149d8ad7618b03985461cddb72be65a3324f98c19434d3c22e7871aa2ca36b6901f556659e163db5d645d15c79a300e38e711e0e03ea8670b7c277fc636b2822acf96232c38bba10437844667597c2fc85eb0d5aa6acf93eca4e19a7e8c842f90bd78ff462427104d5aac534f924f96d5f459d6fa8bd5282ee9265216cb1e9c8b4963db140727d7022c7bd71e64e91d00ef933ad258a1356d6ac8f0081c646311ffcd5118cb1d8a69eebc213b0e9a60cc56d5f21310823d6a8d4a3c7a2ec5985f273fe6a79b7c275d47e9b9ddeb7cd1d865854eaf84145a6f4c7ed5a0f436c546addbe2db5b9d46dd09085c70885566b7377bcbe63d93779c554396bae42c5cc8fcd374ddfab639c1f090e1243b1d6688c70f)
(pk 9 33 0x2889d6ce68b0b66b762f61de64ccff2f40a6beb6976790aa8e386386eec227283d25af9b0cbcc350d61ad31f5611838924ed708a2cd65ae7c5dd289699486c4e03683f74276b3d1cfbadb14f08b4b5d65444e375dc343db8f321c581e3e1a96c0faa3b077ce0547c06daeb37fd242283d84c81c461509e1547768c43bb6ba0f01b51a2daa5a102eec9f7ab5f64203daab7dd3762e6ec7c76f30928cc207cbe429d0081de4d91eec30997642107ea1cfab3232cd692748333502a365ea7b04bc99cc22076ba4b4a2eb61524bcd1fa60447d2fa1d35bd241384b46586dd90a0f62adcfcdd03816fd42b9cb6cbb15e4d169d67b499302ee9bd39dace51a152180e3991dc959b545b0e3f4485af2a28727c05ae866ed9376dc848def329856e9c30b2eeb146f47d172ce9d0a194c865684946dca689df29cddaa0dce6116ac127f80d8aa866b2e823cd4849c07b754b47d4e09cb6d21756cd4234d441267c36f93ed6f316e1e22e129e393e676d89f5b5a2b8b79f661f69ab9ad8e1769ad3ee7a4525ab19c8ab3612cc1fec7703e6d1a63))
(br 169
(br 156
(br 162
(pk 8 29 0xa2ee4e48f6aa793041bb5611ea08ac2b9f374becf1180a64dd02b3d8a85db26e8f617cee1ca3ff0ee1c5647b1a9aba6b6edc10644d5858dd778432c4b34a4940a0cdd09d8549dc1c85139ab2fa5435a268fa469cb2125f90d597e7b06318105e59a9f5119cf5d14d2f9da7c461569647a8287032953d319a03ef14fa9e9ec4e32e7b7653d33565f356ee7d7781ba47b344ecb992994820a547d897267780f35f206ca73b8142acd47b149ddce63a0833dbcce75334f5aa82db19c5f1554a05a68f90dd23b0a6798ca6db4283b689436b90701d09dc159b4c7453dff67bbc6d77769b82cc5b2640dc5f48ebfed566ad4c102abedb535893af0c387718de67fb35851f43b13a4798a80f230d)
(br 174
(pk 7 26 0x269298ebc99a79fed593bcd44759e7f5b4272fc35773750f793a709bf5bcec837b688d4754ea2b37b147657a3e9bc2fc3c54d59e6850affc7d2fa8831461e18a8c2a3545c0cef91e7ca9c479ad21b51baaa2eb10a86249a6e01d51d51158c89d484f842fb48554ecdaf1441ac44ec22f8d55e51c2bb)
(br 186
(pk 8 31 0x4350d81b48cccad4f241b53929f27ec48eeff51800d3e5cf90db10290d68ecb6aa8ce4da4f3f600b2fca10d32d5fadb338da9f3b518479e4ff0b0eccb9356566acc628de5138addb28dafa2a04d770d05bbd1f351081be5b4a8c81d2ea88a7ec6a014a906c94bd4f9f6013f0d7bde53ef121d8bcba6d779097ad2729f2505015dcc532d282f0132dde9cafb2dfe7dbca63798f36d9dda3816641c627566ad4631beb125eac4d6786abe3f4fe78e4df2c8f10deb5158558fdf25eead3e65e5432956a41b3566d9fe599e79997ca12e5d381bb578912f790d6de6a7f8aee76de7fb09dc1cfa2a5f)
(pk 9 33 0xf3468aec88e1ac2a20ca65d8a265d76bd4e6d799dd6a57e6805e712b2eefeb3ad7a231dde623f3e956723233d257e728ee8d150c83ad47dbbb68ef36c9465799c2138ef088f6d486132edde234dd621528e8e8f38783766a89b6be428e78566aea8eac32d6174cbd7bfeb552f2a4c56e9f61514aa45ab3c8af52295d61669ddab4f66ac9c79d7d2aec57aa5115abec7b4fa7b14c28549336c582b7dbb90b394bab554f14f15a1e5349c2b4b64e7a2ffadc76a7cd28d8a91e6af156478f386ca3d5a7b0eef36d12e115ee75316af9f8661c8d3b2e9cfab0c50a274340e5f19a2b647a35de498559f6d0da8d4a6e39d49f99bab27ebe9ec6d152d6c403a911975e57980a48f51995847707014cc453ab2c45596cf66993565f061e6a345a35488dd4b9c0da5b797a7f820f78fd894e9e03cd0ace95535d8ba93085f446ce528d23a49b9539dd6aa5a52aa69e53f6db36c8529ba7b1facc562c8f66bb43c1ba2ebe2f9a80e063f6a9c9ac5ce3512d7a143b36a141f468fd49ffb63bd5953d5ec545ae8ba073e1b40daadb0aa2d5ea723c535f3370a1c7f97c29c82c57989cefa2950b))))
(br 112
(pk 4 10 0x2c6c5e676654b4aad54ed50080f)
(br 121
(pk 8 31 0x12a86c7b56d558ad41f198d502a366d2265a1bb887e9accb530b396d4b43cd6b58f13be92e0371d16f2d165289113233e089a652c2cdb565d13b9d446ad519da3a563d97f25391242735e58b36c7be46a77792d6157a2c895eda4835444e60b559694d6d1d46af8ce8db56354efd9ded235533ac9d94726864ba9c690cfb4c6b9e15b1e5a0e6acb4af6ae18d51a52fb03a2c6766d4fcadb0ff2158b12051ad35797596ef4f62fdce66d4cdd9ed4b739ac6d60a52558f8157ca70c5357bbac52e29d515f8f1898f2729fd12e9fcf08562d297db27ceef9909935884f7b695384edbb946eb3616da75e286a31535b798c789ca732d4cdbfa8124fed9b3e55fc7ee9bb2a2973bb9635e7d9b73cbaa23b908d544a6199e9718f0b4aef798f3067d9f6157)
(br 171
(pk 9 36 0x2c42d890bed6139bb6207794ff6254698ce9f65815cb3c02cdbbcca99ac4ec78acb1609745d077ca7cc1bc1489dc17abbec6bcd8ee0af99ce0bcb17e75cab1dfbde61297c734d123043e776c54c07b552af302a34de8053aef4594ddd9b15027c7a350f0b79bd7ce991232cb2f402ef678f3074204ab4a78f4ab79be6c4d8b55b7bed3e33a0f6102a35de9d67805162d77d21394c162acf58c08328d691e7d6772c67d4d16011e79b5a3cd7a2d69e3ccce09bcea9ea2cf0b129ddd67ef1e6ec095cbaec5697c1505065ca04a42fe5a24190ab16781c5676189091205e6f43d89469d93879d33fcaeeb25d9e87a0f614e8051633e98d82ad2a6cf429d90d1d077a6762da32ebe70a53011e60477a0c018f94e18ef3d857d34759e421694de696c69c010a82af342a8ea9ec800bba962fb1e64ff31e1aa923eeea30cfc9fe1ac32c4ac33a4ebfb23e02f33373a3ccce0cff642d28d2da71122b45804673bbec1d9ea3bb652c6452d6d128e1546d942c69a340a33a55b68b2bb3cbe0766c01efb5)
(br 79
(pk 0 0 0x0)
(br 101
(pk 9 31 0x654bb596aa6e811b4951f015e6cda7c4653bca1b10e6d4dc0a02edbe4cf5eea340e16eed18fbbaa78614b3ac9c17ba07db67bfe9b89c0acf253ae6e07dd7fc932d08f01b0aa9ab63b81169e70daa6a3e5da9daa071e64eae19295bbfe076aa1dca36ccc8e8edac5393714ad43eb0c44eed0208e854da5735a477bc526d09dae9806fba8bf5a8dff01b5ca0b0c42aa66b0605a371b69a4756e6b1a9f8b44e73832d1d9607532924f743137614a75f0dc11f7b76138474dd5e9ba2a312d52ba354ddbc98a791ed4d77a8c7e07037fc2ab73548e97c0b14b6cae83d9e79a9cbd21e98d54627dd358c34bb70b5b41fd88bbace8714fdd6a9a5d8b69a13c35ca573581b568d40a8ca47ea744199f2996d2bbc84ae3b29ada745c6e99cdbfe156a8c2b4189c276b1af6ca66b0129dc8a69fddcf054b6ef43b26e8462ddd39330729a8f81c02066b4dca59ea7464f80e99fa24763b3cc5f1d81bbcce4c4e3ccd43279cb8dafbcb0d5931b737b61ae90da1b8a81cfa890bf3e13a1e99d7371d918b68ee8f3a328f79b66b86368a7a7d377fdde3f51a1a8838b)
(pk 7 27 0x214ec89793868a599c1e9b99302993e9bcebb73e40f46b559e75d3a1e5e8f90585e7fa445f5396d69825e80f4ddaa3f3c94b3e7c2f889eb51d33aed43785f5b2711b33a47d323e7ead9e51a2ff7864162269831122a2957)))))))
(br 181
(br 162
(br 121
(pk 6 14 0x75c39df4ef28bd338d2ba278f8eef679335336074502c353dcf00e65cd9dc6a03d3b3d1bd99a4515d4a261a830ec2c953d63c2687ed9a3acd8f3b92e4a9f52d0f75d3)
(br 156
(pk 8 22 0x123220b0481d44a54b329c90fb78135f2724596f5d35c46c990f5eadc2701c6447a53e3913eb9280292ee49eb13e039e34e6b3f123289cbe03b6f51ef76199284f9e05118c945ddff08a1ec837d61397c27a59a61f1b0ba7bba7c5f01d4d473c648dd2c334aecd737869f26020766a56440a2efcc47665305b6d450f02a3637c7c9f1ab064e0ba6766dd25779ca89479c7364bdc3872cb53030dd47ac87b7768da1e73b5c0e87b74a5962f8620657eccdff473fd198479ab2db758be77bba7cd2faeb45e99a5949207cf08dcd3891512715)
(br 119
(pk 4 9 0x9f370f2dc3d9e4f56f2fd21f44222b39)
(br 161
(pk 7 15 0x3169fd23bacb95da8907ad43411d6a99e8d77da6d5511545f3782793642f831d75d0f5ae5d00bfe653bbad7a03122640add5ca23db2f5aa95b707a096aa8ca86f6ab6c0ce6534dff759dd6f4e15fa646dd7fd6ebd9ddd66511)
(br 109
(pk 8 29 0x950b4350b1dc35991030394a539336e701e06ec31138ba16944a83dbc9bb13ac9a84e2de34795dbcd71dbbce8872bb647dc827b3879927c914aa55e82766e55a3c6e33c1a99435d4bab09cf9eb1a9cfae42d9b3cde0313a55d74c2f6653eef049ca88961dd8dea618a1e5de3a6da1cd1d75450fdd17b21e98ce8fa50399bb30080fb7b1e728ddfe250674dd81ce59b43d25e5b50123216dd175d8170da381d4c86eb8ef56489ae6bde4712084787c6c9548e8beef513366a9d5bb3c0d1b6ac0e7a359c16b37045bae771e85bdb78ef6ce4279396095cf22cb28eaf85a098a4c5e9e06db5917782ff8054ca79e59af4a73d85e879c81ecc997a06471288ee09481d5f79597251b8be3da7)
(pk 8 26 0x5f67a55b9950f17466233b91b2f99e73d6cd246cc95b77cccb4ed1c8e0542ae525c02f9b1ecd229956eb319d2d262f4f12bbd46e4943ce40d4b11db6cd67994c8f411e79220929430292b4752cd2029d7763c53d31eabe52d1de519dc8d28a0e11a44becd336ca2e521e7ca8f59a01038177b1592aca8dd26223f38015eddce4eb92cd814770732b358f324887599771de99fe6692118c4073db37634c48ef280091c5f52cad648ac485bd262f4f236da8823d3b904447eb7fc330f176dc33b31ec7c6519b4a7f80a759a0779419bbd11b602f292ea9e3d63d3aa22fb359e6543d1f8d8ee0a0beeee4a65608b36ba66c6266cde4e03b359e720149b53e49f7705be660a745f08ceef9805674ecdcb))))))
(br 121
(pk 2 1 0x21f9bb3)
(br 156
(pk 7 29 0xdb68ef99e4ae16fd2012eb3d973ed9eb34888e4a96728f8a415ae4a8d3bbbccdaf6f967f5d6e702333246dc91e3bdbd9ad2e7029970fdb1bcba43e1d5e64d2b266b2a1e0734bbbe9cb15cf4e15a9b540e5d29c3dde09254f9aa093c8acbbbe872f80c5f15)
(br 182
(pk 6 21 0x12b5ccd9f51abe3f3fd674d6afa86add9683d0d88b534a3b32db27f2df569f2ee19526dd91961c6f)
(pk 9 35 0xbb4c23d833ce77b66048a93e22015939b7477b16b50cf48322b8a08783d3826cc8ab94312ccc9e5a58b4ce52994255359c3c7e21f4c7acda73912f0d94fa415c529b2b3781d03490adda14ee4fa25696754a460749d16a303a3e0353b32172c2b44b9c942a332f9f20917e1d5e29ce8be06cd95c73beafcfbe6d34e0163c2acf19c8a0708c97cd77801326a5958be150af7cc93f8913f4fac5d16d351b359e2f89fe91412fb00d9aa37458045f006369d63c0eb42ad713975de03c6b3ee9cf9b028465617b4c3c4972ca43604cdd513f4d160b1aa8cf2d2878ced49f538be056ac0e1cd2124ab3e6858ecf3ae4a05032ccf94e349fdd154cd811aabe59df435ce43cbe3350fa74e59efc0e8e5ae86c022d32b1efb67b3507b567c0eef75b03a323543c5faf0b4ad0f43b23c7e8113b5d1ad58d55f2e80497496694f5e576ae591c3f1ab32add91ecb00818d5ba86ddc11396a97af268b6ba98cc7ea5a5d832cb6452ff3ae485f7947cb47256533bd38ca535e35d0789d656e8dd72c9458f5a58346768e4b8046406a555f7d658cf350fdb)))))
(br 121
(pk 9 30 0x178f3bbcd628d5381ca42b396949cda36d1c668f915a479bbb123ec1a3e7722d794f1e038d65c0b8734f6d0adbe0e3682e143edba0ceed2c7a352a86c12dbce6fe28e512f2695394825bac545de565b2e8766d62e7469140e33c3df53a205b4841f46eaf6eb158f7d43d3aafa8d2a863d35f78af05b9f48f272d1c129d34765d393b2a48e9c99a4ac53a1fb4ead46645a62986076d468f26b07c9719c8aef513981a55a39ca19da340f62448fba703d995e6a3ecfef94e9d46d9b19c8aef2151399db7cee8d22715280ea64bb2897db10a28f7a7d8a891968906079d66c424ac7a7d744b662d51f9dd24f7b62c575b6eb1dd12af8dea2df4fb158fa62241685dd052896d92a6eb9484caed44bad20b73018a50a4bc6e0957d411bc06d3d92a7ac782ce69f62a2fce05c38cacdb594c8b0f5b)
(br 146
(pk 8 33 0xcd75b740cee9d3cce42ad28547cbadf1db68a5de4f9b61ed70aacc6d42b114efa1815c573974da1bd4fad648b8d6b2778a85599b42c43162177496f991d816a418105dacb7c0dcecbf492671f8763325e46daf10a6d6bfd818bf65d172919d377a8d9b47d0d884bec5119947758ef9cbc9bb968dd3a6ea150ecb77819ccfa16333b07c07d3aa469798cd1b4c52fa428def48b68f33394d2946b362ab9c520c16cbb30a790b2d66911550d9f39d3f462e90fa68dca78a378ce068b9d83e2f9aa51a69abecb2952dae733b03b94b310fb6d118daee3ccfbe90b2da3a95194c6a560ccac51e70f66d3a7a12635534674f82d0da5399cb9c1f1550e76c4a059b7955f778f4a71a7732b2dbf2acd43a70ecca6697)
(br 155
(pk 5 18 0x1f29f68ecb80f1f6bd3779df16cb62b9d2ac2f48b36959a65)
(br 161
(pk 9 29 0x3ce69dc953a0114d7a0f62974a69f23acc448e73494ba03d98056c5b36b15e651deb3b51d048bec508a1444bbdb79677533fcbab23f526eeb8ef1604b594c3e40cab128576520f8ec3728e8f8efe4124f97c91ed540cee58ae8770bb66b533cd659b5b0350494bb2ead8b784e83eb62d9964135a2c1ec281d2a6b1bd3d91216fdd1af12090cc6a05da98fd223b6db31b7d6379ad3ed72e809de4de2ea3a0146a2d5f088fc126deea048e2e8260ffa1fe77032cc458f46a7c5f49fac5533745f238ace6af6509a650469f9d17d9a3f7d9ca34b20fa557d024702246bcc5d4564e6d71be981f01f763791d4f740916dda901f7626ffc3fc8ca6e40ff7b35120a67d6ddc2756d1207c19e6a613574cbd60313d77666296c048d29fda374e929dc67af1f4caeb57d1f45c621119714ee11accae2c9d03e0dbaf4f0c46f3bd19c79a645c04e4a656956da7)
(pk 9 42 0x4aefa703823a329d008ee828f9d6f6d0cc5a78ee7b7931b51ec9048340f44e540a554ec7b6bb00fd42be4f9d24280ea1a8c791e548f76c29eb0475f275af46dd286a363e2e1e56cd4d3642985236b90cb6d627402394e992375b0b788d17591aa91cdad4686d7e714ddb04a1415679335b5c14a56bf39c99a9d2a4be6c0601490392e41a25fb1983c12a9996029d6d39ac807446d7527e7c90f9d94dbc529e88546256d454686063d531f9e5f43242a76d3592e890da3d3bd45bcc36d3b344af35181ece9f2a02ec3ca51247a562fb35dd3128160ad39217b1eeb2980934a3ab54b8f30aca6daf2cb17c8a3380cf44297720adca48853eeec47307853394a178f4034eeb12d1d25d16b522e28846d79b14a5668d32394e8dab119c20b8286ca59b4ea2d6686a56927e8ec7c03254f44b4d664b8c9348f6ee7c82ceec4a547a7a9a762f38015059047e8b434227fa556a86ec3b934ca67a4bed811d2e188546f0392ca6baf))))))))))
(br 143
(br 154
(br 127
(pk 9 32 0x25532744744edbe220f94c1c2343db90774926522532f552919c9307da7745765b48098ed2b729598f93a7bd441e946f7d965befbd6cc236f9452ad9890529caa895a48d088b1bfebec5f21028b383ed28a7d95d2e16fd25d3b479bf9a21337edbd1673adff98ea1f211bc9c4a6621589b54b40a3e3ff4a89f7de336ac7e2fb7c4a1137e9a5446c7fa0551e4bda8d27919fa908fc940a0f8ffd9458ace676cb8b7a495f336d392e11b4e693a8a277d81f37803db2453a53fc0edb0095cda53fd8d05a7ad3ba1b4cd4edf57e9be8b76d0a15fdf767fb756c07d50f68c8b0b0ec1f4940bbed688b61a252724c3a0f09edcb586730ff4940f543b35de42271fbe5d683d4e4ab725d3a8db22d378b7b58f9e0fd161896fd6921e44e7b1062e66ded3170f4de69ed0f416b745da502eab62755df59edb76bfea38e45a2eeab142b54b4e6ed63b9cb6750712e907d4e18b6db207b5d416b5250bce6864e0399fd54c5a23be1295db652cf76b2ff58edf7da74e60fd1e3683e111d57d25aa30bd478cd6a971281c27ce541f6663)
(br 122
(pk 7 26 0xe66e11431550d0a81d66055b9699e84a6115ba1a2a80f514a338e754f239a3dce25c25b94a3e957d83e0545baacc564aa3be16fd3d022b7256fa568a6eb62e55b1ee589d26ea6b45da204a8f537275b710bade77a947a52fb4e16a08cdf854d2e3b3d656e733b436d52e99ef204f0f1ec4735e65fd1e948ec4e378456e86a9cb5456cc729d28cdb547858ffed)
(br 169
(pk 7 32 0x1600a4c174e31bec0fbacb6410c6971bc4de2e1cddb3de7d00dca1469f743e721fd359e53d1eda1bd6b146a03c4e06f18cf24bf785a741f2eaca9a0703f0ecb8cecf3756a8f5b6db555e75c2ed53)
(br 112
(pk 6 23 0x1990a2caed504a1a9ba1c0e523b0c4f48dd055f6a9cdb681951d8587a46e721c9cea0e86949756c435ef2bb649f41e82ce66f92a72966daa8b615795f2c4297)
(br 181
(pk 5 11 0x124af3f6ccc46a5a3e6afd048674c2a4a9d)
(br 162
(pk 8 37 0x11769cceb3a20493bf9e150672553aade2b9260e7b4a6ecbf508f76a880d0af799f0e52f93ae59ea199e8616052be9b82c3b8cf3db50e0e53856963682c0a1516cad99252e6fa1cfa0b295ca03d650e8672ef1e538a7228df277c466799aa7b6ca775b268f0e8fa9603d880f0292ed2c7854e43e6fa193974678446f45d4b19d02450b6f86f86b23b87dd18f51089673a49a6e188154b53f5a64086fb358962ba1153229b6c7c38bbab21fb4ea87a73902d4e07772d58f7d31e0e739622968de865d42b758f3953a5c9d24f7d2cc64dc04923b11045cdf2518683c0fc3564badd0ed4e0715be5e4c06c316ead369bc2dea5d339d4636ac312eac8de4e02dbfdeb36e435bb0294ed05929688e8f)
(pk 8 24 0x3e8570098f008082d022cfdea3bf4d5a152724b9039e4a6eba8ce77a5d4092a54b59e920ba73760f0867ea59e4a83d4e726f6d0cf54762a7a7b04a9abd4f25b5be72565ab3c7701e7628ff1db76bcbd0b3994ac974dea06cc0ed2059983e5725c0ba2e7390b8b5dfa3c4e2eb7c1fa2c25be3d01e51e8b57b6e9acb9dfba7d456581dab3bd4502172361bc3fb32b08ae52d1e8250df5174b73628f37c390e8101ecb22a4a2dd5f4ee72c7b6d441babe86a4a766df677383672914b91a1f9994d36d2bf558a63)))))))
(br 160
(br 121
(br 127
(pk 8 28 0x7fe792264ff8bfc4cf8cc3f9f24fb0b93e2233d25467fb7aae7df5bb41e519bcc133fe56e4f96e0efb2f4c9e101c625bd936a03a4a7dcc5cccf01ccc5e530513fbefb7f3ad6c0fa4a367f4b93e737d85fe248adb19b0bac173061c0fb6ce6ff862c2ce55145b2eea83d8aa73a3981c739d2d27f747784a67e43dba1b563b07a43cd37dd1e0cfecb44f20d85ec2a3d3e4fe5cc9a367fd16860e756781cb39f6fe326875e8bddf27df227d982f9dfa0ee1e9c7)
(pk 9 32 0x5d23a1b430f466e4778d58a75f68f4faa7a2d8afb2bb7d847f52cae0fa0fd1cc3a47607a499083d3e473ca895dbe5d32a7ba21e8f08e4fe2920adcb90d442e8d9be0be6c0e41e5a0c72639dd0c87d47a44a2ae272f4a5e1458ff1cc2347a59bd07da5d8aa8f89a4511d6e8704b1ec20a4b7c7bd4790343ea9be6eeaa04c34ca60c5b5f45a182eea57b309c33497677aa3d971378725d4c3b3d92656e538b8ec477328f040e39d981fe7e980db56ea075127810cd2c0933835720c539f69039fdf3860c1bcb8bf320686493d4e6f648ea198362fc3bea355ba1dc83587306c470f41a2f891261dcd14861389ae5d40f0ca7c6752d9703a8e293e13d4f1fc0f5393f4b27f15a46a4b84e0185d4dc9fc9762b4989229ab473207e3a09a650f74870380fd57a2ea7c0dbaa2eb1f27c79cb81f1c2293732ec9da2a5a7d6ad8b60ef1cc8317774b5163f751fe6d8d5d50ec743328b1fbedfc57a7114c77f1f867ea2d4eb516fd8c19f2bd1e4f))
(br 161
(pk 8 21 0x9a7709b4cb5f7b47a36fb66c0e66dfdd42fc1e012b9baa3d4ccfd778b5871404bb0319dded581c6a86b7753fd384ec53baf8ff9a4ea9c0206cd192983e37b351f2410195cffd3327ae6f5f322c915c1fcf30bf94ecc40a8f5335ed67df6f919faeddfd47d0d6ad2502ffb5544760cd7270889a37abf16298069d9acf193f91427d747c6f730933569d5fa6a3cb5f308d1497678cbbc6fc535d8c3eabe7f1f75e144d431fd8c1f37a8bd31bd6ea3ce4d617)
(br 166
(br 106
(pk 7 33 0x147587761a9a03c22ff9ace50ed724c6ac48e714c9fe43a219b3408fc17436a72190fe8ce3293632740a425f066e71ccf1a3e7d8c4f24fecdb5b89efb1a982d740a1c5f53151ce69f666cfb1d02124321fd695988ed727dda9d9ecd05f8488e9d7fd1701edd9235c099e7a408aa093fe993e8643cfcb96b635b09f9b)
(pk 9 28 0x39ce70627d8c4d1bc473362ec5535b9ace486071b5362a2e268df2562a5acc8a05678c9baa63266cd51d3929ac6dd033fc179f7666fd4294d890f604550f41b773c2387c4de9bfd0d24ccfa24ab3c1cc13914f3ccf3d9f028ce67809af3b2426f4c078aa2783724c12dd395107acfc4a7467f59a0121b0c71d014eb3d673f24cfb19935cee2a53b5ad869cd22b3cc166d17253afb0084258ffe58cf4eecf1be48659e57fb2c7d67fb4982b3231ddbaf26111bda44745add3a01268ddb1c33ec2e8fbe8550b840183806f0a49089d4154f033dcf05c121e8823b304b7036022bbac3e43679f9ff6bd31270e2d8d1723719c0e3d2e586a9e055b19f0c02473b94dca74fa2a491990a2d854e1ed4150c81c930cc1a7d630c0772a74e9e59ea60144d428a8cd9ec821369ac54e33dafeae55b6119c9f69b1802b1bfcb19f96353135859b7cdba3209e669633fdb371c2dd343872b78e3361436e83e5f))
(br 112
(pk 4 8 0x60824cd9b038fc028b24b9)
(br 106
(pk 9 32 0xb663997dc380f7fd660713cc786023cf53ec55b52d6603ccdaeeb39743154f598555f62ea823ada47844ff47d16a36381c9308dddb1fe81ccbeab1566110a83e5fa67309e7d86d6431ea9ed8cfa6d551e6b468d41745a8d9b6db9cba878107a8786c705fc563d347c338d8ee0785fd566c0eb3c243b088e815193f4ca6b488e81c87cdacc5bd52cd9b533516a9bc8735afb5a9cb54ff5999ca71619a3cd61214e1cbe86a680f511e9f73d62afb6d259713ca73e0905cfc9fa701da5f4672d56d479ac644f439bd07ec62d90e4f537fd667346d4e3f09f6328f36025193e7732d54e89264971fa160f510fa648e4bad41f59b554d0deda2c325f18a645f5ab4a1b00a2c23ede11cc9ca6cdeb94c5fa75ba0476b621adb547e035ce8b66c4f5d10fe96d02a6cd975ac66ce4ce38b44768e8dd1ac76d9ac1227a2feca7631696c5f07dd)
(pk 7 23 0x732b915479c99814330b994699f3e8da74b6010a946cda8f1550e6b088f56eb3229dbee96613f13ca3c83c6a7388cc9ee997933088b55665e90edcae1513cf95bfa7d1de18b04f86c25b51f4e3756a8d023907c5b4d751b95d0e1985c5b5f1ded89e868b921ae198368dcc81d3a6ef7a2d47a0402d52de3866986622b709f1b2dcb7ff0cdc94e49cd0e3f27))))))
(br 152
(br 166
(br 162
(pk 7 26 0xb2c79271ba1a798104949e83e0b63863e553704c6ef28be4a4fc34936bb96ea88162a2571e7f2503ae50ab34938721cfed643e8e31d4ea27f8dd0d03929ad075a394c335563bfc67190856599247bef406cf29545c4e2a8479f42cc1409260ae248117f9b8f1a825bbab21c5132b728e76dbd6b0d6366a9c043d2378735b5ca74361888e85b56d1c37)
(br 114
(pk 6 16 0xa3a6b3b1bc77aeb7c53369c37c3107ebf3a2e66be87f9f514a9ae1a1a49b6ec636e4abcd6b1b34ae563b6d12a9bade2e1041245f82573b47ec8650c859a7f43a1a01e6fc700f15)
(br 112
(pk 4 8 0x66d9641ad1d22ef6acaec7)
(br 102
(pk 8 33 0x2d6246f36dd8f45fb1ee4da51d225759816870731862d7376c866910bd1f22f38332931a44a3a3f0c7f9f1cd342bf75d651c666303c9231c5ccb2bb36a3c751d169fc2a85bb8664371c8c934b18edd725f31d1f6e8a83b037e787368aa7f39d16273d42bfea345c6aa2a55e43e3806ca4209dc3374ec22ffb9c0f0feb53ed589dde5757c3642eb98f2ba5fa306e39fd08854dd468b5110d7b56a3a9145daff4873ad681ddec7a1a52a203d16b76bbb63e2964ed17336631eb14c7154386721312ba9007e6d444799b8dcc751498539bcb8aa295a434872d596b90ab7cd47373e58a109)
(pk 9 28 0x1fa2d6e37a15aac3b9c56d7433ed4ee751b5d6a86b321326f9b5569b1abcfbb215514921a1b5cfd47ea0ead4816d3e9daca5544af6b5ae38d6a2ee58e1b3eb74c618a49f65618c134de1618b90fa7f0e9bbfe43b9198ac37e3a55471458f74be2c6fae76aa7eb2817da7dfc5143c73fadc5642b2922a2046b3eab3e49a89aad3a8dab6ab3c341639139fb0e6aa37a2a1b158cc72ffe390dd78677d928b8623ec0ac68b319f5dce7b25397c22ff71c543d6f7de9fac926814946ff61228dced6189f605aa9b4ed5e85595cab4910171ba8c09dc1b814d575635560b56b19f9267f1027fbacb8ef547470375b4d2bca386869826d5b98aedae2b17c633ea1b931c54a37f24d65ce3761d8c0f4a579adae150da16dbe1d2a0559cd8f215c787a07b0fbad7591b50e057dc9499f65f9bae467579f79b432c78f434fe6ead07)))))
(br 169
(pk 9 27 0xcb63d9b1f8153eef0aed665920a45d634f77a5b2097a85393bfa3b81db6d235e5bfc971c9297c4a77013e90a54ff0292e2b80d1d2c5ded27752d474023b9fcdc25dc8e5debe4f8ce2f8158f0315ac90804fa645437abc0a4bae52159459668e9dc588a974f72d63b9f8e42aa3c861f1ad0a2c7eade57cab054054ed2fe23735b933119a4af720f8cc5b536a65bca584c32f4ba1796a1db6af9b4ec1783fab51cb7a0fb4be614b6b3f8249751eb276af9cd7bbac6a71988ca7ec305481522d233b128177946433ed5c1f3f069515e6e0728f352d9e45a658a2bffd8f5789cff8ae29030b641149385735326619af4862f5a8a3e1cdc37e2abd17f41ff066a5d323c9fb6f0fe7d0a81018aebc5a352d89d02859ecfff94a30c5bc7b90a7ec86b6af40bf98c327f5ca8b2ba3686d5f4ab5615539088c669b9fe5b29cd)
(pk 8 31 0x4a0a331b90a991190ed6d55a83f9ebe997d8cc54d40855aa8724123f83b5f746b2566c66210412da0a9f87a320c350d7568f01d08b1a3c40a51c9921d1ea2d72e9d8fe067a03c7813f6436dbf4c5155a8ff663b2ee96681ca3cac36993fc93750d79226b377ed9a09a71ba63b19aa83753923cff51a045fad5aac50328f3f52129d9cf74fed51d831a8555e53d1e86eefe76c82d551ba8d3dad591e29c5213761d729d70a83d5f4307d7f322b3d23a9a77591ccfc3181d0ebcafd5063a3cbf063dd215355f1fb5654cdabdac7febd9a7fa455f5a8fd25aaf26ad3ac7b603e1e64bf8eed7ba35e28d612c78beb959a3bb342a6547ac697)))
(br 162
(br 166
(br 172
(br 119
(pk 4 7 0x1f61dadff39d17d70888eb22b)
(br 161
(pk 8 26 0x9b9da4be8ecde63a7f3b9e89ca11291567419fba392b4e3bdd5122f410a5d848c59d48f1ff4dd1572a31d499478119faea734f04acc1fec6fac54feb824d3d41ffbc99dc4d39a60f41bbb03a9c3e22fae37bc9a0f43422199b8aa3b097cca4d7a6e0b741f3b8630a4dc0642c5c936ece93a097cd250d41eb153b7541a2a663009399d765ac5d8f08b5559a9d4d02560318bffc9f2b6b124e5aa8ca9ddd9)
(pk 9 30 0x3d760fac9dd964a65c941f0b7d31bdaab1e3b8d9fc84cdf358966b2539729a9fd0dbb9d29d02b133e74ac5caa6eba1ae71bd629d27294cefc7402adf69a76880e3b9d3f8ac1f2c74c33a28d86e27b3d2907d8f196e8192619355ca2a8243de74340c4f46a0ddce328fd8beeb8410b79fc1f04ae546f123eeba2e07a0a0f1d9bd64678dc2b06e632e52743703b1ed551bc39895340a3743bfe37b9dc75ba42b24d10a6f7389d02fe87afe18896481b99fa26241d955888f664c4863a66592a49fe119d0df1b8670b0ae049a0373134cca74673fc169042319c7bb21c174e53a754cbe0f46a0b4dcffcebb4f63be70c41b96b7d3816563b378c7520eb8ee928f8cd972314c5399b98ebb24c0b5526f6418dc8198ea9c5f659fc46a086e19dd0891c73935ac769d59b4a9d3e408339565b2e071a9e75c56a21edca8713946467061562fd9753b2e7433c7648cb9d7f91b6b06714aab4a9f470cbef41206b28763a91312814e9ad637fcd)))
(br 180
(pk 9 35 0x3d0ef41c6f359d0748a91d24dce77813d65c910be7b4924ce67b57891259ee7216acf5e5a3982490dc0ba510a1e580f8f028cf92813b0cf8905ce894c1ff93ecf722f819cfb1e0bcf24b1ee5966f97da41b876b1acd24f674cf2888f7cc745f538141bbfed1ee52c64fe7c30cd4e3b31bb8c13b596729277d28ec4ebb5102a3792d58be2ab4e4a0b438b94bc70f9f58e2a17e814eb4710bcb3cc753db1dbf9a0103715ac862cd3bb5c2bb11c81bbbd9711ac416238cf2403a63a394a437ca6272c86e3d3aeccddbc19e49c82996153be389058f27c6aa07bbfaf988e158381473459e3b8ed6e6d733a08ecb8156cf1bcdb8937f568bb1eb3439234c3c73186241c376699a6605592b3b2e86d1c939e0121bf431e3d8cc87d6f1ec964782c63e493bb538c6518b84f372c73d81631a2e4754f14dca3b1109c8b88b5f7c8b983ab1abd7498cf00b1ec8f669e2fac6b953a116931d18c95b7bb05923d376f807553c56a7350ac6358db47fed4ef8e45de4c5455a63adc88c11d31d4313915beb33ebbb5c49badbe86d7a71cff6c6116b)
(br 188
(pk 8 27 0x21c19a581f6dc71c82e60998a9e6f0b39c6fb94e76b219b4ac22b73740de1d382b9ba146f5b948cd4f8ab30ca9daae684e436b5eec60deb1c390c9cc758ab5369979a2b02a28b587171fd8e8dd9ec7adcda868bae5318013e8c6b1c386ec7b3d4e9d66adcc105c35d5416ecc5d70169d679fdae52869959dcb74e3a438dcc8c13f87c2b0f24c8276d719ff81b89f7ccf16e936b42c09371db918bf5da9a8f926b3d724a9ec64b7aa7924ad8f35c17fe2a8c645db44e87639249a0bf49053bd05f3256f53cf9827fde4c1b8f5ca01521db97fcc5d78537c538ed7428a97289a0bc5495ac318563505bb7fc5559a2eb188d3)
(br 112
(pk 6 30 0xfe0267da4e54d1fe4c4c132603d1b63cf40a5237c0966a799f0ed1c6700c6e1c9c098ea7b11e54fb958ac70819f8df2c555acc7bfccf32df)
(br 169
(pk 7 20 0x207eb9cec2af28ceb2e48b831a4d4b158589dce18c37cc153fa958c13b94e99151bd4b62ae501a4ab1bbc6419877b35b3d9cb8f0c993467008be0359eb1bbc478c15333129cf614c2fe94ad59667c6e5eb12e72071e33903de2fac676b3ff09367a6f3e091bdc152c726b1543563cb93ad5acc5078de76869498233a96b1bbceeff)
(br 119
(pk 4 12 0xee7f52d7598ad0d4ddcf250e910820559)
(br 203
(pk 8 27 0xfe66d71be372505c924fd4ec09c8d4a412dd03139816aab25203c1b8042237bb1260fef8cf81f4f01725f5ae23d729ac64927f17df40b46e2f8c8d455cf3584698474e5339cf4556e8e745d6eb5726dd193bd135b4816b88f093816ba9ede6fd91ff12191f9e0b3c92a7605d8160ac7cf8eea715ac46d0b24c6700be8cb5d729ae1a0387a498de58d32469de9f9e52539827903ac6fa91294ebbd05a1a3233804966e53488154ea9e77359b596ef17d8f06e7d729f359c834c16ea1aff)
(pk 8 24 0xe71e0ee2741a9f1bc646386779e2f8e41c774ca6dd11e21ae4868167d82430dccfa722ee7368aca58a0558dedd43a9d266ea3e933a6ac1eb69bc33e18ef866f3d2908f434df738636e6337ec4566f9386fd71287c1882dd827318aa0945cee99f4868b6307f2700eb2093deb11d31d06e9ec8f626b5daab15960973fd6b1dec8a6cf3f8ff0c52d73eb1b2df3a71de81c4d46cd6711d8a034e4ff9ec782dcf1b90cef4707bc0e7f63cf4a764cc7f250dc1eb56b14305e7814fe090f4de1e9ab3fb773c12c51587b4c77a6f539983709a9ef423e548672a7028374e9fc4e4a1f21a993945307f3d22cb02a74e3ab1e3c977c24cf4eca5ae0915847a7c1bb7de64c090c1ba1a5349982ff))))))))
(br 184
(pk 6 21 0x56c511e2ea5acd0d0de8f604d3429e0c4acb4aa8fd722e1f2995ac88dd4784b1ecf036b83d726950c41daabb1140976e406a42b6bdf018ab1c4ecd)
(br 115
(pk 7 23 0x3cb272d222f9acf25ca94ef0767ef812726269e423c5f257229a3c8bd337e7b07a9f299d06ea6e708f5c232f8232fb92e9ad0f8a37d2675aa03a55319cd58e1967946da3beefad5303b1553c6acf11dfc2e57d58b3cfe2a94a37df03359f698f5a4850eb6c60303c31859230db6cd)
(br 127
(pk 7 29 0xeb79e81a6ed766a56250a9b94b5d9a7fa9bac8b8675dba523d53fa1e41cec1f259227433bbd7603fac508a9a0f319ac01f32464ac55335c621783b34d64573246c8464b4780c31bb08bfef948a9e78faecc7eb9ace6a0acbfefad0f42c2c4931036aad54a9deb8de88efa8f7582dba1187d8eb56f6a24eee91478642a9e03c664327)
(br 169
(pk 6 21 0x867d254dc0ee45adb5131a3e77a647f11e0354b0335eea44523fb6dd81c164aa3a83c6f5353da966b2701f27031533c2bde512f947fecd)
(br 161
(pk 8 30 0x13a771db2c12073d50422dd2c5bbdeb31dee80d9d135a38e76f1dc2877cefd4a38ec9914ab125dbf9af4b7cc1be2f1f3b9bd08991ae073dd50cbbd3a3b455989a83c3e6eed8268676ea36092907d3714f134ef3acd768f88edb57f82134e69872ec394ddd9bdcc26e6472fa7fa904a8b1e197d4ad1cc783927bdb6ed1b3127d76fe0e4d44dedb33c3eeca50a118b8116743e49324ac780fbdf5dbe6ee6d8ef12d5b308f4cc61fd22d1de0d93e46ecd54193a9f25d71de3ea74786311c227309ba8ce92b3dba093c81cfed563cc69177ad407d3a6368e076588eef0bdc1c4863b32f407e4ac63629db51eec31d2c31c7c93f30a958ee7f048aaa2d611a3626b35b6e09cd9)
(pk 8 32 0x32775206edae238450a6b39ce61bbc98453751134dd11e65ce5decb3d599cf3e7fb4752d8f13fd7f5d843a2bbcf4a3be6068d5149ae24767aa283d3a9565d01a0759bf8159abb8b88710e7aa2c7a6e070376a59fe75aad1cde6302cfa1aa4e240eef3181b9bc7362661bc1a8a5eeed98c959b8bea3d458f034fbb5ca08e9ad65ae5dbd8631caeb5cd73d8ec77dd63c8465bc5676b5530bcc6772119b1e73c96b9adca7d4b01b98cde3b6a81c6f21d1cfa5f277bc478a1cd451f0c9a974c68ba50d619762abfffc3fc98d8fe87150c522cd)))))))
(br 122
(pk 0 0 0x0)
(br 102
(br 96
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 164
(br 165
(pk 4 9 0xcd83e395f0c462ab7ce6a60687)
(br 166
(pk 9 24 0x5b96054895c72ee291fdcbb592c4ac847732dc8cc73f4fec513e38679e7d01185fe98b58ecf0090feca8a447439b5a446dbc3105ac8acaeb12166cf458e5a44faeccbc715817ecfa0b02c66cba91c9e80446956790e68c521dbfddf1f72c66fb07cdebad7b1bddf7cd23630ceed8a76e72e51d18b9d481dc74cbe914fd8a4cd0d9621f22f078ff6441ea5f7367d437d855ff5107d640f0d0e4661abca1b4ea2eed640ab6ac18017646244cec60ccac8e1dd9311a10b48f62395ccd633fb2e64c46fa59764205c324527f2981acd0d24cbabb0bb28ecd88675e5ddfd1d88ff629610706708bb28efb66c7a8717ec20711d5eb423b095d0cecc9859f6a09477952a33b2ec7b7c0d24ef9e19fcccbce99e531e8c4b7bff1d8cdb4dd870724ce80e0fef9fec621bbd64165d1748bed62c2af34c6e871aa8d16cf5adedd0289cdbfacf8e63)
(pk 8 38 0x2ce6196f92873b1c98ceb7bfbec163feeccbb77acfceaf8674b63d45728f4706dfce6c531a143145d4d46a4840fd1e57c633bc251d1548ad01eb76699bb203eed0e6f47acbbe66d66a3eb363118188230dddad5caa0a8b14dd3d66c474280f5900a8f41efa29b7df1fe2cb181cf2a3c2f69058559a422359061c9ffe94798c856ea3b5e0b4cf0b6f51e199ba33537663337228fbe997b7459be462b838fec273870085054bb0b3e831dd91d8cdb4920a42ee0af3191df58446b56e0394bb058fe078fe0a070c21f7415c4bbd66bfecd83e3310ec63cb235f4ebdd0abba90540d06307460c75f8f4a8edfd8a18f088f1c86a3c5562a1c220f4c76329668fb117658d4d24560f60cb7df57b741f3951d27)))
(pk 0 0 0x0)))))
(br 198
(pk 0 0 0x0)
(br 164
(br 169
(pk 6 27 0x476353834344deab21551d199cb3d0ac53fdaa318fc4e137752a13d1e5a6b25c06fa86a554759e435e77)
(br 127
(pk 8 28 0xc26921ab838aacb19c0d9eb701b7476079e8d8fcfe6d31863b943d3fc08ae61763f36858779e7f0f87fc2dfa3ccf033992b47c386751e06460746e7a49fb304224558bad1f1f72416cba55a4c1318f24601e4a981a3e230fffe42c7ab831e7c1e868fb575221491f96a1d07a1aff0b399ff7f43bfb3fd2ac7966ae08fd0bcfb23df33caf3a5367846aed2117da70fc05bc834e96b7f2cb563c18f3c60dafdb2c4325fcfb15d239e52423f7d63d967f3fd2b0c67da9fe03ee8b507fb62b2c91fac79f6fe2b918639d32e9edc0392fab73fc06cb7d57429ff37a892e62b56fbad3a7ff50288b1f3bd3aca9a73d1a24a19fedf6dfd5fc3f8701c4677f49da3c047f6b)
(pk 8 29 0x14e568fabd3ad2a3a7226b7cff7d4aa1fa9adaa860449256b1b357a9d0d35b7ca596b445f3508c2fa0fac4f73ca44743985f5d8ceb42d3951d5a83ea5a3eddb32a8690ddbae5076fb66b754d6a74580f7f19e8bea526be711b4c16d55edbe83da5d69286a54a4c637d5e3f98d84464223a1d6b9d4e86adcd60697042f20d0c7e953fc77f59edf6aab8fe026e8f44918fb32b69cf47c92ae8686a74a6a54b14fd392ca37010f69dce7583ea03d78a64996a19cae505a1c53ce64ba91906cca6b516b7392b02e9d02ec1a7a368fb48456ea7eb1742da10e7e2a8f)))
(br 105
(pk 6 19 0x122538f818cd2ac783edacf02d4dbeaffa18e4b142de964c88ce77a2307caecb199ddb785bc7d3f40bef5fd8f6394bb3e9fc6313b1f0cd605)
(pk 9 35 0xcc4f99a1d169daf76167f8aa5e9fd0a52dd2bedd6aa9e8745dcea28b05f4c331177a758f24bbca5e9ecb5afd96e95dffa45ccd807e8383e45d5c927fd2533b738aa178de17bf418cc07247a52035702b1e7fc16dd072cf7cdd53873ebbe18a73efe63043fb9e7a9d127ead42c3db724894c7a407ef2907e04fb254e8049d5707d4bc70fff54b42da19e1123d3e297f63f1990bbd2bca77e58f325890c7b7b48ef5f5e56590be6233583e25dfc780e127f54d35a5cb87efbd1cdf1347acb94a8d37155a5241f338fa7e25df03bed8f1eb4735ce860d0b8b01e07863ecf88c850d6def2b4a1a481f741fb2efbd41d1ead40ff6544aff2758f0581a1d124924c6c71f9f7a526f58941d6b903a92b2237cf48deef8b72551a6ea62a83e3cd3d6453fd9663da9a67c3fd1cb542a2a5ab9be6b299f8f5fc3f21bca1794d9317afb9f49acc4548c58c1d2dbcb583a638c589162956b1b2364ffd42216f4457db7cd683a33bfcfb3ff1e6141d3334ab8b586dd07d0e76a607cc99e5627f45cf82cdebca8d8cf2419b1f4acdbff3cf1be926f67c0c23dbdde4933adc213f86572d51b658c192f989ba4d60363))))))))))
(br 146
(br 154
(br 127
(pk 9 34 0x2cc4c0bea75f13c8da6f17d9a871f816a28dd2211ed1d976a83e3f3aa52d1089885b4f34c0a68fa4df65ad52a874ba484e85d9bea8d0e6d09b2beca6b26a8badd45e551a1a6e810456bfe2d4397c2b97c94177db685ada163ca6ca677e26f9b52205d1779b7a51de1f432f507ac969f93653f121d0eddfff53a33a481497692158c6827ce21cb634264b91b3a630fc163b0fe1d44a5bed589a36422fac59a6fd99bfaa250902b9d2487d2fb18c9726de3f26683eb712a35b491fb497392ed2657985bd910cfde23d088de792f9475893b4d0e4da048c85a4da4b8c6b51981426fb7cb568f0e6658dadf45a578367379315bb32e4a13a6b56e091683b4a27f412cba454da4cacd4ebedd4e68187205265248ba8acb5be0b6e9ce883beb8d658addea27340815d53a7e43a8e2d36f394618429d17eda970cecd2daf94cfa42fb3fa3ccb10d120d42b2e520b6ebfe3f328ad02864bbece6e7d514c856b553602217e1b9a7b56dd7837169ed37436f9cc06d2a51d41a66df1a7)
(br 122
(pk 9 30 0x9cd3cadaab1758ef479dff20fb2e528d1b456a3d9a27651dc1596ec27c50462e66230c50a153cceae53a4ea44599d3b614364d9fbe59a796a84d44b4cf33579b475572c4eada87613aecc8b9e793cd0884ca2bb695522a2e9143b088d8a157728806e990a1b8d28f516a9e54b2fe8524eb115b554426a33c9683e6b598cd1a79b2c0a727736c7c870d79e6d431bc7aaf4dcb456520909a9679b35d8153bce6146cc12f484dab34ddde7765a354b47c0a52a3c2a79a752962524396c68ca46c48caee9128b042177aa5136936124690f7997f90b7a88cba86dbdf4a4ee656247f963381413a3ca79a399da70a3cde053cc9619da8b5568e913ca355f36974a53735615c8d23d17613cc53c6a7611e6d2e82b6b32b38075729dc44a3a7b0a8cb0a35a267b353aef42ba09d420d1e8628222550552bf267263c9290b2e198abcdcc500d88c6e2ba8a9a630d1eafa8c6a52cd2e99e06d1ad561a29e79e6c29165d96774e9b546af3df1)
(br 117
(pk 9 28 0x2e22a112e761744c3689a8a1a7fb39c173b5711a9736f88270a15588dab112f9b1dc2ecb597229d024db7de2a276c482e9709ac958844ba8f8b2962763f43abc932d2344d6604d4d394faa2109d2369dc5c0b8578d5391509e7e8efaa318844dab48a047e5137a182d25e3f68ba54ae46fd3ee288455a562234ad6292877d6ad65aaa757b91db28ca0685797a615cd1c5d0b89a346f5343baa0487a205e19688a35d9bed0fd738b45044de4d02a50d1aea6abc8a689a3badf4e1e79ddc05bfdb7b2e571370bcd9b4a7e4fc4515785c894e215a21a276dd0982e8b958fab4ee0915b369b4a2beecba498bb443b37947c619e256436ec5caf36d91e53605abe9c0b1dabd96989b32ad3154e8b8adcea66b36abc4c63cf219d9e39ea20909b6f52d4e5253c6ca7fb248474ecbb347ca3f517cd)
(br 188
(pk 6 23 0x39cf1a6b3694aa15d8aae709b094c24770e7ce5b362573d89436b773f52e826a73467f57921b770a6d6ee344294cdb2dd)
(br 112
(pk 8 29 0x1195fa3b2c7ae7299a9a6be19a9b9da5e3aa9526c769765d0dd43ad99d6c50a15ce536d155c74973ac36977d8a1495995cd68b25ced9b0b22c37434ea5502c416521a9880b6094c59703d0d86b77aa13726256f01b36a0ea1b155aa7aafb47cf08d9bc494cef1b47bd4d29bcf66d961a89ad299b55ed54a8e72d974375090bacd85bbcee6e3173c9745abeb739b0b9c9b75432987116769765dd45581)
(pk 9 28 0x6efd02df4cf53756e99e56fb3583edf11044f52411130cddcd59bbb0ae0f33e747fe90aa1475c2df51d690c4cf09a8b09b7c8f62083e956d27720e9e7e9cc3d337629dde927373e783e5785bca9165a561b3bd9bd529dd5be9183c19e7bab54167748a9b9daccf7558c350ca737651de847626ba15c5ca33194ecf37d9507a1b3c8ac229b9baa4775e4a21d341683d0d9260b8afa8179b24d9056cfdd489cd0d686f134ca036f947d0d54f19b75172decb9c6315a1cb48dcf4882e267794fe9141b89da466777392e49a94e9750d82eed173ed91d82f0cdd318262ee79bb5e91cd821ef43a69c9a9a2e91234ad9b5a505de83d9b435cecb0289d5e52094e87a16b759434dfa81702e262b19d228bad5d4a6ad59430ae98552d98a50cbacdf8b68fa7e1b7767494b32fcb3fb51ed58139))))))
(br 163
(br 172
(br 174
(pk 9 29 0x391089a15b919a7df6920ac5d662366862215d335d86b2b73149db690a1f0b3f8944a64da19153ec8a1ecd08d2e39e7856ec15d5044af1532b1ec5f3683e2342af6c543c4a331182d9aa52de5f8fe17fbe9502dcc946f46a1d8c7733cc66f92fd0bf6215862e4b3d245ca5b4fb632bd946d920acea26b45caf2b4de182b5792efe252f8a8eae44a64ca17d657a34ecef4631dbba49fe4e9e4b82db7a1f2a17f4746e4fa1eb19cc5642392fa53e8de76b132c6c3bdbd666543f3c37a87d9bab36d4b343ce6cd17ceeff3a25c567a5d290f4a58ea7c16af08dcd24bda14c617eda11c3fb34bb99477cb8aa43c574659923637f166633bef9be5f349de5436bcdc9669f17e744ffdacfa822275cec6a242579592337368236658ef675bb822fe08f54928eb7d48da79b91cc72a50cbe3ce1e25dad28ff493fa7b57b7f34cb83e4a35bcc9bb9abdd631856d32443f36559670cb3df27dc84d0468e94765cfa7)
(br 96
(pk 7 27 0x3ac5c5692d54360361b948ee9f7317c7366db487e72872a5752a04574a544d4d515949bc40b90a9ce4451f51a9929f5cea3576160a4ada59cae46952e6368a8566f29b45ae3287ee8a4a7796794f1a6ebb0c5d5226626e8c9cc2a92b9522eb3d9728df0c868bb18cb534a78d3b3b81bbccb199390aeeb36cf116a67d2286c5755cbbe7f)
(pk 9 28 0x53f6a6b4909dddf4e9f2cf367da490bcc2a6539054be6f93a1f3362a731a46e9d3bd66c5f4fb565446d89da9c79c9244541f6aa04792fc77cd99bfb2cd4148ceac658cf9f666e7d17e5102a466653373b961627e74d70cb11d81537b49d9ace9e58c3d633855b44c566221bd8ef4cc33cf9f64fef9cc2bf7a082d576f0de46e8cafc5c6e3cc37b768cba3beb86f731e7b78ebeb3a39493b919dbec2c6510f910d6c4f4e69edbe8dd374381320a73632334977903d42cff57d0f34fe374e4c8a6b3b935cc46676a339c56189abab4a4a6e6e9da16b9fdcbec0ab31d45babac9bb9dda9a5a9a909d66f32df9b057ba8b3779d94117f1dcf63b188dbcace614767f1ad120fd21deeb69e82b353f9daeb341eb698a310cc6e379fd4d6973398a1485b78cd3d8626d277ab47534b3738636acd6acd24c554dc43ba327f51c3c76799ce1121498a4bca454ea8ce4d50a43d2cdd5cf)))
(br 202
(pk 0 0 0x0)
(br 124
(pk 5 17 0x40b2c46a73ba746722b394edaec2cd29328f479730b)
(br 174
(br 68
(pk 4 10 0x59b54d51b9e61eb3537a736be4335e528d)
(br 188
(pk 8 28 0x3139af2a440a4ba35be928d83e1da7c4d43e9c0a6b1bda3be56673f6956ad467d82b7243f373c96f02c47887eaa0ba721e66266d8ca73d6fbcc67bb3aa573546d1d1b48a35024b7815d6ae46c569f25dfca7a3c668584d7611eeb4f8f5be64138ade67f151c90beaccfe9f7d8cc54e9ed0f0cec63fb9b7d288f605a9d9e953966be42ad53509c4126f4d02dae18f324bb772933cea64104fb52ea2aa053705d53d8a924295855bef3335fdd63ce1d7c2a349711b2de42ef84f9a138a820beb1d58c2b7323d974278b9be1551c112a8ebaab3416ef437cf84d2962ad63d0ac2b4632bcc853cc23d4a18aeec39119ddf466452ba14376de05458cc4a51766b7d3d9cc7a05cfac61ebfe289f2b66a1962f33baf1959adf39a19ac7a6a5f)
(pk 8 27 0x1474cd868ba3762a8f08f468a78ac94af9b9b4a4dd4b908cc11135fe4fca9e51a394a4e29e3fe8c11395d274cafaa76ea8cba4a1058b0f51e24cecc93e5f1cb694676e615974da53c6e879544999bab0c3ceacdc868d797561e69549250949a5fb12ea2e62ee8c8f37b98ffc21cb6f495986e73d5873425514e6f6d1926e2ac30ac6f431544d75acdac322f95d8afb3cc231b041779e24c2fb2a1e86423b829b5b7a8f19398a8f336c08736149b551676a42c29c573e02ab84784d43fedd624cbe3cd4f0cfb526ae6e16539e9d77d1b63)))
(pk 8 25 0x2b17c1b8ae5190b039e18a0523c2fead4d2b09b630d6373b894aeb53babe8c343d8a1a8575fae194ee696343db4d711e5354945e4cf762446f1e9fe608c546d59cd8a0dc2fa50c76331d43cb1d385f527933f34ef085872632c1afb5185946bc9d036338f5b78d89885b085672b8ae06ca47adf7d82f3e43cf277bcf2437613bedb473aa86d3bcfa8b5c0833eb18ad377da44ec6b9de7d44da036fb27e9e1ad5c321d793e6d0af79fcf2d5604d5b9c16df1e94b5c174dd9edbdaa9b69b478156698528b199256ad46319094a9aa30cc10b3f9da4c9f159b54f97)))))
(br 166
(br 120
(br 127
(pk 7 28 0x69f08543c247359959d429fbecae33409e44e9f4a92a8d89764509d0843d5e74673c90b0eb9ab10d5cfd845540818cca7726b10be03a74b0d27e37512307f3b960353b7d4563f301995a90d08e297d6b52fb5de5228d4fc2fd12d6c49fdf35de4df0fb4c4ade2ce1fa8e8d80d3e854e37e9ca7a2574a27c413265d3babfa7d197f18cd77de9)
(br 184
(pk 7 19 0xc8dbc1b4a7e9c23ae779318cfe26a47403bf49f8b82eda276b9be191b7ebb9675df6af764fc7d849f27e9dab1bcec09aee3505c06febec3de746e526be13be9e1a2767dde573ba9e3e7f8643a27db1)
(pk 9 32 0x570cb3cc602db7bc772a9fe053f86698160764a5ae02711579f06e2ccfef99ea387f4c5527cde3bc3391aa363b990cebb56625fc2bf427c66ecd6c56b855dcae378ceefa5877be8332579b8b295390aa454b028aa866485773fd0fc27d02cde7f95c33aed59ae7e7f0a9dd0f8f90ca79f449d51035343ec436a182e0cae1058a188adf6053b51af27c9f4acf28e3353518ce05693ad0bca03407f67dfcd37a719495596ad0e4232ee7f0fcb12315ddc84b13221bb0dd5e5ef4afff10ec4b14232e4eb2bc6c047addaf4d7878ed0c8e1911e5583f274188aca1a558cb6857f28075ce7f8374ebbc0d1fefff442fd7652422382c8d1f6245fb6f5883d994673fd443f4e9967de56592814e6f61648d0c220dc4736bca43a203c9faf3fe3fc36580d1f87f0783fa05626443ad5d3a06ff9fc643ff280d48fd0ccef445717076138599a2d4c268aedd0a51af43fac0b23e12c5cc07b5edde77f58db233a02f55a31dead4c42d5d101b4e09d4d0fe191ed97f4871709e3ed5b144d1593f4c870ab2c496708daff09feb77fda251327f2502ef8cb19fa2a5f)))
(br 174
(br 108
(pk 8 26 0x28bb27e9de4c553994e225649fa5897c49d92d0ae14761fb3476846411f44fed73ffe962d7c4856f32c4475e962b4551d82346bccd491dbcc47a7c509c06b545da8c1656112f565bed7578efea151f1553701b1dc5ecc5a79a151f7fd4e7f2f50e2398c79d20add98f6631949f3347cf3a737feb6966599388edf66b4e100dd8de033eb68f564227ec8f22e550fe6e1fd11dd8b6f610b8a3f45f39b5cfb05a8ce627c23184edb0f)
(br 121
(pk 6 20 0x1e66d1fa4922579f7d39328141f58daa941d1d3a51c4e23a1e9524c7c72333fa8b7d85413b58ca3becfbd653b88e8799)
(br 102
(pk 7 19 0xfa492c9dfd59cfb6f613eb2b2e3d4dc76c2d20899ad1db6e159a2da50e27159b53e189cc0a2fb570f1e651fab33294717d5c920b0bf84185a0b9f0ab4908b3866cadbc56b33ec910439859d9f5250f4ad999405e6bebadbefb32ad1db565f033ebfd8cc577)
(pk 9 28 0xb305f1d9827ec4a102e75c75239a41d66b6f40acd3b3e66e927f5d5e4f8357275dcc20a1f9e4e5f55e8dcef2446c20e68bf328479e6eb0a9476de79488fd0f02b49ddaba25aa71ab3d384385a96f2d79f68e4397e43ccda487b1138d34e92d1d8917e3346eda3fd69156ab214edaf377028553acd13f4f67f6248cc35c246ec6a71fd9814835b79b7bbb2efe4e99b3e7f93b02b102e480da6e53105d893c8478aac3253a2f8aa9bb0b2e913fd62f2b7c422bcfa49db57f42aa3a0b85f652748d26337ed133414cd1f9e6c7b05cda657251af163cdd249775396ca86d3b79a2e9ba895c8a43c379da9c068bb6cfacfe9ccfe46ea25f1ff0807f5ab4dc5528eb522a3e7f02c66e65715e74208fe4d17ec63cc7f538bed58413fec69bb14ee85df3ea7ec8b19f159dcec0adbd84b180db50f693ba70b1a4e7dfc48ed3b9893b258ced249fdf4eb49cce5840adbd5e04a74f9dca09cb69242c4d0e614da7f49af01ad27dbed98a3b4ee63697c4629df29e1eb48ba48aa5))))
(br 180
(br 102
(pk 8 27 0x4e537a0475b7d9486a74654207a1b6fb4a19394f39e329673cdd86f5bb7c59c0d9259efe1ccc66b23d98ea6b7ac8ded26d63dd0436a12477c2aef517719eee2e368586627d70c67f58b5e0f194cf31916ee0360b41e72151bd0384a38ebc25a2aa0f4e8e681d2f84eb69e663210aa2ec7b58c7cd7312eceb6f98cfec22f94723892eebc86c435b49f5a8b926a2e71fe182c372479be3b3551d11bec1651e053bf421f582dd908ee7419bb37acb7790b4b12818d9294718c77be6fbf9f63e58eba49aef37dd8c18dfd3a6fb2b5c2ac7b1b5dc5f05)
(br 108
(pk 8 27 0xff2572b6a55926368b24c4c1624f59b2501b5cae0a2c57ef46e9b923db4e455331cc7c931709da55e0591d3e6d01b1ddb92a3753857de60a2de63b53d893e1fbce183043e739d8584f65175793e221f82d0e2c2e9d02eca1fab95f0781fef39ec447fa6f879ab82c27fb2cf3656436b34277916748b7f09c3e3bb121b23a198d846ab163346eaf05becf27f1e86d1e4feed1bd9b7ce4469d25cdad2c42b5389ce67722f3994fe421119b584e9ffd09cadbec25f)
(pk 9 40 0x1841fa745bd6279067d6f2b5e7cfc8362aa0589b180d68e8d99405cee591f3d27cbf57a182e51fe862733ea11098cb39237db4047ebb2fa0f0ce4417776936f17d62e42f8a969e6086498237bcdb7a742a331dfeac7ecb31f6cc8491e41b589b7d356b797ef2967aabef406cc120d5ca6b65dfc15b7dff45c09020b76af27db47e034dbdfc3cd5561659db05975ca6b6ab4e53966fe0bbbc4e52be745f3383babb688e5a767d949ac6ba5a3f4eb1228cd1761591dd94931cb0a8b2390b88d84b5f6df5141e86c8fc346b776b88f3e034528a0ffd0faae93659cd3a7854ca2b534b7123680be9ca388c17792aa4559a1ac49dde6c1a5fb4729c6333925fd3b9b19414811cf5eb13bfd82eb76f8a39388e7307d3a3eb485f4e7286d1bae50282eda4f99c8f9a3f388e8a2921b30b977ddeee4c4df3689f8247d66a735c3336296d5739c5453cfbf94e36b47fb47d0cae2711c176b9c9accc05d6677f6c8305cb8233a768e86152295cbe0edaf4e8f9f5b62cfa165bdca68e5f2b9f5e7631cd0dbe7f35d69ac7f2f9f55c2a778b81e42d1bac6b1fb4e88e9d0d9c8f34ffd05c2a46eb1bfc92c85f0b05cdfb19ff0a5)))
(br 108
(pk 9 27 0xeb2759b7d0eff8de13f39adae735b8df19d98cb34c12ba755ed7439d64e32e928f0b5613e28f30bbb0fd65b45afb1dabe7d9b4e15c329d6ed761579542d3f8783cc2e083655eec3f76a3a3237863ffc51e62fbfcc5ef02fae2a92568bd83c0bc5d443cc2f0c6bfd05e3e05f09645f66c8bb6b9833acc2e332d19fb0de19925636b6f17dc87ec30f168f343c936a1d391b431fa7cb50eb71ab7da2e9f2396a1d23da486daaf30b55878658dede6b195d9e543f379a167d43778acae9d7db482686216a792333ea102dcd0d9fc1587b46ef254ebb43a1ad37c1664cd8788e28c7eec474343dceef0cc16fa2ad98b417371476f9951d70ccbe5782d463b8735f9d45244713e29ff5102e181e0ad6a8ce603dceb75143c4e6febc5ec408ad1ac2c5acadf2f4df7db69861e43e1c0788e63)
(pk 9 34 0x766bac51727dca1ac6b33bb0ac9f6ec2dabfacb984775f443cdcad6de0517c7fc56239b4ed0f1e548e7632c70dc11cc890ddc2d4d18342fedab10e5526d1c2fa1d0c07dcadfa721cfadab22f968a5c8ad0f05c3e023ff135c127dcc2c6722a6eef6f86786b365c37ab817642da72fb479d1cff41e745cd396a2e1159b7d0dacd758a48a8c344b21f7f2c9262f8221521a6f4289d0f8adbcfa7617ccdaf85ce513b4d6f24c763186c632ce1863197ead368fa1caba7d94eedbc2c0a3188e03cdad5c1e05c5c19aaf850c3698cf311e7c5f0b219eac545ab6babcecac103bf68b345511cdafe27dab7d89d87e87d51d4ead510b17cf34fbed17399bc3115b6f029fcda31c3c769f36e5c17d1f4340a362db11dd984eb287668828dc5a6afb0b3f9aeb71cc2d0e885f80fd5b2f6332368959f47c0b94fd9f11c9f6d02ac5c9f75d1729ddad4482fb17b2c4636ce83ee086d8fa28e4ce77117fb661639c21dc2c77af367288c576492b3255b4a39dd1715b6f6159571d99890ec33d8790b736f852c216b217ad4e4ee2b4915205ff363f)))))
(br 172
(br 155
(pk 9 29 0x79237c862d745b2dde4bb48237cfdcf3f86a5f27f365958de63cda5b48481532eedeb2d74683e6d1b6366254cc9cf221a8ff37f4cf4266e2e199d33c8d6629bce7d6b0c422872114a9acf4362b1ffdde71bbff8b8629edb4eb21232cd5e87b1a70c67f8cddfa43f53e13fe251aa1bba455aa9b48c68d4e88ec6537f06b21231a80d51da721563b333796b51906596b58709fd29e366784d4da4c66d0d6970d44c16cdb5c35cf0de3191ed9618b15024511bec68474b3aecca76308ccbcc53d9ce91ab187cfe7a29128cd88ac2f0ad0b4745d6625f362cc84b38daf7afb4ec51f9de13318ac6f2299f0e18b82328d7983ce88a7a1d5f625034e3f489153a7f77ac517d2198f5ad64d384da4dfb085b3282a3bce8d4fa9867a41f1e70e7918c8a6d236c7f6b5118be6519bd8c24635d3154231302fbc86d1d328276a9565c09e946d5e0b47de67958446874f69536a10a53a450b60d68e4d8ce95cd9fc11bcc679e27f3d0e43f4b1a1cef7999cd0268d0c47ea637b14f22bc1f46d8ac28ab4a8f896cdae9ed9665f6cd16695bbde3acdecd65ac9ae3166d66fb79fd15)
(br 167
(br 127
(pk 7 22 0x1f4fe7d3efdf5be642b54aa3e7dfc9f67df94502cc605991fd4e5653b986f4f9a1a73fc91fc53fa337c914a38c6b519fb8d8534182c4b4fed6a31be57b4aa3e32227d7dce9a7a4b82f263385e8dc3152c6f47cdea769c9718c648ab5df204a7a79a21c33ced382c652a115ab4beb3594fa912d77d9a5f)
(br 121
(pk 8 24 0x73df08dfb43416a30b7c3692c7b43a1018cbfa0f45c6b3750216cb52c26b557c0c070d2b1becb0c05b7ce665392b228fc4d4e874f31d3fd30971e79b45d0216657d4eb2eef6f816a68166ce55f42bc9ee91b934fe059026f2ce9c187dc36cddebdad46f66c7e729f0cde44d48179068f467059e6ef31ee37ee9d464540af6469e6e413faa53a77e785226fe39953bcc8ff0c0b65e7)
(br 225
(pk 7 22 0x161c831ca04de19ee85672ca535748d9ec07bff7f6f22b24c554dd2a3d519c9813dd9272812680637a1dc97c09b16664ac1a0359665f7ecc378a58e9c9bcc0adac23ba3d3fc5d2225f340dc8b66bf94c3a719)
(br 102
(pk 5 18 0xdd0ddbe814dd3acd519ce56798cdfacaed5f0181b1c9c88ed020b399bcfb1f1dd343)
(pk 9 32 0x14b9dba0fe6621ffaf69571a811df36912d72c504ae982ceb6527f7c93deec5f29e681b9492c30a8163d12f4c914ad2879d22e656790bcce473a7c1637a966c1ba82afa1b4387f793ec7e48f1bd1b05a05e56588ab33be6cffbf9be5f5184d5d4354a7418767add7782c92cb9e298ba444976fb1bcf34eb359ea0d337e187db7facfe8f7a66c16f2854352868cdeeab78cc1bd5e7f530268e8486df398d2368c08e9267fa6914a67cafd3adbe3e6999f3e33903890cfe64f6df37ad1df30bdc837b92fa3e9d0a79da54167260fb295b2c6eefd343291f4ebe466b34a2fd365a1d4d42af8cd83f1a79897817951f3b9f666497dbf94d7310b90ff1a2b9f488bf0d8959e1360d51a47bd9a75bbe180dc7a1625c0694ff22d67894ea34eff28973ffb1279dcc79f930fc978207c0d926be73bbe967d469946619f95973e058f3f64a671e57da5e1a66c9bbb15bbc7653d24e68dd028b8de33ef924ed0a2b2bcde3345c53c7e73a67d2f851b58f34d29cc7f1f429ccba2b698b98b8ea3732a74aa9bd7cc2f199df36d1de51e8d797438ee1f0e4c2e49ba8d1fa6e676fb901bb835f0cf2a9e6801d24c26a2ca79ce7ff6723d1dd3519ceba8690ddf6689a9a7)))))
(br 119
(pk 5 12 0x235aecce737b148d7906ef4e9297d9a3392e0361322b21)
(br 171
(pk 8 36 0x738cae742845475d99a4d9482284fe58fd8cfd28ebec9beb6de811752987fe05f9ad60a44c7ad1cfb973ccc56b328af9d0acd726689a3225c2a243a4598c4cfe715b74650b0c85063aea2dd5303134d6759bc8b57d4dba525e88a05248566e6c59c58f8af7c66975449a8d9e6328677716294f89a827dd72f55f517fd3d916d6956e820d3df25574cdf276609aca56313f6cd3fb7a25679bc6dfbe7f51a34562fa89bd6e92f8a3ff668429269fffa83d4151b5c42bb2467bce19b7fcc6fb75453d8ad9b671f3ed1d0bcee3cd45baf28ce7f7d9954d9ae48784fa2b2cddbe6a3a770a2e51ab352f345bbc2b09fd8f3cd28b75950f9c4d9d6a373b0b932bbd9b458277b1ffedbb0a3cd663cf343dfb77e9a7)
(br 187
(br 158
(pk 8 26 0x254d58485022b6288dde7993b630d79cfe58941e71f5bd6b672572967a49d3fd8c79dbc79b3e1cfccd8f3959ec33feb7b09eb16c8667f628accdac6f24bc599f0a11124873d8a9ed0a2298cca9517c2259c89fd72b98972289792facddec9d275a38ad9766ddee68921673c5a503e329cefaa6bbd4f6817062cd59566ac685618671d38e9e5ff9a5e6812c767250a67c315a2ac3d58c3f63da8e836288c6f07ccc0b15902bdbe4ff8b9a15b982358cf3cd110ac22c54b4c19ec627bcfb322dfc31e414092a54ee85df0a7b19e6346721f55ff778ad6215a4a8c16773551054f3c458533f483fb1e59be033f468bea6fe3fb5dd6ef11845a59e84a6b1b55cd33ce746bf9953daf62342b7c22cdcd8df455ec5f693bbea513)
(br 156
(pk 8 25 0xfff394d597f1ff54a69479a177a977909e63188cee0b610d7e84d4fea86b2219d3234be7e469ce06ff4e12c9d2298519628475d91ed211e8d1eb55047d33ff23a69e21561b895267fc947ae4d9e6be28a794c0ca516ef6a95863119ddff3cca5f58a6a73ee9ba79a15a4467705be974c93f0ff646a4925e7632c6cf4f9e60f8de8711b4b293eb18a0def5c91335a93f0e68fde3fe6f343ed9b1ecb36791ad46322b080fbdae194d4be269e6773559f8d0d49f52b517d23aa3e9a926cd3bb5cfe653232b1537244c81b3cc59f7d822567f6a86a06a4b3d7c49639bdf)
(pk 8 26 0x36782cf9cc6a72b534167739f5433aea23fd3fb1ddcee64f63f588c4ca4f70c10ce7674e1050d91b2b188c9144353159954db3219e90ef61799b7416a2505ce7e31c59af8a2d4fef29d428459bcf5ca339cd85662cb488c6ca9f022b56ee7b5ca28b0c71ed974d0cdec95025341e88bbcca318ab3857bb668b5ca0c18463535e496cc1ae54fb750baa599958502dd18e1823a732a7402fc48f4d4186535228c7e4c4b0d7ca7d6a045e4be1f375de917ae6b87db306d7353219950f5c9d8c4ba2c22338c61d3c2762d2efaa3a4a6a268704d69de4cc745f088c4237d17dac117706b170ad753be10a7cfecb8b19088a79d0db156ac28558f346bb3cf479b743e6bb3ccc969)))
(pk 8 19 0x19a3ffd93e69e8b8d756cca67f8557f7c7f66a10d7480c6acd6986c10d9fd8479a6639337ef9c03213d518c64a9fcb2c420ddf7f32739587d5eef8850477c9a2b5140a1cc618ccc31a7f9cfbd2032f94e84a77337f35484fea8633cd4ac89b4a9859a94ab14629ee474e743b82d23507c65fc26a192038673a1ae0923a313cc5ea937e6b7a7b61428266288b9c564a858560b91d02f0966e67fd66e707c18e6e5a713f9e063377a1a2dce1349318e4ee31b348f6d717bf52586986319a2c46b2b366b9d87499ac5429b))))))
(br 182
(pk 6 16 0x12f635785a4564fe24e7b57ea937cf05caf3d5cab31be9bfe17d740b8b70b04a6cfca64e05993b51)
(pk 9 32 0x5f2c6af0b15855f6cd3373cfe0522c473f39bfe0593b56cd89b15d18b1bfeeb4da4ca766abeaf523fe9bb22bd995eb264a7dd21f545bd8c275cae76e80dabc4d06ed74dd467286c2ac5251966c2daafb29046c8a4ac4cd51580ccb344e58cfcee7f4bb2e9f5ca8b51b362a84c56fb42b55371392b740d654bfe73766790e26ba16311c635390a3547a8c5f0b4d963dd257da6e27398ad6566321587964a766a6e0469e27dc907accbe5eb36b187aec1a077cb311f0c11373c2c2a352b3ca8f191e9d91dae1f898c8f1f9e4fe76a31e8d5ae47d5191e3f34898d75547bac661c172902385be8beb3690a8ce684e1e08e156479485a507d3f0b238bf646691f7c111f9db485466292c8f296a8302c47598118c3f3c83f7f8ffcd4ebacfe6551ad5f5ae9b8934fb3486493e8a470873655ff1fc9c7dd757237478c8879f97c943f136ec4ce6094ffa74e95c648a4751ef989a7f01b28c6fa85597fc6513b15ff5397f7c7f53b354687bec6496cec74cd585814e53e2728cc41747d1a093b9fc0c4c872f8fd46a72921c16a72e92ecf4682e3286ca5d9a75d0d1a85495ba2b59822a70a9f4be8f9cb76bd9b40d1))))))
(br 154
(br 127
(pk 8 25 0x1b4f936bc5d4b6cbb7fe815f649b9c672b8164aea0e2ba7594876fea8952e2d8b53685964f4815b5128c390f8e1ebfcb5110f77fa816339264ba347a6536b59ba6f6ae78ef18f57588daaafbe47e0fd2e391bbe872dd905ef314e591a0a318cf59b7dff2dbea83659412039dcab8d76378fd0fd6d5bfe332dbee3be657228cc7e23359c2c0719e78f346acec4ff24c0bd231edcc601e359623652cf38da37c7c8d05dd254b6f2982ef11a2daa0965a6e0503c9768da2de782dff5b926e702a4d10942d9e6f42f697cc3fb55bac4c1b2288c632cbcd1f09eccd3cd6ed02a113)
(br 117
(pk 9 31 0x18eed0cba16093fc7ad55140bb4d687592d98e26df7da3603c5c039418b9ba16a2522e899ca8ec965b695e84774b059ce49751d359bd07d16ef1190b2d7b62a365e8dbbe35428e6c5db28442cd975eea5205e6cc99bebd2ea8a507ccb07cbd46fd85e599b50e39b2dd2ea2ec5638ba2f3ac8c4ceb3fde42df3db46d4a67fdbb58b2476130bdba794354162a4dec3feed0e8bb1cc9a52e827becdabe17a4d880599d29feafa1bb5027924c1c9209e781c315bfa4321829f2467292489a0456ef6de86ec4daf2bd75da495b65acacf4845e9af7731d0c9b927745fbbc5601dd8f48a11518bf779fe096aa9328170d0225877febc0767c7d643acff5125f1d965b4d6f67a3eafa8e9bd68f62655d24fd99b3b2e85bda62f4f65bec0ecf31d23daf7acb7a35dc133b59bd81f2ed998f17204cf4afb038ad07a1a679ea34a55f51d47db79c0b0c77216776965cffdd0995e0f8f4c7132dbd3df6516977359ba00dc71304d6cf20e35a15d28948ff87f443774a59b3584d7a4dbb41376ef84bbbd50257c3af609a3e4d8fd0a42d2fac7eb2bcaf6ea18592e8163b698c3d516e9ad972bb7d5ecdb1daaedf1)
(br 105
(pk 4 8 0x679edf029dd6acb51e67fd)
(br 177
(pk 6 19 0x288f40e6a4da8d0d02df28edc8136b4f5046dea8d1f8310b356a44acb4a9c9a0f25d8f4ea182541512de38efdaaf)
(pk 9 27 0x1d94a192bd7e9d4cf04dde7d7ba90bbd96953a876175e3b1302e059b4bf493f61bd025d212b92ea3b3a5784c25a43784c0a3351a88efab36d25eb2d9827e516696bd240afb1ea8ebb5a9262aa040987513e92b740b1a51491e90a1e74af4b013eb9fce0621359fd66c225d6e8ccae4bb4b9e3e2bc7aa69fa440a498aad28bb9c1747843cfebe23e89e382522e8f7934354b867e51fd4227f947c39f514078165524d9b3bd02871f80f1ebed11744cfbba631285718ecdab02b3649897a85bcadf02c4c8367f83bddd1367bc4ff2baea1d8e0e3759e1320d9cd170b3750d740af104f1c9751e873384b458412c76a8f427871dd7432f3ac50b4b51ef2b74c3dadf19c51505be2b13815377d63bb65a3ea58c6a3c12652e8989d09ddd8fc2228984f4b2f4c21365277481c53d62a3cd68131f0c5d33b759e161bf9ff5f50dce8adf623a7f982cd89dbb25e233b2c9702b1e43319758ef2a966504fe5b47766c77f4860589838ecf55f1bc77f17686381118379e9db369ba884d2a6bea67a1bc63708aeeb54946e6d9d103f562a082537088c635dfb35b)))))
(br 160
(br 185
(pk 8 29 0x267775493fd0e8540a9be4c9866cdf7fe86ec87a4eb1f45813bda9a35f651e533b324566ddeee1116f4e10cbf94d750f2c9df248e3f8e51f7cbc1b42b1466b66b51e8b2bbecb5876275099f82480f503ceb4cf2213f9f92675aa097da1c9724adbe4d633632c62dc93abb27857359c939d88e325d53798b1b5a4bfeafb560cd8eca9807a66f3ec1ec529e1079bbfa936e03495ddf03ce4ef845a5635a8375caa3d8545ce5b518335f894c0cea49a7cb59d2c6fee766d4749c87d51f824b619993b9ca8f73)
(br 101
(br 191
(pk 9 25 0x612498c9f0279c4f0a7f3e240ffd6aa3f09eaaf58a09904d1806b784e732b4f763addf04134774dff398fd1731c29d4b7de391fe93bdf4a726ccea6b1ac06637633611fc32cd6e0f7ad7b6b6addec2d3e23b4361c7326391a5d8264863ad5a0f08d061ddedf46d1f469aca3f104f1de609d7c017d5ecca07193f9d49e64ceaf33ad9a8a9b7ec8864384a8f593fd13fc07a8c63b91328e108fbcc07b98936eaa3dcacd5ccd94f408c74aa2e31bc497327f434eb0d31cf54c24a8992e65ef125db7ce683dd5cec2b20634cd6b279a8ca7897ef3e865fd74f5196dd7eb7833c5a4d6c545c2678f7a3ee77d6f9cb0b1d0fe4cd2a67e6a0241a8a05de49b9d1778a143ccc619f15173c31f9fe1dc3bf9366f8080d0fa9d749475f0ec271c798990ab7c30d)
(pk 8 29 0x18a349916c468d9a781e13590faa2cd3deec76fbb31caf472874b47d24b3189f651d98f44c1310c26b66b257a9a3b36e4a3f4bb3fa2d1747f9c6932321ba7caea6a088732630a7bfce75ea3632d2c7226910cc9599362d830a0d332ba59beb58bb16eef601789bb399917648bb668b43af8d2cda88191f52f9f0852dc95dda154d3e8f97a911327fae38fc08d9ef90a2eacc9273d6d2493f4379315493de112cf7cd31b46bb47de61fb7d47a824ba04651f7d0481a2c6a6f8ca8f62a3e31b59d71c9e13c0d4d4101d466b5b818061bec5b79985fd8a0c77cdf4288b9fc45eccdadf504cc84f7f2e823413cc4dfa8fd6a095054bb33a89e3146d1f430cefd9))
(pk 8 32 0x130640f3190dacc80ea7be234898233bbdf649f16925c43a73a7dbcd9b21c6b4384cc9f6be39238ed143188a041ac0e0c0d09d982747b4879c3c2c69a84e5376872a21c91e7f5a53b3e09cd71c1afdb221e3564fc7d8759537f8876363da863c2010634b9fe0bd3e194549197c409c24fd98fe35aa017f309244c027dd3f9274dbe984fa8c76176b28fa047e793992e5711a740e6500ba859134aa05a628b2f5671a3f753ccfffaf158c09c3bac92cda8b1a049757c7d133347f275198619a3f9c493f81d9b4f92ed52e9fe3f217dbad98049e2d432a65d926b40ac80731c33cc974f806cd22c539615b)))
(br 166
(br 127
(br 169
(pk 6 25 0x45d8b4a52ded7ecff34abb550c457f99bd21c7f3dde7d07009f73a05ff6068aeca7d8ff1e31b2d7b11837)
(br 108
(br 117
(pk 6 14 0x6fbff4c7edf5b83f244a5b7f87e267d88fab1feda32c39026bb7cfdf7f4fb6471d926bbfcf9cfbedab256727fe88e54f5ec3)
(pk 9 35 0x255170c8558b3ae9e8d9a3af5896aa609e484670bd19cef6c58968ff60f9f645331fdacef2fd1625b09fd7f8068387da4e4674870758f058c5836aa95074ff36b1fbe3fa5419bb7051f3689d6ec1a035aab1e5e84d098fdf178814a42c7bef53afbb30fdcc36f3147c673041ec6204aaaa368a4dc58f5f65ee937a3fac47e4a3312b167d923f7abd4fa0e914b2137f9f68bba7e909f98bca46df68f8bc8b35c2c5fa1e1375d98fe8607fed3e49ac6558660688bff6f84ac5bf8cd8f28e42b103f1bfa4ab1abd27e3fe19867c4a914ffd0590f8fac406b2634b9b7c66b163f55b50cd0c4761134e6c7bfe1efd87e8a33a7de54e85e8f9db7d66ae19a54a7220cc18380f3707b22262164c27a2246d4fc16eb2d55c3b4f8ceffbed6a86667f7585e9d4a199acf1f35c5bc4abcb9feeb2bb156a1f1b466de833b4f5abcac1a8fb488f1b1a49ec648913fa3e8165dd7a47f450980d43bfe5ade33929d63c3fb358b7fe63fcdfc78a25ad8a063705b09e48558e71b2de44c1a59cde817c747f99e4be9a54cc129e3dfc915b925e55719cc17d3fca857d2223fda487573fa99a70982fab2260fed4cbc93332f6611b0fc932e677d9d1cd7a6b65))
(pk 8 32 0x4063329919ad2aeb02ed462055b2e3e03bcc209d89dd7274049d31ab88fb4cecf87ed72ce4f86d0b00c7c84672db2e07f400b3f59facbb6f0bda52c7c67399095c3f0151c02df456a5a549408c6dd3ed943c06da1fbcc0b49c7f56536e982278fcde8f596dbc03b5017f18227bfcd7a26563df61391b89c8617ae26810688b78f3fd8943402dd5b8f44f761dc34366e09e8b3de702c6a7313b9cfc275ab1e2586fb3f96ec8d71fc359df0fe1e6ba8f893a53fa351fb74a6f279994ff021d98c37059cc66375da565cbd45cd6b27381b5b9976eeac4be2d72c48c86da83b2d3e1be8b1653f4fa7e7dc49a47e35fd01189fb3a496503e77a0bcc6657f09c077d9e6234e995f4fe5273766b81b1fd3076603d060e657d53b33f9f416873f13)))
(br 152
(br 171
(pk 8 24 0x9a188f392036e766d8f59b208941cca8b31bbc93f4673f9160221859ceb113b14ed024543dd6b15c03e21f82ce50e913fdde03b3725ae8648f3f9261ab2817d3d0166f5162ac9d9ddce63ddeae41d01197c5f747852d95d62766c0a9f0b47cb17981cfefa4301c70c99f4fd28ce0c63702de562fb6259763cca7f6ea4b36f121a7b4d289f4fc6f1eac8ec632132d2d893eb928c7c76b26563f78424d73ffc03cdcb5b71bd46ff8058a8fc93e8fc0a7f51247a15ff47d8a3bb1d713)
(pk 8 33 0x710f9c7a810890f5d0d504d6521305d9a1d479cb1cfafb13ea5f3804cb7b21dcb7cd5b4f6b9f4ca5b6e80619d7a628d8fe726525bc310cf56d75e9f6a59a7e39f45e63b2675e90046363c2f3fd1b6b81c83abd52ccbde2c839fc02fa5bb30bdc3a2c9b4085ed27f1fe5403cf25dc1261caeb9c97bfa4df1c6343becfec7bd9c84d6a79097ec3862cda55960516c5f9174798c3bfb649f0104dfc0e66c630c7d6f30639f5721bbe4318e49cc59430bd732cf33f81df6a3c8663d58f38b8a524ef7486631a49fed2f2b5fbddc766bb1e3f624306e86b5539b9d893c95c276602c0fb924d9729514a0766cfe3d6ec0938ec3f63ce58e95088f4ed45f6130b329fcae0151e876d065c79289f86814040fee9440eaf0c013508f66c93f1))
(br 117
(br 121
(pk 8 23 0x1dbcafb304677799343de22b437d65abc94035e8f4affa83d6ecb2574c407d6ef6d12bbdf59bbd86de188fd3eef4a92875f623bbed0852e5def119c8589d21d86e9eda4bd31ec6b0b691eb76bcdd77c31596d4c6bdf37dd6a642ef65b6d99e2726df8977a55251f4f828a62621a0dc2ebd0e7794d2624dc8bd0b0602de605be6e81906c32cce7775b0709a4903d7b23c5578bbd96a0b490fe77d8cdc7d472da2e47)
(br 159
(pk 6 24 0xb71d7633b3686937950ff5c5705c3cf15d080c1ca6e63f6e0bc648e696dbdde51c3ff17063f75bbcdaaf398f99eff1c9e9afbe39cb59)
(br 163
(pk 7 22 0x59a4d1356315cad26ae061a2d0f82776ac854b46c0260bbd66fa953495fecf4cf4dd46a2050092a1d79030a0f61958379e97ac82b951f06ecd815dea20f95c85b42ff2c2bc324b68ad0bbe6ad5e6ac058a8b6bbbdfe6fd3)
(br 155
(pk 5 13 0x19ff6a6816b8acb6ef038076b85accb6940242d205)
(br 101
(pk 6 19 0x5981313cbd3cae23217db82c55ec5ee5bcaace09f1c05eb7952a86cb2daf7ab31d80d2dae1374877aec573ade2e6923d8b78bd52d1766dbeb33fcd6b26f6363acd60103bc994a2e4f1f)
(pk 9 31 0x957598e47c8f838f33ed22f54af64fb6add3e1b85b6f4348ca9ac0d4cde94bb72230dfae4535e2e94e71ca51b56e359de50b783e57368866791762b8387660d272db9d374f7aa20b7962c924c7ce711bad0a58e4789a60e6c55cf128ec2babc9ca45f9289a18cea260a7cdb25fe2f52add6c823783e3f13b158350fec1bd2ac0f9e95b31cebdb940b36d759bec6992ec7eeb4f8280e43030ef06827f60f82d4f3d8b259b3fe363909f5f7cfbef2c6960ff8e7ac8f68da2da5c12f73c8de2983254b6de60db3296f815dbbd94767fa88ce3f02a7ce508ecff77b5d1759b490815f79600eeccadf439b5a40b7b8ea1cf2ed1b488cf9ea3254b57808463ac8d1f52d7b6bb946cff59bca0107c7240a54594c41f6ba28277a7b5ebcff1ce7fd8a9b14c9920a360fe7af609915af661f9daf6483b9223cf178279fef1284c1c4a9f4208c57b97695ae866bdec4a020f90ecdde071e85f0a4f8e46b8fa5cb083a1391e7f59491b92bdaca1b5fec538b84e7e86ef89448e0d9264c099bf36bd9d6a3948963e12c98d8ec3b37e41fb1da133c5bc60d93660bcff65bbca486735ea6fff9345c8b1edb8e4cda54ace1cf6f3eb345d7a65e39d7be0fb6fd))))))
(br 162
(br 87
(pk 8 28 0x1cca200fe767847b74c753d92837618a1406c9239e49e9feb508928c6da4ac5c496d24cff63c0ab169428453718c6d75847c4ef4c6dbd8931dc3b75bd4f02b1ed2110c50aa6268ad1f19b2cee7345d6a63a22be98d621636a8b74fbce26398adac13531db9d451f11b49ce7b05a15f423ae7d36ef892f10df0e05893134451fa6300dac0e0b53428c6c7b36953d312267d00a888c66776e92a54636aacd84c0e65433582dd939bf650f)
(pk 9 29 0x1c02d7029dbea0ea55245f8da267f8eed77301b280f8f16ae446f13fc95de77210ed4b73b93fd6abd86b0b36b9daa9fe778ed73bfd1b71eb11f5623ae1a0fb11d37ac511ac5dad73c2742679dce9628feb80f9e466ef48f2ee60b1f24d705184e423d1ba8815663a9b9ad89275050eb778925db1cbd7d5898c2749589b4038f98f360980cf9ae09e4b5d0b3fbe698781373d0c9f06168dcef5c1591af9f4c7aa59fecd9271e6df7b0e42daf4799fbe01039948e789cdceeb5b8342a7c9177c33fd44260bd205031730166ccddece5479cef151e071bc561898c869248c2fd125d98e8c628faf62531864926185bbc0a013fd9672a3cc7b3191c3b09a4e7af68f9cca399b238c73d875b1402ec0ecb24ccdde7fa36b52145d0cb113da3706c823d23c928e8fadffe5178a1dae017fc23a88efad62d201789988a1e33de2769543c928ece87bf5d63ec908e98ebbd96318fb2463862d7ea3e63aef4267ede7d51d478e6026933d6bf5c8e415b4496d428c6d7df45))
(br 79
(pk 0 0 0x0)
(br 177
(pk 7 27 0xa3c2ceb19e3cbbf3bb66ca3b5d1f20d15fd72a7d860583a953fd8f77a2ac1f7a78e6bcfb771ca947c3d86cd9068149ccf57b36bdab84667f5b262199e93ed984e84fa42db3e3fb3ce4840e356b9958a27731b77c91199cbed9b03e61faa3da54128ecf2aa9560bd63aecefd63bd2d0ccfdf3ec5d1f5ab14d547f5f3e8da299e7647)
(br 169
(pk 5 15 0x724ac4be6b507da486b3c2c02073fc0acb18cca57)
(br 87
(pk 9 35 0x9ffa070860e2c26ff833c939f368b199f54b6f77b1e5ea7455158143152c2d2ad4f23ed781a9643039eb6f7053a02039f4fe8a3fc888aef4e7af3c9da9ce553e8996b8963f3c0721909fe9131d337304f48af433fd2aec16ef2483a55b2d4b4e9ce0267c881502736933ccd9422d179e3e2493a1fcf5ec67510092974f8bf10668da741f3f88a7e8bfad2652f4cf7352d1f28f8d31ab920dc16f16960d5afd84fe79bd4ebed8f69256706e4acb0097a8d915dab87389bc525de11efa0c070c13498ae554a80f4c571fa7c4b9b7d858a6feeb08f2bb56ef05d102c0dcc7d0b813bdf71e1260e7d85bc9080eca632983e705940e575077cd3959b47c22621664d075e501ac4a36d59094cbf68e11e17a744d3fddecb1eb7d8f3cfd038156cb9fc0228f04a0d32485b9cae8fb379e507c42717)
(pk 9 36 0x12e947c2f6bd0a480a02246542de17b12fa2f155ce573043bfa8a8b11da42de3ba3a0fbe6497d2533cf247bcfbbecb0df1f3fd6a29d785bd8977bebacbd09b74664276fb318920dee4c61647d5df647e741fcd8668f8959e83ce4cc12992579bc4ec7d06df625cd99b51d6a7fbbc62c781404cecef4a7ac97e9936904cc6cd8263199ce6fb6f865fe9173d6a64ce6cdc907dfc51df4ebcf778168f0ce228ee4b4e7af6052b947019f097ec7d4a2299b2298c0a7d928694dd8fe7a875e57ab9f68f51d07c7fb523f8f12a19f09296bd479269ce922760251eca18ccdbf4b19e33d02a5947cb97bd8b3d3d9f259b29617f448d7dec51fbc1f9f0381484af8d88e49d3133f49cf6a49650c6821c2ac1bc0b0625a71f72763d9f6240aa3df657a771e652bd3e849d338f20e7789826fe3331b3ca76f298ff41738bd67a9b740acdb1efb0379276070b51e7589c5c457d37a51c7f49eb2124c1e7d9df1)))))))))
(br 167
(pk 7 26 0x3fe6548804fefa2b9349f299f8d4f6763189e79b90f3fa8fbfe652bee47fd8dabcf21e54cf5b13c70522669f8e76a09385969e72ba1e379953db3c1ba444dfff903f7d038f30b0fd1bcf2d89d3d99464323af9dc96d1b6acca4d1304ec78effee8f48a13e48e7278fe044a95c954146c9b309d169d731dc307e274dbeaf)
(br 163
(br 174
(pk 4 6 0xc64e5d15a6ea22cd3a6335)
(br 169
(pk 5 15 0x1a5d6272db75f23bc0ac5f67f86b1a359e8b61)
(pk 9 34 0xee88de21a03ab5e5b45c27d58aa49c328fafa2ca42b8c92e8b80dad61abe219bcc74ec76636df5e1aa9167bf9673abdfc13bb5b060389e9d00a8f62a2cfeba0d69407c32e9fe7ffb0938f1e9bc8f6a31597be76288e03d7c4bf6075e6fca9260fa2c35522ab56030f7ed749e57d1174fed64ddaa7f1a802df1aa0f2bf556a5798c32fe209262a88debe0d0d39f562daec34eee87f2d8300a8b4a82df2ea153a23b98ba39c1938d7bac5428440a008c7d98351e322cc9f324bf43301137ac017d1478363cd69500eac621afed79d6b35e95e3b1d8477cbd5aabc18953f2218e884a0c66c8f20d847ea9bf4797e2debc86d6433195f1100574a7bc860a739ba25c9e19cd6c5b6eabe148d95fdfa45dcd893d625c1bedfc9e4fb754675dc11f9e8d06adba257f06437bc5fd9b208ac068696707ac6bc3f83e73bf4877d5bcc2bf0ebc8e1fdadcc497f3eefae877afa3cb64f1754823453bae192d9cc942752399a87907be6f88dc7f064e7aa31ce7aba730d75613ceee9f619fa955125c4d2d994f351b5a145601f0d9ea3e041de49da89e9cf0845efd990b1e9d7c9fc65f6c209e79a3e0f5d9f63)))
(br 87
(pk 0 0 0x0)
(br 181
(pk 8 28 0x34f7cfd0389bcf0b1339cc60533dfc6a527da6d7b1beceeaf09dc826e7b26eae9a5aee7a209bfb0f0f016854f81963e71dfa78e5931df784ed3d5e2b2f522d23f130fd0ae72bffe07049a7b5657cc8d6c9669e38f9b191ce63286b677c0b59639749547c0a18d59399b21d3ee5ddf23b82666ddd4e7c0af947dc1eb0cb74ce3bd90f7bc92cf6baf433c2d45ba110359eb6ba28ca33d2592cbbb981605a9b750d8c926b502a8b489d8c39eb2284dba0637b4ac66302e1e13e9465cb9ddeb1b2d65f23d238475bc3055a687be02c0a4eef435ab66ceee78113e73a20519485062473b32b4a1c66e40e16394a1dbbf399b0399c3d1309ae783d0f39ce76e49f9064f73c33ae2f4e4950f6bfd04419b9eb6bffc18c36fae8bacd9dbe56303c75b)
(br 162
(pk 6 19 0x1ba0593a046f7fd6ab10c49a5d4f6062b31ecf65bb489930287398cbd771dde77b697fc317d5897bc4bb8dea606338ac8fae84f9e8697a9f09c623bd226e431c2be563)
(br 174
(pk 5 17 0x14750f3c92edd40d7d7d7b253aec82c277629d2c7a7b1376343)
(br 152
(pk 8 26 0x1363b06a2634abfe4ba8f00a3e2e9f9fc5669e8b62a82d2061ff3a96b17ffedab391a9f614f3a82914dc6a577714c7c53ab697fec8ba0b4dabe04c389b9506e2651e63c2c7635938245fbbcbd774a92e0147e18b1817937d738fb42936be0febe562bbeb4805c2c0b97cd19f4fecd9ff131a9cc88c8fe77fd1f0823f4dd5f40d10cdd192e070b51e097395c02269380d0d01e3f63c4fa54dd4740ec785e0bef7f44b4794bb525c31b29f58f2f56a3f034dc63723ff3741eef0de1be1a170a0101bfc310da3d375e00798c27f363)
(pk 9 29 0x7d8eccdff510a5ceeb26b74d588c4e77138aceb731d458075f2a30bbcfff521386e9ec1c8ace4ddd767fe14c83311f581a540aaf9932f7079f9ce03dee3e1975f780e4476294c4c4d63931a0f79351d1bcfb87f384ae4476264ca58ee0bfcb3b8de4d2cc7d9ee477851ccab1d6e55c77ef488e50f678de4da1c12d59fa7b087d1af9da1ffe4ef30ed48e68926dd45c7deb326b543cd3c9b3cd46c8f3ef5e88fb5667ffdf6f35977958987e798579f899dc0a7f4289ab2e58f47f489ffa429d85bbb323749d650f04bcc9a3edd86e15ce5e67e2647d7a174ee17bc7dc3e8991fa58f031f4fae43930943c5d51a309b5f1dee8e5449d0ef35a91a663feecc651012baf343651a313864a553d17af936662375e68fe78eefa23ef1e70a21ea4fc561349b1ca95a84e7f649f00a95e7a44f9c2c1183516e9280c1c4d438040731beec68143))))))))))))))),
(br 139
(br 156
(br 127
(pk 9 27 0x3dc2a71f51d6a4d6b745c4e0a9ab536545bf38fdfe95538d64235b51abefe3afd25f78a990489e0f88ca212014f6a0fb8948b0352b7e8027a14efac40a334bcfaee98940dc1c34157fd45de23dfabe22fcd6e37dd8aae7b219c20ed6b59cc46a2b713b0acb7f4625e23e377b0e3802fba55585a2a7907c66234582585f37bb7c967d359a7a1aa33ff8ed2afb0bfc69f30fdeedfbb5aaaf8240f9ce7df7fd1f950f9bfd311bf4b6a6a6814547abda2ee3779aaa7be3b6b0ff1cfbbf18e6b3ee11545c5fbbcecc81f2571ec965844f19cec463377967ef529ba92d55ed89bb7ff46ffba90a9f496d5825da5b1dd337f166dd18b79dd555b887ef711babe4b555b7eb2a9e8da2c9044ae2c2617f19422c9ee4b7d45c8a34c105f2f3ae7ceba5de5b37e5a0d4568b9db156a7a4992eafa344e3acff6cb6a6edb26b0d7ddc44681a842d71dfcf)
(br 137
(br 133
(pk 8 22 0x14d65aecbdb1b7ceb7c27c90ad7183e29a116757c7e45ad73863bb65ae7c2596d90fd36e54295bafbf04946a71a169df38ed49cc52b67d9cc254cb284d222720fbfeb7a70adceef5b9a789ab26fce5db08e45e39189d68fd3d79afda252cfd199cce5ae2788d17536fd849c2112ebe92d94ee62b0335ec97a7cce76d5e13e1d2a9e2fd1b00a82e0ad5163bd7b5ef9a1e7307c44afe362bffd74a369f67a5e0fa822fd6ec57312aa0157becc365bf197189d6b0a2904b5ee52a8da3eefd72d81a99cd2f7189dda8bb4a1e85b1)
(pk 9 31 0x588a4a0bb57c1ba8addd587ac85a638cf6bc858dac9ccbd1fc95d7a4ffa3e8485692307fedf69c4e7d234b528a6dc279396ff3032e9f7b48db594df31381814ffd4271fd0929d7cef9d93ac1f4298217ac52a424a4b81a39cceafa144e9f215ed624b9675ac42f07e456a6aa9be92909fd6ab1e305d4bf6e67ed2eb4a814662cee092ef984f42034afb251e12bc1ad4457f2bebe7e5d114840b4d0a5e9acb6ff808c857f4d3e7a5edf9945adb54f5392ac4e47b5ec7508e24272c76f52af856b49a1e96eb81ffaa70bebd6e5795e57a51796de9e8262b5159cdae8de705ecb84d272d88ced740ec9b5e57eb9cd45aac4b6d41b12d9475386217beb9f1405b203f7bed1b6a757a994def0984c27ee31fd47b6868d5621183eb714f3fc95ce06355215b59756401d579e459ca3975228681b9c460fac5689ccb29195b3992bafbf08c2defd7a914bdf69f46862e771a9ddb9e0a76f13a8b2c12fe3f30f52d9d7b4b4a392b629f2d78c5e8294d5e13f6e347fcf3aa3446ff235cc7193beb2c3e588b72a974b9))
(br 152
(br 115
(pk 8 25 0x2db2d72157addab3ecb71daa94da2764b8045a13462f412ba2d04a89e9ae39e9784eebe3f9b7f4841891b16172f287e21d9b8a78d517d5aace751df7b829eb2b5aaa1ad73b5bb6cc7066904aca6ed7c22d0ab5cecfeff2c96b92e9de5dc51d8279c4facfda8206657d2143af7eb16eecf7b25e93ea0f38e7b30d39c2415dbdf524dcdfb2296159152e824e56c2d7bbb26ea37be13de88a3eb8a0d1eaa51bec373ee7c855bbe67f01a0200a8c12c76bf1944fb3fdb2bd62e417a8abd64019f1536cb5654f5)
(br 119
(pk 8 24 0xfa27f9329ca88b51f6aa8b328de8d7daf09e356a9edf6c57fc4b3fa82eb671ca3b12c9c968048da09d6ddabee38fab98e75f0fc8d5af7df8645a53bf39848c7a35b8def76acb73ed7f529c2024afb55a0131b4686c7f854d6ac8b61522595efef7138327c0fca7b9d49661a29a0965ce355e3d61df15f8654e35b08db7c2356fac96cb2ca979649a8f98fc62ce1fa28c1ac8d5c7ce593c9fac4b35e39612932ac5f7a96ab791d1fc6420baadda47faf5927b48e9952fc717efba22171d8457bf3a8fe54c2ea4bdb)
(br 133
(pk 7 34 0x4edfe10325d3eef36cfeef8d4a9fe7deb436d59a78e4db7f2f68a4ba7e8d3d9cc94c7b2b75047ab10192ef93527c961a849a4c964275beb9cfa9b65eb7f0a3b75e31484fafee61e70aa9ce1f194fa97a7af6d7df1cbead9f26ba525c65f63355672b104ad)
(pk 9 28 0xb51a7b9074328ca6e3790806c8ac7b437c7efd40cf7afb6faf049fc22a932b7e2777a8a441745a5ed5824bb1bf4afc71ff6df6596136f498e1b965470c5bf47c94ff7b82ca957f1c0c5f93aa79a86a12d72e967a91ab44b107f197aaac96f23f6252dd84d7b81a96afa7cebc623c83f7e327b795bc3384c265cbc1bbde34fa4b0fd47b6757faf14986bd626dbaeacb45fdab90bf08a83a7e1ff534b95123ec997516b1af297792e57fd9fcebb675653d1defc2260d06b73fc9516a4734661518c82e69e8473647a58f52ebdcb41232915e545953fddb6b26d99753aeb92e011c8bc4b779a8722227a0a15d6e7ff8b2c2e5d6ef2456225324ba7d1aafbbebc4b3f87fb6e79503b59fa1f3eded169f0bdf6656aa820952d7025f76da9434bbf5aefb8536cf52a13d7ef8ea2cd1b5584171913431af1bdae5d6ffe8e6205ef6dbc96bdab73fbac407c75fd4be35aee35077da485841ff3f539e2d6edf8deb15219c737f6cf72282ed56fe44db183bed72eabda5bf7f0fc17af9bfff7dfc8df8af7e2f72c7b4f6188455f01d8aab71909950ad2f977bac7a4bb9d174dcba09755b0b75dee8da2d85be5b73))))
(br 162
(pk 8 28 0x59ea755ba2cc119b4e78151b25c08c3a840c43a19e36fa2e7633062909ddfd556cf45a99c76c75acfd2f5a4fae2b17fd417cc8c32e2a3b271e9acc36407c6aad9fb6b14dc123f81d3148edfd9660efc06521dedd317e8fd04cbbc99fd45be6b769c5370494f3974b455753fdc8233ac2bbeed2d3260b2df211154e67fba9c5947cfd2138854cacb00cf8b7df4bda4b3b665195c5ff589cccf43de16b2fe82ed59c4222ab0baa51968d8082bdee302ba81f38eb01cb3ac5e2cee090ee905f4d29967ddf7f9972a65fcc9737dcc15653eba99cfa1f0f53e6d8ab9089a73cef38a110e9c4e79c8c4b627fa7)
(br 172
(br 97
(pk 9 25 0x137713dc71d74a51d7c56698b9cc86f7e38b914cf286d4695f2fb1eabe53a1edf6bfd41a3952518e5c5bf28e9c3e0a4552b483ef791d1ff2eac5a68ce6856fe1a35dcf46a6b3dbf6b08ceb73b2c02452919a339ac5bfef0977e868c4d62a2e8dad44b7cdaa8fa443dfb6fbfe2b12b943a152129dcca424236fd94527920d80a44d45662a4cc74dc2471259f5c98a596258cfe4af87452644687d3dbfe17b1d8a2b00b915f37df89f09426fd673c67aed33ddbf3de9e14bdbadbf650e3d74615d895e9f00896cb63ad74bb2bc4ae45df739e1d6fcca51a7b4bc4d24d1f39bfe15847454293b437ad7294c4e69ed1715a6e86f7ca36ff5c42b5cf06659aff269a304946a41ec15b535f14d7f282bff2f6463b51f594c194ec57328dd7f66bc3ceb692b1c486c4010069dde258ac1f11bec01fa0928dc4fb7673e713e4525b2c029783dbedcf5)
(pk 9 28 0x109f477be11c8f5b5c01cb5190eb9bec97abc543b4d7dd8eb1519cc0f8ac696a07ebdc88a8d7c91f9788c2f759eedf115ae72a3658c50efd77b49228fd563dfe80a53fe011999456df2b7bcad2427343acf6aceafa1b659c9ca9be153492d9eaac665aea82a17d05f34bc46fb393e43eb137e5afd421ceebf6cbbdf2792f7a562874562fdaaf9a5e0fbec87ac1519a4596a60f85e2312ce4fa85558258eb14a0a9bf9eca6b8acba726a322b9dd6d212a5ebd21359c9b5d0aa307e951bd217fd3263fc3e0fd283e062a0ae3886c469fa15735e7baebaa4467031292fe845be3359348844b713fc2a730bdbe9143bc158bca42fd91aeb9e73895f7ad550cdbd2c42a9b90a343e2512e958908541ede512bef7d9f2f1feca5ecaabd3cbd3fc64cdfb22a42017951a8dc8d33721c1b127ee9ba97d6e0a5e853eec4ca7bfd39212326e793cbd654aac72947284a3eb9653023e5e8dc9133213932d1b549771d0549625e1e12c8cdcff849d6549bf95559d625a0d9ab960ab9c22730f8671a7591b93a79f))
(br 177
(br 102
(pk 7 21 0x679441d56a5d7ea5ed3ee69d751a14cbdf9efce75cab2347fd2e477e925730ebaff77534f4354d9edfa8ce6ca75c88ebeea339a45ce73ff6dbec07d5ea5ce72cf6bb0b6ddbbe578e3f9a37d0035ea51a7d0f9475f7dbdc5345ab309471b8edf769ab51b1c4d43daedfa8ed8a48d4b4c359515)
(pk 9 29 0x1f54eef7606ea3391425e97d8f73fcb19353f2abe14a88fc55f77a7abe065be5929a51546836768a41f933dd2ad22f9a36554a3a96fb6fa5ee73fc3d8e34d115fc0bffa4ea36db15bf0ead4af8a465f715a881d7b6c767e20dbdcce1ff94b77ba8d3871a729498d2e2ed45cba9ba8819492d3427ff8f7538ccfecb7ca9aa0a9df3826fabdd7dd6a0f72ac1c68febac89eeeaaf99ee3ce1fbdfec3b07ebdce29df534e2ce56da8dd4de8cda61deb0f39efb0ffd32adff46a5e3332f4e4ae40151b1c0ad5531974f1f6d9b7fd0044ee28d57abe338a8a494e2a673f534f7d94ce752eb4e53bd3d8e94ee78758e3ef39d6717505c03eeb57d9bd3907ebca7a35791a2983f479a595f558474c9799c974a9d796704059e337a7ad5f331d34f392354eef7caab5a8e65e1f5e8005161d3953d7a8ca7fb531195f9eed42326af02e4fae5395e8d72ca30abe9e140a76f0052f60d8dfd02d7b3c6607f8c71ed399af0e8e71cfb4ce092fafa7006d472cba472fa7cb267d25b2ea2f2b7d5f769d419827551b8f2c4ad7a69529e34567c86b6ce50e855ae4bbf))
(pk 7 33 0x3135ed5b085e197ad3ec4d7a7b11a969532617fd69718c4fdcb23555b1217b92bdfd0f2e8e58efb8a61a06eaff3823c2fd7037535157d3d8176d9e155f59cfb94b3cadc0d4455af6bb0988eedb3f7c8d6dd19b7f61c8bd9e4bff3ddcc3ddcad6bd4c4edf9871ce0ebb3e1d3dc19e5809d5dfd68ab7fd6a0f9cd4d11b3db6fb4225518a76d1a734aa367f75be59eef21b1)))))))
(br 116
(br 152
(pk 9 32 0xd5daa73fb1e65c73b6fc905c75ab65cfa8939061ff39876cd58decb835cb8303c0fd5f48b8d1a5a036a0eda1407659704a2f474d0242b373988df6f5c32e11a8247e1630a25740363c6b5cba76c20b7dc386da1d7db9dae0b04a34e68cbb84ec5ded57d37399f61c9c769392fee3bc5a138e2695df651bebedd82d0dbdebc196c9cb15bf198a2c0c169b9cdae09a32ebdcf408b5d6e8dd1aaf3b0ff551e82c22b1f6c626fd94cb8b04bee8c3fed71d32ccab1b1e8bb7eafa1d9b9cdc9bca28c8f858abeabc8fb5e2c8775533943e0c5d84e8fbacae846abcec2a6a1d3ed7b7fc470a07c54fe5972434e0a816e5f36aad71dd7a8e3973b2816e6025371fc3854c9be6a328ec73b611d85d8c5902ebd41259b93de85670089d85ae8f83d0b08f1f9687b1b80d8c59ca7939b2fefd4faf77d9c9d48343e39153ae96580cbac2bd29a85aa95f13abdc53fd32bec0c7a9563daa72f75a6bed9755e27df)
(br 154
(br 134
(pk 4 12 0x4b550f02ed43a6546b7e4480f24c81df)
(br 105
(pk 6 22 0x5519d8cd9e9b83f9bba87d65bf6bad17ea329dcc1559213b6ff156a39356f9f1384e91ed38e918335af2e129d5efb351c765a5a38147eed65c468a76eac05db)
(br 127
(pk 8 32 0x3e6c8bf01e49bb49757cb34df36a9839e2aa2d3723e02051f56a5778d75ec7e6b392f19aec102bee04498480f7ae6092e0fbc4cfed423e7e8aa54870aa2444bec0a9577a2d22f983ef9f29d5deed7c913a4eaef45a6e1502a3701e9f256aa05a412434619f4d00e9269b92ef2bed9725049fb7eed779234677c0b48579d1a46bea048a19c83bf5aaf7b54c12bb15f60521db10defbbdaad2f12cf693e5f926fb3267d46edb9df323)
(pk 9 24 0x1fb7d9ed2655aaf3ca4221fb39c059fd4af09518969a0e9cdf31554d29b5a1c0ff9402b44e3df8e8b34dd77041049d4632b98cb973e66e1f8b6bc07af193e1ad6d3499f310f4c6ad3644ea35bf69c67d151181466427971eed4a912fb456ac53f947525e456ed9c66fc8cdb0dbed3f5304c3b7d5e36e9c3ec3648751db9b68a0116a543a5916a5152be6f1a438a7913ad3b29bbe622404a78745f90fab3ea2854b3b66716fb62365c93154719f9cfb58ad529c08ce53092bddab58516f1af9be594364aa37d8e4e47aa34ff57c9325de50e6150943a046a579957b24cd69bbe6f96aa23535b64a879138e9021240db967ac85a3205b6ec7737027dd9739f56fca693f18fb022ab7cff25deec249abe35057cb1b80104f1bed9ed1d16c7b4eab566959edef))))
(br 198
(pk 7 28 0xc06d34e8754f624554f9cd3a0f47d0da96062a94d26b4a60781f448892b37ec658d4f160aa9ce485a4736bae595324cae8158cd4b1e5cb1854973e7c665628d5a7bc11ad21c46d36371bbd14b1d1965f4e4ca8d0327074f718aa272291763ea759f3b7534e675d92289dae7907d635a909fce767ed19d5e0b)
(br 160
(pk 8 25 0xf2f553444b3cfc67fcf7ec67cf2c4ffd793a815ce38ec70e767f19a54050e994e411cfd386dd33f3967bef5811d69bbe3b5a5d24cdb4fd7dce9508d0e157ab12e757e9cea8734d8d2af2534527f2d4440cf83b215426d1adc331872c9a88aa357ddb568b8d1261eac95fcf73b6ec6cb517528c4128c1a349c0178e9b1b8597d11bdf3cd2ca03a2c4a8fa9693f16cb0092e53fdabe8def00c1f5b841596ad4db19269529a254e36fa63f7624f7c238d6581e237ebdc2e1afaccfb190e9385fad4b40c7efa24ecbad1a845765391c91b65afee4fbdedceb4585f67)
(pk 8 27 0x7d6ce8507e7dce2b63d5e1f8fe8d0634cebf683ac796bf308b4c48fead1d1b4ab2d6423fbd222c881d8ce7875be4bed86d87f677bb4b93e5b6ca08f9e9cd22a33cb217ee2b6953828abe4ae7d874c573d5bf3aacd7b828b81558c7aa6d9cf95a5943d4fc87af922b53a82b83460ae7a45eadfabf9658c2aaf064390e87d2fb632f6df65d6fd1757ceab4fba343af7231b765a563c7097a38d04eb20143d3879b61558ce6f757b58b1d924ccaf967975eeaf468abbfc617bf2cb691b385abd9300862f98158f34b94a19d8fcb82a874b427205630af52bf1a9c727aa1f3c7b722afa54b1bc92e706353e7ca51d78f3c025d36765ef)))))
(br 161
(br 152
(br 127
(pk 6 28 0x296288dc75c1535e2151ea2e2b25ce67cf5435a7fbe6c221ebfb9d68239bfb1e951fcbe6a9ff6cdb5b7daab)
(br 119
(pk 7 23 0x38c3ef56a85fce95b6fb328058f16bb62ce0fbf9c837da96ab75216f76bc5ee83c5af74a14fef38c0d1641bddb7ab16d9887e07b558d12a35d58f07bd3a97dfe21568c9f6a36fb7527cc8191a94b617848097bc359af2352fd17de519c96f617d92e9f779bd46df35a85ee0bacca2b8ab02f8d9523477f54a3d0346c3d653afb92e01357ecfafe01b0a55b21d95a7)
(br 133
(pk 6 20 0x595380d2923dc13e8bc97f705dd47f27198978d2ab5048f243b206e0b149705dd5169ece74a75097cd41eb1d74eb611bdfec538dfcea5bddf36ba82855b8cd8faacbd99)
(pk 9 31 0x3e86f7b95e5af720da5d6e6f4668345fb6d1fe3757795fac0f994c80dff5df3a828f9bd015ade8ab3ad145716a8a75c6b549f979efc62ce75d2da62d7fab5bf2c61318532d1a6d9eef3f58347ca352ffa02f98bcb52d55fd60629e45139cf6461317dcb3e99196171e06fb5e757a8246fbadd8faac507acf273997a7a46540f887ce0157bdfadfdf636dd5b78ff8d57a56f69ec127f0c5c9f4d5f7556011684abdae19ed8cb8f7d8a5fd0a5b391125ec7897b2c2fe3c9dee3395c3e8da54f765048aa9644e1160d3c96bdd0c3eb95f35ba5412a08cef9eb1cc7cb5ef25f55804974f8eb52d54ca590939a82f9adc7f72178137b77c690ebced579aa5f7c91afeff2355ff6bd03e00f35f72c9f21fe74aabc2f0a43f0a45adb5c5f4a1960104bb47d554683e97af638ddb2e8f8cc468d534136b79974ddc945aa834d58ab2d6ffb1d7f57a00aab489856517d55e75f74a3bdb005aa92e4a3d062cb2812b3f56c5e8ccebfa72fe6aa7b5785d16bbeb5797a016bb0a5fce22253f88dde0995a7))))
(br 154
(pk 9 26 0x235f409f8df4973f16d3eb196f6448b713a74bf1607cce754509fea86a7649f013cbe68b2748daa4b816c6430aa46a601ed11a4ba2d2f096aa6e52fbde1121f11b90779ec7a7d5e4e17a6e5a797d5343e36adde234dc0a8db185b63010b41fb1c58f3f6aacb79d0beb1a245a0bf8dc9ce8637a157b3ca7ddafaef4e9cb2da804bb5a5aa24935333fa8ecaa2266e275b0461d168729d63d2bae46fe98f4a995de5f6dbefabb4b62a0eb9fc7635055592e0563d3af15ba5e726d8a81502aab7dcfb8d3ac7b3f5d5e38fab554c9cfa890ed1272652316b55415bc5c0a9c9f1c9153f64b194f3a728742a2aa2df20474e333141ff4738486283aa6223bf491e325c86c04272cebe73e4354d2a8d1aa373fc8ac13eb935a0d4fbd42f3fc35013ca35695cb363ef0e5f29ba1d594e9e4558ca79caac22895b16c2e17ba76abad0e855de03c1786ce4c6a454efd8a67ecba7d4d6a8372d97c7de3c7a5)
(br 162
(pk 9 26 0x1ccf8c8a097d3f0dc69d6aa32f9ac6504be73cf454fab1e58cecff4ddde23538aa8b90384e73c13f55ba6ee74a4991229c5bdaf3b2cc75e4e043a7996d3cffd045a9d92926c7f384780f3fe6e3517cc24e2985053dd872527fa78158c2a89b217dce11e8dd0a869269ba2e4a44ac7167d056dcec0272ffb15ced6138ed5582ecb1a87b0cca3b9bb0a2fce2f90a7597d4ae844b507d02232e9224dd1633866e39d0bde4d41a75a8cb1e326ca5397cfb0e80fd3995c750eb1e324bad422f923e70aa89197e602bd54e7c6aff8c914ba855ab914eef17e8911294535d46b3725d8f4ea2ca753ce59f910295aca688a1d328beecb52273c4ef1b3c44bbb18eb04a82731dc3a5eac8ac22718abe633ad48bce7d32651dc29c8676346c05698f25e2ae3624b5deffa3eb18b7e39d60d055fc14c60f71db28b1bcb517224efe875b24eb1e785e2c9fc89b7f99f61d00864956a3bb75051f02b0a7b08862ffa96e33f855c8edde15acdbb3d4e9c76ba0c725342f0c8a8e512652dc56aa92e8b8301b580c2a720fa058a8555686e7b20abbe9c77aab165922dacbf14d329a155a0a9c6a565850eb15cea696fcc7763db)
(br 96
(pk 0 0 0x0)
(br 76
(pk 6 20 0x10c9f0ee1f1b5508a8b54b5c995d48a9547c893fbe66bd8c24b1c59165f169190f2e6284fd4ba7343a6718052e6b85fb4a73729)
(br 160
(pk 9 34 0x205f7a8f5ab1a83cc379fd613d33e8824474465a00fafd3248275ce96424b180b82082e60533d2e41dfb3ae342fcbc6797d950e93ebd10fea9a24cf32e285bc69f71d0ca25c80503eafa13d8c7e8bbc4b3ce0901c36952251a1124cb454e316ac9274f54b2718e75c1bc5451a5a5d4294e1f21f39f4fb63448898b17e6acbe1eac61efcd676c32bd85f6546a5e875f6726dac61f539191a9f11147067ecaa9ce62b36c2fd3f678e97a052c6e38f833f4e5ee57c4963719cc555100825ee9f850c92ffa357da7c7e0dcbfd432f19b6534bffa3e99b18adf4e43555f609304b33a8d025c11e9cccb3e7d5a4f8ba6558e880b57bf2c594ad8cb18a9c79e07ccccb592f47ab1a9bec6746b989827d79029c74cd416a97ce73b7d75a729c4e6f48a53eb0be5e718084bd8fe619225cbf8868943ae740ba995ae17)
(pk 8 26 0x5a81e7eb3ce4fc2703dd8191271d8c2a4af78a6b554a92e71eabb459a8b4720cf56443074ce31ed8d6e642f17e2c7642fc78f37b2f40afb01454533a0afcdc143a138f40ca46f2d42af6f99e42f0ab296f4132e06b2a61573d42b2440a8d7d8c8f36371a75da1d01454d7111e418d54beaac7afb4e9693ae32fd63ea458cae3359122bf305417f57203204ea64158a02eb8f453cb19fa89684e8a75bb2f4896a92f672c763af3f1d380c064094fd42e5c7a65c47c16a90b16292c60dd86489726a8552fa725dff6cb52a96b3e09)))))))
(br 166
(br 106
(br 152
(pk 7 22 0x5fd5a9dcec563b081e44746af957923ca41b9631a4572efa7265e9c91e31f9786911da338cd23dfa43b187e854e58fec3d8748627722c607b5ec4a453dbc58cbd78fc4e5287d576c03c35dcfab579fe8ef963d890f447923c1bbfc8745f19a5e72e6625972943538d5f34d28c3233b2e7fc341a117f4e42a7e025b)
(pk 9 31 0xe33b0077e8bed7610fc370fe1a0a8fd4c56352903dce0ad7a5427cf0ac155b06507ecfba7049970acdbe31563d411fa9df64b026d801ddb1f76ece5c15b163cff3ee78466df185ed2814bc8acf3fd8f2aafbb18dbb773b1e5286d1bb47196ad47ab38e0d8c4e6d8ab9cff2fc0367e01863c419ce8a5506b0c111567d346d8a8fdceaf163dbe34bcdbcf055aa963b65f283b382b4e0569b0e82af273809c14a53fdd103deda14db2b17ea2b1327fa75aec7928cc46d9dff4bc671f99708f6d65f2b119a5e3f2fb3c65d11580f154d3d41738f5034d53bed23c538ab9c0a3311a5e76b23d1f76325f4d650e9c62a7dc6e1599db3ef3c872ae296413683f68740d0c64b622d34024a84488546f008b3a568a04ff19b4a9d0e9f39ee62c4a265f4a9997397a56f6de1515817d880eaced8ce3499048075ae2a87b53833b78afb1fb8d4d39b3dcbdc6d97c17fee5c67028aad7217dbe61176d3a1796a2a4256f6910ca88b9619f77da8d8cdb79008656295727da9a55ce7335e9a0ab915412f72fc1519c8466e7397d5e82f9fbfc5afd92f2f9f7c633118aa08fdcf10c1bbe686b5501ecf3997d4c7a0940804e56c8ba7ed))
(br 81
(br 127
(pk 8 25 0x1ae79e3190bd1567f8ccf20ac892f57119968415ed1f9c4a2532f96b0be5658a9bcffd1e749f419eb4fbeec8bf6249ed09bd165f60fa1e6be36aa64d15695195151c8b179e479d39e1c1b07c22a0bd3cbd5b8f3a42fd0e783751730ed8e9f39bec7ed24279f94a3af3ccf79b133cb734b8a1fc6c2bdb2d3e4a1790b1c8a2330abfcccf36e1be78f289c4048621809e4e6b76922fc855629563db62fbed8e4f1f666ab)
(br 119
(pk 8 29 0x5953f4e4388fc1881c8bb452d1f6df7a29fb9d41d28e2de58b60a32e3ff3e33bf480af217d2aca2c0d4c220b42a7b0bd964520d2cb0829dfa52f7048abfa7d4af5ed8e45f5b32ef24a64062fb5df6d27dd7cf9b6fa0297d9425328697a1a3f2b9fe5545fbea755e6b9c75e0b253fc7e9f08b93c86e0156c5b4afb65c7db217a982cbd4f6f269502b4ed965945f13ff4fcae7ffc88f85b5c5bb64890feb127fa2d2f7c8c8142f2d2f9f29437b29e689446a5b010c87ecbfd0256866c52a58cfbbcb2ef6534e24e3013e5fe4f)
(pk 9 34 0x1c402ac511d65c2f01aed01cf6c7b32eaf42923d1f52f9cb15a676c86e29f05dcbbcbd0cc3a0c858675d0ec2138bc19735e9ed0750e93cb12f50eada2cbdfc82fef6c7a7cbe1d9b6b55e5bb1458bef91104f639e193b1f9871d7dec040bbe6e6295769bd7d8c4f9b22965958c3a5542772f985ec9815deaac3171b1e43e75f60f6014f62337a32454207d620bef72f05b93f19288ab4f21f9cfc76445279c7644718b0056522ae5973f6a1d0ae8749e1ddb97c47e8e72f9c664df7a5f9cf2f0bf653d85f88a2ac94455a019d1ce026562f9bec31eb1f6cb9972782e23512074aef12f585ca36c491495de399f38dfe13e5427b2c94e60b9c4ae3f4fd5610763fc6023363c79cf0679eb6e0be749a46dfa5074a57b28e6b8cc12ff8dea6234f6f18538fe61895e1762aa79ace6b2c2193af270bcdb4aaab3fd8f628cf9cb6ed728fa5e2fbe5d7b394b15fb3b9705e577a5e2ba17d4e879c7dec7269118cd85ce09ee4906f60348341edc1db1680bac59d64c8f2733e39ccf692f7ccf27f97a17b2c0a2cf220ced8c411bb4ab82eb5b805b3a7d649cb62bb1e420dd0a5ea7c657b2f88476e444327dbdfc8bd733bcb3d69119cf2bcb45f7165)))
(br 108
(pk 0 0 0x0)
(br 96
(br 134
(pk 7 20 0x573ec58fb00c3aa48f82ddefb279a76f2bd4721d979f78c1f808c562f99ae327ee7353457c2810fd5e312929b6451e981a7dc6e4fa8b7185fce43a17ef3e869c4eba69068bf07fe8d5b7b2e5742b9d62fbf90310b43ab6395578f)
(br 180
(pk 5 11 0x197d6cff5c62b211dc3a6cf634e0a93864e76329d96cbb1e32b12330b9)
(br 152
(pk 8 27 0x7fbed16bac6036ff948074e66bd9639f8d400be9488b1f4a8e481dd1cfd84ff31509cc243f4a87ff2cb8aee56627fcdc572948ea478028347c80a9cff20d43a527286c6b0d15ce6b66bbeacac4a5858e874e54f4d36f0fe9c8b59fa73ab15c3fa77cc316de7256f2946e869068ae6aaac2caf0a4fda3a8b5648fa7fb190e63f8f00ad7a2ce67ea20b03c3fa720d1aae5f472372fdde556ff7d91f7902a02b17d9c9ce1a595784881d7d32434e632a384af31c46730b58c8a41b8fa31f6577bd397ce71868d2a2fac563738fc2445d77b94ad)
(pk 8 31 0x3bdf55fbe9cef717fc8ae33bec44eb6917b8fc713dddff36314616f2179472c86f38b616b8b2ea5fc9dfa459c1f20d03f2a1fd8c7945153adb3958e628685a6b4dfbae1f67d8ae70bda56297adaf3ddb397c71b982f154bc17b4ac4a565029577d8c779697d2f711c7e9d75e19e5b5e74274918b715acb9af3e52f9923f25397c2ffba8c05d18be9dd1c814eab90eac605a256f659185f8dc9f0f75a8767d9706e5746e3f2913b9feb67056e2239d1ad563ac9138c54af45a5ef4e519f46e3f22ac62d89c2ae73932b83701e8dca54597f22daf518085a811565c2fcf9928a9dc809728b6901a83a8dddef9216ab39153a03cae53d368e27cae7ea30489d632f8145b55fd8b6a38f))))
(br 164
(pk 8 22 0x349917be70880ea823396e5f58c5658d83600ed919773024f3b6328e32f1b1e97b4bec64b2978a92f4ec8837032448bf33169c4f6d9ec4846708b9c2ac2b2d206e3727a2c8a8ed03168a991f9f64f3d10e962e5a40c2a28f633dd5672c4a7b2e91e53f1d01bc39313cac7ac4aed9cb48b29e6553818cee371d65cb17605791a6bc19b1f268dbadff15a2c22e70aac63acfecb090e8fdff40b8d0cc51558f1c86b1854be1e89e95910c85fc30a8beb18fdf30dc5186e758cb25f3b3e6c1b060790e818f46a723f638ef463db92706e5bc89ae0d413e78f0c4a8343afb1f9550cdbbb3e669730219c0c7af2195a7da1d39428ff6701b5f8c55445fb631dc38408a9953ac69109e1d36772390ab284ea721f593c29eb427d7b34d)
(pk 9 27 0x4f83b75b38c2b6485b38ca574ffcc9d5a2ce5b90cbda4a3815e3515b428fdeeb2d9d8516cbd390994042fec6155a77bac6d27bcbc1f2c96716d4721d5a2d80fd28997d9f7a73bed1f91642a86ae0dc7ea69da65194aa6e0921d5891f892d7d97cd9d6328997905107b15adb67a7555f62330888cee62f769228c91f27720351c7abc8f8a3e3d892117e62425de4ad921dcc7e87315f2b6209628cc7785c8e6c9850eb8b3f4be39ad82fb5506fae65a68e6ab2ab5791ffa0213b4b478747313d6b95f6242a69956875bbe307df34a97ad27ba162a9a5eec4c258d4f62a9a5b0497ae43dfb1cbdcff68e8ddf6a6ada70ae7af987ef25a2dfb556952db125932a692f5380fc87effbdd5588c45957cbed8f17ec64f25e42338ac4f02b5c66b12b88c1ed781b95344fb0b9d213cd42796729aafa2fb23f8f27e7401f91cb2b8cb617))))))
(br 154
(pk 7 24 0x71d3c8a63c600a5e5660a6ff47e2b43a01f90268c0bef3925ea653e36baab5d2c7ed6955a9a74a3fb2241bc09d625f7ebdac4f91565cae6a2e85d8f0aaa48d38e997ebde22d17e1c9f2d5b2049d63)
(br 134
(pk 5 27 0x9b6244bbd17739cc55458044ef74a4257f8832940a9a1d0f3ebfd3acf35995c686ed)
(br 171
(pk 9 24 0xc96b1ea2fb1e80f3931c89b86712c793763dc96e3b5d6eb3129ddeb20c19b13dcb8643157586ffa0b29c51db87db38036d9f2ed1d3a7a453d8cc429f9d2f1493dbb4c321d906430a90c0cd4c12784fb311d80cbe27eaa3b0199753bb6cfb7982931a629e189e81596cec27a5052f71986cc6c29e15639278befa71d358ea80cfa6aefd62656932ee7673677781abe5a0f99c728a391cece64325187c0c0f38cbf383b3d189a3f57c5becf161fea8acd9ca798982391125c0fbc9e8d5a700f868d191f8197b554652b3fbea4c42b03cb844c12f8353d3bb210b2b8d8f1cd94681eb903cc9fc73f4357921d564fcbdb30818b61841090e6192e792b909c75950d5bbc48ac7be8547a0b5abfc278d7b3a8c0c61db150090364ca95059fe09438731dde28e55a5e5d17ec2e58f00909fd4e57027edeed9c0782d0dbea5)
(br 113
(pk 0 0 0x0)
(br 106
(br 165
(pk 0 0 0x0)
(br 191
(br 152
(pk 8 25 0x1dadb42b6f6aa3d459cc91edf8e4a50c5239c2d5db6ba54dbed3b0beedf73b5cc1b14c2f92143afb7b9cd0c97b26d8e7e23daf964a3f73f2e8b7db71ac6d545f1f90d4bb71c5b9cfdca5f2ff218d59c18f5c11fa1d7d57d876c9402b273247d12345f517dbe4ba450822a8fd0d57c6ab2e72269a1aee7b1a82b944d6ceb54538df45495654d7bc398e672cf62957d57d0e1076c35dbdc75c642e08e714975354173891e4ba9a60bb45529b20afc9b76325009cc5f5b)
(pk 9 38 0x311a9cbb5c869a1a8dc720c7a09766fd23d176a8befb1ae5f874976ce43b190d636e14add6db3b55f70217f4d0b60df61121f116d0ec59cc48f07c9758a2c296aa2f6e99cde2f93fdc6d75117e2a01163db1190efdac4970bf86a69cc031b154a694db41d7cb550d57d4676090554a9bedaf64b26148f14926d555f01e378f5af8a724b8556e813f0be44ae9ff1bca47e59d55153412a6812543a8bc731e06116c6fb5369ca1fcf61fb4f17e357ab5f13445a092eb3b67305424b1ac5da05b3c3bdc29edbb40adcbaf125398aa8b04b1c85f68761e679e5aa092de551a5d0cbeb93dcaa67ece392b182db00b5423d5f53b2035b163a31cd0d620cf760d96455f651e297c5311bddf6b2a29348e9ab5f6ce83a2ab2ca665ce094a9ce0957d6d9e0ac69761c79398052a8d6dc594675b1497a63972617d0963fb18370c625c963d5b11cadbbed))
(pk 8 30 0x18c80c371cc3a95d23d7fc7e8b437db4746c85c16292fb621d5beb08fe4d9e34d9f5c65dbf29db639cd0afb2f91203191e8254d2a856fd0f6292ea68aa8b10d6fb63c9f92ea680565d9cde36306596b6a375a8a558f25de2736ba35631528a510f21e9294290b4cbbb38cc897da5e72c70ad39f63f0379ec0ccb97c024aa6a88c8ab38aa87a9c12810061c38d34e424ba55f244b9dae5ba9c977d6fc0d0eb1ed21500f60d908c8654e8524d168d7da1d7d3c90b7e073d9a5c96e51b946e952142a1d7d8fd23ccbb1edbc66241b46e53663b638e836dd136cdb53dbd93eb1c64a49516a6b1eb206875e3c11bf2252bab8a732e9b6fb0561c3815d590ed38336fb662a9da5c8aa6dd100ad9aaf15917d1ad5bfc9ef7)))
(pk 6 26 0x14e65d2f492f15a75a90fd2298a16e0b2e4b9ff9d055cc520ad3b963cfa656d465382a6634a72f912197d02d8dae2dbe82b1aa6d7f122feca3f7))))))))))
(br 143
(br 121
(br 152
(pk 9 30 0x7786954d6db0682c6fc73acea5f31de289c3f5d1744df1ca61d38bf1dde425875e3b8574f6e0c7a5d399ffc137ffabd685ed583713a1ca30d8f6931e0932a718f86178eb7721dcd2773f5a83e457fc764dffec4a1b1ee445af11476e477ff2efd0c7d7b9338e875b830bf0cf6e3b72272695e7a629d9486aae4ff975ceaf0c50d833b3f0945ca68594d03d228b6daddb48d6de7d9f694ef7ffe8bf01b9759c0744872a3979c731ce41f3fdf6106bc878f0fdb4c7258aa3d5710ebcaf9e465f3c26106135f6ba91139861c856d2b91c082c572a25d1c835b0c34d556b41203c6516271abfeb7432db9843c77663963860d71ddbafe98eba430f86a4b1cd567f1b69c770e3d39adcb58ac3ee048aaa7ddcb786c57fc2f7d8fb1ec32ba0e896871a9fef74aa7cc107de5a71f6f233538f52a9107ccb777f2dc475b01bdcb5559f70c77659ab928c0cf75a52feb0bed3e640f9fc64c98674efa19d747f17947ca439f8ded)
(br 162
(pk 8 23 0x439389ab954b46c724718e0d44ca7dcaab52d8f5bbb1c9443e37b98c777a4358b90c0d8f4a3ebb61adc86ee2c2392a6ee745d6ea5a2c16dbc51c9449d48bac7399294ade04c7a050ee2297db18fb6e76a206f98cfbc45b8a2e8151033b3f9cbb69c07cbaa69ec94ff5a85e609c5cbad6325da51b52d4eef5a5389d7633a44ae0565dcbbc77b6a59b44edfa1beac6b7df)
(pk 9 28 0x1f2fd835f6b5323b115fdf63271d23fbe8bc49c6c325d5aa442f155b1b495df6711c4ae7c7787da63f7abcfa6130aaabda456269edb7658156a336f89c5fb1ecf62bfe34e16fd0effb7df6cb536396ad466642fddf6c69db3fb144e5d48a7cdb7d8969de09557fd37058fdbe812b91c2d07f31aabe66087ca6e6c516a1d8aaf01b6d3ec7a882407832d65b23c07b1ed3e86dbf63c3eaf7607f9ca2db21d7e3827a30b04daf5203eedbf13862b16294f58064fee7b96ef991aceaa85e71721e7b5be8152c0d9686b17c94b0bbdf74e2d58b6321d78ac2f539749ffb395bb1e9425408c9f78bf01ea63ed0e2fd55a719c434a8167d8c9f4082de4ef1bd5e2fc1649975694ff321dc8f4695aa71121c5faab39db71513bd4edb01e7d8b513f9dce54e8c5361d8f46c553ca7ce545467704a9b23c07b7c0a7f40a922c58c17efcfd174a5dc73b192bd0c8e157dc0db4627b50e3f2557b553705a05465240f7a8a9b085e17)))
(br 127
(br 116
(pk 8 21 0x1e6dfec67da7ccd76aef25592cb687e7de17c9c76c715b1c4940c79ed2d8055c63f6c94d64bd6ddab73f8a897ad95fc29f6965dde764a3cfdb1f9676927ee1e4ff0e4ac78196d6a4401f8e337d9deda63a1697b8196b84d64a8b8d1ff42575baf646d3855f649835a38b0d5d8f23fed127ee912794d412dbec42e28b29c9e9131e347f0165c49f786b425b4a12199def9da7112a11c5471c6043fc50b6ae5f9ac2a299fd39976e34f6fb8027b93f089ecfcd6499bff92dbdd68e2014681ef922cb51036135ea9da6b3695d6e76c5be5bef231f2cb54c0da584e2913cbef50758f6fedfd)
(pk 9 31 0x2d5de276fd02ed65abe52a345b08e24a7f3ba687638949e6b2d5b411da955db588eedc77c1fa33c4e097f03fb6768a80fbdc9c174c0d64b46b6d81ac96bdf1d7b2b9b4e28409e2f19db639692bdc86aeb3a421e921b56f5f3085f6156ff6b1d6ab2065a4a71698f8231defbfbbd0e8f8189e71275f52b2caa8e2fa956a5bacde81a3e87359b56ecb07e2d9e592542bdac5f3a736d0e8fb1dff3b48d8f14ea689dffece60abda2f35d8509da1f30d911413bfd27ee1192acbe5f34fbdd1b5a5ef5f7a32b71fe1d64a3f7058feb54ef97ce44ed6b0aaf657778198e432936fedde7fa6e43edc2bd95dae43f71e90e1c2a3fd38935a0b0481883e1abef70bdda42526b6dfd7cc9e719789d07c2f5a8fb2eef2bb6c0cdea2c0acf1963caa8548ab50082fe1c9765c2f21e3b1e40a52b9c40c9d6ef9b4ad8245c4ed1a2367bbca42f3581fd25c0a53cfbb44af2c259db12fdb1e2533bef9a5eb7692133))
(br 119
(pk 9 29 0x1defa4b53a8c472d1e4670986c80c47df3b46591f7cbe4bc9f7705ac897ee0ac4d45d6bebddbf42ac88e7da58140d6e8b138fa71a65b8e0b16e131cbe327f4a29c4b5ab2a59877ca516817ba8c877f27c19ac1623b6cfcdb03438e3f6bc1350f5e2f96ddb6225e4a53bbd19ad8f1bc2f28dc80344f7af3fd6a2d7bbf9875629c97daf28affa647d6145b26a0c692d4410e14fbbd38bf63cffbc85e2101390967222fdaf15f221608b1e6b1bc670bd5e72fbb6f284384c84baa1f81efe12d1bdb8e51bdcf4c20456a2e0b4dca36fdff0c41e388ef99861cfbc74e612fdddaf2d7c7d06b76fc5762638c9e5650e0b11d5f10ed85e4ab131ebd449c193fe38a3bdc7aa6ae50c5ce8bb6caa85ff56e57e11b69f45cb50ea2eef7a729c8e1e8cf68fe58a55bbb484ff538fdcbe70cc70ef8f8548fe1781a5efab64f)
(br 79
(pk 7 28 0x4304f4bcef4b781c309f5f36dca54ff5ae3a99b631c9e87196fd5e3b75413eeb711c9dfc128fc64e56a4fc70b1289f1736deea4099f22dfc5f5350d94c8eb504b14a58f2baf64a4e2bc9e39edc7034f98fde76adaddda04da3e46437c33c93c4b3757c3f0639c51cd11cc1d05a0487bf6b947ee5d53295a0b9de1671e5de3d795680d8bf3e7252db71fa2b)
(br 115
(pk 9 34 0x25877c233b57ed4484ee570580f54f6ac6a2f6fb096f7f4854709aaae43cb54fa584b1100f0ff080235438b0608e297bf286f7f096d5ed19f1c8b6b019164b7682dde355bd7c7a4fb91f6b47f8647077a346e5712ce47aaf9df69afdc9e7bbb4be535f6a50227f0d331c0a7f28d1bd682d4695161097e1926edc701a128be2b518deed77e3bca3625bac03840945ae9cd6ed77b986c94a04677132d6c274ecb603daaa67fb2d379fb22f844471aa94b25caec3cb05c49fa62511188c9fa793eb96f7a53a5af62d87c23f92c91c3b09ef3e4ef4135ce29d3cbea4c76671dc35a3e5dd10edc60e81f118ecbfda0ad29cdaef28ce862dd2daca23f40a9a916e2c0932e19ff5b16fbd16520c11af69ed6a9a04fb17fb447291570ef810c30bc66a25ab2ee2311c1f033b7fdaa92e7f008f4b6ef4ebe9ad4e963f99c3f77ab9c9cdbe71db1ce94f93312c2f77b490be6fa4de1d46278ee0c0782c9f8b19c5f512d94887058ce76e34cff22cb68d5568129433be584f7f0e34ddb6d)
(pk 9 31 0x4732e64c5db04a04163f4381abcaeef2512c43c2f20b65c0ebc5f85f9977b1e979fe65f2c6bb53e468e030ca3b2d2877c2a42e8ef0f494ab837aba44948bd657cfed2c3ee08f5e7a32f5ea6b91ca34ba61f72589be3e293c36c5efe0b2bb14944b57d31a529dd2f3cbb42207855f7be38f447409c94a984f25ad4d691138be333eff8ecc7ed96b5502a6af62a2d3746c47df14d2789424a5168163a9b682e1b57b43bef5168fbca522545394bd4633d781725b6c46275a8be76efb887f11d6a828b769472b9dd6e7112dff255b03f06db1e98f86d70fdacd5ed293927a9847395b04b4327fb80d0fbc5af76d19077878effb5c556d98edbc243af8f4e58a7b991a66e3d2690cd3c24a4da815305c6faf0e44b6d7bb1dab10ebd6bb406a8dc45a6d2f8e42788e17b1ea5bfeba79c987148709fb613d6a3673cc472ff2571d40a28738e77192d5b36bfa1))))))
(br 137
(br 127
(br 156
(pk 7 22 0x8b17bf8bda5f544f9f507c7f4206353e7b6cf14db835cf3e7abda5b97e1fc5e8d439688ca383eb7794538c35c695521148955b9fbbdb45030110bb5d5cedb258c20f8bfd4c9854cb50a763543a828fac41f5bd3da9cd4b07d44d66d4ababe484424b031947c0187a5e2fa9ddb7b21f64c3bf)
(br 116
(pk 8 32 0xd72746abe8177b3dce8b814ec239fa36faeb6a9285bcf255427ed09edceb84dba58ec43b6c246e9cb7d55aa9f11cef4a79468b623e78055ca094e8fc1dfb18a85c6b715f0fcc15e1fb6b716d3a7c94a7f6277c826445b7d87f1f05be59e93108ee9c12f908ee66d067da3f22f54bc169146c5884a308f6fedf221fa2d93896d5228df13e653a4fdc76c396947b61abb06243d39472d7cfa8f24735f7e53f880d4fee4f)
(br 160
(pk 7 20 0x2c8254d0c4ef711ca70686a7df5446b8bf0849c1c7d8442cba5f9e6d91c65a2fd1199e4be3f22216bbaf18c113e8e847987a96f725ff40a52df646f132e2f0d522473ecab3e622a1034be049a619a7de547d93606815634efe2aae31988c2ffcdc107c0a9f34ce823addfdf4f2f983e17cbca6cf11d09d69dfe7b88e53d56fb7b1f74e23bacff29d0beb5557)
(br 172
(pk 7 24 0xbc6f719c995521435bf7db5422d743d16063d13d804245605ed9f6f73ac8e0b6aa8b36cfef7f93dea535aadfaa788ee61e9d5fc4705b7ed53f29df5c6f74587c35ddbc4f41206d56fc474693c4d84feaff3aa51379e5b)
(pk 9 29 0x27bc7ddc604f02a6d02fe539292e13fde19ef0e25cb199f3e336cf487423f0fcdb4dd3289bf43c876c43c6e7841f1165e0edc68d1190ed8ed36dfa964afef113ac9acdb6a2ddec06875351b1e3f7ba355c10c8cdb2fbf95529f8c17dac8a549d71e5823194dc16ef914ae0d1fdc665a53c8cc0f994aad40d1fc9107f40684b5812449e00964860b278254e440cfc03914db4a7d8f1f30c4f36a1e9f1f90dd9f29b6d8736db9e1f14217343f09e503a50c5faf643fe6f288d22a583ecb35d0947058be4a97a7ce3ef5576a8a08dc7b66dfc87e8516275107cfd53c39f93c27b6f088dedb9887bc5ffa229e8689d5589546c47ab223862b64ee3c51ed55c5227b154e5ec0722a2b535b48955c7f0d3e43c7f590c4f05b1e322f88fefd4f1129d7c50d57d6cf2017384b86dd0f16e6e4376139f88e14eb7a30db47fdf896c9d4ffee8dc273d6a802c227a62dbae58ff1a6aa1a6c6946bc52f7fb567bfc65a7fa9e44746ad58f030f36aef6288e5545fa3e5a88df2b147dde23a10b742feef5888e7ebd95c1f63ccb50674a7333e54fc7b63fcbcdbaac659e27fb)))))
(br 115
(br 156
(br 133
(pk 8 33 0x39e71493f444d1bc0c77733ec377393e5aecaf2aaef010f40dceb1eb38a7f6cbc4b68e70f2bf5c77c28d2c48c5cbb7becda7ce82d557c5bce27a88442376ef594f8194e9eb4a825446f7fce6d777b09f6c40afb0bc9737a7f19b4b128d7ccaf8781f58b5d3d8cd1739b4c589e2330be83eedcecf8530f68d231118a35b5e847730f5295044f07c84520c53c6f0b6bf5c77ad512965db627a36eaa583e42ecb675a66f466f9bb4e62aba6f6b7)
(pk 9 32 0xd7355758a37a2e8d57dd445c1acc453d41175db546f6b9627e5555fa317e226b43ad28c4a24fc9abe2ed04a3253b062542b451aec36a2db06e7ce35b43ae8d16c51fae94a89d9551d5debc2786edb35e3447ce01a8fab128d2ed91966ae7ed0daa637a1abda3e35049ad0e53a20dfa9db55ae5d6251a26c29d6af34c6e12983bfa2aac9ae0e84113c0ebdb6d7096bd646a5b6b9ac4f52d58da0236b288df32821e67db1afe762402a6d317a7962bd7514f04c1f4d5f1e935ff1d99a372994f3cc268cf125184d76eb3b123114f39cfd402da03a9e4f66f1749e36b598b0eb257eb88d6946af1b414eb013ea511b5c3b9e574a58a9504a7b01d4f07a20ae551b140206d56785eecd6629bd64e7d711ad64caf0bb5e135e60565db6a3ce29e73d4f2d9ad0ee6237dec5a04ae96f08a3bdf6b93ec2686db10f8dabd22d937a7862d75aeb3ae51dd08ef7b0d7b426c284ab57b7246f49e9fce37b0b15ccaf26ca50b6e753acf991b5d84e6b218985655e7311a3fa4a70a08ffce7268edb13cc4684d22bff3e757f1873eadbf70f))
(br 167
(pk 8 31 0x96e35115ccb258c7595c9dea363901b4d4f68b15d968d9de97e519d13a0d972215dc98968d99516739f1970c07aaddf6841a89635e2d25be50ebbd1729ae61cfe76473f4b31b1d9de77a90f163c1b3933981c8a9a8b556527551e8c51adaf95ea219c5c4ba65b0904bd7d2d69eafe2054d39fe6e56491f91fa2e19460cd6c8bbc1baab01e5b57c0cef3d88b8507dff211ca2c6f7626a2e877c47392367a9960c4d77a7b57d4d8946a2cb6aad5cc7b43a98de5b35aca2e7cb99d62caecb906de206ef794056fb629d1439cd1b3b804f3556afadca5fe05e0f60bdcbe4ef874e773219ca1658e497d55592694baf7)
(br 116
(pk 7 19 0x21d579ca7c8b5d1f9db02953b5ac95370f5849e392eadadc5b090ee944f11a1de9e459e955eb3b4fdff592bdcd1b0996b604f57af11f5e729847ceaf32acbe96dff6a9290c3ce6591aee45a1275b239a7daafa1e61f1189735e13edc9f4ad5f7)
(br 179
(pk 6 26 0x4f8756dda5205a4c53448546cf4dd5ed5c23bf69d896040b13c8413161dd02afc26acb30ad7df5a99cc27fb835773f43c0cd6b1)
(br 171
(br 152
(pk 8 27 0x1da6c010e7f1bd8d4ffd54680d05a44e425f1573be89ce0cfe8b86007c3591e8b3b0825ae70359867f39db1cf84163d2dc7a027e3973b58255ad55363f4582d44243b6ba6e0362a8bf6130ffd5c4b4651c31c9e87efb215c96e58cbb663d894afd6c539010bdab8082416c3a4d22bbb90bfe016dd927c94e5fe009cbff52be7f9fcdf5d4611e8dcff305f600ab9941b9f3aaf157cf5ceb7254cb26f5618b46aaac7e94860829b6b35dfd84d5a20ffa9d6370077553058946aab1aa8c02ad6e7e06c9b6a89baf81e3553f510b3a82d22b71acfe0e8b4b2b11fb283f7)
(pk 9 27 0xea2987ce1143a2690c22527ff70643d50f76106caffa1d672b552965dab377c8bf082af9d665f9daab112fbcfb3cea3ccfbea3f43997662ef21e751a1892f62750102dab85a728ef6e08bc457eafb2dc3ecf46a1dde7990f58a67981f58f3b1757790cf643739d40d4862a369cb02009ab963bfda06365885e874690bf822427521c364e3184976abc61bb9fdc13cddeb13ce9db08d0f806a7cfea0d8a7b46c57e525017b27ee650f686d2094127679fbb4a6c6214f5ec9a3d31d136e41f78bab39453d9e6b76a09ef844db28afac7b8ecd54d2a0f90b3c7a9b6580d9fc23cdbea81058afe47e8b1dc5276b2c2d2f912bb82d0c7a654d8ff9c734479bafd8e77fdd5469d6d9e42f6de2b4f89d72229b1f5285e4bb6cde9829f62457f2a2cf7d9ae844afe8b875deb407ce460df71eb2f554c8416158f4e3f95199332888570cbdb574ad435974395d9eff))
(br 196
(pk 6 27 0x76efae9d1e8d5ded545f514303ea35c855f6926e4b22080d4a1ce6629ac973040c2c51f55a750940a9b556e87abfeedb)
(pk 9 38 0x314f7a50d0b0ea1a528108a2d9ea2d51ebfe737d9cadcae623a48f4350205658ac7a3bdd2879cc6a7cf9f6cdb431a824b49bed778ee0d650e28daad77716929a98e8966e69ed77fd0d2aaf8961c8f6123d42adc1b80f2965c0a73802b749a7b7950d99419d73e3fbfc254f6f29942206b72c72051941c09479e9b1dfed45de0b7069b956a93c07e20bf702fd9eb61ecb6dacbfe7227a1d6e7703435b0313b13dda1165acade1d6da116229eee379fe437ac9553d026d9ea82188ed6a8ca24f158b6d6038b1cb4a7ba6c212e94ebedd675d3de9e422fcfe0f95530fcce4029ee1d06aa6aab2c26a129f027e4e626e122204d98802d55960c117239f59c72cab46aa0cbe68e23dab2b80e18024f4d891e1b80f128245f9c8aaf283e7f8cec565d62ef01e9ba8c06733fccab33e0dc1567d5df6058dcd643ed09f44b216a7ee1df0a2e7f92bfeb121d22eb66b3ba22dc316c0b458f553c53cd6ffb4bba829d868ee2586c082bc39615f3817eed739a1cefb24dbb6140c5c759751428061d659a76dff2c444e3e71a78026bee30cf6b311e9e54175b6deeae3cfd941ed87f5)))))))
(br 99
(br 163
(pk 9 34 0x11cdac237b7e272d886650c587a8eef362a759e08efa5eb6f47c961add8f77d790e34d5a6ae3ef5d58aeaf055a80a4b3f8434ab67679a8c1f11cda13d31debc3b828be9f0bc1791cf325691dc8ceb0f7d4051b76d2a4b12b4b0fd2c42fedb54ff12ca3a7c47961b42593f525611188e661b67623d4dadfa9a19744b5a57c68930ee1f532d6afa8d25195debc06337d6d9b7bfc23ef6bc8e6592c9ee409ef9fb0ccacf0b87d77c22384e4b58f69d5a3a7cdbddd8a81ea869313688cf36a88eb76fd171df08dac56fc4707dd6d54935781fb619ab7b8e8feb1cb15fb71a61ed0cd29b73af91909f3c799264b47c1777fd8faeaaecb7b820f6f988cca378cd84a56a7f8b168c2eed2f9edabe32866aba93a34c2ba09aeedf9d92e7faf00a987aaf6289c8e1f30686f9ea58d7a35aacb0c56e23abea6c797465bf0b9f4eedf9af62b634ede7bb61d)
(pk 9 39 0x1da8756e06d7398ceda18cc875364713a3e43a33b115f0ea50482e3fad8ec9e52114661101a572bc2e2facfd7cce6fb7f578058a110302b0680d13a7c7e65bfcde90ea521d37b5c77fdbd8fee69d09cda76663afebe51f778cc0a18ab9b6cbfb63c874c8b6cb798fbb64b23f55a83bebf5dcdb5bf1866e30095517eb7597fce62609e2b39b5caaad4ee331bc23ed9f44f25ad2db3946d04b5e658bfd7f4ade2ac1d0bf891ff1e7f814665556a6abc66d8af6db141777075470c7c1d6ddbc83aee71a1d18b5faadcebda36863a40daed8ad7eacf468c9c3baa9dd892704c3ffd19ed9dd4926f9b9023847ea8ad31589fceba4ea6d5e87fae77fa628cc64bd3abf94700b3e1d09ff6b73e899ce2e3b36b151f5889e2743aba0cdf50c471aa2d0ea2e5b26d69e7bf05723b6f02be673ea72ed65610fbd5282627769fcc3b6a9ecf45a74fd5eb55ece6fb2bc45efd4d57cd75b7da882de526d6a8de9e812f446bd87f01db194e83e2389c6153510996a2ff4eda4e68b34ebbe6188265f28808ff3a2d5aed8c24e2233d4cb29936d7af5ab1e320fb7e751339d887fc227cf2e84fdb0e994ea11fb55ed3109969cc970f))
(br 97
(pk 3 3 0x3dc26875f3)
(br 156
(pk 5 18 0x2a7b0c3a25b26da1df96fd5ff5f63cc7d6eb545be6bd80464e665)
(br 81
(pk 6 24 0x7787555b3d3a011b6e59e64b1391bca3b5d2962bd63c798ff899446edff6ba78ead7726712cf8dbdcd7a3627ddccdc177914e63f)
(br 181
(pk 7 41 0xbb6014eb2c9737ae08ceda34469f2ba36c7b3c7aec2b43ad3c1646c34fff1254f60922994773fad8fddeb25a871c859ddc77853ec6dc137a2312b4f1a8e76c73f336c04ca0922aca7b73f53eb7e8dbbd4b738fc945e737d88a76f5f7095c9e22797bf53d8248af705c0afb2daf13ff50f8f9b6f732a6c657533)
(pk 9 31 0x3ac6514f7ca6d645b0dae0b32fba3e0515d7bec6f39a2e812bc6fdb3ec3a3b5562ab306bc9e8176d77d727c9e77b1df5639378e40bea8f81b56529495f71c828e6985627c3a230568bedd4f32fec23826d793c562bdcc558de2345cdeb828fa36a9e875ffc486724a4afb82d3e19068157ca4534f7e0770de227a8fd53399dd5fd50e06dfbecf38b1d929fc9b36fedb90d11d16d50357d6e3546b3c39f1257dc0c6a4d816bc068a091fd495fbf7d9cd64ca8143a99395e6513926c7b559e0dcae3d05b6c56a28b789ce1e7d43a8b63c1678d78eecafb229ccaf727d878ef7eb208fd6985c059f79c7aa609428ee2e8dbc99a790edca9ed5eb287ea879e3f6733fc9516277bb68ee059f4ca02b901eba3ea687517e2c79a79150feacf6d8d4b4e6b75b10ffa728d67a1d6e5adb0caa65a3260c8e18a04da57f6ca6bcee7e39756d9dd1a79f68db7df143acadc55515f36fdf66533))))))))
(br 134
(br 99
(pk 9 49 0x18faf62891d23ceb2d0e5e8aa528163cde8cd6aa6a89294717ef99cdf4e51702bdc4bea274e5f7acf84d1adac26b43caff1533dc26dbc0a81533239ed47ca58cb7e052bbb8ef81d01a6c46abf185d238caddc6ed409db7e6d78ad9ae571af0f5913fdcbd758af5e6d7d85efef50b197e362197891c5782cafeeca13c5b5b9fe86abdf313c3d2ffabb44b6075a5dc7665beda4ca1883e6f5b40b57fb8964db03a5b6ba04eeed726b831f50be3798047f7b1e6345d4d5047518e7d8f24dc7f5e2daf9b55376147cb6d73b8dbee138995e09bcd3a5b19b92d5e2cab2ed710ea6df624dd7847e894f78789affbedf3132bdc8c9645bd4b32fb5173b88e8a0ec8e2c89ba9d80c2c8dedf70c70ccb2784be377b03a8145de6014e8f731b2823fb99199488676a6ea47c239ad9dce26acf02c556f2982fb5ac351b926d525cae06c79a78adf24f388b7da812c73dbf3ac3c6a16f5dbf38bb46311fbc5b4521f4d1a32f71f8a6b6264fd90cd78ef8e1d)
(pk 8 42 0xe403fa053995c8a87a754df6726312d0227e369d032f51751a9b1c0adac48aa81294dd458f12dee2b5046a7cfd13ce686631e7e20119f5027fb91d8f7d4d89b8f9e3849d7d78804baa6cb2bbece5d7b43239af653ed96799fc618d6c596ba2e33bb51afb451912d1f615ecb67367899f53aee2d9dc35e97846ae7058fd6afb63cf73193d3acf3e89e673ec3c6bfd757689fdea61b4c664fa2618c4b455971c3a2be05f33b994778746771))
(br 146
(br 127
(br 122
(br 109
(pk 8 24 0x1ee0301fba98f2af8e2dc1a6ec7abec74d96f4d00cff54034d9eb5cc77bd90cb1eb2f96bb2d4c54a70c7b832d69efa1cff1554da2c8f4358f45ca516d77fdaa574304f7cbf3cb0f01b7df2da6479dac9b54d5f2394c0c2c2bcbde5275c64365834554845506ea3519f3ddfc8a60dc794635865132a60572f4d1410b4ea995d629ed4d43d858e317dddb2e6d592767cbf1c761854ae47164195d457bdfea3b03786d51e61d8edf0f33e0f8f2266d6badcb7ea7e09fb90a6ee25328f5f1)
(pk 9 35 0x5bbfd0f519490f5c557cf5616fd4dbe11c392e9b8fff738fbd2acb15d2a3708d26c7b1c1ff1a7d8f2565bcaf94208f1d0741f39854952aef48a6faa21129552107b6fd4b58be6b703f8f9d4393a4721855b5e51def9d655960cdf21a26390adc4cb1b501829ee756ba9843d7dc87378b39bd2f515d607f8e2b7385e8b4b123d54d17f0d6402a13cacbe62a7cd0e43d9359d6ab1624c15348494f252a6df8543e3a9fa1e1e0abdc85b4eb61238df8bc97bb057dc468711e559f207d281a43533055f6394b1e9b10e867ea2c509b5c1f39937aa3e647befe13b6e0b915109b2caa982f97792e054fa99477c7b91a501abd9c4ea767101a849d6f44297c7d0f36884cba7d2be5964b94711a5e878136df9f19d6df790737ba8d3e0521230647a729fc44bc845543f5612478478bf5345b9fa8d0e76f91ac3229d52b1e8dca69b24c12aba9a4b8f50df353ce936a35343830a73b9d06b3be53f880ccb54f2a21333))
(br 115
(br 109
(pk 8 24 0x31d563221542b9d8e2fd461897fe75eb02de46b85623365a2de5516b9dbac469f43db9861e46f147623d321be502da0312cff3fa7d1f0bc7a3f27de4464da9926d5df2dcda262821681033167b54f08dc14dcff437c84d36c736812791277bdf11578a0f7aa9ec2df3f1d91c09f057b9525e53c3bd6584cc14a9787fdc86a686a75a4834dac70961f7ba57c430413eff73f8c1cb694208f7d67cec9f81537b926351d604963c898dbbe77cdc9b02f54778e3cb5417e29d71)
(br 117
(pk 5 19 0xe2f1398919b67c2fe893611efa96064fe38940f6f7cd892f76262b7f8d973fc231369)
(br 156
(pk 4 7 0xd63647ee9f29b88ef8cda33)
(br 97
(pk 6 21 0xeadf3893fd6749703f9742b9ce2954c71499fe258da7e3de3744b312f7aef0bec46c8cdacb79309b541429fea78e7dc3c7905a6c61c7d5)
(pk 9 31 0x1b645f641a95463d06338bf438152a0312d092e75a651c258fdc4c110fcccb791bf4f540b37db7c4df38a6cf2afa7465fdfe6cb0283434f99f38d9fadce4cc111b753050dfe559230e46fec9ec8e0dbe86a8d8ae72943ced0ab739330528bf14fabe6f757c9637d6fc1383ee8687813e7aa12dabe2705c53e309f64beaf151abe40a1dc4f74d8f7eaf1867fa12746f8961151d3f17bb2e7f9cc509835fc0c3e6101c3c737d220f98203f9b550f63bc416259e66e463ec674af50bd4cf2e0a6e424895506499366f4fef99fed529f8b1d1f0ad884611ba92c9b08e198faa8f867973edfcff0aa7f489ffb1f7d47e46d500df994f1ceafe19830a8ebe2f7df3af39d670363db9df0fa2046482557afd9f62106477fceac9a185e3ef1dee03b710f4d43304c9a048efe1e416af92deea62a17e9f62e5811fec1a445f8256620191d377bd36aa880e1dff8d8235325a7d9746df3d22046bf6ef05bdc9f7523be6bda44936ab98abf0f13e7365d22a312fa997768d93f0f13e47ee48ac42a9bb2e4702d82f99fe054a2512d8ee212cfe46e7cff6ab1d374ab48b49e5372f)))))
(br 156
(pk 5 18 0x10f5f6a85e8b5347affa8c7e15389e62b369db7eb2df)
(br 169
(pk 3 4 0xfa7fd49b43)
(br 185
(pk 8 30 0x3e7aacf94c1779dea3b2fe8ede477aa3b214a2b3de89ff2cedf9969f8606aacf75b92a15ceffce89bdbceb4c4ef51fb54f2b528e798075445e7ca7427b51fe6cef9be218b239d4ea1784530964fd44745ad584567387b1e3ddd447422748c84113aa19fa2e188def7164076379f1a8472592fd2052643ea9d7089fea2b12d4d77926afb571e09d09cd228f8d5beb50d5bff4ea66d221150bc6f02b544b072a07f3a062fd22e343db7a7fab7ced6ac2a251cf363fec25605bed1d974ea3e156254d373e756c790cec1b8fa99057d5468b154ec5f92b7ea6851908be5814363c860c4705fbeaf9d70926d57f27b6f90384fe2580beeafa9a49a8b7ed5f1)
(pk 8 28 0x71c0928246464ffe91feec7e42251cb3ab3ffc69b847f5531c754199f4988f8ffa9e34c6f6a947733c4e63f11e1e3bcfd0d59088acc1556737db6875fb65367d5938bb1087e2dfec08f4e6fbeadbc96161fbf83ed32999437c47a12dcc0ae35055f739dadc2e8b7e3e8fc573e67d0f07eaeecf97fa893ae62bfd85865fc02cffe4964e8fff259c75ce9ff6fea51a6d511e1c3f064bf59d57d020622e59484b153ca449de304a19c4a39d814da324fa9d05ab69ca3c92cae3f3e6c8848eb73b0fcc7d50247fc4e211f6f57c0fe93b5585945fdbe4dfb8fe04d11f7ab56513237814edf616aadaa3fc221e7e4f886e208c6d07522b5bdded1d627ffc9c48345fb564bd7e846561508eab0b3e66e32d524c0c0a0592e558f))))))
(br 119
(br 122
(br 163
(pk 6 23 0x1939b146df29d35b6f214a05829fd8f47cca128a5a57257bcd4f453d94d05dbbe7abbcc7fd3ab4f3e91d9736abe71)
(pk 9 35 0x1466ac338b5d8ac48aa7fa98e3ae302d781ed2b473cc6f63649adddf8e03ce72a833882ce6d739d4e7fba82fc7a9a1a499cdaea5adc7ed603059395a2e4e9fcc15bb5c6f1eb23c556aabe0b0155ce7c7a2d468784430827fb122aa2c1f2542ac8ad17059a8867ee3bf0af9496fd56419e58dc20b125b954ff10e3ebd1707c7e7152c44017a8aa79082276fd8938d7948bf30d34295d8f5957d8a86926a5a2e3feb7c8874ec3be8f9beaf62a2ec7058bf3c93a6a49b542275c2d753fa0ff0b43629e68557ebd0d24d8edf4d95e3f8795f38c0f0ac9b4a67e0f8994671da603daa15898f5bf52cc57385811da0a9a254998f646f2f7f55f7780ac782c6f534d6a62a89cefea868305ff55386250f8b1c7b731cfd1f6fa2f44a2794a5cb5d8ee3ab2a33ac328d6eb233a361628b9112dc238f6609e4e74377a50954c06c4fd71e256d5055f28a8d263d098557126c71d86592dc6bd6a384d8f3ad2643a27599ce6578880a165bac9e4e58f41a1349309954ebe528cc7a35f2ca82c8f154e77cfada0fdcf76de4a420531d082d599737b147b83af82f8b817e3c958931e0a868416ae6e7da59f494fea5a0d17e24dfef906ffaae47))
(br 117
(pk 8 30 0x10d4d02438e1bc864b0d6de3258e24ffe3c798175062fce3b285c728b1d3fcb2770b0244121b1f4c09147ae3e284b089fea6fb15b8d7936df6b9ce0a6bf9c2c6ac4a9b5629d11abaacb2e25983656f17e85c702d3612d4714f2ede3f2dd8e06270bd96a24de1926af9370240b8b7fe95e4737f170ee7112df32283eb7e70c52a3f45d8e8dac5b458bb8ffaf02c574db7b1d4137f5dbf31ee22594d26af9b7c4356c7c425add7b47d62cb07c2f19625a40b7f96e7e12e5e59c76de511fbc9b1ddfa92e1ffd90fc8ee518e2671c7cb5ea6d713)
(br 163
(pk 4 10 0x1de8f508f08ad55f459262399)
(pk 9 42 0x6868574a1ba74fb4c554aa3e4d9cd176f9974e73fccdfb2a36aadc1be502d78643c21544128e14df3f098654dce52227100c7a036d73ee06185bc3513c8bf6aaa60928c0d7be4074b00e19394614c80e9c4b219ff50338e424ba9d656ed54dc5586c5099c49d0f9596ec735936179f74e935341aaa3437da8e383ea7af075f04378c15663aa2d39486d989ceeec501564b3ca361054fd54d6ed506472b20c4bead55ab154afa6c5096844b4e60add5f50425d1a07dc4ae20f85886c7d7a8a9a51863f18a797a95afb2a5833644b52c856ef982e3e1883347f901d384b63dc47fde71833ce3551ade1b5d1730fca155f07dde0b408acaf714aefcf93bc0ca390807ee3f3bc96afa729fe84bbdb1fc67189d6a8d909154f1cc79f60ddc12ceb383a75a9c657f90ad1574f5edbf3bd0add2b4b01abc3e1f9d5dca343ef05b8877fb3214d18fd5f07c567313addbf30589579c44db415f4eaf8346fdd4d08819297d8969553adcf23316251b77d783c76b8642c9b1b4aa71339d4fa6d099938b562c3bce6453fa74cbd4654d09b6a82a23553b5d1f35a2c9b63c3c433e8336997ca5e7f95daa3f1593647))))
(br 115
(br 122
(br 156
(pk 6 19 0x10f960dd3eb777ee2ea1dc44ada4fb931dd351734706034a6e5467be110f46be29fb9a96ea69f53541396a9c77c9b)
(pk 9 29 0x95ea01f5d39ade7dde7f65a2e21ea7fb5c1cdadc8449051b304f2a357ca7dc97611d674f2ed0f3f2dc27dc5f2427f0d2f27fbc712a814fe4bc341ddc5b55f25c168bb5d22c287fcc719cb69daf6d7617cb2dee87bbcf24bcdc94a668ef289a3d3c5e52a60a9a78959e28358ee43fe8ef9b12cb8639fbd29ef9ab9157c91c344a6471c9da7b1abfe73628ef1dae8b61159c42a9f80d48a6edbdbee743a1e23a4c239cf0f547238d7baa2e765d43d36dbd0d118374e8f3a3beaebbc316988aae623788788eb2c972be91f5e8da2d84277a86ea626b5d0eaf9748e050e574fca66d435f3488147e60a8cf2d55b926af89a5deb2bcf517006fd53ecb0292e6d239825653be5b847df1547affa9974f2ec6d616faf626a1cd660a8daae6391f92e4a8fb9d849b27ba6864ff52902d5f36bbcaa12ec12529778db4e823f88352a4102c7ec22b3890491e11436472f60a20fa36f9b50da3936eaa6247a961dbca31554e6e6df6e390452923c2f25d85b79b56f3bee0ce746ecb1d67d96482956c252d969f1552ae50da260b1248b88e2f2f91c7bcc49c41477ac718256afbf9f25d7ba1db48691c49a9a379d3a926a6714d80d10fdf7c430bd565cbf))
(br 117
(pk 9 28 0x1e203740c294d9f86fb43cafeb6387d733e916d08eb73b07d493305896a8766df111dd46d06a203eba60240cef604afa2af926c4982d59ec8505934237726f9a6fd4ff24d459e6b28d9fa3847d5b12d5304e326f39d419c9b23c4d5563581429fed594a89d4ee42f5bd9ea3305aa6b0556da64b90d5d3f0e41a2e855146c7ad705a1eaf7588e221cf54d99775313b7b3f48ed4da546261c6105c14dd0d2f3bbec56f1eb02a26b2eabdaaa660b12bdef83f428f456ec46f99c8e493435de8dc946aa0a96a8ee3f4f7aeaf95e6aa839e9b14ef8278e2c69abe1c57d74db463bb7016a73ecfea2eb3fc4a593eeb25df6771b7e6d70b21119dfa589863bb6f539b8b12c4ac4626b9c51d75aedf1b7c57b6908f26cf2368f4fcb7763682d266f8fe9cf80bafd58171)
(br 167
(br 92
(pk 8 30 0x5892aab02956e83a2fcbd25dc1fb4f652e82cb903aee6510f79cb2cff21a0b398ac7e31babca5d20d07b19c0cdebbc9707e447117887494de9e731f9959e33818bf65c1f7533129e573c61d6131f81975de459e40e9cd187924dc440a441694ba179d798b9175de7e38ca8e73ceaa63f1ce0d8639062c5de6b2e9fecb0981a9a1fd68da9687e8735e7169458f9ebe09bd28e31a366507df72ac2aaab4891ce738ef8eb3c77cdffbd497639c7de058ac22870e644fdc4cba69be4707f0d7406a4878344a877508f2eb3c7e23d30cdee49a19754d504847e527fb2dde23d573a198e252319230e38af5e2053fdcb3c91fa3ce93be4c4847146df522eff28a72d5588ec1)
(pk 8 33 0x5fc722028e50cf9f53be778f2e65fef4dbe98877101a15bdfae799e1b9c60881fb8fcf8f3fe4cf25d0694d25393bfe9092cf9bbc65d4fe6e27f38ce5e56e23f9417be607def902a0497103d4d672585eaf3be305f6e239294d3e73ad23ca778cd673330409c49d509a3b93e68347cf8d4b2c7b81fce99dd55fd99e3ab8e74bd02b2c1bca51c4b30589df15f0efb7a9147ef0d4c560c4b388ed460b7b94a19faab11d2620d3bce3ea767f625f48496956035f7adf43598807c6949d72757db73bf2e23d2c3dd02727725a0b2c0a16afa44bf03f9d533bd51f57f9f606e7125e328dd871ef67fd62596aac4c430bf1))
(pk 7 23 0x1a3815ca0f2aabe0d0d0aa162585015459e86f513bef0e3ad1d5800741f0685a0a77dd75465143d988af7384e72bfddc4c713a4dd5551abe4b836bfba15559c5867b01b834ebb3dc9b638f54c934bc97059cbe65d4dce702623b4d0ea6b428ace3525d4d85559da8d03eedf3f2bd44d6a606c75e89763e931ceb7169d5))))
(br 181
(pk 2 2 0x19743c47)
(br 167
(pk 7 18 0x2c42f1409de2179ac6dc42e47dfca5eab23b77914e486823bd09e78e20d9c67e5f1e667b1ddcade25bec974abccf9adfbd64950b88f7cf096f315a8217b7d947d3189a733932837a04226362914e541422fac91cfacf192932ac9df9c23adcd3cf37bf5638ac8a84c75d10d054b07d02e70612af928e1badc25b8fd2e84456df73a1efb48d78799f6bd9e85eee70313)
(pk 9 38 0x218c6e745d8f15b3c711bf7113bfe1643a238e7b2f49dc5fa9a7111c43407a9a8de186ec78adff12c434d9fd4c79cf459725c4b4ab67abfab31ff63bedfe2917986317b63de6df814feb1f1489908ee63b8f118fa9c56a7757d1fd22b2897cfa8a7f4fa440ae5be37ef304f62dfad446050b6b39c633f10c2d36870982bc305b9c56f30667bc4cc21d141e37add0aafa6ef377a1ae767e39c76cb8c46c25e3beb8ccf39daeae238f5e249a6e5d57acabe4de909bcdbf39ac5230f01627fa42de8fb1e97af6232c5cbec5f1591d0edbd22f345c2143cc665c7d5be13b594b7e5d29f89dc67d6047205c469b173e287bad7b48b7c7ef3195926c2606337d1e7c6ca27c8e75f1f732c51697fcf9238ac476251cf6fbed223185fef0efea236fb1d4de6cbe233718fc9b3eb1c5f8784c0dee2f))))))
(br 119
(br 152
(br 116
(pk 6 19 0x1b69e4f777f56aa277fc06f7fa8b6129a03daaaf9ab07e27bf691aa74dbe626cb71e5b11746470243260d6ef77db1f1bbf00f1cb585e233be65b7f234f26d75db)
(pk 9 37 0x18f64ff79357cd3d7295d8a8b8aadf2d693982ca746d1f6932669e8552d6b785ba14a7ac9cdaaaf87d069bf8a3f16705b83ee27168192e574f7e2eef98665e5ba2bfe178db6aef1643e0b5ca7922b4ad4770a7a519694fb820b2aa45f77fd16270bc87e3f4035946babc50c67a70ae36d21dd64bd29fee8fa2c4eef5aa5ff62d3e7efc629c9a97a1565c60922e1218c84cda097577bfe17ca9d58a9ec0cb253c6f1fac4128b915ff45b0af697b8c56275abe7d610ddf4589da5e245866d1e96d1f76b6d5f4a9be9b23825ddce68d0a69c4daa8bed5507dcb39051b0eb4e34f1364177bacc1f739bfe8da9aa0be71f458ee4d2c93b6c864715915c6b5425b9a782c7e7fbbcb44736b7cc7c578bb4a3db16d88f477af9f56d0f7e128bf1e1894db8c208aaaf9fe3d6aa8a8d0fdc7e07f6c135a2d07d4eda8b1e42f7fc656e21f726cb6e09b41f238a75bbe69612db5097dfa8f76f87d8f5aba9c1e369fa317ddbf2db6d844ec7becb5d5a45adb757d9d7e5aa85c62df096a1badabb8b7777ccc3a41797df4434ee7f17f))
(br 122
(br 115
(pk 8 23 0x3153a7702a53f81d7a2e53f71bd2b3adfea225cb1dd8e52fab752d1f0bdf328e9e115e775a4f785176badd4d63a6c5a136b829e0fdc6f73a8a2ec22bdf27b6aed9b7e20881ad89b8789442352d5bbe5fcfbbef72385906efda23f64fb9659fb5ed3a42178e4f82eb12365fcb33d92f015dd2967e64bcef1b01b1dae0fac4debe9dcef6962d958861e6111e9a2df8855389cde25af2ac9de9fefa2b7c85e23917f9b6f52bd3e8d516fbebdd0f3688ecb95c7cd0ed81a74ffef)
(pk 9 31 0x797cc1365bd295c971dc05f3b6fd5bfc2af088270f3b95526d29c78c48899c5dbf63acea1f1b2f589309de3e71e597bf11f26508965478f5051c6b50f6fdeecb94b12f1a30ee26528f87c5b1c674e3ea5e85bd2a8da2de20fef9d497ac5bf1a54eb4aff0ff4b1a07f1e28f7cb6970b1271c7cea4e4d87e9304dfe1bf542f57dce8ba1948ff75a26fc18bd6d0e3bf2942f3cb1e06fb65ad2d5dc43d1acb5142afa19cd172942b7c4e6d758d887abf08d55f2945d0d8f63814069bcb9d76caf14bb87c4dacabe8536827c6f965a8fdcb73bf8bf96a423fd2f780c7fc235788aac557d16af24c7f5a8d6a89dee9b82d3aef3fddaf96f91c13388ee2ab6a3689833561ef13e4bf24c4b651b552da1b069c41686bbc0d891f8ff9f2ba74cb554ff6e03a6a1ef1ea04f56367c985fdd67fb2d8ef138bc81f2d155d7610bdbef152e2c5b3b7a936df23fd))
(br 162
(pk 8 28 0x31f08a56a6e48c3dc17949b29cee42b719cb07c777f435306528ada5169ed1f0bc854d538056e263394f8c6bd3450cd92dce2da3bd4a4577c342f08f46e5a86d3a56582d3db6b0a1ed7a23b888d456eb12da877f292ca79794eaa804d7194243c863e211085fcc78a175dfcb17d3e5fc536ddddd7c626eef67a85a83eefb763c65b5cfbe7d3ea55976b7e6d25d4c0a65a9ad63d4119c02df3f8c91cdf9a52f07dbf36aca1819cd4e17b15be47db)
(br 201
(pk 6 17 0x29df52cf8941be6a5a1e7f3bbeabd29474e8f8ce73031327d5fd487bbc05695e475b89de2db)
(br 167
(pk 8 31 0x46c9406b409258aa2da603d07b2e8b91bf731f149f3f13a750c1657f7bc50228b6ebd6e9f1de0f2d465fd0d4d2bda796e09d98695bdf377877af15bc52af90bc041671ce9b7a7a826fa9f78c680f7c75b705b6d07b496a4aee6f4564ffdbe625c78db43e3010961f711bf02ee8d80d39bdd65452a2b3fd9625a5583dbe61f7940c029d697d024e2814365cc17952a7f92e014e95df6066f42f7cf825554c6734ed9fe9c8647)
(pk 9 38 0x4a270aee4bda7a9a29268f362a585e32dfe84430f12fd9156a14ad1f827466089abdbfe810bcaf06a3f5f31ee4da549897d3f388523f669c85c44b6e3ad7e5ccb829ee4ec78f2fcf78fa944babd36f98375186594346d47da8d04ce35f29c4b7684cacd743f7e1dc2672617a1a26be54d15f51dc85294612ad52095ec4d165aafb8b68d7b149344c6aadc22d2b51af04aa50a26b7d6a2b1bde55161af43f9c39e7d4d135124edc2503515351fbb0938b6045965ebf6cebda1d5496adebe1a34a316a1fb6864bde1dca3a8b56e776a344d465286dbdf80ebe3b9f61a9a4dbb44e51db6b775296fb64afdf57cea56fb63c4a842f1aaf59d69168b77eafb2eed5b88b8f19da13338327d4a27d52f9217da551b2d9ca2939351437c8ac0e9c4b19db75e6d8970f31c9b43c4b1fc6dee166589603739be9b38ac56e49bb8acaf8653c6cb3da17b49156adfb1ef9a1e1f01271d1b7c56a59cc84d5a8ec9cf0f10f5bbf37e87b7c0a09215beba5452f78d76898af1327408e3f93dc152a060ddf6b54344b6206efe1ac3d4d135be2b40a8f53ac37782cc82d4dd3a82af7d8fc56ef29d5e5a2b77f557c6a7f7ca9b6c8ef1))))))
(br 115
(br 122
(br 156
(pk 7 20 0x77b5cef623ef3e39620cd7a6df45ce67f61593e986351f3928e3345c4642b176be7d6612d6a9da0e93ff5ce258d624b7cb9aa4bde498a573bbd3e8d62584f2c99f3b7adc8c65f57396fde8ec6b5f09b29eaa8bb4989b2bdaabb0646909fdd5449fee03fd6b15b92651c46f990af4fb3b8e419df44eb6409767cd2e9f27fe94c0e34258d53f76d)
(br 161
(pk 7 25 0x473a033dc1497556e63a8dc6626aca6cf7a22da67b8897a712751ada2daf1b7c5dc57135dea697a89b4b44ffa0192eee5ab67d91c6096cb7f74346e595eeaf1db1ee23062fc774bd69ef4c07d544527e07dd76d5e73f88cc5b6d7f0ac4f75032f53a11ed)
(pk 9 31 0x168ed435796fba9ad5c2612da6a21151b1db67bf88a613fdd6ed76aa1a8ca70b150f1460652768785e4989f876c18a0ebe652a0a9ad739975f22a926f72d5bf89b7458e337f36cb6f609fee537f5ec660b7f985f32152c91eb4fecb95d4c8f67cdaa978b48cae49b2e179cc8ea680f15e9d23a0ebe652b2d58efdc19ae0b3bbd89e9b62a8cbde3a8bc5280c23d32d25ceedb514304adc07e2529f5b043d6305cc5fc67b6357b96d3e2da576e5851a196dfd37c22dad09e5b5ba6e5725cb09fd62dbbd504a53e77031f3c226bc79ddabdb1e2cf74f81adc1252bdb1cfe7e175ae2b03293b92efb5acba0ebe516f1511fbbd46c7b11db68738b6180f6a9d84597304852a34a4ae22d2d338eed90fbebde2ed11b8806d1c872ac2092d51a7d4407daa6b1f734f458acbd15eb711f119302417ee3bd789b7f3ac77f79d2c7e5165795e9b2da5857cc278b6c433db034e8ce38c88aeb665fc9b795c0fbccb7f890414f989ef12f4eefe38cf8e7eb689b3fb6e1e26cfecba18942f06fa056dbbd969f7da8dda473ddd6cb28e42f9a1e0f6f934f3ca473fc64fe9e24a4fbdf5)))
(br 152
(br 67
(pk 9 33 0x1a411fa7bad2ff707caa9ee2376cb7823625a62d76114ff7704b7f4f199476db4e5135d611774558f7232fc1d44c0f5504f5c163d34f61f7fa69a68ac14ff76fb6d0dd413f60a7fbd887836555da2acc7496f03e4b34ff77cdda86ac453c125b458c6dfa087714b26d286a3f77692f29e86824662abd67deaf9b0d93eb12aadc14558bf7a78c6f983edf0efa56d7a2951a196ac5f3769745277ea09baa5bc69e75857fd6e313ac55906864e158e8ebef53c7bf588a1a093dd6e7fc2613197ae4b7519f452b56e37a1596b28d89bad8aaadeedf28c0bb2aac761bb6cfef996f508d063f1ea82a2260915596aac16852e8965b5f01adb68afdb95542b1d156a9ec5305da7d258bf155728b34e12db6c9fea731570964d19ac5f318ef60b6c89a37ae0dd412b92dec71fadcb7752d76af87f465d514354f35708c53473fea16590675edf704a2c4d2d8ee6358b6c56844dcfeed0aa33ecc6724283c876eb22b57db6c50596c06d56d8c65b2eadd0c5188b17dc5adb7b8bc5a87be0365fde10fd87b4da47)
(br 72
(pk 8 25 0x2d6db55a4c658a12ea7c1ff55710ca8664697aab08c963aa1556e736b4bfc6ddf14a5c6d58ad84b353ec848e0bccb9793eff3ae920d21fa21a12b86aa5559b5f47f5f31cdadf1cad76ba849a3bece562e3a6fe0d1b72dab1aabe9525cc709597d8d029fee31a91aa5e7bf3b49083757db629092d8982663c3789abea608268bdb2d9f6b72aab225be90b4a34f9c3062183459b6b45521d7c7e60a34da477f)
(pk 8 25 0xfd462512cda0d22aacd1e186312f54ea6a2361bfcebdf282b2427f9e8da42ea9bb15da7f848639515d6c4a7dc6a8daec23504967a88c42ec0925a5ed5b6cb6953fc4c134b823b6df35958a112c95847f849b6b6954bdbe5564209752db6c4d97cb32cf713305977585e233ac06977cae51824962529e11de27684592578e8edbebf48b43293b8fcbde38b6c45d5b14ab9631a4322c947aba952571cb6b12df1145daba768d5b8ff1443c36442bb40c03647c22594b1d8a4db55f701825b477b7596123e8442d3cff11922577621fabdac7dc57d25958bedf5b47f86ea68dab67c848ae25a0d45f517b771dcbddbab85efb119f45b57eb25ebd158f7ea5b7d6d2f6fb608c12b91f7c4a5565bb6f524ba55077dd8516273e7f)))
(br 92
(br 162
(pk 7 29 0x168948f1f02a36913fc2f77e117e0f9030ca388c23a1ea68bf5bbc4ff65fd50443622f6ee23c720545164b0475d639ddc9e20d644bc852242e5c09dc8511d5c0623888c9b959ea30c34476aad75ba1e4206021ddedd6f11341f18c6f6cac50fe72051b7d6d0ec477a7bac9711ae94baac83e1115b8200b6a37be46ceab131e7877016113)
(br 159
(pk 6 21 0x752ed795e315356a0e92618fe449975da34f92ec31559c8d5f09b5d5340dd426d755f4dc0c441b88df2d5c226c0f7d9844dad259d4fd8a2ddf0c7166d)
(br 167
(pk 7 18 0x4e9027d1343468ffeae43c89d8a552ec4261f49880344ec4a9312e0c7172432be5c77e52ebb99eea0b5103253c8eff49628c4d0d1a8d83e2f28ceb01cb12a74f238b946896bc33ef304ecc60afc10bd1a5ae29d304bd7d03df69)
(pk 9 31 0xd225b5d3db1422137161094262515f39f5d97b705dc074b59af39e1e43c2611d20983baeacd7b8a2e733b28e1f17bfa4b13afaf4f2f52f1eac94bb77efad51007cde523d5a07cf0c34abd162b7d896ec635a136c4af86a28103c737d67b434a6c26715b1b2bc260fe5c0fac48c38a1e22b3d438898240235f3a9b09963f45d012bdd98275cb0bb62631361f12d6b2e146b6bc9b948c6a6a51762daecbf38bb0f136716139231465d4dd1b2965c46e287c093ba54431a2fb45d18ddeea498375167bed1afa23691fa2c37a2d2a76d71182ddaeae30e156e0eff40aa5de0f90b482457b23d2bab4ac4662a591efb02ad969120d8f49bf508f354aa263f04ca4e687b0abc6312cba11e3f05bfa8490df7ad0b3d69b5ecbaf2ac5a5f677a0c2fc974aa44ff6ab2e6164d074bb3a0dc95571371a1196418c66bbb42c09ab440365c4631b0a9af91b75579be0cba8d865946c47da4084bb2d85366108e9261dc24ed53ca55e03a81032ebec4b18d6a8b1d8a3fa30444defb4bbd53ce6af896c28d2958b14078fd9713702a218c25efb1d5f06c105fb94df1))))
(pk 8 25 0xdbfb02b0894f3a4333cadd85644c5b5765c5b60860b56135b65f2dcc7e7d64a6081f7115adcff11cb65d62b68bc5b80c4c5f5e7d95f7c4a134b80626b25d6f88e7f92c68e25adb252eabcb6757fa3e5e8149725813d24610bfc94272f04fb42ec6a2dbeaf612d769e47cfefab9de547d62fa5e92e234bcffcf235a7dcbd9097a710292e9501a51fabdee023efaa15658aaf02f4a0b1547a4ba35a56e52575924d9edb719d))))
(br 99
(br 155
(pk 7 24 0x8e025aa9b507a845460907df62b5140976bd163f91c4f91c2d6ab423ed91f0998c3ed680446a36d89adc4778a8a041631efc7f17f3c136fc63ed0020f9745fbaad51159d88e81059901f4dbe51aa6ef6d84cffa4f9adc556fc4bd54104cbe4091c5d0b37e2209ed99e635566d80ad94c169f718c63f57b1daab76fd5f7bbc4baa2810afb4460127)
(pk 9 33 0x6bad8338839dbeaaf9937ca6f4d8e5d34ad76816439f2b9d4760dff46b1cb5aefe4f141ea645ad2f9b5402b707d8ea65d8b29e283bd27f278ad3a3f9967a9bb47fdb0082b6902d2dc94b2f8fe17df3678176dde015ee1184a59d993704ee4e4f09f16a67130ad96bbc5b3af904e4ac563cb49efecf318db270667346af9696dae4f9ec09ea376ee2738a98be51cba866dbf8b6b45bc576b5f7e1cedac4db8664c02b7252d77a7ebc2f80c4f757892ecbc2ea732289b11579d8de4bed85ff97f69199e2d31a17c2c26c19754c934357df29bb482c66b61ffaac4ae035b57d8f1a785f63aea0b57e132c94ba4e3a97cb6f9f894715e3e33029b71ae4eaaf7f95e13616f125c5f13d96967c26d1b138158f46cfb6e0439f12dba8b6b54dc163cc6394fd5618d6f3a2d010235b2fe79b627f78b622e7be49340a7c5b0b0bf969ba344eaf519933cfbb7da4704f5a7e234af1db0bfb153724c6751a6d967f8c67d9f1fa0486164700847ef1d9963bb5aecf139dfddc613))
(pk 9 37 0x7275fa3fed8967d2736e359e03e324fb9304673f88d6c860c636118cae4bb2df23311e960b588af1a8b326e755625cf2ea5b07ca38cd62b72577023d2dc99234eeeab12bcfb1e756da34fe7707cea67fa4f289825773bed8f034ea35b7de67d3064c7da3ed1b6c4e498aad54dc8d068151778e4b69feaa64b063278efd413facf8cbe6b4773ef57cd4c4b76b8f883fbabbbbc53c636bf8b9d8e4dfb827f93904f2b79553cf538bb8e3ce5aa6f99d48e3fc6873bf2d43532dbe7b65d6d3a8b6e3ab15aa34dabd83ef989e7c661e3eb3dd9fc761f4bd1f5b8557ebec4f0f197cca4ee8a168965b097b64f21db824fa27a6dae678cb5dbf397bd33e9394a05da71638b687f516d745b6d897de7735175b764c2f743ddad70494a99c4ee7e5b928c9b44c5adbe3))))))))),
(br 127
(br 156
(br 154
(pk 8 28 0xb396dd678fd2f3cc57a642f95aded1d224a07534f9679fe576acf3255ade91d7098b4736c2ff744bf22287290d371d3fc1c3c9ac88f24a7ea243b755bd8914a98a1b65ede6f82f16f8d09bede6a56f29ca0734fb8aa735101f752597d4627a815eadd8aa65bcc11331237dc9310ab56f3ca2d0e1ac89239e154f49d3c85aaf5a20701b426b08988416fdee6d6925d0ef9041db52dd6afa8a5e56f71d68e1a9dc692ee80f4d1650e8567927ab537b415d186fbc51056f357943d4a695199b74997bf57db6df32e1c56f106f4b7cf29728b476f9e73ccb32faf7e69de3b65cc732f654925d74487451598e2f2bf4cc723374ca53a3944f36ad262953495ab6f01a7922b769a3ca49fe59f7a1c1f8deec48efe59be5)
(br 166
(br 112
(pk 8 23 0x197b99a2731e864195bc8a2932d89194abb06fa4d2a62333094d384ec5638822a8a706310180c9cda7fa5457ab0cb2da61cffd925e03325295539fe56fa662ad5f20be5f24f90308c6ac4adda48af9d59cf9d547bbc9ac0c1565ae38a5d6f00d99420c47952fa33599fe2957658ee4ac8aa913cd0ec10ff489a9268745dff595336b09ccc4835a1694c9d6e8753a1565ff7ba1e6a46cff08f71d48885e5a3d1cf)
(pk 9 26 0x77804177375a26f65f3de6d15c91d8ccc9bb0f3c98883b87ad42a2eb759522519dbc97c383d1915a2e277680d13774370cd10b457243944ea689adbe992403c9b2a6a1e6d6de8b4abe5f494849264078751bd8d2ed4c22874516adc9ec26b22ac8360748a8d44068732c21ed0a33369f5beca9a8ce9e26e1ca3d0887b279656e208ec920fe4c87af4076b04143ca780f7c6b471a4a8be4a5e262ce508beb788d0abda28d2f9332a76b8d6e6b4215f8cb5444f6515c2090d3893374880d0d547539c9a8c1769cf7338d9f8e214e62a8841b740fde4bd68848ceb6514c46a6442324980f154a5ceb71a83765cb74b09834ebb347c465554b2122b49175a51c96f10d4f61fa10f7b9d0a79995f5aa819c98376e95c61facb039967a9f684ec731d61377bc550393c4251c2f7588d24fba4424aeb5b94ffc06887bcae25879f5b544ebcfa7f7))
(br 174
(pk 8 24 0xaf9c7dadf1dc3a2b7e11c938db51a7981c0fda6d45cff291fa1ced5f5399ef311a969799e9708d0e657ff29e57cf1c37a45114de178cd4ed2304f6be236deae639b4fe076dfee48b7d28394467b81929b58e76571783955bc79b8e48ae1cba4157dcf7c26da58c3ee07422b9bd39d18f3c4993acaf9d61b88e480fbec7615937dcc77e51e6520677ee3c9845a5d9a93751c29ee4a593503045d8e74625a58e5106807bf975188c7a072efede2fc4781054d9b9d9e6cb9b4e7bf5a438224e3b159bc5539a2e29c8f0872945b4a3ee3d08d68f3df064f253bf919e683cda3ddb0ac77b61caf7139b5be874a949fcf2ab83cd)
(br 186
(pk 9 26 0x32aedfac89a6b534c75235439149e0d61d2606425229019aa1ea3db09f9c0327b6853d4e51e7bc074d126efc70822b9cdf21fa17d116f6069dec264ffefcc714765b2ec87071b4f4c7031ca22bfe07ed29a075a17b43c3dbf3689d647fff6d90e0d0d0d66eb70c99896e4d16a9043c3cd5d80d5b9fc7e8b8de0652e62277329ccc3cad039e9c6878e51641dabed16f0e878dee71ead5170bc925ef91c9abe8dfa92ed4394e52d06bd79e68e9452faa6225e6a8da9fca0fc9e769d3c4ed51e8376de98559264a2a81bf846354ab59b4a3e41f1a9b9d90e79ffc1b9fc7f219276c6c7fc243f79ab39f2e4e5e139569900de44f5186c230cc5689e4681594d5469d9484124dc9820bbd09e8d3d35b1c329bf68ed6624e55141c0557c6576197971cc77f00ada76573293cfa4b7995ac23c217f7)
(br 194
(pk 7 22 0x1ead516d8e6db03926278adbf5b8f477ab5d88b39a2e121c190e0dd47563935724adc06c4d13924f4ae736fdb6066a053dcdce3f47df5b38cd0ab2070e452bb085d669a7354f628451685135845a7e062773a8b7e5705dab8b803d9922d736de32034ae3354f4589aa2b71381b7ec2a4a6a96e70ac180d6289db6b7512bac9ffdfb688413d5ffe071951c7)
(pk 9 31 0x6d7639b208cd7b1a88c1ed4da22b3dcfc0753c4acec824f45adc5e939a4866e18efba838a0dc07bf1dbdd0f8715ed4a31765c07844dddc367a56d54288c22b46411e1701ab72b9c9b6c5bbf02d64a4776c11d2525d163d760c7e6a00e998893269268a2e1a9387287b0f354498cabe38573f6aa2c0e3d57c11735120d8869b841ca879cd6e1154f01aa227611358f64061fad6b120863cbd6e6414385a5248c959dbf2a7b5b06b14f310f235a26ac865b734f291ec79993acf8e232363219271157cbd98aed68d66dcd1fc8a232aa0c9b9b4cb2587dc06c2038930296b5437dec958355f6d94f64afc6851936c6709cfbf1f529bd328894ec25a077fbb1d81524e733ee0b7fea2df89ad597bf290a6525d8cd86359a251bd9211d3a159af9845fcb21596ac8cc64189dee7f3e889ef84972ce4a2c72efa9))))))
(br 152
(br 186
(pk 9 24 0x96468f287755701a46d358a0b81cf74a7bb6fd7cc9711bbd80aa7c511aebef8407d544eb545a11ee97a2d6a25b4a17336c57ea875356ec53996bbde20515db59425bf883d09fce6d9dded5a9dda877503a2c66b54bc94f7765ad6309da1987aaba1cda5a7fe322f5543b6cd67e52db46b83ac47453c4ee316a4c04adc5095ac2797b0fb8c2aaa35aa9e683a97be55c7b9f993431783bd547a7ec2eb3a96c51387b1fdc14dcda0bb14ae79bcb2a7b829feeec1cfe852f0d48cc58fa1c9466051ac1c6b1da1e33988b78ff0a695e886cced27126aebd9ae8bffb99eff30668625a35d4dad54ed0b09a7dc0a79b6cafe2623aea0b81c4b3bd1fb8cae978e545df88e2d06275b8b61c068376b89a3f198a6e03b69c9872897ad6902b5545e512c7e65f77690fab16bb4248b0f41e19ee170f4b4f22582e95ea6dbaabc9)
(br 198
(pk 8 38 0x2896847a9c0a237782e9b92ed5bb44d76e6225bda15ff4aef908cc0beb92f733b77e4487e4e575b846ad195be8da2ec890e513add7b2b818396a79db4b3b48c551cebe6ff3c3691aca9f7b25c4b65ced5703a9d8a8d2525e735b0e08f16b5c5c25dd9127313a96d753bbd0d1bb2d7b32f6f19b15ff1195d6e1ca87cd1a4975ab73b4190a34959b8417872b98814973ccca4bffe4a0771bac4a3ce6a11d8e63162f75aa7b59156433bcda71bd1bd9b7b01bfe03d210406943955c4a4e2bdbe3881d4881d0edf05c9790bcb4b35174692c91681a492625a2e0ddaea23d39b0d183d9269cd30ab917be1178dacbd9cd09871fa89207ed255bb0884fd972b857fffd6ba8dbe47)
(br 165
(pk 7 24 0xec42ad44b5ee7adf99a6a0344d422148a565cd557028aecb25e329fe621564b0a54f4bd94a36e2166f88d671e80d028380af97f116eb0bcfe052501aec7ea9ea7225e2f992ff71289d53dd7074332966aca0c2729d90b98a1c66a31b0c97)
(br 166
(pk 7 22 0x12f6ac4d5bbbdccae071a89daa8aa877b87a0f76edd376938d6a1473cd862e557499371e89d0eef536370ad8f44730392c428751c82514afa6b9092b0a88b618670730c6ed54874686896878b)
(br 182
(pk 9 29 0x3ccafa5c62bcf6438e2597b5cc492955672917dc97f58959703675f31153d6a0daef775ad37ec7bd85ac377ed57c807406d17db31e82788877e66bb4bdcee33d35dbf5cac7271dc90f47fdfb8f7c0313b98bacc1b5a9680d9940e77a0546f892831c7738afbf8f6539fd256a6fd0b6cc79792f3d6695cdbd96544a6aefd2f1e89d1adb8519706738af8e271ebe6e549428ae06c1b80f7c9a7889cca63aeb491fa15be031eefdce6619817c7b71b6cb4dfd3406c03a7f7ca6e85ed0b5a9edf8313a2ed573b5ced4d4bdc63f4901b01f68cc7b6e35676ed06057c99406fe034a46efaddc677a76ab8b65e036e600e436e76e31aa5ec7b357ace69e719eda6ecba8bdc958edfc22885670c4b50d8415989c9e97663df6a0f53443bf42bfebde386adeb6757ce63332cf5aedf13ade2ced695b88942addbf8b01b3b87)
(pk 7 21 0x1ee8a846f6971833c55c933c72e9b9c1612b91ced3f1ff7ce3a035170f7c58e1e9b60c03dff89ef8fee239290a8a5d5f0e7b6079a9b4dbc4bed68e1eeed7f7d71b1c185c5a063563c59c6ed6d9b7f55c4bdbf3de4b8cda5310603db01b01abc6d183f05f0bdd0e3d72637dc68d5ba4b347ec20d0e7697b1f56469220782ec725439e5ab77a38f7e0e95))))))
(br 154
(br 164
(pk 7 18 0xcbbb862bb6b5c23d1b844296d70d669a21cd6900f6e8f33288dc6273554fc723708b7e92a4cba9a6ea97cb2c539b0e779e6234384679fd8d007c3299d31c6d2dcb74364b3f4d6701635a53bbf24c8d87114b388d5f070af6e4bf77a83f1ad97560d57c72744d6cd293d)
(br 160
(pk 7 26 0x8e1b3daa79123cf29b9cc9771d68e11e8dd0d896cb3f3bc45b7509d97efa8721fdeb4adde62aa1df2237d2b78cc516f29c98a7b4ea8c743f7a2de57d08f6ec6e04ceb3e890cd60e0d5f7e5a1ba2c1a7a317564746721a4c3ce181dbf3b3cbc5960798f4d1e491e8dd2f25c7e91d7940695d4b1eac937104a6b9326f0c3f9d15bc47d3)
(br 188
(pk 9 33 0x978e3458377ba6f0df4ca25a4b4b67762ab565279b15375bb8e8cc4b97ea844c1b11b2087717d478b989a45139e5ff7b844f34dd9050a4992e92c5dd1bb8e7e35b1e371c6d7beaf8226ec5b694e3f6ad74f37720a376594a4759aaf9dc38f270fae3c9c392f0ec9f3527dc568634bb21c65f7ef433cf82434998ed73c9c3ae57debac568d8dc27224228ddbaffb1439407b35aeeb1624c96df57c24a7b2335eb79e2553cb74f438eb7bb48e878c89234bf269479ea11f4c3d6f13fb88de2d7459e86b247b209cd9a51c3954f0ef1196998ef94bce6eacf01ee74de1907c933714a7ae3cec94f7cb773bab6abe4bcf43d91635ce94fa423dae1112fd4912b3fa84b8e07abe59bddaeede2b231d2d30af7c8b3292f5ba1568ab31c455f79887f473cf66e8e3cd4cf4a796ac54360923db23c7edbd1a2aaa7b744ea5a15251603ca50e78b9d0d13adc55375ad650e930cf9df158f21540f6d34a1e98f443ef10fd6decfcd10e6def258da091aa1ebfbf)
(pk 9 34 0x449fb7ec5139cc226b43a37128e549217781dce08e9a6eec3fb77bacb5c369f88d65eea62aced540eb315204eb73bcb84112efb9c559d6630c675946e117b948488b03fa9f7bba00f3b01aeb3b9d656630c859aaf81dde237bb75d4aa37cfe1a1decbe39b4f253165a1d23a4a86c79a1d25a43b6b4a7d44b2d65ce231af1c978ae6f0daa94e373f29d7c6b04b2e930aa63c3597ba1a3503c87d4a6799d87ff21fc6e86ef9d7355c9b92623c7d77b6f19f740e0926eb2774c93258bf0f34c6a276fd662d551babe86c4add861ad341077d83487de43868da86d0d03c876ee76bace784b53f11e69b8bf7b9fe07126c1a3392c55435e252cb4367a29f1c9423cddef31d0e2d4d299548b7981c4b9f846c7258579eb73998fbf6b9d678702ba78e97b2caef24353f38f4212743b2638538e8637bb5b98fd6743a96e7591ef58233df4f8adce753d8a082ef14d79e329a12a7b3c7f83b2d4d4a63f381ecf40725b5827a6a729b28efea6ec57894c8c9ba91dfbb3497df219e6f73b7c847c9d5))))
(br 160
(br 161
(pk 8 20 0x56398bd2d0cf8d4e0d1605fe93a459af1ec1cf779a6e03458cc9b0c320ab0ae376a8d671dec1f5f8cd6851ad146b4b8e52cc945925e61adde2ced725d25daaa38dac5e5eca25a67dc650e522e4f311ac7988cc9c62ffa118d7c74e1211bf98209e49245e9ad959e0c07325a137dc8d8880717fd38dfc970acb48cf7a70068390c1f880f0a7bb5dc6f304794d1cb669876ae19d38176b496b9e68b0f6190c1d2a03df4103aa62ae09aaf0cc94e07eea63bdb218181d4cc16ba1486078cf9e1dd368f5)
(br 175
(pk 9 25 0x36f9d0f2bd8965a868f9ea98ff034a60a46efe498a8dc19284920e51a49834e2f684c8f9a1ceb5d8a2725d243d93151af6f9570cc3822a49fc272d4cae91236073a43e788fa123dbad3ac39ca65e8e0377b3c8e48a4c73ea7577b2d4de53aa1e3a2d3aa4d4c44439d6790e904796a360d304cbafbafc9d59faa996f28aad1c46a36eaf65a3983332f0bf1f2072143f056818ce608bdbcbf2ff12c320345e193cf1d22846cc9e5e549b554caa9820625e46c9896455716bca33b08ce592f25e46795303e96782f08c0750efff44319fa7d23031966448febef05e17147731ff8a236af9e19070f40d1f7acefc207d2309935a981c1769237a729feeb12df2978280cc5877f1df1b19c0aa5bca97a8803afef9018397b2369924e893d286afbbc573211bf93aef67c9038af0e0bdace081a4ecac524c46327cc40c905082fd0a9896f452709ecd2ac2fcff97a4466beb276498f3f269e9bbca2304742f9217f53c07d67047ffcfd109f994a71181acc8af14908c2eae3fc7fe5bead169264b0ce7fbe5f5e512c0a0e1164896a70890c5e07cf01753432d3b21229550bfea1c0a92ef1903937cfd26582e2fcb522576ba1d2ef3)
(br 182
(pk 9 19 0x288ecbf03159b7999176f2f01e035d56e0702a24db750dcdb514980cb7db3f274f03014fc05db0bff9598a0d0cd6ebd2773c7606b43263be263a9aa6dbc7aea753b8ab20f51d64b2665af394f7e33fadb94fc4875b373487290f89395b9d1666f294738e9c19ebc93c6f649158938b7678824e70dc9a1924a74fdb2d1fe0e7f2bfc80d1245c396ef10e53bb50ac4ea6379d913bf730394cc57f12f6f176b52888cf378db80333a3bf19fe3d6147761cb0e5bb0ac9ad9e5a8753d722d0af9139345a3b1ef508fc48d8e51dc38ef7ecf5b90fa381c370ed474f643e3dabedfadc73272bebd1ced513c10d6ae2c93830bf3be75f226f501b3bd01d9880d6424ea77848681e033f6fc328301abf89b7af78e29baf2437adc46eb224063948a036a581ca13450a6b3fcee1c00f1ea2c19e6aec2fa427f039fe3b87a617)
(br 189
(pk 8 22 0x17ef79464af8300f49588e29f965e4ed380d2671a9e8df2cf0525d2a7fb06be5e508f6da9a6d8398203a33fedf9d9a61d46979124be9ca3074c066932f9224ce43819474dcb0b41d265979596dbef21cfe42d22b6fc87d711c0932104930b9376e87ae4c1751823c1a1d47ac91126bb4a11fc728ccaf9388546ffa481b3caeea4743c0f619e9615af891b24d450ae7029fc4ed647c5574c3827d72f466e75ecae6b02e93429cff33561ec3c68a596d80f4347ed5857376aa3d6a90ec346049ff470ccbca3ef2cd133c8e51832c8185c25a9a15418254547d4b315340781b23ce4dab1e82e9391)
(pk 9 27 0x123b48e8195f2ad34e86f5d91c770e06d741d7cdc74d96094520db4734b8c8af30821ff781c535e52bd35bc880f5657c338f5374bca72b56dbd15de2b85c120736cc94dd71db5c67bf2bf6ef10834677b8c2333d43ac2eea9b8eb79e982a73ccfffd69577950db554d03b56a3498ed0d80aba357c2f7cb5dce1cacb5a0496d11b6dfffd8ea6b566b14d3f518cd31e867a8412d03ee82273c7948fff11d321f820729ca52f068411e7bc3f0965ba8c813440dd687e7fae5594bc0e5aef5b8ca8b8223c4b9695d267fe1b3ca3291d323caa105de7fc64320283bbd11d13572b9daa7260375f24cd55ab7377aa8b2d0ded8b22313d33ca7e5745addaa104edde09659262a7ffd6a88cfefea33372f66ac3b9d0f5ba894f7e49b5cb68cd71130e49a8b6dd4194606e57134ece4c23d4633b0681a47464209bda6a2ea49b485cd557c76a9fbf1f9d66e59a2dd09b460488c1730516a357ced4c9c33d21389af33a8ee9d38130f3adb9ec9)))))
(br 164
(br 166
(pk 8 27 0x37a0f46a07e292196d43e92d7fe52d3b2f1b62e6951d8a1ead15e8d0f14cc89a0dd0d01e73b98104a734935101fa698ca7407b826d629cd2acb7ca2eb7421aad328641c7301eff05f46535ba37dd14f37e972a4c377bb07a6432ef7c7044b3d2244490edcdd761e8bc19731e83641112774c3d889ff8936ee3a4565c2f3b06ea6c529ffc74f1242f3b86430603525a43dd1cdba8a49a74d10ddef9470fe32e566b4807c6e2bb35a4c966144e87b771c3d0310bc8a7e5c607658a40d518b4da764985fa37a603ef3e4ce87923e6440f007fbd789124475decb3d249497eb951b038621f07ac0329e11ceab92ffa30d9b8ca5f5ce92449def8ae42ff9265efa2bceb20a9a6bd3dda7)
(br 174
(pk 8 26 0xe6cd0686432144a140f8407c549045b48b87e3557f09b421920503a8f7e57f5c4d2474191c2bd3c386a65295a9e5d7a451d953aff9a69c2f29cb86a6479609af24b5062f20e3cee8f2490732c38f2072594e924708e0d44441539094a49f84b43d13394646f29d4a485e46e844557c186f875ec15e68a6fff140e03d47ae499521c846a7e8646216699ace52332b747e73b2ec32fff71d3686feb24cbc37dec97a4e6bb1defd4b155a71e86f1eb348ef306f1fa9c5e0fc0dae8d62abf848e7991293be0960e763fa4433cd2b99b974e81565a8d2310a34c99753422bdf588b8a01b9b2e05b501c0ca69b544069cc57ff9bd945ea9c6507be5391c37bfef3f1)
(br 186
(pk 8 22 0xec8611dcc320cf35768e036902ad91ea68650841539fdbff10fc0de4f95a24ceff909cf5e2d5514f119438af85bf2d1ff1d0f48a198abb68c27c9902b7e2715c3070e6ecb4a6232b7047553c4e41b6fc6d75bc0ea5bf072c9913a345a577336b48cc07d75b86f8716b7e3d52704e6b78b90e4d778ee18edae8b94bcc5719063b02acfe48eb6ce427f038ca754e43c6c4eedac535ac0c64da5207c7)
(br 182
(pk 8 27 0x354aa9dff5b95c642b8dfaab73fe11cd877c2aa25465346a03dd84619e19790d3d5048f6eb3aa7adf1ed4d2474ad468503a0f082c1b309837ce154e37054605070365ca7e09a6f9907171c1763b60dbcc5bb1ef09deb96e2301bb0e9e29ef268b87ae65bd4f6478fdbed7526a96aedce2b225b7af692a9edf296ba2ea33c6df7e1340e39b2ed566836b00f6e2ad91ce5251cd21b53d1715832f60ea359428fd844e2111a5fab8e0d5d877abbf5a00e80f0fd120dc06f36d)
(pk 9 29 0xa69e9dfaae60d70a9a7e9261d71ce1c351fa1d4568b4e626adc4e2dc2870701ae177aab7504770e92795db6702a1aa3134aa99ba3c3968553d8dcb760d8c27aa089a92e7036309dcbc0abda75c68d2bc2885c25702b9c8979314f4930bbb945bbcdde879c93b61df833df8388b9708d6ea0995203a1dac52da07e66cbc8d49e661b95de0715e453da54078c9ad0de38c23d2e5732d527989aef03984cbfe3511cdab23f0fc0f4ad7c07309eef8b538d1bbe572352cf2a283f0ae5085bfc26437ade4819df50572bb117fe56a33371cdfc8e8c839adf51abe4d2376fb7e4e66ad5976b37f53d48cb9bee6a723dab38ed9a92a777a740a6fb353ab26fd7d53d3a7a4e59ffc74aa7b01e911ad34520e39b35bf3d3356e9143b5dbed9c07ac8a6be6b4911ccc491e39b68895b89c91e927717067fd84ed2ad7b03a9daa6157f1)))))
(br 172
(pk 9 30 0xcf4bdcceb39ec9377337d06ce0c925edea8d0f8cb5d28761053dcd440c18b05b4dffa39dadff36a2ec2978db4c5e439b5aec34b1cdae8433e278e680ce64722e1ef72487b1b9b5f43dcd4dd662d25166bbd237339ee94093fd3a93be75a5f9e25e1ae7a37257f8c8968a9a930f68ce156cf7a9ba8da53a4edec370a4d545469bb1493498af6c2ffa154167a5ed24bd1bd94392f199e38cd5ae19eed2e60e9e71e7bd5aa2d9a9b856719c357946efa0ca251ff81accca092906e978cd352b0376d015746494a62fd719ce9bb0f40e42d2fa49e338d246466bdc33e49639d13ceeb34f43a7bc9a0f53553d0d088a2ee6eeb4a8ecacdaf143bfe04bdd8f6854349bcae133cc2977c2b26e9784d904517ae04bdc4bbed660d1dc90f5bf9abda9a6d5225e5f9e5662954dc8dcce1b9373059ef50e4a105c6074bc2b389ca3069a86b567296aa6b46e4a86ee66114f0c5162b6b8aaa919b848effbc492eccd8528b158446851d6ff73b73a603b3c7a1efd7188c06c730f74614c64925e4272d1dd36f19a554d7b9bed6cd256f6cb4392a5f0c334628bc23308f4367bd6590ab24c533a8683a7)
(br 180
(pk 9 25 0x24cdc6a8b1ff13f7b3dbacb39a7618cd9d49b7ccd33654395ff6410e63942f978953ac1b2419d2bcc2542adab625ab3f790d9bf644c3444ddb4574c83d221cad6398e61cb2f532cdb896c24529ef94db4e76be33bc9d71a3de8a79238340badfbc86f89c667355cd18ab8e324c9c4778b751773add4484c4e6d9c6be261bdcae6d1585683c41fab3e25f59ae3913222adcd60c6e55206bb7d34dbde7552b28e11e2b8d85d6adf1e64b091b526a3c8bf346de671d3c19d2f35bd86b6e7d4bc56574a4e8359315729cadbdc6523ca17b8afbe19e481c952638cd70685f91697ede29eff9b54ccb5395eefa4a92c1b44498cb02eafa5259e17af6fa7921cd9b9ab6cecf7fd0d4e95d893ae4a89c6569789dcb21cd861e857213288e175b92a4cead4f31eed744f297f78cbcd2ba1afadf497ba1bbc79872a5eefc499760d5265ade573385e9d125e4913cfdee68c26bde4dcdf338386aa4cacedf19b59f7a524aab85e234ebbe180f0da727572b20a99acf32dc4ee685fa495d9944a4611b4a756f4e3b0d6f2869d67e6a13fe39432f5beb37dca2b265d271b96a6503b7494ce3ea52aa9d66b682f210e5695b9d7ee646be3c7)
(br 174
(pk 7 25 0x11544b5c71aba32265193d22075d9a69dc624736744b182479b1b193cc27a5d1718f44b096a205f34edcc79f74a884174abff6f038351929cb452acc432307363708b9ec73b11e3cb6f1e4c9d6f1a81d2a1b84566e7e5c69a75751835cd2a99b83467)
(pk 9 30 0x7496b85e42450c5167ab31148459cda4d79d3d3bc853b2a4a97a479ab3ead673c6439dca931770c04115f1a9ec9e6d5a55ae429785e453680f59888f164f423c56f860379a22ae18ce3984041e35398285214ad96252f0bc8a8b6682e7b1b98e1cfbf3f74870e1ccc848656fb1e37f72f60e794977bea444e2ccae79e95ccfd208f9e0bcbc66dba44621e906f8c48bfd85c74637dde4794b565ba8f1c26817b78621a4b2edfa76ac86ee2c4eaba1a514a1994389d865315395bc3d073c9273ce4df221430b87bc62bdd0327195aba8c57915313354e538ecbc7a072b7bbc252604b7deeb940e0efbf3c3fcaecb75915bbdecbf188cf516fbd697d3bd2125875bc45488a79b54ed77335d96fbbedd493d254385671c9c322c0f63a1a3209a681201ef3453c24bf25e5661731fe209b403e2cc1b0c86308ad0cd65fe6e394d43e309d03f35aa9e51bb4b8c95f7b4e21bdcbfdd122926406ad6f311d456fa2d8342ff350699a9331c2fddb09b54d4396f0fbc8d842b353b5c679ad2a309d156a8b0902709294f0dc643731c70cff53a8c17dd334093bf76b1977f6f29a4b21d25ee867bb5847e7d1)))))))))
(br 115
(br 152
(pk 9 35 0x1758412a36d92afb44307f13afa9b4f17536e69be473ac4711b9059ebc13b6b975559e80d7fd44c4e583d07659dcab092a0c7d23deccb3f75b542244945162b8666cbceb729d5ac866ddbc35d9b159aa58cd1f11ceee4a2dd3589a765d75872b5c0c6aafb08457b1f9cb5555899e2cdd284dd4a966db19c97d5106c901e8dd2a6b6eb5d6516af0e5225ceed86df68e7677629b4973047e7a2da59c13581e694b66ab7a4c5c7433b2d23e53bd32e5e4966d7c7220d929316acbaed579b5c759746137f083420dd52502bf897747f9780f25e5fc3039ba9186c2fc97aac26ea3747980bba72cb1a8992e850db9d891fabea3c51960c9762b751b92613cb95fdc668fc76e50d99b0d02747063bd96f919c46ffbeb8c85c1253584ad39332f5639ed556f281c0cfc18b2b955391981984729f23957eb176a79dc66e939039fc85c75e3f9cf89d67584b58d277226b3b9caf72f862b9cb2e0635aeb5524d5581ceec546fee7b824efaf01b42a9a7fe2c668ba1d6457db3de1a1a6bea7ba8bea7b199caab3cde545b8daac2db134e3e7031fa9a86dab66969744c75f76dc7)
(br 137
(br 156
(pk 7 25 0x75a1712aadab351a1b45c53d4e5a5ae3683616a8c2e206afd4d8a3950e73ad2c88576f6175cbca17b3c0e4af977d78ee7ca1cd29949b439423cd7f489855c526d2f6e3cd3355c0f0f)
(pk 9 32 0xa28607595cae304a8c17d37946a2b11bc404bb14d30d54f094e1812fe36a4c07847bab7d22a944f3aa36c28a61c4ae6b82a606a560901ecbcd6e9e74f510d4c2f25735e56d3fb546a2b11ffc57a8af62b2bff104ad0e507b5ff38ffc3c9767b8c84ff85aa53f2add175901b660ef54b6af687b990d4cfc27bafe98ac1846a6e4799d8b7c50f04a1dd4553cbaa08a1b6a8301a2dbd8ffac45c3624e6b73b3cb355f5ed0db155e499b5aa871fbcaae39668195dac6d0db0d67c1276bdd625c66d27f118d2ffe2b30add4ee440a57dee988652dad63b731ade3ce4e9dd5cea52768559a8a446157a335acbae1e599fc2d2b6b1990926bdb9db298adaac2c538e1e06876eae55d04aad095154f41ec5eab2b721fba1ed7a1cdaf125ce4ee2d57f4d0cd6cf036247e86daa7ff726e53a23d5b825ba8dcae86885d67e4987752ba2e9e61b0d657aa2ef382ba7846bc56bac8db0e6adec4378959e30d29ea19baaca1cd653b612d1f771))
(br 117
(br 169
(pk 9 34 0x15e2f717543546db45975da2ef3a898e84f492639e2d9effb8cd64b84d6a3701ed2af4b395ff7619ff37684ce249a14edd653e3d2ff8894be0a3e23334ec56845736dd6bcafdb6ed11c33ad5504d6826851b823e2e7b38c87145db71c55eef4ab11f89a5c6437b10f31086972f1a426ed2f7557ea686ee02d13ebe72bae98ea372bc441ef4aab4c54c840a7778b915589abdf2e6242a6979dec93a78ee4746b09be5d688fc51775224f069f34c7562d1cd3a9d68833acf632e8a9b06a17b4c82eda318ebb4e30c5977217503be85e55515651c5e6251a9d790d5eeaed338fbd62bbbc38a5bb19c7ea3032976aefb8ebe33af3ce3afc9747d2f29684e49783b988d446775e9a42df97792edd38bb94d55a4596e0a57ade57522d3d959c147fe8efc6a322e19a4f9775727b179d6525701d3750ca4c15d6d)
(br 99
(pk 9 25 0x3362cee5d45cd33dac8f9d35e6a899da1392696d8192657c3592f57b57dae8b9a7b6bf337a9e22ee976babff078b31338871112ed7e0dc12535eb5cafb208cbd6e86e095ed68baf6eaa47fa5446e58a6b92f5303f6a47596355b9a3a9375d6efff8a6bc0cef669265a6095bdba3514f53a204926ff8d4a5c4aafc476d61f3aeb5078bf155dab734f0308eca8f53a9adf2ed57f0ca697927a80d3959a30957965f6aab2929a4b35450dbbce2076e89adc12866b5df70ee98ef74c9774ebf299db8bbd4657e07dd01f82491adeb729830afc902d38b9f2dbc1a3881ab20a4444c834e2a2b751fb80ecb4938ca81bbe6185638f5b58f9a6b20671433be694145b145259a6d35f92eaad0d6e2b71a8d175d1b74cbbe22919bf256713e44ccf7b450fab68db2b436ed16b35b792b2ddbf26d9b4fc2bc1ab76b926c80d24decba29e2807a6f94aa3708283dae06aaddb245b0db4bbd96db1664cbebf0575fc6c76a6d747ddedd03ba857b6f101b5e629d7e5afee1272c973d7247)
(pk 8 26 0x5bb6e933ebd1b629692e6992df7946a4960845962be6be44669f11c654f11e92edb2d239662f56725d6e4af36ba9c4b3338f2c9f10717bd1345ef49a0fa62c7199ce3e3a850388dac2380e715563542edbb5d5c765e7bba82fdf7c813f4ea7ae3a7940b96795964a338f5c50c2553497135343756b2bda4934c27b67c9c4ee4b5f9b6556daaf25d0c77be557137f75babd45a38acaff2a9aafa1c4bb13be863385b97b685046275f85ff57249895f57358afd6bab6b1271a5d16230b55577155e09255fb35d65e6937ddfdceaf775b91cdec0dedca6ba6ea8b6ce36d70457d27969a1b2bf53072be2ce797b8bca9)))
(br 112
(br 155
(pk 6 20 0xd2ecc16bf5399afb626e76134aa8f5c25d00faf77875772ff704caa7cc3967aa6dd7c9791c13291588e872eb54d6a2af9cccc519beac13b2756d)
(br 154
(pk 7 28 0x1d5be42a53773974f76b4a8ceeda4776d19a1b77bc55e868d6f1d5147a95803d0c308ebf21846f23395f3c36a1696a94bcb4c86e5c5287b63bdde24f75342a1b4abcdb0e1120788dde8dcd649abf57a14ae436ad0a092beaa9a511321b68f723a643a1ed9ef64754366f97c7)
(br 156
(pk 6 22 0xec8fdda3f5610875d6b7cbd16decf741b16bf8d6ba3091d99d62c3944be89c837af0189317f76eae30d50c6c2386cdf2d45b6d4d19ea81988d483af98bde87)
(br 164
(pk 7 26 0x216dea3e69a890d339bfee75ba8b0460b6846a4d6724bd125625e0f2d0e2748e7cbef493707aad29f94eaa6726857cabe23458416288e42ecc2b3d50a418fd45aa8757c8b766a1a4e453cac47a7e25310ac0cf12386034bcdae3a44abcec06f30d8c143629680cd50d967aa533d68e11de596e722476a4070e6d112d6fe15c1b826b02ad8a5af1c7)
(pk 9 34 0x29895b7ca62c17267ad39fd4209eb7b5670ac9ca2b96b3c06c209ccba6622dc8f013d4c10e557b5d91e5d83daaa373a9c98c1cf6b977159737169eec7c535434cf2a8ef5600f2deb4d438b52f0f32f45bb298856d68519b56b2871ed13dc65a49cdf7a9d69eae08896092fe72e88c72472b3dcaeee126797fd45650988d4ba660e48e232b517fd6e8b578d4394baf17bc1ed5831e712f28fc64c473587260cc8e8dd8ab2c4b066e3f3987eec761bbcad59d4249b955ff51214d55e1ca78ae959d537c743d337c226e501b42a9a9b9268b3596b1c5a127b9ea371e783d48b72675877946b531624eb4c665d5225f96d75143b15e53058e4bfddfc1e4e8d31fb263cb4f2e2957439d41a5477d1c57ef3f9adb47f22f2ebe37c255e35036ba8bdc2397abe6d63bbe1b10a2c19b2d492acffbdea51104a2a620360c4c71236f06356b32d5c6bd59d0755f25f0d92f7f438574c130cf7d5)))))
(br 97
(pk 9 26 0x1be38a4bfe38a8babad4c4495a7bdf768394a616ca1ceb42b58e30d867758442bbb779adc52f29f5199555b87284f1cc7c5174ea072ef898aa091fb740d25855f85d4dd12c5c7357b6c9aa870e6be705697e3a1ed857c4d4456dbcb36c441ecc10bd3aea3398e06d6a75e11bac95468763abcb3130c584a5261e14f3abd240ea609c297a1af7d4ddec532fad44b31dd7959dd0ef239966673d8cb339788c97bac13b387879197799792e609dea76cca388cee57f588887d9f04eb09e3872a5beb9412861157e2b63aead1123065e113ad339b14b4ec39418d784cd67287a1174afe1ee75bb54896dabd0e57f8e63b898eae8dc27a40ffafd5595bd69dc2f30406d0ad1d4615f51992ecb3ac89e87703b5b880d281d37763cd3565f31d955079bf8a92db6ebbc66a3517506e8748898e38e389dc71eb0eea71ce6926392eed46224ba7125422d51a17a98f2245c0753be874c763be3baab8afe1c3cd7eb55eb30f6d)
(pk 9 29 0x79afc48285e57c9e592130775bdd221792e3e47948d7e46a3032bf2523a4b2dfc3cbf35fbbd245ad8965cd543dd623cf08e7cffd0f7b906dde497947c33cb90f2321f9e49cb0bc07d27fb12624f23052bfcbc49f9c1a08787b97a15de0ea5a44f219e9304976585eeb47ef60c13fe483b2d2217a1b036ded2cb885baa2a3032953afcdb09a9ad1f5452d5233e4fc070cf911f7c672457b0cdd75fa195fa1753e648ce94939e09a9a536bf3cb3db633bffd1c1ef23debfdd49735b3c959701d2ac8d973a02313cb52c24225fef453a3a5e92333f99665e5ea69d1991dc8afe1a3deb1c71075942aac92a3c101e0d28a4f536c26a2cb1fa181b2e6f40d026ef22af59f7b7c75777050facef59339ded62255d4c55639b9d446f5bb481f5925d63966cb19dc45d0fe9a536dac5b2acafab9decbafcacef0acba4483b2ef92bb1d96f216b2f3a49073c92ed2573af5a90e322afd55a8d0cd652952ba98ae56af19e9665abf3ae483db12a223827a385e9121545e5bff43ac90389a03d0a6b52d22873301ebf59398eb13f737b0f10fb33b818b548bf09b1d96f90bd2a4b9e59e33f94137f6d))))))
(br 117
(br 159
(br 197
(pk 8 29 0x22ea59e3ae482116937a979c9e27690b5cf1d203afd1adf35f3699279dc146ebf73ba83daab5bb98bc5f2057fcd2464942cd6f9bd296e4c833b3e48d5beafd6ee09cb9d7a590d55f9834d9eae97bc96eafdff1f8c914e5668c3c897d2e097a60b98aab34c6d1badce64a965d5916f073e2a59823976e957e339a60f0f6dc7f251b2984aca5f2ac3855c9212dcdef2056f8fc931746e60bac945e2d2cc254d01e57139badab206cd1e36669effbae9b7f7e789b55eb2dd3c494e5daa3594bfa85c13c87c42f3c42ed5927b58a115b8fd9aafdd71f)
(pk 9 28 0x24e9394bc2245e6e490649a334f6ba1d644edf376dc76c95d124deb76b89d5ed9d64da2e9dbf2a9e5544eaf32cbdeb1691d7e13a4a29f60f1db4cb47e72a9e3522abdb623afb35095e5a4d017b1d6688c4ee0c937a5d57a82d7a5829f696a6e5d92af36b7dda2e6f56f8a6eb6f9c5d62c7c2bfafacd36aac8f6e85d2bfba847e60e294f4b3c4b1e92651c363b1ba83d0d7e505751ba1dbeb4afdc98cf3f10b756bbc931550d80f3514e6ecb03a1c4b11b7cba0fdc2d46c926dfa7b84755f15fc963a7d2737a5d297a59adfdfa3f662128d680f28c184bb7fee5d13add0e57ed6acfa6f22e5bb67bf393c49dd02a980c934f7e453b435dffb8a7db1f7fd9be224da5beaf591a915967632a6a980f4bc940eef66b6f211e3da3f20d0393c64d3dbfee49b6f1a92a45b39b5652f3b6ea995fef064925b2e7fb3c2e5913d4d6e2702818774fb5ae3b698a7dbf46f6e894ff93d6b5d0e1faeb7f7e2137ff44da5964b79c437db1f26e3b4dfb4f2576b8d3dbf26fc18fc930e25abdbe5df709603f70b84924da057063355dc1369ec93de8d6435a6979ee20b758a177636c7db61bd68cbef5))
(br 163
(pk 8 22 0xa5975c4465b9384e5ec7c8a1c57ada146bd16aef780f6aa9945c4ef4b79450c144305ff89602eaf8aa9b9dc4bdd5980f1eb54b57b279b7dc8fb92cd8f9a09eb48dedd5602807dbee76af0bfea5788a64ce420fbd13ad3159db6676ad3a92cf77117ab3db45837939682ffb547356c9974fb35b9dbdf7e0f3f2cb0547db64876756de32def48767268c91ec73da1932b1caa916559c45aed38d4f0cf166d89657ef1aa4d76b2e712d3ba35bf015da8f655443b7b5c5b55fb90db795dda713bf2e7792d9e76baad3b6ab2bddf8e1de1877878fb71b3bcbd3cbbd5edee7922814d670bcf75eb1cd56ecf1b3bbe36ee60abcc772dbcc495eab16f33cb402eac9596f99564ab6788f3a89eae6e8f464afde5edee4b1ced9b6dfa18cee324db08f2d6ce42ea7785d2227e6e9)
(pk 8 25 0x22ebde85bc6f7316598324a39661ec2f3dfe6dbc3d4587b1745cf55f51a1be26227731037cefc645ea5bceb8a1ffb9ee4fb7155110ecde8a0995bc5f92e06710512d7bd03a1b2cd144516f3bddfddab158bde345c7c8d5b91707ba6ef3df74b4ec8f9dc2f70541435b91fa6bd3adc60dbf0df178e3e5ee17af4513138362c4c71d167722c1e30517436fc4e06c1aa68b5789e51c1edb65a7fdd8e217d7e773ad15ac05fefcc44b3b704226b00d672d155e41d3f1151f4a3bb30de3afe4fff73cb2dff2cf6ccbafd6eaf6680ee3b7837f318d0e0b59d6e8bbb1daf649d675e59fe6b17a4be3fa197ac7671304bd55406d46c4be5cc5559c70d7b2be34f7cd22a2ceede8d5a2e9)))
(br 137
(br 113
(pk 9 34 0x846acb49339e943c87f40bd4fa12598dfa2d4407b562761154f7c6bf1a407affc4ba6b3fd30b51b879c78c71d51f8fb0f133c4cb3315adca585ff5ecd672f73f9ccba3f0284df4197b2ab0d0add62844128dc264dcd2e4275fd47e34c3c2b7037019cf5cbbfe77d7e1f8ca4467437fe98a574f733ad904d097457879c6723f21eaf1884d69d4eae40a5d3f8fd7a57e4287efc46e0625f53fcb487818cb54b5b7863f5f302b3cd2e4ee3f3fa37dc3a83d2df97ad545bfed585e9d3921469fcb7c415e13afb94a9ab2d51fb8d4d5f795bf2eb88b5de73788cd65ff43d0de57cb9c4ebd9c4ba51dee489c8cce2853fcb5efd41c7283b86425e9deee067fbfe9d39029fda3f8945f30f3e4fee3cb88496fbb6039f30dbf4c3755568b9146b744b6a83955d2ac776133f115e5ebd852f49aa0a5eb7fe2e5648d4204831b4ab556425e9cc31cd2f4ed839574f7fa3f899cef1ffb8c75d2f773169f87f45e1b33593c7116e987)
(br 101
(pk 6 19 0x2136b144e6d425777f51b77eb236ae8eaef56f73dc2e916d923e22d6db828b5953099b5fc6d8f9d6361f9fc4f3b75bdc46d6e3)
(br 109
(pk 8 33 0x2143c12a6b43b5aa6854b62b988db161150a36a22f42b9ce745d985aef089dae09e1f65aa08dd83afc616fdae216d5aa6272bffc439a11d0fea13787b35a729209474bd4b0c477bfd27f1f9b44ea6751782ed5031962fba1cff88f6e1f9d61f5e368cd662743d743374c3ce3ea265794a1d2f04bfe328b16d3198f5aa42afdbf3a9d8c84dc6df974861ecd1ca01c4cae8d6905cfe3f79545d616f5a8dba067f2ba8b094d7e69db17417cb8efdd0e23197236817018c8e51995d07f5866fcdb76cd43974aef705d85445a1fd7d176689bab550c9e09597d426077946aa50ab31b77e86cbadb7ba4446d571)
(pk 8 30 0x1e5a5274b05c9e327f94aabea6986c56a8cb09e27d50885558fd69665266519660fbf3aabca4edbfb26975598b635e51f8261752d3a25a0d9977f3a947514e8cd4b22bd3cbd5a857976bb147e76d614b083d7e69f7073eb662b5ba8c4eb2d71fb09db7e32f72cc9fa38a3d566e239413c27f5213f8cd5f8e5178394a565f352d3a6b628262f3b38bdd750e236d9b65aa26906d59e4d6469ad67ba37a0ea9abf10b89075d8ecfeb52b85e462ea0e91c2b28e95995c0cefa8fed267c43ef7c4baf4f13e96954bcd6717b84caeea320b948fc6f6585e33eb))))
(br 177
(pk 9 39 0x49dfa45ee860ba3e4527a5ea9fda7f65c9487bb519dbce525ee1d8a37f26d5844227d79db4c53d5be43af65aaf6fa0f4bdce7922f1925c79a852558a382f07b2e52c209ea39a78981766b2fff07b0cca41765d1b45d53d93519beeca32566bdcbb0f28d97b704ebdd6cc4a04834365c7693c2ea304ebd0eea19c50c9c1599fd4dda93aa1edc4b067da13fe56fbf10e661e496f89e5ab357e45e3eb1fe61cb879e376839bd3ace9dabd625ee2719766f76296a1732089e30765c174ef940b99ced0afda4f6105ca4ed46d1d974eefc71f5613b7b9277e4b09efec731ec4e955985ffba748930d3423dc4cfa5d3ccdee425229c276bf9d513668a1149e9da590c8426a79ae5de01dc608f7c7bfeb3999607f71fd7a7db557fb4ed4652c22de4f52d4275ec728269e7331c311fbb40ffec55b9dabd08937bd2709ebf1eefa7941e9171decf7afc0a7b9673179c43ed330f7ed7571a1034bdabad4ed57e5ac2e309e6652a33ac4f7e5ab999127ddc9c6ed43c3c920632192757e05c4ce3761971ad2f4e30739df064ce9a159403f1995ce57b96f97a44b2e76850f2e453dff41ee0b1286331fbadbf51b33ef57b92b88e53688e77)
(br 155
(pk 6 18 0x9f721d17e749f7ddbfafc9765c4ae3b338f54f73b135a1684cce3bc4c504b59f475d9ad63bbc0ab519b8daec3d4133ef55704dcd9a2b)
(br 139
(br 154
(pk 5 25 0x66cbd683d0db82c501cac67293b9d7be13513adac8a42b377bdde21100df5624f28b25)
(br 113
(br 152
(pk 8 26 0x6f09a52ffe83d1b698bd3d0ac27a7fcdf492337b24f785ef05dced05f4b97fbb2097b0ce65dad4df333c4ba1ae3b2084d0e0bebf7e52c19ea5a770cf69db7b611fbc413c739f7423e6aade9fee221dfbadcaab82775a9ba871a5a96a67feaac97828ecfc05437f3bf7c97bbe4924ce6f9985ebbc8212cb585d55e09e3a0f0d445e24825e8cec8287aceb7563a14ba6fad2b05eeaa21337e0c875d0c48483d68b5d4cc33c708f18660363edeb45508f46e86926d55165c4bef21ab8afe29564895cc87706ea5a33896570ceefeb55683d87dc2b8ca34fed5032d2eabfee2615cc959f4fc0519e4974f722ba5e4b7b9de25d4392ff7435d3c84d311c87bd22accaab19af63fc6df485cf84cb9ceac43de4895fac427245c8896ee1357b934b3add5c109f1e9)
(pk 8 25 0xafc75efcd3c142baa5e554ee0bfc9c32bfaf3af7c776e696fab8561985da4a584b4f7df535e29b9cc71ddd3adbf36f7be921ab9bff11695f695fef8152a41bde57e2d4cef9d283677a6f5e0ad5fbd6a3355609d26dfbea334b8d68aaf4fde86681d0edcd0692fff8eb41fde05327ee723b5ec5e15a0df510c6aa6af977481287da0641b7fd5e7387349dfda0cd6b2ca3af7d5f5f2056fc1c48bbfadc68d0299057b5a999069cce50ba3991ee353a9deb587454ce3afcea0e2b296f75a64de9ca101c6f75290c4844e13d357e69af6fc93ddd42abf7213ba5e14fe0ad4e62bbbebf5181cb453be64de9cbb65d244cbd))
(br 82
(pk 0 0 0x0)
(br 105
(pk 8 24 0xf23b83aab46b7e7fb32bb47693b41cfe75323997e7f9919bc4fec76fcff68e5ea413abb8254e1b547e0395d66261a399ea83643f28af875f9bf5f31c17cb9bf1e4793fc1c77852ad3a25d99672433a49904f126ffdd4413a58330f6bd97ac57bf538f495fe39d50ad0f2b7349221efd69fc06176aced763537e0b896cb8cd6b461fcafda56f5d0d7158459c3df05e76aad4d1912c0e852d43225bb5e28b742ea3271db096e905fefc84324e11692bf88ed453751a19cd1a268335bbe1246e46b2ceef4f19831176f7de8fda4d1c8372f24c24e5f970ad0d45ff51ad02496455ab9ff2d13c7296374e60ab33cb1c4c4282fcd8a77658ce3204926ffb7c1739b778df4af39c90161a613328c324569ba4bea4f)
(pk 9 32 0xa6295a3fddf7dc65755641beb3acde2dd22d92a45a8629f90b797ad2cf420b5441bbb52f2d5a47aa0f1f8a6bf43637ea63b0b8316d1a0f3055fadc4ded1de29c7aa331490a190fb5be09ba85d5fb122cdbf57eb4cc5ba41cafdfc5a863f0321f6a0f3b77ed55781c02f0dabdb261c6f8996be467198aaa34390dc62107067861728c1e6a99f6d7cc48dff69d8cec55a05f8d4b57cae3f57e7f851c7d6ea5719abe71be44cfe0be5c1ad4d2f2eb9dbe2d136deec13229f95d25a5ab1bd4a44eb1689efcf7d54287e660b9fd29bf1adae86c4df2c56a82ed287cd097b7e0737e17f708b5cdfc58b4cf6b56379bfe310c177fd0a2825844bc2e335ec525fbe26ea2ff8ce97b56ed71a185fa8af0bb0969bf87221f84dba8b6fd742bc2edfaf9e4654d6ac946add437f37f34ae3ffbf6de06eb692e84c8ac2d58de273f95ccc8b511f896cb9695dbf62b755f0e4f)))))
(br 152
(pk 7 22 0xed01dbf5567f43ee21db30a8ebdab27b6d9a8f74bd16c2af669ca12ed7caf037717135ab73b8cf237bfe8b3b534fe5d66abe484384ecbadf91c2eefe1c61dbc510eed6617a1b45cd6123fbddb4afea1ab55167befc8d2687e1251cd108aeb9464e46f17f156df8358ab1795bdeeeb382426710b5a5f0c9ec8ddee4d6df528c86d7ffc7)
(pk 9 29 0x42759b90c878243b890faa1081cae9788e1e391bbb98ef7e3a038ce23bc9bf2e9c72e6de28ea06096ba15eed58fd4b7daadf879eae221e097460909e4238e216b4388f9a52c57e34bfacba5548af76798217abc75c767a988a63f28d7663f681c475b9290accf3a4215b9473fc67356a7c8bd07a147aeb6eacd8a297976e2400779765719ccb57d4951b41e86c7ed5389755e19df9d4479a6ffb447921dedb14baf766b127976d7c19d2ad39a46f2f35807e5908aa0701a57cbb42fd0e64f9afb744b6a8fc2e6fc1c81bfe35ea863d6baab088aab376fbd6deaf88e4a9b9b7da65aa190bb4d33b566cb88e4afe10ddedbb412af9fdaef76fc0d4cc776b7e7590c3324a870ef6e49dbbe5323b135f803b765c5ef26e091422214820313477d6188df669286ce30b9bf4a7f10e392a2fdba7f1f95fdc073892d7e6fc63990823f05fdcff4cd631f2e2cf7e927f214360bb1dc1eb2483e92f6c77bb361c76a6476d))))))))),
(br 127
(br 143
(br 152
(pk 6 22 0x4bed3f57c561759fd729af1643c8a147fb701eb527caea251e19c62a3fb77dc7f956381fa9dbbf38c190e8b617fc2a2881feeb952a056a81b7e734a7517e9257035b)
(pk 9 26 0x21d6edf927fee7f5129cfbfe3b6ba4e90fd15f34aa2c0bcbcd7b5193dce37b9ff2fc70f61c7fd253eaef719b20bc51d274be89cb5d77b81c5b4bf8c6b85c0efac76184f9f85c3f7b9ef3ef9ad4ff42f1a7465477ce337ab515249bd01fb9fc926f69a05e8b150ec743d4df0fc1176857fce3d735ed4a64e2b0567f0c11df26fefd4213f3ad4d6adf4946cebae4bf1b75de6ba57bd96fc0ee26e84edf5bd5073c39fd8ea6c55b4342bdfab589728819bd599ac25bdcd6f9fa8b4e8dbf8f7c5685431c64e86ffa2e8cb71b1938c7df701b2aa737cb3d3aa68452517bfde63bbf49246befdd1c64b6eb3c59caed28b07126dff985b076a3b979964d5d8e87624f2b34a8ce6085e7180772df21acdeb2f8df25eace7c9785eb37f38d3f9e4bc0e74577788affa48b13a115ce3dbd2acf704edaabe464e0e5fb8560e3dc969f65a5e216b15e2c64320c5bc37fcd76a19a638e3769134c103c28d6b7f48746dde6b6e8c87f961781cbd21c517b43f1a2c4ed771d15ad4c12dc9ebda5abee1))
(br 108
(br 156
(pk 9 28 0x127bcef3b65c967dbaa69680dea2d25ee6d2b6df1c9c6abe298a1b713ad189bc905df2113b4589d46df6ce0fbe65158def96adbf3ca774d44d67bfd4bc77a55f459363f1265b1f833de4a8c7ff7de4dee83c55089bed69b9eeffefc770f24a6d46b4273da683c07a1eb7398aaa271cdd4d497bbe947bc77835463b5a38b584b6241f5129eeff34f196e39a8e3498e33ef2ad4f2f68e3deafa8cf7067bfff6f7526d8ae743c22af85e8b518ad6e8bfccb75b16d0a76d626f22dd5a2be38d7b39a459e9b5733ad3ed2b707b7c85e8b14f4a96d0f9235ef9a477c6b7399c4aaa8c0e7badd16a343e497a17b2d0476a68e4cfe932da3477be111bc9b43c6ef501e378fcdf73c2f2abe8b966d6df8060e48f538b755f469c69b43d6922eb466e9dfd422df06ea36fc92b49757cd63fed01e3c34353e649f2068192528e3a4c14fa1249d8b6352cd2f76e649a338fd3c573f45c735a37bbe5ca5ad6691ae5effb8873c23d1fdb8ed09844df08d61407df356ec0c706ee52ccca4b81a7d2ff4f37dfd6e5b9398508b6480ddf5ff73dc5717e3b4f13f2f326d241afadf305f2d1cffcd)
(br 166
(pk 8 26 0xe36de5b4aa751f01c90fe5e0e69d490b8fc1c88570bee81739e1519fe53613b6acd6d768e3fa201b981a017e32b836ba2d2a0ff8daf4d84ff49df24c385b53dffa49ef34e38920c7cdaad8adbeeb17aff01bf92a067e3276e03cb9a75ce34bdae18666f4fe8406259fe2b4901eb76151a1cc29342b1d3626cb2dd53433f01e2a9c72494a745de97fb924b6e37ba8cdf736ead248961f93aed2f738aa27515b9ce868aab2875b399a94d3b4d0fc3fa657726d1dde71838b7ddba3992f5b861fb77567cbad447e33a7dde956adba94f703c439fa6dc43932b792ce3df3fc3f7f1ac47b7495921fe8e49a335d3663d117a6fda8d7ae5ad18612cc1b241c5ac929a9b061f3230d24eb7982a6075bed)
(pk 8 29 0xcd179fe60be53e8d5992886cd59638fd2a0f2edd08363625b543d1747c6724e25a6b2b81dde3b44ef792608447e29e2d766b28eeb3f82f8d4a92e65ca20cff3ef905f1623724173896a2f77a14b65abb24c595508b280ea60ba5df2d5091ba69f35bebc5eeb563acb47ed3671d9fbdd6b080f1e49b060303404f1b6fd3f4c06e1d0d9c989ab7305855c769a5683ee80f1a1981cc1df01d28713f2b81a49a93e35bdd8e2aac83ef12a9b56073280f77a8c5707970cc07a73721c3f4390a8c06bb0b8356b6fa996a6e060bd1258fe2d832cf2eed2b9c5df2f)))
(br 185
(br 166
(pk 8 22 0x13b8a10bc42ef034f92a2b7c218d91bd213dfcb3910b62d2807f687e0fe866de87e572d6fa7ed4f91e8187ab5ad163d3fa19930bfe9556f9bd35af6452ce9d3ef4b50ab2b77bbfed9d0f69e33e819c6062789d8a454281cf4b5d2a3866b371c93e5be647f097c603c5f8192a748ac22a1afb43ffbf7b359bf66b7138c117f1be406df071986b25a104f8d82e94fa6446cc99eb98accde85e455ac900d974f93a371c4c49ef40798367bfd6f4298e9092acf48ed6948fd1917e9d8b0649f57e3158f8873f02e0cc37b27fdce22d6372406941fa127885ac279ad0ab2e739b7568b41c06faae19b2c33072b128fcedb565947672b567fdf10ce80cc9da2b2a0bf9f5153471cfb2e33ede3500fc6b40b9beb529455c5b2a517f24b7da42ad59689c18cd3)
(pk 8 26 0x335ee427f7ca2e9b90df77dc6275cadfa8cd64da18343909dfee6fbfc877fed2937f2ec24580f7d3a8d66aab1957d0d2252a35a21c671b01efc90b509bff73dcf4fbbe3b12d5c122d6eb0c393cb24dbdc2ae32d1394208f51a9ba1e6b30bb77dbaa34c439fb8c935ab9c4e094ddbe86f759532ca1e89aadded10c966a75c48d3bdf28d2598a934584b6f4c9814b351c8d1784fa483b3a5203322f71f5991684a3b7e328d4a95e489b6fe10737d64156ea9aca55bf1921295a8752d46d2c2f13f82e8781a5))
(br 199
(br 80
(pk 8 25 0x4a0ae90bed50e6b7f04fdd1a0abdd3e4f3fc9b2ab5a3f96d94656f4eb1f2b9c487cd1add77c6cefe64d14655a84ccc4b1daf73dc4c5aedb3eb358ebd68a8b15f14572715cd76a23da1d7b1170f312d80bdac32e9e241359ef66b7a7bc9a0f1673b7dc297565dd990b784f3582f2235f7a18ec4f8d3dcdfbe255ab7dfc13cdfa27c2625a89debdd0eff244a2559936ea3d5185e260de271a272aa8fa485bc0aed07)
(pk 9 30 0x4f74e34d8aaa3060dfd768b9cccaf26df8e31312d847bee9792f611501c8ad16994909efeb7022762da314f39326dde26a2855bb7e6efbb585a77c607139365275bbc4e8b26cca03f2ee26fc309dde2aa181a6ea3b261495113c39ef0f27b4befa88b7778c0695d9a7f45936a322b7ed6c2252ce61b71bc77e135c3d0ccbb474bc9451c1d3e757cc5e253f93c2ce8a8abf71fceb155cbe345ece16705d25bf640724a5331bf9687da8d6098477c131af7f6f20da35c63780e03f1fb85bcb5ed1adfc2b9fe0ec8964d6310cc236e7582f167bbfec207323df7c66b56ce8b07b706c0bf7e1997099161e5a82f8d2ce43f37e8e6dd5176bdc6f648b5eff3147573de1e7ba8dbf65f52a6e88f725cc77e259f09efec28b258fe04c1ac9d7ee02627312c3259cdfb8a57941ec25756ff18966b385bd8952d16c2050cb0a2de591167731cb8271f32edf6f4dd3b52fde75450def193d9a65c952f25cff3a2b6630865c607130cd27e18b1599b0f30d4f251142f660976a279f62c9b66b2efe6683defb8860bf50cbeb8cca53ee1f81553d176e94a2d6aed8f84f22ad2d9c7acb58262928713e9))
(br 160
(pk 0 0 0x0)
(br 106
(pk 7 21 0x278f5be8b1943d64d63e94ac936436ae37185459d2ab3d66f4d3dffcb80dff2b78d4c9a2a49e38435d9e3429518d25f907a170312c4fea1efbf27b74151359495365129224f97926246dbe456fcd6a6dd05528276f155aa4bad9d44b17e9f4a8fcff05ce0a6c4e8bb54c9b4765dbf09f8e59131d6cd8e136b8683f3587)
(br 91
(pk 6 21 0x6f9ee2673ffa2c8a2ce6f5ab0c5bf1efc6b54d9ee4f21eb637815844b8577c3575b7236676687)
(br 93
(pk 7 31 0xa5c6498cce6f9997f29d1922f566d98b7bac56389d834b627fc920862a353036fc1ecb317bbdc638a97ccc116c5bfe7bb28d78a733ad2264e30415957cb634ca4693d8a2a19271bd451d8fc6671398548a05d213caae6916844c38fd214326c8376a87)
(br 206
(pk 9 29 0x187e27fb946ca1d8ea613c95359368dfead07e4f09fbe2a2dd213d084f071915d6edd5915516df8ccca422971fb81c7a296b5180dcc7189d6a0c549bb885aec3df7593e5ff77b284e2ac8989c1bdf37c075a6fa5117dc2ad2c756f0e2b767169f41bbd361f9c642b58e3cd1aa7a881cf74a731281b27899be4d92854654ca70894e357694a8f54c8716036f83916df65bfc0a2975c69c7ba253483fcc754af96939815ba8a75915a4cc3596e5a6c13d2b8da6d46b4bb3403ef9bd22936cb9d6fc4a7dd23f4e8159b84253df7f8c4f151be19f506572d3a8c46f028b7c6074a9912914e371421fba9bf27a8beb750f78871eb0ac59d7e4e3ef3a9c41c3f030b92cd2878fd64d63ff23c64575698da8b75decb5b9a6ca3e6b45ce35a4bbe45732454688a867b14d4f0ca3495ff028a9df9a34a6cb4642bee5ab67e6226e6b43c4f51b749b5119e303297c854ae3596d4f45917acf777acbfecb038f9f1b7a2ce5e8cd4df28b668448bbe53753a948ca8ac9ad5ff709f9a8b2ca55bacf732e35319ef9a4d6b49bba96a988f3dca2a7ab4596967ac2a8c525ae36ec3db3fd13b3)
(pk 6 19 0x5ab57ff8caa98e82b53c4f2d5eecbeea28531d295bacaa7fd2ce298f167b8389813764e7378a1c6b43bdc4e137894acb8a18eb2b79c48a9f0bcaabbc116be3df))))))))))
(br 119
(br 152
(br 101
(pk 8 29 0x1e2fe2590f0bbcc30787ef263a104f7d5b8c2703ed067c5ab6fdc63fa23556f0f7c7bb12188ca451f1e8d5beaf83718986adfb554d196ac953d80fc77414f9f57d46a279436116ebc5da915a3b77e126126f1486d545abd8aa2dd2d8751799f59a9a4d8d44edf83c7a574ddba092d438bf47dc69792aab39bbd0fa853c12df613fa1ab53bc5bcef5e8a581ff238ef1bbebc554e3435f3c1619224fbb8ceb706dbf579bd2ab1b0c9c946cde8a7b7ec2b53be172deca512503137aa72e34bcf7570630dbb4e539fc73b76fb2e0661d5b555f45c769957daa9bb74afe2df84d6c5113e47a2de4dda510926cb6873a96c0f095f5580d6a2e13824c9b8229eed45d6ea38530baabe191f23e2612fbf8c04f1a5ec3bf09aaf2f44bf1c7)
(pk 9 34 0x2559a64d96f705bf9568bbb4947f8ddaa82f119afe6aa58240a5aaadde0b6c7b5d25a18b56ed0b7b2de09e6a9657d565b829a60f31cdedf325a8fff237bad1b52c56e092fb32d9245bfb9cd2b6c56fc0b6ae3a9bb82a0b7c4b7895c054a26bad4b2d556efdbc0152f78a550ddb99252d1f8de9f2df144b50493aaa38d2c759dab15bf8d013669695c67b5b2a08d5e51348ac777bac2f7054b15a0f5e867dc591a95dc14bd172dda95fd4565af71ff1dbd31cb304dc159cbd25eeed6299504bd37a25c7c2596b6e89539ee62f545c449aad792d0dba46f698eb48d79112afb51df1ba412faecc4b9ce969c86ea2daf6eef90e6ed3b4abedf81a2eed5b0a3b7f5ef737fd6ed7050e75449bd2dc93dd25ff8cc495c2f488952bfcd14643f99b325c5b51d4b37c7faf02664d5978d1d6d5120960a5b1a8aca5e3c7c8f9671a312d04eab0c9fc26930b6bf8d2f53b91d74b05ea597af77892ea096ba49557c906419a9dbc17f2def64fd569796aaf1a95c974bc2f7252dd52547779d67fe365))
(br 162
(br 143
(pk 7 22 0x42adc0ab37fc562735b9ce7754c276ea289a4b7b1d16b315a1689ba0790e5528a1cff4c9ed8e0cc7cbf51553171d0ab76aabf13acd4d55a52ddc4278b8a5cc5313da9c51731d54f6aa9c952f57f64c735efd242b39844076ee7df)
(pk 9 30 0x2ab4bd27a9dea245fad6507bc4756b1d78d6b350d6585246b6f4e37fe712acb3a1d6fdc76e1fc6bd54dbf59879d4ffa416f1937f02a55a96e4df3fb9fca09b7ce77ff9b30c8a433ad4dd45167341ea6b75978bbd2471f5a2dbf6f4eb0f613ac6afe1fcd7e5a6cd28e737d6a4a1bc4ffd9b315fbd4d8e27a08a36b0e750def537dca2de2d1d416966d9bbe3e5313adde28fb5534f65d4157dced5a2e08e16aabf6fca2d5b8d1f237249fdf2506aad9a01bcadfd58417cf786bdf1aa2ef2bfec56fc264db4ad37d454c11ef41e863fe9232b953e63ac534fc3d4dfb70462ceac287e2a0c3a1ff86b7f0d3713a83da7784d719ac9bb73750de3d6745c8b2709da79d5fdbf2bf850d44d55b371c0cf1db9c64e12df6eaea697a2df2c22ce6909ee526b209ceb725669fca5ab6a81a828b7ca36df8c74d5ae1ddc4a2541a154fec2aafade54307b15be4c546e1ce7df39041af33ec74881a5029cdad0cc137abd8e341b2f53106ab8267742c7ca5b1fe413c271e9590bc4b662bace741ed0e9c93759295bef9664fe5bdffa8eea2878b77c26a677e68ef8426c38ac2f19d66757f8ba7))
(br 172
(pk 9 25 0x704d6cb3754f16258efdadf0dff773bc51704e2c351fac89b5ea58471f5a9da3e3b75da2371a9173bad94cb997c6914968ec776efc46c92a54c4da4e3df394eb0a9cac92eb3b92c356fdbbde2c94d7bddff51b5c1eccadfb0d7e0ccd711dcc7c2b2a76e8cabf87eba626dd51abf04f1c59cebbd8d76a178e32f439c6a757e5692057c6dfeb45a1c67779c585256b1ad22bfae89bfae491178d362bfe3779c6e292a69122a34eb336635b1c67159c5bec217b4a4b5d208eb3accb0920b5c4e1e4bdde71f920eb2ec75ed6ad77041387a2d2ad8525a49694712927ce6b269ef122f05a5254b098d66a7192ce09c7bc6deaad24e73eeb778450ebc4953a56c4871e3657c82beb4bd6b78a79c48ab5695112d25de72792487b624eef9b3166270f057c6d765be4c8e287c8f5)
(pk 8 30 0x22677a997df63b7ed56112d4546a610d4a98f4870e86dbf7135daa774366b6eabedfa8fb4eb8e7943c39a9fa95f18e3eafe0e35edfb1e1e6844436fbdccaa73ecd3968edd3cb1c8dbf9daeedfa1c4b57bc584a5970628b8c582b4ab56f2b74e4d5fabea0a3547b4063bf56fb5dceaad250db7f0ceb0e57fe203a6355794a2d84dfcd65cc9beea329451a5f3e65cc8a54749253898ed7b754d4ed73abaecc654f8fe97e4037ca82105aec746cfb0b74e24b0d53e65639d4ada3896932bebe27f5fb42bf2864ff4429e31499df66d921d8d845167735898b77383d53bedfb1d3fc69b))))
(br 115
(br 156
(br 175
(pk 8 25 0x26c9f61520856975ab674d0db590a97c9c555b4cf9c72f0bca70a949f793e93e4fd952f990be4c1a22356ace2dd10ac9e6cfbd9e2e8385ef74875dad7689b9f2eb5ce652a2afc3cefcd09796f792b475275c36e316d314b8b740eee72388193e4fc3d91e713ae99e514faf556ec768f621f91e352a823f2cf27d55bbb5627ddd7c2a81c1e4f9ddc6d5b3ce3de6e853d4bbcd6afc362e83e5c0e9f967743f36579c7671c43c914ffca5eb4dd6b86ea27739ea032e844e4dab26dba72ea17bf8946b3a96cd42053f80d2b85a9bdf57d22a28d03b1c76ddea4f)
(br 95
(pk 8 22 0x65a926d0da47671cd856dc606b743ccbfacf52c717701a2bf181ada1e3d4aae8e27e3081e148486ce23f9ec5b87addcf658e59175c6bc2d717501afbd0363abc7ecba7c3d89bb0abc5abae7717181936a343d8fd62dbf83120d0d37aeca58e795b4a895fc5bc27771b2ea30ef4ff1a967be422c2c73fa15f33ba5f5eed1283d7e2bc6272c9b59707be5e42d743df301aa6953fb8db3e6884fe4f6b64f)
(br 169
(pk 0 0 0x0)
(br 112
(pk 5 12 0x1dad94e590bbccdacdfe65f696a54e2a677)
(br 87
(pk 9 29 0x16c5acbf18b7b385be32d879c79b62457c2b0a1d6cee62a2c4d9028e29715d0f531cd6c692f42a1f9e3333fe41df3fd532dbacf80ed5950e70cd9330f5fd43c64e1d7cd2f37bf206af1be874e3f67c75ece6f52fcb33c5e6f90febe313ea5baa8d2f46abf9d96e343eca51fecdbab9123f24ff3975beafce5fc5a5b39faa8c0c9e420d68c953eef6256b78a791ece24badd5f3ec5ef90abd9b2cecea46fabc0faa37a14aeb74366faeb5d360392d30c9a94f936d603a7a95a720c9fed3e7a872afccbdf2ba9704663c9c487cbc627996c49f7e5d60525d9eafa2c19a507ba60383211092cf9cb3627937eab637d1bf52f7cce4f29176ba881dcb7f18875a93fd796c971d6bd5fe145c434ceaaf7176885d8b70a2dd7c2907b43febcacf2d93f1f3acccfb225d10b9ad23ef9216f42552e0903a911abbc9719866b605df0eb5396071a2dabf2ba465e6f93c5207beaa580d4a90a98cc76ff436cdb90190f5aa679753fd5e428d236bf0711)
(pk 8 33 0x4f877af2eece8d4bd9e3ac9b2b9555165be67745ce6b66b148d6bf8ca2e55f37c7121a2e5df5bbdf1a14d5d9cd9e1d27f122abeb9131259df316d3ebd4693f2f37dcd4b32dcad0b41ece7c65d6b9c84791ed1ab745b0beefbe47f7b17b5b3ea2a316c19d7d45aee3895db3b59d74b57c5b0a666f9f5c6d7399cbaabef669e853af097a97e28dddf2f6b6ea4f1c8eb1aa8ef6070a72d0db140c95466583ae8ee2af8dd459cebf99c72f731610b6f6ea4f52c03baa97f7e4bd0cf67b239abf879f37fe7))))))
(br 161
(pk 9 26 0x8b5dbdb5c57c283d0d8f52ad517b719289dbdbb62c4f16719dd92ac9ad13f7b7daf359dc561fabcea399ad2a668d28f189b759d48ad687b8419bb97aaa3ab372f721e40729a5522ef7ba89754cb57f3e25062e94b9c9f3ccbdcc4978bdd69b5a3ea51283b8c2f4e80d22f2dce575146e12895cc62d639b95b1c49d0bc06a54b9c262e0f6895d406b64fb309e0371b8217b3d169d5313f2eefcd32c32ecce67c667fabb820c67b1cad8b7728333c920b4c42de51cff7a7b12decbc07a7646b94a8ab974eec25a95159cb34d697e28114bcc24fb30c5455fbb5c75f44a2f3bbf99603d75aa5d93e070c0a66b5a545b9b1ff0780dfc940e1ff549e9b15ebea2dd16ea4d609ea6ed7e03d31c186a764512d536e9c81f55c45a716eaca981dd50fb7dc767513c4f89e035c889976b46d4ceafe8d0aacf974b66e0bbc59f383baceebd16c9feaeb7d459dce3a6756b1cfbb0853d46f6ac0ac4abe4bd650d92ec4abe79ef6a8f52a3f45d85ee6b53062d9af3466cff699afe89)
(br 160
(pk 6 20 0x11606b708906d2a29e3f3951b3676c57715e1dd63d39b5c0c27f1a1dea2ba55447acd8fce5c6ba2244fb8dc152ce2b6ee736b1cd334ad10fafb8b76662baec966fecd)
(br 166
(pk 8 26 0x599c944b34ad9d0a7ce45bc62fc07958574d67926e2658328ab94fdc5aff0fcb40d0a874aeee2f67a38c0f3f0351864490cb6c9d6b38a7bc3d8e36771a98accb8745ff0aeee4ab20325ef44889c1a54f6cf2aca21eca2b467acfcd990cefd626eb45b85c13adaccb1aa8b740e5727cb70a52e9e07944aa2569a673a4ca39e435123bc3597103d8ef440d3ac892bbfc45a50bc0cb3d70e89fcb72b63ace56c3173912b259c8bddfcff90d6d07b5d46dd158c7ffd14359b2d0adba7e7f212a7acdc93fee433d367719ca1484ff8a4f)
(br 143
(pk 5 17 0xebf1eb9c552ea8d229f1fa899a4f77393f9c5ee6b)
(br 165
(pk 5 10 0x3dd68ac0db3b14bacd3f1370dbaa65aa58e6ceff5e38d1)
(br 155
(pk 5 18 0x87715c143bdd97afce6afa8c7a522d08d322e6e1bd875367ccb7658f85c6cd)
(pk 9 25 0x46ec828777718fcb53db9d646762af6b30b59a9b389cd6643bfb55baa2b210fa65e2d57eec0e060f6f2974b37f66cff0b41ece5df5fa19fecd9dc0d8ed0a0766cff8dc9f5577b75ade110e7cc1abf01e3d6aa8b75670bde543bad8afd753eb6a6d1398f4856eff90a5643bf98ea54663c30eeafc57a51b4a9fecde68b6a252a37fc18b50eb350c0d97669bb5f08fc318b0b6a3840c1142e381126d46dd738cf09a9ef640456caf847f4dc39930d30f0af5ff16ecc7f724ac51367e19b8e73856af63d2789f2eb3749493ddec0d8aff81dae7fb8c4a4d9c565e529b351504317bd333457336e59f395185b72fba198367c9a5dd7b43ae33951991eb704fbe3b14b3a66926d7b4bd0ea16e808bbd05f2a94baafb2d0d9aef16cbc07b740e57710566aad7c9dd3603d5f591aab40d90b67436ebad4d48b47bca9c5c638889a734522b4dceb7b15deae03546864ac55a9a6cf4d3445a9792a8d440cc566d321abb67afccd13ee251afc0ddd7b43a4ff3b2de29b32cfeb678b172ea8f40798f4c56865363f5b7516b2a2ff218cd063e7a50d6ae5cbd4d84feb5babf512519c0376666c5a1dba3d7faf))))))))
(br 133
(br 99
(br 183
(pk 7 24 0xf289b7456f95a2538c6c13a28d67824d7a61ad1a4826a60c4e8607e76a43f5a37898ef4c12dd430907bdc4e6bc2989a587886b7c40f60e393b0b8b24a72f163a9819a89475898b77417ef3cb3ce54ddd3e2b03a1ad863f789f68265b7f)
(pk 9 36 0xb4459e6080def02abe2b1d50f15c5b556ff366598302f3a3385e450c9a82b745863d67dda35fad927e5e599de98667732c709c28f7f519459dabf5ef48afa17920a34e7676e9c54cb431af0efaf61eac72cd178bb54cb40ef609de2c543c1751eb2465990260dd406bd07b43eccb28349042f8d9de13ecec7698b989157b530d6f0c4e0d8de7259198c91567d42f43e7b064c9d414f618ece19c66bde2f2abec757efe4693b66a25a88b3f8c33139da8a7b1688a3e034c12cf2d3a2f7a5a11f9450cddcd9d0697a5995920967c617a515e2835e7633926c22beab297a984e976746c3171bb58e1aadeb2497a26d6b8c655fbb4bdee9d5fd2f536175c30d9d5f7cacaf6bd85e2c776acf3475771360c65a8fc831cd5ff6bbb9e5455287bb1308a9f5aa34bd4da3a37ac3abbaf6ea1ea3789361701f695f9363bf6c319aafc1bf8afea354692ecfe31683567a1b24120d556af5a26062751b740bf1a8abf4bee0c9d56e7343cd444d3c87e15050d64e54d6c7b8357ee307))
(br 109
(pk 9 28 0x273b28ea5ece3ae7fddc6b7979b3b927c17bd80f34e35e64cf7d725fde593df673978bb50f8d1938d1b26de2a65a87a2c6649de77bf2f6ea0e75ad84bfdc8ae3af46b351607197932dadce5af1f16b672f45e9d7d67d9a498de78b42d4ff5fba19ef9ad71903a496d6eee2289dd495bdb6f5324147dee7675d9c2d67fac174558cf5e7bd2d1a705dc9796714b5b6cfde3bad5a6226a356ed72f5553ddb396c22075b8ded7e31942a50b48a959aeb57d6ec2b26b95e282269f705dfb9d61ec8a15e7d25a3b82bd01f95495f4426d28d55f04a8ceee37f059cbd52a2091bdc68b8ef26c4fdd22cd0b964b774ef1d7bf64135f8fecb82f0cb3da6ce5a4ab743df9da0bf88d7df965fcd3dff41eafcb2176fbc5db4c75ad26db3b75454ddaf14371bbdc4b72dd7a8b0c5bf2d78ad88adf9d9aadc4b12d3135059ed728e49d73e0f68d097c62d12c8a8ddd0b42f4ab5fe4cbca0b8eb5b5f94e889b7f16fc59aed878ae05e14b44a9f0495fdc0bcbdbe92f1719412f50aa6ec856cf0f3e4fe656e717685b0f5bad86f5babdeed7cf3dc26325aed2da4d90f516d787d475cb9d43d9fe65c96f2a8a4b9b3)
(br 162
(pk 7 24 0x5ecd817ea3ba0a965d68e0701c4346aa3bf37f84ae4da197413a6a0f59249b43399758e8b79397823be2ceeab74282622e1a0cec0cd5c692cd827d4651614f2946e7f825d5bf27cc999e57310bbed3d68e69b0d4ee9a8253f137edc6178b7ef2c2b7dba51dd6a0c31836a2cd9368b41e573c77eb73fa1f3d99d5977216bc5f3668bb1cba2f7732f7b)
(br 112
(pk 6 14 0x99ffdd669f6ceee8b0fc2e05e19674c770ed9b65fba6d163baf417cb9964fbbf1827bf37fb57b)
(br 101
(br 137
(pk 8 27 0x61ea26fdc0b9360cf786c0b826757f458cd362f3a81a1b616b845d916dd03e71ce27aac514efd6e0cc2f1375713aaab13516c269e9ed172d6a9ee4e4acf3b504e2df81e99d40767e278d7e5d0b3a554ecd7a0893b9892a451a8faab2410470bc4ed6e5981fbb8c9f5a3bcd42f13b98a3eaafd3ca613afcafd2f556b7435328e5b85ed58a09efcf76bb9d5f2d45b7e135b975553ac9b7ca82b3613b3265d45addae556961e5cdd9b9af)
(pk 9 43 0x15eafc6ffbd4a48fc8aba795bd4d0c12953fc96f1be4b799ee9b7d7881d11e26a5e294a9d41ef15137cf35fb094497663fe353ade69e4b7a0f68e922fd3a736599bdc0e0943731556f1d51e74c4bab58a46acd8943768bc137f1def753d4778e3b63abd847ef1750b81abae3d03096e60914c5a74cd2f7badb3768a5adea19d35b9c75ec25d0bd8a7f63a6c1905de53c93766b5739c8bf65d2f136ed6fa5f9b77975c73e3b39c294bee6acfa5e3475297a7d2b667bc89cf55a4bb58eb42efba4116b669f752b9758e6619bb5e2c2c72412eb824d2bd1459fac704d71371368ea20976b2cf3bf4f9fe2cf6697aab493903ad7885ec575297109727b2aa2ff7272447fbbdd5aef4f624e50b3eed73157e6fe969245530a59044d428e7b33f788d5ba79515d7fe6ffbc3d69e5d17eeb336385ebd))
(pk 7 22 0x7fece25812f3766b44ce2a25d138ef1c57d9b75455fb1dfd4d24320e59c304d9b199fd0cbaa20ba9b1ec80fc425f6abd84ecff4a8cc7feccf822b53a7fe4a5e876649bd84b7ba8e32ecdd9a7cc9d2c13327b8bc0f64e482c563f5))))))
(br 113
(br 108
(pk 8 26 0xf2ef3dc0677a4aac6c25a4bddf285be770fc8de95a6951c32766bc7f852ce5e7c6a1c93b48bc59395139a8d4c4c7e86f77a79fd5e25a1457bf0c9e9492f4aaa5ef2b7fce2ca1fbfd31248ad6a43d62d96924b67feadf12dd6670ebeeefeb2cefc56865a75b8864fdc1c8737eec8340fa62852c93887be13178a621789684493aa4142f04de6fc84442befcfe5d25c834ed1a9f19dde609e52f0885e77ba9ef5fd6e742b7a2aa6649879ee422b43cb6337381d0a912bfcc705c5cefa92861795f4f194f4a1a5eff8f4e6b2e72babc1b8c7ef72d38826afdab7fcbd4dc17489750dee87bb1a44e8da38d2eb069b3c5ee795ce6c0e2dc395fa112f67)
(br 171
(br 95
(pk 8 29 0x28a7c0dd8dea63f01bf866ab136e95fad789dfd43ffbe58ce2ba6ccb8baafdfdc8260a2d91367fa7503536399359191aa8bc61827242b5971076e2a62b037b98217bd3c9713512b8ce51cade77029fd278cea71b8c38b42d71e36ea895c96030cfd50caeaacd9fbd242e0c83736f06e5ce46dece7e36e924f493f4323df124ad3ad56ef2d4b5dbd2ac657b217d556052ab02b92552f7f4986136b4263201d12d5f5b8278ea9e2de71f8de83c8764878463c30365ca1f9ed1826c701634b6892f2d718147fbbee04c393c13defde7203538d3dc4c0aafd24e2e307)
(pk 9 26 0x1d67718bd1b16f7fba559827220ff79211e9d57eea713b719c6aab2631d8f64dba8fd5f9c4569d5a969c62f64df2848510920a55af7a555b79471673908f64f4c4a59eec99bf72c7b5b9d8ac6b78c9a4b1ec652fb208e97457eece44d7c8ac64dc444236179471674eb2697fb9383917b261157e2584d6e27d9ce30c9a136fe3f738fbc92de94b7189c5e24fbefc922493f8cdeb536f9d0ffe313e14fa59c6defa3785e85f22ce4b9475aa411bf9f42a451ae4577badf67027b7b7ca3a7cae917d5568d57e7266f677b7e953ba5e573ac357c56df1bdd597f72eb9dbf5350ec286a8c12dd06e3d15a9b67433291490fc4b78eee3b76186a337fbace541e1363ba9bd25ee37509be632a248f04f0697b2582e4b9c626bb8ee7bee257dd163799315bc648927e26a1825baea3d7ca1279eea66f5650ebf0bdbebb5108a8dd44b779bfcda96d9d3a777cd223bd7feeb538e4ad1bd074ff771eb))
(br 101
(pk 9 27 0x15f877858ef98a3b260ee17490ae9f1b34d562bf77d669330b776ba78cfafe877c15a9695fa1cb7993e6d3ce434efed18f5fad73bc50ecd923d47e4d99b7271a590d5e9ef24ed1cbb432b5da9bd3de2857397a7126c64e4efc9f3ca96f938be67f3e5085e21d1afce41a93c934a9617f39de7f659095df46665be37fde87099c466910cdfdd59b2b9c192aac77bfd6b65b8ae48bb3267f01a06dd5d3f4896133a9f94bdf909bf09b4b923095bde242f4f1997ab517f4b72752bcf9baea034c2f9a5eea491312f15609839a923410d77e7055dd67cdd6c99d6ec751361768fcb44b4224b490d2dca7fdc179dfd7be4f41a570fe44eaed6e26f7ed55317e3fad9feef3ae6cc35f974b44b357ba131fc3bc4e972757bb881c6ef88e523d4ebcd95c31336eadf974fcec4dad3ab8abf12f9cf1753aa474abf3aad1fc3453eba089b34f54350cb6b73943b38ea7916e4a74ec856f574f2abc124efcaffe6796dc17a8e17e179bda5925fe6924b4b26ea13d365b6ceae2abce2d7cce2ba79bd1f9c1df8c9bf869dfa4aa9bfe70bfaceb33e3)
(pk 8 22 0xced4e6cb92ecb2aa7fbbcbd492f7f4d9e5e195a9ff481c09e77c9bd8ce56f535077c3f93c9beb09e96759fd9739323fa4a9d7e4fb89dbbf2129937a4d276a951f79fce664840e7100ee2b59b391d7ee4f0b49e9b1d7c632164c9a9fecb08a2d9b03939fce77ccdc938cfbdf3e263764a7dbe21ef489ffafc4e7101d35e85a7135d9c21f88677c9ec557c565d3b43a1e39c73c7672909eb55f9c54c27863446c8476abb829509b1c35424f39827f6f7826570afa4aa8ccd5cfc6789695e1a71c8b7c5a87716cf1aea724b))))
(br 105
(br 152
(br 143
(pk 5 12 0x2d85e7fcb9278e96caf9b9dc2ff1477f7ea76efc0be3f8e6fc05ea47f1d0aab)
(br 171
(pk 9 26 0x1d442c72fd0dbaf17927ea4d915c6a328edd01763968997fee17f9b0c1271bdf5c6f9af62f04c0d9744d8a3c1e776ebc77e3262f64a7dc6dbd5c57d311fce3dfa359caaacba18831277dd9c492485c56d312fdc68d47d6a11e649b9ee5fa8c0de25afae347d6add698b676fc446cfeefa8f85fdac28ef74f0677e1137f27094b3ab36dfbc5864be616f48b8cfe258b3b1d1f6de11956337262dbd55addf308926f72f06b78261adef1cd8ca199b26c262f3368d09be9e264c171a8e28f2411426f9b3ad64c4bdd85c09b26cd82664a390f516aed98d9c072f01a55fcd85baa22265823feb6776047e67ce3e17acddc2d97b1d1ec450745581893495796154fe5abd5568fb263f99c131eb346725dba2570bb81a3fb09b389da93e75132d6f6aacc8cbcd2352f7771ab92f099856ae826c263ad6e92c7f3df0b8e4e9)
(pk 9 26 0x2584bf12dac81dd4c396c710899673d993234ffbe6a3f8bd8a0b6cc262cc4cb7bf352bb1ed4756108bb5e2956fcb59b12cb533b32e817f72344b1fb7cba53105e1a9f62a8e46896110376968cdee5d63a969f2128e17b163e09938ca18fd8ef9e16e8d2f17f7689addc498f9a59ae9e2311fcbd2eba8cc9c5ddf8bd64c08e12a8ed8faa8550bdbac7cd8df998f133355a789d58ebda09965ec7c132daac155e2c2137f47c350b96aab12ed217b350817bfe6c2fe7fdc63e1789897ba176975416fa5ed9e35dcb329626c77ea2b198315a0f651c5bbf2d857e3661345e6a59ae86ba43527923aad82e9f2112dbf62b1c4e1aa4a8cedbea25b756289cba454fb1da42f5a898ea6a2582e9f63c36f64912af7f662b04d09dadc45c7b3c5fcedb2062dd26fe18621a9fa14df938d5ee8af7c13efc269f1596827aa76b6f5baab3f89da5de0f37eb38a167ba2fc4e76c207be170aa126f893aadf8de27028982ec27f2ba6cf77d1c6b33bee8fd461700bca93d90f5ba86c300f429cc7ab256495a59c52c84f5d7)))
(br 124
(pk 8 24 0x37e15b35db24ff3f8b7a9d6c9d76757bb4ab741ed4627193d9c22df15baaf6b2261defd0ad9d6c3bc94a83b8db7a3e0addac7178bd2d5b5151b7dba339241dd73c6fbb83d8acb68a15c69ba3fcc21ec5b2d26c0793e57b898b4ff95067e5b524958ee7e3ffa9e5a21fcf8afdda4b8f2ae89b74675b1f9ad24073ef7597f0d9dfdee0771baac82f791325d9add4dd44b53eafebecc6ce26ea6fc6a9b629fc8ff1b1c4e4b)
(br 110
(pk 8 34 0xcc4b15cff4e8b4cc4b922c2accd3ac21aadba8b54909126f5ab773caff3cab6ea2599a559556ad7b4885e0352a0f633a3ed22b4e908decb2245bc7577492b857dab244b2c8443f5bf86099fe0a218d3a85d5f66c737e16d97df5782f66274690d1257fb99613b22d884f2bcd99bff728e2716d1275860bc908568145f8ff924492caf12d97a78cc2921e6cc4cb35a227158914d7b1c1724abf7e578af66c7226bf24ca9bf2248a860bfb84899d9bb989d264192d10d7899c4a381433a6c8dc48834ba275b2cddc050bbdda767)
(br 116
(pk 7 23 0xf7e36ce26bdebe683af13fb1c7e19c3dd93d9ce2932d62817d2c7ea65df5268faf6af029fd8ef713a0e90898ce718ab00a84eafec73bb3c973fdbf41b04d5e86b158e44a89dcaf3e38e8e4ff68567f63bdce2df8ceba65dbf4d80a44bdc84173fc9)
(br 166
(pk 9 31 0x3216d13971996816f1936f19e341dcb891cbbfc18d786a6619ca8b51905f2e0b6617fda16b5ae5191176f57d101b2c2db3525344a8bb58abd89c675c2282eb25bb31338c015c7beaf41e33a5e77b973fc563f14a6ecd8e030b82f9576966268366de3b0ce0a5a1aa996c562701a56f6396b1fe3cbaabd24fa74ae3233638ad1f4ad2c0f65b32c2e8457ede13107767211a8ccab7c5b44bb5fc16a2627158cf64b748ccef47a6b432b9550bd2f4ea5484ffcf10acd976ce8f82eaac5ed2c5a836574fbba493fce356de51c27ff4ab17e83d970b7a7c6f1f84d0ffea683d652ad4a548acf3fa74ee598bc95c535c9d4b2124e963b670cd79a42fcfe92a5914d484662ce2cddd12b787f1f432490ceb5629d9c51b55b1667d6b9e13e28278e17fbe1ec865719c933ca3ecf6f8b52113d9696fa1a17cf833d7a3edf35a8b1c2f1ae5b14856f89ddac73b62ad833b37716e485c0b9fdb3abd44ee13216396fb8c7320bf2b7b9f7c4d638ac06c7749c82b75b1ea55643fd93f28a116c5617b5a2593)
(pk 8 33 0xadbf5e4f826b385c6d5bfeafc5a665aad82de1afe96b8cfb879c0a8d1fb5ccd46bc82fcf04c0d4a93e6686afdf1ae76ccdf0f3be55406b1f2fdc0cc59d6abf57b7f66035eed9c6555a34835dccf09bf865c6cd29d7e4e0ba133366bb83d9fc568da58b3130b87fafc5bdf4484d85cdbd4a350d5facd37389696a7f05d1ad5b1d3acd67acc3d826b65d14b13772bd13a42cebf7e5b1916c9c27f16384fbaf70bb5e273bd7e0669b79191396f7ccbbd8b6d9c6b7f43196385c5bb209dfe969707b3052f2b7b98b3db7a7dbe9571d5ed9659f1b5c1715b0ac99f5ef73dc3f6cec245b3fa1985f1f1d938e3af7e352d2a8fb0e927d671a71e385bcb05175e53b4ab3dab6bb741726c3fc7358efddbefe266fa24762cc4ddcfe8d4a89e983))))))
(br 87
(br 152
(pk 8 28 0xfc0cf25ab196255f06d7f716719861d5136942792bdda8c8bee49cb57c0e8b1978ad1c109b74937c8cfb81a10b57ef4419f75d1dc885ddfb6f5715c247ba0f77efda459d22afb55473461f7789857bff15e6a7f61862495f74fe3297825163b915ff19df23297ad6ab37b476cdc86e8dab04a1d93550d22073ca4a35c6a23fee9164dbb8247f978cb377c1777ddb8d259ac22bf68deb64316f084dae111e968fdeeafea7b87eec81d6bb1286b6f6aa2e5d0357c117dc4f7dff45a5edf9bbe2091be97cf9bfb586117a9752f1ea2dff431978d13aa2e229ee26333f4d8baf16fd6c09fbbc46f038252f719efba0724df43cd3aa5fda17)
(br 166
(pk 8 26 0x16435f7d9de2af6e9db8dde97b7d0cd633a485c778b2b9c4b404d7b76b46b16f511ac2e7c9677d0c1ba8cf8df578d50ec81bf95cf7d9c19dc6174385367711ae7e19dfd6ea9ec28b6f9979780d2bb8c44d9cdea40f6ca4a989617ed0ec4e1e3b30a9323fce29f2ba2426eae5186852f48aecf95bb7d9775b748904b5a986b6525850d85e7758ed4a5e49a48277d7b4f6a0b748ab20f6a6e081b0b4ad217c4765ab735b88ec4d0f5b)
(br 110
(pk 7 22 0x2d89b8b5e77407b8d2f01a32b3da4a38a6ca5855f92235a55bb7b831a64db562de34376ef86f4dd235e618782e779de6679df76978f3c6423585cb20c770f21e7aaf3bc640c2590adf716fbe1124c8a929b0672fa665c95deade532d82f22779bc5a3bdfc20a77ccbb75638b8f672bfa313)
(br 96
(pk 8 27 0x578526b3b2c4d3ea304a88e3bf5337eade922f67fd2c8a06a633237bf4dad16d7e6fbfe7bad2bf7e6409997f788f722a6d45ff6e9c55f896f1d9cafc13d9f563f86b849b6cef14912e1e6f9ac87a6cde3b1f84b6b2255ef16f9e3467f913ad252209c3d5f912df3ff19be19d9117670b8522648e12d6fa1ea22db260b3c9b2d4fb2cbda29156b577672a37be6fdb9ce0c07bf5339caf8448947afe1e46dd7a4cb6967b88ceec53c26b378eedfe309b137f29a24175b)
(br 82
(pk 8 27 0x144ef4cd7eb297a3484b5c2ede216ddc1982d25aa6d247f8c4570346f0068d7bec2ee4bc62eb491bf2c170aeb64da352f6fc65220359ab20bf68b628949671c74b751a330cda5690867bf57cff76d70b55b6b6949198cc89bf48b7cf242d5fb864de57e717bb7c667946f68df321717767131220352a0bb6777389fecf305a51a9786684d2322d5b76a44e238c8e8ef0da3e69b216ebf48baf2cafac85db389ede7684d668c7605bd682e86acc4672b8aa3b0671527befcbaa36e8b61817a292d9c87235e2d098e3aad28d258d6d20bb7f8c19afd9ac22da6c6f71bfe5778a481377db0f)
(pk 8 23 0x4dc5a9b8bab626d716ffd9a2dc346a7cd7c216c4d362db5dddcecf6bb752a8d1916ebf4326dac79f70fc0d61df13fd632cdaf1fed217cbc2d5c6a0975489b7e615b535191bb7f6ed7b2148a6b5efb7e448deb6d75195fc31f9bfaf3c95e139f335360372c3f519adff43190b8df936b4961aad54d1ad751a5effb349b2d879dd36d769224ba6b5a89b7f05d4565e22d96ac945ac896bef917c1488ffda112b7babd88916f7ebf3acae5b1bf979a8b79ecd3dda4a52f5aa2ad2a6b4fcab3af099a1ec5b0bb5cc20baf42de7eac0bece2626db39756affb350de2b2615b0b6275f8b613dd08b5e75bf54aff28b6893dc2e26c9f2d130cd6d85aa0c65e44efe5c42910d64a5589ad5937ffb476f8ccfe0bb672583))))))
(br 99
(pk 9 30 0x95de436757163d9d67bd9c3f8d89bcd1d67d9aafbbc2e10da6d6bbc06a8a35176ebaa5e872790fab129bc5b0c3b13ed1144f25b2c2784dfcc2b6f1236bf43ced5e97abec27e86afce221f4e68c9a56dc643ed34bb7c45b6cf4c5276928671b212f597e13c1c3f378cdd2e30bf3ccf3b6689e0734f5908bb38ce6085ebdb35674b266ce37a1ddae31913e340fc9e0ddc68a751343a2d4c6cfa5c5da2fc13cd7fce39232aff5c6cf7b3fbb524b66ce4aee2dfa7acbbcc9b3c4527998b70f2c89e259c54b2c96fa99627ece6ce0e4a7f57ebd271c4ed09d93b04ebf296e360d5b0e227b39f227bf8a35f8ff26190f2f709f2cfcd0bdd9dd75fbf11b4fa3e69ed70cf7a5e26190b8edfec292d5a19dee24d95e7e04ccf68b31fe31df3c30abf76c6ddf349f6187007432260b8cefe09be41c713af693e264b3747eb2088982e27d4be4ee87f557ef13fa508da6c17136fc67718bf04f0bfe6fe8d1ad59fd0e86b2a20bf0ba3ee08cee3ea75a0abe326ffc4d53f897da57cbc9fee0ca5ed77fc128b279fc0bb4f51ad6ced19afc8632d5035ba7dde5baf84faf2bfa6c22db895f9a89)
(br 95
(pk 9 31 0x36711b78a4b8ddc671df09273d6c9b768575b38227d4eb979c1c49d4fcea7a5efdc09eceefaf32f9a5951bdac84553d1627513e547673f438de0fd4e104cd75ae270735e2afccf5b04cb6ee334a4fe48ebbdf19b3a36af6583d8a56a4b8d2acf1bc1bacf516dd7b476899f1dc29e0bb569459e33adb9d641fa9ea49bd8265b19ddea6f165a4bb5d4eecfeb332bcb62bcefaaa2d595c6a0748a340dba331376ba93c2d8d57b5c897ca45aa2bbb9ee9161578d5ba5b4bc672bb8e8af9367bd15619f470381ec9137efaa4f16cb3996ebd9c92d9c0d3b655e41fd7a965d05ec4d4cfc67f90277bef19a52259e1fadcbacf11655dca659cebe2cb4945a5eed09fc661cd2d85c13cae9b09b754d45d5da2f617612d43a4abec8b389fbdb3f8c960ed6f044e5b16c17d9dc63be7668970f0eaa69fd7428269f7776a5ecf25e89e084ff10cfc6492ce59afccf5b57bf99e2d819694713b9d9e3deacd469d5dc0684f6cee31ea9ee9661b1c17f950b7c13b85c13fa95fada99363f2dc205dc695bd99aafa2ac67229dde27171d7c3)
(br 71
(br 143
(pk 6 19 0x6ec38d6875bb71fa0f62f51acb38d7bf1c57406bd0dedfa2e9406ed3aa37865ebfeafc7edf975d8ddb74fb7cbdaf896c2af1ae9864e24a5547faffdcdf9efd4b64f)
(br 199
(pk 8 29 0xcbf564cd6957950deed1cea8a33b564fa51bc59dde6b3825457785ecbf943d9c27abcb50cc8260bc88864f15dbe2629c521c88b3a1f1a92292f665d5e7cd645778cc7cd9d0d64b425fb89e9f05d0fe3148ed0fe6bf25e4d827c79e13c5793cdf32e33ae7936879aed5ee43936871ad9d5fbf9bf77a35a38ca1e7c89efecf09fc7da0cf7c9fef4895dab68fbeffabf1676fc836cbb3c911be64ef5d8b3a541e8797a3b9796bda257f35fc9beb552d1f1790d2fcb27f8d256c2d37d6dd89e7f0ffb43f2d833ffbf1dc31af8ddc5b12a7c66cb3c8992316951176725619dae3956df9be06af66ce76eac52d94862ae48915fcaf6ce17a972f025965a875f8a4fe13e7c27c357eef43e3555)
(pk 9 28 0xe08a2eeeddaa58ff3ecb4bcd9ddb1a531db8898264b0b5af8c26f6719d5f76ad4fc4f1c6bc771ddacff0c5ec9096469ad96cfbf306d72bd3dbe8692f919c644d367b746b8cdf67d9769d9d46abd2495d65964ae35b21de28da98450c7e27ac9dd044f7e2df610d6c97a3f13d413b46cb39b3b2d3f2f017295eb7c43cbec8e30c59dbfaf08b875eb76796db39bc5b6cf0f2737c2ce9b768f06ecae9ecb7b6745969dd796ef614e58a5dc93326234d76741d0bd2aef37ff237ff2ed3271c7c4a171b3aaaefcf12b8374f14777a3ecf7cfa787cc6bbc6f2bd7906dda913044b6fce317dec25d9d0cb4c112c4a4f19d651f6595cb383571f04944b0bdf2b2cf57c91d95e7eafd2465b3aca3671dec6f0ffe51acf0fdf3bf2cabf7f02e7fed326ef9f29613cae7146d79c62f27fe4af9538d22ed43c7cdbf3c8d01d237826fce3b3cbccf7c936d9d3f0ff7)))
(pk 8 25 0x1dfdccb9f0cefe6096c661e4d4ba331778daea31932781f7e2be9887f5e9aed4af46dde27b7d6b2f0aeef162f63e2d49ff27ca96e377ad6343fece2aaee59cf73220ea2b2de64dc6b51defc27d79c46f448ed9f2d78ddecd6ce329780f079d65490459cd9c2e5b19dec139f75389361393cfd2f778ca1b124337b56b719b9c13ecefc1359320efd0e13c1d0dd7b4af3c8f39fc6067dd5e912977b1bc8a4f536fce0f1a559e170c8de4d89dd5c70f2d5d4e093cee326649b5373a2da62872ca1f7e7059fc697bf8bd1d494f33eefcf5042f6581c6f22b8cdfbbaf6b613af605c4feadf38a986f5b6684d554e3af44c9)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.result
