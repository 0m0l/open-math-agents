import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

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

private def cellTable : Nat := 0x400146000ce7a9e9800294003320010e799e53cef21e878e000890002e800399e077cf0bbd0007e3baee40024a00079000c83b2ec1da75cedbac789d58005f4002ece9ba5000b48005bc0038a00203000e839ae6400094e5b94739c980072c00308e3b8c721c539ee21d070ce8b8500058800319c06fe0006d0009c37ade400164ddb746f9b9382dc1d46de000e10009736ada4003460006300006800011b06be002126b9ad80000c0044cd5b5500015352d41ac69e001f4699a5362d240007a0001c689a1800109a067cd1b3c6c99d8006499c66e001a90003f332cc4001a0cbb2c66995366ca4002da001af000d6322c819263e00165000b831ac64002a4c5b1463989326c440012e001490002680009c00048c1b050010a302c040042200013000072fabe40041cbdaf45f9792febc1845de000745d97580013c000ccb9ae45d17130ab81865be0015d0003d8005ac00378b5ad45b1692dab416e59e000cb000758006716458cb2ac500085800194000aa00133001048000215c56e001fa569592baac4003b0abaac579552beaa4001c60005e549512a6a816053cb0a9c5994d30ea61b652e00147000b3292a440027a001b70002c28aa24000dca1a8451941800569404fca3a7d0004e8004f93c4ee0011b000ab2729c13a4dc9ea6d00056800231344ce0008b000388007a4000660002c4b92d25e964003b495a544c1292629440015093a4c4c9258003a4002fc91a450007b80026c0011c8fa3c4811d2428e12446c9aa350009a8005011845e000de4591580036c0010e001bb000ee8001491043e001d44390d2228640010885a14449092268411441e000f10004a20a824001de000fa40901206804002f6001cd000eb1fa7e4003807d9f43f8f9800350f83dc7f9ec418f52327a14a3ce0009f000ac1e278400306001fd000181da76400090759d5000d91d27440034c739cc3b8e51de724002ea0015e388e11c6704003020006a378dd8007e4000706d9b5000da1b26c40000e0021b0005f800040d434c6a9a4358d180088c004086799c340cd800064000020022900112192640ca31c6598c330c580085c0041600014308c1186600c42fe001e02f8bd800140bc2ec6b975000491725c0dc2de000c82d8b58002dc003160019a2c8b1166580b42bc6f95d000508005e0ac2ae000e42a8a980067c003185394d0005514a5240032e00090288a1146500a827e001df0002313a4e4003ee000230000f8008189825c4c92c268958007c09424c4d925000ca122484001704791d0006211a46400286000f8228898003c88821e00083000d510a42400102001ef0001b102404000b43f8fd000df0fa3e0821ec418f4218791163c09e1dc568ed000538002e8741ce0014a1c8718003340008a001b81b86d8006906c1ae0018e1a8690de3407019e001c30001a8000f86418e000210000d0c2304004002f8bd000f60ba2e06216c328b5000d80b22c40022c2b8ad000d08004405414e00154148510aa284001da000d21384d09e2606612e001cf00039092244000d2001ff000f908a224003c8218850002b082200460fc2387d0004c07a1e4002c41d8750006b800184003c60002f0010606a1a0360ce001e60c83106e184000ec1785c0e02d8003082c0ac1c855000578002d02809e0014d00098800724003a411845000e3042104000fa001eb0001403a0e40008200017001108008601805e0000b0011602a0a01604c0c825001158008701003c0881d0001d01a0601a02c0d8140780903e0402401c1280c098050520204a00c3a8043c801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40010800300000000000000000000000000000000, 0x20000002069521c04000100800000000000000000000000) ∧
    ClosedState 279 (0x60010080300000000000000000000000000000000, 0x2069d21c04000000000000000000000000000000) ∧
    ClosedState 279 (0x20040010080300000000000000000000000000000000, 0x22069d21c04000000000000000000000000000000) :=
⟨(br 194
(br 77
(br 118
(br 163
(br 151
(pk 7 23 0x5a06295e97aea4cbbdae3e869ee0d6ad3617638a4ba9e2d66a75e107c3ba9a22aba6dcf5ec4d55bf1013d78f49d2cb0327ae6068c8856f05c8550d046621c753030aa7ecb02f76f59566add2c308badcc9e75b0fbd044b57b0df41073a5960682296d9c56b902f5e77d5f570f505fec35b8f711f52fbe5decab279d23a45faf5a75b58be02a6b5d8672b1)
(br 141
(pk 9 27 0x1bc23bd026f474bdaf7d0eca8752c63de1d055debaa6219379d89766e2bae9bdde194ab5d0a17ebc5c42baabf3515abce56267493295291ce0d85410c83ccc8ac76ef57846d7fce7881ed78a44b9c96cdc239a6261f36dffc553b860a5fe3a19216e9bd4e120f0b8edcd5709e20fa91e730acce2093393a00473b7cd611170320bbc9ebdfd24efc664f0f04fc85da4f845a39f7bf5da47c57a674f1571ce66a2b01df9fb84c76200efd221ac8c670ac9f265ff54121e2f9cfe410edf0ba549445982afb88d3c4f125f7a83dda11627de44c6ac7ff0479d8423fa49b3d5b90e9cd6ee7f7778bb6861515c0b2d031aa293421e9cc515e2110675865f251cff9c44ffd75be4fdc2398ed98efe7939144cef53895473ef21395fa241db983eefb7821f7090375b0ac325e77e9198ed775bfc8a231d199103bfcb)
(br 166
(pk 7 19 0x3def11540fa799c9c239a11824fbee3e8fcd4561d7783f4c881fe5af44f23fd32f1c8f997a8bbe7125928de46fd5e83f09bda093a748ad6846534c919ca66c23eb13a4d576f470142fabaa5b9d5ed1d8300d33fe4cce3dc3780bdb45674bda75036f5fe1dfea9d467a830cef41a9917c7a353a5ada2aa7a40dcecab27baa6a5a2353a5b9)
(br 160
(pk 7 21 0xa3db3a0fba2931da8533f0a8acba7392f7a44223a15158a48a4b9989254bf3a21932134c5fdd0a9329fbaac21275078f5fe11488658990a0d2ddfed13baea8864c8571c2f5eef085bdd7073ea9b759615159969e3a8307bfc99148eb3777e18e7cb5a0fdd56f53996753b)
(br 191
(pk 7 21 0x8c1a73396a71dbdd8e1da7e65f383d9bb0ce8475751c9900c8e9829bd51d842e3b63ffb565f32fbcff3bc577daf0b4eadc5accd5b2c6392c9c4a444b4c07fa5aef01d3b2c2e3365bddb6e3a0f176ebe72991fa81575eabbe446a75f32c772acef74b92f5de663b2dd57068e9cb50fa52ff45)
(pk 9 35 0x95d62b6190a6af90cb911d78f444c9e0159b807049cbd4466a935ff7bda57a5c6adc8b846ea396135759c69d355773954663f6b989fa0fc5bafc9c3b2281626ff0b954f5720fefc47960bb2d14de3139c52425b87e12149132dc473d66f3b412762e6db1d991fae4b711331550b5ebc4f93126fd1fb0ce5ab51802e138b1ce67acebbf07bcf5104a4c441f897d5ab15c4bf5b95f32ca20fc22e7fc17311441f7fa557ae78bd4135797de67161bac669668c70d1cf8e44e87d5f9cb130f72c225ff77f83ec3149c474dea383c948c39af6bbe5572dcaf12231d2b089ee3f7e9c586c2a384b1c42b719cd1d6a252bc4a2dd0840d30cc4fae5cfea1f43407353d71cdb6898ae521dbcdd247f371fe4642d71d98b2e68e41e3bf68e4c4d4edd0a852b72d264128a0cf5610ecbf25f5031d6cc48bf1fe583222749a3af37b8ac24948ee91502a3d3))))))
(br 165
(br 83
(pk 7 18 0x3d11eb125df74d97d841294a64fef04b5833ce7e9fe3d3ae7da4ef12a7a58814ae7d5846ee17e0547e312a123edb00e33129b04c123e9485c6267560f4eebe0f494be442346b40f59bf146abd8526a3bfd3e4c97d463f)
(br 139
(pk 7 23 0x1a5e9829f7b8a4b45e97777c971d57ae8ec841e579b6cc766a59cb4853d07ac07f5eac317741610ecae9ff78775f3511a9a7c764cba3589edd191f57dde09f5eee3a58f545f9f041f0c5a42c2552783c0dde7467ffce7598f7e75c10dbb1eef83ff412820ccf9d6be42fd618ebb4ef31a7)
(pk 9 31 0x31ddc745a25b2d6f8260cebf7586575465d30d5de3aa98eee4a4f918450f38bea3258131ff4499130f0cdde8e331df1f087f2a064c466cb4b6381855d0ce6ff07e08bb0a6d267705c663f05d010f53d0b5dd32202237a2aaecab0c4daae99c2ad7a717582af1c4cf3f03407659969674177e8c2b72d3f069dc3ae6ba5dc305c7a658fce2230eb0c133116d3babc1f38dfb8c1719bb9582ecb0f2bbafcf8a2663d7a7e57868ec1e82bf7b986cd78b9c21cb221f9ccaa119511f7a79f892a6c4527610789f5d1579c845c5de73a4d9da041e0f6093682c30798a047789a783d4af7890552b0fcba1304cc9573107af0a3ae7c1847fe61f188f8ab3371e3a79de9841df89cd8697a9ce7c708d788cbd62578bb1305598864cd2c063c41963ff8cd373be6d4083383cba499d626190b92e8c3d7e8968e33550953610fe57d4c70ef2a28917ea98ed04941ec213ab)))
(br 151
(pk 8 28 0x17f75c61371dcebf425af951ce25222c78adeacb50d88c6f4eabad0101af8a1b8d74bf5e3ed1b5c69519182e23c31348e5e6b9ae23af63d7ea383c0fc177932931e89912d753610738bbca4fa5f6183546b3b5c46828d6f105bd86e608dc6978ba68a40cefa4b25f8693615d779ccdf2a378e65eb6dc450a4cd6f50a8ca8c5be6c302cd23026567ba513ce746b564c8a2678af4c4e6fc480bda97b6c461ebf50e589f84afc30684f5a36bf68e73f189e06d2738a8835fa691f2fe2af26e2118835bfbe4052673d1c429e1d2c78c74bad46224b5fd9c3d39e5485f2fc738e99d)
(br 169
(br 53
(pk 7 22 0x10a9e18e83fcb7b874ac1fa11435a07d96d50678c9703ec4be4fbea6c738103f7d2929d7a7856f6a08e87e296f13d272284be44626d3df43b9b9ac4fbf0fdab7a8add62ec0b2df9c42d26aff)
(pk 9 27 0x3ffd6d6d93722dec371b0a1949c8087ac751be4234c74aa37897530faf494bb5ee712f2a4b71954af23129d55c9538b6ddf8a6ca58e6220d351a03342426f387ea19c60ccf8ea87e08d0c1fba129f9d15409f5b99c78ea7334aa04eaa04a4eb25ebe997cc5369e6bb0d8ed20a184afc18250a548a39d2d6bdc20e6652a623e4b290d27e1f04cbecdc5f1e8131f1f88fd7cf97e5f255be6937be5eaf73d449690918295fdd7c9687ad5a9d4ce7121fabc878df43a2d311887d1af52fb1c44858209b56ff33044ea1090339982bfade1187e5103e1fe3c3a62fc4854db1e5f04dab202a3536399df927118689e5188a684a7e42469bf91bc7654424f8116e2869e40b1ef531efc74a11e8e995025d24bccce7b6825d2de11f4f5edb7f746dc7e0b9927109181b1e8d5e8f79afc536e6f526df935284f735b369f410c96e1f99b9daf1257ab56bf469d07ff26f12c9e4d42eae38db9a5d8a1855baa6f8ce07e9ebe12cd6631120ed8eb3b5685d54690a31127322154051cd2aa18bb0d09737fc6f45e7cb))
(br 81
(pk 5 16 0xe75193c6f229787ac2855aecb66e4d730ca4e71d339d145a3f)
(br 173
(pk 7 27 0x6da0a7a9c1f176bf03148e92ca71f92998764e99082a448a6143f9a6b08f39aede0fc07c65f412509f52d0a42029e74443a27cdae8f41480aef6f01a28c29e45123793cede3268fc754487f4c7d2ded2fa0fc199f731fa736ac958ebf61117897341af5518973f37ae8320d1f9d331ce9935ca1245cb)
(br 183
(pk 6 32 0x6591aba46e59d332f9ca6b145f2221d95290fd85f26b3a9ca2197d3e4cbbcb49a464a123a0f53a0546fd42f7b54746b7880a597514bad265e187aaf)
(pk 9 27 0x1f89a5f49eaba54de7487a4b39cf74f87319ba4c9760a36f43f1564fc24a8882d54fc324c975bd5e37911b7272a0cb8dd203690188cfa3405e3f808bdcdda90ca543d85e2f79cae71a7e1f03d4f4aadcc22ec173252548974053487a2bd3097f487a5b83dfc434af53379a5d64c96eba6b8631d1a5b8301d450ae91e70fc244f2888c27fe28d8277c7a27d316e1a25846df86738e9730fc95f8dfe5827b266f0ab2a92dd61848343d47018e97ce0df5055e0f51d54ba07cea92aea94be8fac308e09d0a1a5b2c64e36a0f061e2036b0fc2967349f119d2eb71854320596e93769b626dee73c988482b72cd55dcd24f8c5a3f73236b1e2b079da0fd8eccc4c48ab476f12707891cd51c9e13f21bdde42af0fc3d25f2d7588c1ea393d54f9c4c12cdf896e1a2589910e5cd6baab2575be4cbf71f7bd053e3ee39f889ede5378353f9673e5a338a66d3e06f57e24a0dbaeb0792704e89eed2f8be567cb50ad99d65a9faf39d5e5f2dcdef941121f53ede66951f91135969f6f00aab8355e76a4cd68a07c74faaf3337a0bdc23124a6b25b4b1))))))))
(br 126
(br 135
(pk 9 34 0x1f4278be58ec66e4dbd131ae95e9e1e927bf4d60e76a3e15175e2122ecd6c7613cbf44f7da048934474473912dcd63b0cb189e22fdf911fb865a86658f425f62ec2637faed184f727d8bb453f2db083cf29f5195863ee63c483d858e9f539e5464fe5e78d4ad0ba5eeb3df3c173b6882f46809a2cb08bcb0a5e557cb1c24ce349a5a232a3ec898adf65bf51f31a510173811ba82c5fafffb2da5e8d0c8ec1f65b531d466db36bb9c2ad1096a5fa791884c1e2b63cd6eb53928cb5a4a7632d69299e79ee2517220ba7c1e24a46221f10a11234fdd3ec23936a08eea7dd6c20f539e5964a3b6327c443433cb35ff157178d23446f75b6f18fce726aeb7f8171dbbf9646e7be4d6722536f2f444ad44b74f97fe385b358ef97d49b3076b7098eaafd32d84aacf18fcfb9b64aaf319d54ef919b121585d6ba9e0f3c974e4fa6f225b87026554388c9ebc4d6baf9e3)
(br 125
(pk 8 31 0x2bc7d823bdf9b74642a6c01f568f97ffec2fd5a126973ae98c1e7d9c84bfd34ee4f389112f279f424e25a1f468cd883d4eff08b966e2649e5fd184b9fec17315b8aa4f0d060933eb16826c7a34e262eb4bcaa8faf16111739bce7ba6377dfefd2b3dc22c4e2db7a8add64bb5c17baa74bc9e637fbc8d2fd03f34eed77ca054e0f51bfce5deaf6ad8456095bc67d9556c5b7e7d27b36ad8f04d2f53bac2a6947dce5f82ece69c4c6f957b09c61e7918aabf4b61222941a536eabcd62ec30a8e65ef95392726c0afc0d882eafa377c791208deff97a1e66c25e294b6d45a279b6ee73f6bac2633583dc6e77c9a9e68e217a8d36c30f463f677146aa791705dcbad6b9cd4829ea71abf42526797549bb9c9ef73b91cb)
(br 120
(pk 7 24 0x455b37b9d4e16a28b8c42e9463baef1d897fa1ce4129ebf27ddc77a301eb46ada4c69fbf613caee8bd4396da255a0546c7826f32b4d1c8cf85e27f38c44b4485ee5a40d7d35e696ea75183115fa73adeb0264ac727a698dead15e2cfcb)
(br 165
(pk 9 29 0x73e0e2b51d4e8713fe41ecf05c454ecf4fe3bf54609b37095601c1e9f05cc1d9885cb07a5899736db3e5970474d9efc09bbcae63f58efaf0898b90a0f1159ccf497ee36dddfa0f67bfe8e51e9d69d61ababdfb9d8f668f83c629e31f949c2abad23bc88ace2a734b3d46c60c4fa3b25a4ecdf2c35aaf044d2b7bc0b1d3a24283c5b4e33a3a6d75a1bf49e9460ef949c1e0faaeb54ea351c2ad0dac660cd466445d8651a36b377ea7c3c45125c07c8f3e783d19e9c5df6993be469c4d363b41667e38d2efad3dd54fb0d7ed2f0cf7e585ad222039ee9e11d11dffba319878d418900df6ff49826ef57b07658545d8add6876396b31f7ee773891ea307dfacf5fb2c8b51343a39eeba223320c8f2655e23fbc82b462cb4abbba863fd9692e4f66cb51c7a738893d77b0731d6a4e7b879277be7b517f9544bf58269c2ad224f3c1eeb158ae4f6a67cef1745d05474bda2ff60ebdd0c667ada23c24ec2bd78ac2a5a2bd9a0d3955fa8fa5f5)
(pk 8 30 0x19e1b6c4fa3b67b1b566b03e3fde67a01cb6678bbe4cc1cacf5add64f26dc03f32098cde5341ef923f84aaa735ddafa58e2233d101aee22e73cb582f5730a5613cc1f992fc1366ee4fe004abba467df4d779ca2b11f71148d67fe05e3e24615acef475e28ebc331327615df079ccd1c677e9a55cf3890477b667bf57ef76a4e2b39896fad6860e7dbba3e135edb2f69d6bf4c6bc4aa1531e2b319d2c702dfaa747d855f83dce553ba1d3547cf389a528441e83b7bf57ef3ccfdb6a7d96ffba7c96e9fe337751c0ad9b1ebd1f7fa4da88ae4f11fb11ede871de69c4bf3bbdda4c2e8aefa8e7222d3cef46a76a36b92e28a07ed2fcb03)))))
(br 146
(br 120
(pk 8 29 0x779c1eff0eb907cb6731d8325c06030f40b54079e03457c8a70359eaec46556b75826bbae117aed6baa3790f31635e891646a37c82669368b48bde25ea706eb019e504efd6adde09e38117a2b11185ce631a2ebc0f40b9114ec0674eb01d39e4da0fae9d7ae314bbd45aaec63098905385f9c6d05c48d542d71d96c1851cf6b3941377b9e94f4715b2c34a6f588e0ecd578ec8bc73967b59e41903122b77b50ace67069e0311dae09bfd5e3b2da8ce4aabacf345aeb413bbdab1168e4f658aefc778ae733b81aeb5ce525cd7619d9df26613a23ec77fd64cd32fcd41d8b398edfe72bd0c85c5b4522dce252a1dd10667f78768d471d699dc24f9e2554d715f174cd73b688da6bb13b8ac36a151d969f8f)
(br 116
(pk 9 24 0xaa29a69e63e0a98dd55187cccbdb4e653f5156fc18d59eb5d0e3c8fcb5ded44874f4eeb9d2853f0681f2fcea1dea3b29c7f1f3437216a1ef16ea2730ccaab094ff5caad69c9d27377da8b5411eba3c1deb8a8858cd136a7129e988e0939b512796c1b7c1def1e4853d33097cb080d3c3a321523c13027bda88f7d0ea9c47f7a3ec282099aa8d477c9e4df0e778fcbfa78f03fd70d55a2d16f39d0ec75cc854c23d74db8a0e173a620d4785e3b3987e932acbc623b864bdae63020473ad74dbcd986136e0c74ad3b4e1d988b4ef7820a6dc46a1a9bbdeacf3ae412e0f11fb5d6b9949d78afd1f61a6dc5b97bbce4f20e9ca6ddde8c2ff5c551689ad2fdaa7d5384c550ec43ce745d8da3b9f5e4d4de1bf5d9afca74745887440f4a1a9932b4de3f16e78175a49c683d3aef3945d1bb4ff31f3c425131f9c9e9f4ef72f5613b4a777a5e624ab91d07baeb497c98d1cf3961484da6a10e888bc51176401395fe289e38316b084c72171d39aa8cf5b4c3b2ef39bc977798bd54e07361c554a904da8b13b639983b0a761704d4e152145)
(br 117
(pk 5 16 0x2d616d93e1d86ba2b5fb9169dd5ed7623bbcbe4876f29ad8df8e1d9bd145b23)
(br 123
(pk 8 36 0xc30274cb15d25d849e238c75d4e0f0996bb142731b4faeb06be90cb3d46c70907a7739da5c8114f57fb63123455e4419af687b273b4bda7499373891b9c717211fa8f3d66d9ae8c79288647311fbf06b0c8c329e7e9e586620d390cbadab0836782623e6b08cf29b3a6fcfa0c8fd38f39e6b95ce209bad0822bf42f97b9c45ea36a2eb678278e0f4483d4d0f3a67f7934ee22d70cbbcd27307b1d98d67361d7803e70923a217e4612ba74b5160e73619d40bd41377abe98e6b645)
(br 114
(pk 8 24 0x3fd9ee46f1058e32d2ccc7a30799ef2f910ed26f0ef3a5ef92209fd0e508a77273191887d75ffa23982ad553a0aecd0ea683e23aed799e137acf3d4605a4c3b35046f27a0d43a8d1f6334be5fa01c13d64443fe6887825e4738e71ef1bdf20f39e681e714211ba03efb09e4b6ff33230e73c063aff02d749740b492cb63b688466d339c9ba26f11a8c22723d3b699f559cf788e7adfeba67d321df131f6f8874691615741ea6cc8ffe8dba78eef848fc7ca54badeaf22195be79212b)
(br 90
(pk 7 23 0xef5c5731779f4af12ba77359995ac1ca7aadfe932d8ae09f51dc1f31d71cc545bcf0462bb3bb5a9d683f0aeb31ddeaefbe92d8ec459ed115c66d633730fd1f63cd08f99c7f9ca041e9325d9aab15dfa8d7df16df8ae1f849c575aa096315873efb5c46bf47ce38f14e1515b3eb1d)
(pk 9 36 0x538a6e76c8a9a1f83ebf6a2872f75c9712f24dc9d75e825312498fda9669a6b0e61fede78b98dae4f25cae4ce94fcf22e73d7e9549961bbe0f3a9af5e22697fbbcdba741319ad2f4d2329d04134d090f68c0beb93da953639d41ee72590a454fc735e4ba8cc6ee2f56dbc20b9439dd34972283e6fdb7d3ac6d93cebbf11d045c3f31a9dde53b9439f69b9cd622e3a69be3e0c05decda41a4b57b5c4f2b49bf43f36e694330b798d1f3b1a42e664997e83c1a0f92e6f2fcec6d95b99358dfe208bc7c3b45105cd4eb677aff5d5ea7a275b441f9c8e5a5269ad76193f6cee6f119c4c6c409a373afce819a725f04c33b438e63e61be9861f3792f9a301d705d2cb64b8e43417392301a2e727d37bb91a7d3bb09bc1f4d62311da3c4db9112dc737a9a77679d23e47a9c7305ed49c171242a7e4d5ba64151b5cee8a5fa1ce67d2583e6f1d92e625b06b5c748aa6c7e883)))))))
(br 154
(pk 9 30 0x5d0949a7eb39ca75379ac175acc49fbb151d468d17e824166a37d81fea8338b2c0683d66be19f6cc9047f745d1a7506641a09bc35472a96a69d2692596ec4d68b7f91804d2def050e8d06b454711d867507d4dfecb08d9a658e09bef04de755f9092c3f459a50ea3b1ef3bd2e13305b6fa0f4c609bd1ad58a89f4039b16c20f69968ad8646d14fc5b89188fc08df91a1063048c3c8de718a0b9d0bc1aef11d2f03f868d6884b485a96cb35a0e3a8e7482eb55dfe5ba2df66925dae1f916fb68a8e666f3a59e9a4b624ca5e875eb1d6c31828a199324b22da5ded14ab3c32a3b1345d462de4543a983e7d4781cbf6258ebf51d464f37f7a6a4dd53ebfcd24b10dd0ee591e762291e3128cebbdf2934bc76d118a2a1dfe1767b58ef4572a8ea677e39d2cb5de3)
(br 114
(br 166
(pk 8 27 0xb7e4dde690479100acfd0ca183e7306d720d5d689bf1257d8e86d22c76907a3b7a31ceaf5a3fa7dfb9f796065cdbc1db79cec7fd9a7bc3aeaa34e6a77ca5e5b0bd312302cd1a46b5beef9339c5ab8b6d846fc3aa196e03170182cf7f97fa8ec2254bd16cb24e1d156583dce0c71cdb9eee6fb7fcd3dd99da3eff43a69379161123fc88d59af92dc1d978b943409d4ed7d8969c69125b61a64633d78cd13d2211fd975c9df167bbc8cf13a24dc7a310134c3c3c3b7855a179d4e6a72587a196265b10fa22e2351c220be8d306894ec17ff078d1a78e347dd0ee4a687fd33d4e119d1891fb18bb4679d9cd194dfa6891123f)
(br 141
(pk 8 23 0x39f59da7afc6f487cb2d9efb66f2592e09176183e77b1035d08742797b49675619bc6d66e620f8bb54875d38819497e22ef7d9d031257f6d4864f2369aafd759ac94cc7495eef731b7dce272bfc3f7ac8a050eb7cb672864c72cae2677b83c8e7e8effb22bf02c77b966797f8772d46f9231ac5f9103737c9988e23e477e9025775bbccc97578e919c50f343a4d035f9f891cea4b90aa361998da46731cdc874bdd8b0dfa7339ef3dce75e1d1968c59f20e6ebe7bd06094a93212f149f2c430e07b880d6ccb39ef8755ec30cbbe72cdc99ce2ef8ba7)
(br 156
(pk 7 17 0xa63dfbcd5913af7a985721b90480a11cd005a751d781a1c5204b48ef13f636a2d342ec72430ab77c8c23bf51c953ec875e77f18e5c6a3c39de8b43d3b129caf728723863de8b5ea9c06e623be946b782bb981f3912c314afc19876a4fb23b8c21d33b)
(br 70
(pk 5 13 0x38dfea714bec2def4c42e4607dc83019cf592bbd5e1f847cf)
(br 186
(pk 8 31 0x7336d7896eef9c9c4181488a106a61f8b7c7ecc1a72159ce138e8151c1ec7b98bc59d7885c4ae23e3f3dceb7329b4dbe6377d8f3579e09af3886b69ed064d036a81f9095c955ea6441299c731cc523b7d83eaf6615cace20626f3b49ee858f11374e861581ba83f29a4dcc42eb6633128b77c731583f9e710aeaf15b44d9bb91a22e3b66ea669094ce1387377cae4d8f99e95db513545671267230464ad44c444e6332edaaacae1d6a9c4e499c1fcb2683ccca54d0e8d6196c766ab3706b36e4013a9c832515abda8b1ceda638fd9e712676591c4d45d5669e332ddf1583d9ec788985758ad9856e4e2a6231cc522377d9ebc4e2cdc1f3908f1f0603e3bf)
(pk 8 28 0x44e87e85860fbbdf2a69aef1d81b0a71519e58601d39d092575be5f634477bc8824e622c7a796295babccb720741b1e4297c66db492a26c7c1e0fabcd57180fbe11154b29d33809f2efc94567118f7849181a38dcc747609c3b4f2d163943e0ec89d4e6eaaf49711b0d6737f78978e438fc81531d733bbe0fa707ee4d2af1e87425d3f196c761d126f6d9993aa5e45949c87e1dc743877bd5e471162284e7dc65a13fc18471693679a54d0e4392bdce52afb0f47e11d78ef74b98464a8711238970a3edce1f9d85c4b3))))))
(br 98
(br 125
(pk 8 36 0x196cca26b4673e98c67fe7c49bb56479f675bee0d329e3cdbf53880fcd23df2133e5540316ddb15298fcf90fdb644db532b2108f82f2127f9f74d6c5fe59d0dbbf3e854f95358f661b77ece987e1e22242555384ca8a6b647a699704c783fd3f708e57ed20760fd905c8eb2a83f045cbf693bf0d3f6132d882f4e658f13131209fd4da781706bbd4ecebc36d8f0face0d3196c47759acee727d14a9c1f38a7625b6ac75d6ba777cbfce5855eef09e30d60c8f77b6dae2b0a9c56fa6d05fafb3b888487819cc43f0f11d2ad1c5fbe4f2ee5b2aa5e62c20f1d318df277e996443cf399830747a21bbc39eedacf96099085dbbabc576fb34bc487aceb044ddfeccb22e4ba9a7d692fdb6c7d3f7)
(br 139
(pk 7 22 0x3bcb7d7ee46b8f98c8aff678570668f19744825a2f77391c134ceb22bbd4d5447293e9c4137181b0bec1e77f3bacc4b63b4fc2568ef47d38fa3e9db8cb662e71f5dd9ea6557583e9623d775c6d88feeeb611d9c5de9f9ef754e1274db6390a5b5d3e84bdabc58f679ea8f388cf662a1e5ff31a3e557ec1)
(pk 9 25 0xec52097294565bd42942cf7296c176d9d0e9cbd6395dc1dca515adfe75825aebc8709ee5f7688fcf7064168afd2a06ff0932fadc9eec7bd4aa11cba6117e78cdb6591e82a7472ce12f9606d107c52a3ba5c5ae09117e85c63e5be52ccbcf3949e09a631d6cd26735b455e3bdaa23b0b8951cde8a20d1c96c78b684933bac2a1767a99ad5e4f68888fccb22a3dea32d178c224d532ec8a4793dea0c06092866f63a294d380d2bd02eeb4451209ba3bbe896778012eff83cdbbf410bb5f4c52760eca7e92051fe62b5eeba151d88a004279c40a1145505ab16d63c228ae4ec7a13e6983c0c49d62e4b35eebd4ee9b9e678e5a6b636d05748fdff8a2e776670c8da7dfbafc875a43fca004ab90af53f0abe4470315b56a7cf2559e2db7c44d75d26791e9b5d6da9c1e50c328014677c8189127db0670961be41304129fa1d2b4e288bba6143db11d2a7af59ad5766e09855dc71214f723ed0e842e776ba98b5cfb677df826f727a6e597e27fb9eeb70f5ea5fb91588ea729f3c9ab46f4d00a97b56ff4b36dac873122415d5792ea74d1596fd9de8204ede1dfda3c2224174d5f854c0a1d8931e19c5127d31fb3)))
(br 125
(br 166
(pk 8 30 0x13205c3e63b6720d3d4e8c4e9ef89a395b46d729abbf6946f5bc45fedbdb5a93a9f5d604d1e74fb9e423fbf1653759e516245bbbf8f026e22687ced30125e3d7b91e8b06849c9ebd6227116dcb0c4e9da2da22a672e72d8759b78b1e44be91afdd8f7f9ea1d6b63cb6ff3bb373c8b7cceb9ebd62a4bcbd0ab7d28d00ae906b376b8256e3a66c8529ad9c9d596baf6d23dcc31d718de8050f4fa0d0c496fc62d1a058c43e3cfe87aba74ba63f65fa6fa9f7fe26d3adc1eae8b917ce35d8cd9ce6945890c69e1d8b7dafdeaff3cf59747588e932150685c3d4f4c0a2265bbeda926e369f5ea76826fd090076dbc9acdb7aaafb9b6627e895a3cad92f7e84879eaa65abf7fa2c1ee44dc9efc44ccbd165b46bfcfa773904fd91f471f)
(pk 9 35 0x7b8a2953345a8c977ab8da90ab6dcc4802e6519cd2f685c9beea305d983462aa227b62cf968b1454666226f546b52e30a9df9c6d1e4cd6b79a9c79f4264d734e6fb63cbd3a1da33332d69f59bd386de58a5c735467d4f3be24cbff3bea77fb2d6faebd4e77d87a79468342e693b8e8dab7cb76dee12846f399e5ed7196fa1259adfe5d479df5ca7459993bbd487ac4f3999bfd4639d5ceeb74bd4c576625a47d963bad7f96e04d9647d5dcd7bed91fcdb91fbc4c63bf35ac7495d98d788e7a134db91e712ce63c6036a173dd710fb4e6cdb91e7d7196fa89b7eb35cf7576ff3e8a4cc5b4d6710074265de27bb54c6ebc7df8626d9aded7e275ee718b02c9b93c242efb017319abfdbe77f96e77c7df7f6c9bd19b6978da5b8a9f68f15dbdf5c47eff2c8fd3759139ca35fa7b93fccc5e9d34b9c293792ff7b6092127f597b4e47874efae3df6d1f04d4ec4ba9aff23f8c3c553aee834fa62664b45bfd4cb75b))
(br 120
(pk 7 27 0x17ac49e0f4690a3b6261eb084a5eeabfda4e639a28e62e53293e8961f01f4ee44b5b1cc8ab714dcc96729a4cef507c8b9663bacc5a1ace278b9c4fa29519c9d2ee398dea77aa5fd66195cfa4b1483ee513475a46d537fbd4976bdd1cc974bcd5313ba8dea8711ee4b3dd4d3e9322975)
(br 160
(pk 9 33 0x8a290ba6cebb63a516630a7ddf64f5f9cf586a309318bf7c0b91f2c33d23e7bfee9c8e9413b0e8ee839ee82751d65bec1ac3391d96ccce33feda91b534521779604eb41a999ceac34bddf4ce4b80054574bfd35bd0475468b53394be9c05ee8ec2224320d25d2f1d214ccea6ff25f97b682b738874ad5560f03d149720b190544d7e8b1d34e3a267a336f2c3c955376fdc76d427de3ccb710980b99bfd4c5b76d96d50274e22671f6d33c33d23cfc97eb22c6ab7bace54ed6d70ed9ed7149ad2f1d0ebb9c8cf00a9a452ecb70bc10a51667fe093689b0698ee845482113332238362c2e3b1984c9fa29d49707d96d7cdc4bddcb6339b5d25dedaa727efb0cfb8762d9ecbf50763bedaf7394aa8df623bfc028eb218e80143ac045c851a957fdd2ddd2f50ecd0570d9b934a409bee3696dfe72a7b7759b91c523b9f8b71d22b58decdc139d4b7160a52a21a6dbc742a36bd4459fa6945e31ea43b16cdd4c21adce69c72533a0f2d90a8d0bbadea151d91586951499613a8deebb2f25c3322e22773ee68864f128bc43a93fee9a4972d03454a41caed4ea6f7d78f8a69322b7948098da9395fea7689d5340fb7836f7a7655626ab8eae516ba77149aa8f)
(br 182
(pk 5 14 0x17ab69c1a5ffba1d1a9b0797a76a6a32dc243d41)
(pk 9 38 0xeaa5b1d0ec312c866d1a428cc5c9b7291e979dc11db2bbec748491dfecf348cd96b41244c632785ca713d7d348a457394794db15e8656fa59d228936eef6932c7086850aa362dfe84473dc744853a92df5a1d45d18610176d1477e4d1645e1855fecc394cda287621730da48aa3e67096cc745d9a55751914a7d4864d4a3c5ab711366e9ad67bb0c299b29d9b1fef9c1746ab3014b71d63ca79ce2750d1a4552d22a9a8c3a476cea2d667123deacbbf29d17d6348c45df54bcfba3689d5349ad51d34ed94a4c29a767bacb5fe1e049f4cd4ca43a6607998934ed85429c7bfd7449eda4e3a9f8550b3d961165f59d96ccb31c9ba305f2c499925bdc1334c11ee576fb665a6363da184d3a552d749ca44edaa0e148aed6226cdce2209d690f8519143a1422d6173beb5fe0bb30c259b1e4f28c89aa991a43e400ffbac7496dccce6e2a8aa99c3c0f9a1a677122c96478ea10e94c9d4e22db8474307f2c23fb946618445db1d9ec347273b692712eb08d072784fc8fa3dbef8463e33e7344745493e594e3b424a88d312df6170aa3e098ebcfee538c4e9d339b905c40cbecae0982a68fa7e09da4a78bf520dfb9)))))))))))
(br 59
(br 107
(br 126
(pk 7 28 0x3721fdf8e43cdec1d8534d72d7d83444eca36b1cb19ffde3a7d268a8fb0e791cd1c8a027214f956f9bcb6a3bbe4f4d71ad05cf23fcb09a9f394ec1a3a7f3aa9c7ecb51cf33f1347fee23381f2772c1ddf7ea6b09e5fed75d31d790e2d07fb88bd4f7cb39121d51a8e4543999d4c6d75d2b16bd56f9c413466671ffa8e43d387ed74a5f84b2dfed4f59b)
(br 146
(pk 9 31 0x28ce54733c6649dc8b68ce6f6eda3f0e0ff5d74e21dd301a2a2c8b213485cf2872dcfe9a0f1da99d018e4743a56e785c2d665ed33fbdeaff51d093f6c8a225fcd3b7733da733b73aa345c10e9362e2a8bbd4e9f9daf6eb83f5bcb0edaeab83e5ba5546ef3147843aea751916bc9acb3920b2d34ea8d5eef3f914543ce78342e951d51a8e2172fd7aa3e711c8322a2f8cc42e3b0f4fa9fa098d69c5ce5b3f514db697b55e36f2e3e4a9d279b6f2a323c1e8b0a88b8c4806ef3ff19141a66a69b0aa8e8709e671c43b4511414d8e99f35feba56047f788875f50a4c6d412de5855a9719c7ae693bcfaccefa3875fcbf4535e99b7461f419e1c4f66a390f46ff6ba98fccfaf108915e3c3a378ec38ec0f77de90f4695030680f52a3a6c0f5de75b61178bb3bcdb0e0d0eb4b904ad8e69b5)
(pk 9 26 0x23d343f168acef63f3dcb33f9a463bf39ffd74872df53c8b68e9a9b0a4225ae575368445a621f706d23ce59a69fe847e0ff5c74456bae9e78d282ebb96355d4e666e258cdced896e5349d54d967312f5c4d663f0754d7ad5755f6291db5c44e6669b5b896979d4d2470de767d3111366ed7450ec696be314f5ce5c66aa3c3a36e8d2c3ecdb36a51f0a51e1dfd896d61c9df1996db791f48f8b22a9d39faea9a4cce28b3aa6d4c8f8eb9916e41f91cedc891546e3ba6d8cff1215360fd8bda5339153525af33ad0714379a99c96a3fea3fa6bcc8a0d43e6dc398ff99c678f26d6df6710ece574e9468772916f52150e6b3c9116b4c106439dee67297b2d5e239b63f3bce83f7549697988766c10ef3aba84967f037bbfc733623a08db8f1c91e9466e71da31df0f4e1de31df7aba7292e6aa5e6f51ce6db07eef879507ee35b0ef630e0d2dc479d9c4733a23da574b69b1277a2c243f3f9a5ee6f318e6744334664e775fe095b71ea41225099b5fbddb6ba82cb1d3494e0dfe1d9a65f1a8d47fb0e9e444e4969b5)))
(br 117
(pk 9 28 0x379101e56db41438c4f572be3b919aede2fe1cec77a328d8c9f1be1d08bfe6b48708c885aeec44f7fb931a521d6c1ccfe549649dbc359e506a096e1e93ddc9fd1afc3ba511de69f0f5254ebb5724f5c72e6315b7f2492ca19e444de2599b12dd2f7faf7e4253bbfd2f2dca87e07ec5e6ef1b5fe79618c78dfa31776f7c8e53cd773cb045ceb4fe3b4518a5422de29490f4873b22852ee311d97d3ce7ee17c779f9bdae42ba2dcbc325c5f6239a7189fdee6f119114ef762b71be08cb3bb5d688c77f757de9fe0f3b128ecead75eb2c9ebafd61538bc57f8c1eff478b4fe4b96e5f1df98bd4a5238d55b6efafde65f3896e7f1d9d526e765be5144a3f1ddcfec07c3d93944c8afc9bb567dff8da7577c1e417749816fd3c91b0adb08b2cf2858611877b885fc3f6a23d0585f6456b9cdeee33bb2c4aaa6a9f3d4ec3f79d3)
(br 97
(br 125
(br 118
(pk 9 29 0x105bcbbd54d3d97cfe0d2d0f16bb9a7b26e416a5f27a4f2d3f835eec4c4f05878be63ecb4a84dc349301aeffb1e35769ccec3b1e25d4f52a17dec9eb91a9321b74db5db6e9a5d4f32d09acb5ee2b702defd98f9f01b76ce702adc4f979964db2d3d3e978e5a96e27dd07969d03b74f7261d72f94bc726fcb24e72ed6262782c4acb9a1dffe10e8ebf74a8d785e74527bfda33ace7ddd35ebef47b4dce473d53e8d5eed71ed6e93ae8165f159374a8f7ff2f25e727d948e96e7dedc72feee035fbe4e483eec792895a8773e7726f4c0f91f427f2081719d2f26e72f91591f7682a2b73be40b4f2ed32d1732c94cb063794c75ccb80c13a933b0732e05de4aaf3ff583ad67c0afa92be9691f6b0d7bf743b23f3681427cbd4840f1e30bda69a81aebe5d6be2b3e5ea49d29ac84565afd3b4bd2c4dc89)
(br 114
(pk 8 25 0x6a57a50d2f76e7b208ebdddcea933f162ff1ef9cbe5b80716e72fb902c393ba7bf23d9bcec315f5d3b90292a4d1f77dcef93cbfc840da4c21ebf536058edf21b6f45d8c5bc483a8b621d720a9d8d6e6bd17cad037e0f5de398ba339c814de979ecbd73cd9d502632a5f8c4e9bc954e3a9d927e6732d1f7c9ace2eb3e523c97bb89bfbc11bc529553ff9d575c98c57a298125e50f9a2f9de5f1592e94bda37c816eb32e68c4751f77c0d4695d800877a2f2bc744f1bd39ba754825f620285fe749c24699a76a4dee3af62fc08de4f452eff61f100e8fbbe2499d89abd261dfb93529377fa55024dbf3b902d3)
(pk 9 34 0x212e902c7d608feb1226bad74e7041985f29a94c263ee73cd8b781cb01b9019e7d6fe49b5b99c1fded77dd049907df20f73978b2dd693f538881f7626b3e9c9293d7c837e32d7d692a5bb5dacec26f16e752f214f7bd26fb777ce2bf2d3977309f737fe2500c8f77abdfe77eb7b928a96d30343b37becdb9bce236a4caad73cc0763c319af2691817f5ce1d937ff06f931ef961534a18ddf3cfac139ca7ee65260f99ca6ee73cd80fdc1e037f18f3efba04e55eff279fce2bf7583d7cd620e59d784513129a772ff5cbe81079ad68c7b2f5ddf5f9c4eff5a18f9d663057dde69390ae8e51ea623c49d7de73fabfdf20f8b17f4d4e6a954997fb0b9c3ac541c5b0757827d4eb479d7aef9779d6b4f56b32d094f99cbf5f079fe7c5a1377ebd4aa158f9bcebff4f8febe5d7dbf4de4dcaa2eb3a4e6b062dd283b4bd3e5b8e85dccbe4fe5b1f32df26f12939f22a55267359ffeb8f0ec59feee3ac19680e2ddee672f9ac94ff7e3fa2de437e5e10efdc8fa31dfee3abd9ad7a727338bfd3e42bf2b)))
(br 160
(pk 9 28 0x7cdaea0875dda9072cf7d77f86d8732fbe09663ec19accc8bc636593ccd0eff11dc477b3cf3edde7da1e70f63b12e767bfcac6273677ced0e0f9a4149cd22907dfa95408cfbe4fa61c894dfc875ae4f3fa999bac1f7e3bf9c862c23ff7d6ff07a28e4479dd18cde8cbfcb5519985ad16cb21f51ab01aa8aee96e9a078002152aabce4c4ef5f26f1c8e96e9a2eede6c8fa339daff51be5a80d146f391eee9ac2eaf0a8ac6fc4d34cc8a244089a6393b3fcaa8f8a71f49b510abd7ac9e907d8f07afc2be726dd6d769bf277c2ae77a8365c19277ca306939c5fea65b8e9cb0193d3bb5d0e714507be5ea7ab31ca157ad21c4bdac10ebd81ecc73899df5e6f35e6c75c3afcded71d3b32c5c66b48a7f9dd4c742b3b5ad1f3560ebf0302d8f16e5c905cf64bdcfc82e979db9da39f)
(br 165
(pk 8 26 0x65a0b30959f39372455d7c939d0633d5894be76493376b496bed264dcf8a7eef98c0b7ebe47485ac12c942fe19f6e4780d7d5e5278ed74ff0e659daaa6ae8c6687659f7899377c93d3e3a1dad3d68c42ab841ef0e5a8cf95f196a3069e7a9d9577f2f5ad9e3fa18f8ede49edce5547d9e637c9268cac3f9d2f879f6259524cee1e7d83cc69eb133b436c3afd96d4edd46c4d4e1ea6d2757b56e70abbccdf20f23c36a6dac59248f1da618f6e02d89a5ea7a2f29a797a5fa3b5a4edcf64baae579654fa058342ebd6625e73b7f90174630b4bec9ea6fd3131e96b6fc8768cede6d44c76f2706a179437e94d360b626874bd46664f0f4ec208f7b7626fc5fae77ca6c177b3300f961541c589)
(br 170
(pk 7 21 0x29e3e667715bbef50191494ba068ce0f420376a68859877fe7abba9c92f51e2a81e0d461073357855eaf715b59245b835a3a52604fb5e2a65a25457aafdc53c24f2937fa2cee1743a6d4deeba7b9aa56a26609478ac9b154091c42f71c40d75280391cd51c447a7e67)
(br 89
(pk 5 14 0x2bceebd414f93d247d3b068747d4eef4f91e84939b127937db52f4ab16cf33)
(br 175
(pk 8 24 0xeb73cd835dbe5936d544d0445ee676ac629b159aa5e00118af816f367760286490bf45e27bb40610bdd3727d64c92a33b9d9e49825f3b0872c9b659f4b7dccb5f418775a1799fd3575cce3577069a5ea239da069f16d3a097d8c7581a7c1f3eb3d088ef52fa0b58843506b013b72e2c8ba63b4d5240015eb814de2dfb74bc9ea68a64f6022dcf7f60153f5e8f7741ecbdf48e99b379d9367d25355385e4d936b7cb38145c02e1d8925f6bd379edf89a4c434eb1fdab2e7cfc62c482dc4af4ee8c06f6e31875f5b456d17a484bedef5461755)
(pk 8 40 0x128957c77e798f7b6111e3e3cec266978cc3d870fec73677bc987f528c4bee75a17f3d2f0ecb527c2fd6b8decd8987c7db522bb44b740cc03b53b2defa61d91feb928b121ca2d0a9fdae579d8955645333c93d6b96d67a1cde4b4bd5723cc567200a4d17dfd6096b2651f07dce1a9ad8cafdc21f7c4d9809e51627e4702bf13b7552a4b4bcdefa68c6b9fa7695467f45a6d745ff717033ed3687cb13618d7ced35a5463d69b7ba2c569f51a4f7a5e458b81895517ddccf3eaf534f287214c4c65553137048276cf24f584bdf4cccb45f17388bf749256a312a3c3bf33dcfac448beee8b04cf9072d7e07ea7a8cf127d59debde5515e27dc7d92937fa2dce067765a1)))))))
(br 87
(br 177
(pk 9 31 0x8d056ae92d98272c8f2a9dd360598df63ad6927f72aa6d9ebf9a7b8797e9e79bca9dcce11e5cf96e9306be4523a059f12abdcf2635faebec9647a6cee0f27ed9d68a1358d9e426f9f3e9d4e95d3b93d96a743f18f649b48cdbdf6059147f4d3c9f78c9a796308c7ecf0ee1caa2bdc6d2871762b5fbac1e1fa4c47ea38e1d3c76998abf60987cb24e6b416ace285efb43bd49e4b16e5b3d3ea73a3b5c6eebe3adfd9ebf02c46773cb2c7f67b2e6b53e4e57ed76d5a5442d2679a598ea6c69fb7b9dc7734a3e631d71b3caa797de1534f74f3533ca187eab98c74ee0d3927a6caafe3322879ee1ae6bf849c9699a4e46945b161dcf6ccd4b48d3054ef37da69d6d4f71f8df9665aa9969e7912a2a2c9a0696e248a8b264520fbcf8c0f3355d4ebe22c8f696599a7f5c6939e2d7e61bfbdce83)
(br 217
(pk 9 37 0x269fdc629032789b9b4abb9192d040b1ed6e4d836dba4ee330e9d9e74a7cd4e6bd45b2d46379fd36f73551afe69d21476a6c0f659d49a8c3f4dfb03388da47bff0002774530cc32597ce661cf8fe5d8e734e90a69228461aaa156f587898ee5515586292164e5b9059a8cf6063bbb589cbc123dcd25b8160f3a97bccd4c67f2351a2d26552284789bc8119cc270cd4e8f773259aa6c0ef698518fef4fe979ecf25eb9ad85b7377a6c52c306c3823124ebf9d7342366ff43e184685228237b08d9bcd25de7d09228687580a8dd50efd9f623e308ece4b8b77569c09d74853c84acea353cbc3f14955574aa096f0a4f83dfb4bcf89a401f2419abbc7a5a3a73dc69f19e8bc49270a177960592b36ff26d55899863aee037c9f2fe9e07c58768cbf3e8352b0e20afcd7ecd2e73345a8ef4a7a616b37184b2d4c924f73355191b9)
(br 207
(pk 8 28 0x3cafacf0fc5225490d57816532506de94e0926829bd60c6ffea26c1a6c34db98837b46214dfce768b4a955afee8f7988e23da9687f92be4a7623c1b7a3eaf609dd364b2a81e9d97627e593756617e4559555c53126197d44c47258bb23c92ee000555962989bd1ffe5ab3a47f49b56abb2ce92acdb0103713fb29986ef2f0a612fffbc36268b1199a5e9f41379e5a4691dafe619ee54aa61f192c234f4d9372f449374c60304694953bf11dbec9ea625ea63b133e0598d32417d9a81e5a8dc8eb779e59e9f3334896260d17a76927b2641ae6287f2fa557085626af7ba9a6d80aa9368cee8a7d26b97c739b12abb9c123f04be50491be4454dcaa4da5a8c5bcabccde695b)
(br 187
(pk 8 30 0x7d27b8aa4a69659d3bafc99face7d5d0923538a492cb3dcda7c8fc330ca88fecf118646851dda81387f6ff0ed192c16cd493a50ce50f5fe4b33c41a429a4ed037d8b68ef46911b0103cf95854d84b45e8a6197af78997b2f26e1c9a9b217c91ec8c87c4c1a7bbc93f4b3ada9f77a04c99388511bec3f07c48383589af64c793fae9f41f14969a5145fcf03c63231aa1349e48a9492678325a3117fcec7314a5496bd22b133db0aab9861a049dcd88ce76bba6c8c3b43ff8f8e5b31f52f5390a7f614f2235b)
(br 257
(br 173
(pk 8 26 0x2b669feb7d8cc37acae7c1abafbef9ac937e3fcd8f6848f614928a33871ad7ca68723cbfc60557d8c73fe2fe790e92660d2d267cc1df337fa68735b8c46e75f9cf59a4beff67b524e720d22a1c1649c250bc1a4b02dfe350e8a64932720d3b58f53d36797c33fd5cc52cc8a0c1e80deb352fb0cd29b7b4bde6235d790eb85ee3a67224d371a7f795fe71fd91e39d3a6cbecf439c7eaf74f1a44649d73ca17936e4cc8fa28d3fe874a2283ffba3)
(pk 8 41 0x7681a777d2301539083c55773d88d467479cb7fcd8528542f4588c3d5ada4a6acf2d4fd17f948f1cff11512fb2ad962edbcae029af3778aef9333ab5c132a301693949a23feca61acb4594dfc3a32dcfef794cc67ce39c08778c12e7fa4133607bc8cab4d86af5b53455153231da3f86a6c4612aaf61efee9d673ecbaf6538624a8cc050bdf4b3cd3f95f67b7c9aa2d4ecb3a9687e42bbe0996c345becf24586987f4999148507d5cfb03de66afb7792980a6a8dee9229686d583402954e9987e96259f6f789869c3539e5f27b45cbc5502df89327683c4697bf492d22d877f999fcee8b0ed18b4059d34928cddc5afe2953e1843069fd0e06caa2d0a2783df2fb3a54e0d4b00d809ddf2fa5aec9687a6e49b5b))
(pk 9 30 0x3ecd5a4b3b49e50cbd3a7906a9c3b3f5d13d80b9d1665d18eed40005467418c4f0d144f35458797a8526b56109cc3f51f3c4cf114a9d54d4c4d43169d07b9d57fb3308c73e5914aa73a3df95353eabae9db864287a0f4bccd898913ca19de1c5b914a1955ab1ec8ccf17d261bc8b71eaae22cea04db52a121a6642a0e143c81aaaeb319f446e78aaea64c84a1f0d0bc9759c5242a7ccd2682a73b5fc61dd31347816ff336864ba09065e07de8de541929e3a038b532f68cd0c750e74e58946b92465ed390e951a91b9c855e8f61efa5467f9f1809991ecb0f57d6d069dafd6267761a9a7d2dc90e3eebb01fdad8e63a1f89bea75907ec9a3da6aac4b3c92b46af27d9ef8cfb5f1277fc923daba3085f277e890f1d653737dae9f59e241f1483daec968a6a8a8cf2fd228ea51cc430d1cdfed513b5aec1e5a793f88f0d7e97b0bd465f233e911b30248bf7ce4d09870341eb547ace50e5b5d29a7cbe4a7442c2f7d83d45693b))))))
(br 112
(br 177
(pk 9 28 0x1f7df9e0fd0914ee8b348fe740f4d3ebbcf646093be692d36426aa2c8b3f1199c60513f222c4bc884cd3c47d7ceeb45f27beebc2f893ac7ef32e84c94edce876ce0ea1063c80d084999f51679ad25231544df7835fd0bdab12c39969e43a17b307e6f4a8b91412d2658cf1233a1191e9b22a099d5c458b26c8f3eeea2ebc7f3abbe8bebca3eb2d0bdce5b8de8f0ebb847368b4c83e3d9fc8c2a4cb9c19f67b1f8ff9e8b1fd2c06cb822b3cd1ed5be48a0967af8f68b1b5db9a5e6cc8b3df78cd3ce02b411a122a0a6673491ecf4a2596ebb5e1fcebbeb8ee11edbe468bc1badba6baa520903c8cf2af15a2cf90fdce791d31bf93cd74a4d2901b54059f2be6945b2fbc4a8a2aa58c611abd7d6852ee01e248c959e7922825fc0fb315c13be7935dfe6e0041209f337a2cf211dfaf48a6b779a92fc104a108da8cd3c42b46694af4b348a45aee9b81)
(br 217
(pk 9 39 0x1f4476b9191e3c86a4928164f49d4c8a55458e7758984bd9aa1e93386edd2682951dcfb73266f4c37dadd5725bbcc32fd7a678a4e2a200faec8c1e1260504f390816098b3f93d4c01c0f8b278164b0d1fdda06be22e9cc9977e1a492c47413a4053ec3d4d25a2d4dae8285fdb8ded227c9825851a48d6e7411e1aab00a69535fa6ece3c876097c855d2dcf64b979b611fdbe4ea79534bcf6257749779d26647949899f6463f3131180d330f5bc967b7d5b07e34a52fbbd869b8722ccc9e7f10fd8e66d30ac0a626252f3ea98cd68e5f91d348cfccc2af926cb519adf2827ca53326e2c7bfb3e80cfe667d7712d303e37a5e3f9a3b896fd35684accfe05a2d26a63c49a5d31bf81af88fbc98dcc8c9f88ca6ee5213c9b4c3d732597c9a6f332fa4e5b8fc7317c7e626b484074d8039549b1f02cf8afc569b25212301a3f7d10a4eee3b94c90ea9a8cf24f2d497c8b516a64fcb0ebb92c792901b48d2beed17)
(br 187
(pk 8 22 0xb873938870af902a958fbf2d27b68fa480d091846c35a7c66b9c4d237396c851da4d1f2d0f24e1a768ce1c1f9348c8f07aa8ac1576d96fd3ebe41e0d3e21535738ac8cd2cf5f134ee5b06a6c5261bd8ecfa0f12fc8769b35a312fa997264649f787ef226834d9ad9a6caa428a89d45c9b7d11cf50bc1778662e3f1ae769b47899334b3e5d60f5f0e874073d999d505dc0ce00eeeb44d90a2e11be9ec1ab6871dca5fccb034d97c42a54526908bb5e9d4e73b394ba173e2c67b22996cc77b3cf01b988a2321fb05da40f099e6e5c91ed89837e4233d905cd7ab63ebaa5130da76c4c8f7d8f57f319acd9338a4f665a282ff21db30e62eb66263f60520855824091cd11c8f4d93708f9c1e6926dfc9bf249660389)
(pk 9 24 0x1f19a108e2b9aa6d2a72b987699258777a8126cbc23801279f4120967fdafc174a49733e9aebc4d5fa8cec92429ee77c94dfcaa234a8fc11bfa09f5dc801408fb24a442823db9914d2553b9197cfc5cc4359da97ca98b8777a39d18437b5704f13bfc4ee5f51ba877175a07f74d27551f983bbd4c8e72a39af65e3dbe9a18c62e4f53af1abe48a9253264db0cfa4a292596fde1fcb6487eef5367bccf2494f07ec3092a9edaa2f359da93e998316df61fb50ed281a50d367f2dd6755df6824b76eee355f92a8c0b63d02e71a5e43d86bf9765e8b174ed6c65afad0cd297e0c9939bb82f671acbeef7abe91924f5db057db4aef2922f17ae65e94969aa2bace127d085551679534d925f65a692aa051ed96694591902af118922fcc7975af8b82f044b2dd854bd4cf2a31f9341a0150bca1af4c326ff639a787beb66e71e51546760b6f78f79898ec461fbed6c07))))
(br 114
(pk 8 27 0x7f7d9c67b5e9a5b682937f87e4defcbf5f7e8243f21526d58ee683d0484e4be368315c1a3dbb9f177ce2e77ebe45646cb1fd2a2c123b0fdc74c7f3b998492abe8c01e1dfa9a8de4730c66918f6f28b519d0eefe7371a8d4e1c7591bfccc760326918787fc3790fedb26e719acf21779d1fccd9ea31f846be3fc397e796925096f2fdced5a8d7a4d237f9c5b62b3317e3b7f424a3d893ac969c9)
(br 105
(pk 5 16 0xdf1f26dfd2b3ccd344ad28b1172c0bf5b3dfae3a6f338d96c4563fa117c8e4d499f)
(br 109
(pk 7 21 0x7ab9319e4aa9f7996925fa0311be63fd500e3fd67720a3d3c4f9b26d99fe9bab3d73c8a27ad3c9e71603799d7164791536d59fdfe797c91f9f3993022f230fcb52eddf88f871262533778359fb77efd2650e72737c8aaf2f524d693c17f31dcb09e9d6c3ba7f1d933354e5a8b63d0ef3e3)
(br 93
(pk 7 22 0xa37598cd7ba3a6bb143836acfaef7987f0f40b56eabad7c0b7a99f46a7e32fd08c5faeb278e87e01d36953f7c873dd018f5ab33c4be2e0bd1a1d4e4d3a9f8551dbf629b2293f2c03cb01f9a6c8aa38b)
(br 121
(pk 4 9 0x36d99fcabbe78d477e55659cc3b15)
(br 123
(pk 6 24 0x5d3cf562c5d53ef6e729d4527328d8cf37102d851766636b9d9e0c84d6697ebe41e2dcb)
(br 82
(br 103
(pk 8 24 0x9aa311f55118553536f88ef852680e1eddd98cd264c661e7c9243de684872503cce6c66be1f98dbc667b5b17dcfab06d3906c4c2e79f2e77b41eeb2a93c851f214de732dad3566f14854b71d989da1f969ed35e6754f9cddf07a4c92859e632b155a52da4c77ba4780d8bcd464907cf925aed531b0718fc856e20c1a3aba72ab944ddf7e9f262eecf33c3cd5c39da058ec7cf568cc31db793e34bd88f5c05a1d4726357f2118162aaad262b1ca9e6f08dd53e8138b1af8d5fc9f334963a9f378ac0b188a8edae7127d09ca4f793e6373e3)
(pk 9 37 0x237fa4e9a769dce69337bbe6b615a882605bd441bd4bcb761aab0aa6c9b3b3aa7c523a72f575823171d88c5d78aab2da4c847ea7d25a6c745239a4b90ab9c557726e7d3e8cbd713ecea93264e4f69bcb3fd356d9e27ad0627c391e7f84f0aa771480ffee701d7948c0b0aa4fefcfd18da4d22f23c4af89df8738b3cea736176c1772d41db63698158f2d83799f173bbcd64685ab3ed88dff22b09e42f5ba391db0ad766f62cb11817393b9028f6721ebad055e5fc2fc8260074aef88d27fe2b5a7ca1c338764f4a88d9e293b845ee642af9a26dd923aa5f5bab1cc46b613d47268ce2b6592897e66d981fd19acb67c5eaebfd055ce63217c9bdd6d21f6c52608c62646aae67ba5d4792c6d3b91f929e2ec2fc7ffc62ff496f08dca2f89fd6ea27ad062b17d25c59e26a8c18eaecf8e70e42216908bff406b6f96af8c75847f6279998cd9c8ccda75aa9d6d279bb418c56bf5f2870f))
(pk 6 22 0x79e58ad75fe466b07a179a5789f1214e5860e48d75eaff7eaf5873e0fe31fd28e40abbbf8e5996e486b7f259b27d2536cf550e56a4d1892eb67bf88d36f52ab2c9ebe87)))))))))))))
(br 41
(br 126
(br 135
(br 112
(pk 8 31 0x2205a4e44e915c0da2bf6adcb2d261900a5efe9a23ab187065fc7f4b189d5f4fb5b98f1a7cbad6c65e3cd3edbc76796b89679170f522e4fa7aad75b0ad5b1d96123949befe4937f1bc0d279acc74a4c93b93a1d82f964f469c88c918cef8912decfe3fe1463058639a0993449fc993b4d60c2dbfe9d77e3f958f67f0931e11fd9926b47e89cb05c1afb21844fe06eb7e9b7371cc715ad861092d8fb2e69eccdf4c7739ec2e66e4cb7923)
(pk 9 25 0x356bf1edd6465bae974183f264a7d88ffbe64844480c644a5a22ff4d1724c3d91afc76efc915b56f975de812462a117d01a4e1576ea7159d5ab4fb19e47f83ed44327b319ca750b8e877ee8b93474ec992d4a9edf65b4fc248c1b57461fcfabf5d03c2229a08d183dce9a9f6adea4f7c8add77b8e2513cf9fb3c836ea0e1531afdf672cd2d886ffc217cb1fe04279028ac94b5f2d591f7e0f2fdfd8e9f849da22cc0c4885ddf238f9fd1aaaccdf2d584b1cbc5297a5618a5e3b7a2a5f8ffc74fc0b31e4e44c75fed80b061933088784978a5088abbef603e077aaf5d159feff8596d4334a5aff3ad26762b7e85c6afe0f3c93c220cb612e38718996175a06a32fdabfccb79159296f444f356a8998b444661b782478efec2e63816ef93c220d2423eafd13c3e4e24fd92afcfa7dad205431a8b8646a7423fb839467fb331b9dded580da8c4ac19d263a11eb0c83d8e2a409283e1c07c65be5aef93c23c8dea4e73e383c4b3a2de3d1124f6192d3307fe22d877ea8dc62dd146a5e4bf921c8535118ea34f8a8dfa4f68e5b9))
(br 125
(br 112
(pk 9 26 0x1dcd46fcc72b63c0f6b04c6d883ea440cfec2dd3b4133596c7ca0ec757b9f1f098e5d983cd26df8741826617681efe4dc298ecdec7724c882cf31596f58ee1ec88bbc205bf47d2f7342274814991531c0dfa1764547722bd3476eb6c0f03f35ec775a7e99e8076ad8f4d035fb077f018a93263b903da8e4ac9fd1fbe16d3fbec56c603e6f7b309d6fe47c898c347b66411e7fde3ca4c9c90c319d57b2e89b9d46baa45f7340b8e910d3f8fe7d2c7d6739febc7f03eaf7b3181f50c7f3a4982c137e95822feed2bd323f4883c7444dab7239a398ecc8f83d47114d5a2ace7089bd8d5eeb069ac73f7da5de7202c7a91e76acd667f661fd3b4eb7783efe4d7abcddeeb333fbf584b6e3fad12037abc83db7bf98ff6695b1a8f59839f61563176a0e4dc6d7eb57ea811a8adef83afb13b62d790484d7ea39859925ab7324dc576dbeccc1a0997f84471cb7965f9fae71d0c6fdfb371c1e1ed6af66c0f06fb01eb48807358c635d07893ed841e0b7d)
(br 165
(pk 7 23 0x1eda912f41845a46b023df19249e7775e59d62475b4a8c22922e4bdddc635cb0889152568e3db311eb2577ce2bf65945e35059253d0bc4b171b5c677337060abfd0f2b4856b406cd472ff0c6acb7e8accf42af57190134845fa775d15c96acc477667589bdfb)
(br 72
(pk 8 26 0x94741b8e773881663758fbef4bcc4ef9a117b618ef22bf3fe3ed2d475cd12615ac9a1e35811586a0c6d3b6b995be7d73384423467d65b5cb6bcddecdb9ad020f158487dea31e301913896f9db6c20ce931b5fe693bb0a05bbe308885cbfdb7339ac978e775beff53bce6847adc6118131c3c4a75915f934185598e1a5ee8612d4572406f23edff24e7036dbedab35bfe696c1e4977409e44bffceee7616ac1e12792dd18ad327ab3)
(br 152
(pk 5 18 0xcbbd3b80b174106b2d4ec377da9c5ea79092d9fc9e66e3)
(br 103
(pk 7 18 0x23ea39f4d63df5924f2ed5be22638fab4ef26058f6770f1f41e6649eb5d7daf15bebfef82b7582694b4d6ef9f53f11a324b89265fade3269e456d707bacc1cf7269391f228ce05646496cfccc558958cc24a2471df83)
(br 163
(pk 7 21 0x7499bf51bfc6d7e999099064583845ac1375bbd5ed5996245623f7ed5a8efd7797a565eff91feb18d2844349ae757cfc22ee7fe595e25df6a7ab32f58eff7e835ab0b98a6a6c25680c827b51dc78e059c4fff55d3bbac562bc881b51f4e89e221a3d890372cbf75bd456115acb3bc9c9)
(pk 9 26 0x6f3106719a1f7f8add6c1d5e769e5decb2d39c2ecb18e8c9b8162b017061f2d7abaddeaf4f0905da8d49b964dc6a2e76b118a3c882b35224f07b0cb4c4dee30d3300d8c8dcbfd1b734eb637fb8cf2fd27969f4e79f84b4a8e0466b53013e22fc1a7adf7eb5d8e697584bd47d119225e449e2b51d25297fc6093cbf49f9674ff77c6a227d2655f1f1af59c4563ac88b97aa35a31e31ae5a8efd1369e2b2d468b5a5967b378a30fb1dab9a741767263ac4010bb24eb469eb7b20b9df4d5bb4244ae7758268014f9dbae118cf8f24e234baf8c93fd3f4de5f9c48826951bfbe1149f3e58258c4a4f32e17ff8959a6d158faff73d1c1d9f2f1cb7388676bfd86ef9a5a803b3c231da56c469115a6cf9419c4bce1703ebc0f9306b0c0f6443e3b7a0d7e83248eeb9cfeaef8d5e4bfcb3eb8ccc117b4fdd63ca69d5185d5e0f5a08abdab8da43b4777)))))))
(br 120
(pk 8 27 0x35f0bf27907a4e85ea73b5fd4661bd1da35c7dfa24135e1fdad272dae928add6fdc70ac5a1aeb5796e631a4c60fec7104b4a7dab3bff2229a4814de87bc493bf879c2eb3eb5609f9638ec347fa3cf0bdc325f2a324eff262486aeb5c6275cfa39f7fe04bfcc6014ed3c8340f0a55fa36a8cc2ef7f34a8ef949fd230a873798cf947be7499da429e546fea3be95ebb8940fc9389d53eefbad5ea31713e5ec9518fe241b8479691fc0d8cc79335c55a8e773a249df09da633953e7543ae9ace29331d2663eb8112763b56f94fb3c978475260f0b8de0693b1efd07c915afdfe77518a924d2a384b91ca9ddeaf2f4d58ba3568856f1ccbdae3a125b1cb112dd1cfa98494af449a2dcf4f8e85de6f50edfb442a63cb)
(br 105
(pk 9 26 0xf8d223ee7d9f6491f622dc76ea8079f845d6fe413fa3c9b3133cec547cfb879ef027ca1d863b4a93cd2fd08e15be94db3dd3f23d9b72f4fa7b6b3ac89d2615a1d87f3d2598762dc8a6c32ead18227600e693f83d8864c721c8f5469c27be1b0a3d87c2dbcab5045bcfff490f2f08e6afb22e78c735272f7f4bb0e5a11df7dc94fb11d753589a34fa447b9f31e9c08a5c20f7b93dea870c93756763d44b84329af73af56c71887987e73d9845f6f90cd19d531d14fe50c1f43a9cfb00a877b469ef36042d110c9ebee2d6b3e31f9297d79846933fbfdc22fe196ade6b7ced2d3e805c7dd72475b59f2498fd4fb3fd19d05b42211fbde937a5694839c5fa4122f089248bd2f4aa7c54fd4d810ec643b6a1891873ecef7bbf9603debee4a2523b1343a7d6c22349af6c8a9a2dfd77ce2f516cbc95755e5bd102efac8b3d0e3a7cb5b527d08ad638641e75b48bd2249ce7227573da4b504eb3a920ec8fd9f63e9168fefb866f97ea557a7d689133e1cb47432695be0f4ae4f726c903cf772d27283)
(br 114
(pk 0 0 0x0)
(br 182
(pk 5 10 0x2b8454777924ff2cbf7e2d2d1539d04e07d0aff)
(br 100
(pk 9 25 0x3ac667f2f7dc464c930f24d1494bf7bc0080fbfb7c922392c7cc2d189e51fdd1c50cf77b0685c559a26689fd2ed31d473788e39064dfa2b279881eee3b83e8f243ec9a70a77b0ab43bb7251ddf5e73f7f5f94753b891f61113bf83988f2ee8206bf6930cf94e9b51e8ce80c86b14d9ce77fb3b5f4a8d2ff90af9f82721589dea0be5364163a253866473e5256ea74fb133b4e951d782ae8e41d1938fa444eda297be4a3fd85ffc49ca733394eb479f81bf2450e59f85c8528746615fdebac669edb03cf1d644fc6fd3f6151da39675b44678e697cadf438c445dc9f0b93e993b88f263ed988e77413a41f3d6d17e3122cd0e777cabd9e23afd6185edfbe4764b738da9392722cc795867b4743efdfc4db8f83c239dc77c28ee9ec707bac753111d5e7723ee344883c959ebf7f93d0a2495bad6f8ed7eef92bfd4ecdce29f3d83df24f9b17acc18fb49d27b69f6acaf774db0c768c38917e833badf2a3279cfa396116583d4eafa3b9)
(pk 7 27 0x2adfa938f7f26b22ef8eba21169f726ed5b3c132df4f0854fbf00bf7eb38a9d3eff088464d7e110f08e7bfda24f7cb305dfbbf41ed1538a9ee7727a7d4e0f68d1c7c918718ff2db7fa1d4721c6d15643a7b454e42a6dfa714a3443c9edb731a9c857ea6d9e259f647dc938e0cbf75a8ed12eb30c826d5b6ceb4f7cb51cb))))))))
(br 118
(br 117
(pk 8 28 0x1071cfecdc0290aedd06e92ea7359bde6d7055b5cdec3399acec4b5b1cc6a5e3784abf0ce39cb0eeb5cd7fc43d2c4c966b621cdc8eddba5e8d235bdd21fdee4abf37b0c9ecdee9d1ff0574da7f82c937dbe94531c79dd22c9dc4953fcf9f6f95be1073a41338a4e9f0c93d1a732d2525b0cd697adc739098befd57e4503dc47f38c9c7f2324e44e708fd9bc5242ccd4957398b0df6db707586626f35b6f083fdcedcd6871c0f0ce03cebdd3c0b0e49ed58166b07afc852dcde50df49e57f9c51a978ea5770e625727ccffa914e23a4f30f1d3)
(br 112
(br 116
(pk 8 25 0x31f6d677987ee6499d8f21391b449cee83855e25762da76a058f47cc53c424440a11153097a82cf311efbe423d661bf07e94721f8ba5cce50a1179d11076cfd6313e8f4936eb36929b7eaf93ec7eb41fb51090c914de771d2115127738ed62816acb6847cb921db1b6b71d7e33399b78fea0fe98b9f68d2ce227d37a095df7b94badb2dc957e7dbb9dacabbf7a97e2adb77796835742e4ce4ddb1d7db99c702c61c7d44188ae0e6ccebc5a89cd744ab3b58ede926777d025a4473857d485025b77dab6db0a0cebf08adc783b8424266d8eaed18f626c16b9dc892d30e8c7fa91614f940b067251dfecefa05686da30bb6e6c9a7322adbeb23)
(br 166
(pk 8 24 0x47dc8da4f229fd3402943615faa6157c863ea3a4f079bc1363bac42b91208faa8bce7089fc5d93c4bf5d6bf079298eb5f266450d0e436df088fe764c7cad771ec2dbb9170ebda4cae845f4f5c10aea834e79d742af66a93213cf7ce6f0a87a1072641a742bd731cb57e15265cce1f26893ae98b7c130f932e64a69e939e945e8f9aa3b6151e50839d7d5cc9b36ba428e6765b31397985c9b4cdbfb2df0f1efada88f662176b8e3af09b68fbedb6fea6173b539975a6e265dfa318f85da4d12350f2236f0ad2fde6fec797ef5519fdfa8cefb07adf537596932ef4a2f4a67644b6173fafcc416049ed4f096816fb39bac264604669cc969989bc731d96b562302dec9e1dd18c5fafaf9298eb939127b912bac263f)
(br 186
(pk 9 34 0xa6eb0cb436a26641f4dc729ed94efc74c4de758e426bc71c461b75be9beaaad8551b511cfbe7987c0b027f3266da008b6934b7da948e43d8f2995893205176e038eaf0e7ea5644eb1f8c53c09a51a82667ac7b6dfa3a6f0789005faa4f6d34cc8eafc9e127f6a2232557be82514e75f92c46bc5466f1b499c2e39d47b6440f85dab1b5a1be7cc0b39cac9ad4c7b7cfe4f63c943f8f926f37eb561761be56f93cfe4a9a3a2347d086f3f8644db9d935be4f47c93938451f2d9bcfee63f41e7f4f497a3d1d988ae226f0dbadf27e385c9408918ab6db8053a86475ec8a4ad1926d73785c94fed136611121d1149df41d8fe1807fd58e4baf0b8bb614fa3a4a4fa7361cef496db1cdecde8d0c8db7b6607ff11ce6f7350d670808b9492896d5a343d5339b0c2264afad7b9045ca7efa7ab109b72b2f76c953f1fc441342a67473394f77)
(pk 8 31 0x421d533faab216140b259b04644fe1e9398dbc7310bb6dd2751823fa5fdf32a2b686176dbbf16a4dea331213f13b7a9aa61d22578eb52348d3e9c77b31f0c1e9b7c5bae8011ec8cf86fe6dd337b9955a57704726e7ef0465a224aa6f6bb99bbd2c2b103b6b43d273b53e52c697b1de8c7b6ad098f4cdb39966227395dde738b8ecf6b7c81a663b492fd4ef4ae42b397b5f2753177b5ece1f84bcfacd59cc5a20e29094547c1cf1c1e1700a2d4f3f8e7f24a3fe0eee3ff5889d63084dd6b599f2235f8ae3e3b9cca47384df27f1492e1415c9f78f973aac0f3b9d6e4520992df22324e72ed47dab422be8c44137cbade64c8a4772377b1d6e0b71c56c4ca191a46177d93229317733d758ee68e610ded154c119b47c497e3f748949b53c23ca39f97d))))
(br 97
(br 166
(pk 8 21 0xcc9beb85b1f02dd62b3a39f91cdf29e2dfb094ecd0e89939a63f3bed40fdaedc8ed868fbe9ae02d702cfe932d7e83deafc68cd41aa6d7779467b5a77fd4e60fdb23ede7286d4a47dafce133b6eb4f2308ce4d54605857df01ad3e5ebb78f0ac73ddb39fe40b1ecf50697999bcf5c79eab5f272f7c0ac357aedcfec7fda5ef88e4f697b57e9df02c8fbdbea663db93edfdfa4dcde7329ea326beb2c73f23d12299d027be5a4af515b133b7543afa97846c5f27b6e585fcc04b94986bb998917b519a8504cd92c2e3a729ae3b6dcf8a6c24f958f1d0302ddf26e9326ed93c1eeb01b5230192877adfe4f0799be4de12627d1f87603c8ce85cfac7f315)
(br 146
(pk 8 23 0x6b4df53fb1eaf299598ed4fa200e59883b06ff055a9327d13775d33adfc8fa79d66a80203cb2339cfec760eaad8f0a83cbfcb3adabe7808bf2349dfeaac1ef9018fdeae47e933b83e9b31393e2c7b9c9a0c9edb702c9b9a83d8ecb660b9348cd6c27d498e4e9de8c0dbe11b5c05cef5279eacf5f2af7faab758ad960f5a4a97a1757a6cc41a3b23728763ae6f7c9e6b26ec7b9d19ced65a8df2453f89)
(br 186
(pk 8 23 0x1f225dec291d9cfe6749e6664d5f8b524b87d4c57aa245256bc6b92918f52f08c5cf31f846ee7303dc98e3b5f87a0f259ece67f090b9a89e950965b93545dc569b533a6587db693759abfc563f9d2336dcc9529007af0277529928fc3986e26048ecab9126f3061e1287ccc8ace63a5b9fc1eaf3539a31c8b750ddc128a2bb26e0d3fbe41efd0ea86ff0eb53936e8c971fec7324dae3b252b0ae99aa6848268d96f36600e14d56eb02c157ae1f9ce24e7c7894e7c73a5f92e26158948c0b4684be43f7f3d43c12423b43df3b603229983d974611f9f01)
(pk 8 27 0x3e4079d42214da57987e1384eed749dfe2b02d1f26dfc6be12dc46fffb30a5ace4da536e98b53c7fcab30fc05a99fc49aff2a379f586a93a041fd6e71487e121ebfc7734eb4da283e7d1dc6f1b714c6ddfe6f498ee69347a13d2db3a802c79ceefb50999a1f8349bb1e73392dcbd2dce98fd8359d3da4e7f2bb6db9f64ceb8fb1e6aff539b2f5ca3f7d4ffef9ff84231f81693a983f4dd8f1526d991f1c96e14a08df477cc47dfe9a46eb39499fc1e4aaace675ad6133a33d448e68a0cbf39bbce5ce05849298e06937d85cde769df122a0afab51204b7eb16a9bf4954666f57712b5c76395f8868ff78bb35f9c1a4d731889bea24a74db7f53be1747c3beaef7fd560764734c4cc9e99074de4624951d215fe72bed2ff3420945cb))))
(br 87
(br 151
(pk 8 28 0x3f87b73cf8b45a57d671a7e18cd1f4a2bd2ba42ecb5c4e3067392dd0e78623979d6fb3798607ce4a97cd59ce32d24e460d7d27cfa9901b0cd4fe9fbbd3589344f7359f2c4a6304398e773c340969d62b0d0aa35e9f80167fdefb1ae6ded6731d712989c4a42a22abd46a5e72bafc40386dd864a85edb7349a989f293f1c6d127360cefe63e59df9a2d5f90badfa6a8ce066a3963dcd83db6e36f38b4d74d91959d74ceb2d316dbb076db2dc615390302d7a42c7769d)
(br 116
(pk 7 22 0x1de24b4286f35ba8afc94fb1531c2af3391df526a4e842f7512864c83424de763a3f01a43368e672cc124d1fd335110e3a9071bc424377d7e09a55a8a8de6e51fadfdf2bb46b0d4f3526bc52a62810edf9d6a2f01e37f8fce39d8f096f7b1d2bf73068f34fa6725b2329a8cefbecdf37fc252d22f45)
(pk 9 33 0x6901a6da888c969f1d7d5f9863abc5ab5fa7dfc6d7e80e8c12e6d7158b4457396d8f0fc19aefe4f9cae9fc76255e3484b598e6b0eb8c1908a56e4122eac1e20982a342f278da460741e39152c1b515ab3e2152102df2ba236bbd58f3617449ac1e83fb04b7be4f3f504b49df823695efe3d918a3bb34af4d9f0356dc63d8fe4e4b4d93c19c8557a254d3ffdb56369a4e74501df8fe79457612de037113609198fdf02c4bf209a324e064b5a092ffd47947a406314d916eb132b936d66388a0e7df40a9141a8274bd900485f6213903ba36a6dce3e34bf46d25908ada806e46d34b30f669355e93c6d9f5d35cfa6f4733a639f609f6df34119d3fcd81b77f7aa0958d65a29661d904e98a547b9b218e68a414fd32639ced666e49f01c131e6c56c298f74e49f461187e82f93942ae32d3322f9c98d60bb4ca5416b96c9bbcc6f1f97a6a4603a31ccdff88ffdb1d270684b1e8160eef93efe2335278fe2f1fd229c45d891ccef95cd3bdf6af419397a9f3ab1325a547e1d418d07313048a1a398308c3ff3eb1f61bf213d049baf4f940fecb6c7498bb259ed7f363acad864dc0dcd3)))
(pk 8 32 0x9a1723055dc26f1e4dcd788ef5e0945133e6a32bd36cc9a523b87825293e77e318bf9367f16bb92ff82ef371d31d62a4aa36a0e9414a9b7a8aa7d4612e47736ffcd2c33ba99da059764c93b9f6c8153ce60dd69b39d99ac4ffd29bf70a7584c4ae2359c4943dea53257e9cf53ef5129eae7a159a6b2db57c63ff5d0be48a2b108ee56453371b9d1f7fa9b0a07cd7a80d28970775897e4fafe05668accc7fa36a2690834ed6ad37a1895636bf5eaaad46ef22badf2728133cb04f0a8377b0738cd556cb3357be44b15d92aced27bfccdf2933e5fd867324cc1eabd441a77dac733a604bb5e3bb91024dd704ce27691b0ce64e45422691f59d68cefd3327b2db609937be27f320191b5ace0f37d187537d43fe3e773783dd6f56595d91a5c7bf)))))
(br 146
(br 120
(pk 8 25 0xc0646a328c465b34d51667890a8c283c7228180cee1686951588f895a61d71b59e31df984815a2d933a9ab4c531280203c4a4c0dca678d5062ae73b2d98a17824ea2dfe770685cde0f67a4c0f1cc2a6d4c346532d349ca060d3785d26cf51b5d7e13f585a065b6b9b684a33380c57446bb5902d13baf5166bc059b779e90058607bacaed9ef56883018ab2c9e84eb1d366731915de1d6f0b9fda268b56588039e055ad0d38ef4713c0c7f626daa72dbad166a6a68c246b038f)
(br 116
(pk 9 31 0x8fd739887bccc249ed44e535319c54708bfc13318a3916a1733e9d462387e06dd8684197e06177b6b0c7447733549f8f29c221209e3e9845466a71233bd1407f5d46ef4cce633a5369f84ad14e3f1d119cc8f1d98c479a3988d4cd510ea68a886d7062fc27db61ccf407c049ad47016b9e35665a7288502c99ddf49a6bf5465b459984b3c8a4f31856df1aea304c206dc7e73ef8359e03f3546871760d058ed810165bde5377dc96a6f7ccf5a89e499d789c5164f09356f48daef2009df0603aab21c0d93f907e3a87176726a4da6e70945aabc1c9aa6872d6305c743f210949e141d73d10bccfa8bf1f8a8a33a33f0731f0a556e43ae676998b7e4e57ac382e3cc39b4c79e6990e31819a0eb09e5afce82e6499c6ac4e512535bd1127ced75182e6a75dc30cd6adb6e17535a794593dfe21b0dae77ce49f46e71b4d4bfc2818178142bc42a6302dea7c48c68ad53a38242e5b3145db)
(br 121
(pk 6 20 0x1163986bd789f12bf4482faba8b535f81aeea30b8d7af6168933f48dbef3b87c50e4d470a879c3534d2868716894080e8da2a3b99a95b)
(br 114
(pk 8 25 0x1a235a1d34d1065b3fa10ee121fbe39d35de0f679d33150883cae6ebef612b01b3f0cd1a31eccfd17383d85861108e89d08847bda2efb499efe4d5b21cec9b6f89269898f87024d1a4e83e81392dd334489583c2ec2816a76a5fa15cd319b69fbd6ef8e768914d4275bfa043aa785f2116889189f7a68da5bd18fc45e559eddf20ea42bc250dce311d1b6543a1a03ed4b1b567c58e76b0aef8b80de4cc1d22240e834a9140b0aefa6090ab9ce2efb487456110f38b1e8b4abbe5b73906040fc7668daa377ccdad6ff5b0c8ccf0fe750e2bbbc6d426936e9bbe0598c1f908783fa30e4eb44d2aba602c4c8506b0a5b98854e546a0b569b6396c4af1758c904c47747)
(br 123
(pk 6 18 0x189c88ce6c611c767adf3a11ebb0d8539d08da05935cec3ea1d7d1360d18c2f3e89ce325b)
(pk 9 29 0x1462d21cfe62d63fd6b316a79a445345a74a3d312ac5b08ce98a8e8782f9bf28e9c8f02276774bcde50cc48c3b665b359a3ce0d1cdcb0a7133f911311f6341ac339344ac3323aece27cd314c5c2b51b9394d64298a3f0263104adfea7470a69e56461187f35694711bc856a33a7a87ed8a7b6d1614e2fd639e4c6f901d19f15783cb67f04c483bfcad4996d74f88df4731872a3aebf5993f96f44a3b9bda43fa90f34c70323091d4214d47499a5a26df7f1c0c756a68768cd1aac0b28c3cdbf907489a5fa7f388924d47094d1d4201f6666de8e82a77011c891d9f4d20649cd57ad3f9af7e4790a3ed11df51cb1e1007271d1b5fee034da93883d74fe0ed6875fcb6626f349dcc672e140b0d6f8c38e3b3f8bb1b49ee74d40085726bab7cb647af107bbecc077e7c45a87ac23185bf4dbacb7468d38b08aec4650dcc9cfa89e1a791355da109049d15198648fcd556308e910caaba31cefc73da0e6dea26da3c3ba243cce39986e413eaf691ed76af3bd5e09a4cfe6b42e6777c0b10fc8541e5b5d36cd760cdebac25ba301d319f58b4ee78cc4385e3e3a9b0672d9fe8ca6cf0c89210e4747fa38f))))))
(br 106
(br 107
(pk 8 23 0x1ae2ec5d4e2933e8dcc96a697b132148b39b5d687333177992cb67d0d1f4fa69f8c732871a5ec38db2d9367a0a7ea76585316c463a12fc171b44700a23cf965a6b518e716733f19a54c0be5bdcd2e3f520c68edd09a9ad4f0e74221ed44d52bbdb215fa9d9bbfdfac78f95a92a2d4d465392cdb666943a9ad0ea0a8dff961d25d4ee623f8dc884fa456f9aa6ed90f26729d42a7321f5d4e0e47a66458536096c9aa3c77f9e4394be306dd04fab7d4672e5893b9d853b5fe36e5a8ccd26b720d31f51e3f)
(br 112
(br 166
(pk 8 22 0x1ec1f99fd93d1650c33f89caf6d6a2bf1769a0921bcc7299658cf5cf5393a23ce731f6dd2099cecb63a861235f3d39411c1350c41c74a8bcd6090f88f75268e51d8cae9ce6d268b9ae3e2862a0afa91fd77347fccb662d49326b933f66a5eca19da098eef20b6cd153e81ecc07ed9435fb527d7e827ea189ec2eeebcd8cfa769acf2243b499dbcb1983dc9b64d0fc58db9a6b63c1ee639b6c2af5eb23)
(br 78
(pk 8 28 0x198781e750bbe237d5c885d20bba9eb3462f54d1d690d2e7ac22470d2e72ac686473321fb6b82406bd86416ef6e94d3b6191c9968983e290a5aa1379eeb0c7615379dce8476b067d47ab550865a2c86774785c47cdd7731371c473e8a4e44f0f0a915464aefdf8177da7a1c5d92d34fa12733ea664aa31f488f2bf3ea69af7c87631f86ab9b5d6c7d0bf982f779c24e7eb35835ea4221bf3c91b8633c7a4e08ff61e2861f264bb673ece8ba4dbd09334dbacf26b49d7ecb3991c1f349d88fa6bf7ec9aee93d739c262c1f88bd5c850d7ed5116bbec8f620910a5b5c8f59deaba3a5ef7cae26c7dfa153ca4d275f9b434dfad88fbd58d8efb11dae93759e57e0aa1f323)
(pk 8 21 0x1268b619bcf66669118b6e0f646d6cb2eb0dccc37273215f5087ac7ed51d2659ddcd3f09ccb24cd4ae153b0e63546586d137b3787e319d9328f0cca2c259ebc4f23b23c962b98b59a610998ffb47c3f88a3ecb1ede4fb128b232e9dccfb70f246d233192dcf6cf3ba17b809bddbb0c33f6bd7d2664251e1ec64ee517b9839e8ef3dbeeaa8cba1f1115d8efd99e96fea223f99c999bae2165adf0fc8a693323cb7d1675e598d8f23733933e615da1343f531be81339d0854a7aded67a2cfa6f39c558f27b08463eedccc9922b2c0f75893a46871f3acee230b99914afc55cceaba47)))
(br 97
(br 125
(br 103
(pk 1 0 0xeb)
(br 72
(pk 7 23 0xf5cb23f16b38a4e27320905d7ea29ef909e613905dfa704cba9ee9a2d1e3ae0eb8d7db7596d4a862db82c77a908bb7edf9fa9475a9cd56b9ed2c5293399f516cba3107ac1f14b50b694605c7ce629c79df63c3bd65fd19c92b5ddc8b9b31ed745f39ea8b6b)
(pk 9 33 0x4f51f598824cdb97a4dc4bce6a360b6dc9bff37b19f1499da75e3b5cef94614a8d75e673efb1b5c632672bb6a2f37fc5b809feeb0f5f6ba770ba54dea35ecd7f917e6c67c526d78f92f75e3946eddb1b413e3e47d1849dc6d7f9ca359662a0ed71e704eecb6dbb997ff582c51a6a363e576d66da2ddf710edef9c5d7fa50720892091e3ce0edbacc46d9a6f45bf4d7ea26e2641f04e6333ed9f13b6b1c6d8fb5cdba0ef54d989aefc12cb3eb1dfabfe7077fe799ff469e605358789a44018b13c6dc02e3e6dfda6c48e6fd6bb2dd77ee7c79fe1f2c9e69acd27c5facb4d84b9ce2f5314a22e3e4a4dcd5176fd6bb6dd60dbf7c0b7913702de6db3cdb7ea6b22f1d7e847029bcecb73e8da1ee3e7d3996e3abac663d69acee930f13707ca757a1746a8d8e69a5167c58f639aa793b5fefd08f9a6b0763ff60f1b7ac8fa11467b34a838da0f8fdf8f7ce209d459e57eff3b413b1d789aaaec29659887e0f834e42b9d092bb3565426f4669459caa63d8973f7c07feb8b5)))
(pk 8 32 0xa3356a7ad8f2525a8c7b12bf1498c1f1aed9accb773e9a4e9970e094529d3494250ecbe732d4704edfccedf5ccba6259ddfe429e5368d3173a99153277c426de39e56a985452131631d0e87d44c909db9d799d5aef50d22d7ecb686eb53916248bf53a9ff4ce79528e1c1e1d14b534b93ac755565a75a123d072c13162904a0090536d60945114a676e535dd63688ea62a6b8781dfd89a326b2fd5ccff10ed71ca30ec1380a592bfdc975090e6d28c55346bedad79975f4c4c5cbd439ca5699e51a47bd47e07e76a1ce519d2a4ce36aab2d5fa4fb64dcd6534adb7129cf1e75a1458e6eb6f21fccefb50e47e15a3055ea5277dfc73e707b3))
(br 87
(pk 8 24 0x1da716219fade1dfb0e8fcee7f236694efb63ca4296646670c1a21199cb3bb941f31da49914c4a6a0b3d981566f547c3f3c93cfe3a941d894db9cc6fa515e61e69c9a3d891d32e9da1f594e990ea9dd20b627add5e7c6a3025a4cb3a8266cabd71a96b8cf6dd73acf7349a24ba45a31a8ebd5d523d054e3b51ea49ad4ad87663afd2f2da304e192aeee53fcef363486dc6b77726a461b522e394f346d51a6dea2a2f4e9cc59961db9586e6729f1d3677390571e71dfd33d535460f2d660963d1ea77fb13557969b2864c9fcccd67738ee9d6e4523a10d86152641a4711eeba3352f536c3536260f45fb73)
(pk 9 40 0xe923ccfacd668a41f3e9c9dac359ce7ae64aed8f318da05932ff23efd0f279fcf2f3251cc7d3d82a9a52eab1e7f1d36d9924d3ceaf59db47b73239b6d5a323143bc4a3aacebcf0eb889aba47919e496cf3f93ce41e4ad226f59993763c96998e0ecd265f67d79bfd8ea6686948ce273961a8a4de8d66dc5b48e2ddcc9907cc4db6a8fad62507b323c7e7eb9d464f03fad68cd14a7ea3954611bb8939a4f5d30c273ba1cb67f93e989e731b58687a3eb3f81e8a3147f199665cd0793dea844d2316d2e8f6cb351ff0a91846b7467db589f360d3becc4ff50e90ab4795d6223ccfb71989b968fb99ced35919278e84966867335f18e3ba11a3cb6776db48db1d726db4f23333c926b5c69ba65d45d731d4de6ea989bc1e27fd9fd0e36c36e5bb1e0996cd48dd57dd18bda3bc4a694736635330d31c6246e4739bcb68d4d2333314c91fedc235186bdf93255e251b30a8e7db876de39a14992d8cd89e47e23ed6ab07339eb1c0b3e2dbcdbcd63cdb4a1ce6d33976f9665e792f43b948753711cc238d07929bcc5a447dcdd427d33336e8d689e2ea7d3f522c1)))))
(br 121
(pk 7 29 0x11c7f28deeeeba713e856c6a38c744a59e3bdaf8ca3be951b0e9cf7eb1a6981bae75e5a0823e79bc520ce620fa9d46cf75b5c5784c6796ace266f6f934b44327d6d8fe689178bb0a9f5fb043153f7abe04b66bdd29f8c22f3972ccfb7d4c481276e71a609320d4992e5b45ae9f5f492c2fe673)
(br 114
(br 133
(pk 8 25 0x5fb924feebfd11b5f2a33c9fe6cd2097b0ffee23d65fb88ba24e242a368e79df1de3947e7a5fa201d78975fcd1bf39c889752cc8f88b452a19211f8fef9a608f3ff86305fea6c307e76688bcd088bdd15d42a3198fc749bd61ec2e3a1b7732fda23f23dfceba72607ef6a6a711dd6116b1a7fccc3b479de1ffb84e3872868e0257eb73a3a4891e726a833744704c108cd5317ee7d163cc612fd1f8e7af2cbf112fcc77b42ea93529cf474bccddca9bb8777fe3)
(br 112
(br 166
(pk 8 24 0xbc5de1f044edfa7f6b60fde23395fa1e8563f1e52199e21b1cb6e77ba43d91c7c62b33813dfa267788d1e3eef4e5db91e96f687b46897526dd1cf57a755d1e507ded46fc8ebeda0eca18774dec1ef968a2ceab935575cc73773f177b3d16d17c96df67221d18d514374b524b310683e2e6388c95f62da04ed8ac8824161291b02b3c0cde3d608cd75bb8266c735e8651a0d11da2d4b9d8e74bac23c1ff4fb6b1a923ef1cdf7db9d)
(pk 8 21 0x1d8cfec297f34a98e48cef0f8bae5de3949afd4def1c00bf7365b0234792d86c73f9a7bd2ac5165212c30ca99df275d5fb3df496c1f9a31d98898c0b4ab1e0f9e485362e4cce3591ce9af29a6d16cf76e4274baa6bf6a432ee065ded151cfe8f2d85c6baf1d0ee6ca3bb85421df9de85cc2163ed8888e39124d235333d6a5aa2ed347c0b3fb1e429a6349bbc7e5d0ae691130dfc578cdd394723b7dd31fc7b23362412f2171cce9dc96c69a66931d2009f7cce72854bbed59c968b1addcf28472943b9aa5bb9826e8ec2e93115331c75f9f6e73ba69a9ba3be1908da4a2d8ed5f4ca0e72bbc5b717625e761a3ca6cc777931c531d2bb1891e4d77e465e2fd2dce5093abe5de6b0b909898c94ba45263feb))
(br 125
(pk 8 28 0x1345e9ec7b4de0d19e46d53b1eefe5bfc0b32ff4e43a56629b23c9aee4d124d068c7fa933c84b49151ccb23d0b9c07abcec58d77461f8483536bd07646685c4f1620969136443f31348a8d6bf42499ca6c3f5e85cc71cb6e72091e71739477a602fd08dfa1780562640412c422d204b10d03c5451914b0b9a2f9b3bfe2eafd82bbf4971ee34bd294bc8dbf3bebc1a5b975895e2e3be3cef7d92cd9d6d53be9910d77ed223e9c7591cb2bc4ca9370c22eb619b78ea7412120ae8951d370240b3048adce0ce2da4ce7902c092b2bf1d4ebf419a5f8790bfc154a5fe58e722bf63c8442d60f710c71f0cc7659cd199e1)
(br 139
(pk 6 14 0xe3c382c4b624cc1113f2291d785863b72930aafc95d102a2526c368a2ce87425851d835df4a9ca99ff1cd14b)
(br 174
(pk 6 17 0x26813467b221f9d7b517052ac3258cd088eaf1eca78662a30ca4d4708fd28f29948757b4f6a382730cb0d2a42e46b759ec6d5339899e4d021951b0cff3653e3)
(pk 9 40 0x73a662ff499dccdab32cc6fe662b6d90c6d7fa3e1d9a932ecaabced17675c69dfa64ce45163ff394c460481c28108da433b40a09ddfe8fabc13348833b0a9345b9da262b05875cd7eabd3619128b40b44de49b65bf5856898a83e291fd16479984b9c1276790f0ef9ed82455e1523cfe0f129361484579e53f907165f5bbcd514a6c74d624870c3a3f8ef3df9db9deeb73149daff45ae91646745f3ed8e65d8870c71c2b2d4c256f88e39c1c704609d52a09668d7fbe5963f0eb2d9ea6c339d1c4d67b2f6d364783f82125b5bec7e88eb3db9d74733a36fee991615fe75e3be4421ebf1cc7e1dfce4444cef42d598e3f5be2149b308e7be4ad86e4049d32c40b9ff62ec885cee36b56659cf447b585508fff21908be4e538d319dbe9a29fd8daff1d4d213bb2d6f99ed8fecb3b80ba6cf6ad3423f20cee7eb075ff0d281d3b5d35be45db44f2fa5a962697baa44854ab1d7a414bc747e1d4b42f2551e7d80a6391eba4babda26154a92d2f2dbe91d5be2eda2f96acf2a3afc7a171b432c2a68e7cec34d9de8c75e10c5ad468fe3))))))
(br 78
(br 160
(pk 0 0 0x0)
(br 88
(pk 2 1 0x23e09d)
(br 133
(pk 6 23 0x1ca8e9b53067688adfe4f49c7fb45c8469b319d3bf4d1a34d388cdee775a539d03f67962d65be4d672a3e711d7bb99c1f7e112d694a1293)
(br 82
(pk 7 35 0x448cde9b6114983ffa8d271767711c549b8f9ac9a03a519e14f7e76a276aab0eeff4a1e7177ca6f712b37e847fdc8daba3067c73cd4de5264f08e8be4ea47d4da4c1cac617e9a54da263d851488e01cd74dd276660e44825b4c72b388eea6f69a447e529daef826b4d5)
(br 175
(pk 7 27 0x739111a9d1c0b279a52a8c2a9b16fea69872c1f996ef68774ed3ca4dde5a4c9d7967304eb62b3919ac845aee11878cdb9c9e1674ad7226bedc3ebbb49e73ff728f4e11107dd46edfcd962412f761c5946a7d1)
(pk 9 32 0xbb30893dcbecfa4b9bcc532952d83c5e2f94b685742c32f19a0fdcae70965bf469112329be20ffcce2b7d29af2620ad3caea6c99ce2fd15a9e88467db452a0f7cb5dceedc881ffd359cf4e9655909d623d99f3189ed75a1bbed5a4d4d2ac33c827355ae66c7159de69e6cb3cdf704b672edcd672a547d917b32c4b3588fc394a1fa9a6465a68fceea64c9a4648f9dca48215fb7079e41f04d8e9acb354029ca297d05da51f4fe2f679b78970cd50edf6eb9f43a5e705273e8fc3dbcc8dae7d198fd2c9f94bbeb47d1d8913f10c9911c346ab32ebee32c1991ebb348cee37f99c864fa20919cad24ff3ee11be2d5a9cfd4de88d6252a4cd12ba302401fdcd20f73a34ecc4ded107c7d9f7362bfba688cde5eff92711f372c20fbe5a052f39fd3dc64f73dc8b5f448123ca4222414b5d46b4f27c4e55e24f7ea6bb882e51f3188da4e23de084423270a60599d523689de9823f70f4bde8b066a60ab83f66308f2c399388d2f771df5c3322a63f4b47))))))
(br 46
(pk 8 30 0x232b438ee11959c68ecf7cb4411d1d0bac04e8f4e11a9df49ed467233cf479475d118b5c8fcc7cb7e8ccbf5a2347da251e9e997f34bf6910894a8b299df4df67737ae8ecf5213787fa1a3c4221731f4fd29961f17bd75e47c8e01f4a76abd16a6792372996235a41098f62172af45fc846d2216a8b48f935dc777f77969183fedced3ae9895a59e8bd710ea24db2cd274425275ba9d62479091d212b39fb8129a17388dabf6393fadfa6b07c54f75d93)
(br 97
(pk 9 32 0xd77c8cde81077cd0effef5f9c983ad04fce58ef8afbbf4f30f3bd26ffa363967772ce239b28c847e23d041e629b279ecee72932151958575e7f0e455264f77d99cfadcea3893eb7fae8ce6c522351bbe3fbde3e337738906fd4739f33840a1079ffac5647bfd47330fd7e933eb9c1fd4432acf8c7cefa10fc3b4783cffd6e675f932f507c8294ee9b51d8c426623ea6e4749759a16bbfc521f8ee4633a38e7e529cc6624e23a4857f835d50940bfb233ec5ce4ee8d4bcef950252834ee97f6e23d069cc23d0e88dec11cd8e87a777abbe47b788f66f9689cf2cf70488d2bbe75ad6899d19fe6318eeb3c4a845a25a89d5cc9d7ee9b399c4ac0a9d29452fd3493df23a7123cffcb32c8cc3467f398c597a37f8f01fc10e7ed1e3305bf41fbf9ee637e9186dc237dcd83ff919f58cda4478910cd23eff09d10468f11e250e3a172d333bd18eee29541da88adac2d3a42e67739320f9accc8f8b)
(pk 9 32 0xeb23c670477bcfe09aeb44d6242149b9d468b07bbd74c31f4d7f88598ac2abf3c8b71c5a967ba3fac66d6a38674dfc8c63f219ba7e6652f21639d7aef575474691e7d1f9f69932cb43e11b485a13a3d3d7bfdf22b77b5d75985c7282d279f591e3fde23a63530d7471fbf447df8466b8f9d62d826633c247bf68c2b14efdf266fef888f28e3fa233c26eb4d9c4f888cc6a624a3a9ca75ad75d7585d36fd4275afd4ce2fd5d0478f82bc49e12cf12acf897e8fcb32d4da33423e464fbf7a846cb395f2714d09d3f08dca6ca624523a77d3b45ce626b3790a8d84544782a3942531fb307ea67bd707e4733cdeba770a83e7288e1fba40ff4339608e8b5a436b2cc7bbbf4662a3e579639ea1334365f59467f7ef33879cb334275b4905476318fcbef3574ceb9a462d0ffe4c73b94fba5007e69097f51c46a37ea6b59caf51ec7a042a3fe8baca3ad1cb965b4abaa7c60851e9b31bfceeba09a8e5d1f8b48e0ff5cc7d31cf59ee74e2336928f4e942d4b4607e96fc24e6d44c7a8e82a6a31d319f1354e275399adee5628ea74bc61cb3395357e7539b1c25a3969387))))))))))
(br 50
(br 126
(br 135
(br 112
(pk 8 24 0xdb9a37e1318ac8dce77bd48936bc63f247dfccb15be42e05bac442b9de46c66b7abd8efb2cb67691847e43bce2b4c83e2d08e6b310ff27c9b5f60ce668d0cafcaa41f55becb1f6471c5aef75723331b0a3aba8fbd53596c3a211bc868cddb3c96bf4aa73ae98cf6d17efa80591e161423f22d2ddfcf93ca6b46fc728f93113bf4d49b2d55a7eefabc1f733bda3ca014235afb04d8502cc612d1117d15444fe3a8d1d88d1f7e849a90708fecb5bb0a05a68137d019dece40b615f27ddb26dfc9)
(pk 8 25 0xfb5acc2a63a53ac2a3a0fb51ac38b668d6e8d70927137e233d9d4cdcea704c4dc27b922dfb30f59fe2a810b9ae585af9bfb7c7cad63be8eb2d22efa1c01efe4c6ac6468d64c02955358e4c83b925fb907dcca6adf63c7c72b44a6b8504ddf1ac0ae849f4c6fe79011131f397b335be937ca6aeb9cf216c75f785a88bb16b30eeacdbb7cf8af1097fb9cf3966a151cc098e8cc73d9f417ff5d39439d502a33c98debc6331359ad732c23aa305c8896ebcca37d7ca9dc62d7f26b19d4d744222535b51cbf9f6c4a3768b76cb673adf750edad67c19c67f235870cd68e5fde7a233553c9ff3584c7e31fc49dce45341f6b1f2b))
(br 125
(br 112
(pk 9 24 0x3aebcd4933b2275ad04c5ad663c070a8479c5acd04b62def9f4ebbf51c5a5fabc2b2ba4bcfac0580e7deac3a2b9a39104e8f7bcc2fa318c69605f7dfc129a22630ab9cc34739cb168c7a18b5cafccc5aee3db9f2c9a1dc9cb5d575a0493b1e932ae599afd85ef0165b4708b5ed85b71d6ebe92d799bd47659992688954ccabd473d9d24969bc1af97dbb996e73da6926bd261172772a9ac78987567edf8e4eecce70c3271e9d91efa50502a3b56bf33eff50ffd6f56140b09738ef5e7ab48eff27d7917eaf4096d1f04fe5ce1551c059116f7c3b633e4e419c22d2d59e4b6551d5dccce7fb5ffa844acc2227702cf25bbf9026db98e5becee09b56c2be4f2bf3f8c6fb35323c82e039ecdb3dc9c2a37ad8fafe65f392f3d835673e9abdbef876eabcf93f7092734e7ef6db8fbf48747963e3d9f6bc794d28bcd276a64db55bf134b74cbd4d6d442aab9f35e13125ed1f6a330a9277e8e85f6dc8db79379f58e5eabf7e8f657069bde6792bc7)
(pk 9 31 0x447e8898bec2e738e11f96ac23fec2c92dafc6115ddf8342e2edb6554677ee3a55be715d3d434f647937bf6acc4e40b2ffed3422e21504c13675bf08884589c97ff6711bdcca4db60d7a8ac92d89adefb2d826efa9d46554675bef56af9c229a2e7e8889cb319842519d75fe630a928271e5b73f582eee251df5a0d75bec2edb739c73bb49ab126fadb751a6afc7b4a77c498f779211727102ceb76adf5d31bf87b24ce848ecc4aabc42f96630abacfef934a6bc8efbf86b5a576a7093b546ebc2d44c3789f12fc54cb7131bfc127faf2ffd45ae78c3fefcfb317b0356d67539d676b477af2bc5ce43084eee099bc2e95ce379fe6ae84af13e21566128671173bf58577c0b7a9e5d6f94d0a8f785c6f331bfcac4994ec476fb5a499131dfc5615b95d02dcef908a49dcfe6daeb91be4e0673a9433fb309d5d313924c88479c4a5605a5e5ffcde98e8e15f343c4ea4a05a48b6bf489c44bce15e123ed25b410918c445422f293055d7964d492da0b0a4c2acb35e3adf77ccda8d41324b6173b9c585265c6397f51a8e5577c56f53381))
(br 84
(pk 7 19 0x3d6bcfe51ffc67f29a3351c765b79a0b1ceaef3a57feed1388fefd31d6a6ceaff23a2554bc19c7ff9358bf7f88a5569545affd1665fa8f3e1d7dc45fef6e467ce4f9ff472dae9e585a26770a92a1de7c66335)
(br 120
(pk 7 24 0x1a528e5acfa7fdfc7f7249f9bf4997ed1618273e2ffe5da3fd18fe9fa397e0b27dfe1743b471c49bfe714763a51d5d51a7d78b47b72fdc5965f9fcd6f268b2dceff02d34133963ba85a74e69c92f9359da24c263d248a9a71499da794f9d5477e2a5ffa98c4d12cbeb)
(br 165
(pk 8 25 0x5deb7399fba00475919318febbf1a1bafdda4eb775be12fdd05027f3eb995bebf8fbbe18ef9d592cc7917b463670c7dc4b347d3642bf4135a75b88bf66f50aa3eba111205bf5298ffad5afc76c2bbe49c49a4c67cfab1fee714f9f27c98c13e51ee74082e257598e7ef34bbeb7c327d5f82cefafc54976c22c7349f13b526eb77d850b71efc19d365f96bf8b7f40b7c98d77fc7b88bed77ac3276d77cf94ab7da83d91e70b497fb660f60422ee8735154fb5a945a19f2c6dfa8cd29fd4e257ab118befe45b969f35a38f54f91ed763aba44ee1df5bbe630b76efdfa3d59afffc19c23f27f07fbf9277e71f2468e6b46111f3ee9f0e3ab25bda4a7fc177d9a6d6848258d0221c9bb33e8ea05ee13963d7ddfea365f39fc5b4735d1)
(pk 9 30 0x7a928dafd923a3d66e584494346dfb87cdb4526dbe7ad1b0a793b41df530a2b849bdf04ce2779de22f40e596facd6f90a363a0e175a4e715f9264c229347147115fedea249bc94e2e7730cf935a451e5893a1da15f2b4f71f71d3ea747cfba39475504cd24e8cc7155fa0d0b9ad6a04454728eeebf9205984ee171768740bb73cbf534457e95ce3bf5d788f891ddf64b86d3aab849dabc477eb1dd57091f1528ee251efc5b4611e77f32ee8fb3fa6be5853bda41ebb73aba7d65fb9ea1f5be7938a9d3ea36328eeb7a87f73d53e3afd342ffe2532cc674eaf9579fcafbf0a9e4afa38b5acdb9318f9dffa23ec244a1aeb2d8ec93bd1dfd40484f7a1768be4ff5b7b837e91dd89476884bb46357189b0bba7e5b4d3fb1cd69247aad7b2dcebacc8f929fd5e146767f0a9379d67ef5d2da0527acd60fb5))))))
(br 146
(br 118
(pk 8 35 0xa3579ddfedb7393d8aa22261f89b75534be423f352f3bf85cf4c7e64c76634e145b5f24d116bb9981db0fdc24507ce4748f8bb36e0bd7f7cd2249335f0fa9faeda09aac22efa05acdb36e8f5102334b7c3a113b71e3e9bf7c5b4badacc7df53b69df6b36d9eb5157619bbe12a3c2cb3b6aab09bad6935fefebc5ce7c4e76a147559afac54eb04e17aaf13e3c6136eb502eb556e23e43f6ae3614aa932bb04ddf65937a61cc1a0f9c99b5dcc87347b676dc75787e7f35b5171df8449bd1d8f)
(br 103
(pk 7 23 0x25cf48f78ef8e0fe6b0a4dd11c464230263d1bbe53f198e85a9a22ba607e576f92a87a3b5dea6bdf9a2a329d1d9ec2694d7c9c527615df498d7d6f5539fbc6b43badf4d6a7580a660fe4da2193cbfc6a3b9e23229c746f52657ed7153e9d613)
(br 70
(pk 8 35 0xc7d7311d9c87e170c9f46d4d30d19df8738826691d63ded57b9cc64784446e733615df2d0c958d2f2119c4cc32099f58e24930905844543315e38da797ebbe22691d31abefdc68b2290e72d7354cfef1f225da357933ffcdb1cffa8d6893391d5ae311c71cfde826abfcb58ce36795d4718dc68a8b3ee88e022b3b5db88dfa00e131d0938abcc6b7d49a11cf556bc5ead4413088a9e51611a35be195f914e35bd655)
(br 82
(pk 7 28 0x28c7e6bbbd98ad9e399cb3af6ed8c6bcdb31a394722d51d5361a1c4496ff6787e21b4321556e48ff38956637a86746d13b6886ff1cf5d5599644f253a38c71fc38a31fcd08f3bd60926a67d38bfdfa3acb51c0b31856f2659119fc9ae848335ce46151de4446c321e9e3c8fbbe2c66d2453478dcceeb)
(br 182
(pk 6 25 0x36d9e12671d4d3c88b3c8a53128f8250adf3fcbd67a26a25b47c9168d19b6b7d4c266df7c7753a3b8d6b99d788558f)
(br 120
(pk 4 13 0x408904c56455e2cf65a8e6a6aa8da26d1)
(br 117
(pk 4 5 0x24d6b454c8a439aa1)
(br 72
(pk 5 16 0x3ac88473dcc933adf0c8474413867d2a914f2a3265ea2b)
(pk 9 33 0x3b7c81644e27d7fa4c127789127a196bd65b659aaef805da917b0c9bdfaff3b9f4991dcf70e39ee5812b7be159d6a312cb63821ced88d5eef8175ad450f048f738ed117f816ef95849f1663ad04c61adab45b5ce715508968162377df2d28b0cbc223b62dabc5ce8a778b447ac2304eb8108c27e4bc5e4aa45459364d974c1cf608ac1f04e2b86b6abcfa255e1098db15fc9a55593704d9bf47535266125c768cb67d399cb351ef8458d5eb5ce47a3e7c5162559c7d45a811d578ad16ef9a96dce6a8b59699d08d5df8f127096a5b3ae98ac8f04d863b2ab1c8149d9985148125590a2c35c3961f3decb75b5337322b0c9f4aac2bd71e77b2dd62b1d63be265889154693e777f3cc240849339db58f67b9c89aa2da42af07c33cce7596b2d020965b80b3c5b4795debc4d45374b3ce27590cea7d8f98e1329fb44cc3bd609099fcce09c78226b7992054699e9c5b6f8839e0ca9e5824ae2b45a8c9a412b2253f3905f45e927c7b32422da76d4bcdea73987eb7cd2a67165f7885cc8b6a7e737eb5147ce25b11f51cd14db0e0304464e814ae58b6b514fcdb2b209cb460ee685d6cc34cdb4557add1)))))))))
(br 118
(br 116
(br 97
(pk 8 22 0xc20f103fcfea4dc4df5676aab1ec16ef1044b9c5473020f1cdb897b093717693a0527ef8f1070a539dcc234d39df9e60aa5ff3f567eb03ab4e476ef10ceda1b716dc2aace6a68163c0b7391febd44a36676627b1d49877561ea3e0548f0914239a7e8907b0240f59ab7ead4dd270683e72aac5dbfded6db816e77aa4d8fef90272ee7ab9803b9ce6ccf53b9f7df7684cb56f53124f558579df69326edb9b6e4ab7322678ce5a1d7333c7308e9374d9cdfa1)
(pk 9 30 0x122306dc295475fe7325a692dfe098552ac32de9d8ccec7baced4d9c93604b64dc1ae7231324a8a33772682f0903e675998ea0a6d8f1ed2a6f208f41ac33963d8504c9a845b36614dfb3b49aaa24177e8341f4db1e099c8e95528e63aee4126b9a29de1f864cc233a93259dc8a7305fb86f0ba6bf7dcefb0a5507ff6122d7b0ee6ccd025b39c27326bb9fb789f104f393455ff46256dbd48a9b259dce6d458f04d26ffa630b9c8c8a677e08e8c74bf9a5ff38f896eade66d8911aa36bb4bcb4db4b734db0cefb302a4c9753b5673fa6d9f735ce932d53b5673f5388264a2d14f047677c261573a9918fd3b9377a92e7e9d313ab4c8f6c6ccee20aa51bd6c8f8eb6dc7e91d192988e6aafbbf1ec1ae709b69a9b316ac26eb4faa71d8761310dcf8455aacf89c42ba884b7ffe0b8bb15c1a176de2664e4508d6e0bb9a6c94f8a4cb639ad33391bd377984a1c7))
(br 166
(br 114
(pk 6 17 0x1151b808055be7749b1d857387ec23993400f8e63f3b983e1fb1e11d1ed9ffddfe7799907c2555a530d1c237107fdf)
(br 60
(pk 8 33 0x131323dfebcfbe09ad5e27c52f29db5ab4981a39db6b8b5bcee13847b151f56c9bcf8e077da25f2627739127c3cc95da34aaeaaf412f7ea258e03eae43e1d090f4029dd277af7b1e090e9cbe42f365ba3269cef91ce3a6bbd1a5aa3f763dfc51b93bc091423ff3f546772bb0582473d7b423a77bfa84613228169a11a3088269a0585ce9eeb43be67be3d28c736d324636e6dc99977bfe98b5ee7dbe71c3d2d81645a3874bf12647537ee61773dd6c74bfa9bfdae157305585c4214fa555351cb6fb313d837099907dde72db30b99db71cdb64b464dd8f5562245388e7fefc725a058ebf526ef98bcdb6a3091cf7dc7e7a9de733906749b9cb6ff520e775f999eb)
(pk 9 32 0x4d40a8c1d2e65fbb726a6f68473444754702d85db533e8341f2bb77cc5dfdcfe4a3a598db23ff12969eef9db26e8dc8f6b8081672a6bffd4db0a816ff0aec55b7eaef895f4d20ad323539edf33be49f6dfe4dc577ae4af979aae735b8474bfd5595d9fd476bbccfb9b71f42a1111bff6c4ae955625e712e15267cf7c0b39e3c720e69bb9eaeb6e3aab0d5f321ed6b9e88d55ed9ea2a51e3c8bee2da3a682afe63d3255519a4cf9ff28f84c3ed2d9df33a63f36ce4457694d98e71d34497a04c7aaddbf7228b7fc15a66604dfe1dd28a85c93917263c5acd344844f6fa9fc95ff46267be7bb9b3d0f773d04c9b9a555ad4d7fbccc7e64db77d5d9eb8f02ca37f530aea22d79b4302dea0fb89ae7f7b4ea749c9db555bcce29a4aff04cb4520f4fd6391ddfe26a9a5e7b0685da26fb6db9f126e81117b780b5d9b9d4e2db23153fd9966dda882ae6701ebbf)))
(pk 9 28 0x20493b131ee04fe4b2d0884526e69c578f5cc6bfe21354bcdb8c557328abf1cd9c152f1731c9ce3e24fdfcc9ef0273246bf2d31f8ce7db777997a235f8bdb8caa8a723a1d02607ac3988f5a6fb9d60b04fc8f65b4651ffcd82a4082a450feab378dae73ac4c7d6f99b8d2aabdb311d353b6932218daef3957816ff3f88928e4f73dfe4f793aacf7af42e37712cf71d4bc9b8dafd77a382be6d002a41ceda4b216a34ee325d67350a99bcc45f7c22a98e85c614a2baefdd22100a00a94cd78a8ddf31f6de61f1c9571d614fdf2e32d773b4b39aa8f26356b2291f1222ffb0d8f7997feae27d136df089ee2a6a3a93399732588c3f71846e65dc971decef3eb51ceb71dfd3309bc55d28aef9ddf0ab1ef935bd586d7518fe1551e05dc23e234a6b28eb5df26edbd5dde6b3fb84ac7bbe576f53bea3ad7763adcfa3bd3146f374bdc74d79f54caa0d450e915c4a6253613)))
(br 114
(br 166
(pk 8 25 0xc9fdeddb9ee76a711ae52f6ac8d25e6f349ec63c3de76deb1dfd6f68c8f6f21d9ee68f21f63891de45cf96a3811310cccf7876eaa73496c2e27446905d2f06bdc7a3b07cb6797da6d3344d6715e27f3bc54cfc2194a31cfee6ef7d801fad19cee8b639133f2d0e45b4846984536d14aa39d31d842a7f38b2c81eb9307f73779df9c9436911fce9fb438ff368ccb0963e6331e25bc5c42a4ce73228177c9a47a047b75759c86bb9aef1ed1eb7ccf6cd50ab99addf26fb7dc8c93cd359cb1bfc95ce7b18ded10cf612cde8ce663dfcff0f8574726e8855df2685c11a372f7068ef3c25cf1809161423fe7f28c488d99d74c4a7f76d0459a1cbd61476d19a68ffa9c98452f3d8cc3e171d399279a2b268907b473ae982c6693cb044e68cc42b8e3f)
(br 86
(pk 8 28 0xcc8e514323c9e96d2f6185ce536e60d0fd0213a98b6eba234def106fb99e9363ec2873de4c233a47dcb1e12adfda897896d3df9d558e6e227a112b556e6747df6842558fdc623f3c73a3cccfe1f9cdacae111efce8f43a2cb7257fb3d4ccfc7936e74263d78b31cbf844ddc961facfde1c4bc4887e6676118163dcecfcb0b73b391d25b432124f5e6b2db9c9b7f718473e9c9b658a736cb73ace4bef354b639604544d12733491e2da793fa1d857e8273d1f3885447a6b592c942b9fd09747e26e3a992b3cb33855dd4e08dd24a9a87679c43f72b2edf)
(pk 8 25 0x76a39aff46a1c9e9177d1ecb1d0eb890ef24d692534596ff11e442a4b3b681671348726782f9ce24aff0ef2c776c38e3c3f15adf7fd1fbc233be25c6f7a623da3cce08da239738911e976c68edb8abcb6318177c2aa6cb9b1ca65848451e152da6dcceefed8956b7ca747089f68f1d77a9e8d3936fe1c91210c9cd9eff4d04948ea8cf71fa8e1d4a4eb6e5dd0564d3977fdd4ce5db11fde15268ac94b61938855f2d16145da1d4e6cf712e32688fa742cb51cff8e02523e716ddb2177dcce44d2157b88fb7d9611cf533fb8ddc2ee8a99dd26a39c42b6f89562dbb2cfe22c7b547be3893231d9125090179e39d38478f77cafe36b)))
(br 120
(pk 5 16 0x6ba7439ece5d6959625228915cfeba773898d4cd5)
(br 156
(pk 8 33 0x624419d2ae574f601485ae87379caa74a467693c9142245af49a2d343d5fae55ec2955352d3184c4442ba39f66334c7d7a9d28f3f712d306733498ae7612793491822af176c2b5cdea6a390a5d12df1dce493aab1b5e644ea669a7957908afdced7fa4cf7d109459179cef41630d7ee713a821ef79b5ce5758552b322a2c66434715c93d38b698db79e73a8e6dfbabca5df04a762b213b877a6cc5262727951c8d1645689aacfbf108ccfb3ba3fee424c91904edea45439bc573c821f3eb126a96fd383ed1cb1058f08ded75a261de86a39fea7ae6bfc909ca290ee9d29e4247e73)
(br 74
(pk 6 19 0x75b6ff0fd34d574aea1173a6908bd141a797c8468c7b44c5b515d7f875967b7dc21f79e4848c22965e968fcffd647efcfa6b)
(br 121
(pk 7 25 0x125757a8ebd4174aae7d459dd9e930a98615ca4ea154f4853eebf6b834d56587599ec71766968bf4cf3b829b12a6a38a429ff3ea50a52cc222d5b44f7960a56fb852efde14dd3adadce73)
(br 66
(pk 8 32 0xd76783e7df740a51743e2b7ab51213a8fc0fb59c482e54e7bed8690956e94a35cd8b6abdae754c8577b949ccf7414d894151abcf22b7e89567f5bec79ad9e41a74084a987fb3fba390a53dda5ead73fced67a8cf3a7d61d8b12b8bbeb4a38aefdce51c4a456cf3aabcd6a76b9cef13b7118a475c15d4d99fb9d54e7bd339849a516f894e53919c516f53cceadf393983f96035687e7d7fadf38af1359320fa8ed52088c5612af149e4854cd545a8ce2cb75adf151efd6cb93)
(br 70
(pk 6 23 0x1fe11bb8f77ab9ff7bbf4f646e74d439a43fdb2a82a245bedb052a7eaf507159da936a28b)
(br 98
(br 166
(pk 8 25 0x5b471c8e5d2713b71ed992b3e2cd4e5529897e99b99909cb1c047e576777b5ca3bb2c227b394f2fd1fbe534e9688a83f07e7774fbbe2626f2aa6bd4f2eb299149ccf54e2dc265d184b9c4bdae73ed315d3dbbd4fdc2237dfa6ccdce553dafbf7c78468e537f231eee54609237d29b2ccb75a6d46baf52309689c5471edcba73fb3c5674cb3028fef943a5f470a8e46f397aa6b99cf6733be918b7bc223f08dcbee2d2b3cdc4a3a71f4e74463fe43f5398154715d31f27f7391614db3d8eb7da2263e31047b74c24fac7b3cffd12abf475a42b638c44b0afd626093b0c532fc49ef6e0ff5cf751bd9367763a68864b3d8fe795ae178f8e5f40966029cce7ced90af6b94e210c7674d21f)
(pk 9 34 0xee749868ce531e74b44ce514afd4d98d75e2cf4f487e42d13267394cf455a2a3826caf6f9dd788acd1a61ada7bd56c2222db8557ee979ed9ee7f67a6b1c2a9f87e3b8b5d24b8ccad46cf2147d67eb0928f4477a3815a5b347c777fabd3f7ca3f36d1096bdbe13d2eed275b97bc233e3b6a39e4cd273fbf45511b43f59d4cfa722dbbcfdc9b73dc956cdb847cce532b3b733d119e7b08896fa9ace79a1eb3cf1e08148cc41acf409f49707c445272c7e8674dfdd07be3d9e9ac711a998f67f5ba7bde6d135d599c233acdb42f5090ab371073de6f34a1ca2f2df4ce25d3668f9f5a274e08cae4c8ea83aab63de64cecf38afc1f391dc55332774d66e21b9c972308c54251d6d26bf6996fcfce2cf26acfd687ef16a8f4e22ba5f9d645eea6118fe3e3a4b5d61cf7bdce7c567db2bb388544ab054b6bda77d3b3c99c6dfbb3dfb6fa1cb))
(pk 7 27 0x7c9596b3e99d71f20f33afcebff07cfa218b042792363c222aff1e573af159faccddf63e594cbfc747c1fb7c15a32d47c5b48c8578adf02c9e9556749c59eef51bfccc9907c66823f0a9d6f2bf3eed997476887d8ef2fbcfe1745ae9ee153de2d84840f72d6eef907e456461da32641f208fda2c73e89))))))))))))
(br 86
(br 112
(br 160
(br 74
(pk 7 21 0x9a059ddf64d9b03222f17d91a0500723b3c999d55f2e70ac1e2206695377bedf223891277433586dd5ebafb3439b11d86ab9dcaa237f106f157978a3ceea3732230548ed59570a5be846a21506f3d111e50491caaa6bc55e2bbbc5642eda4536f2c132d)
(pk 9 32 0x5e326a55914676ad852a915ce66421dd74a2f0b8ed04eac2255bbe6cce5615f33a7e8ceaf7f090aadf3ed6fa3c7779638bf773bfb699e8cc95a7ef6113fb31edbc3f4bdde39821d12413b0b82bbc5d44d5f9fddc25df5e749855b8ef3aa1d2a13a08edab3ba69bd1e1ecac2a21772dd558ee6ab4337bbd8e2367a3b9e530ae92f147823bc6e8fe1f8072ddab4d21079db79e4cef7da6afc776b1b5260592611c0912e9c8fc86f467a0cbbbc8ee0ca3df6999d3f3a9483a5e171e533d4149854e906d419ede2c787e156aef9ad8e9f9573cc286606747bed86f13ec55f2772371da88f9363c47a0e78f69a2b1f9a8df96ff7cf255a65a05dfcee3a3b22a09684c9b013de374ea5178cf76d3f215fa838261072df82158ab3c8ff5095739ecaa4dd361926f1bcbb24d6c15171d85d9326eab096e6b397ed7ec7bf8800adf04db62df3e2553dc935124d9eaf13976c7947484c3f15e38f6d5a9b1e09891b72413095e28a6ba3c5e2098ae72bd9bcee47b5e09e4748ad6b3f9931f961e59fb66785413771e5d07cfd7e7510d869a47))
(br 135
(pk 8 17 0x53ef3ab1e536a77f9c1199d73c5ac6e90911d04f2f6b5163f2c5a380c1ef20023bd2b32093f88a4cc679426d92509add3990543b6685966306033ecb425ed3ca041382c72dc25b5cf332d6350edd7cb5d242e9331854575e251bf9919abc27ed35f26b318ade68f0899845ec3ded8ed3f5a2fc33bf96c3335f74220abfb3db663f388d75ab09e4f59a3e59b1d271d4d120963d357e79cb17ed6c6204d645ea0b5f)
(br 125
(pk 9 33 0x5fb577933955b647e38263fafb1e63799f656bc435724d5f9e3fa8ee925b40f126ae682ef27398fbf35a5110263cc2ac9f32af3dacf42412ed267f55336c8afc1316d9279659991ea0ed44e64a0fe6be79e3c2da3ad457de294e0304c77467afe1562dbb567c4aa5b6da83933dd111b45b55e53591eef6a279094598cccd5e6cb0aa10541e72426dea2302e3cd55e5319ac18c7ed8bebf5366c2128b390ab266c77427b48529b6c6b40d1a90d301354433ab430f4237a3dcaaae5d24cad7802a58b8ef851a05dce192ae5411996f00dd4a091ef6bdb4355dac173da35576a5aece52dc966a9bdae35832f1ec2eb63dcd1efbc17f3fa4cb1eb74439645d524889f11b575041af626e68926f391e66791e7b78e027ea7b7f03505965a4799d317d35ab73bdb4745fe64f2c7332591e1215216198ebc1f2d3fb4d4a03dbd2dae76190ae9005a8bb24c69a4b3fbcc84954da4426b3d8872d341863fb34b2c7f5f33619f7fae73d41b93b)
(br 165
(pk 8 28 0x1f6aaba12cd7c5aef69411684b58ccfb3bec7b4b2cd58838773682ba24e949a8f43043ef7c9a44ab7326aadf16dd05d46656a5e4b095d411dbbec28b6b43d5813af2bc54db2b2bd9e8d7de06df82dbded4db09699216ba4d294ef3bfecd2173edde09a6d88d276ba85160e9362f2442d43a1aef43b3c9221baea3a7131d4802471f2a58c2afb48846a251e2dcb41531ccadc70b525a5ac5a95ece645623b436dbbc92851615c9a8c8f31b1e99c1a4751942cb1aa8f25afdec40057aedc474133d686fb0627a45763b0888d56865dbf46d7d82bbdbcca6cfecb3431ddfd0c9253db8f04e087f7046a900104c6b5f24ad3809a48fef0ee842aef7b48f3a88677afd780ce08cd97d05db5b7241e8902d2726ceaf600f4d8e568bf5)
(pk 8 23 0x6bb333d6dbcddebea68b659ca04abcfd59a4cf463d7d9f7adf7c90585a9478af5f451ee6cb68769b4122d308ff3f517ee8be15cb0bed2749d3be2cef417b536af3345ad122bc0995bb8eebedb77c2bb7d67556938edde5795e5682db779bcbe1db3895f997e65d6a7320bd355133a4ecb79c9c919ebbd26b38e8ac0b1f624f67ca9322f530b2492696bbba2caad6309848b0aedce54d9b2ab47955ad1dd14aa797999a2c72a2cccb6e7cb4219a9ad4a2ab0aa126e2ceecf3183)))))
(br 97
(br 125
(br 114
(pk 8 20 0x4d0dafb087357c6f687f27d9dd7a170a9ae8d048f0ad18ad020f379c4a3fb7305cc4e44f1fb1dc3c1af97798efb5f29a4c1a72f9814f447d7d26ed0167e2764f4bc605a4f97d9f67db5a992c7e0d34f7cbc525475e389ca13be2c3698f3463b98790b370da7645f7c9ad277d4320d30f94efbcefaf22d35377e537eafddf0787a0b0addf921d9db8787e72278d7907bcef6277e3c9b7365affece919d8f159343dfacb38a52041f2727468b34b92f7be0ab0d53a5e5b902ef8e7a9171cb9677dc40c3ade7dbbc1f365d40b11dfba4d738d3ef1e34a6a2c05be281bf95)
(pk 9 33 0x4d18c4d3a774c3bd73ef1e4d8b3529b833584dc741824eda8996de6b7fb0ad1ae5427bfd852b1f7a9aefc1bc24ea2cc7dd16b912fea7da3c73fe1d8a8e7e91b61306ae0cd6bf61a37783a699d42f04dea325c93dd6863a4a65306f7d160c3320cb7468fc978f9058bfc5d312de3e66e1a823e57c516ff7d39623ec7bfcb5743f077e0560b5897de1db2dde8ff335d2f3cd99539cc093e564db43614d7c8da797b42ade57d2fd0fa7bf2c4aebd4cc91ec75faf849c49e4d6c2ffa37eb1c56a6715f9a5ea9a9433249fed34ec955740a9c3f390efbc566363b99d0804c17ed30a837dbbc99d8e6f5e2955f9e5f2ff11f823b5e27963d189fc7d69ad85022b7313f4ebcbad7252d33d5072dcde7749af58f0f025e6667ed1aea9acdef957bbd8e9f3b97cf22b7f12772ef7f3d9b338bb26edb25b08ff3e4ce4a9a49e99695a33b1d02ff3fc4f467619ba7136e0cef89f03960e66e9cfb2b40a6b2c9485ae5ffd0ec12e6ef0ac110a9c3d7e278d6849b2b0ae8cc7db26c56242ba7cc9df0cb1512db21e641e7f0583b05f49df278685c665437ca54efb79df4265c09ac8fad23efe0f1597dffe6390ba9afd04fd3a4a6f7fa6bbc9))
(br 230
(pk 9 31 0x188ed5e6f7d21777c1a8107a4d8ebf3b8de1eef9364cf9578b502c6bbca7698eb476aaafdf64f04afe8c4276cf2f9d3f8a33b7407ea34a509b773a121dcfe7cad763b7da0afcaa153b8f2421af45b322ffc1df5ebd167f0681a2872824ec125df281578266c5da5eba4b23d8e7745afe9902210902c9e757f961d0b902f96aef53578d64bd4ee47824d4ac17a721d4cec067723dac357c892ae793eb447730edf263875ab6bf649936781dfd89664f833e68c422b4f2be2c4f77e59970ebf127ec9e066945aa840b45ff6241ebf63a4c9ebe27889e200e56e658f53fb5f8960466ed4f92634c7b4a1cbf5f28d3d9ecb45fab905c6a35edc7534b72a85fec9be64d9f3794c253c938d3ec82e417a60adf9fe796f28da80b9a3fc6831ca3c76a48ed6f421c8efd946929e9a1e083989341e380ccc84c524bea6b46a174683c0ccfa33f84b5c6058ce356f497fa50beaf43b951b5d91ff23f)
(br 215
(pk 8 21 0x1de1fbecaa453319ad3e72cd765a55cc4d8d57d18d71caf774580c1782429577a7cc792458932fecd24f24d799694be2163b51693efcc73bb3c94be6f3b5fce90e6239fd9dc9e552d1cd14d29b459987c5854970b83cfe7317e0f069edb34946cd0e03422b2f92be48b3487ed4675e352f933b3725413bbd4b45fcb094dfd92aa7626a3258e998e6654fe8f9cc9725a0b5d9ae38745cf5772518ec49b3a0f03199823b7133b85c97f633277b3844f2e4b9)
(br 35
(pk 9 21 0x391aa0b1539f75ef32dfb73d85c76f96629b3520d19d3b70fd46de1ed5e1e8342ea325723b4ebf8fe0e9df05c9e7b73561a0bc08e7e4edc1ab47336965794752f31950ea1d166f2d5198b011bc058e5da79532dfb7115ecede1cfb9b05c7e602af2a8c1a24872596e03eb9c924ea5424628a2d69678f6d4fa49274a198bbcd59f3483161abf849996d7877cc6abe391fce7e5295e491d7f2be68756a2c9508a694845bdf799155e5f29b5c78b4cc939257b56bb37bccfa66a2e0400efe877e2f3254bcbed76952d7ca04de478fe348b5780603b98cc7e6a57b120483252af934a2d9e06e4812ed1a2c8ade02b276dc56a35d679c5273e2f32f914d5f2fe45947b6aa12924eedb9691493939376ad0e9af30fd162b438e3993d2456539a39b307407fa4e4b38af1c738708f5dfb37a6b5df49cd974639a2857332599dedafc4e53982753abd25a83ab57ccb2df308633ef8da5a925f2f49f736939f6fe02d14779c9029cfed851a797568cefcd1ec0705e5e5ef9936de37c3893b)
(pk 9 32 0x212f8f32db9a9d0b5d26a6b00a9fef3bfe90864b326f1a99b49e716298349ef8e4162ec8b26ce8162417311d21353f9f4bec3d8e3f3bcc773f2033322a8d254d78884559e1ff33924251abf49be516cf6ba98176a3f7335e6382b19a8d9e855ae926be93856cc9f16db94d36d6b2c0b1814e403890ed9d7f2402ce9ffcc4d158963d7ecf3b4b48fa639992128fb1e6f21539f146e4e52d334385ceefa41a6f1d7e9369a519aa88f2fb48753d160753ccf5a8f7c5dbfcde3942c72abe9069fcf365a6bedfea65593349df668b5f8ccad1992002330f23c1934bb267329293bdbfdfa420ab925abcb58e478257d9e269cf6e7f3d8074a3ff51fdf60f63a9d964d1324802536ad9816729542bdb27e5b467ad6715f93eb48f03c549feacf34914a70628c1b2f1e6a333f247c8e6373)))))
(br 87
(br 165
(pk 8 35 0x3bccd4c2aefa4e243f35bfc7f5a4cec4ce95d6d8162de316d388e4b06a6c355355d7ad76e6fb06a4d0e77c7ef58261b8ddc7ffd2839fceebc4d64ddce462dbf199ddc612947149dcc8da12f547c46335a8411d34f45a8c5b961edcdea3fcf8753cea2d876589f605a313f8e0f6904827ed464187665fa8e2c66694a43d3061588c9e1dc4656fe69412565ace4dd4e4b87627a0c4f5cc1a27b8e4db58dafd01a7d89bbf0d963b5989049264f0e71a3d2b25c9b0d25b5655d7a5adb415d3da7e7493c94e6138e7320c834e3bd9c775d6913f26d413967412f91dc8e9877eefdd1c9)
(br 175
(pk 8 23 0xe6873cbbc6d638d4bb27dda031f8d508d4f69b57c9bccbe3bbf8ee9f8bb315a71a7c5dd31fd4c3f7a933bcc0d464374c7d592936353b5d55c5ac41b8ee3253d96785e3d9d9763fc698143b01439bbe187f0153c2ecda49d31b74c0c7e39e4c941e6205eac5a5d931b68c8200f4c4c91248bce6530054f79ea22d421da5e58f228bd6afd05e60f0693e2c933bed44743a3ee301c593699e4be49531243aec118512e6d216d365a7ebaa34d35a2d048441cbf32fda996c4f234a5079fcd5819c9b87a8d354c77823e29e17f1cfe9fdd3f1ab8ee94a6248f9dd694e5e1eddf0c935335db3995fe58e65fd8c923)
(br 135
(pk 6 14 0x76c77feb82698f7f8824be1a06ca9053d799340ced5796b1c1a6b3db118fce59a91e530695176f91ae398e949ebcc279db1cdebe1d93dffec3b3171a7d4e7387)
(pk 9 25 0x38ddc56369e5fa4543818fe2477229fd2e73b3531cc919d8be1207f68b1a58ccbc78e534d9c4b0406a64a668b3fa0b50ed24969531a2cd6424a66c325cde63e623f24d463b5b2f8df49dc6bbc5fabf3304c3825a1a7c802f53349bfd853bad18571bfc7677337b694586a25041b4cf50ee9bf83bf323bb33571bfc2546f68b659253f4c1dd3fd0ee9c8fbc77a296acea745bf4d27f16fdd5c5331ee9a4fb5f4f99bfe4a8ca6497b5399afcc734a67f4508d2528254d6a2c33090698dfef68b6b002bef0d1a690aaf4f2c713e7c9484e516a5d2f10ca7c6c798ca6d4c362ef5e26c91fd4c8a71ad27b2c0ce3d724c7f2b26e9a064b9ab2e488e4d08f5d6c92a6c4c1a2393df6a1bd97afb37a5efd2123cc29db86c7126bb0d1b4e1ec8a09a64296e0d5b2495c114efb35bfc9efc6f586771192f362f48bce23097dd1924564f98dfdfa6a27a7d269a6c079639f0daec56634526c8b4604e58251ea36ba6d27f67d3fe519aaf5ab4da4c567f11a7dfe5a09921550c6ad27627c1a4f3b73b5d4e778773))))
(br 82
(pk 9 31 0x5ecefd6ad7c2af572d7079cc732d662796bba1dfe1ca7bfcb41866b575ea3b8f13df29f634d01e791e1ac8f0b8f2af5546d7e9caff3ab5d34ce2c8a2da603cb3c849b3b93323cd6153c9ca948f8e42aba0ced02d9ef93338b2cee638165b9da01ef126a3c63be30e796a4d4f8de3012af1674d451f7318c8ef539427c59005fe733db0a1d9ad2a63923e1c62ba5b3545b88d2cb23c96ff38a7cb41e5d81e8a0c4793c7662a322b2cb7bcb39ac8a6b2463c1a52ff180fcc2fa1d34730f1ce3a9b529f32d59e49409ad29f1924cf2c09b8c66bfea335d2fa9a1f1e254794c1e4f3157bbc964797cb4fec6332ff9867cc88f06e301b1a9cf8fc6ad964a7c535993c61528ea2e9a7ced3484fe6648fda609f3393ec6e311fc7733af177cc45f7c4d66926e66d44f059cc8f0687e72ff5eb516a77f1cfe4f1358e2d4ccc9b718cf22ae6473b50ab99a31df47d8cf25b3123d778c1d8fa5ce3d71373b48146d2008b6b5102dcce7fc78638f9478fbc427a3cb1b36e4b8b6ed0caa93a2dc6939a4def9f11b40b0ab5d8f732a676bff2ce21e4cd0038f4a53319c4b662cb26c5b9c8f7f99f988fc591f4f399e3f51c69ea66f46b1ccd68323)
(pk 8 32 0xe3279fcee1f9c9d484e6232d9b7ca4e3683caa334da3e459a4f213cb1cc672fd10d7a7135b0cbe7c4722578b3e7d75968b08d737b0348ce4e6527559ac72be2fbb9c44515fccaff199694c7ff59e483f9292c5dc98a5e6f5787e395f7db1e7dc98e613347b1adce19279e6ad86d2186ef278d16493b91bf4f2d461448343f119cd345be25b67c457492ccec31c8fdabdb4430e61593ae0a959278c6b3e5b4d0e07e2a29ad2325d74be65c9f3)))))
(br 118
(br 112
(br 100
(pk 7 25 0x93aa9ca587a63cda7326d97fa65adce7770fc9e137c809e100725fc9ccb93999b31eee30f32457cadfa351cc722fdb013c29bf50bf3fb398f8263cc784dea77de90e93b84deaf9400b2e68237a84c3ff3111c8781fe3e4cc2f96b1ce4f618fa67)
(pk 9 31 0x2e63c7c3ded93d85469a0f36c5499c554d2b03f1e2695917323f8402954f69d2f6d58ac8fcd04d37b64cb99d8f267088787a420e151e7a134cce664faf6d6dacef69029adf96fd7919ed1ec3e66454cce4c83d7eaf40108936d59156f87d3499579ccb996d02aed99dd22883873273689be76d5f764c2abf5562280a4c949b682112b1f86b1f0b6a7855472298f34cceebe047cc999cc5627d1df9ab1e1fb9dfc2261f8adac3b417939151a46cd112df6dccec79339ac0f9b1cd3126d8aec03aa93c5b40287e6d8ab1e9ae77993388e58db9a127d52ac0a913fcd9ca339daa38539ac4c573e84c737704ed0d26db0882ca41c9b7349cb844d9157604d3677b7c1fc274ce4cf4fa935becc2267677984fee8e8a4e61076acd3cc93f599c83e676d5e2b7caed34db1d3303ee452729cccf420fbd21573385773f39987991d264fab384c3d24ffdb43484ebf1cc75f1ccbb4e66df0f04816775e9f51f01644bf8f309556f99be4e52f87e734d79827966b0e671f08a41e821fb7a5470674d59cbef6dbff5))
(br 117
(pk 6 22 0x3587ac5dd7ce92567ce45f930fccc45424faa93d69ae445bf99e7744f05885eafe04c0f9f7fa0051f556b7ce90f12f93c8a561127b1fe4c73597deaf9bf1dcc7236a30fdd3)
(br 97
(br 116
(pk 8 25 0x24557391bfdab398e75593773272c29b849b8758a6ce7d5a3e1702f37da4dd564daa874343ae679c09f6241e2e57f89939fa861233980523e9babb3b526f6bfd55bd5bcf57284134618a8d55c7c76fc736600646e74ca6709ec5cc8adb897851a453b902a14dbe5ab05db6dc8f1cf3550ea6e09a3332fe98f96ab07509abbf72c78a81de742215a15732fd7ca9b0afcf698a59990affd7)
(pk 9 31 0x1e2fc74abb9a7f3e573dd0fce4c7ff10b57c9ac1feff377475e69a564f1ffaecc73616db5d4e3b2655e7d0aa3e4f2dc0b358eb1cfe450fe8c3ed578fdd310839a999c890bbaf2623393500395ca8ea6854254ab076263ec73ecf847f7a4e9c76ac20e2abb49e3b5987a55e35a677facef57b4f9c7bcc1ed4485688d1f77a1773469a49ebbcc5a46771d1987899df42a090cdc8ea6d1bfde7b6058ed4d7fbccfec79f4463a05affd44ddb5d7f9370abd5478f040966f94dbf49b93ceef31d7fa69d27363c2b2302e9b1cebb70b8ec0017325a76d469f280702c2a1f88dea49c7c52626efa217bc723e0b358da00083cb43f73cd3f8e77b1235aab732e671db512a8b5f42a1f933afc0b07fe853edfaa4d2a7b0fc81567267732bf26f4c055f61f84edaaf34fee72a9ac1e4245f3108f976dda0c6673b2676d7b4ee4ce853c7768bd5e563b903d4d99fa6dbcdff1cf1e35b50e9b67b09231377266686664996bb4fb5d1a6f35fec753f090f122aa83c1215c797ed41573174edfa4b9370fd2f0b95476d72b3ffd183))
(br 87
(pk 8 31 0x18f8e460597f3677189fc7669eb5e451dacdcce7cae73d78c5204c48c53387e67a04f1e7d7f87acd958edfb11900502a702db6c7a64dde663a69004faff63dcef53babdc66612be3fafc3c3f95846e60f4f3edac2b6a71b883b4f379cd5ef565c9dc629579c9da2b9ccc0a1d776db9df2691778e11df836898ce31d893dc4234d931571e3bbf8ee8aff31cc793eac1e6a5d3522bfc969b3bb3399ded6b426397cdb10a1336c576690fc52aa36bd9c93e3e3efab511db8f331279aee47fe45fff3e4befe638ef3e0ce9ac28da7f3339083bfded7eb1ed649ce46d0f1229acee1e267710aed33c9824f94cdaef37c9ad08550924e8c1adb35bcc3773ffeca37204a8c8c85733fd172c2684cbeaba4f8e1ada7166ddccbe4e461bfe7dade64f0268437bd8953f1ad)
(pk 9 48 0x2ea1154302edbb567c5263a9796c8fd567118a4ce2059f104cee9e2bb27b36e4cabc2e5b37833b56bd22113e4c54d1339c00bf4936db909bc06f8846ee0cefd6af6d679a8ce3ebb49b3a57ccdfe3990b5a05ce6bad24f8c934df1c1f673237542a314cb5c0675fb7eff3ec7ee7539b6eb6693c9a5abe4563ccf2c23f31584dcd67ea689ba6df49dac2ff9764c1a06fc2af32f9fe565fa2902ccb43c17a6a45c233a11d5dcf5ccc7d9b7073dfb231d117915326f3fff4ee2ed8503e1e07b1dac0a8260d36e6b3dfb5607e0d9be45608caceec29f5fc6baf7391f5b4603074197d3eaf754570ba7ebd0fd854f359c44dc57fe01c07fad5b8c6d03c732b4fd276ace26b63bf89bbf42036627bb98ed221cb73be4b5c84d9378f9dd8a4ded38b516ba178a4814cd09cdd523f5e721f81636acee6519c802813b5c6a32adf9fdfa0f5bec79ade6e76dbfc565bea08c8442fef90aa3f7ee7718ad3f6a00675777fb601c00138bf54f3456dceda40edb82a520d205176c2b5666ff6babce43f3e5719fdf26af37a8ae980deafd739ad5e7273719abe42eff9f58e15bf1af6ce5f2664f57adf39b9ce2f54987de26589)))))
(br 126
(br 125
(pk 9 36 0x31cc67b6d8ab477551ac75a6f17672637f9acf946d7e89e1e0ce1741a7abcc7269fb568cec3461de8df6f30baeb1dc67bf57c83ded8daa75aa396c7662c70ab393b519d574fd742e0f661f37eb584bf66ba637f73854f56dba6dfad5b6c1e4bcccee171d3b6b9d8ed5926ff1dbdaeab0a7bd4bbc67fa357a7ef99a51dc6f22b07b7fc2fd3b4aa3ed1cf95fbcae8efb63bb923fce150e5fb8e563fafc162fd6d78f6f94983db7358f08fede38301855d523f85b6979dafb57a8ec636c930f5fb0bf5271b40b6ad672bb9a66792d2da7ca7e8f9ac2a7905ddc1363cf63db955e2bf5f700cec2e6db1332ff0ee179ed7d05b7feef54febc07573ddc984c674069e27fda9da473a680298fec7cad6dd072008b5cabfdc9beabc4f8a9c6f7693cf2a3719c449ea28f0baa05a17be48fbf0f6f2e2ff0a8ff5acd8f0927a6b9df618785f2724f3105c749ee951c765ffdb5163cf97dfb8e59fad7a9f6245b342bb663cb0e9f732f6ce46256ff3b999f75e1551a8e715393dc70228efc5636a8e66c207bb9005f2fb34b36e7157b5)
(br 202
(pk 7 23 0x7dfcf18c2bfcf452a8ecc79f0aa4d4ea33e68eff3e99b44094507e787747c6f528d9946ed23e039864c9fff8e7ba2d7f39e936accc9e17413e8cefd36aec66d1b7c5ba7dff47799ed51e9c8ffbad33d477118cc72c51bfbb9a20db646b5)
(br 139
(pk 7 19 0x729ae77e9c5b6152783c740b3c98df2768b43aee226ba34617b903c0f613ba4e05afcebd98e63c2fcf15dcd3d42adb3ba6b0f542d726a0142a7949b6deab3bcfe4cf35b1fb877754e5f6fe7f9ce89844b9f8c060f5784b1cb5547dfcb1c20e933b98d34f2ab9c5fe55330ab6c0d147d19ada7)
(pk 9 33 0x356fb658b5cb526ae346bf559d0e2d7b585a0e5b5d07a6a06fc638fc3bfc97f96b49fabb4d16d19ed7b1e099ed2bb07b7a55e09fafba9d98fe2a79074ad35aea8387f5f847d279ee5ae5b60f9e4df4731887cb5384954d661af3b9eb4715c756fd96e41e9ac798c2b3e3574727b6d7e74397c8356b88ff6ace5847ec71b41f869c55e0f21d3c73471c8963c5fd7a9d476593fedfa79319fc7744d12ff6dfa0f3f9e54e392da5f4716f39bc9368be47e813ef099734cb3a27caa6166d585cfeb44854c7466865607a8c0dc737af42ed16d802c3b2cee93610669d1f1d3c8ff3e716a2d0ecbf73ed36dd9e9324785d67367e68ba4ed2d6d7734434f7cf1359878cc551f3519bf81e24c6c73c8e8301366fd7f9e40b63c66173f9d2ede8c5707a8ed1318ad1455df37ed486f0ca8eff7f3b97e4f51f2c73d930ba9d8f5a9a810a99e8a0ee79c4e96ad8f76eba72cb12d11e41bd456f3e3))))
(br 146
(br 106
(pk 8 36 0x459f446d49acaeccf46d7f912193885db4a38ce37cfce217a45ff1f633f823b74cbfd71b6e9531d92ec36b955cd9e2fc8de4d747b1e13c8c3dce6d873b645683a6fe8c763a62cf738abfe79211f81f834b6fca37274a9ce69f8aecf23d99468a0dad6db6a1376d09cce515c4716d2d27a9d05ce6b960de83b6791b596721dbf22cf61451df989159ecb2d9e4fe2353a08da9aaa7b4fa85ce2a45914cdce6a712102d962403c43ea7b608f6e3ebf6a4e23ec69125c9fd38ae6b67b2fd49b4d4381e3f2288cdb47e8c47b7c63754fe6279e3)
(pk 8 33 0xd75a3591ce5db4128c3cbe6983f5b961cf68c8c8742aacd77e7387a2cd23db55ae1740be56afcd2735333d3a4f6d82f6abc8f07b3185aeb502af450e6a6662bb83b66b5782734826ba8c3f5f88c74d3b67c53c359cbb6822baf1267578910bf9961f8e94c8d34feaac249fa8ecba316d02ccbf935ebd7893383ce267af6bd48f226da8e69459154cf89c499cfec26b20df99ebda47abda88aec6409af47e314cf67d28bda882635b933704cc6cab3351ca2f816a56adf3f933abdc74e539878f3c53a6a1e671fc271e416d8a8d6cf43bf139547117a554623a08450e23a5596153956f864e28266a3308936b0dfaa6db6a1ad474f46a32b7c8a1527a6afc6bd72b))
(br 106
(br 107
(pk 8 22 0xf3d07473c74ef30feae11bf7fa69c7f66a29accff1d5399eb8cc728f41730e5ac23b8dcd9e4f38d36a67139c78a799c3a82290fd35ee7379ba4d739535d416916b8c85ca798a8d7ea0bba726b335394d6c79a6df931d0683f8749ce51851fb327822762cc2b189ee471fd10beccf9c6b4d49d97ea1d9483c7307a68e643d7ee4c7ee3f66d32fdf6d4428a0ba9cb4e96558ff7d1f94303c648afd114cefdce72d184546f7f3db)
(br 70
(pk 8 24 0x218b2daae62460d148e87e63bcbdc42ff390c9572122e4f7e1fb546722d4ea3d723ee61eda909c48f6b9e67e2aa2846f726c591547ce23d19ded2138b5c0b229a8e2421f8f0467945b1b1c8a47a8c853449ae129ac7a4cb446f738b324e2231f33c9fb86333e3349383cf6d6a75ce63ad24fee3f123ae1323b467b53aae3f19c6703c48bf66e6089c5b370fcb71541e5a1346666a459fed8f29a0f6bf1946f7334d079cc8f0674677eadf26ebff5)
(br 120
(pk 0 0 0x0)
(br 170
(pk 7 36 0xbf3988edfa931d15b726f3419c5749d850959ced4673902c32e658e7da7832f27d399bf05c119beec3393d4c65a7422fa12198b532fe1ca767b61108efcccfed4128a0f6fbf75e29b0fce9439ef7e5b8654fb6c331042f1123f70fd4fb67d5e27c5fe9b9a12930f0ae12a761adf4781e138f)
(br 97
(pk 9 36 0x6f02302e9f1e7f3baebdd4ce90045b4c7a6d3f535d730683e478aae4c7879c534d5ea264319ec75753662465a51aa9da059cbddce4d7a890a9e48a1d119ce5c7c796a3dda954ed22999ccb43c154db9c41547c15f89a73eec66726e0f5e23edcec77aab94c48549e93319a72769e5fe4010002a7079da01fd4e79511f1767b0bcd0abd4ed7e937200955ceff8b04bdc16095a463941efa39d56bf22c0ed8d74b49702c8cf5a7357e792a9343cfa47bffcc735383d99eb0e17ee9395673e92e665eb1f1743e459d3916aa91f332057ffa917671c96d5e4e22ce52cd51520c68ba46ee1287a319bfd16a3d73fd4dced455dce156b9dd1a57673398b07a122ed86d8b9f4748fb90a9ce8d3f7382dbb7fe3b505987ba376e5b9f5350a3e95448cd8947ae39873c8f5238d1376dce621e7aa1054ffdb6a63c74cd1b4e2ea5e6b7a8d0b9cd3146e51e3f0aec49c5edb935377bbecfa41725182c69fd16df946db74d1f917fe1f115da6e72bf4f646fb4a9028343f395076ba1dff4c117c7ce6bf79879e7ce5fb52fd348f4245dbc7)
(pk 9 37 0x7e47b30ab1d960ffd5ae6dad35d097e427423f6dc45a79a115dcee903c3ad224e53dc73d6595d83c3f76ceefbc767a6a2cd3ee7f1076c49b6cdd29f91ef51376d8c1523c9bb99dee5bef7f507849ff5ccb7ad336d14bf41a3399d2ee6017db3f8daa3748543f73c787ed1b2c9b738aeb0a76a83bdefdccb9cd6099a9a55861ff7ea68ce42854b6e74598c1f302c01d8c47d5541cd40b335323d3f7f855004f73520098da1bc822f63393dafc3cf309c0f7c76c84579485698dd510e59f104dcce67a6a1523d3f73b54083ed59f6cccb9cd518e7ec2cd33f72d35533f9e46a84ecb212da4fc8bf3f5107dc1ecab2d754767b6a54d2f42f7da8c1392ee61469e28e3f354c45ecb1556996f263b9893c126ec63b879f11f6e6a0e4f53475b41af6bd97eba7b393b9e4c6a60f97ed8f2d48e3a4e667aa0e8b0c622f9a01cccd2cb3902cf8ed9daeab1c36e6b1b2fccfa248f9e71e46a7))))))
(pk 8 33 0x8fd0d8ec307cfb689fc96fd1f9aa3b9d1c76c5221cd57d8fc748f394e269619e6fc07ed98c839e77f719a9f523e449a4e563afe983f096293328d091f91e7483e4bae9dd4cf6208ff6d99e484cf3bbfc051d2b0cc8fa7af1ca824ba8f1c1e2ec1391fb663354f2d48daff65847ce999395360f0a9a58e3bfbc11491e677e1595c2fddfdedf01fb6258f389b6854eaf2308f6be36af5228475cb413))))))))))
(br 86
(br 221
(br 135
(br 133
(pk 8 28 0x10b06b64051a2201c121e49d5d2f378dbbde666ea865d41bbf165cd3e224dcaaef07b1d1a125f96e8c326f3bd9bd8b709b1a36c25f6ac326f5b9576e2f5ec34c26aefc1eedece2683fbe9c77c93a37b6585c32c266e466829e2c8a21965b90f49e8583d84f2e35346af58e129a6f19d3c08ea4f93ecdbc9e27869d549bd8de8f27d57827275526e6399ec6c336fb38570d9a9ba0bafbde7e394be9c60e364d4049eba7b345eab6eabf79d8c78da8cf75b2a8f78e7b7be19066348534b48295e647832be9398f7e353a90994f2c2c700ecdd274d55cb4325f5d46cf93cc7e316f6733f9)
(br 169
(pk 8 22 0x1b3dd333278be0cc2cf34611bbf5e7b8ecbef89f886d054624821ee0fb913dbd52bdeec482d53dcf886cc65e0da69ec9e3b7552c5df742d2934bf1a6f024156ea50cdf0407aecca1db3211a18904d3cb085d4e46c657171946f74a09591d99cf875f757a7e346363d4e3d915f218d77f88eb8f10d1a729aaf6d9c21486ba82411eceff116ad8de96315d6a8fc68dadf8e6216354d7dcf8835d4c4f74b25823a63567208ccb79ece7df4fccab66e6026da9f88e8d59cf6bff68eb4e4225aead9ca7a2988dd36d66e23976fdf68d37885886c5fb390ba733f3)
(br 163
(pk 8 26 0xf6232a3ab14d0cb8c4ad7fb98c0c7b824a95d4ee9752a85baa63de41cb2bc0cd65a2b77907f14d536597c8e1d60abd2bdb82fd7de8f43ac177a569cbd2bdd53f53a9a3c81205c834be363aa99ed6c955786dbc68be09ca193dcb6ea2391e6f218f65d41a61b519021ab73bc43617ea991e6f415d19d381a4e0f2786d5e9edde6391ed5e15d37d19d9042bbbd05dbb1f3)
(pk 9 32 0x18e9f2111a9dc64af34909469e44546aa2c9e44342de6abbbc6d5e04ede926a8052e95e544327e9e9ca40887de1b15a354ef338f3d897e66923683d27538f2fa456368a20f49c85ab954b7671579579bda23818df1a22fa496af77cbe696779a357a5b0353bbcf2a393040cd53a5e937a218dafdde288da5557b98757316ccccfc56d7628bda2b92bb779bbc96af4be9822c48f7d2f69754eeb046f532a96cf2495e8674a8a2f61299a497a0d74b54e68edfdd01037370055e7b3b079b7d9cbe06edd3f1b3abda825b96c76cb25abc8d7b19a0aa92b1c25aec8d1ddea5434118884556f4f69e5fbdc239a8d2dfc82188d9a93bd658dbaa4b29ebcf63690a3d80c6df491e42bb725a0d306c352f278f4bd4bd4daec3d7eae92c03bcc9e835f2554a95f1a7b1939))))
(br 165
(br 152
(pk 8 29 0x7b99fd9dd26427b90cba9e8a30b59d754eef10ddb8365152ac32bc654fdff3ecb72c39fdbda3e0b82cb2c75f1edac7b0f7f677e542a93a0a7dff266b1449554fd3b96a4cbe1e230b49648b555a1a4c932341597a8ad3c4a428ad752a0f0dacf198e236a167f7b29f02c517fb6d961547cd66a4fcf26c477b87a05a086c85fe893dcf70cb38b25e0da4965750443fbf7639fff89ac433e153fd2a3e05e4d7c2ffdaa92a467be59df4da488dab61288361724fda0afda817cb4f167178ae6b3141357babd1a7b1205d5f648499cd6ba9f5f92eef42c2b16441b526f6190b9c57e6b2d13d28162392e335f7eb8cee82f787)
(br 166
(pk 8 23 0x685b3d6596a37b8d31a7bc910d16a324fb81890669c7bc010651bea10da47b23358b2267c8d4fa5172340d911d64abded0302c3d7b8949a8c320f45b50aaeaee1d7dc9e239acd4464a06623ad386fec35225edee6b5fa16174981bd41ef6a5ea33e5a49ec30e438343269353b23427a8d3d77b2c17469112bf316132eee0bfb9ed4a3d95c76fb57ad28c251687e28f6753b8654e0635bd45ca75a4f4b)
(pk 9 27 0x71a2c1a662390f2a233128c0fecfb6b2e818aee63db0bf40d4e71b14bded45b521daa35039f01c91a524d6216b6713df7864af14289a95516f77d88ddc3aca9ee4361a161565f45a4a5e629642c642d660f5dc0ba4fdcee9f21718cd542aa5be4be4bbb7469ec756105fd5ff7e3dcfc90c64c3f1c3afd98eeee335b22f10bc93ba7947c53dc1eff27aea35c66ac7cf1dcb62c5f49121ef36497b99896ab2f16a15c1ad51fa4b2517ca5c9df2736a8b179991136a5576bb25dee0dbbf62398a5e8b0bbda1251e67f62fdfa6d759730bbba8f6240bcacf8eebf8d235e34328da1fa92495464311c2895f86b4c7bdcb57cc316d7f7cd0cbf77ecef832efc783c1b6a32af9ac43ee3361836165c389e92cb8678c7bb3319959e06a77db1cc7c32f9cc678f11c61b35a28bf8c66d5df69199eafbb25a06630667c21b8da4fbcb20ae3927ab99adf80d9128893b)))
(br 160
(br 173
(pk 8 28 0xcc544a1bf165bf4443616f43d17b7e865a6a92517eb2d2f2adb96ef53d6f4bda61be68b9854d01089ef346c9a450050bf6673012da16979d5405fbf89a18c845c3537e28020566a98671261b0a4b2d802d765ae34d7e27ba328fed261ad9690f6ea23be905f0ddb8476f0da4cc3fb186cda4c010bd31caa1a5e10d4d3eea8c93f0927f3ecbabdf647a6ca76fbd2ecef1ee9a169337bedf8b2d7a2d690d1aed0131e443d755db819dec5bcbd26702baa4058e05a0b0868f6320f4378638ecb2eae4fa0915c6c36987)
(br 206
(pk 7 23 0x362b4fcab9704e2b9cad4844cb4e19378865ef7b0deca75d4fc565b86fec7baf3e91ed550e9b5eb2e1b2052dd04d5770f7645c4013dd3f06ae9978157e00b2dc60eb6ba813642eaf4153a83e8638c5bb2ea428357a61d7844ae6f79ea9eae61b58b7655a099886a723)
(br 179
(pk 8 24 0x77c04306fd31aee5d865bddde681aa81a57aa9bc5d4e65df68f0bb1b2064e1570c44f21e2aae9bc550d10d6c21a8c3aadbbd75fe82a4a9d5609ee10cb6c2bd0d50c824fa0aaa9560f5182735286a761c38b74e09c5711417792eba59e30ce9073293436453ca1d2aef76e5bc013483e184bcd2d9a7d487348788245debd61ac833d782f4627b84bade47891c6f75914e7507e9074fc8026020d337a92e651b5d0075b57864176f12936160eb73dc75957e210f52e653f318a317821e93f127a8d65cae2fe8fbd4e16d1e3cef8865623fec6f1d67c0cb753aee18d53eff4990aa75d412dc3c9551ad82e9a22c307b08923)
(br 188
(pk 8 32 0x17a3004272dd469510d0e395aa24bd0f7790f5708c91b0c88d1b6f5fa5e3b72d892152f18bd9b9bcadab6ff6bb1122a8d7aba50c9eb2f1b042daf4d2edc6d68d265d6cdfc651bb84f58bc5511b2f4e5d49aab2f9c30de435520d794d2f4a869748c922f6bc27409bd65a194355c1a5bbf127bf65e96c8551b0c8a19754ee979541a8d7d9bd2e33d12ada2215159071d27499ef0209a6c347ca3bf1abea425a38eca9aa8d5729b69333b43cab157fcb2e3cf1aa3d2bd57882f547cadacddaedf6bf719cb4ce67066f2d212a84e04c1233fdc69706637659ebd51a4e09c1a2322902d4979f81304bfbc5ea71d957dd001c4b8d9574d7e534b8acb62d90c9b04f5a37c8b4266f65c917)
(pk 8 34 0x57ae98dfe1b63d9e2ba4892ab005d50c72a6653fc3068648a06daacf6f2556c9f69033c992a565399e7963b5af1a8acf2c7ab8bd9525ee95feec28781317b0cdeaf396c8d4d792e068dbdcde5392f248625c4baea1c13c6df82e04312c012ddaed577bc0b0ca697332372f088784096b55746d5e8782ef0372a4b9866f6388b955706d0a1c216b748a6b2d15caaef11e5c5b27aba5d1b6da2dfec0d114bcd2c37df6e046bda937b0a8d8e97ca897c69cb9736d417732eb2929faf45725c1b5b498b70459ab9992860d49af45df2a377e6e73383)))))
(br 180
(br 125
(pk 8 24 0xc5d45c977b5de0f2dd023361bd61e00bf5975f05e98f72f17bf6c266f6baa5ba0a5e0d65d2dfe6f2ec6a2c31cb5ec1e85a5efb45e1b2e7da5a0b4329c093eea791291771d56c5329bbb1e3beeed476a991f91f7ee621727c11eddf538ceab8973f3be24fb3ba169793dc6921e20fbb0aaeeddc62392a8c8f259de4e3bc094d6dfe538b2187b6a9b46a044b4d16424f2a93eb4bf667dd38d41e8d3377d02be534b04f1b2e979df10dc69f62535b169d46ae545908be254c774a5d8125b2e4df7fb862c32d9bd4ee97eee3b8971b6b59a403f65d750ae98ebee5321855bd8c3fb4b38dff0249b0a78444c995)
(br 105
(pk 8 24 0x3525a19ca8866a22f185495228fb092f35244f9dd3198653e750ee49b68764776e85880b1066570d460c8c392769e11618652f379893472cfcaa8ca69ec61868ac2bd378435b9a22920bd363d2f51c68ea45115d5e88eef9bd87f2755d7b4b7468ea2ede7e869df1ea7c970677783da69383c6b0472bb7d58de7545e549f3b26c914eea7f1466cf228da3be67bbfeebe11219a95a3090e34cfe37acd17dda08734d63e3091921de2b90d89245d7bf20ba788b4618d7d243382bd9114a8979b1156d85748fa6531d5499a8af937e1bd81991c8dd0cea2ec70caf5de0afee82c138ac4c37b2ec088b4e7167ec82e448f8b)
(pk 8 24 0xb5ee33c33dbecf2219a893a617678ae6f3b83c9fb3b2b44316a2c348da70b3341ec771adab9c58f9f69a8b7ca4efd10cf2c735426b2ec669e4d199ed264ba9dc6b49e21aebfd4e495716c9537bca8e289b7f6d664a94fdb5fbc653219c716026cc857e0f63b1e8b77fdd559ad54774f9133cc37bb8d4cbb25d4e9529aa81a4412ddd6a3ebb5727886b26a945a31ccd697661cf8545b7e653c93d2a555d16a5612ae44d443a327e3166c24a92795d3ff1c922ce115599ef8f7fb0dc677e8cefd392e7f99bec96cfc70efef975a334fc0110b7fdea8d277eb8cee9f92a04ff223dfb8ad849eba7ba8ecca862cc569f250f49e2da33de49e57497e298c43355f)))
(br 190
(br 125
(pk 7 25 0x11e3db0dbcbd3a88f04bb3f058e6b15c1a664a4f2d5391e31cdd3f1aea52c3dea6547bdecbcf737afda4f78d12d96937f99b8c1a12c311d2a979d605fa0796846494704eaaba04cddc07b13361a352e12de60d11d2a8d3db7e5c4bef526eaa55364feea34477d2ff61adc5bd3)
(pk 9 40 0x1ab2af02a34583d3e9221725273b92e2b43be9c7102b53485dac956986f34b3d16a36108fbbcddba060aea5ec749c97619548a22d938a9cb5f8a6bd5c6429266653563b0d966b102e38fcfbd97dc56781ade716ae4796e4f0c327b02cdda923deef4bd37acba86d89164f5e2a333353de6acb3dfa921e1d4d236fd2dd2f00a2ba9d84ca4b80761d30c8f663bf485a9691bee5f37b8cd693a7d864f3332c3974ea8b409ab3722a988a34cb970d3c53da1e549a34f150f6703288c9d65e7c0a56d6a5c6756f02d971bf1e24f361c4bdbfb708e1bfdac5e40413c3b330d0f3f317adc6f0cc86b2fd6008072275394b771a7d25f8b8a67c10d5192743a7836ba9b2dd864043de1939f8b0c155c65114fbd0c8badebd612024f858c0193a1c6d7ea6d19ddba164ddc579b432860d2ddf8a6a29db9ca4057428e187b28fa9acca6a53fbd08aa6939450a37feb4379a5e4d238474d3957b5708c2caba78bdc32150bc012dc7b0d811bcfc52776e5bcd26e0d3306d7a5be3c6f404e34f65a5e0cec487202595a9285b0879d89))
(pk 8 27 0x8d0d2d5bf8aa6fb5e85c9e2fd3c8ab713e558e352b256042ececa6c24b9bc139ac1ec72786f2ec19ac39257c18ba89ed9cf97b0dad8438106e7c557e878695b02d030e4f8beea4bace7b171da48193b34a7891ec8a052a667c48f4d98c0dee1d5bd551640e5c75f316c102d1ac46d7e9fb4c8d4b0dfeeee3d92f2053e665d0f9546b125a9de9969e032092d97f3409e72a2b3494e48267ca6947527a9e5f18905269eb7026097c6b16f62e20ba9bc94b43d3ba988e4b18cd9a917fb23))))))
(br 239
(br 135
(br 67
(br 179
(pk 8 29 0x513588bfa057e65678fe5393276db9854f24ad3c816b2227f5ba7ecf2d2d98986347f72e77cb566dc9c820b36d9484f3ee02c44d484ca79ba4f8437320eb832fc22938a2c2b3c760ced5ae5a610323c6d7ca0ad596833fb9e6ab1e78c0b969b40c8f6daf49e989ca34d60593df2205229f11b56cc92e3ff3dcb749daeff1d9e53705c6c651a9fd1f1db253f76ac824477bfbb4629e3fa11fc3cf2e38708d0f9640bdc3b3ef9c17c29dfff2d7f1fd1e2fe4a79ee6b0e33067b21de16ac6a1e0be5836f2e35f)
(pk 9 36 0x19de9d8d2dcba32a327a1ea9de6cb8fe0f7dc3bbf1729f5ca7051443fd3660ec8cda0f6ad0b0cc8f61d023f8658aae0ae9cbc6db32f8da43c13a83ccb3b31b20c94cea7e4f57a97be50b0b87a42e8ccc4623a04c46d6ad432cd9e68237f53790ec920666bf579183ca1b9d2f3106bf5fea67f5a208b9d5f24400e99d55cafea965fcedca8998ada1ac276a37993d0ec3888239a1dbfa1d890f6711c3d4f2055e2a23a236047a3b7216e85a9cd5b0c543530bb5c5bfc83c74463bde50fe1dfba496c3b0774320f076d5ebc10d4efb70ee8c0afae769f83cbe630351a3c47d383bf7811fc2e5f702b90caf735659d4e938b52172d9da7e81395dea7219ae44829e82fe65eae855a9c46c5e4f41a7487a726a76f04e823f30bb0ae315d96749e6e521475de1d8c9afdbb10cc2ea7bd390eabee91fec3a99bbd76cafddba493d7c9667cff062259813bece792fbcc875dd72f7ec8274870f1b))
(br 77
(pk 8 31 0xfb0196ba378088f352a5f8d8a250c4fced3e9a9ca6b663d883dce531dc08576a8834f2e0ca34b72995e5e7516e9aff144a19dbaa045779957a77cb9d7e5397b2e10ebcd5778896c4f7deb88e8d268b811b2926609c1a12ff7deb9d47a43caf5436836243b9a5b6121de4d781279de3b128dd339c82fdc931e772c33bf1d110693c572fa041b3bb382ecb6ff036bd57214e6effb00a23a5e5ba3463a025b9a7da34b7191e67516e7d8f7d8bb2e1b4fd023d2ae5bb39f72a493a0f12f38c48087af30ca7dd1d4519d97fec471888f2abaf90d9022b9109e332f13d1ea34742eb3b9)
(br 97
(pk 8 28 0x3f4f6377a50d8027911baa42aaeaf4bc2e0157e0f06989fc02f565ebb40591a9cafa31ec1a9bbfcbd42902678e332f86d88c5fca34f0162a34caf3d998bfd83d3fc38e4e8c449fee9a8dfe3b45cf3ae278234f6bb1ef4ccfeea85d6e27d9ccbc686a36c0110d7e7b79836c4639291ec7bd86fed465b85cc79ede671615f96a7d24fe624b040db398fae12793f4360dade1fe44bd2a463ae39e4b31a872cb12373c65d27a631232dd4e979e50e2b99c08b37a623a1e5db3cd)
(pk 9 35 0x1b7993d078dab38342e0d9897a3d03dbab60bf55de310b8641e5bcb8b75e0c9890c63676052061c17e816292a685f34337a8759c6d7e9fdde0d9516e6059784fcd8d3a73a4e0f3a8daa63a950db932d0e9e0e581596657576eeffb0ea3d04812d23934364971b7952aa3336398e360d6050c66fb8a2e727bedffae5e89abd6ac6d07a333abd74ca4df7493f9057afc421b325e8dabfecfb0d35f9ce58bf41ba64dd760c8b8e9d811bfa499b2ccab27c907be1c872ec3672c43d1d7b0a227debdaef3548f08e7e9bcd4e923ddf8f64735f794e41e1cd6efe2dece5e9b4ebfc1b4e8f55703d3afd2de540a6513b0d7fea94e347b621e5fd8fce8739f5632d4dfe812027546add570f4050f6a6750bdfebd286014e57e8dad768706baa62289765343ad8bd8235ef72d55a7d0e7293d3543b1a6bb111c3b75143ab97f2af320adace11a4a1cc67f5f0ec3b054abcc9eacf74af6bb2e3d9a4398fce1))))
(br 160
(br 146
(br 114
(pk 8 29 0x3a84ed0d1a2a8b1e7f1ff9c0d9ebac2b2cdc573942b6a83b060a3a8256c8cac6cf2822da93616388702c7b0dde6f127724d17619dd8f41af26a4889c9d824cb851aa75641e39090a83c0b33388dac279319df9cef5339e6ac9bd869307e782f4634bb70ca99dd26c30b8ea163b871ecc0ac20947a4cde49c1d8e82bfde2639aa939fcc1f9c0d9e9fb58c76109d46b2d0ce935457e30259e57911d8950cd78ee993d07a8d8f30f9cfe47c1bf14384e317c69d2cdc74de9323eaf72c107a5b68a0fa92d85c0ce54159ecdc3683a18d0ebde7b3f196c8ae416a8b267c7dd4755ea36115f18af82d6cc81381a1)
(pk 8 25 0x77e0a8f8549b738e044534cc7abfaeadf412da4ec2a3e5615f38419a0f3f854ac444c938c0d978e1283919256793f872c160698cfd409e0504241e49c93a5956a34009151f2b718f2ad31efc2cce5a569fa69afc6415ca2ccf956ba450ad7889b271e78b2cd082445e316d034c9b642b23dfc9244ef9fb3cb28404f529fad38c56425ae711841ce91ad5394d782571d4e966ed494ee9aa6daa0e21adf2677788afc46438f1357fc65acf33273395c7942bde277cb6090b18e729ba826568763c24b5de63650de4f3d86d2a50ce9c785db3c2770120b557af51aac610dca0f49e53979e83))
(br 114
(br 173
(pk 7 23 0x65dd5410ba0524572cea4f6a6694988b43069991099b8915b6d02e02d494f877a5ecfdee11fee0c9f891feef632c7d36091b29bdf0a73c53f2d86cadaa77a0da0b324d86d0b2c67cda37190436cb531ec4c3985969b0dd93aa42c6f0dd43a8b2e5ea90c72bdb783fc68fe444a4c091b876120adcde166f18fe58824361918450b8fbc04e8f15d7aefaf27e5ed79d)
(br 179
(pk 8 27 0x9a754731aaf24f05866f6591ec707891b74d8f257e04b308be0a4e059bcf2c7307775f85dfc7328cf83c98cd85ac34c685c89b69a4dd7e9332b0c934d15e3845346d0f18f25379c22f23e5cb2fe98eeccb64636d32afc7fb23f91871c8357a8d2365e2b88ccdce92f771cade46dd1fd9b8ef038604fdf972e9bcc01bd619cbbd09d5a935886ada5bbdb5c62b1545c043d23edaed8539614abdc8596eae309cbda71d6188dd4a0a3c176f1032a1906a353c46f749979f882139d29f9cb5e04ecdc743d210ebddc08baa13ba813ba53f1d0bdd06c1e7fb207af50265ee91e57e671ca1c97c6864deaf1d619ce0d6a5dd3f36d27e573a4bd61a3c3a414f6e8573a9d2ba9fa557af76187a4ef6599)
(pk 8 28 0x2212e719795bd353045749045cd792ab67f2569cbabd3bb48b665c431b61a49fdbc37cab2c5c3f86eeb0fecc708fcf27a192155b60905aac30b93d20141a49f2d858bc49088c17118ffce7badc235b29ca8320291e9f82f86424aeaee840892db5da7e47cd7c835272482935e60085dce4f498621d7909340533d3798d97f6254cc9802360dfe2a343ead78819fdc81267a36af2dc8f61e31a907b05246cfe4f4b17aab4d81bea9c93d2c5e479fef1cdc7b6e3c1b0f0b9fcd0ebd7f64821bef05b23ef5a18d8bd5b692375d9968409f8c72432f5bcf79f90464a7864a9195fdf97751d)))
(br 118
(pk 9 29 0x25eeea0998bc701d4bd96f941d6fa54cb4c930f3f8770021c9d9dd2aaf619edc71f26db69364517298d9849e3fbbb8f9dd4e91d4753bb91eef6c33b1d46dc6801ef26cae090857f0d55d7a6179cde1dcbc1e42ceff69b209d26c5dc7ae7b8eb4d7ab6468f7a9415eb0cde74a7fdf2b5f9df021d4e4ad022b8eb544cce6f1d0c90c4826be0a8d865bf8bd2a1070f48e74311fe7a6bf011ef373a4d4887de094dde9de328b7a7ae9795c3ad50edde15ebe7e1d391b30c134d1430cadedae579d19c2d559aa3ab90d8570475a37782840898f96ddf3332b51354137a96e58d481f84f685bec7ddec9ddb905d0c46e74fd2f2d9c841c617b8d2bb0dc6999d7f74c23bcededdbaf42a4f42e650d99786fb0479647bee5437bde14c336d72a319676d70bc2cd707b0d2f0c9bce93553f08f7b5ef338f61342c363982747be3a7)
(br 102
(br 120
(pk 7 16 0x37eda7ada75438ea5bad90c759316f5c5a57045e2475fd4505d5b45b16e163b1d5fa4ff157adce5355deaf4abece419d863a12851689ab68afb391d1dabc1ec7d59df77076a6b720aeee64e55e06bf07e15d)
(br 105
(pk 9 32 0x1445cd26d2d83c7476f923699e433c7b994107c2d0e33c27db08653f417328d18169b7a41e0b309bcf99b534a9a422ffb29dd7f0bb18f2b17605e3cbd2af4a9bd36155d66510aff6679db6045b4bc536e20fba3ecf617f0567e63c0ba641f92206c0b2d4fc896d364dbfd198445e87539a51b9942f1c77d3656de9355deba05904369b8116d0ac3c2ba32558fecf2d4d65133b9939967b61fd3642e983c76cf0aecf5042b5a153787fbaaf9f9af0ecc4acfda441679563be56c7bdb46c668734a6b0a3afd19ed321b1e0a18f234623b09fc51bacd81f3475ba8163199fd3fa7146f726dc8623bcf463519ef2ad4e33d3debaea98303b67a729d488cbad81030445d1f0c90c062053b9a1d408ee1c6f41f71f30eb79677b5cb6fb4685d74d5395cc828bd33ebb2eef10b2af116f99355b656194c0baeef3577a4c265cee3e32e7605a6b19748fe5cd52da318a9df9f843779de7615eb8e9e64662a9fc09f6c2b09e50e3198166a35fafe6867b40bbcd54fc472db5e9c11dec2e9786c2af76b9d55d73304c0a412b34af41b47d3f817545)
(pk 9 29 0xd0e54d56793704d367e3d95c4743a8c762ea6d9afd4f5cc751c126f2acb7c2b82bf53214adaaf3a53f11c427b55d974dbba690c3e56383c9ba8d98c2cc6d42ce5c32116d2677eafd956cfe647f439d27e15fd604baea9782faecc7b579aa17f3d27ee92dd9563790c747b15d2f53391d65d7eee3b4d0436f821583f6c8149886efa08af8e23fb881f74fc767b06767b6d350510a0a22cf655a6b35f8e8d87f1ec2bcda4fdf1ecab0ae7e51c157e77e6e148281e567f4d0a995df453dc32bf534d518301b779da061d460f75cb72ae8a7488e82af1da71df427a96dcc915354fa8e580dc15d3a9ec87d45b56f9338af82dfb2ad3f159a48a9a1d835340c7c65f786ddf47cb69b1d578eacb6a9e49ea763185eda72bbe7f41a715d46ef209063ecb0afc04a2fd77b8e92da05c042bfa9587587362d9d272107686a71d88581af2bccdea2b51b439f9e7a173dabc9f9d9957040d46c286c999d95631830f0cf2af1ebf65baad)))
(pk 8 27 0xf6d66ed49d2e32da9f1ecb90c35486edda1b1b08ea7b229cafd1ec6ccb81775e671d633a6347b7551e3553c4d7e027b98d05dc667cf47b6185da93ca0b90a5b18dc04325a9b1a50d2afb395e7a4116d169cd535ddc36755f6ea31e43a64719beb8eb808052674d0d836c73611ecb08393d22db8f5b47958bf1ecdcc7b32f6d0a9a9e02749ca0cd3bcf4ec6a5d52a3ae02d7213559bde84dbe5fa9c81b3b91ef67242d48b6e72b4304e665e9d9ab3f32cee6a9d446a64551b1e651958d7e61f771b99f9918c20e3a72479997aaaed49fd976868fdd)))))
(br 165
(br 152
(pk 9 34 0x352a7daedd565f782f2f76e9face23a9d5ebd3a865ea3dcd83dba5d10d3e8410c49ac954ef680504911b719deb47785decbd24f0f53f045ee0b9d5711c23747b7f0643ca646eaa4cd576e0698baa930c8cdc4bfdc643653f27ba82e0dbabb731b382f4e1d488ae628dbd167a60f45cc49ee78597437f69e91a41f706dd4f71757b8c9eee0f5f6245516bb7b5a1886cdd654e8d5f9ad261e8d8c67eaf4d9c66b2d2b248695e3238dd5dc3bd795c1b592381b754fd4e775f8aed51dc36132f3ef2c9f53f78fb228b7ea4e15bbb3c22c5e8436b39949ecb10b50af1f1af38cc8dc774ef3d844eff6172bff52f3da3677d39c69e96544a6b1691c759206dd574f6d561234ee979693d11fbddb93e7bea9269c0cf7bfe189509fd3dce712fe7b1ac6dfe7bfa8f7176608fefe47785d86f6b9d8e66751277c90d0343cfb4f1de2529eef947c99cf77aa3ff7641711bf0cfbcef939646af436cb35bbd2f3127bb8f54fa9d8ef95ee175fbf4ee6b739d4ff9e33491931f8d7ca720913a8f73642fe49b4f20f3b0cd63342239dce7188488a898a2fd616bb1ec7aedc9fa7be41f3ee387)
(br 173
(pk 9 25 0xa1c39fd57778a1b100a3a15633220695159d4ebac30f53f0e8640d663311cfc4b96336280a7a34920c846341af765f7b377547d25711217da0ce5d2f0479bdd59d4e29a7e1aea498fe457c1da7864127fdef6865c6c3877b064ea8f475eea623f0d3efc46dbd35d94c2309925de35921065d4513d76a735404fe156a37b8883daba1dc0a8d147f412a63abaae32f4b5d849d221aae1e99be5e1cc010148d7b4bccbe18d93f3dc6409757e2d40c8515c5bdeb277a51ef373bfb71ed193a6598bd07def447b13bc7a7569cf71b19b9dba3df431d55e06f790c21b5bb71d175ed10c36cc8fcdcb5c6be5d2f91f861d0b6ff8ae886c32d71d1fd8bd9f9ec8546aae23598c837aec19748eac419979ee46f16bc9f06f8a928d427a86fec920c875eabe9ce2e5c42a5f04335f7149f74f703112af74e91abd43888eb1c21c953b510fde192152f57ae89577ddf67b9d38b1f4165cd6991afc504e9279847aa663a4cf92f21bfcea46033a86cbe8731e369)
(br 166
(pk 9 37 0xa7cf030791ebd7cbf54d8536c749c9efb3fbf125e4f51b24a79f751d122d49e71d7b716b198e1fd9cf93dce93612b1ea5a50d252693ba9fd5e1121843e75fb08ed18218babdf7ee7bc38a704f8f7e98f21bfd4d0e93b9c47c961cb0642e694a0329d6b5877757d87a4a3a4616a9d85aed974f413a183456ff332af4391c27a8d23d970f5dba4893e4d21b7d87aba2b5391ecb9163acabc12a72195fdf079ac0f635fc6b03499ff9d7e35443f70361da81efb4ae73b106ac4b3ccd240152f6a7debe349e82db8348824fea76a8b0c8e9b2cb2cfb8475aeaf783547ec896ba42e0647fe25795c3afb63a9c2eea8fe32a65a2262b81e6e6da46dd1af2e1efd504e386b2e18fdc8083d8e69cf09e3ee4446177504323fd4223aff0dbaa1eb9c2327bd973ddac5b72d036a8eaf735624c2e58258c3bd86ad234f78d53ab5ecc697a819b68ae4833ed3aaea3515daece93557494c4747527b3cb85a32ede5fc5)
(br 180
(pk 9 27 0x349232775942c94bda32491352218b8e9349d24e1be42316002c2f0c014ee47be921885bbb547f5270cb53f3511d64feeabbc345b717f2e497b9a445e2e61e16bb111265a097f6961a6d471a069dfd5621149e2c7caf9273a4665e30e19f64316dfdb4d499963d9731ac9ced47490cbbc626749592d9f32f4e65dc64724a3c4fddc470cf7caba8d48cae964863d1d49bf76796b8c2e23c48438d4bdde15ee8575d62f469aa275ef3be49efeda73845e249e097f21b8d7c690ab5393724e8ea17621fe4a2c1e62f2fb506a7e404c45f7571b6d1a9c6ea2a2011ebdd7528be75026e91ec845f861d3bd1e9b2d3ae13bc1a5f2d3fccc956a12a6efa2c880f1e9d29f90aea8669dc6613fa5317d90ee1cfbd9ea4a27cf8cd7d1610ffc222a2ec16c905e37326b23fce596326cf6335f739dd9e6b3fac8eb508eb6fc53cb93f27fded762192b1a238a89d27f5718bc4706a7ce98d6a49e93d50e8f5ed1df0cedd867d2471d1d64afcbeb43106aab2d278998866db2a573be5fc5)
(pk 9 28 0x125eed206fd42c459153a7d6413097ea164a9eda4324fcbddb9d10b194bdd5861d6187a363abdaee3d998d46d861949b8fec6af706a1cef7a05b2b267179f2e8707ac9c9951b4b4e83dc32575d8753cb249f14a39f278c89e865aa222b21d932f96a1cee2a2a70b8cd3d891a1935baa5a6166d25d0cfd88d7522c2219d524be1ebda6aa9d26872e8cbd8ebee5d1123b0c7bb38466ceee288f0f6d67ceeedc5124f147bb393cbe4ad1825691b8674779eb69d5a1a9c475351bb7618efdea47b539a54c32bd9d24fecd4e105c77dd8662cb918abe19885c7617877d9eea9a1da923c7b0581a7e191de8722ea238bf265a59fd4633677bb8f63d91172370c22fe2983a3e6b0b90843fb1b42392a65aca1ae3e7c1ddae0ea69b27a4b5207849b2491a709dfc428e8862d1d4f9ed748f24c7cb38a997e29858dfdc607b5bf)))))
(br 175
(br 125
(pk 9 26 0x695786aaf8242c371f7cb5246ad32dcde11fdd2736e350f24f1847cb38f3708f79951ad580ceff72dbf2ab07d3a980ce1ea60d692ab49c1e0d5e96c593e5f7784b2d3c7b841ef5240f219848eef16e1a34926a652dbf30f18d62d4c9f5e055cdb370aeb726cfdd0a88c6ba517a0adedb158479366e6946bf165d8f170e9f711069df691acda4c6f3577c927d26fc8d068ae9b97a2e4fc59969e378316f975d82f6234fc45fc330e4b37c20689534fbd99bebb7d93c0cc0a22edd469b0bbf99716e9fdd15443d20b7cdfda0d3cf635db975366a8dbd2d65cf51eb8dee5716e46c107b52edd972d3f93fc72ff78577780d26e9b704db77d31eb7a665868f0ab8cbb7e218acc620e5e99badda4350b7ba452697b8169beddb901101bd07a31de8ab14d0134c6e86533191e7b4dd797a9b2d15161b2d05bc496a2f6e96e8d41237dacdcca449e351593e994c1efe534a77ad1248835f94f8e7cec8b62256ad7f0b)
(br 120
(pk 7 22 0x130b3be4586e9df61906ba53e59841efb5d6a01a6cf9d93f5e6b8ef5a774c15176e0d8f79e864c5deaf078a80cb48bcf3b8b5ec069e3bd359c85b7893d33b6907784c3742e5d77924927e0a2381b1e44c4315128bc5ba052d59d86983cc4af8b37b2ce29ecdeb3b551df8a6e28aed5bf5ce85bbcd4f6d23b37b1d4e6112a387)
(br 82
(pk 5 18 0xd961b4db2ebd3bb8ad708f6eaf639174cca7f7382660fee9f)
(br 105
(pk 8 26 0x6d92f60636e6df0965fc935e620f23ecbcdd558f6323ddd32fb7679668dc520d318162c6054961f720eac427f6524b9e1609ec58f2c76f46fba09a845ef64f35dc53b59ba4e5a8fe14388d61834ce2d9d25a49247f0b2cecc2694d0dbceba0f29c2c8d1b1fe548d620349d2ae70ac59675c8b5d57bbe8cb4875f499f13c3b3dab706af5ed5eab83dd0cdb421ca994de238d5a9c963c9b6fd726daed5d389f0b13e7c3ba317deea6cbb38d505a4a31b18c581b831a3b7493b3da355ea73124cf97a7b6a0f6ce0eca2de77e2e691)
(pk 9 25 0x237dcf765eb86cee28c8bf49e9b8220d39de2c15a2f5c9ec76903f8a08fbb8b4c69710d3eeb3670f6f6fbacecdd8ecf49dc5389edcb5e84699d8656f3d83d5e2b2797dc576e3b42cefce578edde833e4dbf91f356db30c7cbe9b42d4622ee3b1fd3ce7cb1de096720f38b69fe9c6af9844c37f2b92694aa34e9f32d77929af653663f2d5eef8fb3b0afa19b69aa9b1edfda9974e76f670d8f76977714f71df39367949cd6174d61ace8d32a9c0cd5ceaf8b14ed4767b3b41301b28ee950ed72d59c716710d872d3c7338ea777aea3e23f373be20b8efe5d6f2dd7144cb687b32c99d8fe6d06b35c38e0649bf8a2d44c2ed2055be1e11fae77f70d8c779c9f14c7c30779376e44ca4a174686cd2e77eeac5d938580def67174ef2e487f438f6e10615eccb18ae4d71733a3e77034599b976448bb7c19656a4f2d596bcfa1)))))
(br 180
(br 125
(br 123
(pk 4 11 0x655b15ea8cf6d49b172d9ef864f2d09)
(br 203
(pk 7 24 0xdb5ed6a49e262757b76e5b4fc36d5fba1bdecba9fbd7ea1784e04f4d2f14d7a93754b76a7717249d4752b8d3cf58c85e1545b690c7527ff6626f76e9796f433520ab2195c7712e196e979df173531a21b8dfe5b00d777ba6471ca2baab2dd3b2e6111d748576eea8858d4bc1a2b96e46b7b2fde2f85c12cd3e31b12d4db2ea781)
(pk 9 30 0x1dc2e7f334924eeafb5d928444b8d4c3b9257f0bc3214b70566aea93c9366a75f71a9bdb5da5eea2fa5f570ee2e2d5f778b64cc64d868eb975188a7e97a0a9e343d7d24280575583b5da4a68570d3f4d91b3ebd6866da2b90134a168141c20ee477b754ed47d7aa349202616da336a126353aaefd0bb784f8b6e72dd17d1eab8f71acb8f6b771998c703802822b9bd897bdb9975b05cf723d974d8ae7f6332e5f278347f2b82e44d3746a0688bbd354eb7c848f4fb1dd4cc795c64f115d4dec9423fe3dc891ec730e7c9425c60bb3354588b6efd65dfe405dba9acce4d3005fdaa2de51ee6c699f2d27b8ccc95fea62f298746763ecfb5f772d9888ee024f9d8c66247a6d05269f5bea7211369a6cc586d477af90bf93c6504ed5bda1d7ec7a46fef30e9e49f2353bcd26ec327af111bf0be7be1bba6c76621705c4a7ecc77e37b136f6415b95c7781218ee5d0ee62b77d9e4bf4a7da78b7f6bdbb711c631a3bbf8f6fb12e30f6eecd7c5ebbe1876fba63ef0cb7fd07b971de5e10d6c92bd2d4bd3e5bb4315cbe12a755ddb9d4b662de3d98bed2f7b53e8fc13ecbd3ba3f6d)))
(br 105
(pk 9 32 0x6b3ec5d99b2e21e3d05f719eb2e66f59fa3ea74f99e4d34a34de3da34865d173591715fa779959dd7b52f0c886401638ec22f8d1ec637476b3223db58d3851ef5267aebabe47543ee10ccc69e78599efb33e6816332f917ca5efdbd1fdc538beec71d888a862cb8645daf5ded490a167697fdf0da8fb23cff9e94177dd18110bbededa7b317149ed515f4fcc79e31e452a0485eeb46ac89af764869cfe33bcf761b2ef932afb1d369f2518ec6491f8235e2a8cb5c66784cb85d78b3dfa20af3357a190669c7634a9dec7ff905e7cbad5a7da9de17227153609c5a3016629bf610b222ecf7b8698dbd5e2cb98fef1a4649540bbe5bfb7c85b0d7db78773476a178642c3c6f117f667ebe5359e8598a8dc78f6485be534125814d47a951178bb2ec37ebe98d1996c09a49e16c8be6c8f05c419a45fc54bc63cb7b7c6645efb6191ef619de9a4474a9ed3e2a29797635f4912f52fc21d67c5b9cabd7b2f51e50cea86b8a5b4bc3285924329e11fb2d3ba60c617644331855c6938163ab2eef31e293f34d5ad187642e6ad6aab0c98b029cce3a9c7142f1a0bfb5de2baea9d55865ae626f5ea8e09ee84b2448f8b)
(pk 9 28 0x30d64fa4d25b61359bcee959f1a51693e2985349bdf63b7ca864f0798a9c848281e1a77da94315afe49c5ab926be46a5519649efd61a4e9b63a7cfe4fd657e22429b04e622fbf941fddfe8143b3fe1102a519902b0dc547c9f4c2dfbc583bf722d02a6d8c7f27f669c513770bb8a697dbf49e6576e2883d0b63a956221a2b6e3b089dd29daa77fc929f18f7775181a3d4933718774d37a35c6a69f1e87a44753e127c8d7771a8c2f8bca70f5c61380d1be7d7d6cc3623d85dd263a16bf3f88a8e6c0f6cbec1af719a50ae498c11fcbec783d8e4a9f5fa4e926ae8dc6a7c514f8b165d877d5b1dfec349c596676334a41432fd0bbedf20999456d593f669aa792614f31b3cf7a6e324eb3463f8cfdeab28ccd871649ccd2616bfc2ad1dd249257214fafdc66538cce9d1f5198f71ff8cb9e6124fba0054ebf718eeca7be3a4f993c98f71bdd2986d4c6ba8be7)))
(br 190
(br 125
(pk 8 25 0x756324b59bbf134a9baafa4854fa4c2d257762f65c6a08622488c7dc09dd4c341bd7b18f9975f7025eadd46319784482f6edc02b8151acbaae26c69012154e2198ed2349ec6921c129c85fb1f8a028d931511e8abb80a7f74f6de08999ba6308796c4699783d65cdf861ff1c856fb8c94deff2d5fbf54d873e20a4cb4809d40299a7d9761d33fb544c05c0aab834bd697398adcec826a92a376e933128c8835977554e85eab87562def753408c56e9e8d480aea90aa715142f55c7b6f686edd2f2dd3e7595)
(br 82
(pk 4 8 0x8b4face169a8c95249ee7)
(br 105
(br 173
(pk 8 31 0x1b6fc4d66282a37eb3ccd6b68f65b95132e517d2c785e542f30d3f46b78457b5ef3c46f5350c50c3d22af5f88a8d5d2f269fc647f530d18ef6a6424d1ec39f8be930be96f1bd890a37cbc50c64600e10673b58f7e943014875b835012097502c54ccbf663c92c46c63e151bb70cb3d9743985fd3c4297af6453fa1ddba3482de97bf46f50c6797204e55d7dbf127a7c544cd0eedd7ac7b8151a3d1152727af4feb5b56e5d3da357a3624f7a6fa32259335196b8c36bd18166a1d243ccb7b8f38432fc4b70d93eca3fb33df56c731a1f9c0d910f52f0ca3493a0236a8d8449c6ff4cb8ae8a6b907ec36de6133312f48da6f176cb8673ed9fce0dbedac1f0b)
(pk 8 27 0xf66f0221af6f32075d74f25f55cea15d6e6ba3d8611f86dec410def5218b791af697b0d7b4e16f039711c4534af5802cb8057d9e586361ec6de6d776e014576165d2f61d3268b2ea45348545edeeedd860905bd976186dc9e1ee0435621963bf5d79cc7d31ec8e30cf637af0e31035a4f2c3614943987743c44caab864b5f60d61496242b2f76bbf48f2dd972787a3db7974b740e188ea6fe37a0654bb67062fe8d5ba54cf61b5c22fb20f216cd8ede22a7c95c61e93c272e8d9e662458b6a48d8233cb1be5e92a7c5))
(pk 6 14 0x6e8cf662fb2132d3d16f9409028a9f1ce0fc26a1b116164f7dc93487613cec65267b43d3))))
(pk 9 24 0x20b160ca284512b4b29e593e5161c43ad3a819ae13e5160f35369977171789e1db49aaf945ea487fd0ed3ee2b0e98757b715dc6f1dfd876c72dc2a931a79c5c858ded78b4aa1c59cc6c20dfac37ca28d21e034a2ce62c20d3cbf7e1cb2646bba994c4bdafb0bc90d79f125f31bda935f865f653923177458eed46a4718dd1a72e53871ca5fcb811bc74b2ef69787bba9f8266e825bde99bbb85bddd48434797acbcfc4a8bfb4208f5fad76eddf8a794cb6d2979bded3d93f219d87b6b7196a54b64713f6f31c3203e62b31bda1076a53f40a6cee6f27a5d9536d10ddb88e6b71b0cb7ec535b97a6a91f3b71dd4f8868b0ded57b1ec176aa7a5d9781e9ee4a3c17c31eed54fb434bd02ee2d9fcee4718e3bba63334d9bcee2dbdb0fec7b7b83d7db2ce946bda6aa2cb4b65bf9c113d4a887973dc47e5bf42e3493dfa9212c34bcf7748fb1926cc637f23eee238d72ee35f7523)))))))
(br 230
(br 135
(br 165
(pk 8 22 0x32bfaf8fe75462e4f24a59f2a4c8b8d963a8e8312e98ff0e7d89e97047f06752af4bd28bea30b86c1787086953f57298f44f51abc32e70787bdb89ec73d60a1bbf2549617f7254fb62cb7b423d3b8d4d3e3a8da5e83023f82e57fdba91e1e86d3e25afafddbfc9245f3084eea8acc5fd9705eaecb40d9cef5e86524962182afecbe1193c96927493e053f90ef7ea84b3b84fd0ab30c3d1819fb62760b9cc43494fda9355ed3abbd2f3165c4baf2bda90c9d5960666e7bd13d55531d518332a3b8d)
(br 193
(pk 9 24 0x7a1d47ab62db118fd8b6b766e110f1954c6c63aff98b6473ee08ea229e8b77e0bb78c65e57f6e7ba558e289576f76e36a984434a6b64da30c61a8d174b269bccb3520cd59eb261c73be853e2dc5157d3154d43ccb929674371acbb090155cb777da97788afccbb7a9c5106c3cc05dba5e623b0e0e85e9b2e11c17fb9dcc9cf964680e7ce3c170965a78651456c972a2d8795e2b834742ea755dce0f65fd8b6fb6f2c92d899bdf89275f6a709354eae73155c1e6f333e63322356c7382953128bdc63341af2b9d45bf3089b7ddd703d7511bfd1a9f53a1dc6cb4a976984dbe5e5cd7979cef3d33236439444721ca637db9f704230f811ccbe429276e733a61231ef364dfee33dd99fe63e731ce35f4f2481375997dee2bd716c80c6905fecf0b864ccf715627f568c3aa3469357c2e965d6f14e4ac83dfe6b67934196b9cb2bf3e2d1b0a1b3229dcc6c1aef55c3251a0a7836de3af7873b)
(br 186
(pk 9 30 0x1656509bd02cf6dbd5970566798336f1e6332ece79af98ecb66e7567a10d9c9609d7ec740b5089fc22bef38f8b73f9be490fc6c5f491a9f88e9559d2fef1b666ef318d35ded7188e95078272dc39d495fb1b06dcc6f10a3272bbd976bb2ddc6a30f6bc0d43c11db88c36194b57a7c50de6cf955188e74edc13aced74157bec7699247fa17e71f2ae84f6b3235733ce1c5bb251f7c8275c651a52f8ea138967c624d8daf235bc7acfdf61915457893d26533777e0ac1cea2262dfb51f126667af1991d3ca7b55f8bc7f65b9996a2f2cf18cfcc92f3d8209f5c233a9cd5e09d1a25d191c5f11b38e9799fd4ccc75ee3a59920b5ef69278cf3232ce8242a1d25654ccdeed4e77e2e2f94cd76705119d447395c6e70346a6875a8d7fb5b319aee8c5b15fdc3635c37b73dade2fbf5254d3e4a25cf033eda9ae3617f9931b79ca1def9f9de6fb394cbebf33719af8bdeeef873b)
(br 116
(pk 7 18 0x5bb79cc475390e36551e6ce4789a46962dd3207bc62324692cc4e93c1bfb1681c11cc6f04b9ad832ea7bf3885bf21d980e093cd710e0d6e98755b6a37d9c5c2582417beb3905bf73c9)
(pk 9 32 0x18a7dbc9ed76953bf2f7b43d1fd3e62a7173df1c1e33a31996a7298f5e31221de5c6f3a5b0efece6331fc66245cea1d58b78de1727e1daa08cf9a5f26a59ee2ed77e2e73b10f665455116153cf9c7118be826bcfa35aecb3358e554ad181751912d59212a88d8f1f05c4f5abcd2a7385e1ffc4b3fbdd0482ea5ab3bfc8446c60e5753b37a093d7987aef4ab5c47ec875bea94e0ef5d7e72bdb64d6424a9bce96a4e5332c5e6757f88ce6cb94675ee7bc12dbec18fd1d832aa1c477d97f8cfb47a486c170ca7c1d96e85e4f4472152f4044597286c2493a9e6a8763610c1727bc052c5784a7e6abbf5c177f1e8f69d89e33db8129eea170cb1c775ccc46634bcdb496eddee2394335799ca1eb2eef354ea1a0dd9c0bf543d308e86c2e5afe4d4b3aa5ec78078d1d56a4287a1dbde35aee658f79acec27185d3efc870dbbc9f4f59ceaf327a0d812086c96b38356c3a5b2593e544d3a7b45c96408d9d4a224baa17d70d9a8e9c4467335e9ce92dce520ba87a1de0250c4706fbd0222f34afdd3)))))
(br 160
(br 206
(pk 6 26 0x87dee650ebd2d11b9ce55f9add53bc7290f2e753b23ceecb0ee093d354f78127f755e32f642e219ad4f2a1dd071d)
(br 173
(pk 8 24 0x11ad706153949ad5c67491e10c6c752b76e15cfcb3ea6bcbd4eaf057af3fd535cb33e97a0a7efb2b8432cb534b9ca636a73a72e3ec32b706a0a5e1b21e7fbc0bf55f675465df24a6e0274d7086eade26c13f6a36bb34b8d5706d927b9d24124f8235066ba6cf8eb3f379aece9369faf0cb89fc41a926f76ec011ae6e377a021896a978d9a49e7dd1bd44651a9bee4832a3e3043fbf70339ce86b3f47b9)
(br 182
(pk 7 36 0xbbdfaf065fd1aedc1a8107945ea72b96670f496ecdcd56a41d6d3aa4695f1782f2f1cc95e7c665bddebfb216de7b3fc60ba7c865a1ccad95c43cb0af973b8cc893b2edc9ee77db5daf4d50a9be8d4df896e23659d23d040ba9c8feaa0b373a93c4eebd5d7320c066aa5cba3527574acbdff2f56d2f0b6e4cce566dad459b91ebb0596a0e15ed9e7a2a4bb8c1595d059b9aa75732e30aae8bc9)
(pk 9 32 0x754ba08c9195f9d58bc95e71d7bdaee35c96812437dd92aa2933aa14bab625427cbd7834fb5b8ae0f46a4866b5ebdc8b1acb15cd51706a2f75956fb15c433bb5272effc4498d659c975aa5c535f8ba7a02ee710d3f25da923dabac388d5b8bd75176f089a90bbbee742e55956c0110d7eeabbcd24aad92ab71cf2a726ade834929e8a321b78569712f970febf65a6c9ef546aee17701079c8b7bd16ee8452e0d87358d82eba2bbbebd65c1e732f0650fdb84bb53a1ad780a868ef1b65d755b5aec7fe71fc47511a51eaf6a0ab3210f2acaaf575069721b701379dc2e43828035a4493c3d3b9bd7ad76197555dee3afaabce9359583d3a5a3ab6d2bfb715e088d3aa10d6c8093d6bb16e55aa48e4372f518cbb9193bbecbc4b75e8bba967d46ae55bb74fc571d52e6b1dcdc658baf5f6baedc751b01ba692666ab0a8d4bcd2d767711865c6d4de9f06c5c9790cb4775d65d2e65caf2a3ba7dac096a21fbbbc26ce9170797a326f4bcb72a4af6e5ee5c8b5e0bb2e5d1b8265e1e04bc41b5e8d66ce6548ae6457779a9826b7a933d38bd10c323326a24350c551136b79723c9aeefb283b902e4290fcf41b0be559a8fb9ef753f750ccbaf324b8f2897f535bb71d5383))))
(br 165
(br 152
(pk 8 21 0x57f92e8d85cc634f91908bb8a293087f67b92e195fabc4f64ba84a9efa95421a793eef7e2c5ecdda91f75e2312f7dd2bc8e6abda351b05cee6a855ae865d4bb960d8af4f2a1ac5deebd5d3b93dde092bb3866632ab3bf46aaf17639f62417a63b5382e3657cf92f7b92b5e6223afc76d766a433dddea7cb27d939c321dfdb5239cefbcea288465e4b84bdd620b87b671ffe40992b3a7897cb1ad38d625e48263e36be530918b55383d96b3c613e2f2a623b6bb09251553ca7e77192b970e189a848d6f46a8bfba0a83a7dc66b8b)
(br 173
(pk 9 25 0x7e99a9d855f4c490d802bf49818ba361eb2e4206f7b09883d97c3837c5048be372487033f8052590e5d9adbca2a22ba4b2f462f848c8877efaabdf8994d67eb54990b0a023fa8f5d90e190951f18febfe704f1257b5dfeaf1469adeb24e8740dc66a66fc46d12d3237b81d7f1eff70da093f55c44c579262af12c197515cc3de3a86a09dec4364302447bc6ac7b718af49e197eacd38feb26a124fe4865ef460976e7ba3d4e1b5eacd30962021a75fc6e8750cd1bb70f57419a2f702b9daec1a1560683e4bb72f60924640f1185924259bb5d924344741c274a7c7f610fb8d5ee46714764a1c9e7f0861d9b9c4ff8a32216211cbcf706330c9fc7ff75f3d577ecf54bce93173aae3b67235c55e8d885c526f9717c8e11c117e9c0cfa9eb75059711dd4ba5fe369)
(br 166
(pk 8 40 0x1a489283c2a624f7d9fc4b7957a613a872378ad764f95c24b4c6fd27568c090bba8c867aeac2b6dfe8042a4dc750e6dae283d46936393f3c67b5079d5977eaea0a254e44c57a193e2805fe1515c8087a4dc6bc5199257b57b84693a3ac38d68d26d764f7de6e494b0e2d5279c63e9d7457715cc92c9b70a8eacc6d31a4830d285c692dac758b38a116a4b9609f70aea70f4964f77beccc12ea5ed27e3d75976bb77e9845fc23969257bdacbaea4d462ef7232f5a97b5d50ca3436128727acba4d75c534b9fb702af3765b5d87aeddd5068777951acbb564f57a192f40ab1762456a67f616a405fe4b6bb715d413de870ebbdc5f7238a55a593d2677a98dc543928439fbf10b5f92dedad4575ef2447e4cfb994598c0cd61555)
(br 180
(pk 8 26 0x1d5c0100ad51202a74fc317bb843eab4a8d974d93f171a2b92e3bcbcdb419edd7a107249d1978df6d09b92eaedc4353bbc21af8af2a77ce3bf1e832fb27f2acb92e2b8edd17bf2946aef4fdc64792fd4afdfa92e5f2a93cf515dfcc4fb1913f750798c977713e7cfb3fd912bdda9f6667787918fe68bfec33866779280862ffaec230caf4c62024f0f7e9dd1a1fe542ad1a19c7a113f9442b3ed9866997a67165181f257e404a1b5d88e7d9517b81fdb8c79d4e8d0f4222a31645a8c654ceb8c21843753121f94b39ce712497f256bb7192e4b519253cd764bf9459ef9e4fd311c774a8d3decc2bcbc3a8d45849a54c7af69deebc5)
(pk 8 25 0x1b06ddd4e69250906e1d165efb8eaf73592fda7c8be286492fb348d6e7c7351193cf73511c58d67cfb12459abdc64eb5244c5f2ba12e72a9a425916625f794d491864123692ae9aaf8be0274b7b51a4476481381a1c62baf6a0a4412767cba311367024271188e6b251d53ace4bc24af1409e984b970276277f54cbc2f0f496fb33d7b4c277dc315f7b5ea3aff0d967153565d3ec5f7e7b44b75337627adfd92ce59c199f0dca8888ef9330d51b4b85daec5f7b8f4d2235382e493aa70ca35d5314b3d5259bfd8d559c3223359c56af6e5c1b317c6886c2ea92c32620da5c27d1d39ef971dd2437838560dbec4b1c96d48f803c95f05c320f8775abbf94e87e3)))))
(br 175
(br 125
(pk 9 28 0x1166a7f2d495e906986f0ba6e2d257a37d18637e5535d8558c6b761492157b05fa31dd1587b3426e4792ed4c5e3c155fd322c4706968557aba10cb4bf7e429e15d7e5baed787e91635e93d254da45b93fba5daf66e1e837b71e4ee4dc593d243c6206777f1ed5eabe096e7f37a7f1a3f183f6965f9056b1c8da66396c58a22d937d84eac6ac1779a7f764c247fa6498f8ef9b895ba2def425dbb56db2d6a52f1516bb7dd1a2d9642f42b5d96f7a7f51bcf59569794f56ba92af2d1137bbbc430ae82ed99932d1e7dfb6089fdd6f4688b218bd83e6ba6f732a307abd053fbdcc24bc912ebf7fae08f743487a53cdee915789f91d76a4615bfb4b4066bbf6a797ed17c92ed0012ea021748adcd6424a5a6af765d2f0d27f81435d93c896b520cf6b6b8141569494b2992dbca9b286602d513576e1eb814696a7bdf114d2dc0aedfec2024f61287f892cfc66daee78b2eaf30abda4b7bd0a1af5f65ac71512148b8168cabbb73a59b9951f7d9016bb33776f7a4b3e22ac3095c5bc069a8e34635ebbcbb3f1516f3b)
(br 105
(pk 8 21 0x2d2f4a2edd3f17aeb383cb35e7f5d2521036464965270946ca5ea357c6f23836192f60aeb52eabcbe2ec32d587a8d53413fa488e7dcd909d263f707a4f26d9bc95384635646bb7ef292654e96ac84326a239c4cb96116de316ad2db2a86437c5864d5fad59543d4c9f829273bf965168445c1497133cfebe59a320e5f14f73ecfb6a26f6f7489010c8052ecf9864861fb237a3de69fc9be7883257a421561542c329e67acd180f6ad5bed466f0cee73b)
(pk 9 26 0x452ecd1b36e7d2a76f21741ccfe700c3c64c2d645f9afcbf696ac561a5dfdcf7a65fd78b3efc52528cd2be1ae0b8853c2961927b3776eb3afdc51bece58befe08b1c198c955e32f7a9b0bace77c6a4d0e46bb76ab53b7e280f8b7eaf4caaf0ba1d1afb2dd361b4db20c6f6ba7dcb436cdc32b3bf88b6b4e4f1bca472d08fe08a7eaf355d7491ee28e95f3c9a507dd8535b9c438e4f17e8c15eeb8b3d4cec7701c586bf4b56790cbbdce963b0aee896fe114a4f67bd4aa5f531de8dae6a4be062dbb1ef6ae8ecaa8b35b282bf9f2bc6f414d497c70cb1df66942d44369f714bedb2145685a68798e9e15d181e31e4c9e9aa6a4285cf762eeedd3e3bf149b0d85ddb9ac6865fc16d427f0bd9c7f79984a26a97994ec3caf6c114685b7e589e4206c731ebda959cfeaa155fa9c9)))
(br 180
(br 125
(pk 8 32 0x3abbded2dd04fb1efaebe9f25095353a34814b73edd4b4fb9b0af04cef4970ed6c43bd4fce53c93c24976bb7b51a23a3e425da34ab2adc62a24ad4968db57698869210cb7045d9735cbdff2d849d5bc3b37baa6925d1a5bb5d8a899bb72da0b2e21a58bd179789fc6929ab794666e8b772bda40a5c5b92f36fa4577785ff731e49ade8a892c1e35826f612365e35cb90aee3dd7c3503e495c2ed76edd04974691bde4bba663ab79296b2e21b10176b2aa6d7098b)
(br 105
(pk 9 26 0x31fb8f2656942f3c44797f3dc466d2f257ec178163b51aad8446622195efb95c227d91b7aedd2f0c8554e4fcf3b3ec5ff7218329feb8442f914ab52db8b4640a0b1caa93bf49ee76ad3e0f71432a34a0515f25c5df66f1bcaecb96cc504d74a8171585eeb473e7a6a078c5e98b2f802e28c621875fb31d89cecdc61456a6afe78bf84c798fdc7de7a09d51f51995ee2a2b45075e2b5420b8431a6f4171eb80889ca77eea5419df4c6832853f832f22151aba602de0f7788aba63c08e59f3a9bdc5621e45c328d9783cbf99c683c32954bcb54e2baf5039710374bff67d9aef6afaf1301615188587bf6447f0cec7217e9af3e21b2e0bf14eeca482ebd075ba5b151114aa9c5d37ae97bb7714e2ad1d450e4c123cd75ea5e9412e21ea527679b6a04e54fdde3d05e557585db9a67c0f67cf5660ca3c67752f26a86cbb8a5a76719c682329f4c6653317c6b3c17efbbf8a42af58e229f4082fae7142e77dd15c1723b9f1e4ba9c8f418b)
(pk 9 31 0x85a2c9f4ca19678a7924acc99883c9f3489f17255dc8a7f1de145346d97b8ef5ce3922dde88bf64f19763d4e4f31b209c854122bfd8e9b49552f4ab1f154a1c5ad29ac8cc5fb322a9d9033ff93d36a0e6bc92f4ab1f2562c9fe35bcf123e2ec8ac790be3458efcfd4eba2b31b27f40a1659a096e341ee293c76a0e9b19cf9e45b8e635d4dc0ed852aa9dc607c2ecad3ca8392e92592cb3495d2b35d9ea7319e4ee2b6165d27a6478551f1278fd66867f4b8dac8b155994db1cf6c971b99dea655b8f2eba848b7acd4ef6d4aa7d78bf446c93c854d9e58e7f1fa2276794a95df64ba3e9205e5413b8d7ae2a2c572fadac4f23acd83c9777089fd8c5fb37be7aed5c135d6c92efb278ad3ec34cb755c326295218cfa61bc8765a82b92ff3c8ed9eba8b10dc53527c9ecba9caa3b67a2d9f38d5ae39ffd9a3ecf2a9fd4dee21a51551a2abfa48eb3615f393c2b09c2bf7cf73b076cffcf54b9af4e7bfeb1dc663cfe09cf28f90a9b7be7905ba2198cd57c07a762b96616c73b994aa929b27998be13b8d68b7082f8b90b453c9fd78d97fada2cd57443a3)))
(br 190
(br 151
(pk 4 11 0x38ece2331bf38cae9f836974083cfe82d7)
(br 125
(pk 7 27 0x2029f4cccd6b7c846bfae73e29794f1cbd693b25c9e9f6c516090eef5574583d0282a727aa325d2f9f23cfb9b75597107ec47cb26d16de15bfafbfc4b62cdd16a6f3d3376623bf4cdf2e63b32a37540bca76de38c16591e3ed7ccc9e12c017fb372171c09f8fb44b9f1a65e45a7a9b25ee9e62b886694daae5f316bb9dfe5deab2d164f4df1a95)
(pk 9 28 0x38acb0d988a3b2d53e27c9459a4cb97e76816a43bfd5387727497d95698364f7188e1ebda9f83775a945b2d974a92e5d0f1436386d16756e97588370e42b786f450d9a65e3f9dbb5d1a2dbb7a552f6a48a6543841c9711492b815c434fd46cb76ede82335bc5499b20bab4e754dff65d3b7837a2f574d236458ca55252f217c59f050f8a1a9b4bc8543d9c3f8da9ccbba980865c549c5776e955d25d674bc03d33b766ef34593d10d3f25c5beba9d8bd4ca782fa5361e88eb3a552f812f42dc8cd19604661a4283cff9e655953bb72495dfa0aebbf8af4edfcc89e65db8dae11218570cff601c380adfed460ceb20f55d7a22a030b1016b07f660dde94f056b6916d9d41e01c53d17c2c67db94433e7ef8816a76bb8c5776e21b12f53cbd533a4f32edc510cabb1202edc9ee33edd41b9f632f42266364f086c5ef0e3ed6efc49f416232085a63d31f7a4dbaedc028641b1a0786c6af69127a17864d72f198fe21a5e9f90a6508619cd66aa371841caed77d86c67e671539d525bc667f27a7c3667d3a4f39d89)))
(br 125
(pk 8 30 0x12f76e9fb526920c08898cfe6bcda2c8f2dcbe0fb5f332ddaeee9a4d54dbab5c4376e979f7968b37b1013027f37dd6a48f7b58bc3d3bca92f239052c7b6f444d9727a2191e4b00a953f96f4cd79f17d254c9631756ba5cf70eb96be82845a8eb040643358fe563aa5c944f72e2f8eab71d60becd546b53e627a46af93d2f9f32d741ec132addc7741692fde7ce0f52da912fec6317ae6ba2c972a754975ebda953a4f36a98a09979766e12eeeea978d62c4781173cf4fe0aefb7563ef5f3baf6977dc4f47a7e5b88f4cfbedcbb973ec3cea9d547a09a99945c0a79b11fd6cfb3ef5f9d1a0311d973594cb4cabd117b857cc95c6d29789fadd8ccba090c410799b9fcd2cd79f127ee97b5c6992792527b8cccb4febe0bca636f3b)
(pk 8 30 0x69622d916cbb49dc95f61b31c8a86c9645b4f526c5ee531d967745f388a633b1d516d4066acb152f4753b3b86ddbd331e62f6cf9fa8b2d2f93c5d1456829c4b75925d2f0d85c9e36b2caa27d31a7f584ee8b2c9bcaa1762d593ff27ab2d0876e51dece1d486055ea31b8ba832ca13582f3eba2d2b32d288abeb62288ab45d86c243e160961079de499632eea2dc5bc8193a85f8b4c5bedcea9d8066fe2ad0279f09eb4af5f6d49bd164beb81ba72a3cb599e9434bf4187811ecefb37acb4a542e4b414974fb94a724bf7e4f94c36f935a4d14e5215d3b8ac756a5392e72f8872cd78b81))))))))
(br 212
(br 135
(br 114
(pk 9 31 0xb3baa82763a6a8cc91c7550c3b190ed6e3fb31d6e87a39ad8febf8d16e05672f83b7a9639ca9dec422d640896ef190cd025640cc61c74be4d1ea54949681cb1460d9e7fe73e7fc65d02bd9ab2061dcbdce624db38896e4c5efc94ebe874ab92c8ea994cedd57cace8142c1a932894ca60c3689ebf89ea4e998c17c87f732cbbe156ad99961c414154ddf33359fc7cb0e8d40c992c880d094cf987c701a877f4fc8775354b70ca8cca10fdb83c4726440675ed29c690ce39508974723bef7b54e757f60ebd0caf9dec71d39b8ddf210792a05879c223e5825f9259090371a8c872dec71ba9763475737d2f6a7d5716f6714e37bc5b652ff2c5b858a3174b38e04ef7e249bd8498a698ebe92763a3110048a35254d263ce08eb9f07194ec639181bd146c7228d2fa4e0f20c2c76e7198fee77e6512c0b91b)
(br 154
(pk 6 25 0x1995e90ac2fb0d7bdf53aef0e84ada6a7827f73aae9543897fecf2f99e92c4a71a5fd9c3a621e535b17e4612792d0d96d8eff43a368c0dad81)
(br 164
(pk 5 13 0x17fbc762fc384b5cb7312166a37185fef923d6e97e3642e317)
(br 174
(pk 7 19 0x1462e96c212928153439ec5c661d1aea9897d8bd34259640900149750adb042e629274d20f2f1fccbabeb94c97a7dd58723c7f1b1ca092c7a539223c43fb1286df65f51a4a5eabca9964b3bde0b96584433b16f1a6aa053f730e7853e4b0d85c7503c612a4a0b0e583dfe793db1d0e7f535b)
(pk 9 25 0x3f84a983d9eaacd65f1d6121f2dcedba37d9c92d0b15c95de621969890d9fc29e79c5ae657dafded23c9486cc73c1c2b98b092fa825082494e6c2b42d117db30788d1f5fbd4757c038f90b3d83a165f7abbc655b978f32c454ce724927307afcca790da7ccbb2a34d10d8eb63a99707c662f28d2411924ae653f62f33f52ab77d69250fc66b35de7ae3cb9132eb179c9fcccb2ada9358ff975f106f475950bbf16559ccd6e50efbc779d85c3d2dcb71a496a92c6bb3276e190b8697a469794674e37323c11bfcf965aa533fc9778fe4b71a4878feaba0b91fcd565e347f09f65977db33bdcc7fc21d231c0b8649ae66ef7b2e91e4b4fa6b29ca765709f8676d9574a6b6a59a8c8f2ddea23d9935dcc756ccf9974277b297f9627fde3fb115d2f72872d9216a8a6767262c2d4a696d964788dd4d72f9d494c547c65f8bea64a3abf395de4b3b113543b8d3171c921c14732f8944b4cc79df057a98f56d3324fd0d931eb5988c9fe381)))))
(br 160
(br 114
(pk 9 34 0x1c9ce67a496d96651d89a0eea0dbd882eae57b68866da7756d33d7013a48f15cd63aa725dde23e4320994277b0c96e47dca078ecb7428454f2cb69224027a0e258bfaa47c5cee2b836e172da98ed658edbbd32c36d76ea96e5b0b9b6afd8bc5704e657b6bb69cec3aacbd3b85c8c04915956d49baa85b0b9c228f0b96e9c4d77baaaea75304a1cec3292bd61a54575f96cef2f11f1245253526ede08658685a551a30dec32bd47a7d7e23f9ce7770b96cb7e027391f12d60850d9a44a5e234f93d7557bdee930cb713d2eb023ab5474812048fadded4e754b904cd250e25ddcfe6a8472ce5675120a41493fc7d36951d4996e9f3bddcc23b19dfe507a677ba4139eb22b788cb6678d3f1d5fe87389ac571d25dde84c31ed058bdd4c35b987025ed1a6ce77727a40a6e549714ef4d2f3d71ad8f74e2b6905de5e47d0ebf317e1a5502a308aff2c5e8955d3f4a834db4e4ee9e8e2cf6b32d0b8c6c10cb3385502c78b6e26c9360581a8d3b5eb2c1eab9dd2f27bde4fc3bc34a92e1b3a52f16dcdb4e905ab97)
(br 204
(pk 5 20 0x7747e4a342e6da2b9d25b2dc9723c8a06238e90577b9c845711bcf72e40b54139df4e9f)
(br 156
(pk 6 19 0x1ef08e95c321546b522230dec7b3b71b3e9ca785b2c47394d76a8d57528f1e63efc3bcb9ae82c1)
(pk 9 32 0x1144482db4da34a1a54360c2b6e190ac5ecb3e93b2170ce571876f656d2860c752a22878640c9dc135d6c11e03361db9a7380b541163e24d5380d396b8c2acab7df79aeee67b1f02bd19ebd40c77e304eea778cc839f0256671ca8fb2e3ac330e9c470f490d7a267ef20f0119df8374616dd4fea395a88b6e53a2a8de7a9b72d17e433b9edb973af1a7c2a049552b65dea33288dc66abaae02bd0a96ebaab35c14596b9aae021b46ab699e6541a0e5baab719ad2fe647b696c1170e9d9682769fb26f4f7af4d514f870265d4ef55ae65559ac82fc4b23259c304ef48cbd91338c88fb68271df6780867b6536e5932f3247f6c4cf4e5ef19b6eb95c0b6fdebf0c90a7798f2393c5ce2365e0a0413becb6174dbaa5b90ca7f6d4a92f6ab995563a9f5eba45ad71d1d41a5c3933d44cb16f67808079774af4733e29e6d5b40cd3a35de97b2e3a727b35ccbcb85c75ccadcd525cae7a8ab8d089ba70daf462f811b6bdb5d2e53b54d7820df794f993a90b538ae1e86d5b42b9de8d3569c810991f4b94838cbcce58cb09bfd08431ed2e46b55d24095b4547b31e986d7e9a520eef26dc0d4fc66bb3277a0bbc9))))
(br 165
(br 152
(pk 8 22 0x92d27ae76193c32772fa9825b66194f3ecb0a4c3ac2ddcc3cb03695332f953e93279691596586cccb6cc7eceaa72b6b9c32775f27fbe0ed12450b3169181b739290e0ec35f8ccc7da8b4278cc34fc250566c3217e8cf9dcc969dfbc2ebd11df25975094ce9c5711ceabd5f17d2e2f84b3ece53f1c38d4876aa9cb5ac16d367b8c466b126242173527e83aab26e933b864978b)
(br 166
(pk 8 22 0x94c27de5cf69e8ec4004c49645849da77144b055a2d100e3d2b325381fa8972c5acb3fa2fbc8f10e3a4b5328bc2ecb9d4ab4e6b16dccca2dc503150a7cbef3328b35b5247826cbb8a6a9d5264312df8f52eb6d3a7c86d444a8b2ac7cef1501243239653bb69977e06025d5dea756d1fd46e97ac146653e5727fdb4661d0efb69ec2eea9888bbd9f4e34f144dbc2c09c14f6ba56d90a3b2cb63ddb53e664d62bf32002a341a458e06f6fdecb9ded57b57a04bda442e066aa0a1dcbd0ebd9f0cb8a3dd93befc6653ea7a602765c486c9ea8d8e0da3d7e405aed16f6d715d4ef534b04f3b5)
(br 173
(pk 9 29 0x1ba60ca7cea8d87a8da7732978191e4b5d0246412360dfdb2e47aeaff0c6669e297e463496854ca74a7c44d74ea9385afe9325a1d36692169d7e235f309f7dee35d7eb5d86d977549b8746d19464b114fde9364797c2321b8ce853fde3c0d11d2afc0c4b4c757aba4de5f2c2ba9c5b7535ea8c3223b8ae908eb5a8b809ac2a23ef199cb7a8cc2ff790d4e6677a461d3ea4a7c60db494e44cef9f2c84aab750fee03de8451913a4ea7f4fdd8287f6616b4a1dce8fbdbde6640ca7a33a469e31d17acc431d7150d9c1c59f790559d69dfa69390be7133e58b2ff9729d4c8c5b3e092d6b07786e0b6413a9d9865f6fd118ea129f990aecb8641cfc828e8240d892243c9a8c1fde0de79970634de86d231ff9c45e51df82346c4f79a4ff4c42a632214f8643d34f1b5)
(pk 8 26 0x51a58a26b738869f0dad4be4a27d2d693e6a2412661543aa80da5c5027bcef1ee8c5a2f05353ed3529f3acbf7a6c7457359df1f65d84c53e4ba711eb223f785c85315dd482e96bf65c41ccb9de2494c476178952bcfc22c26a91e2b895474e138a77b3a92c94cca8d7e3a92cc4ee47a3ebabff5067b462b4948526f561096841a5c61d5d7467de753bf52314b92c69068d87a3bc51ea5acc6612424f5297e36833be9cef3b67069230e4b105d49d61b8a36875690d95e50d0b8e98386cbe05bdb8a0f1221358efdf8511f4ff785d2a0d67a0a3ae283d5b469e73bec8657ed5fc5a49818ed664afe770ec68ce7c84756a69231de5b6453b34a933e2c223a60963954e2834f92a5710c0696036a36f18152d093b16cb))))
(br 175
(br 166
(pk 8 23 0x17a5ba5ed77151a625a24a7850b032a8254e2c1ecd225e6e2a1cfe6a9554619ef113748279deaf68272c2d8fbf4feef9aaf32ee5855ed0ccd36a933bc9097166b10cfe1e86cb22e6292874db526aedc07a450e4b6a432f663de5ba5f4e51a9a2d267c2518af4d51dad939adde036976e539f16c69fb2493bbb993d8a393b505cc296edcd51a3b3de3c24e4e10f0953dfc8b22ddf65a8c2be6664cbef3d529dca77b4f8bb2735bda09bd314bd1afd6a3bfcc5765929994dae9dc06f60f4966297b2ebaf6b53db3e0a96fae3c8b1abd879e66b248fbf912323e1165b5caa099763e791ed16bd732c7ae8360ef53f9ed9222e3eef4f1d2948b5a469f59bf)
(pk 9 25 0x79ad1af0525f8cbe38c8ddbb8a4bb51999b12e6b746a4bc9299ad9c34d92586d3ebc4e2bf5d359088c6212bf6128e7c8f11a6d7418d29fcf21c88462c22b29359d169f67b514764d517c528cd5dc3d9df1d67256d8135ae309189ddc5096b243c4f01cf80f7bc7658554e652a84f3862465a4bc6862e2c93bc8d42c343bd9e42413654c5d93596a033dac88dda4fe79ae2351d5ca3212d85e30c94fd8f110a86d6755caa06a33c9ab9d65dc9328bced312d73855e6b3b3d64d40d4efdfc9282a7e5e2cbba4efc788e49f68f3d9fafccc945ec783ee8f78e5d7f24af8f6d22fd9ccb24da4219383e69ad7e3ff388ed43522bfb265e7965ae5b3e24892491a63d9a4b75e926e88ecbb1e42cbe303c7b04f6e44f6a4acbb7278a5ee02156bae9359aef9dc74635531ab59decc83c844ffb63e4de5c42926643dc9f7dd28bcc7ad235864b53828b761b8142acbe928d51bbfcc930476e994f0b1eed29f182ad3cae97b0d75e7a74b2acf242218b5f6c306f9a3406f6119a4d4a49d35f8545a8b4cbb6939620265a9ebb6192cd6dc4dad5ba34a2fbd233b))
(br 190
(br 125
(pk 7 24 0x30b52261652d094fd96f64b34bcc97754617bbd42f55dc6413fb140862462c632f1fe9c8153d32072e5306825ec4a25e16ba0217ded3eabc9822407cdc69374bb46538d03c67aedd3fbac017b4f69bbd3eccbd3c30478165e5d65b11990a8c93157f3b)
(br 151
(pk 3 3 0x55f0d0ecb)
(br 85
(pk 6 24 0x3da088a16bd4392d1a97b2e8110d1619820992bd06b2ac125725d3f32fcc13cec783dc166514841e06a1d3efe43b8d6a4d9732b1206fd67)
(pk 9 39 0x65ace453b51afd2663b503ec997028b34821eb92ed4acea73d93d4a86d265a872057dd320c3bd4e2cf2d492291e1e964f891efe1fe1f0acb91a46b509c62c7eac834c7fedc1ee1a6d8ec21fd8b1e4ef61921d948b65f39dbdeaaef31746c97739d5cba4b2d1697f147b0cb0cab8c9b0db8cca9561fd8218d88e47bb771504d4d35192e93bcc95cecb30e4a6dc68b5eeb9757a628b9f21cb2cdc6921e14ec8dd9c45116b8ea36baa74fc9759c574a907ed86cbc2c15496397d96fb22a7ee32c8f57af6a552f4fa6c4759d978124ee755ca6b2a365968ff8f798fe2a45fb184af349a0386452ac7abd0ca9b569f0f8d919de2a6f70e6b080be21f11581cf0b7ed4d65fa7d946161cb4d96cf4f27e858ea87629f495349cd63631cb9841a2863d55cc78dbf47fcb8ae39680090a6b06e16bd1ec66344f86ceda85aeb50a97c67e6b242d598b280169915fa85e50d9755c8508a028d8808699e7be70af2f1ec64b2c3f7c0a26c47659941af666fd51aae8d314bc7b1b3519d308f0e4f4f9ea3dacbe527a4aae6b357e2157eb0040dd77b60802bd436c0155d468d7f3f13f1877da686ce559ee9af7a7d9145732ef5db90a8d439ffcc89d89))))
(pk 9 32 0xbe9245972b6a7da9253b4f61a55f23d882913b6647be74bc23024b904ca9285a05a9171eda4332f63db497d86956a279a878690b8ccc94a83e3ec1df64f25efccb259a4f242c740aa92f10df2ea92d1a9377d7e4285432afc95df65d3df28d25f9b561993b0beda7e4b9a97e657b03df3c225a7a9561822ccc0d30ec2e62fb4a83cf25f29bdad8944b4ddc3b92e3ad349c97f0977b6b32c4bea6535313cc19ac9721666b907ccb68108e59962c534a3b88bec2e4f0992814f8ec2bc10eebf8f23e0c4b4aa05d546bbe5b6192ecbbb7f305db6c2799d96d2a25fd8269b2956cc4f5f205df2cf68271db5c1e7f4fa10c7ce2d68c5fa537db2e5f11d0f748ac24fac8c567066b8b94fec87fd3b18f06465530e3836b2c78931ff21d9ca422be58a77ed40ba1c8ac285a7cee0cbe2b908ef25ab7c954258e6bce6159738971285b8a8ce5ea1dc593350f4584bcbb8a2535ba34a5cbbdbbdacb38a1388c842b92eb33e5965b3d6749afd7c63c9c95b0761b3103d73ba2da97b4bf536afb32e5f59dca3509c547297c853e752ce23d3354981e3))))))
(br 152
(br 165
(pk 9 40 0xbb74f2886715f8e620e42939d25535bf4ee8b11b8c2bad0ef4f11e511ddf708def9f9207b77520cfe21cee9d2d496a4e2f1f8cfba8ea663d20340fbaf644b2ef0fecd2c396432932f1c6ee471d2e3352eea55ebe33b380d43bda2cd447234fe324f4ef360f4574b03cea9f2fb9ef439c3e5821015169f71a488fbc967711c1a6abdf696536877542ace9356a94c858ca1d2649b521f9cc38b17c32936673a73520927b2d64b4477bb80a9c9fa529fda2dc373de999fcbd0d3546c09a75f9aa2171dd621cdd49565ea74a7e6b2d15ded11a488e069d5ed5e8644710b99990f488996d78858b8c23e581392c860f4470c9d480af5d576e00a97de2bc050cc95c4377b992c32f69d5dbbbfd8fe09928b7ba1ded25592ce17e360dd9d3d25864f68d75316a98bc8604e9f0cafc95653f2263a99971af8b48c9faf0e9af2b8ea1b6a495f48866b0f4571d57c96c3579cc334e388b69ccc468d17ebce64717)
(br 135
(pk 6 24 0x538d6b96e752f9a97a9fbcdaeccaae938d98a5e4294f0eef0c996de0f06dfdce1761cd49764f6af79902b56cb394e6a6ef7fb316f19974f2165553fb13ec59636bf4fea6318d23)
(br 160
(pk 8 25 0x5965c946c91b120f24e14cb428361a5386cf7ea496a437866b958b777fd85719fddd05625947f0ce9d74921396469a6560dfd813c7c679e4d95c4aae05c4e5b506daccb63cc6222b5326d259b2eb49be714c5d868d550098b96e5bed748c1b6583d1f614b48e532366b3c4413b9cc32365a49266c4732eb41517f6b11af7ae11debb8ee7526e9373b088c5b964f2aaea83aab3583c8525ae2be30756b4cdebd3bae94c32d4a7e6a95c1b0bd912f243b95b4afae0daef18c2a34b77b5971d78d51e5631aa4319f79360dedca62deb91cf8153aaeaae0d26d6d7e72865998dde2193f86bd7392e53cbddb9772ee307c393f5788822d65e53591b378d7f69265c8e351715e2b09d8f6a22a898ceeb21711cb5d46675ddecbf7)
(pk 8 28 0x45b0bbcbe4f3fbdccc45365d05e7cee5f3fa4bfd349e46a71ec242b7731b1ecf53268a92c93ee15ec82f1615c254fc6332396dc4b94de21a7ef693c444d973596e2383c32b22b92d7e776a27f8ee9c7de5d07a49d2edc964f115eb5663f61432292ef3bafc32be3505e4999c74c92b45fef4bd36a765d16475e4fd6779864c6a708da9e774f38b591dfbdc6849236317d85d0e4ab2a69a4f4fd673db8c36a7cb))))
(br 159
(br 160
(pk 8 23 0x497f4d10c748ba7e27d952e97b785d9ee370136d62f5fb2c0cb7d716f0e57fd8b70f4e95d4fcd9362a35caeaf27c7a97a1d370b009bd27a0d1ee9b5659b685c431512d4fc271b13ebd3aa4ef60d4de107e1962f76ed74fc9e97adb4434bf2e07a5710ccc82f3669083abdf66335394de1b4fceb640686e34cc8553f2861e9a50e19319bd2f65b2eb2756a8365d9fafce96a432729aa9b0b93f7510d5e473521b25c9b2bbcf4de4f135420e6da6a72b2e97a7e74abc43a7)
(pk 9 28 0xe2bda978ea34f158886ce53873f8c7ecf70c7edd5675325d8bd9743af565ec238d8fea68b6a2805ab739545ea7cd5759e7b1e88ee299e17a65345cd662d9b16a50fe24f8a011b4d2b7dfa6a0f3323698f726557142e1992496bb352561593fae8b67e8c5f5915d163ab949b3692714575355d6825accfe7298eb64e56a2635525f7024aea749354fa1136f7fb11c3d4f85d8d7b11dfc95fe5a6945b2ea6fd0b9199e92a662f73545aeb8a96639693eb27512a737a8c464b212529c9e3af13e1965c96e2b8ebd8f3182f4e66406bd826f5fe8b0d8198d96eab25f2f4afe29ec8e3ab546675de624894fcfcf6d9c54d64b1799bdd0e1767a2d7acb531fc272dce34b1ed8cc7ab88e06f37156411c8d686cd56bacf7e63925eec474cd6588e1e9bcab75318e5c0d311b0eb1bf48cbcdab812ea239fdc6a655dc5465f8717d570d9be9c6fb3836624296efa446963f))
(br 103
(br 112
(pk 9 35 0x923af36397cd201584aa19093deb841c47618ab6492e61d870f675e6729ce34430bf5e729aac600a873941bed0c5ecdeb28779b3c5451a6aba85bbde5c08d275ebeb22e3d8d809dedf7de34ac8ef147e9cd5f652495e6b42d3a965d3aa4d9c7b0d88965992c8f755f6c71f95e091b3a8d61c320d8b833c56a2715a495e6b392c733d9d2348c871fd30e8de46c37d86caf1708da5db9ca11ba924ea2cb9cdecb88e57ae6a8b71b27e0dcc49ebc7496871153212d6308586f6d4c23bc510d9ddc2eba8843f679b3388cb4d5cb84e10da41a1e8ae7786ece1d42723832215eca8997398f6ea1bc30eaf6bbf64d8ea367325468b92c3dbab130c2f7b4b39d1df75972110d8e9b3b8cf8a4a15e48ea5b70ae96779deea1fbd4f673a0f5e1d557af7b5673a44724df8f7853f1d4e92123464446dcaf623addd4b9)
(br 118
(pk 8 28 0x23e93a9dcc8da40a21623b9ccd8871ccde68f9ddec9315c692dc53946f2b5e4d3ee2ae9d24fed4ab25cd5e6259ecd56b9268fa70e9bd8e11cb0a49cd8871c646518e469dc29b0db8aede4cc424322a6388c4374cc977d5de5a4d88ceab9fa48f8c8d76b731889798e6d63391f03d272052b04c2a173e9750d92e66624f9d6e85624326af3801007550e91f7b10ad25c82dd2abcedf3cc2526e28e8fb758fb0a555385c8143619a677d9c62358ad6fb907ace3f30cb3a9dca6dc525d4de7feaacba66a7755672585cc43aa159dcb1c62f3c20eb9b791ac77b0e9eae4c77b316b35d3c499d310b875cbcd4e314677b258b73d9ca791927fe31125508c7e4407a4c8c3f7395473fe3514bb99673ab5bf)
(pk 9 29 0x29c0f4db0bea2d369f1b24a93b1caa6b2fc8c2cb53eae7fc73e70e5f76449361d23590977afd74327343b2bcc125f9af65cc4b235d739941a98f693145864bc2e298909002ca82bda4c4ae4b7714bf6240a17438467262abad2a86c235d49a15be2d9b2aea706328fc557fe79eaff032231f0a6c85ccc243b92fadf6787e4a199f8739e24c2bfa60ffcc2bf2efb72d72347e7dc2f0e44e182e57b9a63b7730e7db53de5d2af1ae63d9d4cbd797ded6b977bc82e182ec48d1f9053d46dc19e1c2a39e073f2e8e73e61a347a1f93ec473ef03393e1c1b4adabcc8c462e4e6870da992e9cbb6714c6d1242b3afcc43f5b817fa567754c43f43834c0a2b14526de05d26e66c8d259c52de981ff657bd9bd0e39620639bf32e1b2cc0d3134864deaf23df606e35f4b9cf881609479acff43a101c9dc8f67310b926a3f1c62665d215eef7209dec321fafcde3d0e44afcdea7358df1a471cc5cc73a76e93824761d6e1ca1088fece1106c25c825edcec21761a4d7c42ee048d9dcd4b9a67d9bcc474d62277a19b16449092e6f638e61cef7576e0d0d98a6c2e0dad28286d2644af199f2bc4ff7b91de28fb72391fa5b5)))
(br 180
(br 61
(pk 8 23 0x6111532a8ebc6ff38dc94da4a734a39b3123cee53e292c1b26225520a24565d9b4bc320985adf12f734c0cd36ac5cbaa6960bff882e3bb9878a1050badf732f6770aa9e3b8a5565922e9860ae649fbb8ae4bfcc684098acbee28ea6b3cc653318908c7e15b984508ee0f7995a09c792c924297dc82b09d54deee32d31df8262c7312fddf6ff3ba8dfac2afc3a911d7ec8c327ba5064eabb2445baa5e65358ebbe19497f9dd8561396931c7e1b4e4486975cf07f4c2dc883c223d025371dc777c0b0fc4df0847fe0cd32f5dc248b56c79dc320d615fe72620ce31eaa9cd88f4dbbe2c12513cf3098f354dee6bbf24d9fce1194fdd2bd89393c6254953e2b5)
(br 68
(pk 8 35 0x19ecc1ec26f23bf58e251f1cad6e72abd43f17ccd69dda8afc239436a209d34c3abab827b7199ac025bf257a7145415ecb98ee4472d38d444e545a8c9e3dc9478d5266c23864c5ea921fa588df702b2653d9c733d88b565dc777bb8d164f5531c8926e654f4cd69b5feb87d24725af575fa4f16a5f7192668f74c7b5a624611e8f9028274fc468b352b9d2121b78a63278b2e553949374b5097e3945765d2615239549e09b20fe6bd5c625ad39908ef24c441c621957dca19399559ee3732c7bda424f4d0f493c4ba56d70d64cfcb4c64b82e734eb2bf9f)
(pk 9 27 0x7b0a91b52fb0a07b27ea63a108b31ae7a2c9e2598d924aa965a424e4574bcf66292442bc7086d25073a59c28448e189155d7c5f6b4d1dd29352516fd4d8931eabee414435d04e5f2a8c6b2ea23dcc96137231d64a98b688eb26b6a1cdeccd2f7e24c9e654d113b92cea414eece4a2c13b1eb33e3bac81d7ec98f5349e132422cd16694bcc4bb7e174feb8935fc9013ded2cf2869a774903f1c2ac47332afb99412940f6a1d9f530bf15cf484564351bf23c72aa9b8af5459092ff9ab534f9088c9ea3638498ebf93c618ebe4b84974d0ab3dd4656124f47dc6cf318240f7217469554ee293cc6c8eae2c5b9e97fa7d4ccd6955ed2eb457539cc1e15211d10c10f091e4b15afc15657bc963c3da6ed455214a1f8cce64565553a7ccac24be3918c76a2107c97140b6dbbecab19c63c9a7826dcd5ec964f145b6e2b7e9de4c7c8fbdd3449ea65158eed47226e8432d630d7dc950b318d6692ebf538268c2a9327a7f3d1631da99ff8f51585c264b3d1677e3e7)))
(br 187
(br 68
(pk 7 24 0x71975cdae4ba5e8b09d739bda74a5e3da146a5ede669fa53e2b8f7747b93bb710a7f8a11e2c7d3c5b38d49151c396771df9745bfb597233a1cf5c466610c5771516e3354bace09ce51703d2dce91a91ce9f4cf9f4d9c8d232f6ae66aac5775516978669c1753a6fec09c575564ba9c328b621d0366c2ee28ef8e1db2197d99a59676b98a1cf667b1f9c632f7f8f7f63f)
(pk 9 27 0xee7b4dc731b2ca33698f271ab861d552ea6ffd9e2e9d2eb2b1e6367a9cc4ab3e79a130d1bc6235ec8d3bde3ba50853acb988da632ab2d9e4b0d29ddf163d8495599c665873fcc7663f268cfecc42e124b7792918cc74a3cb0ebbace87250eaea1c978c3f3106bbc1765c8cc7128b858cbb9bda3aba1d39eb8d54b1099d9c21f78962e3387f71dc2a1d25deee65a8b18e462293b516e3b7a214645a73fb0d48cbec6871551a3f353e61d9792c3ac43bbda46cbba8e6354bbda2e2a8541f91b38c66a8b06bbdfeb245ad59cd287e3bf05bcf8e12f73499a4f1431fe91de6cfd6d552134ac88846b516678b9e21564296e12e338d8bda5e4b59d0e459df8a1dd0e42add670692cc7e2a2cc259fe9bd2ce8b623db5dc5439557ae359bf399d28cc445f6923f0f))
(pk 9 30 0x9771bbc4de1237e240a1df365c1382ad574961a91dea1ccb4963a6ece77bb77b5996191b2f169ddd55d534bdfe1759c2977e913e779c5bf666750f6d49f6a87486ef11dcc3a8d2d4bde6b39992c7e0ea6d333e286ae63608674cc9a9ba1db39d5890e2269615748571a6c3f0cc9dfbd3ca6a87961cf7fd3989eb504c23e308fbc23dbbcc237eace214f51b1c256fc93a11a1c87a335336387e429d6ae1d9787588f79b5efd8f61bc3316a5f25638499bdd646a9bb809a432119d06dca4b9ac73fe6da2a21d39771fe36432ecbcff2b8fb0366c55ba754bdc843621904f19dbcd7f8e446d711ce6191d395a422b718836f4361127a72a6ddc2331c30488bde1deca70d8370e77032dde6d725cf71de48e4f65f4d11d65a834a79b3aff0877e1c8db361989ca59111fd9f527d8b7ef65d2f119ae617239232dc8510ac536a719e39e09a49dce8857db48e5de1f84e4dfd29626da91cc96792e7492eeff65cd4ba9ca666bc51ac843235f77a9ca7561b5dc54d739993c24aa693dfcdfee38b0f))))))))))
(br 77
(br 221
(br 135
(br 133
(pk 8 33 0x9f05707cf94e0f2fcd07da93e2ec5723840467f125f7429dbd2d9c194f36d1ed58a7eae114777a033f2d9d93d7ca54974687a5ad1329e58e9ae37ba8cea8d2ff799ec7b549ddf25c1f12eb62568a696dbc441e37be8ea33a3bbd8f16e1e97bbefc41b640dd583bb392e5bba59d744566fc5bf98d86a36ab9ad3e4a238aeba978ecfa2dd964f43d7559bf7bce087697a7f5e428841f3a8de42f72fabc190f92e88ca5a3d7c92e1b3c86f2e83eafbf7e2759f8d2bc3b97a79271dbaa2a21bab8bb65ee76a179e480a9b8ca74e522fbe4eaefd9c75299becad8b87628ebc1ee37b9ab2d471d9f4a86ff7e8c876e657a3c49cfc6c77ddb395ff23aa5c663d41198bb9)
(br 109
(pk 6 21 0x2dade08d93dd559c9740a8e46be8a54eef5784b050bc8551c27a2eb79783250d473b0ed32068ec2fa20d99906f98b6665de4c835e6468da8e4d8159c7a12ae86cec9779a0fd9fa5b95)
(br 97
(pk 8 33 0x12cea1b3159c527b8468da9e057c1ebf4a92a7d24be365b9f54e1533d2ef96a4e0dfb8a55e2fb13c9674283e68171d58ace29934dc0ba5c1078e391e2c8baefe836355d8d2152f30289fefc9a091ec7a36f167198d9f42a732dd05bd3e47b1c0b3aa54961a0789d6eb1dfe47a0a8fec4fc3452ff23dd506c5dc92f3ed6e7117c96c48f4aa789e24f7390697c8f0959d8e8d5ffc8c479c688e5d751739129ad78bf8da3079e70229d1)
(br 197
(pk 6 22 0x29d6c7524c5b9afc56bdaba26d5e49355475733df445c170d27c971906dbccf4cd63b440fba8b6fa37d38b6c44f47a6b7d219265de0d4b17e2f5e2da3936052f39)
(pk 9 26 0x13bdc1f495d2ed919a524ed4322cb349c8676267e94aafde63be3c53d24adc0f19f59d465bbcc9574d5657f8e792c8be0dacfdd0bca7a37f83cec467ba78e78e3aa7a1dbdee86d9525c16e59dabdfe23aea54c6cf1192e8151e4e0d94fd9272d978669f799098c1e82de108bb3379855be6934a2059ef8e7be793f269f8676446c749ee8cc49671d7ec35f24f5508347358dfeec49f3525593c8da4f66bf432d15b2ce293a92d8e05b449f415e24a6b14ac9aa4cd07c9e379da143d169ee9e0f4f76f25667ebc92702ce24a242fbdc94cd3ff10bfb3ee846da67e6600825353d9f2c97d35979e2fb57185f5b27a0ac90a735389edd57bccd46a77460920abcaf2ad927aeaa79cc1a2581f8246378ab65989eaf1e8cbab93ece49ffe48405d43b6f7c8860f93d799287a4b95447f63c8b7463610de6793899eeaff2139a9d653e77ccb0f929aa4265fbac87aa729e086f0074410ceca45c1485cbe2b92a9c5f81fb25c951b613112ae9d8c50a0bf54832f59cf94b0c7b36107a8ff79e1470dfd1cd545725f1c950dace3d68b9)))))
(br 125
(br 159
(pk 6 19 0x258678d7541eb5746d3c8487afd2dd36254f8acc67d86bdc0dfa39bcabcfbba2e4fc09a5fe34a7d84174b7dd318c58d367)
(br 163
(pk 7 17 0x1ee67472792d2b336dbc1e9b1bf2d69a444a397e04a3f98ea917b8be2e294d9a586669ad427d799d30a49b2f596d49753b7aae4f2f9d4e4194e7d3ac13dc99755e61a20536449e06a392a0b1)
(pk 9 30 0x2ce3aacf96de4daf1510de4f4451ad59439afa5fabdd54040b3bf844fa4baaef5fad810b4b3a7d75992b788aa845eef22baf54ecb9acd3cbe4bd5f51bdc944cd9dfa3bc6b0cf7af97811b3b140a4bf4964040d1a1a27d8a4b484d4b46b7a4c47069d54622698240a0890a480d312d023d32c4baea9d2f148677f7ade65a53f44834bb5e0a4cd5ede4a12935387a8d2f8840e7cea0d7d3f10a6bddc22af4fc24b494522894349ae87aa716f3f4c8d26e06cbdf8c109eb7d9c82bd02cf7bf4d3bb4807e6e58359f659c5c628a7e552d9515d37b9ef05364d3377798d57c0fbc9fa247769811724b2cc5975391e5f6a4940ccb632020355eebbc930d00d8a9c997784b7945454623a4e087a3365cd94ebcba2929d781932efc329b48c5f53c1de6cbc6d06937490902c44c2fafd499253d4625661ea6c3dfe01f77cd4110f9b106932e351b0ccc249a66e23cbc5392e0d290911d1ade317561ace36835357c584f216192dfa12e3256589725f22e6a4f48089f0584a769048307a770f45b903141259db841e2b79ad3196ec346a8dbdf21ebf574d5fe791b5267347)))
(br 165
(br 139
(pk 8 37 0x4f41a446d755c53b94f2a2ed9768b0c7a9d83661da052e87ac3c1df2fd24a790a49f1d1f2f133d44d10eda3ffc633112154eeaa559725e1c1eb0cca42e786676e60ee499bfc4569ea067aaf92a7ebab3fb9a24bceeae24c9c48ca22aa09824bc5c9f925ed9f07cc4db59b90b2e0df14ef225f91c1bb3877573bf8caaeaa54d50925dac758d0c32a8bbd7509f7ee05fe58456a70db8077781c15f99564fbc73efbe22d4f78b)
(br 123
(pk 5 14 0x2bd46e292cc6ca0ace4b8daef71b1d3e7b91)
(br 133
(pk 8 25 0x13e065f3542ad960646647aea6d97dfa24bc1a9507abcae864e4a0ccfce2f73555765855bdab41de8e5cd455eaa408ec0525eea9564c0c832cec89ebecb13c19ded45149ba8a3a7d9cab92f3b754883d202971a88c8976b351452655a72bd9751cd52a995ee4ba9c2ba9dab99848551b564a6a1e9cf8cb3a8e4b9ad972eb327e753b39a9ccbf546cd1592fbdcd5c65507c97a7acb25d74d1eaace06404362e10abc6454445673bbaa170f7e43b53c1)
(br 151
(pk 8 34 0xcdee84e9686cddde21e29b6a0131a78ce5409b3d2cb28e9c1c5d924e274e3881660f5fb0a513dc54a9cd838bbaac1c64926bc5107a18f8e2d610fb910eacd8e25b5b2e73355b68f11c9266e2cf8873c026a18977944d867957a91eaac3c4e7eeef551dff6404d6b29f18c962f0f42a1b5f1b764ca11f725d9751e8c753eb2ebf778a2b3a49ed1725f2c7ba159f90649f049f903672493f66627124e39657c19a38cd2fa902ecf6c4086d4761cac689f0462f74fd8e0f65a48c68ff63132f0c4fbed7b2e4ba0504e784db312a83d4718e14a27c07614fc842b92c32cb35f92eb3fcad0c4970c85d3d86c757a8dab6792a55f3c62ae9ea320fd8a21b7183)
(br 163
(pk 9 27 0x17ba77d7d362eb098b34d9c64924851e1b09f24ec40a13888e8fb6cbebf08a07dd282276ba4bbbebf2f88e75cb066099e6613e4a1a382e2555a72df33d7bb0c363b5faab04c92e2ff51dfa8f948954724fbb504caa88acc97fa4c56fd207dc930417cb2bdab3cf7ef8ed47c7042964888a564be23a0505ac3b06ec97604476a49751cd6a77313c45034625489c74419329cc2ec325d7e293312564eda198aae4bafd0831557c1a730bdd17ff4efcd9673d2724902be294db2aab2c84c8f201cb20b7e0459c902dfe8057e4bb6d4ecf23d08322bc12487964b304cc8f27a0f32e1167dd3c92e22fe893f14b0c9f95d2abf25c18ea61d3bbd04e7a92c9ccc3248f7f9c52765a8c516893e8e2cdd38a3eb7da2cf6d8cfdca7824793c93834bea61896cdeea3093a58dace8eb25f6ad7e4febc5f4298877360d98878571d52f02779d60ad)
(pk 8 24 0xc330e49aa35ee62ea53a7c21aaef707c473549e8052141a6a52cd11928d01055aa99ed5d609047a7ba4948f7755fca89ef75197c4313d2d8207df59c11b2689d67c0b46bf4c7e34980923668ccbc31d2355d55ed1f72fdeecf067618dad43f1666245fa6b519ab8da2be59356192d5e5f1925b14bd044f1b2d57a7c971570cd4d6e31369e242aa55f04954a221d5bd44ba313d9462fdc77fc98117))))))
(br 105
(br 160
(pk 8 22 0x224375148d2cb17fd1498c4fb4b50522e0dd19c584a21134e8bbe0481e31a4c6c2fd65d8bd2f7796fb8d2616f53a5418d15a03173b01805754324052a9f552043aea4c3ef25dbcefe8ae8df964f46f369a284ba176d33e8a0ba05841728d3063d91b358f1144aa82c24baea4ecb92175becb2d9ea6289a80388a8c8a925565cd2ea65f918f020d25dde938183e34b7c58ef9f40a4902dea68baf078a6ea3489ee796c6a8c754c8b4db7dc1b9b5786917453f4d32a4fa5c57cfb589ea54de691bc34db52f0de5c1ba7105453b5b)
(br 120
(pk 7 22 0x129a4695a955f0336d2d26452a777a8c955ede038b2797a565785fe44ff7d54efc913c774c379ad2457df1b0c33e8a0baaa986ce22b813446051706cb4fbc53a575a2c53ebd4688a062ed234a899966b713f7562b38ab3f2228862b15cdf5e22d393e06d4a77c9a4e22ba6b6715a23946c329794d55ea302c9e5bb0c768b0f)
(pk 9 28 0xb381f416f29ccb2291214e51b5f4afb1cfa66d4e15c3383d11f0cc31e215d89a95907c6c220fc16f015d99d97328363d02ca1ace2ba4b0c19d8557202fdbd25efc41a50cea922b3290a7c641b4f3f49f4cec831a3e924ccec368be2a546f4953a7d0456d3bff2812cc931927178345ccf9384322493a9f505dec476088b97d653ebd38ae55d0c8ad4ea33b3781b04e2c6977be37c09d4a73951a751177d7d145ff7d114e9b4fa48bca8922e9e04c9e6647d31772e82626f1bcb2c5148f63a4f175e4089e2e57a295fc507d17af312bd9888f3e298fc8cd6c93463288ec346c5bbe06deb3aa9ee827d5355cd4474aaf4eae2b485d5f691dee286745929ad4e1b59da228b34fa6cb75e96cd40c761e5d03c5d8e63229c48f5d3bffaa7693dca2f9689b6bbc6da47c96f04e07b448f53d7a7c38bdf11d4a7c33164a1c57d6f18d286e4e05fbe92059c40dde0f6a2ce888ae28191ebadeef491441e4f0dadc1b459267c11d258bd16efb29f25d755749d1425453563388ce6e04ea89f5f4c93b1e067153828b585d99a81b24d126489253c7103a67e9bcefa6360f3b29)))
(br 85
(br 160
(pk 7 28 0x52812d852ceefd98d0e713a53606494bb3cd565a7d1a2bc8511755872a5792ff627d2f0208eeade0cecb798774a45cbad23af7996ba0f51c5757b0bbd1b2f23cba37cbcd30405ca5bd4715c97778df248f411bc3461dd678ae47a3e6335b090a224bbbc1a82a6d28d0f86f8146bee9c6f40e5c29619a51acba0bb8ea229b418b)
(pk 9 31 0x1659b79479f9f324fd1e2289474fd253c5fa324cd89e5b1470904ee9f49a3e639a4a0ad3642cd25f29aef9c57d3196fdcc34c0d04c22eebf07c84c68127e4725491d608ce6d47f631e2915869f43b0757b1d4e157ca4e7cae827217ddbc3c444452884fc9bddbdfbdf29e8e08a9c0dbd2816c2113b94f474f2fdee37832563a4ea79a333dc9b1761d9394957b020891e716f036385c6db8adf1f29d010f123e5102d849799b0a4e1524f5e819a2bc5d3c66221e6d80d9b092727088ba05146f53d1cc3715f2ed9261ae8db179ae2d324c920ccc93ee53abec82f0227b19026f7705e982e1a229de8ff65212a2e0d2543866c91eba7d0c575bf8a637da9b48626b1163ec97ed4838b0b671a618a790c0a4e77a9e5a1c1e14f26632b4717627fc9965b491475bfa47ae82e9b0ee283dbc4d10bbf960d6f176f951d14b3167154d9e47a2ceed22fd18dea37148b34ad83e3))
(br 55
(br 120
(pk 8 35 0x3a83c0fb1886939c5f22b2146e893d7987ac349964191e2d1b01bc986d50e03cf0ef2c06b653bf68e31771162c0693c51a53417439dcc6e2b7a2c4d07a25243be68ccb18a29aa2c326943b8a7751f782e22b104e1b49a8e6a5b4914745f93b9bc6b0e38a63a20677dab3cb64786ceed25922c58693e5b4c69168a45c8a3b23c06d9874f9dd4dccba2af77be0ba1432bd1a70cea80e8d3bfc51a48a870339a4df957930ee8c816a7143c0f4edde9346835a25e879a46ca7f901a7c3ba701b5494083c94d25ae2b797a8161a1cd5240381917097a6f8b1be8e592297dc535abc5b4fd0621e69324b15bce98d71645df8f90f8daafa363c3b0f51d6fe9)
(br 160
(pk 8 23 0x5b65d932cb23b57fd3df49d7e7eb468e618323e0de1c92fdc4efd32f5977a7d9d9d54722fd261cbc3b42876a19856cc377168b8b4ac51e7d761ce284424951d4d84b7029f8d30c2ed4238373e7757836d434086cc09326b22b0836ae0f51d057a22adbed4d3e9e8b44d655e5adf14974472bb20db52be0b1e06216b53f700715abcd6bf286d5a8e66791ae341e3a88373e93460a70c2ecf5796d045ed3593b064a725c2e0f432ca8ea69a8b8045d03f750c804764fd741d19f61a51d04998d05d869e9741b0227adb41b34c38b38687578edde2b90a5e22bf494d032d92e779ff5)
(pk 9 30 0x378659af110682730d0a4a9398702f73bef76a4c392d12bd150bd2740de8c305c1fd2c2ba9783e7d5f835de1b6d8ace2eafd24a925547dd990ea198c8a767bb13dddcfb29e1e8e7b8576f7da7a7bac9ddfe97abd47493b78a63a8e937bb538a21b0e2c064d0db45f61dc380c880f1cbb036422e3ddd2724bdc577e6a2810cc58fbb35e22d1c2bace769cabd6da9d1677c5e4901ddaac1b6a16d59539ad8c4a63711dd751f570b3878b0ecadf7cb0aab6a279639c7be8f9668e7154777089c4f2c747df2d1bf0798662710682e9604c647d47ff3fd47a610197896c42e772aff6f927ac34518d558ea4b9fb17fb9faf961499aa426a6ca990a07fd2339b63aab38a4bfcadf4b347c45ab07bf5a2d4a6c673e4533d3e17715dabf3e9927dbb947634986b7d6790fc9e45f08e1a3bd56d118edf41f728e2fb3497ba4cacf97dff8ccb6f74907cd1f6b608e764b43845153e331720bc5078d1d07e905d8be6c8c1d7cb33ecf4092e8c594543a9d469ac38d309668d8e4a61a3947cf17cde62cc60f651a4a83a222a8d47631d28537573469d7ad)))
(br 205
(pk 8 24 0xd1696ac56fde30b4978beb6e2f1e8a29a2f271e38e3d1811c5d1cf109113c5ab2e28a58e19d110d2b5e638182c17493c816c7f57d8be5ecfa486de74701e0cd6f57788e47a0a48457d8ecff700cb53dc6694ab56c7229bddc7b94b51df2c5a7be3b4485968222a3fc806717478d8e4f7b88c598f0b9f5e64a05df66a5364bebc4d649d071651692713594fa91596cf3b96c4aeab3c47563bc6b31982eb24fc6cde4fda476d1f72d818440daa2ce2e373)
(br 98
(pk 6 17 0xd1452fa08264f0b88599c5788520c42d4e7a7dce7a5fb244244e35d1497c630635c93551cf74f8f99feacb)
(br 120
(pk 6 12 0x2f35461bbad12d8de1763ad1c73cb2fd5d4530d24deee5953b462c9ad42929c197b16812f5a2d4ee07c969)
(pk 9 38 0x2163ecf3f5a4ce92650a847d4154ddbe2262d2b967218ada27168e829b6f8fb2354d2f906777d4767a4d49c72ce4d92bbb616d9631b6e6d5f92e198b291862bbdc939252a396cd49db2ad9e630a59757a5e5b0b8ec8aaae05002e600dd5ce34bb96037ba4b50193484a4d5974e733c17997c7359da192e15b6ce9f92e152d8ed4e0cd5977b59e82af46bccbed610c92e6a368968adbb3d16630437ba122d4692bf0634e8d92ced6038010520f1e4909c92d4074e2122bed1e23cb6345b0596f32fc7c23c62d135ba52aad671da0a345b5e2d6b65bccbfde032f8decc739aef5d45ace2d15be5a2fb115f8462ca5e679b50188bcd059e5f46afda4f507a8efb1d6e9aafe491a81cb1bd16fb688530021565a280ce78f804b2bab3a2d46657d9dd477e9e4d4292d59f1cc755644b233b396fad714b734bab7da28a22c00964d72c238f13c5756716b1a2cbb96bc426478b608e6d637afbcf071cccc9977abcbea396d3f04ecf65bcc8e148864a01417997dc446b5655a7e2264b91a29f3d352d679ed78528d09c83002208198ea4ae30ee967d57acf469dcc682cb35f78bb25c5e66a57c31ea48e1f))))))))))
(br 230
(br 118
(br 165
(br 139
(pk 7 19 0x148cc362667c3d6f29ac3c9fba38ebddc3a197578a32c68b2427a8366fd1d27e367609129dd3019dc8c773e2936d55d2a4bace750f574aae29c48f28bcb2ee078e257f88d8e3b0b81895ac1)
(pk 9 34 0x49fddde5f51b2c75c53a8183444d052be7e4b9cc3f1184954af11849431da649c88ea2e143752583e3bce5ec0a7a34f697a527d530053a1d2449e42d5841c23758419c5105c4ac87a4164c4b4c3a45d4ceeb2ff9f9ced4173ae285747d7819498057ea8eefaf0f40f6bdfa9625c2f26c41d575f835c56a58bcbe49ddc8f0a5c44f978e95ca8774f40947a617658187b671320f4e83f93a6dfea3b1d26661d225f519d81706c0bda93149f496ef5d1597f6704cfcee25a38e8d80cbaa31b1ddee194087ee34f39d46741d1bfd19d1c66aa7144844ec3c15aa86c2bf710d1aff3b83f221e88c50c363b63891564c1bf50307b0c109f1eaf527af25cc5673aae83d4b2023b84af836221906a379cb3c509ec69d496a32f932a6c2e2955ef0547f931c6b665be02acc04af74e6332285f2a5dc5e35ef7b5d507c752194715dd54796fa5c2ba66bc19256dac84834b3df5d25d7c237e1497dc44b8d8993a7ec13106480855baa0cb13f67e1e857bd3586ca696315178753f221d3aaf5ef740947b99d9274a96f948b9ee355f12e3683023da965dabbaa1b149d4be4f4c52abf0b92e0c75cbfb))
(br 151
(pk 8 26 0x74ae6f51c5775e47857690ae32c70e9ee6b73bd55d9ea0c4493c70a2de57adf9b3f23e63fdf2ac0d77c4f3ac70ed1ece2df2bb292a57613ce83712bc8fef198cd41dabb7c294abf117f83eef035c5f242a34ac2655de596fc093f2875f3e4f8b93d21e908393eaf2bb1796fd9213be4df3af895e737bfd2f2861b2b143ef27ce9eae25eb561b49c2f6726d7a3a1e1d3881b299f8e2ada4f87dd577bec2e5f0d27e7b57aff4bceae28641f0f063895e2bcf86ded8120ad759f2ccab1131d82b4fb148333f6527546a687ac013a40d04de3b7a9f86dcc6182bfc857ec797f672ce560df398f2a39832066a9f19f2578bb2c9475043a379f67e1757bfcca4b349a82957dd329b48345b4723)
(br 116
(pk 8 24 0x5f8e7bf3a2c965b6dfae1076a2c78aee6118ecbc425b8d8d72ab79ce767c1d6fef12d69b675121cfb6743a47670484e1299fb97f8efb3a8841be443848ab25a124f621d4994f862458f519de709590f5f4bc41e2b56706a4c6d7ea4eb2c782f4c249e3f168eac8b48bfc66aa0d1be4df21b2106c7e4f091bdcd6b0a6c9e221297bfc8d1b398648aa60d79af5ed31d71f42708fefbe07ac52e44f8095b45c2a9f90932c5ebd189e505ef1354ccbda74aceef7d86e04095f9d0df147a941f5c3e7d264251f8cbbe2260fefd74bf7538b6c8f889aae4c91e664fa979bc1a72a34eadb090635fcce53e9d5686c9bc520bde05c86e625f6c1)
(br 109
(pk 8 26 0xd7af9f256ea8e0d26c682e81799287b8eef0eb5fc6b3975f4554b4bc731b28fc528e2b0685c96db0d9d3d45e955bf28ee2159cc96457fb0b1df69abf357bbccd3041d57a067c8285e80baa979a5f64611a3c731e6bb05fe9f849a9186dc508ca5c60c4f89f4f824a7fdf93ee22e934a95e51106fd8f1b51df6478fcb249c8f1f99a7d3cfbfd13d3ee62ecbbea5de32b30944d438e1718313c75857adfb1c40447fd8ebd4e2061eb28ca4166b29f389157afa52f2862ec75c5030f58f26359a1c44d9c25bc68e13c4914686c83e661693b)
(br 166
(pk 5 11 0xc48eef9bfd5eea9ccf32b3fdabbc3b1f83f0b8b6bc93730919)
(br 102
(pk 9 27 0x3f455c77da8c299a77d9b9905c7e07c6ce3bd31ce82453367326d46757e8d4cc3ce6e31bdf627911d399a419dea937e88444160f71f7c66731d27d1c45ff0fc55df3d33412438f742132ad3a4437b5cce35367f50a9a271f23fae3ac2a35572873f35c3bb3dd6558898de431f73f7d3aa733912b855ed126754665c7f7c079f52f3794bdad715d32399e7e930da693f6f2a994b4570f91f2de64333ae6a9f41a755d265ccef683e73d7fb0a1503fd601399a985d5e306236bce322b5a68ac69b3824b7bc94fb2209fd088d8945cc29a0bd9c35b4d99c949ee640fc7888fc0f03dbd36aa7dace0d22d1c0d7caf05ced0261111d6f7cb8c8a18a04755d8ece68fb8e688bc51c7f493da48282bb1fa5585264a1af4ea949ce7fdf409ae5717f993d5aa4d7d20b46e28e8ad6866d20f121d398ec171f8d88b479f0ef8531f062178ece194155e71cf9670ce0c8fdfed5905736d8766df60a63e5f40b1eaf4f8ab0512867144f8dfed5905736d80e6c5c4faa86d1f212b35bf)
(br 172
(pk 8 24 0x526da8d779d53f26f6a7ede09c79a17fa8ded3b27c3e25ebc47b1fee2bb5f0b41a5523c1ecdf2bf578fc66f7068eb1caa1b4f0eabdfe47918ca2a31dbf8cf71d7153e9395437ad4532d1caf4a122348d217f16bd2e714869fbf10320c07b69673aea7a4c71e938a6525af89fddf73dc24528f086ea0373d9c21837b96adf4206c9ce2893487a12ca6eabdde6dafa7c123f719d9c637dd7b8251e452f87fe671848d8c7452ce60ff6e2ada38f5c79f62d6db4771108e76f09729bd71830fefe3e097d812767474de9b014be4793d2c010d87b376ac6f9f198fcf98d04f7820e4f487a48fcf8debef35a11e3f09dc623cf6ad4fd78cc15061d4f652bc8c4f0fce2d455ee3bf0e9168eed)
(pk 8 25 0x44fb290315d09ccd20fa7e9b25dbde621b3a3443c518ede7d9145108d8878c5bd189f97fdcb3834f38aaf155897a5f79af159d2f38e3bd51a1b665e9bdde3ab3bccec4793c763f0a47307da9cfc6451cc17bafb42f5793dc5667d2e75a2d739cdc78e1acd6add57c8ae97b31bdd6352ab38a58432fb1d93cb47e5791ff8e67fa17180e8c9e3f43f224f3ae2bdc06aa7f8e92dfa1949c6d7a902aae6b2ab8a664b361159dfe3a4b4bc948cb43c293cd698ee6670239927c76132928da3e9455b4709))))))))
(br 126
(br 135
(br 120
(pk 5 20 0x9a2ec762b5f83d46fc41390a792783453bfc9569e59e2e752ff5668b88f246ba72f9)
(pk 9 33 0xdbe42326ff7b48d753892a5e4b59d0bc4d73c691658ba082e6d2aacbecfbc7667dc083c62cb4f3f56ccb3445dfac712279d50a0bbc89e37b32dd5ec7a05ce0f3c96c24d64a2b31bfd748c97896deaf175bc1f1bd2de6c4750bd9c75fb15e2ee741d7188c87517d582e0beba05e663395ab4abf52f3ac6964fa4b3b4e908f2c5da3ed59cafd31b3efc235b7cfb82fe34857b5bdee1991782ef2ed7acea707a57358de464423fa7c8912d6749ffcb611fb204658ecb6a197dcb24f9a8f8aced16e79f7ab319b7fec20f253cb1c631227cf9369ca199ed436765f8658bb7b3dab615a6a95154465e6b9d557428851908e382e764fbe4e53aa0419d841f640bcd3ead9ae3bfb05c176a83768c4bdd5eecdd028d1dace4b91a4b67a9ebc1ee48137b9dee71353abfcfa6bc1128bace46aced77d276bf55e225b4e11723b2eafc5b9e0ce932ed96a44b052ad5a04816bbbc972025d6f15b43e5f8da0b113edefa0dbb46fff0d745c8de5bd9c59d127c47755ae2bb79ab56ba1b393b6668878d11b790bab2ccc5e77e6bcd19ba4f772a7e7531a3e0cfca017e9ce454e7119bfd6b09f2953cbf5b87))
(br 125
(pk 8 29 0x79624f7e862deb4dedeb4bb043efd2ef1b52156ac7de703f2a036520d5c069fb9cc6c1c2af22b19a5171887a04662b55df2c24cbfc3317cb5b18d1c37b1ef1e449473e82e1a5b0940a6cc7ec6f32e080704491e0f223ed35856bfdfa9796cf24f71ae8498ebc0b83e068f5fa4b4bd4e73bee091e6b220f51d84ba068bbc9980c4bfc0fadaced40301cd7db1b5c9eff3b83cb6d277bedfa69417f92c1eb39f746114f3bb2dc6a399b91bcc04431f5dc829605ebd07ec82c4e75799f7c5aaf31df8b7b397a1ea38c679dfe580d5ee46bad5b0e4b70f52f317c913cb09a41ed712117a8d594b65537bbe6b6ad4715b09e4cd7ecb81f7)
(br 120
(pk 8 28 0xde3e88a9fb3a22d937f93d00be4138e0b86896e88b9ef515afccf7a98c562df97533cefa7a304915541db79a34e954020f7561b67be49f4706df30e0b61773b3d14373e4b9d4aa6ae1de6e514fa2550943b884f38d1ddce41553c8ae2774d51b9c99062516bc1a82d97170af10aa1cf95852caaa4ee702c5bf231a79c4120694e70d928ecfa4f7eabee8abea68ff9dc1760dc964e2d7a7cea09d2755ce4964a3b7983c1b9e591c43fbc0677eccd1741bfc9a5a066db64b6c2b9caa7967df8ada47504b8b929338f2999265de083c14c67c473ebda1137579aceb50231a739cb)
(br 165
(pk 8 33 0x2058e59d3c1387a2edab07983f3fb9659436cdfa1b5ce3b0aff64f0da839119e882b661b7eb564f4ce416012ce79ea97319ea4f68a098f2c22e20b996449e1b9f1ccec1cc6fd73fb86c9738b470a4face23f2013b47d48a4cc6fd73be4976b15482f5234e5d6ac2ab38cf6ce2cf6a5008f72afad9197fdfa0dacee77b87be423a2632795ef715dfa9c9741691adb62b03f668c1887bedce554dea42bc17b9957e416311c1836c89dc19c5155d98762bb48cf9c66360dd91895957d46785538541e51d3c0dfaf965a53501e9d8957517229786c9efd3f68df2344ee9c551918c653b065780e0cd5e01da9779958ed5a25575597bb4877df198678a4b9a282a70f3dece3533d9be58ea7359541e4a9f3dec93ce2fd5bea38118a9c9777cfafb0ce589)
(br 106
(pk 0 0 0x0)
(br 180
(pk 9 25 0x7d3181e6fcf05f17bd4c734f782e320bcbc40e3fd8f7cf9b2c9f56c289aca4e2ed8e196adebf64049ec20f3b03d68b0723d9a51338850cc47eceec83e7d19f678a77f075073dd8c63f92ccf85ebdacfeda2f94a24ecaea8a4fcd61df7cb677f5f9f3ccf93a671132bd459e65ad2609ce2a9c467d9876e2d073ec76797e88bd50527c1ce71cf9ec1c4bf41e5b68a55f8ccc7fb2b19a5c4f8faccb60f9f8ccbd4ae4bb10fa70a2246a8693b3ff1884b0f4b7bdfb33cec630e7297a7d9f0561f753effc11fef9c6f1437d49f8b473fc67fd2ff5f86dd2f1f56c973166e29c5ab954cf19eb312679f69ccf751df9a9f176e28acaa429e49e1e27688bf6c8b82dd9cfd0e278cd1aaa0f4d3c92d890a9789ac5c55927e14dbb9838764bb259756ace51149817b33e09a0e10b66fc1777a31b6899da4666cbda238b247801133c99ca60e446b7b72acca655dffbad)
(pk 7 30 0x344ec8efc48542f75596219f45763fda6c1e87d1a9508eb89f9d8d846083967ef33b4135acad25c3bb38ea322f4ed1ab3a55022ee9c665ba6c85069f65146a5e1b47c76c1307e706f561db19e5a2332ec657145207f482aa738e2b494d597c501a3539634c5bc45c7b1d36b2fb206f7e4459f105f5a4690f)))))))
(br 146
(br 102
(br 159
(pk 7 17 0x18a2817135e0b9a5cdea0d8562e3995d4e22ff8ab34a76dba86fc4d55b852a93d5f96e728492b8a4b7b4991a4ec9a374c4684816c79aae8bb1caa957b4deaf299d8fc10e3d3f53eb832e85dc50d)
(br 152
(pk 8 21 0x9fd781a9fabf5c470cb2c7e4571b3707d4ee95fed6a46a637a0ce2f21c7a62f9782194bdad4b3711cb70f4de95770ec49a25513d16f6a569b52e412b83b3353aef920bc68b658e68c66fc5d2236579a5165566e2384a541f5d354fc95724fc6dcc0c9995f91da907c97de93d0d9e7a29356f312f41f2bb370a4ded530a760d198ce6da27d28503e8a6aa9b2c13c6af310a67e1bd717)
(pk 9 30 0xfcd2a76b8a466e606fd29f19c68a314bcfacf3515ce6579d9aa416ea6c6dbada77b4566aa3536dae8ba2c6f66200a17b4d7bd259af368d0a46c2971b0a7611305c36d62b8198dcfe93e43b31458ae062927e143780257be935519156e530bb5246d19bc4f2bb8c6f6a0be589f2a3e98aea98d8fc399d9dcc40d160f92c2e15a0a52e3354a9d5e2868cde1d2aa751bf5a928e2cd44b06cb71b90edc51bc6217af7b70a5b90e1a6ae5ef8279be9d166be5a0a5b9ae57159a8654c77df68916d2741ada5a91d6581629d475e8bb7c69a62bf7c5110036fe88446dc34e798d365b4a622b727e36e642166cb4a96ef95a0624aa0ac36e15c15ab660fdcd1f1f115ed90e853db363a0adeb0f8e5504367349b57ad062575e21a28bb46c622830cc56631ddda61c519a60662cab3f52969b6a8f8c8287e0fd8ded3eb8cb4e72c3a634162efcaf25ed7d496e519d0a87e0ab91cb99a8cc0b122bd2c32315b9bc267e37a9ce5c51b0e6cdf49a87e3a12761e6141a0bd2cc19d683cf2ff5fa4c3d7161c1faa9dc0b21ff4661fca93df24ad30df3f1b20a5fc3af4d6626a979dae4d70db990f4747)))
(br 78
(br 116
(pk 8 25 0x25a6cf4d0edbfd716d94139f435a70467d3121bc8d885feb8b9bcc682239f47568c68e25c6aa7e1911ded5da683023792ef6a9b3746a5ded6ad3f66e0323be90b91b5cca09c3f51c24e7cf2da069c3a6f31ef188de2e8a2dc6ab78653f06dcc8aee2d2866a2269f82751d4c178245e2806ee29c19d720ca041fa5cdef6af54e03ede81173bdf4ef5fa99430c9d1df4e13875dcd1720b8e91c73045a73c587)
(pk 9 31 0x3fc1f8ac246d4e2da09650ec8833825a59afe9b0be4c68f845fe464177089a5ac876f738cf4467346684aa688d6254cee8a3a2f52f290b984ed348d6f3e9ff199451cf446624c41b0b8b6e782eef0f93f23876a3b180feb9131cc2f045e94d38c729a30c4a5041f5fbe9046ba02766f29f444b2f3192e06e99552f7fd1ca38f161311f8b751c62cdd4c995fbbefa1e83ecf41e286f429d044d98d54bbbdfe6951d3f539bc74c48d6812957311c96620d31bdaa7519082e0d235d5b458960c60a7f16177f9dc4b87c8dae0bb98e61ed5beba5efc8d2d5b0d274fa194fc2e5b96a108cde1e71f042735cfa154fdea5ed3948d773519f53f25cc45224a311878b73b84a28524bf1453d33ea5ecf66e7298ded2f508e9d83373beda7314bc1f3553f720c1dc392f3a77948070ee4ef7377c9a1751cb63b06af4e432690eceb0a42e656fb283f119591abd459cb1e8dc513d7792e0f5be5b145f21911b05a4484091638fdcf05134ed4e8129d2e4b04918ea8f4cff2df4177a8e255a0b4dce4158c9a852b5))
(br 70
(pk 9 44 0xd38ddec5c56bb8c427624b66f6380777ce3e7079e514cf2205bf4e37688aaa9a937a88b7e87033b8ee1252033478ffc06ca07d1e0b6bd4e5b42cce3730fc74e319ecca70685c8de3a227723309898c1e7923d1f38a8af963c87d11886d4e3bc7392dbf4ab471c844b47424c7debf2a8cc8ca391c420d05f43343a8824fa9fbd4b6428f88c1db947d341806634e0f212df18a855092dc46ef91e4bb1cb5ea0c170d9c954b7c67967d1853f7ccdea11efcc6ff612f79d3f2f5cc9ff142a0c151214a28362339ad8b7a20ab907a055ecf8b07419c871078a1e79d77c89992a6791124d5b51ccf81089d89b9ef231b56fd7c84a0aef613cd19a21cc1d1ff872d541e281f3c8afcf07a8e840e1c40c5855f2175187e1282a1dfefdc72bc471487e0f33d5e282711ce841e3b11d02124f41305fe4473e7c14712326feb8d2b5)
(br 166
(pk 8 21 0xfdd78fabc2bf51bc5caa579156a8e32fd4bcc6a7390a8fcfd0fd6cff29b92ba512acd7cdb85b4d7714c7898fe591f3a32f5dcc31ada34588f91f12e737a8e951666460c51a4673b9689b1827a5bfd7ea0ee446c7d46120f23336ec497f171e31b98230ac7f5ca74db8243b7a9786ce6d7e6729fd44cad199d83336fa88578971436631a4b03e46b4a9c96744b343a122bcdb88d13ce63fbccf812bdcc76534bc227424763f0192c3b5)
(br 174
(pk 8 30 0x1e0ce9c8647629389960f391db19970e21f534a8e2167b2d8e4fe301a287eaf09797de03654d4154c10e430f8fef23d98322e0a8d6d3bf44f3c9b766dcc6717e954295783cdee331454d235f472678e3906719196d4723f4c74cfcb4a1ce7a044667b52bc5021244724b1f95e219d99fc61da615e0a29732d4b41b345c98c9e0f6b84a2d463a2569719ea5a0c5b473bd1422b8c42c63b7a06038b292d8e4afbd3b16b2d16ef96cc6e36a2a38ea1e9896ef90fce710a418483cb6a383f3925810861ceda90e061dcb779eaaa4501eb9f456df)
(pk 9 32 0x32ff8ccf59e4a7f8799865ed3b9888b06d241514f6a67578ec10d2945e73379dc2e9b2d94c3eba6ab1795897870277a8d5665682bf5039f8b455c1d9ee333df4fa82e251f6584b8b9189787168fd09c05468b578ace90503e568f0b77187c314b9ccac8f4153f5d226204e382a538cac2dab667a0a76c1c0f06214dbbbe5732d162ba7e15e0ecfe645fadd44422a719cef21fbe5842dc1a789f0ea387662af732c22927a3e1f9e744296619418901995a4a6cb479c68b2796c855ea39e4cfbe19697bf2229b2bda67a80177c99d5fa9116e32a916fc5757bbe3b078273d468708d9a8ed134a99b453cb079991eff2a97e47d4e38285442560fc9e96c1f8c98b3c193796d027927a8e5565f18575e53233b8e8eee353d4a5042d54731abc527325d470e120f3b8b737b2cee12d740966757a995f41d4647910ab8ccb450976ad25527a125d0e631b5f20f40b2cde1914836123f5e2829dc31127765a0a8a4f06e9825a5fa67fa83747109199568f0aafccfe32aa50441ba6554a9b7eafc0b12afe8e7131894e33794a288c754657df8f))))))
(br 114
(br 133
(pk 8 24 0x7577dd46b3707a8e394796e8469826db29b642f77eacf8e71196689fb996db66f4bcc55ef20623c77dbe840d4e77b93894852722147a0b58db46dd23d288ea6b210c720d8e03a67163c068f3592f19ee4acb268d8971e65e3a983c44b7dd4e62b9c4cfa7358ba76a6720f8ebe444223704752573d2ca0eedf0edcf4ddb2314fc36d48640b63b8098dfe428e8de76729d54e72523f3dcf2d165baac757b8c744739504f9b3c5)
(br 139
(pk 7 25 0x38a5b49cca4a127ba5b5205b6c453476a70ebdcd6d484b9ca5de4daf00c4b3026be991a1b810ec74623b1d25f8ad49c5c8ef42af40b8a23ac903eea65bc72c852366b1d3de05cc21e299fb623b52a667abf8ce68f24ee2b9311d537c9c5c249ebc038071a45de24d6f36392a040b7f8ec96bf4d8217e178296f915b0994954ce55e29097051e8123)
(br 112
(pk 8 22 0x8f788e6b33d3ec1be4d52e8b8ea3e11b18462c122207642131acbbe65db51cf23a67a6d9183e4c5d238e2c83fd36c952b86d192d85c0cdb732f6bd971dfce75fa33d2f41b58440e2c1dfdd99b05bf65b63b79afd85ba67a28a2c5db3a61bda93922233bfed4de68f05d4f8a13646478ed2f210ecdeb2fb1f89b721bf08c3c239ddb1cd6cbfc2abdc59a18c8c223f0cb1c4f449f8e88809bd8bbd5e0c90c121711a6f987357cda653722042467ec229b39bec327411918b1d4c6b653e2c1)
(pk 9 29 0x148bbbe0fa83b370367310a6712e5ce01c4349afc731cca4e82fc523e3a576a711d789940f8066bcc9a4dbf6a51671211b5fa399e6099849b6ba1eff20b90a594655b2308669cb8ac7935abc607bed00ae92cea6567886368e7357e7db3716c8e6e6360f83d977799eabc8f25cd4bcc58f35ca94ee45d67a15f8cf62c74e59c8e6ce749ae2398e68f1b57ecf733929aa7133d2b11d654636e6d75de1c7bce4cf8166f923e07ce63ebc5d2ba9d1ecb1217e74a2f069aae911dfe0fa4ce53335876ce7540f986f7793d3a8f2623b7e9bda22e1df994f5e3a058963bfc120d357e4b823aa97831d57f96e7079de3bf64103c52dbd88c5ceefb38b745949060493058bf82e55e255d03c1afc8bcb38ace65c0a0cd8deafff1c98a3c8c46bcdbc85119ff8efb345c8c4461e98dfe8d9533c4904e8fc88129517255cc3207e2e1afb08ef44bc4747dfec75e92e2b866048f65c9623724bc863a837cc0fdce9c1bef1c88efc0bcd09e32e92c435e94810dd4524b2547ebf176cdc647d782382bf61424e8361f88c5be377d9c2e9d5054e651b71892591e7d94abc1b7304e151f0fd7eff6386526d14d1d3b16c25378aa3d3))))
(br 106
(br 166
(pk 8 32 0x2dbed16a62b8c7dabbb6ff4bcb6fb634cce32fdab4632dddf214c52fcab05cc75266499cfa65a9e6e00be7a7b4899183a46e23b0c80f8de77458c94331f4da911ce53890d7535cc5d2339b939cb5ae63c8d98d74b3784774fa1b754cc8651a979323bf304821e5dcdd20b7da3918091c7d2cdbe02eaaf4de11876f59bbe86c23979b6433112f2e1274b5273a70ae25b17d9bc36191d8e6242bb91c52825d2cf189cb30aed2a74782bb4b37834994bdee4784fb5741f6b8248ff3394e7ea1130b9990dbaa749326911d2f395977b432a7468c6f3127d390fbe6f68fb4e6965ce56ba596c540365ecb9a4e223ee6250ef33e91f1b678ec19157db188f88d464f6319ee7999a4e28779aff99c67b6c87ae18ced1e31ad539cbd426ddca1e017508ad3c5)
(br 159
(pk 7 27 0x4fc435e99a546523359aee34bb98ea4bbcc5733804ba1b693327121259896fce46197da6f5c85459aec5febd08dd74bbedcce938c6c5b95cdb6336d2cdb239c6736b0373f15c9643643e0179fbaa344345b9b2e635712df66b310d08df418d00bfc32991d68d1a97b5dcc84573b16e731a962f739b1d9f4374e0911d9c3aaeb492e09ce2e73e8e2d725c84794570fa5fc5)
(br 173
(pk 9 30 0xd73aa5e5b943394324b0d8544207b3216687329e5fa7d3a7bec75fa6855ef647d63f9c9391ce739df49d28fb44d0ff965ee4b257390f4efd7db1c47726b90cc611cc785c5b41e0ce1e2f731d91169dfa1e93ce224121b5d50740211fdc3e06615b2f7d49487ac239fb19f3887fc6f7d4d3bedb707bf51f5a22b18cc3ed61af4f658f73ae9affe7ab95f815f6d0fb8a7b2433d52a69643e5391c0f63d11fa12997fa5eba870a19a3f77a1943afdc8195f9ad9773a261132e3cfb219df6796a0504eb8b79c1b0fd19ae6ba287014fdbd97a7bd07c9b32e8a2f5be9d2f2dd36c8ead759f726dc94e8f730fb12cc4786f5d74963d4a5a24f07d2a6b8abfa63a9ced243d3a8c24e6478246cd7bbc607fcc1a48b9d6731fb9eee6f349b3c43a21d2194df76795cf339b8a1e96e47a6c95009cfa9ed5a7d38a99d)
(br 187
(br 89
(pk 5 12 0x5ba29358bdc6912773cc24ebec3a71c3d1a6ce2b323e0a76cea67eed7519dc8ca773)
(br 102
(pk 7 26 0x635fa4d9ef54396b0a6b441169c7a9c12e2f197f465d096629cee583ac42ea34399a9dc5d132fe342a09f729d7e9b335dd729c4df7dd2e339419694c97ee30f8c6b3ba8b424d7a734b0b995d7314359cfaba450c9cafb337167e114d55)
(br 68
(pk 8 27 0x4cd39aa32c8c483b10dace2696ea3a70a45ba5955464669739d26bcb6d4ec432ff3cb44b480886a322aae852d6d2de1c5b8e77b48b7a7d2aed91c238b53432fb5bcd829539f5ea46a33490bfc93662e538916fc65397a2ee6333978a1d7143465d74faf525c36714b08f1ee312dca69093987c9fae8e8970bdfed13499847574a8482515c60bbc82e1f23c29fb03e9fcd86dc519c387d9b3cb8c25577da1c2e2d14e8986447a72f5cc050cbbd52d4645919ac475f9a5ee12733ae38d1c56b22600a5a0d2eb984ba5d384b8b291cffce2b32f7ec7377d7)
(pk 9 23 0x463ebc4e2cf3a5ed3493722b1cb546d12a999aa628047fa50969d8ccdb88ad693793fcf37e1ccea678fcf0648f539e6b735efc5bfd8eb286515055acaabf2674db8e6b41563cd6847328c8f31b2f3398f14865741f47ce60b919c58b22a8d7f00f38c7a283e231445a23cb2fe8caec7d66cf32ca7d71d45b98a31722c4a1cee0d3e98928eb8a44c7321148e68a5766916ecc464ce226c7a2d36e5f8646d267613e90b3fdc2bb62502ecf5e52f7150e773888c84aafd39e8d8e403851623ebf16e2acfe763c64026794fb6ee6f73948f911cc3e650baf76217e7354ca4bf5d46ff719191f6b11f7991abb045e4e651714736611335a47ff435c7c3267a9f8aee353b3c2a8668e02baf771bfcfa479d4a442e31a63ebaf322e9ce72da6a59e8e68f2df9feb9cee339541d84aa5a127311a7e22f6b5411e7334a7119abb38ff42a1dca2a763a8cd272b3dfa8fa2dfe5507ce6112371c026bf5))))
(pk 8 29 0xc473d66f75351baa2e728643652f69ae9707c44df62398de6711123e6a999f4e4e23947c896887ed41c0da6cf7225eeb837525e9c98fdd907c73b1395de323e669f91c73461e189ae2e0d05c7a0b91d4c574fd6e6bfd8d5724611b2d009c969668d8e65bc8469885ace2d161739a51674bd215364db9a70e8b76aa6caafb3935c8d1e06b9a74138748ee286c748e98f94b1f7efb0a6c85232630ebecae7ffa9f68f08e7e11d3ed8d4fdb8d2f715ae0f965a57aba241962e4325c8a12ba25d36664533d11cee44cb3f67491eb765c3606cfd4e72e615)))))
(br 102
(br 82
(pk 8 36 0x6659dc905732d10b9487219af9199d4e5b68ea8a4a930d9e535a28f96bf50ec793d21e962f77ca41959d9ed5bfc95df47d857259e99ac66f6fa95f465d158fc212b219a8b56afa383fcb0d2e2b2ecfc665b8dca3a3b88669579cfc84295a6dcd176f80677f90bcbed34cf2c8ae6725532d07ee534abc56b6659d2ef65db6d13733836569b26474d620e414ea424159969676daf93948aef92e5582f5559b45477154675395fe9ac29ac8a690a6339b6b59626dfe4dbd5dbe8b2d96ff19eed4456cf77c3f218ce0a34a52385ba251351d1645251d396301651d9d35168291)
(br 116
(pk 7 23 0xb6ea1e25b10d1dc612873ad3b56e2b5c1f7c90e176616dfbd6853c384af58bbc36777d85e042e94496defb5eb8a7716d77c742fee28fde8a198fc8af93b8e96f1e3182f02770839c6ba36f551c11e069ccb9030ebaa3f7d8f7b8eb98ea4b59dca0b98c958f3aace3a4b220885da27028762f3ddf4759731a9d6fb9)
(br 46
(br 206
(pk 8 34 0x19c720387e804526b66e286c558b27b44f2fd679cca28ea731f6cdee873a9de3d46157dcb6871d14a9c36d5b8a45a3812fbaf29d5e8a774d9d56706bbc3f1d5aff4d0e6aa3a6cce9a1fa1cb5fe1e39a051f3cbbdf2fd67b45160f02c52723a39f7199dbfd35a41db32daef82be9b1f9efb3aa28da5566251f61494521e2937c93c69fd1cc3c0f8b3b95e0f4db91d1cc1632d19ee3f7fa683f871550f472bc742b29400a9ccab45d87537d96ed102dfec286d368b4d22a8dee5b0216959cc3f77d1700a6710f4e0d91486517a4c1e096b59c2a5a75e3)
(pk 9 29 0x36a3a6c2b1095e2962b4779a4b16cd92a2a40a538a76cf26f1e2def83d98e8cd5e5a3b4d8926c4cfdf8b344c8543a6ce5c68b10c268ca38530e730ae8ddf3079a2121bdb5167178ce3334a67955fa67a8fbe2a80ee338ad237a7a267733a894515eb4e59e15d092a8e550fce6f694726f07398ebbe0f3e4d22466aa1f8b68cac678ff70495e812db34da1dfe9a3a8575e8a2ba00f3287af3a9dd362daff0683eefc795e738f85742116bc1e2bd9bda0d4dfb95ee69a879f80faf4a2a84887ddfa17117be4ad115699485527a6a7e42cc577eecf2577f0a0edee249527b1cd2aa6dafd68a6c2eff723c8e6176a236bbe4eb6e78252b3278cd094ffda2fdf51b6849d1cb5cca414aeef1d39899f1e0cfde7efdf5211cd6e2c16c4b9d19ee725b519d6ce3de042afb8899ef5ecb928de171dc3b3c81b3b30dbfcc75b078fc7325518eba27c6154defb77c76a6d5b6d2f1573c9653289f6cacc75c53ed6c6636e359dfac71cd168e46a55f6a351df2415d4a63f27ee60f92d6772dd))
(pk 9 32 0xda05f60f2dbf4aac70b890cf1d89378a59f15853ba3e34b58e83b7d92d853b9ad99cdf281f74d0d26b254cec79d41e15e3519df637f95d0ac41f43a34efcbc5b499caf5b0e6b62e148d9ca4b1becee2900cd8cfbcaf3b205df3dc4954e53196d0bfcf79a417443b065141a4a42428897a4cab386d3672e788740ace12cc40e0f2a14a7ad155ce61b0ef8ae4ef9d1ccb388fa96d8531a1ca26ff4da31ae0911af27a8a9b25778ed2a723a777a8817338a17144e68b2a9f64476249469429b397dc77fdfe44533f8ba2414766bfcf53ad1b3d1dcaa9a21450f35c67a4b05e3ba2a8cc32b3c1c749436805f24ce5b3190a28acee2bfd0ed590b8d8e3345396e9f266ea6b53d1c18b3391dbe48534db7a8ee7e39738159cea7285c96cf04cecf663359fdee9ccc6a7ef96c6605d9b1f746c67fe0e5bab395456a7414554b674707b8cd63f17a1ea3998cebc66ee4d01c8060415c03ccad))))
(br 98
(br 174
(pk 8 26 0x1df020b8fcaa65a79888e9a33092157adefb1076ce8243a97270e6066deb4c9977af4fa4b9d2c29f98a6c7d5a46535b0a6cd2ebccb4783f39d107842230fd2c368d579cd1cd228f2b0e19bc3b911c8f3aa4da6fb1f8431267f99d83b128a1df9696ff1d93da21b23ce4d3c61d51ccc8ae30f4bfdd557af499d704bdb25cdebc5eabdb7c72e2af03c551f31b8cff53451166c8f29)
(br 166
(pk 8 31 0x27a687467302bda431f8f28ae5b7780f95f9813de83f50d74fa7716d36cdba6c796cd7669b18fd91ff3389e69e0bd072316a1f44537db33b85cc68f8e93d4386caae42bd4c51d72b7c9f5fa5563a3e631233d36c86414dba6a0ee71120a244ca791f1fcb298e44609cf3f7fb0ee1c365b07ff34704b6c368a168fc67de3ae90ac87111f9687a5e6429542e7bc7cd70229b94088da44553349c4c6ef2abcd1f4d1d65bdf8a08c23a60b8ffcd5e535b19c3b6c3b6b390c8b6d21145150cb532368bbd41c8a963b3314fbc467d658908c2b8ff6c1fbcd6bda35211b10c96d2dfef6a839c5a211d1cee9b439158cf3e28b6bc5def6908d1ee5)
(br 182
(pk 7 24 0x368292deecb8edf65a3f0a8ad7a7732c5c9794ccb9a9b3b8b9ed3a4f7db52a39883dfe4633af32c2a122b47da2af7fb3d32ccd4c899777a6de6e2989ddb6231d4793f33d51c457ed127a8131e8f2d25ca42923d15c61db8ceed22291ec29325b83502cb16d7b88a011d5fa8e5571e7846776b)
(pk 9 30 0xf76387d331ddadfede5b16e996fb918e52a63af92ad1c5b73da9f92ee53deff6cdb123ea7e4baea2849edf319548b75351f093596a10ae3b96097b7ca41f810e56598f1ad0e6f2966259195c1f65ded1fabc0979b58a45468b4f19e6e27150ecf4d8cf4232db7d5eff2677ab2ebc57e63f3e98ed3667a5ae2989bc36451954c46bf7711574273c11c033f7f958a681579f43d2233ba6edf218bbc5254a4969729f9b3041c1375ca1dd6a8f1f0a8d27484f18d2b7df63a72cf1dabd7e871171e156b0ec81199d9dd8e291dbaaf5f83c4644777f80f428a74a98ac46bf51d41d746b8fb88c734edb1ef93e4aaaf3a78a05821c787e23be5c9ad98a7b68a5be431991887cc2bee07e964bc1f95c32f30fa35977188cdb7d089d7172fbcf34dbdaba19f1452223487f788c763912dace57b59e7d658b6ea73f4785223394bd5ea6cb159d272ae843798898cf659159890fcaa5a40cfd5ee3394cab65c022e949a425c5136e973bf534e52d083bdde6768171f3d25d2d0db8c524b7da5cf334918de39cb2203cace3f33eabd1e4a9d5f36b255e63b7159621915c7bc27))))
(pk 7 33 0xe88ad3cb562d81458b53c3d4bdf6632daeb3c11d7f735c4b8a6bdbf961d1b7f8771c23478cc804ebfce5d101b748f1f9a266d2a382fc62d3a8899adf8708fe3453888f6b01d2db1f2f2ef568a2e0143914cc24ea43e3d6f8edae1fd394e47bddce5551cea7286c3f32b1ccc46128711e67))))))))
(br 203
(br 152
(br 146
(pk 9 28 0x34827a4fc5753a870e3f350cdd38afcb42ad761948d3252659a38b6f5c6594f45b11a44b17b52a6299496b8c6c1b7281bbd7313d24d714ad6184a991986ee25cb213d2cd542412d4e2521686eca4c34d5bb8525b4cbe3ff45348154613c603599a8b78c279c9314935a909990697dc6a30973989a4de46248ae1f057d7e3cb1690e79257a729ac434fc56e33aad511c573aa754275ceb64d4a0136d7398d46715f9a87cff4219913614430925cd73c8f82dba5da27b6d4505319aac88e7137bdb5c656d3a43697e5b98bbbc2fa0aeab7c944b5e0bc93521f29daa57aa93f772f4a48d218ebed5f8a602f79050f65e0b94ef4ef862bc5c361a45bd43f399aca2f73a5e7721678c8249eb129c44756d8b6ebf17359dc1f4977ad096c377d3994cc97da96788e0f9cc1a77492b832b7cee6aafcc3db6781a365f4bcc6e94eaf31518cc5d7a71614fcb2445f2b8334732e992f51a9c9c3b9)
(br 139
(pk 5 23 0x1750e9210753b2ec5e1eb3c470345d0bc5aee42a981bf68d388d51ae6ff7794f8d7a23)
(br 126
(pk 7 30 0x39622bfd9989072868d31a5e6211173ee7ecf39412ea1115bfc1ed11b5a82f7f5ef305ece7a84a5c177b8c84aaf173952f37b0bcc32cf30d569c539198b4433ae7d9c8fcbf045bc9739623317799ca53e5c38e521e9fbc235b0bdaf724aee0480a7283f751b0236f0ca6c96a74962bd59cb6e777bec2ec30dcd05d46729c446cb09e3)
(br 141
(pk 7 23 0x56e45d967bdd4383e7292b0cba520aae69face752517d719a5d972e99a2deecb92ec4a7ef21c2f5e05dcc6d496a2780396e1767bd4cf5649b9c40b3322d16189164b3245c949615d7ac329388e620e8b779dd75bc2d730938ade59c84bd4135bebf159c43d1b5464f0a62c1e5aef612abfcee665b23)
(pk 9 34 0x2e87e7d8d55be393167bd4565759ce577a34a73fdc5659a67288afd1a4a09cb286bc629718cbc0fe5c5bf646c8041b30feeceb8256cfb3794e4e539a5eff59c9715944d7f0e8b09dd0262e04d9eb31cc3f46bbdfe97865970661cde5b3957a17538cc8b9cd6470491b8cb2fb188baf568de17aac1b5ca9b8cc452bd9233f329c6725de23b887ddd5e2d4bbd67799caa725dae9a395a7545c6a464f49b2f45b2e391b664282eb70fcb66f3171af52c093e1dd07376df4a7b91dce6215dde4b9127fda2c53fb5b8e613046ec9aab798e992cc662b7112c3af41649610f4c6fd61b2ea68d12ee631f324aab444917125b05ec8641a65ee9678cb23f2516ff6ef30c2e1e9cd2f722cb9872b9de9378c3f07ff6d7798d863654e4cbfcaaa67287a5b07c45de730e0da5e1fb2ed71578c730ea672bbce22367bcc8f963aaf4573552f0c8b4945cde4bb5d971287d34ba1caa91cea3a64b5ebcafef394bd46b0d8f4026b31b6c227aecb86d7e4221b9d34977303629f78b28cce1c155c9ca632dd1b5e4ba5ecb85c362acd1125a64d231afab6dd56257132e23cb0374d24462be377)))))
(br 159
(pk 9 39 0xb33f3ecd6a4efd31b5c4d7bec1e03f859a28fc55529ff10cd55ae9607f178cdd25b93ffeaace238ecdd13fc65a55c70346dce156c8975b7ef3355363491a12a388efb4d7148d30b4736d7554634f1b1ec8d2fb5e3a99b3c57c158f3a8ad3fb29b0f9cffe6338ee9aaf8be17d9af574d54d469baf87059176a2beb5358f799aa9a9f2db629f5d3ebacb25becaab2126aa668b49c5284b98c3e80413bccd45711dce7d53830aea3abdf60d348d3166a664f892dd3657f15b66aa117c5f6bba9a9ca7158c960974b514d4dafc8497dc24d6b5c960faea2d9bf5841e4a12690962f4cfb9b7f96e4611a5b9d29f9ab3e72a9c5d0efb7b897752f6bcd4bd468d8371615cb7ba3a8aeaf5d46cbcd77549ea6c2adf8841cde1e90a74bcf4e2c2ba2b87c4ddee5c5eba86b9886ce18e9946aaed59caa67307e1c32af214faba0d2589f4d0d890727abfcb1184b458847f63f)
(br 117
(pk 9 36 0x14e42e5de1e2db7319cacb47dc53ee9885557e47aeb567101a39f6dcad6ba5e6f9f1d272fb836b9fecb746a4d2f2338ae7e302ce3f33ec7e19a54fe894d3c2d9ffd38a773953cf33d4e0dbc147765d68788a45ade4fdac0b47cba5afbfd215c6d5b441b1f8b50d90c39f2538a9c8f02c9eaa72d7626398e840b0f4e4362923cc2467413f2366ed7bd27a5b90bf6b3a35c538bc6db5d3ed886c2ebe9b6929ad2f66805a27165d4efd3172be256a73a4c7112d98e255379430f17e8572774babe14addae49ffc5547989ee46a6391ffd83661a0e633e0dcbcc711f74e9050573ae78a1f2a10b4e25fe3807724dcded70d9f296e978a242612d66338010c7e74152f73851cffb8b2708708f131e4c741e6136816337c2c7fd3f5b7641b49acf1986992f23779230ad4fd91e9f2dd1a1b3290abac2f316b79a93da2978ed1842356aa862397c0175c636450d3c5b8a6f5fe9342f77a988dfd77a4c6c72f189f62fd0797c8527be9579569cbd4fbb8baef9f36d8bdacb9d46364e24157c751b06c3d67b0d386696ce256ae40da7dc96e8d14362e3149c572a4c5bd3cbc7727ee4d5e66fa31d87)
(br 180
(br 61
(pk 8 25 0x35438358609e7c2193f4d0e6972099d2fb0b8ae6da53290b52cd441c1da7478699fbf05acd3e96170eb5718879fe291ce2bbfdc1f1cbedc523c477b8260fae96ba9deee6205c8cc52f1d04f190eee9b51bdd17ae16849dedf27877bb364d911ddbc1994dbec47714df69a753b9496e73bb8ef3d168969b5327f7444c3f3134b90909a5e148b81a63d5c24e78a04a6daa2e3b7dc5c1c0c954b71110ce561a6949f6966f7142bbe8d7fd4e8f136c371bfc3f4dba5ba9d2f0beb8ca4f252d2a89489ca731f668fade978e4ee2e4b8e44f13c527ee2f782faf3f247dad1ef75247510fdb5c99efa9a538af8c5ba2494a3dc4eb8e47e499f48cf711630e45e8cd1ff134c6ea1cbf79e92875f9ada24ad4fb5d775f)
(br 68
(pk 9 33 0x35c415a78ad1307d4610d2daf64e37763da8a83dbe594205767648b9938ac635bf18f66bf7198dee133591e09c220ab47a5e0ab4b2dd3f1d25c6ba3f1c599f8a348395d7a2a882725dd2379ff864b9e511eb7ddc7490c1129101ba7704e3d2170a6688f014ff534d25c3d2c1ccce9714432d09841cd739f3d9211c52fb3b855c6bd3591e6ae529919f66ba3e9c294d118b4eecd46d108393c4137144767a2deed731a1e6c0cb499a69ddab216ba6c8f11a9d9e8714e54d5187ea7b2478d08f558fba70e28ab31da67e33a75a29d680a53f198c567148612d88fc6325b9394d446be23c2bb5375cca735c73239854ed64c999319cb64e35942596243afdc6422db88b992672b0ad4ebe0f9652c197771435be8b2cc66be23732635a55539f8d52e3297a8d2b31c4a692e7d2597ad5c51f4542bf526bb8cefc60f05379a833a684a4ecc99f)
(pk 9 29 0xcb9660bbbca7fb3ed987e353a62446b26217727dcc4df731aa8973c52a732b51507af29ac93424f17c265796ae8f8edba28ce15a9edf12897f9ccc6b4339f8898ae8739a9cc475ffae328ea9ad5ea12b7d008e67c52d73e95494cd84c49e465be77a318c58978c4dbd536df08535dd6926fa4b1951e23c88fb938ce4ac23e93e3eff3fc3b269ac2d455158931cabad6b87ee3093ea353ebe4da3eff08bb8d669f5ae2f240f9d475248ea2d2f65cdefb7318eba6cfb4a496b9483ab9156be320c8a43308387ad2e4c623a17a2d3757174898eae92fa2c3dbd2dc92962f905c1f8a14b8a2392da8556ba7cb70f51a44c432fa690a9b29b524b10a4ee5f6f35e5e55f8a1a6c9af193662b70cbd4d90a113d710bc5086138b6ab35c8e2fb18bed49b27e4b98b97a2fb3149ab44d57459cdde97bf0e6cdfe0da06714826aacc9ed171bfd465a87b2223371b3d7e4a1f88c13cd2df6a336b1566dde593efdd0e33751d1119bba6ce36a2308b991c3966d14bc74876b4e3bb442ac8543a9cb71d2ecda5fae254d0a48a1dfe25c32afc509348268f089aeab0c48a4c3d7eb8aa743bfc72ee53b4a5e31d75f0f)))
(br 187
(br 135
(pk 6 20 0x28606d9caacd8e729f41f539d479b9d4e2ad2ce33a99e20d499f248897c8c24332965a33b3cc74b0891837bec44fd6f1a0f7fbec8f)
(br 68
(pk 8 25 0x618c434a72332ccca4cfc698b794f6de8961e21f29fe95fae917c512ce2cfa35431083e8d6a5ef989b26f8a9e2f3d219d38a8d5eb0c32ea91c3a0eeb95cc650da2217cda5937f497dd509332ab99bfc1267c517044c97d7730575e9db38236a4a1afd74978d5e865bcac3714d272834ccd773770e8234b62b39dccc477552f096185df4a72dc1a627dfb044126966c7619c6488ef77e846fc12467a9dd1e11cd2cf19eeaa2fdeed744b30e4db8c25ce6363aab389dd689374db4380a5ada4718d6eff354ee7165e1dd730fecba6311dea779b11e9ba72f4c4eee2a6ec830d66d258e5531bddc607dd25ec388c85171a9cd36d499b0c970bbfdc526c857ead13d0cb189b8e6bc625df4ee35592d879f29)
(br 82
(pk 8 28 0x9f4dbccd27d754aabd4bc1f0c97a09d9e4de59f41f351735d674bddc171d25297d5c5abd4c8ab8661a3435c053d318866961864e2d4bec1a6a50c1f09ee5c68477b9d20f94a2c19ba479aeeecbb9882b0dd53eb2f74d609c94b5fa4df39772cd517c52498e01b3b27d459498c959e5a1548536d549f72ae5bb510a7d372d7a4f84e1094af517a2c442cb08150912eb5166226a324aeb99af1625e7c2982bda47bcc9462b7d4e74d619dd1603cf2a8ebae3898ad43a4f19a2be19b6d6bfcee8b718470b84775469dd86d717d466bf60c14a5c4bb132c5d05159de48d5a43a9a8b3bb0c97dc8c1496f14b39d394e6fbef)
(pk 9 34 0x148c6c8340d12e35eb0df677019f51677230e9ddcc628528e1cbdff08cfac31aab753b3d572144fae918cc0cd58e49cfba922f0ca4db14ba93e14a7d24fa1963cd679ad38969b67688ea291738e1cb392d68b44b10977a622b3289075d12d0a0f68926520f952d9e844b15ece4442a3c245d9f59cbd4585e6bdc2554028a7064fe59972425ef360a58868b61c7d27dd31a74e9290ca179761ca74296841c8f2dd96f36a5253f03f7a124c829a77561b2e3e86a3429b384e3e85275748e05d7a52757300c8b1c1a29118499b4495d511d3e5a09c32d4a2c96ffd708f8def35dc674af89b2929c065266464781252b72141a3988f0cbe2e94f798fd8b714a2d973a5de729d5c6b388d3a854fa1c320d3e97acd865f770b71da2e30b8341e31f2e1d9ef71dc8b156635238cd54be13c5e7198eb8b2f))))
(pk 9 29 0x10a50d2f42f17332d48050f4ee42fbd59d4d1af692c7755f0c0f75e6c990e62ebd1b5d097290b9b69288ff67d86d2f46b5fbc734de5c21a3567626589742a1cc625dcc44ce2dd12ea3599b3559c937a4dbb9f74ce877cc4ddb32da897218979b2790aef0e62f1a1d630ef99d50cf2ef58897749a295d256ba353f2f29a696bf57417cbc37f9194efa40d1b332fb5c1f5926e1ae7d22a73a24be9194ec60dbafb4424cd88d25440d770a729bd7b9a4e53a8a8c39c61239e4c378a7165e0eac6f5674bdc50977e1825aec934b8a74b392780d3974d64b296194ec4b394e3662bac31192ca7ef1a5294e4b2fba4ef7b586e292dac6dc693dcebedde77d3a6e3a9dddf2f39b918b8d4e49b53368b3d65fafa43d42f779cdc52150e492d3508d88e764c674b3cb29631b38e70ea712687077a5dd1714e9c607ce8d84937f60a6f70d6e4bcd273619374d2dcb44661fdff8ee9a127171994d2f38b0f01ebab711b1c8506a353e4b1883d3e8d069d27e9baa3f))))))
(br 135
(br 133
(pk 8 25 0xb3345b9665e787784e782999d85c85017e954f2225968d329c6926e429aea0276b39c908b6042ed14f101e3064768da3076a19d0f4a30f14c3d63b9e680777c44d1723a0f976ce8d6a6b8ec5bb307a05ed39484472ed9c44177323d04d7f3bf32d04ea19b181719afc8ea0cb16ba348f1d59c667605bfe8e0ba8d6c53b3b5cd4824bcf889cd4e07ab6a7110792eea7d0ea3b9facebf2d85c72f99ae3482779db91b)
(pk 9 35 0x11b463a1c8eeca343a77c4d5b1dd1d9688baab49c977fbec94e25946b32348896fd675a13e762dc373497413a8899aceb495775c1d238e28e7d74d68d02ce27ca359b1c1b35b1c9ebacffd120eafd699918b7ccd1a38968112c759f05a9345acb4f5523c0bb6d853fb22323d9e4d27e59433516ac9a92ec7a9d3f59ce934746c0f41f9f7211335d657609a92e9f841d0bceab39329e83b0d9d8d1ad1d0227c5c575d389959e82c20d394aab62d81a538b8d978a794e74a751d7e557a8f107a44175afd06d8f6a4d144e48da294823b16d94aac2245d0db090a712dcea7351c74efec6682c723df6d73af9d304a0476e64741e2ad1d8f05ce2cd673abe6ba1d6a47a1209d506474254e80aaee747baac24c841d559c49e250d34e9395de7d3a83ff66297876ea8c73826a76f929c6c3a961e8bfa62ea7f4f5c4044fd73b06fe44f5516ff61d8904aeba9f45c9f05c3a9705ce9355c8523df6753e911281b643c17b39654e8e2dd478d926387734aa4bb5d0222cbbf5c66a0f92d2f6887a40b95f))
(br 125
(pk 8 25 0x499883404e0faebab7e50cea4b313b8cb5a6b4efccc88e27b99dcd65f35499405fea75b94ff67db909f7efb3bf380aff6f9bac20b9f6c72c67ce978c486301ff26bbeb9c80de68290a5ba49e6c52c415e63d7d886ef7f857799dec43d3e90a9788bedfe9615dc9e6ea9e311d6a0e9ca787a5f494bcd5de73a782413a92e348d25c3e732658609ad10b971b2e0d35ae83dbf7f986ee6a5f7ab9c63f7023ec1287c437a816fd71a4c7b4c5cbe62a355c99399ab9d6c3ec13a9885d86abbaafb71a04ee5b6932c7453c19f51baa039782b83777382a62754fc97539cddef36af533619c8843cca12e32dc584b31fb333bb096e4a925b4bd67469e5f26b47)
(br 120
(br 152
(pk 6 16 0x4bd15d4a7975db2b3bbda4761765ce52fffd674a59cb17fcc4b4e53f538909969f215ea9afc95e60f9dd675a6187a770db91a5465dcb87)
(br 123
(pk 4 13 0xa60d4fc1567b26a7353bbd8677391d03)
(br 159
(pk 7 19 0x9713ae09cb897ba5d729668d4717baf966b8ae0281f4234ba445752cb2e1c5b914368d020f65ac858f732c9cb671aed243e607d9ed41734be8b3ae74836135d65969c5eaf3a659a7)
(pk 9 31 0x3485bd0183669621e11356d18d381bd5739245753a1cd672be821b17703ffdf21a5341aa80c3a6943a79c9d567126ce4ba350e72efbfba0301f9ace6daa71cfaaa0e68e780df4eef22281e581a53e3e620c69416ca7cfa42ff45392d799d54e737e9673ba23a8f44f0594e3642f754c648efd107ce69385d2494779c53a7c38923a9e2fe8ac9cd4f3418836920b3e65ad59d4e65b9bc9d84ab48a2ec2ee4c3b7239a6e059a3fac7b9df2793bb3d0e93ab32d9eb25dfd7fa1c87a739c738a7541bcd4eef27ac325497ca1da93e735f9350a1d8b9544f7716eadf3461d5d23e5d349cc376413a839d8d3e6d59345d9c54e1b7ac924c9df277d34e2937ca0163a4b52ad3249a5e62da6753129b1e1cfa4e639d5d266935a8974e68f38768c939a5ceff534d539cd1468ea5e643d3a8cbee725492dcd5fe1ef93be10cfd145350ba98769ee72a8b20da5f2241da9cea9f39b0dc54510b24e49212ec67ce52535bfdeacf22bb94eb30e3b9cce53e53a28f49f39e49d4e47497ba2aa4b3dfbf2065677ca9ecd30c7454f5747))))
(br 160
(pk 9 27 0x9f3549962f04eef0aa487a5bb0cb29f9076dce6527f25a899e2a36424790418adac1c0615b44e79942ab33e87779868f4fda82ebc601089886f3dcbba9251adb457102ea5b3a52e009de7a6af0193029f87cf3da70aecb93e06ea471d02fc04837a92a383e0b95c8492b26a8f40bc156ce020c1d2dbfc32b751d2e2de5c5bd380c22ded9692af868b30fec9b0660bb8156096e9fb2fb2268b7a90818a9051fae2122823d389351132dd51708b877a11da4ef359a3503537298649ef6b1aa09dee52f5927a9c39de4bc65a97541abd7b696e827295c1f1d29c74d935cb8bfe02d4994b73942a7523c0fd49247a9d475314e0c0624f592bf01b0a110ea39653e890553a28858273a0b3ecb9a75cb2829ca0f82715c85de6a92a71d9f815e6cb7a72861b1aea606728cc104b90ae74837a5ecf9d20fbbcef9f90541751670de7a50dded7cb93f6ba15fad3b)
(br 159
(pk 0 0 0x0)
(br 165
(br 152
(pk 7 31 0x4f4259ed9324ce8040b7e86226cbfcbbea1904c1b420f61439fe16c388e5ace4bd14994e87e704ba866b53cd62d6886e8e27e9c367521c336c77cf43837eaba3b25e8c4f43b1211a351cd7f64149751df8664ea9e886c325d7ea73582fce930cb45a8f5220fa8e749aa7d7c2597cc054346aa84fbd6cd38b)
(br 117
(pk 7 18 0xc3b625d112fec67656af149964b2b51fcf27d943a8dce27a5469accaaa63fe8cdc4e2fc90ee2a12eace4bdf9ea5aff6132b9ce2f9217d9877ec792eea03d675a286aaff259d5faa75d67bedf2be67b51d)
(pk 9 32 0xccd24ba788374e53b28fb094386e8c07fae721f0bfca37dfa87a7134853c2f5679941e0d741f60e3bf64d29e2ef019675abe5911e0a3fd4e0da8b0aef2df3d661ad99d54e21b8ac30c9a4074c771e761d87674adbf17d65b6d124ecf82886bf73e5986db4cb77b0c8f25ae97c2ac1e76b3af4e92d46aae876893c2e7714e76d2ccd134f145fbf7c92e94cb08998949876cb613579c5a82afbe4a60fd107d46bf9f18fa6c2196885df2696a3318a5aa85f5acbaebbcea2f9868c4a5f2230e59da70969da4a3e64a325c7afcc1c94862de2842a53aaeb085566994ee2c38747dd3b6e8cd6a669331da1cbe62cbb9916dc995ea5eba6641f71419a89e9859e0fb8a3a945983c69f97eaf46621867443d299d836a71a78a749e0ce598f53af8768c10dafec7528f3c5c49f619d3a8d2d3e4178a8729c883e53cf469c5530bb4afc32eccbf648634a5558201aceef4f9d474433b06c0f9f6592c2e3b4e4b83b43fbdb651793d7cb9da96554ef4fdf9aa840929c1b9d975ebdaba757781fc507e08472d7ec34fc9759ccaf521358b)))
(pk 9 29 0x1d5ae1961bedc565c799163cd627e219f528d6b4caaba35659b0c5759d4e7333e978641446d0432f35927d37e8458f29dac327d133ba94e5b4e21467dfa117900e0da127f9d14a72f4a26b9200563c6da9d8b3062cd735739f421a9c6cca97b2ed2348789484970920a0a9f3cf2c25674989e17424b8871e113559265ae8b497215181cfadc9b9e24bcd3c244f494218f4b5e96e74c9fb92d777af58e47aea5e834625aa92e49b398a3488963632e7f446596b449ebd11d6e829550575e6a3bf0ab2485f6d125f524d7d93da232d2cc499358367a6c9fa349a5f4e0af05dc421b59cb296713591e80504aaa34d009c90623b3c4ba738a0ad201e294fa220292655d2168cf9253f614177250f1642ab8c924e3945ebf5a47aed1c4fadd572a99676a3c39a24d9f0da4a9da892840cfa0f67809b32493e7a4c45a304eed228f4e01526651108a49d827ed7e69354da653234181fc561bd5673290c59d))))))))))
(br 68
(br 221
(br 135
(br 133
(pk 8 27 0x2e807193dadebd518279f13f5df696e5dbd1abda17d7bda768baf92f37c08f7ab0ecb4fae2355d2ab567171a7ef7035e9493e8f164b37413b8cd4ec8f420bc11ec0cbe4cd382e6af33e91e8242404521dadd743e378f47b5df92bc47686f327afc484af5b95f5710d9ba7ef6b8deed16583f1a33b392e95117b37a8e5f4ab6c3d6bb66e74bda6647b9f835575face8d1edf41f798a76f171be092e366584f19662dd17c96508886cf68b81f82a725dc8f640d3ad82e0b96d7505eef6d12c948528276410f8d6cb7b96a9c876c9773)
(br 169
(pk 8 27 0x867b4b70fb24443ed13343ba3eeefe21191cfd6a7357fbbfc8249bafb6589eaafd00d559ed10f121564895ee423e308bc8d1bb1a5d493988a34f88f246559b465396ce5046c843513c1846696849fb649af346a6651dcf8365b8443776cfd537bf45672b255176634028d3116d78ab24f22aa59d546eac5ae259a704ad8655acf9f0c7ef04b36727cb40cd6fc9a4dd5a9f457c2087c853f68bda4f14b6781f1b0688e31af9f4b6a7333e60f3b63b5949f729)
(pk 9 32 0x7b8573b3ea9ddb88e7b14927ee28a0ae33ebda4badcb689ac3b1b16e7afc566316a114e960cf77913f8eb627a558d9a4d0da8e23a0a9d9e314ca8ddb8ada244cf76e7df313ec5a823039a952a8aa368a5dbc9ff85d28cd5b8b463ee3694793b249902448d1b0d14ec4441eff3cac8196e36998ec19c55937b0266bdded069aa8e5b9cc46294aa496cabfa0ec3e9579fdb781f4686c5268fb47d6a9f6b74179a9d347d258f497a6124864baecd2021ebe49ec017e20d2dcf62780e9351c9e81ffb79a54aa3218944a72cb6c92de37833135dcfdee2b6a2fc574ec9ea549704b5bc70957c691b2f00e9ca4b2655d57a5e4f27a290d99a4af49dbf990a24d3aa85566619f39afc52b3051973eb3022072c0dee4734c2f67b9a98ec4cc6a98e371a428564679aa8524b3b4f66647b56b2ff920da7df347225d1492e81399f44614a0d3823419b3e4f08bd98444492b5e3d9dd30ec475d7b9558ea3852e65d22235562fb58e69ebb75192ade4b8ac82f625f370ec8f0f847429b65db2af2cc12fc0bcfeef41988d90d97d05dba490a9cb4d63b15fdb9)))
(br 125
(br 118
(pk 8 25 0x12ea75e841cee729aa2b6beae897de93d9699926dc7947d3de6e3ea097b4e25fec248173838fa4b8df36c32faae47933e7a033dabe7751b0d354f6720110cf9c1cf67d5d79eace9a6f1712ee6379022e821f01f4fddb88993d6671667a39ed1a3521a9bdc24807d484575e3e8af6272174b034e6a39dd5e6f5b8898be9b3b96d266931810452c9ebaa5b378962eab9cad583444cc7ecf72d4d7a889bce0e861ec7b064ac9adf7fcd5309159ca048f0addd4716e3bb28da5561090a9339ac56bf2df72927e61a6b6c2e3eb28af8eff719870532e8cf91265a7854234763c560bd31a546a6d47fb78307b9aaf4ba8dfe727751cbea62bbf9f)
(br 126
(pk 7 24 0x577343ea755d75260cf70d3e5ed844986e0e7237af41faf14e2bd7bbbd92ced1ee8d576d819f66f4ca3eff19b93430fad154f2c63796cc5040cfaa72aa683ed265f8c37b435abf319a9ce58f666ff639f12aabdf6fd15b2d853c4db3891a49fd79872e7c77337fba3974fbaf81)
(pk 9 36 0x23162923cb7337f8b7773cfdd5771a987be868052ce6a6a73c8261263c8f04297ba0b8e4c6f1ee9c547b79a4d4e25dce3441fb727bad9b7672ce62fb3796c44c434abdc1383e98a591ed5f34139df8351c8100fa58864be86f3d278b554d559cc1a979373ba8df6727b14ec7bfce4e621b99c8c10891cbf09adf6151c25b6f7cb0db7b59c528b3da5c159f6c4babb524bcab722faa3683cbd241fb2368e684505a93e8da5a4f393b546c78928de6125b83e9c12133cde418e7fcb67118f9b6512d46b38a53f4d96ce27749995ac828f0481f097b969163ce4e25bcb0999b4c825b93cf2b7cd5bf71abd02c2a3b18ac2fdd3ee53c301fee0d8bcf7d494d36b39ed6df63568c037734b936c5329f710d2f2370d8f3edaded1ef2e7b9ec1829f739b39ee0d7905e8c8e409a44861f7bf7d9ecd2a6c1ce21304cb9ad864bace63e639a72fdee2baf6a1edbb69fad23c132695cdb8fb1e1531a2c9e08b16585ccd46725b067fa2d946be301888901b4a8e0bd30d5db07cfa6b0abda09519ecd5536da9c1abe094c220da8446ad327b1e555bebf2b9f)))
(br 165
(pk 9 32 0x73c7f724c0a0111d26d17f9c4c624c1b257b281f6a3ee78f75fbf12c195e82654bc1f7e33ee32132e5f25deeaf5a408977b4f446cfa2c138ae9b07c22af7bfb5a2a729d2cc4facb81ca8554925d74acaf12524fbaaa32f89f02067e8de18b86d2a974885f1593cc1fdebd865a25c0c911e495f6583e1bedc40dd731af8c6395a11691c25c98261b4371b52434e216a5941352d6420c40cab10d68c569b034bfd98e4b2fa6ecee286b15a8eca098a2c83965f1c5429e653ddf20f59279b6cd3e6dd1afca3224fa11dbbef15044b62335f5a5792f81733566d97e7d5492a3f1967cb9a8a3634fd860c06977702b14b4392369c4f506827aaf9d26311c5a1931a70af8cd46b42edfece6cbb8a12934bded3b28e5d68b31c76509b7f21014f066543d76e6acb81e19764cc36b30d39a91b065ecaf2be5e2e07c883215100a50cec3d6195f021b539ec811720476477c81a1ea54f6db2276f670ec12333fed0f64988cfd971b2d470d83ecba9dcc11f6a7e092f0e0a65ecbb0d3f1eef6b0da2abb8a925779eafc44ee9c525e32c365ce625fa3c6627618879edaa0ca54d56a047521ebb6729d8f1a53a5cf78b69)
(br 160
(br 146
(pk 7 23 0x344d1a9fb0045c12f695af0693364ca0d62446bc995f958e9cb212a818272bc44c9966e1131b92490f93f6a84502650dabcf69705c4688c94b95c03e2e56cab4fc5724a5c40a6f5b825ec670ea387ad9c37fafc840cc6654bdc6760351ddc174955290b75e0fc1)
(br 82
(pk 6 19 0x31f1aea54d52a8350ee64aed6fa016dbd484977b87b4b9aaf706c90f74d65c65643a4b43556715be80505ee5535bd49781)
(br 118
(pk 6 17 0x17a57c093c49766e826a8970fae81f74a706a3b0d92df0de39ef267cd324dac7baac06ca4d85d5423fe1da3cbd77291ed04364f18d)
(pk 9 30 0x26d8764139c5751a2965be4b640c5d5db67b53018c357a061c43cd7ccd81935bd1693964890ec761696625ec325d855eba81662ba68207b18220cb68ca34782b65d8bc9e8265a634116e3cc336d95320cbce20ba06e99761b54d0e3465db7c8b25284974501865e06cba476f568647e58902f4e6aaa903470525ed92d855d522a5f34edea9fa9a64324bc32778768989b6fedc814f4b22e2b5d1a2873891e7697a050575f203438db6c9b0367a10a62d4cbb96255e4b8bd5d126f16d0ec29e92ef5689bd87b3e4484317b2594f5572168a8f1a66e812bced75160f92e2294a9a0151cb3ea09c31d96a836fb3d81abc8f51e9c07978611303344cae9f92f2198ff555667914ac874240b54458040cd915edbecb2de09037da8ef56b25c34aa5d8a6f90c7aed4d853f5a8d04cc004af0bdd2bf99c80231e0e1dd5c3b40a13c707f50edea07a1d9056453b96d9297323b96d5482aefdc16a1c63bd2683531265d1465c4cbec88a6b2b94f00aae479dc07d922b2e09cb6a3a050ecf75e689dd32c0c5746a8ebad5197354768a11595497e3))))
(br 120
(pk 8 26 0xb24f7f8548442f7541f15e6874089eb45607bca6a2c0d13efe98aac7a388709f6c66a3dac97f2c2f8be0c8f7fb492eafd11568cb2f32fabd8e53d1352cc915915350ea3a8d0561f91a364f29359cd1e293f4725cc7773da2c07e659cb1598ed16a34e789bfa368557ed131909a88e8b7a9e59f5ea33e61ccb402aa6149438ac2b59036ad3019f33e25e4aab2694900aaa1ccb8ef2c5b03459568c92beb45f17e4b8a2f514f61b23cee05bd49e95516d26a2b3ce98d30e2008329a05479f17cb7ec34bb28ea6d1799aa4a1df662688321c6d974f654eab932fd1da041f2cdd7153e553e4d2e2a7c97c24794f967c4cb7ca28554de66a538321cfd0619617148f22a9bd57497352a948b5ea811481b88ac614d53d97a81be6489)
(br 166
(pk 5 13 0x2189491327e4f6c70a8367ce28f73fea22c3b449f4b16af9ee5aaa59bf)
(br 170
(br 105
(pk 8 20 0x13ced45a694e2a5a5b916c6d1610ee7cdb4516c081781c2068b13dba223b59a5433c46d761c356ebdb7881bd9f06f6605bf45d841e37a2cd97b8bc177d0c8cc0d7535ab2efba7d86228c86d1b7e851220cb53b114ea9d5697cb2aced6f35e2d90ec8b7b846cde9a4fa630c8d52ee2be6993ebaf52d279362dfa09a9cfac7954b34cb2bbf222b189fb265222d0268a55435e6129856b336829add5383b9f7c89eb791488540d914673493caa0c9b80131eab0890a3ce226e6dbe3d8d2c419c8aed186cc0902692a87c9)
(pk 9 32 0x7149e7940becfd4511744e2acb47d49341c42d1aad8ea388a9934eedb70ba4cb50b5693b3110c355e4cdc77e9e40b3d62cc663fc9374445330d199670c8a794f54c43472ecb2aafdc15e69b64ff707b5261ace1527a7ed524f14ee631ee33229b19c93cb793d3f0608838b27e049b4cfba3aa9a255e48de3b6a49910c999dca37d7a7e4bf14fb2bf8aaa3d55455672a2da62da39942ec95524d9c766bf727d254c0cca25c88adb474096e3586851eeedfb8aa435e5723f4312e036aace1383d9559915868fc924976fd614d6d98c23eeff2ce39e5a249a6563fe4b4445a8449b71576c9658e2e554a9ecb2af25cb7770884ea659f70db44cca6b0e01ad27d641ecce2955948ba659a38aaf9f736ee8acd48e334915516c7599ad15351c2166556891e1b538735205a7))
(pk 9 28 0x1ed00b1e5582861d0cf6be5504ea68b4dd385b3b08e597fe86775307a4b715865b9ddf384ae8d3d85dc08b64ccf98489a2d3609d985d913cf42fe865b92c3d2571e53d841c686bf00a7e48958d1a185d957d4fabef74b2f61c557b05f8a3cf4bb15f0ca72cc90991a479f8828aebe8b47dd54dbec23fb9242611f1e4981110d268352e04d8c92668451e7d46c1d6f841d02226368d5659bf33cd0e488723bdcdefd02eca2cf94dd32cb8a4f95cd09f4d40888bd92c9da6c72bdba47b4d5188a2d36d12796bdf1793e132c9164441c9f688644536497b438f4b367af4fa792ab08cc266b639667d4d1622f725df208c7d65055a8a29cf96b44ca8b6784e71445a29edf29a81b222c72b8b22e3b37a2cb2197b689969cb245630d48b3ed1114235bdeab134cdfaf53183df36493460b911168ba260e222399541c137326363fdee8d0e4a3c33e1ced02bd3785cc5ea08ecf6653c6bb75d4f107c4cea746a549fa1b8a3dfc8478f91ae2965ee48f69fa4b941700a0d27899cf519167c6f6a4fb1af89))))))))
(br 203
(br 118
(br 119
(pk 8 23 0x1267f026d7e75f394f8e4aa5b7de119c0aab5a0eaddb1ae133e99577dcc72a96f2c0fff0a8175a9e6a3f9598f7e2d2d94f367f062a99ac819666cb396235eee9aff61fcad1e5795f3e2b723d8d98388fd7a7730ab1a723f045e8d2d6db2a69802f8a7c7228afc8d5561b9dfe0f35c225bed3eb6812bd3c3bb296bf8937f3bb434f958f6350b92eca153fe7c4f7d5383230def6db59c960f1eef52f2bce7ecb23f23e23bf1bd2f2bd543fff0d8e446fe3f8eae9aa0f92e97b6dae6fedc4fb9811748d6e27ce966f41eb459399d39cb1c88ca2f556cb50735172230fd91a448f0db9c554f0a9a964ac22b33e19206f4558ce5e8781f6f89)
(br 116
(pk 7 21 0x17a742e665ed0d9896f5cf612dbc7e00dbd2cb6a6125a8d3dbdc8c08d0ac910371d4cb6660b890fce68d3de0e17c7a479d0fcb5bd0bda187a5f8841d8bd573b8f637e7a136deb446318133537f854220e0107d12e743f3942eb5bd65033e379362e09ceeb240fb575572e9ed88775c361f87cbd6d1d2dc13aae09a9b0cb6d7298fd02664785565ee5fbf3f78a53b9)
(br 101
(br 170
(pk 8 20 0x73edb8c9b644d976cb786deecb7b5685e5b87a338d7fe17423e9ecee668ceb7dfea6e37f1ec7f9f3b86d68743b7b472e96eb27dd1d57c3269ac972d53a5e171d33f5e1ae9dcca0aca1ec23934fa9955df9d71acb51d25d6a9f9685d6567f70d6e9fda903556a77247cfa425d5baca99cb8d470a9af142f43ec9a4cd0535467739c9670b6dd2727969c4b2842e217baa89)
(pk 9 27 0x3ec5e4bb6dc9bbcc0fcd11a8e5b5f03400bccfab7d754c2aff1ed940fdf8f6d4f3de30ed90d7cf4d682b98045a3a5cfb99b966ce841b23c48f7777992e5f23c8639e2897730de8f2fa8e17a70ae3ddd0d5bce9a97d0845b9d23592d0f03e21fd223e9cf6b32533ba643f9993b1a1b03ee4f35384e37890fb0bdd509e28ef571a8b54f8497e33fce4c3c635a14988a368e5d5b03ee69e2019cbd63ec1c725fbeaf9e62a6a11adc6a4b6a3a5e621b60e154b2fe6e35711131c8197d7f6705634c3c67140ec80d64e2bbbfdc6932d59ce55e8471509ca3c07f15345f7d1273d0c9f9cd368d1135face14eb73a39b2bdadf7b8485cbaa7b2665f3d5fa550a8197f8c3abda392c17ff38c6c3ab43a9b0bbb96c4fe0a1504cbee37bafcb5fe328b92d4f5e71b17d3d70e8d6e6c355ccd47265fe5760fb5c613bc7dfa1b0ba99993dfe711130edcfcffe29c8d705184c534e56f1854654fd5e157b57ebabe187d60b64e28eb516899f))
(br 92
(pk 8 22 0x1369e27ad01dcd856127c98a27c4e70f662abe8972ac9c0979b064584af7285ab13e3e0f65249d69c9ab9b399de3e6a9272eb973c98e43cbf80139edf7f1c503553927bcffc07916a47c395f7149779ad23e9e399fa39fa2dff4d4d94e527329dac0b5d10cd45607643fa358086cd5db9fe6f6631ee418ff84220b3fc3d3447dfd3c7b27d91f85b662a8ecf96e0b9ce6cbbee0328bcc367701f14e34c16eff261edfd88e31a15d757a7d25dab2aa3f3e314b1ca6406449bfe2dae9dc76994dced4ab96f6c73470f6be25c1a7d4eb4fff32df3da9aefb934be22f38123)
(pk 9 30 0x36d910965cbf87e24ceb3d285e22f205618e2bfff8ff275e936de39fd1fda5029ae70527b933523399fdcc2804e2bf15b6c0c9bb2e777165cf36ffd71dcc2e772cc7c58448ee13ab01aa877b25b4db5d008550212d588db64d8338dbe17d6af4c4525521715eedb5f8ad740b0fc9e666a47d1c550730d833f9dc6d53a17b4b4e55ebf6d89b95b0a0497367d7b8aab20b2ef9966699911fc802a72a9f140262f9b26df6723fbdd6fb11d6dba9b5233af2d93714d989798446c33747d578a9ff02198ac89096cc5863adb726e6b5bf473dcf7221e04efc73d276d414ac1ebc49bdb719b4b8c3f26efd3ff089b9d37a7dcde9b7cd6bf60f64c5ef35a7189bbafe152e89083a8e9a4dc02c1cb78a1d390fc467b094d40855751f03c26cbcc0fbf15afb9b0b5c131cd361586159d0ac7ea55a33b515bec7b6dd1f063dad5ecc8a0a696ad4c75fa09d926e51d7dc5718448c5791738919a4c9b12aa01623395ed6a57a776d9f51f1d22c22a0920b3f8108dfcf9353e125f71062defd2209715fce41e664dff2d4675be1fccdcd95326ad83f5)))))
(br 126
(br 125
(pk 8 25 0x930328bcb5477a89783b1a7eabb1c2b6b1ed3382e0dea04cf60fadf700c5710df6f7b63dff89907cfa2a3f9ff47cddef8ecdd4605855477a977083cb7c18da9a24e01037b87da1984b62b1b7fd98af7b126fecaa31d5d0acf87f7b7eb1c5b46069e24ef64b79bfcccf31555cf3d51ef49e5b7e5f81b0f187b26e28a6a7d8f61499d6aaed5897477fb9c2a635d27aff2c5a6383c82e1f73ea17a9d3ed224cee63f707a9d3ea3b08dad415e4739083adf5d2e87fdd4e9f7b3338bd46d144f8dfa6a4dcb12397b9c5b6f56107955e672834deff5eb8cd5969795e0d65dd81)
(br 202
(pk 5 10 0x2273ecb7b9a84bda05fe7746af53ecde6a7)
(br 139
(pk 7 19 0x1fc5acc617dd7a87c224f70f3ff441a72715ea4331afc564baf353544de3b9cc14122a27af4acbec562dbf4d539d2ced775418061e5a3fdf89fa257cd619a32715f18c6e318dc7057a818fba265d99c7863da17b92be7c0d4b01b50f81e3995aca829c6258e3a6355)
(pk 9 35 0x2fc0b091eefe7bfd8557aa3a1dc8272cf7811cd189fa2151c20f309cb5169051fb993e95ede90fd74fafb6d9acae15fb8d77171e2493b56500f82d7a04c3ea09fb21efec8af616bbcf5ed63c44d676dad43c98f6c20cebadb356583cfeee21f431bd5e7f7dac8fce2749855507cd1892ce4b60c2db5d36caff6a27b2a92c5176e5136149f46fd7fb1d5e50fc1eb41fb12c9cf460399ef88ab265e8ee1194546acff678cb251bfd9cc663fa8e5642bb2a680537a6c2e2dd731e88756536c3091fdc96cc60cabb8985672cd46bd973a5e7f0db2cb6c33eace6a73471af961eecb316c3c7215ecd1cd61cd151d466a3db7bcd7acb19fac0d38ca57bfa05ed15ae83e155f9dc6d4d59658de8115c56173bb8a7f204fee61c53b9a39470965f18fe745571b2c1665b187b16c7634965ba5ec30d85d69ca04cf1531b6cb37e2ba327e1fa8c6d63caaf6ae9cb8c2a8130d1c56bff5359f))))
(br 102
(br 135
(pk 8 20 0xb651b1d9a8d969f9f472e7761c22477ea8e1cba423471597ae7f6399ae7b22b3a34e98569fea3bf8e4cd2c31061be6b0a8d7e9f48149ea3e5bee9c2de39f6cd4f4c3f937d487da75b5fa0aba39d5df6538136c238f4731f2c6c223d9cd1999aea34f0ecd2046c81378349f9667f189fb7bf5a909278343672a60cc28e9bdfac263354d7f29c19a6289ac6d2d51ad83663479f)
(br 105
(pk 8 28 0x2ee8628fb9949b8da42d29ad5a041302da21b4595e7f1a5746d72069a3fc39c5c30d6d38ecc3d4a27ef8e068b213a5d223ec8d1b2dc608a690afd02d467f7bdd71902ba3a19215f6c3379ce5863ba1306ca4d59a71c0dcc31b98a40d7e9a864c7c5728b64bce50ec31b3f83cdeafa7036cdc500e4dcf3fbf46784c74cfb149345d1a0f289b8a721b06cf6f6b8ab39cbee113a07b568a8e6c61a3204bd05ebe9c56a366728fe0d3632b57198c7dc731d373481cb9f)
(pk 9 35 0x46fc0c6d0c857f609b0d057fb0a07bfb565231c8d1c6734079e105222b5390a1c621e95d0e3ac72215d0b0857cf57cfbf49fb7c14ee95e8efb04dfa20e692cf7fea0efa826bf8b21c2886c0b45a8c8bf4576b29e14e931994a30f056a30d833b8a7d1d6a5867cf509819e8e8f8ce99d26328ecafe34e88c4669fa2cd64df520dc8575be06107f70ae15b5cd24dc662b9028ebb7615fa8b63af10af8f679cb3fea43ba40c131eb374e03b7ca3d10ac44efd348727cac7698c72b57fb98dcc470e475475fa1cb35c1b41b5dfa078d98d841b7312dcd383e42729a4441aaf71452ff0cbfec2614da1b435ea22cc6665a66ac133bb8b470af66d45cb6dd7e3a67b0b6c74de5b4da8ebfa3057668f8eb28367cb398c1fee47ce9234f674a772a38e67ee2e5ad35134172dce587a302c9ed1079371c43878527fc2a346d22dcd7e0c877ca0300089b9059a4fd3d3234749fc7e29f67de3a04342eb9e15166ab3a9d00e190ea7a38743b4da4a635a8dfc0f876880ffc697733f1c4f81658c68ee4a60603bf3fb2cc70f38bfe217703daa05e3)))
(br 146
(pk 8 30 0x36dbda5bf8f678d29a6a30eaac6d66de2d8fdc520afe8fb3c74e58fc265892798c23a61a535bce5ea4f8b1cb466583bed5d3e91821cb3b4e8712ee6cf329987e725398c462269f9489a0cb4e61fb17eb80c6dc784a99107f947b67314b7836a58516035b9162f394324f63c256f96c7d6515039cb434e4b9adea7f15d3f81199af13f1ad0bb954b66222aac3f1de8c624b8ae0fb5cdee28a526a70e35d79fc4747018b6d68b27bcf59ecb63c2ab7cd2a311c44c254f8ca395842af7f915363900b29470e408c94f6c23fd08994250e36abc99caca35be0c11c76140b1e1531b3c246d7f6a23e3f93d1aa398a6f1aab71406d62918bdb8e7b76ce32300f8c576b5edd44296534374abd2e6315827bf)
(br 114
(pk 8 30 0x1960487f7437b571f6cc62048ffd4704f383fc78da0f23cd61aa460c5365711a195cccace293907fee11e107e563544910447f0e11aae1565df97efe0fc225269088520c9fed8b7f6848d68f65aea99198efe2eba5a9036528e690a5ed0a5ac8c07ed95c32f36a4cc9fe07976acff1f01b7b297b5977291c1fe7812cdc5af08f8c14e39ecb667a0d559c4327f15c6d100f9b5b0727898daad4b1e4ce319ae0a036d9ed02d4a8e8fb2f0c804ac2b1f8e7eccb124161d5ecf420bd4b06c23dc9b58cf3c7b8719e766d1667c148059487cb0f60d84cce2ff45b2d861943ed9c628d941dbe4692d57397db4997e604b2d3a7)
(pk 9 37 0xd7cb3a35c36d5319c56836fba385a4f204b61b61a3533974e2de2a1ccf1f9a4cadb26c73217b4b1e9b329ed67ae119759b1ee76a885a34e39cfc24fbcb19a98872dea12e711ed88f9dc52731ec8d6e9b31536584b9c8a2c4d15c6d32b3dea1fbcd972bb63d676badce54599fb9ae2a21e012a88e7131a5e31b5a4cd56590b5c32baf5403cec746726abb12f1e23c49ddc58b34917fa3cd4f1687ff08f7f9d252230967b308b9dfab3b1eff0914bed55864e6402ccc6b7c542904dfe1e1d05dccee32b3097dacf46518fc43a10ead22ca48d1fe888f3d9e6d60fd775d6704f7e4d07b0d8e749ca9b119cfdc2d39f1dfec34d9543316fb3326df946b73d4b761bb94e44cedf8a14879463f14fae7284b8a23cb21cc4eec34db2dec293ed36c70ca5a35ae7d337157e63d9c1ff99a7df6c550aa9c84438e8763c278dbc51b478ce666339b04e21f315c464d98d3885953f09012cfeceefd798da6347c9eff71e3c7b29d3ccc52d74d988daf36891049f4e446f331fbbf8f32332b4419a729d984624d26655714faee621f5c962b9a23f0688d8f09e359dc55b06af))))))
(br 135
(br 146
(pk 7 21 0x25df28759355ed5e9f43ae417c787f43dd1b06e9c5e9d0f01b3a9704878112e825f718aea740b11750e361703399f9048d3aba1731496a3fb5d6c4f71a7e193cb1ccd476585cd57a873b036f2439aa8eca55a62c94e7796597f7385466ca65831987a8c446aa9e0836624b8112e7d25b2ac139aa826b95c3e3fa04773f2364cd)
(br 182
(pk 7 19 0x25bfc968926c88e5f1ed6e9a82764bace424b662669c3d199cc9682b3e38062ef2590ed3994e6224bacf0e43af5055f97a9fc9354968f32e8e2fced7ab394f66982e3624c153f2fa8e6504d7e4fd1e65a127e36494b9cc3e3349415c6a38769ba8d34be0bdf8cece8701c1ba29dea1cb54731f3)
(br 206
(pk 7 16 0x34301918ced9d2652fa71997ece11de8bf7e397f116b3a406463dc390e5b54da98f3566453af81896d78c87264a73abd59d979f85a9f830dad57e59b399923cb3f180e6b545f7d0d48ee8237aeaaae4cae9997dacfe673)
(br 62
(pk 8 25 0x27e28e75e7a4bcee9c9fdeafc1da76a16675a064612ce2b33a048f01af5ed07e09106ece1af9e81b8d41ee94ee62649a745701b5a1174ec96229aa396ea0e6b26504fb248d65cbab70ba0ace47befccbd15d1a51a5bcd2ecc4606337f113554c85241d06d4134bca34b82fadced9c6a0666e20277f1e84b5f5b29cfa4bacf0e3559ee85f7f5383fcca3a39b666bac2f9119cc84974935cb01bcd4e8f04bcbd3bdaf3005bb053c44f0aeca1b0f5357e4b9aa0bd9da2827328c82749eb0acea65fa751c067f3922689aa0a8e6533d7fccbf03874086af98993b59d08f6b2e6a767d2d87aa3a05056583eb386a9b7bb64bd28ee88a493d76ef325fef43)
(pk 8 26 0x133521358d6a7799ae78d61dc9065926c901d56712221490340e58cb9282a9d1e65dcc4907042692ff399e5c67f63a1c36a666a388b442255c36404992347afb3dd399f8f17ece73b279eb2966e8ca9729cbed4b2924941669058765d090559c5f259cd39f4d56d9c497356b249a90f99675d4179df8768fc1c60ebea741358be25e0edb21efc0fb8b533d39bd44bad31f8c93671364a129d257ecb9ccd44486c96459c1e1d272c3f9d7988b2ea743a3c422ac96d8d6c97c9765b8ce60f43)))))
(br 165
(br 146
(pk 7 23 0x13c853b4e4f50e0d49a34033b16d76618bb2d690769c6ce377398a702871d32a08b8d5877a1a8397819c3209d8290459f6b50f84bf1e5711cb3057d12d7ac4b2a30b9fc471f69e7ebf17ce660107c65bf6ddd)
(br 82
(pk 6 25 0xde9046d601265c551ce3b2828464343bdaa3ad5d5913d9b43659959e19414437d9f41f35af9a3cce357d45b838d65b043d83550fed56509cc97)
(br 126
(pk 7 27 0x6a496933b8276667b48cae205886b38ca9efd0363b6c0938ece89f149a6cfa82995861e29d69f3f74625a018216b56cdf2ff67f38f6d38b59b3fd467f1bd45466d4aab2cbd07ded5da38c7b56eaa5e628d07c9ed76cb8da21b2a9cf66959deae3658548c12d47f81)
(pk 9 32 0x6d4e7bf69c4c420e479f5741f04e552c8f74e733e91c97016cf6c9fb46ff1123d9607b54980c5446e73880fd4c37d2cb28b3a1c7419f4e247b8a6a238044dd9c2595e92c26091d2cc39f50a5e23e6b4612c3714d28773b0994859e7123dac1f2981dd3b166cea7414435d04b5212a8548f6a810bf7466aba0c8586c2aadc52d090135da308fc51eba91dd9da24dd304ad43a0a07da8cd2ec832350966a3638b29307c665ddcb26ae351f14075586b46870965f431aa3cb5ac657a918855599586c266977f1ed3db3f07d675db21de866aaab23ce2e704ee6499cd7838b22bfb46a4761b0a99948f07d96bbb67b4f6f9e83ebd5d2a92dea599da18476c46cb022b2d1356d336599fa18869662d48272e098549e93274d38bd74c150e678ebfd7a872599f85c56b0433b2f52ca1732689b99db35d1c2559ed4020fc129c2642e64c57499c9728f6cbb8671556639ddacaa5d8781))))
(br 160
(pk 7 31 0x3d81305f1ee7895e7d8bc749e2b6a1026c8866b5b93f1f3b81a9c779b6db99d714eca2ba3c9fbf08f022dc8f729362391f1a61af4570c9656e805ae4501cd8b74247e5c04a3f640deae65a3aea7394b75fc111e23faa2a4f8a7d747b2cee1b35e0b1e8146c913e2e6b9d0da091ed507c9791af60fba40dbdb8c9fd74b925023b593554f3f)
(br 125
(pk 9 27 0x25cd21d51e97ccceeebfd16d761d9fd6c3b9a2e83414d4477f9f4d69f0357c974b3554e1d85e5e7705c4755cd55eae999538ef0c61cfcbf3328121ba2392ea7fb06abec5740af5edf312f2e97934d2babe2fad934d6c4774c8969780462ba179f2e9ab2d3f048b65890f91f0369b5d9a96df20f64d5734bfd1677b381f24891fc4d87d68488ee365819aa9d7c0f8a97f347f22f603e974163c5753ace05eef982ed5165ee0e3e91d3e9781f5b32e7d41686abae886c1c4759c9777a31a44f278b43069221a9c474fc171909947d5190bf8beee5fb497ed4c31ea58a261fd8ee1e9300ded76eba9f92ea7100dfb504d86a6154b71bd4ca43163fb08feca4b88292ea76a53c64a2c599f2c2ae324b509735add05ea5a7f60f7e07a179ebd99617e7ef379e91e832493754c79b2c89b69e929b2020997cf20cdb15718fa65afdf80c864971c144d9284c730a9bdb53da42bf4d87abd4d5d9f3b0257de6a62aa99dcbe79062fe0e9b27efa4022a428b01b5b384b4f1d900c9a39d)
(br 175
(br 120
(pk 7 25 0x312b9557a7b1d93649a84b08d54788fd587fb2935f533888e3d56e7b17eea69ad248f89352b6934b398aee8b52218ae6a35c7d903c6c35535ba3ca60b6924a0ac38e34f38be6383ded4c374e639fc069e1b5eb9d7f3e61539ed7f464977458a6779621592caf9974f47)
(pk 9 27 0x28f677731147779f8bf5585e48edb62b694f3f7d29e088e51830bef6876b86cfa170302665201068325bd3643ba5a5e3b5e83ee90af9e12e8e93963cb2d0520b05276f480eab11c36774d9647b834e4ba8e712276ea70a3cfdf64f985707c974cce74996c3a79f1fcbea3e893f4c057f6a5d3bb78b1dba8e150b8a2554d6de59747b24e69fc364519cb564b2d653b437d55591b5b6c2099c5c54d47d8e7d4f1f7072c8b9e64f1cb2abf3d2ed1e494728fe6653da6c0276e59a3e88f6e768b2d9ed40f9f3ce2d087d9f5771cf5b25592a7413ba1cf2cf35115369184ecc7b6c8f11ecbf5799c59e429a1b4f946d49759c8935462397cf55906714fbf93e6b8e2af464fc1a719f967c4fe5ab34c22ca11d11fcb59703439944723ed4aa7167878b28255926ad24f88955ce715334b44ca431624edc3a72d74fa97348fb6710e7926d4eea68b32e0a8d0520b6420ba4891cbe9fbf))
(pk 8 28 0x7d92499dbd2f904ded59ec9099fe62171351aa3cf317109a36503973ec42ff5597e90a553edfda4e93891f92126a23b9d160cba7cc9772e8bf673533fcce2cb88f8e79e59642b99fe6be68725ca469050b95d9560cb59f1a9af7e45b5a8e9730dfc6c0bdfadc2abd0c8077ec5476146a049697984ecf6033da042ef695c69cb9ed4fb89e795617efd02a3b2c898d2e93cdca65daa3fb5132f510c99270bad03c184a99de4824d484bf27cae4b354d60a748d649ca6bdd7d933643ea7))))))))
(br 59
(br 203
(br 89
(br 117
(pk 6 19 0x18b8a46e7393288b6d0e4aeeba2d1b02c9e47846e76a1111fb8b5cebd23d278c87d1102b0a62cc3f)
(br 177
(pk 7 20 0x1cb37d53bfaf5e606fb1ca3d34a7c300e6918e3063572699324de6b70d8fe06bea05ce35fb5ebcf56679ccd9f6723a29224dc58fe4b12f44b711bec4569ae5d5f689f4d517ec99a2c11a7b36cff7)
(pk 9 28 0x3359034bdf4bb9cb9dab47d36935e9a49e128b0ee464b0d90acf3fac9987f9b79b3d64be92661a97a4d6b686da2f73a2d4ed59e063ffaacbf5b44acc3abee48ce3b875ed0bd57599b679992d2f0dadc92722b45a6bccc5f65aa45ad1aaaa17dc99be9124d24d2e7e289b3eafc8b0dc57a8d5ccbe115a11721f84bcd361c6a43bf88c96d5a2f8ce3539cc06cf5d3eb6cb7712d7f94e753944436ad5f21fdd3412f7715347f872dd666c22cd17a2345f36b60cc8c8fbfacbd96a17aaee709005e7884642f7f3a7d25443e91913edce0ec9ba0f4aef32d3eb137f88bd0a11ada5e593bf147d3538ad2f3870fc3ec903399c474d55e9dcd20143f7388c9b228767a4d54060961af91ee77fa4c5f234092f8cfb2d937efa2de7d9fcf64b626979de093a7561348fe0dc91fdabd8f646359781b7f7700dff8a0ddebfdca2cbd1197ce697fb8e50a3bb788773020dad8f6fb2143f3fb8a398d93c256e1ec3dd4af50bde64baaecba9daec01c6d028b67bb76bb8a7c4def72596d34b76653846524bb9c259e726a813aace0ea45ca68d8367db9edc4296ff06e1cb676e3bc51cc58dece6d3d)))
(br 125
(br 98
(pk 7 23 0xc22da3b5f0c2e0af5edf79a9cfa9f988887b2aaf8ef369a627155e3e116335e8efe3dff947333885535cf9647c52e7123f9ed7ed74f28e2a2557ce629adb331d6a13588ef85fda41defdb7ae92239f44315cc6726b8ae529fa9c24bf3dff97e2a0cdb3e34c632683dd76dbb8d699f40d4716e749ca21e5fb9ae66175b)
(pk 9 28 0x176163313361425971d5070a8b6e5b3eb5d7fdc92f7332fabcfe222b5a6b1dce4d29a7b0ab6d7516f77fa6c2d7ba4bbdf7027bd1cee7b1dcb420af2e17f2d40bcdfe8b14a993d8ccd00df8a3b185d5e12157396c63bf333fbdc45e7463f8cbf3094d8ae9fa9e6b52291e7c62915d96a7537ba2cb4d6db09632d831757e45c64de126e5b1ea3494dbfbbcc48f31b2cb7fcd7ec7fbbfc06bedb4597e77402cc7fa663d253e24a63dbf97d3c397fa392547539c9ed46b7dc69a214f330979a2c938f7f98cbedb5375b70c5168596ff3ea5e5503e2eb63ee9cfa171d4d35bccc67b032dc9f7f35dedbf5a49a8ec78551f3930b5dfcfaa30924a17fa2c17664f24f19758c8f535fd7884cc8f46745bfcaa4f5309045360d4dfc5fa3e6e30c9539eebe712179ae98b8e07d4938c4bd392fd7a2a2fb397b17dd42965ceac58c8b0a1da76d822c69aaf518e8189334901d32db5))
(br 161
(pk 9 28 0x6a99ff0d65ab755161712e749a1c9e9cf471692c9ebaaa198bc377e618ce1d47ab9d59b28e92c3739ddd55d62640a77cd81824a41a6ade45b562d539f38b189336693a7541651dfe9aa68b6d9a819c57e2d21e8e8b291d75537a237896ee6928ff485cd13a06c31a869ceccba675e6da51e4baa1994bde6cd1347ddab128b147828533612eaa2eca13fd473e90a6a6dd5459aa4ad8fe0056acc79ccabaf7499d5668e0d13d4792c5e3f9d24830a5a4417d44924766c934d543a5be59671893f1b2ac14bd29b28fce252fb2d3f0aacb2eee57e79867727e1e9a2c7f6a062ac9091fcc56761868d13f84d7984c599a94a8b692bcef6a27b24e8d11b0872e7d0d9a2d4db68eea989ea2a69578d4edf8cd5e1206d4968ff26aee4497553c628f96c0b3a93c77c251f1786c2a317251e4c55d2eac6b711d61dfc42720692ff5a6a27a7f2c6f30c9125949416693449593e26242151b60a9a41449004e2fe2db52d283832f4816ff49b4a2c2decabc24fecf79968197a4d6980d34b9754ead34d0b96e5b73a8e6fd1e3)
(br 65
(br 209
(pk 7 27 0x5327afb688eb02a77285ed5987d532ee93489ebda5e28e290d6273d7954693bb459e97bf4aa938706df6afff037544b627a50cab3443b14788172af3d8f4773a06774eb654ec50bd241a2977b5ce6938eb5443d28eeede619dd6e42f3796c1bd131399b)
(br 233
(pk 8 27 0x1e8eaa531b5c74aa428270b9dded46cb19ffa1c2ab987e3a1e84b782e3611ecce5894f44735b95ea7394e736438356ca7a381b3d8ec3becde330d19b13ed6e728e5dc2e04d7a9cd9a4a42572e4eed7592790a4f41a5553a3b45a192e3a00a3d3a52f248b82ee505da472c4de5ba6cb76706d2f26cee2ec23988f867130c2efb7294e9de619b95f05ceab927b2472d0ce9394b6fba3925bc775b86f872abec2ec4876981)
(br 245
(pk 8 24 0x612147e297db794471d7d285e0d53390b86da20d8f4c375475dca6b751bf8ce6c1753b5c1a47aea2cd524eec200e3ba5c3299d095febf4fe19ab568b534d99a4d0e177b35ccdf69b2d3a4b76218bfbd4d5e8baaa7b217c5e8c7bbd98844dd54e53eb9ee9eb2334bcd5646d348e85dab928b2a8ef4c7b754c53efecb5e0a4015cb08f88e917623aea94da5f65bbf866ff0bdfe5545a8c1acb214c0a9e88506cd29f624d8696eb655c66e5863fb101b5714bbc3d214eea6c3ba17cee72fe177a84e3f9a4ee8b537fb18ff46cb4d87586b753d9c6db087acbb935069cefe3690af76893c36fd9ff4cff1f954b633625bb5747)
(br 257
(pk 9 22 0x755366f2bfed759726ce9778c364f4678b14588bbf33cb51dde0b8e58bed471f47a7db3dd50b8da6c72eab995f2f1cd6e4d9ffbceab7815b28e70e185ddc551cf7834e66fcb751bd85a250dfe8b265470698ad81b724f7d8fc77578c7ddfe5506e9ac94d6e099b24e7f778051d06a7855729e8e37704cd9fee4b7c233d660a5a06a62990f1e71b185ca6b74d92e6b7e8b0e9f6554d6fcb21d36b6f61d45c63365b8ef4647e49f40d754c54f0cc3ff4594edb490334a2c56fd2ab0bfd36fb3bb0dc8e4721a62777dd1c748de3b74b70b9c8dffe0bbb8ab368bb2523f862c2cc349e9553596ff036e5dd2f348ee1b171d05c7a5d6f18add365bb38f649d57771dc3487623ba9cd8ba993d42f5196e429c525c6339b1261a640d5b16fd8c46d96618cded4e5b0d9366f618b937a24be1c9eb9817af799ddf67f5f0aaee9f3aa9c02b569f84a6fbc3f1f14dbfc844f61cc2eea398927ec4d6d513fd45b981)
(pk 9 27 0x10a0d3aab7035888504e626b7e8b14dfc7fbf6661b78c41a9e8df961bd8ad9ab1a57cb66f51cb7dc4f54266f3194ded4665ae779a2c0d4c9e1396687245a4fd7d9ee351b2c9ea69a395527a27ae61ce1d4e84a3aca8c97679a5c66a4f2b187d512378fe7c62a39bd3f25c5b8fc56f34d24b99a8b7ef04f1a2c12ead3c1dd5a20c64e777fe181be38730e4b56439d2fe9bbcd515530e6c62f092a90fa2688f45d74f60b9d21c349eb98cc7fae5d3f99abd84aa69739ab5627a7f21588b7c326fec87478ea8bbb8ee1a618d95eef720d94ee4eefd2abee8e520fc51319eb33477a43d2fb3a86c7296cbfb1ecbafdf65a1e904e2b25cd5084364ebae72bbcd653a7034098bbbd47c5e0df986695c69b711bccaa3a5ec3317b8c90de958bd74eef3aac6677491be6cd6db19a5f529ce4250e2b679a95fee39661faf8c42ed209034a5854729add8bcc3e33921d473906b3c9762ba391b26caac287069fce4a7a26a5b0d8854f5cc92c351d0e09cbe50c5706b943f21fbe7cf71be1ce97b5973da5e770d8eeaabaa38341737e1b564c82ee473de53b1189bc7e1cc9fbcb81)))))
(br 209
(br 41
(pk 8 25 0x1fe6cc46252ff4bc87770d8eecb5e9d1ff56a6ea92565c8ee0d10fde5f4945b924fd9f6de2d626b024fad822cb664f1cd33f96e8e2fd6bfd3746311d9a3482962fea67c4de065a0aff8ebf49386d470a5dc63f67db79f49f625fc7f3a69518e7f42d674c72afff22148feeecb037d29b53f72da68ef2b16af91e156d9ad6526fd28757afa4de5b49dab61baa08e583e65bab520692e439f50306b2cb72d9be4dcc7f49c73477d28b37b2dfaff4d533f44af78c0d049bccc8f626a3c3b544f67c5d57dbfd4c8772bd7e8fe1d965f23d026f28614a2f9c97c2f0f58992df643893ee6d7a18868dbfc14fdfd206f190f473fdcebf65b2edb7e881af97989aa5f2bfecd2b21b51d4c740dc8deaf2dd2f0d9f151c24feff211f9ab5b0ecdd1)
(br 17
(pk 9 34 0x19fcb474def7597f9f1a3330ea1c497f4c5a4f3fd1c51b9069994747532dc728712096f16e745b5e7f2237a1c9e663ac46c1a4f7554c45e069a0f9ddf6cb92e978e454730ef71cd7b5caf3a0317dfd89f77e6f147721bc328e8136fec36625fb5dfd680df3917ba99be6c4f51d6e51cde49fb1d155899bf5f10ba36e52f2cb161baa6f2a8928eb62a96fb97554cb751dfa3f13c939d59f40a4bf91e2dcb03349644f1a508b9cf6692f8a59e6b45bdd46fb28cfb9b7f1a9fdcc660c66de03c321ce80684e58947b29a65a7ccd0e5f5949a6a7947a63daf54e9afb3ec6cdb1e9057718a5cbd61b98ea2de6b40d18ad5b0e94793adc7dcda1cfb7f51a2cd29793eb6311b21ce84699ce9b8624722ab14d537e8b663471bd1e5b8fd941e9fc0cd5a6fec7f1b314bcd225ffa7f118735659dc9d4d21c490eb7053363ade4dad90f4727e98fe9a3fd1)
(br 5
(br 98
(pk 8 24 0x13ce664f34a6bda1cc41a1fbd96955e6a6c3754fa6f7dbf94c6cee3a18b0dc8ea9bdc3fb39f6771bd8a6d6e2a9fcee1e9be8e31379ed6c4fb106bfc45f65b9ca99ef7a9a399b51c6236693bc084436d74bce94d0323d5e7d618e9fb0aec4b7155f6de16ede74bd25dae7b379a8420b9b2dd898e955dc777dae91f129f86c749fbd1d3ee6251df6ab2912717d8bf927555e81a8dfa15894de3)
(pk 9 28 0x3dd46a6e6e30915876689b22aa5b1eec4cd1693bfc0da3bed96d5a986ce6fa4148bf5ff60d0d93d4398cd8be9229ef052ff9b2abb897378fc1187069d28e0d43a2c24d2fb2cf5459234c59222a7fbe2578877ee36590e0c87623f86ceb9f513d75439e584911d089c8ebed7e0996c812df54e259e323ceae593436fb1d459dd6bcfd4b21222de2d592a87e6f2dbec74d68b71a9a69ac023783bd350327a997dc9eafaf35392ecb94f0c72b5d52a8490e696234cbcaf73136bc9efd89ea7d6caf3a1552dbc875b95e3f92dccd9d52dd36b28b3f80e98c68ec33b86f5c66a38273506d6e4db78b73a5d3ed798a2ca39c9cdf63b64a463f6caaa313e4b56d76423362593fdd24912ca48342a87302d329df9ac66562d8b2dff739cd2b21fafd2485a8676596133dae2f304bbc877292775f3fc3666772f96cab478165))
(pk 8 24 0xa72fb0f9c0c43916692a3847fc556971a683a574f1272aa8edefe1886b0df10abcfd501d3298c4a66cfb3fbaa3a479dc7f5a51ebd7e51f8c42cca3b10334b90130e45e60549955477f9f128eb2fb0dbbcee7322331d7fbabab1fd4703723992127ec893cccc4eeff4d9b0264a8ef35fac9a535c64f16c1de836a38e66c0cb7a6118bf54da1158b7497f6dbfd3564116a249eea826996825543abe378fc5b661997e4c22f6ad48eb916cde7f2f93ccc4f5cbe2754e70c3b1649cd24b23c1a1b738e78722fb032bdca6caa3abf1ca7a2d88bd7239e7351bebcb60d8fe8eca2fd270e53e79dee4fa1358b31179f17f81beec8e78c72fe57de8e4d3d5458740e9902364dad90f47d1))))
(br 41
(pk 9 28 0xc304915f45b08443477a64221f3f5519eb470b7ea5f9d579caa39b147873496b910889dcd67167bcc8f08af8ad7e3ef2dfea64f67b98bed2c6090a79c9b3aff2f9aa2cc3c64dd187e43ada99c832d727ca40a939bdce12a7617e9c5eecb353cd6509a41b22617f7f8e43f062dd1ea673cd97a721773d112730cd85c0d556815796910fcaf72069cd1ca3b7faa8c9f249b0266cc4a42931875316f4728e72a5fde3114e18db12028e503596cc7e28f278c12d25d57b08d2b4facb92c47bd989039e71037208c937a1c5bb49d26c247f3387345ca8d4c0c739632cebe919896f3ee8e30af81f18de03873947e5ba74a578d2a624857d85d473ba1c66cb68997f6408452b0df68717613b987f415e8f18950ed5167a88985993e49ab120669720dadcfb6f21d6c3ee4eff00ae481176ad343d4396cde9b2dd7b4653439c8ff13)
(br 221
(pk 9 28 0xcb158c2fdd13dc3b0d3500a2d4cd25934fb96547058cd47f31a2e5343f61b53456e68b79960c51d54d2b62d1030ef79afd20527e98c6f643d7b0cc4aa690312099217d6afce633428b35035308955dfee3549c9e5640902cd08adc555b7994db65b3116b9778a436e426a22062db49bc4852a662fb391f8c2cc66f72212d6ca21207f4ee4f4c5471dcbd23842242870b9882c6334877ba9bed7e5e8fd3c5a7753205315eb3134a43672fb3bd5c5506dc9ac3fb39a4065a1fb792733d2066a40ad5f1936b71541fe8ad82ea67262d59544a507dd51727a1e9a54d7455875e94fec4f57c9f623d5dece730aa44cdbc171255c18e6728f1ccd94762f02ce49e9785d35166af7533499b452c72362aa99984989bc9ebd863273b9d4de1a05c4a8eb73ece4aa3f04a6c814d29327aea9556726f1bfc1fd192d16d151d6c9b1c4340bb98a4d48549cd24d6d22d5a5e0ba6af5468b499f1cc6d866224620de351df67704b0c4f45cc5749eaa04a1cab5ebe1dd57bc771556b4466a3c39abedc89f627b8d97c7f02001)
(br 98
(pk 8 24 0x2ab310d9f5eaa390bbc3f71818f625d0819f4805abe30fd47a71cbee439fdeea398d697537246217b2a62d036ac4f64a9b4351c630ebf5d23dc8a3b9d6ff9ce061208b8a8efe25aa93c0b6db9bd4d02b6c2ab517b667112d210144b120e3d85dc8de524386fbc6f1f9874733c882ffea6cc3961a9954e21142ad39402bb8f61e9bd2f5e8e9892d4efb1168816ff532dd025b69)
(pk 9 28 0x67bdd25c67ad9213d555166a17fd5c8bec611ff0dfce1255349f6fe61b98b73a378687e6a4ccd2e419ea06eaad9ee9349d16729ccfe42baff3498de637c971954e911ce25a6b0203a6493d59a9af68e3ef08e8ad0edb6797dfea68b57827dd7e6a1efd5989e9fd5ea3731988f544f56ce9394c66c6f16afaf4b63afb3fa9ce24b0d8de0cd2a38251eff532055f3635e6dcf44c2ff3d488b57cf5e3532f4e6a6aa6aee615b24e65b6bbaaff379a5b6228713d37a6c0785b65b662052ad913d75449466fd116d88ff4cc68b0c4b74daf80d0b0d4dde15b9fb8cd16f716af88e63bf7985f2193d55da92d875bcb33b43048fd9b88ed492660fef4c68e30ce5fc3fc9666f6d8eeb406f78719b1534586d0aefda8d46aef472e9d2a711c13af2917c395f66ff34908bf24132d07ee2f38165)))))))))
(br 135
(br 133
(pk 7 29 0x762a21a5b85c19d272140d9605955c69f55c9e9ac417d761da092e0f65d6785e31bd7eb8147f68b90789fd26a37abe5aed7a652dc1e9f55d353d00a3dada8e478fea3994d56a5057e414beb6626f62dded4f96c347b27a5b87c9feb8a35ba5ccb0695b536ae7e85e5ef30354cb7b38ea3ba71b209fc1e7b1d9d0ee1)
(pk 9 34 0x1c8ed8a4e65092799a08d4ebfb8140d4f584f22362676e3bd7625a15f211e3372fecb53bd84f3aaa0686d0425db80f2fec7e2fe4b3a9aad764284e7db3caaff79b2ecb3ed8a8e040623356599a4c2698939abfad86672fb614ed7988dfd97570ec96fb9a0692e49254cd59666f94d59c50c3e9f76e4b88eef3edc9f6993547b4b68bcdaed47d57e9f65365816ff4b47024ce9cbc12869d4ec1ecb4bdf24f4db502a3b4436a36f2b5da17bf53453aebb73bfb5b82b9cd3f2dcebed02cb75442bedce4b2debbccaa005a69ebe49aa64630d3317b2490698ecc565a2cb40a78ead3662d9aff63b68bab46fd154a7e747bd38c134c3cd34f4d6fb4986da32caa9a334823b939a3ce7ff999684d701b7c6fc876c857d9ecea3b590ecae6d8aa9d3f09060ec1a9c36b29f6520999948436fb4d11b11ec24743a9eb44d764f67c46fb0346dfcd7518ecf2237fad87f1180eab96c0f94310df884bcfaa3afd9d57ca1b92fd17))
(br 125
(pk 9 37 0x9e116897d7c3f27323f8ded413a9c5371f3349895c927e67ccf8ef19cc2ed7f1d5774ddb0966ff9b625660c55efcb7614b505f29e49268333394f92a10ee3159e3e94b3a14fd4e822a18837900676f939bf3fa08ebec7c584f2ff0a985ae943bf6e74f68c5a4a24669b4fbfd6d1611ef93ab75850513d829312befcd3f7e134c9f7fa9bce04a69afb0ae5f408b7ce0a493c814212331516e0c07ea1ec1f39f679459ed6f2c03cb3fb56fd7fa99551603667909613482c34c933739e5b6bd7e8663a737f4faf4d27183416da4a6efc250233ff4674587874c44ad2a6772d9e5a83da516fa8557f04d63f52a9c241ace09474c54ebac1d16933560bdb2c0da97f3e41352083751e5fe4d93bf44b8f31610941a7cc536829adf9d9968b4f9ac2508be63de6b39ac2e624b9c9a9a52927d48f96eea892790a2f9c6b021d3ba2dea6926502c2f36bbec76e72796878be9b4993684930f393138bf88f98b9c19af96714face9a61a68126b51c879a4164425fb30f2cd4f99796cccef47)
(br 120
(br 107
(pk 8 27 0xe59f2671ef3e99f4dea6ba9df86b3e8f5e93eb4a79601cf90a6e5f916ba0f88e2bace0ce92d391739482b98741ea6b39d5968151c774e615f9ad1848a73aa617f31c80c9726555aecfa50fa617236bfb56a723d4727efc074d97cce395335ff108e41a9fd89f356b9a35d4e75de752f5c8347f42a6bf0eb9bfc9f81092d94f56a3b2ca776c8749f0d27efdfe53bcbf4939abe0ee7dde4f90c25ab032fbcd675393e9ae68a19e0d558daf516cff348f7926be9157a5a717f8fee432eb73ef14e698be9a9f7f81a839c5724147a350f2f16e96e1dbd3dbf6613161514efa70eb99d8a79f8169)
(br 117
(pk 6 19 0x1f635a28e477b2fd6179bba1d4662415cafd3b52672755f12cf9e5fc77733ed09c5961dfec5386d8f4b9607a796ce639fd12d1ad24d3)
(br 87
(pk 8 27 0x4b8a0d75e6693d9287d12dedfd7c3c3b5b8957a129f2ac91fe69e625d393d05cf7f905770fe93831564ce583929dc25fe5faffa8679dd7f0d26d59ec9f7225a71fd3de692ff21f90973a92d7c3d3dbed7aa73990a7d6ccf1edfde4728ecea0d34a7c3b063ed3bfce68a3fa6819c41ed49396cd4f2452a82cbf7e9da552fe6a4dab393c905126a35e2bd4eeff2fd3c6a0b08b4e0df36516733ac9ad321cb73e5172ca73981f5ba31150e9781f7a62693b9244abe9af57f20ae54c84d4ef53394e6723b9f812981e76979ec9e8d3c5458e5c31a7aa5d6271508b7a729e8ca77367)
(pk 9 31 0x33c65d7d2eb3a0ae72dc8f15de66a9a909c45f0f81f15155667c753d83f024f9d2ae3cae5fc2dbfbecb702d7a9793cab2603dfde59622c587cd922b49aa7c4884fbb271250aa2dcecb064096e734e2a8b645124fa489409d9f92d25cf99a3993388ecb3ea7927e8dfcb29a3b49a659d3e714915798977aace690abcc2516710628dfc1a9f25c0d7a3b2d92b509b65277f353881a1085cd3875b292173d818ed4ee65335de62ba0ac35aef3953e593e7553bcdfe8b12a2b2d4cd44324cbbbc3e097332c179fa381ea862be9fbf21186ab64e4b375009da069b4bf710310be4e2a72da6fa8beb3260a8b7ae8515416fe3fc9c7f4521d6eff1daf97f85484b57a5ba8396e48fef22fece58b3f253a140fad81d19867b069c5fecb3c82a95a9026b6a40d4716390053a10a0cf64841b9f7c8beb6717f03e4f9a6a64e59bd7f93ea76a731fd146a724f49cf22ae717d35f4bee04bb25161e22a4a69f25b9f3353e5a7945a8d746d7ab2c23aa818162ac922d9739c4486b3425167c40d974d3d))))
(br 160
(pk 9 26 0xe25e3c05d57ab2acb7bd96811d032dcd57b692f6796a49c835866a9080df6f05f6420d8b80daa5e84d5b4d1519d9240dec6b9740241ef751ecae238e4c2472dc2e3a6aa6e9c066545b2d4729d69b77a32d467f51ccc9b73548632c968969cf6fc9fef26d09254ecf65a088e5729c575c7b10dd263e3eeade91d27a4761e90838e59f0327c43821d502a3e190a3a47137865770169e03aecaacb834757b0b73bf6d68a2cc34dbb8473bfd96cc7a086582ad83d472c004bf1e9216f45532e0a43a88cb829dd71d4cba0c7d2f6a475c05a9d232c3b829b2121bedd55e936cb2bf78c33b40b2cb6a39cbb77b6a5e0db94d75b8adb04e91da708e2df2d4753bbd7a722ba086cd4e940b5411c134fb7a58f779aa22d381844dd22224eff515b214d7aea9dcb7ae7b5b86cea9d4767ce577a8e8153a5c30d2f0d9ecfe5b16e8122c26aa39ca5ce23b1ee0f01089d93bc54d565d9562b87c0949402657a90b4375518ea9c1f1efbcd511c3b7d8e83ebd4143b538e82703926abbd4741d7478ea147ef23827648493ea4b96447a31d418576a356a80c3e3a03c266a3aa36891e0f9c4138192e6ae5d4f3f)
(br 165
(br 100
(pk 8 25 0x7b4e2c153f20947d1b233e6482c08e94b8cc452f11340e59874e3a15d3f5940aab3f8264bd1867dbe5c8138a774b8b32cef824b7b1c551d03653f25f0e4ff9cc37f25dd4e292879de2f4c52f87099f07c96f6aab63d97199a78a09717d8b3c5823aa33b28e82779cf4e224265cb1d29727c25acb25745c7c71bf1c413b3812fe4f5474104c147ff947c330fb119bda4b9ff44674661baa7ccbb0e9ca3e5bf4cb4283d7ca38050e776a51fc2cb2f9a46d097f955852111595f8cdfea6cb4a53b28fa7541de90ee7c1e4b83)
(br 105
(pk 8 27 0x4a257b5283f055591e44b20399ee20dcfb0af97394eb2715ad0ea605b9ce385b62cb48075f0311ef927da40b4bc36532206bd08bf9cd4d5d9598e211b2939d476408f63b23cea44710dd361487623169cf7eb6c6b1db6d09ceca530d82c0da93c088f45d9d4a1b8a6921616a8131f6536177eb525fd12abec1de1f3e69c0933b2e953e424f7ebaad111d572cba9070bd5c50332e599e34b331688783a76177c9fd86979568c69038b)
(pk 9 29 0x1997f3ed1b247aab7d89eaa25cb08afc95a8ff8f2c9f6febe5389509ab88ab8513cff046a55db198367b8711dce825f5e9dc2e1c5a917db5964cbef5e9f61daec364f68bf5289eb53476ccbbf198b88e777d9941e825fcf19a9c996193cbdd111d0495965f7d8328f4ca755d3ecf07c57714767b29f0877cedb11d65f64f03f04e92fa99d10c5947616d94e47dfc1d18cf354ad16d81bec3bbf38a1e3a757c97d1682a6d23f84587657e0daf9670717fe4b25fa38be3d6ac0325067715668d0e7f4de8a98bee27b348a70ad9389c057d7eba3e56a81fd44b3833a8be971cf7db42fbd8ed46e290f67f68bea39a70c8054e1725ddf3f20a8f147a607b6cc07ad76173d91b247b0c1f71444d3f26725dce09da24f04db6a6cf03cb201199f6cb2c970bbec758f428bf5)))
(br 117
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 89
(pk 6 21 0x9b439edfc4422b534d293a1cea33876872f9ecd29ae2c991f791a554065a9ecf0eb103536c2cc593489d11ac5bfcee45)
(br 177
(pk 8 29 0x4fa2c0ef0f3c5a2e54fd2f55c544a1894d79cd249fed64edf2c77bd02c7907aa2cbdb5483161abdaaeeaa5ecab3ebed86d72a85cb5162262b92e1f2f418111b2a91fdecb0873dbb74a9f34f79f5c565d165a33b3048a099076c84ef5f3bfec0f830d1203cb1f701ef1d91e24fa769dfa26549dce933b81a2f5223c1f5b8035ec85eeab9c657c444f236ab8ef785c492c9ed7676ff693032ee89dcaafe4fbb735b0a87257797d041f7a9c586d49a4aae2a2d67bf)
(pk 8 29 0x43a086b52656890aedd2f1ade825a6b2769fdce653ebf1669f228aea776e229cf0ebd0364343d37b27856d42fbd10c573ebb77e22a250d4fa21ec7b3606a141f7461dc0b2f002a2fd84ad75e91403aebdb9d574bc364f4d920f5f746760053b65cd2702fda9c457b7552f65a2c378665c75874da7a249d87b83365f2791e9f3b4e29a7900e93b3c17cb22243cbcd4d252b50260e894d942326439244ac81a129a6d3d02396bab759d650ed4925a9697efc533e8ed04b649dd9e119324cf8f6d5a2fe3f82224475d73af4fe6a1106c325b8a479da6d0f464db0d4c2e92cb2590d39054d25a482e293cd249a65ea6cee44db93a4d7ee0551aa94e4f62ce8944a0f70bf5573cb45a1a693df6769d8cd099f2f2d11d3e61a6f951a2d965dea93d81)))))))))))
(br 152
(br 146
(pk 9 34 0x5f84a0a9f8ae6a1511cb63cd65f14f8563c44573535b3ec8aca3678ac46bf0cbbc2ba9cea715fad632c96d1c25d6acc908c262c63e31ab4965b74cef02cbebf4fccb226b73a2cd4e2e3348ad4e0128cb59eef4961069890bf8572b4fc369326e2df2b26ee65136dbbf4d615890affc770b86dfac2bda615e9c871fd92cd1d16cf0487ec255a30e6f61b43b0b3ca3a706e9a8e8b72ef2ca4bfc8d7233d76611f964574d759e05a8e16d8b63f6ca363309a40b5d4591b9c15abd6cd20b7e08b9094925dceef11a6af93f4259e3f505cc473d5a118473699541a4214895393208e6844f5d9eba63af04a6b9d6c663f249cf2c0fdab0e65f7825c8d52b125fed4997ab0ac25543bbc3f335faf8ef166b04dc073b6b9963d85ab498b6a0a1eb32119b91b59efd0fd160997d96926bb26584a2dce5f4930a1fcd1b1dd64c287accb41317efd34138490b3cc6fe390dd1d94678c92dc65a0c8cb75c985297b45a97394177329ef40f15a44738bc6a9c97d4ef684434d4e5979dba1d5e658fd2f71835bc0d5b17d0f471661da4af43d302b7a6b2dcc4e53f8e45c1aa397c6c290967a992d2f62f39b9c3f0d97f5ca7efd1)
(br 126
(pk 8 26 0x2bcd58f50e32b305e6db671356586cfd11a2eb2cdee57ae9d5de241e3f6870ee03bedfe7131a4c00243a53a8da0ce6b31b2d467715954169293edcb2f70bb568045663389ad96a35131dd0f851dba9d64ca000a1fd74438e88cd546422d4557dbdcc2a8cee4b6539c6cd526d17f72045c8997f0b8a8a4d7854734e2bc5ce64ce20be5b6d2f2d93588777f6632ff82e72157ab6cb697af5fecb31bf232bc62462aa1d6f08392239230c83737dd7ea712765a328e0108a559388e527663ec8ff8c4e74468b962f7e8ac0b7a98d84b6bd538896f0e29d8e58fc415852751a8e9abac7b452a1c56cbe3)
(br 116
(pk 8 23 0x43a50cf0f64362ac991b359e078aa9983f0acd7fd18aa1fd949b33292e8fdf9f28cc1623e956489379c43d394e2e73614de39fb4987e339a4ba12fdf6a346a6b0a611fb181fd9a382e9a778b06d368737a69ca5b8b71f890e43694f959e05834aa678951d8445266339d31761d374473250d51f9cd36a3908adcee9b5d77b2ebf7b9184b0ee73888c278c11b554eeff3)
(pk 9 30 0x3907c4371b374fd25eea667a22cf1594ed5a2bf2489285268b7be898aedb15afc8b1acdafc9649344d3509a57e95a215f6cb2ea9789465930096725f64b2ea36534dacea3e5d559a2139a24dcd185650ab4599cc7fa3a70d6491dbe09392cb2eccee7d8fce625e31a9182c211fd3524e6f765d9555afedf1968dc62333d2ab05b54a324a55396e8d2a8488c56131dca6757f9a51aa39c87e8288b55c67f08e9caa5abf2aba36374bbc39a7027ae978898489677290fc0991813d44b22af6ace4b82668576377b8c56bff543b306bfc975e9bcb6fb0ab0919d1b2e336a357dba4673472d531894abf7bb83f72afc3ba5693a9a2e63b8d8447f3de1ce4459ecd9710e117dbddedcb45974def0c0436e5dc6198864de930afdc938765cb6cc06766edcb7473ed268b2db2e0b07e134632cd18e898c66d6bc6b95c668d9f9bc52804558fb2e6aa5e5b4d86c3f28d9585438cb34d5a2e6532a98c5b05bfcd50e9a4ad2090d8ccdaa39a5f68b5fa6b442bff319950d91464aefc61cd4f6c8ee872a3a9955fa7725d29cd7e4f49aaf51193717b3d16c331b1e87159adc60a5dceb6ed125ca26c786d3693679cd1623db7103e77b3f3))))
(br 159
(br 135
(pk 7 21 0xdede0d3e8ea7d1b8d1bdadb91b0bcc3bca37a864680a3deac7b551bf445ba7a197d92c5f0d88775a729e98be5732e48f6c041b8d0beeb749a87d70d69ca796926f51b9e7ef40d033b7918de4f4eaf37eb3d8bce515c327d6add568a1d0a4d639d537c3ace197d86da3db98e3ae5abcd5af899a74912c8c61873f869f7470d6df1d476a88da0dd128e67acbfcfb1)
(pk 9 26 0xfacbdb3d7e40ae72a9ca66beff5fa8ecf45a9b45d41ed566924b503eeaa99a57a7b37b5d8cf174bb9c921b3e15a8e8b43bdd0964be8dba7d21b65c1a57b5d76f435ee96bafd813a72c8b4936455a6d121286639f23435ce6a8b7b8b93e46b52174b989f5f330cafcd6873d64b9daec49b46ac9d2ba87535bace154fabe9f4b28e8731bdc2bc917ffd9e6a9aa6428b55637dd3a5cfc526dae33bae281a96805293ee21c57130af8867cc62b1b5fa8b51e14c28ff1b341bbd0ad27205468b9a2f945f5d45b3f9cc2240d5969164c77425695f51e1c4fb1eca4bd54e134f8c929f98c5b413b1e6a3eecb345a8ea64dc4cd18bf594bcdf1a0d6107d75976aace4b715e6f72512af84a9f2c125ee6df6de095fd7db6c47f5184a9e7cd63ec3596cb8f5fe0f5f4bbae57fea5e4b0c72c9612c5e97b5c6d7e87afb4ca2cbad2ab91a4b171af1abae60bd31ec2eb723))
(br 117
(br 163
(pk 7 24 0xc33b919ca61b32130daed69d247d79aeeae57b0d8eef3a48f6f30c13d3b6c776a4f5f887d75626b91e6aa71f804eea3f55c6c6274233f969d4e535a9d24bdb263e2f291775d0a779ad7e2fc97ab3cfadb17c6cb4233a7bd198cc475a70a6178cb4c5fd11372f9df74c528e95d2eb361436db62f31b2252f9ae59645729e497eaee45d25de8ef1f97dc6eaf361b0ab7)
(br 171
(pk 8 23 0x96767e1ab5d4e74edf8ac32c8ec383afe653957aff5a846a1b3f53a34ada4b217ccceedceac34bcfa6b7a83af792e17fe21f7f10d2ce5d7ae44b5eb10e8a6e9de439fce935b5d29a97cef9221dab37bd1deaef3395971f47a138cc569320a3a8415a105a8da2113e73188486f3bf0d79fecce1b7decb896f598f10cb0ffa4fbf996c4b2a765c22b3fb8e53639d21c857ed7478f3b3dd55c7e2dcee87e3)
(pk 9 32 0x24eb266bd33cdafd1558941d871d89905ff0ee47a7c5ae2af817842fad7f7fb0ac7987cc6dbc6493bbdd3e2284f7715549f6316bfe9d9e1c71da855fd20afe292d2009ee5f22c28fec76471584e8ea4609f2e4cb21d39513614ca4b0e592ce74bb3e2b799a9675cca4a4ba308f0c49f70c9cacba9dae6f49b3b5c9656d21413312ddeebaa7329d2a9f4cdfecf5198cb3f9a1c67b5cb1578a493a50eff3bc271196e39af3bdbd1a72b2e6223e9cba777f9bd98cd8eaf3f9ad7fc56ba51fc3bea3e91af8638ee2f18fe21c73e9bcaae34961b5e7f9c6f311755e62326f871d50f971bc7a394b1fcc4346f65b94c2ccb287cf5190f4ed71abdb7398d21de65f7fc99c52fa1ff4c37a5d39f8abf79b08da8d6b91e5f3ba22364ce4925791119d1558b5d9c6d1f3618650bc2ecfb935316b8e9ddee05bfd644244ab0e24d8d392cbcd142f5392dae5bb0cee66978ed3)))
(br 103
(br 126
(pk 9 32 0x2bdf4615b98b9df6ea9852c4b7246cd918b41e95b4984b67cbf15911f43e47d5e62c374926339dc9ed0ec2a7d54223ac6864de925ba9c63395fb143a7c7e4db88c326af4d289aab0fc563695585114fc6531115074961bf5d6611b08fa82af133394fc1359e4854443f15aec02613d9c86dc57e99a51990567ab21524967ca7547c2a08fdcac977150e5aca39d957500b0cdeef25d670da34b66c11a5c233aace7264d6153ebb746b8ab39a584360fb1974925d66c246150de143191a89925364b9c5dbae9c8886c95ce753f771c82ce73d9cee53e221908d6d19843f17f25ca8da8ff856143cb9888cf6d730c920b34bfd0cfa9391f09bfc36954e6b32eb3adf49bccfa9f3aa9c54e263e3129c99a6bdc667525615d6867d6ba7c97539c42aca05a8c4974c4ccd6329ad5761bf40b59d3555460fcbfe38f8aa5627b0bce3c29f9bc92666b3e50fc814de36ad4d8655d01d469b2ddf61b7188b0a05a693784498def640d63b8aef0b8e98d0e9b18e56a772e724fdcca23a234473eec23f1cffb5)
(br 146
(pk 7 24 0x42217232c2632d19ed69ce3b263eb8da6b8ae99f744d1c79feb29b7e590588954244dcd5d04e7c58f0abfdea226ae72cf1b1cab462e94eaa9b61394e61f8490d904ec2966fdce9a6acc21358874555b5318d74ed72ab99d8f530902d46f5ef28d4ccc8c3a1f8271163cd40b51954242a1b34a6b9c46aace2bf921eb649704ea7662b09739098da22365)
(pk 9 30 0x42714974aa31c8d82712c93b88d8e73849ddfaca63298df64c3fe1b11895dc1383623a73fe8c12d9118274b3dace4b9d4162b28d8c2615ac8161d64fbbfcd4a7d131cd9477e344566363d469205bdec856d5aa35ddd4d7e729d2e6fb391d31714f51b26d0a339a395f50f64c784e0aec827499559ebf804b3fed12016cce70168ac87e805a83bcd39b5ecf1845c6678ed44c77bb2e09afd78b8c13b5409a6d9eb7d358c3576599f4d55fb449731b28e4468c5bfae47743a6bb17d85dc53e98cd6a749f33da0da6c7ba17724b971575d2e312ad7a8acc657dbe09bcc1df3d735d5640292c284adf63c2592ca05b8da2f531897bcd6e241546428046d7fa6955c6c28f52b2ce8827745b826e905b7d61788ca7c70a26059d497714468058509b1e48c73b92d0a6b8ad45eed70a826e32d15b0aed563f52555fabfcf505b0b8f14764bada13650b6a0111711ee4da3027fe6a22d102ecaeb68d7bc4671630ea4bfcc61d1fb8fccc738fcc42d40f9ae89af8f24919c74677b28a42710dfe2f)))
(br 180
(br 61
(pk 9 26 0x3947b0b568a0aa74795455f72d68a9a511e0b29f8c8f9a4750e8b3eb2ed14038f7a8ac47b1925ac3ab5ef032e1213f5aa0171c97a9ad1eef2d45a987a2bc71884ce1394ca75718ae8f098faa66be28e7c719884452a1d9e2b3aa3c4aff098eb8caa5bf4dea63770a6d42ed16798c84e59465a718a1cdb41f3a5533f8a67b594fd41311f92b546491de33095cf8cf9f34466469c565af7aac8fb1e80516a37196a9b44c64baab4fdf8a724a74203f054a23cac4a134fc968b7beb8bd6b8194a84e6571f6942736d3a5c53941f3ab8d3ebf3e98ee847c8caedab3eafc3f2263cea4a36afd4e5f95b434f847aefd5a08d2644d2870c83e36bf4d6c2b502c6230ad317b1ab0a3ff64a3961927d24eff1c73bd846c2baccfb1f8ed18f64cef7630f7258535a8d0027d3506d9a31fbb284584b50efd4a66246a3bdd7dcb47584fa4ba27b8264f142be35f)
(pk 9 33 0x9a44d687329ed3ebe191b5fac7499dd00bfc44ea66f646b93ba4ce66b211970aab194e5fe936121c28560b3bf442a63733843369b8ca6d1971ed411027eecaaa27c7745eb9e2f9359a533c253fae498e7bce502c2e3bee85c22e92dc8f15fdd00989182ed12f7ece4733e550cd38befa0748b58b14e968dc6047347b3ddccb76a2553e8577239ffe39f78f259883f6642ca23cbf8499c137181fcd2ab088bfdc694656b1a92b8cfa9f908a8944416390fce66b610a96e7d4fd18ea36902a4ce619313eb8c84ee67ea11132415d97f86da72cf92c7e113cf17fecd26bfab9c5f651ffa2635beb42aafa50ac8cfa0adc547c89994b7fdc2a63a633f5d47009662c6bd92f96f18d1b26899af8277bbd6df1e7b889a3c414e59f6b2ea7d165fef38d08e46632b7c84794523a2fb48a1c5b8c46236af4633fb2cbea99cdde4319a9af4e642628b4b8c7b2a327c898f25d7c2ae31969894272131fde488faf92bdeabbf))
(br 187
(br 82
(pk 8 25 0xb3ea805677eb9c565f2347ed10e91fcb5196996be1fbbd9e2b30a82d95dc71673b0e2d0fcbee2b9ceac612ee60fc88beb4c6715ae8456ca21d473e4b81fd9d14959ce2aacc647948fb223a2ac94a3b9ea4fc923c8543948e98c94bed1692c9562c3aef7db8a729d4d3e62c92a6a3586770bb0a4bd4b599a5365d732131a2da2f3f7156488b6ddfb8ef6b5132bec31929fe70b8cb2f9131524b49eeee132f37fe3b9934889df6c8050b1e24f2dfa696b833bfd68f3cb6679c59ee69ba633dcac8c5ad1e3)
(pk 8 31 0x13b6e926fbbfcc6f54fd9755cfa577993246351fb5d4ecb07f3e07ef6a765c1f61af9f6292dd861fa7fbc237b8b81ffba4cee8b4fb0aa33a6587fa27dbbc74fbb5dea5573144c22273dc60a446c3615ea63db3de6dfecb41466d1c7954db65a508edf6b8473c77edcf9759647c02e34216e4b233b85c741f32dcc4a52e32ab617e996942da13422519cd710e834853ab0da198b5c524b71a3c4a66c2a8dc6ff351285c75c666be49f6ce38f18f96241f9cc62f7233e82677719082599c7d41ce6b56597cb70fdc6c2b0aab359c56f83e7d5192e7e484494c7cb689f5e6e3097797c8f18fde77cf9d0bc39ee3a9f7e97d00852abc5))
(pk 8 26 0x94c72f6e4a5c92e6e299fae25829acc777b5c97d4c7c3896ced44c64f8472d6f98ec8c665f2c548f129583f248d98c2e774d83fcb49d1846d24f875a53662933558f59ce97dacad0b5677de59c4564d12ef61b738ad0e441731666910cc6be65aea8c3f7d92d36a6e28a4a697442325533aa48eb659e2fb298ce65195b47dc3a1fb5fcc6608f43cb39a015bed75d23c21cfbf4f3595a2b19ac8fcd2f70ee8a116ac8d5d9d1e3)))))))))))),
(br 125
(br 77
(br 187
(pk 9 25 0x76bbe82249e929683709e502e75f95439c2c4d02b7cdf1e60730c598a062a98a6520731bad02d75a3b5c9866f8c60ccb9c85eae2a53e828dab39cbe46fa0bbcfac2757ce2ff4302c0e7d68833bacaa37cf98b932fcaa091be06abc9314e437719e62a67e2d3c3c8320a4e070a9f4d4aa40f271be3ea54a86e3cc6718086ee432d79e4b4489fa20dd272dc27b89f24f7c21b8249ec29f8b153a255ef919cd49cfeb14e87d2db4b1be8b2ed36c3397e28ce931452a426500a01c9e5a25d1ff15e7d1957fdcf7067bb1afc014fadb7e53a92cca3cad73cbacd1ff0337c828dc5a424a3a76994991be99c06c275fcf18fd4a898b18974c6b67c2d9f02efce2c19da79b510bec0e07cead776e0d25a33baaeb4ab8c0cc6aa6bb156c27e8beab2e2a2827eadc0e7d7798aff7197d8636a486e4ac272f977)
(br 191
(pk 8 34 0x20b50bb38e0bcf9c75fa3bf592eb38a62cc57552a0ce7171dc338d4da7ba59afc49b8ac773ace77765c1e31605831dd285cc49ac63a0bb069b82ffaf2033baa8c5f909e35e31a51c58a1bbdcdf0183e776db28971be6315d0579b3777a07268dc2e652f92b9c6dc59092dd2abaa9262a78bee31066a55d52132b57b9064be87ea7c0eab9dff71beb49f2781bfc7d5d829b31744b3b2ed70ba49de040d3010f4028077b9a93d7d20362ea89ecad10df5a31811053f3724e57c2f6dca8820c5df388b9a92373e52d31a8ea3cc1310610b974a4c8c7f176ef332ed51e7576b3375f10435e61735e895e9718ed8ee4b8b6bf5c425f7d5b)
(br 175
(pk 8 26 0x1d50d1dbeec9ef7b6cb435af66ebbed10bea9a7e76e22fb70bd79aa7e5179322a2db35dd5f6df80d83df117de73c517db96b09dbf54073f00eabbbe4afb59bb91743ff885700e75507bd8a17f7b7663092aa68ae81d573b4474d9e5cf17e24abb9b649cd688575178a8932602030dddcc7aa76ed4994f24ca178a8948d72e825dd71b774483b2acc5050d629249924e5777bbed49cbdad77e29b6da5ccddaa030941207d132b8cf7793e80e2c069e8b5880c1609c2035510b14c25b4c6f9bb18af265613b81feb13737d2a45d32a8db478a0a1a534a8df7b98a7e1bbb706e0d76ec22ba543edd9a996bceb2d1be6281aaeb39dad74dbda975b)
(pk 8 42 0x3cf5475484f2d14998d743476e5d3e69f59acbe42baa1a2f9aa5abaea7997daecc97457635b0be54e5ebc57f570d8bfceaeec5b65df5169f40ed59555eeddd5498a88a7d72a75af9d210729b2eea6b12ee50970dba75b1b5445f50cf509c4bc0b0d8a4b76ff1aafaf30f997127ab026b49c94b46faffbccb9030bff4952db9db67525dae2e4a85f04ecdd8bb70f49935e5c1e65a01d8a7c356d9b8276abfcaf7d037bc476a5faf6fe512aeb27a1e932664ea81c4bb553f215d576eff45b7623b5ded5b61fc45b27b140f6bd9b9865a81e55db93d202fc4940d6296ddc30faa517e5cba4b833a4be516fc485355ed395de4a37ddd848093d4996eae315ae5fb381f395861777aaf047d6129197ea9dd7e4afd4168b9))))
(br 107
(br 158
(pk 7 19 0xd53a54fb5e485aa4b8df5b533149331456951d9b6d55d9fe791b98e797b0840dabfa0e8318a7b57b52135b71511da0669f88ecbb3aae4754e90a78035b5b90a1e8979512efa2ec524f779ce263aa5bdbc2355327f)
(br 104
(pk 7 21 0x4b4dd841a6f38b6c3b37ca92d2082e0aba2d9b532fc760c6af7cbac503eaf533c84a0b6cff5d3591d846d1aa42fab6037210a57f0ff5769535551579bc6a5d93cdbc203427210b1bff5462a0793)
(pk 9 26 0x168b7dc829dafb1d34843b36c05ef0957c829be174d537f1b62b0bbf4fa93318a537dcca25f8c86fc53bf2db544a9f352da4dac197abde7f628b55ec2f696e82854bad521315b693f024d0859a72933a7ee1091ad69268442ef28f66f9d57e8487a7f62905533189bf558bcbd20bcac5e21f7534fdfc537543570ef2b9e37e741501cfebc4def6284ca9d53798b8980fff9f4f77fa4e89d3e6b840d6f9ae8442bd2935b27cb6416b027ba839aa0a37cc527ed681096d959fea62de32129b5502628d65b6a82db4e31ed8a7f1fc1bc944f7532d4d0ba3edb3ce8397604c54b6dfbe13c92d9b8adeabe07cdb79064f1d8b7af29bf8ca4f60e7949bcdea29402cdd4e0a4ba68d452f760e7f6a984f2cdd35acbf6280cbe4fe326c13ccc33f4022960ea64b98cd55a35426dc0f7c6a02d84964b96cf7ff3d85e54079bcd8ca62bdd899bd746a9bcbbfa353a57d3ea89736535b195b6bd46a6b2b26f1849fc9e7f93cfe9a12efb1e827b79ad0cad5f45b8106b9f5a3ee2635a64c4d42df303804f68607)))
(br 112
(br 158
(pk 8 20 0x1b96d02876cee2d9be05bfd7e5f3bc54477eda3e57bb9af098b8e81c2ec2ef6cee5761b83e5fb5669de04a189c52c34d8bb2dbb70bbadfcf6bbe4975b6664e526fb4d507d45e1748bd1398a2957bbfaaedce5863b2fa0506e30faa629ec07c4c1b9b78f4cd4b1d03816637abfc76cb9ca68d53a4dd79d50f8e7ac62e260c40a7c89176631586e63a076c6a0b1df9cc26d078ffa2dfa2d9be0675909846dc765f6398afe0f842ff03be206fd53c82584f22d8dd09edc716c757ed5036998fd65f93)
(br 113
(pk 7 20 0x42862ddd16caf53184833d9f46d7c8eefe093cc93ac431679ffaceb7cd6635a2131925aa1df39a3ca69fd24246e030dc07d68f9160b1964cfe7b3ef3875dd45a1ef1df1db9c52f2fd7f8789adde7d315672df75a1318633b35f22a3b8ffd61b9fbfee73149849ecac194ad97eb7fd3)
(br 104
(pk 8 25 0x1fef6724b6a3a0580f1cfa357712c0b1aab6d65a3be2d89fec61ede64c07df0f60efcc510b9c773437c59d684131488efe0f6e4b41a3a294aaaf84ef7d314771d55de4b6bf31bfd352a99572d8903e4aaf5f90b1c77db148e8162b01cd778482b854f5cef1d85de125a2703e131ddf4c29e206ad852d53bc24eac344ee4773a3cbad7ed749b6ceb12617d1da6d7fb780b6b0bc93fc252461938e0667a42317f30ad315f1)
(br 203
(br 50
(pk 7 17 0x5b4dd5fc433be0413abfacee256a129b02c653904c15dfd08fe944b34b5e605c91bc7523dd785b662e398f490931dabe23cf1cf3db3f569dc6f98b263f92b594ca0f7ecf7acb4ef85fc2bfd7a9eb8e1dc994c967710dfa127ff90da7f9b31c1630bf9be4dbe49b651073433ec14af3dbda3b9d3dacacbb6d5f)
(pk 9 29 0xac828ac02b99dea15b2af95da69ea5a397ff31ff1e2e91f6c5257989bcd612d40dbb296a6bcd8c29354fcc6d53aa0c29629840d2b7323a6b0b9f137809a9e15f256ac43fa6a53368d4fe42c63f8330a9ff8761db79d4c7ef3564c3d80a65d8a4c7f6f250d561e11fdbc962db144f0502c2e097c4c7f27326b1631ff49a5ac7c26f02c3b37c9b167f3bcde0d89cea4fd88c58e2a3ab0c9389fe7cfaceba6fe8b356d8dafd7f8df30cd3089492bb314ef2f8e94d69aa48df7f8a7d734c294c52dd7947f45bfc6fbcdf103184b75e54f47f14a9bbcc57fabfaa77c994f1ddb8af28dba2f30aee37d8eff49b78c485eded514d16fd732fe0f117e0bdf2bb16f98b7b62902c5f632bd08ebc76a210649b0cd23e3a9fa99abfdb694ba6f00a424a0637cfe6302cb67611ceec54f1048bf614d69b2dc38e293187734c20b136c749c2126aa2dfc9b070027e80d1385dfcde1132dddc0b2bc853a1d3b0ecfea60d0b8e816770147f8b2e8cf5fd16c75b0ea2c0e6c06c540437c92ff0251))
(pk 9 26 0x1edf272ff493b816a603e475316efcd5318a56a68c424742e3f8766b56ff06c72512cec06c787642058b71336c1f99fcc649d7b513cd1e217f9598f24944d790963b5ba7f84c02c94cac4627607c264010af5e0ecb7ef04d13b0cf28764cb698f23c833290968de95f2355fddb85413771ce3bbffc8ecf940b722aee42e629a79144c63b62f5be151fe2c36d9f9aa5b8475a624a74fdff2e8ed975b1c82c154b18d3126eda1948f5e72ee309d8c675699c85dfca66d1cb787665937f8e5266f9fec7063f8ebbe2e4e1d588c62c5ba6d58de746f171f2b930d5c4fe577bfa27215f89c8eaaf1c837bf0bbebf1d13c56e3a96b5477d5c0d3d1c8ffde2ac4cbac42fba9db0c7f314b05de125989cac33ca7c4093f98cf38519c1516dfe5770effc127f368776054b45be5bcc3ae0fbdf58f20c57cd6984ba7e63a5d5a6530e3896f8875dc79dd77bd5bccbbc82ec5be66321ba7732c99053f8acb7319ca426a16edeee3a84c9274d57b1f2b789f58f9a694527b63e61533fa68ff9755ccab385c5b3a7b358a55f167d31c7b7f76eb39f40b148e8ecebababd86f698ae707)))))
(br 152
(pk 7 23 0x12ceb63d33e26f2a4fe31a075a16f5a9c981f62635804d6cac26a87a5b35f99e4e2f9537face4b92cc55e173537c37d04b5aeaf265deee35628c76a1561dd86ac76c3e225d8baa7940e930930eb86b3712fdeab903a64de4987c778206a0ff8a61f3b01317ddc9)
(br 82
(br 113
(pk 8 27 0x3ba4ca949c0b0ef67923ecd9b338b600534fd27952e32aa698bc9d57b328652d4fff3189763cc76f93ed68b3e5169365c9f4d04173ba9eec6353eb29f38b6eb49a6988766cc6a69fa2dce370ffeb3ab1f2333b8c561e271732b7cc9a6b02c8403bf4ccbcc5d9bdf2d40dee9a90b149a61abc635b8b2bc84523a4cbaff4ca7e29aee3b516eb101e71080e4597640a938a886ede3cf66726bdb564d31550541602dcf4c75c11e502ff8ff428b7c4791442aeb26e1d7b4a8073abfea65549c0b0de4c2be2c8b4265ea9ecc655edf6f29fb0bd4d04aaeb5a5564cbf83)
(br 124
(pk 5 16 0xd4c7d56f6af262db0ddf88269f35dbb4f102b931cad83bd472f50dcf6841bb2828e3a5)
(br 118
(pk 8 30 0x24cf672e02de061725cd43bfd02cc05bb3e926b6ff0ed2cdb771dc7c4e9ec96954287636e4aa7a3b7ab8e3769eaa49cd00a1dc6e6ac1dfec2825b4dc6d037a5c2fd5d59dbb3e90bff1d8f31258ac9e75b532bc8511efacc30023be8635723af0a531de4c701c4bc9b1312e6bbb63d674d3132fc837055f428bac561bbb8071ed88f662724baeace2b4dc7c1bf7c614b9093d6777fe48f92819cf5cc85415611bc10275d25ca2f2deedfcc1c1bcd6ac6d3b58536d7a954ca61eb00e4a6105be493a790585a8180d840d77ef14d6261278ec9d3)
(pk 9 35 0x3525c1355ded70aa6ab51b8358aae2dddc1300edb06e56419f22ff46d7f9ce95f21280f8e3b2988bd6c20b104cca4b4a85db6e4b8363bd5e6ef35955f201c95fceb3f9a9957caf6386e6051b5577c8ed165b3f97d899325553dd876031fd893228b5636bf5fedb77c5b137ca107f00eba3afd4fb1e09b56db0716f9217c43cdfc404f64b7e52ddab32b16264dcbbfaff3bb760caaf97909a7571dd60c9bb6c6d7fbccf382059962dcefd7cc981ffac84ee0ce4cca7c75ec19d2a937ebcdea513144be5b933bbc038adf24ade1dc37c704d3ed77e9bc94a93fe13d51653c755c84c66ade4372536fe4fe2b5a3186ef50c62a4bbccde5b9e4760986fd63e2fe513159094f763aa0d7d85f265254f1bc5b3e794d3ac6b6a9c9eceda09ceea65b3c97d04b4fe2deb830182c5ff541406845601a6a0b5dfd6725c5682a4eff07f079bf393d285b49c841b50637f49c9e7696e0c0b1b5fe4def0672d9f10eda89709053396a98dc2d255f49bfd89a2cf2f327909ab6de314dfe12ebec7954a63355d60073bf869816e7314d9f3e2f349a4e65459c63706ed63f8b9bcf242fd6ef07))))
(br 87
(br 118
(pk 9 28 0x15b78df1da764f93bb338ebaa1b71da3b1da0f1c71bf271b825d0402f5c9c6f96c7c49d0405ff06e411be4b27773e497798eca9aa23c402bf2b79d6764de6e6275c11d726554f15994938dc1b8a2fc71bdeded768d6939a396a35ff06eeb356dbbf7c3abb8ae3b6ba693c243b7c84b0c359ba0d31df7b755e6038294aa2755dae246f81a82241c8532929abfcee5b8df23decf237a7a9e2649d139573b0ece9ac9377dd895255d4939d86b76d77b4fd3a068ecae1f7cd2e7eb5c376a8f6be8edac216277731c5bbe9dd3eeb6f06e6f974ba77573f5e56c951d6e4a26c37783e7b624ae2f59c523b6b8e575f94f287586d3cdca6623711f957d31792aded71beb4eb66e75d30dc544d6fdef83cb83a7c520f8072554ca2d58ecdb4a78bca79bb5d32254d57357089bcdfa8fb0e08d60d44e6f5b20987138e7a0df1dec527d06fae42256867d148af8f77d673d4d5cdddce64aa8c4fbb7f)
(pk 9 33 0x1d6777fa4dbb2f87755155c5f5a55456c5fa662f6337c4bf20ee6336a52fc11d65b4373ac9568f976a13ae3e23c37bc4ebab98dbb7f1f121710bf2addaa95582c038be511a9f56dbe7be0ed092af165d5731816712fbaae749ddf3ff98b52a4a9e3e4856bd41aff02c36eef9dd9700e9398d5eddb9e2c5ad62dbc8484674afe2d0a90e6e72af1db9ce2c4c9eefa4d16ff17e9955ea0599bb1a08fe37e322d0bced211b5fe792aa4ee731807fd16e38be098ae6f55cd6af11cd521626e76b9e49ec71977f7f93ce4b6a7d68b090dd94e31fcd6c1c74525ad77fa59a5564a2b537c8dee2ea9d6aac36e2da71626cde0a7fa11bc79557533b20e381bc9d838a494c6355de68938dd54a651269aaf692e7d44e5b8272aa9eec8203905e476b7624123b37909286eb6388efbe26c1fd1360b9d8f77caa6f2db5b5))
(pk 8 33 0x2529a271d9edfec793a4e54e4efb5983fe926ee75251fcc534f24f5a2da8985e48efcab51ac59df124935063be0fb1c4c7f018ff27be4f096f299bee76b81f378f6fe633ba2c8b7e53566e12623a3b55d86db25dc98e37cafa68b096f2a79261309efe5b27e98184a2d6889cf2b65312d5e27d63377f3b80cff1637df11a99b9fe48d524774d5e038ee49e39ac0cf22393cfe37c136bb14d726407d637c7d92c4cb5b6ff1bddc6f73c98c74ceb63fbfe980cfe37c9eef6da10a40dce2398c858a12373be733aeeb16fcc12faef3065769f31ad1fa0dac3b9303e7be71ae0caecd6bc6bde1d113835b3bbbc9e7f1b80d8a4d3f854d6f527a7d3e293379c4377e819f2f242f324ffcf338a6ad3cdabeb18a78b60fa4cf63b372607)))))))
(br 120
(br 77
(br 159
(br 200
(pk 8 30 0x1bbf598cd495051b406d63a27de4df7a8c70a1caacf01878476b8e954138ec2e195bf344d455a04ed7cdd2a1a8de0708fa218facd0c18255f5b51215ccf6a4b63c1237a60dc9732e94d6e88a2b98abc764bb2e2dfcfeb5d33efcb7d694c26688b9d70e9506ea6559a0906954b42e75c3a6e8618cbb5797a42eaba54132a8f2848eb5c5725c1d91648a2b9a91ceefa4d3e8273a4764b968e39ea6bbe659032860d1bed1345ef2c293738a1b510a8d5076b9b69e5034b4483703a6217b70df4d5be40eb33a3e937aa981b0b3c863595c81cee5687051ba5d27ade536a429d5ed1bdf53f89bcc0d4d3b8b42aa184bb75d79928c5f42fa1c1032b39e46ad22afd0e57d325286428b494ec37c6cc20c0f06c48f2f39675135237d2c5d122e530597e5a0fd15f)
(pk 8 23 0x299880532e62d489aa1bb73cc143f55cf16b842ea6ae25a05614de4b85da2125d2ee2f2ae96631a7d215234498092e54419f0b9a96f312f9f4df310cbaace8223889b80b130d93d2d2cb2e75f6b528d2086f98fe55329e5dc05577b6bc23f98362e12c6e174abb766e4ab3865ed772ae76255aabd8bcea45a59dd1a8204e8b6f2bf52258b9686fa2d09973b79dd2c94fac3275265ed215570d9d696171b6bb9d75e6884b58138dd2e1a25c11c0ebd671b6a5ddf8d237b706e1a757370478d9538943344ddcb2fa5925744daf74951dd2f97166344715bcd4004e968bcfa6a4aedcb339672ad975d8211c56d8d6f0a73e0b2ca56696aab388e2242383f69d))
(br 151
(pk 8 28 0x1ac6e06c0e8b24b90361887d52592ecf7e53bc34de17614850e9a27aa914f20dfbe0dd68b4e6548b1d454182a628b81ebc354558bc1530c9ecb9c531506cdcb494e8938dd24df2bd7ec78af35c5832f83399f2713c5c4f9265cde17626cdcb514ba6f903a4c7c96ae4675fa2d7885d3456452077904e37dce4b8386d06f9c5974f1b8e2aa1d0dc974c1bf7c03897d4aae2c494fbf43914eb686f2d589ebaff63dab458ae6daf527fae071d73e4674b341bb58579e49459851474e4357ad8986472795769a0731e57157af3adca07778ef56c90515af95e5f7f9f42e429e49e9a81d25650577d68af8b19e87d85db864d5626f6b43379d541ccbc7c2e68774c41c112a992d5ef6aeaceb2c34a9bc1561ac5eab9654f2e1781)
(br 175
(pk 9 26 0x955fa483765fad573525ddf2780d2581e514d034aea59777ca1b51350b9d70f740fd72fd03e781324d6fa3786e25a7a6c5a9895239683ef54924b6d08e098b6b018f492744c5d458df5c4d930390e2e0e64f5a5ded21fbcef22c19c9bded07d750381f4b98c2ecf9faf3be11310be5669bd24b44b83af03f56191d727d49d7ae29c9c8ccecf2da1da0c0720bcf480d9e1949c7903b595e2e233b0cd1b99e939bc990c83cb5249a3704da93aa0efc4f87b249c37fad7881aca1f370f29f5640d9e5a92794d4673f1aba07533da2a3e9bb5e7b75cfc532c838b2730bc1a8ce79612643266e7959e8d13c92e55b5ae67c0e7d429d85c0fad8f6acdeef3f2897a8ac06b437e49f953c06196add57a95585ada20dc19a77e07d26ebcc1bb522de44f4a2dcf7b44d1b8ed0e550b86456d596bcccf759ad35d094981c0377ad347fae4e75e79d26f779acfcb0ef681d90966bec1)
(br 87
(pk 9 26 0x37a4efc5ae0f3114e5445e2449ffc1bc5929f4db4c6cf5337c0f0d22d6604af3bc1b02aa4299732fde19e2df5e4292516e4efe781e9a065357132c31cd5cea37fb51a3ea54555e42bf13106a05ae2ececed29905397f86b139ea7df70115c7237dda3fcef5235ba7d11f938358bc6b155955cc61204fa88787209ef828d6138a42a37ea26784b5341df2c5e37d5cb2a6432da65cb3ae1bbfc0ffd2092b9b681fba55df26a9d575c94cf9729ac36a2b2d4b104bec1027045abe5c6f99915bbe0b3702742d483cd4a5cc63947f59642b9be2b2a98d5718b5616046406954b5f4aaeefa0484951f2f90a79678a41e6f358c9f48a7597d9b8901c5f3825ce59a6ed1b50eff939c857404cf40ca825e534729e7788394e2c81f319b83e752690d2a8b207cc32c49e09aacc373cf12bfe92bd37446f3cbbeae40ae8c5bd55be955d0e73df102c4e63475468c486c32ca4a7c940c577b75cd0ce6bc938a2122bb9df9432f9468e6f124fa23735fce0863811d5bde6951d5c8c6ebaf24917ae9555d1ab2bc59b8dcb680d1b671a304e40390a11ebdf42cc9dcede521bc1ba0d7e1bf28898c55e57468c444cd72ba348bcd7f3208cbfc2bbe819219494e1f53d5)
(pk 9 26 0x3b4c049f7937df8a338338f39eea955038d66837a618c4737df2ff537b56b20e33c1a6929aeb50a40e7cb531030790a3bb253d5885f19c6fa4e46742a04a0efc4ec1fa23cb7f5a586dd04be921be9437da8f20c4b2fa79ff277437cb57eeaa0727be97527644f8b12c3c062d37d9e8ba6533c93f0a2582ed2ee92e7d1e51be0dbd783c1567606abc2faec2e8974194f49bbed483d5e09c8a1bf9e61d340aa87639c76bfcdf2a837fa60ace7d2521be45069d86fbae052c3caa19a2036bf383c2ad0f1a17428960d67a4d17ab4dc416a24d4445e3b3784b903cf2921ba6a0759ab8f22ad90ea779e40ee71bed6293e98bc36e43b4f18eac811ac6d3d1f477fe2ae7979830340d9ba3e8a36a074936d1763b057a05abc5d92a928766f9ce37d3c579befa2ac086fff86f93418acaa2ec55b21bd34b19e6fa3393cc5ee74493965160d267d2bc3703158a2d125499be7389f4d258693ff154320d953fe1c42bfdc88b578325c36874a9cd5f520b)))))
(br 152
(pk 9 26 0x2ca346d4c0b43821d962c31bcec1982352b8ac37c326f1da4e130cdeee7b2c8bf592cfe3d8ecde09a48270c8af2a35d11dc9ad45d90f8f2bb154d6985b4f9cba9ed11be13038d4573ae553e4ac615d773730876d574964a9512e5fcca60a2cbd343be4b4df64d63ad6a1c25360738903a78de5675a50f64b35c14c6ff7a9c4565a8b53094a9be592d420a26fa9e88626b40e4d097b3788ecb94428dbe714144ed759dfefe5337b9d0393528bb0395997d1615d77e10d67531ec49865759925fb1e8289dae12a619f3ef1e40bf5b2e44d009acf3d68764c37b4d4ae15cd58c6a9640e637f2cb5d24167593f2bde3196699d6b4eb12c27ffca0eeca0744e4b4f8796744b27f534d44fea421769f3518893fb440f89dae31927b3445cef95c2bc0ebc4862d1ad327efd2a2b95d78aa314aa5158efffe16267949849ca36699662c95530a26fe889f9559098f22442e26104ca7a28b1be9212b48b1be3fc9091592878cdec92826713379f451dd673530a1d673782764c27ad9120aac82c841265d84df4bd62c95c2bb1689173e09d757e492cbb82773b52127cac3bb57f344eebb67067cc26070d)
(br 107
(br 64
(pk 8 18 0x511e7bc94565a1562fe6914b7fbeff73d3640977d1f3ca157fb59671e358266e79534a9285dfe717a8ac6f96af89f25d850932ebf9b8df33fcd5e291592ebbe494e868e9d895fcedc772a7ca04e5d87609c2e7943aa18766f8766ab917d277f8f2b5c8ade2d122567cbec28df0904e25a29c56cb295291c83609342485f215159a827afc1ca600b642eff6149e720d24e9a4afe357112b7873654d14cb892d1a929be37)
(pk 9 22 0x189a905df4dcbe4f17f1313781c5f20743558fe3717ce2cf79b070dd699e241bb372da29652809c5baf850cead9ab9bb5282af165814d51cb5ca867cfdfac9ac0e2fb787f726f99e424ab3270d6070e94448a18341572cdcbf611b83782f2c4c8af95783e7c4372370ab62d89227626450686e3371573270541b8a21a79a00a4e95255c849df5f09c5a063377928a0a9f0130ac4cb76f96fa68a24d12ff81c723cf7c375be22f2c81b9f4c1beba077f227069e4514bd501bb96f1be12d740eef88b271fde4075e2cd7d307948ed7a42df40a28bbc81cfe128fafe0b57a90419df00ae8eff557cb440e9fcf2d2fbd4c62bc1c07ae207cf427545f957790b91d5390a83214f83ec1cc67b67a070a7af0bcbe937796fcc970190b517db6e6e035becf414a03f1ec2ba4a6b351bd07))
(br 102
(br 86
(pk 9 25 0x1f26a3b37abca7038ae4bbb6a0a4ce5a063a2eddeeda065a553975436ab8ec9b96cde0f28887a65a1ba690387818d5163b0796cde51f6d6789ec24aa6af4520a8b2abe499cb42e61064567baa24034df6d1b57edb7438bfc28ba67b684a29edaaa2ce511504c0e1130f98528374f0b496fc3741350915fe536e1ab4d1f45adf25c8b539a81cc62b9a8193455a6066bedacf0582d89686975781e8a6f41449e2c6e5792e1bd32bc0d3caff929a1e0701e85b3875f281c9e27d78b987fc068b40e5b55c1bcd534bd7186988b343b95299b4c3f890a769574f0780d85371dc93a6f160784dc3e69dfc224828167c5fe4dca7849b1676bbed426bbd3f909e0dbc829140c5c7c413091fe0b20fcf7cde7689ba79050f49e789327e7c0e5316e0713d159e82984e9cc390c7c9dc264f16d76ec3092d14ebd279e87390168aab80b3b30c24857fe13e5bc1e175f)
(br 53
(pk 7 26 0x25cd663ce913890ba178865767282b0b1314584b69346b0d13a993d972a92c0b1dcdd7c93b501681d8c2ae01d266bdf6125f3757833373f93faa097ae0e2077fff16e5b1d9ad0e171d3ca7d28fe178b03d1402d54841e92c2ff1b9fe5b3f8fee50452aff9)
(pk 9 29 0x17d3e5a797f9140d9ec2bf0bff2254ae1aff22afd7406a7e074bb08797372071b57eff614a9cf544b9c95453440e576621acdc0d45bfc19f1eea8aa225eae9a81437988696c5beaa6b0a54e4176130f0aef2881c3d4ce8576da1077e50abfd9562266f3e4b6b430d66eba5b1d55d35855b427cae5ff91b42b9d655889bfd7e9ac30bc0a32bf281c8a06938544af482d9ac0f12db4e57a4a1bbdf48ed572ae26f504944cea83d346da524cbbd4c2ecdcb72d8eaf4bf2812bd25bc4c7f09f53aaff1d81c0c77671fdf201d84aa9a05b514e54512104cd2673e6fc29fca5fe264503d6985a8163a4f8266db0381b187f28895f912949a49c2f484e9fc9093514aa61ff1b97e288421761e8a26dfd30b9bd249a05e17f8f898a78dccddb698524de1735a1c132afa9aeefa7d342e7760eff7f1fd8673d26765d24f282b7ca2609bd49e1179fc168d60ed5a503477cc42ad57f50ddc96c1b9d00b7f2783d5431f56313c54a7347237d5d4ab1d07a690296dab46a50ea8985b0583e2e5405a9bbec2ff5fb517c288786437051639a2409419a72b7d26f512bba7dfe4545f5412e0f950ba5e506a2c5db5cf95fd34d5289826c1cb6936acc1c166ac4c0f12a625452780f05)))
(br 87
(br 104
(pk 8 23 0xff4a16dce4ce4a6ff581f7e417738aaec5e939c5fe3b7f4a96b5dce933b97e73160c066a416bcf6ff1dbbee75f9f51382c77f0a7d31b9cc2ff9c5542eb961c12dc74de38f79f4b4c63b49bfdae511ceff46a2725eb2d83cfff23ac0b07c58da7d2d257922c76eb14cd00fac070473d3b1d60d054026a8af5c06e4b6efbbdfe7fa61be0dff91774ca63a512d137551df7715e1437c3c2b3e5dd3ceabe8510793c57265fedb8777293816479f5288f791de6894aa710aa0a37c4dfbe47ff84dbf4788f37fac829f2ed4d3e8a22b7c649138ed721469a6b2e4a6f3189)
(pk 9 27 0x3e4085fd4e0aa0e2dcfebe6a92510d65f494fbfdfcf237ca624b7f20a3053bcdcf93cb79df05abc535ffc88f42ff3fd6812fe5abe9a4025f4f17c183b944bf0517c48be6f9abfc0d349e94060b953e4d5a91d807615348297d2909aabf1493c0d8c4f97c5f2d21ef8acd4929424f23ce27f26302c0d7a41897cf65555d1a89dfc327cadbfc9e37c74ab9d8179bb0aaf769f200a67a7faaef9aa1b7799dc28e15eafe5b0ca34289d916740be716a1d25267111f7f957fb133370663228df0f33cd60851cb8ea0b529f4916d00eff27fbe734c841e7f98daa26b0a827619e54d5e826f9f12cf1614519da8afa68f0df0583aef94403aae8b9a47cb5349ad4f209ddef9c2885242632ec2c7c619beeed491ed74d7fa51ec06938df22a0b91b54cd534289079cb60f3558523c6d49de448c64590c45878ef4ebdfe079dc9be15df1da2413f27cc1254feb))
(br 113
(pk 7 25 0x40a49c639e92774f18e79de7d056718b500acba35ab0b90a3b3a61b78c64b97667878ee9284d6872a897e625ad88435839e7d5d40212f9fae33d0f98ed92777f2271bd54ed3fcd5fc89e2c7673d31b81dcac261b8d5eb31cf9abff45ad)
(br 218
(pk 7 28 0x30a82a3452c1f568b38bfced03df2b44b9d55fa1955ce2b4d35484d46b24cdd3cf211fd48a17cb5fda94596c566a9a05d317f5c6b89a08eef9350c8071764ddaeab8168227c92d9acde0f25eb)
(br 86
(pk 8 30 0x12ac179eb39c66be96a24ce36954de09914ed7fbe41a9201663a6c2aab2d9ac510abfe7c0a3ceb3b37354b73da4c320c3bd39a923bfc954de4f7922d677f93cd47705a497613e7d2476aacd68737b9c5df789e9b89e5b96d1a3b069bc6d4913fe4515304dfe370f88dc0dc97432fca8d43954d54111dde6a36877a6f26f493a076986c32db755672ff06743a49542e6f7551f26e9e038373ca3e4b0a83389beadfe7b45878ba9ee6419d83b565b7ca2d0e173b9ad699e4f5f16fa7b3dfec28a2d596cf25a2787a5)
(pk 8 29 0xc71c2a69c4038a2c32898e437aa6acbb1291793f4c6d3cbfccf0f03dda3e50aa8512b1041a5106fe5315ad2281ea69e0e516ba8a9e8d2d9261e755c47640a3a5a2b1fcdaff24f34279fe0a0f1445673d2155030ad05a6371e40c9a5b03148346d37bfc6e4a314f3907e260da4d3aa956f80760fab38826552d0a29284955137f15bfc554f62645019d6955340dfe4f1d15d3137493596d853b4563a5a36bfc36be5fc5126833e698dc8b1f172ff3fdbc76c91fc0713ce91432c4c3e1780c426f1ab06951693826ff28914ef9a3a3fe780de40393f9c1f144eb7d009ad24ab0bc6d7fb0afe450c48b4f9f27f36e551ced734faff5d12c930288bc8b7b07a011b9df01c01f131ea9e499a95117d34982c3fcd02c20bdbcd1bb5)))))))))
(br 115
(br 152
(pk 9 31 0xd667b542eae4b955fe156135537c9e4808161d8077f1be0f5916ca42cde67cfded5d216b642d4d772e4b8f7eb1b26dc1e5b98d28d73a8788d96ebb3e21078cf8b8ba3b4fc2e9f6f412145bff45a994442c648592044e1694d4c68b620cbe4ba929feb00af6aaeee4b3d84f4a5cd4314acb849ae090b54908c6e2f34f906ea4c6ba2356785daa417b56e6e055bd889b5da7e4b2146f172eb10c8aa13a178972b93e4b0e493b9535d7401da93c970b887d59beec5aab816cba09ac259e8b5d1ec265d494589e854fcc92fe77067769fb442b0386284bd82b4d3f31adf68968f6216f36f882cfd0b42944262dd2996f98c57c462fe82a12d89ed85fa94937f867cd956d446342414f6f690d3e23f059f976070fa2c3b5d7b53f30c9b39e6ba81cc518a9608850b5379a34965a92971a228b10ed2cc7b2bf42526ff37ace6297654d681cf6561c0a963b55ceb7b3182bb128bf4ca63f447b12947b6f49bfd1681f2e1e4246f3472e4b4aa115c97cd67359efdc3dfb8853b7b53f31497ddf788475bfb549b3ccaef40e4967bbe9997dd8127b4aa4e4b1d9d4cad7dc92629e35d1216b492ef3792d16ba9f8acc5bbd7af)
(br 112
(br 86
(br 180
(pk 7 21 0xec848f176d0c44c548a8ac54b509eb53686f7b7921672b4d0c0c44cca7299c2b03f530d6e27bbb1ed868591ac349b78ecfd092343ccae7bc177bb3942b038e47f3977255ec26cf1bcf9217281c81c0e1642cec06b6211220a840c6d65018ac1387b3c132d1b85ba19dfbb45)
(pk 9 33 0x8e9ff9b52219d5aecb9940f7b43a4e1db52e893c903a4e8b7f9942487769aa6a70cf3797f30a3435749deec62b7251271ba077e894f225dd5b237521be1dfc468ceec3fb5da1c6d3f329da2badb52058ca4e1ea179aa0d45b0bbcb7d72152ac3177bd03b11bceecb864ed2561dec04cbf758f15ca96b81b2e2e1e50eb68a2d2506827763cbb4857ea1cd4418b57c4ac4f61e61009b7f9dd68bc1bc2cd0e35039941be79e4c3bb0656c0c066f7517d89bb3db3c37d719a53b0f8aad74768c86eb3b2e6a95019ab7c2c1b6342886bc9a97b0f20d2c3d87f791ab701b3c07bb3b3cc7677eed990b4a1d97cd55a2d1da0e1ce837bd8c4f3161700e5b9947f42cec259ed472eed267733d28ea0c152f8191faeb38d574ea0f2dc272e1380d854ed12bdbfa551a85a4fe5ea4682c7ffd63c873a22c138767e6a8fe05dbe84256fdb1092b766b6db31ff513ccac2b75376f349f2e7faf9844be62a1e73a3402cda124abf86e1ec4d0e73fcb1002816fe757029017ab1e6685e19e650d8bc151dacd2a3f84e07a57ef7894e976ce3f86eea0781e94ddb3db3293f0606ef6cf7e8ea4cde06a0e8588497bce77f46731cb89f87ad3b3bb9))
(br 218
(pk 7 25 0x28933908d9f41e4b0bbda79314f63bbb04c6b11e84a92fb50f2fe5bcdb9bb4f10b4390e9e72eec133c9acc511cffea1f5fda26f17e16753170730cd6af314a411e02eedaa2bc8777ae378beb7899690b6ba52ec0ef3)
(br 229
(pk 9 22 0x2f8be16afb92585908fe511b6d46e6d97ddcc36a90bd72160f314b6352f93c1e7632c690b391b8853ddd8db1bb5f20e08bd0c58761179f1dda133cb66fdb0b68a5a8a96504cc52dc6e1ddbe121daf8d5bb7f0ed6f38415299905ff3546d35216bc2d165b2dcfecff31056edfa3a42625ba78a24156b3c47b9d28956c2deedfe1c0dced2728983eaf378a21db766d8ec6ea94399e31eed5e5b37826127f2532dbe43a2c0735fccb70667bccfe0f093183207bb2796c0e314de7f99b096cec6f7c41da59d05d3d2dcd76378dd9073768b29314b76265b3b90b6ecec691a3b37786be007ddc381e6f4681e7f4585c1c0e0332fbb10f797ebc1d8070182f6d97579ac1b9d3f833bb017839faf95f2772fb9768e4c263271fe5497f77a23e2ed3075a4f3bd29bb6a9bb0611c4a63ef0ed741e4f6793d03dd986b7314b46e1afb4e4f9bb0e4398f0703d07)
(br 240
(pk 9 24 0x653c83c02d2dbe23c1eccee6dd5c67a91276a847f27b08eaae47a34efbb1a8ecc60faf1092b14ef3355c2e1911cc5144de3bc2de68a6d84c6addb54ddeb8f64f778870ff514485ad7c8517f169ff07376f2be356b8cabe5a1b98a4ab6355783e06efb6473155e0f97de66a50cfa8b67bfcdb2fb1c2c93bd837426de0e81c7f10383d1f7fb3c1fb7c81fcd8f3cd94548dcbb5edb0677216940fafeb801419aef381daa152373434a42c3cbe3434ba906f5e257f31503f7893a1499277fbfb3cf2202429e2a4189e0f03db31777ce30be41ded87a50eda83ed73e5ac3b0054adb7c8493cb7bcd6a9313f304c720cdb019d3e85c354ae53a98581e3b0ed99ddaec3b7c015ce4b5f0fa959e12f9329e4d57997cb7070ec9e90a7e21e51308f6d6fe256281b8ed0837c33c9ac0c244f5fce4139dc85b53177612d09a98a67a55b17c4f5de2fbeeecea2a41a1cb6bc3ca1d8643bf832d98a03af77c0eed)
(pk 8 21 0xdb3ab5cc532909fc5230c055d6babc1bff95ef617ee92fd4c5dd82552a981c372ce1b976721765f238303ed5216d40dcebe4514146d3e97f6dbd205debb6c3757834218ca9061ba074146d3e949a1837c20f3ca1c8ad727f788467ded7c1c6a3faf9adb681c0d5b078c607fdaaf064983cccecd497597069aa7283e3ec0e846e198dd8493ed84f780de43a40e969e62eef9c417795683d419aa09933bf2969a9cc2c858b509fcd4aa27de76df98be6f35429c33ab5cb73171306281f1bbb8d79e6347ce462b5c8e1da340b25988a2630ee1cc5efe7626943b17c377228983f98be5b0b1c93fd43b5b8be0f211d68969d61c7283f6cc52595)))))
(br 107
(pk 9 29 0xd74249f09958396e145fc427f4aad0d609ff3c85d790b0f12703e0c56db2503f4e16af3f9956c0949d2b14805b62da614a53188497bc06d677b51b8730b3296abc5107af8b67f679ed7e2e42e3a16c6e0cf0b194da42c48d57df22b3155e0670fdd941caf678acde5077f6ad71fd2897d493c2c6ec54af4b54253823f97d6984ca5b678795e6b62b6d0ddfdbb0b9ecdd9d25b5240a5ba354c0dcefddbcd1a752a4a6e2d4ef5f39e2967612350dc256c8ce0dd6ca27ffa81ba1db185a9581b9b5bcafd11db6d716ca263093da518f217ada585824fe32a2e78b685b76f21a92bf96cb73076f1c9e5aa3ce7b1324f0b6da12abd6c3736d00e9508bdfd68805698c561b9bb4998d6f9c4db5e6859e1e3536d0b3ca56f293e02eea4ce5265ea7b6babda935eec3707b145b16daef5859fc855e7c94f0bfda9289abc470942e547b6a83bde4bdd8caddbfcff42371bbc21ff076a5b24e84070f2958a250df6c126ba52157e79e65f0f3083c8485ffb6d6ab6c142df77bccc0a8ce850e9331a98ac2a82629ecf341e07)
(br 92
(br 218
(pk 7 25 0xc5bc1387c96755f3d4f6add499ba124b5447199dc338981feb30fe530d5dae3530b214b73a0ee6e63ce06d2a4b31aae1e7f2924c0e279c84eecd762812cdc3eb68b01912b6f349315a81f25a61ffacb6d70ea3d0388e0998c623fe142d7cb43696a9a073144a2c1e2953159b76a45af)
(br 229
(br 53
(pk 8 26 0x185f94809d4164f49724f424642d86f9bb9cf682cebe40fbbd2d572dc72fe46bb90b0f06ef88b63665ca232ee5573a957c21b06e74fef696daede216073fcde46bb8b81bb93f9dc968d1d532919737b940ec51a8e986e42ecb96cfe5a81d4c0e2c2dc930cfa2c1e1275b506ee4be87af186fc54caf0692629a9aa2a73e34ef1ad799ec5492f8760d0e0f27c2c5b77b9416e34ea7bbb)
(br 42
(pk 8 18 0x72369038792b768d37625cf27c6e092522f12c97e8d4370603f320a9e6118aa1a2d03bf4db0b30727c1ee73985b0c038e71e8b5a3e2c2fe42c6119627cc9dc72c4635e06adbfc858dafd7cb20e7f0340e1bbfdbb0f1bd0b354b67292cc5aeddedc9c81dbb24f585b46eff4584826632eb698b51879935d6c9ea34ef898b6f567a0acc4f354a2dad33725493945242d3eeb145bbd49aa47be76caf5bd3065973fcd5bd0b6a77eecbe2264f2d3f83d039afda1d429eddb1bd8b3c2f87f5ceb2b87)
(pk 8 25 0x13d90707e178f0370a81c5124ec6af1bd2c93eecec24616f7f10b570fec5b6139e17216ff1b5f293989bc6ca6af3a5b8eaee0cabc8d3a533b2bd2d0e25c9c22f7f18945fe0c86ce54f584deb631bf28ccec3b6efd4776ec3c6b87ded3a86c2e0d15bf2bf9873e35af3793e373373badc5f216b4d437467144de4b38adfef16c85ff003c2c2607e727cd5fe772910b531b819fcb435a6f69fcbd25ab7161c9b4fe4f25679dd0390bb7d8a75872c786e16c29d9f959969271b8754d8d577c8a25b9242786c7c3c0f53cf0ea4e248f8a26f7f99be7f38e47224c58528986efe4fb1400f89ad86a858dc62cabadf4914326be6e1d72ee619ac84e62caf2d9a92cff35d6c64c507a1f7705)))
(br 240
(br 53
(pk 8 27 0x379db7b93e56b9aa4c84be463d48c90afc401eae173b8326271ab61da59a96d81a49d858f8bdabc3b1276b4c5a85354a6b6ab8bf5e3375a744f35925783eb16c73842516fe309d8ded4a42893cfe42c4b176ebda8a49946b526deb9aa352bb376260f9d60c93d30ee48d5dcc2bf90b0f03d867f358b309aa4c968d3e503f6e013e516d635125b1d26dc96291a39eaa55e805d6098d6d53959723c1f0342370e9fd1a771aeb6bdde629f4af92875318b162981c4f36d846e1dbda0735d99f4c3120e8df5d8774c548330c90ec96abb136a1d1732e3ab63be7d8bbb)
(pk 9 27 0x899a97e165a0f7c84885b531fe68ce7b5367a532f5733df2fe492881f099e6d53fcf6a7ae61358049faf0e4257cc29e6aa99339a90c6ac5022695c9dd3e5a928b315ac3f9446b4a85a99683cd56306b95354a2841bc3e0d25c2cea6aabd6caf21314fe0f2a4136b94c2a9f6baf192373bc9604c8f1bb0d0ea61dabda98bbb0be7b04dfcb50b228be0f93cedb68b5332fbb376cba11886e426a86db724a6cf061d8ce9b53fc9393e9a077c8264555c7fcf354ee322d21dfc5c10a372d3b3a0ae0c430dc5aaf42920cb503ede7f0e8667d6c10b8f3b310ee4e6b8ebf2b0a28aae4ceb7e6350eb1e02d7c373b033f9547f123fe6dc05b5969fa7fc1c6a366a984fff2e7aded09ea507a35844349985260f5f351cb78e46e35ff0ae6a1b81f6367bd526abc2c28baddccbbdab64f9ed8a315af1666e6335c6ef53506778186d6a5faf03747cc6cb9fc7f1900e0c6d7798b038eb145f2e503903b798a4fccff393c9fcc49e128ceb7d26fca2a46d3c85cd62c94a442d7cd4c1f6ded2d9aa6f14abdf44c84bcf4d4ed96c0faf40e094f439998a6a07bbe7))
(br 124
(pk 5 11 0x3795bb6bbda1514abc36caa282adf40fce867cc42b9220bbca36b5)
(br 170
(pk 6 20 0x6e5a0998c93b504edd84b5c76d49fd8424c41357b5c6ef935f39292b898767f04e2b88eef6b9dadd80e0dc3c1b8330a99c3fef2c0edb)
(br 251
(pk 9 25 0x7308ecc70a1542645e79a133fe4cf30ded576f18c981f0ed01d6df883484eeff45b3cb45b81c99cdf0b1eceedda4a9a1693288cc557f4f9338c709dc759bb90898ff24fa64f5e1df5d17ae4ac3469bceacbbda218ac967b4ae09c0f6a87c3a5b3e03b7cd4ebf310bcddb65b3323b06e75f45b759520d37adff90d57987cfa8b4fc0e27c6e4f3da0cd4e4f7bb03e21b5c0dd6c28acd5572f1031bd7f391f67abcc26acdddccdf9c870f3c92a07decec6ad504fe5626133bbad894de5b468ecb5ea8fabc85f4af8b531f3cc9843c8d3b27a875327a4f7666e7691bbb43968b4ecf3eb533a2f8bff2750ec906e971d71793eddb54dd8a3f943bc4d9bb90276ec01e49bc5b4ce5a4a250f16b545b579693e9e0f5f0975b6db92933a49d5aec339cdc0f39fc49260ebe9f23ce3ea352fe78cdd84957f9e1705)
(pk 9 25 0x42fbcb5ed091b43b6a66485955266ac25a84ee5b07d6f8ef1bd79e4fe4f03eaf5f7a8b6ef7ea1d789c47642038b4d4a9060381de635678da1a9d8333f6c8f8ed68c6bd0380b0effd0a61791c8169e2d01c1dc90ddb6fc46ddd8c5dcaf2d8b0c4cf6aaf278e9d92e33f33b96d318f6f46915859b892555e3b3b46d6173b3c77b17b7e50dd03a7cee8b1ceedfc3e540f0b04cf9f367914729d5338d50ccf94dedad73ae6eb62d0ecdfde0d8eb0c6bde45b7b20ecf33ded261f0af522df6d133387cee173d908e9996a4b6cf16d66ddb62a2d9b7ce3bd71bcc5e765b753bcef1ba288b7f4798f2fa542acdb837dd82a0d243b7f15a4e1dba9ad78c79a9d9690a4b8b6bd1612614530fc9f4bb9aa617f72551eb0d7ac3b62fd077d66279c2663ac84f22b0672f9d98bcd1f35a4e3ce7f9459ce24398fb3df942a8bb9f5bb3ac490a8b7f087ac1f2d3259bce24203933b5495b019d165b79e8a8b20fd63a42f343b7692c4c9906ecd4d26511d63b11d7d6f9aa804d663216ba7ce7aaf1fe486eb45a1f0525)))))))
(br 77
(br 218
(pk 8 23 0x27c7403a4e6293272297997c4254d793c4889a9a076bb52f5410782b2079310bb43cb7caf42c513de584c3fe415dd4c7f9598a720f8209158164b333bbfcc5f510b59203e2badb9c6b7237eb81fa665c57396baf841cfa37c9343ab8c30f85c2b9bd86750bb3cfa3ef9b5dcfea04dac99cee9f26608cddcb14d7358561573a9e86c355cfa52211cb165482c69442e7083895729f81f1cd7dd2aeee49d73e93f4d8663d49af9b8562ba4877cd855e60eaee0ad)
(br 229
(br 64
(pk 8 22 0x24fb677491764f9daae5d63cd75e177bb1bbd4b41bf38b7e4490f550b464755733d7a805333bb9cac921b8903edd84997a63ab607954ed7ca013b9bb5d47dea13b6c513dce5bf316b18b73ce731e3adb9d92cb66b1b98ad45f03c765f5bedb30ea5f27e8d93727b906dc9bd314c1e764b37b30ef3c01ccbafad83ba60fd70d79ef577d5c25ad86525e7a1bace294ab0ce5dc77b962a5)
(br 42
(br 104
(pk 7 18 0xd48c246917b7f392a4b762d2072ec3c1945319c4afcf0ba9bbcacc3eb2bf5cef424f07bfcd677eec72bb2466d4fca1b31abc96ba0d6785c74df3e16f7b766b67a487c9f98c0e7611dae0f6d928643b25dccf6d903b3c54cfa111366e215b69454b55b33cef42770f4a4ed4b9e933d62f55609ae93c9492e2c5)
(pk 9 27 0xef0a29293be4d53793c5be60789722d31b5c973e77d5c124f3367b14eb33d2af8b4f34bff352ee37ad84bde19626f54f97dfe72f96167bcc5b5a771d09a63b9ed7262826db5d11324f997d9f04a65b2d13d8c472eafb3ebc1ed79231a555c82de31bb89ffe6649153fc971e24e967e4ffd45bce00f5e75ad93fcf3cdac2262bb9fb1ebe4fe7ceb49393191e848231e79c90a6b79abd24841e67c0e07ca8929bbd1afa53eff3b90c3e33fad84561dc7c2b5b04f38ded61d948b6844a82c667d7bfcc56a098b09ec5578c50fdd8bae4de1753459dcb61d7b464e53f634c46f4b12a7e48957c3bbb618bade5b3beb8de723b6ecb6e352ee8b2189f9d97c9b8542fb7f3b76576d7458cf3add92da9255b6193f624fc5c3e189c9dc3e5b0f52a4b3942e1b65c2719f3f7a826950a8bfccbadbb11349af39cf6a16a3cc49e61e4ce9f43a2d039db5275795d88993c96083))
(br 53
(pk 8 22 0x618523280932cf06eaf1d87c8316315dc07acde08a5de962ad673092f2e77fe21a819c16761e90a6284aebf5f2156af72390f4ee8b0f15e96b60ca7a10112f76853b9984a2ce442e1085554f4b6a6873a1df0c5c55d2c1ee18d8825bce27ceb0ad85c16b0d56dc8bc3224c343a5033b0be50e991070c070376861f66e6180e760cf7876522512a5b141179d8d9bb4598c52678abd84ee1e2519adfd0a4ef3b579dd168b1a3d4fd83bf425ae55473c2adcf1144cfabbf17c8e8e46c723bfca7981c581f1546475aeab85d1a1563bd0c19ff22c76964580530125bfc9faf5b0186e62a4a2e076f)
(pk 9 26 0x4f24d3330346e67a5d6319a9b53b13c87fc939253f767716fa53ba3e9f5784f8fc932f84a6d4af27831c94c6496ab9dd5e7ca0603897f493b1927ff82252bd3d039430d9986da624939de4f1b9a9fa8436b3bcdea718b1ddea534ab4097eb6c2aff40ef58277cf03f7419da8b0ad67ace38e3ccc8fbb86e3a1141c5b6c0fd331e2a0daa65b403eec565f2998f0f8eb522c511597dfaa66b270c603b6d78954befd0980153f1442b621f21484f9774ab66d84f067546bbcbe4b1f6792c07fe66ab855ae06781c07bb0dc2db164977090f3e4aaf51d876eb66e550de98e8566b7a9526f5b5798a1d060dc13c20dcee1e3beec06ddb6ca977b37251586e6b424fdf885c1e6f1d412d90ac2abae94f5d6b3ccf7591e157ae3e31ad3adaa6b1aa84a7ae5be54eec1b1da9b5c3b04b6c294355d83ed8630f9bc36cbabcd0d69436ed7cc52da11f2da761ba1c9bbe4e7a426a4fff0186e7fa181c54be41ba9e177bcdeacf314d62c4dc8091bf22dc59430b86c8b2d6f40e24c26f1affa2c07bb55cc51bce9dc4baf29e7))))
(br 240
(br 53
(pk 9 28 0x7f0cc3d48859f96c5759c5bcb86d6b6e553544a4c3a61db95f8a5974646024048507e10333aae4042af13438117a1da93aa0232e4fcaab8d81561b501429d12c5c62a1d8987a750a6bd670b9ca7a1d90419c25559d3f4aab84a774c07dab6f3d1625af986fd25a140e7e555c48850ec35e12e0bc801c372bf1ef50bc1061ca5299d9cadd97cfaf51137c9d75e578320c918de41b8ba0a0ccfd67d48db82610942bf1415675a393c8d935b4e85e7cbe717a87a664aacf7b4ea7ca0ce40f577ebf28029d5752be4f25d57b535c374c83766ed7264952d6c4adb319dcbb1677eedeacf36e4a071f5688af206c3edd8869faf974185b42d789eb90e890f01fde1d770644b765b62c689e8578d0ef13616b9f88d0f9d98ec67fa9383ce781c793014b32e3bc21f03c3b1b837e755c3bfca81d2652032784b0e2c0bdd628fa874959d8f49d04c5798ae173c9d33c8dba0cb530143a6b685597d9b7265a26457f98a66516b66862ae48380a678b544c05f949e916bcc200a3501d752b3cf893c6d1293cec1bad2bc1b070d82ac4a2df8986c04fd1e832f94c3f228b96f)
(br 64
(pk 8 25 0x3ad6cfb58cf599cf54cf2be03d6b9c262916e0e4785feb23f5133e0116dc42adb0136dbfc3d3d8f31b7616c4b513e4e03d867ceef96ec9faf319a96cb49fcf24d5c939b814cf9ab0aabb9f09683c605cf3b1b81237628af402b49e9566eb3badb6f36ed8391e8fb1e9398bea391bf08ec9e1da6e1c9dfd0ef1303d981e962fd5dae1de79433b9ce4dd249ecf628d6986bd66f7e98d00854fa6157ce7a25ebada5)
(br 75
(pk 9 30 0x3299e9c7ce7a7d20bb98ca935cbf9e5d79ace429bfd44070c37c7d1e944af267a157a2dfe53dd8aa9e9312c418b07955267e5af12d30d1be1d1ac30c8755ecb91e750d8361ee4d7354b65f359fe2a1757a7d046f258e85cc55e450f13cf372b9436ec4304b185b313bb76d4b3d37abd5704e16d54936ec2f23cb504c3e0cb385cfa196198cd46ade527a8ed846b357a848a2e4c67945bfcee0f33095ac555e42dda4fbc67a562893ba4ce8b49cd6552782ec1e7952ddbbcfaa70386be7a7c52f549cee81c1e4f2a9140b3ca2dffa190b7693576d443cf3c81ca271f2df6d9ad8c9605807279339e7ea09c131e536e7a98d84e49e4ce93a07804520dbb3e9b74cbeef316f133db647d2adf20131a136d5d8e4ee7d5d55ece07c28d33933123990f95d9bd2677395f1ce18d74303900bac26b43a3b278de520f6796bfdd64f87c075e01aa51e6deec4a83f25381cc500b27bac1fb6ffef051ff290767954b48b4fc98135764a857893e7fb5a4d4f510bb7fa98a9fe722a62d75bb6a37)
(pk 9 26 0x1acd499dcc98c4f798357c1a64f57937331b4c642ddbfced0385b4764f256d9abbcd60ac11b84a6d2a97cc625a61310877c78552826cf44ffd36c0ccc855ec3ea278964e2676d9371b90acf249f27909aadf7997d1fd4412f9c17fa2c93d3127bc6e630ed9c4faf24ebe45b5bc44101c849ee20ea949e36c10db4d03a2dbb21120dc963a23d9bfcccabcef9e0bb0641cf256ed03bd5e42bb0d687987c8531468eca9015f2fcaaf0dcb4960f24217389ac37065a1f04c760cef957c0e0b6be56118f6641342037962616d804773e1f2ad61a6212a4d7765d06e1fcdc1ba075784a9c9c2d426a0384dc1877cd3e7963fd4af5f0cbe7988e8ec03bf5a1b370fa9a55b15263d053f6d9c8321c6d35a7e9404c3e8b0a895cf9837ef06e09f32253b7a9e6933b819c6eb406394a8bb38098dd8f03af1522ed9777eeccf732be1b4c3e65d6db3a4c26485a241321630f))))
(br 86
(br 262
(pk 8 24 0xef1ba9904de17ba2dc38df86618e90aab8634d2cea5b3b0d4ec83754318ca87789897fe2d498a29520c592bfc3c9f8b691e712f8adea664d52413b0f762d8eac575dd9e22be906cc4966799e1b790a37a7ea6ef15e5c92eeb53e014e93011bdaa379e51aeec8b1ba9a0bd49642842940cc62b350dd88b40e075b4a9bb5d67954cc9eff12bca1c0d84248a8b0f06425eea14e9752aa6624aa538b7621351b82b9e494fd05f539cc7a10ac0e7673b52cf4787c6a4e9887a0ca5c3b0dba98bf0c4dc6d0dbf4c45a3a4f2030e8b3e57c8765476de0c9bd74d57e53ab2f0462eee424ad2b30c1484474fdbb31a5516cf353c8d4199f8f013aeb9ce59f03026a9416788fa65a4983e48ac66d423b5c764b3163d4c5675415e25bde37af)
(br 251
(pk 9 26 0x1ab16dd9c9d3536f9a91b1e42436f95f2cbc69052c4bba4287a65d046406a34e9760b2e4287a4f40ecca54138733f3b394eac30ba940c37724acf87789a0bf55740ed72596dbc067392dae2b93fcbbf4ffc20dd8b7b7607af8e503c90321e7412d46f450b86b66c2fd4998dfe42380c7c422a630603dd895a80de4e70780727bf607108dc74ecf3394be922b9aa47e6e1d98dae1d06bac36a262701218267e9591f00e62c36a27c0e9f0de08bb1a171d9eac49f4b66e5be429d4774b66e25e5d9efd4a1aa624b73855b3d3139f00ede1590eec4fcb68dc061515a9c0e65d7d6c3e216d8e41f03eb63a9d96d084eea5240fba40dc3ef9823f5a1f992c0fb18e8c7a961a5425f9909d5863cb9ba7d0392e931f16dfe723b73b0d7c0f395331bfc136e1f50f9c99c9303bf4ad685a09c57d48c5fe3aa92e9d82b9e11e0dc8f24fad8249c5a564bc916ceda797ca4e1305124eeec1dad07af8792127a673e67a82b5af)
(pk 8 25 0x781f2682b1e6304f74e76112d68acbe931f27924b698b76c194a0640d8b0c2e9fa55dc42065f40ec792854c67fd3615b23e4a5b9e0cc3c943e1da7715be5243e4a84c6c24fab82860d3ef516e070fb136d98c01a5ace2b8f98caef90969586ee5f4927b0bc81fdd8d525d844397086eb09691a97bd6714fbd88b6ee2d1716c135b3c6e1459e535483cd61716f7642a54496ccdcf8f00e54a48ec0d852a401358b6e09d2721778b7bb7f813a08ccee98c6376a65cf3624b0d83d674ac580fb436228b76fcab3b37618deea0c8d8ab2a3432d3bcf29990d8cae83e7665c77fa417703d2ee4cb8b62e018bb2ecf3bc7cff82a62b01c59169e26f24cc5b120ee55c806cc96f929bbb11696d7c8b3c81a9b50246e8b45af)))
(br 166
(pk 7 20 0x157986e0376bde56a01c133072b0d7432283cf2cf8fbd4d0c634c05f30c9f127a0279d5c2efca7986e9607c07de57a8300e7da9af12f79dec519b6c73d06ff3084cf8ad19bbf2a59bc7e21f0d2df7207f2ebe18d7e1a07)
(br 251
(pk 8 26 0x352957d24254c3e7f929d874a40bbbd78eed69303e226fa16c925159adbc2b628934d776d162bd864a7cd679dd924bfe6129583cfacb92e3a775795ebe5ae4c663c665b4ad4665f1987bfc37cf2496daa176c3f50fa073abfd74ec0fe5c2e4b9ac19ae3a8b07c3d67cf8765100f9d83f31b60daa1d6a3eb3d2916ee27de61f0ef1a0c768753091080e25a51171a87db27da89ea1ca2b67ffc82e169d0663415039a825f6bc4b2361c6bdbe602ab9db7625abc5c3bc31375786b091ecbbf2af95e09d865f0f4367717c07722eb541ded82e72be5a7ccd6d578e4a7431e53cd1f49eb80d4bff0a9d0c72befa67c0ede12eb8d776c5e7)
(pk 8 24 0x133eb88e633a5ed23c2393faed6d449f678954c6e2a0a80e6dfa8ff1581cf92b103bd4f23a4f6d8ee975d086b2384e391df5d8a25f302b8f3190d783a5ac8ed433c6f03a0a2b00ef3356a894cc331d258ec37d0df2c30527ddcfca2516933c915fe0a9550799a1c8aed458d7fe2b3cadf7aa140e7af9a9f78549ad08ac1be7b0c4b0bbba0753278073c83757837a8d58bbb0338de5b9f04d5e0dc194c1ff69aa35c0e61d45e62b5a1f4ee259bc3e17133d782a0c602e584a68f16da8779fa1b2ec35f)))))))
(br 158
(pk 8 19 0x3e7721e12872a9e54c9e2b01bc9f9037f0182c079e0dc279d879fc27e1ecdfad51723c9c81a9bbebc06679715e7787d60e8ec3d7ceb3fabda82b0f0ee49abdab63d8d6bdeadb0793c767583679fb249e9570a04b5002f79b67484eef919bf9270f1a891b9a98fbd41b9ddae3b248d032a48d926a9fc3d7c8a4e57b587570f31a3b5b56d0fe19eb6a4cdce57b5272aaec331b5c74aa6687422b27816cf532db6d)
(br 104
(pk 9 25 0x32e323b499f51677316a893d0683caacef65dae32f2b5e7c948ef0c0ffca7d49c9c85076e7c2b5449e83c1b1a5b0ece81ec30edf4c68baa8904935f4c25955518d3eeb07a0fa7d9e7c400aedf91daef86a6061df8785337e553af08bd44c4a1e30fae487d0f3a49c4adb56d55215ec7583dfe5130008e8edf94809ed0bc56490795d90a011002fed4eb5136a881929f2568ce07c992755193832c36027c4056a893d14abd1a66777e51d70288522f0671d84327aa8bb4ff1d6843c54f9126dd32ab909383cbde54b45ede952dc38b32e762b1da947485068496d26550d554763a2b216d999c41b9e6164845e9387d5c6a1a9aa73deed04d009d6cdb8339d9b74c876941e2bf36f24af67aa8ed31e0f72a6556d95f2723cb699e1db916d15b56dcd504d2707126760f7388020cfacf354aa844a3b475033eb93b57877572bddcaa520b)
(pk 8 27 0x492d678ace5fc8261bf98ccccb83499dffe1fdce95c847e4e3692944d1a777f31ca98513f8694073e56c632e833b0aff47f117ad2553c30176b9d5e776d85424b66349a11ed1f3f8dafd4110b5a524a793f66e4be3f63e9549830540ffc27eed76d15b5135a098abce549bfd68933a0feb83b528481b96bc68af01bd92a49d93eae12bde5c23ddef6f27eb182a92ee1e2d6147ff97eb5d04b62d3b4eaae63871892a0c9e712d21397cc588f2dd3eb0e443e6db77f91e1500e92771c8945f580f0c06a262b43916b4be79252aa9b3df3ea1c9e6217fbb443246d3b1cbb976bc93043b6a0cd303d1e1c9dd29da931b54c268beb3ad98a59e0b))))))))
(br 165
(br 105
(br 103
(br 197
(pk 7 21 0x3dccd9b8187baae760e6afe435aa2117cd99f4ced3aaaa7bb76615bb6a8b3536532ea694755bca9549379db8516c445efd678196997ab81387836ea06d781ef92b6e0cf55e66f4d81bbca76fb8638515abd4d940dd5f5441955eb)
(br 212
(pk 7 26 0x18a0a3e5b862785ed504c67d1b4aa3a99a57a909680747cbe1acead6c9446ab34c1e11efd2541969f5987ba9113bda7e85e2a29504e4b98be207c58ddb2b14c2a6aada9f93099e181e611d5ab3fad1f3eb072f96a9b45e41b26a7e4c2b146433ea90aab87a7c4d52a8b156531b)
(pk 9 28 0x9beb7bfabdfbe15359c43c555bccb494f7064787b9d851ab739bfdc9ecf2af555e50a233cdb86fc2ac8cb293e4fea48f2cbdd6725d83a1467618d6959e633dfcceb7b83c2593bc210f5d1581e1f725f763b5abf93dcbe06d798142ac94b5059e5922fa63bebe24f2f29d57687aa63355154072799497eb12acca27e582c40f6ec94c58a3bef9954d882be41fd66b3ac19d7839f95bb288071f957e8516eec8eda590f149f4977b586f96efbe5e34f093659eaa33a9b0747c2a47fac3d3aaed007c29f42acc5f3ea1b13c60f27c249c558a4ef62fd0d8015da00ef9f51486dbcb3bebcfde481ed90373831d966dd5e51b5ce1e857ac0dbc9ec30db76658b01feb5e230a6edb33a09ad4f0ac9f29199c4ac0ad179542acc5f262b569e20a2c3d66b6ac2aef80e18920edda6dab2aacd794af29f29da01d789acc525144e22b67a3e152aacb570025d7eaab38bbe3af094362f533ea6cbec6150f16152f2b56dd854585f908bd5e56afdc0009541cab5185254bc71eaba4f85a841cf976d3592e4ca0bcc95595f356b40152a7cd9927b8a80f9577d24186c07a4e135dd965e69f6ec2b162f93262ca37b15f1)))
(br 124
(pk 8 27 0xc72b0dcaa42b20981bdfaa1b018da9e241c939510ca08bb4d8740d057497316a43d3d8bb278650a0144a25714ddceab80ce88a39e42556399514ed01c58b259ba716da7d0a276ec0c8a26d44f9e06617a277b77ea44f8e678f110be54aaca590f2c8641b9c89c9fef73c5815dbf643767a08788dac2bd42673dee717ae8995b70506e65180c2dda217642a7161456cf50777ccaf50dd04b3bb155059f3e117832280acc0cdc6168f96455bd2aaddf7a9ad373515b13108f155cf53690b1927d3c8293f761541ecc4839ec517b5ea2ed85215da4ae389b8da8f9da194a1bc9)
(br 166
(pk 8 26 0x577f54749b83cf9b2378f485be41a0faf61a27312cc993cf9191371bb9c0c9521e260201dbc6d06d549d4e26b7798c71f96afd06e9bbf28339bb1c368edabbd41e4dd0a3b7af0894facbb0dce01cd6b21ba276383c01d54321b70b333cde96659924f1d5f16598073f4052143c589be568d4cc6a930b1ad931831f30b61a642d9ea7163bd52f96399a4c1e1760c1b9540c958e368a890b24015f2b4635f1be2c01e9bd99e4ab276bf2b1cf61b8cdca2c3468659a4d1461216b7d99b693c03bbe6d19a28854ddfaf526fe4be0fd1)
(br 212
(pk 1 0 0x33)
(br 180
(pk 8 27 0x7b8dd8198dd69f5995155bddf25f237c9d973e9529f67ac80a75d7943ddd42e13bfab0c21fbbaac93d3127eb3da288ba249c9baf8a89879c623af54caefbadf2dd8a8aaed46f8b2483cca75bb5dbaaa2a61e20b305954ddf4a637778377e535e701bbe36e755808e0563d98b1d5950ddec8b4fc1f3d86ef68a8b0dd517f9eae65f766ecabe869719e07d99589cc29544e553473c7d85b7646a5dde77f2e6d66054b6d932a33b265319a1f5b5611d2af78d44e26f4c9536807f59afbf16ef689767c0631fdcaad13b6cc9c07ce31ec43c5a8caf773a35757c8d0344ede555c85f6e971ac8d0f688ae8b2cf780f9d973be4e6a36a7ecf44e19f7e99ce99dd8b2bbdf49dce6a0f8dc35eb6edde553ac6e5a3577cf81ebe67e8d561be165f06bbc57f69d)
(pk 8 31 0x30964f628b0a59c20db83c7dd25ab06e9bbadbb199443c01b318478a1725be4c92248f10f939ee4dd853c610ff901836fee2d554927a4f579530bb40c8326e7b2fb561ea1442f3875654cd0bd6b6ac9b6b9dd676f7d808cc6b26e16652d55739ec371459b3ccf497a574663c455a55952de330d1be4c0df724ea89250a3dd89acb44d743c5bd2a0ca15bd2656ecd6711bca24acf6acaa5f938abf202819b23b70aebe4c2a9739b41b466be4af96fd11ef84144dbce75c9078e39ee89fe49bd1002c93a87892b1cca59cf1512ac9ce706d54cb2f72a5f265313c28a42c0dbb738cc0c9ee779b766f280e28a99d04e9f7cc58510050430f2524aa5be555703fe44beec1e26d49d4004853de2c015a90beb5912ad5f28b2862147a4d1dddd377ce7cb1d15abfd))))))
(br 80
(br 118
(pk 9 35 0x135fc1436c1da8833b199cfd9b413171cbe2883c04c0f08ee4ae115d6741c7b2798a965377f968db55e75b28f86586ba8d63b0a156f970120b8f77da88ae6126ec377d855d07a17b4c53ebce5436153bcfa19413aa3583875c35e1bea82ac415557fefe7eabc571adec74ea82629bcee4dc5131252d769854cd6061b0a989f15fbf56f9fb1f1b5ab2aa1620e157bcc815559d41e67af76a2150de397c067086c977fff30adeb093adf26ef900e1e61944aa4203f776454b281f7b4ea4b9bc6dfceb4a5a41616c295893acef325c56f92d1458f213283f0ed81e55c1ef938bfd270db8aeb39542af326f843b425f831581eca2896a08ab0b3164d89876769fcb41e65253134aa112f64cf49bf68feeb2b307d0cc1c5644f8981b433bb52a6ff31355e33e11958398aebdb3120a55df12bdac2a6c761819edd557a54fe577595dbcc769374dbab6c9542d8a2a20b757eea994c5638d8fe1dfd036386cc5ddb3)
(br 112
(pk 8 24 0x4d82a1e7768a4e82baa2a5fe3abaaba156c5e21aae2b967420ad78ea4714c97be7ff94c757f32333ca0787face67be1bd8e63fad7485279d9164f6387aae42dac63c9dcf5e03e6f446f60fdf19b9c2aff31a2768988183c9ebe07bbe54a4e4aabb0775516ebc4df3a188557878cced8f64c66b2d27995a229c9d281e42939d66c49fac181e06afa0eea80b63d7df22fabcebb3df95108c4e7e829521b0abe4c6c1dbd36442138eaaf3195f0b5f13676b0d9de573821b432d0ad797c8f59faefcb26103489c1609c8f01c94956231af2b0dd53bcdf1a77a83b3d1679dd3de14151f3c710830ea0fb43679db66bc37d6596b1afe5a2657f10b4a0f628f6b23b0cb5d86cb386f6aae09c99da266b5fb1788e5f036e8d0ecb600244cbac304eef908a57e46d7a270624f758bbb)
(pk 9 28 0x8b1dbfddf18bd7d3c15b2b9ceecf42cdb5074ac512fd6f90166789bf5c5b44f6877e2015fe190dbe463d50e9d9db6407fa09bc1541dce09ccacfa784af75d5c8b758a236b132515b9df25f1d60ddf4f7fb795eaa20d37eb135a0f3f189ddf8b3b9bd0579afc9e7d0cbbc6d0174d8e0f2abe5839179e5a82ff2515bf9d645edbfc512cbf995e6c1dbb75432ef25427781452f7cabbe0d885fc3fcaeac1330ff87f28b0715d32ab1ec851f3097b2eaa8390831656ed97465db315f0199ba0bdf4fb6c84a265568b3c3c9f9648997c567d17fbcea95c5f5a15af1757c2aa6cbfeac3968df9e4157d9bd91bc273be572cbb45f63d94af423ccec84bfb20c612fd290c3a7e76857bccf2ddb1da651542b643e1607952e6e09a7ccdc1857b2af10c57047fb0a54110da8abc1e6563905fc4b3e098acdb425bce2fd2ace2b0b4ecd615858135f9fd4fcc5bb65faa92e0677d797f9e2befd7c1e158163b4defe87399cf2a836150f1db4193f858ba9f77d78bb697d8495670adf88d2b55e099f8f64b20541e5759068763a1eb20868dfc2cffdec506d3a3b439fc360d8a464197b217e190bd5fed2cd33297cebc7833138aca7de4692ec5ddb3)))
(br 100
(br 171
(pk 6 21 0xdeeb06eebbf73bbffe1b73daae46b5b561e932b30781f167efc837c73bf3719a291b4c8d754def77f)
(br 50
(pk 8 24 0x1845f7fabddf35485fd3eb2cdd0451157ebc2acabc2ad0b3af1ee994ebdb2be6cc485b09aaafc77fc28770b679bdb675a52cc1409b54b2bf57929abbd3748d62259b9517d67be798ad84ebdb8235495846e05b413227d6f7216147f4adb77cbff33567ecc0ad84865452624a85fbfc98484577cb6d650b7b46a985fece824b9f23792337bbe62cc7337c28a5be3fdbd5e9f62f66e6a8bf04b24acf42d84d582b320a28d5778dcfdf9255fcafa7a261185c285877a2f0eee98fc5e50d9985dcdb75cfdf268c12aa2f13)
(pk 9 28 0x1fc9ed15be7b00e77f70fa2bb44c0c262b13f2bde77e6eb2cc7581b31feca2ebccdd145927a172acf2aa83915a2d13215be8043735a3fdf0337f898f34fbfb54667333e7bac9de28764c616d1335654f74a4aac833529e3afce2c4f451a2fefc4c7779818791d2afac8bfed3b841c956da6b2cb54bb16599f12ade0cba1f0ecde9b61923acef0c8a0c99bcf130ff2a4ff53138c4dbc32c30ee7e8b22948cd2e31795a4817c8fd6de42922907ded2b95d9eec64525ebeae3fa542bd7d32e9aa0fc1255ee33af379ff4475bba4a2ceaef0ded5064fb58dc7b45bf5867531e3b61598cd7c370ee1642d8b454f3776d1dcc29b0dbaab176db70f100ed179dad598825ffeb6afddfc9bb3c1ba28fffa28b44fd493bc2c6dc93f97da25522e39efce0c5fd36bf4cc2d182229accafd55d0b689dbbfe6e538bf9)))
(br 90
(br 124
(pk 8 31 0x216135d0a3df2a81d92ca7b8148f61519d8e1b7f99541c13b319818cf1c3b6cacd96588db5de2a639369ebaffd0caf651994436d5c973900ed895859ad8ebf1467c1944385bfd8f65cedbc1cc677afd9e14d903507415ce036549dfe5dc71b8d0d83c2c5206776ad050182d857fb6c13b9cc665f731d280ae3816cd00bbc95ce637e995ee8b6a0c9169b652565c0dee4b9ab437f01b9fd13cfacf7928576860f371d5b26da82b9c1393fde4afd45)
(br 103
(br 118
(pk 7 21 0xc8af7daeecc31f253e2d0d7e1b04beecef849e1bba1bc059b2ff564da64f955581bdd997e4ba07d866ab4346aceaac37d6099f31f215ab2be6cefee6a576c9f2ddbfdfad5bbe9b5fac933839d6ef0d83ed0ca239930d54555c7c015dccc01ffcef87adf0c0bd666776ad37ee617cd9951ed2ac1d7ed58978facb1)
(br 123
(pk 7 26 0x3dc076acf7e9c5ed618c41677c69d6ee1b3bdbda91983fcc6bdf1ae6e35804772881f7e758376689e7c0f03fdccf4b6dd851f67a0b6449caac5587d6af281e36efa0160e8ce28b370dd8dab01adb7c2d58a8e397e75fbb2845e85e615dafd3598fe6db744eb212ec64e9b6ac19e6dd8370699)
(pk 9 22 0x2c8783e6c0392d5c36eaf2b0703c6e3b5dc15c29852aa54ee288570b3cc2ff974c6339857f8e0d6376a97eefdd816f360eb7c03ac929852a8da4dc56f32535a839c56ff5cfc6f1b1d7c05366175159376d57b436e20ab3f586d9eb374dda956938f61e77678f6c6099f1358dceb2eeecbb973581b36067d57bda6abceab0379542941d360b3bc7b06b24786cd6299f9640fa37bc0c6d329d6f6293adad881515a7eaf59eb3ac6f83fb955baa9fbcc1303c16066265258f9368d2531556067781637d11a336eab9dfacf359ddfe09bccc1d940c94c519f5620aed30833b987fd1f15b3ce25fe3984d67163f326187151201ef9fe144ff1bf7e89aca97cb1ded46c6735b779e8a886583bbee6767afc54d1b7c8ce47b990dd55818f2bf4e27763f582f29857b5f8a2cc0dfbcaf10cba57a37bda88da2b66436e67354ef9f9f2ef3d86f2fd6296afdcd1613d9aa27b5719dd149852e63baa47a271ec6ef9191d5ef27a2944e6abdad1f72eaae360c8eb19e021b3bddb5)))
(br 173
(pk 8 23 0x216f713d3c0d67082c07a265fbe77be9deed283fb515ab1bbf702e6c64abfeabd7426d3fde5465ddf855ef6bd8fd451b13727afd83a164a28f3827fbc2f1be6ca938b3746b795d675fe0ec977b3768a6d9e0586f8e6173a0aeb1ee48050dbf59ed4030cf587b19dd9a994dbf339efcfa799af79bb66fa25be958e3bc65866f0d9ed3ecddfa710e9bc3722b6c18940721fbec77684bef053779e20ac1f1e453ac3d9e3b77957e150dd931cc4d5740dbb92019be7e65250786e42dbb27fd7ee5fe0e0ac91beae6a8c69bbcf63cdb3)
(br 212
(pk 3 3 0x47dbb068b)
(br 180
(pk 8 25 0xf749dd6ffb2de94391e8cec1d8533ca2e703fbef91e50ee3745328451ba550eaa1146eebc71a94fc97b20c4fc18dafd43be49e5560e28a559ebf77c5709c414ef8e66bafd00a2b8edfbc02c2c6695b277c19851649ded495215f2877b97ed74446acb30349d8e92fd61054057c9770cc3ab91a794673f352921f1efda11a76aef91e54fd8f163d83e8a3345aaef6be43d44ec322a352fbb)
(pk 9 27 0x1d1795dee73b8b6e0d7e9ef360151aeb36d0051db4ee06db0f11b7dcddc966337b24e77c724a5c66aa3e5ed3ebbe4e548caee1e2ddbf514030146c77036142e1c3f4e90be273efbb9c51329b69c58ef38b13f0b2280ddfc2c6d75b31ce3722e39eff259e49efa27ba486d3f31a0145b6cf659c1c138ae49ef4fb449f4579bac861953701c2c4dd76c9520aca8a886dc3c49b368339536a7925ef90724e3b4445877c8f3d54fbbe452b7c2ad13b2805b66b739b6878aab5d38b1cca0de7e2c3c9f81a486d277ca3e9b2fd67dffc660dd8ecfe70333e7d25a8b384b206cd74c53f3f73cd467ce5fc392529de6ba27caa944c286e3349e38a4ed19e866330f58b2ce16368d67cbf8721f9c7bf90caccdb5b6f907bae2c06b28a45965248583665480da80714428ffbe7131953e9e036d8d56ba3df6f))))))
(br 121
(pk 6 18 0x37b237079b69dc166319f5928cd3cc83895df1cb2eb01cbfc28a2f920b4c4dcf94f15b136eccd67aa2cb3921bec9dff4873792e1)
(br 111
(pk 9 24 0x1a90335b9d4d8eff18b2a4f195d60f7f6177cb2521efe96ad55d786b5e62b6da94deec06db35591b8de37caafc85f39fc858782bb780e42fcc29c325627255d5759daf642dd5c4c09f764ab09ab567baf17942b8419cdda65e63df3bad5597c0ab549df924ac7f63b5813ba75eacdded9753c1b81764db0f33c0d64b30ec73fcd8db0a8370aa1daade239dc1ba5dbb5944e523f8976518b8e4f1ad97e2439fced25d066cdde10b69acb2d7371bc1fc4c0f8dc7f3286e629907c33ab5e07c4e03059271ca41d9b37a4d84b2372fa65db4badb1fecb08c7656272465dd964db62c2cb21987c1eae46936c507c0719cb383b3dfe3aa4f75607dd6791bd6fedb0c5ef32b5113e86bac33d9debc7f1ff1f08ef26737838bc030c58281d985b3c6adbe73d99eb20b2c80e0dcb20db661ff00e27f39aba918a596a1555db676b3dcf8e0ac6b1b81b3dfed5fc1b818fe058d78e2a5fb8b56cf77d55826dbeb13e2acf2c830f31c9fe73f)
(pk 9 30 0x2bdb65e266ea6ab803fc92f8e2b73b3d0e6f2fc7beb7f8acde82af0c98f58ad1ac254bfec964560b30e14c5eab8af1c2f9acf77e57bb69c47959ec22b153adb6e6b49ce263ff8ad4ab33d4fb56058f2b9d9fdf7f12b4c5276a1cc4def985b51df5202d85ce1afadfc9418aff94f0abdfb3c0c655ec2fd1d2055564cb6d268593dded4eecbf307b2ab98cc4cde0b6d9ec518afd7c9fd95898c1cc73bb3d89d5da97ed63ff5b1e7fa56d9946b649ba4df24f1b83c820ac85e1c83c1589b761e23680c42b15fa6f1b4029edda27c52938071769e2b3537787be55cb3907288b3d56d86e9b86d63836a79371bb773635837aba5254c390765000f274ddbb4f35805328783701df83cd4cbd627acfc8ddb28ac6b7e6eced1b9893cbf0a8791f4a61105c22b77c6e4ab7dfe0f3ca415bb4dd91bcd7e43b5a826ffeb7f137a724579136150bd576786e4a937598b6cdec236ddfed5b0a1d839de377c98776059841b3c6bb220b652b57f626d483c9f3f)))))))
(br 170
(br 105
(br 124
(pk 8 23 0x4d655792fbb04d2a729bc89dad051b465019cbee157c8c9d465c79fae22b2df4237647b516dc434dbd42a8b35f786e4d6391f15dd0dcc6652a8f28a3336884ca794d199453731fe47ee399adf6a1760cef0ec5a2762f0cbe5da3307bf98e6af9394ea0981b2ad8bdbca1b19e6de6ec81bcd2f49fb8e457b855ea653890b35164bb3a4fddaab23d41f4444eef4d3188f167f0ccf84afed92c9d3fa52c966e8ac3c4dd9b58503dda7efca0724c85c443ea6ed3c94b23712bfc9)
(pk 9 26 0x67b25dab2db25ce90cfdc8ed72d031bd13bf14153f043d4d97d2428de36330637d07103d90daab9b0f0a91f649681b7a0b1f1ee1ec64a81b139321bdd882d931819da8a7b87541f7c3777be5bd362cc21560ca2c8092e8544eb2660d11caa4f499e5165989fbe95125abeb5c89f520319688ab8495dedf748b2a91535de1ba7dbb2509c6f01c5b762ab5e71f403b3bbe9f25c76b1903ad2072b613c8de1bc36e9f42e7698736f361460a15fb937f29b64b3163f5d589cea8b913be82e1385437bb377ce037bb527d1f4a14436d25ddf65cc8deb5ae4f959c60701eed164f01fbb9c9595fc7135327a6e0500a42b1cf2f9b2a0e2b92b36068f99e200aed31a9b5c9e8b40e30c2b8576f932a35b79f9cac0103e1a8d04e7d2473bfae4900159f7d2b651a0d17248de0db2d7d524984574d7e9ca4bb0c67053790af3d265f25b64ef90c5d5c7cd92c9bc0caa9a4f2cb2c0e8b1bf5c93d37f0c7bade9b0f1762725f76377d5e7af))
(br 90
(br 158
(pk 8 22 0x25c267ab13b1c9e2b9aa69335e89c0d2cd53944bef3f40ce9039161c332d4d79ca0f9aa2b8e95e9777bb80c64af6181f3874fa61b5da1d2a3acccc9ca5d1927aef754d67e170746eef1b0979fbbc4b19065a27950e774a890712ddfdb99927ed50cfaa2f297513b0c5d8b87695f36ccee04e5409879aa39c18c913a641987ab81ef9066077ba2d3cc23589d5eef1527e19031b7f3f493a144add872ae1a5be321d549745d867d2070989ee203257c35d689999064c8329555c1a4ca7eb206e53be272340dba36af3b)
(br 113
(pk 9 28 0x25dbc18de458302df28ce0f438fd0609ca1bb45b377e9a3aa74973784b830b9be2c7551fbf0d1bd869e068c91ec51af17ee3b3f90b21605bb5ab5536d2fcd71d2583e70d49f95983d736d25c85c5a6b9d5ec78c5369fc76572fce77baff5cabfe35157eb96c5a2715c767f07b565525c7cbfe0c2a36864066ab11581f8f9d2479c594748eefed49faae8b0683eba55739a9a9ff31cece677f0d73e9f8dc6651e717aacef7ef1dede402fe0f6a55e4bace4f7b86efa35205ddfd5d0a55dbcba1a6a653e588ed153fbb89fee3ffd2388e3fe4783e21989ad070ebe8ed55169fc0c36664f06cdc90ece2c79aabc2a62bdd8c5dff35c1a6ca18e9fec7a22a9fefe9f86e3a5d01ec7037e9987a6e9d57f641eaeaf2ef3380d036885cbb42988de63672bd431bd3f0b9d0ec5af487eb69982e9e1bbb5723e6f3a3303621bc1c581e7fd5bb47621f7a4fa5ad20eb3875fa25ace5dbfca189ea15d502daa3a903c342eccc36fe25dae5a7283e92ef3a5676b06f2ecc59bfc0b0de261bcdd9)
(br 104
(pk 8 30 0x116c98a315bc1af9286c5e3167ce93c8c53a427d501c2f1143cfa5a9a2fc1bfabe2c94d71dd16ed319f445b29ac49a3286dc0fada770692e793f988362f59e2f5c9493ff319f79c9f01b3e9f9d21b73e28a804ead93f9948fef03c4f836f1dbbcff842ca2c268a5a4a62a0177c147019f4d27ed67f23cd561a0e2e98a33af1db257ba5fec20f5073fb9d9b75564781fb83a4b25c1ac5eff3593dd732968050198a9fabd742e4bcf9293efa21736c98e6cd7579fd67442ec3fd161fa90056fd739415ef115f4b3a5354c7b61e535b53809de1f26c5a4c6f4520106378051ded9dd5ea9)
(br 77
(pk 9 27 0x5c06eeaf1a1c68b3b79752ac577032ee8561f5462a4c3c92fa0cf9d27434a7c9cec2cffcff3b1bf444f6398ec52a83d35f948ce8b0bc37f543e1de4925bc4add4fd009158ad1739aadb4278c5ba196107da23baeb79f7aa77ed9fe760f8f806d749cf2f9bafd0d92c95a2c2337d55e6cf7630c51bd2ca94a9ca6ae86369f541d5e0f77c58bf9f9bc8d4bbbc20ec5e3ca317e93e8c505dc59e66c3237d9f525d3b03d36fa49774917ea26ce865173e59ccc340f55578c783399d8a0d26c9ff56ce15155d29f4013aa9b9a0781abccf50bd277fb1c76628d49d2ac94f937160d08166e6b4654c70bb563b45afd19c2764ab8559b05d376436ccc67d05dddfef918a320c80e2de40b6118cd27e8a3355c8a9b31a69433ebfd857a40a8b7cd9e432059dc94bb034b68380c8b270aa8b5076f0f165bceaa2b9e250f4442fab9de26335937b08743c517c86764815f29659fca0f875dcf2637f86d8b0e83199458456dcd6dd559c4a9257be86e78878816177f9e5f95275fbe4bb156bcd0d148b0c4d9ddb21749d7ef93289364cd3cbbce3787cc4de446b792c970c90a6ab56ef0bbb8cd282d9b661942f73a3e793b03cee668b4531d5dda18b8e06ab9da8b57b5)
(pk 8 20 0x54db536af02dea015fcf955b392e47e3b565764f4c91771cfe8058a631d2ef80b154bf87c77fb31fc5ec8fe9b016cc184dccd848f6df7d3f198a878bb8e5a62db31bd55704cd52519e19a4fac8345966c58b2481929857ff72c82acdea066332b6d3cab83492078303d54dbff144f29a07c5b0f7dee77f0731be462a5c4c66ba4b7f8ecc67d286079d7b929fc5dabf446a8f97f0aa7e2ef78b6995b78397e741a32b19a3df1dcde3bab8ce2e54c77bb14c7af6ae7)))))
(br 85
(br 141
(pk 7 16 0x24896357f1d031b83762a4c927540b6383dfcc46a7654c625abd87bb195e589856c5439f4fe5fe0f6413b0abc7f57eecb2ba2e217664c872af2a0fb9cfeef9f5bc079fecebb301d3)
(br 64
(pk 7 23 0xbf6386a8dc8f93f65dfc76a32dbe3faff1e59d718b898febf0f25447098fe85a51da7f32bfd898eeff804a218a877f8bb3571c2ab7c376266561dd8b37ec2bfdea9e792d1b86dd8efd7c9e45127b7671252d7393e8f15b568fb0bbe8a3178dd8c0f33353796cb77b60b9bd2aef952629c4641ece3854565aff2eb36ac596fdb2ca4ec462b76d4ddac92994c5fe489f7722d3)
(pk 9 26 0x6b06629f2ae968c5dd86662c2df2c27cafdb20dd64b413334dc62b1d28b2cf5624d925db2fcbfb265612a5a8fad7a624e14d5644ab25a0603b1c4dca2597ca62bf894ccddc95daac33bf158fac6ff7eaf01b3ddbfcaecc4c71b8fade772bd95a82f2e3c35dd9ddfed53fd03eb903995e463c239ea78374501abd68ccefb66ba7e992f38ee0dbf540dbc0eaac9927a1dbcccb2c54c40ffb1f2cafc338cabf739dc19cc5431dc6462740dd9a0722bfd1f356297e28633ab967b33b9cff0ce316581c9efedb079ab8dc77097e3bc0ea692fd33278d7e4eabe259ab8d575fc8d0ce02dcefd7550a44f2657a27152fce9754e1601b5653aaafc2dbdd8f9216cd8a5a453c9dcc017cb2a9b0e26ed2169340e5901f19b1344ebfabd981c958eef86e9316995f4ee0dd14511ffe446ebbdd8ca81f9dda950f)))
(pk 9 23 0x739369276ab98cd7772e9d20faab3bf7cc7c0ea6af4593f1daea983be71d06ede1dd3689cf7e40f0bce7b392e0dd14eae27ae3b6cd897920c1deda66740e772fe7ea68b4d8aa2d47bcd45b6d520735ffd85a28b497b87903a0122a16636db458e66e71defd4cac47cef25fcd703493ba4dffb78577d1dcd5d48ee0cafc25fb5f0047cc0e061e755fe7fb3d135db619229d89b0d92034ee986381c377f1fe772292ed67f15c321b1acedb6a186f7747c0d364298da2ba42f81cd73b533a08981f3f25ee9155e1b8f2d63bbf818ae9265abcf9fa10beaa7b45bc4f76989b36009431bce89e76a68b2fdf20f9b102e3d5e2149659d2d7ec1c26de5fd797fbcaaf286419da24db3328cbab1674b3b1da56f917a537ff038814664585c1404ccccb039377b9154d164de14d2169a06f72287916a70bcefe8be4512ffaaaffa44dbe42efaa1a173b436fe0ca0a1d9b27a6936afd12ae1e55dfc9bf92ae6f1f2c0eaf42c9ec2f9de52aef9eacad9))))
(br 175
(br 105
(br 124
(pk 8 26 0xad277bbbe66154db9c7985b52ab1c9e427683dead72ec98f6d7343d483051cdc553530b268cfab8e63d5465441156d954c60f04deef24d063bc6dcf60601d34678e2edae637e59b03ddb64429a32a42099e5367693c0cf6944dcf23c964b3d54de16f50f1137769ed349e81e48f69c40e6b2e89c322ccaf793cef6f25daeca2a98ced7b91ec727b9ce277cfa07491b885aca7cbb329efde5079a177ce3342e0a19fb9c5ce4b8dc06df1619d9032f2f549caa239cf7419ee9ecf44e289ec89c332a46adcb2d79a2cddd13d59e636bb6d2cbdd9e636da6b5e0a6d8d18f8c833138aed4af030c9c594b2f539cd6bd2e0c95ed725ec8cdae5cc718c57d5217a2782885ed5c5260f2a8f281f9c66ed7a93c2b5993dfbb)
(br 159
(pk 9 29 0x11a002b9c5af31b0b217f96aa260242f8b2dc550f2a62d74b5e6192dc8b6a98b2e45fb49bb3725c94be55350d0eb0faa8c924d165b97caacddd6927699a6917ce6038e3da4dd37fa7c45bee76b571ac75a82f707b569b333eb1cbb03f9d75f94f355145864c0493b14d2de070daca1db0ba66f2983c45c69bded352a6548658434c2a7b646eeca774a6350d236ca6e068f1859055346baa92aa30b0bd5c73dd8f0398542d849bcdca835c266fcaa66ee2eaa313f5bf50bb2b4b3367d3df76a55b6c5a56f54677380d9436b524e9b9ef3445836ef0a23534c53ec78b0f10115125c483be90ab30142d8500a624dcb74a8daa18e7f77680c0d44ecdcb52b169b267383d2a932d4d55253dd7cb29326e76b0a4aeb207c7922c837dc1e6ac7c261592501c5d301c67c0e00a11d7708697a5d6e73192ac2fa9a5d4dc6d3b47d660db9372c9b4ed03ef2203038c058cfa2a3364d901120e6fd703537767562c202db5bca81da2f19b798a5cfd06a2c2a357101ede272886eccf89c1bd552ad2ad5ab1f535afee40eb4a55b328646c98b57c67f55ae4b9bcb42e0d44ea0020cce93301c7d1)
(br 166
(pk 8 26 0x1741e7e95407678ac5181dde929a1bb0903fa92903bb48b0f0c9d5edec8edca2fa0d5373c9da36e10ab73a2d03bd86dc28ea9469984945727b3cc6a6be1ee073798a2718acce3dbea4c44f039bdde5a371ed372078b53738f2b436159842c949c039553503b9c9ecf3345e3916286d7214199d97359526a172cc91e5afb447613306674927bada921f54d0ebc373dade62edc428f310eae10f79527aa67fe26255cae55fb70f9edfca00e3259ef1957d52ca4da187c9bb09956cc7942b921bbf2b1d171a3ce3432eddf4eabe976e8d49a70b20724e9a216162b50733e073d99bbc03bf5ab44ec76a335a5fd1)
(br 180
(pk 9 25 0xef7b0376e18bf3fab1a4ba7ded3283e31dd2075a40ecc06991525af7931abe8cfeb1378586f4c4bbdc370ae9f152d77c58ca21645e2f8f2f61a89f0b3d34956ec1b5675f392aaa4f92afacc73b12dd3642bf535ee44e9f0391af72d3798c587913917ee44e0ded018f126406b2d6d59666967082af762cfba4fbc85aa8fa7dc99a6653d4cac1cfdeb2a932be4d0f1616a42d0395db1e82b764b8adde1b9f53e7bb0b52ad5727103a12f999ded744661991c21c9af29053b5275655fb715c1bb560de07d70198c3749612072bad103e7bd9652e2a4fa6bca23b793f355f009b38d2fa48ae29076f16e13aaed6bf580dbca9d58b1b4f2429da01e345135b7dd8cff6826d7214576ec970f82b8cf765f492dccac3f487895d58ccc96bbb77e51445737b10c7c32493bb036793f5f3768fb516c58f127fd764b74d06726ee7278ac971e70a1625dd62bc90dc85cf9efbb1cccfd7c67b1a6616a2172aa68b16f8e9b2cc0edda27660697d8e81d139e4c6eb0ddbb5355ba4fdbb31a6a0711310cf78280fda4b854561ba7c1bc59eed6ab19937214f281dae5f2a5346befa3df)
(pk 8 21 0xc00fbb5944f03880b319e2510ba039998fb8a29f63994e29b161bb42cc434a29b49ce2064dc5d927ceeb7926cfa31ba0ccef6bbccf195154ede4e89dda21503903c9bb726c90ddbb4ab45e5545bd8ed00cf6f276a17a3e63c28d2aa07155992628b15b82fcafb86ecf5933d111f6a425a5f180b3328d7f298cf7951ac0e39fdcd4cc18f3e77796dd1360e4c85e0d92d11ee0692d1fa4b4d6549db64eb194a90f8bcf2a4d4beb2416498eb48b8d216c66398f03be8d4dae7759e67d5522dda556d17925454e388e92f624bcd9e368056a79ba3e9b6b3dae03b26324f5b2e03238c6bebb37df6f53)))))
(br 90
(br 113
(br 102
(pk 8 22 0x31797599ae3385af48eafeb3d2cfc0a216bd20c85c588b5e979216072731eaa4581e38de2f4b349c070e2e458785716a5c56639f1d8b4262daf526765cdeb60f4581e767e8377c32622d05555991f4feb352eb0bbf4167e889ee87bac853cb1c5b0580ffd938efb3cdb81e063267a4e1b74f1e4b6de13e7d8e03fd3ddf90fab05d9bc1a278b3f45dda1558e0f26eeaada2c6efdf71f2ad16b3678dfc0a951994442f8008bb70298c9cf7a559ae6fea89e9380e7b19e38b60b02bcced79216f525dbf6acf2c70c833f4fd7ca4f37adc0593c6e1fa36df1603cbcd9fa2866652aff57a40bd1)
(br 107
(pk 7 23 0xc7b5e6b178076ad75e61944e24f9e175b083b527d2bfbfaa33d0b38f5433390f4ab33dbc1e3b31e2025b377fa42dfb273f53cd7eff549afda558cf10f2956db61785d9bb9f98aea9562bb17bbe5b50c5da0ec643bdd941db57b)
(br 112
(pk 6 19 0x9a19aacf26f0352785b1e14589aced0639c187916ca45a78d7de9245a3e4f3e98cdb5d6131375fcc31061b8daef02cc6cf9b7e9d663739ed68058387)
(pk 9 28 0xf6603774d80e2cfa45a789ec445e3686e4901b9f5c9f7d3af071dded1f1dad06ec6f31fa25c85e4dea9975ca8803a02ba1db33f71ed585471cfd0f35deccf05954804c77e5d72581650d675d2027b2aa1f9c193d83866626a83e6503eb433aec5e403746b1b916972a80f9e7c45a7b2e3b2aa1cf6c7ef100e86cf11ecafd6a402fa4fb6d019f583b5d7432663b2aa6cf7240cabd741a1c9933268dd9e7564983bd925b683dfa497906e9fbbbf1ae4d6335ddc0b45cfb7657d57bb63a54323b068d4ae629b39fbccf6a91e09bacb45ade3716f98ef2492ca2d8717f3e9b5d4d1dc0749fd12568783cb3e4f487a420e67a652abf48f04ce2635d63d258a313cbf516c4bb8b3552a46b78575b59c97d481adddd6388b03f765d85d0a1dd7eb3a57523b4170e2eeb8bbc78bfd7312f4b6dd0e5523c2e05c7c5b27b9e077aaf5ccb6fb9c375a2d6edac06fa927e9759c966b3563d272efacaf25d75ed25a54c4d504e68ec25eed432eb5cdd9d8c9ae356f1d994ed35dafcc25c5864ed43cd8c531354d8ee4830340d9242a4e9b65dfa87315169f0b))))
(br 111
(br 158
(pk 7 22 0x85aedbe5df52165b4f7a55877a289c6b8f39c6e2ae38200f54ba777f19c6adb738efbe2fd19dab6d26bf4b727b44aac704f3c5e9b21d8ab7e1b877cf84af4fc3b6aa0e5bf58b7c1bdc3c7b8dc3be71543d13b1c4f4e798f25da2dc6cb21db66169abf2160c07851da1e5d44e512dc859433b79ce749c721d1acf63ca8b30b31e3524d5b6876c7d15b10b3a635354ab6db85c513da278b)
(br 104
(pk 7 19 0x36d841bbdce73cd8ecef7d1b4d4946107ee614a202f3c76a791659c349fcf641d2a4fb54db6a1925917de1aa1b749f3b27df476b3d2c2ccfd122c3c77b143b5a8056765d90775e38cf9b638b7ee3b4156731fd62daa83c2bb4362b3732d9)
(br 212
(pk 7 16 0x5a060f492c437685750dd531cd6f53b40d8a650ec93bf357b24daa4174597ab74b6f5b76f4b4505252efa9edc733d4fd916cf563ecf58bf065b7a99513b9cf6c236a6bacb62ccf5d3b42bbe98f64761d9b4595beb5b90b70286cb69f45b4494157d0f)
(pk 9 30 0x1da6a58688bc515d3e25a603aefa40d3b36de6cd7170ef20f0b216b29b26e7d0593667e3d973b91ec2e74d36916379da6c3c4ba0a6af316d63cefeb6e0a1baa7eebbb775c2ec91edb615e6926ae7c1c3b89c6a8b614815053b585346d44f19c92777b9cf9e7d4a45836c5c69161a7c49b3b6101e7bbd2689d852487929f57e2a1ad5e06944eacf9a96529de192dfd49d84a80ac87c28bec2c42dac2e6a289f7be6782e1c57c2c21bad2f2830ba49a95e965b9d53bb1462879f55405bbded6d9aa192dcde9794941e15590ed2d9e9e42d340d3ae6e4d1a89c7b3b7abdcc527bbcd0fcc89da9df27b071de1724074ab2169b162a82c3b7d3ac3e52ac2d0eefd4afc62cd05fd57ada4586a2726cedc0b6459859fb35df614eb9215799aa2cda2d966491edb799360c3c47b6c85d92dcc527e780fb23b2ca05614ee96545790f64950d8583cb73da0a3b44fa24f9aac9df1ee48b3758a6a5f98aef492c8dbcd8e2bf799aa4c2e543164d24f676256fce26ab6daecf8b197ac921e42d262d8be730bb71c5d35858a2438680e2c960583c9ec74d2dcc51b))))
(br 123
(pk 8 29 0x9f85593151a6a036a09a33b6dddf6a66a4e25868db746831bcc50d66e22f7901eedde4db276806c59b1a9035ed4d49c9eddeb9430654ac9daf3d77d79c46d16caba690a9b01ad9c5e49b98b9e2fd3d5ffa4dc30b31969bb0ddde951b5b6c2ca89c1e49c829a19dab398a37343343eb0618a373ca4b5f9ec1ef201cd0ff5a2f3f655e61d20f2a56f76593760d3c4f00ad583eab06e7b4698d83b9ccaeb6ef08374ab08198a1315f2662f69aa1b56c6365b67b44f344df5994de1badf718addbcd13baddf739aa0a77dace24683e6abda4b3dacdf9279e22f17fae01cf66aacb797eed1db849331437651bd690b593dbade7a65af23406ca7b2d3541361195bd9e545de0fc7)
(br 86
(pk 6 25 0x9396b2f856f9ace25526ee75d6d6f48b68da8702dfa359a4937b9ce26a85cee76b2eba4dc6d439540c0bef92b1e790dcc6b2f7)
(pk 9 29 0x7e9aa1b4672aa341f65c0c194bad9ec9b3b077bb7d32974f6e7610ed13e8c38cb9f402dff7aae4aa1dbc77df956bc3da862b9aa6ed7f0ec26b3795115f7ec2ee30eecdbcf1b8fd93b18deaf2db134528764d26c9c156ac56f53d8bb1dbc9b68c0a8f2bd3c3e5401778ed36162780e57aa74493bb485cd806f32d3b98a6c2f9c4d42cddb0293c5b8df4487e7376ee6b3d90fde5a26e1764dde0e02df12bc5be8bcdf8768721ee9ecee6da09a6d839adbc939053b4bcae7283eaf08bf059b41d833777e6eddf5e7382d5511538390e513b95f36098c3bb733cdc2fb9847b5966e5a09aab31e6854aadd9a9ae3263df16d13d67799a9df6561064d77c2e1e2059da1b42dbb289bb1d82e952179a9db20f8e3b81b28aefdfa31faa4dcc4ada6f414ed32816c1cdb5faf2596f496e5b8f377ee2da5922271b7dd0eefa54aac731f37216f7b28f98c93939ec7b9755b5ce939553f766ec2a06512163b6ccfdfa1b6aa744871b0f3be4d8160f34366f7420e748aec9c436152e945ea793292964b7f43f72e8dc153bce2153298afd3ddc87fd1df9c77c1c05bdb3cd4c6c5)))))
(br 50
(pk 9 37 0xcd5eb7d559ace275c38261781d260ce8f9dcfa5f6120761289fb3e5901db6415fb0bccfadbd598cbf650ad1f31bcca938b3c3b9f00ec2857efa24ab3d1f4a40e61eb4d851d5807318ead9d14f929d6c2132da17f44f9526b7d9e674ccdd7eaa40ef227cbb2af73f6073b536ebbf04ccb8e104963b578f2aab2eb6f58573ea0e6527f5166fca1de6e63bf79a3e336796500a998de656769953703826796185a695e796385182a71641921b33e3a0a9f83eba49b373baf985f45fa69a796798c930b12a6be7b3733792bf4da0a078598ceabc906697ec8beb7d1f7b98d03e89fb16f3ef8bf16d758264acd35163717d853e6dc93d57eef86dc5132d92ca169f61535df5fa6d057992b6cbe93550dc9359d126b0a8598f6520d07195da4a6b15eedef9851b8ca2b75c0e3acca5ba278750c93c736c0fd949df82e6b7e834de924aaf468ca80cd8cf1d1667bb18cc09b377b5f95a254a6bbf656725cf1c53ef22ccab0a5f49bcc9b92a072a5a34c40fd61bb0a798b5b)
(br 182
(pk 9 28 0x9f0b6dc923f84cc4fb37b8acab64bb8f3bef642cf382214b2cf0e6e66e82f315a7db64aebcf19eeb6de8654826fcb4c0985cd0d2dee7b47df979d987a54ddbabc85612a8f29529f29958641d9e869615e3826768073dbf28ee96fc3b1dd9eb3d657b371d92d998ede823bc912e0c9ebe15c5ba5de6a6f7653dd25e409924132f9950ecf4f0f16dee4b8da657e9bd355e4f3366e2dd907c58edf3d8f1b4f6d597ccac2c779a7c954d35ee2b07bf2e88c3b6bf67bad358f2a9e41e7c4938e0056f8b7b80fb32b1da174a4fe88dc37c587932901ea998073ce4c5510791f56d75831d6f30780a570551f34ba69fa9e27d9c791b880419dd4c76822a8a17b511dd986e4b9ae160dc9f3e0b6775dbf9f2b2ec91abebf7117e6a66557b6d0af44066f018deed6a267674389e99ccfd12cedb4ca2da2ce0ffe93d168f9cf5c053f09a48ed1bcfd8d5b1bcb6cc670e75a781ea92017599a4b1796e6535b1ed53aba23be645b688ecac6f6acb619336896e973533f6607)
(br 109
(pk 6 20 0x972b59af7b5db5a18ae3b2a4961bcfcd56db1e0aaedb3f0340e7961354cab627e781b5b8b77877da99fd963c94565f2bd2da41dc0a03c29179b9aaef27eaf870dccb5e541)
(br 171
(pk 7 20 0x1259b8de7d1f49faeea5d50b96e7e587145abb303a697cbf6607c0faeb7bdc795f959b86edb2fa69996f5705cba62cd373c3439b79eb44d0bddba356711ddef36f6399c590ecf43354795ce633283cf2c72ea6e0701f9bf28ca372367c94b324bef75b)
(pk 9 30 0x4cf24c9acaacf6119cd26c0267a40f751645aa49b755165076a9df6b2783399399fd25d85349e82f586aa83aab144e26b4d81c076158e0bd2cece897e3583f32072b1bd367bccf037bb44f29d6c7279f59e2b00e63e89540cf2be17d9e7beb1aa0f9cef9add6cab355858ee72fbcddec2a2f3725198764ae3afbcc9449958f9ee9e9f03ec8958e0cf26316654f2c720838b06b033c91efd3e4b954cc57410d17a5c266db8da9f4393e6cc63b5542e548c795e563079fb17574fa09372792fd607d8f31a2c1acf6459fd754f67179bacce492682794ba5b73bcdee41eb3da4958db66c0e31a55de36d4b8c681d17d6f31ecf2b287e9941f64aba792eb3a4d35246656e781de69f25615842acc83adfebbc19c5126e9b61541d26efa6855b09aa2fc655e9b26a96cee67a2b759c42dba8bbd41d9bcd3e4a59e4ca854d9034f98de415c94179a7cf29240d84569fc7859de7588ef6bbc0cd50ab18e0bb7b259e49271c0693e64a25616157c666365cdc596166fd5507779297defa2eda1984d0398c1e6577a0b458f7ba4a7c6edb)))))))
(br 180
(br 105
(br 159
(pk 8 24 0xeab44d0c50eee5df28b2adb96671e52cae9743e8d6a48d333549702be9a911e072cb52ea7cb5316de68bc4fc476fd0dd540441ead5c5bae3791a1f4b9ab1ca0db285976092e45965d5bc85e1f0e5d0d7c572ec9227686fa469f504e581daec46a6073efb468996a486a2cd5277b5d51b50bca9638de5542f7d18e7a688e9b9501f9b6b9d5f95a926e7ef6b17aaeb4f2628a8a6994baab6e59f74986e6a5dc013e903b33457d24b20f556de2caad75be34235e7f29520fbda7f490d03e5f2868b0f4e97b4eb09c57497d29b06a5c0d754de9b3ab1a42f7d951710bba1569ad51686fca1e9943703fd50c7434a86e405d4bafa45a273ebf2c688e927cc16bbdb4c202fa07bb)
(br 207
(br 111
(pk 8 25 0x29bf48b31f042e014fa4061616c2f9c9a03885e3c36a165bdf3322de701a27652cc9045ecac54d81c353eaeb1f03bf8147aff2a2c1bb5765269a426500a629f7dc227cf81cb2b5254e05745d13903b7878a34434141456664b3254cbe4fe7cfa62bb7f521784531b80e2f0a44e5a62a4b8143c4ed3017bb0ac38e496aec9cac2ba2396eedcde3510c1f61cbf7c9b6a4002758a34c000f9e8dec57794d138ab3533e6027b1df9f11ce5214977bcf5057d116dff4ca823a7d2b0b05c1ad513b565f63e888245d917df5862742c028ae1f485e8b1d858d395164535b74a90bdbdf48bb004173ecd8179b40e9ada21bb7413b56e44e9fb118b0a85880c6d3301d0c01444f852ae9ad5a6ca281df941fcba7e62f2b8fb0b32eb7689149b7b1f752603bb)
(pk 9 25 0x357596880240e21f5a0ad4bb7b220d9687245ac642da1be8993ca49de7b2a415f08603eb4fd054d8b33d64b3275564f4587890a68a867c16ba242d145a9242066acf3a8b32703cbfb8172db3032b27933a9278e4aaa92669325a3b73cc677e997526053e0f10677f44fa442dd30b2ac76a0dc1bbb6098f35aac627d63a5525f48867586a6d1b0b17d24956a8106aae65dd449954c8beb4bbd665d578207861558a2745c2d5358e09adf6b9ad558f2819693282930b9f48a9f14f0e868b40e4df9c6a8a7e15642bb711cb7286ef7d42f06a27205686ba8d40986f71164f2e557dfdd98bda9496864189d8a44eedcfcb3f0c627950f41ad4b5ded2074af7903adcb4de3e9ebc28c4d6df0ca63afe57b1a8c58d03be9d68b4a8b821c0efca9262b0d3227dd6c47d4c97cb59462efa99ab2a2f5492075a173298a8b033ca2ef5c107e5eb63679e7dd85164afcbd42e4ca09f4b4c54f8f2d56055eb2a3559ed74cab293bb7f))
(pk 9 28 0x3e18f5dd498bbf96546f06ade9384974d8342ee7015ec629e36ad92cf35c2d0d1a89c9326687ce44e9e17266ae1458a450fcafec4b40d268d27a27a63d985953ac3e2cb20dcefa784c522a2fe43db086a9855a17bb755c0396a341e9b7f6ad13fe51bc6ec30b97637a571c9bd112ac5558cb83ccf121557016ec2c68663c2932d4fa6818f6c715ff28dfa2a65f27914c545c1045e87f4d5c57068fe014f21efe5688559d73607d0ac3fd01bb5c2429276a6c92db463f75adae719e295d0c95fd0bb45e8b7d39c54513a69f4317bd48dff948d9527a4d0b217748316d181c22ff29a9ffbc1f0bb567d304b728637f028df1381f3a9bd8637fe538162762414aa0cce8086180adb49523be927ce49a54c04fe81dd73600540489ff2bb446e5c2e7f066722f0cb2ed20f010db94322da1a4cae2a2d596e9bab98e369f56462aa8b26c81d55aa263864998eac8af6055a34c2b1005eb950a3a2f6ba4b4303738f68d44ee7fca8276d36625586f622cf786cc1ffbded2a21a3da14c21e0f8c54c8cff4c3f94b7689978d3f2c4fbb)))
(br 113
(pk 9 29 0x6b8662aea5da6b3b8ed06ff3f4561a01aabbcfa5483799344e0477647b2ae2b329f5aecc5bc09bf9656c40920e064f4db91327ff48ab956cdf8429db645ceafc9cf482a95f5deec5e8b7cb578f5f99942c2ad906bbd7ea0eefa4d1f45cfdfe45a78d595ccca04db49e72a271e5686ef45be50f594caa87686408bb563b49bddded1214d8785dab05ff5df35f3cfaa6cdba3e77e3d02f72cbc9662c174f3afe4f96be64d4abb39e9767e505e7fce2a8db6aeff03759a262ba1166ae599c35de9b73a5c2a95aae6b313ba9569b17625f99030ad0296c216ae9b6a5ee6503c795dc909b70f244ca967e3dd50136795dab42fac15516797c8a3754c19f992a5df04e7e68958b6d5ffd927eaef07249aecac81577343b41814bb60eedaf73570b278ee817acebea983ff9fa0ec9fef6a110295a83a6d35cec619b3d7faec1caa8b27be409b28acfed11b8f97798df84045dd53798eba48b69708ec6496527e0da26bb3c2e840d7d215eb97a54caecc64b6a4ed3ed905cc62e8b96c44cdf648d770dc9705e4897657792eae6a41ba6b5275318899bd6d369368c19f)
(br 123
(pk 4 7 0x255851e531f5c7b7bd5c5d9a1f39ae37)
(br 203
(pk 8 18 0x18384d2e3f9995c95fb454c473166937fbf5f255d3c2be13e4f9c2e89838baf9ec9724d99fe2f25debf3b88ed1532261d8625b7ca3b0d4d0bd90fe66f6624f3eb3dfea67cd9552aec64f8dc15889d7fad9eef0b6ab6598c2afb3c44d649f84c2fc8cf44b3345f75be5a28fb3f1c873e977a66143c2b1bcfc4b874c9c1c55b20f24fcb3cf94f0358c4db39f93fa21ba126c2b98ddb58f0683d8e0de983)
(pk 9 30 0xfe395de2ba057ec79d59985d52590ec61689c829d957814d9a92cb07eb76b1ecceb17dff83e3885b34217f0759f5b726bc8aa9e7bbfd65fc5f1dbdf9f4326b189b97f647681211de7dfe42d3d34c77f31bb68e766ca1dcfa7b67bbe828f292e2da271da0e0e7e5c798384d36ccca1d92def8e79319d69e229659b1e84667b597fc5e7e878678388e3719983d93db1e825f7be883dddfada3853190bb267f0292da9208de9831d0c760d25a992f0b2c86fd611ff2b1e63410604c0fa5c57279941ec78acc2379255c5d66235993cb7033f8ec8522a6b6b0074316e49945c859e5613131c8a3b2af7924573432b8219df8450985c1a4927fc42aa04d942141c013ca2dfb8dda20dcc25b68c12fd3d70ac4b20c7c5f62176198cd0d0bf49364b70b0bf1f7b85cf6d458f11c8567ac2b0df9)))))
(br 103
(pk 9 32 0x4d994cc4a595f3328851811f251f719b947d418fe52ecde7c8edc21a63556752ecc2dee65fa6b6a3da12ab9518e7cf8ace825a8f92a043612ac0a90be56728fb9f4aeb50360a55eafd2d3f46d663365cea5a82ed0bb19b22ee5df486c33e637b293facf90d737332893d04defa352cfbb141f4fb98bd54a944e29a5a7c49e8d37913f9c59649fbd56766eaad745dbf7ad852cb58cf0b567111ec6f32d32a7c94c547cfa1e078193307fb976d4bf4b753199c46dc0f8b0354ce28d5d44ed530ac53b7f506dd940f4f4f9d57ddd863eec366eb3a09280d53214aaf500af785138f72a1b7e98495670d98be8d64dcab78faf883c3564e4157d361b31414d35d92cb1648eb2a99bbb5749b98f8f85dc08a2357f5f20acdb5626ed58daccd615c10003eb643d866aed486f7607b14eb7e952b47bc99a21712c92efa11c6f5491e716532e633153ceb46b54f8c7ce07)
(br 111
(pk 7 21 0x66ebc52494e546a2740e216c202c12e8f17388a9a89e2c1e315b8e3a92043eb5c910dee4517f9c65e07acb2371660b516e8b78b303a2cd7f492934d1b0de5fcb8da4a4b954f607c961969a9f6543de072fbb01f643185a16ec714928aab6153455f526e881feec740e2571da934459f1ab8b2b1420a51615ea9f6d9974a5adda4c0d3)
(pk 9 33 0x7caa1e91e951b485273d83c63349e35a289f863179cca11d6e4b8ebb2d0c8baedda980d7b1577b44ede10c43ddfb954ca9a5a9f25158f6577992ed72cbadbb31453ab0b1ed8e040d42f6b8c96e75905b22b24c6e59634d821bb07bd42aa911c56635569f810ae0927acca1b9c4bfcc81b906cbae497caa85de22122ace88de37c17d0bef67de72692565eeded4b249e49c504b4374f98cbe6a479f4334f0849fdce29a5568a9c0bcc7b928586e5f2dc2ba17879f6ce1d2751b437b2c34d0a909f481dd93738955038858af32518ba20caf8c336a4d8eba35a531484faf32fa2978d3cba2c317aa469c4aa5f25689a80f713b2752f90a2e5cf7ddb52316ce26dbca190a5f22b46e8de5a4a9f2fa4d25a911445ea85d91443314de5fb3d90f407b7c591640edf0627377ce3dcd4be4ad13aa4f2eb71cedefa4bfe88b0d6393cf6629a7bb14b73f5a89071b4fde71ed946f45531b)))))))))),
(br 95
(br 141
(br 114
(br 126
(pk 7 20 0xbefc23de0ce65beddd61d6577c76ee632a558457b5e5e8462bfe2fa111d3e9ada201d3c42ef69a67a41f77ced0cadf6ad4ab0b9f585cf08bcb639ba844166511ced68c2c4ceedd2832bd54895df13934f95de05bfdd6655fa167688c325b77cda1cf3dfcc5e54899efc76e7844165be94db7d3fb4422f7b0856266b6e404e6241cc5a2935e8446ca9fc43ca750b0cf7b9)
(pk 9 29 0x65cddbac4719592edf9525e8376efd023154dc75e712c13365c52bd30155c89fc42d7a327d5d25cf18ebb0b8544bd204dacddbb9e259d7621632c5ed76bb9e4dc733c6e578a4bd7c74485b4445e0c60546723235740bded11ad84d36b34dc814a0367b93f82a2ef7bda94efc30362f3463395ee5352464fbadccbb26cf35852a90ad8fbf1cd88942349f7b3c1f65ce7348957679df2989ce056bb6888d976daf51395fed179530c1485f0c32cbafe1642d8a89ca7230af3dfa7f4b08bc22f23c6944d8f3c9f6f42a9f62f2f4a9561e293005548d62b4ff790bfd39758cf3cbf3686d5fa6c12cc4e597e8c1c53559f2ac928ac9b9998f2bb69fa4cbfeb3da7d63f3cb23158faac54234ceab7488e11e7ddf3ea4dac4295772cb85daed741f0570c0be09108e5bf649bd6ca16c5489e088e0c0f99f5ee67439b13524423deef87a0dbd5c738d3fb3c324b1b))
(br 125
(pk 5 20 0xe68e96c967f27bac56ddb0c6d81c8239835adb0bb08897c9437)
(br 121
(pk 8 27 0x73a34119f594695ec50597c349965bb46e110ace895e0cc243b3152d932035f17af6c34687bae5eabd1acb9f4d7ef19c670ab761ea0bac7b5f2643e2fbbdcb5d8bd3aa4d1a2521abdc8957c9b9a39e4fb15ae858afaf4e62bac31d79f8178bb3a447af31980263f5cc2a79af0b3197d045415fc4d74c82a95138313233af2b04ae59b76797593742c992fc6718f3e507dceff46a170e6341597e2eb25035a1996886af876b9c4a1bb70f73ec5ef16cd377861aa33fae633ea69ecea0f8acb5f8b6c9505646e321c833daea2737786d73107bde5b1b17ba930d5eb5ded706e6a7ccdcc0f80d5ed487a4c8670dde035f4b)
(br 126
(pk 0 0 0x0)
(br 158
(pk 7 23 0xc5e0a9493e5ee89cff5e1c372f7f110cbd65c2f864f59c965ea277b5970cca9a9db0783056c94fd65eb9662e94b0d5f19ceb6b959359e990e599fc32cbe0e1cd95fb2ed128689c32af15ce24b7eb5cffde1b)
(br 113
(pk 8 23 0x17a75862fc1eaee7f65fe65873887526061b5a59a735fac5ac72f41b9902597ec3cf81d5d8d2d2641f35c8bce60c9e9b9864fc392d882edccb5fcd70191c575393ebc0314c3aae4c83e5927969e6f4c6ff38bf4facba09cf4443bfd8eeb5d2a6cb5ce24dfbc6603f65d6b4ac3a079e5f889ca4e6fd064f15d4e826308ecac500ce909fd4e11ebdde63d8a36d56211ac213bae2b97a1f3103e1cd7af49834175968daef15cd)
(br 111
(br 146
(pk 8 26 0x15628179d201ded392c563a1b9ca23d78ae0886f5e4fef01c13dbb60988529876589879462d7b3ee9ea53d7ad15e82995092846ca33b6d89a6426586193afa3d85c476bb55c0d649fa555f7a5ea5932619d3bc57f0128bccc8ad956c33177deeb9d4a435de9d63a836dacc38b67e3ae899ed57a640ac3a6e1d36880294af2b3bf45e218b57e53b1437c1dc832e767818907655a6987a93a53f412d07a57bde4fc179de22ab9957ae4405d4bd5b0179d21c95bd1daf73)
(pk 9 34 0x99d335b61d335dec79f1315bd22881643f88b70813f50a43c3bab1cefc62af165c1f0b9f28c756f61d2deb085b9967a4722618edd136e04cd6858cf4894bacf971c3a6296a273abbcfa7b5d823dfb4bd0f2ba5d6755d2d04dc9b643ad1d0f4886d765d8e420f75bb45bf8e225a1925989d20a6ee0e14b97b5cf4855d682564a9ca2755c3d2ec2cb619edc619d54822957223ae8460a271eef4b655d7a09ae9da89ce874873c957288594a5986723aa90e573ed87a0fbad04e4a91ac26cf0278f4fd685214cd2a75ccf1eca91d22769ca4b3084dae7d44e9b970e94ee7a5861e9f48b0ad127b3c137b45d29349a132a5955e21d7a150f5aa35e3257b5eb92dd6db3db64afcb9ca17786821d174a87bafbf0bb7c4bd0bb3a99250e85cc669ae1d62f9a6b220a920e312f717964e92c9b4e6b2921c29176a2b221890707c99394d6cb9aeba74bdc5f3f2bcb7dab1443763c9ed4bf1627ae22176d92c94af23bad9741cab0a565685270157eb9d2c5e5aeb11db64d1726aaa267b649ba09a962f3ac2b98e90d7af5e3a420f88eb2a914e52eb417b432b24b1d35eec4e0a4546b57de96952414ae4950a4e8783))
(pk 0 0 0x0))))))))
(br 152
(br 154
(pk 7 23 0x6b0503b452a37bada87d265609b5ee96ccbe115c0aa59fa9c196206bbc8cdf1ab29048ac289e489a94ba8acdb96826a6c215e488e71e33acd4ca5a92fa44662c344ed618a55d6324ed8eb8289d2a5b35b6ca96399a7ecf329686efcba25ef42493bf8ef4824299)
(br 133
(pk 8 27 0x8eba6d9af13a16220f9883d2afbacc4feeb1489c7e136f13e3936086705ccd59278eff81ecb3cd741415b3c362f15ca55eba8289ded5e9adfa39abe07b231652075d629757bde3dae98b09c5fa3f07f9e3158e7c6aec889159edda3e65eb3f107e288a7b7dcac253eb988b33e430bb335a098aeb0f5298e62bf889d752a62bd315d61fd95b1b6d74a15a6615d31413d88eff2db766537c454de3)
(br 182
(pk 9 35 0xa90a52b8cd6628d1e30643f3311158cd6bf4a9b207cdf822eb3057c7057b1386f8a437d69658ae3358d8cc3f63d13d31c764d0ee86fcfcba3612c1624d7308d7a9a2915d62f6a595621b51732a74fc477eafd1387e9a7f39abcd0d524f0df4535a9f58579e1cf6d9426759ba8466af2e8dad85d14d966a7210f55eeb214c4b6d5a99cc6fca88c661b1fd522b81c14b342f1cb3bb032a9129bea77e2db1494e9fbaf135569a625b229085236e338e098b244295e1cc64a94fded5d06b30cedf29b21d5cfacb23f77b1d4c6f9a2221735bf41537cb68fb0ac87a94661f8acd6fd759d5ed5e9fb5e73bf0ad5f9e1becf5eaea112bf88cb2bf2d9992786dce7a152153678df63d360706feac4a45fae650396dd65a2b16dfd84afba10d0a9f190b15d9e2dbd7b444f67f11a9bbc857e61668df650a574473a932737b5fac74142c575e88cfe6b36f448a5d81c37d2b3d8a37865de56d3abacb5ed1d78c135788d357a2bc99f)
(br 189
(pk 8 30 0x2ccf95d55826710f5ed3ab2e09d4edd9bbeb1991c54943ba33cf2ca78cd3257f78b2530398efe065d6d6993e9246779ccb598db6dd9fd6496c52bc85a4924a4d73eb4b29f2d1eebdbb5d5564dd4d9eeb31456cdc2a8a4f82b65039fd878c9faf4d5d6ba5496a9b370f4fe944b3788c3225ef5312ad3382626207e35e8274935a353f310f8f2b761e81f1927ec567b3765c6cb226cf99e0f999edff0456576d4ebef36d69678cc4cb304c70b0579fcdc9f4527d0426710ae1b5e83e81c8e3be7dd623d32bc5bdf2a77a173)
(pk 8 25 0xb277b8f1e37ded2f56ce54fe7c5227cdf59315ad28d6fe04e3681d8ea60f894192937b1c71c2e7cce484b7a1fbbce66f7b76cb38bc15f6d64acb3bb235bb7191c5ea1c25d14af137afc6655f9e37912eb141767ad097643e158f4ba4a1fa99687bde5f9df665dd1363cd61e9ca0bd794fd6a65def15c05e174e7f279ca195d75b3cefdb09c6a9aa75981ca762cf964fe46b337a9bdb245785e688bbc135d6167b6c52595a4d653f649d74c6a09dde9295521de13a3ec26b13d4316d31217c60994e526192955eff37cef27e69186feb59730ccabda9bc9e7f5340e04e52230a456c51be5a59e323974a9314e50b8531399938826eb3fa49ad7a37c9e23ddca8c2a74a616f6d81f623cac5e7377c1)))))
(br 174
(br 87
(pk 9 27 0x1bd7c23f18335ae764465992119be2fa54052a4079be73ef35c95647c71e527029d35e14bcc8ae73538f72628cba94fcbe871e56f5e9de521150c37cbb678181eb4efc1cd488f5d658bca957cf8bec79aa7d8e01c0da34c5a92e3251be7c7e30f17b5f76052e365ef446efb76f6fe2c83989af5e7577d313837857bdceefaf826cf11cc37e2098df2acf11eae0631664dc9f4ab9046bea930ca4bd18b13eb8bebdaf00f1dabd5a473110c1ee6ebe05e828daef29a6e6531484d5cc548fa43557579cd7d8e6b3147ef60686f5f46d5c992cbafbc94c37b5c8d69957f343c10a46662852afbd21f178855fa33e2be33af919fcc5fc717c5f8cf4c4a5f6a1bf2429061494e3397d522faf62718b9d866a2ff7f8c72c377c115f3e116f15f251cf993e5237cbd62f394fa2714e3f073073f160ebe3f31e39da93e95c87e0d44e017cfc69f8a42137c3ce3ef93e89d8a61d78a885b327e8aeb2a55e0fd7ceff18df0aedde198bc7a63ae63d050e0f3a4b3df01998f4cfc73145f6ad13b4138179945242e63217c0bc577b4857a2f47ae0295d70a9cacbd78b4caeb21590349315ae3f07e9489c8c7015e90acb9cabe5ec699484d40bdcc23f35b)
(br 107
(br 159
(pk 6 15 0x71bcc4ccd3144b4dfe79ad3300c7e6b337f914cabe718ae11d154c0ebcb26a45548c5194bd9b5fbb1c55e6f83237de689dc7ae46b5dcc5f6b817bda75579cc2e9f23)
(pk 9 31 0x9455d28536f87a1fa51be71c79cc46a6dded9e4db9a0f3e29f81f9688cf88df41db2f9b73f399c55e0c3983cf1cf72e0793e9509b635f6d14854aabdea9a292f9432140f64c793ff46bc4e42f32a4be81cdb4bef85f59c7952ca2f89e9682c29cdae454d00e0f00a2f85335ae3fe3114830e22a501ca9de4b119e4cda8a6cfbd55e29329ea2957eb9bb89d9ec50333efe0318fdb9f3029e4cae3064969bac88625c110f9b5c50c794cabeff2a47b89c5fc838957239191f8e489d6b68be969baae953281bfd0a251d75dc682252d8738d7d19c06dd8da7204fc63f39852734ab145f2312ff45f6512ccbe63189b833988ca92f995fd0380dc6233939bcc94450997a7f8eac12cf9680738bf5ab314ff19cf206314234b2144b0b00e0f77cddabc473f4f13ffc8cf34454f80d3f0eff4dc9fc1c430e61c324b11c126b993e8722781d350b411f832293796ac9fe2911d7af69bc9f13abce64f8fc234fed8df90727e68df31d71bd648acf215499763c9e637a90a2863d115808ed5a4defa99957e3e3be0a7c65255f19b155e77e162939b5))
(br 102
(pk 8 34 0x336bb2e89c2add6872ce0ddf43fe22b9ca2285ace21929c9d4966286c99db2a44143d141b7312e19f4d79257c928509e14eb832a53e872f9c83ce6224b1f17ca9217bc9f44eb3a35faeb2a4941e4b2653485976397c7e619f8b987f044dd271e6adeaff7f1ab068593c45f72fd27a2749229cf78c27faf1f65d8eef2a436ff3327a492d868303821b30fc947957a5ea58a4c7ba8958a4d7f17da99fb5d0381e2d7199f625e98a6a355711457deb362f7311a62cdc69f2b90bdd8c51a9e222fe95ec5235fc952449fc47e57c0eb614a54827314b90fd5e3ff190b651fe7c6bef89627216b654b5)
(br 92
(pk 7 23 0x255d324d706030993526990bc780d37318dfd6427f35cb6c50a534c6d5a49ac361fc0e18eba2bbc296a5e89e455ed7e193e6bed9896cdf0199bb58139a4624b5886e4d4bbc0cebe635026359b5e6f228da7101a4a146a444537bf10d9e5899ece5693c72c45b31c78b6368893fd449116a46334931ef23e5a5b37c72febe0373)
(br 97
(pk 8 36 0x1c8273367a5137faab389dfd69fb079f27d14a94d12eba1cc3f31186fbae99cf6c66f8b51678cc5ac46fafb2e35642aaec372aacc794a7e712fa688c541510aff37f8c77b301ef7b309deac5e54a69f12d0f7e9b64b1867492d977fbf175b8d28db5d0ed59431c7cd9e9ac5e232a508cfbe33c76ec669f0d968970485a14af395f12ce589bb18fe026347d6abb19a57cc5f410a86d3f397e98dbc666d94aa4e329a6e46126b76c85c61557a0b9d14184b4a5f0dbad3f037f10bbd0567aab11d05bb3f86f837de958a4d42cff5f641c0a9865f1b7202cdf33534d0548d2b8c6db76e7c38284fb6f9f0dfe6b7599eb20e8fb8d09864d733786ce41a6b641c94ed79baf3c6b036e7cfbe39118a53494be2392ce72a26a0a50362b5)
(pk 9 29 0x12b9c3105598cf56bfeaa6e72d3949b339b5155605ed8bef233ff00707cd7e95e17cf004f346f8c60b1ecc2b8fd1f4aef9e466befd679436b17d358c37d34621e8437d521c466c34d2d53294a8a345eff6a52aaba3586756a25490a9886e7cc53af626ff0d98ded3a92cc43f7eb2ef3215b0135fc70af66d5a6b52858a311be2930dca3e6d9e6871c294512c107bae54a9c913d4cb682bf5559c53525fe1b12ade31ae8776391bdae331b0a70c9f37f6c294297c9f629142ed25574d53e332e9f2346f5609f1fd7af128c5290da542acde2197de696114be50ce53a4a906a56bc9a96f30db2eb625b0cbe0c86bcda92d4917cdf10c8a825b6206cb64732ebe42a553f314d06ca40bd05cc199e57bcc19e7c676bbc95bb39ccfe3a606ad919dcec1d7c67f3bf58e768fc6f9865266eaf4fd8eef4a81790b9814a59f4162b5))))))
(br 240
(br 64
(br 154
(pk 8 36 0x22d6941ed44f946b05bf4c6239110cc5b6c2548001821e96d9e0f5e9e7ac8feba273ae1c15ff5be099c437d144b35ea3acb6cce50783e89d269a8fa08f8a2ad16ff78ea1dfa9ad442ae75eb3c44c38267b6c1347da8bf5cafcc65aff38c2c37d3c823915265ea5a0f7fb51d11aa6b3c8b8e1ae8bf875b51b6ad84139326b31650a95def4244e466b8d60f190b2532915fa6b927d)
(br 133
(pk 7 26 0x19e8479f6138894276b97a44582d58ea540b1aeeb6b415e83ebad45fe1777cc519ea090ddfdb44e15314b001f504dfe67a0fb2eef5bee7a7fe3c83ab5d36c52c3172fc7a6c8f6599faf667eadf2d20cd65dead738c7c6609e79848abf63dce6359d8e5d62a10c59f38b9d1f10d7eca595d213998ad9b74c23a7cdf3f9078cb3bb)
(br 98
(pk 8 28 0xe73922edafd841f65dc64262764fac1c822a33bd05436827f530dc264911d05c431345314841b37c66d422e29ab7fbd83b8c2a1fdcf58d6493f6436dc8dcc559822299baf09899f4c165d7b570d46ecdd2c47865335411be293faa46671d95b63d7ecd3f42c13278e6cb3c299a21a3ed59686ea66a4fd4e7cfe5b0ce7c3f1be5b38e888dc663c1ebf00a0d92119983c52e389cef62ca9c663d65b6225b749fb0cc3ba525fb885423d677d9cef7d3bcc5119afd143cb8de55c1f4b77b0e082b3e3eaec4e749507c470994fcdf5f90ad12d8a9a789885d483fcb8531381f3a10048fc049f96d1f0dc95e87526e85b67a485971b87f0fbf57586a6c4ce39245824d23d7)
(br 91
(pk 8 28 0xf9d3159070f4ca1f9b786f5216673758270db3d8e824122b26296ceb1320b336ef4e793087a25eb2ee63147e39ba8d65257b9f56111b5d6a0b6d95a73b441ed133eaf51396d74b4c52bc619d95e95249eacca42cab0db1dd7ae2fcaeda9181ed1205451c765a2d5b1ccafe65da2f655b20e711d71a09f41f739fcc532b3d8e234c8d43645dd90401dacb6232648ad74fd75bb311b8eb6ed260990c996b8d6fcca1bd3)
(pk 9 28 0x219cccacf66ba89c0f9648eb908b2a643afc6711bd7514fe35230eaa4366bbacb66f93ec538c8adb4c8d46f9177614a7dfaf5215970d82731badece61b98d576d88e1b2fca4324b6a33cf32968532482c454bbcb61b44ecf75a096eb8131f8efc330cd48f5e2a53e461cb05fc3ecf9be6bbbdd674a115f641f3fb3c6f9e447a24935c6e89f762c9959b76d17e932239ceb4c1f1c133eb2e11f3ccfd739854549be35d3e4c9ac968df8ccb4d7acd131609053e7d2275ac09acaaec78733e45313efc1cb2d0ce557aaee02a60fbbd2c6a5a13877e0f6609a192ef4d16319dd0448ae314d94fb448e4f98c52bfdb166eafd04af4507e37dd412dbbd5e3b3ebc48ffeb2e1d222dd116f181fcab531bfae27c66448b646f9c54dccb28259d715208bb3e37d6915c65b078d8471ae7dc6632658ed75fe7925ae45318886d4c6f9a89965dd9866dafec9b674e957b1e37c548d73ed5c6351535e0986921317e37c2faf749f3e20f87a4b625b319c46f0b)))))
(br 53
(br 126
(br 114
(pk 7 21 0x1179d792efd13933919c9f73a632f7cbf5499ebf1f94edf1cc8cc38e53c1c179263c6d5e27302b8feb26737cbf627a22fc8b4368bf8ea73db1dfcf5fb582f1eb49750f102c6f93c5839ad0b6dc7cbf652ff453e32b3ef413fc739eeb6da5)
(pk 9 30 0x3fdebaecc0b47c46334a2da64b228cdad6f9f52437e16712cf19c6c3eb6e379ea09bfdd6db72542cda7127daf0716c9964ef66e667bad6454e37fc786b6dbb569311118df4f81685adfc7929fd4c0fe33c9c5cc8b4e43f1d53359cc2a0fdb6ef44362dbbe715367bbdce2339b44858776c732d8e88c6f82feacf07abb03e7cf253e73452873679bce52a5988c5b37d3e5130df4adbc21bf2457639f3e390e173996c8b656809b3d65d839ad267177facb2e71512ac912cbfcfc09c220f37ddf1d7b485316383dc249e72f56c668a2d231658eb4fa1747c46712565c2a3f0df11e308bf889cebbe99a192ac8e22ae368bc7974473bbb383aefb3b2ed1278443e173582b9eab9ccd79de3aeb7307e433939959c8d64d1453788b8f2cb0b515eb9cf2e3312786dd789fc364fd6c95b67153937e0e835b44775b3d6fa7d988d571c526de992dd93c5bae5763871c1c475bebd0ab5d269fd124bf8da54a275f86d94660ee3ce7a72ad4fd04b60f118cc5437f3cfe1be8abf08c6fb442b4ccf6f4b07e308ae5c65b44ebd5349311bf3))
(br 133
(pk 7 29 0x5beb33e6dc1739683d8467746589dfa3ddf8cabd26d84c62914b587fcc20b38b3c4f0fc75ab6159055aae1dd75e87a4e538a7ecd2964d6334afd5f9c50867b5eb611ece4f914df6382a37b9f303d24423e66b32a2763886b3affac4af3a62df62eecfee3)
(br 154
(pk 7 22 0xeb5ad5afae3eb7c131988bfc54c79be453f312dedb8b53ccf2da62f135116796b51670b3d5fc3567a206da9d594666a843a5ae289c30cdfeb2321623bf12c7436678e0d8d609ac754b11a279236c8909f149bb744ec7535f989952514454904c878c4299)
(br 98
(pk 8 26 0x151beabcfadf5e2cf2d1192c5257621afcbf827f7fe3cb61f96af444c13533314aea488d1386f5c67f946aa90cf7bc522183e549ad65251382b05c6214519f866f753a4296261cb81f5b1b8e77237cfe5b25a2708e3f0df4511cfccf19854446e5afd5f8ce98261bf6fbf28ccb6485b5d2b886a73e2371a273a079fdceff314fa3e822bb88d4b4e95ea272a48a1b3110d3f38afd788ff67ac61cf93e36bd44ec519bda23b2f6708257d732aeae15674a270d8c5fe3738c43238fd9f226bd08f3f11837920ddc40dcf95782bf21628e911ece44e5b1ad6a493e6f9c56767a99fc2699)
(pk 9 25 0x27ca622c75d6ab24fdf9fc9f6281f378d85709c2fc870b4683eb2c4d77bc79e8473ed4134938bd57e5b04293b79f38e3c3942a8f7926bd767ce2cb95282d48d61f3a8dcf3d24843ef9f5dcdccf06fb3c446e629a8d6cb3e399aecafc4cde93fc6470df351f67c97bb2bd07acb2c78dd3e2dba8a199f57ae95dfa21cf36cdf3f86fd31198fe30bb3e6f53453f88efc4535abb1374fcce272ce3913bbf765787e231bea927c0b8fe16e3578372911a349fab8def941bc4e5b62f9238cceca98df5fa4b3e088a07e16a6cb88b3dbb27e846c22a7cb623616ec6fb3c9f3516b42a62dc91b90cb292e3ebd759c2646bcfc2d864b3c44b44b0bb15df5e2b3b1f0b65cb66d9be4942710ab3da25eb145b65111c5372ea4c10da37f0b3249cd7ab3a7e155fd31846fc67396f1c3363b162722735f59d)))))
(br 97
(br 114
(pk 9 25 0x332f6cfa4d8e0db15534b3ef6d55dd6316692d64cf35e89989ba9a278bc72badcc6f3d92c4673469ca2583e7960e189f9bbb1df046d053f68609c1a2baaebf758a76cfa41c5eaf20ba98696936ec8607d8e2567b30da959f12b3ed4a0be9de77c1c5e77807eb20b1f4c15268577a6fc8d3e93d2cb99ebacde665aed2ac31287d5e544673f5e9cce8eb4fb363b13358a898fb68207d0a33bd399d436e932e6f2598bceabc35c67951ac767c1b0f41ec13f92d2675334a8cef7bc8e36c6eeb6ac9b89616153579e37d34bdb2af49aa40007ac2a5e3fe10c8cffc720be9d5a247d941be32a7cc5373e78756375b28153adcc163db192c0009d33740af32363e6f42efceb5f918f954d9ef32675f9ca9fbda7d6f4ed99726739e888fdf847c8f7fb69326e152676ece61d6bc6373cf5761338db1b8faaf8f67a519b516ed1f3197eea230ea54987c7fb3d86c64af68c61f63b2f04bf332899299ebad344cfe65fb980e0f499f0739c737ea933c73bf1d43e67ae655e25c1c5b5fc576eb6b5f)
(pk 9 33 0xdb45534d6ac1f148eb2efd0961bdb3598cdb36d7c51499c514f888cf37f914d63a87eb7ea6ad0df228a536f100b28983e6f9c5357fea3af5675b8f189552077b706dcafa16af398a4794c5c7ce2506f6dc6afcf08cc6ff1be09dfacf9f016457f8a57f8437c0b0d87bbe1be0f69515df25b8d5f866de89c54c463ad45346e29afb9d343738bfdea42c967de6115c77e0fd136d52d59c79e1bed638e9f5bbe2a08bc46be3a9a8586e54a1dceef9e62ad5a9b29de25228df62fdb43a6b140dcc5dbdd94caede6294111bacd6ff3171c154f81b76d937c31ef5d146d30d5235e3a5476c8ffe35fbcce2dd9acca1b952c775bf83ea28eb5c85b8b8d9ec5eff37de654a1d7e6db8f4534caddb1d650bda7d16d5d758073a8df3ac271d2aec363e36731611f132df855ae7990cede7e82be5f9fe37f1e4ce392884cef97562fe5c9ada7528548ab56db67ae878138c46fbb74fc957c430f87508214acf2b886c1cb67ddf177bd8a2d732baedc36e0f77d869a2263ac2bf3573f31486bc5f731098fdb57b5177ca45fdd8f5b73be1eaec2935e3d789eb670a6339b62a63f562f8afbbdba7ce8a959c867320b16cb3))
(br 107
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 86
(pk 8 34 0x1ef3efcf899e9b80749936e4d2559cee49bb6ec1ccf6b6a62d72ffcd8f38826248df2326e9ab4925bb6873e5135a8df08fcd4c79baabd68d5cc752feb9ab35059ae6aaf92ca30813d47cd3e5f63d9e9a7ff533d78b136da273abfded262ec6d4d04ca931389f2914a66fafb769f43a09ad5ef56b8a8fe615a1e494232e37d1ff308bda86c9e9a717eb3cfea61f88d285f10efcd78c335afd63a0af132bbe549fd1f718be4dcca1547d78b6dd3e937ea275fb8f1e058ca8a2192b6d34d6c8cbd33599b1cf3617281cef548e514426f8be3767)
(pk 9 35 0x47e1609fa4ebabb66a6736f4ad3bf8f23f9e3d4cf994d10e7d7894c5442d3528a4f2db77ccf611873f6e9894da3e59377bfd8e92d4614b6714dab1860f0b11c1e7b1486dae09b6d9eec31d37fb1d3c5ae236c2f259739937499a8a2c1d789f16ed8f1b42a33cf2174cc6711b8664b9e36b1ce226c2e493d0bf4db6106f2567318374242f76721579a29248d0381a9acb9cc9b9ac928a491b8dafd1f4d75fcf27d5242d3cc7c388ab4756bf99e7ea63a7ca92331edd84cc624cd81c9254a165169c5fe9ab7cc2bfc637bf81f5d2587ac39fa519f32ff02c577976a273d7e8a42a099ac8a0f8b39f9acb68f9e5a89171cfe92826f4cfb1e633d4978c57684cadd8b6d741128e5154c1338ed896c44a9936e480be3611b8b4d74a21e3f319492374d39a9919260711f23e47329980bdd80baf5f7197886e683b35fe1f9d55e669b8c6a90e94bf423b58b6466197dcc05f9b5bf)))))))
(br 97
(br 114
(br 126
(pk 9 31 0xe773cb9cae6499de654b1d3585ded45fe7398f650179d1cdcb777e93085dfd7d56133d7cfc72365fabc071abcfeb3ff440cc7a50aefda05eba7549b1c36f6d3a45ff7a0099ea7e4ceaaf6cf37f31eeb79a6934cddec0bced6eefc73753bd28e6e900b1e9be33dd5fc37ffc1ee899e8e7ef9f1a3de4a99cca39832a4544ce39e7886f6d1cdd2778743e75313a5774333d3beab6a20605ecdbc11da4d320f0b3b73ddebc53e1d1bec83807e6739badacbd2fd5580f7a5db9ad3519d849e2db733b769f2ffac4ce95e66515578072339cdb65c1c153957aae9f97a4f8b567f619bd7afd6d13760512d7faec93731ce5e51ff0700e1d504165136ec0db67337a4f9c39db07daed89902b6dcf89da28816d5a4cd6eb60e7303413fe389f3a75036ed89a4cc4bf7312ade685abd838079a34310dd586ef00021f1b6e6eb2577cfcd777496363a92f2b79814734dc154b4a93fc4c6fabdbbff8f8d6358577354d977332aab7f836a63a7300e8583e5571b839373c1b54f38e77e414a39bb411a379d3e4add8a93744ef319ac3639d5bf8461b41f32b)
(br 160
(pk 5 16 0x41e77b57bbd64d6c8398b34e4c3412b3bd052b0b03e468db7bf2805ed4c107d5e74e9)
(br 154
(pk 7 19 0xc33306819d223a7ebd65dde821f38c0fe1ffaf4c7c6a7e7784e46e3a698a9818d9972b9d46f7d1843ecb9088e1be41744ef239f59eccef8ee38d0dcff97e461d9a1de306c19d6e877e3d98960e5400e7f77dc87236edc470a92da2ef829aa9)
(pk 9 27 0x7790a627d7b67d2a9afc9f9fb178cf076ecba62cd77cfe75998f61f02f15d7a173e8e5bd2a3e9c6967c96054df4dc82464207f7625d79bb291d6940dd2c15788c522eb3dd8179435ea5441858ac1b156edd6abcff780da5ef1df8f82bf20c6b20ed6149deb2ddb3dd7749590771836ef83370c2b6edb685852367527c8cdd90ce9759ac1b334b3f91b05278e18faad9ea66b3bf9c56655fbbe758a9f598794738bdf8a15f4929cc68ceae7b7bec737b5d8370ae191a9bfa1ec07eb0b6f74152af19dd6dc1e5f6aab03f8bf1e7b417805f341fe382289a3429c7de81f31da2660d6a59702f5d26fb60abd3f93344ccfaac4bc5e2b68854433e8a8eec66379a9bdef18fdb82f151017c10550a4d4b533538bca61a1af1e567ce866746f9377b6b00589a3ed1342c560f8ef03e52364b1dc311b8d5e12b31d8ce7b4a8a4cea0dc111f4fce99907dfe1562b0a70c46e35790c1dc33a886952680b3a750dc67259dfc77f83663c6771b78370b0ed78ae7c8e20df8961b11c03aea0b9c1b4171fadb83f34e439534107f0c761607c866f060571afbdd61e582bd724bca470ae5214a5e19b64b34666f80bdfd26a9))))
(br 177
(pk 9 28 0x7793fd6d7593016bb2ef3c49f5f46976f43d834e72b5e197f2a297433395eb2e0517c190b2e7d59cc56a53495747a7182de6be2b213296ac8f6cd345231b9b1319f7cd762b9c62ebb19b78baf60d0f4bcdaec4332a28fa45593abbcccbd4aa64750d66eede7ff10179d41f65c46a64c8193fae370d70fbcd749977b5db1306a6bb7fc4ef2d4d3eae91bc6c31e9ca2365e08cbca9be0aca190f1936c98afca5ad597c1b9f883a62fb28bee5037cc6f8d9f886d9e6f75bf81bf78fa0ae226be539ff78a8f89cf6e8de663af7a34e52ca7cde953adca77a57b06e0e390f49fcf3bd149f6fbd1993fded4b442a7f4d424f9bfbe1ee7cedc8ccc6f932296a50b5dd72bc9977a9e5de61ecdf7a50d97120ed4bcc18d747f8c6fb2e7304a65d5f2653f6acc5333282707a14a5719fcdf413bf5c6c0509b854d77c67f5f03213f1b2278b8df8ca8f7b67780ec94b9c6b578a70c73b79199e0625e3f32cc11ec1f5ebf117f431f2a6586291b4b)
(br 186
(br 171
(pk 7 28 0x1aaecf77d839373d98d3ec77787f3d91567e330dfe0e3e4273d63ce3eb314370be9f3ffae3ea65a1b9be79b36ed64fa4e43d68bc0ddb943639a1bcd52a6ddac896c57eed80cccfed1359f6d38ce3069f3d908adbb3fac88a3742d3f317f11e62ad7a6294dceac1b79a3376bb0fa375cdd81fef29)
(pk 9 27 0xbe337202faf31c0dce4616b3aaceb42333e675a28576284b46aff786e75b9c4af31486eef83e319eec6297ec97a2fc0511aae7f639988a629694b797b5e5ecd2bf178df9071c61f1be6299bda54c1381698a911f98d48460bfb7214c5f2acf38fcce3fd5e9bceeb805b0d308f6cd742d141e91474df08b858a1d71cd7e897ab1b637ff12d2a7b37aaeff3171c05a11fa1eed908df6ac3771e89c6fedd95e61e3b2414db414a628e73c82d567131e3a29395a0dbd790756ce33895856715b1eefb2aacc7a535c2738b367b9cd71b837828f98cb3c63359eb152c723317952c74988d09fc15e3c09e09be0a966a6e5847467863dcfcbfb38779c02f4b2323e63dd2f6a7e4ce2b37c2bcb8d778f26e5fb34deb186fc573e95df1b1c72fe27f7f64c6be7fb569562f1d2163abcde9669f628cdfe01ce57e7511a69f1000287a6e367b2e5faa4ffc77e86fa290bbe75bff9873d3df4f97c8a716ad4ca968b3d9eef07))
(br 204
(pk 9 34 0x253988cf55a2f92f0cebcced30100ed708e9f2901918cf131df4c7a032b846e5fbb61ca57d34d144e2aaf9dfaf31192c5f06d44edc71987787bc0599bc860fbcdf892dae364f92ced65cf883e73798eabda88540cbed67aa3e6b0aeecfd03d102a1b39bb7394f9bc1bcc57df06daeef799297d5e2bff075ae7d779cd19dcca0a2bdb12cfd91b60dbb68ac8ce1c77e181a530d2cefd77997d5e8a2519df88d5211afdabeb1ec5972a9036b8a43df78cdbe7ce64ff7cbf5f1d01bb447840d852992cd7b343bcdd60a9d0eaf9640bdccaf14c7c06c2b4461e3b7660f6babca938816456ec2ac747ddf0db44e73c0787aefb070d8ad98533e8f90fbb6b80bfac1b0f8cebc7d3a736ac468468cf81ac9a24736f5d9e4feecdb1b01ead8a0271c55211d323b49922f1597c4ab3369f46b294a25c368896b44b3aa602fcc5b9edd9be1befe114946d0aac86e7d9763b44e9034a90b255914b14a907d5e2a48c7423a69a37)
(br 222
(pk 9 25 0x564ddc0afca55f9ca94fa69ae7bd163a554c2f9beff118a4450ad99ac1eb58ee335c1bbe0a67cbe2371acf7e00b4acc0eae031b86f8aec186ea9c21cb3f30df03638be9f669a55ccd146dc1be2ac1cea82abb7606960787fef069dee45f7b14a56399405e0c2baf66dc1959b9eb13f8f3fbacf70e11c8557eb8bfbb0ce546696d625f9953ab0be82294aff79a7d358ea62b759940ce67f1b1c52a7ca973f788eef8cefc2b82c7758564f48ae05ee641d118f37d3e734298fcf6ede615c19a2f2a504029cc527d5e88edd9d46f42aaee479b9dc92c850db7654a7d8ea6731d4addf26714afd94c30acdf59d4da88dc82060586e54b1c96ff55de66f232341a173958ec4c0c96a695414d3be1d7af36ec371486dd3b612cdf1b53474b35f952f33bc151b438adab02f72af39b1cfe33dd93fc62332a1)
(br 213
(pk 8 25 0x13e74c3fea61d062b20cd4d6d6266ae54cf29e1390340555c727436e9a6576ebe3011be43b60dc0d348c5fc700e98be702f1eadaec0dce7f1c23de39990e72a7d1be014e53acf94e163d08c6faaea900654eb9f4ed398eaaf85bce308c55571bee73579e6f302a58b4377797dc672af2166f89be886fa58de1539b0ace994d450c345db31e6fabc37d0b5139e995bb6ac45e706fc67f116cc6735c9602c161e8a75c5f6531fd69b8eb4dd14c1eae7e2e61512b0294d5702f09ae1e2d54bbe12ace40b7f1294f8f9c9fc708a7305e633f1a6af11b5db1793f2a02f4b12dfce33a37d9d572a418c236b565a6fa16d14d32952c73fc671ae6fa117f761141d98f9a24f9cedb76821be4a7229578dcd513a21061d1592b0c86680dfd8eb2c5)
(pk 9 34 0x94caefa5497a2296ac85647d11ca941c307bbecbb3dd6e47285ae0f86ddaece6148ad8f6b9cec82a95748299f0a443b2edd3214eec95256bbd5bccca31e5a18f05e2b39a0b9253a8f5afb6d766026af1c1e7c5659707d7c754b6612e88beb5aeddbcdab598f89650c997b4e456c727885605e7de75f14a0ab282ef83c4317b6708eb5b9e2fac9b44b6107d28962d9f10d05641e292565c1f7497fbb03ccbe6cc61afa7d4c1efd63acbac6d9a0beb59e8896844b8f9d33f8c1e8d8251bef3a4744582548dad14d4aa98dc3319df8a87a6f11cb43bae731990c39dfa7c5276943c21b9ae4bf33cd52258a5ed39d135c6c825f2bb79f1830c75a1539952efa68e63a54b1c96f35e83db46712f392f2f580c6e6529f190bfcde460ce0836e8b0c2e231c8dd357e61eed9f3fb66da125584186d839f8f9de4aff6390aceac42966b8d8a58a7f)))))))
(br 107
(pk 0 0 0x0)
(br 86
(br 262
(pk 9 34 0x1846bafc190b8c2a9bac8862d6b1977602f034aa6929f85f834977b8d670dbd212efc8c6f9943a9547dfa954d9ed46bb259d77ae9d48a1bb386f8a79e7355dc0049e2fc574f94463aef639bce46205bf8df6ac20f7a99fc632c92fece5fa56b8e66577d4c369fb1ce549679ad5eb44cee319d9ecafb0dc67177d7f84c42efd4692c4744e54af13e273499372d410d89fc230cfd2b36ec11cdf0b9f29cc3654bb73e293639ac9bb50df1567925fc5a6aca2552d9538288082ec572139a556c15598fc6b9c6aa6c7cf20708be990ace36b16d8bfab2c9ab281331ec80e7180b6ae704c6a8fd963b6c2ef563505e3ab2be259d14e3d79a1940d3e89c3f71a7e22ad8ce0ac74116f7cc7b19743f097a4a066363a0ad73fa0732df8d706b3c98b48a0f15c0d8e5f63d03d92c96cc40bdce1c4fc1e928765c73f892e10ab3c84d71be54a6a072288ce418e96022fa58d73a89c2a7525a071beb66d86fc7fbc4161c6a4d83a27679bcf946f8dfde397692b52692d24cc0d0588d46cc365f3)
(br 87
(pk 8 19 0x44ed666731becb86fb283c849564bf6a169bea6c77987e42ddac8ec3885065339b0d8e8a723fc19c88c2b4a6b353bce9af13a98c7cc3a6f748e61e094d8ecb819fe6f96d1387eb27fad1c96d1552398e649524f44ee35f8cb4c0c9b8e65f37c38e68a22a531c8c9f9df8667a4e53aa09be53493ab59f21c6f816c7595349351cadb7f346866b5c6b26abe2dba87e2d49379186fa6e378df35592b0df3519e95a8732e0d2dd)
(pk 8 22 0x18e1be455a2fc918f988cfe81d4cd43ab79888601c75ae15b766af613cdef898a9a899e409bfb1f3e0a98fd7398339979b2e6bed9f1548db3577c82eb8e7563de273e4f9d56e4c6f11bcdab6ecddc6c4e47c3f3535dad834e4e6748df1aab3b5bb4393c1302cfea6654d23fe66623fc6de95f1357c73cf7eb6ddeda12aeab2982ccf6b07eed0e88fcc0391397dbc5f02c05cd79bfb51a8f28fc677b68861edae19fb8386c82ebb8d3649ae47f8d34130a9997d243c35b5de6458fa7ccd6df8ccbe43f1855e62d833793fd45f2298fe34a1ab07ae9a4176c432070db1bf481efc9fa289f44e1b1dd738e556c9b672bdfc7f2a5b65b4d2b05b66efad4fc9e21b2e54915357eb398cdebe334a76e4a935f9bd35ad9)))
(br 82
(pk 9 22 0x924b01cd0dc19af25de06e0d880c86036b59cc636e03414a49031135f018a83663e6719d01988e895cf5bb8701813492d79af80d08e293c6230168a6ec6f85fe77b0a6ae88dc64a825d92c77e8e7b0e0dc89925c705017dbe71b197e7c1b84fad5fa64afd329a94fc1ede8bee960e2d128dd9fae4d75017b28e60d8ffdb443ad32fb598735a1e80732a7dda2301c9db0cf5fa67927826aad85b6712a58e454938c8a3e2236f4b1daebe2935873d05e2a75c8a5f59e4836e60c6b83dda07298a260c5fe3389fd6924be06875e9cc36f3658f8a605af8becc661f91cbd549246c66e624dd81c1945086f302f0dc8a04e4f197bcf124c3b1a6d1297c8af3c20b95f1a96b391a17232ea4a7d8ad82a2f87eef4d1b0a89483f37a58635f10d52e30962a746b620ee1c11b6bec78ce2fb2e81c3f0a8bfdbb3ce4a7de0b0df048c1b5e857cc61af8e9d22314b9b5)
(pk 9 30 0x10e2d57b327dccb38f1149898ccf1b8374579af1718678f2a436e33cc9ad5b1acebe301826f2697f6c6027496290633398a53e1f9abc79b7deff2f98c198fbcc8772c7679f5ac63de7aeef02695ab71a12988aefd7dd8f306823a1e24b500135b733639bc2e5d2fabc9609c2e219f8ede91f4535d3fdb1ae339eb4c1bde2c1e49370d976ecd6af8f92dfe6f639988e57ba47524c6421d4a53e300bcf398fc9252233ba46e25f98938682c461b5bcdbb41532ff7b50be59d9ad7338e60bdde82828bfe69f13ebfc6c1c2a73d8c5ad635c759b3cbe94a645dd909ae4a6321499c46d556cf63b6dc6e23064e6db413798a0ac31ccdaef33dac82bd22fbd8a4464a3ad4251283d7217b6e5790b58b4957c5fc1c6b8ce832709fd0383a519dae36bf5cf6483a938f066bedb9fc366781b09d29237152462dc0e036d86dbb9a6da6e2a493b6aed0e3432db3119fc36c76ed7cc2458288a5f6db18fbe61ec74643a57afcd118862906e4bcce6ef415fa36b565)))))))))
(br 125
(br 158
(br 126
(pk 7 19 0x24dfbd4445f9ac9833587545e5572f2d9fc1e9be490f0e93cf21f945eaba5e7d00a7f351bf843cf9e9a83dfee725e544cbb454c4708a2f615b0eb903c56ffee7bdd2bb3dda96f43618179ca099e49e39a66b7b5843f75ed8c712fedc887a89c792ec2ef457e37ce7dc2b7f16f2e099c49e99)
(pk 9 27 0x3a89c808cce11c8dc3f2d983d373a4c5d93c133f83dae1edf70d5d925d5178156ac524b5dada26d90a5eb54bded03f10bfcaa5e5b1373464cf8bac6bbbdf719793af488a1b32af07cf747cf341c221e76e9274d1e9ed1d218523ad65d07a7e0f9ac85759f6eb4daac45ab3576d034216dabb6393cf207c268d5783dd62262224c7d8b74d7ae5783ca7417bdad73f8a8d5a2f7702847b72021504cd62a28d3469d6e0c921483e0f0c2dedb0b443f3fb5d865608bfa34ba44e1eb621c27b1ee0e4c5b6a55f6e6c11517b6d083d26d117625596dfa7ff773805a1c33475cf70aabb2ffac43fe11c27b9586f8c3decbbed363ac742bf724984c7bc6b9cbf3c8771e4d846fa04ff24689d81c1b8188d35484de3936370ab0abddeb24c6222181db637d4da223a6437da29375bbcfec22b2688744b63456e89c6fa9927340cfa750394d371c2b39ddf0b8df40f55e1b500cea8bc62abd053faab7583a0e075377b08af5c5b0f1f149b08ad866b24a6999f))
(br 113
(pk 8 28 0x7e4af5d66ad702cd709dfa48ae258a8974e3cbfd9437dd79d5c2feea9de6273fd6c1875dd1d538fd364d4b3129da8df7b16be9ff4cfe4f0b537026f27f24a7c13ce04f717e0d36f295388f274fe5af327e88d78c5a7b2b0ad266b3e85432a7a064aae2d759f58cbac529b52fdfe1f9370671bf8eba6b73e2d81feec3493e8bb3e56689d18b52f7cc0fffcfa1f1fc74ff1fa33bda12f5fe31bfc19ffce1b82af61d3cc93adfcfa3fb2e823a0693a6a9)
(br 104
(pk 9 25 0xc716d2707b1f6d3609e1026fbee7f958d63b342e4d9f4aec9ba5474939a62d4c21f994a938b2e6b4bdc98cb4978e9124d8a0e7bffee1544e0f15a698a73b54a3bcd64dc1e73379d7f8264c98529fe4dc96c64dd72d3160816f0c9768883c0b6392c9b9acf223a553505aefe359c8550419cfa7165d3482d7445498e4a5dc27544e4c8e9c8564ebf416892f22cb9ce98c7bf24cdb09949b889fd353c12e11ea5eab9a96c0b1d2dc96614f37c4afb739ac0b3bf2f26b525aae4c989ff8c7ffbbad0087f35abc0bf71596c99618e85db7367d0793ccabf4d49b5d8e62a12271d1dbf42f31b6dd6791be1dd161a35cf74791be6a89dec3a2a639e5c704ba37b5224d6212edd30ea68a5ae7fd37babc1f094c5fef2746b5ee9762797885c6fe5d7ba9952eb49319ac2ab644eca759a25da0a99042649dee794d61a09683e099aabcca5b23a4a59ce72d14d3fcd83)
(br 194
(br 50
(pk 9 26 0x1b6aefb75f3327d63c0da712dd7e845bcd682d465d720fa84abeb2a4b49f3dbbc84945d822645f4df0898a5a9f875943f722d3c985290bf8fa73e6bf1df364b7aa273f826d72d5f8e4c245de4dbf57847ac65e736c6b2649e11cf392f1cd136dca6472ba5a6f8eafe0abcaf9ae4db94a6da10eb7ab457e4c225abac6a916826157ea272a5746fbf0bbd48495f7dc29251327db13585d6f9d505f435bea86eb0bec2fee4c3b61bf0ad31ef41fb51e5b68225c3fa6105885ebe6f8393a62e3bedce37e4c49bdbf4c59a3e2979aff8de664b5fef3217bebc93086d95fdca93198b45053e717f9a913b2c9c7f1524f7e3d47dc2be01dce4b267388771dae9f77d4eff415f994892f25a7d68a7d1114a24ebec2d17322fad04cfe75844b57cd71d4e922589c233e7d399f9d6c2926537e98a6d5057e5ae617f444c97ce528267177c0b1fe48b699a3ea4263e3)
(br 59
(pk 9 25 0xdb311f7bdf66f6188e1e9b71391f0f019bc6fb4609323ef98222a7435c126519db78e0fc523aaf07b1ee83ad5e67d7fbf4f2bf491be06d13ac7efb9318489fc9f4292e42fdab08bb04d6faf80df677c8cd7995208f5fb9b73e7f491bf4cb41d3795e7d774c33e4ab127c8b9c54d3831fc4544d66b454d8ff653adc229f7b0f43b13de9ee4a5fcd25e44eb23ea78e9fc25f92b1492267ddfc3d87a97fbbfc3c2503f730bfa7cc5f51ee22cdde6af3f92b0a7eea10ef979e7fc44de53bd989ad263da10efde88ff114df763cfed11fc3fa642b4979bc74df17ad4bedfa3d9d0647d35fde6426b16c9e3d71a2f7b9d4a98b44df3607e4afddd3f9f61f31318356c63c9936987a37cfe5498ea7ce2f899c77d3ac756e069be271d7bcb3e13f25da6aa6fb85e2d7d90a4d87447b069bc997d87a9f7ed3895e6e4eb174f3eea67b49a6b5c5f4da71f98a1e83d25cefb2982c6fff87be10145f6a9f391adfcc51bea7227b9bc7f7262ff03359b3ddfe202fad1539ac6f9fcc56e7e0326b5499d46bb6ff2649fd727de46a1f079bc06fe0362847d4e3613c9bd3f6383e5b5a0fef4d19b1bef773)
(br 41
(br 112
(pk 8 26 0x43db17689cf674353b346f9e4fa2ff38be9b0ff087a61ff01bec7b9a0283f1d5481e5c70ab1e0143d44ea7c254d326b6d697a778f29d2ddfefd44e1ebedcfe607ebe0bcda270f4a97381601648c679ff9e69a89d36bf77a338449bafed845f4b524d54d2c9b1146a27311e47e549f42ece8df4a0a9f56c7b57d25e609975a9359320c2a3325faf3fe2716cb49698b64307e79799bd521eeb9845fd76ad7efb25a6cb650dd64af3533ebf8131e63e2bb1d17df4c5c247c540c40bfe04ff4c223b62f9be7f95dcd31d37267f98e5b267d54924161bc75340b258a63e7fd38bf245f153f87975ffd661345e93ba37a59f7cc576d4db6a413a9dfe1ea4b90c2471c3f00a89d1aff2a4b4ff4e7e3973)
(pk 9 28 0x12816c6c29f132bfd3f498261d404bf1fb1dd64a2edab06c230af488be31efcca7955d98e4ab38bf42297b92fe7e4d6393ecb4cbd7925fd62fa5016655fa5b50be9eb4ba9fb5d2a0fbbc3d7f8452c06b42297ccde252092d6a7e9f35e5e2582c4a740cd4df19494eb254693c183cde6b30bc8f2b41ad3785bd21b73500e41fd3a7587bed4e93b9d371c499d25f9984df4be4984ca6a4dcd60f9892ad8d737c9689c0b4db1d3e7c52761a6895f57e06739f5349ef363e4bf8ca5fa68312879595a93720b19fc6fb146f739f11d25a34c4f2d598ce4eba68ce3d9caea98e96a27bd23e05b0a36b9dfe1fa4af4f20f6adfa2a75e12d94c0c9ef377c0b38a7cfa637f20b5e31d7c64f15d4ca61ec883314e35a53d729b9826f3f9ceca04e6f96c6b9b73))
(br 160
(pk 5 17 0x1c6e3fc45707d8f04069ad4ebbd1ad94b6037f0ecd932d76898a37c065bf7)
(br 86
(pk 8 28 0x7b093c732c929df8da9a175f31b1e4d7926e221136ceb0ccabd25a6d13a4b1cea82664fd9ad47b413cc9bbf4968d5fbfcf244c41ed6399c2657998dfcbf4df50888fd3f318a6b563cf3db2ea6e37c1925849a449b8e7cd09fa5f1ecc3fe6fafc4dd85fa06ef9131a6ad249fc726fbcc37e997e0d2b1c574fc02af85cde4dcf5fd17c3cc2458f08a5e6f81e9315045c82cc77901b4dfc79919a2d4a0633d42328df612563a6b500cfe425b54c794e93596b18c38efd02cc2c631bfbfcb7365d1d27f4cc62037aaf89cdb01b1b1d5e5a89d36963fb1cca4240a064a535a2d0fffcf25b54fb84b4d065b089d5361399d7cea26915a5fc9e3)
(pk 9 22 0x189ec0df6145feedbff26dc9fed63dcf98e843a4f63b46e82b8ab143dfbbcd5e1efdc5591c62d14f9fcf28cfc632bfd85a80cc3efce49b6e99693607a4a6d7c1d5ffb05b7e0f615f0aa780de49207ce725329af91c7901abe23c2f739c4e5ac92c517e7c62d473a6f1d0cfd4cc57fc9d2f32a6dfac27f61969529f1adab8d8f57942a440fe270ab2dc969f278943530b82abe0da73de9c0b4999419e584ed2179bc9e93313c8c69c85f857c7ba5b1f9cc285e95014444b68fe92b36425797e7c2fb1c7ed4db4df305c9ec20d3ddbd1a0f689ef0bcc62162b8c3283a63cb6da9ee44d0dac6656e3ddd22a25b83ccaaf2fa4b8c5f6a9f17f095ce89bc2fd7fbf130cd0f5f6e74a98416a731c3bd1b6744d3abefd394d66a03c33f80d8a13f1e49e4bf0f06a3396b0c1))))))
(br 86
(br 120
(pk 6 18 0x1153610eb0af976697b4ddefb37b0ca6969e5ac4fcb045bab01c92d83b35ce05bfc9689cead4841e35617925)
(br 239
(pk 9 21 0x30737d6f98074c8aab16a6e6b08cf85484c272a6ff3ffcd28450515cd307810b57de65b37a6cc5952d0457fa740f48917b9c4ba602dce2a5d425fa0207ae45ba6ff53833cce5cec4f32e91c2798e57cdf17cf3224b6517d840d8c22f679b1d3e5f4d995ce89c0dbc9a37c0de47fe14ad41be4171c7b7fc2db71fdc94dd40cd46ad661ff15ebe750333d2fd315dbf399aac7294a66b349b049517dcaf59bd380fe11d60e5a6b7e8546f9fd34e40d4e1d824bf303f0324221d4ae1312510827360bb54a5e6f3d98c549bdb2bcc772ef6a1532acbb1d2f31eec0802bbd4c96735790cf324da92a2a73065d18fdfe6224a79ff909e734a6966a6860c35ba0fbfc0b26e1f96c0c2b26730ba6ff126c6f72cb826635310c6f25a9bce4ba81a931d3588606e027b0b9bcc7139845b2ef98bb73c99fce4c2c472ca53314d2056da4cd66f6318cdf1c878d7fe39b081f313a9ecde1ec9ca71a61ab92c1e7f223d9bde4db39537fad5f1c83dc27911355be4a39065e9ccd9372610d6e5ec4e81a7f7)
(br 230
(pk 9 27 0x205fede9d6d57fb97a2a665faedd13a6d0484f2e75f84215f75796a6a3e0c5f9f20bfcc4ea5b2587f8ab06b45f757a404544c51a1fa5e4d63edc11f30df93bbebf73a270fdbda82b2ffb976617b9e64984deca614a0331b0a7d7e9a4a9e41456e645f6a9a17c85fee76b9e6e8ac2a9be65e9f14b2ae9f8e79889a0a7d7e06fe1134d8920627a7deaf8e612ec3f3ddfcff4dc7f7ca4953abd97548d692073e1d825f7386a84c40d970fc3d5f9d46b852f47dfae7057fc1eb7c560b0c23d03dfe54df0df6126eef8ad365497dce11c73fb0adb07986494453a3f8eaf3a9a994bd9b3dfbe9f41257fcbe1e80502d0102ac3f950355c37c0d01114f7217c63ee1a2558054f92896fc4ae44a446fb2e7317e22beb44a5f89ca7822a594a73283119e697c6f9347ee7612d92da8ef3a4f7d994940c3d2556c9602cb6c41eb90ede80f808762713c5d8d70bfc3d82144965b5a393abff9d3)
(pk 9 26 0x74ccdfb5afcea62404f6ff73b940b09e495a994b42fcbcdf3ffecb6397f01a78c64a962ae9fae13dff7ec32427a5865a64f05a4880e10513a3505c985d6b27572aec67f04ba644b42adce5dfd318df313f83080a5b0daebd2f588f44b1bffe07c5155cfe407efcc5d3f17b27e1732c78f52d5f63c9e4af3a6720592cc63fdf819764bcc27bf98e9140afc7e245fed5995a86f8e82654afcb67d3689c6dc9afc49fdf08ad2f47c6bff8e318df4b3beb6351f8bb8f2ae1be74a7e35bbb6e5020f96c07df312055f8260b1de5abe9e7981afd00289cb536ff63adf47c9e2d8043c4051a625a33d639a26fdd6fa696d7e943577c5ff74d9526504f08339fe9ba689f6ac7424bfb724e9a94c7bf18e4dd35687934187ef6155a690b192e12d92d36c74f969ee0dfc9f1b7faba1ed575d93c217c70a9c2058da0f7f36d75aeff25a6c840b1598fb9febad4f3063dcd40c9088964f62288df25468564f197cc131b70836e1115a979cf108ad3a27b6c19856cc293a7c6d7f36e2725e1f96c96de93e5145853beb59713e6e39274fbb74d65c0b05b634899524c74f09b1a0d017f113d3ec51381c9d395))))
(br 203
(br 50
(pk 8 23 0x3fa6d347bbd8df264b86488816ff18ba237cf72549f313495534c11614a37cacef6371893ba9b1bea6650d1bb8f3422c6ff316a253157bdaa72137a27319aa6d2c26b52ddb0c7df7ea71cb58d4ae098b4d648d7d1e3169a9be397f9f0d71c92a97d2fcf77bdb799149cad972bf991be1168ad08b986f8aa9e98f6a7245acbf18c79cbbf4da9b674abd559ab5b6f8b4a6448fbdc6704699acf97a4a6a72099bdc6ef8df02d24b7fe2512df96ddf02c6f987ea92c39b84cfbbdaefb0ce2bf4fbfd4ecddc6c6313bf6c958ecba3e6dbd96bfdaeca63a9cc637da2fb3dc88cad58f7f96e4c1e515d3fc29271a5357d5f)
(br 68
(pk 8 24 0x8452a761edbdcfe6b36c3d36656101b4e97bdaaf3e83e72711d15c443b749679b16a3595f6e29538262a2bf3583cc4f67f08a7a6c1f3eb08accb34c712c8afd26abb44fecdd5e0f8e995e642a914f6d7e7f9f3dd68db4dc73fbf40b7a83cd4f74d9303cacc7ff1f53c7bc9d3f4c652783dea0cbbe72479847bf07c63dcd4dd9b3f9c98de639d3718629e7bfb2ff2e7bc145711f7f5349b8c9e5636c8682bcd94926f15da2173de0afa6881aab316a7f8de09841d9b8553ef692f3329a813a64f39a75f)
(pk 8 28 0x53af92a48d59edb64a6bee03fdc996f5d2103b85ed74fb24c2b693913bfd8a3e2f7fb17dce39758873849b96dfef53198cd98f3e24f1cb419840b213e96ea749f8c933dd6d307e97b5444a31f7c2c74930d32fe4cc2b41f34626f8978c7a67c29bee061be85c60a8b1b51afe97f8e4fb14c7032123e997f12637dbc0d34b70f27ce3537b816be2a41a4d89571d359b224d969fd4e04edd74cc88e5df307ae4d4841cc2f5f40505ef399b74cbed728bc22b5a9068d5ca5b8ae1729be846ecfaf45d97b13bc475d35216baf57a49a6badfd845277f9abdc858e06de2d35810bef60605bcd8ea6bd2dcb69b4e3fded2f2d264faf301d35ec4e1698c87dcb69f3dc1884df0bfee9f5f95aa4fd930fe5bf79bd1)))
(pk 8 31 0x36e00fc16179d6aff1da1b707a22501c82b93f872d70a4c62a129b11af98b737c7c79c3b36a710c083c37d2f5a3443a0681583a338dac73caf92f6e62e002fd3949b512e17a8820c1f205499992654e62a6b5dc007fdce17dcd5cc2b4d135a12996f98732f37c37dfc88fe421ffd8d56ca6fb4da041ee77f8552631418df2ecbd0310a2d625b96d75857c9b4c1eaed9c5fa71ad990ef993ed78c1ed6e17fbb703efdea3ebf8df03539217fd4e94f883ea79b283c6dcd3f8bb7e9e41ec6c33d533c7c6b838cad61f64a04e4f24f31889fda206b4412d61a0a811132d33d5364a7c82d649ccbb6c1efc825f66ddb64df53fa49f583afd3e2a65dcc92a742176edc9e725d82733fbfce565d4ec50855d3153832107c035fa6926bc7df)))))))
(br 107
(br 135
(br 152
(pk 8 26 0x7fc15d3d71c8483af6482d6632bd773c82fe6512ad3134c8876ba0d90f8cd9feebd532cf18df1b6b32ad45d4a12dd95aac6db37131cd400b35ae5d874166a6e3556717bf7c338738932d7dd8cc9a60ed4b50026b32e471abe32a5942596b96d392bee687049bbb77d5233d52873fa275566b7f96d95609cf2e3264e2f72ea181c2f78ccc9f2a6022185966e99be55a986f90b52f59e2ba9aeb2ae0721687c79f)
(br 174
(pk 8 33 0xf29e4c61071b4b494feb3bdb1380c8eef227c5e7133e68d53c4a21a99eff28c4e0fc727867c4ed5a0ad4b6c7b7961f7718da5a429a71ef934aecdc2102c5d9e4d4cce26315c1e5a0e0717acf18b7831765a4f13c85d9ed0b07548959ac1d9b9524ae7886e33d9bc9acc89f5d0393ec9039ec7b63be94becc38d5345d9534cb7c63d92154c2c3166b5f7626aae66c785c5b9bf9efc4bde31c7f8eb8516f01c0e4f1ac2c62d496ec8070ec04cf2142d9bac980a516f1e7cc78ff0edd80d99f163b91bcef4c90f2f25a6c10bb1e4b6067f768df1da8596fb9bc94c7bbe9a00fee067f216fc78c9e7950c85bf13f8dfdd8cc4ff76503dc8c1d95dec27335a6b50b7b32f5f)
(br 64
(br 240
(pk 8 26 0x3f894df3b7a67fb90df424d66cf2999e5c5f59e327e426bee7fb1476d0bb5f76e014b24b3783ebd5d2a654ff5a43fa803b313fc61e37c7fb34f98c6f9ae78d64ce3792c8d57d138c552cf6538c74947f6a716ba11ac3b058a30af8beded7f72883b04993371bfc6abe0f26afc6636e63b563c9b6f96c1e4d6281fe313fbb97b23349d5221d8e66cb9beceb88da6c735b6d3e67b363d67389761ccf09c9a9f67ae92b52c879758b2a2537c7917f5d37dc3887ad859649f62689ce5975d3ab526413997d70ab8cb3ed997711bd935a6bd5b69fb5da8aaede95be7907983bd598beb4c518acf4b39e2fb28cf7dc66e0fd914b3f8c657135167aa43721ef8be875d09faf835572db6c1e729fd67ba4b2a52f779085d9f64d61b98bbb)
(br 251
(pk 8 27 0x31afecaf8c7ba5d9f3ab50bf5fb26b32e2b8394dc6fc52c85a7a0965e41e2eaffa9c435dda16752b27d097e35873f9ad0528cbc16ed8f9e71ad5987ba72d59e57c966f3583db6352b17d681efe03ebfbb16b8b3cca43df16935a95596f1b6d8e35dd994ea719bd32cf27d0ff8833432c50b725cd12f3ce4689b43b2cfba711df5f5a8267a51cafd8acc9f2eebb763717cb2badb2d27b2e421bcab8d04eb1394c93afb3cde07f1e7133e083c256c9d04ed72fdf8befe67f7c0dddaa4c4c9f42ffca965c794a5bb3dbb210dcdf13f42d5e32be92ac66a9acb94cad675f195ac373921f7)
(pk 8 25 0x216ba4b16616ccfe5a395a1fb8a925cf2ed54452159659bfca784f24ff3f3d2aaf66e89ceaaace272433dd698cbd6bc1c4aafb29a1a09cb1482bacdd13b3ce3c612ee9be4398864e930142c9575b710d13b6c0fbe9d4979608bf85c68cb8f14b527e67dd258d75e8d2cc2ce5c6cab149d47d8237cc067cba6861f04e03f757abed7655dca6243b0103e992efb8bf3f18a53899838a92fa273f8fede72d49913707661458a6266f913ad27f8cc29a636d9692fb81b047d24ef79a62bfc82e4834c992ea365493aa46f83c37f8d3e5b0bef074d6a94f8dc1bac9661c562a7dc946af5c1dc68425af896c4e472e96a52f17ebdb613f3c83cc6bf6504b5ee2db398a41e317c27ba7bb2ea9149086fdf17d0e43d90dd74f24f6797456841e4c98bbb)))
(br 53
(pk 9 25 0x42c4f4b07b76356537af8be37db6dd9d679085acf146df17ce95267c9c138b7e4e4a28b521df19f17e27309fcde870c92ce34f3583d9e6521ef9c6379becfff16a16cdd74a93fafd1386fcfdbbd70d4957f1ce31be4cac8dc1b53fb2ef59db6ddb5ccad5bfc5a373883cd4becc77f1c6d319957e716dbfdbb0dcd58a42c85df9fd9e42664a331b8ca4f250dd9e2a50ff90f8fee198184bdb1b90fba0ac96d4c83c6339f1326f894ac23f7e16c2655562b6386e6b20a502f19ed897ee63af5c7138377d2ca17796f92766073e71d3109be746b1c8dd8e11fbe85b50179990b93851c71af7d647311ce54fdaed8bd7b8992f317371fcde9faf6ae42d64661c37dee427b9afbd522e98a652157e7e20d0e9f1be36a99d10b555cb697933bb0744f3cd3cdd84a6566524fee71ad9a82e39cbf130ede96f8bbd765f85d0e4f35a5e859a82f3f171b931324f2fab9ee79613f8bb2274f0797a56712501783596f31cb4941ecc0f9caf5975337c37d4d7e2b5935ddafc2f)
(pk 8 20 0xc58608cffcd642bd06f96a6f7a09052cf8cd071c2dfc4e7e9bdccb92737cde7f41732172bdad7ecf54862f7c4e2ce953fba1be25b7c85df7bed83b04c510c997b8274a9efb61d1ba07060761e7c6a9f7788f2a2567c2727d0a4d5b38874cee93e561585576980d35520ea1db1ae38d5b6c5267765f96d3576db3b7e658f0b6e13fd99fe1e6f1bcdf1fd8c576d406e41bee41f7e257f7c0f90cbdf7376a944eca02f6ecc64fd983d8f4f13cb4e56facfc62fccd6b8d270ab1e7931b770b05594e7e37d6731aae9781fba07f2e02fbd71a55f)))))
(br 115
(br 126
(pk 8 21 0xf23570b0f60e65129e451938955b485e740b1940721605eb6329e60a1339affd690bc03631adb6b4f30b5365cf63b843fd964e06255a7228836e10f95185941efe30c2cfe564b651d2dc0b24fee1be54a2826ddada0f1513c9efeae33d4759721656794a145ea3ca507e6e3cfdf5d9eadb38b56e33cb5d9370ea5079fc178560f3d9c5c6654536c952b7f92f1ead22027652db5d3f5d42cff064ddab1767f3c8fed5b63bbb)
(br 146
(pk 7 23 0x12f1084f1435ebdd735de4d41452f79bb15655fe93761b9bc05ca9aebb05297f3c52cb647ce293a9f192f7312f95726babd6e216bb0453708cbc37058456e2df081984970bc19cb6747d2db767b5d2598d1f614521621734f2f55c764e06d54cdd9b5ea42d852984074107a28bf96ecf0670781e8a5a33d2c0a078727e4bee89bd33fbbcc057ac2fd0a9adbbff)
(pk 9 27 0x2a52894fa3510bf13425a0f859e68a35aa890b3a2515bfe004b718f79aa50262bd4ca3a63d1f55694f235ff1fedf62fc1fbc2b1a887ccf212aa4863bde4aa6e79ad8a9ff2897acde9c03f8f54a3e2b7a98a0f2d3986eff82308ad14752a99017896170e12f7a09da8117672a7439149971047799ca083c56cf32a28a21b96ce63a9535db0c795aa4b6aaced35b178a982d5a4e8f9e5c6db49bff5cab855984862ec2184e5b5487aff1592b7a4ab29f4954b429fb179c4951d3911388dcc56d932d74388fbb022c2f6dbf5686683b44d2a63259c94fee0dcb4c6ba651492c1e424aa910c7435d9e95201c3e4b1d132e57a21bb4f60dc9601c85e11da64a83e2a75cd485a5a98eeec4555cb4330e068f23b54fc70b209da0bc830026a16e16d649f6c653cb0b6ce698ef98f6a6b7063cc0f92c99798e9ce8396e820ce0e07)))
(br 120
(br 113
(pk 5 9 0x2dd3a127da8750a592ecd762c29af75f6f3)
(br 126
(pk 8 24 0xb207df22af5ae858164b00cc7270af7ce2d71d35d687a1438b909cd710542e4fdfba2f4d3019692c9e05b0bfe085a707ea2ec15e65e962606089bcd97ba09dda415972d62414b656fc5ab60b819fcb54ef51d3ca501fd92735997b21d0604ecbdd2ee1406bd22874e2d62145df797fcd2ae630353ac90b2cf7c066f939dfbf579f4c6145fc28a53bff676934e976415e72b847db435a565d0a9fe95d59cc2572c4735e9f402aaf0b22390adf6b215ad10d34b64149572a7fa2b08bb24eaecf216976ff3eb0a5fb915e160ac574a8596cc78f2c9e475cc854e26357a55ea722bef94fcc7326bd5ff655e734f838941441e9a75857d20cde5e8369ca75e9bdc8e488442af5c1c6f067ec44963c9d539896c5582f)
(pk 9 27 0xe8ee7bd4b5898acd61d4a3ec1e143af67d826301b054e7b3eae8f2bbd2c6bae8883ab828dd9529d08963abb6406843e774a198cba7479dd6ad36547b5eb120e154e0c42d7be2ae0c74d6ef60e2b21713cc75652bf494e11ec9754c2be79b83d869995ef7cb275f4abc99778ac9627216220ed938aebe9119a6f278ac846e6b8b6ba1ac29aea6b3849e6ba1175ae1aabf9894ac3dd5c4cd907a9cd03c94fb0022ce267ca40ad0d340bc44a198d9e2bef957068dd1402f7a9ec8a8596afc942f2a3387aabb0739b1315886b305c80615617960885e17e203bbae411ba54d789c0ab0bcbe62396ebabd50c459a30c14c8a70684bd4b29fe959ff042d8d92d9a868f2a6966ae42eebfc11310d64c677b5538ae8143d9520b852f41784d293125e1ae7887b2af606b5e990bcd4c0459bb9b8ae5e833d88adf53413a7f936cbbd0413888574c6e1d3f886a7078ac3a2b10cb41e73859de3712ff817b074122b99f)))
(br 124
(pk 5 17 0x6efee091f9f112eff999b6ca417fb988ef73c8ff72569a2ae971e416ef3c82b725a27)
(br 100
(br 113
(pk 6 17 0x3febabcb603a0e7d9d2ca59c4fb54809efcac9f53f79dee68213ca55e710349bf5ff361fc3bdf433457b1e09cc59aab3896d854d59c8605eef3)
(br 121
(pk 7 22 0x1df2f855964e69f9af75aec3d1457a39864cd3f6f017bd97d5e4b1cd6c34870657cf29342272fcdcd72bd7a2967b0a2fdd858530e5d4fded579e517b0e1925bdad71d737c4c15b5ca5043e2cb98a485854f9efbc96ae2ea10e7aeef25943db0c5aebc6e77c5602fbf25f73befc426ec3df875e93226e516146d35abddf314bd36cc5db1c9e0f614fce6060bcf71b894adc8ef19f3)
(br 104
(pk 5 15 0x66d7032fdcc2b827b12ab6a0a339b10bea4c67de6dc02631153)
(br 221
(pk 7 22 0x40a5642ba9b316d8bb36e681786fabfd2c789b7e9db661c43cd995c828c4e992fce4738f43b5d29b7e636ce64cb17aaee5ed2dd4e629fb0afb3047731ce398c5289cc74a9a5b8e66c29fd2a7dd3f2a7d07c81b2c796e2554bbe06724cbcd13a08c1d99cd7c5fa6631cc1f4e05f2f102bdd2cbd5b)
(pk 9 30 0x4db070f69b977fcb6bd08be8e61d234c039fefe1d6f0e9ad4ab7fabcdf8476f9987370e937779cc03a78f96c8c20bd4d9b976317bbe3b2a05e2893cca0f255eb90073db08bb2d9db575f210acca1758f2bb5b59c5676c9f61db37ea72af7494844244e9ad853662215b02f2ced88171cf945b54ea55e783a1dfbbf2ec4f35e57fc7ddf8aedb62f2dbe8ed3fefd8fc29054d9ae1a222f88b09ab414572face65b274b34e6797d3642817be17e87c1cd6db11cf5ef95f572be1632b15f538cb365dd178bf3e6dafe7ee4228295f838ca42cdfbe876b97e993bec1c34abe86769656c072e8179fe7e20bddf1d3b6b91d2139b7a18ad366304d0d64220bd3f15ced7da9c823ad99b2c81bfe725b5f731ecba1886cad961505e64adb810735f17d67737e82aaea72ff371ce3c5bf7e75551307768c32a8599536c96509a1aec0805ee7cc1976c8456e52f7b31649fdf881144574db2c711615009ae9654b2d642ece59a721c18857ec3df25eba7598cc1798d1f126b2f74fc5672cc9933d04767ae4fa12c9e53ff1e9a6b8327dcce21c63382fdb5329)))))
(br 109
(pk 5 18 0xe62b2d95b54ec2791c9d0dd857dd7e2b7244154abe54a273f92d9e6514a07)
(br 90
(br 165
(pk 8 26 0x17a2cf74d43bf69bf72650ecd1af6bf4d4869fd89b2fbb4bc94bafb7f9f66f4bc75b6ccae46b58a7620f80bd7b5e6f192ebe91a4a22055a5068f793a5e2b6a33c6f46f3a0fba5d4508b8994ffde0f7ef3fbfcc62b6b748b8bc116ed4e7f6b8e189bcd4ca4f6ad2f38bf61d744505253e92725265eac219ef1df0f8398bc07079bb7f3768a2b9f0f61d9fdd9f59766e4aef1140d766c6afe371a41fbcf54a05fe60af52cbbeded779152f27e3eef86e3a128accf3aff036775ab3fd9)
(br 174
(pk 7 23 0x27e5d9327285d7ab27301b76cdcc2b772a4c9379e6bd93896528f73f5710b15ca58f77d65433dce7de25ff49ee1d5757bbc0bdfe9f8a9bd59c456652c738b17a072643d43903cf8ff6466bdd72dd9e1af3)
(br 175
(pk 9 30 0x49cf7113903fd9da0f3dbcaf349994475cb725867fda7e7db5438970b3ec862bace9f3b49e0cd7933dd3e449fbeced1b975ee1b932db4fd34f7fb2ef766bab69f46bde7d9abccfab7ced4d77b88ef6660a0ae32517932873283d8c82a5126ef6a8a27612ddf69a9ffbaab1bb93aab0dd3f0f0340cde17bd065f6f67d689a0167aa4ba1afefed752f59c05ee957830dcca29127cf9326e5c20e7db8b0eede642fef33cae67cf99e49e6bcd7e44376ba0c53b63007761962f0f48ad5e6b11d779896029139a9bab7cd741cbbde5b06f5599ee26ef09953eed2274a402d761737bb742f25259da67a377f6b735df6dd96e0f38d2accfc2bd15cd61f03776b769308cfa277d2272efd92a7c1f641cfaaf7b5de5bbd885e3df76ed3d83cfb741b7d0c85b599585e64a6aa933cc3df0566507614bcfa332235829dad767e384dd3495ab6e2b0342cefe39004bd6d35bec5685bb503b31f681ee98c4359d1393c1e7963be51db0e8fb5642d9)
(pk 8 29 0x4355cb732b3767af4d75ea57432a45b762f9f87a4e565da26cdec81acfc28277b40bc6f0ca5ebd2596eb3b2ef684434a92b96473d74c9f427f74b725d70f8fb19c0d902f4d04f5e254a455f3dfebacbeb8dc15d5c99dd9bb174572586e7f4aace729481952d13b2a18c72a52f32b0ad1304e2bb0a6819294b6fe935c8a935f8bb3998d0388b0e0a5761ca96bd9259574fbf88bbb27ebc99ef07d25d9770a4c93dfe42eec54a5290f4217764c9f53f89c0855dddb20e53572d817a296e2140ebc5d3bd75522566526eebc7d948dd0396ecf0d12653ae9b63fdc77cbbde617765d615852f859c44ae167c9601b321a2054d6155252576cf6af3))))
(pk 8 29 0x179c9ee2fe4f6447556dd8167b87639fc45ca6b5e6ce2ba2b25a272a5e62781f051146713c6d85bed4e9366334dc0f8703e6d05c8e627b32b17bdf9a6dbdded02f5d6eca27fad85de127e736496795f066e4893c0bcf7ee2ed853cb09c5355766ebe825492cc67f6efbc7b9df5fb95fc1caf279d50457539527d5d615fe0f4d6b88bbc0bc573e3dc710afbb1440d3ebe7f7289c9654acb2856d15b7430aeeb765b6603228f98de6017fb97776794d5f1cae8caada5bcdce85141031150739e93fbf00ffb5c057eccbecdf1e7b818a94f1f159fd29ee1ccd8363d7e8f8cf766331ec9fca944e4b1d2926d6607))))))))
(br 113
(br 77
(br 227
(pk 9 24 0x3dcc5499d0df1aecc953bec63a0e4d8dc429b18c56430083dfef555c8d8cf3604eae0f6b937538bb7fd93a9fe6fad124dfa64931a9bdc6f95263c7fcc8266c4365d35c328d7aaf59f4c373ebfd5739c6cebb3c626c95ba05e37ceb8d8986de6a6b647c6f88e5bdd9643a50d0998851f16aaf377a6bb137650cc43589967fc5a995335c9b98aea0b1337c5b313a952ff33414d8a86c199ec743819988e7553596a10aaf3a424f7a83dfefd313a99bbc5b29b115cd4cc64de1d63f654e66e2183ceac4e6df61b2f6aee6213cbf5bb67a1c536ad72a5771c9f15a3e9e1de30afec871b2eb5c95a65d3a23aae54bed685b3f2159eaf317b496a62b9f436e43b3ca9ba7fa1b23798e9fd757aae4b6ee9cba6b04823ecfa64750da4e4f31bfc573e92cc4634fee3f)
(br 237
(pk 8 22 0x64f761b76014fb16b3c015929119d9d5c2939c664c5aaba7829abcaf39377e2cf5949bcc9e870db0afb00aaba5543096c294fe87973af5898a8a09764ddc004f944de54039fa364fa79be55c4283236678dcdf33dac07ea55e69a95779233b3596382c211b4f9aac92de6954db1d340b5b16c6faaeb24ddfefd26df4abc2e50cc69aff73becc58637d7a5d99f854ab98b4bb3e6a55ecf18a92d4a98998eb7da9ece7a838df2cc96acd4c6314fc3837bb3ecd5f4d735823f)
(br 177
(pk 7 37 0x5302dee790dc0c03909683338effca3632014c6cf145bca9502f3ab0c0dbd3e81fc090a85ebdba07f26de0786d02832937380702cf25d81f8da081fd976bc0d8669f18a979b0c514aa860339ddbac98c6d6c7d53c28078c86df7cf34fb3983f95286f771a0af5e6c34dc4c03f779b0d641f81d34aa582587e952df5d31e419be339b)
(pk 9 24 0x64159080efd591f2c6775a017e2749b95200e191f87cbf959865ae9af3395dbb0dde661f6eca1af4b60d1b29a6fd4a6b27de316cdf09ffe21a04ea18056186eaf7188504eb20e0667c2e23a9c6d7ea1419ccf7bb1d640ccde67d5b165cc52dd9f66ca66aa91be0b15eb7740677b7765e60dda98c2e5b16ef45710a926a42e31be936ec9b8ce749b01965687c6fc130cb6c74db9ccc5b5e1fddab85d67d615e9cbd5d42538110cd31dcc59067abcdb0c678524beb8c6fca836eccee3337398c756a5b0e96dc6922b318ccb765698774ecce9fdd80c99719bb9a6283dee63fd6d01bac3389ab58fe6a60d943532d9be1d1fa589610baef71fb1de62d19c99d23e1d49dd61bf1214cc199e415b64679ef75fe0ce4ca1d41c7e93023359036a1764f7f99827596ba04377a3527dd64b79b0c76ef18850db99020fb9cbb7a5dd710a1fc990f649921dae3652354fcd71f9ce9c1680725b326e792ec22f0ea5a3e4dd02965f2af10ddce63614871d7d35f3c32ff9b6f))))
(br 197
(br 152
(pk 7 21 0x759081f54998fcaff714a1c433e8255e6c267dd0e93c7b253c28cf9cc51be1be5b245addcd2ae8207c6d3e37dce1520df9082b9f0dde83f7b4d315cc2dd9159c53485278c3fe7b8dbb49ac87ed4cff3)
(pk 9 27 0x53a27619bc43360cf5548da47d6842aecc73e738db9f456036a39dec1feed4f254c0990b565b319ab77d603cf0cfc7533182cc52d1b5262d213f81fe8851f1598d261e35c43bb14d0726eba7d319ed4d26bd20fde403791ed99c4467428feedd607e06365133bfada8fe0b0ce7c84aecd6e611cc7669621dcc6b4cf3079c47c8f9d35a4cc6a6239cd04196fa9faa693923ad69f50e67a123fbb9bbf0ac743f47e36baaf1498a17a08ea7e1c960586bd68143bab5313779137951d7573ce188749a715e390e2d97acd19d267b6399e0b3a9565cfdc360090efe1d50ceb07816d5a4d0e8143af3376420bada8ae5b11d7a9f1ed992f9d8027d5d21f7639fa852070bc42824b4abd5750bfe93152442dda4cdde7cda9cb66837c19ad24c67d5d4153bbcd487cca73adec0795dcddbcd82689d5e4bb20570636bbca1d94dc07d9293f64c2ecdf3ac0eea49fa398dad26d755201bdcd1086f8db1ce6873fa6c935bce492ccd958b49b42c286e65678df73a6b183f7d07e54d30df2163a4a9cfbe606d092d13a4ca963a6f77ee1abcc879d1388bdab39dc49aa6371b5fa590f39de4a0f009d6e75aa7e3))
(br 177
(pk 7 25 0x205641facc3b0aaad86594dc969e6a066b0fc56fb4d932956b8a4ca7dbf33d68d41bd46a846b0253923566ad08692d8765fc2deb8164b790b62ecf50662b3d7a42ba9b16cfebb9c5a1fc90f0350e953ca04967f556596be3018acdf01b3c967315a98536465549693d37ee07fe740b550c9e79538bb314191b9329239dcc190bd2c65956b96a4c07ee673465f3)
(br 187
(pk 8 33 0x5dfe9f496799b07a4d74061a33d998c4999fe93764f6b4e89feba790d93f9ad1f3abd51386cbd27b67835022382682712a58eff0e9d67dd6561fe6c752619870a4f64219264fa7f8acfa3729fd4ba1f0afbd3f490af3859fd2d3a932a58e0a56f3fb8a559671349bfdce3a9f0a6f66c1a7b215cc21496b7cc548f68500fdeea09be26e662d2b43bcc96329be19c628c6fe8779b3d26b2d4038f9e40674cc2a1b909ef25044fefd24875c87b216aa53e565915263fba1cb63e8266ff507810537eef1d21493e98cbfcf0dcea43d96a3d9ab3d3eb28107c13bdd7a1b1ee1d9459d73555d55b3c85e566b2f48a4b7cb4e2bd679761c6fc092d25ce19c877b99a086c870ce2925b1332d3965323f1abac5fdd9f1be599240b892c7b3a5e84ef3e3)
(pk 9 27 0x3d8f757bf034931cd7647b2edc9926b591fe703d94edc4777b5d27314574280bded21977764dbb747dec9b1519b553017b99d255fcf6af504472ebdab4fa6545459072eebb394bd05e4c9d502ef5386c346a7ecd84e536ed756c3ead3da9b76f51d676c866b5369b9ae6ec434262a06ab10a6dff345ab3ee336a4db9d785f9d507539d4432eeb86eff9f20bf9321d5b1acabcc4f8735de64c9cc2abd1be309fbf08eedcea54ea9280411c6e4f155c570d9d75d646b0374ca1d5b2a4f7078861504e65539325b26e96352b1f80f1b58e2b2d9faeb6ba14d73952a64f3a9f2f536e66b80bdcc54afa73ace65a62bffbc7bdd84777f98b58e9a4f50753badce755ea9afdff24b30201a140b5019ecf7ff3a88ea706df764f7810bb43f590e819f2ae814f1d5a93e5603490eb5548fe7e0ab199af572e999d5a059fe47de44fc18f7ab59530df5c74d71d75dd1d71f2b35d993d0415642ae8ecf9ae991f91f3986680dd9535c3f0ce1d5970286c9b8bb2653e1d739b1688083499a73b508fa06c8fc9ec74d4ac386777ce4c0ddec9927bcd2a06fdc6474df)))))
(br 101
(br 135
(br 112
(br 126
(pk 8 22 0x14f0acb2e6b76e72de967b9c8ec1dd6cf77c0dc0a6f30775fa9e47aa6df0b5f4335642f4367cd1c9bc8de7768fa059bca27ab5d3c26c15f6bd3b6c9dfa67d35158a2cf6f4df8fc42666f646975bd84d6de93dbf9ea651f1eb4d3c93c1d85e7b3ffec8dcf27baf09af0b1013d8ab1ed7ade3a69c02f80a342ac0cde2ba648fbd4e577af59e85e1f11a4682e17932fb0a9d5f40ab5391dc82f20a3d4569bdf20b8382c85a78a27b078813ef8a2db20b0b2781305ac985cf2aec0b84f50f1278a2de1cc1583a17ae88e415ecb4ef94e0bdae23b07c22880e53a7e219cc5160e5b55cfa7b2f455fd9850b76e6b37bfd9e28f58f95fe540584b6f06f7cc383986ae1568590b3d70c14c267a99e5ab27a6a5e65f539a721605ba9f4a5e5379cb7a52feb034e66160e80b0a059e42f28adba1c2adef13)
(br 114
(pk 7 18 0x533ff1306d4d99d774406688bcfa708e7c2b26b1ac78820ff8aa412c2c6e1c40416307ba77dae5e51ad6e37964decc86e27309d42c352f4a8edc2aace662b2e2a25d751d43855a2737be202f1eee974b2a95566502f11e5453859cf592aeb2b9354e9ceb4b227591b8a7d6371a7583e7346995b6b29a8f83)
(pk 9 23 0x1848299df8ce1615e048fb147a9f583c4e0ff7c4b5b21d2a4ac14ffeb17659dd4cf6774219ff13975f50e44eba5d98a469b777be30f5ad8bfdb6616d52bafbe0511f858ab10146a5fe525454e12d826796b0475dc24b5b86c266b10bdf7585489ffdeb275f816877eed8a97f95880ad90bcf1533409f2b13e8bd7aab9edf654cbca4aadc18009850f74c547cb72a4569a041f080e5be05152f242d98de99132176de967e23610ade2af130edb1391b19d83a16217b67b2df5ce7664b758965389df942639ab8815fe89db642f09aec8dbba5d82bad6730d392e5475c4e2acdb2d97ad7c2858a86bedc2d84b3f59b741c0bd520c9bd1a369429dea404364b3290acf6ae3ef64f5d23fb644ebd0d952bad5ff8966aedfe73becf8d07c54b93fcf5dbeb12ddf75a34ef977641856cf24e2eddfc2154140cdb660edc22ed2b65bcfe4f7f9028a99aa0e6de14769fcb7d65a6df3a1637)))
(br 114
(pk 9 26 0x5d2f864aed55aae82809d5024a0be80be29605ef6a5eeb5fae9bb3a02d7d030b19e28fabb183af883b0acb92d3217fa612025dddb140d1b2040f15e273858e6819a4a0d83599a6fd55644ec526ba8cafb1a1f6167c489d8ae73dbfccc86c5582ac22b413149f6527f8155592a9484d646bac6c3bfa156e44697e6a09adfea775b09c87586c807064a8841b7856c29a827c45f66813abf8759f4aabcbfba5ba0a273e91b3762ad2f3d83a8cf3801ccbce363e3aec4ff39d4bcbf3e9c4fe97a9bb557195ec6b958d2164a42cccdf836565de052162acbaed1fa36f85060a5317efcbd536d96eab9cc517eb283dcfc6afc549a2ac652dd3eed44e6b41edc85b0a55b67b3b40cfefd4bffc1b5d20097a457212343ebd3b4bfc26b3e819ec2bdd81792ac5d9a5b63339005df15983e17f937f57e063f67d99b225f0b5f807eb2fc66e7ff47c3661b2de7e2066f4bca71a1b57b76427ba787)
(br 124
(pk 2 1 0x2c87867)
(br 92
(pk 6 23 0x9f02f73d12d386e2b739fe039c5fa7d0a9afa8ed903d64fa103abf9fbb33ecb33fa6a3e5b6103)
(pk 9 33 0xac15edbace30b09fc3d910c56aacbd205ed585741c13df82ce8284c8053c99c9f817abb65c7b3ade204d817097e805fe825b5bedb715d654e4ce0cf5cf21661ef81a9c965d97e288bb3e53a92e681440cf5fcac1f0b561bd17b6c567b27a5f2729cbfeb66c2d304efc5749cc0a8ce01cf945d9ff4ec1dd68298476fa8a2ff76e04d5dd90073b4ac5acca74159ea0e9aabb6d3cd6c29e5010efd9264ea8770299b6c5102f176c2d33582cb22accf6db7af99e592d8ad05144b33699c4b3d6678ab149ad8547dab3c8cd3c8dfd01b07177843d50b03c2662902c574d55902b0ad5a3edb359c5fa03eec6118533f5bbe1e2074ce2fd3eb764f3ca6f3885e788595b2ee0539e7f4c6e6db5d0e846053e21e5d1fb0ebb660460e2b30ade82eb6ad02cc0ce7e1b87a64b2a4e4bfbc4e26b67aaefd0bf4c338d7ab0ab858e78d9a6da14cbad83d840d28b39ee749c039c459bf0bbc2cf2cf7d8521e045fe727d30b39f3f15633c28e142dcc9660a4f1f12ba653dd937ad0133dbcc280cce9ed93f67cf9086e2a46809df8ace5276142ae7235985583d7c9fb78e5ad021b9e535bb21037f)))))
(br 100
(br 118
(pk 8 26 0xc28fb5dacf681ad7c2858575b8defac5e55c7a1b1f6e8ca97ce0de69e6e57b5decdd00baf6dae77eea164b3aaab4d253cfe89f7b2fbad2aba35a6dc86f5e73b09ae0392c5d00e745242db0d92d2f7b06612f9e534e5259f60874cab624cca49cf926134d259e5fa5b3e9d0d8a4370f1841ae55efe3f97afa2e417992cb67f5797c370b9df85837e7ff1d66be70a3fe378dc8fed9df0b3ff567fc996e04d1ffd0ed7b35937bd28595d9fbead5f7d347b39df45cd71d0dd1ab67587fb87b2981)
(br 104
(pk 5 17 0x65663376b3c566de1127b74c65eb033a83d00b6dd559fc45ee22cd)
(br 90
(pk 5 14 0x12dfc3b9d5712b9662b216747d7f6ba3e1af09e5856af3c35b307a064c3a7f25f34d)
(br 111
(pk 9 31 0x42c0ce0fa7e5639c2cab511769373985aa8acf7e4ad7875f29ae9f928ac26499cee59fd642d2c735724ceb73e6149e6e69c85c09cea6af759ce1367a04bf22932880bd85d6829d6568124e6c0995dcce70375cd77fdfa4d5707de64fb960e679cf5abeeb687685767482fbf399eb414467c9f2b27ce6ae4b35d4c1367a512c09d6a7afecce1d397fb3d7e394b04cf15995b65322f6ac02fdb221f2f3c98cba8ef4805e1ddb3aa9e7c94fab60522273db0a427fe14eb853009fed66bd797fa8b370ad4d0e65eb3e94e3382b23e6799ce4cf3ab9da0380bca7ae02f12a1ae529f166ef37f0db8740285e132bac570a69d5ecfef98553065bfcf411dff8bd9d3a82729c2c95ff05459f3f2541ae022b84eedebca76b9942b91b7b5e768a24b255b3be7b3e573bcc7b05e0ba58071ee543e3999eca76827cdc30b85ab7b07dbd21b73bfee825b77807159e77e7f0a2450bab9df5f9ef13095edc0bcedaf4bee851017d784b329defbfcea4030b7d30762f2ff6cefc9aaec2957e70d95ee62179bc13fb95f)
(pk 8 32 0x1e6146bc179ac03badb69377985ccde220f55ce4cabe85bfc561b0262f8853afca1ea0ae9521b3e5144737f4088d37ff38e78988a952a03afa757aaeaafcea6ff395f111fdcd0b0d0f6cea52985f877d39a9c82bf989d5d2622256b36dc8442ecef9e10dfb88a548f283e9b5d626abb5cdb953ea986d00bbe9315948e405feeaf1d39a4cf73f9cce4567902f42c448a06bed586e5e1053a4a81079ff09e456d760d074e74cfafa41abaff396bb0f4f94513ff39bc369514aae97cf8174a7f29afb0755c3697abc8acf4b045c24b5e8a2017d79d41f5d3f834f952645258a3ceab83cfa6b0b94c19957de6cf255b3fc02f72f5539d49689dae7d04fcff4f312914137b159fcfa9f67cd)))))
(br 90
(br 118
(pk 8 25 0x144324b2960e61668fa5992c0ca1a68163997c2c7f1749b5dae1b259490b9a0f826749cab38730bba49d5642f077b4d7ef1d27295f959bd5cddb5d34b766e93e703ec4c94a93a5bb02f390d30c365b7b52f6ba27069149615f76cdcb726fbd3244e4b3a4b75d04c1b5e25eb007dd37ac5f3604d36c834fad70cd8a82b6dd646b5581dd254060bcde82bbc3c59baa4efb0adc726f1d355e0e16ed7d612c18aed75ddd9bb2cecc5c62f35837ecada41634a192b0742f12dd759f6273a134eddf3)
(pk 8 26 0x959e9b2db6c56bf57b311776eb49b5cc2e63d9c83115cf0e42c94e9366b0ee790a5b47dab5d1592b153415b76cc3201786e785a3387fb32975c3955a1f092cb60bb0a14c3855bb46a33bf82922656ee956159adb628bad19c965b1fdd65b878f8955fb9ab8dddf9dec593309bbe72d9fe6849e7c9677dddd852f20894c990d1f65c5749a273c952b7e0108976160c2bd5c26f38a8914ab0bbe2b9e4cdec1b8ae4ab037ef6b1c7acaec22de2af753654a33b9314e94f023fdf61072240cd6175a500b22bf43b09286eddb0a931c86edd8ad857f315dad43b41b2a47737438cdfd02d4c28abf2dd359ed73ef99ae04d0e67a7c09dd3a42dc952eb07890bcf49c9b22564d98a548790bc333d0295fecc0c8590e7495d6933b6875accadb7033170a6a3ed5d9))
(br 121
(pk 2 1 0x1d757)
(br 191
(pk 0 0 0x0)
(br 160
(pk 8 27 0xcefd9e67f587418bb1ab3ccf5f17603ff47e160e83c286ae5fc060bc3a374d0afb2e71df539c77ed8526df61f3d4ae1e59f0b37a4c064775dbe7af789b858bfd62fd9727337e42dd2255c82f0e66da89bb2ff3502f5b8f55f9a468d8eb15df7d2f1d0d9afb7ea28817bd83637f71ce5b1457c0c2d9caf8d4564ed5f14598191c28b506c88d5fc6ae939f0a5e4a9d04505539eba1b37035f145899aadc0bc37a610b438eb0daf38aec4d9e33b2ef86f0476c1536813c83c82df9052973fa8aefd38b3caed9b8178e206d415b3414bceacddd66f388559e8f8ae05e6a44ebef1ae1415f3cd33dac6afe3ae98de7c3ddc9ed009c53413e711dae7f1cfee0d9ea615d935b28f6c5)
(pk 9 32 0x14ebf0a792b38076ac367ca614b2755676bad993f265ff997e655f0afbb7f964ac75c925822fbac3b4c2fb2bcd84954dfedd8ad9b3702f9cdb610f3adc4b249d521e21b3b47495052fd9389338179bb6575bcd19d260f12532df9660bfc93e74db3225fa7882885dfc94166f655599ea8382659dd927acc31f1593dcef32487fe8222b08ed764b2bea0edb72a5ce4f79f7c55f0dd682de96ecf6aa8ace931d5566b5f92bfc1e5f2160b77c9e0c2f9df49c36eb4bcea82afb2baccf8bfd862561a33aab02f5e2a0e83851f017edbcc0f3c61f355441eaada8925d69f66dda9bf882d44fe8ce829dabf35a4ddfc20f3324b2b143aef60e6b7fbbe1d924f5392fdd80b190afb2dddd32b30136f4ddbf36c179755e06eef9cba92c2bf017b3f3199ffd69425f0b77d5e57e0e6bd0c05eea6afac15f437b77633923a8da9d7c66ef92777f083dcedd8cfedab376d0ddfba42c1b5e5d578576707d3f257b30bbfacba7d6ed86ef3a01f32eb490aabe5ea93f40d0502c9eff35bbc56c4d2a0f3fc0ec9d6be4add9a94fefcc277eae955ebbc576d86dc476de6c7598592133adbb54813062b0dbf8074ec5f7)))))))
(br 71
(br 135
(br 93
(pk 5 12 0x17f09664c842ac0fdc1e53653ae04430b205878cc5)
(br 109
(br 177
(pk 8 21 0x5739b0a65f704c27d9583cd6a0df8c6f9f7ce827d93767b6dd646f83195852a9f8733035fadf04e2bf57b8178df3e576ec2b0731bbd7c7394fef9e944df72ecf74397d2f32b920907ec2ff5a5ae8a50280112d29af3ec29953c65279b44a32a552f54b5c10fbc6dc67d24f049786cdf3dc379e414c92ae2554506684bdf0e59731328703654b66033e20cbd74bbf676e365b32e966a5fbbf9ebf0b)
(pk 9 22 0x2687ec86e156edb66524ea927d0b4d9271e5c0f9be7b995a9ea5b40d2654f56025b04cea7b13f3dce155f20a7bdabe85a4c994399489e7d340cb63de5ed6dc21b4bddbaf4964a67994c7a532e3601c9f732160bccfef8cd246e39935495e30b32bbe5f25eb24c361b9be2532e370e2fadccf89cc215319aac8072fb2e599325549aec366dafaaa28752ac4ab72df9f493e2efb77ce610dc18077e3e565592cfb92c9939e497c874b3634925f068df469f6e3c2f527c74b70d90b660998d855f9cc9ba6b290bcf0758fb1f3e1b7fb517ecaefa6b5d84be82bb0e3e2db31b9e2e72789ebfeb0dcc047465b7c2a5def833099b9857d1ab7c96ddb01030da549b8bf7536c8ca1b96e7592565525bc9df69a59cf33cca360de83965df50732b98ccbee74d6a32c3fb8bb6436873993e3aca549f496b623e09e1cb6602fb2179e04f054ab27e6f99f7a069501))
(br 115
(pk 7 19 0x3dd8a79cf57d3e76e17e880ff879015ebfc45e5b97ded5703785a589e42d7cd57a7faa5fa7b2dc94558fa4b2f0ce624abd0dc76fba33a5e5b9edfecf666130aa7814cf078958f8598b1a17d3e9e5b952ff55cf6f7539a98b260dcef0ab858d924960985d6a7402155be6622f7fbf526cf27a4833767b81)
(pk 9 27 0x1f764745b4ca150d8bb3d7ea76d8acfaef97d0532bafdc4245e49c903c4dbb3effe7119e2073cda930b0ba3513af5d99d4ab0f14a2166b6456ef92f0cedb32feb0a0e9ee852f85a83885f6499414f86d26fb06b13dd95ae7110c92fb8164e2165f0eb5a36c99e9485850f10bcfd58737e5bb0a815e9ed1a89dff0e078174374e25b86d04d5857fbf4ca89dead5b1475c98743cbe8706dfd4fd650676ac5f627fa5063fd2b76c2b5676a4ed76ab9ed7a7c4b746bb33a49c54ab033fc3c3c79c7197dcec24a0d027fc2cca8712c0d9eb3b5da4ddb8c56ec28bf845f3aab90b979f6c2ba294955d032a30afd92125f718d67ac0fdd8c3d7139050377817b773e4936d25d6cf25b769f06372e9014155ce2cf6ed2f25855b1493b767ba4c2c7d8705374e99f0510c0bac769273bce4abd4076bb12eae40ac2924fb2f21c76b12ec50785fe9757a5d97c9a2718a272518b0bfb0bb42c33b34f))))
(br 120
(br 77
(pk 8 26 0x1cf5bfc18bb158960ac2d70df6b064da1bee203fd18dfa338840ce2bf11507467402626b258dc4f9253ace82bfd846d2f86e222eec8814b39d9a7fac8df46773eac4b79a6865571b166486e2ed41dab617901e4f7a9be1bbe8061a37cfae70dd143ff5d3efd655ac8791519cf236afd34fb9e2c835b19e72aa89f589aab3a92f77c761c6fa0122a7495e906c8c33a98919f4a9fe92b2cf4d065b0c80f0902b5127eb2eb0a4e36a7bbebf0f15e28d388577aebc5df38b1306f3204ac75cf8e20c6e61289a92fff313cf2291ac8393d852f2d86cc4a19ce68360d739c8ec39ce1bfd6069a1bacb5c26b5827482e52a25b106e1c8d3)
(pk 9 27 0x13cbeff64561e9a3ae761583854d7591b92f0346e4b738dac2aae02f8d4d7ea2985f501ec648b2e77f5b18bc8e77f817f99e738ecd27a0500d31675306eb64a726b492fdfa011590bf5fe7959eb2ae4aa77394343bac1baf48ad70d96c96928173b109fd74dfaff3c8e86705fefb5dd6a6469d26ef52552d94902f8f84af312afb144e5131fc1780712e0ee7410e5fdf12fff49581626eb7f964bef3ab0ff65a92a6f827f589e37359d615ce279be75e5de65e8e4df4a27d5d9e75e0e4d67944cbc4e4967f7cd437d0882cf3af52f989ac96c8826f9ca4e28a6bbea6e745109d60d25fe28bbe1b8783775bce1082e7d4ea0f25f0ed74d7e92cb23acd7848507ac80bd0f2a0d9e539f3a2eb97f01e82e5d64b09c215c8156e4e90ac8fe36c2947279ca9fdd68ce3cd05cbbd19c36ae79aaf8997e7966ec4cea1b1d70500909868381afcfe5ef7d4e41b2d1355675b5a7dc86dc072a576f36a0b6a53586dc9e79079327d536b915346e03d85e6e494eb735ea6b5c361b92d89d6257ca7d610dce7a77e5c1e71359d6d45fa6f3213ac6cf3cf149be1fee9f5575e8eb0a3380e3e2f9be6aa61bf391))
(br 115
(br 97
(br 126
(pk 8 28 0x10b57a4e6636937eb70010e92ac727698c0755c967f39e87f73fe5347dab7f9339ae161b72bb67b5411979d841ef5019e983677cbdc9ed570798cfecf217ce3ac294828cacd1409ce29e335566b26465db7383c8a4f617aeec6db90cbb7271450b6ac6bdda3e7992f72733598ca0e75a9bb4f1cb76433cf0805ecaddf39277d06f3c62cf1cf6cc3d6d7498798f3190bdb759cc6d61ff18f6a657ff7)
(pk 9 26 0x36b9115f5052a44239f56636fae98dbef2657aab83e753fa86e7117098d2bfc9e39d290e7875778e7bd972eeba14fc470fa9cff4bf73586b6f74138d974ea0a980fa51dcf10bef99ce31a567bfdee3710b11d4e95048ff5a55ae6dd331a4dfe4f679046e5b46302f299cc2c476b944d84372783d26ff2901b9ae7de7b6804c6513144e2eb651e6a949914c64a8cd53b64bd092ab73bc4bee294b27894cdfca6361bb112bee5d259759833b09993fb3d52d586c995310a75ae9feec4fa50db0b2179e21f712c14cac5097bdd64dc978ed669385bdc62e792a97d38fad633678cce98c93f5a5873862da4acf827b9870b333fe42c97a0909ac03943eb3e997cc42d86f3978549442ef4b0969346b2e13cfccf25ab9eef6bd24d04b692a0bcebaf3fd86522563549749f3898d9e2a20fb6f0c4bf7dd8f31b5eda1794f95ab069cfac9b86dcaed9e390dbb56e77f90bf2b3d970dbee79dd12f761eaf557859e6ddbf84bc331929ca827f79e898d84b4bd5261a51d1bb5))
(br 87
(pk 8 33 0x5f5e9f44ae5e60f8948e254565cc5c0a5bb075d35017aa4c1dec5f3a1bb19239c9098aeb81474b760e6a7b1daa9f7217a065e29f775724ecf6620af69d6d615b68cebc5bb31bfd267135331b5ee54f58864893a493c136bbcd9502cf07d972fb075d73d30e9ee0814aa5c9ec9f3d9aa016bb296e5f6ad8522bfcc7b1a090e3a5bd32bc01fadea9e7110a4e48bea649ccaff31aa776cf0a4d692634a1ad4ef3252678f98ca79349556710f060b693773d9f2a4c5c313e6d42804cabc41f3ebfd2673e79c505153d61d6be5cdbd444dd8c42eeb3cc5098542afaa27d9f4f11ceb5b8db3e9d6de7e08430b49b0aff6a18ef50088e829fb3dae94cf2b1a8eb726aa95e22399456151caea531ec64fc195d826d7314b76793fdcff9237)
(br 77
(br 177
(pk 7 22 0x194aaa413a615af8a9920de6e0d8331ee732953d64a82f257132564ceb8214a09c97cf95ee7397909cf9e0cabee41ede879145ecadd0ca54bae99deeb07d2914a70625baf703e1e42966d97d4df475a5278979e9237)
(pk 9 25 0x61833938cb0727dcdaecfdb033ff9333b0141228952ccf10a4e59e817e573dd13e326021e3e9cfe8ba9e26549690714980b794e8825f4f2a4377b90818cba7a59057d6785c8ae7183a5ff89ffa850ca0d266020ca4c3d394e6ef0baf9992295282fd6792d5c25724b6db85dfbab0c35d09c57b6cf29d283e32ed709ccf5682ace5d1b90edb602fd1b30dce3a149054a01d788862b3013f4eb91c8dd048567a04c56a499da0d8d41acd26d515d3ae5ee472fa1760dc3c8a257d286f30b95236e79b6d7498e855ab2fc7c67a563e989625a6454bd2a1755d1fc30733f667d6ed26cf0bfa9ce6f2b94bc1e42cf7ba4cae9b6deaa704de654914be2b2115b735a4c1e7d03678d7ceca0d9948a156f7215e83e0465356ed26065f67bdc842e1b9150a07aeb146a6285c56d5b5ff6340ea790405e1b91cfacd2a42e1b1319fe8d513b75f945e9de788028f41a457f93733c4e723e6b27213e9949fb30b8d46eff345e17af2b3c7fa78a8851d212531e21e779a097c8afa0d1580685eb7fb3f6c661567dc1d7a96531ab36265441e07437544d52ac4dfa353bd869578bf4ea283fedd0dc1974802e260db886191eb330e08858093f4dc857230d3c1e935ed5d01))
(pk 7 26 0x10dbecf33d29f5cec317e1dae39f34999f02d5a4b17e84f5f0aa7dab21497e98a071f60e32eecdded9273f248dc81ff1fdaae83da4c3cb70dc193deac289e6d3ebfd9e1adb61eeb5f0876dd6ca03f36ac66940ba175b0a04d7cca1bb3dfc397f25b5128cc8fe66e59ed5f5927653cd19d44c4b1f3af130d9ce8a3379944729e678dcef7d13e4d8fb887ff4098d3))))
(br 90
(br 160
(pk 7 25 0x66d4943b2ff73833d7b3f9444cacdce2c28aac894e0c5235bf8d8361e626f204c0cd58ac25e9d1acd036cd3cb3df0d46d9e3aaf6b8dc720bc6662f5fd91abd8d76ccfc2594f078d437eb0e88a7ed13286724f3f8330de5367c1b819860db28a0ddf9406b303514d7ac93c4c4f22a7f0a03616546a0bc7ca40a45ef99fceb7)
(br 165
(br 111
(pk 9 32 0x36c138dd9146bdad0e7efbfbf7dda359777989ded422715beefbd49eff368460a7ff98aceb77e1cdb46adf388ad0b4a08c9d3f79aaec2a35fcdb257d40255f3cdb62dd376267bc543ef43ba11ef1483c9f8bccbb599777d3843eed9e8d3ee4eeb17df84fc5600087a7d257b8db86eeb61ddb25e8f7290a53c5577592a1d1ac5ef3bae900c273a5943d91158eb0aff6ec373f8c5b7d9e191a831ac1467c3b133df406cf49df8949563667c85bdc0c82bb6a83b2ebf3ed2a8d0f5956f6a5e2bb2fbb0c8461cfa6b27cf71b827358376bdea71cf53e944be665c261aae7d06af49902f15865df3286e9312c3bccc5144a3ecf37791f7359c59ebf8590ba0e4fb283cb20cef7f1dafb4a8dc5932b7a48b6ca211618281bf78a3ce0dc4bc374aaa8adfef6f4a014f9157e7f089459e06138afc301f9d393e1b9d0afdf0a47b7efbae8e93a0f30a9ecace118d3f8af76a932e251d2c4dd7644fe54893e628dcfe0dcc29427ef37622c5f5e1ee550e6ae73b51b745bee921e7c09eeb760bc8597776afcf9b)
(pk 8 26 0x95b75ef6d5f6bd1fd2ae9df37d6e7309447f1b0d537d6c2cabf018797417bbe358587783dfd85febdf72650b15eec222164322d5df66eff6106f766554afd9e87032507aaf2f25eef628ef7dbda05ebd329125315df451fc3d6190100edb18cda33b137fb086d26858c8ba8d7d945e0f7f2652a62b6dfe9342d9ec23700bdde457b4abdd5bfee97bcddf38bacfe9e5d03fbd7ecbbfd7a61a29866c373dd2f629971b1523260efe4da66c835c28d06b073f86c9ba17debd5f81aae1959264560f27cf8d49cfb66b4676acf03175aeed65850dc1e549d))
(br 175
(pk 8 26 0x9f4fedc2ddf678b7417764dea8841c77b5c5eb7c1327dc46ad67be16143773e4f2335ea4ff583dae144d41eeb3dd2d6f9014690b9f678301baec84dd985c9376b23718b139526d95e1725952efba7d33ddf6a77b29ab6ecf4aa015e9c529aed613e4e4893deb6bbe329da45ec259127c6f8382b2501b2c9d1a1529f61cd89557bb0b1775f071df23bd2111712a16371b6c8b2ed2ec2d0e2da9205e176f6e7eb019aec6b57ba9780c0533d04c5d8599eba4f677fac22b74696fcf9761c4b0dd773c072438b56521764bab6037ea343701bf4f6c29ad9eed5489ef75989cb21b81b0b87762d880a36c98a1bb09d73622db702a956c287b3)
(pk 8 33 0x33539afddce015802a0e7bed876b36da3ee735c9235ecfa633281efe3521b0d3eb11f5c4936ecc6a92c9b4858351386d284f43817a9cf64a4286c34fea0ec51253d433bfab0660c327b314fadd99564a1a03fe12d94a98a4d0f363f81aaf3e1cf0b4d9f4fe2eddf4f02f31319276dfacd01e67bb6266531a6c94c40bd3e62e1452adfe82b306ac83d3e62a6d346e6ecaba7e161bbc81a46c2d573760dbd9666dcd06485b307f38329e06aeb145035fee74d3e943319e4aecef3fa7cf29adb1bb519985064fc2079983676ea9e74db5cf59f77ced47d267db14e74527ac87cbf60cfa4abf91))))
(br 118
(pk 0 0 0x0)
(br 124
(pk 5 23 0x661b388dab7cc67327d94fe5bb1e239added725a27414d8ad9e034a9a79)
(br 160
(pk 8 32 0x1e0d3436711598dd63309e73b62bbace26b07a0b3e30831577dde63114d1b9e5ee06ed4c6efbad841f360335d6d147ba78acd44474f66308bcaf8d43a44f2380b331f4c44f29a3701a291f0fcdc59a6858be44e97d2f7f9ecb32aa60d04e62e73f56c5f3ca4ce6b26f37662786646cb5db37641da9614b63d2c8ac53b677c5f7dbffdc3d615cf84d45c055e15bf18bdd8573bf536ff438cf0c6c2334e24fc44a74f3907c9aeaeb1498c18e65a1fbbc90b19e6f043ddcb5cf364b68715844ea9f98dae2b3ca9902af9433deaec25ba0a6b0b8989e301222b9ed841387a978afb39ec3413a9e5de9b3e4f82ff504457ea3102f614f7ee597bd3319eebf4027902f111e66cc382d42fdf16abe0f7f39c5bea6ef35673e359b439d29a8f80d1445f765)
(pk 9 29 0x440de61e89bb2fe5d1b2ecbcf3a627df832a63a00bf9fdd65fe451a343f777c32cf7b4ebb60d8a2957c46bfcf8b5149854d6be75d92b0e86c03dda7fe97495d6bf79a987a2b0abff09273fd84eb4bc0ddf799fc897fdc3d914beae6b6a2711fff59e7b9d5faa485851322be715fbf45161033fb2836b33e037b662f7702a0a36987f8da7d74e7a4cfb6af6a244db0ab29ee1338bf4f76b12e7afc9f414684e9f53a0a712675f82aca4f5d316a202faf36dae16343a609958ba94138555e6b15e0e0af59b66528af9ee3b48bf8130b6bdd1a157fbaf6d7ecf9f8bab7fdd9e23365d4feec5f9321c4a44e2bf49b77844db7a585ad053dcf75386d36e7a53e828548984ae4e7bde2b7c9e1748fbfebfc93b2974c5fc549fb789af372988ed8bc4898ff706f58de97fcf0e83ec36dc135282b9926ef71db48667abb089e3ca2f2cf78dfd918644c1fdc9f7f27f3cb23615389521d8209a1cbfdf3ac54b77b6bf6a219358eae97e6dabbb24f82f36dceff5f2179e53bfd28c4a9b38953ff33addf7f33c9426597fa7ca96527d65b7841b3))))))))
(br 77
(br 115
(br 191
(br 158
(pk 7 26 0x186328294362f3ebbd4c2b9265079247e797d2978894c0cf2d40dd088a49e5521dcf01a29325b0e92723a367cfa49e2061d8d679149f7a618d975975eaf16d926bd7c53278b50d932535f2298a4052707)
(br 109
(pk 8 23 0xbe95ef1d2df602f397cac9cc7f5bfcbe77c916d08f396f8fc743b862656f6c65af12e7b8c7fb2833bdfe1f17c9b92700e06fbd8a5176c308948cc1f7d20d92979de07edf1f85293c60c834196f1300fa656d023ac373ad00705fe74a817181ff32d2b17f3702f08677f9f59d73e79b283f07e13ca8809d03e07d8e19c6469d06203ffa91984f0fb1cb9b69786c470a87eef33e7cb69237)
(pk 9 27 0x758e9ad4ef339e0a48bbe69f3ebd480a3474cf1196496cc599324530767b9c1ebe4f914bfc60cfac854e6b3e8fbb6291d226789521b4669b952cf278bb7ea9cb61fe262fb29d6f3ee0ab3700ad5a7e54be91d0bbbc4455cefa2a7ac224f50c15ab99f749f99bac1fb9e0bb699e453136633bc70718d049bb9d1f114bc9f2730d2730ce96c3f069333e079948a5f414c5f4bbc2a634bd572dbac3fdb4a7f8edac1d3e2e0f4eb6989feb607b9df476d3eea403b6d68cf0aeac02a4e239bda94926dcfff500e169ab19270bff9257d5e29badb4fa9c187df73ff0df4a546da7b1a5e3ebbdf4bad0666730d159e49d8976ae5b2646e12bdc47354ffbc5f3544a1b0048a8dfca00e325b4fcc43e2f8054fd324ff0c63db0bef70f8fc5230e08dc6c6611e55ce1b7b686389a0abc5de929917c0c0716c5cffd4429db036be0cef6d353142e6379257f467a52b128198ce8746e7d23aa002a746bbcbd28f98cc4ed224fbd)))
(br 203
(pk 9 28 0x66944b2766e2211c5587ec5e621c8357b8cada2b7b9882383eb0dc0694743f69071119e78789423b0c9c67d611cf6fab284ff5c5e7b40703ee924f7465cf01acc66c4a706cf0338ab00e1e3dc948e3f19ffeb423a7e6f312788861b700e9361a5e19cbdff2722be628ef85e05eaf5e87a16fab764a7d5e98dff8465770c21fd24292797897ac63d2912f5ae42a5e1a02f57ef29ea67a55d214559ea4fd2b3d8f6b834e649df5bc7ef3c4e8942a938fe7c1e9bb3e937dd660649e6e629435eb17d5c9f05ccad598894aeda80d7c1e5dfd27e9d26cc9f1f4cd281e3721766741403e1314b412d300e9796bdd990878a4cf76191ccfab926c547cc63a4406bd31a530d69c6f5e855b2c9d1a62968745a1a44c7eac404ac33c303469d20fb76f7212d25c23362337f94e1781a34c43383ca41590b76cc32bd81015d074093716d18b297a4facd28fca65316274c029ad576ecdbcf31a3e45d60f494ccfadd9a97f08cf4a845becc3cc7997fcff07fb927351d74d290aae0f4998fcf111b856656bbad87f4cf07b6ccfc242b40670f42f1510e4358bd9a7d9ba5e3a586520c80eab9d61f1d06a9)
(br 59
(pk 8 27 0xd485d4c8e2f55dce09dae1a05edb180de8bb9e297fb3318adafb2f264f37273739f4de957353ade8f81aba0145d238bd371759aafab1759974219f5bd3ff4874a8a997cf2ff9f8cc470c37e2685080deb005a2f33c50bc455700adda4d4cc56ad899b6336f0671760f8276193f602c5ea6796afe97f90bbca3796b5d3f49da2f1d177e96ec340d791eede5f42a98fc6f6237837e7cbc3e62b9cc4a1b0d7a336f2b903766fa39404c6dd8ab9013166dd98e4e301fca35a63d17a9300acd573186e063a038ba2b69bdf95c9f40f828959526ddb32d152f242a3ffa6f29274056cf307d7ac345)
(br 215
(pk 8 24 0xcc4bface565ded068d914795864bdbd844706dae0ac54e7abd9a3e79b1e8615c9cef57a28bef23b709aa23d618798d99c6b5443d2170f4f242b5d863b9b91aa1dd1bc6f1b4f1986c3f779430f49586c201fe002cf3c6e5d3e96f1bd524fbd00727748a50cb6808192343e0ded66e5efd2428a48dc306bf4191f8cc3fef0b9869e5d3a97eec07c63d4aef9bdb54e72bdafa5858621aa52499314e627f781aef41264eaa77b76cbd29215bdbb05593c64b78982a7dc9370016a6297bbb2d3e9e72781a03b347c94853191)
(br 97
(pk 5 18 0x5308be654b34139b5c4dc6c8d6f19d5465ea601d89af7f28e98b0c3d)
(br 183
(pk 3 4 0x2346c3b74fa4f)
(br 81
(pk 4 10 0x7e5390d90aba0fdbd4c45c35e98a5b)
(br 47
(pk 8 25 0xdb1bdb0d819c5bb666239829e429a8df745bfbb5b15fbb2ecef390698943415d379f708b6c33137a3ec28a22b0d261b10b5c93e186c0c56cc6e24e1b0f631010659989bce4404de294090ac3bbcf116ff42f86e433eba820cce50cb6549ae363f0cc7e190cc6e05ee589976040f5b7eb09f568ca9f85f72f35a42d706a35ee5485acc3fba42914bd3ead89ec61b9a8b62d99dd07f94665be0346adb8374319fca00a22f06bde34218dd863b417b37667d2358795242b0f13310370532a783f8fb9189dee131985146bfa359f56dae943ae3437065a91ac42dc21554b32789f4f35417ac9c35c3264c4b6ca0ca860ad7d9761fca07eed31d)
(pk 8 29 0xb70be359e1b65ce55b3eb373a40bceaef354fd85153a2f2bdc8f4678dbc8191b1f9272356fe9228768f4794dd0a10ae53c8d2356ee96b6a8646aefe8e43474333ae089f66d4673f3c83c545ce4161e12d8cbe97eae83282d70d35d0a4f80a36e7c7ebd104e98d534fd9bb76193e9c3036f49e7425317bb3410f15d618ccbb2d73b09e4190f5f30df4b9d7a62d753bf287a11a73b605eaf3028e87e8f9a99e2fcaf944aa26eb610dcb6e72d0f1193caa40d6187f898b6c37e95f7514821d22bf4b73e637b9e4d4958a8081caeb315162633c26a2961833390a62188f5864290f89a4c05aa89898fc01515010c83e1b6f)))))))))
(br 111
(br 135
(br 177
(pk 8 20 0x13f4fa4b929f3ccf5f3990e3662a6837936b874aa4329f90e0d1b12e79eafa0db993cefba0074bce0d867ec5e2946f4c5f258374d741ed749315267d834e1ea939b5c4bf503e36626d73e86dac5fef876dbfb677d7ed5f6824aa08e9d0c37cb9f89524a0f402af0dba084c15b725748ed54a118a59d7d0ed7578339a8af74602a6428d5fa6cf809953271b5009a99494cbcd1539e4d9f0aee6629761c4cc18103d8f3500e42bfebb24157817bdc6273fcf43a49286c8dba4fdd4afd73d4e5ced625bead)
(br 114
(pk 7 25 0x3abac5221bfcbd22b12c088bcca1b8739aebac96cb8ad9e61606999f047ba1e9c9cc1c94e8bd2f7615028364ae221c56dde0e65fd3dd66499ec55f9642ac658d314e2eb255fcd269286d76b594dfe9a175e2735f9ad273ea4dbb55f9c7faccd253b46e2575a55ed4f86d02cf4943b76499d32a9d099e77d377d275fabce66b5f)
(br 186
(pk 7 24 0x4aa6cb9b681f702f2508de3712fa872a58d36c5ff5cf314db13d0a0505de9a252ed970bbedd7644adb2ce79016edf66dd0736fac1b79fc1c4a929aa609ce2ef86e19dd6be54bda9aef7d8ebddfad45aeff3a9092a4ac80be0896ff0dc09cc9ca1bb6ddf0ce0ddaec4ccca5ecdd8bc1afb1d175a250beac8daf)
(pk 9 27 0x594f9de3604f4c18a570df7a585c743ca0bc2beb9cacf4bcabbf175db57bda12d7c6bcfb9af135b2efd35c0bca7b694c506d8bc9662b5e483c4a842bcd380c389939b204e370bc680cb94a88e05eab85ce5db57b5ded258ab2544b1acf0f81902f7d9b6474bd5753b925b5cfba67d2156364bc9fa77dbbce539e932fd0ce177b4170fe26217b9f6cadafa94aeca7d0e6796d312ffd9679ace7a8ced4b9079ab9a25d0724d4f20e26ed5be82f898942b5a9e15a6b560f35a83ea2628bfee591b9649aa64aff7ba5a7c540ce93758ad41dfea673242da646d943a7ce77d27a83b51396261b8db901212693c377015f855aab2653ec83b5d898b55225d30eb9212041eb294ea779d57c5fcfdb0e7bcea398d76e65f566f1b9f813894b5caca5ef6bf59712c3e7d822644fcd1d1b50e713152541e7e6da7e993cca03f654c80817a839957c366d84ed5a5e43bb))))
(br 100
(br 165
(pk 8 19 0x6b9f5f8cabe2fc677b574629b0edd2fd792a01f1795eefd5c62ba513ac94be473569f9ccc048082629539ad87fc2555d7403bda09afe0e74b80b9a497d8bc4bfe629f8067bf8cf7a7da6f075d75a01db17fb668bd012fedf5d40292eb21d86131957cf3ab84bb6371b1675f4f8ebcdfa9f9086eef548372a4acba5dbf35b08bd351227df9f6d856369b29d94c1ca2eb2a6c9f9436549d5d67e577c80ff8ac731baae36c1)
(pk 9 25 0x53031cf4f5d4eeb1b406ed17eaff676a0a17eff5c65a733d0ddd673d360f9e33d6b17f5129c9fb7dd68495923ec1b3f1015b0bbeb15957bf3ad89da77f0d901a9e14194a919e35f45303e43775cd65ebea0900ae977072343e7dbf4147db3a6bad84175b3295247176ff5d3e822b0895ec904a9f31f505798ad040bc575d92740d0ba1cd697855a4ac90afc44edff10a6dd67d3592ca6ed494a2a53efb5d810d8ca4f97604adce069969b9904c72832cb9cae424dd9c931b919df4b2d605e5fb5d29ce2da05f4e0b81c935dab0335a9c81db61ff127e91f28bb4d6bd9328d753d9424d8285d90d780671106d9732d5cfc5753a0a81432ede15ce3e82f298dcb211dbffef9495516143290f7c361a77d02b20e3a5c06085611576a77e26efce8afabbb4756b81b0df6190f4de653b47485f9557e71dfd760ec205e7515badb63a15f4c2e6fd5b77ff38edb2fd32e786557afe7d36aace2820f826e76142b15fac8605ccfd6b9645707e04b2565fde965ac2b8706dcc0cb993f02b257a58809d389534d25e62fdcd57313792af8db5d0d61ff1f969c1ef))
(br 90
(br 165
(pk 9 26 0x6dbeeeeecd54e5d93133c38073ebbc6d1e72a4a5d7699eaae369f4883a0d263703c93edb13cdf7846a7bbfdbbbb19c51db65ce6626a8700e153e9ac6d7e8ace2efb7c4983bf0af9e2340533d2bd1b56fa338c20fd5de6b6dc91c594f3283dd493125579953c0392c515d98a21ace317db766bc4c2a2b0dc9e67ab7ccaa7b2351d7a8d41ac985622b0a46e602610f35293a59f18f4ac24a98d929c184635853bc6e03dd80fbe030f01f07ce356d9d3f564568d149b6aac85f898887895a9f637020ef979c955ada11978463407f72c81df8ed257edce6b0346a9db7255200e2560e15db113bec9de569faaeaf0de3a657f1399f41f1bc7482f7db157805ec4645394fe566e7bb01337abb17ea466ee962f3acb964e7b7c0bd1a769ce76e9ee7e364946e378df89e790e4aab8a51a1b8db859b)
(pk 9 26 0x1b9851769aef4932936ed0969e6b46f38f7768df766f114f9288046f2edde9b361b0cbeec900c6737741cb2194fe12c9dafa06159efaedaab77c56715ffd21bb0b5cc5492067ccab223fe25e41c21ffd0125596140a35cea0e25592215aa4349337896faa7621270e7df3a559918bcce4aaa4937d376373ec96979bdfa67a711b4c511768fa25ff98b86d4203753e5d55e4d8bce910c1ed17a34ddc671f112fdd2f768b6ca7bbe975bc5dc5e7491b3e6b9e6ecdd97756dc1a9f35068ce7d549eecf4a7d87c52fba36f647d75a7f092526061b93e9501a7ca9d5b74d3a42e1bbacf5ba3b70ecb3e6cdd98a4a6eda818fafb9324f64c325cd913b6475f49d29fa5eaf7fb44c13a9cf942dcd98a0f641d9e652b88bec8a0d310d817b6cab865f6ff078e86ef4cfe7205ab0a4f73))
(br 191
(pk 0 0 0x0)
(br 160
(pk 8 23 0x14c2ed706a08a60c893c7473360acfb511c9580d94c527c6dae5f55d5ec7976c34a82f898b636e06f6dc9b619c778d9955e06cfb52c36263cbf73363bc8ed454c2ee7f09ae9f03f2a74c390718c113786816c8cb8509bc2370a39ebf1dad50e0dfdd34a6f94069f652995ca6038cb26007069e0541b3d7c7de78eafc0cfcb4c52479c065010f145de71101a6599531456655f9866902b0a156394f0072230c1b0b3cbebfa0e4aeac37379480b5ff)
(pk 9 32 0x154f811ef5be947fa029527d3054afb6254ce28b515782b4a15654984aff50746b574ced499bcca2552b9d28541f067fca28aae937989fdb656ac889e656aedf5f0beca134026d9b6953e09a4dad362553e10aebbbb1294e4e0ab5854a5f749c9195c45d4ab7d87f4af33d7be794c4456dbeb19495ef7e18bb42a6f007bc4baa7275be37c938847f5ed6a26b26d80b09a41f3d86248ab05ebf82ef90513fdddf1d7eaf17fa48798a07a43c29549857e73d7ea53abac9f9157994af53af9bb2ffb4288ed65117fb5662bbe955be4f758a8a957e7832e9ab1ad4e19c9eff3132b0b3d2eb19e931ea9f731f36113a11153ee6575ed874dbf704c3cdb7bc390e0d5d6ad1a01dd677c88471f4c289ed67a53f6dbac1e6d9537b9e2bb30e9ca9041ece0c9f5333ee81a9c0017e510c9943b56635e0783ec249ff5d6641cda0f6995e0c9f80e07e1c06aff726f566efbe0f52f57b13f4e648b137bbda06cdc9feeeeea4978a9ba755782606a75f0941acf9f69072f95e44c5fb3952c83a6cd4fb6fc7b58fcdc2b047ba3575866f9f8dd9))))))
(br 121
(pk 8 25 0x39835d3ebbc96dd88f38967d1cc6ebf3594bccf39a0074d0dd431686e14072f30a5035cf240ce69307d6bf2a051aef0d8a4517b92de69297994953698c6cf61267615de92ff0bec2b62892d25e74c94452f25f378d6438d6cc30a41937dddef34be738df44de4c5b4c405cc95652f0a2af02f6ec7953f600b0d7a5b7e52028d101737dbf13fc7b842dc2730da33adf26edda4c37531470a5d9c614a6902b37b2c4c376797ab6055ad90f86bc06c3bb2685d8573c9498b6e64139cbce76f11ab9c6f701927dee9c784faa0e9b6799406940d5b12f29af01e14e373fd)
(br 124
(pk 6 27 0x4d80d36523ac287a2494dd7aa050083295de03316db0a017aa33cd0a46e85fe73556dda79c45d87e9f11d9e826a6b)
(br 109
(pk 9 27 0x30aa4101e75b27929c8a2be5924e80a348d1b02f0dcb454adbbe6527b9d7e4d1cd348d8767be565c65e6ca87c36d5854a94163db62b2d25624ae2625592883bf3f95239d5ce40708405d52b275f1f809e12d65c8d2d679f282b1be7032539d3c515f32a6e21d83bed9e4a46cd26cabfc7bd954a097c1be71f81b53fc3d50e5762b196a8afd7597251f9dabe0ce6a0fd89866a3407255ee7baa4a406c9d1ac20673390f5fe1b9783f24fee742547e01eca54521a9f03939f2a05d697a346023d0671761b86dcec29293d347648be442caa5977fa7c564d4c9681b716d9abe65d3c7467a03047e10149c9fce9b8be440d2c2cc9d3e5f00f84413aeb3e52db9cc669f4e260a8a4f531bac1300e5be7314abccbe0d4bd2c39a7eca0b561525a4bd4e2e71eb67ac7e26ad9647e720d4bc6c9a5b3b500bbe710fda8eb1b6101a5ac807149cd690e9a9796ff9d65f7a8ed077e594d26e5d0f022fa545161bcd2f0a9c4366a063abf25a6e7f92d843704ce2953549d89a49584dd3e1b4b14489ce1cc640cb193b2eba3f3519787a223a0fd2c06c28ad24557a1b4fe3)
(pk 9 27 0xe70a5bb4d75bfc36414de34bc0d498efe9364b312a6bda86e2af7ae61d0361ba552f06d5d9eefa4eff3eb5b2f5054bad02a6c75277fa1174e92aae2387a1b7ff3fb8737fabfdcb20cfa9f312c86a6d686a3506f34fbbcb78dbb6ac6ff49bbedbca9528992f636788565f8932871137d8a2de538a0a7d2a9b931d5e2db10c670dd277fb925ebe2051d13e9bc639ff16ca8dc719d4b0ecd9363e40a0fe9fef94fd1b799fa9aaad3e71114271e150e5d24967bafb539fb3f108ad95074db6cc5fec27fe152657bfc75c937760c03b21d72f3439f5371f4ddc9e70075facfa8e739e35f2cbfd268f8defd76a9c75f6e73f569c485d623a6a0af165d0e3f1caf436065f731fe11e4e7dcfc7e621b7613f1ab92f0f6ede6921e93740929098bc93e124ad7e33626dcfe8631fcd2c96418866a487edd9d1274b4d2912c8473bb08ff86eef314d8d81f08f64e45f039b0dc5205e1b2173f74f))))))
(br 115
(br 158
(pk 7 29 0xf94bf1a9792dd6e72375c65746bbe5bd4027b95256dcd7c21cbdd532a0cc39eecf7f158860a1766d3dd2a7f227bbe85b6535dfe7cd710fb8dc1b108dfbcc23922428ad1f31a4c239e7406c265308fc524ca7cfaef1d790bf1f04c376db0a5e19778a40c853cc50bf8436aacfa4f1d92211181)
(pk 9 35 0x13cfe22a2632b37a8ccac7f4bf8cc5044c57d685106118d7e8cc0ce79ce231f2d3e9282f7efb9091a652d90b56c4d00867ab2201dda4a87e666b3fa01ff10eca28908acc55d410d83bce4f0dfbc99ab0ca62cccff7288963e629abe327adf498a942ff1529d7a5b39b186accaf94a2872d9be7c5f3dc192a44725f22c2f1cbb4667407e67e5203ce53fea0a7f08956fdb12c083b845f4fb9c0c749e5496bcc960ce1b8f845f2a1c3a451530914cd0e1b40081b93cc458c3bfa2781e7adf05484139fd4ed735abdde2b5071c985fd7c06363e5453cd527e8770c996c1b000568f6f267836852fbbcf09fdce8056b696e15640451498adb826454159e179555a1c5682813ccf67f5a7baf96c367ca1525a7cf3fe3ff0bf45da1cc2e46d2798c4b02b7d9fc7d627eba4296c967410cfacf7696c3663eed701c99effe7fca93e4456370be2ff5ffb9c74fa4a4228999e97e85e576adf3fe0462f94db28c9))
(br 111
(br 135
(pk 7 22 0x17d9e3a7b216b8acc52b6941d293ca26fb469f44fb93ea68c5293c75aeff18edb284bb6768dc9209f585fdebad4edb07bb4098fefa004958bf4038a9316f0ac7433934adb85d80048157435b1769cf17e807c4c0fc6974bfdb1b8ba4a9ac7ecd7811893502f58eddd9740c36e1bbac750d9)
(br 165
(pk 8 28 0xfbf88edb2a4ca09959c5fa4f5fa8398a77c193719e8577541db6af02f63cdbbd328547f9254fb83b6493ee4301aca64b7d9bf996609646c5db33e30fbff92a0db8eda93cdd932b0a329d2ee6e626ed07a7cc06f7ff128a974ca0bc3fddef83d37a75ed89b955562b5beefa9deea90458654c2321e5fb4bcfbbd4fc11ba75ffbb0863093754bacc5b280493ff9feca6eefc549d376cdd1a0c2a3708bf41a06f30dcb29b844ac952f37bfddf451e6de3637bbdfe97af4f952af6817a9c458bce23128a643a06dd93f26f65fea75bf3e84650dc47414f9c5df66e452789279f5a1061157637768017fabca1b11e72ca7c36e6152de6b0db76227f626653dfcd3e6286e151592e78069f5d174a2c5e1953952f7b20309db65d4f0188eecbfeb2cc97ffab0a7f255f)
(pk 8 23 0x46964f78d278a25da543752aced614de67cdb08889237dd2a446c81784587766ec0024f308327c0daf41c406df2c88a566c61dde1411ddb08a24bb61bfdd65df04c6d5f8df4ab1b9758a4fa6d04f6cbb0a6f733a3e24f253a1f5da443ade3ed2ac8046ec4c7dc284434b3f49ede6850024ff3cb219ccfd5bfd0289b7340b0b562246eef9c4dfa98494ab92dd3e95753fbb9cef86e74a705e46a6f764a87776712a4369f539ac13a6c95ce05e448d0692b85ee5d3ae72569565d05e59ddcfc9b507b7c11144b38dfdd253eef9cdafb684a4068f957c991586ec4c9ba6a55cd368013b4fac2817b1)))
(br 121
(pk 7 22 0x12f1d67f834f932e7092dce6bbadce3706dab855afeee7c2793e50dc9e1564b2650fbb01acb9a14d1d7849b92f7ca57f795e0380d6269ea2655ca2cdc73fb851872f93205ee497a59ce3711fabcd5a679cc5bee578dcfadd92c956c1ccbd8444f24aaf2d9cceb8725a14dfd044038340855852d8a21a8f5944c1e135c6e9a61e7e3)
(br 118
(pk 8 28 0xd70306ffe950de07df6d9957d3615f58370fccb857380d08b7f33ff5d7e2ed9b86c6bc29381303abaf9c555854fa2fb28ad850afd4d7422e9532a522fb8c52427c5fa81614a9389f40dfe05eaaedf26c6e613080fe11bff855994fa62979ff9b90a049bb28d4a359cbd45681eb105cf9bf9267580bdd7363a97b6d8997d7a1bb90d8a22973fb926f77e98a36680bc3713fac3afaf2064193e27d06f02aab1b513bfbddfa3946f79e42ac52930dd35ce3bbb)
(br 75
(pk 5 20 0x17d37b67326d09286ecf221b01bc852a938c9e9671944e209833bfcf702f9a829f66eeb)
(br 124
(pk 5 17 0x1bb291d4d96e4b5fa2711dae79067325594d3589e37)
(br 104
(pk 6 20 0x7f9ad2f25a270d8a4b6625b80d3ce62b400a688ac89bacbacb6955073ae69746cd6622b39e31fde526cf)
(pk 9 31 0x1ae22805fec2c29c8c7ed3cd642317dd930945ab2d964817f4b2f2592eeb9cc0c83367be3e3de7d397982a4b6ad7ecf7997fdf44eff2028d2f4ca85dafc190bdded4b0aa73e92d0735c17af8ed71234f8a277992817aaeff9a02f227b2730a9c7ed020670d86a589d4477b5740bc6d5f7251338b09124e258295863650bf9df1657efe42f05ebe4b3bf7ac4df6811c48977f479f7c44d65b7fbf46cc206f2319ab42781fbfa17bbe227305e804f2b2a755c360c2a801158514b04064e5b289d559329afe77dd3d9fa75898ac967c4f4389f84e5fe6b4d312504ed59e4b7d65bf59d7362a4ad1f318a47f77eedae39c4cb36f817b0a4b44eaadb63ad87adfcb6af2dc9689eca3eaac720bcfadb2c97a6d8db9153deaf38151b3643dbe157bb6b836e68449e6cfb26101421b67ffa004fa4fb721925a8980ce9bb79095b2ba54b0bff7c3fa1626db2ddae4b44e79f30a24dbfa503b361b065df325a4ec292a274f4d25ec2be111c92ae6227d13ceaf8cb899ae0bcebbd2ca59657b13845522916d8c73e62a5e6d702f27a10a294727f1b017bcadf7)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1.result
