import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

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

private def cellTable : Nat := 0x40029600193000ea80075c000c0f5bd50001e800771e879cf4bcc7b1e53daf21ee78e001570004c8003d1e077cf0bbc789dd80061c000ca001cc769d93b6ec400180ebbad0004e8002e9d474e0017a749d13aae81dc73e00141000c039ae64001ace5b950005e8001ec0027a000230010b38ae2400408e1b85000f7382e04003b0dfb7d0000a800844003fcddb746f1b9800199b86dcdeb6c719b538eda1c86cce4b65000b3800551b06be000eb000a935ad61ae6acd8b54739a98003dc00334d3b4d0009b8006a1a468cd2b45000618005c40008a000686799d33ece400214cdb3468199342cc4002b2001f1000fa32aca4003d2001e264991326c84000f8c7b1d000d031ac619662e0017d000d18001d98861e0019461985312c218a60ccbb05000bf800289805fe0018d000db8000840040cbdaf5000152f2bc4000860020c5d9752eeba40039cb9ae45f171800164000c6001de5b96d2deb61705acbead5000652d2b417e59e00161000d72cab2400314b1ac50006d80021c00288afabc5815d2c2ae16656cc0ab46a15980038c001ccabaad000728003515454caaaa50005080071c003da00203000fd29aa64000760022d00114292a4400448a3a8d001118000114450ca2a8452941296a014e4fca7a7d000e48007293c4ec9ea750008d2729c1504de0016f000a326a9a1364cca8a65000ce8001b1304be001624b92d8003ec0019895a550004d2529412c49e00179000298000912448e0004c489218001c92047e0005e4791d24a8e40018c8da35000c28002391845c8ca2c499152628a40016a000c84491180029c001dc87a1c4410d80034c0021a00049000fb8008740041483a0d000068000210440c82a0442101800119003fc849fd0002d800158fc3ec7e9f4428f92167c40027e000a83d8f51ee7a10c3ce000ed000fc8000d8f03be001e43b8ed8001040009c759d43b0e98001c0e839c789cd000b61ca72400276000c5000918004c8e037c709bc388dd1c66e40015e0015c368d980045c001006b9ad000f0800478d434e001b4348d18001f8d033c6a99c360cd1b6660f232c89994560c98006240003a0002c318c58000c0c430e001c2308c18006f8c02fe001b02f8bd18e5e40028600091000491725c0ba2dc5d96d0005b80025c00160599642d0b116a584002d6000d1000e28007f400432001f22a8a9800098a829e0002e298a5800004000320001f000071425040000e000022789d13e4e0a226e0020e268991464c0a425c5592d000e812a4a0ac24c569242b89180063c001544791c2408d8004bc0014845915000af1124408c21c5790d000de8006988420e0019e208818002f8801fe0008b0003a0fa3e4002703d8f5000560f23c07e1de000950004f0ea3a4002e8398e5000cc800494000a8378dc1c06d8006586c1ae00165000780d23406a19c388cc1d86510a324001c2001bb000d60c23006217e00083000148000fc0003600221000090b22c40002200212158550ae2a05a14c2d8a50010a0a22805c13e00201000f509a2604e12e001b8128490ba244003042388c17845800694002ec21885000ad082200440fe00173000c88002303c0ec1e875000b48006ac000dc1b86d000e006a1a4001e4198640e0310721803e0be00085000d98000d40009415855001048000c82809e001e6098258007682408c148440b02105a104001bc0f83d000678001e4000d40d835000890320c01c05c0e82d000598005301404e00089000e98000e01003e000500380d8001700c02c08815000988002e00801c0480c0480502a0202e00c3180432001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x410001300000000000000000000000000000000, 0x69400c00000000000000000000000000000000) ∧
    ClosedState 279 (0x4010001300000000000000000000000000000000, 0x469400c00000000000000000000000000000000) ∧
    ClosedState 279 (0x40010001300400000000000000000000000000000, 0x4469400c00000000000000000000000000000000) ∧
    ClosedState 279 (0x400010001300400000000000000000000000000000, 0x44469400c00000000000000000000000000000000) :=
⟨(br 171
(br 155
(br 172
(br 117
(pk 8 24 0x31f58b958a946f9530bafe5de9cadef9226f3d68920608b11b98ccb70b5998aa61bffe0d6fcdc6a78a28addf7f90bea417f377bbd12895ed1c6b598359ba28e66f825e3211f8f1d190929bfec1e5e8cce619dfd26fb77c8e42370955a2b57afe1bbcc8f6283706e8e35a357dd1cc561af62edd858736abe5bd9b05530f774be95f62b78de965d15fc9eb69ce6c66cf926eec35f6ef9be2f00dee911b5919092c912fb99234467b0deec9b77d5eb892cd58b9cd5288dbc0d5f5ea5b86ef7117f906e1e37fd936bb57bc6f1357c9eb844ddda98bf8dd86f4f9b31ccf6ce3dcf67a83cf31b84e9)
(br 145
(pk 8 33 0x2dc8486d2bc8e37bae8579bbb206e50f53a430d77c72d24a91ae9da7e519ec246f8f37b730f59dd49cc7e1296ef6930fdee430f437f370e425759c7b5f2ec3b0ee8d6fba0bccbe737b050f7674fd5e9e97c0a0a70fc12f320c56d6ff72bcd76c216726eebcfe436d85cdeecc7b37d206a90f58bafeefadc72bb3ee359b9ad66911cea9bc91748c2bbaea87ebb007a65e247ce5d9edecb2449ad29ba0b72ea5f599cc030fd0779a75b665498dc9b5fc722b6cd6d793d41e40ddf35856f64ac5f4c3efcebb02aa5ee095d77d827503c82f196d273fc829c54e1f8370fd8bbee4e2d339f495b0cb355230fd22933586b78bfa6c95df1c9ada48fe5f48cde560f22e0295b26fe4121ad34b)
(br 159
(pk 6 23 0x2fbeaed4d6f905d8fefaa5e8bc81b175e5dead07111c3c3b2b637a5e626b1cf381b7b9b87bcdc6e0bf9b9dfd8869fd7f0dc3f45ec5cd4d61204835ed227386fdf)
(br 166
(pk 8 26 0x7ddf2a9ba0b538e5f57389bad3ea37ce48e398487efb26ee8f7bf80bb67d8dd77eb11dd5d6b61ffce4b312256b6bccd972efa7f15ef1b3f6e15dec3726aec12219d9cc171cfe4b37a9367bd4c1dd5b2e43b4ff6b7a43987ef1aa6175686af3c0c62f75e582ad3b0c5fee7915db81b6c3baf5370e52df2238f5743b091a9f491ea623877fe2b82ead3d5536e32ec6e738749a1eb22fb5d8ec8f6280be902f365c93605568b923c5eef11cafe755b1c98b53beabfa060ad8e4967b9b0dc87a71e3349d051c9a1a5c86e6faedb677b4e2ba5)
(pk 9 27 0xecca67fcfc9fd1852efd8a6f9eb1bbc4e2a6d14f5a1936cddde3d86f7a4dbe51c431378bae2d48ae822b60e2efb4ebd0a73cfece74dabd52f979e92c58bcb71db5835e308fa6bd51922f679fd89bf1998f7a4430f3c651bddd3ea8a4b0df6d882f0d3d56e87f07a2f35b11b6c44b7b2179139f33ed3bec6e4d0acd575a4de4d919a536694369d9f3db371be4d093d66904ac58bdfe1b9eb91962b4e5c9f655de66f935411eb7bbea91b38bc67df3bfcef0786e4310ddf1c9de0f73bea2e6c50a517206e0676048ec91229edfe07afa57d186ef31ecdff60abe3d99b8b57a39b69d62a28ccf9f1aa6bd34e2f10d79c5c81962d49ce91bdc459d30fd87e1ee67a4259d8d02ed7e6e821af1be4566e37dd3faa607f206a969cf56a777cd6779f3ce9d30a287e8e519eb8bc867b0d66ea90fdf6c4621b8a94fc41620ed88fc8ad2258dd83eb05c0fef37c8135307e8e8bc6233bb06bd7f67cd7a6dfc0b92dc157c17f5b22f326a5)))))
(br 158
(br 166
(pk 9 27 0x12e7d738ae0f029ee33691a3dc3e94b7fd1d52cb7ff4792ec462171912fd9ea07d68f73d5fa7d34f62a3b95b6a9896bc7bd5b0712ecce62c89dc1a572dc7cfb878ea7bf38477d92dcefd0f95f49c0c2b2ee51bef11723bbf42e0f8eefd34d1c35ced2f5f8cf18b95db81fd5ec3eb4c0a1f9b605f1934f18cebc6232cb9ee44b4c1e6fbb7d9c9911bc3332bf9365df6e70fc7525ca749914b34ed9760a738fa4c6e7d53f92b1773b4e2bb6c7f98a5f1814770fc2419cb96ec584ce0f049a79125eebea156d85d1e4bf91776e621f5d2ec9605754f96f7d83e3debc96bed35d313480bce1ef63d76e02ff92c3ee06d2fb079c96299d26620f8f17d07dc431cb962e394b87eb42a0a8e3976d87ae5259d5c0abe12025bc96fab4cca1f498ddde5dae2a992ddf0dc72e705de34f)
(br 170
(pk 7 25 0xf9c65df8cf19b72e4485ff38f54c5caedec025df911e41a917feaf12188e975fdeb0fd7601268b97c90cd6a90fa8cc8bbb70f9ef3f25d9ca3975fd5233316dbe5e332f11724d7ada73d771358043f2184897b73dfbe4fdeb238ab456c6675769df578c35367b824e47b78c96f587e6a01172a95b976ec86f9e70dc51997386e39fd)
(br 174
(pk 7 33 0x2e8c71be1a252bb074cf74f5675e6ae758afd3780a66be2f86f95cef7577d95efb8ccdefb5d1dd85fa37f818beabbc4335d78c5f379a92cef1dc56b30efafc20bbc5edf7ca578080a3a930163c5f6738a2ba3da43e37d7e7c28c6edb11bd27765b8aec3910c76c24aff90eaee295eb7789de1a9f92cbe57db27ee06f96e318e448e015d95)
(br 201
(pk 7 31 0x6aff27782ed4efb864265c56dce6b06d0ef6b5f48eb89ea7b9375ad27c8583d265b97d1a0258809f26994998975f7c92de71e3114bee333abae83683cf77eb7247698fcd30cfcd786e7cfd815e3)
(br 186
(pk 8 24 0x397b825f55d57bc6379a63bdbcaefb3178d7c2ba178572b63ddf7d6c2bbe535523fce5fa5f4f557bc67f84ae96e3705d8b9dcd2ea16e6aad2b86f847c37b56b3ee4db4decf51ea0a2a4d78c8a8e3a9360ad2dd4bb657d46f3a97d1515d14ebe6b54dec75d3096f65f33275895e3378de6bb7a8be2afe3fb26d527a8cc966ff91e6be05f086fb54653123cbbf4e537a7fb7789b6c8f8ca980cd36a5bbc655de29b0517ccc7eaf8093424799d57c5f4b33b22a95b8df76698287c9afb1b991c53bf9c5496f1bee3354df662d21e39cded634ba0f3bc174bbf4f700425e26758ab726abcf302af91cbb767a966f69fd2f1ddeefaaa4f525a7426bb3381762ae83c3d0d316f19bec2ff9abd76378f)
(pk 8 26 0xbe1ef26d64b0fa8c392de8dfb85a6ad3118b9d8e23cd8697b5f498b90fd361712d74beae20bfd49b5da6927f21ac8a1f7b34cd87a6726eed464d848ccc5f2fb8f3097c6e4d92cc5ce9f8a87df5a90d4feb7ccd94752efaf2a98f26be466657d99c55ee7a9031cb9d3aad1dc370a85705c5f6af61f4e93a372686672db1ef9ce2d4f481f9b7d8df37aeb4d3a5f4f55686e2bb1c3ea39460f8cb477651bdb5383bbda8dee9b0e31f856b45f091acaf15ceff2259bceb0add8dc62096977dfa9b2f8f747b90d679b7a8d1e1d0dda466b77daf935531be1f85c2fbcc24549a3b873763ac75f61f7e4a3af6a70a8dfad8f656e995ad51cc8be0902588a85f6df4c335e5da6ab5f73f970d67ac7c2a8ea9abd7c7b6f17c04ca2fafa1fbed769d26977e47235e3))))))
(br 186
(br 152
(pk 9 30 0x579912a09e9b95536dbf4ff6f7b2680bbd8150a7ebd0e43f74af5f1ecf30c8ea5655ce433785cb369aeb1c02eb6b722e330fa3c9ae63cdec31dcd6b6bd41dfeb72a3326a3c7a194b48c11cacde0541d14cea8f05aece74dffbd92c3e91d695ef5957d473d39ac02f12ae430ad7bda3d231ad1ede9f96f75fa1beaf42798ced8e60bbf4d645c02b715aeb9d7c723dabd7414028a95d98174790bf5df15d5a39378cf5e054b176d47ca90fbbe6b7e8e42be6054fce6bba7118b723917359225f1c815cdfe2b0f934664b0174fee0f72a6756bfd1e1f22e3326b9fd9763aaec56baea9547b10d3537fb226a9ce46470086fcbd756e6daf866f639a11dcd2ab8e7eb69c7b8e639b9c2e83ab4831718aebad325bdbf44dcca35918e6025442d3a686ac8c8cbe7b8f1570509)
(br 145
(pk 8 25 0x79b7be5a5362a6a1df8c30afa39cd95be4a9ad2dcee56cbc4de97517d6f7b3aa7adabe4de37f152fbb07696f95da5e1cb799e2981c523698c4b0bcbb36d2c125dbf5ecf59da5aa5eb4e91476919176933d4dd43daedd58baa443051d74a5dbc3a0b56f78dc71028ea2a7f59dc9b7147702e13f205a5cd4f6e28e81c4436f15b5bbf4f0bc3dc2e9b1ed946fbbe15b7907bb0ada2ba857f522ec7321794b9be456ad38d6a65b85388ac76b5d1a82d763dd8e6b245fa5da99bc1f1e2c52b269acbee823b3783fee355d985e2b1accbeead1c8f976451a56923f9228a8de766a37dd8155378cfb8f9d52cdeb2b3554cdef6ba6b2479c56b9cf5ba87dec57a46563b41cbede72db8168a3de92473620ef6694deb754b02cdf1e37)
(br 117
(pk 7 21 0x1f3122d5cfc6af268d6465df910d5e1f59b38be1605b1ca98e854dedee973c7fa35b70e93588166a4502edeec5480577369d2582999c37bdaec97661fad198bba5f283b1fd524d6c3e6f4d83b7a34ad379ccc456090d1e9cafd45c5f5d04662fba43c198787576c26a5dbdfb0de733379acd072ec2cbb7b60962fd80a8645c170497684ce37)
(br 175
(pk 4 7 0x909ad761f3aa639dc8aa9)
(br 173
(pk 9 29 0x2bd6e660bb08e43ed34bedc9a5bb298e9d3d53f043b1426f6debdbb1095772bcc142face5f79b4d3a0526b985646217d52ffb1913db4caa6de2357a82d3a5ff18d42fb982d766f5e8f76702f4dee0e18e0b77c8aeb62a77b9eafd26b35b5ad8ada755e91b4cde331e8f3b769a47f24d8ce0b7569a74bc8436f24585edabecec2a654c2edb48dd48af719fe48bb35b75b69becd4de961dc15613bbea429d2f934c721bc60b48edc7b750e5a8d4177a8f761a90ea572f084e439b5b78cb2c56d9ad9ea6a3d1d6defb623a8eabb7a91cc237c8e6f5797edcc2f1538c58e57d8a3d6a6d61a6d4db7515383b2a3173029bcefeb0aa179887f517d0ab197184f5eda46d7c6308f7f5b5c7f1573a9bdec3d9eeea839bda6a615938a388fe757f91c56ce26f27122ec7077e5311ed9cf9db2dd34e5f19a9992e30bcea7ee975b71414e63a5d7d22aae66c3537dac247d952141c12af0acf5babda46bb30a3adc7619886eade258cc0a91aecde1f7d5e64217109a42e30bd148f3637)
(pk 9 31 0x29df67b1f50dcee4bac5ff30dd62e0ee975e97d76f77b2c569c14d2f53d5ef206e7b69c2c5cafcdd910ad9723bd91bd5e5f5f592e172b804af70814ab9bd76b152357af25742f1be15dd42bb58011b8247b7aa38570df62f957a68ef1bc6f7b7d9a9d57eb40eee77d5a5ee6ac7f05c9aba7aab4ae3e58a19bdb8fb2ed382e6b7d4abe12465f6982e12051dbf41dedebcf5dd18adc7ce75e5fe919d417f19c88e74137c6b90fbc711d8c7f36db1b5f57e9def5778c3c2afbbfc8a0a70faf3531ec37dd04cd361ddd5a706d172699bd797ab8ecf50dce4d5cbebac6d0829d3d935b7abb3836bf4332e473ad0df0b8723579b2ec1fc0be9d1c39aa67b2a1dfe5e357bf43742f3103d8e5ba5deaefb2bcdf3dae81fd36e82d390bc375683683b83cea652386efb03fab5d05ee5cf38547b972b8b7258e6c467af3bb949a15f1ae97f6c471f4ba760a1f42153d43769da5e3a9))))))
(br 170
(br 123
(pk 7 21 0x54cd3a30d5f2687cf6457de6e3eb95526ae74daa6738f85ff3773afa197ffb3b0f75f1307de6e673a6faa2fe1056be17276c7f7e9cd5239339aa3962adcc604291a989bdd5cf82e815e91d66134b99c7e21a5dce9bff1ec76fd42f9)
(br 165
(pk 7 24 0x356f7b7517d2e1eeea12640981337431ed23fd08b52315de6e3dd4c86fb4bb2875629a3af7cbcf3813f266e764b8676298bbe2b6cddfa3f425d4776e39cbaee3dcaf1aa6c125cbf5a4d7c87e5f5df3374d84aa4cdff477713e46a64c47c66ec536c70f1958c5abec66bb3d8ef37a31888ab16053fa8ce45e4665d0833b14764237)
(pk 9 33 0x146ad7e82562bd62fe3b7d466e73dfd6b762e40d79568ccbcbed757df5bf584e556d118671e0da4bbd81237ea61b99f58a45799c2f7ebec2f9b81662e2806334fe5fb891c7d17e04bab720588fb39799b69c9bf19796b0d212187254e6e47c465f16e024e4a43f9b8369527666fe35d3db538ba54e3b05397d88c5cb818faab63dc39812f9bc7633361ca399bfebbfeb17dd38be40e9c3eba476b34e1c91fd6715acbfce27f6e9b5691cba1238c32ca209acbe16f9fa9359d6cdd717daeafa197b7ecb81f88c690cf58e61c84aa4cdcecad7b77c6f9ee648e3ddaca3e73371dbed75ce474d3c685e06d2fa7b6a71be2e41722ae2395d206efb9c8ff526f4e3da056e86971ee25e8ea5f65be099bf7da711dad371e548d1eea9568e5a71edacbcf8c7be734e760ca5d76eda79b18bcda5e3c651b11ba8e63b1c91c6663532231f50b5)))
(br 166
(br 123
(pk 8 22 0x11c8eff0150dd6da9ea40cc777c5cfab9d510caaa69fd7ffd4715d3d206f5a7f0d55b172ef8e5ff5e1be172bd367ff3cbb4e0f6f74739ce41e88ef24bfc89b77ae20f2067a98e14e23aa63bc724dde4b88d1de7d172973dc97fdf5857f28125d031f39ce71bf60576e0a4886a3f119366f83ee623de49b8396fd50affc1e3f0ef4b9ccce8e6255bff2fe1725ff415f3f7c3b88c37ce497f911c7e77)
(br 189
(pk 5 24 0xb9ee1b8a9caf2bfa3c6ba74b9ee6d5a677d90fd64df38b90d206d26392e8e81)
(br 165
(pk 8 26 0x1ec153ff58b90f5f215c6ee70ec24092b93173577d8cb2e63bbc818cafa8fab1e731df6ef9a56590362ffa22562a5da9d1cf51ed8bd695a47224f51c86ebb323dc8e2a77eab5f61fbe43aef86e0962e2ae725fd66fa3b3a9de7707756bbeb8fd4f50dc54ef3aba0903048373d7498e62f18ecfd0adee9f91df6c7f56903e74317117d3977c56da9f490c7bfd1d5ea39bdcfdad1ec2c3d02c6e6531cc67f184f9470fe5cef0ee8931c818b165c0a4777fd6227171de370eed6d3fbc4fa3bc86d4eb891df541cbe994f7569fac4f531c7d0f)
(pk 8 32 0x2feef4b99c3be2337b51554d2ef7105ee820e235447791a998d674f57c9d0469ebb769ae8d4ee5bb17671eb660efabf67ac6fa55a639d047d69cd4291a15d5a1a3ebe66c7b6704a38c882ef9d21e239913615812651e620bb522e9fde35c57f31cdf3bc323f1dc1efb62e67fd1a5af7c05c0be915f6c9b7d9ee5abb5053819dc05dde052ad9f5e369bec91311ab917730147ae9c5c6a7d2fa9be0563ba2473475adbbc56d762b8df028d26cd33356994c4341b9f4571abcb80fe5df27763faedf64b07118f5b25c74d4ec5cf55fd5a664bcfe1f4575db05f2a9ab48e88de30285c761bb95027532724b80577b4ef71b53ba9cc1d473f4df15df511c05fd3bc9662fb6a3dcb90de7))))
(br 184
(br 165
(pk 8 24 0x2f2f328cdf1ab9db8f8b46ad3eb52d2434fe5d99402d3c89befb2ed7167d794eaa55e7174cb8a35f05056ecee1a70cbbea2fd7bbc37d5ebb54e09769a0eff521a6d5afb9de5c6f2d26afb3b2dd2e5ff32b92eea7adf6cd6c1240d53731f55bb0abc56cc79b1aa476604b78c717608ac1fde936372cf495a6637dd87a31fb8f07e3a9ee91817d6fb5e4c73d78ba6c97d21d7d67667e6d0ee3bad0f95a3a848ad496fe30df1d80beb2b47de37b54c750effa91b4a5dd6c3b954338abe641c80353eb12f5baf265f18e4ce7571dfea399983a69b2a3ea604b790c73ad0e6ec73fb065f1948a90cef0532a6edec47d19eebcfdf381)
(br 123
(pk 8 26 0x175e6f88c8a4d19becc40a3b3986fb148bb057f398a98456f6d31bc7e4d0d1d916dc88faa15a04c725b35b7416e58b8eea90ab9814245f699ccdeaf5e6f41a9363f9d5795fc72b7446732452ed618b4cdf1dd91549a8bfe6f5f7d8bec72ab640d521bfa70aa68d5d9f810aaf8cd2efa845e06a644867bf9db996e4d1f92e570cebc6ab7051ecd46662160fcc5cd55ef6ad0d26bce23a3)
(br 95
(pk 9 35 0x7ae7f032123bf5a6d36aae58b9e33bbbee77dfd433c526fad9d5b8ae82b646e77d9ccf7eb1dfd48a1df7cf5f14f5d8a7395a33d651d8b2e24d14a3f58c7be3b37a6f4e18d1b4df640d5a2b616feba348c66fb189621e87612d4ead32049cdf62b023ee0476135f057bb31569cee9de935c511897329b49abd02d3ae2bade72518d3ed56c7b47dc5ce7aceebaef92eef0d2182fa4626f51b4c77531ee0163f8ae88d755369dac5f5a56ed3a230932d264515d8b8e762b9c58a9ad99e043d0ed6eca3572232b6bcae25bb4faa26b6f5111c089813a958b5a19310cd8af62a5f569c81bdd669b2284511ff4996ad5e57d62e7acee35715b755ceb8c5334ef1988ec7bbc7d577c2df63d8addd2231a2240ad6699734d4c88d752e357028676e7248c4588c97f58ca04b7f181462f6a99eb3b207ec3de7eb14cfb2aa697029233b2f8ad8686af11b9d1ba888c8f4462b7b8577b2230dae77d49fff6a45495d88ecbe4d990d1f)
(br 88
(pk 8 26 0x3769d3fb999d197da73c2f39c38985e83ae277fac963134d7d4db9edc7acee0556b9cbeb88eda70dcad8775ef344673b79eb812b50281911c98a3730c74f847b69c46328cc6e69d0337911d5b0ab4eaf259bc029fb8aab635748e04d3a7f8f3d7fa06e1ba74ff368d3a73b186e20e29fc81abd235d378ae4c06d371aeda7d664ab677a91cc66f11eebc7291a3ea63dadc0a4d499eb730b90c408fd763b692f8a9a34463969f59f6335baed234d162d4bdc115cdeea625d78161bc7962f98b788c6ae51d48f5afa231b911a0631d1ef7114eea99bca99c9ac8fd32e7ac1bd4c9891fac15f5d4aed3f154eaf79ad6d56c7573e99205a4de328f5dadd3f105822262348d0c43223b140f5bfd6b317ccc434b18ea3ba10dbe3cb3af0575)
(pk 8 28 0x18466310a68c7577541cc8143ee756abd663aae2961bbec19e1ba19af833eb6973b78b733811ddc4243d62fb5d0f985e2a705bf55ebb5b82e053a8ccde04c797f1b986b4b74b9e22ac28f1de7f55b153ab46631fd029f5519dabdf6e2aec373204b4ea9abc33bb81a92e864e4862aaf5e4ea7da3c765dbd193dc6f2624de29fdf5733d600fd5a760b49d96f021d9374784c8124dcebdecb71365c0a9324f4e8f05fcca9ae9bd1e0b5692e23)))))
(pk 9 25 0x25c8a449ccf57c937b6051dac52061bf02058f6b7a325eb5710cc4640c328a7a8243b478d26dcdabec2f9a8d47be4377d9ee7a829d7915d0240d11bbc9b53a0a749afe639b8df640c177ad2f9125c76fd239dc1b8b911afece23f7c69cd5741788c0bdfdf2fa98e351dc8afb5fc17ea97f9740f38627b8f4556bec543e479711c663b313b88e81889049edfaf1947232064ba39faef1d814ae11cae8ff58f67d999f21f5be12a72b4c4caf934fa0afa18a2bd64b95386e7aeb7be31c5cb14db5f752b41f023daec0bce1cc7d8e39c37b15f262738483d823b6fff2b431e6ca3e28521f2bbbe22b6dde5fe5e6705c7b972fe0b8df4b912e2f38f7febe0f8788900adba30fb9c3b2abc82feb37a5e2308e31a3755df7f9bedb4b8eec24b0936e04e74472649a23f903f02470547f08df39e233ec68378a449119d88f26ef8bf2e159b73fb807c78366c031d8e8ada4cf705d8464758103abf82b8e2e0697778372b888deee82fb193a0cb8ad882f2cb1d5ea0bae87da84b99ff84e9)))))))
(br 161
(br 120
(br 158
(pk 8 25 0x7797d26850f922a337d194dc3d799fd3ab493d7611bfec9e4a3320443dd19b5e4eec5277c97e306d0be678f4cc205a1c6b4b699a6c4b940b25d7af9e3b300cfb932ce3db906ec24f7dab434ace725b3816ba3a57dd8cc0186b9d369355b2b6e8adba6ae1b3cf090f36bd6d36f04e99f315b0aeb7a6da43e4b3bf1edb43b4ec50c69bb15aebb338c93f3ef6138f762e9b5182cf6bf8bfa641d79d466fb37a044b49abd67e7f71369fb7a4c5f2b0f5747fb7c786414c914db6de2cf86eb3277dd0ed309)
(br 118
(pk 6 19 0xee1c2c8ba4605a5a0eb35d3ab480619ea5df695902f5c7bff0d2b435ce15f7c9ebca6da4658a4488af5c67ff07af8a96305b4dca9b811380b4b8f21c4e7b93)
(br 182
(pk 8 21 0xb145f13f3d7824e74b1ceb536d314a465e63c7b43b7958e6662bd232b2c8d6099f4f1edae5f608774b48c39a506cf63ad727beedfe633a1c2b24c7b8ef0edeea15dfc3294bcebb9c1d9b056ce9e1dd64f46d6b912e727e117d79fb8564e1a760d0d806c23da1e4c52c1927ce0d60f5c6623d83138e86f230cd02cfa4617b0dc2bfb816ce14e0c4ff64986a3c8f27699f74b35f099c757b8c8cc9e3f)
(br 198
(pk 7 18 0x21c455e5aebebb00cb2fb305797b08bfde6cbfaa536fbe10aede0dccc6bb782c671e5773a6d7f3371a6391e0742b4986a439998dc7de14ee1986a682459c194826c28575f52efb4c08be814db4c8abb2ca53097ce72fe375c660f09d64876f12cd9af9b8ef37c78ad48b4b388b8b80d87cdd122cb4953ce0956a3d3c7bbb19e0557)
(pk 9 37 0x3d856947dcce56d30ddd23d2c7bb58670659097069fcea73bdaeafe8f39e4ca3e06592ecdc289749a4f6661dceaeaa7dceed747a46478fc1ef9caebd7956a7556cad8ef40dc0d02753eeb257e0c641fa381bafa4ad1f34b376f0682fbe9b3fdf73aa795e3de970355b1f48bb066fa919fff548ee933eeef4d9d556c8bfa06d79652355065ed74373a9651e277dc3528f68f2d6f06960dc1be95d9ecccba5dbdb4c76270ad2cbe5adfdce548fc4670afb352983373d72478367cd3bb379aef66ba4cec12549de4d04fdc9fce7ff135fe661a0f5bc8f0d0dee8f68a0fcfa091bd36378d19fdf370ecf77db06a977dc0d56cea55fd29f5858a5673379d93c7d48c3b092c58f207dc6717818f6519df8aad955822713fee33177fe7713a56fb9643465a468f138cd2891479153696204ac4e8f7dd26334dafe2b9659bb81a8caa6f8ef6ba063d75e526b8ec9e73259c2f1fbed57037d2e7703224571dcff3e8e63ba94d825f70ee3e07)))))
(br 115
(br 165
(pk 8 25 0x670cc5ffb03aecbee14293da536f91cec533b9d65f53edce762385a1c2967dbc19e9866be2b6fabcc16b89a7662c93dbd849ec289b591f43e0985ce8a698f7e7379581abf178be0d5fc62b4a25a998dbeb2a91420c2896ada2f4f43e738cd3cad5f42ca59b26df50399162c5e734399c363cf186af5e2b54917e9895cc1256952fa26e2f69905a46fe734eec67871281d3d81166ce0122452cf8d5c6f8aefaa2f23d02b161dce39ac82c617e98b3f200dd8325f2c82fd6f19db1)
(br 200
(br 106
(pk 8 25 0x228ca30b2ae92c741d2b004ae32a28cb0ec705709538df3799c339591d3601a1cde7ad46fd27a14cf39cfa4010be9959ce6ba01f3a0e87171fd807158c8573b82c6f615c58e22cd8a2e2ce6ffbad0aec1694f4e61d43a8c035fc1d6fd71f6b22ca53f4c9bd7f5199600c380e290f48a4b327305341da9c2bdc92ac55c5aeba0cf84acae59673ac8b265b126fee238d1bc6fb9cc7238cdfee5434b243e993)
(pk 9 27 0x820f8e0546cf80b94c49222ea58589bb726741e3d3a93141c234c7a0594c5632de3178f4c62fb91517a8d9f47b95f65225874abe67994dc2bd3bbf10c405776cf35d25fc9e30acba1a555c5074b8f7d8cda53a25e119fcc521d40a4ea661378485711e059f317ddf2014e99c1c582b8a0e0c2f4a09d366e3300914cee732a30dd26542ecae9acdaedb1becf897e3379a7e6d28f34eebeea30dd648169d8a40863c09647df37a32a61f36b98496e947072eb792f930fb0e1560aab48ba32de8a5d8f2df73b3864b28f4baf20e3320e54cefbbddca3bb9c66d29b3ac2b228cdebbcc09bc1bac8ca33a393daeef922336966e9b73869d659a98cdc6f9558ad7a30773e67c3bd9cac7d72a15ae23d4e4c31c091fc42a3e318703a571e40b4a1dae0db3ac519e3c357f19a4ebc4d82e62af23fb9d291d46cfbcd1e8718b3a149e6f11424c9466730e71478698afeb30fb03e373))
(br 170
(pk 6 20 0x117b37617e8012b45f56db7e306f15666533ae2d244bf57da747f99bd62802198beecf3f933ee6004c9d8bf8fa1c26734dbe457f725ea359)
(br 195
(pk 9 31 0xc4877155ef98bcce08cc9e63abf903917dc8e1abbdd8c62e8da318cbea56c090fa771c4eaf7938e3ce1a450b91f2a90fa41be3f964622f92c760111fc2c3ea3abcc9831f12254e6f0de17079de453dd7162fce738dc37d5e0b8f2be046386e0f02e8e7b8563ebc9651fe61963cbe596082c572062f0fd6837d2478d4a252b4f70dfcd46d287cdc1be473735e08c358cd3cdd763b2906f84bfd8bc11b5eb05d02ab91dcf763378379c8a746d1aef2c7f0f9555a5969e062ca0e8f51a1c8a318f74a0f2cb10a8955363020ea1cb3ecb1538ef40d6b09bc8119714d6cdc1e4715ff9da435ccc8863e3798ad5ef9739eebb0d8bce8dac7f66e599306e32db92712cb73ae25515db660b799dc569dfad2488eb293bd7f0d66e6678c4b8f0ee4c1a635f22fc112bea5f43e628a732751c56de6fe3323f4965ebd7)
(pk 8 33 0x1bc358b914d6631e12c363cc5f62a95a6faa05791d91e3718c999ce71f5fd46126343b1de024569e457f2f9730e0eff36311fe63b612fa51d17c345f34e461d8fe478dd47c0c8f5187df652612ce4d7955b51afe1f10ed50f935b00c352bdcc8aa894172be77affe693852c90e2bfb8cf92c398af2fabe58487690e8abe4c64df75fcb2438dc3ea32aed9a51e6906b0c787df77da52ca0493bc99dcc631ee94b2fb81c39da5ce1c55f75d82e670dc3e2951b1fd79cdc69d7c8e698f35a141aef34a505cd293568ac837b87cb2b3612060f86964e6bf82c6ae93e7312eccdf5d719)))))
(br 165
(pk 8 26 0x6302699509189be7a874623432b15934c7e158bd7639967e469ac8e703f718869646faecf9331d939178695c0fcee8bfea7debcd3311586967c622f63f62148b8adb12c8dc398c8e6be0940a1d77eb6f08778df62b4a6f7b84dee2290e9d55a332795b36d231dea1b8e6af590f5acb287a9b5f2340dde313ac81f6c0dcccaf6fc273be476592bc6e7354c55e3f31e3271dc524d0dc1213fc9f35efba159b87ebb1d876f90534e9d4915dab4092fb178cc203d3067053fad89de4f57825a632e10fdaeb5b730658c38be27b30376216d38306e5f7d99c1bb17ea0e0dd94f57c8689c6f091beb37d51782d538f)
(br 172
(pk 7 25 0x69e82fb3392e3cf756995a749bc6c1bee6269313b18d4c4751a1d79d3035cc1b1efb98a4c7e0fc33d38217e4c767bb6de35fcce4d25a8c12c186eb37dd84ac69dce77fac072554a8c37079ee40c174287d85148f4987aa30faf22c8dc8a0b92f7cd3178031daa5df0f5f72caccae2f965796156a3df634b7a4d230fb9a8d664b22e675da2f78c1e1b824d21f0df068505fcdf5)
(br 88
(pk 8 26 0xfb92ccecf8cdfd62fb1b12c58504e35282b75338fc64f587e652597da72506aaf1e7da47a6e6fa89455ccd071599d9fa9c7cde923d95530f5461b1718060b7dcf759b4ccefaf9aec319f6ca15b7928c6e856c9c01d3258d61068fdf55d8c9d8c622ed203b9b092da6fd18e14d3bb17d287c37197d70612b99ee321f2a8ed46fd60d761fb377dfbe39a4c966f77c3ea30dc64aafd79ed8f33b69af34c338f49b0779035468f59499340fefaaa633f23981be4d62e69d60c16ba4b37bed82d2f90fdb6bb1afaabd1e330e18c951e362f)
(br 170
(pk 8 33 0x6265f20ad7dcc260a705b6ca9017c98cf5c8c2b0dca9e9de5f562698fd7619f1b05a5f6318be1c33cac245e73c18c517d99f219c186fe62390f7fba3cfec3748df2b360d76f1b0aeb0456c3f69da5f52fa2f671cd641cd7fec168717d0eca31ff4732b6fa964876239e7cf3271a767d0ee626b1406f9922be670dbd6e52c9e7f66e5ccec271d8fc3b45e636db4d83f3f70658c8ad3b4824d38bd75bc31c3965e35182c371e04b943f33)
(pk 8 28 0x661bb22bb73922c1a051780d91dd53b2cb49223313bc631c5ebe13d483b277d9659bb940291aee4c4a8bd769a54937e45f09fee7ddbc27bad3259d1b456e63145e939d1286e3c592adaf9de2bbc6db4ea3e8c686623964967993a4d3af18e71e217ce2f1a091283c8197d54b94170f8a46547b61b9a6f77d71fc19b9a0e8f66e5960d277911c77a3c2f958ee8bd8c3137c79d5c3d15d837dc56d28d076c6364d849643dc681c8f1b867792fe5f1995436f1b6d3a2ba3c07a319752a48ffb6710a9a013592291b1499539b91dce1b255788bf724fecc615c78de3f7317f062b8c64bb631c5eba006de1abf8f5b797da731cc4c989b86eba2e3d30e398fbb1a2f2b52b4c689b91e52498cd1d79337a32c87c3719ef8f7fd)))))))
(br 146
(br 145
(br 123
(pk 8 36 0x3ff5689b9b8d3f7412c9d4d6549abbcc3aaf3fd8e449dbd961da2e24414e41bc53f0e95757de42be54534bcb8f5426badb43979350cff6a2a7817e7053ba0b72c221abd6e7523fa1c14e346d6721c2e5621d144390c76b70d2be77b2d441737c4528c3938ba0b0b9d8e62e1d87415b6f314a5ec21345c57f395e6ae3927b8baad98e0ba891725bb4ee3548831ebc7687512792807ce25f342a5c8aa91667a1302ae23bffb789ef3319067b9033a964869fbc42b5f7287426af4534bcb8f5575b687c1048a782cec564af17984cbeef9574bdd56da5d755e874d0166a9fdb5c956ca6bdd52685276616398907722dc8760a315e2ba73d12447e43adc3e0b9176093536ba6a4bb30cab7312c2018eea26adeeabcd46ba1f25c08a856877fbd8f7d3)
(br 115
(br 173
(pk 8 25 0x15ede3786f2e9484174ea899dd4672955b2dd82a29661d215cbcf3c8897944bd7e981667a98e334d77e23507fcd3ad32ae42297035b875cc2ca52582e854bbd6420a1bd29ab48a417215f1c5632172bbe4521e7cf58f72e465aa6c7f2780bcee577d7939d15a4b27617d578156e562e32dd896992cbe638be38d76d5b954c76579b66aea00dd99f051d4ec2e1ca225d7825b72cb1eec564483a4b02a98ce6a1d731aa10af4c2bf28ed4654e29c525e7510b977e1485c200d4d56c45738f9cf364da78d30b1eade5f5122cb84f6bdeb970fa1ff)
(pk 9 28 0x54f3e1ea75e6b7c548adb159940a2242e6d7969d5c6852196514c9b1f02fd60f8dda4c73b2526b66aafe26f9c75576ed8491113fedb0f411b54e83edb7fb39868d1e4d8298cbf6e1c0fd6db61e74095a1630d1d49286e8398d1ebfd106bb9b515f031dee45f037b89a99d7f158ad9656ebc87caf8fd2c2a982c0b66514b6999f2dc0b4506d5e4e64283995ca22ddaaa726b6a9a04e071e4b59b504669930de1cbb2142ab4174bb371c0cec023a85ab4979f54c75f30d57ead93da93cd06db34b9b0a782fa560bf393c376a76e41192e31b52fb9526a942c381b87af70479b8561ba51eec700615b54e1d99d3d2fb170f411b50538119538f763935b1aba89d0bad2dc3885714c6599f4e82cce3508d946e4170e56c318ac2c9e375112abffd14a22b02c916a6707bfd26117cc02673998e0f57d6967531e596f))
(br 99
(pk 5 19 0x2823a595b9963f995cad354a5e7b87dda2715864ec6f8f3515)
(br 107
(pk 9 28 0x8a439144bdcd8f3e43b384a8be639ff8bec5d237f80923439dc6a93ea61aa5af1cf943b805e43d13391addd62e14fb2c14e43958bf4dd23029eb4f52461669c9ba29fe1f022c8ff244376fa1d46e162cb393aff8707f384d6d6448fd69e6b210acd4172e10cb9724bf99925ce7cdea4e739c230dcd61e98eed0a70b90d7ebce0e9ce772eb563685685ed30539df2ef58ea6aa0857a91aa41c09ce86d3a519ccfc097954a795e64cf93fd60af2e020efab9a7438b905c35dacf93f170adaf4ea569ced817afea4bff9daaf553bd16ec810958d5703a643bb3b9cbb8747a2e165171d9481d03aca290f50740a2eed63339555af5b973e1922ade5c0181b4196279dd5ca7ab4cf3652561399ce3467f9ea487839ce67e1e043ac85e3a4b5a1230f26564ba149743798690a767203d2b43798572ffe1f4348763420a4799bb182abd0fe3b9ab8e2e060b8df873995718ca473851ab3f02429d60ee7d5ebb245f53bea4350eb184e5c0ee6edc619e7a73a2e9705ce5a647abc37e51ee3abb71735a13375686e67077b41e22bdccdce52e6b72d5b7f93f8aefa82e67c67bb09817cde5caf6318cecafdb39991f9df62e0a73cd29649fc7ee71d9ebbb39d090d53d7)
(pk 9 39 0x35c380a0dcd6290ebb461bbb7479e753d231c7e0ef5b0c70787e45d2eb702e709cec8f41c91150b2168c4bb5d47ce20946d571adf0fdb94e838ae283a3ffc4a25152289416dc3f1dbbe0bab5d6cc6a332250eba8bb2702c3d107f86ef3a3ce4ad7645ca83e16e44e0a70ca0ed773a29461cb2518f6530e9845872b3d60a7457106d67c0283a29cd669ed78b7226e5b8e87a4bf546bf3d1947745f74eecb2851a46486f3a2767b87c562530eda283b5c3ec5eec2c2e5a5a632b78702d8c1dfade60b5d22874f742894d9f318acb2d3272faa65154dcac898e0a70469b137256bbfc722534088b520b32a14b2878f0118e4918f1db9dccff5ba04c67b8ac119cc3d2ecc87c7385b6d467c0ab733c38bcbd6a96bb3e273dcb3a5ca44c7805a2e6a986743adc4dd2f0f92e374098e01a6cd59139964f772b9f487646439cbfd8455a76621d1ead73bfd3f6a4d2f9cdb6011ac9d66a94f)))))
(br 153
(pk 9 35 0x739cd2ffeb88aba0a460b2fdb8adaf22722bb45f33238853cc5e0e39fdafe7f9db6f1e39a5a5e318f42c8ec9ffeed4bc9afb5fd233989d664b4ea3fcc12ffb9915aebb47878cddab9df74627a3ee8eb2606a788bda57b187e932559897fd7f645f713c38732cb1934aa5de75fc593bd8b8ae85ca03682ef3737397d33b957f4f0ff476f3ff9ce713b374f5fcec3b39d66460751c864c6f13a589bf65b9083f477da5ec15fd2322a4c9f76211ae282e0f4b9ea8f1c9aa2b8eede1fbed827daaeb323f371bfb5e231f946b760fd2cff275fd524d3b64e1c146a13e5cea0ad9d5262b8059ba466253adec67a90aa70eaf5fd364756a8cb2c7f167fc94c87209cf7150e98e2bafe676081b7097c36dccce53b41d0e4b3d74873c3fdd523327bcc8b87e02995fc1fac90e964d0080b230cdcc1b26c16915db0cc96d2199a7d31e3718c2bc3868d50afec151a5e7991fec5d6b1e21337fb4d8eb1e9e23fdc33c218e8e944bfe27a3ea4fb43c98d5642ccb8ee477ad0e7514b3e4be6e3aa792e594213cde47257555b631d68c737f97d86b4cde4cc81cedfaaf7244968f7f8e6370cdd4be9646ddbb5278ed0e61932ec6e97b)
(br 157
(br 119
(pk 8 21 0x16e0b36e86bfdda4c9a91a19a8f6be4d12f17bc41402ffa38bfaea911c0ba6a9979017fe4623a5c8a5902fdcd33ffee052687e6bb744d31ec6a9abebbfb478ffe7624290d232c91c6e578ab5d3fbeaf107fa6c89ab3e628f7310d2357bee2cffc08970d51e754a3cc5a6fbb5f370eb6a51432886d3dca36e39117221cb176247853b4e51a986e1cf28e7f635d33d97f2b16f76edf74f)
(br 113
(pk 8 31 0x147fd1d5754cdc6453df17358687cef644559b8ae13d9b84d65eb398b2be4b95c545159a9b2227a38f383739c78b3756120dfeca609a061f9e7760d779573d99b956448ec723c260128bfd757d77070ef943dffa190a4f1ecd5da45971ab1ca2575d21828b230c28d3c2a3912ff2efd6ad152182ea9d13528e6e3a3d8d46f9d6fa90d3c5159ff0fc08971d25d3c8127aa61f35ff645cba602c7b4e80688687efa935fe0ff4da76392f7676a178be3725dac3e76c78ae438bc239ee5c4f753223eb8e40a53cef5161151c9d8c71d1affb4d17b1097057fa2f5d2153cd68bc4570090dca5d3b5dc3869b1cec2fb1daa040a62130fc5f87fb89d33aad82e55317d6a4ef93)
(pk 9 39 0x188e77bd3e7055fcf576ab53b84c45cb4e0baa59f28bbcf72690e2f015d472e56b8c61c57b9ded8b93502d754bccac59ff17d3c00c38f785a6b71ed88e5aeff153b056977b3dc728a7fb5c8e450761e4648c7374439ec032b729d4f74d98ed4e9f91c8adc815febaa2d754b9917d983127b374dbda4645c87dcbcc2e6899167fcefebaedd81dc23b66e751ca1ce6d759bfc7e1ee0b26618f0d0893a0e6e8776adfd62e47715cdc66b4d854f2e66e31ea4b22ce9d8fe750ae56ccdc2990a163add84fa38b953361f3589e4bbd99e71ed5e878f1d4754f431c51efbe662f1edde216a48a871d50e4c229da7e2baed2362e8f45e430ca7bdc3f07e5682a2fd30f72e629366f56c1be43a182e97479de9315d52c5a7408aaa68bd5e45390b35234619725d3ffc1f95e62f7aed5f7)))
(br 197
(pk 7 35 0x379763b1b0e0a37c4eb361197157935887ceed0f717a1f48f6c39107435f5f30dfced2c22735bcc6f1af700b0ed2c2fb48c0feab62e46ff29666f671ec2e3cc6e9cd3b8a63408fae6590863485a5660bb4e02b99c8751d31bea2e5b66610e1c3bc14690ec67b1be6fa0bfdc0756491b3b082e69ed1ef4e3dd68e63469bcc383a3f0ac5ec60dae71c9ef5326856b92a5c9ed3)
(br 101
(pk 6 24 0x76330579d480b0e3be740fdb06d1a466c62b69d63f9deb26718c05596a6943337391774a106b290e61d31783614d2f70750a655798efb9ee6987819324c7b82995bb4d2e4f)
(br 159
(pk 8 29 0xa90a9731dfd964698aedb639999a4aca9c090f7f1663cfb0f06bddce3221ce686196369cf556b37348d2c8c6c5dce77d4bd834918774f9834f773c29eb73aa57487d24534fd8cc7b62bf9adda21bb3bc3f8bc16737ba3b0fcf7210d45edb4eacd760d873298a14de327218bb18dfb8f633da3b45375b31d075c566ba77b1722becb2e75fdd4a3a44783da3da7b9eea46369979ac8bc3c326a563a8fa8447fac64e463691a0ea89572131b9464f62b3dc1df133ee632aea757d0a4d17d75a4ece70be85ef876c665f6a940903a477edb58722f7d9ecd61bf705)
(pk 8 28 0x1eb59216175b1236e2b43f3989151e9d1d8166247bd9e784851cba990f61dfd98f3d49e67b228053c429dcbe9b15d716b9de4f2caa4cab35dc8c2b61dbbba3ce752fb9452cf8167532f590b5c86872e277b5d0a9e87584841df9ccbdbb4b217e5feced25e95ae85a90cc8c433b39c5632c7b99ce459b0ecf69e1909adc0237cef5d8ae5f2562de191f89198e852cb1da1d822a1ddec3f2799515990bb4ef5487d36d75c56fa67daecf6e567c59d1af1cfcc9d327ac7e51db5b9c54f3ececd79b23e1d2315e91bc45edef6ed2cb22dca75a5f64d5ba46622cb98e6c74293ce58f33)))))))
(br 152
(br 145
(br 123
(pk 4 7 0x1e6de4b5d519343e37d1)
(br 139
(pk 8 28 0x2149abad4030e87da52f7e9599d7942c3add0731ce8213add52d6ccbb650e6b43d4d936162161e8854843e67738d68acdb6632fa512b4e2e13a1d2c5943b9873a6ecd2f56af2f73282d4576f613e121d854415da1a95f524e54beafd278a59fb74d92c57dbc39e6879fb943a357335953444f5f054960b5da8a5009ad0ef6278fc1be955ef1ab508f639c38486779b997de32cbade121c87670482990e412bb7687aead3)
(br 115
(pk 8 25 0x2a79b987a016992d44b7676bfe6315baa730d5cd2952ddaa09abf6c339df94372d4aa58cdca9cc749bd30e6630eaad95c264d3665db7a3c7335ba1519a336caf78d0c38b3af5fde35d051bc252a37d782985772e512e132d2bfaebaa698f3cda9868caf051a9fffc67e816de6b0e755fed3b35f12a44ceaf0530c80c1e29735d896162b4cd102bc6192554c52f1afee2e6efab4e15fd12bbd665d19e7429bc9e87a91aa8d14d8b9eeeaaea3d66ff3542b2ff3975bda60132afe0509)
(pk 9 35 0x38ffcee1359a7edb02ba087d712f9e3d22977edc1287cee1377d669fdb69fa6edc0fdb8297d5a913ffaa548fc270e2338eae82405eb66b2ad93d0abc83cb2e1c270e98e6377c5721f2f8b970309ae8250ed38b854de49e0e3525ed3b409874534ba85778e8da60ab0859ce4e0ef6e1f838817fc0b596dc93af1a7edcc1dd6cd602e9a8c422735c39530a0aff98d0a052f94984244e2db36ccb0712a47e851776e4eea9acf3eb69f9e3090ad19d5873c60b5f6a155489c74c80ae84a59b89cce5dbc6eb61f9098ffab710b37b32583b0e5487e932a149eff05c799f0ee35452cfa105ddadf2e89e3c433f728ba526aa7f66ed37302f6ceb00a46105768f1493c65eb56b04850c0567d0ec65131f990f5317752ba1fb96bc2c9a7f43ab77683b448f2939dd2713dc910f5fedb196a28a5217ad9f43896bcf59cbfcf3324f73b6d7c4b3dcbe39e7c430bea19ca147d21d8c734a3aff40dacfd4c8c35a98981439d4ffc31c8d82434bc04399484da6fd32b3e3f096f))))
(br 139
(br 111
(pk 6 22 0x8bc7ade2fa93577525bc5eab664ea45f0a3ddad8ba5e657dcb700b37a978c9ef16db726525a8855ccd66584b25f3aae2f678f4d7f)
(br 120
(pk 7 22 0x35086728526a464aaf5f17c6b0eea489b79105f7bb3d9839fbc22f9d432f6d3ef8d5e7072bd8d5215a5eb72dcb76afb870e6f254c299452c2efdd2ed6e733d8ee32fb1f2198d5242018ca7e9e54e4536a22917fbe21eef39f7a467c5376ccbb8491470575ed2f187e91f286be343849e7f7)
(br 170
(pk 8 35 0xfdba5935bc5eb1cdd9d655c86c24b117badf9b9c02e0632bf44e76f5b38194b5059e75213ab8cd6e9e777e309daa3ddf632675d833e6f12ae4f071e64e4b00a684f6e17d3f7aad508271a742d56fa74eadc8acd96107ceec72013545255cc675a7e260b7bb769fda97c52ae33adb9613ae7c0a6fd8bd5727574da2e48182ec6d3adc0d7c0207f31bd6424b099577d5e2295b90d9f26ed832da89d772334e853dc02ca64b09d7c838534bd6e55cd53374d3c72333f3f3ee890a6ccf0e0e57cf193b986ba4d6e75b92c2601399e6fb32875d8ad52f634f8f9426e5dd342add855a653d89c264d398488bd0a209f556cbbc566ea961259d69f9572e94b6c27f1825231f974bff7)
(pk 8 31 0x47229c8486b2fb158e6122e4ce93568962c9b626fb79d4b1a14bbcdc737b8becd9922f0c856a52f3bee751cee2b32dc0a5ccab9da745efd57aed1d2f339de855105f54475bb4cea2b6fbaf27be2e23dfd0e15b59daf377b4e6321b371c8059115c97e30ea7ee5098d495cd523c6d4757ec56f676d10f717c94dcef64b5e456c67ed2a4a5a6f3733ece41d3da7e2bbf517bc6023dc935f97951adb952a215d35b92dda9fd7b3e2fa6815b731ceaf6ed7da4c32c8f46ecbb213bd9b8b925becc77eb9d2f2f8f8d61c9379814d452ff1b9d0e4a4e4bdd5439dbe31596e4ee7ba1ad49d5fa8bc72cf9350e0af8f4c240a49a543e2b4fdb6872c97daa746496c26713a6d26ba1d3c7464627f52871fe9))))
(br 157
(pk 8 35 0x8bc3d8268947098a470aab7df2a7f73c7f63943b3704ffeb2ab777d8b914b2d37d5e6d38e7f6ab934ee8247d43814417b23a7e42f7e8413cd3fbedf719058548ea41cd5e019df0aeab6c9af1875f767da6cdea4c5232f9985709b33f58faef10fee9fcf6ef9642a6f8ef9b44740c37d888f5231cdc48fea71c42481965ee33bfc55db6c7d70317205e706fe6ffbfe3b50b4435d68df77dce0541c175e6ede3329659bd13ada8ad6e42e1398f1d1a92e8d9178fc78e89967c66fe35d998216eee99bece5caff06af9baed0ca25954a143f7fbf59f5bc8c8517e8c39ce69cb7f1d172b3e87269ec2413082fd015499f9f9a7db0fce74d1aaf953232ede37410fa1b10ccbff74f)
(br 111
(pk 8 26 0x7b250fdff398d89f1785612853fdee3b9957643efbc6ff3fea69b429eaf645cd31f85564cacc4f3fd152f5c5a73bcff7b8b921a2f4298df7fb2a6bb5d6f337252c9170fdf73aa2f6e51e1ea7574cc1fbf87787cb2918ee1d77c6c7345251931a1fb4c71ec9fa2f3f7c6657f22f778269e5dbffb4fbb3498558da73f73e39a683fc6ccb9d4c3c7fea9a1496095d2b22ebfbb43ab3919e31f9535db78e691aed743a8bccea4efb59fe1e270cb5)
(br 159
(pk 8 32 0x751a6e21b568be1e6b2cbd90ef701c721e6e67be943e6e0b33721a1e7e0e63d445c98d7f35b9d17a1ed6c0f076e9390bc7d2efe866148709024c6871902e634fc4e3906d078efa48bf8a5922f371a7f368ac6f9d482c880648d0e599d55cad6c85ef58a45fe54f45f439449ebc9f95ce54495e770e5cc43faeed0c8bfc413a184e7785214edefb3e3b825e32c8aee282e7d0097ba6d8bc72f12c82f56c7569fd3c607051cc029f4e70ee50fd5377c12010e9cef582e734daa9bbd56dc509d659f33bead391da52302704b8a0a1df13da1deb1ed9d0fe759defab4e04e7d5363246d20723cf79bd495e0cb4a7e978243f2fb52a997cb2baed3dcb2c4e437367de619bb728efd18bd231c95309e60bf7)
(pk 9 31 0x479bc8bd86887e2a63c74ea4a69dd84a1d75688c8e65414e54ba8e4698bd7cbe9e75bf673b4e1c0f69848be1647bdc1be4aea256f5bb95ce651e1d55ae2adcd6e733792c93cef66fdf4da5eeaacd74518f1900cce32c56ba17e2fe7d2bf9a43cd2bb0e27fd805ddabce6fd1ef84ef2a3ad6b175fcb2d36b32cae20f37a3d0f5215097b12aed9bafe4f3bc729b5d47bb4cdf72feaf0f71788bd8dfa43df5f19c77b9e2f1ddfa519bd269083e69e379c8be919cdda66c89f6af872bf94c28bdf65948cc49cc16b722f6f3d9955a752b7be3919dd0c66fed691c80e37cab7fa3da1d5e96a47328b09d473e3097dc1491aa627fa35e4fe33e1f19a6ede679950c824dfa62b288a82c2be62cb371c8b23db30a8e9760a18f474d0ff63aa731bea9bd6a9158bfb69454ad785e9fd8b8e74a9ff48555b9b8e756b39dc5ddbafa1668fd8452aea0fbe69e54c25ec6f2117ecc565f4e75e42ba46a95bdb3738a9f3617f6c5c9234f27f0517dcc0717f37698127713e6cccf362ea9198c72bf7ff))))))
(br 158
(br 139
(br 115
(pk 8 27 0xb701b099cc8197776ec2d4377553a54b2c0b9788fb941c34b74b00257ecfb7510d98374c6b2687166650586f5479d11bb1743bbe0a51d66fba29bbec5d0a4b0fa8b521df515ff67c75af09ff623b54392da4c8af0bb75f02d66870d69a4cd4ac1f152f8ce3baa52eb8d111ef2ad0dc0dd1fec1b91dd4872b0ad2ca9937c85f32d22b33e134944c937f21b92c25f1bebeb27877cfa1c2fce798f37daf908751c4fb895734cbf5e26e2f80b3e2af766717e0e2b43f89f2614b49848a9038f8df26434be1b96593ceab8b1)
(pk 8 25 0x9df631c9cfa86ec174f28949f6672b3dcfb1b9e696029ddade1cc138be65f3206f9fdca21bed9ce32c4127ebbe4b693f7ccc44f79899fb0e31bb4bfc65d989aebe3a27a4cfd322fa198cef011a5a88ff50490d36391af8ecc7df9e109d6e4baf9509d0f5e51f92ed6e4f076e20b09c570d1efb67ea5cf70d5c7c35a86615a43a8e15578af72238ab497f17613ccce1a757d4f30b2193d0bf223a5ef91dcea4d00c2435db0489d770efb85793b6c3ad56e13c382cc71f84bb6c45f29ff289f60aebec3a4b3ba329384f2ff18043a51f90d74ca7037f3148acbadc26f6d7cca3563849b634ad7d825227dfdcb3870a58823d1fb10b557874c44e01bbd3))
(br 101
(pk 6 21 0x43a898c690cef2f8c7522fad2a9af03fc6108fde37ddee0a2a69ce2e95490bcef1f5f5f31e6df0a37bb58b8cbd6fb9a994f37b848f7318de4df2fd5ba5c9ed3)
(br 157
(br 119
(pk 7 24 0xd3a2322bb959f4fc9a6a2e5f6a92bc5f7b78b3ebb7fb2255c5c950bf453c7bba626993c7e4df8dae7693d0c4f1ee5c69a615d763972b3f74142bc14bf44abb9497a9bf4f75b93d761bb3e62f1936fe2697c16631e51f9)
(br 201
(pk 4 12 0x5db1155790cbe640aba7b86acdf7)
(pk 9 33 0x1afddd6e5d5244c23a1b9dfb341cce2b69b7d5ec12651cef70ecfafaa6af0fd761abddb857e5824d2dc5d2fa0e55c86c705025ed0e35af1ec12549a4f47ef91add99c4f5dfd47386a14576a97ff2e89ef6097cd980dfcc857ea7f5f5487e2179da7328290c0ff1b1cf62fbbc432ad709e054fc02a97ad6b6bb6381d4bd8f75f21f80fddc6c71aff972ebb7ea7693d2ecff618e43ff5db1a202ee83abea9b093c1efd3286ef93dc721b8f08236de363bc50a1f206437d4026520d840a1f8f113bb0032e56883794db1d0543a6527beb47e46b4290df59d1c95314aec3f6157bc6b76a06d0fd3a5f55ab321977f46c13a63fc54d7c575d0d4b90afd4f6b451ef90da2886d33d91d0a4f2b10a05b1efab4a217738799f55ab5be76b18cfe7e9caad9121cb9dfaad05de300b6d5feb1dc574d8b727ab4121b9aac5b9513d45255c9a677dbe48ef36d984ab8282d533f55ad30486e75bd6448aeb743b3e62be15d7cb976867992e9b5f7b92e85017cc16a9935f2afa91cebc9b8cd6fd7d838a6d05db94fe6fa5f48a7ab173abd92f3617e5d36f1bdce751efa7e397695320c7fb77d36f60967c564d315b87eb357a1df3f7)))
(br 159
(pk 8 33 0x5f50e6f07bf4af379abdb221d0ef6f31f9dd1923c8e34caefab7cd5e63b6d797dd85ce33197eb940f77c79b78cc786bf9bc68e35ec1a720d4146417e387159f6f36169dfbda2bc6e7d7c3bd0a39739ac169fbb464bf5f531a57d341a01691bea93bc260f1ab7a149a21eed7bc63f09782d1478053a7b1030db4e435fc84d6d2af00c3bf56f9f5f319bb3be5f1b8853c7b6a986bcd66d75f1dd7f7dd524d0fc375d8cdee028630500aef6db5c5769dd51dc3d21bdc85eb54a7ede010dc668778c3f26848f7f23a0bd8e7334472fb8257433f22b3ddda54efb1)
(br 95
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 163
(br 120
(pk 8 24 0xe378d6e7b0fa7e2907d4bb7865a4757471b6de3568c87a2bf99ee197b0f8cf1ff660bc784db3bd2ebfacd1f6e0fbe6759d53ca286be2f93d09448a6c266bc327b61333098b946ef8c643ba602e4f5f19f28be32b772a3c3a6f2261c6f195fd6b642f21548ee38de29b48633cf81da23f1ce87bac5d5254ba90c9ef35c466ec30bc4ae13e89916e652c32eaed5683d36babfacca25f8ff36e5a68709)
(pk 9 25 0x28854f1dbb0877f8d7cb74d3efeee567d531f2fbb725fa20b7d8cf9ff9fe7b8d01e6515874fd191c8ae018ad83c566335bb427cdbcfbba37becc61a9d15b0addf251bb1e2e2b719a376191f8bf0e3ee6db7ff87ebbaf2dc5f4f3bc1bf296333f50707adc41fffc61f097e35de90fc5faf02f04b79d2895b7c9fe3309378d67505cc672fc824bb4f0247e27f8c6bd264f196e66fbbdc9786b2a3283d1c20758c389769fb32adcdf774c3312f4884578dc7e7879dd528a24f705884cc349f6e0efbb009ef6ef369fd4314b5125ccd7c2bfd856c72cc3c1ad635ba8eb2127f67db9798687417d201548adf2fa83cd615c25535daeb786bb35499402bb22c3985e328b7aec34ea2b33994c63c67c84c133b7006d64bd69f61c4676f2dea40bb2a3c3dd3a946f8aedcbfcdecf8755e6b36dfae06297dab4d6e742ea549e72e4bd7ad6dc0df5013bee75b87c5705d9f0e96f5297620591fd2b0b172a637030ab4d913ad5b1c605aae1295a9b959f0574d0a3c96fa9bfe431c85d4defd610fb498ff2f7615b09bc245f4302ef1a7997b))
(pk 7 25 0x34dec25deccc9af36d866f3d2165affd805f5aee3c056dbcc86e279e127d10540b442467877b55c80641a7a8719875cacf84c163a8263d763bd08be64099f887b69fdf6d31ddbc1f077ec32be33623d825ce32c8b4dc5703172cf908eea91ed890c897ac9edb19fd4323f))))))))
(br 173
(br 165
(br 139
(br 162
(pk 8 27 0x1ecbb62ad138ce5bdd9b8d84890ea75ab94ab92e0fe37c67489649a6a158dd842ae613972ae1d23aee464b91d5a59a24dc383ef909028f97b26eec569f8144fe648e14356dc8c4fe5d46ed840a521c97d4d964ec14b3e850486de7233daec77f512e088704aed440b2e3f11deb0e9640a153ea10426fac8d4e43f5687fc6216467b1ddb61d3d6bb0587412012a1dd76c17ab8a8fbe40a0ee3e76f18573943)
(pk 8 29 0x1ede34297cca095b8edf2638b6c5f58e8715a2ac23b2ad938d5edf2278fc438559a22b9195aa5df5485329c929c9ee2dd99da82a7bbf59576d9170ac8d3f39814be358704977b9617ccb9e62efaad42cc7f56958164cb6a028fcd50eddbc60182476f9439eda530b2d4ced29a1df21e9ec03b71582c7c27653613d8bef8f373eaa9254bb37048be9ec14e2b92b36238bb4bacb543b0be477d6c5e5ccf607ad7d6d2998e55cc716533543ddaedb086ec400dfaa95f748f315bb5b9e74452cf945edb6019ccad050fcce5b84a1c2707ceb0e8ce955a299193552a20e2012479b909ec0a7bb2cb08ec3f42b109a38d0a41b4b05ebb715a7e838047ab9885623f2ece62a700a7fd6c855ea2f3091f5bd9764e5da396e76512463b6384db871888f7616056a77))
(br 145
(pk 8 35 0x2de14aae766e7aab50e751d874e67591472cddf54e8b954b4c02f30fc29852a8b7f3725729cc875e873b894ae5b6de15af87721849b79f1b66ab7a7a6c23fdda0e9b2a56928e4b2c1f978c37c2857372515865acbad82da83b1f2cb9cf5b9d290a436f36d7c2b9f0b3eb4f167c6259b094abea6f738967fcdc6a84bd8ea2b530df094aefd3b9ea05cdaa621fac9bad39ef20e2390fdd6c9e1f42144aa0ef969a1c3f568852727f5ade37828b2c8b84965d04ee13f5b0250e14e20e1fd1379649e91a1c12eb6d4be9b97)
(br 101
(pk 5 21 0x30b22ea8adb979ab5c98e24d6d3a0a683994767ab1fc9e0b3556a5e87)
(br 133
(pk 9 31 0x2a158fe5f4f556923cdc3f150150bdc0de62e46dd5c8ae512a3ce63bd68f5e5c0d56c5cb4cf5568faf36e53fbecaa6f99be915cdb427ae6c17df5e6e7a8dfa90ce0a33355cadb007f6013125191a75e6515f479b6de6179beadb27addce45d230fdcc337d944cb73b3e4f799bdec45333fd9d84b842b2f3604e88cfb67b838dfb90a99d89847ab215b79f587bbedeb37d0d0a163a82c2a451db1eb6128a8edce590fa8adc4a6d30ac542d8b949a48d5767caa4205804eb76090fc0af3579df185f9bb4a5c3e4a8f2cbd876554e9082c56eb68fc26713d6c4aa1fb727afed2e0985024f60b3ceedf665075887e3d417a6db215550ede3d93ac4aafb215d9230b7287e8f02999dc7d91454ce4d4d88ba74ac3ec41637d13ef08e70e690930c78c454cc850ce5c7e2190a5c120a4b92e843b43428560a737b16e9b2cbc53f690fc8c0a2178fc84f7b6309be5db7e607)
(br 178
(pk 0 0 0x0)
(br 115
(pk 8 25 0x3344a1b37371aa61da79b694fb6f15cb170a8590ed4fd5185eb2ae82cfaec917993d5377cdf2e1f691657d30b130bed7910edca9a127b49b8d8b82c29cfb19b9df50f829da4c58b8711ee56452bc0e9519c550b0bcedd9b804f373185fd05f60502ceca97516e66b239805e60557b79dc9728fdb9485e321b4d0e55145644a687672448a092ec2c771136f8be8e7ce6543b4c3ee82ad78cac764b915bc3be9165d40e1895c78ad6afb1aa5053af2199dc3bbd79b85f73439bc2b76cfbea37f9cb8353bcba29524da519b8b822c9bcd5c37d2f3d2b43b4777d3cab7a423)
(pk 9 37 0x624cf2378cace683985ea23b17217d2b4569b16a73d4db0e2c5c2b0539cb04eb63f05b95c8caaa961002564561790a0e0e856dfe4c272210e273511d9d6c14fa6c5e60907414ee22547ec2bad279ce0bcdcb76391adbc60b5e41b5f2bb1d8a9a79b81745d4b72dd9adba082476af39bcc0a0e2fb3bbd6d29ab553278f976fb6145c870eabcbe3b28b9b8a4f54bbefd66e617bcc0a096131cebb90ee0e3a455cc63ca291b3e012f8142be61fa5e1ab98f8c626393c85eb1298e4f74e97c03b7579f67661730568b39463d642467527996dc12d3628f43a883f3dd5aa27a836875cd840248d1760bec0ad2597295484d32addabcbef3166a60c595e6ad7327aa46f908aeaf05aedfaa214828eb533b6f10855cc36c0ec4416993c2a8669acb25edea9c8c3bd7aec59050156eaa609836ebe3ed7932acb37159cdd5071f18674a435793c84aabbf919e3c675693544bed3093310e3b8e684bede45c9b7ab0b375e459d2dc8ea56fb058a97d568467ac843aaf1dbed0ef18a97d56b5)))))))
(br 109
(br 145
(pk 9 29 0x48c3f7cb726a12e57ac864297be4328fc74a35e3b805bc9af105aa609f8c1d28b5698d5351300bc6ecbb09ebf2987721b959f12ecacf87f23247531bd8d0700935e3312af671a89df2597d5329abc9af1831214ff44e6537ed88ffd53557caf6533124f26b6761da88152c3aafcd81243a31465e4af55750b2be745f651aa28d403e255ce6578a3afe70992ce6651d53d9cafe50ab5e4a975484c9ed335bb6e40b5db786995a8c3e6f0b3b0c70b25804d54e912050edbc0b42e56d9cc636ba80bf3a259d2e770ec5f6ba405ba869f542cee6c67a9bd9763d8de7505e727b94271f8f6c7754d5b64d09e463298059f0eb7b6d2310d535eaaf902fc6699bd7c5fa312236bdbe52d376e3dc85fa5e5ac57b5ce876f60188756c5f52b1754819ef289e73b953a5300630bcefeb09cc2f4287506b69f9658ecc482556c5727b75b6384e1dda953826c631c77838d69630be6c6ba383)
(br 120
(pk 7 24 0x2dafed7c11bc5a52678e8b3eb769b7217e4d835b9123bb572aa52e6f2686f2aa15495769bc77633d19cc33e0eb19b8d0a4aa93b8d5ec6a8e55de327a6d8e2ca6931bd7c849a3527a168cec02daaa97c67c1952efa15a4d66325212f9d87696a21baf145a9bc2422e3a9742add76af250dc963b27)
(pk 9 34 0x761076267edc8bbe4eb31d1e131b7d92c0ba142989733591c9d05318c1d0a6560b73462aa8c2d3651bc6be0d917209a92b299ee3185a7e0dabcc8c849651af9cca33b3abc4631fbe5ca313e34db055357e987615804c6fdf186337c627385ef2731d71fd762bf7ccdda91d0a728f8be3b314a27d5b2dde36da8d0739abd0b5266f363a92b374daa4232bdce7322802ca629ba99cecdd0a47250f87553fb28d52477a82aec49e638daa69b3518d1cbbd86a76210bed53adc8adee6b54cf57b1718e5a7a473a8d3cd46a11b492c245504bc6af0d9292f5242674bcc43a6fa235894636eab6f63135a90f76ee61f83b04f3b72354f1aafe917c15e97345c5e5af5b09ed576a93182fec0fd3f00b491d3d76093da5ef97dabcbf2e1ecae6d47065d99d6e4b4ea897c6e3501723e0d36617b72db25a14374f31329acde4e1d9a552bb172de2760c9a62a26a1f96f9cebc433910ff48e3ded8d7c60b93)))
(br 186
(br 145
(pk 9 23 0x1427ce753acc655cbe6a07414ec376d8769709027cca90489fe4010e8ecd6b72c9eafd172135482f94bb8385be77775e41ceb5313523579ccbe2de0fe318ed67997cce3a2dc6bbb37d56ce647f2a11fca9bdd542bab4cb721f90cf0a1dff45715017b477c744f76f19d835cc53099e327093aac26700965bccbb6b41c1c438f6d3a57875bc2b23398bb2a6167131d74c6b5f1e3131da4612d68863b6d852c0ba3e6eabc6f58049602d38afb5386b66a134a5332c63b0aae0cba29117cce3a57855a8db2b477202e9656058af4c9bf903a9d644ce54d6fa9648389805eb4bde251f969dd855d5e6abede78d84d484ab814afdb37877f3e5083bab95fa977c8274475672cb9cad4cae30cb056d30098e2c77acceea053bf0a160e21dcc754dce736b1d5d5728aa6cd794c6f593b1ccd53665698d57c67050cb3b097b1a8d49c76e54e8d59c1b4c65f39b6c4dacf8c963d87118cf193c8c6ab713e11ad10a8b24e9b31fc83bb72f82867e704da848171ac8c1da2d2d783)
(br 134
(pk 5 15 0x7d8ed15525656c2dd58215871479df6f23f4953c535bd8198e98bccacb8db4c97cdd07)
(br 139
(pk 8 23 0x6fbd85632cd64712f6df2622af710a1780ac6318539eb5b85cfca8a7e6e348c35843eff5b05339b8c6cbb73b18ec4ee15b099daaea8f582ed405e76d8774d8edecf5d135e93e49c057afec18aeca9775ed4ab89df24d48c420a9b971f2775b91fc4178bea1763bd6fd3598d8babde31d8c7bb007a48bb4a6678389adaec76632af157a899c12f61311c2d6e1dfe405996c428da576c9d152dd8f546a83cb8636e3df38f6cea2cd6c2ab2e38de42a4b1d935761bfb1e3027d6f14ea8bea3b31abcab99decc436e63507173e91e3695bb6d5e975d82c8cb727a9)
(pk 8 27 0x37be45f19ce73b2f8775f43b63b78dfca33fd828ac1f5099944f199e99f623ff7dd46710c659dbc6337adf22b0b1a63a2b2dd2333339d41654bb28950ce0a7661dc94674ea02b282db6f3c89d6c56c4119a4c60e6a47ade5dca08de23ac13797c08dcae62e5e33d613a57eb2ac24737b39855fe62f9cd8c63c1c37c0bbd6bef508e57ecf90efcef341d1efd4d9ea6b3a8cf4749df04631a6b676219eb61673591d0739dbc2467114ccd2f009d5ced29867eb197723299648a6c8e550731023fb1dac8125bdd92c65731db53c6c119d0bec0b8cd7c14a24b57922785e617b4c593a815a7d61db4cc709eb714cb308c7693184df208f220579abedc15593a986dcab98b99e35babce7b60e283a3cf5b0848ea4d6dea1533a39b6092cb50edbea5ec37))))
(br 193
(pk 9 34 0x349ae9bed1ef19d55ae527955f2092fa0df3946ca3b3d53836f93993cbecb8ec855378cca2b825883b4f0fde33292cab90be55ea9874574b8a825860e1ad1829af2839170fdf6857e87a6525b0be43e5922b15da7bb4122b91c66ce198dc731d828d2a3735db6df61b7c86e8399c67260dc9c03a17cc4b3177ccdc7acf59d8df05d65e6ea8b92a5eee2a46d4e4711dad3d0a04cb8aabc773ec143b7d89c3d099345f6dc774ba46af15bb01da8d4650569e51a89e761bbe4c6b4d28566f2610dcc7706728eefb07636e602a15daa6f37c837a465972a6bb3357867a633a46c4a9874c576af15d2ead69989839f6d48e1bb781fb7aa642972f9e17934543757838a0e37d7578dd56d92d462b0ec3ddbc2496f189c2afade315578ae750bebc691431dc84962b66fd6db6108489baaa36a0eeca9707115a8cea4b051bc1f90c8595534ba0e2aad35258e83f6992d84172caa50a7382abdd5518eef31554de3e51bfe623)
(br 200
(br 81
(br 145
(pk 8 23 0x13aa6051d7d69775497bb1d74a8c963b7c87c757b77cb205f06db05397d0892dfa2013b22e48c246fd24baddd56a37a898a4b8ec7e5e6a63eb47c62b4ed6f832882fe4fab3e4e158577548c4ef92a3513aa6a3e2c666e7d66d7e8edf2e063ef38631fb2993f7378934c1ddbe4f61795f7d6f1bf414e4576b8a48eb45721f3b3c74648e5c0ba9a78750977d6e597036a71f5ce4d51abcbcfad2e1f89cf59eb3bbb85)
(pk 9 35 0x12304a8828043af905df515baafb1f53f73bd6976f0fcc4988c49f914766357bd6363b9170fdcc1b13c276cc38fe6098c292e12e3fa27bb3e2b79894d3d14ed43b311b80a9618c6c0e39a89a532c829dce638b298fa2b95d82cec6bf6f92f3e655de33c62dccb63038e131c4c345b6bfbec14099741f0613e89880eaa07b9cd8f06fb3b73a6d06d1dd9f22aec177ca5d0754d1e4bb7954073ae92467328add8c9cc1b9ca800b18d65df679ceb783f4b1cf3754cf52cb082c9a1d57bc6f95d9832756a8c542301b78b04d57f7ac158d760173b372680e857d5534bbe4c5e31504a74ccf591ee2b1c99eb3c66a71d9d59f02fad8355b28db91505ea65937e6e0fbd67d3d6373ea770ac991c00d4d770a004eebc059508c6fd25501ca237836160a72ca3c56af0ed2c7bb1209ad00d6e378eda4039f17d7dc987608da9260a7838de4b6941c8f532dd47c645307105e0cfb49a3d44d4def5adcb71f05dcc4b3d654e6f1aa6d4e6ac4a2931bb1883adcd4375191c11b372afd02811d79475300e0ba29be5c5501dd554da4de0560bec1196ff27abc6cdd26092786e85337b))
(br 74
(pk 4 11 0xc1bf5c51beaf0fa2376b4aa62a85)
(br 95
(pk 8 27 0xfde6124be99eb4b82becab464b3189181424b27b57bcdbd765b939f51ee02a6b6fb23b6dda48c5305a7e1daa84c4e31f031483bad2389c0e1399c98765576a6c6fbf43efa98c0713f8d237ebc6591da4cf522402efbb536d315c6fd19e35525e149d038744ebb31b10f793d278c91aece69e0b5ba7ef30d4e9e1f5f5f6ea9d8eeaf3c61db1828f5b181c319da38132e35387d8dd51ddc0dc5053b9db60ba7e97d213fc64f8330651807bb2dc2c03ed9e7c51f4a3c2619318ff463557b4fc3992c679b89c7d08da601d8349c8ca832f372fa3b1bcf60bdb84c1f5557812f1a743f69b066f2258c6366e16049a6576c09153b99bd19770a27a14c6590eadcf6bb5782d472e0eedc9e23)
(pk 8 31 0xa09da1fc9b4760fd8f2229309bc5291baa1347a15cccff8b6cc8f99e7532234993875518ee76fb1482e97051ec96851d80956c77fa42f0360a9360c567e4d99b99a143723923a3056898e9b23a1511e17989d5337e986c6ded3f60c0ea245739d536ed0f91c1655c521bbc5df7981fdfa1dd79bc11a4d11aa67d28b5386e1abd19146fbbe3ebf5235d91c070469325a7e975ba3d831987ff50af057dbeacf80af6015bdf62b67d9ad9d91d1e378464464e0bb1aa6bb73aa92e37d760ef47235718298f7f5788979f0aea72ee7e1daa8f63742bbe457d9343f49b1))))
(br 95
(pk 9 34 0x3b4cf8085a19882e51bb11f45763f0993b9f2dccd3c057b5ab87457165ee33fdf3b887b666e85af246cf8156ae1d15c77399efc0de62e68c1f7372c9ea0bbea3b8ae2e5fa27bdfc61ee7eac82d5b46091722bb8a0bbad84c8ef19be51b587d045f5d1bea09fd0b90b9ee3b9ebcdc5719ba7f1487ce9b1da336d955e6fb51a7866f773abd265908c933b53f48f6549b4224d0c0e1076d8ee7b15abdbde31bfaa3db9856b473330ae4cbf656c98468518e2f52c8e62cb7e9259fb44c58c4335a6c127b9eaad3c63bb1808ff537da27e6e51d237b98ceb20993c572531944dda4f70e9656eafdb074e73aac616db0989f44e60966eb70df2a6e457430ae476bb3aa9e32cdef58fa732ecee85ec0a62532182db95bbaa08d3a05ddc8c3aa16f615cdeceb7048234fcbe91958596957a6ccb0cb632168d9bbc6ea8adb613151f8f62b4b88c09d1894d0af372805230fdf6bb0e8760aaf26ca8ac8e3318bdc966f69d3)
(pk 7 31 0x54b702b94c7516d86ed4e472fbd8be8b947e4cdc23690b3118fa768edeb638877232eebd56e2367cf701cbb42f9239dc5579ed87bbc846cdc5f7493f1b836be5799daade378fc2230b8566e1f80e4290cc76e4bef7a31236342a886e667032882c98a28ad31e1bc73f5b3b9d876a9add1ebe1f8cde22aa2e6513dfd8f6378de980a1f8a82c0545df64463b7b694b31)))))))
(br 170
(br 165
(pk 9 29 0x785ea21d836be73d16f26b08efb7971bc87fda7302be65ceda98e456b33d8ea86fb9886e4473637f5b0fa2883a29387e94d1d21538df361f59715b0d836add1485e638df5321b3775611398b178f34a231dba436cdcf7569ec7d54dc7c63c6be02c7aed9f218bf533323dce972aa14725162d3f62fbc63537bec5f4ec1bb1e706e662adfebcc81a7f4bbe553d260c9d64d2198bf711db1715ab4f71f5f6e725c7cebfa734da112e5baab04862e41675714729b1d8b30b8315b9c666f6922aa60fbfa85f68f4709ff372aadc12c73377143ef3a7ff1bbe393eff42a8fab32e61eb61d829d66e76a7399eead2fa38f5fd4c7850d3f594f68626ac76db95df1ca4635fd2252e8608747ecfbf19ec8e85c5c9d61cf859a2c10dced1df8dfabb439340a9709b6cc23655ce6350967c7e67da66255c47437ca5db61359bcfee3dd4c621b8f0ab2ead18fda7b912fd77c36517b548e5ce8a0fca231fc6d45f73166ec3759829c12511b7ca1c8a56c7db12b23cc4f195773a3de2aae55bb3e0b1e3a23f02bec37399edf2354d54c67d8ea987e1251bb159994623a3)
(br 123
(pk 8 38 0x3f4a30992243fb0ecbe673cea647f7ac2b79f60c860f51266b6c676d5d6d648b9f684339d82983db154fbc18fc3b7d8461a9df54ed091a642767b2b17d83b3054eb21f0539d435b61335a152ed37998d83714aa430482f6e0fd2d363f5358804660a3e0cecc52f049ac7259e710cc5143b21c398303564ecc49c273cc27a5954d74a4868535a6c34c77eb51957da605798ae4c6e73b09b6ce655c851d0f447b0490d9f3154f08fb768464d0d1387eef96536d33151bf859068efb4118258eb739cacfb1f1ce1cfb05511b044b1c161a118421195a5e23f550e21fb0dfc5cc5d65443f139adbc378682e6a9c14df5318231bedcacc56d3755e3e631739cac9a595f5d50f9daea8d0f118d3213b5115acd87e451a893472cdc8552f113b982333)
(br 109
(pk 9 34 0xd74a6c2a7fa119545f1aba4334f363ea5d8e8566e2ab4ae8d468163d5210837f65f5f285750099d362fb2aa5b6c5da7da0ec361aa908f9cfb1f35869bbae35baa6db78d66733397cca5d24626134fee9ee4360922d484e70965310daaf9398357dca17eed4c857e908faab6a93dcec0186b95553be4f601db3e4127354cdc6ab601b36f077a47c5f1dcd8de650d4b88cfb02c96b700a3d769b446f77f18bd49ee4366ebc815a4d6ed4d97c9c0ba68c5d770a654daadbbe37d48cf7f0f971d2fb769a65f440d7e90da70090974ec91ddaa6f90d815bd3604aa66b5e5361a1b5f268f722829d6e6b39af21b1efb5fce4a25d5d9edbce6d302a3d36fb1b9891c08c3d098764d00c85e7389fd805b6b7699cd6aeb3156edf28534d128c8c1f508fc3563a895b0d688c687ea2139becbe4e31ca3f79b81ba3d483f78d7635273d8d4ec6a7d1d46a141fd104178c81a14f6d48e2db1da89b8d77fa3dc48b50b1ad484f3711826ed4d2ea6b42a6c7562f7139c194448e890de36a3b1ca3d7f31a3)
(br 95
(br 139
(pk 7 22 0x7ea3a5dce1acdea4b2d2739cedb1e339fb5931c9a855d4ba8b7223b182327032fda46a7b4847b8e5a67b10d9b6dce48b17515d348c6119db452e757a08c7fd548e51cc417ddac731f8c013b3ab449a395dfb2a54565d4b7703597d43f33824c6a5fa41b9c56d11ae8b3dacf90c565f21691f)
(br 101
(pk 3 3 0x1118e5e331)
(br 189
(pk 6 28 0x5166b648d4ba0a5d2375b053b1773a06f35db3e1f8f5ac98ffa45446b715ba320cc6432f9092d7969)
(pk 9 28 0xea8d2df1e5f475c5db623b1773bec663d5d8c35eda52ea97b91e4ba1ed2fa47bb6e27682cde3bb73ed23ad1bc24fae6e3dc46e77511d1e2f87d4209446cddbdcf8239bc65f9d1d534f1a23c2118f70de11bab9cd65d1f91c8456c024d5d8ed7978c2faeaf6d32b34d766709b6d232939aa65d5f11c24f3050ed0cbb206665d8efc635af3119e3b57a2cf8bac7026ea0511c429f38c7475b8d63486337b39cef8cc75e70cd07fd8555b3ec665f3dd6f9b99b8cc8fe367c866b9d1f652a987eb748c1247121783f569ccadbf4d61a33145f608cf77ea7eea515f0491c55a919cc3f638159f4d2237d877f519a759f79e11747e675e465a9bcc86bb67d11bc60977cf75b9ee3e8c091edd52c1a4256edef70fc0a4d42911dd3f50886edb64b2fad31d9768de37d9c87647f8d887dba9033dcce78f1778aed232eb99f654f8ceccdd52fd225233127b6237d3dca9c5c6fd4c7577c6adc62e05a97e8fa7b2f9479ccc3a99e7c54b1f4e2061d9ec14c454e897c3d47b4cf7453cfdeb1bedca46739ac56d9f3ddc0d6f8bde46fac5cbe8ed79eb62df9cea19e2e7219a184ff45a767ea5df5e4f60147752aafd2197d1e8da4966f59))))
(pk 7 29 0x652232b5c57f1662c9c86dee7b025bcd3bdc11b5a9cf639a9312f9d5d57d814868a76a8e2e422b6ce5fcbc9c856c6e3c7391ea3f6ce3e6b111b38dc6f02efb31b38729b7508c28876fbe722e1fd49cec456ed48c86b72fb3d182c9ed7f3ad1b3a398e399644e1ba8df531c85443f69aecf6663f46c840988ce7c1e9)))))
(pk 9 32 0x450d82322fd883bfa74fb422b15b42802f724c3c9362f917f73872c8fbf38f21dec68e7ae43bb7be3d835ce5c8fbcb087c7d847ce11c4d6bca5c52736dacceb046d1abb0a2be5821f3d9d42733c38ace793052919cc7627c5c8f0997c25f297339171ee2fc784e3a870250edae483578eda8cff22ec3bda2b788b97cce961db457f0463571370792d0ec10fa28a4f72c9d4567bf1c460d5fb47b8dbbe675e4d51e660f71b04b1b42774ad39decdd525928c789cea2c9cc73a915b33e0b9c9ef26512a5ac3be41f21097e8ce42874792878257b9bc9166ebf8da3c01c3964d4eaf6d709c9d5ebc934f35f8f09fc62509498beea7c83f5c4dd2f23c84a41d732c894b2cecf723c5476bfae92297af2f623de36a3e2f9aa3e1c9304d0e1a5f138eda9587b48c7b7543c78acf728fc9665c06d1d3de6e7e9c8876a963f4724a0157944ceba3b1e9795f0e14a6b64b17deee728fc802b257bcc3c7b83dcc48868ce4e873b1ee877b6f88f492e3dac97d41dae77a3cea9b35ff07d9721db9b48d008cbda2706ac82e5de1e675e4173d6351ade52300b089da4ecab52c654fe88a61a20f32f7cf704637c72ff254bb9c128742a3813a6a3))))))))
(br 159
(br 155
(br 166
(br 172
(pk 8 14 0x17f0e57aef90ddeff69d7f06df59de33f2d16b269dcb4586e1bf63968f3621fc8be7ad161bfcb0fcec5fd38673bfb396e6df44dfada77c8ae69d7cde0b9de2e40e3cbe70e4ef8b7ad7f2bef564e75e5df45c461c8dc8b1be8e45b985395e6fa7a352e5e37daef962a676f182466bb3de441dbfcb2f61fa2f5dbec38a3b9d1790377c370482ea98e58ba2e6d7511c591f873594df8c9b3dc4639fc9ee4dff824378f)
(pk 9 25 0x23c9b05f4e6e307175b4fe2e43b22fd24d9c91f3fa75de45ef9670ef9be587639fa81bb4bbc2a7d3d473fe3bd11fdc1ce9dab05c6f8a6fb7c8e7fe624471e6a151ba7f33dc400cfa8f4fe3bd9d64b8839473e8721726d65f2fb33b7d05ca2e6df2391be37ed8148bd926d653fbeb3d36c8b7302b222e576f178da7753fcde353b99cbc6770aed90e62dcb33bfcb28bcd3ba8efce0efe2456fd6d2e58066a0e207c58f55fde33dbe4d3b5371a384fbaade7b34b57c9c4fd8fa37c737dc6fbef965d390f537df33d0b5cb1c8ef7b8e7a76c9177dc5ba8723495e9cbfbdc478b2cb7d1dfab1a97d371e69e2f1a3783b7b73a3b4ed2db3eef5b9dab59b0b6c264d7f82bc67dc06e5a7f0f31e757d99ff40df3bdd475fb1df9c739fc88c8e35df2feb29b691369a53659737b37b50c77557cf43bbb1a98e2cd7b7d2bfc639dcfe4f1abe3cd3b17c98cfe6fa6f7397c19ebdcf961e73ef1aec7623ba9a5d5cf99e873e07911ce7e39a25fa3ab948fd2937c3b206735782877d91a9a7ecde57ff43))
(br 146
(pk 9 35 0x1a9eae9b7d6ea9ebcc54cabc818659bbed715691f65c0c7b86e93d7c51be0e85c1beebfafa83ba70f68efb3163fb4bbddf1d412d61bc9e91ef48afd3b310fd5eb333b09aab5fe7bfb86bcdcb5ce1d5a76ac691d1e67590e248e3a36e9f737c4654cf61e2c9a81bcbfba235d9b0ef3b2f8c7d90ebb23a357df3e14bac3afdebc6b3d0ea6ad5b09d828cd1e691be2947acc66d5c8c02cedadd8d76cfbb11ec7be70ebf55e333541c3bd2ef9b6ef1ce3d230ecb4e70923dac7b6ca3c1275e5beffe73a6cb24f86b4e27f177120d6b7d9fe1e35c799b9906a3b7a1875d2e246747478fabf95ffaefaf4cdcc83dfe0ba2cef17205ab60f63df3b4ff8b5df5d39c257f166231eb3b1d0befecfe1db59c57ee9c4f9a80455233598b4eaf779f677fdc4744691bec5aba628f04e6e8610dae6c7d7995a56bf5df4da19945de47da7ea982d2f1a799eeeb08143f1999bb7988364672e23579f688fee37cd51e5eb3825fa8b7d6a472cd6127334879cb654461e6e8791a0786aadbac33af06bbd3637df569ce407a6df71723e8ae6b6f197eaa5df05df6390d6945bce2f)
(br 158
(pk 5 11 0x433136cabc635afe8fd77caedf61b8693eaf)
(br 161
(pk 9 29 0x7d8d2398afe3ae9c68fb1ae61e7e4628a3edd6a46fb8fdc7b0b8eab21e7f41dbdff879bd87e45317d9839eff99479eb1ef9bb3834e586e0f4bbe15dffce0d60cc4f6efb9c5755b5e4172fbf4cdffcb4590df691b366cbea4fa6c1733aa435df6954dce591e5a7ad076731a9b566f1abd9b935b15d5a3574d9ed56d791682efdba39bcd83329edf6fd396bed91d8dce5872fccece26e877f948cc4be72c76ba33316ae298c5d67ae3c686efaaa6677787df96d6121e48e4dba51e217b3abc14e3bad6c6fbf464172f90378c3c778b229195cfd67b04837066e32179c2f694c40c3de608ab27614fdd483f23fd62b0e20b8f5bbd3697cdf5f57982ebfb4ea922e2e2a5c53bd6440f4e7d8791c56b5b05eb43a09e55ad9f5ff9acd3914f614fdf382ce0d787e0df58773d34ee7471afd5c73faf8ab5b4da0b8f26f8c93a40db20969cf65f1cebc32e9cec3bf3cdca90fdebef8f63b049a7628f19aedf2919de5dfdf2cb33bf9b81c48bcb73b4eaf4f4b3c1f184547a2e7b8cab48eb7c12e71993e7b77c5753d7)
(pk 9 34 0x3960f0fb593b3c656dab62e0f3d68fa734f161dff877df5ad82e4edaf5c1740854f12f5e9cae3b857dfd3a7531cec911dd02ef34fc515077af36fd6c8e58c4df398ea0abb2b0ec8afb8b7fc7acede2f5702fdb045d1bba0bee7ede48a6453e0dffdf66b5982e7bb51cca8e67502bbc6be293f37ddb1bebc67743e70cbeb26de5cfe1641fcea97acce7d01748d4a61d97f757dd0cef0eea40af308677e37179d3fa6c7d69f3710cc9238f1bc433998bbe8b6da7a45189bf96f3ff3ff9da74461be46f339086f354c162d77cf573bfdd4d3d569d16769b22373aa67ab3769dacd2ff738faf34daa6d38e5de1d98aa64f99d164d1ca7af337fdce77dcef1d50c3c43f90c88a0f43bf8e27d6e28fa3977cf575575b63b99bdfcef7cbee8b73b4e9b1e6a427fa982c9bcb729aac2ba33305bceb02b6d36338deeb2326c7e31f193ffc9a734f536b1ed36e5975a8df3d48a32cddf2f1f987b2b0ad89bcff6a9fd0c7b8fd7090d)))))
(br 146
(br 165
(br 166
(pk 8 24 0x6979ad0e736f5eaf2330483cf6fd3d47784e9b271d8a84ddefb9919d1a948f5fd26c3c1dfdc12d6030de03b3396be7d02fbe22c7b4701b56b2390df431eb4307287fae5f38d7a4a2622745e2b8fa23cd97c357a37d59690ecb7d455fb3161f44f916db973d15e399dc3af3fe971d239ed97c5743172d4e778fa8b67054dbdde88dd4e640df56a73d5df21bee8bed2bced0fb36d31637bd8ef4315c29fd1cc4c3f28dda23438e77a21bb796098f)
(br 174
(pk 9 24 0xa273c8c473b39ff42788cf555b1ecee1dc7491849fbeb0d3ad967b43bc28127b5df2cbb3d8ec4f5e229462d38bf6b2c7f1cc3db637a8b08494623396e7870ef562c9bccc37d68e6fb5928e3f9ee5f5911647a73997b204af05bbe8704b8195c919ef96626f2be1472e6d578a566faa2342b9cfe73866b3dace19deb036de48e239386b667fde73ab869cfda7eb58023b0cebcbfb28738a05d22cbf5c545e014383697ceaf0a26b6d2e633824ae6c8827b27b11f2c91bf4b2f590ba4eb7da2b877e580c736c97c0abbfb0d7f523015174e8cd66d58d5ec3bc37d8045556cdbaf4097c5772dd6ea6199d9f2f83337ba9ed024727ebe9d61badf62a0134d7989d5c678bdcb71c576ef2b441ebfbe22bd517b3e69ed2248e0b43cd1d288d640945ffa2c9bd0e5724617e89894bbc37c2bd8ef28c8c03771183cca3357bbeb30f5ab3d988b50e35c99f4464178e688c1ee0635704b57d04d93dd2359b71a89417c28b2797eaedf7cb8f)
(br 86
(pk 6 24 0x6b5da7a5f3a9aa7e1d48c3f397916b04b0cf6296d9fa666207cd9e409df7e61173b31d230fd766fb7a333a82cf27a988d578efed1ecc8df)
(br 178
(pk 8 25 0xeb22ff31d90e7b3240c75948aa705c9d5fced6da4be1df8bc774d95fa7f4b22cde97cdf1a8fca087bf30498e3279cdb48e50e0a9196b6053be32c6d31dca8bfbe39b5b7ebb5d48f590eef5463bbebeb3cc77913c5f569733cc33df07f0f39ed7876520528a2e2d3719ab07f31c553a4657facc43f39d48fd2bdec76d209f303fb8a314aff113f0ef98cfea57809411bdda270598e0a1fb22737ae2c5ad9489c5a7b4397d1637becf71c868244ee531c03e63b3c96b7cb1d46a3e9359c73017dd1e3ae46130ed7c3af157d4c323bd523969310494100bc62f398aa72f8f2f5a46e5b222954d57)
(pk 8 30 0x3ad4cdf556d3f914d91e6b4efa06733b4243ca2e6ca9a8cfa4722fa93b5ea871533b3157b9d163320607f54bdca9b39e62a6ede5ecaa516594d9c9dba40954a46fb6959b0c3f19a3cc57688db6875157aa9ecd2ad321cd4476a323bbfcb54b49553f8fa754eacc8a7a9ee6d3ccae1d62ffd2bc1f9b2e28aefd3d9dd523b576de7b66b69d59baa8c1fac829ceb1d5c1b5de568ea725f104eb5115d5e7d07eab9b233161395952599b167ec8bcb07414a2525177cdf47922acd367bd26caafac0ea7688d23549cea6ede5875e5a7a5f6d8cdc0d23511d6bc1faeea40a731d6a647f58fbf2c9120c7d2a814f6aff3148d0fa1ec767d339e5a4f39fc81a1c8baf7036da8b8a1e37df5)))))
(br 145
(br 166
(pk 8 23 0xd3173975454be76b50ec24e5a6cd6f7168c5dbd4473b533a0ec883c35d6ec6f1caeb1c3af3829db1e1eeeac357bb5df1c87ee245abb511ee3c0ba40df391f814f53db225f608a8b5a51e8e34e73660eeef565d029bc9c470fc633535f3a0e35ba35c155b39ce5a9c6b6ac7af3b1fdcb8b2cefe5d1a023d4fa4632181fab18dabd8c659e92fa88878fe21b7d478e4ea3e86f7e1cefb7c3f1f5eb05dc0c6f8aefd39ca415cdf633560aba26e13565469ca47743288ed7c45eac6a6c41f2c1deac3ede4123b87e9b5984c8f91356f7f7)
(pk 9 28 0x67d74ecd3bd63cdd99f051ad5b2ebabbe23887472289cd635776b4e016304ceb67f96a98c75e72eec62e3f6a0ebb50f076f0768723bcdbf94ed23fdc6a6f115e60a18b16594bc874897f856189c02dae52320cafbb1ea632cbbe83b0d9b89ca97f2ce911773d58e76a350edd673bd8e4c5c246ae63ba4673dd86fc39b6d5e090efb9ed4574bb3b82ba8e72939950ef2ff38eecf9cc6ceadcfcb35655b7a7599231cbef84c887be75d8ebf737c7df9f81857e58dfb673b99ab8767079d5c79ab271cedebb4ebadbbeb300b0d1e2d5d3d4b2a21de121c0aba5f39a6cdef639953ad93a38d59d48ef65f41c7b9d48d66a2358f7690fdf1add007842a12049c83a0a27d28601756638744c0a271f41fe9ce74fab5df21c69cebe02cf463f30ebab83965dadec88a90a0eb1b39ab39e1cbe9b7b21e3d760eac64716f6a73d5e6bb1bc146f7b738deb27bbbe72c6b22554735687431ece7051dde64f8b5748ba2c161fa3ccea9aad917522bca139761f489eb79a5edab48c0a432be3cbef3b30f))
(br 125
(br 109
(pk 8 28 0x67daadf00887a770334eab9668582f19fae479bb31aa4645527643215047569e1fc33a19bedb3d90c45651d9a4df2f13e7c3b13a1484ecb55c5afb0eda8fa769ac092f133b8ccfb1196e60064bdec7677b073e2095709a145a9d61f2884c5341bf3e437883465f6f632d0a2d735d88242c14ee53277ee3a8d5bd66fbaf41e2721050740b178340255cf6f1728b5b633e1a0f35afe4772da5e27b7543099343b629d45e1d9f4843bd3beec375803a217242b3b96458d65335a2f66e424304f64673e9cebc09d8cd405e7b4bc6afe0ba8c63e0640dfa378797f9d3d566e77dc3c98d0834d748461aaeccede6323)
(br 169
(pk 7 42 0xc753e632ed23b9caa3ea2d8fe6fa63b05b62b05a74a98bdfa015bcec1d2ae2956b04c7159cdfa2d83934541dcf9453e45e4e45fa52322f3322e3cf777dcb0e6c6b36db3ee580bd1ef6011078f0abdb3e6b48ce63baf5d8c68bd88de8bcc51e73433be3a98b19ac860545f910ec0573058b4733309a3f946b5da1)
(pk 9 32 0x1a78bd8a8cc9a9e8b432fd8146baa9e99c548a856951ba93e76c21bd07636d90d3d19aa629269ec568876029d30cde9782dda67af599a49d339180a4e1daf376599bd231598e7babd76d6423a62029d437b58dfda347533a46bca1594f719d0a8c05331cd471e77c86c42c9e4c48435ec59229bcd6fd4eaa484f6b3bb288ed775e34a89bccaef9ee86ed1f5e6a354f386f1a272ed65ce11b506f731d26805862a9d59a3d761cc69bded23138f75e0d62426bbd03ed1d94596a34ce212d06f032069d7e89cd3a1843d9e70697aca7b8511dda3ac582ccf460d7d8235fc1ab26727cf6852fea9bd217ea75cec60aa8c7d3d4628d5e9d5b242d67662069dbcdcb0ed8cf3af19989ec2b52a31d7b50ae737d18a1d1fb87b1ad2c2055fda74fcce2d1391ed6e567c8f421326bed7a7baecc62f288f5050d945fdae745b7abd7673bdba9df3d9ab8636f8a7288ec7a22fa2731dc1c73c885517bdc05a318ced56aed5e77d447aeaa3d467bba976db7b48c6f73693abce3bf473a5102f13b50f605006e6f345aa68bd5e8f756161f287b82eab6f66372c6fed6961a462757b39b2437eb9ddf694539ee1ea29899)))
(br 120
(br 158
(pk 7 25 0xee51a934bd947be238fa34e295db3e656da4034f43d1699472ed31ddf0d537358a76c9fc58bfca511394552d24f89cabb19aa79f8944a5ca5f35b6474171edde420d3dc5f422d35b484f3e3beec32afbed0c354387)
(br 166
(pk 7 22 0x748777d3d751c8758e89d85a9edb62e5df77868a49ac5c5cab41e471c965fa9b08c123dc7287079ac7d1391c778d22fb486760e87b357dbbc6611e90fa7b868245c984d4edbe8ba6afb51599bc177ec3877360dfbb6c75432b86f7784e2ef22ef1148466fa0467d21c2ed927e86277d8d7457c6b1e73)
(pk 9 25 0x32340f0f5139bb5f555b4d8e4ef716a4ab8b9358ea6507a275816d4262d13aad8e53d1be8deea0cbab53b107a227158cd361355b1cf88644e39198ac1f2333e9ea88fccfb98d0c8e68b9da5233b6115acd745a33399ed9141d7bdf06a8944d5bc1a6f638ead60bb9df609fbb19167d0c7f63348db22b28990fd763eb22bd67ce609174de34ec630f0cce46f948f7ca1db6c3cb78c89c667b34a89ec35075d7dc0f5ab170d27c6b44f6472e824ac1a8adeb32466f337dba83ae68603a75a53b4b0cab9cd3f1bd7ced66eb978b6c260b8066322bbed5520bb4b0ce67b35817077dc9f5d59e7c5dcf8863b765dbd06a6bab29c38c607e6f3890fe1c66919ab18ef8b39aec7d1a7df641e1ec75fac2fb4fc524d1e5e6918c6e75237c322748d7ae77dc77f53dcef84b942310f9f798f277a1441359ee48c8fe45c411e5f6091aa7ebae6275143548bf7a1f93443298f)))
(br 115
(pk 9 33 0x7388e1e59519178e6cea20d5d517afbf4410178861ede43d5b0ad47d960921d88d5ce2b8df4391c528a71bd0d56cc67672de62e5f505c6fdda6cc8d53df0afe11d0e63e7219aafe7903c8e8bccc871776659569cd845485fb2cb1d5550de69b21c56c7bb5323dc2443bab9673048cc87850f056ebd8452c8a15e66cddc5e61199a8cd1d21d9ee690f316c9bd5abf9decdcb2219b19bd05201398afd9176d97f438e88ede02f0f58797917e2e5d5ff480345e5f1557de83b158eb6dcabb196978048bdbc6f45ee56daf8af99f63798eea119178f508c5adb4bd7a661945e639bc11867ec05ed2d46a0e999e917b11a05c34bd39874ac54c8937478782e9eb058d5edb311963127ecc2d43b1c63c5c0dbd9b03e2cfb77b9c1f7cc2ae8bb9a7f148e7e279e0988773d85304355f44db01e7685634bc12e72c9ee08d368b6f17aa31d07aa8d3fd8eebca0e9b458df157156616b3b9f3719f73153318e134b5396c1029c3eec853bcd4c59137b6e2fa908b85a79d19173ed3e762fc38ee8b45e35d6d5e6aad11e6db67b98a8acd85cff7)
(pk 9 35 0x16508f20da7b8edcb715e6a966e852283f0089f19e580bc16d48a69793f74fb95a7ae567d071ae189f191f8baed6afb8d662b95bcf3271ae93edcb4a741c16c3009a9699f00c39d826939bc64527631a6d138cafa0e0e29e8453bfb98ba10c808765a87a20ecd2fbc890adfe5dd863148e474becf8ac540248b221597cdff74727a667ae46378de47fb9ebbb48cfbd5b1a9cb9463873ce14d25a4233af34ec41d04676b500a460ea1c9c019153a654391f94ba5683bbe04664ed6f0628231d33006196fc32ee7c54c743bb18af990ec5cc6876bace21091647d88ba7fee27619bc7526de5b99e75e918d5da1d1e5d992ea1048b4c4cf7a515d8fac88b915c77458ac02cf8a92291a0eaf1bca98d285e812697c4da3a7458fafa8e8aabcd3a106e440313f0e83bbecf914c1d08ccc1243b38723355b3a98d914d92201a0e0113a8a1e3cf77328d8878fb35450eae68f578d4ecedbbd20d47a46af3ed14eb4f4ca875d9cacce59d5ea398cdbc8f1da1fbe39b1123ef849dbf74303ade28b9804559f1f8e6c431d3a18c4b4eb798d7ee359e99c13b618e1de621ddabc8efb8ccc62f))))))
(br 161
(br 165
(pk 9 27 0xe70e428091d80dbc05af751d4b4ca05d990fe302404544e24603d590e73fbb0803fb027e4055f04ff60fdbccc6f618ceecc47532657cb561e706bb694dbc66afb4626b2d210bec4fbcb428660a60ecc37c29493fb6d5f1795e488ec83139ab6233d721c3eb118e0c121b8ee74873f41585832ffde7a67c12d2a97e86b5d0a556d8145a1d615dabcbe62877cbec76f61bee232dd57d59b84532e62e2e7da3dc08630ab2473b5de37d76c5e6add413f12450ddd52d0f594b97c51e517aa6f1acfecc1bd5d08ed3a9bc8fcb5990ed8919d50feb5d9b63f1d7c69e8561fe7ce5a2aa63dd78f667aece0fd3be2f60e15bd36955cb7c9f73b66e0ee159bb96c37d80985159172ab96cdcb21a3b6f271f2778ee4777dcebb7ec5e2d1acedf6c19e422cebecde7da0f5c2b733972319bfdbf5cb45fe30ef6f7695536964e637c76fab5dcb0f43716bc6ea1cc35366761aa576272abf523049e4a89ebdd4fcc32b78ad875f2f1abd2f06c3ba0a6cbe98432def637a2e31489ea34bdac8129180c79b7d9bb4edfb0dc7ea29695e73338f)
(br 125
(pk 9 26 0x1d578c4ec4e8f27d9115e136f1bc4f7618e7cee13e19342b91bb4f531c38313b655daa64fb0fecc490e0b60804ed3b5dabde64fbec7a77c3b596a721439ee7a90f82454e80bd66af6703d7901ede13451ddca7cd78046f6727e3b31872becd870703d66672a31114f5190d31bf49e2f09a2a42cfbe4c6e6b30652ba726b10af8a74560b1cd9c0aaf07ac6453cea53d57b0594567bb3715b1f61ffa7dce89f4e9506b1c15d3b11bd9cec8bd9b868accf0e1dc85871515b372c98f9caf03d0b07155fcb263b37738698938768bcf76bfb84eb310e1e634295baa596c337d007ec83c53829ab51793ef30efe40f14aa952b27cf699f48de0d1ea46673309dae0a8edcd893e41e1d17bcd5e5a20eaf176e5d731bbe818ad83adefd19f4a1c7dc380b3e7610ace08c7d618cd484d1e32cd30ee66ab6c37da43402aa5e5ae01995fa5fc69d5360b9ea4e7f6ce37d9804659aadb1c6e5f32a4ee6cbed9f31ce61a22ece87fb8ca79d4868b4ce32c32a0ad48299eead37d738facdd0a03be53d19479ac14ebb16b0dae19dcea6876279abe2f7b)
(br 120
(br 123
(pk 7 24 0x60dce9b2c86afe4520e1e3cc249ced8bc7703c7a6391c9f9c11d79120f0f4076e5824f99f6f22fe58703f1a14b1909890eb728bee89d45e0f72c38989b2b13af8ef0ebf76cc183ecd846627d52f63783f27598cc9f5d1bceec27b731eeb36d824b2ed2fbcc66c21a9a3953f73fb)
(pk 9 30 0x123214edd49a21bb66e2d0dd5e7d939eccf9bd836cbbe324248b6c42f3885deef952d2c6ea75becc1b997c63272becc0fd090b5e5f739f403d8ee87a2d098ee1d244af3ebd8ef0ed389ec9a451dd5ee28cacd76a908c1f98d541dc23cde1c2f9076f3db18fa4557f98853195909ac9f224261d1c6c137c3dd59917617d93491644a9f313a471e0eea45d0e82d86b35adbd63bb6c26e76366f0e4d6c9ee2129039b202e1d7ff5a46f31e5f6759bc07e5065af20fef906bb15b5fcd6853bd83137ec8f1d876de87738fc1a01a7af357beae71bf865db30b2cddf559abd0ae7f5a289d77b7197691084df154e6e3359650a77b65eb2fbd90bc6343b9d76af13b0cf62b63c9f5389ef89d3f63fb9cb263fe6e6f8f6917dd495e819e6cf9141ffadefae03f49ee7b2ca0efd2cfbe693b798f69139b0a4645dcbe324677db64d1ce7eaf67c16d23f60aecf66607b5f20806c36154b5c5f1d7682c4e1abcfc3d217acd36bd6de17f4aa49ffb4f426427d8dc633df8cbb37a7a42e2b6da5ae634fe6fa5f8710af76977dae633ac8ba0ec2fb1f89b47d7ac850248886743a9fb6e1d762385b0cefaf9d66fa7579d78ce2f))
(br 115
(br 200
(pk 8 27 0x1ca0e83acefbaed8d533391c43d4fe9f27456dbc81bf401d3ed21e8cb7ab9d62d0ecf4ec2607a4eaa656ce7674f58465852de4f75dfa76e5f30b4cf9f34ed833bf58c6fd276838cb6d809e219dbcd391206472b7ad98efb8cb3b11eedaf790cb4e6fa0bb9cb2fb0793dd71f51e136daa8ab9cf9f788df4f426b33ac2ae7667729cc05b70e3d27c41199945ab3618cf850e79808ce37fd6053ba3e987c463d2e509b6c339de7f04d39dc37bf6ec5e79b5d361af131c6516b9065e94f4ec293e9cebccf80fecebb0d54c3bfb87665179501e7386e97dc4fa2e56a0ecfeb8b4641a856b81c629af84b7d03153b6d8ee318ab990a7d45ff20cb3b0900276192ab30d54df76ba2f6147b1)
(pk 8 28 0x13ebb009ad9b8ca143235f8f64013795468cd8487f1d06eb837948bc047b70e2467a8f5dbc4ce3e9b8ebc8bd171e35e56339481a22fa57c7d3f4acf72a8e333f98cff2a982174ecb22e787003a6fe5e474877b99cd734dbe01ef9df2922ef3613b117b7849178df2fb134bbea9bcc8bbc65f730871a324f99d0ad3ecb0836bcaff1824791be297caa673799dc149be732fabd17fdc3b076fb91fc1e6461db645e740248891f190639e9198d157798a5aee7071d93641be355599a778cfbae8fa0384c66adb1d8fe1dde4693f51c3727c7d5f43c5e7dea610c3b3fd82d1a1b8cbbe2b644f75dbe44f8eb2b3b3995))
(br 119
(pk 5 16 0x5a978d4ffd9f76f41ceb3ddf216b15995ed73116d4bbe0186bdd1fc786e09)
(br 166
(pk 7 23 0x4e1f7ee69038de63e9c4fdbfa761169944e2a3eaf8def767c6fc3578fbae80e3587f27db4e9b4da7babf6427f19afdf048eb1e7dd8b9c69f1b5e26372c4e5f09f498e3571698b9e1c870b90eceb3)
(pk 9 33 0x590f479d6cf97d6f8a9ac5a1fb061d541c0a74f914e4e5d2b6edfb8e30789c64b24756b64b2feceb67c74c1e93b13f5e7d93ecf89cfb97c7d67d3d2b691ddbd2327161b94028f0c6e51387ef58c6be4bea64dfb2ea7c027d949ebc7f1541d9f1c493b3e45d070f49120ede7d91cb2d072c838b28dfb925fca4bc7e7d9173ec29d3ff71bf0d230640e0ef4fdac44bdaf74be631e09fef5ee660eec4e81e7db2b0683bab0c83b3e1dcd755104eb1d7ddbc6bb7d78167d183fb6bf89cfcd761d6e654e58f48cc44ea9fc85d1da141fe6294e9d64d09994025ffb5dbbe83a3cd7622a5a3983fd707e0ffb93e2716856a6012fabc2a0eaa8de1d6301d52f131138b553f9db18e2f076622748d0745e1febf8c695e1fb0d91693ee4e13a7cd7f907634f076f15b1531da4027dc74687a91beaa9bbec3f30ec5416c3e55da2f78c5a1bb082566f72a63e55eb3150fa9670dff61326b1fc5ae705c916e5b60133a0e2b7c8251ec377c1a63804ce0baad8fd663799cd31eb39189162d787)))))))
(br 152
(pk 9 36 0x6fbfea960dcb599e8ae2e553fe6f7dc2d3e9ac33f2c376a21b982e77953a7621f66c45c06378b3a7d2691f5c5359ead5c59e3fd12f6ace663bee379cb7d149ad5f9b9ffdf1e3333f8c4726a31f1a1e3cea2887f99ab13fffb18bc1bfd640c177159bb06ef865ff43314f50fda73bd40f358f232ef9a97237c77c5e9fdb276feb4e7ff9af9179abedbf91651efb06fd2ca7a0a07517bf49c87d5bee6a9fc365f3a8c7be6b631cccabb02887445a6a7a988c7bed95fc377dd83851861deec03ce8b31a1d17b09b95f0cdfd530cf8d1ef62ef566acb2638a9d7b5e6070473ebbe2b0163c3deb1e4ea02f9b94cea37dc3339164c5a80b7f017f58b9a40e028db648a6bba34bc6a9adf31b4e54d9df7733d4c23af399f54dcb6f13a7bfe739df42b98df172d91d4de1b78a2d0a0a0384d17b4ef59ff539b4f19e3d2271fed97539b089d3de73fd0b534fed3af934ff138e6d4f51f93d3998951ee6b328a58ba46e282e03b4e8b42bb4fa78db6fbaa685fd1cc428fd75b6778822d31817d631c8dfa2b5231bf9fe0ad4b9bee8bdfa6f028adec3b8cbf53f9345a2b45b371f517aa43f28b5138031f5cda701cc6853309)
(br 158
(br 166
(pk 8 24 0x3a5d7b4714b58d7035fdeb1cb9cef6dedafbd882f7cbc477954fd7f04adf4f44fa4d3fa4f5b3a63c6b1f5aa74df4ea4f43c57364a4d9f59b3b6618ae639031f4774f5ebe063bf9cfb1bfe2bded9cbb2f98e3378c5c87d3a8bec74f58bff8d74f683f3feedf219b15d27c372204e6fff2bcfaeb63373bbf366f82be32f85c359edd6c9d274fe37dc0c68d4ccce0b9debcb9f5c14af99d9f13b22f901bd1752a9e87efab185be4f76f1728efaf079ed3f7e9dace2a5dc3f8df318cfb65de447b29d58a216fdc375d0e9391fa4667b6db9caf7505ca2befa8ba3a3f3c7f66dbed8466eb23ca427cf9bc6fb760905)
(pk 8 28 0x739a8de270ebce35fb378bb27051bfcffca9471e67d2a33da1ad3841c14c48af19eedf5f24713abbe02afa7f4799f5c54dde8b78ddf3a8b97caa41760da72398343d217c0a8b31c68fa856917dde2a677edd00a5f3bfb58c3269dabdbcdc50f1c9d463f6bd613d4c553f9ce8635c7b1731199e332693f4ef19198b4c5eb351dffe14db4d69c0cafae806674daf5b78ada7218ccc5ec714158c75d707d1969e7224c6dba93ffe50e3bc7e1234b9cc73dc36efacdf70569d0ef9157e99cc6fe21cf328ed9ab784ef514b959f54c3d328b4ce45c9aefbe47cb1079531fb48a9d5986cf7ab))
(br 173
(br 156
(br 115
(pk 8 28 0x6fa31863efafe76bba93d70a54e3f83ac719cd40b0e18ea75601a3ca9d90cdee1bebd7520be923c1d6942f98d0cffa0b806ad0d47a2cf77d576d9ab63bedf5a79c8b72ffc0979b5dacdb77d0ca2548e81bfcb54dffce761d8d39dac2b838bf7f69397161a97c5cb4fb2d8ca98ad475c1d7dfc9af2f39d076f18dab57bd648b6ce76f87478f43722ea31720f15c17693ddb2d742b9df56d8cd0ef5be5764335fc66daa6a2f9af1eadb51b5670a33ba93509751ac1db554d7f37baa1d56d52620915396f1fac29fa82e7d)
(pk 8 25 0x3bed2e71aed447af947e57f48c3f63397fe342904becc7eb18f3e0d5d950c7e6e5b4a1ceb4f5eb7ff8c1dd8c6c6f1491d47f409396c75305c09fa8f742c583f0d05df517d63db0370d915f5238a7fd0a6643288d4ec72875d8096f3d43777c9e86a411db790cd6c32af44a9fb1d748eb8727a3f6303ade52075ce3927c377515946ed0ec2fb1387e4d2ffac1ab1a7b3be30e475631b145abc4529fb5d0ee50dd164d78c1df5c78fa75688cb6d721eceafeed1a81791c47d4bca2ca35c378d846b765f27d1e27af0de018e97c368f33053961a0b9ad5378cc6c487015cb1723ebcd9f310ea2d52d73b1f2eaa96900b3e87246df41b673ecd6c23afc9aa1d9f148cec4ecf98f3e4ab19342a33c3dd8166327ac454cfeb33e2bfe72dae628f06ffea7ab))
(br 121
(pk 8 25 0x8da90de6632fa76518edb6d477355bcd7a2378986c637b0efcc149d27312a405f20def7349db52fafe31eb8eaf6029f411bcdcc6a18fd6f68f7e8fb0710c0aa3548ee02b1afe62db518713f996bfbe491a197f7b3d7463aeb9aadb79b38c19da683d6f6e6f37ca8dcafda91c89ca88d6fd6854d83cabafe871f8516a0a3ac3b966710e0a728386cc467e300ad175167a94f5cef3199bd1ef6ed36ce5fb533e42a70856f0dfadcb185ec1a1be4ef231cdd6d16cf84d36e58fcdbd71d8f975f19b6f53f5e36b1cbfd15db20daf9139cda4d6f1e533f44e3e9ecf542b54cdfcc9fdb753ff)
(pk 9 27 0x1e32a46f1ee15df7571536476935953cb1c9cce5ff87d5d62f5c7b81df67fb115e7217be7da937d5682315db67b91f9c7705c8f9b1881c7b77c8e0bab5831dc8a8bbfaad86fa76cfbbfae5498938e415d8bf5529b239d40a9fd0adbff1d74fac72ffc0572f76cba8f7448ebcb3b2f255b667c2bbc9dc4e0bf38cf3f9ffdf4d8eba4d58140eab67380e728f430e298d4bff9dd6c8e6b3dddf7d4e78b60a6c562a2705c72d27175ea637d1d475fb66e9b42a8c6f053582379abc75d2a99d82ed713af9df35630d09df7c50fd1ec61dd78631da98def978b38d42cb5b9f9f669a9af8c6172a7b6f1bea7cafef5bc716fd2a70a7ca19ea0def867cecbe15b1dd0c5f650f47d6f2a4a43778cf557808c073bc18283ed499c075e486753d436a254efb49981d399ca8c1b4f754d9baa58827f58ea6f3b799ee839dff1836bc058b1bea6faeb87543b5d84d56dafe03b1867f34f49adb09a3d840291d4d9f57b0c14e54bbed78b139f53b83b6f6a2fe76863545bd4432a316918d11b10da9c3667abed)))
(br 191
(pk 6 22 0x8b0eb0623381e9631eda5a87b3be29ee69852fe420fd58df0f3b23aff81eaa216b111b5e590a42e93ddfa5571566e59c9a46c27a97dcc47d)
(br 201
(pk 6 26 0x691cf3fbb1af26bf1c48ac2097e8df18e2c5c9af520d0f6caccf777cd788d0a0d627dcea54af3ae45151ed550bab1d5afcb3b4e443ca1b)
(pk 9 34 0xed0b2ed39baa276ec8ecf72f91f3f8f240d368abbc575e516ea37f15ab3effc3b84936170e4ea094fee2f7c39635866aefa6c520becb6e7a1cf9872379dbcdc514b386b7556d7977d160d1d7fb6c1704aa8d674d9451a9d4aa8f7b3cdda3c82e9ba91df3a92377ff93e1d2287374e07445705de677ea5361e2abc60d7145c80586af7acf6765f31c174d8f209d380fed1dd3f8689cb30a1ed09d5ac3954fe8cea93d83d36c30d5c5457442720bbf46c8f1cc662d228eedb55b54abc5f6ad73cc9de328ac8d45669ed379d8abab1a54878be3978e2335fe47ab56332297d9c1a0f623c677d9f22a38d549e4122abd9c0c0e8d1cd1c3b2fe975348efdf1af1c40a5ae93dbec4e333ec74f56711cfbe25dafa8ae88c4edf4efeb8de479e875d2fab8907bb4b91ce6cd2090f25cc7808daead09daa9694fe1a7b850be4571c469e676ed599882579069141311b4e736b23cf662fb229adab54fe839ed78d1e333104bf45c9ec1def87b1da91b08e1df69dadedb15b56c5cb245076d53aaa34477b20651331cd8862346d0a0d0f03ff413f763)))))))))
(br 139
(br 161
(br 153
(pk 9 31 0xd7d232bfae97d235dbe4122731c2bdf35d52489bc3a97a1dcb32b3138a29decddaed935d0fa5ec8b8acd71fe180bd72d15325963f8f21f0591745327c5a47206bc86363d4b5db2fb3bdcb66eca21ed1287ca9c399522e2a766ebb3781ca935dccbe0a691cd0ba84ec348db613fc8a44a423cb8aaf7302a743216129df7cea79b795ba41dba8cc3877f70c8af9b8213b9939acdf26f7bff3b4635fcef2a8fa451dd8fee2b4ed954b4b3734fda0bce029d46cfb693487d1f7ea13b7ea69e71978a05c1fe2bf4c88f5207fc79b885c53c8ebcb0ce2b32d21b54bee752ab4ee7634f0ecbeaf7c805235d87ee598de309de35db9df71487a7bac93c5f6f18c145f6bbfdec1dba7dd2c4ad772cac17c75ce2b05845ee2ba7c4bda69c735f6b93d5ee598e1c08b1aa43f7d89dae13ff93c9d25fad0e7fcfcff6b8293a2abe64fb12a582d0ec15d9864fabda4dbc17b3ec146f20854de051d7ec95cb32af83b877fb655e2b0ac17ee2fac127ee95a739dbc66f5d938eff2d3d08d)
(br 156
(pk 8 24 0x2ec1ad74b2be74ebeb3c68186fb1cd2170fb3e73a24d70d7786dfa36cafcb3ee9e028edc53593481b5dcb48c7927c297f02bfca4f31acc77b2abe619895a03b4b9dada7428ef63aa49e1bc21cf0abefb67de315d5277bbff513fb40b631eed71d70c69d7624c63b13bbe653584e473ef5c3ba7c7bbabee34d27debf683ec448dd49a6b8fbbe4fed709b4cbef9d38c6d7ab91173e6a9e7b6fbb48453c3dea5f779acc9ac22723b943ebc9d4ce117ebb5a4a976312af30283ade277dc2a63e37cadf117fa90a762fa2b5e7ad34d33795eea6515c12bc4e6fa56bd8ae9ff59)
(br 162
(pk 9 30 0x31a5ab9e25d522a14c4793d57f3c7ce39ded8be9c597504fa74396d4b3e4d03f634210a515db03ee2496a4818f27559b4ee60b877ed1e302d4b4e7d15ac7c5164648b87ef19cde7b231e6e30d0a0ba617f712643f631c4b1a512e9df71f74a85e7768639dcdd74ea003f6279d22968635905439e62abb15d9b815234f464529a60965f7cf84b83e30e279ce70e836bd5cde950e2bb65eb3b81576593d67d421f7d396508aead17f3ba542b37438af4c68b2379658db2bf87dcabb153b3769c8bcb03f2292c4ee57c8d78c1fb9a46d96126853e63ade445cfeb84afb91db2250eba08df31e9df2f31f48a21d742b37714b23481b968161196b06fd6965b21f5e566452063c97922eb87d1f834ee316b3961bc5167ea396842bebed1643ef5037895dbb58fe4480452cfb1c35ace6e35d0b05d45985ff)
(br 177
(pk 8 28 0x4bae034097c0aefd69de1c14c2166325244a94c42ea69d0bcc256c9a1ddcc0fe9813be5c60ed76752fa84063e9ae9e3a93d679c0b0ebdcad1679c441d34fafa617c222a1f0592a079eee7693c55f2732c9d7ee1bc8406757dc9a872fff9dfbf8df78fcda763f92da402e25ce8756bbe6e32bc77bfbb4ef239a77dc77a534e3f0e694a84a7742f3ee5769739b8deae5f25ba0b5d0f3965da7b882f56bbe25dfcbed260baba0be5e6c5c57228df7151234e9cd3e9e6e76964bee38bd5cdc6459e83f1674f0a1f43c92c1620bd3d5f42b4fcb1653c753ee958c69ae39b5eb4cdffd77253207656227b190c69f0e3da11096468875cf1984ec3f151698c1100f4d658966c8fa50c93614157bfb87691ad5c9ef8c7726a75841dfb9cc9efcffb1)
(pk 9 25 0xed66e1f43fa97ac453ebbe1fc330f8a7155bcb30dd4756517c688b87ea94eb5d883f38aa97ea2fd4f593fb4d70daf590ea35b6677987d3690369617ebaa544f2b913585f560b4aa5fa7aebcee72c765f36f5dde35d6459ed4a03bcd6c3f292beecd57c89c756731597545730a5490334af9a5e75efabd62a33a5129f45f1f2f2d2ef3cd35fa6be6e3b9cb012b85713d8a749a1a9fc7713c5e03f0b5a73048ad3b3983e94b7fac6f273d6c72bc94e6e58159b8d091b059d5e4523b5c675f7d6270d4f5e79f20e737c8ae5b63b2b424c3677540963f8c1b0e6d8deb23b9e3450db4df598e5f4f4a9ebd742b10efa55f434027aab437f9c2c5e641dc3e80cceef19d2acc646500c6b93b59df723acd5bcb3b49c67fd0ad3c2a1f989db7645d666384e9e396031a1d596f2b2278eb3fbb452057d5b2396ceb2d79e98213d698e4aedd222ff19d5a66bdd8a8ca1c163b31768fa1)))))
(br 155
(br 121
(pk 8 26 0xd72f9ee7b69d2e1e7f4027ef8c9a1f8a8159bd3422385936e777d3d1dc9e766b82c9fbf9aeca158ec552e7ba2fe46f4bbf4765f4c71f4c8f9d7a9117e30afc8973ef99ab9c9b4f00b4e4d3bc3f8bc00e2f0cebb139cadaa6dae638ae9b5f566ee5bbebf8c8fa7a92b48aa5cef35fd68bce47ce937afe0b329887ab327c3745ece35b8922f431b3cc436745e33f2c399e9fba5d6c3e8550769674a1f66cf34f26ee25f3bc3525f37cb58ce62f31ca6c62bedf47ef9b1c43338068bc72ad1f5823378b72d3d52f94d9ead2ea0c86e7b69b0a6fd7ae1d856dcd49b1f74cde60e92693dae1d8fcf1b9a1ff)
(br 90
(pk 3 3 0x7773895ada7)
(br 166
(br 165
(pk 8 25 0x69aec5f4eceaadbc8f66583e1dcbd3a050183f861f9a7843aa539287cbea5ec2f6f50eda9cb26c11b7d6c5c77351d9ddfa6a9e93517b173bc7d45f7c9e3abac8389123abd43b8fa643265c20f9de3f07d2b12ecea9d97c86161d83b3e949123dd7a2f1df7602f05b785daca6da48e01ba87fae1d56afd1da2cc5227ac7c9e55c3bb893bce63f6d9ae16c26d829cb4a3ae90ec9ed7225cbad2bd7c3b6f0edcb7d5713bcea6a754eb34da7d67)
(pk 9 26 0x34c2a5db50a8ac91d37561728d5cc73f182cf1af9bcd3238910d416bc2a1c4c7755fde33b07c1f3abbf5b20578cef25eed7f75fb3d5d88ca231bc4b9dfa657d5d454e696fabf9b8cc777c36591692e372ec3db1ccec337a5990ab125c7c81050ee8e61f1a52bcbe6afb1efc663ae30c348905c94ef1dcd585a71de995e693b36fef641fe59f6f1f1c427cecdf3c6c2dbc885452d9bb3ed9cfb971766fa5da43a15f058575b65fb70f63e2d4b11cf6de06fda5c6f97d7120a71dcb2c444618ac7d2234b20fe3395cc3e9e53d7b5d05b3e4d1cb1dbb19379765fd70f9747e6bb12dcbe11f4c9f5c4f773a7ebbf188ede5d8597774643f35c54ef63178cad75d9ae3a0a1d4ef0283a56943f37ae262bc8c9640eba87e595e5713105dfcd3e8235cad5df50ac7cecd36134db75eb71edcd3f27c4705ba77f67d71693dc34e62b2f2658a9dce0b5b8ed7c9a258fc12a3957127b8ad2a3e1fdd9eb259cdce0a772c76bfbaa8b0fd89767b6f119b))
(pk 8 32 0x15a6f4a193ebec3633dfcc700a36961a2f8f81c5acfdd39a73379b391674c8b1ac46590eafea915c779e8770f8b24fe33faf09d601b9697aca7a9719c7e253e9fbe307fad99164457107c657ce5bbffc39603ff6b021f2d9b86ff48abeea0ea58666c250a98e3e86bb1c9df178eae9b35836cf7f08bcca566e4b3a9debfa5e2c6be769c2fe6e7e8cb59fe1f3dc6552972aef167cce0e4c90e462fa76737cacbea2fcd9cf17aed3c088f89ef7153d5eb0eb96bf928c9de35a1c0873ff3aace4b4f4ef14b4e73b5a2f5fd3459358d6234ed67abd6432cafe32ffd7))))
(br 173
(br 121
(pk 9 25 0x1eb5fc2ac6fd7ba925e6c634567c973cd3e2f78c7bd70f7eb7e988ed56c7d4bbb7be45e86398557db6136a714b9c4ecf935e356b5d3d01d09363b54be5ae2735d3dd6c77d26bb5821fe87deb73a79c80fb57eb6d0a9b33a7a5ed745e03c38394f1b0969ecf87c9af378cd621f3aa41189e739d9361c6af69b3c6974a48f5ce76ba139c03e18d8286b39ced844e6a23a1a112b0a0f364713d48a4dd48d6a99fcfdad799ce7273ebc467ca46772ae2a7218e4679b52f31fd69e95a7b08c0b15beb7d4ca6c73d70cca6c4d4ede672fc69b07d33950466a9b799bcabbc694ad67c9a3b894aa6c3f8bc3dc7a91d07ad31fd7d6c3f646dee29281414e4d7c97d117feb8be62a7b3d6c5372e22429f36b16e2a7b1d8530a4a37a1fade37980a3672f299aa071379fd7094ee07eb5cc7303b49ac36050aaf9e3d74ba1ff)
(br 166
(br 165
(pk 9 24 0x272b48bc7d8a1c2693dd9cb3b08e4f11976162af777c8e2bab47abb9bd874475f72b49bd0e0b8ca99eec2e31f93daf368c5af17cb01d76754ef576c97cd6fa9646a6294033647cfd4f18e86d7289890ce6bb0e25d9ab6c5f6f038ecbc6f615a6d139cb4a0b439be2edf0ed16c2f58ae6b0580ed7051ed772ebb3da5c774fc347b08dd56a5f43a6c05e339ccd6874dbad91c3467613d9ac348e876a14e197a532884e3e873597c2c2725da957611f5b67345a1c7e339a8280b670280c0b338ee765d8ec770ed658e2faedbebc45c053b72b6c677b2684ca3e34b98e6243af85618f8c447ca2019440e54ad338460a8cef76ea26fbb36c1193cbc13a3965a533588e34be9b1bc4f85a43e17ded915b934546f0b618b0ac5e0fd88de5fdb36cd67d5b8c3e0fc5e3b75b6447d22e23f19fa8b053f576d2991d0c9b2cb1cbb1db6d8b9ee2e5369735bea9e0fa5caf2db09da8ea9dec54e3db12be5cbe1dd2ece5d9ecea9d64594fe58f6a2626f2693d77af3d)
(pk 9 30 0x35a3f81fe73b55b0fd86397ce9b6daffdf25d119538d7f61b2be88771a5e43e072ecd49bbc80e4e3be6d80edf7967034e6d588ab9508dd6db61f33911af9ce7697a2d5e4db19d6f0bea7387117711a18f7039acb2396d51c9b812ec35bc7bfe8569b11cedf557aeda9cd5452f1bdea2580cf71f38c63e591a97dcf2e328d1952e071df15dcb37f387da9d07619ceb2cef61d87c0700d026731828961f2cb0bc6038d4699cd6c52897f8d44eb00c96b77d53d250535ef6620fc0e13dd81182835ce1f88c5f4bbefa1c03b7a898b9d9caf6bd715a35705398ee727bd86ad63ef8c7bbb769ee69bf9a5286c151eaf70ae91dbdcd81192ee73f1365f1dbdbc6c41cefe1193d624f89ffb350f8d12ed4969fa2c650d1c60ba7ead5143a2cdef173098ec1ac61d6cb5dcb0381d8d731f8ad691f3796473bf9286d9c2b87dfaf58ee57fd50c442a25db4b93eeab09be2f))
(br 111
(pk 9 29 0x2140ba78df46fa7727ff9fe8566ef50ee0b9eae7019cf3a3dc08fa93d3da46862278afb77c27a18ffeac8229ebfdee3da1dcb65335517874f56d8aa5876ff9b1be8eee2beb520a8faffb7d0fd0e6392d37fa8be5c7b6326c86f181c4eb8ad43e344df2cb2cdc682345c6390e50ddf736c8df0538aefa8eeb27ab8a15acfff9b9141150c3f3653ffdbe83e540df590fb3ab7968538b2e10de3591dcbf3d75b25a041731cfe4b807041e2cbf39fe3eef89e4581fc68bcfa3c67d0853ea787e1c4f0e25695c8e74b393ddf2c880307319ea2a1d3a0ffb587328a6d6e59439acbbea634581dcb61167c61718e9ce4d0e31ad874f71cbd66241d590a98a7ac06e59bcc6e252f1ad977c67432f9acd29bd66389d6f8ad9cc700cabb9bad85427730e8ce569d038862a161ce47c49233eb096b63931da8778bcf5bc6f633f2c75b78b2be19ca936ec03b5ff8ce7b3182a07ea9e3d92f8cb3b0352ee589dfaef8e4abc66b48c8696940d7ce40cbbda4687138e43f7d90c0f7f00ef58c2fff5d9af5c7d4720e255dd6e469d19d3b6ffe4d1db097cd6b5b23f81745760ba52792d3d31a2f14afee71b12e0738ad4b2faaf26777c6fafb432554a2fed)
(pk 9 35 0x3ec78e46e591c9a0b5798e1a30bd173e56f44670f80e578dbb2ec9781e6c78e88ee91a5fcc9b6fff3fc7417739f30efb3896325a538a9e3c7fe578fa7a4b4dbec9ee74310dffa49c3f029ec1dc7b39f15b2ff0387d6e01f96af1ee8688ddf6966efd11401cab966fbad9bd8da07f06fffa3bea058effa1ecafadf2516319602dba74ff712d94466f353dc7757bf56478d171a5bbad93f8580e3daca74d91a79b79e36a3d99605bb0a83bb3e53ef8e65bb963967430684ee7f678c0a1bce7af4a513623a188b726e30d22bbebc9f2fb5975b55b319364d8895caa5fe9e763b4966f4aad67dceb714b3777c9efd7ad5e129dbc64b27a1d5eff437caeced1f944a86fe94b8cbf6db1b1e3ea83912ff47de77fafa7f95c89ff61f6bcc63b86dac150d0d838bad91c11807ed57bf48605f7cd676db4bb49764f7f1767ff8c3f7d98da56e1f73afe0ee7c9f5c3e537fe9d7397c3f78c9e2f))))
(br 153
(br 162
(pk 4 12 0x3ee6a7b4fd751626b98ab9db285e655)
(br 170
(pk 9 28 0x22c4deae7b5e6d969d3fb37fd0bf161a65fb398a5753a7b6bf8c1a792aefa87ef95d84ef3dc5a57437af84456c5ffb7513b08bea3916ed610fb962b62906d75b0891df5553b014ea8fc8e014fec2db2abec149de9d76f94d1774ae2fa8bfdb2e0c76fed22ee59570fc560b5987c8b2778cedcdd2f4eb176b86c24c60466c26ff23b495be334e11157ed36ea1b11fbe31ceaefb48d59b6c2ffd87ecfb52999cd54dabadb05d3ff2ced0d62e6ab49eaff60505db6b34d4b9cb633c6b734bdeb8d26a4eef96eaa757f99c9f7abb5c3aa76a97a7f744d13816cc273abef725b954a46a136f34bddd8be90e78daf6bea294e98df71e5b61b0fcd38d77d3673e71c0eed9f72dca693b5c4cafb9d7f5081bce0bb5c84ea1a739553a8d7b4873dddae279ced4b72be439c22aebe90aad7277cadd1c55b4336fb824cdc45d7ff1abd855672f914c24672743be4873b11c8bfe1dbdb79ce7b4dd983b39ee82cc6ed4fe9700a46c3259ccbef19ec9f7f825a91c7e23)
(pk 8 30 0x3efda3b2edcb0dbb23b54da2c9f258cae62aba5f11fc639aae35dc974a4691bf6690eeedbcb75dfb9662a670d7b1f7cb9d07ed2d39031515c52754eafe477ea6f9c5daf154f5dab34d934de1feda11ae7bd2f932b9d2eaa76e6e06ae343f7123993bc5f5152c876f199cb294273382c767592c9f23dfc553ae5c697b1f1cfb40b3893b33b9ccb4da154bbe97be523631ec3fc233ef1a5c54c6f937b9aebbefab3715caaa92f8d9ae55f3)))
(br 101
(pk 8 41 0x35213b516419eefd4e8e59ba5cbec145a46703552eedce6f94f1dabc7707fb48966e03ac81fed013978b88f0a0fa2e2ec2b0385a3f3bdfa85dac19b045bcad7682cd1114f0538e59c5b9e35b8ed5564773bc1fd7429db5e03a28a83e2d75b1dcef37d6e4726da399cd4ed4522e153fa74578bc3b0fa1472cdd3a2a5903f17f6a526dea3527a4f4fb17bd63954a232c914aa4a038d13de3117f8ff5f7f311dda9b09ff164157233d0ed9d3c5f7ccbb3c8b35e8503e9f2e2a7adda1f42b5c574510bd48576a543855dbf256c5e4293d1f9b18e2b93d9b090dd2bf88ef1e9df66baef9c252ec4a578bd2e2cbb4def94e8ec8e9e0f967483e125da13963511ff89e11d307dcdf6e769c075fd3686811abcd8cd74b)
(br 145
(br 177
(pk 9 34 0x3db53a8e279dbcfdad4d9e342e73526a0e75804bee57538be6b30d2139fc6594f497049c9e7aeaafb86f3ee13ce5977c3f74c250726923008761c0afb9ed76ea9b79c08d52c67c4d4748d3f39b4e8b59be5e30fc3c93e358771212ab6594da7875077dd9b8e4fa37aedeabf92abc57ddb4ca8563cda86bcefd21cf5a69793ef94ddd0250e0b75812c712ae43f8d94ccfbe5e305f29ce73baf5484572762463be737b4a0e2af28f65f698e5e7022aeb92f08489bc8bb0516c8b94572f939f0bc6dc82d074f2175c964bda155e337b48d74e34ef1e7cbe8e79c6a3bed21dc4a15791539647d0fbef3fa7afe77b37251557a283a87f2ed97148a8e22c596536edff0e775594c572baed379d93d919cc7ddd5c482e9fc96847dcec7e5dc8be53c6a55072ea461fb4e4510fe92d4454e9b77c4234f55fd5f0e1d25631ce124d5dbc63b0f975da3af9da769acc1da382d3fb19a778c7c87269cc767b096a9b28e934a5b5d5e7aafe2a4bcb)
(pk 7 33 0x79ff9f51f51e5d9f6ba5ede7a8d755c5c6bce35ba7f95bc6354b9ef37337b31bf0977492cce33ac8ff0487e3bb9dbc8ed3daaf3e74e042ddfbaa5e3438ae5f235c4838bad9eefd7d5712cb499d7976a2d54ec153f8c02f1630e77dc6bb4556f3ad3d9b82d3f92c573d47733acd85aefd2104a18ba3412451dcb263768fbbe77a6d7f1525))
(br 165
(br 137
(pk 9 30 0x1be3daec9ffd6f9218ef498e350dbbe639eaf932959447e21c5c57eba29f2163a0a1b136c94ee699705218f2e5d821fac90df5851d5653fbbe0b1f43e2b8adca3b57929b6843f69e58a5e7fa25dd6d78b1a476294b9cc9a9faed0916c454e1f876f52c9a7f5e64542cd83ba12acdc6a3b87e4559abc3bcfb49290c8e29f82c07153d455f31bd0b5845d0937761f91201228d12e433bbc67abeef916477456087654423e35551ab482d84866f1f52e2abe0fdeb37be48e22af180f16f37d7b4d725fb5d51dc16fa98ec231e16a45e4e59d9bd096e077acfb82d54f53abcd1c5f0d7c6c462566a957788d73e78cf231433b43f15b9b956e97378a286ec9a0bec456a94291cd62b62dfd91be4757f4ece2e083b1fd21dfd4754f4033282c797d584be6f0ed45ab043b7b7cbeeaa34cae4e6ed517ddf21fc59daa22fcbbebe69e09b5f427ea78874a7ff1adc3ae567c9a975d82c0330bb48edb697155254bb458d07d28843a629d598056ed2ce317acae0d114775db0f6a18c5b68b6f0f655da01fdc7ea11f83abbf93f47d4bf9a162f)
(pk 8 33 0x2f9fa3d9beabd7cc345e6a3cf98c73b3d73645e3e5f53fe91d59445f0e9a1a1d566b735b5c869f45f50ebe3699beb0bc4c714b3e0913eec3a4d17ebcc2763e80e846f4a3b8f3094b90c5f49d0ed08d708487744f322dabeeb739a1df56534d908de76c28a6a29eafa790af5250d4722f1adbdda7aa6d66090db086859a44f8b2b5bcca695f4365e58e1db4cd86929ea567690953b459fadf531c791aa1698de7b69e94d55f77c86b7976f8c7690e92a534d97dc21f1f43f1ab8a9c76b21bdda0b3bcbe9ed7df21a3d6123962ea9756937d60be43f5dab45fc2de22d45bcce0b5575b6b9acf32abc6faa5deb1f51c63cfe1f3c637cb9be87c8e3eac9345628aa8246f8b39bee79bd87e33dd8eda9e304afa9e04bd404afa51dd14918ed888e57))
(pk 7 18 0x3b74884d6d21da58c5bf4c1a86a90e4de436934a598bf53c4f451a473e35d90c453d3a778aebf9286f381a221da78fa8154a1da7ec6f72becd61370f023e90d09ce943a0a08b39023593f48f89e091d81297cc1ae70281cfb55))))))))
(br 155
(br 165
(br 146
(br 115
(br 173
(pk 8 28 0x3d43b8547721f2c97e9ad4591665bc8bec5e0fa79a75c39e90fb507cad856dbd6e033547b0b6ce6477146af55b9fb86bd7987c7d6c8f57fd421f53d16e5ac93d2f796f7077ad27b5d162f70d64c343353b0bc435f30cb8cf73d48e2b735715bcb091d41fad0b2ed28670f817bcc6aef6595b2f30d64f711f5a1fd4e0b0491c56f2e3993cadd745e2b62d85e67d35f964a15c788f7a39cb9be87cbd22e5eb336074acb2c225332aa6979cb1aacb09d83b6e33b29b983fa68f04b1)
(pk 9 29 0xfa11e439f7315a79de2162c1698044fbb1ddf63d69e76d27a833e58789b055499db6f5add1e970093de7fa7ad369034fefa937fad9351d9649b37ce62e47760915e6e2aa6bcd294ed769e8fa6761a7f206fa81fc7940b08df54c55fa971a60b6ac65b08acf43e8f4fef15d99c8a41b06bdc500bccb24aa92b976af2178ad8b97e8eefb15cc4ce0179b8a4aa98bc674bc6aebc9ea1b3eb6ac9ee5bf52f619dac986cc596f17fec1f7af4c6773094d57da673627123bd64e7b315c699ecb8de370ec7a0df963bdcb239647c3bfb4257857d902fdc1d74c761d8e9a60a72dcd080406189beecaf5f19dcd3f9cfcb72bee05810cfb08fb9acc596f0498c7a187d35739be8256e45edefb009cd8514cb27a99cc49459258f03c7c4be67bc5886624569165a62df61bd655e33e13b18b067f3ccf200dccc2f30e9bda7766115ea61916a766e34bcd5d787a45b993d67ccb27f27b87843b45beda57d08bbc25f21a52bde23c9dee597c97cdadd820b798b7afbb318fd7))
(br 133
(pk 8 29 0xf5d30eda929b6ce35fb2ef0876021a994eaf854c35be76db4f50c67918948486121af8667ccb72f87f667d986b29eb3e9b05adde60959a787894fd90d9f4db29adc3f2cb79b4dcc4319153b54bc568b0cf9a74b2c44bd5cc4372f495b8fe45c73d71cc86be89ec72be6d17a0e42b30596f771e739a9d412ca0f108847e219745ee5bec2b7db6d9f48d0caf4a79af986c21310ebcbe4a015da2f0798e0b8f6f0b5ae9199f731545e4a36ef286256fa0923d9c750f19f047d1153cd45ffb33)
(br 121
(pk 8 30 0x1bd52eaaa6db339353a35ad22e7a98e3907b9a5e2d73b0b4d3d1532800d0b519f487e2a7335b4c02356943109688f84ec7392b9a6d3f917104162b9945ac14f5849a2a8fb31bc3e9a4727791d52e5ba83dceb732c09be98e8f1ab9914545a3b4bc9ac32312332d707a2c3ea7f3b149b66775897329e45b7d204e6654327a00dcd0829353bc2219cd6e2536154c5a018f45e008fd881db9f5c953d636c58b4c747a464d278c882292aed345e9715f3136d4641e21d26b755e2db0995714a2f2569acc4be60a3990b045a1fb08e67d4f4cc37d3b150edac9e8109a5c9487f7)
(br 97
(pk 9 33 0x328b05216af30b43921338d5cca4645cca2d1caaa713dcb3b4dac8eaf70e7d96d507bb12ee748d9fbb9d3cc9ebb9f81f9bc22ed0a2c3f5e5536da4681192b091122649ed63cbe338ed52596a9a74caf3612f8a98ee619d5859e797886339ee4f22985eb239330471bb673122a5d8287ed4e6b23ef263a5e9b39ce4677b806651f4bf663387805fa625dd64f6d92a46cf8b22ae5b9d36423e0093c4ddae1326a464a6f887710ca56f74782ab2ce0faf2d7a30726fa74866b254b84db619919298563b87854db75b177d491ce8cb1298b59f479b6568a157aea42109aa4e65639956ddbe109d83cd6976d92beaa98b36c3efaa3c4a6be10cc9ac430f215ab8e9023f1defd19252183e2f13ccee73bdcb1dc1df5d63e77a6c5a9d61b08df15dc572d649459d717da335b5246478a5a9cb5f165cc1f67009283ea6c45f5ce4561922323335e6d6616518a3623b6b073366b250fc66d3d721fdc35671ab08ee9d6aea62058d483d0f5993667729ab2bee1cf98c55359beef307cbc4da13bc777dde64a4f2188b0f6fa1c90c5e1f98407ce0b6f)
(pk 8 30 0x28c8a431ddfa0f808758a7a6ac15bed29b3bc6ad627bf4e49eeb86791eac650541d5e97acb4cfb6f3eaaf8b1347e35fdcc3354db5d2f0f5ca0b610fc8e2b3ab56057dcded342322a46286faa6e8c6516d7251898746d726a2d5ec29b1902b28ca84afd587e32998c6a647a5eb2c97715aef5007a60cec50dae8b7db53a7e47116c529536b41c0ad21fa3c3c4a051997d1efb6f19c670f35e8ce405f373)))))
(br 161
(pk 8 29 0xcd7c555a45714caccef69612f87d1ee67cf38f3fb4f05865a6d72fb118ddeb9cda43e779297ce62b78b4f8f377299c9a1fbcd761d7cbaa3b8a968592fbd9e7a6bb4fc3daf7dc4f6f48c189973bd92bbe77b48771f1f662329d3787acef3d73edd4c7754ec6f618cdf70f4c43f21151dee257979056b53d42452798ae2f69f8df4ecaf32dd59b0e6312a9b12f87a9fa0e91ac8ed3aaf39fee6f6b17c3d6b995666b5c4f77c9a66b623b009beb08c4778f18fdc2fbda3fcc1de087ede120eef6f58f207f20677b177124577da47be72fa753598ef531717dcb1d93684ce4a7db28cccddcb731be46646fe73bda4651999cf6e7799d75c91d981de9d7228eefb3282c12017eb964a2a7911feb1dbcc919e4e2ebb969e37)
(br 166
(br 117
(pk 6 22 0x3c68b3c76e7aa5ed58ad796956b940a35730599c3a3b8cc6a3f07ede0edd8f61a9af86590fcc716ac65a743d73671be6c5a0f5baeebc619af8c3ffb)
(br 189
(pk 8 24 0x5d96ee62d579eabcb9da5f7568e6860f06d8db8f27aabc1eb3059abf48ead2b903f5601e5c8566c3ba66ac1ee5b98c5c38b10ca5c5f0f7a9cb21f3b64e582aea641ecef63d72ee5b9d169bf913fdd828c5cfa4bbd814818f2d97adfae5a78e6bb1f864c725351ed0c1ee7278146e2ddd40f9fd77e3087ce7aae272c6481acc6cd3bca2c724fe2acfc5e2972836e73bea60dadf562fa68e6b202dec3dfe990f566394febc62ad0f3f5029e3a8dc623f02ed8ec2ca50ec73e5bc68134d650c7278d3c8a74098e7332078efe467738dc07b102b48cab5f27b018e7f70e41bcdabb69b5fb)
(br 81
(pk 9 28 0x59bd4aff95bbd8cac4372dc243f7d8cc41350edf3826939703077592ae9705d5b16f76de2c8ed7c1e8cba987cd7a1fd45f5b825531729b53ce59f495845f2b5edd725d87e9d02b6dfa43617d998b35e19e90cd28668b88bb52bc82355bcf43e8582f9abbead94f4de3b7b04b081576331d6dc8619a52f35eca257eaec3f5ab857c5d2e8b21b11d46e64ea97d1dde22967df675739b6862fa6814b71f8efbb0156f5e1e3d9a86cb2b30ea5db6130ee0d952690df63969029ae12f92cb730f677765d9687e1ab8ca2f16b6c736a1b0f4721f816bc4357b4878e69e330dc1abb5deb27b4859396a971af2eed530499127a5c57e46a8632b99a4eca999425a9f2c2bf20f2c87ec4cd6c54ed586ae72b88448ed3876f3f84a8b0eff4d5a9cc9eae7065faf72dccce5ba9de45f39faf53221b19e97b048d5c4b4966b4e5989d436d763f836b2e24ef2fab584127a8979cd7d2721d8dc391dfd8f63916588796e3d52f578148e815db38bd8e7f25053a5b99655db96087662d5965b048eb8a7b84127c998e6be1d882d461f97ea740a63b6671fb4307de5a7b7d)
(br 72
(pk 8 23 0x3d7b26d8ae62c16f9078a9eb69430fc9b0934828b907e9e1bfcb1c4bf50da94d6b61f8b94d8aed997137fae58ee0f150489f2fc0d666ac486e2a313e3609ea6f7c8c5372e2fb540a1f8bef883f5907e77079f415b115353d55f761ddeb25f96d2d71c8b94d8aee060fe725d5ef18edae2ae75fd618ba8ca5db60578ff43f45e0f27fd4621f5ab487d6f1c88631e5db93c122ce12be5c1f3f8d5530c7ab76d21f81460b53d4c4beca676653f917c0b5e3117deccb2edaa172d77c8ae35e5ed811fab6ee59ed5ac30498e232cd5612fcd87ef9fbb7d)
(pk 9 31 0x3503892f5e1d9cca95e7a991bc826dfd49e618efc678e6d39ea6f6618fc15245edb91905b5cdff26b9df762c8cbcff63bc77e90f1178b57c1e1d0dde32687ed239357d9cd765bfc998367c951dc39e722e8b5989b66dec326f593d4b726d7b4326cb437fc60fb169e2edeb9b6e53f8ee2bb9dfaef9eb178b3f672db7ae1f8be88259bdb510c3d887d15d0215cdf224818efd71de763b9ce1e356f0fc9b8b279829b321264f555c82c372aef104b05ca134fd864d354d45c8a42945b5645a2ee61f83f6f1d8945c5ce5c9b47ea91654e5d3c2398990a48978d643f9fc3bfb22cf9e5bf5b2e061fa5cee0ed8825b6f192eb72ab36196e3f37bec7b877432cd87ae977384c9edca7e2cd65f6c5ccd304b51a5cd539b419e9852e66f1b21dd3a98c73e4d098e6d4d30b1cf9c099b42b867d47e63cdba9a4572b423be5f659378df05a51ecef4de33ddd5099d59f31149f5ce1e619d5c2b3351966a84db6fb051ecf57cb6566734eb3e1302855a9bdcf5e03)))))
(br 121
(pk 9 33 0x1e6b33701b9632a184f4bbaa8dcb4ebd964d45a6c779ead6c443051ac6b0ff326c62d78414aa6dff70d71676195d553798063b7b3370de7bc8d0c8e3eb39179ed36f1268abc645ec476fa99d02570a857c3f20be87cb1c9def373a2f1f4f32f9ea9fde36b22f371cbf39b0a8cbcb397e3799b73633cba2f6913dacc92e8bd346b3c79bc0fe89791bcc9a4f66ef19371796592f6e7b8f1532a6ea678b1e4f0bcf6ab961219a4873dd703b430ab1677987d638662f2057c6f0ee86b369bad8ada04c7ef9df77ab5ce316fa1df17879ce078e4eead40c58666ae72f91d17a41de5d525f54cdf5df5698ee745e6e45f3609c7893ce2f30f381423c5ebe8b079f463aa5321b59e63bd722dafe316f5339be4f656f9a2f18f8c8bc3c778f4a0ed0ce6b73a8de91e6efd2199436e258fe67337e82f93d4720df5cab8ecf68bdd48e4a65ce15a864710e7a576fa0e5d58e21be5ce47a33376bcd99b9021fba98e8bc8aefa6d3c3ab3732811ee953d3bdd53e802bbd56d9bbea0ff64675c945517a6c7d27c587b31189d4ecde3718fc2bb66a640ae73bc3b2b9beaa6813b86f4fe9188e28e65ce9b3abe5a65c2f9915ae54752596e648dbc32ea60fc8e332e3bbe4f71feb)
(br 111
(br 186
(pk 8 24 0x15e247b5ba6d1cf8a97b38b5ce4bb58f58bc6ac1b6745e3b32014bea60eecf164b99cd51780576db219ec677be12dd2f2deed166acdd5303acef6219d8b5cf14c2a594b9c991f1af21c4f57414da19cddfa612de0481918d9772f0c9d8b2727df8dce6383b16617b9025a3d888f848ccdb85b999773168ed3419d65c49de7bbbe2b9bc723b9f459a990c3e8bdcb0f12f3d5657c7bcd8b233ae72d1648cdf357d9f7eb3c717953d92a7525bcb934778f)
(pk 9 30 0x363c9eaea13f65c57ad9bac9de35878978765ab75903e05f77c8c3817b430754f5938ad69a2c9ef09b26b8b0f59beb22dd664622e19de2fe6e27c58bf179f40f31c7c8bc754f3bc8e26fa1f0dcd8d6977cb08d7ee34535491c4ce1f4da04ae66e3afd9a992f914c71d67a2b9d8c4876ce3e35677ce2fbd8b2cde2cef076867557c3c670f8eecdcaa6cd648cd93b172f5aa79638b2372e5c75707d7cb4918ed9b8e8766393d460f4d9acef72d342c8c8ee2a81cfa5c5a70bd6b69b3583cef7d47e2a64640d8ba5c8ae59ea1106d5c4773bd4665408521f9353d845a3094852a91ccf4ec430f082d73f8972fdb8ec55361db583e64f57d4fa21a5e2f0f599b7129b1b56b637c797d4ef1683d36e59ac86f1741379ea2097d17c784feea39738fa89715e22cec8326cacb13cb3643686ae48d89431acd82d625ac5f23d12d315cc513752eae224eaea9fa886f503e8717f8ff4f18aea983c52e5875fa8ed647543d7))
(pk 8 29 0x1d5519ac776cbec7d3959baa5ab562b35bf585c0d2f6bb960b4e9870e8df635f54df53c4f9b0ebae572bc3c02b0bda199b8ae9b63994df6fa8ae437798faf59ae43ea9d52fbee2ce5d4dbc5f218f8770b2ea3ebcc3e77b4a6c57358eed5347a8f532ad0c8d86e6396fa183cc261fd98664c2d5df4dac864d6d5addce1dd64f363cbc0ddace9765d99faaf97d8fa056f30d3473bd90d5305af9f61ddec647d2826a566e9b35c598e1b3da7f51bedeb4f487f7))))))
(br 174
(br 146
(br 170
(pk 7 26 0x5d8cf15461a5922556c73cdceb7dda9230541c50794373dbd96b7d82012f8d473b772cb20f16ae9f77b1cd235e45aba0f2b00b05761be7c9e8ca2331d84ec9fb2241b05ca012f8ecdf1465937d88d9f079ee47191eaf11911ce911acb8ab34bdd43ee1f756a5648e3cc75fff43b3583c0ae286e73fb)
(br 158
(pk 6 22 0x1c57dc75db25af9bcce87f7d5a77b6ac639998464ce6f8c6fe9d35d410c95edebf8dc4a5d631efb34dc5bb0dfc88e74d87c775ff3e320a7032a09)
(br 172
(pk 8 29 0x3b6add5d723319d8976d4dee2b4d0fe15dd62ada7eeb5e6478e25dbab8cebe0df2bbd5dc713ab87a0f2f82cb2f6760ae52335982d82e2ddb566f31359c5e70ef973d0e5e9d9714ef2f9d634ecb3dbe6cf0318376a0875354fc16e716bee67af31db188264613ed32566e505ab7b01ef6d5b3988ccbee61d8bef607b1450cc3b1eebf48f68aefb9c6f86b560f1ed7c3b0935813231afee6f03d8a59119a9bcb27aab4c445a31ab588a1e2239b5992cea331cf3eb5756e90a6ec4160c7800cee5e626a9b5c559b4cbe4bfb)
(pk 9 28 0x778141e44bf46502cddcb258ef5f1d1eb1d7e814df78ba855280bca15db04b8eb529f2c1b5d49463c52259bb98be6995fb81d75609f74722b4875427715da9dfd64491d6f98e05153783c42662303cbee777ea19d3657c056b3f452d9593ee6ae531c55f63bbbd9bb963573613b348c842769775229ac24730100eca9a9bdedca677507b56258ec7c67db1eb7bab63a9bcd4cd0928f637bab99b2734b9a99025e3b2e84ce149dae92badd916bce58df074164615c918fa5cbb451b3eb028642c7b4519b6d023d588db0a7e58f597188edcc40b98e6f634eedb67582d2f57c464bce8ef5f2468a1dda620914eb155d9d83edb48cef36623f570ab9db4c54efc1394d595a463335050ee224ca234b9be3a69ae9cd3a5f40aefedd4159eb0dffd3bcd60a75e6233b0be3bd3644ce54666db122bec2b03f7a305f91b3ed259614ddb64b7322092cde4ad40ac17d8c4af330f8f))))
(br 158
(pk 6 27 0x34e00f14ea2b929de7573adaed3a3d7cab912d5b10afc81538ff8c8e15e769253dd5a1be1259e3c883e9e3de7c3ae5379b3762537c0aaf)
(br 166
(br 118
(pk 7 23 0x51037add620ed98a3c6e3196172fec764b1030507af8ee35bb3efbf25bf5e35c44d7389b7912bdb2c111b8c7ca9ebab6045ae0b825f7b2505a74792dcb04417f22bca7cb8182ef718ed6ae9b4d744aadbea6569d118c87c77154083dcc23aadb5dcceae371eca5)
(br 114
(pk 8 29 0x3c8a82ad7226fa5c1575323aa25a7478759c56fb65ce25efab4c7446af239ee0f3d43416eabcb1b4dc63adbe2b82e69d39de1751dd475d32e25e38852978f156dce52791ebc8a5f819dc644779dba8287b195ab05f6766cb5d05b0b567adbcbce9c298f2bcd72f923ccedc662e07ae57be4552e4a3e34c329eb912a6f1d8c5355661137d6fb8e275770347b4ecfbecef7887dae0abab4f5fcb)
(br 106
(pk 8 26 0xbcf38df9e90334e577e90bc891dd1cd3bfa5e11d7fd775078c8bceb8711a8ea4b12cea0a2b119ea44b0b4c29fb0ee1212ff5bc75fe748292af3d61608ab945aab6fd1ddab7c876bcfd356bb2262d5dbe69dfa3bbd7c0c88c77730756bfa3e7ac737ababf4bec5477703779eb1ddfac70ef6bb2b81b4b5609397e437e230dfe38911b1ca09a87d5fcb0ee7ac1eef9cb4737d796bbf421ad957781ebcbf79cc885bd5cd9c107ca40f6707ebc0d9ddb21fb7c2b6f07cced41f6cfd9ce0d61a7ef591cb7cee6ae7a72f2738f8966f86c1e0bf706b9df6e3899ce706ff45771c5ee9fc6cdfdf66a7ad1d642b91f48ab9ce81b48afa73f4d7bfbab9ce1e728f8d9613b9abedf74d83d56c3ed39bc896bbf7818ab8fbbb2f9796778887727f1531cd926e6f87777bf4577ab81405af0fa5)
(pk 9 32 0x398e6772df37c81a7ad3bd675cb6cae3dfe9b66d9592e54eb937d5c64197d8672c9b5cc371cb9dc69be44bd584584df56e0b3b9be1f4a1dc2a236fd7b04778cc171df02ab92cb30d6c3f911cfc45f4b94a7e12cee2f95dfa4faeb4c3714fd93684588f67331e5a7e4727da6349de5c3137d282e23bbdeae31c36840d368dfe58eff24f4c4a44a40c1b57c3b88877ab664781950a5121ef4cbefb3161aefe8e9cb1be7517c5ae6b7da77882d3f6af5c7c9ae57db6acdc6e71be3b914d74a495fab7d3fd934b5cea889ccd29456d5a7e4b6f057eb14b05e29fadf1ae4dc6732df3397ca9f3ab31cf82b5e396bf6df662d9096231486bbebc8b4b2c9f67c5633735d1ceddaed337b51ece50b59c358172d7923dd4fc3e1b735b86a4b75bc5f1d3e4463c15b4c37078aefd5b8ccb2cca629719fe528a53d69c24624b4dad305c1b556c77282f4da7ba05c713175b3bce389ddeae0daab64b4a4f9e2d41d2970369d3d15dfa113c840deb72c473dc778f86a6d022d1d58b989fc7da81eeaef571ab03dedccbeab6fd0d8ae6f88387dcfec23b9beccca92ede73ec81ddcd3625e65bef9637c9f2ac115941645b24bf9fb8d72b3535dcdf705))))
(br 121
(pk 8 23 0x29fa5511e9d3d48d2f238cd9beafef90ea153b9be82e943c4aef26cf27ce9611ac79372e396d9029bc97fabfb0b1769c8e45696b0a92f38d7c615beeba755bc6619ed98911fc8768a7c98817c62fce9eb78d46d434a59bdf75698b4c8a76e612397b9c791e050fd70762a1dccc3385e34a9e9bea3d5a02b962d3bc8a6b0f4da8dce361cb88dcee24df5a7fd77d36739d98efabd61fae76a9d75cdd024dc7afef94f)
(pk 9 31 0x1aefa84bd75abb81913eb0d3967ad2abd647bb1c7d5b3ae12816fed3f598e6bcdc66e947cb7da97f0d2c9a9153a9e17d0de7fb8e70ae6cd75cf5fd4e5a067aef2ab67ae7f150d5687e234a37ce5e456aeab62aab9206f57226ffcf11ae2115ab91c88e6d55b55c97f44fad9c582e06d9282297d43e6393cf244672f5e7a1ee45753261186bfa587b9beaf7502b0b9c32591f4afbb81ab434d6773ec8ba7a14d79a87c22d2448ee63e9c029ea1c48ec6d39f96fab051180beaeaf699d5cd725fa48e02d7b4ca0b04d7fa8e7a7f58ee6387ddea30579dae7569d230ef3b9290bd8da0a712af6956bd5dd05cb70355b20644a7ad39be1dca4d397f239d5ceaef1a2c8979da7638f5321be164f0f06c941d250f089cff62cb513fc62c95116fe27e151fe8fb1b223f58aa7f0795c0761da3f5b9cfd975f48ca3d9644ce0d6bf92df55f3b69d912cb6c02677153c2f93d3b596a48df71aafce8fb87b9aec7303e47022464f3b32610e6f5b8a919be39babaec1dd936f09940836be39fdd2e11354a0541f3ac21f4acf81e22bc8965efb93fe4253258f17c6a9e1de057f1689f1ea3398c9286cf5f19231d89709ab255951ebb1)))))
(br 81
(pk 0 0 0x0)
(br 183
(br 166
(br 117
(pk 7 18 0x1a8b3f1bdabc525d6f2bc6e1d0295e3f4464d0223e08acb16a23315b8f21d733c612014acb15cc8bccd164d54c4a8bdbc7b110ecbc7b35b77128bd7f0f83e36ad0dd118ad369a6bc5b757af1bb056f639d7aec2259b1f9)
(br 99
(br 158
(pk 6 20 0x32f961868fafb9a855ec7bb1466d372825f46d6e43472bfb4e9fedd79fa6f9b65c9b667def222f8287e152ff8c26ef58b96d87e4d22d2ff29e58a096f)
(pk 9 25 0x2a3e1cb5049f29f0ecd4e77b06ede62352d2bfe402d8a171af8cfb8747e05c4ffdcd4661fbc6739c95ce20ef38876566f2f989ce3e9f994448b32164121bacc66052a60b0285c4fddce21115983f26a9f9bcc4be4d1d8df4a6d9cc370fc0bae3987c3985ce737cd50ae91958af6ba78c24116202ed812d459313339da577e4327b8fc1b196f2bc1f3b1b9e372e9837693a87c721dfdd2e4bd79a7e41d62312fe4f9d8884f3b316b8442c88df3b61db78724f86e120afd966f04b6c9af18296b6fb8fc1f6b847ebc487b97fd70dc66697b029582d62874d4af325fd17f70ec240b7dc7e07faec415bdd5e4f88a25388a952d4bc3a15a82769f8564fcf84d2e1ecab99f3b63daf911b53e4cc7b2f564c86613fce55f36e44616fc8a9cd2e325919b6d356635075ed88e246a9f193b051280bae6ab152edb098cc6e1a845aefb86cec7e17d0d82ee5965f263c493e72ef44b11894b2646241350ec7dfbe345c3d8e7b15a9dacc3b1f8d455c82ebb943f59d78e53b2a1ccbe0b7b1da7e4f888fdfa873ce816bb97f7129cc9a9f8abeeba39331a8a97c22331f72ac71cacd3fcf8be2a6a3b250fa2dfbe3174e42b116278d822bf947f))
(br 72
(br 216
(pk 8 24 0x3223f2ebcba96ffe8266f3dc653c1d052f3a70ec6fadd6b66f4baf7ee15af9f7351be32c4f585c33073ee0be080a973105ce4fdf572fe05194bd025f5c4171691cde3df131603945fee77ca153d9a8dc22e8b6a0b84c3a975d8fc5f3893b69d16e584991f192e27e0b9637fdfe45f51adaf27b7e9a83f1616f54d3a38c4f1206d3f04eab78885f157d5e3a66f58a698cdd87e0e828327bddb533e0554ca62f)
(pk 9 37 0x50acfd02fe9ec8ed556c56dc4ec964ec3f78d6e6cb79f7621cdbe6cbab8be865d8a5217dfd111be2f4083b22cd4cb505e8131d937c17d6e377c1205fd54c9a3ced8e745ffa5c8fb98b8932f5c27c65c4c5a2f409d5c5cb1b43ad75787f6b640863ffadf7fd17ec50adbd8d72d72a0bc5f2ba05d4fbc1c6b996fb8ada040adef183afacde20bdaa71145e3cfd45f6c85cfaae23ee050ea2f78cf7fa371b12c5b7ce72b8adb1769754089a1f85cfd2e78188e39cdf58a620fba3996763c98ff56d715bfacf6810cb1178d85b7fa8bc1718b4b95e36db0adcf66e3d7098d538cb3ee6a76f18dc62257c5e6917e2fd708b5fd955b172d7b5b0cb0be99fa3a3c63b049e34e3b26a47f738a5178143f05e9b805f5bee3c9fbce6db13d76e7b53762ed28115c56f81b7d0c73b0b73aeb9daa62e5e345edb0fa043f70305fd7913225458ba6471098ded4c46f1d268aa2f04cb822fb8d9f5ebfc839f5d22c21facc164715e9882e6f157030ffad03765e4751caadb6c376a8bc56c790fa2c3f09a5df29ee59b6409fa222bbefeb028ad85706d8b1b6ea11e59cb973d63a3c9b2db4b9c9cb0dc0a390fd56d3c20bc3713d1f5c9707cb9627ec5fa7))
(br 63
(pk 9 31 0x7c77a7e220885d1f779136e2e41279279a63c8cdf54460978ff477b7953088df279d977e40f23e37ff40ac8aedf24fab9063bbc7df26f1eb77868df1ab93e2d37b894fc441f2bb9d743744609971bdcc947b5d92c0820bf4e6531d2e3378d5e44694dee06f91bfcb174d40a4b92ba62fae69fa38735f4c9a637396f71a8f83dc5f776282e3bade389470f9d9f27787e737d4b2330dd119bc132e5c4363b2c9cc94f762196379a9d87ec31ab87c7b9731111e34a54dcd6287f7a7d065dd3155cb97ae77ac8f8c8445725317d41d88daedcdd8b466a9b947b8b4c5e2e5196dca23f90aa6b6cb31f8de371bcc5aaf42a1267cc48ef11592b721ad4c25862d27c0af9075357a16dd0fdcc4fa6d1edcd3f6d9883e22fd11f5fc6379889ba230ddf2116b8ae97b410e6debabb7c9718225d1d3b0737b971966f5d2efc8226a1d7c9d9f3e31bccc0a39ded788bebc1bb537235712ca230f676db0935d7511a5ee64bd763a5c4441d08de812c43605616d4e67b0ea5e5e44436bd1fd375)
(br 54
(br 207
(pk 8 29 0x1f273b9aa64d2fa1f815e34fc7b0e517db83ee632c439330dc979cdbc3335d89ed79190dd6612188d0d9ee33729bd5a88c3741daefb814125f42c4bcc5795f6e4f65b8f8cb05a51187e092ecad8a311d562bc8b8c6ae572c30a6c53b07612378dcb21a88c5a730f9ed796e464163723ec5a837d8f7a45e8b7546f8b456c37c8956bdc8e1baec3f695e6fe2fa626dfc836b4eab66f5fd628fa1f8b902a2f78c942ba17aec6f93c1faa7af3687b6f7dcd497bb0b93b0fc7d65ec50116f7bdb78c2b60a1dde877f35e162bb96d39ded29b49fad709255c434721cb1d118c7fb857c48443617c26f41db316e1b59bef7f2d02d7f2b92ff86026adb515a8e37c34b21b3d71193c725e4122d3dac5e25cb357389970c8e412c47327857976da6d72c70bddefa8f83f1bc3b6a16c3196fe37d3)
(pk 8 23 0xedef6e5d8ecb2f61a6a1cd8a15afae70f6f709046f46b118765fc757c7f2fa56c7d10452f587d1145e45e9e27dd9d50558a8f11b96d2c5cea9cc74da2b8f2fd11ce4125956ac51aafa4178f70474cb876115bb9cfbbeaf6db015a89f765baee5de32dc34371792e73279c8f9b67372c7df90ac1cc5ee71724f72c3be2f1b1de3502592c518beae1d8fc7c124ad775589a4eb6b14228e972caf5bc64bb0fdae4d35cecf64a37))
(pk 9 25 0x3a08f8c52c8b949f7dc371eebcd31f8142bf257f88c4f6d21f8560afb93cfd11153b0e517846edcb03afb9d9ced43b1f83f8bc6bb64f0fbcb05c3dabdcbd3f18f72e37bc678d6e88c5ffb95b0ea9b93c7d2bc7e0dc2b05afa7579d7aba5df1979357b1ed86fe7619bc66a88c228bc3f0eed83b14af848f1e993c521d7dcb70dccb1f4125d1facb117d79cbe3131bc143ae513ff70e424ed7f2bdecaf6197adf4dab319b6d17e7c1b902965c058b22e293aa5eba7b2f3a676d2335983a3f33f178729edb4b84ec5d3876f1190ea2f4b928a46f87ec46269cc40f9dfddca5e43f29391abee5c697b6c2688c3759abd3478c6bb61d0b945b6d628757cf1bab9cb9773a2fd3953269abaa32091d92b167c6f952cc72f14bbeed31531f98a65e5a73eed398844fa08e934e047b1dbc7cb73))))))
(br 170
(br 161
(pk 5 15 0x1f737cf63315bbf8edc572d52db2fa2b915b0f8dae86f849146437)
(br 122
(pk 5 22 0x3be748c3e1baedfd17eb2de5c6a660539b4c7945ef187bb5f9c3e9788d1e47b7aed0259)
(pk 9 30 0xc7f595a04f59cc0311579008cb94dfe64b2a71e121c97d1e1598b6d74f66f4082fce01798735ba70737f798060e15cb83d79f2bd79188e79dfc669b51e4d00be5eb1f4c62f1c58bcf91d8c869ecb3ae04dbe3ef8c6b9c87c3688d17a2e158f573bbc889ae11bb1f727b767b0dd3f78f9d1e47f030adaf87d796d8c9d441dd19979812cb51f7eb6b571caf2ab9154e1dcf5af6e4b47b8aab61335d5724d5f0ec1469edc72e62ff031cd067dccccfb5dd4023236e395e49125ad6d76e067591fac47d499fd73d7b2c11f4ea79b3ff7371b9667da70bf28593abee0b8e5af9f1ae4e17805e66e32088b9eaebcf0d6e6d0521940de4154ed74ee0645f58d4d7270bceae3ae6e9b5cb759526b8e51e3e839f574897c65aa04d735fb957256c667ac766391c72bf9cc129b59adbee4575fa8b7d72fb3719a3c1771412e5009cd231d535e66f8b7a97151e91b5c66db39805e67935cc43ab11b5009d982722ffdc453337a3ea667c19a28ad77eb3cf4e6b8acea9cec72ab859918ca230dc753969cabaa635f31985241bccc6ec8f838e6f635b7ccdc04fbafcbd8a3373b0ad97f25c5ee71db4e1bab4cdce5cb549d42422818b)))
(br 191
(pk 7 27 0x4462b911888fd6779f1eb88ca4cf9533bf3111bd9eb5fc96775e7302914235e91aec75097caf21ba515f1182b88c7bb5fa86e54dde446796fa2235fcec175f45e0897fc679825533ab78352b6d4e3c829c373ef6e223471f9d87696bcbc66f0ed53255e546570eddfa70df5e5178bf461f9de45e8e201b4ec75dfa3ea043e9731d161b)
(br 172
(br 146
(pk 8 23 0x353d92fd647f47f25de56fe7c7d6bd146286b5e75d92a4e68b8e622fb2e2adda63326a47a43992c8954fac45d5fb26f55c1d7667ae29489ac11f95e9ef88f5fd47bdb0fd9bb96f71aadad6dd66c875bcaed79343f7dc750b049891737cb7c1de4523615ad8eac12955b717d6e077623f8f66fa51ed76bf84e26fcbfcc1efd676f33bc3a3da5579b6095e65e61918a4e38e0934bf85665892f591ab7bee33a9839d4d2c3f228a4bfbab049a5f6caec2e0e6129e8aef1613ea77537dc666f315e4eb0fd76790c8245f4b2ffe63c935f55d3be2f0fac8eecfa9aadd9bb8ab7dcb7379974df058f6de5bc5e48ce6c4faa2f0b84dd769477a2f3c917848df538f)
(pk 8 29 0x8fe5fcd4e677fac4bab6fad4c6b231aec9530b8d529466f84877790746f9ab11eb5fc8a1237cae1f812226ffe61913d3b47f79f8cbcac89647f54d11966e8050dc8fef3250939bc61d8f1cde3256daf867e3c8ffa9be8ec239efeb88c65b65df3095be348491e8ff7f608c47e47de43b2ae437328ecc4df5461247f0fcb2bcaffc4e88da2adb64146d75cf935c52f912db399deb5b6c8c4e697c7fad6f9234a479af8c8f1f84e71111929e3590ebcf1fc571790fd1feffa73c6d2321db4bbe0bb4ee5a235da986e8f45cd2c2b769d7935af0ecabdd8a478fe49a05699ec66b6bfe66a6f0fe2f))
(pk 9 41 0x8b1ed22caf98eb8aff7a4758a7b87d118bf8ae57c7aa6814a595e422b881bfc4b53912b71d8757940bbe47847f7498ec5c6c0ef1209624782477628c5ee7ea3b580edeafe1f3dd62ba966a440baa2331c8a115fd1e09a34b87e8b1eb25973dcdebfa3d5322844796105c0d4ab178a25a97d48ead7ec5e3d77a69c355af586c8e2b4ab74461bb967b9a7a37d52e0ade91ea4121f3aa2f372c56a5499bb157aa67e9db225ed5b41db633755b05d36a7a1f259bd7a1f8ed8af1bea164681b868edf5838cda5fa4705c4bbfb228f3a8d5cc5ec56c12d647d7b4bce6f947917b11d2a6dde34465fdee9431cdc54f161fa7ba356abdf2f335c5e4b970b22caf275754162bbd9eb1bafe2a75ba231edee9517ca069baa3cc74ba5224d6c76a75ab95722454edb5e536804d6de474f59f26afa25f5aae43f58a3adfe2f17d3315d233986e05e2d11a8c766d9d452c437f96ad66e122dd2e2e424260112fe80bd5abb268743404fae8c66ffa6f58a4b25629e9ebe5977e322faf0fb53231068d9c81b6222b96e2472c5d2e4a4f9ee5ede4d57d5208a357d1c2b93e2d23e1068358c5efa92f1651c087d11fdcf597ad395dfa09611e4b2228f34635d4d7912c08c65d11bea8b3545eef)))))
(br 111
(pk 9 34 0x1eef413020ed7c3a48ae965964ab9adc12bb0ff4e152b89a1734f841a590443f3e251643f2269ce439a4702c20b87e091cafe2e4571b308bfa04dee7f7a982a2ffdd28947c4a5cb29a7a4b67d628262cfb87ffa67d765ff4fb203cafc60f622fb3af2d16cfb64e58d0fd628b412b70dc79a706fef46293539c28fc6bb0fc9a3b071e82e24f70f8d6a697ac87bd4c3f160fb98a9b57418f164a3fd4bd3ad5b8901f596a728f0d48879c8be41254ca33bfb87254c7d8e1a75ffbae823f25947826fe2dc3413f72c9ccc747a46fbb14e25f7bd4f1f74a6a07d4da7778090f8d5cdf71cafe9e5b808eefb2dc7ebb39fe434f62a7a928765c3da3c910d8b441bd1cfeeb70489b468b351ca5ceb9b80fa504a3e5de327991c4a56aca9990d425341da5e1116a9a54fff27caa71e1d9ea521d877539e8f5255f0d57a4a76fb7cb561fb0a7ffb864b28b1058432f57dca99da3df6ba1faec3a5fb175c738025f714774be34fc25172d905dc56534f7c7b64d69cf19567c39d7c81db912d5bed667a9bcd575853a0127a3d2f97017479bcf55f69ca415ea6ef12de33c9ce3a78f5c390d83dae4fbb0fc970fb5c795fd1e77bee0f5d104f5b162f)
(br 175
(pk 8 29 0x129ceb269da7f3af8f3dcbee74a47224e294b3e2f974f6f1bee3f96399ab3b4d0aff7bd095ab37e231a7e7228e7fb5f0f2f494afd777895ce115d09f169ef7a1f591c90bca83dacbe4b8ce695e34fc3bb718947416fb97ef48e449de391de1e3edfc88c1d9ee94162b39de934bf53164639d9ee8c590d75fcecc71f74ea987c23cee2a7877829da9c8962ed94fe753dd53d76a3eee59f57abf97a942937cef6b9775e6bd4ec50571dc790fa82f1f491f8cf3a9a56cb4ac5239cf46e29a7778779f2a6f19edf751f2c63a7a3e2c1ab4a2b615b8f15ef5466f98ba248e7df96d2b73558a78c146be9cb2a9a3cd4f64a47888fab7d944669d62c587c3b75cdcd917c9a943e778d8df178b28b97)
(br 95
(pk 8 28 0xb74a2ecdfaf62bec73c5b668c9f41df659d71486f95cf7162eb84a7f013534b35dce4a790f9d9629f4164ed2329fd2c52de2347aa6fb9643f7dcb85d97762e9ca59b92dd0ba8f0715989fd30940a7bed629643a0566e4abe1aefdd3bd5d0211f9dbd3cef0794f05f2c0fe0fe5c37a7a465fb7c4f73598e71e1735ecdd53cf911824d38f2d366ea99d8ae5da52fbd457d19918fe51f39ee768f0fa23058fafd39c5dfd8b40aedae595987d1e7ba78fdd3e29eaaff1962b5e2f1cefb0f49f008b412c2291e4ede238cbecfbc6258bd9baea5c7d3cc769efd59bd91795)
(pk 9 32 0x2bef2e2b6412b73cda7172db0f22cfa4d408ae948b6382e58a8a47feb172fe7aa3d53e581ebebd39640abf4e8caf72df3df111d4d7f7e8a874c85f3b6ac5a1f81576d377dfaba811e46c1b1f094770fd74ef370773943d2a230df8cbab15fa72ef53c1d40a3d468b1918bbc6975c3e4f7b13e5cf903ced5e9f97d76fb58a17fef7af1ae9892c80187ac50487df75fd02c25f4461f73b0faf2232caa6f33a87c9f78bc6d2f57712c4a5518946f095d845f4e25dfcef3b2becc7adea8df62230182dec67cec05af34e3b74b704abc961bfee9192c2d7c4a0f23a8d7f45b8a09f1eba5f9c13f946f09d3bd5c55e30b3ae0f408a97d2cb14744fe59167d34e5f578abeeccbba354d2e722c825b124d0ff3dd1541c3d1343c312bd4b7db56bb69acdf705dfaf1a0e1e9ec067ba745981479cebebfb374b86c440f13c55f62bf384b097d815a694f61b16282ebfa7f27f98a9ea2927d46132687402bb57bbe1f321e612a30f8b43a4d155786c65f778d1efb6257e2f))))))))
(br 163
(br 161
(br 153
(pk 8 32 0x3f63d3a0e277ae267257d83cc7b984473f90ef08e65fc12870fdf21a9ff70ecae3962272d28aefbaa445e3dec6317cae471217bb5eb73b0bee676dbea876f1bcfb99cde8f63051ccbeaf7d5e30499c573d998c60d7bd5964156ac3e09478fa0bbc696fb3bc3f5d8b92fabcde319df18f3ee17b19ecf2f1b1fdde4d3d5cdf0697240c3bd5b2faf739dc48b91bf7f39f17196b43bac87d360d6acfa2adb185dccd59bd76f1be4123b64586398450e151a8f7b4e8b42a1faf2f904eddbe7dc7b356e659694dbbca43b96fead53578efd240d8bbd60baf2bb2c87f647b4d9ee1f6c847f40ffea79df2527f68ef5785a3f0521d36c3252699cbe0b017ed662b608a856eb6c5aea7dabc3f78c9ebb33815fa093d99a1)
(br 125
(pk 8 34 0x3d814016211635da4637fc9150e3598ea615af1d7044b1787afea166e25bbc7521d08f8948517bcd5e9a3dd98ef72c630ee61cb7b9099768adacda55221fd42f1895eeb0231fd43da102989bdf235a0fe691a04ae2579b375482aa5bdd69be835d44bb363a3c4b7c83ee63c8a5fa169d8361d9b837b46b4d205d55374a9f38633b48c5a876998eb325aeaecef652a6efb96b27c83b3b96416fd42e7fb83c9e33)
(br 156
(pk 8 26 0x11747137def87cb260b29460bb4c7775b2a314528c29c59e718de3fb11e950ec732319df4a3eaf21f7b90ebe3c9cb01c4ca5aa47d3c65f750570e6f8f21f9c9a343ec6bd968c637b0d8467ad6c9973915755e0ed8de357a46343f05152bb323e815a65f41c5a3ca3ccc0d57aa6f5a519f281a56b1c7bb5a6e706f2c661f05d7933bf5849a59d20f737d7915b6c97dc4aff5a638a9c14e5937d739143792ea49fd8d74162d5697dee34a3ea3c4435af8ae149e5da018fa1f5485fdec52f91b1ec25908bea677781ac7f70332fa1c3f5e638a59f12f8d712a42e2e432fabdcef2063cb4bdbee753ec15da4d0f)
(br 81
(pk 0 0 0x0)
(br 173
(pk 4 6 0x218bceae59cd1ec7df)
(pk 9 33 0x63b19ec816207bf9d687c2dde3aa547964efa2806cddcb0f69749f7730f694e298d2cdeed0963dde1e51c43c9ecfa31bdc034f58b8e25eeb437c7888effb917a69e663ef8890e6ef0afbe3d972294f4576d8b4ee0522f7ce918ddfad1eb1ec5d087739915daefba91e3b78ce7cb1a2bdbc76c10fc55b6438f71e5aea9ce5634bbdccb8b1d8b8d3fb3d1de8fe58054b1bc03d2f6f919683baa1148ce6bf865c3bc53f8f05894f65a62c5df76b1792b712f59f4ea15b3490bbddf1f48fe590e8bd7d8b9cb3bcae39a691e8bfcc2b91f58e716fe3477dfa2b95d62ead7540a12fbe5a1a779bd091c5e60d43b595aeae59674c050abd8f9cba30683fe5f6856c77917f15df56bf4d25718d8e1fa7e631e31afa69db1bf4c7d738c6d376aed2315dce1f1f4e6e58e70e9f8ccc5f7817d57f269d4b21e128d0de25bd83a87738fd20b1ec24c5f531c2e8d4a2577bd6fd755a69fc5edb1fba47c9abfa8c09ed18ef2591d82d7b41d861175481e24eaa3769561a902b8f548dcdc1ec2e7554f99bd0ef9398ec0bdda4605fc645e919cfd645e9a45ff702e6f83b2bcdc43aec2e3f3c7cb0df178eddb713968bc22847163d8cbca3dcb0ec7d645df1517e94f9b))))))
(br 156
(br 137
(pk 9 33 0x5be943a5ea96090d4744d277deb07769ef807cb053fdf3bab4d847706d69a909603590aea9875f6012bcee8ab4af79e7c173234d16b0aaf80e2a753f51e45215970f2ef063ab4677b97ef2456982e640bf928e92a40bc5a874794564a94c75c34b945c4953aeb9d8c5f0c9aebc44bdcc38650591148070b788d79f19c66a6149d8676463f5aec97e5a1058745272cad9f01c7919df6c69d7adb6c2ea9cbbb3bd2f52ba72e8c5a8f43817a6f92fb28db18ec6f58ae4a3a952ca5fbe645b642595178f2d1e6caf92f7630a5fbe77f968afb437b0c8ec7e3dd461aebc7bf951cbbed524d0ffee51619ea0b329d472db73bbe22ec100b0d5ed22a73d5ce91aedeb479df5f19d5a8a0390a7e648797115f686de613ec3fa3da0017f3a57b39c77f31f4c8b2ea3592d68970c7ae98942c229903bbe184df54da454ead0ed0a3cbef6450fdf619d31e4d3479672ecc5a28e90f3bce5cbbee1463e5ce5a17d7b7fc798ec193bc2f67c833f2568867ea1da102bb7218b79ceac265bb2686fb7870ed77a63d866eda40402fb30c6762a0f5490ee8df1e3d974454566569aed6e3b0efe6465b8c676a9fb821a1c887665e6c2014b9bd1e97ab)
(br 123
(pk 0 0 0x0)
(br 173
(br 165
(pk 8 30 0x3d87dc4a463eaae457279cfeb5b636b819122e462ea78c2ba63db1f58f76f984144a2e76c013a8df0fd82f5b9764758a0faff4f58ebb35e129cb03fac5cb641b4d3f197d1e05333d6de7acf6fd2ce7c3cd282ddf569be31e5b58a479ac9ce7dba97d5a2bcb7ac5c8a5b63348ea61e3e5bdab4de396adb6a9a46efb055efd0fda5a7368f957991e5b81fac76f337b64529b40fe72f3e053b9b6d90f8f6ea72c59d97123ea3cdf07e1b5d6c6d9dd29410fa2bb05a4163b8edb391367561be3eb487c726f3ab8ee296c87e071d57c3b9721be0a3f47d1733fb645762e7bbbe5f31c167e9cb5a11645721167f43f129ddab15e0569a7a772aeefedb3ea9b8bf5)
(br 125
(pk 7 21 0x6c9cb3138aa2763ebf4f3d91d616983a5da2e2b6e5b81c84397da58cef7f6e5ab47283b9c3e0ba3c0abb7ac7bb76c80f521c51d43c12a4f6e733e93e79463330cc6fbb0ee2af66470802c46fdb0059141fec03e9897bdadd85a62a83aefcc9621218287636ca8ec75fa2bbea7da0f529f9345cb640a4247d4e8a51b2de42a9836467b7caec63fb513187)
(br 120
(pk 7 24 0x28f9a3c72d3094258eb1e10d3b5be63ef9d40eb1de4a92e4a9638979cd677ce5b21ade338cede1ba431d1330eca90eb7b673e4d0e6ec31e1259d472dc82ebc71385a494667b868fad915c1726aec0e7e875f52182d9f15cea3e82e4d4218d52db25b7c38865f3dfd87e57f28514a63c2b72f8e5914394647e3)
(pk 9 29 0x31b4dce016126b6d235bb3eaf478aaec1718ccdeb7ebea423c67bb0cbb1d1a2a3c66f1b44a22f98c6fd80bf9db2de3c2be0ea94b1548ccc3b0973a53f4a41f623c6a9578d31a8b0e1d792199c03831a97572c074a72fd657a11dcaf54ed84b78d2be5df3310e1478774636d295fcb590fb0b1dcfb0a7a92a564668f5b8975e4eb0ed91702ff2c631af81dc0426dba9216f713b93570fbdc6d4ec3017805796335afe54ec86b9c75bb05c57dfd84c6bc9adce590df35ad6d532af59cb358add82e9437af2bfb9db276071faefdfcc66f7ada5305dc0c4bce291f579420dfdb72de6631ab9ebbcfc85445519d8a5b6c475804854454de58c5c6136992fecbe3a72cd93a87c2beb1d5682ee28aee38912e06860b96f78de26216f80b22f7453add3a4213004759f788cea9af0df67fd65e749b2de2a6bcb92b12cce8b872ebf6552f1b4c2b0122e69cf95e5c8566b67f046743bb0efecd95f0e706baaa52f3595d7b726f690e9177d9958663b70ef600ef30f9e3799e7f2352af2873390f940de772b0d5fec6bea0bbf4866739))))
(pk 6 23 0x34b1c69658484ed0edb59a3c87d5824c4663910e8fd5c8caf6712c1c21d5f2bc63dff9448fd58783431f9fd8246662875f))))
(br 121
(br 173
(pk 8 29 0x1cc03dcd9de372814c71da51cb4d5a0b6c9d412adf67478a43da5e556b3fdf014e4c3e34325dac0b56c1c4ba51ca0ec49d07d1545fad378cf6c29e0f954a768fd2d4ebf8823da44ea0f42c4b9119d2ca3e515c92f8fe39d112d346f9198e31828e43b6231f18974c3f0ee1ea4399cba6d977db694befd278cf3f9984bdbb58a59f72aa60da4d78c1e4f7eaa43f8bc48ff5eb3aa71aba2f60836bc66db141cdbf9728051e1f97d0e9d07591bd7fa51b41dcea3eb9c455f2a7613aa74ee535ab8d5c1b5828bdf27e8fcab90aa6de378d5dcc732dca93584be671cb3bed998ad77c8ae72f99c14df2666b75b25e16754e815e68f43afa358e6f32a35b4c1c65c4f61a9b377e8eabef6513cdbc94fd26e731ab80fb901cec9d5dbdfa1f151be62a20b0dfd36e41f0554a1de6773bff)
(pk 8 38 0x13dfe47d161b727abd6fd26c5ee7210fc55a6919cc7612bda8d4c9b54c8f4fff28b3e93aaa427e1393f61ca26bc5c23cf6a99359ba464f2cd9e88e552875fd74beb9d86dce98113fee22f4f623ad9af4a2e19d3c2cff1af081ca24f6da469e9297d1c8b574965f01c846762f93998d7f479afb42b647c08784af603a3cbe91a1da645312b289a6394f478ae7b66ea93bc6b47a54090e8afb99c6b34a7829dae731d45360f03f3e6d971d29e54f0425f3690098b0cf34f4f4030163d36ab94fe15e5cd2d66d8aec3358073ed37cc5e54fd66d852e63f288ae7673a1ff3373581c7b34a7e2ede0960467425f12d1ff19dec3ee99024aa2e676a59da0719d8ccc4d908cd1e4d4f08cff39e8bee8f45e1ca2f33151dc572143))
(br 166
(br 158
(pk 9 29 0x9b07ecc2a968717943cb9298dc48e5e28f113d40287dde2b98efd1dc7d3ab0ee99487029d5779cfd0152e7e3e5a64b9b2b23c3ff639c47ee23c965ddf17c0ad3d2de18ef664d31f58b998fbd6a6c54e875d617b4f4f55fddf1de3e1fcb8c60a4b9dc3ea517dbdfa4bfac66e70b022e79b0eec7da1dcd3712bfba8fa8f0287ddf198cb9deb1a0f83e95a24b02a7fab040e2f2e2e4892690375b1686b5b566adde4a3b87ef19bdfaf58cdcec4ce1f46f7d8cdde0ff415c4971117ef21f67a40dab1dc4fc97f5bbc777b8c52e72a3ab1c113a8fa1f19fea7f3b63c9b07df66f69a7f31dceef19e90777ccb87db69fdf575b17ca814ea64971dcae0f62d974387ed302bc6753e97df66f1c92f8f7ddac6fa6f15b4fe7b8e47b8ee661f3bd5a62ed4db9cc74a7ac8925ceeb898ee71bfe3f5d53fbe4963a9f5841b57f5d75b5c5f50fa174f)
(br 152
(pk 9 25 0x1661103bda6d0737a1d1ea98e59f2687e5f257b26e1cf54fc7aaa6e6513c8d63e5132259cbb4392503e9029d9c4a59c3bec790fcea0a1cd5360becdef18150ef6195ed7dee15fb8cc01c4af7a4ce3b80a679c0395e94f73bc39257dca97f961cc8f7b5176e919a7f1f58b8c87c7933937a6757dfbe62e35bdb139d2e0bb96d2d90fbf4ef0ebbe33569a6bc257335875fa77bbec7560168a3c7b735dbb4c4ce876acd2de3b92e626f1f979fb9ce66082fe587fece5bedab22472e25df695dbf4790fa7f6c9a5deb201c3ed29402edd89f6e669afabd0e0e62b0a75b957daf220b4dec32b0dedf6756ed1e871996e87f1d134ca32f3ed9f48d2e64aaf511bebb6f2bcfdbb050170433988df4f59f5b965b04aa3c66773c6b778abd1e87199bda63f32156931dda4bb160aa6fb92b5ff8267daf9bda69f912fa8faed5fc96ba0885ce6634f)
(br 137
(pk 9 34 0x3b1587e11a5c72d5b9c6b8905cb2e5bf4ef1729713f951d808d2ddee613026342d1ea98976b59b0dce6f43a3c4b37a88e5da2a652c8ed8376bc1dee6779f1ce556b667eefcbea569afc41ec23358aef73aa3d28d7e32f23bc97ed7c590cb3b67630e6761faf27db3ffafe0d0adec5e4dfe58f78231e2e15e747bb5457f37a7f360ada64bc8b6de32fa1b643c6af675fdecc743935760389eff80ebb1dcf52cb25fe4ea01c2e633e4be863df8ca86757aa66382ebf9adec07d94fcb7d3d3b0f7f6de7e97f1cbf414eed1dd5e873d65db27b8ac2a967561b95e372cde3bd312e081dca9cdeb439bc0e631ca3dcb1a15057e705cc66b72ce74a1f74a6f6d93786a1d1e9feacff0d3f565b05f51f9907efb7c96ae9b7b6ad791bd89356035dbc53f1ed36764ddfc3ba24dcf44bd31dffe47990bedfda259533565477448f6f0d6b2ad92bf4c6d5acc6377afece07ee6f1894ec0fa47694437cdf369fd2fcb3eaad86ae9f6b2d97ac72e7167f582d2634f)
(br 192
(pk 0 0 0x0)
(br 123
(pk 5 10 0x750d7cb1cc62798e1bab008d8ea6d9e701c862a6b)
(br 134
(pk 6 19 0x9e5d19ead82fb168a8e639f2db239edb9d2e9419e9bf8c6d6313231394abd8637b1be4f750fa47e99b31731734b996db56336086a6c796c9ad711dda4efa5738ea57ff)
(br 191
(pk 7 26 0xd592e39431faea43b3d78df153b8770392e59d900e955bfebf86adbe9dc754feb05deae2b7df3be4ac16c838964efead2cbf9295cbc8f9f57ac7e255fddf0fbd644b96d91a21928293cfa972643bf69fba4fd08d3663)
(br 182
(pk 6 13 0x71ca5cee5900e94edafc62aba6732bebfa0e9ac7efd0fcca5df577d75daad2e4790f857969b)
(pk 9 33 0xb2bfa51074a3386b2ac43363b890cf0756c356bdc63c383ba1ec87e15bc8ce0a396bf9ecdebb02a5d5e394a25e5712c5db244bd6875697c57d24b877bf8d17f1aea3a8c405a5396eabfa7af69705c9a25f18e4ee4b92b65eb2ba3c5c8687e051f5a7be4f3201c948640d663e3c90e119cb9b18ed5a6d56df56cbd659aff5955db176dadf379171ccaddf31c1b4ea1a7a8e43e8f8b978c760f85c9eeea3575a674da5f06d579f4fb2f8d1d46b93916e55b6504defb512fabcae3a9bfad8b2c6abd6fb651ae4897cac9a63e6b4f7595db6d8b8b915c5645c72d4e6f05bbf2fcb25fea1a6c4fa5f31cea396b0dfd90b915cd69462d31283e9597f9438d5e4452d93b2bed5c7d9dfd4395967adea639a662337cabd1f4473316f0cd84defb47a2e7712e0873e5b4c6605378ed827a8fc513e8bbe5aca799164de63b8915cf56c93c394a6b4dbb74ff876fb6c82d0ed33798adcea1f072caffdd4b2dd6c3affac8d64179fff61affdea69fd4172ec77ab12e7d0ecac7b45d1ef1877f6770a9d47e3287e0a0aff8f567d27f8b94bb482e6b1f02cc52e638ccded219b2a7990469bfd)))))))))
(br 111
(br 191
(pk 9 34 0x144b22b9ec569d66e4a3da183bcda5b954ea7e56e2c8cab8ebf1816024daf1c09e35f0aca42b17923a25bbc65fc23c76ebc8ee14c8d8517882418773e02e469a7cac84095bc60a60f0ac2c86ce36e15ed8ee78c049e8f9e2cbbf4fff1a2f0783e860e2012a154b3e17a7ab7d4676155f7b27a5bdbe3f19cf1a197c5f48c3f148749a0b5d92322f5e5be8ee4d308fedd44b23bff97990ead9251e178d5c0e64fd488657c792c87e8bc1e722462af18acc93c033397d466601c590107d7c5639fb1eceb661286502cf995be97cea8beddbc2a6f1487ebf90c579b1147677c6f77c3ebc979378711232b150fe7ffc6f81ef6244cdeae19ffc86a25f6533afc6644fb33c6153251cefd803a4637d9b99199bdcb1e5e3517dc6a6dcc8bd8c3fd4567ec3b105913fddf2aa215fb0abda5e15a30aa47761cd65460b1da89bfe4c82bfe5707cf2fb98d0e5dc0894af5621bec7dc5e5d99be4e6cf8ec54330b13cad6608dbfe204236b0ea41fef886facbafe7b6ac9407438ae1a5a1566e2ca7ae20b9ab811dd0e15e2f7e902e2acdf62d1c9d5292cc61b53)
(br 183
(pk 4 13 0xbc93d450e3b54c6f869ccf6b3319da3f25)
(br 181
(pk 8 22 0x1653c1772ddf66e4a6b0f90d45c53186fffb7d7f45698a8a2510bff6a7319bcb24bb580e78d5327ae9bc863b1c8d5da9cc68a3325fd87754b9663378d0cc154a871db65e300e73a64f2441a52c8bbea933a2f3227a0466d4e87205289e1c4d63981d2f4f5df1028ade39318cde419473918867694433919d348a94764f77dcb1dfe57687327787d797dd52ff358c702a9a2f2a71fab)
(br 186
(pk 8 23 0x1ada7ab37c5e123457dcbed931b5aa7027f99b3718c3c058ad911db1bad8592a218eea41b47d40b99ed1ef751117be053972d93eeed0fab1a7231474c660100f6e4b2a1533b9b220e5ce0e5100bf7ecbf2e75b0ed0fab357b28f6b123973abeabb6450e97a68f7a98d717832ea48be33ad85b0804a9d3199ebd5952f86ffd43ac5646bb810e42beb229bcbe7d1cd52fa8e7ec733b3ea41fefc678c73cb36c036aea60fa19df8bc97172731cc723bf587d3322ff719b66fa7f3563b03bea0fa19bc15018ce56434da39918760e5cc163361b6d8517b3fd9dc03aa6736db5856f1a1d6e7b8fff0cc160ec8ca0a3cbe4d712bb6cb2248edf15a1c5499badcb8f5b8a54eacdd526a7635d9ed1e3ea29ffe372c1d6f07e2f54c699)
(pk 8 25 0x3effd0e91b4cc6438764ffcb4317244bd6ea6bff3fe741fab60a99ac8f68a3d90d8cf5d48166fcdc5e48afb0876facffbad8ce174b9d6e8cc6653e829e150fbec87d31dc76a935b37319c997dcff396d9358faab664f57d5c55fc3ba5cb23e191d1ac3c5f48c573725dbcc6fbc0add8b9ac7d1da1d1ecdffda6eb60b006cc790cc1c3266fa83cde1d318fd5317c863d7c6faa3d3a0f75b22acc5a3331aff178fb3b0013b4335a88918aa290f467a3e92c2a3e22d490f9f32ba5dbda3d5315a2f40eacef)))))
(br 106
(br 181
(pk 8 25 0x18f82919343f610fa6c11bcd3ce639c169b046f34f43bbe77b0af928eecf8aabc5f3cc55d5a201614387ea939b182202d77efee2b530a9f2a9114b3ed45cbbf8ffa3a4c25f69165458cc2e61fb78437d8e43e1f9466c11a7afe4afd3bcffa93ed7f21929defd591dfea7acc6289cf564b154310ca5e6318d11579618af7c7d54990eb7ea8b374354b09cbe33fe8d7f13e461047e21fdcef6914b3eaf05)
(br 187
(pk 7 25 0xf0f7447375673be5f5fee26f212f576e5e7ad9956bfd0fedfff66fbea01adcc98c6583cfba5e7b514f19cf64537ae2635f4960fc86070ea6414ff0c8ae777d83c797dc5a94efe73ec790798caf3b9dfa4f6c379aede31577c6f01b4d6e4b1fff745230ee0a41cce659954ca21ead9fc03984220e21d54dfb455e39714efa313ee84f07f3dfc119fed69b)
(br 82
(pk 5 21 0xc23de6dd5518eee58ae4bce738d43b72ba7dfcc44a3ab01cef7e8e664d605)
(br 191
(pk 8 25 0x147beff54814ffd228b78a3fff61fbee10e885abe73799d5ff111161c753784666e08d44cef570538df2287ec67ddfe3e7fe93c746d5a79fe573ec86778eed5a8dfe341a431eefefa9cc0e378c2de14d7e7c9efb1d57c2a9deaef58179d4073968615c3822754a0e2d5816de3980ce5f7da49ef6ce3be32a1bec0395dec3f6927e1837dff3b986618881c43eb61a21b793d7d337250dbf984c32f398bec3aecbe0f6ad53278f8e76e1eaef756a1afe39690d7eb3727abc3f4b3ea1f5fc2ba577c1e4312f7bd91d53d6f443bb96039e3cddfa78c3d9f77ce5a792fcc66e4dd5ea201fc6cf9e37b69055199)
(pk 8 28 0x35745fe694b02ad63573fd216b38cfb2e268baa42f389bf888a3a674e603fcc96be5e5fe2b439ee1f39a76a40a1d3ddcb1c8ac022afb01f797b0f97dfac60df7bf58631dd2af1d764d9a987b829ed0c6adedcc2b8960bdf15e0180e1fa3fe7f9fef6610537bbe4febd530450c0575c31ede343be5ab5db965f7989b8ae05378f551636caa6af1a34b1bd6513aa18177f159e7f621814d96a98abfdcc455fcf70591766e6f1eeeaf6ce6435e12f3450e9d0287c1f7431eadf7f707721b4c3e63028a23ddbda752071eefd750ad2cc9eb5f0f76cb281579395d2a6fe0be836a18aef31f4c83d7553df03eb537f5)))))
(pk 8 27 0x2192e4f1df179fa9ee2b3725f1a5cf1f2c17ff44057f82da70e23ffdb683b0cce655d02add359f3febc8f279922fa98d7ca07ffc86e598ddf61afe7b86aa665192a1bebcfef480a1191e4f2569bd5dca7372e6c312c345ff6e751fb9fed2397291743ae8164622bef0855df55df34d89efb029feef5d35c5e45fca7fb9bd672d02d2e7af0e6358c8f7dabc2336d030e431144a0b2334e98cb7917b4d23152590c34c645e0a78d3d53193fdcda412d4dcc2333)))))))
(br 175
(br 145
(br 186
(pk 7 30 0xdf6ac08ccb3ba1751c8df7fea472e2b5ca0cfe57b54afdb1aac81fdab087e58c6aebfd65dd8a64afba3c8ff332e73b5b4e13bcd8b8edff530cbe5daa979877ff161927441ccaa9ad167537deb72d747925b4ea998d1408dabfb856be69dfe0ade698f03d0de315)
(br 183
(pk 2 2 0x7652c7f)
(br 106
(br 134
(pk 2 1 0x7fa1)
(br 165
(pk 6 19 0x108c5cf39ad9f5bd53eb39bccd7359be85b14238cd8a459fcef8523ef3a850a01b143ed31f8a976867993877a173b5d5e43050ad7d123d57cbc6a3)
(pk 9 33 0x8b318d3f398c727dd1dad8bb9684f5549f731ba8c68a5942b48488fcd51f9dab6b34a656630a9c3f75fb9a72ec3e92389a70fdbe917e672917f7f90a9c87aa15dfc3afdd0e3e97c16bf9aa290efb87e0b39a464d16804beeab0d7f55ce77dd714bc16bf8bfeaee84637b9da57f5df583d4fc48b2b0c020b16baad2bfd11ced5e6c176ac500dd8bbd5ac86b6a3e3cd224ef1a7854aad796467cd5550e1d2158ac6e73b7d6646f1903f3242e06bfaeaa9db6e37d4bcc9ee9cd745458d5a131b96d6850ff7ce733e16e11a11dda7e7fb98c72ef9afd6c4e21473aaa5e65922b4bbc4fe52541cf3875fbbe455e1cfb95afea29e62ef52ebd6bfb9d8cb272fbe31eb8d4776fa69c9c433f8847c550c054fc51cb4bbe0156b18ee00d78abc61dd0aa9a74e37b521dac86065bee323bb79c59190c4ed2efafbce77994e886f047ce2a0169b0d2f51798b4644376213590c146f4548c2b35194f13b4d8abaeaaff3a014c8de11b890fbe5a676be53cb150c55e3514b07916575d49e27c7ef97ddbcd29e909cc8df527de887d7f3bc3cd58d5bb51d3d0aefa2c119de1fa3)))
(br 86
(pk 0 0 0x0)
(br 181
(pk 6 18 0xe2e9d547709d8c63ef885ad2e5db5728d6e8e5f73eebe77bfc2108cb7e71dedf48e6b10b192da70d6ed3ec52ec77433e5ff536f)
(br 201
(pk 1 0 0xaf)
(br 99
(pk 5 17 0xb2bc9cca1f009cc866a9f9cc564520da56f6289de6357d597c6f0569a3d4575e3)
(pk 9 31 0x1e68745b64574ba162e1e5cb2e748d0a7d66e1f53c756a5deb9bebcc6366e91bcdca0aa9b15c50c9cb15eebafeb35a1472279e487971ad085d751fb183f9e9ae87052bc0be6aa01e216b328eaeb0ddf698e4d49f62b5de655d39ce67c6b42af6be9dc577de63275bd6e62aafa3c7a90b9da727815e60f39fdc32059dc14eba590ca283d16d3fc84211b4ee2a46f32f9763ea604672eddca4202f569cc652f1d5ea5f69d1ee754f4b7858b5e472aa3c0ad25f6f009cdf2f1bcc1e4551bbc739087ee593c6f6a0993b4ec52f8875d46d2278d7e77c993bf0afb8de793bcfbcb90f1e579389fa707bc65da134eb1756aa7cd4e88238e5c493ef5700b6cc64f6f739a77df565f39b3e13853b040ad3629763de3433563e02db6fbb5cef439a84f9c1195e16d3513d6c525caa5dbef5e3c8b16ed0b4c7402732ec3a736db4c9c73a10510fc93fe52ec9db164658a71232856b85b3707ed98b317e5be48aea09cfbd7d8acdce7e61565d233bd1658a72e5d16e7af3295ee5fdc0a737c83e89ec5420f66e3ce7dbc73dda1a3de2011b963285219d6c535416c148dbc54e275f78d53ff))))))))
(br 153
(br 123
(pk 9 27 0x1b277629ef9613a1df79be9d65eb3d7eae139e536a7ae527796152b1358e76438fc3b3dd78cc9d6fbd4b97ac61db96278b1f7ae55a333731bd6554b8b4d4667b5ba1dda0739c3c356777f2fff66a33379ecc6bd73a7802f63adc1c44e5ff9c63110af1718da9cb0dab8abcef1ed64e74a3968bae077cb7ab814f7fe37df6293a98cae7dd18565788a0b0ecf986e615dbc4f7a72c4b533ab37029cda74bbb4ed4f31c597a545fdcccc5fd3c3d7c399ab59bd5498d2eed27fc81ffd9355ed58ac4f4f5536196e3f2589ce5b7b046aea9d14becd58d4657bb56229d39d3d8db2761dfce2b675874fc1db1bd5c96c7f7887eaf2a17f6363823cb357b12f0b74eb55be1fbbc579df645e9c7d6bb9615273a9d9ab7b39d3ec51bcccfb1be2bf258a0d6c56acec4fce419d466733dabc14ba197ed75ccfbe513906754e8cbfe3ed960e1e8cb439bccfa7704655f199170293a330749c547e0febcba052f9584d5d6572dfee24f6fb0e917609bc963b15fc9aee5a7dea1)
(br 119
(pk 8 26 0x840aaa995caf6f94e9fee6fb356b9f7daf148c7b6f20eb712d083c9ce7a33278c9b749d22b9455fe0109d2bbed584af57b26a4716378e707355d92ddf2eeec787b8552c3a2b6e5712a3357b37bb4d7271e47213ff935233c7744fe702af83916e7be9735797ceaefa15c59b8f9737127bb538c895bdeb715a75fc16efb9c8ac635214f549e3553b68dff53174e63a058c2f32f63dff8e6de12ded7c37a12fabde315d527bd278d232feb92f39abdf6c18f029ae1e8fef42fb1cf62298ee7ff5193e7f952593ae24ac5f5047b758de5713f7f7f8e4575ebd6972793ebaa94f4c6dee5051ce5e16fbdce89d6ea99dda49a18d7c9e653a815aff637eac7b7fb52747e918f7761ed2f06c5)
(br 82
(pk 0 0 0x0)
(br 107
(br 166
(pk 8 26 0x7f81516e71e4649f1fa7ad5b4adcc6fb67c4fdd976736a3976eaa162d7edbd9dab7392bd0f747b09dcd3c2dfaf7392c5a3c6f80b6e07e084e14e55c9ebd7d8a5a57c5daff934852f6bd34afaddf23bbec446ae1c4ff947d4c053d9d06ece74eb9af44e4f53e4d93e5db2aa627b713d6b5e3d9820b741be52be3bc775d916f61e5dadcbe220eb0fecbbf20293dc0d6f8a46587a31decefb2be4e67031d579a6edf7ab3b)
(pk 9 26 0x3215bbd319d8d59da5367e4bd7b0793c1d802f6872bc2da6f41ff38f7d389ec71fe1fd8b1627f7ab15234a02938e6279dfcce95e029ddd12cb8b232cf84c0291abc05ef587ad5add744f53014918c6762c57baf54d529732f65865646aef467053f0fc3205b70777a45b193c9433cbe70cfc87631997375827ff318eef4bdc115c3f229640527164f6aff58c7a46338cf513f9c635e94993bcd73bc955f3f2c53cb4e970cd4d75545e98efb45b49eaff6ba5c14bae64ae5a7aaf2f454e1d5d57aa81ee593d7a16fa545c118d54e5a0ff658a9122edcbdd224465a81ee61ddd1f77a9f7b0e6ff0506d3bd9b8c92a7a11729f6ab8a5cb57f39e64e2ac8c0f5da9af80fccaddaa463cf04f35f054b97ae632d4da75780b75ddaebfdf3da1f657dbf7a7f8eb989f79bd9a87a0f2f554871f8aa163557a5c4f7639c8d538f))
(br 161
(pk 7 18 0x2f92aec56c16f771261c38ef6ba1c8b93fa4013b8b2541c42bab21c73fbff306a4595d6d8041687110be0b58a014a2591fc8a76bb1495245af3d7fe25f195f0e32854ecbe224f2bcc7ae6414eb856c770ecf897ab3897c951cffcd2d38bfaf5e6d897ab0a9d9ab639870eff0e23988aed08bbca878f)
(pk 9 32 0xfb6b87c889517c9718d8e649697fdaed081f5aedb42be9e7d847963c64f57add9ada3c3e0f712bb25a10c3fb5f02caadc9665526ae194509f321347aeceaa9398c69727b96f95db6c45e7ab21cfbbf8082a1ee23f608eacd211d75da17faa40254e0f74f318afd854c8ae8b10eace5c3a8cb2d1eb700906456a691e361a3dae7578deaef93e2e48bb95cd76856e45714bed979abc73013c6afdb322dbf5a5cc96f521db517ca9c1722ba154914d5e6ad009f676c6948713e8f72c1c444d78d24f3999416e5abcef5645c1f2abb421d5488529a7895183c8b744b30d464507bfcca595486ae65eb4393e798a5ea159792c0ff2dcc873aa7fd8fff30512f3eaf25c550f760eecdccb96a33bda74b817fe4f153808750b6bed8630b6b8179c492ff31567d5ebb7b2db7a42127fddd21c425d3d4eba464ec629067336fcc6aa92a19258770e43cbde2c3758e7f612cc9cc0432872154ddeaec5))))))
(br 137
(br 161
(pk 8 29 0x3fc757fb16509b0d76db48d17b78ac1ea313a1c736b3560703242c5cddf2ca7af935807ff57a1e0e2fee66b4397d76af4f674320327c3103dd278de43f7cd603a7582ba4fe99f3e60cade8bc56d75eb54d149f48c56f1b063c5a250ab1aa6f183a847362451687381dce7517b043ebcebd0e19010efbe73e9c3b7783d22b59bc87ba358633a8abe20c030ac0f1e014ee2b1836bad993bc8ab8a8cd35928cb48e87479be6dec4239c8e0710b5aa49f79be4a946f376cd946be3fdec9ea977cea4fbcc9adb6ad465617dcd1435dd4d939822b6de518ad9ee11daf4c4f7f1edff17fdc4f994161d00b6d864577c9a75876f181dfe9d48c4ebb478b50e3f)
(br 201
(pk 3 5 0x51e722aebee7de2f)
(br 91
(pk 7 23 0x15b56593db9c23c7af685521e218f93422b18a90c3fa23de907a5a60938b3e669c8b4a038d684c7fbb4cd43ab4e4722a14897143db28b4baa62f6b8869e1ed08a87e918d62a5fe777cef1dadcfaf59f7ed)
(br 157
(pk 5 13 0x396ed41c8b77c8ff73da7f37d3ab4e039c57be71db4d074fe6faf33abbe64864f)
(br 169
(pk 8 29 0x3d86b314fcee883b78dd6d7694c8f5316daa6af45ee593e8b839b66f27e6c6b453964bdf26cf78277d347b198f07ab222cca2f72c9a391efce39c7965df4fd6e5f9d13be601a6cf732a1cc403c5be52b56cfb7bc455b64d0f97cb23b2739cb418dacecbea91adcc8e459539353696537f718b968f117f742a3de33df99148e594f4ea03ff82b6b7d9dec142bd5c14ecf91d528b22897fc54e7038a4136de4e945a5f3abc62aef91464c7238a4f7179f434eb2317b7dc1f5fe73bc57479d5d0c9d21a79162b5ad5e5f15af6ea472b66d8c8b3e8476b45c5e37bbc7bd245ed5e9c7b45f2c6db1358f805bd9f53c327b72d64fb37876f62bb6cc76a72c9ea75738aff9cb3da1a1)
(pk 9 22 0xf59f59b9a531f54de30072e5f18eba7a8f238943b3ada2d2fad3f238b1fda9da536bbc6070af032a70a7525c94761f22d64975ba387d6f18c7936ea1f52e6da5479dd08548b1512acb11dd5e1bc0f2e9b4291cea8a254b8c4efdf01f6dd4553137e76c98e9fd0a39c589181d76f1b5df2a9965a6959bb11ac7bbe47799d674f30ea8aedcec01b79ce65fb10fcfdc162f990de8688fbf3f7c0b6a3790b56016d8aca2fbe066a457b07d0cf3419e73a379449e3c422dcecfa4a1dc7dda1fbec9ea28e67b8f23c4f79cfab2c4ed0deed42d954bcc9a593b10aa6f91597d44028f67d16db78c9a91b118ce9143f77dd796257dc647aa17db9c770fd5e18fdfe4d5b6dbc6f8f12ec4bb211f21a3cdef6694c9ffee8e22dbfcc6f427d7abb8191c9aa28f1931c1b45c9124577dc525caea921baa162f))))))
(br 161
(br 115
(br 117
(pk 6 16 0x106dc955ae1d77d2c2e3d23282dbc0148bc5ab7c9cc245e2cfb5dffe3098a56f8b43a5f623798ce82b22f0114a745c6f92157ddbb)
(pk 9 28 0x3ef4639ff81562bc67dccbe7fe27c0546bac367c15017995754d9f1d096749ee5f29a73d09f51ce9960ae9cdf4977276d2304ed775c039ad365567c7df99da7bf2609a69fdb12877835e39998662d4b08b3ade128ad994ef567fb1275f72393e0efecadb48f1fda7a37d7583e1cd3f7d360121c4ebcf4ff6d294fb3e8cc4ad327ca855f6159e9e7e3ff12805f696be25a6c5af18eae549f24466efbfe2f158fff5aed6ae7abec0a30f653be6d29a2f4292c9e2554b19cb1df818970e1f4598525aad93cc73d5fc6360b4a63b906b697be7f8d298a8adf98df47529ff3d3cfec3b9f4ab64b0ea312c293d5425d972c9e7db4a6c6cf93df5bc68bf5c02d552aedf2476b9ccde8bdfe6630bcb2ad2383a0714a473ed65a5319d4b9c638502b9576cf915fef1977ae07322513e0718773b56ad1afbe3296f59ceef8767a4f0ab64fba240a2967d761e67a9b1afc6af58af593f4e258afd29b1df4e35b19be922f593e2f34eb894cc629eac51d97daffe0e77f73beeff3ba6cb2d26f43b5c73fac3b9bd8dfe0ef7f69c574a76130283bf217376239f40e1cffdd6dce0b66b63377c9e87694f4de39a51bedb69daefbe5a1))
(br 123
(pk 9 26 0x1d61f98d5379adfdc89c9f02b9dd69aa6637393a9f58a5525317fb56056189fec966f590abf9a7a2acfb8a715cc3aa7c47656195536cf814966f2e93ac8d679cdd4c73633effc63e99d8eb25b570e0fc1582a6d78d68bc3f6db0c4e2a3184ed5b0cef2b63bb943b4a4f0a554a327c8ae79d6d8c60a79b7875051fac9ab6dd78768b8139dac9bdb7361dff8aa0587c11b68bc0ae5c38a5cecf934ef1d514438ad9598b3e755500a563b72f94876f7f975ce6f24497e631c9c28fcc9f3b6daefd8deb210ec6d33cee93e276b28da9b3167d5e6509dbd86e607bf62722e557c69dcd5ed58a9350634cafba3e8fd17bd637c779dc3bc17222a76949d56f0ec3cd39de055d1de571f4b23d6b9a6634a23b28633b1dcb24ae71f40e73964d61d02b0cde3e906afd59c4f2c03817fc3b4f323f212c07633bc4a7d238ef9de35d5b079dccae74da4ac6dd3877f593c1feb90f5321ebcd3cd84fcb1dee591773bbed7ff73420a934d33192a113b897f9bc0e4b02a2f54d3d60bbe77abcbe76baa4fbe44e4b5d27bfd3d029bd17b066c572a8e77f33)
(br 119
(pk 7 18 0x19139bc91c7b987e9e93da6188e9ae3f1cf940a12c8c9b1ebb0392255194f97547ff86f733d5df0fd3d3bd742aaa7cd7a3da49f3b9ff82156b89c4b628f1481c2a9a77b997d629f3535d9ea55fb0b2be89c793dcbe3b801ffd653d7125a02f258aa3d518e61e2abd49bba2fa7f8cf1bfe2f)
(br 107
(pk 8 28 0xd61d856e6008e6557c8eb9d5f2f3ec3f32cf5f7c659b321cf3e1bf5ffe18d3b072b9072bdcd0607e057c99e53fc4a2b756b8fad36da6ce658bf641a7e451d7f8575e1f9900794797584fa70af14eac9eea41b4db6f34ee080a4557af8b3a40ef5641b6da67359ba4bc8a37cbe8566ed5a747773bbe4a31b56aa779accf81c1fa17bec7969da61c4dc3c5e0281fcbc139f89dcc9f69254f4c4be26c070533ec5b2fb26edf69c529ebfdca7643bed17928fb7602a78e75e39fc883b0f4eac2727cbe1d5d9ac8beee983f2e8e9953d10517b3e834210abdcc56d2320d3ad59ac3a8bc414f4798cfb9c8f48c53290675741cb2c115c843f45e00c829edd2a82c4e62bb8f)
(pk 8 23 0x22e3afb15058fa02f45fa62c8b3fe4567c7d45f3a4b32d3865d592d868bc834ea69ab16674577f91443ed8b28bc8fe42a525fda65a3fdb2291d421645bf21d6ac961f8049c076aa745e8700df69b74293bfb246b68a69ed92d75178aa757c9193d1945517e9af92c835df19cee5b371977caafb548d7ae22ac9069e2fb561d0fe3c0f05676918af14ef5d77d9103d591a096bbffe7fc381e1e49bc5bf9f6875d5fe5298d066d12a1069dd68b9dde3167ef4c29065d6076300e6b3fd145969c56453fea69b6f9fe77d8c632ad713af83a41d0e8a2543a5bbe1f50aeb4dff365d15b4e4b4e9350ed78f73)))))
(br 146
(pk 8 22 0x2a736964a2fb6db5ff1dec71ce55a3ab1a87616861ffced40bc6ad0dcf74d59565e2b3966443bf99bb5cf572d0a433bd5259153aeb4f360ef5600dcdae8bc3f4f49edb0ef2304f398b517b1d368aff67b3bfab6a77c2c562cdfcfb155d57d3621d7f42ba99620ecd6be4745ec715c31ceeea2c0bf62fc3a7abfadd455e10cd6d73b7f8ac3bd37d9461c4363ab3ec7e9bfb88e17f4dedce4d76ae87e246866aed5493caffb97fd74592f178bb17b964f3bcfa76ff917b4fcf44e593dfee72a9eb7645a6d8886e6661548b3b31fb48ce6ef9feb23dcf46b979ffb907355b638aebe86059651c62569b57add7f1f)
(pk 8 41 0x1f6c59f5ba8aca7ad5df1be2b7150afbbadab48a9e6b72afe436ad2eaf1f7f719ed01f7ef757f4b8ad3f058c87d3d1c47cdc2a91552737ddab947d579edc4b5382d9bafe6631578aecdcf643d716474857a8a8aa0713e2cd701c5481d7576597b4babc873cb1fcba6654f28c5523a01ca9a75f0faf322b943e9db58c4aa3e35f6f38c486e73d91e2f1ce3335bb43e5df30ce5c02870eabd2355159ea2b8ee2af5a159ba2f45d4cef25d1ffe2ed1699a63b48d8bef361a9e5527abd60a932c536b57d98e3b1ab8c5eaf9510eabd530d40e2c58babdd52f153bdbb46b746a332d0cf38d51c7545174cd2f071430d4683f6c7238ac8a0e297a3ddf3cb943b7ca1d6ee518ed7ee192a7f7d31d4ae1eaea4dd58643d54ef4db5dffcb))))))
(br 123
(br 187
(br 161
(pk 8 27 0x195f61327aa6e54bda6e66757f6a053a7ce128dffe627a7cd5a589c7ceba14771398cd64f4dabddfba5d5f3786303a6c3c39dd51988a8755e3f2e81e4e6f598063bb9df6a3050ed038aaa6635984d85df0fc3a5f579559536ff61b6c0b8260936965f69989fe9b7398ea977c550f11ddf6366e5432cc4cb842ae76ff6992c1e4f30c232a8c6555335fdbd89eaf2a8e6fbff33)
(br 162
(pk 0 0 0x0)
(br 112
(pk 5 22 0xa37f9ac030464d4db0c96a26f39a5db6b310d8d849411f31adff5e1dc466233)
(br 182
(pk 5 24 0x555fdce875677d2aa49f138143f79aa66f0fbb53688c6681315169a14864f)
(br 137
(pk 8 34 0x26c3516a14fbda9f92cceba34e8a73aaaad5c96673dcc5eb4d9034f6a2fa4e6f2e879d9a7fb04fff3b3a99d752fe634eaf3d5eb23b941e9b3b7b3fdccef0f8fd5f52e9fc96ba671dcead39ded5abd08a88a738166e194de6767b3122ffa7e2a7a88605743bd589eff72dcdac27ff909ebae0d53c8eed5987d3b46c8a7ed5b043a6b1ddb6429722a05fe35af4307f7f1acff4f37d05d16d71525b8a9766e6769ceabf9de81429090c73ce3b7ec1733aeafed39d5df4bb373b5bdab08c01a5)
(pk 8 37 0x1cedb4bafed69ebab328cf6dcf75526b4d9b82e9739a7aa6137eb8a7b0fbfc1557c47fd0eccac3a99ec269e1faa52e05fb3b4bb53d59da433bd9ba15b972fd6db0e8d7e6b3154ccf55fe8d362aaf252104602b56f313dab56a5e7f806f32d1966762e471cb431ecb6aad15ff6a74fc8e77d198927d8635a221e6e8b3b09e76aa27ed89eff35dc84fe74e90d8b9eac36e4ced5a5e4fb787caf4a19cd95f6635c23784639c8a3cffaa6434d9ac3ed593f5c4728ffdb966e1f5bacc94aa9b6b8237b2234b0cc86c413e75825f14bcc8e2a1535ff0a58b8a54e2dce76056baccde4b4bfd90a446d74ba15bcce750f92cc5f6d3b371f876fb1f41769dfae5a5cf686c506f3b5d6500cf69b516e4955eb331211519bed530ee8c3c3b27))))))
(br 191
(br 153
(pk 8 43 0x1bf7a03547754ec57311a2c8bfbed3ef964463f4e8ad66c2bd17cd39db643e857f4f5484277ab17ced422aaf02b08aebf9dea9273ed16f58b5750e421f9549a2aaf971dffe1cb42fb1691deb4f69dfa209d84c3aaf02bbea972a2c8a2a396fa9d93ffc8bb0b6c3f4b92e6e317c77fe4469efb6f4bc7fb7b22fd8710a58bf7bda02dd15d7f01dbbfb50877fee59eaad4bc8b8ae975d09b6d3a2b59afe87096aec50ffb143f60abdab4eaf5bccc3b5efc92e1165a290fb4fda8a6ef876d4fbff6db08b7656f7ca7b569d3d4575fc44e598c0e7fbb73725)
(br 120
(pk 7 34 0xd6ad05dda63bf516cfabdad9f258b4e65e9d8256e0b9ec5701dae37cc3fb5e509da0366e9706feba54097b0a3590b0d8cff8bc1db5a783a37ac55f21553b594810f3519815d0bb6f4fd1fb374ba14bd636b93c833a9156e5ec083d7945994d4673610d8b44ff43)
(br 145
(pk 9 36 0xbe2b69daa89945a5f61bea753b2685b757f13dd3eac3bf598286ef9de1d8fa7e37c384c3b42b36133874555e0fb2f77c86d393d165f16e3e61791c49e6f1965961f8fa03e84de396b9d5ecb79a74edacf76a4713c86d387c571bd5bcb16886ca2a1f8de84acce217153e769ad446ae0b91733b4e4f219ae3fc216dd09b83e87567f9bc7d3aba0b174fc9f69c5660a790c8e1235d99ab1ad3e1c3b8507c86f6cdec53fc12245ab3b732bdae42941be15c38873b5f4f616d84c3a1db9876f658a868b34e3f1dcef15252147c5757b18218df27cecbe22dd6bcf6631d4c7ab26b5b08a8ed9eb7d2ea133b4eaa1d9accf9ad2e1de9d160bbb426db0fd3cb15d4756339acd0e819b0ec2b45bd5c9a39d5fc8609bc9f3b7ebc47d0f84db64d33bcd3cbe9b5fe42b34d928eeaf150f)
(pk 8 25 0x1ec778ed16ed7db8aa939b961540a522f72daffd0acdcffd70ec85545f28d4cc47dff90a6cffea856d67621f940afe9e13cece45f3b7ce5c25e2c85ae5537dff7cae9cc72bfd781acac0b6d2ebae6fb0389ec60787d36f61bfab4bc0772c56cc64a7f876c6f75c5080f9d7be573dd74666f7d98d53db4290e6bbf9fe0f3da789e21ff090aebff981f527f9ccc74bc7bfdaa57f5c55eba333789f087b9ddfec2fa825b6af799ff17aa48bda3598d362b45e27198250ea91affe06f4730b7ed7adb1ca7426ef8aabcd4de97313fe1c7e7d9fe767fa143))))
(pk 8 31 0x21734f196eabf44257229fb160fc5ef310b54544303fe1507ed9da7687f7c7221987db46220fae5ffb5aeafe0780e5f4c76c8ffe5b9916d6395fd2984951cc60958a050f62584a1269cc85e2b602f69cb750fb6de60174f155f5712e9de65ed7eb1c48c28f5bf80e3a8781f523dc08fd093d58b91552cdcf38527885e603f6813b7fe72c457ac56bef91d87dda039368ef407ebc83c8a22a90ed464af0bc429ffeea8ae4c64762e0558abfbdc518b439bef6b8a778ad9adcb54bea734080e088fce5e2ef32052ffa140a4f5d5fc12b14c66390e5c28ff934c614ef3d55a393dc55cb25da7435d01c95ae0f139bdf2632125bbe4f33076d60979a0623)))
(br 119
(br 187
(br 161
(pk 8 31 0x3d92357a5875764fe0baeed37d478fafd19f962a0abc64fa93278c0a4fd30fb362a815d4c1cdc5f3edee144fe513fe4a96977952e6422580af199238f7a6bb5d48cc44e8f0ee377c8f7f6736c9530aed216ba50e6f5742b37717487e138e9ecce9b37d1ed547d6998e4ac13c6398e93ea31ec6e3c87ef948c4ecddda752a78f64c40e7c8cb67563169a15364f6c92b9b5c072d58ae76080769938c73ed59a7760548c735f1a6e7a475af3ee74de1f5ec7b4dcf437d7b67122fbf91cc4a0717d9cc982fb8f1364e3f0141fb397cf658a45dcd8262fb0c9cca8c50b2237ff)
(pk 9 36 0x7d98bd8a1bb113f4e05309c9cc05815e4f672f8aaf151d73712f756aefa9d7ab2ecd8fa39bd491d491c91c5843b1615532cf9c218a9dd5796afb44577b510aed6da46769531e89b6de67d5448d9d3c67017d8dcc8c5484defb5e5b6c45e6bc0648c14e6289ad8afb39a462afd312ab375f215fa972c5e58044fbb0f2be0f66e72d0c0a431e58a3ba2c39e7c3ef8d2e43622fed7258becb1fa83a7962cb90fb427e9d4df23bc8654513161b151c439a8aecbe2ac8db2f90fb3d54dda9ee28a9decdf9c1d79d3d1472dfaf590d8cfe0e69f62aecf5f2c63aaabc8576de5537cc7d18e6629191f44f6a9805f22acdf562aa3ff891a1abcd58eaf64773bb5525d9d5f616b3837626f028377b18b98861e47ff66f62962bea840f213ea3c7540a2dceed54e9c43d32c5a98e843ce27a290f5ce73a0c0a50e6a2c22db14a33d1d5edf66fd2015e8b9c95ee31f5ca39268059cd48e2cfb0caf0513acf76918df53a4d63fe8f379cdda3706da102bd97fe9fbec861eb0d6e373d4f72dd235f27588f1aaa79b6ded2f939b4c43ed6ac9def92ba854ffb1219b079925825f231b81554869769b64f573b483dda31817cbc6d581cc627))
(br 153
(pk 8 24 0x146412048fd749a2a4faa66325a3c3fe0e8ab337a462aba22c67fce5e95fd475317c141bde9aec634d4c75cc8f1cd3da9ae0569256da5c3ab78391da51667d5edb6511fbe13baa760934beab52f02ecffc5469599231f2313d2c33f7485cd5e39ffacc96d473bd3fe8c1362884540a7ab720f0dd7a6f1bc75237cdd8ded75ebaaa95180e0f0f7420fff78c0266b6755b9bd4664212bf21522b5eec69d71945af53c5d42a301c9ed40133e6a844b5f097b)
(pk 8 29 0x18e3742ac554d17be4db42b32174ffc32f75fceb72e42db8de8a7a9a68b408ae57f5b9ee97079683b75df20584076915191542633c6075d86e5f69cf50795ed2de69e2f1bfe41ba5917dc454dfe16f4bb7b962cbbd8f6d42fa142d108158a374f5f2b72f9b78285512bc3dbddf54cf569d74651792fb4861362f3191d235140b372faa456732297a3f459aa78d3af58a039953f0fcd49aed1381fdeb9add4523050c5d4e4f587ebbd705d4a8387b99ea275dbe43f6093c5ef7c91af4c5534f5bd760b13be7fd17add4483b559c783ff5cf73d57f751f6c528878296cd8a91bf57f3d4e6becdc548b69f9642c09cb1e50ca932214874502bb48df232d36fa8f1ed0a0a22ec5ba3fe2f45b9c8ef718fae5a46f19beb4e2a097c9ead31921f6917de9a6c407a3)))
(br 161
(br 165
(pk 8 25 0x15ebe83cf2cbb4a43cb00e6faa5c5ad16807091095c86e7aae2355e7fa38a8b9d9b6ef2a7150277e081f50959de78b9655e6e2aa496c518b92d68846e3bdea2145d7110ac82b6850e5f704810382a87d6e2896a7d5c6f6997d2500ae2e2aa5e7179713991d3c2a2b6f317e3cbe8bf020901ce2dc74875b32f5a1c020b57beab35f4df9b854be1ab2fd300807623980cca656356bd0e01cecaf6f3cf6c5ad627866c535a289eb795efdb15a687311d9a75385)
(pk 9 27 0x79a55fc372aa33d57112c96b56ae1f7171eba77031ccf218ff61c4a57128b2811e58e1e7ea244be28c2f75b739bd7131cb2c5c8ef35181f1eef1fb5a5915c7d07b4e2211c44818bc8bd0b581e8a20508e83d6c64ab8190222cd6c8a5935f2c22fee6e04a861d572fdba0ad89ad2e80837db5c4b89523c87088756dd850f38f69d7d5d008489f439aa1b9220dd0894743ebe5d0f9cd0277b962af3046f0bc5f4373d41754c6bad151d8de84ae410a5e581c5d42012175f52886b70c73b148721c065f006de23e1cae42b7138903857021e21c3c427a9dfa0bc0f38c13750a0fd6ae22b4550e2f8ab54ffabe902bb7cb4c5b84c347acc8eb8bc54dd917c8a88ed65723bd715d83ec58bc59bd4beb8ab1455b901dcb56dff485658a0f4a0b45ec167c2b0ae14af2a962062ff1962ddbe4ba03e2f5e4372faad8f3ad076d9645760b795e45e970855e362077cd022a0730444f1abd94da5ca9782b0f15c91d7915b0dd4657c5e5f63d82736dc38e639a5258971795f0e2b530ac94bf8af8276479cc2405c38fd63078b2076385407e72f382450df5fc63afa944b178076f17d45e1266a40284ae2635e50ae586e45f1e42215487b3708906594f))
(br 145
(br 169
(pk 5 15 0x250178fa942cbe7b2e0ea92a536e4b265745f872c5357153bfd7f)
(br 173
(pk 9 27 0xeb2b18d9f6aeaff5adb81b65f50178d5c15ea9f4e7238946b3ab9d14d0f547ad68958cb2762dcc73aa1ab6158df1ab9cdaa0f53bff05cc75b829da9dd6cbed2632ccbd9b83be74f075e73b053906e063575b9175c45959735e8c454f37d72c86636a738eb0bf47d4bda5162aab6399be7305d0731aad97ca94daa885772edc9f0ee5e73e139f5d080b472df5cb26ae10bd5a42339d295372c5516593d5facdd2e63f31aef54b1d5afa66b9a8ebcb21d1d8a2512c9e88175b1475a309a5c96d4d7eb663984230f915ea4fdc8009da8be49f54c0ad30995722b29ba81f734f4ab9f9698175cbe3fdd4a8d4024515a50573e118b153fccf58ebaf463ab54a9cb849e36b9be8230fa2d9baa6634b8ab6d8495a56e4ba90849efd519aee591684c64d6d5c6eb635737d046d52f6939f299d8043e4b1aed9aa9787)
(pk 8 30 0xd770372db23eb4e77a2c17e766e8531c3df9c56d1edc8d5cf5455ba5cc6fd25ae9ce27ad6c555b2598f0b4afe1d748462a319a53cd67531dcb1ab8d612bf82d02ff09e778aeefaa62bfed2e598da71d6079d0858a768b25a5cc762ed48ad29798cf5155d5fdfb5215ed50aa6450f543fe015fc11c38153b9c6f82dad66d3b895fcba8e0b9be829dcb1f5df62e08d0a50faba8f20bacd9bb65fa971545b4e3e87d0bcf46278aac543)))
(br 157
(pk 7 20 0x3b0f15359cb6af5afe1deb80e45238221cc44e28fb16d77ea05eb7ad4953b2f7191c4be79bd7dfe73f62f3208a19ce398eea48bc15df5fdfe1245ed72183ecc0e813ae66a673dd179310491dcebf9ea0ba2c119645766ee5993be73b5371eb9cb0f42aa6c5)
(br 91
(pk 4 12 0x12df2850e9704aa4f52c56f2c50f5fc9407)
(br 133
(pk 8 29 0x1647d552d766e1db7d27f5584b21f0ef299cbdb47bcc121bea197323c5f55add7c086475cfa5e5cef45b6cd3812cb0b0da43b6fae59847d09af1e4bf98041dfad3c4f6b91ed5ccd30b628cdcca5c5f0efd6850a35e593d1e8139b10f5bc88bb152fc5d5e63aa4832c8caea37a28abf41211813dcbff3bea8052edb0b8e05a7875fc1ccb22ae5aeec52f9904609311da15aed398ebfa517f4f632182a353b15b3e73009aa6f7987612db22ff81c4f470949e432169d8362bbe636978824c731155fdb90f)
(pk 9 26 0x310ec070ca5229ded269d7458c615eab7215ce3b3964f23a067a01d2bcc3ec145ef73f63c97591683a9ac973eafbacafd97d495e23addc6f90c5a6737595055d7764bca0f541e47cec5e4f775b09b9c1f5f476eb258a63ad1647591ab9da4eacbcd572c5ab73dcd32e5917f6c972b3d112f5a2de30a9db48f7e584cbb6a8b56edb038c4afd35b965d5379a6766a80c8bda514e593dc5a0b22e6ac278d8c7a13f6e21597c4f2f9176de6279d8ab723139cad48572f727ad3f7c5d9977ca93b4a1d6e6efbe57631d293c5ac13792de6af6a96ea2872292de6013797c94f0bd668fd21ebf8d9d21ebfe616dafe150b1eaefc59172b5a8565c6f09425907aa46915b3b1aba799108ea32768e5fda5cb2cbf41e8a64c642d772abc0ef5cc80a12eb1693e7378964ff35228b56ebe37a2e35c29796e8b25c13fca8d725215bb7878456f4713efe2bf5d2cc27ab0c8ba6c53fc855ad707965e297afec22a2c543a58baec94077ca1eccea9790ef2ba4c61f42e69f19a6ec5f45c9e058eda92eb2844423)))))))))))))),
(br 118
(br 155
(br 111
(br 105
(pk 8 25 0x576e656dbe5753cb7192fff5b62b08a135b8e32fb6e56660f08998386d578976d4031d7247889949836f93d9f894b72d10c539867a1e8829f83c13f12eaee744bfa652ef0cfd7885cb7314c8992dc3d6a292dedf2a1587a07cbd3f3282c5ac378a7aba3f2e239225c505a848e34a6ebb925df16151987066d9a8b4240ba19b794c43e383c108fde289fd3f47d78b8e52ab3057e0f07fb66b2aa7fae1083ef1fd3292c5896a645878a41f4b887240ffec593fbb2c92d932c433d3583eaa36d12c105d56ce2f5929fb7e4ff8e3057e87c517d25d941e6b534f1566ddb96f82ae3158984f47dfae39fb7e9e13caf89307fe2b654d0a8c0b92a5dfa7b322b8abc4c506b098bd75f)
(br 95
(pk 8 33 0x3ffc4206849534520a4e42e26c69911e9f46c1899ef3ca4c4f92219f8e5d56daadaa59e326b73b8a9fdf577c8f194a1cffa4c4c137aa6d5987aa360c122e38b218876f84d2b0ccb53f51835836ba8dc704bc4a4334aba6c9344d7cba0cd7cba269a5bd18bf844dcf27e4127fd5249491f4dcdbb7c2948827c76be6946c1b8af121fd28273f89b9896689e84f144bde099e5b6d749498fc491a4317e8d842b0938b74fd21e0c596c1421b69b27349326ab36c4a9a295be4b5d05c294c2654668aa569aa3653146cd4d4ef8882b7c1f38c38dd63350aac5b996ea82cb7549220b2aca6758c4aac411564dc14c79171adf59e0b0613c4dec2d59afdef09ae9253404a37bdc75f82c667b6e5d578866ab3293bb)
(br 66
(pk 7 26 0x2adf6a30f43f17f0acc61ad8f9b21b45f4d28214e683c5caa5ef040d7cadc555b5d27869fce2929b085a94413f5220b9250c1b169d59ed89a6de10184b5338c793d9b62636d7d167b4e9414dae3887e0b8fd5f26b729d14b5d94c03d9172a97beeb2254e7e491483cf6b7c172abb)
(br 102
(pk 7 24 0x52d50977e8990cca21f1dae9e27ec8eb92bea6e7159c5c71faedb6295d6b8cd9c57d6aee2acc954dc035dafd8529df2c8b0534fd9336cdb0197db20b8cd749b6e44c1e7aba524cfec149afd08521f9aa449b6be337cb22a6ebb0a4be5b94c21134b)
(br 122
(pk 6 18 0xcc8edb42dc8a402644459d325bc78f2b31323c96fa8c519254f5663eba0e523c549a4b0d3f)
(br 97
(pk 8 22 0x1c7012aa3d843d4f58642fd0cb2a0847fa548bf76daabb67122ab8c4c25c898a12808c14889827779a4f5c73d954546580665136a8056f82d76c710d52d24edaf8c89241ca57ea45aaf5ed8d54313db2cc8e682eae35d8912a317e4a35db3decb19601154d3225f6d936e8725f678868196fedb388e371d745761be46ca7f016dbea262a520076d8574a6e3db05aac8899534d5d8278610df80577d50e39e85fdb5db0dc749b7c010186deca7f5fb5c860f5f206c22bbe4260bb38b8e2a52220d52593524ad9c44dbb618a59e45c1625015dc8adf2fbf674a99844d16437caed3692244d561010b5359a644a829c2bb0f4849a2acd6388912f9933)
(pk 9 32 0x4ad90aad51905dfa1b60d3cca9b5fb344f55c36ff56fa183c852e19bbe84c365feb5d2ee2b04d7d906d089fd239764b5c7d4b9278a0daa36a8cb16354658b0f0c54feecb03d29ce21d97faeb01ea30d4da190a2c265a55c328d04b0514e2a8fd4486949ad2e499fcac62914e32ba99914efb2ae420bdca8ce767b8e3e9d61e2199462b6674fdb3b7d3c16bf41b4d94328292d54a4592e26a98c5158cd87357c5d16a50f4525412bb2d16dae41e4a14a7b5d7e56095036b8695b295345a12a6abad5c38f8acf2e318a1693d9e664b09af8c1a5e973a6d99427866d8aeeb05662ac29a3de9792292432d32bf492663bb5e9b86a9582eb31d62e3254d312cf0585b846aee487f217c4c3ac410a534539df4557d661a55d29cc71082262fd7188691058267180604fde9fa5d2584912b0ae45aaa6e14dbef625d34f5492592ef78be0e29e333d49ad52e93f948984d7a90f6c7ab6c7b0e2338b02f220be8f4f31674c12d1fa9e4db7c792769b893172602bb)))))))
(br 105
(br 121
(pk 8 23 0x1ef2f91721afdd50299e63932fd17dad5d27c5f57da8f20f0be056aea8b5fed760b28ca490b639ef5fbaa0b168ac1eb73ad3d9d06b83255a0f14994eb4fc067e8b53f07135912d95d598916a4e205dba58cb2f18353150aa5a539226a0f73d462fa7ccf9e9999456e24b8fbc52e3bf45f772d4be1943755460f4ca8e63a5ebf83c6a9f1add16aac4ddd2ecefc8f32f90d949f155d25a75c735244ffcf6b86da49b3c93b5a2fb04a41f83)
(pk 9 27 0x3626fcd7c51e1432ea8df5359221a7985af2b577ca6d3ac83218414a77993e6b35329eca09577724978fc24a1dd7e84c133c87feb248c707bf57c95aebb0fd3cf3323dbf5841a1f2ed253a1a1fbcc17a3ba489843e5602e4b79814d69b0fbd92bbe9d35321cafa0d51b3c54eb8bf53a7587edcba33190d9f8f671c7b4a0bab5aa49714a4e2fe9c5b7cd47b23a8dc74f5ae3314f881b5fe632d4ca35f57c1a4a1f7e5e44f2523a6d4645ccfb70f4be98e83bbe3d87df8b8d3a01acd833561ffa2cad8b3abfe9069d5987a397c912d941cad7e82bb77954dc76505307fde32dfcc3b70aadc9e2a727c5abfb0999a8be2b0b3722e315cbf470716b8b4685fb7b89c4bbeff6e4646c29bdbddbc4c16520647f0f5faaf028d05065f4f5f22253db655b06d90fdaf24ad185563d93f5e0d2afd11d7d322891569f24be13e2d929fdd88e268b0658d30cb44fafe23de5d50d5c56e5e629abcd4e436c196ef6614b0e436fe6ee894e3ff87a13ec25afc2d9e641f6782e66d29717d3c4a39fa8165fd70cf08973a0be3e677135acc8e71c9e2a74f5ae655bb0bfd71238b40b1a9dc32ff8307ee8065f8f23577d5835d6a5d87cbe0b93fa56ba155))
(br 102
(pk 9 33 0x2ef1c133341c91bf2aec16e56fabc9f66af8cbc59173929089b66c1b0c12c95df127bea4882c335d245fe1a9afd008564f131dc65209ba8c96fafb508666f1c3f0294bc46591212560ccac3978c19e24b25f5196a1f93c86b372a5e25309be45fc3db18774bad4c2be0bbf48ee725190cb2acdb6ff2449f7c90e531afd810bf4ac679ad44a6a971d2f18a4fe1f90cd4a40af975856756dc9f268a466489e2bb4626cbc1e78a1b6dfefb01843752c29157f783db6f1059ee14fd9956e5a12f086cf1dc510367a5cd7e9132426ff7d8cf984d5f9338e2b5cb0cfece29b26985e26edcb53b3daafe932197c0227d46bf2fd7d264374b75d081c96a3e806a9fd2ee0cba5a608afcc5f323741ecf7f87aa0cbe0bab41ed24333549b905f04920a5df3499ad12db0b52cff25b06324f90644b2990b049a4732ae8cbb62bf909)
(br 112
(pk 8 25 0x41e740b15894256b5f8d61e12fb5d6b86974acbbc702c0bc26555f36091e1a8b4d9e79a02f1acac4c0932963cc66cd86c3d0d30cec7a8cca2b27c8774ebdb25bea2bb05251666a1098fbeda47202f1926a8dfe4327f0c4961f32a3beafe97608b927d461afb71cca134fedb155d2d09b741292b7518c99a4cbb124ac3e2ab6534c4908cc652ccdc25ddcadf0178abb0968aa3db75e1529)
(br 121
(pk 0 0 0x0)
(br 70
(pk 4 10 0x618cc34f57d56ae4d799129fdc5)
(br 114
(pk 7 21 0x6190afc866b4da2d249f4bd846a9a00e3d3d191c1c37f8c954754220d1dec018591497f9a7a1a8d4f48ac3050cc3e59642c17a49540a0bc2198f616564d244a8eb66b0b288454028f495fd869b71d3d09968573a4becca3008d63c9f61a0e02f96742b24c20a72cf48f154053422c7b8e9e8af9dd)
(pk 9 24 0xc75d54deb0db483ebb8454879aad0d83c86e39559e07e3fcc724f80b5c0ffd0fd4b7ec319586d51c69b53672a1912d96b99002640fba47e16c9aa6c72d772b8e9e11e564332b957e79dd0b35678a8d3224f6ba6d9ac10cf29984fecf1f00a52248afd1990c9e7992f1cf3fa8b465af24c227999a8aaf91efd7bc1e0d9b8b09b332fa0ecd130cd55f5328ee6a2b01e1f7bc5a55323d72c2fd2f8152a1fca85f7575a4b5d086cb616ab22612fb07ccc8a17adca05c43cac1219508454ac6886e8b4329f1ca2a845a438b9f9246aa7e9e27912e3a789eaa2a879989eb32e373989114e9f86be1f9779526168bf7e9a0997d3e25f1026be0a0ddb0957db6418f2a6ee52784dd34caf7b53944d2fb090c1efd00d25ef71d2adf1efc4abb6ca89ec8882488e300cbe4f9ab0a4de2dbf34581a975f36e4daee3928f77e7f8be6a279e67dd112ab895febfc249a7c9fe9b8d653a4906e543f649728d5c130508ee6caa92f053cdd6d74fcbe8faf))))))))
(br 115
(br 111
(br 92
(pk 8 28 0x3613d252de8260706c8a74fbd66a0e97a501c81c3a7e9d00f024e9de860c55e826661d3a55cf4986688d54fd4708952486321975841135133888bd4b0b94f0b84b51b3526c2d58b064322201bf5b62d51a0ed5b70822b59844d54b9de92c8a4cc6bd291aa18a5233c728a4c628d54a5427f134f4588724efa2a9760bc314a57c15296a7e93f31c5a4d7b6f85ac8b3c8ad91966aa5dfa323146a8980b67a8cca0f6e5b950d5fd812f6e8d5764c01cc93e7e9d61bb)
(br 96
(pk 8 35 0x166eb2181f1331869173ac476d0248b728a71c627c59414bb6514c13c241f3c9b60ca0a2c1eff0d0db64648bb73a66c92de8b409e13e8d3b3751d794c43b7c0fdea8cab9415be6305db2e2a3c71a2c2daa4fc26208df75c9d96ca6653f5d6b7d2e1a6285c6966a04f67c422c2278a274dd6637144f433efb74ab9ac90226abd4bbd6758cb5d3f8fa9e30bad83498aecd3bcc61a97448ebdb10e489e0886b72cf05a19d66a791850d9ab7f8a5278a495)
(pk 9 30 0x34c0e311bbc17e89b98db614a66aa7e51a9acca386670065669a7f8417056d3a6e55548b4d526072a0aa9bed9853c83b530d4dfa5dec84f838559e5c0ded8af89466a16619b7874cdae61ca329b984aa7414caa075daa6611bb71076ad30a8899432a35dd10453fde34c97de51a795701dce20a1d26629fa847d459173a87c03339efcd0d43fa5c362fc366754c8ee3854ae42cd2ac6b6576e5be1a3d26dcb3d66d51a8b3a2d36e52f15dd8db2b19645cd6dd268f3c70f225b96898277a09adcbf5b952ec55a9468f6e4561e158d827266d8a86d7a814990d240e08a785456b33146b3f2af742ac8bc4c62b356c9aa4f5eb06df23c61152a81d86ca665f55eae82b46d76695c5f89a3d3aa99d6cf0d7fb5fc4c2d530c9a48276ec8adf21948bda9856109d677b0443fe0cc535959d4876446d6ef7992f63c8baeb3d444cd5842b9a8b4b)))
(br 109
(br 96
(pk 6 18 0x17a44871c58facd12edf8a2ceae37cdbd948da4b338052e312654980a32d86227dc5a5daa26335c7137d56aeab9176f9a669a7a18115eb55752643af)
(br 94
(pk 8 26 0x9f8416cb05272507137b3479cb6fb5cd99f8937686f401489677e6330cc33191cbd8f30f06cd3f214a02f948fecf4e9d663db30c9634b33dfe2c16da745760d46ff4fd26265e99047dbf777a42aa4ff4c0b60d9a5990a53348f6b568c99d072a90de96faf67e66ed97b4610483812b1e223daeeaccbb5ae74daa6d361a55be41a7e5edd8041f324340888166b496ba7ee50ac6b4c93741a0267d182292cfbb4990dfe33165faed83058f115e0aa56fa5c020549a7edb729777496789224adb5dc7e691f46ff1940b5)
(pk 8 28 0x1240740893ba2bbf458cadf30c1656aec951e8a6ce3395c679281bd2cb1df0d4da4b3d468fbd4f9b68f40b949fc59753fe3a4cab9a107bd5371966a6b05990d66a4afd268f758168a6358efad4ddeaaa719635c7914d3e5de0a2d4dd072a8c8689f9f893772633acb3190487f2a887751e8100f9a49e5337de8b4b011c642f100a35734556184536bfba84070c93c5a552fa2bbaaa34b91def2ae56350577a642db6db4a701f349f279572a9aae54bc6292da4f1bd07bfc64371e4bd1ece1ae6a299d6bb07b06ff18a1b5e99c64ab825e99cd4db32355efba02729d65536def3acaa03e68ac66dc0b598cce8ef087c4719d69ddb9324c6aa7e934bc1f9a6727c94074e92cdb0115bec16a97bd4632ff27c5898966dddd3)))
(br 105
(br 161
(pk 8 27 0x5f8ad863315b23b6c9f0f92b0c2ef7b64ca4f6b995183cbf2a8d8ffc3c184aaa349782ea30793e6c2d5d9f5a6494341ed2d703985fa4af799582330d83d461a19baeec050156f956daa67593c15afbb27d08362d30d65dd00bd1cd9ac9bc301e04151a79976ec6c2501c7bde5ae77aef0dd6d36314d79e35df8361a6660e0d07920d4d9b2ca7ea797e26f105c544f3313e330791d834dafdfe1f27a55f)
(pk 8 24 0x54ebe36c18be430fbfc56e540df8be1e10c277e77806c34d903a3788a9024b87d37462ffc7062f8d883f8b4b6cd6c1b95d4f13e843f172b5d2e77a07d678b950bf42d60d2c42030babc21af865811eaaf87d362b69678cccfa2bb7e158265f8fbf444359e4fe1bfb185e6623b3c2c9fdd6152fcfc5f0f429410e04a96f440e08c583e2d2cb15bfceb0980e610d57a7e135141cf70d8cd9f7e5d0f2eabc26c3514fd1747760ac3e2b995461a45bf2043adff7ebea36b868affb4b8951a6cf777c3e2d60c365962b41e4888bf9e0d8165fa34ddd17d868b0d17e62dc6cc33306cac1e153f122d5e49f0ae3bd0ff83f755424a5e8d4443637e87cc2729b56994a39f9fa798538472af252a9d0dadd36a311bf2fd5b072fcbe1bff18eaac3078699))
(br 103
(br 151
(pk 9 26 0x13fe2db59a5c97cfc8a5f9166b03f54428b92f7885af20f00f4626108988adf13e27c0edc89f0d63108452907488233a2470c03a29e113e9790763229224729167e36f92ca8260b6100d3f01026957c6a714a5031b603f8adf06af8a7643dcfd6be2fab64ea4b079e23e9fa2d2e1125e29039e28a09af81f29a30085c5989703e1133ad240304ff53ab70a80adf0292cbe756bc34c51fa63ea9844cd65f1506dbf4745b649f3aa63038c7ef00fce31a2e51baa16d7348d907489a43c226796f4677182c596d4cfc345398e201924071104d3898794c13db1aa7c7ceaa8c03a38c504d65a756ec32f82c6a3ecf008df3069d5f304d15792ae1f22e33d1b0cf3c2488ce9f6e4cf6106b5490f53adc82c912a4bd867e0d11bb25e9d28d3ecf2128c2784b7bc9478b8294fe928d6583c9128e7e5f996498383e9627d47d512af804cc039ac0214a0e1388597fe245d07215189a05a95736e5e10b5018c519edf0a426be35af11eec6bb98f)
(pk 8 24 0x71436260988b069f95771cbf292fd3c0d8444c964fb0b06628063dedb4fc350a29ebc089480a9b841bb01de60d91c1354c967fdda1498671d961b610f87ab7bf13320d2d06a7c8a5f11cfd22b8e0f5b9906c7c632bb72c308868b49f292a33fccf39349f9b06d92fbeaa94da0b2105cc630d8fc41b451312ed2c60bb5c0e7d8787719fec85763e04da98c0615a3626fd06d9e05078f8377659ff90d5ef597c02dcb09aa51ab9d7e341307a7aa8ea8392643fe33c592bad87c6585436dcb70b06c3c2b3a2a8083e964f1247dfeaf193aa0e8b13edd7c9f3313f3396e03b8e94e0560bec16c2a97889b6c520f85c9e71c06fdb20687ca99c1b58579496b93db3e68ba3))
(br 159
(pk 3 5 0x2b7cc669b434058b)
(br 99
(pk 9 37 0x169fb0dce564499c971f154cd85eb679e634cae974bb8529cab922cf6cf293dc4864765898064f07e0c325725e55de36f79ea7b83dae6301c4178ae414efd60dd6c94631ae7338cc2b364de19e635a501cee7bd2fcf002aa4fe836172afd2264419280e6b4d86c90aeede824cbcab0cce9f84ef4b41d4d60b89b5470bfcc862195df52f64af8e7cf5d0d07a753e3f7cc77bf4aa5c66ba5f2790e043cc3441ba5fbd20c7a86d4dd2ec2026b1e8b184c2fd71c341e0b950ae040f8fbd1e7844cf38b30a49989f15b524a2d02ce1d4565d8f53720803c945b3c67ea9d0727caa4bd7aa9a742654d5020235206f57434bf339f89516bf9a0adf6c26693fbde50293f9ad3d4dcc8aa89f0fe7d879a97a4b8331bea8b130328d953bdc893e1f7bd16a6e0f60d84a9cfcbe054a87f2a3dee527f9a3ba560d8dab5722486b6035b385e19c5903537758564a124bccaabf4da433ac972160c4ff7b2486a9a510898eb9f875b664808d520c029fae9ad26740b6e57c018f40866320f4ebcc211fe510a7f3d1667b5af)
(pk 9 28 0xbf24941e0383555fe09e0c63b54d86a22c19143eff5e99456efcbd09a8d8301cae1d6675ab82e7a955f515d7de203998039a337ce3c0baf4555ebc59d834780e2ff9b729b32990062c3309e081aaabf2b18c57022a881deafc5f13158bf745f6a1160cca9b66e117e0bba01e50a427b604daa3335478069b645ca0dafd9d820df8a4917b62faa837062b5ea133413435e3058524354681b77e8843c5a2b218cbfc098acf7b7197f8265b9987e8d3f328a435e29dbf322b19a6d206c2cd25e074fc8a6514aea04d54ebc46c170ac64834fcca2d59b0c52bbe619a0464568b73a9bab452025bb34f3130d14ae9082ef1e38a3b71966a29d8601982bf1a2919a05a852c610a560bcd7e01612198cd57880e40c574e98e0b9aaab06bd2a04edccd25332ae9fb06f157b64aa290d6e465b6c2f3318acd57a9f)))))))
(br 120
(br 70
(pk 6 32 0x3341f58c0705d523dfc46c1ed73ad0760ae88213f37fa6c1f922aa17924c72606e5e7e24f9b0f34635586bd6db2fd102f6f99ad53bc86e5)
(br 151
(br 161
(pk 6 24 0x3cc2706e1c415daae485e4b9278cdaf587d0f1b3261aef87c966bd71ef1f15d284d87b2f591741cef27c719d575ae13cfcce091de553d3ac262b6d8ae4b422509bcc371e3c53fa55f)
(pk 9 25 0x2cc5dbbc6a95b69301c6b1659dbb726508857d927d864da5d9e5f6196616656e4f16a45c364f9de846b1ee5304a9e256265793869cf6080e4e2284593a40713b5e4ed48b058e3f33953e4bc4ebb478f8bb61a4b95b75e1b22bbe8f810b6877548a788b68e0ff39a71fdf7d3aa26f9c5df41c8b23c38daeb2fcc8421d226d494e62820cfc9cd20704c3513f133b0c27058c5f335c3e4125f9110735befa37c1ed95480e4f3f1089e06ee886d9398f5eb34fd026ae52b2ec45f3b70cf2727c269fdd84456e549b05b69d0595348569422bf743ebd65d4acf05c25e2d1212f89d4ddb675906bb55807159562a22c947d9e4ea6ef590fca9619fe657b6ee89d45a7f45eb38cdb2b36d3f4273b293fc32589576ab0918b5f270ac161ef89943e48b0ebd1ec8906b71c6c101c32ca36e459395fae51db1ad29c593618957648afcc4ed143af95fca2fa580bd93cf6cca2b2faada97447bf61a4cabb6d3d12c78c535546751a81d07729175b92c4cd91950a490ed6215597d862bc9e0e4888557111288ecf8b5487ab75fc23b6c9e482c56e50997ca8d))
(pk 9 32 0x3cd660f984f16351bb629b226253a31e99144cb7de60bed85b3231b285bb73084b3c1e1a0395415406cfa22ffdaff8af36e45a25e112d497d3ecf230b3e8e9adcc3ef619de6a898d3cf2298d022d6100ca80f4b7a2ce893d6ec2090d8f09f99d34916b08ab451edb038d65969b00c3525868f048b507e502d131ad2def5bff603806d35bb95670e0988396da78436ec3209b994790d19f1a233ddd7865f60f3adceb3678b4435f57bcc96bb0d7280367558d89e0796d3a03b9cfb03ecdb67d9e4863ec3ddfe701ef7d1dc9ef453df9e5f46c2ade7ef1e566033ec1bf785af455f292485072ac306c691ecab7ba3c7def5a7e5f05c075bb50d61e4e1108a2f8de93124706ccb95b90b7f616e8c6b9e350932b0c1b550b60306c6844544ebdff2e9e6bb5d272eaacaf5d9541cfb0b728bf0f01cef6c8f22634b1845d2869b6ba4b650735bfeccbb84bb8626d15d2693cbfe5e099967835a8368f35f00d662d82401938a956920f7b8421f7b262b)))
(br 105
(br 139
(br 169
(pk 7 19 0x36c3e03bcc960ad88ab2717d953c27ff4a712d2210fd80d5267c08d2cf759b045755c4bb03a49167afefb23a76cc2523d991403754cb0fae2ed5374bf4b3d3f316e689fe27245cadb158846bbe6511d8acb15e95dad75fafecf319dea969bd)
(br 61
(pk 8 20 0xbee7a6c0726c44aa1e984064d95afcbebacfff148ac075d84dc4afe1f0f5745aed623dd87ec6961e17d96c62f301d7e5517f3d75d6c5ba226ffcc14f6e408dfb94130722e7f959b64e08c0b5c9b08dad298b65f98b728b51197d6d86ca27116a1c916e4652b56a0e0e201a6d865d3b57d5a2b006bf425d87113171f12444849ffe3cf0e78d885d494fd657541324d2176b8368a9c0710d6954ed389ad1df9ed3fe292ec572a84dca0382e7fd69e42b0daf8c367bab26fe2fdf80781bd)
(pk 9 25 0x87f147093cd44fe6814e9e776f92194455768df9da0721881dfdae510b8a3842236ff7d57709aa4825f22b21ec92795eb04c3cdd4fceb20c862b72be4129e09ce8f3937a7ea8b0c2a369781293d6ff6c9d64f147cc17728277e43150a53ff4f3811aceb5d83b60d84c62ba520913b05561abe716224ab27b768b424fd84d44f5e044fd57bbe0da8f7e13efe05aef96c912211f248f3822acc22a7ea5196f36369880e3c98605b326f4bf138b49f3a8b154c25b08d10c46dda32ceb05cc6393545a890d2e03a293aed5f8792fb8411759865398e2fb7a1f2cc4e6ac28b2571d08622344bdef86ffc0390daee3a05e68b5fcc64f22afc634777e6d948b1fac425d793a101ca0827659d14b94bd3c95eaa4f89f13dd36c84abcc69e625af0446c829edf9ab8c40edf22eb31c6c115138d54f356513c0db7d94364b7db3d7f40b38abc55a50c6a822ca26253cd97c416b1098eb6510cac3493b69d3eedf408a9abc5f52fc36117d5022af1a2bf94826654b90252f30b8611d7cccfb8bbe14c3e778ad3dff1d445f6d7698b5f)))
(br 95
(pk 7 28 0xdbbf20dcaf35782d0e7b8339e4e84806c24538f74f701d455ef32ec837991e0416db4eb08a48182e0395728ba63ef611336c5466f76babefe8d3f1677629274544c3f2ac63e27bb95e6af4fc09335d5f4f7a1189e40bbcd7c5bdfa5139546242fb11ad2af7989ff4ca4b)
(br 119
(pk 9 27 0x137a5bafcda4af78e637690c172be2d3f3b6889d7f21697ea5c1f1b9e4da52f40e55f7882e55ea4925de4b95d364a3902edc1b4845f61625bf689caa637e94612d37e5fa046516b704a749484aa2d13abc3ca2c5a9b481b649536be04fe97e37fcad651d6c55fe5a755987d9ebfef896817f97c9eef89f9e1e16e5dc97fbf52eb7c5684106eebca956618b4076e57a14c9598ab10af895e0b9f826550a4abdf84a09715babc55c2a3a22ac075d85b6eaf7582a832df95074a73ac719cb3d158b53f244246255adc16436ba4aec129e2131a5c9e038e320c529eb9413025c5460b93f929aaa31f04f642b4b41d3d13e4b0455e2af5f1b03f9e4092fc3462713fcf5f24d799ffa45def165d1159ef27f5e514fca39792385da51af938946562f8489efcb88569b0fef85fa2ff27a53af4af0f4eb0b0d945f579944fa2ef8caf44e55c1c8381ebd27d86ccb432d86965b)
(br 101
(pk 5 17 0x4f610fd862d654fcd6320dbd01c792feed2f4583d66cf)
(br 111
(pk 9 23 0x1c699e847945a0464126d8affa8b0a7566978e467f8924292da7adf04c7e27f7ecd912faf5b053f77eec3c81c2dd372a4430c8df7f69c702cccd81614d7f02e67fbef4574628f3c911cb1fc5a135d7fdb88baf48b21d180e22058cb28bd67ed85b1f8b56e2b5c5665e8484fcfed3b708e5142b0b746ff0f06413f786ae1f9154b98c352414afabe220a68ffcba5ffb13defcf3de0b8368a5477a40b090a5dda11bb05f6aa9badf7887e1f5d88825459ead3b4ef4d98ddf2fab8a5d251adb6d9e1f15ab70b8bfa32be75c0da37f947021e5184a3243b603e0aecc482254dbd75d07b3edefcba157d89e262da20a61951979ef0b19f85147df5b6519113420595856f4bb8133c3c436084c4bf2652140aec13bd64442a2813125a59af6e83d561074486289b04ca9e2ab7c6aec88a86f15f0424a0d5fdb1561aec3f0999b71b)
(br 91
(pk 7 25 0x1ae21e920f464a8704aa61aaf3ec22ce29fe6db134902eec863ef8f9e0387f442dd7b9497de95e1159baaa34fd0f0216d4651cf2bc457a814de1288a5ef9d28bcd5ebe5da10bff6be8d8ab16da4355e1b0a67d86c3ccab7)
(br 183
(pk 7 32 0x7a496d3d2e16ecc93d6cc71dcd6d21e55bc7143a8cc62216d7f5187fc75f92db93bfda2b0f37a00c299a43c4bf78d82b1b5e8490e8a59a38b3a35e5df3183dfabfa04949f43b0c5b215ee78b7a235163087d85e45d793209e5b7692e8af45608e1bfc1e617af20977c8a4765)
(br 156
(pk 6 22 0x35f982c3dca948f255bb325fee88addf7d48414c4b6e5f4fb1a21af99e1e7db28d91d7a4f)
(br 166
(pk 7 25 0x96f72597d3c5a5d95613180656e186856496fa4ad110b6b7cf33d6ed6366793c1bf61fff8ca6967a1d3fa2a9ab42247b302a1636558ac246196cfd937a056893c6c3680f8dba08b5df0d0b06cea32c34c91735af2c31f6c2963977c121b9eb37f947491c22bd5f45796cbe5785adcd6ff67af41b1ac30a60ffbc1e8b)
(pk 9 24 0x3dcbcacbfb6915b5c51c0a7da8727113de707057ed25b6d710dd5d83466948966fd4fd0e7dafa8b832f48783ed669ff1f69e0f41655af9e35fed82ca6956a59662ddb8ecbaf28c597fab32713dc6599405995c0c553f01cb68ecf35e10e356848687e578aa7e5f0ab2a05da49194bd020e2cf3126b07bdec315bd017865f5fbd66540bb49f2e6780cc3d24fc6468ca17f757d5dad735a04364de8fc9783c16d24c4be5869d75156559fd9e62d17d83e1025fe13e4889ac1e59b18a82e15bf0a8240e1acc8f822ef0c2f2d90ddf6e58277afc1ecf04abc3fda2cd7c121f1976e91e697858b496b300e54c6151a08b29678627b0fde0f67b73f6578253fab5ef2b5146b0f036facb3cf22ec16e4d91308b8e57af9f6114300d296e08accb6d28167dd98b9ffa47e1ee08fe9de63518f2bf045da7798d764bdf04497de1f185e41ee3f65b69679af0d11b))))))))))
(br 160
(br 151
(br 75
(pk 8 27 0xe3935292da533137189d02bb6cb8e390958d1d71224639754c6927ad1752b4f1479b1e7b5a2c8afd16b64bfa33d1cc71a75258c46c1ad67141a23b231238067ba0e2dab5a58514f37e99e6bbb6c802221a5d75e3976044721fa84e0b99fd2a2c22c66cbe434c55ac2e529920b694b8e7a04773ab8a6622d1d9e1319b0acd6ec5c8aad16d52394b8d7c7a310e956e3aa5975a9f31e3ccd77688a44a4b3312cda2a60140d89e66b56b0b8e67b557f7289884d634598afca3cca46b775842762e533c049122e5989c2c1d052fe89b5289ac02397cea711d531a3aa8cceecc20da242e3b9466623fbf)
(br 95
(pk 9 27 0xe50a6c3e9372753a6c423f9e8e67a288e40dee00dea0d759c499835171160e0f88834cf926322e9107921faa441a32492517b4d9098c19240cfa6ca10ff8e1f460dd921f8efc51299eed756e8444e2b41c3481b487e7a8558ceb6b12827fabb03ed69bd9318cc928a0fc5d98331f14924ac6ba361a1d3613ef8e2b643f40909d6ab150ac58346286ef299a4c69624dd3beba1593b5b95864945081c9e3947084e476daacd98120fa9c4ae3aeca31a134de784e97e6678c613a2bb75b248d6c944cdf5258eef588605524545a8e7f1175d14b65da4b12d8d9c2dc696e86e87cf77698ec5c4ea33d47aaddac8b92e3cd2330ce897633c271c475c52a1c4ce29c6293cc2ba530dda88effa254da343591d287c818eea379a1f94e06a2018ac83ae8aee29fcb73327f110cd033f66d244a34511f67b176b3f4eef5a118aec570226d1c51477ac529fc7e3c7ea115c42a29471934968740a3d91315abb8e3fbf)
(pk 9 24 0x364262df97e50fe2ab7c4e26b13ac63e210f2aac1a2dcda136484566ca256c98ddb862512d9cd9364da18b364af4a8a4384c6b621f3a9b30263478d84b0e27788014ac4f155df9241322d8cab8369c56b59a5206014c4c9be374eb578a40261fcadf2acc3338a5842655bc766886b5f99d66ab311f8b36da9b976a62b6fab220120c7193be4e399ec6e2976e2a534fc894681ad77e5db8a715287e8e1c7116b4d86ec946ed6e43536238b8a4eeaa28ed692537546ca9836d6497eacd7fcf2e93a6c6154dac4e45c1692d4e40dfafa9d6fe5f4440fe4818abf41b73dd6c9a1f89d74ea1a612b7d5b29677c364b8f06b15d2d563c895034787e9b5c5765d2eb3c8b246b4d27bd1a7f56e359c62715d52635e8ac08cf6cc97292da62cb324dd5f825df4daec96ca23a8c365f1d5a2b3dde2af0c79f449724e3f7d7f76a2c4d2a6cfa234118f044b787e633)))
(br 95
(pk 7 19 0x19a497e331ad29b3cc09dfdd956d9970c436fea433957ad0c18e7a6de64551a38b144a376e54dd1867b29232311f881f9f1c5f8d4a13bf2fd0d5371c3f1e48933abdca8b79b4907fa5fa12fc9cc64b)
(br 119
(pk 6 26 0x15b361b7293c750f4eb0a0402fb2d098ae437fa2c9f2bcb616e885b291906d19f22b83d16a242275ddb85b2068df9473cab)
(br 101
(pk 5 21 0xf9bb7991c9e864d225532fd86b4c6324b6e45a9b67af5b21376d563c87e8b5db1)
(pk 9 33 0xd6ba3ba0455843eed6e45a75228682fda4b63ed6d97d4773a894451692432ed7e71d910f917cc2d9687e16e1ba12a4bac1f5bf7ebb2193c7745fc9911120cb6817e912c5c794da37c55b947a1c3e435bec62fee8da232975d434ba56f45e9d6490cba23864bdeb59bf48675494bafffc2a75987d1c61618ecb3ccecb1b25915df4ed14596cf32b3185bbd27d0e1a6412b0cab19115d18c3ddac5c9a1f1aefc865b1757e3633c75d9a51c343f45f89fa09eda100b1ee4aed7ffd98c8a5b207483c32be9d4633ffcda445b90b65b457ace1285bf34b8eeb88aefd861a2ad1ec8be6f51643360ca6d1e6c8585366e51b16a1c8eff5e9e7f28b328ac2440d76b34d9143f04bc68ca2ed7549f43a744f2923bfc1c72e2a9346288afe7c7167e6ff43beddadb5ee19746a2c873cb7c9af10f45226e15d206314544a3216d3c26ff8889f4628c6805b959c58966c1b7f44d50376c7e5f93ccffb4b06df62ddd88a71b2adb663b299270925033effc862acb69d215191d162aa25a36c84944c02cf16adf2ac54a38b0682eec33361c86cc77fa2d9ea35719563153663c23ac7e2ddbb1)))))
(br 165
(br 95
(pk 8 25 0x32c988a498d5f8afcfed24e9b99ebf27a21e87c93622b1e615d564e013cccebe138697efc1fe38af2b21cfc0a6f576856c4010180e24d897c4c4993952ed54bb459e4b35fbccaa6145537a3830c1f8afaed1e498ad898342a6eaf738564e03c393f848122f8cefce755d192638a4ffd198c4f3bb589e21260cf20d0fd7f45e60995728c5da60efc0e3bd835faa8ab5fb29271e13d7cc47916995fbf601c62c73dd36b7d66a3478b5cea22252660187a4508a7426091947bcd5e7baccab7e8e4bf79d128cac62ce314a5d8aacd0a1c4e55b7)
(br 85
(pk 8 36 0x16c2e353330993df52fa05b77101dca596d283aecca2951a0709569f867b9359d4c74e8d8032645d1ef323844d29f97c2d89abe66dc9c54fd66226102f30cbc336727e3e2dc6d88c6748e198da26dbe4c70c152a8ae6626af82980bc8ba74ab7991d861147958aa1a1d58b9de81358db131c8e33fca0e0dd988380e3666111886d1fd85e588b8cc740b72368f4ebcd260c36236664a7badd36c149a2ddf2399de68f692ad7c220feb60b65f0b622f93380e0faa8aa3349fd91c4b3a1a0de7a209d4e59c396f5e10745932708a34669eb9de6093dda9d2f13abd677a24c8a4e8d57acc196ca97937665e81cac9c032f5270ec213848ab29188981113a383)
(br 119
(pk 0 0 0x0)
(br 84
(pk 8 35 0x8466df0a8c790798ec18a836071295d8a1dcaf3db1d786312db4b3c5231b345934b78f21e4df6e3bc53f2cebc1b78b8e4bc23f9feb065f9371e7088b3f2dc7ca3cf2fe74fb628b0c7fd3135a7a1fc60d84a3cff347a7e628bb319eb74ebe6fcc53f1933c6f2279840f8e6b4da5cb6c18c9de55deb678653cc49a9d293f433e6f93bdc74588916111a78a11e7864e88c3261df2766011cafc56c2db1c643e35adc6c561a6547abd5400b149b0ef407aad0fb92dc2260d3df68b49a8956675f)
(br 63
(pk 7 25 0xc2c1906e531cf707a05b949aac2a8d9c0c43038f3f28b19f0604aace3c991700a74a31a4993d10a8d75b4bd03b6c22771c85ced4e60c0229bf3dd860d1b45a3df6220d06d076e31bd18c381b7cedd9916f3617da3c367b829b0c4dd66b72b24cbdb3af)
(br 112
(pk 7 26 0xeb1384413b6dcb298823ebd6c371caa18a2c976ca883bd2de1c27b32df42fb47a4cf3558071542da5e453bf73acf0a4c49e13c97ff633ee4db94e1a3ac47cc844e6da79880396c4e42a34986845f7166daac2a8744f32a9defd5be6a93c7971d26095eaa68f3129187165da2d7a8f15b0d6697f983c550ea9a6b94dbaf)
(pk 9 37 0x9a93715ca75b0516c2af2f86a8e0f0d1e2fc65e1a6829af97f7a4887a2f8060e2fb1cce45c97c3e0c87d22287a1f9aa038f22a67244f7053112b1835f07bea20ebe7580eed17245cef6933c5a0484e30af0a8c8a709011bf2bb70ad078f05b888b60f2b239835fdeb169ef80f1cdff380f09e56cabe32aadce62546312a0917edc2ace8f61619160d626738c3d253183195e9065683b4a3d82d922472c2ed518256e17c9ac441954538d18b0b9556efcd8abcf1461ff606faea2a64b7e04752d9096fd6cd69b188d0063df60f22e63b4958446c274790e4c5e93f9896bcfb7ed115767b609a9331d16c2af2f86a8e0f0d1ed046130afa9b8055317ef4ce4362618d5b8c64c55e6e501c449f54947988c4046cab90397dda7e8d13d0c7eb11171caa2d822638349d10bec4224796154d7d3c55c72aaf435e29fdca1f89f1e03accaca461a28f008a97c4e38d76a9b955e931598a3f57c8bf317c4e2e379a1c91695dbed1e56516820d314a314e6dc98a58586b39d)))))))
(br 190
(br 85
(pk 6 19 0xccc5ce173f2b89146c3edb54da517da470688b06fb13b8e9e6a551ab8349e2dd18ea4f3dda5711dd027791ff4116b)
(br 95
(pk 9 32 0x257687ee398f7cac7df6cf31c54123976adc8a5f3127f115171c51e2b89a00b2326edf97e6624df84e8c4f6b2fc66c19128149669482f992b22bb5463314adf641fb18f215724c6d960c65e6af1c6e3a7fae18c85ee71f422d792bf09995da9b4653f0c727060718eaa0899a846466038e34fc94266b9b23cbba30fdb2f301c944e01cccaa4b32855df0fc3ecf0adb84c0b09a110e8f7e212b00545e655dd106b654167186343a3bd6390fa0ebf08abe3c874b1084c528f1533c05895e4d156d8acdb01259b71e4896e439e1538c9ca33f381af8bf1f54c725f213311c475531b8bfb9a7980e4d07cbedf9d5da3c8e4bf8339cbb106b6d6c70ce75b2038be2f99a6deb396b98d5e159fe6937fa35a160c9f1611ff49db732345d6b28dfab5832443f1e40722edc63e7871bd61f956bf4b15b3ad83f7e4acf35d2cc67542754075bbed83292789f8fbdcc6dc27126681478ce9)
(pk 8 43 0x22f6b17714a31639252aba0b890f91dcec19173a488e32731c55cf09d9e3f3ac274ec79ce964ddfcc1b0d759e8f5fcd28aac8f65568d23c6df20dbb4eae357138ed319de672ac6ff7eca36660dee0246e5e2ed1e9dcd39e88cd01d36bf1a2213aa83fc3b736c3224ebf7d99b07278d04ab5361b5bd12accd4b09be44b2b4bcf767acdad020fe12fc65c21f9ad862b1e56e11225360fdfc4ecf40a2cbfa296c12c7c565b13868d5c222aed0ac24eae7b98df26b71c279264515d54d5e4f93df21b47b3c68c8ad85667b95671cb609a3)))
(br 170
(br 183
(pk 6 20 0x2f8b64530e0d0704d135d8588ab19a5a1cdb799384f9e4706efc559935836a2340f38a36221998b06a3f2194963633139144b13ae287b35d1370b65e0fc3db6bfbd35)
(br 85
(pk 8 30 0x55c97141771dae4a814580ebb17fec438493da8734d15690cd71566c956c4728f1e4f700bcd760a7ee8be47efca588b0f24c343a197a1ccbcca4b4a7d81ca21e38f743e42bd0492d0e0b92a7e0fd2363f5567da1a3944865f1a60dc55991c72ef83c86f90d01d7a220b37d956561e42d2e3a4bb449bbbdc19768ab4037c9393f90c1ebb0d2554a2dcaf927c4da21316c2d81c4e6616c17716f7f43f0f41db2297ad529d5691566bb3efbe978e431c1f382e038b6f943b1d857f47aa80fa56d84c346c4a3305845db8471b8e19a19868caab3114b64713db97ad614b5)
(pk 9 30 0x3e0cb0b4948064a36d71cab5765bafc6c0705cbed11e51e8b1cab44fcc1fc31246f3cd65d1a2b43988cc4338e6198c90fa0709e7915a9ddf06b5afe2d8090a67e471f19aed0e3907d8a7434637526fc3eaddc71b17ef707d8eed6e57f4e8ca2e5e352494edd189c207f5c747b5458e495a476df996cb0d669226e979ac5b3f46c793dc456e36c2b330bdd6d764727d1ec36e4036d84484aa094389c56455d3119b285b0f7caf43942dfd8ac1b5f238d8475e380e7dcfd1ed73ed7c6cd44fe60d8d45a04866b3119a58fd04b2d87dd04b08cb0caaa6e6be626e5d290acd4044b5d6531439741ffd15883f35587993a1ff5459e0f7686c5b2abdc6a7590c43290d83d7c0f2ee4a2fe4ba515d614fcca7ea392c1771ccfe60a689883c0e5faf89864684bfb2ad8227268944c1b7629bd06192365b23a1d9e27317c9f37a1a554090cf2176260a7fae3b5c1776a7f1ee34aa5f22516d94383)))
(br 85
(pk 6 23 0x478ef957b452d7f40704b5c84be9f6ca271946e4d5260c977a5eb583680745929ac3c2ff989c445b1ad1add2f)
(br 175
(br 95
(br 151
(pk 9 31 0xc18d622aaa4dfaeb67a80bc021c77655b1701c910f929d46fc49a4ca7c193a8f2449d4d2ad884dbb2acbb5e2e5097576e579abcab51b717ec4a93abe1c6c193a39288931ca235a538d862b5d5b9880fd513761a3d461f2cb15aeadc4c5275826419c9e602315f89d3479b1af847f3af115b203a7f4daaf35a7e3ad7edf17debd704c4d8b4228a3b0c84262b73b4adc7ee52e8044e9d2fb949a3aebe1c514ad7499e3e642e50fdfa5f55ed822319d5925d60e4d1c1103a6c7a93b0e7b9751c9d552104eec3ed6247b49da300aec7946d0f43eed15a8dc4b06aa9d86eaa6c94c08ce93e14c1302f0c6228b9465400e7576dc0fddbcc94be8866efc4ea1d1cedbb712c30535187adc8ac958ba2944857c4ef9b8922bb50e8a74fc8b9949f61b0601579e603046e9097c9c475107ec1c1914be9373aeaac6b51977b60e1651998914b0efc1e4807e2421928e01c7e01d5496d2ed25108a5447f3c1f49847715a08efb13ddce725d427edbe21af3d4476b9223df9c79b4eb6bf24b17e90a507284c73c2fa53b92c45f9eb9174753)
(pk 8 25 0x2715927b66d9b6be6d8f463764dc93eb36cbbbfba4993b0ebf54976ed9108bcd94bf32abde65f85394e04d88caeaac5f19292e8c70566489920390cca5500f06be8652c312513fe994aa5f48974c4be928adca4b5d996a613ae8bf0ee39887c965f73c626649df909561331b6c9baeaa5c72ef997eca5fb5916643f3f55493290f97e07739297da22884de6525f45d19f662fd4951a2db6cf35b487c96038cc63ce7b844f20568c83318a5b6af9232211f956437e9adb273a50ac594744924ee561a3de655b7))
(pk 8 25 0x1c75f97efd631e4be4a512299221f47fdaec32d1ea8dabc9f2ac1e40725258793adc6ca0e9d5d2687daf1c6a99763c8fbd2fff4a2cf4a5f126fd2fec80e9fc95c523afc3ecf9241d1ea9a593be7344fd7e6b01cc6923924507608d91e4ef11512e74be66adfe57656071a0e27ee8abb46dcebf5c71f917a26d9384f865148845d9a9816a9dde68be36bd191117d9e2a7df1d7abfa320ebaf776a6c56c5d24724b0f91cd6bf9b7ce111fa5f9353045ce454a007da11c3095adfa1e4e51a37cab465f7162a9565f45b0d766c84dd971d16499c64abb0fd9f9a6ca4c66744dc307e1e6da2d912a92afd7f1c67dc9af6e8beafad2712c67e45383))
(pk 9 33 0xf717eea12ffb55a6317d77c7932fc12cf56a192cba0171d9ebb53700d8867ae453322b114ceaad2b76b3c5fbad926b6936be0c49926be631520c127b8cb3cbf5d678ae0cc1a4c07fa4b0ad8b5c2c630ca4ff4c4a40700ee39e45da2cf576956d7931901cf715cd8876e0c79dc77699afe8c936b012f5d192947c776908f82fcadb2452515df6ad313268dad7c18aa892cbf4300c795b81266ed4d946ed039fb7484d6bea3fbf74837d4033bc1c4726fa2fea77129b227f5b24deb8bf45bb739aebfcf2fccc56df915a9dce4b5167b5d76f70afba7ba06bb79b0dd6e4c34ddbf4dafd20cbec19124b5bf697f462f9e4d76b08e1557dd5db0d1e5988a6c4b36a17145f6ddbe2ea16c92a3d46ed61916dc79798e47cf5c597633038e5bf268abf42a5f19a579975ac04a9977ccb8aeadeec7951f1c558bfae6bb5adf768e5fa79a8efca402d56fd33a8a527d869b49b8e00f5ac32a138f9c58f0e6dc55a5a1ca6ec48900e7938fb25fcda1073fa13cedf2b62dae5f63cd)))))))))))
(br 122
(br 139
(br 155
(pk 8 30 0xf9761ef92841e396f755b22dbaff192285bc967b8a34ef1e4572ae7ab72d3aff76b6b8acf4b9223e0d3925fc709af20f26cc9240eb52584d356d4a0576e6a294b8f807fc425db6b72c7f5c4570c809a91ff4357e8ae77bbe4a48a392d7f71c260e999d1c7bb26c4379abec977402f31b83cada8734fd06ebad721078aebfb8e4a9fb3e7bb789ad24f8e59e27f989ad5c70da5e7b83c0b99b6842d7fc19b6ce87ef883edaff69d3f3bc041bc984897b6de62d0fa749b75fe324f92d6ecdaf)
(br 160
(br 165
(pk 6 18 0x19cc47731cea0167c2731089909c65869f95d7adc0b6acf03ad4e3bb2f40233d7aa76cbd23b04db318755801bd1b8a4b7f31a8484f8442bd579889dbc1bd1)
(br 85
(pk 6 27 0x470a64e0e2341a940dc3f7cf7068dd2e0d8f914af8106c29df67114c5d401d2b756a6d44cdb32759a62fb67f8e4f1143d840120c9ef36107adc24fb1135)
(pk 9 39 0x2ffec8a6309ef59409eed1da9c8a750ba399e9392c7754df97f4195e0243f7c41a56459f21c4e3a13db90e361c92cfc12e1c8ecfbceeed97e3e34ce176052423ce81634659390df822ce2edf80c9fad0af4dbdc36110e34036d90adcc74fcc84779832eefdb6d6e32c37e5defb0c2223ba85dbbbf03dc9da4c7bf3a8dcc7e6c2c3cf2290e3744bb27475c7252286d441dbd5d0fb72c4bb23a68d3dccab3008e43143fa81bb195bb6d853f7dc9615f3e03ec49f76a905d3f614ba24107ec6456b767fccfbd11e601613ef284ef7d3ac67c1fa2c2db59dd7dc9611194febefc6e576fd9db245176ecc4878e630dda8943c0fdf91dc72591584648434c66ccf8d21acf6453f67d377ef36c94566cffe835b2d30a7b93a2714f5e26567dca1d471bdd98894e40243dfcbf67ed98c9de39144222c2bdcd1083ac4a4bd27c65c55fd36b36167c522779adc24bb025e62714b22c192a26724a13ce7e798798b7812875f9abec1e1a7993ae906cd510de133620fc41d6210656a376ab)))
(br 165
(pk 9 25 0x19345abf1888b8e1351cab4bc55ed959828a0ef696d296933abc9d2d8246a373f4eab8a74876d8d02fb5f7bd2f5761afbabd6fe679af70897f9bb5c7355d91cce455e89d82629b5b86b7bf5a96c8300adaf14d89d843e37f1da6b57e71e7427971de97254d91d36b48053a6713bf43e1209daa6db6290f9564e2095b6dc2ddadda68563613af43536dcc385ddbb6c4dda8563ac1616e4520eb789cdb5590f6d0d8257ac4c837378ad86bb17f6d5da6c376e97bee5b456c47eae2261bc3827822eda98a689a20f6c74979f865a1c9c5db10dc53912dabb4386df7314dee4670dcc4121ad789d76e3a1fc9e295b49a273a5795e3b7a1a99f76c4ab5e8d189df877dda4476ab3610884e1fb7074e3074a46707d88486e5a84bd0b637def997b0e4d07589da125e8de4c1bd1)
(br 85
(pk 8 35 0xab0d8f25f43efdbd0933acc4e4a9e653dc377d8756eaf56a884648943cc677a6c6a5e8499c1e813bd3fd22f58abcc685ef8aebf89d923418bf4bd5597ba705c4d4a0dd99adb53d3f72b6c261afb3bcc61d57a1086f49aa93bc95ca9fb3edb15cab408698c26af5fd45361d2dadb2ac5740afea263acd5e630987536f78713e5c5d62fd4bd3af359b0b9d52d27798d029b1d5ce1eed568aebfa5cb6cd)
(br 95
(pk 9 34 0x1480616d7d77df71c90adceb4fe3b9564b3bdca120fddb6cb726c3a7e650ac9a3aaf13992cccf93740176d6464948676d9f72bccef20c949a9fabf08646da4a7e1d2b5dfd3f7648a7556b090ec685d243856cfbcd911957dd8a484ab4bc08c7262482ed4e12ad77cef21498dc975b87c85263cb3ebb20cca9faeabc7767f1cf32697e3ac2d91938ac61b957f638efd9287678f2b75782d3f5d216f0f32da12375d98d755e422fb7f24bfcf4fdc7d716d18dae5207f42a5c8332bb5d5f81c5b46ee77e845d6d9e5d1f249924a283f2ed2fb98fb44b871a682c96fb05bb72ad099cba65bc4eb7980426f6dbf2ef680e29378bf4d620b76e8a9fb0b65c70dc4d9a4b8fb48c98ac38e489d922915adc3dbaef98edb13b26db6276a51fa85472fae24f727c3732ca70f84eb12548992156e9e55926659a484ab1c8cb34a292c3e117392e688e1122addce73929911f340e499895f76fb7580a649353f099962d39d5a55e0b76b8eba439e11c7375bc69745dfebee4f956efa39d4ce32daed9228c92637318456e6f4fc0766d1)
(pk 8 35 0x68a43d27c1e279900c4fc32059566c2fb84aed73b4e783e88ed323a23c99443a750d8ca4ddf6924c47a33afb837b3318cb00b093e0187a29329bfec32a2929300c3d318f2293293fe21fa9a27e280fff54fe59a259f00c7190b02db14a6df70dbf608f2134f27d5e37c9994c7f6bbb43d15d5e930f0d9036ee5ba0964a4c5dc9239dbfa6327bc4836ba7e3181c9c13fb8d00bbe8161bd1764abd02a2964d95f7a935580dc9ceb31d7efb92d3a337a6197f45360f01c34c714a787aaf217b0bc45bb68de1abc95d25995b93f52866dcbf2724aad36c3217a7e122ee8abcde1b3491e4c930f0f46f655b92664eb127a493ed73b3c72fd288f9de4aefa5ceb9fbc492cec22d974278e5dcd))))))
(br 133
(br 151
(br 89
(pk 2 2 0x2ec4e8f)
(br 120
(pk 9 32 0x16e674befcd63bdc5217b05a7254b857b1d2fbd0a55d2059af7267f6b9cbf1a7bd0ad44e04fa71e41733c7cea2b252388eef6b19b9d770fa341b0af59ef56dd6eccfa838e56e63ffad757f33f4e13a59950a7505c07f778ab9779e75330cf539777715df8ca1fd707d3fb3caf4abb8368f244b9eda5db4ed75506baf87107afb68419aac78f9b0494ef3df3f6d8ccab10a268a1d9f72855883450ee567d67762ae265734e779d45a2bbc4ab5dde90bf50f7a21a395b5df35ccccfba6db51abacb3875e834067ac857b3d9317655ceae5d9672e4be6c1a22b352cd2c8575a53b9426db5e81c678f8d44f49c3ed4e20bde4398acf9d6f3af21dea159ab6d56f16b22887be5ef6a4c42665d03aa604716fc1754b4eefb04ef216d9ad5e35c384c67b68f2551ae4d864ef98661de73cd2c77dac345a03de96f778f)
(pk 8 40 0xc383ea949c71b29afe63bbec178f988e24b66558053f3190b8e87a2335ddae2fe8b17319445da3b9402f3fd1e48af5704ebbbea01bb79914263ba528f15c497f2e41751ab4973942887bf5def98c6be3b4f9e13a56ca5d5aa915d9f09b05caba51f369eed864b428041233318878e94fa4ef6b9a95ebf62ed73bc8a398f9d0c71e55d66455ddaee76967948164e998516b428ecf1a5f86a7566488a5df19a1d455433e1c4ee5225a9c3ead09aeefcd56d2afd608fa5acab518350b8f198d2d16c4767a7ecf84c56d7ed2bf92d0e011981ccf198e64c8f77ddae77eb4b72135b4ced3994ef5bec895629168246603aeef44fd1e55b5bcdb212daa752697afe2d7991f457e34ef04aefb60c5798b6bdb69f8244a8f1d67cab81)))
(br 155
(br 156
(pk 7 21 0x95dfa616f13382566bf351995c9eb8aeab4d3ae35329dec30f86a680f43ce6b8ae32b8fd96fc71095a12b1497f1c795d738942dbc4f1a85ae95f76b8b5cef696d93adb619ab53bfc6434796f30fc46a131e93)
(br 146
(pk 8 26 0x37b29365df637d524705ae80fe71c8cd295acfe399fae14a107f72db2ac75d3108d3be2ac573d43a6799becbb763e5f447395f9e7a9cc488efb350fbcc96bf9defd5df397f23d6ab4cadebb0a4cc436e682e70178de9c4d5e2fb2dce325e726245a34badb7e91d5ba434edb9ec5d5a44b6de655fd497aeceb71cce1f0f55e2d27c2d3304a3d6f463d6de676792a7f1c83899ff55da5c8ea378990a57625e644bc1af7d8521982e5f6d7d4ad55f1469e083beb2a5bdb64bf98357e45c5a8f4492ebb79904209e653c5d70cc1f350b2393eaf4ebd6489576d87536480b1e666b472de57b509bc4ad9f89506578099d66fa8b49db7738cc6f8f0eb61c93516b724b6d34f043327e3d312090e879b6a17d8c36f7dadcce6a09608cdce4aab02d6e8f4dff)
(pk 9 34 0xadd315ada6719b4b9c9f259ded70ec92adb977c923ec32fd291d6e253adb255e3337b49282e1fc124862e9816ec059335078cf5fc9b6e7874abb96e9992c1fc32396f66496519dde2ad2b222d2ea5f76696f6d83e65d316d5fb4db63e4a2a72fae734dbcb6bdc6f471287859ca0520d29c5a5b74d8616dda7adb50434d21f6a0cc7d7e6a0f52ccaeb1aa48164c19cb87bfe24b3c1e1d2505d7e6386b0da4773bc9f7accd35083a336190632c266a0ea12ac021a75bfd262dfb1bc4fb68ae36f6957b8ed4e010f9356dbf6bbc5f679a5a4c363c153a6c17d4f592dc965b5d9f09875e6ef8e49a65618aeea3c66252116b0fede21aff499be74975faec964a64d337868b49f619abfe7e2fcca48c16f19354ba5e2d5593435ff69b722bb489a4a0bb3ed332d72eb48ccf725b5dfa696a0b9293db9168ca107975a61d4bdb9254792c9b7e2fca45b7fb689755a3d3f778161925497e92e8307b7b5d7471bc49a478c92b5da8df3f12aafcc165e7db64c8f0a53d0eb65ef245f57fbcc394f1bf73248367c1e933bdb69f91cf233c9648b6dced32b42e4906d3afe9f9941ebf3bd268f0109)))
(br 99
(pk 6 20 0xab7abd59aedf8347582f7c92f5acbd0f6147a041df7b7b3e131c6b777cceba8f69a5e740dbddb19ede054f2684e5a013551)
(br 85
(pk 1 0 0xbd)
(br 159
(pk 8 28 0xab04f86ef84d3f328cd1e13a746a8ae91ece7faada847a2ed2afcc2d89c9f6198ea21a55d848ebd4395576da114f3c6f82ea92282cd55fd5c76d32b0cab13b729d075de41ab4241b76bf2bc57906cf21a292e75b49c56e527c3d67db613b284c87568e907c336fbe391542677bbe9d6a5f8ef56b9db26b3dd864fda108e8d5875e5b5e84e8755cf57ac2dcb0cd55d9ac172ee14ef4ea7ecf8937a33af5484de60997b8fe4e78ec93d57b509c3c49f30397b1e79906effd841d16b89c7421921966b32b3c77bf6cbcc4e6aa955dd05)
(br 87
(pk 5 23 0x21c335be61ebb5efff6f15d7f017815c76995ad4ff3c9348403c91c683bc44e1f)
(br 141
(pk 7 31 0x30e99d582ed0f575c743ada97bbed701d7ac5c7909c1403243e17e66939e3cb175e91d08bb2fd56664f80405b69773f04a1da6f3d2690f2f60405e70ccd53cd602d18663fdbd6d0e80c02751399d0715cd36576bed6e1582b5c3d353207dfca34d)
(br 119
(pk 7 32 0x17f7aff13ae57daed9f2ad7a5dc26709df89d0762eed197f8f26527cd5660a42b14120297e610160ea356ff8068b48c8ab0928c9fb68420aff7dde8ea7be4939fe346aff4f3ed47ade79fe1e0281c865c14c774fdb20baa5c569cef6b98d246f8ae4abfbb4797eb8ed27a914070d13ac504db8b7350559af554ff6f)
(pk 9 37 0x15d2469f6048d1adb159f2ad36bf426d36f5b8aaad73a5d060a362afc8afb6e7ccab09b4d6ede34bf0980bd6e0b870ca4b51ea3d058b45f77ee7f35b5ca0143b3e5584c3d69f69478e059c60f946b5253ae7c23af89769a17e8ae7268f2e3d1008755eb76162e3207e98f4096292ede3cb174212e8328d6f9956cfb9497e7353f693402b68495a1b7a06ace7e8135efff8fb5b48977d779eb70ea7edc87d5e3201f09a6161b4661051e605ff3fcc914cf920923b72ce24bb413e68f2699c26016127d6e87599ab4d9456976dccbb4e0bb5d2529dd53b2fcf4d3a55d3f2281489609561d00adaaf3ef0aff444ba148ac11c82efaa3c857f43ab4269ec3ce2b0c3458ecf80457e7e9ada135d8b8dca870b07aa56ed265ba49270ad63bf5f571cd6b76115b15c6436fc8472d2635fdda4a35afd851f7a38b46fd56b8ebf8e4790f92bb4c6c5da48a32bd922fcd64fa8b7a48049a0547adccea3753fc3caf7fd99474c8f15c944eba47092e9289c3eca6bef)))))))))
(br 121
(br 104
(pk 9 33 0x146660f4cdab5c033126aadd0f3a9789c2ba7d7f0b73651e08326697bfd0e6b421d479342bc2107ccd3bd1a64705335b7a14795b8757f739353aa3ba210b18c3ad4e4a877544dc164d5d59814ccc7e8c866fdaa6dfec133c7c33bf87433851f46dc93b7a97b12f52c69d30f2ccb40a50882f10f44f3216a599ec74c30404ac96ab268573a3119dd07b3e8f13c57844b6f1bc6456bac2fff30cc746c428c70ed22b05d522b8369eed4be83e4c27e743697955362a5e6d49d6fd318e08d43a8a354d17fc58f1a4ac3c09e53251caae39297e9b5b914362085316593735c749d5fa110e938a4a64928d3cf221690f11dbee8bba65d4205a6b4989712979eeff379ae786f6a9789fd3079a61d6a767b16713205a584f2fc85febf9eb252ec1129aa55a6fb3c4b27f53814cb775b1241f4924bf32a92b89fb9074ce9d5bb781d9d4a0f3492aa8194f2bd326c43fe5a66077cc294232199d55cdc90b49be4eee07a3e1d2ab8e9e8064a0d6cdb922e55c36d23eea92cfd937e0b4e89c64de4f98a4c660f31d102d7e33cd)
(br 82
(pk 4 8 0x757772af529ceb1693c29f3)
(br 102
(pk 9 24 0x3decf3de637a933197a96bacd3fc42453418ce66fd369249933327f1b0011be37ea727d365266fd259764db663770ccc744c12ea0cc7e600b54cd2d136bf3151f7bfcbd6f137354c6ba27871a875b5bb93e2d00a5ec30cb74022b67b6ceb61e0a6c3e06ffd7e92655dd364f99829c162351993e015d0dd1d31749f5bb539291c96637732ed3bcd69b1074692bb9d6936d98b536c7466a8ccad575821d194d86d247c41f986744c68718bcd0e9b0eb348526ba33bd1379a5a306eed517d3fccd46fd07afcd4ca2706edc564f837e62d6d8de216a3316ddc41cd982c4650dd12c501d3c6d0cc43774087a378d5a9c4fddc6f874cc298bb7751a3924ae4b2fef456dee197abb2613d07450e2d2c54bb103c9346330cef44336a4c26f77354d32d79bac6a31b15e8b69307b5de79a89)
(pk 9 39 0x51b352614f991cf32eed920cd5b6e75f9aa71cc78748ec14fc416ba15dbe7744b7a19ad03d158619cf16cd7933b7fdbc5a4f97a962fdef41b5ddaa90fa5d4574d49ccf49bac471907afecf25631274436020ad7acfb8e6aa3678c83d74de35928d9d6fff78837f8ca8cd54529e5d270e5dc43dd23a8cd51ebbf280cf2f99efa4b355bde2a300fe93eb70a68a9b9c5630f97aeb16bfc9327925f8bfbd6f16aeecf43a7867a249bb998d54febf8cb4e9ca065073b9e693cb0ccf8d6da71078272cfccf6a99814dd559a8df8795d516a519b06d77195458627353217f660ba39e51850833644944f24f464b34fe8b0ca27929f318366320825fc6f04eae4fe62a5391ada79474b4e19ed330a2e3d99e7cc51cff7e470830d99a7ed723aceee0799202d391c8aff5687a6b00d36bf159953fbd106bf72b3898c169b6a0d8ca7ede3506e88a4d5619bf6c4b513544bac8503a606c0416d9a6822ba7e625daff2919b52fc0600deb3e7ea783dbb9a703652a383a644aea53b1))))
(br 109
(br 120
(br 114
(pk 8 29 0xe30d137bcca97bc53f61afe0f27dcacfbfc3a00c42265fbbe4db292115186cab11ccf2bc2d6665372de778ef21136cc99ca1b812789f9f108b6d399d5ecd5583d47744bcab0f49f2a9767e4f13b79753d2789826fae9c1d09e699c9d2d02ebc55abc6c93cfde84d8759f3bde3764c1e58aab608e3257fa7e37a05628999caa1151958133be5ed29f881cf32ddf2a9775c9bf799508d4822b9577898655f04348b9412eaacc31d72b3f9a758ad247c1327b7a55abcceb7212abc422a30f86c71991bd5e087357f9d3c47465a05460f7d86c9e248d6f16b0d67741db7cbaab3acab8e3338655582ffa2d3)
(br 104
(pk 7 29 0x6dd10b75a4ce4fb5ceb678350bbe9bfb83de2b3af7291d9eb35f9098dae17b0bcb6b69fcab9d6f12f5ee58a0793169e2e56a1151884931a0397fae9725cd2bccd1ab82844dc9294cdf1215bcce758b41eab13d216a89845cd03dbc22366084edd9f33eb309b498c5a4fa5e0f339aab75786e3c4bdbcc857e6a5e4f0d83c41ba78d993e6f197fac53accec116d1)
(br 94
(pk 8 28 0x33c8a9b4b3bf709f170ea5f7a812ed10add633e4c72912f7725e879df8f1efa703ecc3ee9193bf0f88e5b28e1966a23606ee89d2c7def74d4632111157e1315aeb53eece5f83deb26ef4225aed3a718a35de97bdf113ef23a1114ccb4bc43745b33afd564bf3e27f5ea13dff77581f476b99c67758365b08b0c6595c854a7a74290b03ee31ad7e0fe2e894c96477dd866a9b5eafe3e67139892a72e8ebb339e5eef83e7599ddfcf017afe3afeec3b89aeaa2597f2f6b8d0d6852e779dc60199d9f2516d7f3a42c98475fefc4b0a970d6ba28682ea894c058d9d61dd6daccab3accf4481a31abded70fb27b21583406cfbaa77ef44a65d77197b863502f4e87a4ed151a5e4b0d957245b98fcd)
(pk 8 33 0x38a8121491066f44a5cd5537511b2d2ed50d05d2e9f92aebc44b97a15526a26452f41fc6fb571df2669fdc649f140d13d910b8a7935d3d01d9af169c3e4be528258abf2586c039053af12acce272521922fd9f6f2443ef139c03cd2ae72a5add4de3c41aed112c4326ff37b95466696c363964c2697251be3d3a4b0f8834209e7115746e841669c5850f86cef25190990de98a3a2eb3edea21127f2ad250b26789e471882e29558c258e91f9a6a7151263394b14aa35bcb14a37484aa9f99d9a5db33c5a91f6e2bbf33e792f574c64182e9e80ed76689b9aa9f95484572638c27b6668c5107ca6334153728221db67158ae28ca8a499a4dca3e2cf90a779beb3485b64fc9ca70b5d634e8495c54993eb31689b84de4b3ef1537513adb663fb9f7d3))))
(br 105
(pk 7 26 0x6db631012837e5b4eb6d9577a0f10ff886c55184f57546655bb16ace9065daf106b683dfeb7258b42601578ad5bf716637a53f1541675bfd9efbb8a4751ac55faee8803bd8380a5eeaa6c2bbf4f5b90057e62414c4c3d7153ac4ca00aac1bc367b948327d5e4fe899157026795663b64f777d2f54a5d0241ab48e117fb4afd5e5b04d6d2ed7b5)
(br 95
(br 151
(pk 8 36 0x186499b70fecf0d6262aa4c065f57e0ea280e1151ce95fd7245def39d2c6926a0974cb10db5f524caea20893d2890b7f44d053650594d294df7d23f89b894dd5788b4ca2b88377de87f3acbb52b7d1c1d715b2aff5837959f02c4c0b93598696b7e8b65537d5fbaad387a848a07d0bef63841faacceb43fadf61b3e1349e79237649b3c040d0fbbf7481b6b95bbb5faa375b06a7f78ade2ee28d5cd6d74754a5e6c477a80e01d15265d12f446a4c4a77e4e929d5e8e05e3f66cc751a77a08baaa0dbf22a8d269b053f59173de966db12fd231e3298867aea895141d62dbbafaa7ec3259efad93ad9f81)
(pk 8 40 0x759ead69e4dfaed353d7bd368f549950aed3eee93e3463ae6db580e75b959f2fddb260758ecb48c53c931d7249ef780946f1130e7678e58afdf6323547fc5d939f92926bbe399e5d91e4a121554b7d3a7bafd664e068eb7871c3a4f2820d20a5cd97facf90a658a4c84aa5493924f2d26f3dcbbb2b7b681d4292a48d2252eb77bdfb5e38f261df276283cdd9242b124c09ae850de77692add2efd27bde8a1276f93c075b4d6ba26a360bdd72505b6976c8045710a65936dc92d80768a06fdaeb15244a7a28f1ae389a5b22d1abc565513b4908c8f8f1491ab9d726c64b2ec32bb1a44b8e5da11e5ca635b41d137bc8318cfc4e5525b4abc5b11))
(pk 9 32 0x5d158aea20b61bb45a1ad46ebc53f3167c44a202e3822cf5faad7640956578b6ec024e6c98e3f3524bf67d1bec7edf990443dffef00476d9f7734c5ffef18c9138f266dd93efb9c62d9bc66a3cceff0e92fde652bfee4fb0c6c9565ddb1c69f8963abb13fbc9f31df7199b3ef24fd7df9c4b5db10d68507bffded232bf7dc06f4bf7dc4cbd49933ecbd55afc6f9d13aa56e5f8b47dd375ec327d24decf78a7ead67c920247b119a966f138e93b7f7a313210de8784e93b3e8f00deb6ffcba62223376c02a37d9bc4eba32abf79f723d2445cecf5fbecdf44bd1324c9a5c68d26bbf618d736fa82ea91753b5ea2fabc5f61105cde94a2920f599bc649a8f67f7261cfcc4cd18dedd87d2508bd6fd1a4a766929ac4acdaf632759bc77f8679bdc7f785aac84db1327e6f5516c6cbb6da8acd6e51fd92c9f2adf71397e225d96cde9e335fb7a2da8b486c236d))))
(br 97
(br 169
(pk 7 22 0xa4bb6d00a7ef792d5e55886ecbb1b7985a430221d323c8f0b3790d8a58aed71c84cef7991aed30b379de9fb6d0b2269a5bcc5abb2db1e6df3934196980b1bbaa8d35558b440b6d956a28159b3f344e2fd7755ada32227f9bcb64084fa4a39e168d22edb15a3c9e13edabbbb95fa667997f8646cb14baaade632e889025b05)
(br 209
(br 151
(pk 8 30 0x2e9149d23c2745518f1a1e859a0dd8d70847bcdadd94e488471ac64798a06aeb52923c4d7f33e041aab1684436fb92d662b19c26cf92c7255a53b5c6f8b96c8a4360b40afea35b4074b99891624b974135c5ba2d6a638c560a5e1b4e85dd98acc6291158166621cf25866ab23e8eee2ac2297318e32ef1ebab36140abdef73ed8612716bb7de0392d6d338ad0248aeedbd228c4eed1a8f5fd9f33beeb319c4ec14bc34c705accca2d2fd2baa4bd56225559f330a407259d16d211f67cd53f2589d763ce892c3d211a7189147a5c3626478a4abba12dd86c96f582d5ea2558a41f9f9663343020cdd509a14e9668e56db05)
(br 101
(pk 4 11 0x1ef7e0579a04d632b35d678cdf7)
(pk 9 35 0x16282d354ed18e326814a34ebfc5ac36d0ebcd5e67b5c9ebf76bde0579914cad359aedd835b1556b30b0e39b25925d31bf8ab07daa13b55455c086384130e80e38c5769956052eebd74cccfdb2ee9156ccc36d7bc22f31b02c343e110d9ad1174ce3c0067e4d614e8a43adb62e2abd628363c0af7bcd456d4d990ccc52c51bf318b5a5fe33478cb383ec4632efbaccd5d507115b5e45a4fb483dff02834c4ce49af36316b5f8c472d04158d4bc9f25ce835ee0d419a73f275ae41b38974bd389a63d20dc73dcd6bf322be7e0179b1fd7105aa8aa134e87c96bf93dfa63a6dce427b8b40a09aacfd1d7dd66af798d884279a996ed6fb041a1601622ed8cfc6b7e0e94922db57acdf725ac579a6800e5f9e16954d69d0293d0715cce6a16b3239257eb15a64a63a6c348e736d026c63c312ad6d69845667a99c034712c2c66d20d19989ab4cf51f3cc6c496991c957e9b598147c726b35cf06ef241c3e4b0f49f2fb1e79eddd01dbb1d69ae557bccc155b6dfb2429053f63c5fc900d666a8fb69761b4bff8ab71cd664333fa3bb8d320dae1f77c3a6731a49173d5da0199518b5361159afd5ef302ada5b)))
(br 179
(br 141
(pk 6 15 0x1021d2ad3d8bccf73d5245dd31b24afe8c4e0dd984db4e8dda1b623e0d93fd357956275187c15865b734d34b)
(pk 9 36 0x6b25b74655a058245610f9d62bb104efcbb9fb4c6202632571d8600928aebf67d7f7bc9f0e935a5cac2e3a499abc62aaf3156810502edab30c98b78bb6205829343a84629601497496b46318159b6ddf69869466bf7141f3259865ebfb49bcaa424fdd2e81b755500569ba8da569ddf189c97434ee0b81aabaee710f1da41a0fdd4f897250aee297de82d3b4beb2417b146198cbc0af35fd740335b889f199b2edf8d5669d2257f27c1fba5f536d61aa70d92ef98ec7f5c57e01acd365f41f7a8c576910b248e5cefd036482d2e4db157177cef4d9ac957e8e0c9c836aae3ac527c16225afaa3ab9caa2aff7fcbb0cc0a4a4bb15ee4d8e5334d92232e70291d66c17dcd49a5db118bac7957975572438d3ce54ef1d3fa3bb839622ee8dff7737b5c9266b8bb48a636716d33354ebde5facd2f27d87a6199906b7816c667a2271088a02d15d67dca0126886daf3bf014a4f3553180a3442e2674edbfb6cbbb32ff08edf7b1005f7e2731f54f39781f4bd0a76ee615142b9da76dbcc26b6b5c340b46015098b0a7545d55fdac029984d744e637d4c50207cd))
(br 189
(pk 9 28 0x7f8d89fa783a0a02fbc638d016fe0d8f0891b5fa3c34c7ff0ee32d7ede4ccbbb32e9178e19db4ff4240e9985545db132abdef02bcd6d2acc97efba38bbc3a45f89a85ef1ae12280bd24c3f76b9f71e827758955e60559ada222a86d669faec0a7df4c6466b69ad111e3619629608b386705db4644d3906adac881566af8f79bde6a34ceb146b744a663a6d0d50858ae799e4558f11e9f461cae86d02dea5d05bb19cc42b8298ef32382c340b290f5224b08588b5e60520c3921b14ff493d59cafa3558ab0a47a8f0eb95e6af20c0bb671cb14684bbf6e2db05dfeab5da12502ebcaa0f67ec7f20c1eb1fcc92fa3d336c9a215547bdcaf73a6c3a31bb02bcc629a922aa24018f599e64fba6db58ab6d1bbb97e4e2796cbb47a6cbf5115c89c8e27a8ac692d797dc36e722844bb059eb1a4da39292cab31cd77709b9725bbdfca25d7289c0205b55784eedf72ac364b15f9944261d57bcdcfb60ae8e2731cd611c2238a5da354581122f30dd231c3441f3b4b0d366b2384f748167caf8f5100d3f6a51fb9a49151b311c7a408d8ebd702c440b4d9aeeedb05cd)
(pk 9 36 0x1cf7f4781562b4c570d3791c84ff113bc1b5569358d3a15d0031ec4ab774091e0eb12ef1e492484073bdfece2702d466d8a5453aaf7dd1d665d888ac721369310141b1e910e4cc6b8126f0e689ee54daf5aa4cac13d6fdae2bdd9249aba4f4a715d846b76c4b170cbbb324ac5b681a2902926c515e8ccc2913edaaf598cdffa62291e04c33f06e91ef1d58a55b5d6d3228cbbfec94fcef5c4f56905a040742b397f30ddb4c656d2ac441abf4b30988574ed8bf71b6c5bc07a65fe0bbde4f4d934168f338322ba298e2a703f82ec7fbfbbbeeb8a50cd777b8651e26b1028c74c39ff3ddf719a15855469d8afbb49bcf533d11ee4e4dafe513de1b1e16b30693b484ca2bba44c405db158f5af291332ec678433fa97e4581cde2805844ab1a8e2b5992da6c2fbb891c9ee6f19872ba36d29232c6136de631b212389d024b06d8b4ce719029adaeff4dafed931f14b6ed)))))
(br 137
(pk 7 33 0x4b80e85079dedb3183e36e9150aed079d694379afd3de845d0dfbc9122acebdeb8f06f7da5c715f9b369f8ca8cce92ff2a9ef6266aac9e1746eb485243e75b8a55a6f4cba2ad8fdcff35b68a3139aab43e92322d41c1eff27806343655bb)
(br 151
(br 111
(pk 2 1 0x2adc5)
(br 89
(pk 4 11 0x8a776ed361b359ee27618b4c629)
(br 182
(pk 5 21 0x12f7e4513bb5fa83b519c78b496c35fc1e35d0411c1634d71e892ad66d2cf)
(br 120
(pk 8 22 0x6e45a4a45757482d0eafd9e164ee92eafc8acf4767bc5eb2ae7b83cca42d72b9ad263441877b49ccf29bf89477655c3d17e3ace4b33d553f3ac0b3176718eca1daf0a4b566662ae57859945af194e599d507c9de67bea53917baca619a1645b2f1608a6041e37e3abacf0f5d53355acb47baa83a8cd687f2382c413734627af109ae05664e2ea929e3d0ff74ca2d1121045fca79eacc4199687f22f7401b410836d138a47cd9104141833eadda7e19d78e83d19dbe28ccdda2d758eabb506112831d122cec89945b14e79aada8ed755f540997cc910ef40bebe64ed960acc4dde27be9d655cf3059485af13338cf3339df5f7d00d1ea6eb7cab9d655a5eea92245c67dde76e46292f29db)
(pk 8 28 0x34277383b755e8111f3a54bde1dba33d343ba48a7af644ba03229e04cb7606b3eee8c38d221ea7ed457b5eabee4536725b0cab1ac8ec3789410e99c629dba4369fb05b60e98e9e88f3ab6a53a751c8fe719645d0760dd277c447018abe9619279e65152d2fdce2c15bf3f0f4dcd19872f6d92234fd81f328cd4d3b90dbc484ab4f53fb30f7a6ddb22c106f9a7e1d3adb6012ac072d13f0fb4b53bcba072a82ccc058cb3bd36974fd750751a05aada05f3a5e352d609570ce8fb655b3da586b329)))))
(br 81
(pk 6 29 0x1664f7bde776d4ab214143adcd1baa978fba38fba6337d37b4df929eeff2130998c9461e1993954db622d)
(br 159
(pk 8 22 0x13b8e333dcbec94bcca1b079553f038c9cbbba5523cf2d25fc29778ed4b1556c34fc2a9a65e1d26d8c8f656f106139e5fe324d7143bf658a6997dd9c70f3be6ce962e7aa4ac54dafcdc64d85f31751ddf4fd9ead27c49cfbb2ef22bfb0cab4267afccc6a13bd25b2f16b86d5af30cc2c018ee9b77d9e423433290cfb4554483a0f1bc16344e335371374fec50c8ccaf55769df761857d6327d86270a58636da3b58627f359aed3f2140bd63338c6327f62ed9b934aa614851a10b59e4dca386cd2470f2dbe257a53c795e0fdb1061f7491c9f1d2ed7eaf5b7bf7419211070a77a4ae87407fbbb155eab0531)
(br 101
(pk 0 0 0x0)
(br 107
(pk 5 13 0x1c74fd248aadf7b3caa32ff7eff8ca6d24ab7bd1e6b0eafc680a84f7)
(br 173
(pk 4 11 0x67e9cfc3eff27d36b683cc63331)
(br 163
(pk 7 22 0x1495e31d9fe665d31958caf01268eb75a69d3ddd5fb51bfd36ad07d16fc1e6ef39e633fcd55fe1d2ac02343c8d2e727dffd8055f1e678c635d63580c9eb4d0725bde55a3d464d0e998b36782db43df49f725ef478aa357e79807fcbf4f3ceda55f1c9e8662a9e6bc9a5b7f53adb07c751e0efd956843de020f76e789b8e373aea7f26874c376b6b1)
(pk 9 37 0xd5d00adaed6bafe13d6a177bd2e23c2af263915ce3529f302e5e9fc8941c05a4fda7ef16b8e976ab83a27ce957333f6b42ae20def271568a5a9afef3d82013de0554957608a5cecf79a3ebcab08e9a0156aa582af2ae292cb3173b3de76d2efaa5d9345590a935ead5b4c48298e13de1f74ca7eabceb00956292276efc41879ceb5bb1e56d27cab0f4bb33328b5ffc710a20d5edb07aefcc6b855c6c1304059132dfbfd7f198c557a6074ccd45a5de9b64f77f93d240e1ef34e481fcf97bf3aa6619dfc2accfb4071e6e8b4f73583c23df8d1a8cf8e0fffbbf36063e78b8fcdb66aaf73a3c66f108342f9bf53d524f6480497db4ab07df8b4bf626987bff661aafdb923b6c9a6374ab3ad6d7fafe4fc17ee67afd2402bf8660a4ccabcbbc53f7dc15b6f377caf67bbe456d72b34eaeda700e9885ef97f2ff60cc1525c57fa7e4d00abd662d77cff456dbcf9cfb814d76461d379b9d1c613316867a6f35fc1e477dbbffa157a6c6c5))))))))))))))
(br 134
(br 112
(br 155
(br 121
(pk 8 25 0x30934f7a4c5b348e26b17fa8c5655c4d3332896de171948976614984d79f104abb3d2ee56da799fba3388443ca6767a8eeb5d1c379f7f9ad256d14a5c573aedc3bf6c9e922bab4de20a51ec034fe9b594db97bd9f5d54a1fd7edb2060ba7a14e1729506fe7edf22d6e6f278f6ca0b5b4c496bba65b414da64a9f054ce1d27d85caad19aea5558d643493acc8a531149ca541dd34b897744a9f0a6da8b2e96d6b4d125355631932d)
(br 151
(pk 7 23 0x1de4b365d4b5499c5725e42cfbb108db6c526b4f4aabc972492c44b67ce82b25aa6ac1ad515e2c6bd736c66cfb72296ac3a2aba6b4d07892f77e35631576b363f8b4c17fd4566b25a1fca08a57f25af6d16e853e2505d5ebf359dead2693e31d945dbe15256716b9deab)
(pk 9 38 0xbba76e7031dc0654ce5be09267a37c97f7941644de4fbb09f36264dcda936bb6c77e7dfa40c0d6999d3d0d8ae4f1414f648b49f4bddd903e9ea75a6d769105ecb0178b49b9782c1e322bca172ea8ceb67efc13f93fcb836a17d481afee71729323f9507dd875529b4a0b5d9f21b64177edb4b74bdbe09ada1d55c49b729171b76e49f69a745a4b9526dd62ba4d6d0f5b6d78b24add52fd1486db6b7d36a2e9b81b7576d5062f2b3f5e3d877cb93d25b65d5b8af2995b2af422d10d3709f427aa4dbe6c87dee5f8d108783571f7f836874776a705c6c42ab865aa2493d0855aa50417b6a52488f15f2a75a62d2febee93e7b8c9ad4dd16966d93e2d61a6975567ea6d266b15dae77b643935b5d5277a5c35917bdb649654d10b7974fd4320bd60e53c819941e6fbf1249bfa974fe77bd61b215f8b4a896ab8376f99c5562ad6e0f47a74ab882429792c5a16924559c4d505cef645b96184d568b07a3d7e20acedf37a51ec4a6585eb5f88242b88543d3d6be985bed4e758ae3e8c9ca4d7e77a13d9ea1a6a96d38deb15078825230bda4c394a432df929e9ea1adc96f3a208034bc41b696e656084f4ccffbc1e5dbf24b0556d726ddb1)))
(br 125
(br 151
(pk 9 41 0x5e9fa6a79e9179b1e5073dcf54eace4a6d4fe6399c819711b353dea115c7d46ea47751b1707032a2bdc46fbfab7dcac88759f578a5b685463b98e40f3c33d1e4dfcbfba90bda5e83736c5cc3d24da39a58e6d95cc5fb4207253fb3edb2dc6f3d523b8f92576c5da4775489d07579d61367d56d3fa6d7eb3c683c16d9237cb7f66ec770da176854ae5b7049f0ace97163a1cab9d4521357f1c2ba7f2da1d4da3cb818b9bbd721d0ab685cab6d90a9b3768594c5be97cd80cce75b0b5d0a9d07c58ad26c96b87c8183c1761d38796bb8e8564452db4da8720627fbb42b222942b7db2218bef914cf67bbbe758d29a40c2b6f24c71dd7f15d16a37698b3da724aef5c1eef186bdc715c1e0579577256d15c173bc770eb22842694215d6c5b23141703f4e26a7c8555d6d148750fe1304d2b29d11a9c964b0b6d6e449247d8bb3d46477d44bc707b22f7b5c791dc1767c4eb167c7d618b14b541ee4f9ed23356afe0f6a720e8a229684f0aef9ed84d7af17b9ebf9eddf4f86dda42924c5a2e593)
(pk 7 35 0x1ca110d63776bd4f5862926a1dda28c901f466c8fe2967c652f43a149dbd61bfd897ba6af27c13316f037255eb77fb38ce71ee9bd168521934c4ef27ccc4f5526a8aa0f74ef0e82e4a2bafe6533196199c3e7bab45aff35dea1c72b721b0acd453a6f270df76c30eb097692f6db05c27156a8a433af2ecb40687b14d1aa3631153ae8b964c19cdbfcd64da3))
(br 115
(br 114
(pk 8 25 0xf5852e32169d5c235991b67946cd1e7be5e006544c1b1cb39450c8fbf04772619307d7e1b330d51b2b0ae0dc9e539c1333888cd9ee50ea3c83ff15b9a9f0d6cd612b46150adf9aae515da4164187ad707b3f4c612b7a479899b257b752484416bafa1eb3dd517259847ae4bf87f20c937a37cab88765825fa79523aa3354e733bf57ea2c30470b5dc7678c5519574bc16419aa4f972f584a093cce6add13c4eda5fa3b04f7678e78e852790d2e9b2575545161a0f059ac65fe113ada7496f)
(pk 9 30 0x1f9a150fa8526bdce0f4da2cce092dd8b35aa6da5a3c9f37a883718d9242f1721343f8df25a6d1e506da95912bc4acd5ec97031be420bb5d0fe505917bf04cd5e8eb3e4bd18a42b67f31546a6ed74dab5b4b874758490d743145238d16d5852482484c49f51429bc52cfaae18ae8679b0bb25f8121eb0c5a4fde9061ad70797b752e51a36792a78212a21fab0db9c77ebdea9cf842e383d2e116a7254f8f18a5985bcb6deb345b53efcbf14b1c4bba6d95ccfaae1d0cd7855ac1870cced54a626f259d611385e437d4d6d96bc91ac4f63446c28abca6157a090d729c2bac30eb3e2b6d93031c6f0ace3cb797896bd479d61333bed24ac8fea812bd2d12d250c9254922a0b95c8e26d2c8edc8061a1115acd5e13156b0244267c2e13358da148e77844b7af4db5c34c89375bcb747878426cbaabd715f8dff974ef3dddf35b3d24126b9915c43feaf07e9885322bb368c71256af93e5))
(pk 8 36 0x94324b1215be1729a8b51139ac3333c3edb69f344b32238cf5bf4cdd94b105342dbb03481b4e4e546b6cbb5c7194f81fcdb72eedf1912d558e3cd6d845a771cabab4644dbf13760adf2ac0fe3cd12ee7f92a91340da6dfcb83ad364949249ad525e6d17a55b94537e4b8da789e1e0d853b619f2a19b33667c43ca4f4d9b32e6da18cc2e08f25b6426ae6c588e05f4872669777dc75fa2c92bf113347c659e5590d370bef14576c22acd72b3e092aefc37460450e42970f53a9e8ab1697d8acf71384e15bd195b8d046ccd7c324e789e1e1d1482516af7292d47a632b6d863c9ee29189699c1eb36c8e56e090c97666bf149346c43ca69afd3cbd872df3c2d1d1576d57a2d47fe2ff4cafba670d825bc13accb4521b1eaca1d2ad5e6f93))))
(br 121
(br 104
(pk 9 26 0x28da9c67611971db9f316b65a4f32b9e79a8527cc2856221afda83c4a4745a149a27168355290a2c861ebdaae5c707956bf9348e97047bf40db2325c48e84930ba6d0cc58665c4a1e43bb8668d0bfa11cea9b5687e4a39d5dc0d362e53fbd685c76b82e6be2e5de5c40e4d3683f163510ddf647b8517f24f62b9771b49a289f34627b355bbeee3b5d2e8b05847bba8c9a8705dae7b81797328513b48361e5535a6d3cacdcafe8b37336556a72549a48e449bba8f896c85a114b4eb7767afdafa48525ed3c5e69f3f49c6b0e494d9460326ce53d54b4e972a915a5aee38f35fcc7f4f37b4e9aa1c4f7e85769ce621e352d517dd1c6a8a642620f138b47ee984d7fc3225f247b324b0535b3a196214e0a7a315f26c2e355561d26cad325f6b957ceee56b1208214a792ae956b7bbb50cc2e98b362cf8aa75a41e0b3ef9e7b89ffe4b4bc36e71370e88300b0552d969841ab66c5773b8e9ffcc6ab10e89b4f5c52457150eb64a50a33f94c24dc53d9ed5698755256c2f8b5cf3ba5da37b33c2470806d55192c3b9a12d3cab66968cf9d05e4c79a7a8d9e4b4dbd)
(br 96
(pk 9 34 0x1f70949eadbd4b885fb8ff65295983efc31efda946352969d273cff1d15d318a682963ce19db84d33559a64e8f0cad32fca53cef73b65362b4456cde93ee961b075956360bb4e6b4f5b99d1e8b4291ccad26a4b13b4d0e5a679e3748a7ba8afe0f359fba4646282ee523ef64cfb9af989b4f67dce7b91cd68b2542bfc6620a7e5d6a55cab13707b7934629d65044dda767d85269fb9d36cffd2ea5cabb7acc5a5d0f3dc27cdb3d24294d5d69d464f9ded22d332ea5c9a8a3114b5052336fb725ca85528744d558559222967bfcd638c1efbb11076c4d494b8a83cf75b8762c149742ecf193aff7cc2b7649ecf3df4865042b6d53974cb0f4d64a6ade14866361ecfd3689e411c610675b64d22f2866962b7f46f25a2d6f8e852eae12b2cb9fa57076e22d3f58a5e4b93d757d0792e29335be9ddc26c8f7762a21f4383d7af3cd)
(pk 7 24 0x24aee944a33e6d90cd2b3cc8dfe6c35d419ef2b9cb020ec283c4371d527787cd6baff4ba168f4d9a1b334b44b842ef2e9b44e836682e32c2624bdb36e88672616af534928507bfd0edb4bc629a32a30c906c3d3394ccc8e7130f1cdba29e3fd2ae9372ee71d2402f14b90333529270ad721998de9ef309b249e817f82cc50b916d9ef2792e9b5)))
(br 115
(br 114
(br 111
(pk 8 30 0x6a8413052f5ec399c2b438db345a3bb3c20ddc26025ece857749f951af6e0b0dbc50ebd6450b5621f043d6b86c56cc35406d3924118aef9d6a923fb29908e343fadde22ad95bec8c08208cb3ded501645d50f5b2019099471d370d501c22dc04d5cf8bd0d8084f0c8143834b43d6a07f34c8ddd85ae098d856eb057e92bd43937082c245c916e5ce2d238684688ff6b2630ae937359b2c62a4cab9d6152d54a9b9aa5e83b04ba0241d7426bd19609041ea7986889f9f6bb66da092410fde86d9f1932a7e83a4d6e11016ac6ae1005ab65e2a238c4dd41)
(br 151
(pk 8 26 0xd42216b3383d82d769c01cd906bf6725c2de2c10f42208cfc1ee125d7eb88568cccf7fd47be5cae04e5e6c6b3a8b46c0580f5e885ab323adcd6c3619d17ea3134bd86018b4545756b65ca9b810351af78753677cb81fc36d7a281f30cc0f99a0cd59c6b36536125d9c67e578922ea9413564a4ca22aa8b5d266a669f04c6602248d09b1046cbab5c70786c830e925447c97a922bcca9ab5057e356ccb36a936133db411eda5b53a564b084d914fc3a3487d0aa93a9f2dc05265bb5408843d7ea3ba10b5196aa9c574bc6a206cc06e93f0e33cce2afd61b096dba4fb8ad79237def69d6fb64a3f36442627c753fbd)
(br 156
(pk 8 26 0x6c8dbea320f5fa2c864275401ba4fe44d5678657ecf5690dbe0eeb8393c836d5f31bda866ef2788545af2e1c9dc32d58056e5b4ac9f379ea6ae76b0ad6e4f458ee97115acef3519ffb4c2e4676137cb93e6a4ba119bea5b9dcef13e1ab6d681b1f712da4f3541883d31ce3bae61108f8df1ebf69dd0a80464cecfaa4ae2dc9e1b6bc7ae9bc9f99f30cc6f1b2777004841d356da19d33551110ef329367de8360117d19356f516cf87)
(pk 9 33 0xfd6109a160b3ee39aa4f20ca083c93626fc3d0595771e3c86b6b78dee52b4bd242b2acf38fab10fe54b4b6a29247eea7e27fe39bd820b0f8963d4dd16816103f8ca7fe606b5ae28f229bdd549d103684cc511bc750a7c106e87c648e334fc8fbb8081c9071ee3b3dab0f5e6de33229ee1f058b6c9b3bc544d6d41907d0db7fc4d86dae4715cf53dc3d1907ffd8209977977bcabf5092506f3009767e433583edc81218712e0e8d0f4364dfe93d7ed92fda9bdae874222107a2650d3387df5599a9aa856b8ac028f4393d037f460bf0d8f21ea743e0314db29b49946dbacf137152159e719ad4dccf42c89af9f0994dfcd3f2dad50ce3b849f9963b93f7a0a8066b421a7569cbd92979aa15f12f42cbd1109bcc83218ad75bcc332f60a743d5e9eeb8b0a04d56b9bd0e83a8df88ea08bb7e1e19517f90e8c5e8c95215bb0a89abc7d3))))
(br 94
(br 90
(pk 8 29 0x6ee2ff196108bad82c3a136d8ee815183cd6f79de9f82db26f4bb1fb2f78d3753f1b3dc721f678c8441e6b7fa8d878ea21d4bd1b328f1add2eeef2f64d5406a5328fb712aec59451e81494da2c6546bbcb91f7ed72f49fb78ba953f49bf6f2d953741d8516b7517f9ad0335648a8c9f3bc81a497e30dab92bd0db89fa8ea312b583c1b5d5e9aacf51f1ca29b0ecbdb493556b99f2ea54bb6c27162742d2d3f24cc13385283928b341356da7f84fd81154522bb7cd0c97f77d3)
(br 218
(pk 8 25 0xcdf1108f8aefd4092f717fc91091e811d97752d717fb4f6c0d70fe2815c64de83c4233c924e537f83cd66f92614663389a56b9fa85a94fc69dfa7f0f2857a97290cec17b08ccd577258064ad6d3f385e1d97b647f60a53ab8d9c40fe449a0b05ef19fc55feb737b5f943f6e39abd1b238e4eb73f915ce6b92efab44b3f519de21857f84d2fb26cadb2666a4e2c2b734f15edfc2bf516ff155dc1e1bf788ffa7)
(br 160
(pk 7 34 0xccd8cc6b9211611ce91c87d2546ef844263361698cc2835c9854fee20f67aee6199ffc315ebbf334d993c52f5363e81fdb3522b99a3672bc5a99c57171c3a9f8ccd422bbb4c7751bbec3fa18a47714791f5b8c3650e6db88ede18b2e21cf8d997a23c735ab61098cc72b725b4cded2f5ae24e2624574b845771907bfe2c8b78b55a715)
(br 178
(pk 6 18 0xb7ccf4526ad48dad70a5b2c267c993f7a7ec58cea2bf098b9425ec78cf2459b3dd0c96724d7bd3c4a544f16b53731fd36a8a15be3399f5c826676a4fd0f6e13e62b785243a64b)
(pk 9 41 0x7aa1cdba5f5711c91402e70d9d57775648ccd5a6b76137a2c42d569c2f64b05476c2c439ea32f5ac7570f03736df1910f25a66f5482ddf3bc22ea8ca8c4dcd7c70e5423f3f38f368cffe9303fb6aa5dd73365cb5b78a4a8d26a969d44aafc13ec3fd47dbee39ac337c579182f1f729955dff5026b27fc13df4d9655cdbe50fa844ddc76713c7efaa6e91b5fe0b9235c826f749d2a682ae365359a5e418d5d34fdd529ba7fca494fb09bc1ba26172c7802b7fc45d2bdb4c517e93e25ba5bbe83e0aa9f0d6775b782f27df748daea9ae486f931e494b12c2c65fe97d9062ed906d3613790adac14fd1fc21e4deb56e3a2c64220f7fadd7735276da8f6119a8b38651e0fa169cde75615b496a2aa2cf35ab08b4cd510ddcd56e5bece172968f15d744b19478c55178aa8977a5be674792f640b6f13124874b41d9abb994916adf7453229e3c83a3d9d664fbaaae36534bcc55bbefa6a6f0e9a083b6d20d8224972bb8cb38ad6d3f8d726b55b7ac774da315c745a82f06d15cb6a171c5021df11064b33097b68fea9eb94a38e116f29)))))
(br 42
(pk 8 25 0x24e69c72a9594a4b3c719d6476ba9bf9a8c678f4d8cf262cca7eef4cd67f34da4deb42a1fc0202f788e34592898951e6a90467873346853a6b725871fcd7f240df3931049e3057ac28510577929497e992c26a306bc62cab740b92667a8ef59c553e7cf12b5ae4f6789e415d15caa524a8392d896eba4dc3120b754356e62d3598c4cebd5c4dc364922e76e9e6765bad9f21b545df39303fa8aa50fe297895)
(br 178
(pk 6 20 0xd0788f7e0da8b478cbfd7a66b5a4d466c82bbb2462cd5f91d451e53712ecda5d5e87f5c7ec94a20f0cad5d6ba2c853c5ec91c66a11214eb5d470fe297)
(br 186
(pk 8 29 0x5fbf5777fb0a3c64aa7f93722af5236b043fef536bf45957cd746fa3cc4840d757214e9eeeb79abd2119fd3f7eae39e2fd6257180884b8fea3a46d0abf65cadc112e55c56b25e42abc96a88f277cdc7319270bc5a37cd044dd4dd2ff7d1851676598a3de242d51311fe6fab0a2d4485e2cd1d0bdbbe655479899d4111ed50b8368b08aee61adbfdc760bde3b23aea45d5eaaafdc73109a9b9089ba786a808acda2790a3d2e9241)
(pk 9 31 0x6cb4b8ce26aa22f1c33a6ba4bfebd5cd7f10df32ae42432f4bf2fe1c4236b8bfdae5ef1d4516c5e6419ac5dc683d85fed2397d5df5f9068756b3e624235997dd9ea2aa4fe8bba33d18ce4dd3c1e5f53591da69e40c0f3e2bf2f7ccf1474f45917269769cf3fa9e623fa5fe097aab92f3f91685e06ca78e0d7e27942a6e0158dfe8d72935ad90bd9e83f98453f89bbea8191daea6e6b10485c75ee686bd724c32fe5d36ff2a83c34c4568d7fb4d2ef38b67cbfd391752bd71c8642540110caad35d2fd748602cd15dc76a8d5ce268233a0caba9bb044dc3ad390309a4c1729e179b414f8a6d777d4726699c97ba788d38e372507614dbaa973c5ac1b4463aa97b1e522aff8aa64479ac665da092e934dc3203fdea7f99749eae34b89a6d2ea12f4aae393dc54daca642f155c4fcf86a524dc551d0c8b949bd5c4dc8536ba17219e2ba6cb4b957621378bd9))))))
(br 109
(br 161
(pk 9 34 0x4f5f09c4d86c920d3f78a75864926d3c81cf49b759247c0324b3eaca381fb8bf5abf2ac5d2683feec300cce42253bd9e40d5a43febf7bdae4fdb17c049f32abc9e1f78afda5df36e7465624eb07a02d92ac0162be57859ab57dd36d3e1739ead3541a636d0070f4c62afb317c35eadae356641deacf3578669df8be02ad4ea58cbce6ac84ce626db549ad713536fab5ccf24afb324a7b9c02c32ac6c2fb1429eed307bdeb32adcaaf2d069b8c290aafc37d4c2f75b6db4e4a428891e482ecf894d30a0bb1769cf70f8b4575fd5a4773bb59f77cd4ec5d5a4a6723b9ddf3bc923e84d5ceec9669f137ab4e8d215ac96012af34cd2f8e87bd157f67f345632ff3bdce4f252aa6cf577dcac1698749f0680afc37762584fdb7f75f7bd3a34cead78acc3a01afdce6527d762d5b7ec1a1b8f)
(br 105
(pk 5 21 0x8afdf907e255adc9f16b0cdbb30b6f8dfb5259543ae557b483dfecf28d5fab)
(br 165
(pk 4 10 0x18a4eac650a8b1a2733acc1b2d35)
(br 175
(pk 8 28 0x6ced1547c87560dfbc4e07dc73eed38471fd99b07d2eac5a9fcd6cfcd336742d2aabdbe9ab11e145a5117eeabdfa6ac9f65cecf252ac026aeedae6b0c5ac6d3afb19928f0976b0fb8ecf6916af93c65ae9635636de0c6481f924b9eef97c8a642db5b53ac1006d75b6480363756fe69ae42db2790f3e3c4c4ab76431ca7e5f6faaf7da3c96d43590a4dda3b9c5dc95be5f5ef1132928c4051e2767d3f6a5d5f6d9ef4f5fcde5dfdabc7192df70786cabbf)
(pk 9 42 0x2bd22f9a75c0f9f70ddd1e5a9c179a8562eb342651c99bda116b6cba4bee8a75e0fcda0f85ceb4242ebe6bb5a710a5836948b3637287f2824aed16db49cb3036bf74449b0d92e89248e40c4e3976a15a722847de6baa885bbc72da9e08e3e83baa4554a756d08dd0f248450c436bb8f466bd58d5af9fa84abf62e93c6cd6de66ae8e87dd25359f4db0f561d7d80c027bd56322aefcf7c784d9550a67b743f894d86cf8b734c49abdc9361efb08a8dc7219ac649ebf3344e4f5190c226b1959ce9ef6f27cab00dd866dd06c8ef78be1e75b4e9a494a0db54864d8893a504ce0305b3eb35dead864b0ad3cd6b72ac0227195fb10479c094b7bb0de6a105d163b9de451247c5ca7e1d6da2f5d0ae38e5da4baab4e4bd582cfd6f219ab4f3de1e66d1bec4dead67f7009777e55e7857d1dd2484f5464a176b5c49421d6c929544113776afcd9687f00a8dc7bb2fea5b6cfabee807e7a86ea8b05b60169cbb00845eb4593ec360b6e482caf0e82cc5867bb6f569fb8fefcd1f77eb6a78c52ccd6b37b5)))))
(br 161
(pk 0 0 0x0)
(br 105
(pk 8 32 0x5d39bb8069e8821307dd8a4bbfdcd685e2625583ee9ea26bb7291cbfd0af1799891057c6f5df681e624b19956af7897dda6445e39eefb56afc3bffa7bcbdfbc47907833bf1f6b9e2bb0a8b0a5de2fb592e5f1d2e97fd67d858550c33bfb57442fb53906f71ae976ed8ed77bd5a472ffead5beec315d028bcf0ccbefb77d9e2b8c8d008b40abc4bf7e2900d115cfbeac2fccd0c68bb765f9b35f6853fe6aada5fd7aef4627)
(br 97
(br 119
(pk 8 37 0x921dcd0d3bd9f4584d08367e1eacdfa7b8cf929faa5d54bafe3649d7429278ee706fb49eb11897120588dff843253c6767c3ac309ddbb155bc55322df16b9dc7bb66a049a621e134cdb88ef76c14fc0266bab8ad3bbe8f1907874c7de0ecd802928627d1148b8a781562673bc1742e50790caabaafbb8de0da7a4eadce6af8e248d8df5d079413127a533ebbc789b161368e6a157c57a88d9aabaf7b34c402960b50e8cbbb5d8536ea907629eb9cbb5535774ff1d3fc05c4a0545dae390cf747a7ea36a7fb8eab08bab3527)
(br 157
(pk 6 21 0x33e8cdb09b26b8b409de2d069ad8277b3c1f774ee6abc16672f9166bed148ac9e437fbee1b)
(br 102
(pk 6 24 0xddb614dbbbfd07453b3e01b044dd8b0d9e4b7bcdb2ae3acd44c1516140bfcc5aae8d6daf3)
(br 94
(pk 5 14 0x36dedb7bd77619a93a0323d5496675b4162acd)
(br 123
(pk 6 34 0x9b771a1b669ac360f3bd14e9e8053582cf21b08fbb40db15dffc6226b6af927568533a7e4a14a4f292c4e26951be89aa0df37bcd4035d)
(pk 9 40 0x1a98630a4989bbb108a8822344fdd3349c1a64a213cf4d82a23e6c56e84d0b892493895140b1cb3566aa5dc3e06e689b583e27098890cf724f686227fe35aee7bbfc5731cd048a09eec940bb73c92bacf87421279b76fe9278e15469ac1745a8bbb5069aa4bb588368ade2eddc111acd139c61541f2a17686c5ab3cd25282c14fcd52450ad726ddacf0d91e34eb60a056f8e93c216b8753f279de556236b080bd9f5b587749116a68752acfc1c1f03734c49d6b7c966c9e55618b4f70b056ef1c1b213d53f27b8f3a1faab743c2a2209b7734ef2abb422ca207344c556f01b4fc65a053a9e92b3e13bb9ae3976da116082c54dece0d2ea68aacc9c26eef74ac553243358dffe08e3e77a152e656b9beb0da709a34eb92c109a7734cd4a4306aa8ba342c1367358adaeaeedb60bb8f87a5262586472e2341bae334160bd9c41eed2ee229d22a0e2d62a2d589bae9fe06b12aa741e337735b4922276ac3ab367a8a692a15cabe1448efa9d50277957340fed77bcd7764f155bc64c2ba8f194dbf6ee5da9b87975341735472c9117f974ac4d478081e26d26edb6488743e01099a9ad7f1a4f158cbfc9c524bf3))))))
(br 125
(pk 8 28 0x34e4a49fdc3669c71bc46c691b4d926dc7836175fcaac323834c866861376b026c62c138534e49f167b6e4c62f10f5f0cd2c031889a367594826624317c3c4d290ebee01a1444b3f302726798d9e73f00c1bba555376f3cc2679dd04ca9e67913429a14e2949743fec8566b8ef300ddf35d182af99883c869b3ad243efb914f326a74843a0187e3d368d885164d341cd035379b0a157ec4e974921a6c5c664f32ab78de71487ec4d629b64c29af51db44d8db4aa55a9fb3c3e0dfd48e8b190793695a75fc6f117989cbb24d6554f)
(br 111
(pk 4 6 0x270da6c22010d082294f)
(br 151
(pk 8 30 0x28d076a10af87c96bf93f243a2d2a8c53a823dfa3bb5d513b9cf7e92fd2adb75b20faa84f267599da8c51c60d84e714457f18f746b0a4fcca34e9de4a9727caa6613b58d65a38ad2d49f61bde754e9a4b57f599c7472ae427b89de0e24f9d462a5e83b0c71afe354d425991ef212e4471e12538aaac221c6d7244933b516a7436978c51c61159e097e09e75662d45fbcaa4a9b738467e210f827bf10b55d76b643e4f87a6761274cfde5f86a6d9ee708b48829fa1ffbe779546b4a0f0d9664d4fc1fe606dacb46b262776212917c044a55b6516554918a4fd7beedb)
(pk 9 40 0x38e0d0afbc8b7ec23309a869d09b9d0a0d9718efd4f60dd82b772f3dece5d815fc83c790a3338c1a6b6d0cc04b6859867e19d79ef27948667ba0e970d46a0566e3afe45ad1c6bcaf93a66fcfb0ddb38e5b467bc350d6eefc36c3a3639c72a79a7f2e5d8115d16012fca57f1957adadb0786e79de38e5ddf8e341c175fd7977c3746cf79a2d6d738c93e6c336bb0d03a4f780dfb0e8e35fd6645a34283c7715c8677a2c8e9b678cafb8ed96b2eb783c9ee32cf2f8cf8e4342c996d0f35fed5f8d1d53cab1500c6ae3999e22d15bb364c9e63e5df7c917cba5f05fcd2836c5dcedb31c33bf154fd361d19ebcdecf4b84c8e4935b0d7f2525b9da59e1f3785a5469273af78c83d085f35a6dce0b9293d4643338d824fdb6c026f1b4f05d168557b4e4a453bd3a4727c3ea3ba6a2206d7ebe6b7392b0b6c856d089da479379fdc933dd9e6b22d0a4da85c55fc85bf32874f1013b4cd8619af9bc5a49fddb6341e37a51927a5c3ef7938d9ed23e4c3e7b99e4e2a4a651927804358da4c64557c4fdb3cebc351a524999bee0f55)))))))))))
(br 146
(br 120
(br 121
(pk 9 35 0x1087a497deede89c791c83eda1d39e1d6e4b51274c64715dca8b495d1c98edf367787a41adc962b82ed3afea24745928e5da4eb1bee8a6a1aea49516ed039750c93cf0f34ebadb3f2679bd91d666b6d5b8754496cf43e903cb637b482e03ada5ef99ec795b91752212dec879c96c82d7a0bb3eb485ceb5776adc1e2db1fc9687322b64c15727e6db715164327f9ccfb3338b41e158e99e9316a2a3d0e275b843f74b329aa8a6dee1ced245b6a6cf5428f2db6189d0e320f47876f55a3e318b89d63cab4ef426bbd769260f79327c4f6dfbe92e87aa47b20886cc653f16cab0e99586b73525950fbb789c3d168746f7bbd24e3cbdcf9f78732adcd547fd2e511eef48a8f5fc3a3346428966b41d26039ed86db5bb48e48b2516ad4b89c3a3ef7a4b873ce3cd5473421b69b68b772ee426a274fc1e153215bd0dbbbaf59e5474bbceb0c965ddbc5b51d3)
(br 115
(br 114
(pk 7 17 0x3d2dba970ae683b460f794832b4c9470e155d6a19dd6ba9d6f03b7766af47193adf9f2f65e08941dbaea5e9d2aec2570c9715d4bb7b34d587cc4fd75be4c058e99d3f37d124caddfccd48ad20dbd2751d9f24bd3515324be8926864bf044be245e7c8b42c36d)
(br 90
(pk 8 28 0x1741ed27b8ac4ed6b0a4d8fe1eae2ba72af8f720c3d1687cc725b4c28c6854fa4de8c6728b668bed432ff27db26fbb857a31cf7a83c977c678aa92065520e94cd1e83ef769cc69324cbde70fb3efaa6d9ea369c643ca926e147d206cf256697f75df0f8ae92d3d697a790c6e70f81fcae15cf23eaa5a70395a3c8affe1e576ee8b6cdb42f4c82eb5d50f927fda7350cddc5a5dc7a4a7dc5b3546106ba42e1de81777678d5325d209a8415d6f00ffe69e8c553cdb492ba9f2ee632f8ca58d0de3cddedc5b48b46326f31864ae5c107f693678c946d3071a0d51904c49bd66c20f56d1)
(br 66
(pk 6 26 0x1fc94849229630e38bb695438b4eb1529212575cb4d1e2ba1df7d3415f3beaa529d912826ac17289b882db4fd0aa21d)
(pk 9 36 0x34df6548524864e248b3d852d8641995166759beeb4435f908e59e0f23dd2ef717544196819bd3ad689b965acd863923ae2295d72ed8d3755c5072cb4a719acc1667616185fd3bd1592c7a8f30c429603bec834d89bae29f09119d315b0db8d31eb0d7115a3d6e5fb3d716db1241ff9f6d419bba7e75b7a1c699d6208695739aa1d3694e1892aa9105368f49e520d0b462f61da5361a38c562d3519a1586925efd9896127c0301c4120e4ca6e02e6d23fa7552ba14bb2ca8867903f82e51c78c6951623fa1083cf98a20f0476580b5d2b2a410826345a820f5755a935f10c831720b8e32a97d528b5ee7125e933dd467592c3e0f194780e432f99ebd6cb6cb8a3c82e4929213beb05aa1489120af51e2bb299df582504de41f28d5874289bdb45d438ac9f15cfb4eb701d243e677d9874c1610a2479497dde99f4192d463a210ef6dbaa545647ad0f472ff49a8d7143a538a5ca2fb7aae116356e0b83ca90a7e6a9347895257cbd77924a43a853661f347db3ca9bd29da48414d1b65a4efa2089b93686da28d7cf2498b479574299f32639751))))
(br 109
(pk 8 27 0x2485b18f3f7e8f31eea6d3dd4ddb66315801dd7158da556bd3dcbac185bf168c69f1c6318982b92cf9adb4438600f64bf0d3e8f78f01e4cc32ac071563abf62e2d5bbc7fc2ac5a5064cca20a75fe42133553f45b0ccfaf57c795bfdc851f2f68cbd2106e7accb326d210d2255b258bb3c1724dfaacb38b2fe7441b0c892f8ee3cb8a6a8a63eaa4260ba14eb45c9a3c8509879245709a751e0baa5a72fdde97352507a2d1407cd334bd1d4b2e8cfb7445d2fcbf49108d1d45b79572495975a884d567fc44e35c11c69f8ef1306a4aa57a07934badc3e0996f7e5eb5b64131f2f648b35d42ab1af2807d5e681307f214b87d6e6a6493ff17b2633e4cceed6f24ec9ac7932add2e1f2d97f4776d3)
(br 74
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 97
(br 141
(pk 4 11 0x3187b1742f9aecab518c8e4543ed3)
(br 182
(pk 0 0 0x0)
(br 165
(pk 6 23 0x177397125709a5d0a1e9168cf507acc3448aeff74789ccfa25dc21f6a4b3d361a670799a143d2519215582b9987cf7b89f733cbeb322998c89f3e07e4a6df71947a71036ffcc336f)
(pk 9 32 0x22856eccd0a3d6cf920b54b64bfe722b6c8eab358bb15c1a72670af46db5b5864ada6a1c99b6e4b4c26d2bf1e509a6391984cab5f076a41734c5f2bbbc923bd08558d5f97c86526b15cb6b56e976cf358ef437b86a8d4b770575b469082f163ae744e8f0cfed16bee134d97cce8833920733dab6c9acd50a9d478a5465c6b248fa5834576f17e6f251a1f2fb092d1e272afcc0fa15fdce07eef9efb91442bf1a215f479476d54b482b90dcee282ef741887da5dcb9776b2a89f3e0fa8cc83337a182ea920d1e324203a6d0aed510f02ea21f0d5d76a2e483b2e05a4529ca0b220cc75df7660a507614421e6b109c62b0552e840fed934107941458c5511c76d117256d219e84dc4c2b3f0276d19b5415246dabe1362bdb48ac7f32a8db28535afdc5920bb4ea20f549de48b56ed4b9499e35d16c8ac524b03b6c09c0ee29ae88a92c5655afc1ebbe60d1d7773a0cefc342a9edac7f5d0ebbb3be6d3682e3bd562e5da2ba7f1ddc5078bb9b13c5b56a96de7c13a0d6d8fcd))))
(br 114
(pk 7 22 0x2fc83ed3591d4613e90032731514ead1c6431afb190742677bce4c93ff598b6c233d2e3ba669aac1351a7e2fc4cb69312ead6f76a0ecd69679834631260dfe11d15c131e878937134bcde9d598b4ebb6999a5b2c9cd7e61044d3f04d083db294f9a33f34cc66904849f933df405905463ab313ede5f96c08235b216d36951cbc02c76492f897f84b355dd)
(pk 9 29 0x24cbef76399b6dce14f147ba383d8a75fdb90cea4d6fc33d2d90eb268a76b595a0f3225eb36f339daebfe16c9258679e14fdc2955b16aa469fe318d238b41754b8ad20312f059982e8578aa5b2fb77c8a4773b0c5a676d8cd18be1d6dbee4e3a651b09da61a3bf0cc683508834497c94fe26b740f729632060fe8507b48716e30a9fd7134f143d3656b5afec2e777ca992c6497b95ad21edab93f8b34915df4d9922c79714f71df1fc925717f0aef9318fee31e7842bab8eec6faa4971452525b3d16fbf69b632d6cb9250a9b4fe451941db91e41ec2d5d185b4694a5c5bd9034418eea95b5ce92c6d633de4c29bf3be8eae268b69c952e071714545bb5ced2778ae03928b609dfa5fffcc75885d2d95fc8e35a30781e1e46a2c9c6b1e90aef217b40709d7e3416a07f23c4db23bce345947c55e65c07afd14abd9803d994f9908edbf33cd))))))))
(br 114
(br 115
(br 151
(pk 8 26 0x335b5b2fd391b9ead10d9b0dc5925fe7c2a95749b59974176d3dd8655dab9783ccf5b40e3064accce779cbae4a0383e2c1d60b12dc663103b0433bf71f080719cfcc2bf010aa7cfd304ce7459db4026ac3e62520c36bc33f5c349f937a041bb6d41c773aae277afd9e336ac9f57c99749249b3af248097a072b52893b39d13e71afe1c61b72db7b1e0cf3cb355c56c93bc99e1e1eb082d1e4779d1)
(br 155
(pk 9 28 0x5d18a150ca6dd50d339ab38c919b3f9e02f0474507641d2d00b1d938425e16414bf9986a46ab3e429794e4bc32bf4a7d7244336248a02c6a0c1a2be7ae23052e836b8351d66d26b8572f5f9935d2e1f450a9c89799b38f5421cb487d36c4c90cc1f62708ecb0ac95b43a677983eedb8b77fb08aafe5cc483c26e6aaa471ada0ce11d1f22b04bf244819891699d2f5beb995880b0128dae97b6a6cd44dc9f57c781d57dd7993ebf7f8c9ee0f05b6d1b260dd6ee5644024bd69930ce552e771c796790c9f4fc00bce48d978377b80b1ba38737127f843a3ce5e1bdd07837420d4fe4c979767e6659b0d748420e7c3ac36d005865fabeec79759dbc2448231d700a5395e2d97994c8b5f0802de610b153ca650e984055f74ba20cfc38d6d72b040331c95861a682a3695d152824761078753ff325d5e56de49f075aecab70d3161b099d3)
(br 159
(pk 7 20 0x2a441b7d79bd6d77d1d7e566388e55f170698eaca08739e495fe91bc93fa627edb434d4841b9f74f310e3f65f6d2b92504af8a767ff83c439587a4f804876a636fae29b1c60127d74af1a33256f98b3d7e3b886b41e03de8846f2f7cee8ae44d5bfdc7353bc84b68f5a41e9fb0adf24d7b224f998de5c73c8ec201d1)
(pk 9 31 0x1e859e7456d2443ade2b0f8e378b171516b0da63a0e7953ae202f338d4e176651c20ab0e787d5239694d5a926625eeb7928e933fbe0d87145d79c32b6b0ddf15b9d71623781df55e4775b4818a8ae751df9f5aef854cc56e7a51bf9ce7a928faccfb369249ca3ca3842bb3f8e49430cd1e1e1a421f0cb9c56a95c58df863b4d2fc5dae32d7927f5a9cde3b80e5c5280fefd250d31c7969caf439e0f00f6f97160b5cca3c83fccffad00e1a578a93e866c7b87aad1ee67081b8da9007fd7150092b3e4a6da4ef63698ed383c3f7e2fdae1f1f7a308ac977c4300e66670dcf77e87c79dd5119a9b9ce5402af69802b363273c4b8ae3330f410f8073cf5311c8c74c97c5d368c4a19148ffe33cfdaf20dcf246f915b2f36bf1cc2d479b22e567d86010fae8af9eab8b7924769914acba613301c8bab1c7ff0f26cd7d301cce433269c3892af4de7bf46fa6d1e48ed39141ed977ef462cf0acbc8ee75ea7456ef907af33d0cbdd30fbfc628b9b2dab7332ae15a234a23323b726528e1009d5b72883a67a638a0f62ec72f28e45018b6c977da774b72b31122d4e71f4388332491efce451dd361f69ef4a236fcbf5d8fa3))))
(br 161
(pk 5 16 0x1deef9ab6267e987d1f0ed20ee685acd87f356cdbae764493e63ffcefd3633)
(br 133
(br 111
(pk 6 21 0x59a8d2ee82b75d16f3d8b84132678781e6fb655219fb1f7fea2c12ae2a0b1acd1589c4dc66e7)
(pk 9 35 0x16a29f832f9d6b9dda25e0b6e5bc55856667a389a7db44653971c87fc928e69b0d1a3d0e2b7fc3a470f50ff64bbfc4ed6afe8f6fa93727de99bcce2b615fc851e87ef8169fe444e2130d6dd03b250c4bf159fa43e2b5a7444ee76448ebfae9087833d7f3a5167cb93f75b9ddff302fb4659093a4ebaafe5ede05db9561adbd6f6d34c050e02f1c6f115518d02c83c315a1a0f41dd51c90cbd9f0981641b220ccbc777127b8e48eff9715d079d39475164397a75b977d667b83dc723908ae1365082495bf5e32c9775ae22bbcc04d302f1073f611a6ca30e9d68e5464587b4dd25cbba69f0ff9d4fc72de45c05e38c91613299c557159b05a76e0572e20faadc994d5384c05ede2a9fae95bc72193ed21f69907c267c30ac30e5e1a75b0c95b95772b3e4baaa7aefb8e9fb792508de87ae79add7933b72bac49741a437f83c831961074041d9f84cc480bdc700d86dff630c163a3781686edb44bb0bfc793dc8e9fadc35bc1fce57ade3cbac355ddc9d2df0cca489572d0472745f9b95aec88b5eb31dc75fc84bb84674fd9f155d61b327cd621b6a3d0e55e699eff0d5f9413ad828f610fb48a977b776beddf16d46e76693e6686db4ab5133))
(br 109
(pk 7 21 0x1279e19da72832603eac3e678690e8d1e1935a8c65bc689ab2d514e9148e931d1ca5e27008b4629572467c924d7827afd5a3cb3a294e55cab4fc03741a059962efb25695d4b91dce55c3e5624b5599562b1932e98bab3d587862136acab934bbbea26701da61fff0ca5d92d5b523ffcce0d504ab0089d3f4bc1ede6781fa65b28c33a697afe8f210787da526cdbf)
(br 103
(pk 8 28 0x7691c718b40fe436e4f54ea6d56a9b8cafe3cfe9080676e68d74801da994bd74276b66b9da403a4f3cd955c9e80ed3ada2ae7470cf03a6fcc897ad7f379e41ddaff8e7af69195d42171a5e5a7abfd849f685bfd7f4a75d73b495723cda638d334f3ff0f1a72171da4ab90c1e4a63b9dfe36fc2d097fcd6efb49577683d14b633c6b65fa1d1c6ad599bd841acf7dab5fac26f7fb4b53dc665c20b0bd6b6a6dfa451967acc49cf7d8cb65ad1988691a5b89c65ff8924a67ae6ab57e488b649c261d92fdc76ba4b36a5aa539570782cde6627e6122998672e656cbbefba32fd225f8599e48a3816453260b581dbfd2690f079cf62198dd3)
(pk 9 34 0x5d122eab5d9aaf129a29c03712271773435fe7bc931c55906ff0d155375be0ae175b04ceafa303f9a16d4b34725caf30a16aa91304efe0ceef1e3179242d21bda6697733a9198cb138d28d659aeeb27c2ace0d218f9742e3b7c65b0941c3108acfc15bba8d539f03f774dd7885945d42d442434dd9a3ccd47a29da94aa6781cc2d61309ba3768e4ccd64e21e90ff8d73bab07c6b84633a4e85aa57f2e99c94164735b4afc4a627739941ac4d5b50e78a3535728c7dfa7bc92b0bfa715d122c54625325f29eee6826ad892ece8c11d6a19b563d356167bbb74c2a30c9c6b9402489742cc17ddc1b7e5d2b4fcbad569bfd87cc9d59a6d7e6ad08852f57e9873e635bdcd4bfff616f03e219b2fae70d006160598eb885eef3339879a10cb8989c74c8b7730ce99b66ed479689dbb91fab69bf45aff60afe3558abc84d599885bdda1e1779203a6d8b8d1c642d2390de353656e77fafcc31f12e2a67245c56115a8eee456a0dd3069bdee3787bf4bf1ebb4c8c5dab35fd16d97eaa585ab078b5465b))))))
(br 104
(br 115
(br 90
(br 161
(pk 8 23 0x4954b8a470ddfa83428cf93ae491e9c5ad24cdaad954e2f7c16b8993154dd487d8c1735a0d2b9915a57c98d690affbb218d7193a718e793fdae71614c6d969d523cfd41f52615df0f83e8e2bb6464d39e0aa756b540fea933fd4c3fbb3422fa53d769c79c226e141e1a32d38f3466b87d5a935492464345ac6fa8f2d381cd7428f2d387db2326bc94eaa4fd2b8d7939a20ffe3ce7429246926f27140e0f2aafd26cf2fc6e6b83c2493adba216fc1b8d5e58536cd0af5a3203a5)
(br 155
(pk 8 22 0x3f4a4353686b6d94581fc94935a4dfd47eab45acd51c96198b912391a55387f83f949d5dfa9b7d5166aa3816cf5fb8e1a4d8b70a2c9441af00e12b196efac31567caa4a41a2d366a01ff9868c659299e345f75af0bf9fd6c2e3470ecb84bdfaf98bb09479e16a38755b244b7b8378e551cb1c670f01b85c931d36bf078e4f7364951c52a30eba34be5dc707a1be132694b8e42bb951c1e7ba2cd04a09523a45904e39906aabebae7ea5c753251f3b34aa9b3dc1e4a31f8e05ebc799ec326158827b82cc735c94c8168e7ea7f8f0792f8b35d7cad670e8374bee8364dbce3a3cea6f0535d69caa638691c1e79)
(pk 8 31 0x471f68e196641ec72645df74d8c71a31d9b4c3e0b00ed52e4501b9a83e0e0dd658cb6180e47ff31e78562dbad7097e7a4df8b53a3947a2d522a771d86038efd1cfbf16a3c72e3b0d8b8f20f54a2da701ee25f8d30d459f33990c95986a385f74d9f62b67d1eb8acd87f45fb3f0bec370d1f0168e31f3ee9ce1d64b0f3c1b7e9b15aeb533ca20f1b8a3842c97e2e3ac3f7e4ba2b0df706fa65ffd99e351fff461e5260f15868cf59c9aea38cb5f489d065a8d3a677551cd307c2529b25479751ed58630a6e4b17250e8821e8e4895d22acdc75f958d325461f41c0623c986993aeba4498e39d9166910f24fe99e37341a288ce7b0841350977c1b26a90642d15c725e941abeeb69bff3391c47ba15b47b180ed76f)))
(br 94
(br 70
(pk 8 25 0x17cfd330d19fee8f932ab8a1f548c82c0ef8c97eecae26f67b8a03bb324eb55bff2e2e3cfe5d1a552ed499e79bb92621bbdf8ce930d853ee8f0a8fa8915df1fff70ae3f5a0f993efc0d8219555f974e42b8d3f6150ce251e7397fa51d521a6f632e231eb4bfcf95a572b526842a661b7a191a58ef443bb90878eabf47926837154467922d19d251fb220d747c9368256a3e6c197757f341f15c5ef8a745a8f15c45758e4f1bbc93d79f55b11d0d441e6c9906aaeb9fe8f0d467251e5f1e48a0f73bf4ae42de8be34925f122661aa28f432ecd976a49243355dc8aa23cb3e49a92f63f5cd7334605abe7fa8c662bb381fcd6986a6ddf475ddc3b9c4ce26720c64bee28d739f23f94667e5ebf493416a95451ca757180467418d51fcdea95dcab82f155d97)
(pk 9 34 0x146ff32b5b19954cfa15125478eb60b94545a1225675ddd36d766bee1697b07ae5a4d3666bfb8d3a498cb181fc7416718c7d879e2259a9351319aa5e874e816e3e78d1774b9a8d49accc6bf66b1c66b383e169d5131d82d29351998bb86fe31e7e8ac914e8cc64c605a75837fa65993f81fcafefa7f9d7377194b240ea85b559c7ae466b39749a7f2199f1d01794c022e48fe930ad2254cfeb817832369d046199cca899f97b4da4d466f7198d82fbef5ca4dca6f8e0644e7c946a0b2291c643767a75f760a9b92866320d1bbee9dc17837bf2b57103fc9837d393eb30d9f2149acc3ae54eb7856d73398e2d5bbee97b4f081b713c68c67e70f8551c841dd73f433e2b89286857d7c17de9a6029e686e3315d5aff0578326d3f13c6ee30ddd9cde2d7df64167e2332fd5acea30ddf747e0bc48951d616ea99abd4a245a856ef24dec2cfd48ad4baf50f24d05aecfaf8253059aa61186b7c4945fb319e0bcc2c3d911fdbcd9694c96f64dd))
(br 74
(pk 7 25 0x108a43a2091fcd05742987f25e835f4ea0ec367cd50eb29906f10b2a27f3658825552ca6f10e925069b781a146f8253292e435552544dc164a8534175a1daef5b38b04ded924cfba0d4138e435f8b9218f)
(br 78
(pk 8 29 0x7df4b89d7fdeb66954074dcba75e2c12fb083d26bd0e9ae9b0d10bff41e7ef1cd25cb3d7e433641f32d703d6aa169c553a7f01c86bf0786ecf631d9641504cf38a64bec3463aa53b1756bdc6632bb0486fdb29b7eb8a8f69c8f4338bae15c84c3e2cf3ac8a78fbb857210d319720097c3c8f9d2a91e071858cc2012fa38c7e2f58c4687a3799b3e4cbf7e937774b90c077adae642bb8eff1925eee21b1d529b01dae168d0c97233a32cc66e9210d637ac55d754bfc75703de86e3431d5d8ceb0d1697c027efac5caa46e3318cc861a1fd70c9c615d8e218e90fab9523d657d707f8e238e5bce3e795ae2aa43fa738e64c2375183ecf71416adbb83dff0ae390f98d0e7f29)
(pk 9 24 0x418cd0b53761a75464dc6aa9b906637d9261f2fb8b7a19971aad9635484897c2f5ea7f19cf0037b5ae43a64c8f42bd6a8d7a2f809d9638c8fe05a76e826e5703857d3881f146cb973c5065210cc53ad94c964a6a906481f07ccd499592afc65a78425cbcc6488cb0e793b74ba41d19c507db8d477a25979219e8bee0124a590444a5f8e382f3ae4844fef1754f57ed71b4ec26826cb2ea3f9493f9042bbc50669dd69b403cbf03305e1ea7f69bd5d6ae2a9d747188d6c7c19af50f5cae26cbf13b2c023551fc38d0691b43a0ecda60bcd9626e4103ffd426e9fd2ec34e9090621f117e9297fb8c5ea525edad8c7f50ae058137a328b02eb648576821ebac29094d7a29104629229d92c3fe195ea52e45f1226685937192ce4d3ab577d4472b33cb3921aa6ff724d47f60c4af85b4df700b29b0c9649758e349a2d737724a4c5201ad994182be1805753ac7f195697ef61fc97551a7e3a5cc647f062a3b8a75c924a8f5c97457bd01fdd7220baa47f05a8e53a9)))))
(br 155
(pk 9 30 0x2e332bf77c866b4d84c24e7a2d2e5051f5c66781e9aeb03ea40b1a0a67fb52515486eb6e4cfaf96e670b10d3e2b07cb4aa524a8b10c85fed467a907e3c6e49134ab0b24d792a4e538af296bb3fb26606adc64f556b35ecb0eaeb3c2db9c315ea92aa4c9525aecd4d9ad7ed708d29a6aaff33cd1c47b30f392b70eb3ebf2ac557486374b1fe663971caafa805fa43257399fb745a4d84d64719356f12f2f90e7b9d166766b091fee9d138866def143f9412dd56f31055ac22d5d23e9988972ec9cf25359141e22f989f93478d7fcba5a32798c874574d522188a2190a4dfffa1593e4abfadccd9b2414951599e672e6bbfea42d6e41e6b5d4492467290a610ff73e69975fffbe61631ccfaebcd1dca9719ec8cfbcc1dd32b03ffcf36759baa4b00adc33930ac66851ebade0a88ff73d464aa97fd549adaef37fe10d4e65c4914c7549e7fa6b9c90917a5c737d92cf96edc9d60e2395998e1c8cadc1eb56f2ceb8ffc32428e1e79b26fe6b803472d1aa533f4e798780b3799215dd31519e524db250c6e1230f089b745a330dfb)
(pk 9 34 0x72ac664b59947f737b94be9acfd3263250909c6bbebf478325c51c9a9b73b3d848a33ff425df479ee399310a35862b59a6c65df479168ca397357cc6f978f20698ddbe62d914ce1ea0eefb9456b361a5d463325b0988e974361c5073e2a33dabee6faf019619c2d8a5ed4f464f9bd5ea22725c9cf769091d850efb47afc6e06bf41731c9bed29c3723e906a1647932d24da5ce39259458e1e0373c8ad2c24ac343a3c664afedc16c1255928b4ccc402d90f86afd861d035aacdcb0e24d1e32011384aff3ec24737926562a43d78676e0d0c70b15ab5ceef804e7cbb655267cfacd44ab1562876147afc6e0c8dc37cc25c8f46fcce838adca5598bd6c21f1985b2687fb13413f7ff38a9301cea323ca3d5a2706824b59e1d07bbea312c6ebf19abd76f42919809ff147e6bad72f474371cc95ff3ccf0f024c8abef9477e1a5f16856dc33af2ffecbd5783d665043716da4126b0ec3a6024375bafc3575ca45578489e637092fe8d7431c9a2efb0f3ca21bc78cf138b49a4577dfab75186aebb57eaf92164eb167caf04c3b54a77dc8ebdcd)))
(br 102
(br 155
(pk 9 34 0x6b829bf436e5bffb8a430569bb66b97e66c483e33c3f7eba6ae1ac37f8f4d7dc8b4d64a5b80ca53437150090631c37141c165bd1816ca4327c1beba6d5992c624d6a6d89a54ebb95e20129189597141a6d1718d229ee4d72d308d48e9b6dc024bbb24488d7080455662109e19c76392fec3324acc97848eba2d35ad135ae26fd9925e6be636c54660f282a6ee2a53b96dcd04650710c67ae6516b0ab5f7a63ace3b3ce5e2974a36e649490ccc8e4a2d1376cd614853fe4307e98c5ae65e64b091711d61e86ee382ee7571d6929e7ae6b0cf3c0df0f14257435f61306e1ede0d6bb8a0b87cecb155be5b9986774c3e524ee5368db62c35d6e49455349f1887a0b41ccae5569a0e9acdf607fecb44d6a3d5bd7c14c9612b6fefd07bfc94bb5235610599c41fa61375c97c96dc9b5e497f83dc721ab64c4349304cc841fc2e53dd662a096e462096a00cb45bb11379b55ef35681f296ba6d61d337bed27f7)
(br 151
(pk 6 27 0x5104a4dd6c348922b5578846ea36a12bab3619497c02276db8a5bd78213351b5e3afcd3457fcf4a72ae0b23af64874266b7dc5a87)
(br 165
(pk 8 36 0x2cf4c3a4d20cbf8a66700c69bf1328f9cd745b2fd3d48ac3310f986dc4e3255c8e738245b0d4122d95d8fe4356abc950a1d3eab7ed28879099e788e563173bbe47158d076ae26b0715159a6badbaa1eabc636ed36a354a60ea707a34cf9e94e55d7e370d41601d13d4abb0fd80f58825258537a6336f33ef4678499cc472ad0f4cac213378ad5f26248341e97e9b24be374d97ad3610907865fa778139f5a0da25ea56214898fd07ab412eb3bd086f0993729fa8376abf6c18b4f3ef45b6c86a8c6326fb872fc51d11a671504a0ee567add5fe618c990bcc3ec245da5cefb77cb40fdafbd619ac95197d8452a3b6850990f7e3eadca266f37d9449212efa1df5d32b508e79379825a65bf7)
(pk 8 34 0x33c048ccbe1d59949355e04d1cf15b9e8d7f768626390e8cbe29336982d5ed5664b7df08c5acc72467d198a28331a7799cd693d91f7ed6f1391cbf6ca148a1a630f92cf7321a77e93922723d480233599ee6f7dfbe2e81a012cb2905d4426c50b9ea92291d7e3724c37cc19a36d8781ade698c7378d1aa249ac8dfaa423c98c89b9dcae287ca21ec324ccca2c4d3b325beff6512d1dba633bd1241ead4bc12506f61c335e8c92db61ba1f48665b))))
(br 121
(pk 0 0 0x0)
(br 94
(br 115
(br 109
(pk 9 26 0x1fe833c45e8d6acad937395b3c05e1b508e63686f7a566a35cf2f58e69ee4c12d2f6742bd05e31eac89758836f00a64b14f7a5980d5a321ad3126bfad6c9417d3730c6e78a12b10d417b04449f5d64eb7e0be49e24eb393ed367c7526672161ab59ed591263c93524cb433c926e6f126e73795cbc1e355ee69863acf954b932997a83b4fc41667305d626e6a8f37b3f529f832194b2f326f51e66ec9a90c5eb9d66ce4f9bc331e4323afc978d35932f465a3d169f8cbee1a0f27db2557f90c7c0fb3d181f3251c945e988fbd56ae22e3ff9e37db048a776cd9d361b577af15f0c8ef8571c8a6ad7ac60b6f43bf3c8a0371552e3ff83528d552c70071619d3218ffbf1b97f2e5e8f97f4637b56be537167a496f4034b97c8a1f0dcd5471e77ce2e931b7f516d5a5db2450d0597c943f9b6f81abf21edbc514cb36acde0dbd479ae0bcad0f2fc6e6098be6b4a6ea8ee1b83d3f4251cbdd)
(br 105
(pk 8 28 0x5733e8cac6eb9bc56491fc5f1d7f8579f9176b6016d8bf626b4aa5e89c6b4bdcf37f995a9451c9d9067ae8635efc3cbdfb81a65fe43361b37aeaebab66d1af9f7109b925fbdba082d74d9afe6a925bd45ae36f8cfc2332e190c85b0ae90a8af263b170791da586dc8dc3aef20b2711525009a0bc4225d697355caf15be017992904c11d36f081e21d72561804a9cc33f2adb8e924b5f17ebe72e1154fc02eb945bcd8678a102d2ee8bf02e5e4141db26822923fbc4bccfd6e012b704bec21ac3083c73377)
(br 107
(pk 9 33 0x58d0c9050777cd56625cced8dfcc8fe26e7f82f3e4be6c8679d5b10e2cc302f30db74584849f082c490b74ba56b3eba472092fc323fa74ba438da02f55b93017e61e2744a836caeb3ec3e6294b9899f883083bb271e17a1bd6f99e61ba0d1e975dbf2752e9fb64d04520dba021fbfe0f5c484eb611b9891d2aa70665c34ea85318e48ee760bcd04861d3b8c1e3772a4d7c1cdd3f43c3465ab2fe7e336393f7e909ce347249df93f0f5489b99fb7cbe6241667e5ccf4a0780f1c92c7fd70665e190d25f242ba6dce7741883f65883c1788368da470e8667e0f45a4c97330e41e9f27ed048438f2f2b31c1e473ad892fc0bcbf5f0f51a3cb8aa973afc8e4345b083f5c41c79d524d3e97bae586cf99f422fe13f5c78f3500dd1fa8b4b8952f27cc4dc8fe433d5f3e07c78eb4233008748377)
(pk 9 32 0x17ea2975be29036ee5ebbe1f21a2cd75cef07e5e483526dc1bdd2a73e392ee1e3534ebbaa2b68b1dc5582bac28f3d4720f31cd91d712887d7ac2ba07f5d2f23f8a9e775d5238e402765c915b5c49763b3e1991efc97aec7e69ae1be2244d0405b0dfa0dc762e3c8aa2dfa67a1aa41e351ad5924cc33374619e631a968506d3bc7712e6c72470cee2510f4590d852847ddbd21adc6493775be29138d18aacd857c18f4eb8c8e4941e435f9ae34bbdd5e877ddc7700c64c6c2f2f57c113771f0d62ecf195f83cc639755d56f8a45665b23373a74be4ae398e8b54a5c72d2efa14341b57e0f1dd85d6cc6375c48f5a177db478ab652f2b5af82d219cc879b73a8b54a8a597c6647dd5bae2b7c52975506661e16db0402106cda4d46e1a599ab0add82e3b4b57e68f06ebefb8673647ff334d7bd2ee660faab8e8578928961e47a1866bdbf2f4c97be6395c48eb7c522b7f8eb46c485261ead66c22f8cf073393))))
(br 155
(pk 7 26 0x847fcbc9284860f256b85a7ec114b940fe0f1dc974c5aad07a7ea0e74d52666617dd8902bfb8e5bd46cd078b55a1f5f2fd3f35db25e0f8f07456a97384c05ecd60804cab3354fdb6410cee92f1ca8d9aad0f4415d07a4c1633e66aca99de24d)
(br 133
(pk 5 19 0x1bc5a3b98cd62da8c1647195eadc86c35d2589da6cf0d)
(pk 9 35 0x3784b7a326f0e83cce13871fa0ce7a8f61296d852ef23d0a5d748fcd43d138ece1f5eb5c0dfb90b0e5d2f946f21d61a9b8bba5dacfad30f053d2eed9a43eed6b8f7ad23995fa9b4286fdd076127cf18fcd3b57adf24a34f5df33755076127da587448e6f0ce3db6271c99c561f4324f3e24c3a52f526296b11f26bd32126521356a1c36891ed631b293e9d138ad759e47e6b3e4abd0f878ed922943baa9d61a29c938f610cc9c959f5e99c92561fffd5afc0ca66979eb482d3f6da29d6f90c036e40b9d13baa6b4399e89b79a321f1daba9733bfe8b6c4ec26f8f334deed73a0e8a700d9f86614acfb52fc495e40b15d5b09267a6b00c2a79d1df7e14b505385ab15c8b2e7df6575df00b6c8f44668c3ec337e999a35f564187a62475e7acc92d4f50fb9c0db7e49cd2690a3d844e666ad2b3e59b0e1cdf6e5d356d91fab6e416b36166a5cbbaed232391b7261e66d187c56bd69f98fb91574d59fd587426b3139277aff45300c1ed333a7ae74d8a5e68f2d25ecd13a15c72aafc1e43194b9a9bd2c3aadf24e491d866b19a26524dd4ea5c94033387c0fbf1c8d68dcecf92c5adb79b3d6e5b))))
(br 90
(pk 8 26 0x5dd260ddbd2635b6b3459945a4b6124f5683a6d9ea366aeeeb5eb8ae57dc32922f437ad15c341b3fe50f2d507bc7252f4343763394794b06ede312a3a21967184e23751cb81a656a92c941ea82554db34c69307a7e2bb962c3137e02ef5a6b4ff1a5e856c69d47a3afdd44979b18b85ddcad4b8ee98cd758a53bf7d093b3ca2072efa9262c9b3ceb892ad1be4b24ecb4e8be525354c661cbf15ec9e9581483e37edd547a7e23c9a2c9536d237e992decd33cb3e2ddd052f607a16d71e47285079ee4e2d26fd30ebb5751e2b26db83727)
(br 86
(pk 8 25 0x21fc0e37b51758f44e0b84dedf3dc7b67be9aa7b975dd9a0f49bec4e4975cc592ff71a0cfe0bb6cf7d6243db578183d10c903f8756f8b7c9b96b6136a92cb813976825bedb09d12dc2e28c99fcf7d36c27c0d89b645c934da0b81a7f05cf7d0e8a5334e5204e5db6cd2589cd5ed2b4d3b6dd6792892f1431355ab7d8cc6ab4118a18a6307f27bd724f57e1bbab0fe1d5df81a6d56b8e20ae5207f18a9b414a64de4bc56fa1823c97fae283a8d6e52c3599aa4d3692d6fbb41abd5adb3ed5669f6661bbc7941bb56db06ec43e4b0787433b7158c6ee275e8a5c54d)
(br 105
(pk 0 0 0x0)
(br 82
(pk 8 28 0x66eac26d6cf328cc4ea0bd0a9b2a8ebbf254f55a3444878a324ef4e8a48adb4299d1e0fff04c0d93ab78b4bfc773bc1742b3f267ff141feeb41cce9333a249fdb388049256db4e89c42efa628f07c592c15eac7c136adb900acc8ee289cc4d5bbe92d9e2b6d96cd585b924b5fb4a75c5bd1d64584ccf9edb2589c33cd6947afc6e03f5774db51b489d7433cd16c968fb70959a1a7375631d7a343e4a2d9f7ff0de483ece4b24fec730eb34f57e8f19f28ab9aadf599ea0fdb8912d0a47493748ecf05b5777)
(pk 8 29 0x75948c9de148ddcef69e8ad166b11fee6747a4d7a2d9773abb6309ef38b5378ac025218bd72cd1ed941be3132f77b72825b9ec71c5bac7bb7c29fbeb1768326f339ee450f891bd4eb356ef69c5a4188dca5f70f8cdf7d5be0fb2e4bbbc5743f897f46ddb44857e39b7165bf6ff89b466294f64db06276c3db762263123dec35bb8dcced37403d6319c987d9a975199d7af68b6c84ddbab0f6d54b84d745b245b94eb35a43b2e5da8ac6a9683fab2fcd5fe3a3516af53ad5b6d0a7e0bc39746f1331af4a0befa9d19995e27b0646e2b98dae7b290a42e9ff14134796f9ab5e9bcca9d6a8ae1c67ca2f577db75c87585666a2b1986e6f16d2c09897ab8747b5c3727)))))))))))
(br 114
(br 115
(br 111
(br 104
(pk 9 34 0x6246e566ebc351a0e71406d3754f7d158b756cf31c3e596e2894c8b8b8d66bb99fa61b9ab192b18a59d1138a742c275d724844dc4118aad05de8e8cf921ec98228fe49b3dd72430589bb505a2b5e9efaa6eb31575a4c3b9f1ab088ada63d598b50732c54b4d8632d454dc3ebd6e48ba826e4a82d29c8fe317080f6f41dc2931171b8824e8d2fe88cb15c935f11e2283d51dd9141978f85ebd5fb08b45c615e9accf7d104b310a35b2b6122ef118acfbac93263a61cbc5060e27feb91e8aed5075ab19ca0e1104cf32d2fba33cbd7fafc6494d6a3355e239754843ca82360d3aba2c8eeab56cf6cb0823d2fc1b1e486b67f92d395a5061444bd6a94dad39032aeb936a183649f1d918a61e7c17d67b5d5abbb5725166769d0a315523ac25c856d40d626e0d9592904d969d0ad892cb2cf0d46137f134ca3f1d792251c716653933aa3d1d4bc9344d04eb18bd7261212be0811a2ba936caa582c2ab92e56a5e2d5eb0a74fbee08374dcf12b9b9505071ab2e55dc7156cc918a4baed49a0808a2414bcd44c192ae755411c607f1e4430fe51d37107e507428c53ade230685a841ba9201514f)
(br 92
(pk 9 29 0x321997618a86c8ebd15b2474cf8117a676502cb5e2315163c705aa3b9039e5efea5cb378cbc5189f02411dd862267aa851f8c9354aafd54bde971d3d53a1fdb24942834ca2c371be491154bde411dd2e7bcd51321fdef4b8e99eaa9487f19e392fcfc398377022949ee38a8379e97b70ac33deacdaa0b006ca55e4b3c629415be4f8734c370d8390f2f3dc607f2d1470e6a9ea6995d71738d51121f3ccfad815dccf2ab7047f0ec3992ae4f971aaaaeb3722b78a5ebbdd0ebb71d63ae399cca55f08044c546b60378b72c3071104ce43f9aadcadf78befa4721e8c45ef454ac2b1b856b73ab3e8a6bf5ddb932c317040186f64d3c265767e33d2e9fa0e0de108e98ad1d1a15c533383a9fc584d74379d1461a410b4cb305416e56e675d0ae5da90e5eb5462927653f098f1bd22e9d4bee9536f8563ac886d857793)
(br 88
(pk 9 33 0x619704428e48237ff2738fb8a2e37bd9b84d6dc0d95858379e1d6d629c3570bc44133ae2267ec0875a5cd69b2b40d68409582edc0749679823e5061c11122d59e1305675fec09414e80c75709a80630857f32e9f995d567b05aeeb104a0ddc13d598326d19ff5abae239307ae975f83c396af340b5fddc0b1b24b8a3966a5dce32f5bf444c5e74681381b31465195e15dc3e0feac6cb67e7566c30d4383ee86ebd18e0d8d8683c84031ddfa596b7d912a9591717dd70075acf28261f89833f0f576f52e0ad02c1bd754aa2c4888be0ddc490dadf4b9d51603bacc2f00caabf2043d7674d7288daff1c98e45df21bbaa5ed1aeec35bb3ca09efa0a68387a64bd102c7bf5c4d6ff23891d756894c81b3210d5dc44bd1509a29938b2987a3225316aee4908366d9c14fde2eaaea04bbdbe71124f2a932a7eeabf4855a0ddf88b9d66acb983a73df443ae0395a1b504a3f1127c6ee1d319e161548822647e708b4a31b8c822030c8d0ac0d104c5615dd5e9aa6793)
(pk 9 36 0x7e96c080ec221c82b7d91dae4c4b643e3e41e4c8cbbde0f7f5c7f9c201a1f3e45ccfb50ae0462db96ecedc867b70da2454e8b67837772df65714e915fb9f41d5a0f60d0e2d0b328eb35c31f2263481f10dcc2f9158c56e6ea4cab836f1278c5a25bbc49f3f30e98c345026b669260856c202d0b09221133d8552eb951e0bc48c3f89105dbe1a7bee2ae33095c4715d4677180ec333c22c2eb32ca6f83f261bb6e0d6a644c2d44cc20987a4b958696f88986edb995826267e755f267158b4ca9f92255c82699522643020d932ece83a89ae2c31b22ecd498274641ecdb93062292ca62446998e221b41c1e93619973907cf7bcf7e1518cb67f207a16cd6e526e7518d0c807c1ae2efb9d866b0d51a4c6e2da25425da8b4820b36580e9d18ac255d86b769be61403f913af0a06dd6fb0db97882d0e9facd26d5a4b5415423281bd))))
(br 151
(br 109
(pk 8 26 0x208cb098ea89cdadd1deb31cf798e92b7c05471e5d9304ebc916aaa9ceb6087a9d27c0b04fc536e55fb3e1d6095700b2980e45492827586b0b81b30d376cc3e489179781a530b4b80ebf28da8eaf8f49b5600f4b518a0edb81300b4915b9619aae794e49e782c8bdd554e4a74f9574ea5e342d7eb8e1f01da72d3d41e48bf63c9f1a0c9ab4f7d7a5eb7c24f8996498a69b5c5f0bc92ee301cca702a372d98023d1373046b0b1d61857b589a13c674dcacf3e61eac71de80069d32dad26cf8753661ade5e506cc075f966ab9d657e0b72450d01fc048b8d6bd01d7e173f126925ed680925d69d3644c5542098fa3d8238dca49d582d9c211d23ef5d509acc8faf1a9960d978d7565ece886dc138111)
(br 104
(br 120
(pk 6 16 0x24bcc658ae8b18a83a5dd525f756e4e999362616c992f5eb3c8e8b4e90ae950ce89e2ba856bb3e13a3)
(pk 9 24 0x412a6ac9b90620c2a4dc072447185cb804168eb5442570a8059c0ecba1fd29c911c87a97c7957277957a0b6ec98ca63b825df1077099ffb9e54be9c9acf91f6bb8abd2f5aa5ef88f11d4d8aa89abf4439e340f999ac8f2e478d5f9bf3e17835ae5c6bf4bd1841a74aa53946eb78a4cd56107d86f52f6602cf9eb90064a6d59220fdeaa4412a94eca66a85aa0b0cbc39756bd0f9ad66eaa10e90620c0b0187c331e8176600edd7a02f61b0cbc00e8d236bae45ac3239576711de22a2d2af3a23b0e4ee966f133bf49106eb5071065aa6e1d4991d865ece84155d8459f8906b722a3d070d0f5aa026ac666b2e2b3bd396dcd58465883a34bcbd012ae5eb54019063706483a0f63cc4b4b3dae2d59b046616ce99d85f7d49bc57b9f1ad7a5e8adbd5c5d542868eb3e283aebe97ace33e1655fe55727cbbe5721cbab87f09b96bc4aac374bacfc8da13747be54dea4a2978d561ba2d33e6ac79e33f974cb1ab82d7c1791ecfcbec9745aa301dab2ae8f1307c1ee7679ab674e9af0a1112f2f09882558233d10209e436cffcd99f2d502da8d54bdaf8435668283b8ab5af7a42c992f5982dab0e99c934e26ae7451eacea14cd5a383d33e19addf3))
(br 161
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 159
(pk 2 1 0x7cd133)
(br 103
(pk 8 24 0x7d86261d1525e85419a43c0b4e2612d244774793ea319d1db904c36227bc7a0d80c5f468c5dfa45cf5191c9f16b641f616c9389175b9145ba51e1adca29e5cb3754b3428a745a051e4fa4b7248b0d79e67985a5dc5017bc53f4bd5fae20ca3970d87a6777c75ea93e15c85547ba5459460724bde4220b72f10db5c3a2d3a9af46038f9478b83d0da8c07614899e1e8115e3e5962a1362e2d7c2f75b19683859995e6b2387c1d9b45a098aafdb2c2e76793e48b49a0a8e5c4199acc3d07a841afaa161e826546609c09224117e26ce19ebb5)
(pk 8 26 0x79f9009ac2a00c2bf200e5ef31b4bc94287a1371304c567e35a4c59f3ae7cb383c6ac2d8674d72747a346795614d9222aa4eac471319eeb6728205b54fdaf1ca67ae339912bfc849f91f09b3c6c330aa710596a11389cff2138f19be4eb2508a6d36587a48a14d59219d791c314043a6a15ecc0042c6b3d7e0f6be084d9f4ea7e8317e2603a6d2604e55991c837555209b953f32f2a4da3a2fcd971ed41d6a8844c8f94e9f9ca7c91f3e9b4fc076b8a0a3faa35416596948f93841d0ad49f5597026904c3fca3df40a4fd99ca666b0a2533f1ee515010d97ab738683da4629549f43fce8550a0eb54fcd540f9ddb7)))))))
(br 156
(br 71
(pk 9 33 0x3bccafd52e3b5c8606e7f1f42bf4b7b89ac62f9f7a19d59ce1e4f33c690a4aea6a1d4ad1f6155cafcc95aef27ae26249ff5dcf7706ae7aae4c9efa6a3ca17ea1fa36bf5eb5664d58e35dfa69bbcc9e63707ce8eafdf03ebdff3a90fceefb3cc707eee5dc3cd56e624ee1297106cd6efff1e4c707f06f8e7be80e436b8797574da0dd7866ff0539c6894ee5fc293ddfa209f7e64d31f255dcd41f8739fbea222095b27fe790d7ad3358d8071107efd0a02b0dd6df51be2e4573dd52d92750dae5fb58cc85cf06dde0fcdb5a5ebd41b6b8d128dcd45e52ddc1bd132be991358666f3593c3b44d41f5f9ac456d43cb803dbdd25d9e33dd4868522b9c8e21b87f5c0743aebbe9d518b1a9cede51115ea1f064fecf0d73bbe67ff8d71b1f3582b9175a143733f064287dfb7e0d3f47762ed7cf356c26a6f3d4776b046fd1662fcf2e191d47d9e5dfd6851c644a2d6d052b59169ada2b87cc8955d0f3e40db7d9609fb6d3569a825d0d2560df56b9743495aff2fd4f420d068c27ca79aeda6f9721dddae6b9906eb687896f41f0d0ddf3746f1e8b3bd873e444bf4bd18f)
(br 81
(pk 8 30 0x16d334714fde2488cecc19f355d5e2d27c328395008728b8668535704330cb7a141e4f8ee84979d6e4af4bafc890fb045402c335444644c9e6de5651798ad3ccf1d42267565f9aa4fabc66cf5b7096f74d211616ac9f1e17f8342d4ba4f1987288de22e78b0cc6e348e5cede9703a845613609076e01799abba1bf0e3c430f93e395b9e4330fe123d6d2df3e41a7ef327c41624baca20cded4016a8cf9796f99afbb8657e333550e012db9e02d7867849f60ef47c994e88741dbb915be7cf5c804bb6d214b686d75fb9ed21e4eeb7cd57fe651af14157c38a3c757d499ed593)
(pk 9 28 0x97b3dab27a7448b3c5a4f07aef6655cafb71967b0c0731d5a6b328d93c23841b57b3c349edcd12eef534d3e30e986a17cc5fd11b95ed35be0c6cfac9e02159a7778b3052f4e844d77a19c989db7618410192fa6cf9453e55d260986d796eeb72f17a83bf441eb60384d6ea2511a652b6df30e4caf5fa4419d72b4bf98074993c1d7597ab709f9e127f67a6d07a775beb899fe6fbeb0a5c331b016f4b8cbf4c8f1f091203882099e5f503f850947068b30a19ac1e619316f87e4bbb50d0709061db68694483be5770ee6603b08065ca3e663841518b2ee64a32619829ecb2defda843775161bfd830d02e9e78436e6527d26326bab0cb30cbb3c7767dd5619efa9d62ef17d582a6e4f90c0232af55c3599bd2a8f04d9f04e5e0f177c8baa1ceaedc02788ea4c6f4fabccff36997f3a4b81c6fbd055c4cb3f3053571b78b8d861d19404d51c6c2f94ebc63c3795b568f6b745e8f93c1b6f0fa3583459764c052f6e8c8df9e01088269f7e4bc02b303826af37c79775667b587)))
(br 161
(br 109
(pk 8 34 0x4a6013066586a6cca0095ebeb950fe5064c2fc05ae6b694df7d0d8cb49952079f9fba77d5bc9fce9efcf33cef18a48bc4df5a4d33f92a6c0724e743e45d3e06dfad71f47733d7a10ef1e27e04cf0e93f244f4947b649fa31c60ac9f2bece7e2638e9326e291477f380e4abf3596fe780236a312878af67c34290a1fc2b0531d361ad51efbf4d8fa2d099a3680d553b65a404358980bc7189bc79023a6be7cd5141427bccb4fc0193158a0e1bc43289a7c20a161fc6f05114e043484f549d79021b672a57ed90d8f83e0708f360110b58e3250d80e9fa79ce358d053338a36e1a6c9f2164c6b5f91cef0599495c522a8def77c9f0f9fb9e1b1ac6b0c1fc8f4238e49ca8f9dba210086d835f9413542ba327d9e67d984d3a32d240181d3)
(br 107
(pk 8 27 0xe390a6b6aabc3b9c77ebbdfaef7ec9cfc35a5360b851dff5ad24d7d38e339e56e9ce3fbc8549b4f3695f94c3207278f39333afc0769d706a52299e6cf1dc9f13e9594eb5eb61c09a4011ee13121aace3633abd6d7f8ceeb420d9e6a36b5c84d74fc9126d7b8c787eacb20c850a920b10c53b9514cd71e216ad861eb8ae52f29f4532f2d602971cbcce47a481c5c63d6d4fc8ffd23a53de9780e92425e46c343d4fcac4be4f3c15b1a4f9964991442776b8cc076786c3c1964701dae4f35b9dc4bea4a1eb3c661a9f15b575a1963cf567ab457849313f5a3c90beb0fa1e1e5095b9e106bc2080c0835360187acf5683efccf1bdd)
(pk 8 24 0xb8b1c376ac3e4a1a2b4edd679747a24eefd4161b714540791b23a14d6be86dc43d3f50a71235364bf561f1fb2f1bba1abfb9f242206dd599ee673d726d393d5a0709b57d35d6b09aa1b32179cf1846c14e9b48e038cf39ac9b6fcf5428e738dfaefb4e2d537199b0d774681bdd33934610cd97d2b6fd83108d865867bc04adf36a8d59d10884ef9e33d7f5a6593774ad03a8c4bc9bc37456c106cd5107c438d060ddf89b1b6cafa5d0b0f579213dd9e156b06f1fd839249215f99e98cfba5fa6c6d8319c0926738dc78a31a5414e86eeb0b3ef333ccdb51e9f93eafd7)))
(br 166
(br 81
(pk 8 33 0xd21eb758e9aa5fa3b65e2fd06eec94fc5de4950988e95020f8dafcf792d3a2c95df32a7ee767c26337eba8ee0df1d0a3ab5d7f9e569ee222ee1bb6e107cc8bb6d6a4f9770e9246ebc0facd8bb48dd107c3ccf278dc930e07efc266a1bb3c9f32a883d866f6caef8317705922c11915b76ac970d9aaca6562d61189ad2dd389a08826908afd868b060834456de06edd771dcc4bde5c637b28b71b57a7e116160d5a7cdb4df8609b50b773bbeeb6811e5dee3abda4955a4f6137b3c6cd56d0799986a209e79aa6a3b8f41d73e5c3d61aee9b49e3739c3787ff0c4aec90d8379e0eeb8df397659f33d7437504cfbbccf3b8cfa829f4fc2a266a87578ef19dbe4386ed593)
(pk 9 30 0x5fe78cb73c993e49e44cfd31f21f32d5e2269abfaa0e9dc936a35f78f79efcf358f6dc1a56e98287ffbcaeb68dc7ce9bd668283938b0c32edd84b769e78ee6b77306d330c065dedc97cd95a7abbc664bf563bd77c20069c53a4dfc8d0c4db7ad9a69f2dc4fe9990cafc7a6502c65b52cc1a2344bf69ada4f983471b9fe7fdfb069f9dc08ffb56c2d72e5f865864d63e62f25f21605f54b7698e8160fdbe139c661a5a62efd7d5c71e73e2441794c25b7af2fd36fd4dafa9d5dc72535dbe05b4dce130d244ca208cb5e0a08db41f129ac1ff9190b172057d46e3e7cf33cefd585cc08d9663602f2cb1c8279065fe2c367d7e7cbbdae9f8747c6b7cbead39de3beadd50066b6f3568e932dda835136ad86da5a27adc3c1059f934bd3e33ff35e0a9be5eb34fc3a6b07b0e986a3a1324ccb8730b573a066fd4283db3caeb6d7b693e498e8a926bd0e9d358dd03742f3f2752cb1b40b53a2d8b91c162b499a493390d6f24da96ef50789f1b827e2af8f))
(br 194
(pk 0 0 0x0)
(br 76
(pk 7 35 0x2298f3244376e43d0e8fd10089b3ceb4f3a32ef790cc92eeae7be883af2ae057519ac6d9e1edbacc94cb75dc3741d66a39b4511bad7251b4d66c4ae9507edba8cc957a89169b29e61be08363af4c8259b043aaf008cb41d8422f35bce869aa85308c9d6c14eb3de61520a17ea4fbf27d2679afdbcbf02abd14e1c8767)
(br 159
(pk 7 29 0x26d3f50abc86f0a978048ba3c47fd0d1bf896e4562d0df8ef11c62a339bf08dfeb2da7238e8e3957c3966479e69f6f1be1c6f851bebce3e101c6fe7d261c5cd26643c0dd19512157e8762ed58c8cc9f578e378a89dc438e31dd8bbe4346e6f57b893ddab7f8c93ea39e67ce3806de7a90e2638de2d5bfc64f3b680bcbacecf5119b5)
(br 171
(pk 9 28 0x14c8e0523d282c354e371c72018aeee33ed52b9c70133fcedcc2650587f4c415785e46d36624d48e0b6a78f6f03da4d67aa158b91d9e1f871478674698087c4dc8687098755efd690ae6601a746e73833610a66700ddfa30586ab53a4a470e9a86c261f07db41d20c56113410ae9c4c874627083e91b70f47eabf9d9c97013e5e75a1913006370360da502bea4bd9f2b92e3db72ae6628cc9040b19e08cffcce841fcd996e25edf083c37ba5d2bff604c11a6526c0079c5df79a76b433826243d0785ae8bb87c3a7b8e546b74e9959e7994345dc2ccc92c882d2ec1c208837370224827775d0786c9795adc2c341e999772205b3e5c4bc2fe584afa60d9ad7106ccc9da328d1c67dc807f0af2e6bcfb302c6867330f06eb4673a8f41ba8d22810cbd22396f66d383a22ee83b04a3625020bb75687a1124435a95)
(pk 8 27 0x8f1372fd2367a928d79e2a72292e35cbc9ef5aa4f2331bf4c96791443f96bddc4fa3c6bbe0661b2f696982e49bcd497538551e6a450d28eda9b486efa6d5ed3c5cd4e6bad1a44adf1e334bb3d5a1a3addc8f6b392ee2ee4f0d4db2f57a1e49ab563e19ce9251f850a0de4edb5a45a1f33b4d0ef197b099fcb2426d519e6b251c006eee53a9de4747a75df359be48dc6b0f))))))))))
(br 139
(br 105
(br 152
(pk 8 29 0x1fad262e364390e18c1fb41e3a107488e2b418863e7b907275783a1b42731bc83f0a3b50a413dceae9f7e691be25f7a3806bcb058b9943ea287310aefb32a8a1dee63857df7ad0a1ebb40989d069e77df86f2afdea08546c4fb7d08037d94100906dcacc1e2b11d07078e88e5962b15381eea4e7de2e6f2ee787a27db8b42a759c390e1b4bf23b4de4d231fec5bda11da5d53692b8adcb2e89896c16d8a2b640ad888276805e70b257e4e27b83a3df7de7186324b5792fc02bb0e0f107a55e42a106dbd)
(br 166
(br 170
(pk 7 29 0x25e8313882419bd0a556191fd3f4e99794b6ebaf41327395a8839235c8acc628658827183692ffa8de2759a5c1b5f535768c507bde656badd869fcf41bdc6e841dd6cb09d3fc1176ce1c5d78b55b806924fb0c2262d76e6893f1711320af44f4dceb)
(pk 9 37 0x5fbc73886d7f310d07bb49f5dc6b74374bc5fb38f410d5fd2f76823683c370d93e131e85b6a9ef9f81d596076fda9246807f61a98dbae93f0e0cb7f97ed738a486e89741e95077ecd556c3ff0f8aeeaafed73127557efb15daef14724f6a5cb7d2bb86d2f1965b80db92ac0f9525e5ba29b2770cd50acfdca5baee560ea7c6bbb47544b4a21e15adcb79f9a92d72dc8570cab0d856ee4f96e5b665167b5d25dac172988b43abb8dc2dc3a44ed1a922bf76e78eabf2d856d5c48c292eaa9785704ca9fb6456f5d785566a21b2aa1456af1567ed9112e96faeb50d31619949c1d6171c93284517fed7188d9ff77691d20dcab36cbde4fae9a41b756ebc845867fddc75cfcba9f97a5c4e7fae8ca4f5e644cb3de26556f2e894111f23bb5863ac56d70ae086dc7625d27925d0f3df9e3289dee9f925dbfe4913e90c4b626b7875a7414bcf73289d0acf6ba7ead768ee4ad2341acf4286dda4af5b4e77899261ef4e513a07af162a08e325f7474ba658f571054191b41d0f3e220906e54286e8381fc9f16e0885babd0dcdc6115c456d716bea6382f3950adc82986ec1353ac9115acc5aa6e633d1227d5872f2a5e93c916e54de13970572ecf3557b0ff6d))
(pk 9 31 0x9cfb5dd9edcbaac41ee18915fbff3d0e015b8d73884c5a2db15d33c683d27c94d3f5995492af0d5d27044065fa5dae1ba41b7f0d71d93f6311b155c7bbce82ad7621e0753a34623d1389692fd706d78eb14d0eb3bd18cd99e0f0b60eb3c8a1a1b1e40dc383a3dbd62418b55e1715f86bb475ad6838f3e0e06e7db8d5ee319799f66429386e0dddd29e4a7f823be3af357b280200ffaee1a4a0dd6e2afe420dd3e465bd5b9e4e3dde484d3cb3328a83d7122ef65a5ebfb72ed7d81ebaac11378a5e59b3cd4a8b3f3106d65389e996eaa754ddb960a538553898a59a820aa71b8982ab2b6bdf2650edf88f3f11c1e03a29a5edcbadb3d6580f59603fcc543a8eaf4fd54ad598d99e1e89ed6dc244ab1618552f11a27686cb65cbcb6012ac413ac1e8ac8e15ff89556ce2f79ab72c375575883d32c1cbbc712b8f6e5d5ed7982f9273fc6e60ddc138b72f3accb6f)))
(br 85
(br 133
(pk 7 35 0x42ef89e34b6bf4545b30bdd6c8a0f3ab8ed2bfa7462fdf6973a5017246836bcaa77ab6f422fbf0d1c02d4e4562ea971d5e970587c1c55a83836badbea3ba2dae77954075b5eb31d7f77dcf9a499324ff8abbb84fecc022b15bb89c0721817fe2d98db83e9f1a9feda50af582ddf154b9d56e7ffbd258623e6d1)
(br 161
(pk 7 22 0xadf68115714d5c677b0d02ad0993b3e2a0149dd2a84d2760a7a639d61ef6324053a1311e04230e7f81c277d902421b67d3f0ea75c709ace1efe3ec6f9926713fe1e9958622804543d59c90dd7802c1157d9de03a4de6031e693f6622acf9d6ff60db42140fda4d5e9f)
(pk 9 33 0x16d5f5aeed129a5dd52adaa5e32c576900bc9d669d09d34351d63befa682318a727df64f0842c2202d2f59ddc542a226a67c9c5b13c3cac62c716d4e21aacc7d362c2b05a28161d544988589c69ab821584676dc653270eaf267738b6ed11f34cd117dc396eaf3526a7e2ab1d6d4bc9bf7a7a7d9389ece2d8984e13a3b493e7fc3817f6b39321de77f02b5506d899edde601348462d86b693e316a23fd86593856938257ce9efcd09efe8724c9a4415c1e4e625509a757f5dc9f7d806ab847694d93ffcaaf301c32d14d25b38a572adceed31d7f6686c43f67db4b4e672249e1bf7a4e889b42bb43c861b77d248a11499ac08cd4705bf7a148a43619550ee39573bd716cb5f48920f09912d961ae277954869bd2c74bbd6b69efef8688e160795b9c4286fbc17e628a0455fa1f71c1e9b3ab0d2fcd16fb42485a8a05ab3e2b27d36b3429574bc1f2610a3b112f1a0ffb3de362881f554ebbefd8a6e387a04861396d5a13c1cb6b1068081f9f27d0e55a49aa784bd3f8fdb526436927deb7bc55d560bbbdd)))
(br 95
(br 175
(pk 9 30 0x26b17990c1358ada4f89daee3c9134030eab5e2d776bf4cb0cab008aef85e5bbde857fca700e2649f321e7884ac8755001c380362ed3cfab24775dccfff6533fd0dc70077e00d541dfb3ccac2b5590e1576f25f64fafc9c1901b959af35b93898967c9f5b43d1383d2aa0cab25321c9a668ea74ab14e3eefc4c2ce8232c6dc02a94299ffaf35b4eaddc9f277c4ead2437f89af13cc2c9ccf7ef699ad04877fbd6fd2576b0402b6ca72dd3a4a437f89da629c0b2b218b3ede6f1496689c03098e5a46595605a6c9865945bc90f4947715b67d7ee839a5f4c715d164322a4e1cab79829bfc4e329858065639274cd7849cfb72ad269d1c6dc89c72fb27cca540386266dd7721a78476209993dda465bb5bc73a791411c7892143bf6e8271d161d6d129956652fc9c658ac9e5b8f5d5470aeee49a4bed0e1d3287c4e72317cd4eb498e43334e43d76e78559357b7dd)
(br 151
(pk 7 27 0x1df69dc489da9cef924911ce52ea2690da7bb1767d2ed383e943d7550a0f535b4711ee223c97acef1dd0df9665d2ea3d1248f4f72ff172449f1cf1caa1cc99260e23f69a79d861110eb805dd6b93e1f47409ee1162eef8e4aa48ec80e18a4c1678ebdd459d649c0b051577)
(br 179
(pk 8 31 0x4345d507311962d989768e4f3470ea1d744c7728bbda4a08fad39d6191fbfe3cbea4f1f5c742b4ec12aa1693ac3af31f00dae8b4090c07490b663f90e7be889bb4a3d6d1c723a089c1c8123e91444d8e16c138757ca53289a5095c871d11d14c8727920e8cbff3de972799051ff3127a39410f538a4bad874baaf7fba097d0f5dc6559d616438747c0709c8132a21f0587a489d609f41029c9eff4713c640609e9496bdbdf9ff770b6ff45)
(br 91
(pk 7 22 0x3d529f7fa7e92c291277b5c5771d1c5c7ecf7a3acc56c030e9ded73ae91fb479c42a3f68e5277e6f6c91423ec86fd932b496c072127b8e5f5ef5b92857e9bf21d3d1964e37e4371c54aba2b35bba097d47217892297e7271dbcb742a1d3ff43f242b3789a3f77)
(pk 9 37 0x1bd06af6740bc44185a0ed72dc7a2ad95ce2089c38c27a155a692ff7d25cee5bf5594c2d9d667409960f59f6240c39ae87058f2ad71c416537fe08279925d9cc6de74ff5509e0f8ce95e7fe16c0e6442aa2a9283e855e03bdf0a7fe910ba95e32879d13e044b712b79c439a7f49c5777dfef85e2b978954568b3e6e53402c140a7f2ac153b8fdef1fb47339e6872b2bc44b7c0fa3d13dea35a16d348e240e7db932c8783902c4ff25d0a8e8719ee21f497fd7398a521c97ab6f7e0f81fbf25a2673fc8aea7d5de75704fbb8954c78e26189962197754aa436bb9da62cbf2bcb61569e9726939915b58c90c4fdffca645690ff835b6e7f7aa4d3aaaafb78b5c54740c96c3a8731de262f58e49e551345b4e813defd4588e7fae287ad45b174220bca2c2f1ddf6196977dafa2175065fff1c7c45389321d16dc742bde3e9d52b5c1f0cb43244d0b665443ad7d2433aa7ff9875a72186648eefb0f674ad3bc95240621e4f3ec8faa28ae2a62fb2140874a23fda04def71d88b3b7429d691537b5c877704d257793)))))
(br 90
(br 103
(pk 9 28 0x64ce0e2e767acc1e63cda7f3ab4e4f87dce320da0386e95aebf9ffdaef806f90d9361617f24fe5e6244187bb47d5fda71ffa9cea95bdae1b7388af9038372706e030f9a6e96c3bc983729c53f42b9c6e7fdb83cea09aeae22b9d5da55e97fd2700df37e2fc6e69ba56a4c65be4b347edf83c674edd6c8ee3059172cb278dceb0e88f3f1751c1e1ddcb0cba36496f02c4efab721e86ffc2d86e647e87efdfe7726c0671cbb666cbf9f783e09a7e1c6ce27ff6b80bff1b80645dd0af7ecd0d8410944ebcef6ba148bb699ee3b5d6d6686cc7975d653d21de4d7f551b97cafdda32b705ff95b2575026cb2a569fe67f973bb52e03afed727d3601a48c86c4e220984e37e751b837e706eaae39de238771b1efd5a7508a48f8d25547cf2fc5b03b5c2a81fc9a9e4a2b8e308879b907f689fb23de5b768d8832a93fb)
(br 152
(pk 6 20 0xb627a7ab66db23def41ec34993b048ae50089e921b6f2dc9ece2ffde6577f298adbdfb09fb442a49ee4f9a2a1d)
(pk 9 34 0x4593c1a6d72336ea0e35a53422e35748283c906c58ac9eb1c4fbb684c233a26a2f9c9102c0dfbba135ea79389a1b364fc04494d018e727670445fb34693ccd9792226cd938adb97a1b1584dbd1be182e3b6882488049f4db35074fc22f7b0cfb1bb1c3e9293b86ef804c77bd7ee7245dae06d22d80627b0ccf1b6e2a4f992dc1a65d60693a7422e55eada671506803b7c30ca7f04c31a49ddac33ed1c8a9b0d8077455ca5d4f8c80507932eadcc4b3526c306888f4494dbf465c7152710f4361bdb96f7e63ab5da2daf526b6ff8190b27c8acf86e1073cad92bad275083ba1327a56b719f3a371a083279c5d9327b249fcd3fd9c1be08440d1bc1c20a4cabb042283cd816934893806c3af04e8b4eb722bb0c9f66a6c1bdfcaa9a010dabdfe130f527662fc9a6434aae566aea7594ff096f4415fd82dcbb5ae8384516326561abcaa9f8d1d0642b2d93dcacd2a85fc96e9266fc91d8277d22dde32ff57a4eee3bd24ff3967a6c1a361a71b27da0d4d87b9c944509af4b6970b697a6cc7619ee3dc820d8d6bbb4c924662c1303eeb049cbd2f7e575d57e9291c64ef4bb5f497a370b76e495efbce3ddcbb8261b994f6f)))
(br 162
(pk 0 0 0x0)
(br 97
(pk 7 32 0xeb94dcf62ecfb94c7bf5ddf213a1f7a2ddf3bdae00a197e1e94e5573b6466c92aafc6ada66afd1716c3611d77626793869dee516dced7255b4c8158dd71f78e524eb60b94ce1b00deb2aadac34a731dce33a4671106727f34f7cf5dc72d77ac1e639de4f61b9caa430d8b62bb30bf2713810c89a4e0dcac9e1a65ff)
(pk 9 36 0x357ecf95be6bc267fafaba4e2d928177a1ebbee50e82a7bf0f52ed4e4a7abbecf0efdacd774717d7718b2c2d8dd8e646e223c08045f9f73d7d4959f69d02b8939220ae5d3fafe4a8b77cbb259f69c2c0b1598e1b692d89e93952884e16bbf215c89f6023dc3769d440239453a5e1eae86bb8dcabbacc3b5a67c1c4f00abd7a8131c3645d7741d9471dff3d37d69d7767dca1d00abf0c13dcf56a15119645d8bdfbe4728b0d61974bb3d7d48b99586244a805021ea2cc7921d72946cd7f77d77cd0ac5e93e6b382fc367aff4707265e69241bc53bd6797f441bb3545dc64e28ffd5b0d98e7ca2ee5335861e83c3601b32f59c3abbba820bfd16394d09e8b0ddf2cb21a484ece8397aca7c95816021b0f40e6fd9e8387aef90d246ff61d67d775d6209f3435ca2b5983cad2dbecc75dddf4f8fb2a67278ee8172aeeb886af4560175945f6bf0199ac3158ca8869c134d1b8a9d02bd754775d2fafb2fed345f245c737e5965d2b108d17536490ca2cd670c8e53dff336cc9ee19c7cf9388e323ae527e1fde07589c7bb6d)))))))
(br 133
(br 120
(br 119
(pk 9 28 0x2ee3ff3c757fdf8ad7702c696e9ed7426787a5ebd189a33fc8414c86554e8b60f1057aad0f5aebb991d6cdb32df0caf4f99c9cca4fbb4eb196116d862b7d5ae039de5dbbbfd4638dcb24bb262132384c267b749929cac9e55c4e3a9960e906b310655ae43282d9cf97529db967122e55c3d0e93772842b30fdd5b95739734344f25562fc49439a55b761b3e3c8ce26bd4289c4156e0926925a4995609e7b0a8d7772868b7ecb317e4f97af40f32ee8aa9eebb3e77f04eb19a5df3eba854184d3d6bdb85ad52ee6466dda3b693a93495b5772dcc924741e0dff09f08269f16058af67cf0d2ae49acb07c9c5a66a7c55c232678780b8396c2da7566c21d66df81633e789c71b0db82089db4c2afa31db26bf3357f9e57d1b5c1f742716d3c1d3b7345b0d2ae4f55d1)
(br 173
(pk 6 23 0x2dc9ab49d56c8a1ac36167837b4a2ab3cf5ca36ed367c2dadd876d0e87a87728a8ad46bd)
(br 175
(pk 6 28 0x8f9acf273ed0b0427b687c5a4a45da4cd552ac3aefd14a731c9ee707a8dfebd72aee2a2b)
(br 151
(pk 9 34 0x20cce57c3884d76ead15c4316cf8abea359281fb7bf1c955525d57cb99f0a1c724759556e90a87a8756a17048a51038afcff32df13a86dde69f1273f9ccfd717487f1cf1693e2aab15f44ab3553f55c9255de87ac3cbecc4942e95d51bb41786491ae14574580ead6bbcc5a3976c98d7cf1551537137106da65114038177e11da7130f82d074233db8276d27daf9e2ae75e8b4bf34e8b42099c67d1dc35929fbc077d4ef3ce4be1793a16ad6be78e4d3da33e758954b9c9d2d21486f44733c2e4c4bd1214916b5fd615ccbee85fa145a4cc7f253274f75bb9cbe858eeb6b0e8af55af502be7d17d53f6b93e935e8ee6ab3e558aabc5aab8699f9de2b829b4e253490fb7241bb4ce83addaee7cf4881655d94d223b4956ee215f8a39428eefa80ee73bd5ad7cf4bcf85f8215d5731269ef4af2d33d764cd2af4e8b5ae9ec9b32719f7e2da48a16b8ae38de726eee5)
(pk 8 34 0x18e7559909eac5d0a456bbd6c25b1ac61fb49b9cb659655a5c9d4e22534704e2655996715270717e8eaa2b58e63ad6ddef10eadad91501caa3bd0a2cd709d5b279c47439309fde4f3cc7c7225d3f48bd21c9f7c271dfbf57b722da3843d6f53e5e89d56197a774434289f0c13927f64f4ba3a0ebfb0c721f1515b28639f77a3927d5e5d13a3b9d0e8a6eb66fa7ba0f26d245ed24ddf3b6f5a43c0bb716ed3279de8b61a12a9ee432eadf5cbfad07a4eee03bf74585da5193438ac54cebdff1a630dda22b155eadefe8c5ddce85a4f71ca15da3097f47be0b31d773de4c936b2e9ddd57bd2e10aafbfbb4651272ee94a21e5d677f926f4b72aadcf)))))
(br 105
(pk 9 33 0x5bb787c8692357515fdda473fcfffb312652387c85ca01abde6bfa8b082ccb5aef9897d917518cb41c8a1eadd6d0087c3384616fba4f212d833fef35d35a8ca9f636fc51df91c752dee45131639d4724356bfc9160915857fb3064687b170fba2e832ef7a15e2c172adabf805249712ff91c1f5171e8c97008cb22e1f60951aeb31df935edc576e50ec4b700858c4168537ade7eaf27ca218eb3a3bf5fc2dc583c1774fd0ebaa1e92805f2b7578cb957f07a7eff3ac57cc4edd18d15fdfe3231b727df29e5d7cabf080231fb27d5ef35fd446e789223b1cea9d15b193557f217540335adefc1ecfd2075bf0c5fb12fd2edeb3614535fd1601b1723aeaa8842a4349c30af1f92ad1087efcada31ca7e2b4737ed7278a9cbea0e596cfc2058788554558b34fa40bc3ba15a3e77aa92a49d52e643247679d69d4f5a7519d46ae8b495fb5c6ddc0ce16f215fd16b31687c1e4f6927)
(br 85
(pk 8 36 0x3f7733f583e0a0b5c9a9ebadb4877722eaf1a662b2eecaad4983cd616a202f73b4a74d7c2249ad476f6677fec9725d24956eb7d3a39692455f862083de22a8e2da35f7e608f776a7715162087af9568e5a735fe6bf789348aac19c996c668d270cef41ad46af5dfdf9a0b13bd6bd2a80ed721bec1ee70ceda5b64d1f74ad458ac5b0790c660b5ba0e1164c070f922b7ff622ec97993e0f23922c121a3dfa9d4fc9455b7617f80e6b6916c4ea2bd4f)
(br 159
(pk 5 21 0x1da34c76133a74ca3973af5aeef954238dc3153bd775d19a1cab31)
(br 161
(pk 6 20 0x3b5fe2a4f98ed2ba92378c887276f9d26c977cc72140242c49dc312d6bb4319dba17649359e4eef8ccc734af759746787de24b0b7f38bff38f15b7eed7f934c5253cab)
(br 90
(pk 9 35 0x15a2da55bb838e8dfa7515804ca6f5ffec8f4a519fb4b0df8a95b8613554689c6b24aae50a1ae5009d6b6b057f6161a38716fd7109c416bf7b5a49037e915df56bea474a9f944a805ca3bed6c72cefef969d0ab6e79de239ae2caa6547b9cb7bbb5f346f697eabd0a6b0d1567bde274e87977378687d0acf35a4bf5ce6405b3cde343e42f1925692a83d6607067c1e5d460f7dab49aaf3ee14de4fa2bbb0d241be5c94aec342ab56e2b106658ba2d259e343dff0a6f9e8b62e138d56d10799407dfb7b9d864f19ed3ec51e28c8e441b5b0b5ceade012893eda37db98900c4d471d7496e3e5695145bee86f4bb1cd50eb3e01b5c5715579d6cc1ecd27c924e4909c4ade13c90f4ce6567ddf00b72239592fb35d12a4fd9573ac63a69273448e90b94f2dce06b7a3840c74b45ad2f72a14775c5462536e47efc1fef08e4a6b19a26f62e3cab5da0f42b5f9cffcf5fd165b)
(pk 9 37 0x660c8ccee42015d47afe4ad2b892f7722eb7bf11c0b6f2efc777df6851513ba8df8610b7b5c0743a88d0df7ec451bf47b5813a3a53ab4357745807de3347b5c07cd05747b5efc866f01df6ff19977f919c22aa5ddf47b4e9ea88b66b12ab4d638de29fbbe1a2ae3afe013bc856f7e628569610d685f7868ccc7340763887d21d199bc65fe28e6be552e399a4e177b8b04ef35d7aa6b40b15a53dd09ccc2dff99bca010ebfec5a9efc33358d925697fef5d138b61e513166d18f95b93472bf5533ae8cf5e2afbf5816dbefc2da8cc72507d10cee8de024fb0d777ad851ebf9a49fd7aeefa93e01328bfb3f95fd46c30d3bdae03a3c679a553155c5dc47277d4c5ca3cafee3a100bd6e2859613b5aee67071135895e40dc7470049f71c79fa99bf32ebb915c4bc57f27c795d71477dee5928b4284bbf48af704172a1477d577f787d8b3df7f0c516bfb9457dea2eb17747674a17ffd71efdc542a2c94ee5dda50a39315d63811da49cf7cd60bd6fab964a1516a35a27a4f6dfdef93393f85f666999de433de31d86fd166ba33796fae3175189928c695aaf43869bd856ffe579bf4e35a1cde2771c3c0716f3c6f1acc72db0c66ff314f)))))))
(br 109
(br 151
(br 125
(pk 8 31 0x33d9f6a718aead77d6623adc6b0a841e1b3c6299de4adca6a5e61dfee8030ebc554f1759759ff960822ddb759ce8214dfd62497be047beb39f20716f750fe266199405e136086d3b3f1969d6184c9b9edd7683c343d0d9de4aa6ecf92255db95fd14d6f99d82106ceba4d0784d9ff94fceb4bd035e357cc981e07c9926076b917768f7cf3e50855ba139733c8bef01e2702084cb9b7559f2cb5b869de67254ed79f2af00f741a5daf9e9ea01c9270f52710acceb00d24070f70c93461bbd)
(br 137
(pk 6 31 0x10766d2655bbad806d96a727dca6ad778a7e1d1aaf5089f1a40a29564d06a820fc909e5c6a13ef9666a8b81697a2352d24b12f46c02f9)
(br 120
(br 101
(pk 7 30 0x2bd7a33e7a7b9ac0994cebf35b725960a71dcca5f5669ba209996bd16add5ae71f2825ecbc0b47eeae2bf32baa2e4f1d94bcce7bea72f59ef510e199f262cee9aaa21f244b2d6eb7cab829c906bd9bb3a5f914ecd26d94eaa5d5c119e26bd75b4924f5d7e09dbb0d142edba12aec36ba4d7a9e8f522ec99f3e4f40733e4c0bbf0adc9169414d871de99403e18d1b9baab2cd17)
(pk 9 33 0x77d7449d789a1fca0914daa78badf0bc71ae21a0acb017a8c65bc514e45380d5ae502ea93603b644a623df82c5b4d80e6b47138cf50a41ddd2b7decb2ef546597f9e45a26785313253a3f902ca0e313b30f5a95ece04203b594e8d6d262530d1dc61650432fae4d3b2ae333af5e374369d4fcb4b316f89b91688060daad5e447d9354a085af55c6314eb4bd463a003b34940bd96ea8745ab8a8ebc4dcb2c4101782d2f1c6655148838c680e1b4fd2f5e99d75470c106168a6a6e2d91fda44dc3d3396fcfccb28265514bc9c57151827869d0d0ea7c7bd2e5d42d49f244eb5ea7a674bf3e0b69fa7a677383d8bd9abc9dd20b0e9412452f3ad244236dcb31b255129965f89411043e105062d27cca4e9141e038749f43f898c51c66add4bcce9faf7722f6053a03a5d2692d722941328b53d67d860fcfd570410e89b9d6d56e672ae9fb3f823aa4105a74165ceb51d67cce97a7ebde50d6eaf51712fbd03e3ad6812aee567c65add29c8feab))
(br 161
(pk 6 14 0x8d90bbe4f9175c4b3cf2712768c1b657288e1ae3936841c45fc84b49e80a15ac9d624ce97ae374b3c33be1b8f)
(br 112
(pk 6 22 0x57b5e7a4b6552d38eeeb69b2aefaa2c3e4e67b71b0c9f2bedccfe820b6bf474533d8e5595e3ae5)
(br 210
(pk 7 36 0x229ef059ac01924b2e88069a8a731245137252a8426bf7f8b29baa23c065a57fdf492f7d43f9949d05e7c7150bef38dca493ded964da143f8e9362b675bb77e83e5b2a8d75245253f1c4c499ec9816ea98920c94d1ee86b0b7a800609a768829dd7565393ec13d43a8e05e49b36a06bbfcef7a2e1a9ad527aa8d26e7478134e814e91c43e2b93d43a5f52eefe92cd2222aae1b)
(pk 9 33 0x1173c7727bf3582da139cedcf24893efa1552e2bde3d5e2d73a4533c368f5551ac8a074d98ba6dc5bf47518d108f2e2a2cd7025f88421136183892b497fe26b67f3c814545a3fdee72de4aa47c00d273d171068145a8a29c9daf22876cc1c60e823b25273a8e9b1a81358347c14c0531322e6b0f6fc438bacc1d48b16a09ee7b51a350a64ed99172ad89168bf2724944e83240fc95967bcb910e2f9e7bdad52490b7a9d7ea95bfbd5a8a638d2eea84c5ca14b7bf5151bb5520da63fa7124a6105f267133a0f926fd8e34e84211f75c8f2410e97e71b94a09efa03c08423ccd838b8a77954c754a8dda51bfeb64d87f3e28dfa8d52d7ef9a767dda8b479efad4980ed7454707c848bce568c7238cb45b3fef71d2ee701d2602d49d678890f94459654ca73580ee5106412a8f265eb668da67d14eb66588b2662017ce944d7df289ac94d1c971df47939e0cb4751a36a4f8d11d571ac9b35e7b0cad136df8fa157f35a39027bd35c700a6c0733b0d0aad0873c719de1d54a17f4ab5fc927c3624b5451714555c4eb56791402bf93ed701d26374dd)))))))
(br 159
(pk 8 22 0x1441a0e9c77ed490a9e814c0485af1e4de0597e8e2b1c9bcfd9eaccc4764837bf741b6f88f74759f57b044e2db8e326b76b4a173c27ff2e80e8b2116cc4ef6789835ae433bddf42aab5253fc8d396fe18b484aa671e50bb22e49a549354101c3a923113b515eac17261a82039eab88addf0eeac02ba937a157d6d2a9206839acef3dc5b15c4e11485b25f96cbf6add15b0c850d272ee7c5fa2bbcbf553e8353e07a5e32d597e4e67a16b90ebc2716dbe801aa4811364eb31dd5f3d5f8deef60beb0a7d4fed737dbd06bac5d9f8bf40bd62da95e4d51341c574581c212f465c2868f20d979aa3792f2089eb44765bac11c67bc90bf437582a2759be8b6ab05)
(br 85
(pk 6 29 0x5d1df76868ec927a144f7a2b9ef420df38b69731d16a29d62dc91723b95f6050b7fe83845ab35)
(br 163
(pk 8 30 0xd5050fbe52434abdd22e553118e98c81340e995844f783697d194971cf707bfcaafd15fdcee7dd3ad14e019149122e55b9c71be46bd30b69d216cadf24502ff7cbf5bc6fc1690143ece3580eaa8f014cbd62ac444bb15b958e86407f4db82f7b65fa09bab838808228ee9ae89b2105a7474020f4bcc73deccaa2ad9cf7cfcbba4014f47de8a09562d90a7eff5b8079432439f0ad346231554e2b67a80becc65a5ef14098e2bb3e32fb7280e4d339247adbc1632d0715b4c3ef94377562aef7bd6e75ea0422a3608adabaf)
(br 111
(pk 8 28 0x174133de34fd4f1171f276edf9cf665dd906ea706a2b50743472972f6b5da83a5393c165f8aea3171a04aa8b01138a8ccb6e1477921bf00cdb0cbdbba6354e37e6561956452fd1c3a4882d74012077a60cd97fce60b1226d989f164267ef8bd1a1e0d6995705bde451941ddf21ff0045db304c431a67c3a320980c343d19675fe8ad1d5dd31ef812680b571e8cb355a5e40b1255cbd4882cbd0f21cf0057aba977fee4bd09a35a66b4fdc7098c80ebd33aff4681d582068f4c7689ef61bfc64727aa6db97383d6e972ac024e1ff6ecfb57ea14a34f2ad7f217caf4d60b6e44dc4e979661e5b)
(pk 9 34 0x1d1aa5dc5f7b7b8ee559a0e354f15a6f26b176a0f451ab1222fc9aa269255add7a010d09f6f0509c48a55898f95e5608a26138d6f22e83b65fa4d008ac3ef978bbf3609cde11435d1ad0fb3ee559a3b49ea396a011bd3c51adfb5b9957a5b7c80f42131b740eb3e85fe4aef9143d01ceb00c269fb075656b48ee10ddd5b5c94077151f8656bb49f49359de012acc80ac693ae8b655a051f7afb2f6cc9a4f804ce6bb91ae980d22a2c152f6ac4db972b3e9255801939ea8560be5a74d816bd86f11c6b727ca3749a0127820dd6a973387da79e0280d23fe8856cbf7dd2cc3d35e99a73580e1a3a656a56e0a7e55be4ce3346206f5449f5d1c6650fabd6ea30fda3098d5c6f452b47cca5f43a0b1e41b4f53dddb4536e5008cb3ed9216a2b07be79c191aaa16c2fc146aa5ced92291741d66977ea4934ab009a93b0df2a30f8e3788ada65511))))))
(br 112
(br 125
(br 107
(pk 8 34 0x1bb683697d3dd0a3c82df559b94261131c575fd7745995e631fd5bb8e33c6d5aed0d5506435543c9f578653945bd6e50f5fad2ed00ee894ce3046d8b94411961315d6d03fcc05e4fa5ebfa2c66ba5b0b64e08ae974b61b9b12fbacfb65eb41cca4760ddc774e9d6ef9de4ad2ff2a89c64bbb39ac3d3916d1d72abc0eb3eb9ac16ba365b889fa1bbd0d77ba9cffed036de2c1ad2b327db297338cdfa7b844ca77a0e8b1cadf4e5eaee644b61e8449197ccb61d5981d6555099246b0c05e62b6b3c623d3cd3e6793)
(br 111
(pk 8 36 0x2125e3bd72229e6bfd9e1b365b38b4efa1365f0fe3a32c4d9ea9b836eb0c4a6b5462471e183d1ab7773248b3ae4eb1e54dd3d7e9b2e4b8e0ec3fb0c1f5226a5e455dd29c6591fc5adc8e35d34124e08c53554102b20a6a153c92ab83666a1cf841131341e54504cd1965064c989edac8907b7c9bf7827c5d913bc220393cca851e48663a2d7f519479e4f6f56fbde67a3bfcba1e0dc9ce9469799577321865c6c1124ab9c9342e367505b29e9fa9e682339419780fa823b3606d419333446dac899fef32e104cca2db3309a9c546f814c6c942687f5fc748fe59b0e442a84cf15b7cb7ccb28dda02f41c56efa6d2f45a141d45c1e25079aeeedc82dd633cd5078aeea8d83b4697a1704356da2b8609484ac745c704a83d8d6c1d0a6aa9cb6899416e5faba0b1a27d3)
(br 119
(pk 8 30 0x5dc36af7bc773aa2d0a1b42cf8b94b9de8569cf71dcea8b5fddb9ed7278542b74697713335240e3171b3266976ee2a8a972a960878570c8f5fca90072403899220a654e7def3049169afcd19271161e92d4ebfaf464b62a8aa36860d986cfa126b72320f16da9ccf97f1a653bc0706c95680bd82337b360ef671b06c4c9a0dd7ab4347701cea9e8b6eaa7586bdff20e97bb45b2641c921a61dedd06a6d4f4aafd7d55a1f71c869b6ba29df320f7f9267476c93564c55bb839ba9e3a80eb707bb73cbbcb98ba7a01ce41b52663bf46c2a8d0b68493264f190dbff64bd1cb4bb41b9a5d1e924b41e5ea799a0721bfcb75d1b2a93d68266addb22d2713c27921ea6dff1607ce65c972d8d064c9fb8db4029e1669369dbdba6681c65feafa3)
(pk 9 34 0x10884693ef78755ad7478b49a5b4f7a171c365db484cf1d0591def2535c90f842d969a8fba276dd824f82d941c8d836ca8f3dde62d27d47844ddd19f47dd5be20bfc9a86ccad51b3974cf5e93bb9da055a725f78df437524c8856c6b3d4dceb1d06a0c9bc142884b6251b077eea147608ae771a29929aa55128da16cc1e49039845b1306c60beeb973e9eb05673a49156730f5c87f0aa13bcaa039415ba145ce7e18683d912cdefa0b1b2d944d31497dbe6a95733f3e11e49aa32c9a4520927b4a9d722c4d1e32235ae0f4e9c72509d4b482716cf7bc50591422a26a74433d9221268ae67e3c2984d7528db67749c755ea1524a6e789ba9db9229aae13b293a5c6b7c2ac73538593b1eefaee59dfc2667e10ea7c54a3e1fd842a6a9349782e387fea99db905a7588da5689a14cc50a94d41339cb475c64e9376530df6a74eb72c3653338f85e71a687c74e53729a9d172979576bcf6e97ad74884f825b94101f08171e15614fc9341b696e22d9f25df0fa7a5515dc7338d96076b86c556e4fb3e8fba656159f9857079de851ea4533d1c5b86bfbb436f377e4c3b8cbb3d6530ea8dd5927596ece4d86ca8ceba56c278f31d7f165c98b6f3afcd))))
(br 105
(pk 9 29 0x6f67e15e87a32c721ccbdb927cbd1a1f16a76e8c845fe0d32909efaaf6093e9d0b62655b08b42c422da5e48a757125c44aad235715c8e1abadc953086ce302cac2af7aeafecc511bc32887a2c05a12755ab33791c1e2782c4a6ad3783d0dd3ac758d856fcc35f86ccb04bb86ee599b92b4939f7e2ba7438ff436eb0586bd7686c651611158b74608af5771566aa141f821328232c48cbc6273d669d122334432950db5c365b2922a6e9e9d62b82c17e13780f55db4c38381b75a756694ec109ada8541cb44108297a75845c655dd1772ee261b1e577086adcde208b722a23d1b6191c47ad3f4e4849141d6e61ed4bc925bcf1dcf7dfd527ec58378b97a8a5b4c83c491b1941d2f5b95856168db0954415fa5eba5da307ddc22e3d679945a1b41d741e97a2d45771a61312bb888d9636552ce2d978224e085b1592a14d5ad0aeee5bffa079e5d6553df41e922410b68b9ff662b46f0986e8221b16de3ac40cde898a93eb692f5ec3598e45b678b50727)
(br 85
(pk 8 30 0x2e82bb10a971872eb150d5fc2655c4126bf5899adf31d6655b483c63755e3631930cfde472da319b01c8a0b27cd68f2ffef7fde9267bd89386236674bc549f57aeaa9448baddceb69256eaf1b1396c51ff8693fcc2bdca3b8e466851eed229278e19f7c458516c21276b5bfbc51f7ea720d8fe2bb5c36f5b9f3418e548a552fa3bafe6751b4ada45d2f13d12b46888ab151853b25160f92f099ca160accc1b690cb69e43aedc54ae0de683cc167c03d727582b68ee55e7a6683d3455bdf740b6703c82c44f49bcf8683c26c460db953d6ce4310aaadf43fa5399f4f1040a7753a55c9a66058aa7c6326f302d6e5b70e3ccd619548e9326ae95779a3ccf5f77)
(br 102
(pk 0 0 0x0)
(br 60
(pk 8 30 0xc236431e4414583c3405ebac10f4c4154cddd8227a5491d671a7a2da6cca429e65b310b0b7ca155bd9d76dc12e6436e26ee9e83d887a48baa4f99c4108ab57a2da10b79a37d99671e2cc2d85ef2a87d7f6ba2c8b96c75c29ff36920a64751b3d7479f3213b73434c5834445dd4b939842b06a1555257aff3dc1bdabf194b6c20d1b3b57e67a21eb78e366a6d21479889e4c1a62ed5151af57ecd13ee428ce8e31043662e515fbd773ff0a68ab84e26a241b054675b959f33)
(pk 9 47 0xaee8cfe11d3dd5a6527d86cd59a3cce332ae2093454a2b8b893dcea44a7acf8eed38f2e3b650ab3422db943a336161827bb24c75ff345623c78d6929f4590ddf4b9a6ddfe1e9446c1b320d8799a4d5f87aad4a72790dca0f7f8ac6836de33c9d9b7a6138e568c00d1e3283a7ac359db99c36ad268addfde1993d9a55c365d7fe133e9f3dc64c38f41cde67ededa5d930712d62b6c2e38367a47270ce3cc75fc6b2da2ccd67b1fcc73977c86ff1907b0c3d4baee1bf799b6e9351d799a3fefdcec367a4f08e41e7be8ccf7bc6cbfba33889753ccd4f9ef66dbaee1ae5126dcac321a8b5135585da3299c650e882cf5554a6c0728a54b90a4a1d3552ecfbf3125fe130db92f7724e2c37fc6ab3c07f1b6e6480ea7e4c49ddf8976b72ea8b774bba785b42aefef6f18ec2cf4bc8edcae94dcca4da5863c93ef78c20ff9a5dbb9509f598c9ee4a75a741e6245b616786dbef41fe652694eaa105fb752ed25de485bf7b7935851ecdaff3))))))
(br 161
(pk 0 0 0x0)
(br 97
(br 119
(br 151
(pk 8 26 0x7adda8b73acd46d2270d927ac4551891cfbf1e516e398717692493b9c5ae24456945b17ed3be3427d70e30d03b52ef5c60d553de160fcfc1f252abbebf98e4fdc41f754222f45d510e945b8933fb45a22bbebf8e5a4ea34cf168d86b9e4fafe9e8abd5d7122771aa2a070cf5ed95e5c4ae89d9f7549f16a49570215a305204aa1e1519e05e0abaa8c05e3416856b81f01a12e9be15e3c906599e9f9294ed27dde6a92f616080bc55540d9eb5c375e151083f240600fb51667dfc93aeaf1de5c63ba04ea03b38aa01f3ca9c7adc74586a1068fa7a3b9d502c24f75c1fdf01442573e71d02c22a2667abc4a61f0993439ba4e0eacceae284e7fab)
(br 101
(pk 0 0 0x0)
(br 155
(pk 8 23 0xb529fe49625c4bfc9d58c8369b1f0b5d4d5817a63441a542168839b3b83ef50432463fe9e869cb8e418c53d1ed4426b749b7b8d537ae494307854c4f53dd7f6ba3cc7219bc16bacf07df9362a721b5b442ab0a8e9149ef5a7b2477cfdc55481b5d3dd0e12fd2a2c8621323b80ffae210f051a75c9432264ae751e5c73d5ae67e177894ee0f90dc4d78b15e5b1e4bee8365d7e6aaa71c26dfae95244c74bd1ebfa7ed345b562da3)
(pk 9 30 0x83b1093df4d875b3f4cdffec46598ea20874cc1c8950b4f49a69d1837d3f25624f47f0a3cbf768ae4361514931c4dc9ac881c43a4ed69b4b3c6554d3ae6990c0903ef1b229b3e6799ec4bfdc70f589148b83d0a637d66d76a739c7152bdd074cb15c59f6c83690dcefd4fdc734a110eb88b7e32c2da26393546ba6a49f7a2d1e344bff9db02ce036e8c73c3697d19373f24a15b4ab10b3b4caa9e314090afc3c67955d07c15f79be9ae16ba16fc8a68a67d11eeaa2a9c5bf4a3b9d42def884cea969deb4fdaeef9226f67a8bb4941f5521a179c76a8c737eef9d5459e4a55bf9760407458aa07caa363dda41656fda66f45b3cd4c8cfbbc9486e2aa40777d7546a33635c5509a8ad16340b3dd36b48e45762e8571691c829922a37e83acc77f7c7701c864a8b27a04efb79d40b454299e35eb00eaa219bff108782867a5d083fae9f8ef324f7d443da47f1c1de3e92bc98e853d35477c7ffa05463618b8ca7e20bd796931d9e7ab5c950b4c269e8d9c9743c423586752180ebf8966c4925ffcaafa92e03427501c775fc1e8b2bab))))
(br 175
(br 151
(pk 9 31 0x8b89271ee90e795495df5fa6cd6ed6a1ac9c7133abf741017aee9b470f80b2f078ee34f87a164e89c54c509d0722ebba8c4a697a749f8a72eb289249cf6ac5c84544e97b102c9fbf88b2f3aed25e6c05e83bbebf6ac8afe32c9c4c73de890076d31226939aa6561adf0f49f0b8f13a5c6239251ea335a6ce30f4575adb8eaf256a0109e5e5d554fc972a6527d7ff3094c1c69a1d0b0f53f04a6d4a98871c1c83c53bbe94f44ba211a81f3ccf0527d1ebf8989a350b15cb95d051ada5e9f8ab4bbe32c4e5a1386a16033109914449b768d53456cc741c3502f27d07019240e00d54659cb1eaf0adb42acf9799e4e33d367e22e6aca31400d913280bca368039fb3e0b26e7a9a7bd1e47cf59167d3f151d1349c0bb6a0e1e91e67c94280f2f1ef75b5dc16b6a699632906e50f4eb72f35577154ffcee85d925dd0a3cee3017bbf364f91eca0f174ee94e2aa82aa6dd478f9260ec126c0e7ac538719173d5df67afe1ea7e02f41d5eb7d822a27ab)
(pk 9 28 0x2793b9e09df99f278affad4941d6f32805c72fe7e0088a56365f9bc9b436652ff789df79ef4d2acca162d1c53126b8e65eb1690aaa3c634443cab6944637e4e2116b3c3c088d826d362052a28c26272781484e371de601b953f15c31a8d64dd06caa639942675836655ebfa2d1e4d618a83d47ab073242acf49524ea05ba3e59627a4fdd6534dd605e08ea6ae6e7e2b4249f3169267402212ab5219ac2a87c4dbf894cbe8065675887053f3dd2fbf0aad5a16f12f1f0aeae2c979377f460deaaf34ad24727b5c32aa8073f45816d53d494b993559e638e5a68a665d5138b789ad0426bfae20f31226969ad74420b1ab3c3a9a45008d4e32a8ca385a15e465e12ed5d56798e2011a994d4f09e994d67a2e37a74446a85a9aab1ad7f4616b4c2655882a98bdfb8ed5abbac327c36c15b4645b1f77))
(br 105
(pk 8 33 0x678db5c632e38c746587588de7b174587c1b2b1c632dd60daac4fcab768058899eb0b27c5a4df981683275ee1960be51bc3236470f156da304ca9b844a8c595a43171099310b1b197442deac1508b4befa36558e6cc5f959415b5ca4520d67460adf83e31cfa307445a83608d1c30decf69bf79a2d862a9d5198dd188620109b7b9471908d8df0a1f33d12c5c6f6391c5af332ae937ab69194c444bb6d276cc32aa8b51b0cab6a8369787c1bcf1c8cb4ea2d0202f079ad46c31506e8d7837a7e36c5795fb5d0732acc421fba7f8584f66d0c58843ccf214b829cc2f2243ebca0ec7f15b31d360b20d7e1d58b5d7ebe83ccabc62bf0faa9ae41aeb5188ab574777)
(br 85
(pk 6 32 0x262ad362adace53c86bfa4a29cce1580d4777308530e5a83c8e856bbb59a0db5dda0f22b8f363e2581629d7ea0ed2116ac8bb0c4ea2b3)
(br 91
(br 155
(pk 8 22 0x22d1ece2924a3a9f93e33f375630eaeda5b4959f03fb659944fc6c7c0223c86d7cfa4946576a1b2daa66bdf4c513d920a6acaa4371c835f8cb51814ab564f05329559e32d7915baa4f84cc2d51e9d690e454d4cd479967a9d2fa7aa3896fd08bf4292ab12e392a97d42d7352cb06e74f51ae9165b59883945bf13d9e6b6bd1a691e0f90eac3ccd4fc360f31d7f3559ed599b24552b71dca6ff3)
(pk 9 34 0x2fd0ae3a7e6a90fe99e6a273521f78066554887170e58900becefc10a8ddaefaa7f52ec5dacd9efc8ab8c9d9f9de353cb0caa24b561e38928b0a8b1281c356759f0524f3b5f34a34f3346cd6769026531212db78c43c2a46c8d6c8e556783dfba54661408adb8a0f9b19e074df6807cf91fc7248978fef0940f8b81b92891162c0549d7cd3781dcd458549caa852783d090cd7ab0972496d849a02f7d0b9ea973b1fc05d747914cfe3bb44a0567de63bb0caad74fd528f0384e1e154f86c49c210e792b94169fbb4369a63a2d1e498506c8fef24c0986a485e38875c1e67d1fe60db3c8a2a0bab0165e77c554e4e63fbc67c174a5ef304e7e4de12051552ed5fd1f7f9a10da8d4868502fbd3f59b8e97b0d1f4616d3c7c3de85699b35afe5f4ea63a747247122b8e9793e1f63f88b4942fbe04379ae7158d502053a8e49cf537826a15e61f9b26c6c42e3c963f914941bf7836aa7e92f173413a18b35eac1b2577c56c8935a5ebf98b491d16e72137f68de9e6ad0ccda3d9))
(pk 9 36 0x9e4aeac7f5c585e47153afc9f00cc773ddd365f48b8b6f30d89d1b6ac8e551ad1fea7e4fd946b6633bdc6adbc3c2b8289c5407da9473c72b8b4df8d46535ace5cd6d514c7bdaa2e8345bb43d4799e9a2aa7b34bb0cc49ad297a3d892fc0bc4b82d484ac5d9ee25a7428b76b0d468ffd33e0e35f98af6ac35c53f47f1f347bc55a98a0ec359e110f39520733dc761ce8c3f7993343c5605bbf6ad2271902ff8a979df888391f0d68cab08d14fd66c34d8141e9e07b3dbc69cd31d86ed71def7ac9e2d80b84229d312a8d825629b6198e720f0d89a9720c1e1b27f349bbf95f3f79a5e8fbb8cf5dc7d02ef8449e6b197fa8c5b079bc2b8deac71c84a33f0d957358679b79cf3a5dd822b4287a0119769bdce1b625993ec8c24f07845e6659d22dbc1b9facc2fcbea6a3dc708abc833937a6c47ed6a352a510dab8cde47694dc09efcf0b6516b4631c31a945bd9e8b0f4cac35dc143defc9dab0b669b332b0dce113bcaad59840e15dabe389d1e59ddd16512ce043c6abb80e1b67b1cd4513))))))
(br 105
(br 137
(pk 6 28 0x31742ad2a45788e316afe45da5c72a84d5ec341c9e1d609da4f2149c216eccfd558d892369ba308b87be0a66a85)
(pk 9 30 0x974221c2d979b05524502bde0f8544b90a3b9e4f55fef60e7125dee0ea1649e6151dc27be0e1555d190df92f57a75e25989a7e559283786539dabf48804c3d5e55c6c8cf53a839569fd1a5f7e3c92a6c85853c3819a80f466132d2f246fffcc22a1478485ed59e78c39e8135af2a962e0a647bf2cd224a5f86ddf42cd8e8b39382456e589f66577d662d2ac8a7babcaff7858ef17e573c0735aa49516ed4d91491579087c3c5f90b0d07352afedfe165cbd46839568535ce20f0eabc8a5fa751d8234131e7f60b4fdff7e1d4283c347ba127d3683b5cc81d2a7bbaa838c98bf6bad83d7fa40ea7f7e4f43f9e0f250d54994b2c166635274173d3eeccfbc5c0a60b4560ab8c32cf72a05cfc3a196640baf0cb15333ec895c55ec122a8c2a6694e6289d017d6a44c88d6bc3a627092f0ca161d6159a38cb3aaacfb0cf6acd465c70c1cbf6123ae985eefcd8271c5c414b90df8cb0fbbead42e935d658d37e1e25e1dfb61518d98bacc8a83b12d82ac297bcc030592faf30995f87e5dfad95c53aa978815febfbbed294e48baa2d22eb307b0c1dc2bffb16582cccfb02b5d824575466ca364f1964755))
(br 119
(br 120
(pk 9 26 0x2fccd5fc981e935f96cbfa309ef25fa4dbcb6322d4ebbe6773b4887fc0727acd9e1a0fad28c9355f085b3aade932cb33dbe212e90e780b5d2d9756ff6b79282530da43e221d90bf325b1221ed2e73df4c7123feb30d67d6b08e99e67b7aa99e16dbca3669a91726e37e1758ed5d6f2a9658d8ce24cb676e6b3dd51d02c8213cb6d401f368c03aa95713c1c49c1d75ce9b2506aa87c932d98e8120f85ef0b68676b4a76fc77cb7fe320f2fdb92cb0f59a134e88265a3334d3c1c3f661560ea366afc6ced0783b261f51afc838d93fd6ebc9edfd1b34160180ec124483b39749d4dc1b2d04c365560acb02d0701cc5138c3f9069d3ad666f2ae4bd3e506da0793dae6aad4d8ba26bc93e2d4fe8cf769610b70719a279e51d7946b2c64a3ff2daa31b0c7127145383d2f754beafe3bb5ddf2d93e75b3c34aabade659850a0177ede45c343e211b49b3d85463a49afcab86b3db91079b5e78b505bf10fa8c3dbaab)
(pk 8 29 0x17e0cb014e068d364f96d9e5fee4bf326712a40b389da40a63d503264da93abaa3229699e1e16aae10b577dd04894bcca1d5fdce4a0f4fcc75f8b46926aa51907920395526d4e4a6777dae5d1a0ded1390e7885228f6a2d5fc1e350dd251aaed95e73416c03bfcd73121e93426bb7ee3d1907196dce924c999daa7e66d9e10b60b4b7ef0b1741ed1965a0ee72dab5b96793e9797e34baab194fc1627056d199495adfbbe42bfb48cbfd9e279d0799caa9e51a3def1b12e776f))
(br 91
(br 120
(pk 8 25 0x4987d7e6b56e7b09c632cc25b27a5383eefd784ed788ae72085a3e9f9393b7ecf31ddf6452f0b026f32741c4ddef16cf545c76f99099b5e63895e3e97bde67644f5dc83f4649a8c74f333d7adb9a38caf5fcda970e97e6b27a0ecf5699bf7d09b9c70a87f071871a7be6f1644ea89e68b2c749ead20838d06aa6ca16127a8122b65ef2d3b64c1acf3d46587dda1d53b53b3c32c6bad917344d5a8393c9c21a3875d513b17169d434a3e68f97f070b48ad6165bcc8ac8ada9b0e84c867aab51f649b47d0ed193cb6d4cf0f0742d9e46c168b66391d86cf1f0b685ed1b2dc54f44e97d90768ccf0f7bfec165929dad7b3f34f53364c2d8d88aa0a7a2d5b4cf1d56d98ed856e41e0d4bfcc1a36d96f05b66a8c74346cb6ac31687aab)
(br 160
(pk 8 30 0xd6922d82d3a670ef987c3d77cd3662aa32790bed844194634428fb4915accdfd1af093c2da16a7a90d5a7ea5c7d3d71d0aeb9329fdf4718744715c6fb65b525ca857228f4bd3f0947db918a9b5c74fc54aba5feccd07feea40ffdbd442a39ac54ab8d1e7dba4852b7cdbccf28e15533a0b63e842e33522a7434867aa7ead27bf03570f5dae399aedaf40b5474e97d4bc85a33d49e4356bef6451f9879b267f687c5b64455846c6a0d9af4b64974509c6bccce64556ad5183df65a51b1)
(pk 9 29 0x791b0dcfddf8f20b139f66f1264efb0eab50b9ee70abb1747a2d264e6685946d56874bffb4733c8ebf1f2e29335afc8e54c7157a31414f0de6b16cbd8bb4a753f26a8cabb8e83abdd5478d8df33cd0b6626ec213735d7e6bcd06a13d4ed929b1c69d353905e66f38357d31c868efb3f41b9a4a1ea0e7e93b9efcf511cd976c935a2858eb68e1d714f22fc20c5aed1a45152079a8e63a0ed3df335dab898e3cc6e924a177d7e32c3a6bcf0d6efb3c851cf532d73da359970a23ff604498a667a2c7973b1740e699f0701cd645a33f4ed4549e11d5c73853fd3590c8969d3c9251c1c8e05ec908adb1711dac27d2c24f971463ce4a39a5338d0283098172e40d855220d3db5c9d4860b46950691c8487fa0d1d2ff4966947c014d3e8efc5a63889c79252fa85ad0746b6cf6ab584ab0f5bda8934d8ae63b9d16a31a2ab3257687d9e4262168d87821fe85ff6b35ae0391c51c4dfb1d68c84d676ecc92fc7d82f6a2d0eaa398e83a5cd6d4ed5469f92cd8bf76c9d225979886c1e5b)))
(br 111
(pk 5 11 0x741e457bc5b22b3fdf3a270b73514e9359845b9)
(br 85
(pk 5 12 0x7bd17cd2aadf104c29e050d4991ed44c4eb3)
(br 84
(br 120
(pk 7 21 0x77c8a359ac8ed3f64bc9d0683df814e1e22f681f2720d2f9a1d41dd5256a0f7de78d6d5460398e47cd5b5b2978b69c42db1216ffcfb1e88aa3ad3b41da3c22299079fb4db4a04855ec3678d883214ba8c9be0651bab4b641e6255a8393e1ebbefb7f86c68078d8750a656786a2a6dbccd09d0b9c5b93)
(pk 9 30 0x853291c6536029df95a8e275e7f4893588389d47fd7d4ea5b12e6836d666e447d8d9511d893f5128bf78c7bf1383da71e516850717d4ce8f4d91ceafff79a7347c03efdbee20cb35f7ef459de625ce85d908efbf31a25fde9b23ae2ed01d861b312efadaad7d9bdff9e0a85b7bfefce8c450fbf41bfb110646c3ebf45a5cffaf1aa76759b480f1b4be7e19cf4282989c8ecd08aa83d2fc6b34548b03acc8a77c980f1e4072388f70b7fa85bff34dbb55ad967a8c225593ec30d4f2147e89a8e9516e3fbd2f1e483ae2fd9702986d3c1b1137a4f08812da10571ac297409c74bb59de0581cce7dff9ef1266b4de699d0a8eed6cb9df6ff422127734a97e6402f23e923c428e33dad1e3eb343fadf6cb9c8a9b5c71052e7780e9467aab787b8ade698941dda751effeb32fc8e8a32d937b9d265b03f4572ad0ae3b8bef47bf73985eef8f7dfb780eeb6750f9adb25b13e34aad2cfad00706dfa0e2a930b77c9f24585f6d2cf7e9bccf67b88447dfbc4ba05166b7f96c07190a61ad9a302dfe84e4d1f2116d2df686dfab4aacf08a7b5))
(pk 8 29 0x1557e67817b726b4e87d1ccf59632caf839e3a734478f0638bb49fcd477389ba5e20e5776a2c2b249a01c7cc06d723a4c9ab73c9fe19949c8b11f3fec2709f3cca4b5c8bb05dae3adf154f4c493994cf9792abc655709a6aed4767fbccf0f9aceaa3a3d8e09a1e9569b329172187da8a85a5e327993c5393a9fafd2f6195e4fd269b254bfccca8a727190e9560a20e8f15bcd73afe6b029574fc67be6926dcd0f038da858893a2481d7ef78152f4ff368cfb16d4d47abd8655d820518aeaa5f9a55ca7127e65502bde1d2187a9777d463ce4caff802d7e83a3cd6b89c6abe6f78d93c27238aa65d54f536656187a0f27bde55ada116f))))))))))))))
(br 102
(br 120
(br 86
(pk 7 27 0x97eef7b35249697198750619b19a774f39310a5d9a9305d6f8dd02432fb0523685f5ba0e6725a521219127799575a0b2241875829293409ae5ee379b5467afada9364502c2cfb6d82b7de262889e507483fb2daeb)
(br 206
(br 26
(pk 5 18 0x6a1d0db65f15def4a75b3f5e293bce566eb9a08ca652a08521206fca779285c856e97)
(pk 9 30 0x1caa2f790e6d4b8628a0adab34999a886dd06f864f949d687308e89d916090ce281f6127c6ae3ea5dae1eaaa73ad861a3733bee52be788883766a1c86b697c3a5a714bd02e4d7e6b24f118bf709f4c5fc427d1b9d5c6ae75837811ddae6cb331f7e5430c51d25d7974fb97ef437699945a6761b35443a1278a7c28f100cde3221cd2fcd90d7749b5ddf4b9de06fda1070f7a11195dc43a890a8ad76daefe39a49a189e5f094bc906fa72bc86ef8e9772140a89bda7192fbbe7790d9c97b22185f873525bc47d2ea4998bf44ce106629395e841dd0dee32d82898a836bb3c7706db57cd2dad042921f0364615a717a66a4d5b6af25ae320dd0c932d862d14b83edaba1279cadebbec86282dd1431d3bf298935ddaef78c857095166949090d6d521d55b7d52e4f3bc2e0a4cc8316d9a0192d777aa7b71082e2909e1a07f7be82e09e516926bc4fe29279a14d489fa73bcaf0486ab45a429b49e875f02f4443a7b414badc3a8901b82648379307cb7ca4f365deff35cef492077e05fd539e34406f771cbde1a9e856e970ecfe71449bd1cb64d5f716c819b0d6dd78e52da183aa09442e72a58836f08976ee4297e608df11c82ebb96dad768af9a9727a5))
(br 166
(pk 9 30 0x1b30a3705c0ba4924354fb821205f5d0fecf90ac655eda69dbe0482eca6b824ae215273fbc41f616dadb15e1c852d097c9871d13d6d77d0d3870bd3702df886d741e6b73b0536a6eb577bd9a170fb0a92ffa2279b244a0db66d86d0a110ec91ab9ece277d1074ddae6315edcbd19b34ad473648ff711d9ccdef92c1b57ecf40d7856af9489bbbc6acb9f75dc5bd3862ebb86d9a334c5f781efbf3c6f0f24b386291da092c5c67f6a972357d5d2ed3807ff12b8d581304fa78d5b418f570ef890bc1b556d0d6c2bec9de5f25386b23ecd05e67253b191fc5fc3db5a70379fc9b92c07f6734678dcccd49620feebf62eff1eb77924bcc76e16e65836afdefa0bc576a857813bcd3db13fb545c9ae6bc3ea7a506ec6471f43e8ea056d3df50fece242f06d7bdf505d29aa91b52ed3b5cef5ab8d724f36da72b7c5122fc2e63f718bfd70dc7d1994a4f1b45abc2b6de22bb4eeb)
(br 96
(br 54
(pk 5 19 0x32b04a56fa8e0b4bee1a92870a14b38b4af1d2aedb671789ab948915da7)
(br 170
(pk 5 14 0x2f57eb334133eb307db46fbb9836e5d315aa2b3519b4e9751)
(br 202
(pk 6 24 0x6b9729f412936686b9b6948def71df770d853ae0dcd542f396df34cda5b91d0a9fd298c1be9d9f6d8b41b5dc123a37b4e1c07dab6d26e2feeaccd466c305912db328b43be225a297)
(br 50
(pk 6 14 0x3695b6cd3bec2938befa0daaed7a219f88acfbc388a7b77a19a4d7acf66aeed71b9120ded587e50a429e509)
(br 58
(pk 6 20 0x87328cc3d0dd9baac3b7128e85298cb5e2d2bcb6c3f88923755cc1765b3e57b390fee310d5e5210b9afb9debbecb4f940de56f1bd77698cb7e671687c3766bc443270906ecd2da1289)
(br 104
(pk 6 19 0x4b9bc34660b355b83724c661acd85453893854be782d6f7586157afca6d399d7ac30881775b9137af3df514c9f33b4ec13414b94137c3b3e2d)
(pk 9 37 0xbf5debd9a7573bda76b8dce58716a89b8cc6682b771452f71bbe7571f6bc1dca50cecb695ad863fdf646c98aef1bf046f8a314d8c4378b41197ae5ae18ad9645df516c2859bc629c287aba1b5dcde937d4eaecfb5d9c5a71d48da60813ca682ce2fab4e632514556efdf71589d7ad3a1ce555c8fecfaddb75e96b915e3e8901f1b9499a4a5f9dda5b24296daed391272bbc4b022b947ae4e5ce27164c7d6db3f5e78b419fc7787485ed3a892805999145a83c5312a3fa4d777dda61eb4e1b6bb3e2b6dd7914eddd417e8662aeb4ad6cea3ec2befabbb38813a77886daedb43f91fdea9cd04ab98c945f8dd9a272ae6308af5a76ba1c8fe5efdca23619ddd26db5bd7a060cdf75bb5c3aa276598db60de15275ecfcda5f837428f9b8cd966323fb3e55d6b69b4954128a149b806e3b949cb82862d75c9b2e15a7251c52ffc41b50277b5c7d6530cf945b0a2fccdd4cdce2d3957037f141db2d391fd2844bf1b5dd26d36dd79caa09450a4dddc62145a682cf599aaee9b46ea24a2fd7ac71ab87dd72eb61a78859b2c5647f1686df7139573eecd0ea8c3b6ebc215bc9f6db0f948fe6829b494256e0130a757d96681fc85e6323b3df53719b2c8feb5b2ae9b4954110b5e55c9bc928cb847f2967)))))))
(br 89
(pk 7 24 0x429eed37fb9cc62b6796c3716afefb8443637de9c54f288e848a5aeba6b4967bcddae557a15666a1b833a0c670e87b5e49293ac8a60334ffc4f5d33a22b0defd6d7dc222ed1571c983a93bd24ddfc41b9293837b7)
(br 246
(pk 9 28 0x6395ecdd934c2b3c8fe63939b3ffdd77046b48732cb6e790b458da67b048342af7c41e428afa3e278e08d52b89795e850b31c933dfda7e292f7be8c1f15ed78170a87f3189e490a51af5b4c52b7389c57be9e242af64bcd7706c27538122d845771af37172532db2e3ee8d373c415d0aa93df64e0a5de633d15371aaf30916e53b220490a26e0f56bef7acfe5066fbde8b66abb8d6d39a43d683cb6b943b9e048b61bb2347a0836fb9a8cc370d5dd2215ed578c95dc6619d11aa1297728b6aba53eea3b635f94e5851ca395efbe3256ea2396bcbce56a9b8da74b98cf11cb26ad05aa4c6c5d77359225273952da77f99ca25baf67c3c6f44dd3fade498d4483c11298d6aeaf60ed90a7d9b4e528f9aeecf27f7143a07f51c14298dbc357cd4512336bdd6024c8a2bbf89aa1b369d5da73ce5ceb4f1b7e6bd4da7be9a094172a1451af6c93fc4af1b3ac4187a4cf127a179b27d22485c8b3ec167181)
(pk 9 23 0x50502af7141a51e2adaa39a5ec99ad030a5eff966bf54bffccf3bbb3cf31b925b547ea183b324eda22d825e7ef3cc93bd42f11c0fecdeb6f5c2904a4c9336a1df554a04ae72857369adef1f5821710bd773216c8141b1b9feecf0db3899cd05e232d30ce0dfbdebc5df56a6f64860dbdeff32976ee6a33dbcc90c2492372bccc04995b55f6e04d10fb2bccde6d386f44afdb67df9f636bd2d9f72bc6d6e332f46e5d1124ddcd9672dac1682515e91fca0b22e518b9c46dd15fc56335e96ccb04e6f6dc3adde26aa233248dc8628b4c56bd1c95f0f7eb76c96e04af0ddb6f37881fe1d026541cd466bb902bd1b8bd7161c3b824bf6df510bc5471171b59e715a09b73f82db684c9078f1074cebc94fe68160b22dba39a5f815eb5a41f7e19aaebfb3cb61a57deb222ed126e5f8dd821369df7ebfbde5b431beda1b77b5f248711634a106145efa33f16715bc93ac4e0de066d67de642f1256d72cdad53c4c9d5da70373165ca2174f)))))))
(br 121
(br 105
(br 103
(pk 6 22 0x12bcc1e4f6e4cbaab572f8046c8662657dd74a0b4afc65083f327df97eeb28d0ca092907d215330ddaa15861d)
(br 152
(pk 6 12 0xa8b46c4e7dda837e2c34f7145220dc5e527c8907994ccfbc28ed6a857a0da29bf07a152f8331106ff33f064db46d943)
(br 166
(pk 8 24 0x5fbee4d8d87c1bbd11dadb64a36437ca855f89cc4d4856b0de48c18cef4d4bdfb8cf9fefcd633ef8507922dc89cd56e1f05beedb0db3c543afd6369299e335eb6c65c7358eef59de756ca1cc4e51b1ccfe1a956ddfff8dcadc377f83c819d7ca19a52d5fdefd71c47256b875717eb3e4ddcb7c565c6f158b46f16aee3a2a150b0ae797e05c530ba5eda728cd74be624f99427fb8677e2d1886f6c60ff9af7a5f355fa1c944f8311c339e1bbfc44d6bf4941f770666d7a618d83c72faffdb65ddc88ed65ab89efcb7e5ce54a7292f8e44c31bf94d42dde56fb38a5e27078b4bb8c83c366b5f95983e223afbf4bd872568272fc85b169bdf7571ab4c4665d0b2ea7cee36531ab829a1c3d394ad2f18bacbbf36d4f)
(pk 9 27 0x1ef2ee6cb78ca81febd69b5e227311981df342853eb215d6dbc1194a92fcf2150c32c906fe58505d770dbc456cf244a45a2adb17a015fc66d2624a5d697214757c2d304a497809b9db0b73886a2b2eeca33678cbb6970cdb636527896af9761cca7f260d826aadd797c86e60b1c32146af8f9a78c1bf0ad0e361f2eed6ed3dc4e60ef460de82c66ad35c2982c34b99467fe0d86e7baf50ec1cf0b7d95aab6b6d7c6acd8d50fa19aa50caca7c51d0f536a6cc4b5c52ca6c4f3ad67994c2c4ef5b8e15b38dbbc46a9527c14ddda852ed0dab7940acc11d1b328e4f707bb528a49e660e8ae1cf112ecad4e4fa6d77292efb2d70d9411bd2894750e6abe1bd94865b8e89cf3b69ca024f9a82e14679e2361d00ccdb60113895bc2b434a537993ff1c1b2a6b86642a4da94d93efe6bf62eb6ab44e4da66632f21986568a49f02f9ed266db367ccca25626af93279cb89fde3259e07f14a5dd60cdaa2adb0a42ebe57))))
(br 155
(br 119
(pk 7 27 0x14ccb3d2e4d5fd5a25759126385324d91952e47f4526823154dca0bdc65f1377c957059aa4d5abada6f2259131d8957197e714eb1d736c88bf2e6f8b2f3d52214af94f02e1e05d36b5c9af19309b7e77a5cd5653150dbc5ae4267a7a4c1e5c52e3570eff885292f7226c64a5a5ae77ab4950c72e10530dada0167c3a4d4b9d6624f9aea7)
(pk 9 27 0xbf5485a67b682c868e9f75a9c62942977d13f825fc1cb6fdcb6bac4f1b8574dc5d43655be2ea79d6c192b3417ca29b8377fbf5099f2614af885285266daf7a5d6fb501b9553c95fb54b98bf48d6c37a92f852b2c9b7fa4cd65afb8a856176d0373f4a4166ab3eda26e2a3149160c3ab5732bad341acb6da967e86e0deb5cab41be089a643a7e83d0894df71ac99945b7f41669359deffd92290d262537dccad4e758c9480cc39111c29432107a4f6c35fd39415a3dd64582db009a9489e1e14cbd9c4035375beff1370a4d4ff4205d7c3ac9ed4e52e06bfb5c964a6bce3ac83106036f8dc3ade537355848905dca7e94b388ba3631c1dbb7ed20df3c9b37990789ad6ff6bb8f6d2e8dffb27e63f7ee12fbf927831cbde5b4b8daf84928930e696d3232db877cce3e44f36712a599c58b049a269d61d422398ee46b798d647923acfe4bd6d238ae932bfc928626879e7265a617ac964f2fe949a60cca4c4a84c3b9112c76c26a149ddf9))
(br 112
(pk 7 25 0xfd4498349e1b68a86c7f857c1e15fc9f9fcdb4b7bcb6f2b35749be6b5722e3ff950ce5f5929d4dd6f90675b95824d499589295cb910ca7f742e16193e62cd1f4a44b5ebee0f2398734b485036bf83d47f749f98cb3452624360f1c0d96b3509fe4e33)
(br 90
(pk 7 21 0x30b0456d5395fa52190bb6ceda6e1d6965cb5738f3fb6f49b68967106cbdff078032fe178324cd8c8d6969337b375c5c6fba0ebf25a6cd66f24c9b299277546cd6a7ff1cfd63b6893831d0c29506c171dda630dae83fde06fef4986dfe85a25e95)
(br 58
(pk 5 19 0x4fc198817ff7a9769619941b431398c4b1b8b66b07a4def7dd9a67)
(br 88
(pk 6 21 0x3798d9a4b513149b9ceb19616791240c36edf56b3e0f31b5cef25f16f4171c5bd14b0bb43d645fedc937c4c30a1bae8cd6d)
(br 95
(pk 9 28 0x11d3c60cc50852be27c08c3832151a6d923410189fcffe2e3358ac728c7c5da0f52a29d0700cef6917d0f067f8b666653267dd06e7946f99a7a4928e54fc1914c0bbc457a354ada424a5d78e0c5f85fd08496da8115dae93a6fcc1a5a5c4f2dd7ea31376c82e853ff04be6620da3696fa429c182c576f80b8505e4c177c45caa5c5226fd462d5ba7a6cd6812ec949a5c43b7ccbf73ee149ff8319408b64ab70b6ff3ea79de4a6b7ea1536e749423e653fc4f2d91ad96f6d20f3cd6b7d4602f1b8fd259243742da586a9d0b2586bf75b7de4c41cebcf33b9c0324dd25afccca6e5421c1aea6dfaa3307f749b6cbe2bca1d714df7251996f7e9b35a4c574a69fe4f38a9a85149476ea6f44ba428a42be51b82df76f3184ddc54d9273cfd6f114c0bd1f28a5b784e575837c3ec34f60adc4fa367bfdb66b31a4a249625c182cc4395bc5384022a857882cc4c1bad0c453bf35a6d46014290d6e0b6dd11bfefef03ed723b069a0e29b5469b568ac8a9fdb26371c63c5498274b7e26d105b256c9991db69b359d697f79c545349b3d44c70a0bcd)
(pk 8 24 0x4e0a70cbc521b97b7e1b4b99dbc43011516adc4e855b7fcc185c3085a65bdff0dd889c8372b4b3534bd4b1366b6789e862a93b6d2272503de56793e016082e3ebd6ce2e38a90bc4ebbd66a17de2041b426f258ca0c20c62804eb5b582bf15def2b72932697cc353731568fabf2fa7f6e484de015b7fd0b0e3c49a26e41a7adf69439282e884db683cce4b219adf7138e45b2da3774c181721f16e5f725aea1544c4dec633))))))))
(br 119
(br 105
(pk 8 27 0x18a5b6535be2a426a86df856ee616b805db7e682a6e4a2a41d060f6790a498aad0d5dc4ab7b7c2ad50b02fca1468d94ca35c6ce252c2b30096f8227c9150afca14bb5a43d772dd4135f649c4957c2fcb6c16559807e206d0a58a055a838031ae9e3e0bb53ab5097f2413d91ab6672e1804a080b72dbd7b0bc46c2a5167af9886843b709afd5ef5a8d8677d32b09aa36bb9bc744ebd)
(pk 9 30 0x1ab87c0d0daf98b5d259120d3c8a7b2cdb705da9d26fb0531c706e8709a9c2e9b5b486933ad6fbec37e4de5ba7c022f96aed94996ae372dd066556a117c2ea6f865b8841b5f6bab4374f00a4daa27f298dcb3cc487241ba786c1e1a0b80b8f8df372befd653bf4d8864ee97587c4a32df20c67197c5743566522b444fb72df94cf6ce696ecd2446186dba1bb8f1a3328df354e2b0535b9b2e719312f84d2e2da4dfe5761e11065100d7e75beeb713edf29335081ba7db4514f0cb16d0b0526812f98e7f2dc1fc67d3e6d28cb9e2e52de05a9c35870a13a44b751c2a08c42be34dc4220648b3ff49cf1080da5ef24e689e34cd4b08736dccd7faeddc6e219b2ee7ea7df89e1709bb224184d75f733ade88c2890ddc52a9ad46716095744b8aca65f0d5375aba7f5b4866a8e806e5324860160936ee6f5bee76b8cbb435e3cbb29b5f86bc9cd49c29264e5dedc0dd773283dda817bd070db3afdf3fe610b5e8cecf28f896c49f5a066d1bd7ebc9fc637fbb45bcf71cca3ade7d7b9ca2e8227134b77e0dd753c759b13ccbee278d086fd24c5e24f5697eee6ca1a5))
(br 123
(br 107
(pk 2 2 0x6abebd)
(br 90
(pk 6 26 0x27c97cfe83224c18997f0badae386d9a55ae0f3b7de1a934293c418fd92cd75c82983d9c5666836d7bda529c2777e49372a825fb3d9b44cd4d60a05e227)
(pk 9 30 0x1e36f4ef4270a64949a0c2f57e1ca093546e767a4e1469c3aeb2b347aa708fe949c27ca666ee42762baf169c3b8e426afbc54bab33120eda754446ae164577006d32ee5f152ee428940b06cd13709b7ce4342b489cad66e55d5b55f6e2bdefbd2f64c174290c5422dc98c85e2c8b0ae93d775b49b84f5ebf52912437bd5e34ee86dfebb8c54b9d65b86af4896189b93e0fb7d088722256ab642a92c44f2fc362bbaff1cbdaff67ff54dc54f75baeedce10d6c5cc41ed7bb86e69ca4fdb3de09b15d27b22cf5fadabd4d2f58594c862d51934c39b0a7fc9fc81bf91349e1b71483214288805e2d25f57a4d0ecda238b7710bf5c573bb4636ae0115a49dac2fd448be8641a7b298dba3e23097c8321a4eeec1968c6da512fb9d26a385693077ae5177729ad27f29fc35a5c55b4bec1af5e2baa39aaf290eb4bd7721a049e958361499412680b4a5a857bc653b7c9c5f6a85be2c8988a7ec6208a689d666334142f54ee3989568b4d6bb92c4c54caa30597c13baf121a4d6d69b948357b5)))
(br 74
(pk 8 30 0x5b04daa15b5ca529b8e373077a02f2ee5a1a24ddc2efecc879790ec7017935b936d2c57cd5b5826d8d097774f60cbd322b02f0a4c2d49af487f63352d835f96c56e1b8eb3428ae4d7686afd26875efffc9835df2985a54f95b8bf16c01e6fc8175e4fc275a14c1c994140b056642abeda7ca4d8402db40b04a0abd9d94c9f35f305dd9a85c76186a582214c16f30f4b5b92825de5e21b315d82935fb06cf155bdd04710a507bab746fb53b7275bb58615bdf918654ae7c96c650eca68135d318687c46abe6f)
(br 111
(br 170
(br 40
(pk 7 18 0xb7c4016da8a187aee489ac862da8db95fd7a857f8ca5f6d0b6a6853b7835d37acc0b76d4d51cf7bd915f8046e2150a8ad5d3faddeff9086bf94bde628678dd834bd84ab9ab6d515bb22016dadf18aeb)
(pk 9 23 0xed4b8acb7c5fdb16b22168b626eb714bbeb83dc328c6f6ead5d7885ddd694e6b6e2d16e8e5fbada9d08890f568c1e297db69475f8867cf5fd864b77d5ea68be4211196b808df83eddfad7449776825fd1bc57a435d1a01313f6129e10dccff7b9dae4559ae935b934c445a9b16e8813db7daee26e16e429f13f594cbe8618a026f38e56bd136e8d896ff16a4afeda2dc4d7401b0903757ac89869b255b509d60b664357e3738bb69a5b4375b9d60164649250c9209a17d9bd7ab6b0e98b7c9ae7250df6df6013fcb688b75d31c0333b4eff54bd611347f594de25143288dca56d254098b8301bbbab574ab89ada0b44daef7b04b7bbb29b8afd0b7c706430521689b4c9b6eca6f1bf8370116d7de0c166f00b0cee35fd667589ccab7c9a77d5f0a4c9f702dcb54a2bb93f866da9536b577e9127e96faee7d2aee3a538cebba153fb6dc76194b5d081b4894336d8394cf5b8f27e40f2f9d62fa6b3c6aadc9655c34c9a655d445f2b19e28c1deb12169abb90b4379ccf011aa4e269b601bf07888be32814387))
(br 178
(pk 8 29 0x186f47592fc18ebb5460b0d5b68ca8f0d66650050e484c438ea4adabe43c08c4e12f5ae5ba630c9193190a0427ef2cc2d0f7c4abb5e883d7d8ca5d9e0b37b08a44e01599a0b5c010997cd061d4dd6d31449d3138d14b92cd04d56be440f49c427699699d7a69db4752ed75041aa3b9055c7a016b9690deb32b05ce2719409bd9e14fbd446e21c22c18277a0f0dd315dd2da875be4dcbf67db8be9a615ba05a8b699515be9212e9fe827ef7ac85264df9)
(br 160
(pk 8 28 0x3a87bf7e99c5a635d5eb8e36cc8dc8469c091fdfe0f60e0d478aba1bb22130d15cc183b6fa89693fa10cfa21bdbec24326e51b710ddc0ef8c94a174b5abb910da8db439c51b9b7b95492da7a6e0b9b2d2e007b79c4d51376456eba016439c44c4dda887044377153ad340b50e886eed5d505e9fd52d398d2e3eb8ec12109b1b56e5209dab90d773522806cf69af5746da1fdf4dc63ef8b8aff0d35bb552d3a5c4bb516bd62605daa2a16d8cbf9fd251210ed827134df9)
(br 70
(pk 6 25 0x845b7fc36bb836e952261d73fe3775b6b916dfabbed8adae2b86e6a1b00d82d96715d0d716dc5f4530b83aeeebd6782e87e408b8afddba29aca6434fe6ab4dc7)
(pk 9 31 0x7145fb7c172cb60bd75d722af16b94154a49af8206b57f837f57b6d06e4534eb32827450ed3490d1b9950e637e83cab8a82e37c5caa52e2d0471ba685bfe66c3a5e0fb68fd6a87698992e628371a627ff6f86503911ab4eee204b4ffc20b496094104c35241675aeed46289bdb82745289237037f15b924bea0a82f33ffaee75a5d44eae29ba6bc6df0373c437ff5de9b9576533be9e329ceb5129bdbe537505ae639b4844a1769ed843adc5ac25f40b05aaa978ada3564a52df6a5b541516ccfe1ffb7c5098b42d613f460bcde32bd5df4da766c953703f86ea9b682e976456e64437133c591314423643ebfb8aa94b89a074d6e4d993bea4a1edf027a74481db06a6a51d1d72172a0af41694ef573bcb69689b9574a0ba1fc93b20dea46298db916d9fecf60d9a1a0b896ee6369db24baef3fb8ebfa4cd5b7fe476b3d7e9b5dd9a1a6507af4f90baa455e29a505aedb253c93ac2d0deda1d31b8e9fda76ae0bf92133bc06f2e3923ab526c1b65033bd08b7fda736db3775482eba49f92a6f4b71a49668741718aa9b6936a4aee1d36fe4ff134d8c86fe8bd49a8be59ac1b8a81954d31b4d12364d330ddc34741bfb66adf83a176e44dc019699cd9f93525a54943)))))
(br 112
(pk 9 37 0x4d0b099126afbc67bb89296b3690d4b9349fe661952199a66a6a8d7a4facd7eb760bde43ba290afd8973553cbbe643a65f86cb65bef385086bc9c25cd2b8058dada434bc352cca4c20f4ffcc6d30e9b3e6cedafe4489d3690c1b2a66af5fe2cdb7a630d7f42e9f982dce9b66e109879d7ff993ff224b9b787de434a17a4890360bc56b35fb3880676586edbd35bee73ac8724161399644cecdc11eff3196685c326a977cd3c8519f596e4f29499af7704e4b27bd6b5722426c8aee714dc182a79b4e3076fafcb6d20f739ff9eb308a6d2897bf05d033cf65eb00ff4df8e7dacc039b4f7bdf4c25226920779fcd27f8d3fb9feffcc97116e4a80bcba25ae5fb4f8e6994a0c678467f4902f12b397e0b42850a8e3fdb4e9b5464523b0616ca67780bd82db1aca83cb6b367b5ccef5cfe44a14652484c51a4a96889214d06d3c09e98bf4289f9dd34afd7546d94293c646885f39305a1a22c2d75d26ad5d29cabb05cedca48a9139a27a1d1)
(br 101
(pk 5 15 0x924d6b8ebc4693c5b69835941d431b7ef87351ac9e0dfec3)
(br 133
(pk 7 27 0x5b22e63b4daedc8cf9e4222fd6e885b32cf361b33557fbf2cd89492fd7c4f6a24aa5e6d417932fd2cc18d618b46b925834d36d7c175fa14bdc521bcc97770b49fc72fd270e33bfc9f7a34e5ee77f869aaee856f)
(pk 9 36 0x2fcfdef12795700a1dda771a0e45c86754cfa4f3b3171839ad66d7439348bed9e6f518ffe2068569631e613c1683d32d9ada5241e34dfe833cda77e77a484a834255c7106a09864ddb9268e3f983eed4f3bc9a6b69492909e93a686361e77ead3c67f26b8a839acef2d9030a93460583e43b6be04c2bc51f31f38cef783cd6e28a8be3e5a02d28175fbb76c1e8526bcdc7cf00f8993566ce016443d22e83826ece4e2d3b5c9a165b219a7e25f0ac90ce85a32f909d49487fe20d8d14ed4f13225f43ab4853c0f96d916e43a8a7497bc9b827fe90bfcef59875b65b20d916e5e28a7494d1507ac60f44806d2bb7f41bff07b3d0a266b4921b782679a6c9809af8da152629278d5bc6884074441958cf7a0d807fccb64d76b4a5e6743b7263137383d06cf21a48757a85354de2b0d4b1d6f3490999da64342bc5a4ea3cc3a01788a92ccb9c42d5a433dad39de01a4b3c1e2102da5f7a3ae24342bc44700bc8e269e1497167d2696325c9eb8836ab5d526fe897a5a0eadf9aa78990c9a1d6141d6d34f6456bd5f288b4c6432fcb70e218d49e0c4b77))))))))))
(br 90
(br 120
(br 103
(br 133
(pk 8 26 0xdbd731cfa652aedb612a9036ba4cb9de6301c278502e4f5985b48b0d6907cf07df9a97e04e143a55104c83c071558c6b23eb9cf9f261164c5aefb3cced2972fdfc1c54fc1ff6d2c75ba14e2a3ab59e271c37e6a8b4a24d546816f0b8a6381627a1648b1cba9c462994b6ee4ce8f19612f957fb6ddf9aafe1b4613929cbf68dbaeb32533c4e978a4b2d664bd7dd177480ec71a99f9ad826dc6b6a710716fca08b922b6d0b2eefbead3a8d7f4986e793fd734aaa0c0b8834a32cb9a4efacb552ccd527ae4b9be5f12e559db72763c27c34709c97552512d789482ab8850395e29112079749a8cbedb812e9273c6b66d263a04979f341a3feff3d2666f7d793191cee3334cd6a97b0ee99e47811277ff64f11d8e2d99e23df86e97399e64960fed)
(br 175
(pk 8 30 0xe34a1644a520deae2a9d29d5275777dcf3f07cf2f17bc03b192faeaf16d03bdf75a7493513894e0d9498d55f70e906246bcd44fb21312abc912389cab7e4f458aa56e98502c0738b3f1e5ef57afcd426928b13a17fc0fa8f7ee701c57195b47967afed5b668c31b78792e23fdd7e8525f3cbf429048b4a3658916b4539548a38ddacf33e0ef139c1fcf5f9ac8f7112fb64701f4b51eae71eb89f13b3d1727e3d1164a85cf77df725dda4e4fce311c482714cf6ac711c6da20e5eafd58ed018ae5b8f43a1b4be6db566a039410e9d6dced2834eafe6d8799f46356390745c270da696b12e7d1051c6a271ac58f2cf28233ee2a3418263a1609e17042709b653ac161db49d13b6cd5d7a4a14bec13c47438d825f4a7258b282eb95b5b2ee8262d29cd)
(br 165
(pk 5 17 0x136973da4a28f24f6799f467797c1f8501d1615c9cb8c9bee55)
(br 96
(pk 6 23 0x7dae8f2579b2c1f7b96d9a97bea9bd715777d69d46f13acf6920f42b29b0405ca4839c64118cc8b2d073537acd867b883261052db49e8b)
(br 182
(pk 8 33 0x7b85c0feaa35bad022b88e3ae75716e96bd265f4293c801b5c791b3280e5f4f51ae4821ab498b6d72955ef8f129196b9c65dab93d5c95a73bc075c5df35dad80392bfa5def429ae1bed02dc94bbb46f9c019385985ca40dbdc3a7b4ad74b80e273ab8f7265f50b7e0f141d6e7577b8755eab6d2ba5bbf7bc4c55cb6eacd5d791c4e7b0f34e2e7892e7bea1d5c6d5af7a3d7f7d5162719679ee6df7)
(br 189
(pk 9 34 0x3497f224bf05dd16c6d0a69db1ab1b5fc9c56e8b42ae898744125d5a4e09b51ab2df686bc21247179272cc6a27ba8b6b0f525da5de708ba43c59afeea3880fbbab04f646ad544e670e8aa4157eb8d5bbeaa6b5fbb53f1af720b292fc8a06d476ca4b5dab12980c8f5bafd8bb0c816b2388060b5fd3f738de687b96c2992bfa3c63f6b9c794280ed7079ceaa4761fd85b46ca41e1d3527c4e090533216cbf01dab6be696e1247199b2ea59ac9517757f7398eef9ee018f2674d955241e5ac0e2aeb84f4dcab99a3a09d7945a1737dec35b9f66b5fadd14d3f290276b4299c36c3cd7a836bcf682427769ee1b455c24f154ce78f76acbf0b6d8069203b0dae1b56b3d841229fb803e686b217fdb08f72d976a4ba8a42e6ab48527f3bee47bf3ec6db7463341b9760b4efa9de92ab921798e85292393c94d5b60183cc346fb7b)
(pk 8 21 0x9e7ed711ebd2f154b36be6949aff7007cd56a1788f4604f9aa30d81f9cc5fde66a52785d3e96d9e2e269bacf8501daf26714f227e5bf780f3e8d83596c1f3fb7124b685e7bd75daefb496efc071962eb6a2d9efba521436aa653d92e54c2b4bbe9b07d6a55dab8390a71838fc58fee769d16aa57eca4927de079854589836b5d7eb681cb68d90aaf21fd545a55cebb32fcafd745b0586b6acc50555c52ae8173bde9285e2fc821b6ac1760accd94197e268b4b9a1462d9f566c12ae1f7c485e194aed132e8036f1b6d90feaad71d3569342b34f72399bdad390a5b519de329206c83e6dd76b4ea3192a9f584a51423b4a3dd505b728ae73664d9e365bc6c4e8b09)))))))
(br 115
(br 107
(pk 8 26 0xbdef891a931d26390a7497a5769c9e9745926bd72868826aa0eb7328337aad5b9965e8b5f0346c5756a518c9516974d915265e8d018be1a8f7b907499581a64122b3dcf5ea84b7a8e4f9ce35ccbea03b4ef7de9de9b5f91d2e812f57d6b60922a2e7e0355a95f51dda7148f20f01d25af7a2fe7a4c1745a5d0bc49bd20cad85158e41769c5726dde0881e36e282fce6ca506aa80ac830a937b268b4b9f4e5499262ac7a0c4fcfc93ea8951c675f106596ea97d3f23806cf090369494eaacf56a04be9fdf91e552fa05c4a7ead110262c47b6dd0c5428063256bbc9e9242afa5d1693ff2298d520cce9d190da29a3c570824fdd2715993d0731de9952e266c92a4afcbabe5d4f9de7bbfd84263377)
(br 104
(pk 9 23 0x4a7b8ae61c93391c63fbbfc07096b73c9b0f33e1485499317f5c1ba311ec61b9076706e962b17daa14d793c4f33de864be3e190a57e6efcd6b436bf1501c792f4797558caf40c720daa305c5f85278c498e5c5f339690a03eba2f9c73afcc39e6b171977ad1b92c65a0e2d0da6d2614b1836ad192f9264dae4b0b8e8ef42b41da8483570c962f904836bde871f897a031962b47aee6a6cc9a2c6924922395c5b7a33948cb249587a0d9fc62ed63623f54670f2f73c8f2f9acb86a36fc1ec5836264956c98be47d7cd2e25eb4b1c5e928d9906ffc5c6f61467110cfd8757339e27b507f34635ec987d05d520724c4fbdd706cb99e2f58e162b2f63d26bbe106ecd31c5aa99a0595acc370486cbba8fec1ed21c729d261102c35824bca09592de82905abcac65ce924a86abeaa1ad658cf462acd2ae7924275aa4b24555b7a5549b3f0cbb93dca112ac5dd)
(pk 9 38 0x18413fb16baa8f2299c12470786e297fa4d7507158371482c356fa5e633124a4f169a08967e141e5855f3bea538ab4dd742641fd8be4bb6397ec5a410a08fa0393c95e275a5e671045a1320fed5702d863c4ac30702d3f1223d6b9586246ec3b88be29b81c645a258d95cce1e8ad748e4e2b88a4a8eae322b1e4be4e2475c4ce1347a4dab7a2ef2a74174bbfce5c2c316d180b1bb70262a1547958cd15c7ab6e974742b9f99a158adec099b160f864af297ff6478ce12eafa586bcd29ba7e8a66533a5eea8b56e36c2fb94151b3fb2290d1103719db4a742a2c262d2ae1d217b3c7d4bcbe15cfebc1523c821d57b5ef584aa8b190486e6533a8d269f04f1b8ac8bd735dac4a369b4b3bd242bcd1071be10952c4d5e66a7de26717e8309874ca01a7ee54bc93f6b723f059e2a47ba61150914a4eee0da5d758766478962a9fb0dfa48242647e685605e242afbfd266751aeb5)))
(pk 9 42 0xc7ba4725618576de87a4987afcc39e6a8f2f68cce4993acc29418cdb45b7f9fe369792def5bb0c244fbba7e130d328743082720c9bde1bbd5ba5c241f427c124e3c256d34c5b3cc697a06e9759431c9bb5a717ebd09d2cf2527b9ddf4b8bd4b84a3d746d54208348da4c258d5420ff84442b196c0965152d3a5d2426ae4ce42f24c41ba521869b094fc16cfb5c172927f74bad506c74ca8b5f24c3ab76b9952e8b014e4c8ba052fbaff2b0d50dafa7e4189c85e4a6545fdc55255b6ee36d54be8b7689c791a27f75b28b312650d4e9d6c15dc2d99136f04b75b922ec3053244cee509bc5df0d8457715af63c54410f5664b4fcca1dcd0c22747db6f43666a59a875865fdba04653f32aee3e66a4c4b2708b56c26577d3f0987435f72d7d84ebb9df4eb53720cd50727c12cd3eddf41d523357f259eefde89d16973dd865dd2a312d66fb61a4eee7584a85bd4b926d792a32d2f43dfe07b26d43ea785b1e353204e1b685f6a639576db3c074b9293ebf25b3474271527d9e295f99b1ebb8d04f767e655b8dc47c9a6d774fc366525af566c3af)))
(br 112
(br 121
(br 97
(pk 8 20 0x2b05a6ccacd148a9b64186c0724fdd3f955c77292d0aeb0adaa70d58b4a194db9f38a149e0f76ae86d7ffa2b2a9c737c75b28576a9c95bce56be186a950b8d87ca0a627166aee3578b7b8cce2570fa6f9fe01c6c573174191777758cacdf54e207c7253fc5b122a37bf34de659fce5d733c62536b8ddc3760c5b6698303b5cf25dd57099a2593dae9dbbafccd1f35c3c617bff768ce36655d8f)
(br 160
(pk 5 13 0x10ba61b214cb08796f1bd17da0dc793b74ed472ea51522d3ecd)
(br 104
(pk 9 27 0x1d5897defc3d0eb720a6839ce1632c1e616e4eb078d81f7f24bee850dcd97b462d13d3e0d8b675a58238532571caa0f6e53c979b3ac57249bd7ad33a8de67fd7fc19834bda6038b64b51b5cd6e707c59f73ee61b3c1b722b0e99d3a2d105351e60e4c4fba4d99c721eb4daead5fb0605a58b4d76f5d00cad39c4b3632c3e393ab4cc9ac5a1eae958a3e707c57830cb4585310b9e166963d98643c678f309ce7532ba61eaa8c5a1d2fcc2945ae3bbe9ced53b05e61b33659867f4da3c6c2797212d682e0fc7b126cb06e8d0ad70f53faede82d429fa637580f841b6f104bd2ad71efc75d937b33c1cbdc36250b91d463ce14290a168f03725522d51a16f51649904bdd7cd334e3ff954720af9f7e12905df48fc178ff8f94e55c4a0b5191d2e207249fffd16d722d55fae7c21af099b16bfa4b72d9607d77d2aa2d24aa74d15ad72a9cc8170e75e4c5fa57f9af17eae154e6b2a92a4a789e4b3777)
(br 93
(pk 4 10 0xb3bb814f0b4d4dc541645b4d852a4c5647)
(br 194
(pk 7 27 0x960e5a665feb88b51e470c9852c2eee192b12b5977cf977e734c3c079ac8e7b7f906ccedfbaea4c19ad10420cb87936e5dd642c93f5aa2a8e8aacac70715982e3931bdc69e93d07239950a03b0e74ffed25fee1f720ff954c69b358aec232fd769d5d29770f2eed3d73b5af26bade36e5e5460d867a92b3cc72291dce2d32bb43d268aa77fcb6678cd1977cd)
(br 82
(pk 1 0 0x55)
(br 214
(pk 6 14 0x1bd3c4941a4f8fc772bd5387469c938cfa71c7a4993db92091c24dbc960f01d0620b6cae49eb8de935eb355493ba15d2eb38f15)
(br 254
(pk 7 16 0x30d774283dda2241961b7ce8c7c2d31b0aeca31d4675fb98bdf871955c715699aa9d1054dd0b8330a5d293ff292f6ae4feaafd6f19ebd5de5e0bacf4c9e3ef7efd69b069ea392f112647b610b01c44b546ffba8f0d0b5a2264c93ba32c783663cd)
(pk 9 27 0xd32060b8eedb308d9a6327ecba242ddfca0a7f136e3955bc966a9ca0a7f7391ceb25d3fb9d941f77253089ffaff69a14aace2192a4a9fc97ba93fa827fb0afcc4bb4361f60ee2fab9d7d1546f4a611267f6f15518de56226f5f75dc81bac1b12da685320df3beafb8ebbd51e1d69661048330b29a24655507a7ade2a1942a5d3fe99879cc2941b7f9ca6455a6a3c332c4a5fc3574490342bac75aeec1acc44ee4df0cbb91859444994da15d7a9c37a251c7fb79145b0fbb4960f5e8c9846c6f470b739847ab81dc72542bac7b2b8675a5e1b251553715af4c8b6a37f9ca5220cebd3308f95a3d18513da8507996c719422594c86da46f3ac1769d68d6e3a5ce3b28abf4c296ee7e8a9b2cefae5c37395c651d75a20c44badb90773c9ff8e39648ae953d6f074369eafe29c330f9e740df0a145bcd0557b3ad122dbb5fe859324ee89bc2dcacdcf1e6102e67f29ee40df5549d6bfb78de930ef0bb8e651ee723aa6ee38c0bfe89ff4b180e853974c332e25a792aeca7)))))))))
(br 141
(br 125
(pk 8 29 0x3d95df0d9db2636ca8b23a6db97eb0d2ece2b7256f0b4eadac24f8b43d268822a6c86c944126adc07428b6bac14c2caba0edb155126b83c3e6b7f9e44180e4aa6e22f6d1e463cd7f950c60f26897ea1f1b42afe937c2f7f91c4c1b9b16eeb4d91c630a6853417fb7894132a44bd53b29bf49fce302e41b7c05320c419341e5e49926aa921f4b89beae49ebbfcd69b258b1717592b348ad4e6f1e516d20d954d6650f4bc9781c3e7d994d91d86c7a216d1b6f6706f3c07e8b6f346bdb474d60dcd9b71602f465ee5136bd9e6f32a156ebdba06e748e856b9adfe3275b0df67204d2e297d882ba1da2cf0536e5caafd3)
(br 159
(pk 4 9 0x8560f068507aa497f6a2c36de2acf)
(br 194
(pk 6 32 0x1be8a492fe9559b8305dca2a1eada51038b56e37dc46f192b8e46f632753e32e98c39e33da7f9bd9e1f4dc28de1e2b4cb4e0f0f49a56ba194b089dffb519adaee7)
(pk 9 32 0xc7041c90f50ad707a4bef4efd91444bde6414cc5d1e8af5caaf5b4926999c337837fe4913fd134c6dd64a7f86dd6c718a8ad8e41f1704cde22510a64f9441b32967d8ce1866fe516b075d11b0fa1475a249f036166f4b1c9446e92c357bb7dede326b0fb3e6376b95256d1c894c22af158ae1eb4d1cc22a5a01db34642ded6897d10ddfab72fed5f9ce728fbd6d69b955e4f92d0adc8ad7a97878f239c1bc925eed07d6b7afeefb0c718ae78890d8f2cf259b196dd157adc6a9d1cabb1715b945ababcabb171598e9fffdd645db902dfaaf49c2cf0c9bc3257b7bacff979d5369475a59852fbd0cdfc01f0aa8645640c953fb72bfaf4e319ffe549787207b681dc3519d10a653e515f9252fec495e86dfeca5e893ff2fc30768925bc97905360fd373e0c6f0f21d33b97ec85111583d9f7469aeb721128fbc56bd3786e39bf61ab447d934f3dae8501cd63df8332519d3061ee75fc5ba40d8893e2099ccaba45156183747344a2e497f789160c0e0bb4ed742afe5b64a0edb3fd94b6e19174d8b5b908af4569781e96ba4fb359eaf4d))))
(br 91
(br 156
(pk 8 30 0x8a35a4796fe2414d5e0d8f5f86cbb8fb3566158cecf87a6562eb357c9bd8df160d8884b22e3eee7b9d24f3c7b16d1b277a2ee1b8f972ee8b4f0357a9611096c7459ae896793eeee2526b34d09f6fea90a7b25a3cb47ec996dbba39264f47f693a01d0a9a7b0d5e93e6515c37ab01e468343dfa2b84f5626d99dad26323941d9cd3662cd6e7569ab078da5d830453d7e93a233577d593d9e11058acdecfdb83a11d3)
(br 151
(pk 8 25 0x17356075f9ac96881fdef429aa59a6aee2b0ad175e7b136f5ca38e4a7483206ed6cacd7707abc36bf15c175499fc71173a2082e541f7b8d46ed248d4a75f92cbfcf2383cafe38affa25925ed9eed1349316cf07b8e2bead283c82e31c2b8e01c3f56d733afd66256ba36d35609a542af441b5516bb90bcab8fa08d79b2c3ae3b9414e3c01c17a2922b5eb5cd5c293b5ead7bca296cf8231e1e5ef6b0adec07b5d9e97a5ddc57a5a6acd3e08e4ffdcae4c1e5aa2a85159659cb9fb7)
(pk 9 29 0x5b64e3869ab9d3412fe3cef2821d645b671ce32dad9724351e65282c884c7191f8e94e94a6fbeb6cf7b6583d9f3f83a3cd130cbfa2b685c4bd12081a429b7b3d3e3bd5ecf7e82cca8fc738e81b0c718b51ea326103bf103f7841a349f69770d4d0e35fd3f9ca2a9d6e3cc907aee0d7dbf6c89417d56ed59bd94c71a4b65889db61966db9b4f2da114fec6c9b061f6ac9a114911f7fda6b8507471a140e47a891e0fdddf74dacd5a87f60d9e4701f3fd12ae6fbf5b836d593c341ebfdb5284ff1d0a42fe95bdf41c81bb4428d253f73d0739c7b12cbdc7678d0e3c3fb9466bbf1349e3676b79c79b32946fd3d5c777cbe9286c96c33dde41b272403899790dc7892857efdcca932524f06bc983f7834d7ab37a3efe01dab7bc9e9d47e7ef424edaa37e69b06bb85cb682f7a05cf25b79449de81ca3ef32883b72a8b)))
(br 81
(br 160
(pk 3 4 0x28d1cd7f93e8b)
(br 94
(pk 7 20 0x19c28f30a3dda4d5ff345a4f91e9ddb6e48e2ad98b7bbfdc48eadc77b0f472bf0dc1e0b76b062d5fc65aee8f9319f0b66a4c7bcf5fdd5bd095ec0bbd26bb516e7ff0eb05afeb35dd2620f08cb3b2cee372db5f726a538a4d5c316f9b4665)
(br 97
(pk 6 16 0x8908a15d61585323bee32c726561864cd92fb99417770372b44558f24a3d9f51bb5c7157f8c994cdc3d593c9d516f)
(br 170
(pk 5 13 0x16d490de49bc65c732b72a383518f7771bce4c1e1927ee251b)
(pk 9 34 0x1570cc9949d391edffce2a95b2efc77d469550f52e1b87cae2d1543c55378e3ace17fc8e1eb4e8b3bce3eb8b3e3dde4c42de81c20a5d28df7f12e2bbda4ca9fe14d2fbd728060b3284577098c9d6475b43d0f928aa5d84978711ceac35dbcc87ab8b9d9edc9291c3e7b80ebf8b4221b9265681d0a7787cca5c7be7524f9c5a77c6ebfdea5d8ce3b061e8a8b52e0fed518950ad776c924c1f66554413ad8cd040754bdbfd835dc1c56624d8554aefa9aa971befe37c91b18524038ae97378d5dee37a39cf460531f7b16d7ebd97b0a03a5d46ed322aa48aeca60c6f312978cbbd51aee65ff5fefc9a016beaf493e77b1960f51bb63c0f2576cbbe20b5c948b553aa136780f26f667ddc67b298f2bd2158e22b882d77b920a6fd7a03b5620ab68c658377f7693583cd03d8f214d1726b684c22bb8cb4b97a1ede038a935da654f8936123a74077b0f4bfd7196cf2ce8d86972699ed7bb97e360f5fdda8b27cdff7165894c21b32b9c3755ff33c36dec5df534c7afe0d84b7ffe642a8db191df71a5fef575fafe0f3fdd6aa2d0f4b31b22d1dae0b549364c60ffd0a220dc910319a333c856b954ab92a2d26c1782e6821b41f081e239a09983bf49f6d1)))))
(br 86
(br 103
(pk 8 29 0x60cce20b41e0cd0594d6e01fee9ea0f7e92f79ac551a106370f02f260788a8cd211cd1542e507ab2ae01ce3128550f0cdfab43749841faa4a8c2e477497effa0cbfb5773ed883df81703827c74bbde81895fe40d465501c4a7eff8465d3d6ac937fafefaa6c64f751bf41fc70db685724eb56f8e351aa525ef0d4bc583769105f751b34d6e736c3c34f78897e64cf6685c77f1df7da5b82694894916bea6e35982e40c0cb0b312f6d2b7329fa894971d06ca62a86b48162292b6a8e7f7bd6f9848955d9a07d26aa02e41cf0d0af2ea3d58c69203a5c337f3d00baa92ad5cff2467f7d5250610695240720a8f6ce3a5dce38dfa934d80ea94930dfbfcd96b6bde4b8d3bca46c4be7bf5a4353692669de1e05d2fc751bde79)
(pk 8 24 0x26c169fd2649c32fdb2c1ea5c0e255545bd97e5214cf41e3dd981159a4c0bdebd9ff169e97f460383c3492fb92a5f5625dedb2e5e30e0fb45e86d7e1aa34f57f06d9ff8e31867d06a32470927669d3658a40745bdbb4353dcd0aabd30a501d16977b2d064b905cd5365bb432eb32b0c28efe7f76a5d36f797e89197f8d5039b2f08073c8178b13fbfc670aadb9867b778830b6cd806659ab7d3af60f42c6ac98f7f6f780b7b8b4f5b90d22eccca26057190f41e0b0d69d55068b76a5c6561537365b3e1b7e0aa83c20f0bed99a4aed03f82ebba5def61599ecaa9f33cc1a8d7b7e5f801bee832b9ad3d5fd46ed168ca1156922018f2bbe0cc3b6e11477f9b128d183650597f9b61aee3605898fd06c720f4a2095b2e1a255571dedda64c1aef16b3d3))
(br 159
(pk 7 30 0x428d3242f686e0a9dbffc631e9fe567fde4f735766cd3ecb4557fe125effaf2cf1706bb58e15c42d11a9f0353ae257f35a7f6b9de1b31b4eaf2064fb35573cd9e71bc36f432b38f22c8182e63abd6d7ebbe0d6373bb57a9b67a399b8676868ad7aad5786d67523beee1bdda8b3dd85557abbb9f060dbf01c0a7f72dabd59b3dcebf35c9)
(br 156
(pk 9 36 0x1ae972f55ca7f67b6c4a67a91d2eb89b787772ef3aff739ce2d5f9d2d07282c31b76987063086dbbb5d50c8df28b48b7fa148eed06f9d83b68c3df7f93ef41a1128b4b2df0b0661b691eeebd318b6fe12c6a2d2e4f1686e117fb07f62ff5a337e5dcc1cea7cc209e651640ddf7b0dd68b56eed078f6374c3ac074b08add0a8b278a4a0b091c9f60d942081bbbaff0bb437345dcbd32f7ab1ecbbc5b56fb2af661ec6afdf61e86e324f068365dce778370d3a25e687414cab8a571169b6b7edeee6506de9869e98e65ff39ecc4fedb16adc53774fbb63cbb8835b67a57fb65ae111b55a8b2b53c0f0b836141bea90ae73bc6e64adbf5c4aded4b8f21160dbcc186c15bbdb60ba2d712dbaec1ba099b848e365a781f9e2dbbbfdab4d3fc35d6bf5ae0381e641b116cbff564bda63e59a396de71ff5ade6cc281f7f06c69666335b4c3d56bfcd5db4f277e2d2e0d987fd0a42f77c9f238cafe8bcf25dfe1b7e0d20e652e3706e9e08f7eefb1d6e1d15c3630889bc035fffb357fc1d1)
(pk 8 25 0x1f7254bb7776e52f31a1585ef20cc7110794d6ae5dc1f5a158d92fcf6b99e11ed4b35d1fab17a15f092261eacd1b4d049c5161b1592eda4e9049b8f6bbd8d519ebbcfea34d9df50a1b7690babb6bde65e387b2b86cc4bb57f26968d60f8d9dbab1064d1a2545aa485e6cb2381c8fd73df7e08acc36ed26f3d10368af44bf7abc076ba7c925fc6d7e1a8b357daf7b3c611bbb836c4b5c4a57b7))))))))
(br 104
(br 121
(br 155
(pk 8 28 0x1249f0d8e45a2782a9de29f274c4f5f9b8c7915c173dda751afe568d8e41e5669a2dacd39711452459153d2f363c51ed4aabfa5d033f4abb0afc5235976cb71cfd2b51d2ee386cfd0bbfcad0f0e5ad280bba4d8dbfcd612f0b1057eb57150e90393a6973ee60bff516ff6a6cb71ee21df51633f8bea7ab4ed20b83ff5c735bfc979c9b13c4f320bfe8d9775a77f954396b1575cc3c74bec86419d347a2d85a82c923a3adfc0b978321694c49ef3fa49d48a392cb75b159bd2f2fa3da4abfa0a6470eb252e6432754a0bae95a1ed392fae49bfafc0192b81801b54174bb3efc4f0b1bffc2e3c24f5fed4cfbff38dcc267c96673da74c3f73547df86c1ee39af34921ca2ee20df5c1e55cde6b93)
(br 115
(br 43
(pk 8 25 0x125ae2b7547ec78d8665e6c058e32cb428adaf7a32ef5fae3b641701df767142bc41ec19485a030ef3892c482caa838b8c6e1e867e75f28c0ecb9586e8f6a73c587ec915d0a03837c7653252ab5f081754a6c0742b5c3dbd07452d46a9d18ae53392c5a0f453b5d66be41c061580f179a1868ca41e9d378cb5cb31bd11bc3563c37c203a14d5af26071b1201cde98fd6a1b8b42bbd3795749dd)
(pk 9 24 0x33e23c8f472951b5daa1b2287c5c6a3bdcdc2750ae6c6aa58523769ae936bade609064b0f45a030c856de2d67aeb34822b6f4036995b741b7507a6cbb1666c78599a1b87a1b37d10ba8b87f6687a41a15074db95e2209574a8f354ea23a4a7354e4a23a45449ebaa367cde5f28d7e624d5608dc1b8f1461b15d8917188fae35406850f55abb7a66852d5399cde9b3124a1ba0f844bef53a8f610bb311c75518dc5638c9623df829a3fb8658c41cd8296a9f342b0580d75a9a40b479ac6c928ed72ae0fa78c8a236030e74f1fa312b797100f9abf0d8d53aba50f4cd9fc42fd7bd19a57162786d4536ea8783e18fc40e8527a2c973cbd3aab50aa335458e7fc634597e1f40e64972b9d433365fe68bfae5ee783cbdffc19247541803bf41d161d351687a1f2fe880bb31718066ac18c8b5857a6bff33f5c6aaa33eb57a1e371bc1d2b6b91d07458568c65b064ddee9bac8b4287ad74fe4290492852935679846eff93))
(pk 9 34 0xc1a8d7a1b18ebab32520d162d9b05833d036a4b7e14e12589dc70599a071918dae76df89d9e16c55da075fcd5168537537834bce3b79f7bd25e6c949032f8dc91c0ccaa594dd55fcd52aacd75da6f51af57e37116be1e25ddb7e1b2927d851e8b5fc6fb8f46d203955366b251ae983c644e2b06ddaa36b83ef439cae53fde9ee6b4b17dc75fb3dda4706fee4a0f35516f1679ead1b836a24706eebea599bc6e51bfa2c6f3c9ee0f2596c5fb535ef496320f2aab614296ba15da194e9fa7dc7c95ab4bb51cea35d30bef3bb4bf7a00cc4968571673878937e0fba06fc975b3d746ae5f1b17ec2d7459150ad7722f5aaed6786e9706c073283b4c29852cf16929af2516971724d6171e6f069e06f9efd38f750b263b52656b4c83c19492926c1cbd2e7dc7a1d5279e4f00da46494d6ad73acc6e037ad6f6989ceb6d4c3f747df83ae0c6e97a683d4669865da7bbf4be4a2ba2cceb307a5e9b16e0c4ebd0dd1ee71f016de36458360de135965a750749948c89cde4b47fc5f8ce797e8b4bdbcab9fe169d47afea32f64d9ad724d4774d716d2c92ba6f2ae1bd128a4d5449d31b1d)))
(br 115
(br 151
(br 161
(pk 7 21 0x3f44a6b1b42ab44983725ab078695925df24a54da4cb5aad71ac9b7ef14229be243ea3bbf258b83d5a23ace4cc3bc85a9623b0dab77c9454bf3f83a17ba49e7892d64aad4dbea851fb24aa7248ae8e0f0afae0167856171f2b449e2aa61492471a0f6787daed581c9202cd5921abe82e85104960db383dc76bc7834543cb5bf51ee3b5ddfa3)
(br 175
(pk 7 27 0x1127541e5e3c8bae2f65817445462abc9122c066af041075644b659f6187a419ac3f2f1872f2f88823ce23ce8a23df11ab975df4893461f738448e133f4fd5f1e8aa749797caf9d62e5a6af4dd177566acd057e3d15b73845a4553a5622eef9e05b3d2c67d1c1e3935c986597d9e4b9c613158adb485775a916694d1da407d7)
(pk 9 26 0x428acd6d211ece1d6248f1ea5ec14eabccf953f46a3da267c2df8cf15e5db277e150620c3d0f08a17ad25cfd4b89c5984d45ad91ac2af85ff1dc52ba6c071c6554799d86638a8c40e5c0345eb84751959ad3fb56d967b8ed72fc93562bcacce1323ccb1c69706dc2490b2481cc2d60f04f3c110187594d133dab5f0afae364288e0b83f8f2630f566bcd8e3b59306d8e03afc1e6b0cb45c6aaaee71f6ac1b2d7e80e551587af65b0c941bf120f083d131a4a4d4cf6620eb3d2e7619e2572f0be759550a0394865f8b3e2b110e309b569220652c32a3abab196f1599a80cd586cd42c55cd3ab0587d44be8f57b0bbec713c43d079e35e4b599a926411246d0ace1dca60f9ac070d83f3c4893fa4dfb172aa6d1603cbb18c717c3aea777c2b1f6b9adce0f82eeeb31b920b95aaa9b4281f4a0717e8c4bccbcf00ee3a38979962395df9ae49bffa862878414bc92569b25c593a97b8ecfc31ac9dd)))
(br 156
(pk 8 22 0xd63af3dc74280e5dd2a75df5103cc35f5120f066318efcbb8c853c37eb9c818ab3c321c62637959aa94320728ce865d5c41e1014cc9495a63f1cbe09cb8674c6c16b56366ae8bd967aafc9e1b83c326b5c483158b43a6ae7bba15fe3415b18441efb75485e1a970dd7ebbb4f5c02cc7459c4b5cb82e6cb78ddc671b35664bb90bf5c0b0f3088c78be2b6d96975b0c786e71b2fc0e27dc41b8f33d1e3294cf01b064786c1b168caf836d63456b580e8f5c71fdae618749135456b333b1fd8485e3ca1456d7116fd8173abad5d8fe3cb4eb880e56f40cb0b5e83d55d5eb3378c75eb5f0cc498e2e707af8196358e410dc03355f846e868da029d69be0184de2cf6306fd6c2a2cbdd70caf5fa6ae7d959775498e372170c5eb1950d765a71cafd52cf7eb48d0695761dd93)
(br 194
(pk 0 0 0x0)
(br 161
(pk 9 28 0x60cbebf3553642a387ddf4d91cc724d7fa84163937c706e67bf11ff45f87f2eb54d741cc858be83cfe0d23b4eefb06bf190f9d6c26727971b3cbf33a6c2e2fff8c49f6d65f8ae9d31cc2671b0af830b02f9e15b9bad037ba3de5e3275b3cd57f98e9b0183128385cb8a0c719ac3429883af8f467f1157ba0b456e06faf1cf77fb8aefb9da77ea486a380bfda175c33dc5366b6bbac73c2e7c99c71068e5442c983e49a9bad398c0beb885e572155ad769d536b61f48e2b840e0ae1ac03bbc541c859fc3ec1b3e483d5a0b95b84bac490a0f4371a0df9cafff309902c042096817075f39c7418cad14cdeeb6fa91c07157d882ade741c1efd2f9d5c176718e2d9b4a67983152b9746a6c1a2b8a93d5a0f7fd7c06b3f8ad96160e487a2a6773ab6e27dbad9aa0d2ad594193194e14d51d17c6aee24777ee92781925365f7f45f4f153c81a969b86a8d51f48bb3246455c727a9bb3ead1b0ca4cbe172bf5f0cba5d1c623b3971fd6790a6b1a23e3f885fae6fb24039971c1a54170a82e57a318941ca35fb3a14340bd78f)
(br 162
(pk 3 3 0x2ea54b95)
(br 88
(pk 2 1 0x24a547)
(pk 9 25 0x9205e980f64d8c9e0db54ed318f9ec193f8d06bd4a42d51cd9ab03437770686d28464bead73899d5193f85d26176b5e3ca5dae5f2aed59bd9ed31c87c94224f4724c3ee8d2c64508aee4a9760c9e7b83c6472a30fb382d125aee8db49ea49e76bbea0f47844bad545832ec99a41e1f6740c2b25c68042640ca83481817a69351acffc7bbfc65461107c29cead53723a8883d149612aee720da6759711cc6d3257ea0e3143715bea30d1134e85c419ce7dd16a9c62705e2551354cb0b975738e1739c6ca2354f461130ddcfb0f3ab82e23a8d68d538db1c92a2131c6ad759440614cea06499b06e75c9944683d511a094a4c2a9c35514d94cb8f84f97511a0c98e6f08a4948d852c2cf3aba0e6a92c1eb3379a84494358ce57d9bca08458566208c4cde9af881b953a0b59d780f94a069d23b486883ae0e3932fa6c16ea93d2f3ec932b00c65a6c0b6a1f0d8530c4af84c5f358583d361b4a278d13e76e8343d538dca5f72298da61aa32519c826a841b328ee8a36b55f06b79468308c2df837ab6f5f2820b5193c1769aceeec46d428bb86d9ee5bad34b99ce37d451b577588da5187d5a4f3dd277735244032bf4d8e83b3e0d95615147a9bb0632ffc3)))))))
(br 123
(pk 6 26 0x12f1c7b20daad754a43e5ef68f27b9261e2f934455e25e9307fd8db3ec26b41dfe6ad587a49d35370535dd46cd)
(br 113
(br 165
(pk 6 25 0x1db266f4e87a4a0d1b728758439677d41a4e2a1f75b01c2249a3871a741ee384c07458061da30a226a3fd6ca29c361e8e5b9312cf2d827a3862b69af577)
(pk 9 33 0xb176fe88a83cbad6038366347a2d0abf551d44f1b154b0824e6acc974067ec9b0c49dd6f17ffb461d04710b5545a4a155a6b2f863d94281b73c1e8b9327c058ea585a0306ca44f251e41fc704dbc38f0dca5f83d07c829d13cbd14c1e85214410e80ebf768ae0ea52ff9e4f459db24fd378de0ee820d145b94a9fa03a1517463423df86d16d919358ab0d46224582ed75fc14d24f7169358464e3c9ddc3063e31deed7088e3495d1ae8c790ed1378e4c4b655a63048b5bbe1f6bafdce15ccafe926268b720a636c33f64c56cf2d85f1ba65f872316fda51dfa759894bd8516bb8a706630f454eac31575dca2d13c3cbfed28b797cbf76bada2cc772bf59e292515319bd44ea34bf33a88e977d328876d14f0414f2465c962b6b8ae2a1eb955a5fbf61874b61b916c353e8a3da62d458cd18512dbb45a2756a7b4c1ed60d76c98dc0aa9aba9e2cb2e3265f4eab4524e2018a9d4de0749c470e95bb49f258a803a4f12ed5fd14cb2cc712b474df2f2b4820fba30bc073235870637d9b0dabbd))
(pk 8 34 0x17ed5e6a0e83ead464769c94d68a23f7c479b4bcbe1f04d170351f9cced24f1904c6c2fe3675361b22e55078c87cce22ff0de8acc23afd6627a267af33494643d77da41eff5f93eee6acbea5e1eb499cd3664f89c65aef2666e1037ab42a8d9a470dc26c21d57a0e9d5dcce5a57b34ac02f7eed358ddae4501c1e32e3a6da5ab2784436274b1c54dbd00e85b29aa93cd51b99dbcd586e8a70599b7a0d06aaddc17335297b0a0dcc80e4f2eede9b71c4e1bc3)))))
(br 91
(br 86
(pk 0 0 0x0)
(br 123
(pk 6 29 0x34cbfa36925fb769a9949672ead360916b0cbf2b0bd7be50f7a6fb32d3d7391c5a2b3576afed604c5b34c1c9af84d9f4a720d0283adc9a2751)
(br 103
(pk 7 34 0x379060dae70f91d3ad2d72aafcce626bc6f93645e24b0eed837791275f826923b357e4b0f45ae771dac171eae5395f660dfbc8b82df613a5969b59baa8e816d9b2cc4d78a58b875ef0fb482cded457e6d185f23935f60b1ab8a15c76b9de1f3122d77c8ad5bf5a478956bc6d8603a48886e38c9f1e09)
(br 82
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 95
(pk 6 23 0x1c75fd7b3c0376b78de121f51bedd720496c931323d068123fde5dd263701c1075f1ecf00c3d0fbeddaa31a9d6ad9ab7)
(br 115
(pk 9 37 0x2497cbb88bc49f7d87591d3478e322ee3851b565245de20b98e4a278826d721eb1c928532c686ff66560a7e6250225db619abaf0be9737ca6ac4cd3b306f26127577a932f59f579d58fe0bb5d2f36932826a8759133ec8651a1b452bd9fe24f58f0f27228dacfca724d3e0adde98e813a81b5f2647df83672d60d49afccfa7f3c4a0b131ac3c0f23efc036188863fde97d024a0b32915a6cf0dd78ca5ecdbaac899f5613088bf7f5a479b214da6c30d05c9e472fd284eee12d782e456b93d0a396977d2586376f1df17e529f85b49bd770dfb6199d26ea89f3965e5f8dcd0436dbaf047045a60a599f0f3b6c10fa8cca937899c4530dcd6bd42b7b0c3e9323af93d8b91705c788a64ae2437ed3f6099dd527c8347a4e7460b6e4a4c414fe538bb86ea378a4e3c4cbd61b1756b3cce2d23a8d264fc0f39553aee05a5844ad6e1492c3a651c6f109022e3a7e5f4534bc5a4fd7b973427f362c07034bbc7afcb31b78b34cf5e38c37d7e0b174e8c1af1122e24f6cac5acf0f83fa64f6ad6efb55)
(pk 7 27 0x15893b28b251a1be0d1ea36198376a164cd62d98212fbbb8137a57cf43e8e9776b458128a5de7e933b46b22de082352c9f1da0941d5e0b4db057d67a660c34d61b61a8e7503caf7add29d9a4184dab))))))))
(br 96
(br 101
(pk 5 16 0x3749bbea6c225571c5b69afc9eb704b35ab5e856af8f)
(br 94
(pk 8 27 0x25edd0adf7ecf61104aa7f8dc5a674e82d66c325a8c6fd5ab45b66af5830378434eaad2712f4ad0bec9bd4b8d89524e73cb53a6f8e27e36c334ffcd68188195a1bbdcf34d7a69a5550c8786614627060a9f4eee31c9b78df26f5df3d4d36b4da8d2e61db1ef7e3156e554297e3fae18a478dd9859b3e2bdeb7904d327417ab4b1d56f05b56a359d112b097e729053f609033416f25b6586931b865af16cd7b0dfab0d45f687a4d)
(br 54
(br 82
(pk 5 22 0x307831c8b566556925159950725aeed71b93ccf49aef7e1b66addab04af5f7)
(pk 9 36 0x45834d706d705236354f41d666f319411052eb7cf11b9264c9385458378325a27dddd9a1831a67ddc74564f4b037064ac28b6692d26bb96982d51aaee13d3fbbb28749b189bb9ad7e5df5c25d946e2db064fad25d14fd0de15bc751bdb648e9b54bb874e307a3cb55e4576d841dc8a8041db30b637078cb5fcd57552fd361cf2fda47d466317e2bb7de877ddc9fce7fe18791b306112370af7a97318e178db7983f1292ef26cd1bcd31ba20daee1eb343e638f090ad771bc6ec18743e8f3187a0b66b0c36dc148d874a09aa20a6d9acf3292c9e4ae5458ad7ab35dcdfab024c6bd1af770db06c2bd350f460da86c81adca417a61c744b7768d0de121ea58b5f7f725c978b1aa9ee5025ea2bb5c97e709f1694c19283dfd8503cffe742b5cf21137e3613e7f5aba5c68958c639fb0a45a06cf5f86c3a4a4f5503d85065a29d864b41cde38d1e819e4855690469b54aea312f5d6f8941b569e5aed3a7de945b6f15b97b0b9a2ae4778db4c7d40cd749ad0d17a1f853b8efa255cb1881b0b4c937e01fd0c9bd54636bb9582574b892fb3cb4e972aa786420de93d2eb70f5e2a238c636a1235cd297b))
(br 125
(pk 5 21 0x12d866f598e4bd979ea4a2a25b28ca9c4ad1e9f63eb77b5fcaa2dbb457cad3)
(pk 9 30 0x35461783c1d082cbb9d315c6abdb0d4424cf6b35cacd4ebbf398c34c1fda4c1ba68ed3184a52ef1e3d9aa1be683784a8e0d265b1367dd955aef883acc273c3ba65b8d812377382d86cd4981d1a8dc1eb7d35c5fa5c7eee3b9d261b05b3586624561fbba3c6a5df066b22a15a6b71891865265bd194ae9376856d46a626ee4ff5cbf12989bbb4d9e6b618dc626dc65a62db9c1fceaeb8b6477079ad82f4d8f28514b4af5fecf619a62b56b57e86c747fe9b3dced26a2d8ad261b56a284b783caf56e851d45b35c7279dbf71a02c6f5ba0ec1104fb1ecfd82f27e0f199bd302ce30533549b0c716fcbf9293478e36b8c8ae8b1a5f8674d2cd30d1d38e7d9f6c4baa1e94875fa5f9040b38c369361de45f8d7a8559c290907abf05c161ad9458dcc32fd86931b92cd71a5f8d8136e498be70172efc542bf5fe1f27a3c641ad3937e7f83d1e32b7093ab9b25734e2d288187c6b0d85491567d3ac17874ceb33ed468f1541c3d244377fe190a412b43d2147594851ae7e961950a7bdf92b485c3121ad97f8d992365220acc923a3785c1d4b02eca03fa535e179c27c792a140b9951cd90a7dffa4b1fd716b8c71a8f93bd0e3cd7be5)))))
(br 141
(pk 0 0 0x0)
(br 81
(pk 6 27 0x3d89d998ccac31962908aa82ae5283a0d87856fb7227a228ded5aed0d8cb6d9f27db91d728379f806b719b1ec2a34fdabde0637b6e50a1e935dad70e89e8e6c97dd7715af5ab)
(pk 9 34 0x138bf6b5e57f697683d36ff4989325768dfb93995368a777dae2967afcd5ef496f190a7c43eb361016de8a74bdae3292efbc566cf0feae886d464b15b06bb87faab0e8a2cca9d39cc8de9f6140b9404d54368aeec5d466b4da4b08b42c59e6b56c22d19632ee1ac256309543640d8e2ba0465fe8f15df883b5d3a921371dca55cad024fa3c5ad5a593f0d6693f7faeec28f45a4ccadb171b7a0ed58821306ecdca2f2365637df93f72a5cbc0b4bc9c586c2359f86cabb04c4a2c5756a29fc5ec04beb4b8ca9decc777c5abce10e41e647bbf145ef069b3ad4692815fddad5e982b9292c3e6b0c2f2bafc1fa6d70e8b402d4de05a605c1c5978514d2868978e3c8ef69d735e4c810d9041e3f5fe6b4531e435a536949902be8de4115b0f98f5a56a5c2937473f06c65c3e28f4966acdec1898149b561b0af5e7f71020e4c93c197d31d86e76687c36a35f92c81134539fa4938a3ded03096f7f70f5da4d13de8aa9dbc568f498d5fe2b23af577191bf4d857f1ee2c755ed388652d2606b79126360c1e935c5857a4b97aaa4935da1eadc4e37))))))))
(br 178
(br 120
(br 115
(pk 9 26 0x5510de82bcd0ae7e5e8fa3d240b437a557fbaa934947909222093e62801958e85681e531820deacceaf8b3d9c78958c8777266d1c381a433fd3014c2f082b4b7fa4de2a32a9988526ff518c91502330dcc6c2556a35599d559b728bf10786e9327131232ad6125ffc86895a5172d1b34cd4b1686e20a4d0ebe30bc669f84c3767a2c86ce2552f49f0986a8cb3cd0590ccec34e86b56de99c3e115198dae5640cfd1655871aa16997d86e925caeaa4c567574583e3333eeb0f344742492145bbf3a0d5fb4c641ecf6198d843733ef546058c34b7a42b32add2f4fa66cbb1c8b21191117dd6366490dfecf31afd9c6185d3717d248f16774accfea845ae33e24307f94932ea6e52104b45ea4affc494aae52f57c168b4b9466618b9e492e45d56de82d9e831acc845ab6d)
(br 74
(pk 8 29 0xa316c375fb9d2f0577e01baa9e92f17d265dfbeb59de66eb875462dc9169278667bd2f5f74728f3e1c220cb93338efdd5f33062af8579a9643b50937ac46d6714bd6d77cd3268b59c3844866719ccdab8f1abfbe98373212a38e7934536b3bcf73375cfba390e3649d42b4b33956f4865e879f7a32f6fc3173c5b08927ab1906af63c673a06eadba9b32b0c92949632cf350f90c7919c0b083e2b49478ca05853f4e99586b329)
(br 109
(pk 9 29 0x20ef434d5925ea6d0835221e6fe0dc339d52d73199d7e1f508cb26efe48db4bd0f6e4d4925b67a2d1e3213b49e2b318a69427597cdf43d79da4ef937a5c688c85d83bb43721a6dced277b5cf0cb24465664335c32a5a5da3945bbe326a6ac7c9867df96d7a43020feac8f491916d0346058ad6696111ae74b42d1c9c3e2d99da45774916ac5e97b27e2d5a4fdc271e265fdc8aecb2da275f126a335deb56765b38894dea09c67bdfbdbe5d8f19c9dd5adf31e89e21375927be358882f9385df9ce31c379d1968f6910afc43751cf5c992756d47b8d1d7ea35bb0c4777d5a8526bfb579e5bb652ccf18e137471308bd6c339c9d472b04f56b6974f577c9645d924c42d21f2513792cf453338b49611bd07cf78cb1b83c775d6ba5ef592756115ea4f38d98bf130f4222d0fa7ec30534bca24efb92cc3bd04e95b2924fb0c8fe8f1374bd7afbdbed5d371ac9d32c84bb3d31cb3fb8915e9147706d6bbbe56159aefc5f139dc63585a58cfbf494a731d65966cfb7124ac27ab11cd6cf5b9d65537d5f97eda49a327444ba478f314315eb2a4774fe941ebf5373534a181cd)
(br 99
(pk 4 7 0x1459e0f21b566a32bd)
(br 161
(pk 4 12 0x16d5fd462db6aeb72a9568eec2b7cef33)
(br 103
(br 157
(pk 6 17 0x3c42296c53759a9dbf3330f7ccdfb907dc87787ccdf777fb48e1f6da18e168121bbefb91c2deccda2d6eff3cf16730f563266ada625022087a838dc859dfda2dadf23b566b5f)
(pk 9 29 0x81ba937e106374909d08a46b29d6692a907bbec375ca76e96667b54184fb92edb4ba161383f826b31e83fabf14b9775f34b7cc9661dcb3cfbf3c58924cd87a977dffc2135827134183686ea6e058f734641eb6ab52e3440baacf769d559b0dc47727a05dd07f30b58ff77eaa70d1b816410f5aeeb9f17b8e4c0b726bfbee1acf3b46e6387c65ce6b4df89df553bd8c673efa0cc2d869feb8d845b06d0a4eed730f149fe489fc9edf0844dabae44329c2daa41ef719ad8c63148b6abe25fd2e5fe78bffe942766db5d964e9df06e0d47ba66b59df639ab5f3dc9c41a3d56989f110aaa5cf5f683e5b0d5dd7acc6d32af8eb843eb31d256dfb8433dc27888e369b88437de33b24fcd95f430b73323e6b3ce2fbd16d92fd5484edef837e710a4e493dc266cd9daf7335ac42cf6be924b49da668669ad08ebf7ad070dc2cc7568d1037ecf0f2cc669d4990d875656afcc9ab356169327abf192e9224feb09edc35afeeb48c92297813aa0bc2668cd8466fe5fdbe5b06b56bb1e199846ed596726cf0f5f7ff18c1bdfab5f719b5c3e625da1a20db4c5))
(pk 6 19 0x1fe6a19c1d9e37669ab5cd647b318e5a19b3a9bb5635c25b8797eeda34e8d5fb846dab7c33d3)))))))
(br 160
(pk 9 28 0x1f1083f7a276cd68479234491e516cff971dd4521ec463cbb862d35516ac12c9bd5169458eff7249997a1dd095bf73ef251663a8b568f1099ff8f68f3fc9d0cc65d069098cbf470fde8e4523d8dc5a49d5bb4fbbb4f6ea37c784ffe3d993eed56ea2436b2ea3c377ff7c379dcc6a97bbd7034bb8a4d16bb4bd928b21e3c525c4ccbff92f48f7b7cbb5c7459098db36b656ffadd44d96ac9c3cbac866b3623e897af64d7c9028f26a2c229f8cafeed7cbeed5c3ade8c493ae0c7731add36b8afe4d43a051642ed1053f512fdabc4a3462d6acd65b0665d67ceacdb97691d71f905622b31a52ccc33a2625717b14744a5842deaca27b6ae3c19cce8a3dab61a529b51ab8f65316b8e20a7e8123fbee8b27048998d5da113d43d472ae0b697ddab6167d13df88f62383f477a16fc9f75982d3442d44d455f97f111ec049316a20acf16af635a6deb247be08df92e3c2b5eef5eb1dd2e3ca2d7f76afc3e1b93422638107d7e6b9e3ef3a4e28ef5c0c774eb8fab87cd)
(br 50
(pk 9 23 0xf933df760c212dc96180486814fcbea220eb75486836b668d7a6651f88bf0fa693144cda926ce8f0efa384cc487aadf133acd8349a7ed20b67b5f34ed2cd3e47e690c271f23fc4cd758eb9f8b433b720e359e3afee37e199a1a6f49a3d7da61d68fa2f9a31bd9b7a056bec392eaa29c2f8f86858b937a0e9fa299a98da6a2cf09a5e1c2b33ef422321f16d46ff21994526a3367d592eb32fc4e5f3456296ba2d26552ce3c8f31c224fa6d26de512fe1c06438871abf3af35afe205afcaace12c3bee4fa4d1e3333b5ea4c11accf1e3233cfd466199de3021f149b2becfbd33c5fde9d59e979f852be8bd31b2aa8617c2c879f8065feb99caa43b735c357e32ff0dd7a24c6b1fe2979293e8386e16b381665030e1f74c81458ccb9720cec10da8f1be75a5391fcc613366de1c4119d38a88debe2fdbca44fcaceba684cd19f97b)
(br 95
(pk 7 27 0x7b8c8f516747e6ce994d9c3da20d5b5ec863dff949442c679f8ed67551553681195182d7e13110cc9ccdc328fee47a68b605cb82e917c4f6bf40bb5a735462d89e4b570e297b7eafc777550767a7a6309a886e3316c869713a7efbd3721c67a38319edc29d37292c9fb789646d)
(pk 9 33 0x2d875de9d55edc48f0e779d546ed1175c4e83e69f776a53590cc37cab468c93e18a6610fddaf6e7dffc338f16f5643e98677e1b90e7ddaccdf17555a60b35086e21fc89367bf24cc84ace664f97ad58c9d96ce23360af8d5b70cf4dec8708a2dae9eb3dc74097c1a9a3219ff9746e16fc99a4e2dcb80125c430f9a437b2a8b65f27da6d95d2689c9713fce0c976989ab6875824188356937c53d3ada62dbf4cc336334df787a205f55f5633636b06c120cf99eb0df747c910cbef6553574ddbc154d50b6f66944830f5855a422d83e28da1f5b584b2c9f4ed11f75605b54cc3367479abba6ac5bf12da5a698dc6fc18be419aeb3f160804f1078cebe66f1d6637c345b6d37237dfe3fe7f759ee3efb0c35543317d899f833f14251947aeadbd126ced049f832830b24ebe997a37da6c34e269b54fb89db6accb8c3727734fb8b6b8c5f930c523b38ee8147dd1fa62fc9ae6be6db974be1baf5266cc7a4906d76f154bb9a3bca319cfe6f08df91fae385e1a65032e5d518c86eff33b5d243e1911430c485b5da69fd3717a673156d38a3b85eddb6a0ec34fd1e683b20c5e3b7862acb5f0ce530080be3a0c5a60dae6708a1866dc18acefdf9e57b29)))))
(br 186
(br 50
(br 109
(pk 9 30 0x19ec5dce1f13b8e1b76e697cce10e68280ad4bd1a1122d54cd0f1a78a675806f96b1921bfd073e45fbd6f0843514d3f0fbf5da9733fde4577f35865f71ceb3395486320f7f8dc421f33a0ec34dbb5ce1171c860f16bfcdebd2d987833e74c210f88b44276305379478a1a97754be3235111a9024efce6aa7ded360c2da1af4115e9bcce377e00734d4cf1e0d8bd1f4232ff4db9dc517d6f7e4f8bd9f97e74552fc5300c1b738059cad54914f8ae8302548847c1f1ae3986031ce36c1aa97f36306fc64720f0db1e82f154df1e0fa19ab8b3fda8d619697ba0a75824fb0caab73a0b3a12a41b4bd6b3d6046b218f0457dabcd7b30617cad3a8a66b33bfddac5c1e27d592475648d78a6c7b86b56be7b356841f7a06dee98c3bd13e792404d2bd03f3c9ac1a5c8ae3afcbddb16b562affd9856862389dab2290da6ff67c5a88f707b788b93f3f7)
(br 81
(pk 6 26 0x9c0adb6180b9a1b424099df99fda0f45afe19c90071e5fbfcc97e5968f3dab465ab8e029ed1c8666827b65b7dc43831ec4688b57715b56bd)
(br 112
(pk 7 30 0x1a710842f648e99a78649c1a2c2e5a6aa55663d9989d018cb781b8593fda34efd9e6fe38c3d3d5b0409b0d8334f6dbda51611156adce2d27c665b0d7a67b2aae2f7ab6f4d30d06e0db95fcd3bd3079eb31267487dee725e6cd3325699937ab169398725a9d362b6bf22b173284516c18cdab77cebf7af48331d7f6e45afb86aee7b76e6925b69a8f)
(pk 9 35 0x19806150b490dd0977471ee7502d383d8371c317ad7b0dd8340dfe98d3619aa1d5b049a4bc9f13889d66b191683db92459e33d37dc1602dddb2625ab7687b0b4e84dd560b95b219f6b076e5bc9014ac3759b0c9abecd3ab1e0dcee304c1594cb700c0f0cb5f0b41de29d2687a09e083fb9331ec05daea80f8287b9a336a59ed9a41f832070c9f3fc335f0f49a9b07b06c3320dfdc1b99a661327026b3cd2f93efb89d1c6a3fecd7c9d278f01b6cc956b4e8384c9f3fe3c641e434d999ef560cca8596366a17a6217fae2358f71dda09eac862711a267844d4198faff777dd9ac195723934ea75a3d542b76da41e51ed1cbf56ecdbf5fd664d34e5c9f16bde66eacb31b355d561b3d832d81f60eb464ea02df8f68316acc3266817ddef66ae21ebb49ad5afe921ba3ef45bddcff0d8bb9ad5a1b86af8fa75517fb068134ebf0ddb285532e5ff1c9fe193ef6018ea8317ecf7b2a83ceac1afe92018cdebb424af90c1e3620906f79ab4e01af7ee5119938977b0790dca01af4568b0ddef354e9071e2a8f45b6f))))
(br 58
(br 120
(pk 9 27 0x5bb4cccb6dd2df0dd52de4b6c0b6d8b40320d86ba556e5b2e5158cb4b065ed8999c0b5f6e74c8300ccebaea8be3702c83e999ccc5d6395b35cab31a0908c5b6813db9781b8644d7c83341492155c5bafa3bd82bbf09b342db6acc371eee99c673a5d2da378f05f43a62d61a29d662b33a3d3a13d5864b63db4c7b0ae3ebebf8471f4224bdce99b1e6999986331ac6d5a75339557f47a6c3ecd24fdc87a0bb6f4d37dc9c7b5e86de220ae21f811b77420de9559e0593af69b2f60edc8dbaa1e8758625f2bc5fe2ede958bfab02ecc6dacdec4cf1672f46e2d89c8113b6c8a1abd166cef6cf10a38176e4eacb25e2274123afe81aa9c0dc9d7abe0f996165ce93a037545a6736c4c36b693be2e559914ccb3957d3774bd3723f1e215526f0c42492052c9c01d99024dc93e240a3f836ada5b63cbed04421babcd17a35d5788ada6c300ddf568d60b5990dc56ecf0983c363b9de2fcd99caa435f8abfff787)
(br 160
(pk 8 26 0x478b6676d8662a6d9393ade49d5b099b860b6dfa637888cd937a1349e3cad4bddfe4f9fb8615dd7e13f96f6ad9a6732989c2647f6e59e2ad5a5863fc9997ff715c86ebc430971cf5eaeff324c70898d56c9ae284c5721c19fe0f35afcce9b31c85776ad1c6f8118d2c7c84450aec6752b0a898379d0aedc66b32fc4492ceea97a1bd5bfc0b494730525bd71335ab210de0442d38b2ae52e3e8aeb7137338048ffc734c3e9bc26095b9a5f9523fa5ccebd09fc896bd3186d716687df275ade3c756eaf437e2f6056f4841b49c5f7d6c84d79194e4b4d368123b0dd78add717b21bfc330b768b6272d)
(br 80
(pk 9 24 0xfb81a1bd5afc3874d5fc9d5ce6500d773eeaa428f21d9cc2bd2a0361d7ebbf747be49c3fc6c86d2d583c3e4d45b9ccff25b19c35c5554ebd4d90afcbec26143fdcbb1e77a040323fe6856950dd373a6c1669dd60b34964d1384c1a648fe81212fe0cd583454562766a5b0acdce2d8066560d777f9689d173a65dd0b56f71af5d647f7dca9df4c4a1c672132b0554e732adc4c130070ed58adf2c133dd34e2cd3c281084463c6cd9af5028f1fb75df1119f56a6e838aaeec39a7caf4ce3390a74437155abd0b45958670b870af34bbdd066fd7a221550a48f8ba6596865eaccd24de90c0854aa13206eb6527049d5f9559a01b963d2c8f216f19c8f38bb92cb19621654ff7a4dafd5a67109962243c1c453a5a4441f36eeb36119465bd2feeb799b6e0452d77553d96ba673a87c83bbeacd6e1610a1fd96b72a8ca2c1f47f329dc67549d35f7b)
(pk 9 29 0x3561a0a132954eb7b37a3c4e5dfe4026cbf4b45571c5bbf8cd7b8106c87bad3210ee532f7040197b8e2598a35f544bbf30f4d027dc8310e0a2db919626e0140aceebd97abc992e3fe3d8dc7b5e8179ad940e0cd5af5df48725e0226ed59abf96730dbc0f760eb5bf4dd500c9a01598ab9ccecd2d801fc9830dc696fab272e8f70ed37dcb48718acd5b516278f2ccf9ba06de984bf867559ab4eb2f50afc21bd01a2dec00dd45b79fe372f40367069397e1b2d9f2c7f4397ffa8b0d008569627cd13fa1ef5fec2b69bc4f1e5d6ac839500dce015bb0bfd8359bee32986c026340b07761cce2d89cb705e3a8d77e7ce6b097cde2d238be3722ff47b422ff05e678fbb9c5305e2ae28f79a27211ef08ab968376333757417a05236832c08cadc5584def6bbb56d35b5f3fa1be057c3178e8ff244386ddad9c3698823d905ee386a7461bdbd447c3acf057e322d99dfe3d8dc47b4d14c034e95afc3a20bfd83598b65f0f49a2d33966d5af45b2fc391eb2c2b38b9ac1b3c9a21d5acc5ce0e0bcb3305e8fc33397dabbb9944fe213))))
(br 74
(br 120
(pk 8 26 0x6661e6a04cab3258663674d7ec35f17e042bcd45acc1057eda4bd6d8f7b35125eda66ad59ffb63dc5865d54e8f754657f1ed5a1f7bc7b8107857f7bd07f0cd9a962d5fcea12dee483de2fb866db7a0dbb8c860d111ec06d39763cd5779d0cfb40d2f865d6de8e4b6844be36437683a81d581fbdcf352298bd5f0d2f605acbd0fb0c6cbdcf2b4079a3125ee68793a81498b03f7a6401bc4566b1e16662deff99aba66d99a8de1c92ce3122ff4eb49f5d7687a54453bf7dd7586d95fda700c72edc225b356d1967b0aa97e0f1999c365b)
(br 117
(pk 5 16 0x1b60bf0f82f13e376cd049d41baaae360805e374b6b386ef65512fe4dbb7)
(br 160
(pk 8 28 0xcd0d92d6430799a8516ff60d7e2d856cec33537b088457022efdf4d77089d4c3470dc2e5b601ba77d7546bd933b0c849d47921d0cb33cfc1d2a5d2b6f6040ea10064e98d3217f158dbfa6ac765c099dc753736d0a3f8d6ba4095f11861baeceb4ee26a618f54fb7974f13792d14df77fa6c869fece086743161974cd3c333e17b34dc7079bc863ddfbfd9a1e93436ed1bee22d99ccc2a0d8710e999c3771db62d9bedc3b2d08fa7560aa46b21491d4ce1f47f4bc436e6f2dd1da61d60d05e69adf08978da43097262c0b36db916a59d4b6505e8bc330f1c0d5fa4acccacd2cb47f0e8ccd3c32695f9)
(pk 8 27 0x16e19f57f22a6b60cf96f653356b8c39f2d5a1f722591cd61afbb4cf943b4ee8ab065a66c09861be21e29d6137ddad317bd0e994ca9c55f2b4ae62eeae0d97ebe91eae4f50690bc2bdb73c5f67befad97b8beb34e46967b171be3e91ee97d095247f3360557220cdffd0cd6b1b197f86e35deadc6b1a47074e442f433f89da0bfe4cf8b7b036960faf91ff73752dfe6f598b5845f5d2474dd57b5fc4b8a64fc061d46a7c492f82e1c22c28bfb9a84376ee1ab724fa53c3b579a6990e54c927cdf7a2d5dcd5770632db9545b175ed9c43bee6f4900e749d4b2774d52432ee112d37e76c10682f1f2bbbfdf72ef7f6cce80bcd4de1ad31eda68b126751fcd4df740df93d9961db0ca4d314de2d954837dc66b6a1337052f21fc454b9))))
(br 107
(pk 0 0 0x0)
(br 66
(br 160
(pk 8 27 0x30f090a0e4fc05028b22c44c3f71589f4c753326bb45b33b35ab479a9d5d6f34c6c5cd6473373dc715c059fd5a3ac583c862a42d33dbfc7159a8b21b56e3ab41f75fec30dbaa5b1afee5688d1055ed1f711893aba783336fe22cbd9266c7ba0bda53b4c1f0ae3cc6eaa6c365960a02dfccdc183f9e66d10268f61bd6cf45baa4dd4e6b5036f486115fd164d511ef34041b0d319ac869bd581fa25b0148a09dfb0402bf9397e5fdac437bf787)
(br 120
(pk 9 23 0x11e69a5ec2156da97e531dd021d4fcd30dafbaa8f3aace16905ec3334efcbd2ee859e7a96d0f08bd96636390d40b568fba613da3c55a833bf1306c268f6ac3ac3754c710346e75735a81b9a05eaee855672e86f7e35c7a4a6ecc19b5636c499a1b06c2f723127556d1b55c2d990645b1b4d91cd6bb84b318f3dab6e435a6018c87d1bf0db3dab1c96d1a2db9ed587866ab9673f06ffcc3f723f9ab61195f75c845a6bd5dc543a3d33c16ffccc92334bc5ac3239af34cdd58ffcf1b7dc0e85b0af8c83c5422bded28ceafcbecf33e4a3c54a28328c0e68e442c48ae0deb5d7232fbbfc5a115eb4c9c5e8d088bf5eb5e6944cb06dfc7722fb464723d8797a6a8409e68c86a497c6bff16f3dab22c2b5f98aff16c0fe5f4eada21d9472f4d2b35fcbebfcd16d6d9b176fd9edca53b5627354d8b6c64d97b7efffb99e30ecef4be32d5868d616596479dd077dda6111b87)
(pk 8 29 0x2ee6b3c55660b16cd58d9adce32c20190ed487a21b9957e15b0c1b0b0ad3b7b5c7294d5c6bb6633d085a2986f6d16d43fe05df97a1b8d0cf9eea6b40966dc8758bbfc85165e8f9ea818f7540dd9cc836cf478b6ddc316acc65fe81239af565b414cb30b2cb7557cca5ea7c05aef5c8ad5ba6138db4c492fbb84428f6a59d17b139ab37236bf1cbb4645b33ffcc4976749f1ee8837a68f351689d02660d10c3995ce2771cd6321bb061bbf8676ad660d85966837b02c66b362405db4343d26b346ec2754b53a3da7c7b6abf8371f77)))
(pk 8 27 0x1b62b7acc4acd86dc8ce5ac1156123fcddc4e32fdcbeb72dabd8f0bf7ac1c387edc58ba04ea6b927c9393e67e192cf91239abafd27c686664ca0f0885f12c6f6d6e624cab6b0c7d19cd90ffe6786d2e5b3e6ee5b63f5637375d520ceb5fb06c13be93e8a760be88eb947badf743b5099177524efaef9d609e0ccdb361fc9ab3392d7e7508989fb875fcb3d866246c83a4929c5b4b0d999824dc13419f79fb08056e04cce898402278f1ab47c3ee4bb773e4f9fbaddf7d6c93fb65d0dbfba5baaff678bb3b7109a045b33805b912c448f0e330cc9f33d11768c7b09b76e6dddcc51026ba24b2ec7b517ff92bef))))))
(br 194
(br 58
(pk 9 28 0x1bb6c5582d9752ee3e5de3c97b68543d3d1de96fb9ad268724c961f43dd0ee39367421510ff87d1e4b4bb5633271ec375dfc4f90fa182a0a1340b08b947a1dda2733ae90df2216f1121dab9224c96b6b05e2f62a92f9c183da59f3745aad61dddf760c6667b5eda5b65c16dba38661c879301444ff2f8aaee330ac16df1fff719938db938f612eead2ee65fe4b99e9aa84bbb86e92ff60fdea311e4e5506bd8bf775b49af1408db0f82c151e0f5dcdbfd016045d05cf05c84f0277828dcdb6325c6a10ef273dc9b092e6635a3cba8e9322584c633d735fe4108f91d02e2a8e1ceb67ad6dda9fcc66fa33079d51eb77c99dafab19f5993fead1f0ef9155dedf01b0fb278de51e3dddd84fdf90dc2ad6ad92217cb3c66f11b3f24fefcd33dae0f87914867573b0a6dfa6315a8c64caff6190ff2679980b6e66fbc67b3e0cc1a586ff9612f90b5d4632d5a1c0ba65b)
(br 156
(pk 7 26 0x8a333283c5afd3d8c6376d9d5c9a6f7cb4f26116996d3786299d75a67bf90dccf1f037db4335ea6ee06e3a8fb9eeeba694335a8a1cc6ed06e02a19ded2a2769954b5cc67b932ee227c96f649d2774cbe875489d6d510f908b4d5d727b319370774f6ad678e4f74983c8ac2fb8b90ddfa1333ccd1e3ddddf2ed017944da93ab9caef31e69ae8f97)
(br 82
(pk 8 38 0xf993d588e11e8be5863d86b3697dc871b6848a930e81155b52e017d1353acddd3ad073bd266721f5ca31e43ce90f67ab2ebe5a7cf36c3cd79a3243ff9a52ccf357f71516db8f5e6f392e223df9a9f83c644e5f1b87bf37e4b6668d792ad7bd3a3916c93facfa6ccd426719d5927fe7bc3ca34633ffc6e66a59abb704def24e3d86cf9d736d7dd46c24b6a6613fb60dfbe0c5b5e25f926b49adf69dff77)
(br 190
(pk 0 0 0x0)
(br 66
(pk 9 33 0x4da10fa3d3aa29fb9d7f7ac167edd03fefd5bfe1d4632d733dadda66e0c54be47938f6086eeaf3584be6bf7003933dffe6643bfc87fb8cdaf527bd0d6d10e1fd7338a9144e9b49bf437198d9365eca2666b02c6eb7f359ee760c690c65ff240d7bbb8ff7b4943e99ef6ada6c1a496c1f6da6b408c63324c349c3732afe674099a3f443efdd523bb8a1d4f75fe4c932deb835a5df6799552e2cd883a53b94d46a05a5ab156159b3c722d98c5724a29bf785b321b9a284b696dae677dc5af7878ed931ddf71587ffc0fb75eb478eeed4d8fa748aa93dcc6979a46e33f34bfc91a1f43ff717116c77cdf799a930f03e9d76b3d3fa131b5d254dc1e839af560dffc661c21cd10e7b9c16453199d25ef0786e81617f9257c663b8cbdb4cf79acc6d71135c85fef787b7705)
(pk 8 30 0x5621078f82bf484d7358374b34b35c84bea322b5887ee6de0c230e36c9107acda61e3c1fb7d6e32438dccd0787c224b19337eec1f681bc96735ccc93fe02951257d94db21bb06a31907bfc5caa4417e90b4f6d36c375dd8354b79ab0dd0c19d1b06bbe984b4399ddac26f19db21edf54b4c5486fff91774f56e3e90f9f7dc66c1bb50a49759a960f37b3d3f86e11518cbfc8667f78de8759b5cc374876a5b5daf9330cf563ff07a65b))))))
(br 182
(pk 0 0 0x0)
(br 210
(br 82
(pk 8 31 0x24a1dfe7786666834bad7cd1584e1c25de84dee43997f83ed6cf866cdb732eac87e73363d7c77bfda8d5ab2d93d4918bf22f8ceee1949f79ab1ee3153dd597d6f8ce560184d7a1135b9d879a8f25c3926661bbfcfbdb84b27b1e87d5b0b042744cd4391f444fa3d2fefdb13d8f21f3efbb53ff0633dddfa5d3ee5f199ab8feb92cb341137609df5f29d69eda8466c799fbbaa4f9fbaa85ea4d0eac37159dc66700c0ffdffccd6a6accc1b7de7a6debaef3f032ddd5a8c5b0ddfebb9ab3533288dc960df7f1)
(br 120
(pk 8 28 0x5aa492699d11e4d1ee708b4e6b7de1c1f4b12cfa0d6b9997f9f9ae7de1dde55cd148be7af347f5da4c728dbec3b17754ea66e184a63649264d3621cb3cd148ad7d26ef3c5658be4bfb81f25b586cfc6655bd17b9a3721fde0d17e6c22d59abdebbe99a577430970e26e4bd99d7732153ae454d869659ea05fdc377ad241da99a22f7954fba18966467da43826fae1bcd2d9362de1)
(br 160
(pk 7 26 0x5ecbd830dc1fbbb3487a3ba0fa290e5b338e5fe0fb593d4717ad5c3f892f3324334dcfd7a8efbae23db5903106d4ea05fc896d3bbadc372f5bc25e69c8bd71e6ddf1cb17fd3357a6643f693664bbb399a2238f37fe2596c4dbde0d08818b616ccd0c2daee1b3515a3e1b76a4deadd9a67c21c90e8e2d872d6c1b09c7337ddfe6a3dbe4d5f7198ce99bddf9d)
(br 70
(pk 8 25 0x3ee7b66aeada06d7f51b6d75862981f8a6453b68d5d59868d3f6dbd9b7fe3d8dc3d5f27efb80c69af8cc3147a2db356d16b569f0be1b00d75efaa05fc9d5c33e42fdd059aaf6c22d4a76da7ece30814eeadf339957715a8c3ecd199543a1e8529af9746e66fcbb53a2fed8b63ce3b7844326f1b359a76da7f2627c33d3018bee3c7975eaf63d90af79c5a24b7ff91fab06d0c7b0b1ab6f4187a5e8ddda5516d9a67ca669b5)
(br 50
(pk 7 20 0xfd98f7ab5dcbd6f4e9dc643498f65643c924c932b5b90c5a0b6735125bcf61f0f53a9378b29998065baa97a5576a48dc5b0d596f3ed3f9126437b4e8b4aabb9a8cc4195be63c92fb9f22b5bbc5fa84bd6b7690fc72dc4487019ab1a7ca4f0cb34f835aaee1b90f1e33cd)
(pk 9 35 0x699ae6bc99bedabfdcbb5aeab17424b1ca8c2b1dea39b1c8d95a3507537359215ff9f726e78b58cb4c3bab7399b1f0e4371d770cb61b29baa4f8c567c9649065eda74ca6db7b4c7735755f742a32f7f425a776d873418bb72661e39abf136de2d7419e20260bc514cab9ac02ae36714bdf71976dba3227c65273f7f8653b6b6c02a32590edb2100adb3a4398aea9ac94fd859c6dadacf9951ed305b5dcee3dd5992cde11518c8c53f5e29b1962ea3329a1f6c775690ece6da1da6977a2eedddcd3ff03e346e7dcb6b565d6f6be0bd9f935f11de286f608775e21bc386f0893e2d0dc64d58bc3b4c5f1f4792c87424332edf68645ebdb345a6a9e86e06ebe673537b4e1de23df557f9269cd8ce56435d76e0c8f55065bd8675f3bc02c34edd1ef721eeef8974b53d329e9beebfa8dda6619b4cfb9ecc49a9959f73a3f6c56a92a80660bd9edcb70aad61ad3a4d365de4eda8c49a14d9de1b2a8cada317f45df65a186743da34aae99a7c71bd83ff0675ddb42979064371dec9352c1f921cceba4b5b4f9d371d3f2fbc4d4665b))))))
(pk 8 22 0xed92ad259aeef51bae43ea94bb6cd625a485b0cf0e838874f275627c3f35ce43bde93357446d8343b061b089157aa99d7e99c8eb7d3f6e5c57884efc6ac96ebbb9ab16b06bbff8267bffd83518277ed775cb6d773592da8bad5b6275e8cd6fa5c3f78b7e9707fbc43ab1f3ab1b1efbf758bbab5f3e6ef1e769a703f9ab732a8c662b24d39de436feac0cc6c22c1b85e135d13a8e5ccd10c9f796dbb8a2f9d5b1210c3bdece25a43af6fca2d5e3f7))))))))))))),
(br 161
(br 114
(pk 8 35 0x620faa12aa95f9db065ac34389b8567acd1c69fae8ee159321979413ac29c26241a049281855a41566b5da73b936140aaef679fd9276f9e66390ef6bf61694f04b24049f6627b3435271e606330690a057f4dae89eff7db5fcd0e0dcf19b4a4c939a3b938f69319217dafc4c63f2479fe5a60d3e463069b57e294f52575267691b044f6e9d6bc9143d49906291dd8254cff34c0c27870993487fb05136f320c5ad248b220ae120c3d22d6965ed820f7686bec4e09ffcc4ca11c19e7f207bceccf327b0626409ed3e4fc77ae61918ad1ac0c3b872b50e1a6065961323af7416e4546d733d3)
(br 184
(pk 9 26 0x1a62279cefb238769e69f9ff986464fae9e69679eb9e6ce7fe787683b03593062731b4c594b67845cc0df27ff339844fe661918c4a44dba4f8b2965fccec0ce6570ce79fdb98c0dae83b3d36fb32266678ff4c15cbe4613809e6d31a3999fe6967fa6985fe733b063ff96983a6c441d529fd794aff39a4613b4d81a6d08a6d3e48d649cf5f9660409249adb21aba4b5fd7ed731b4ef354ace91818e662363c1572c7731acc1ec1995ccce2d6ca6d069bf264960d7f6998df515d9ebf4bd26ff40c384b3b20c606ad05a6c3456f4c921e27097d9a55d7f89d64ffd26993478270e7889d26872583ce092b658df3c7ec4177d0511cfbc3fe6b5d22e4f92caed208b1db263016fe78928ec56ca6e27e57c2fa95a933c3c2beb93c38c134a3e9156f98c96d31cc8a4b3593d7e658398e7fcdb2222ebac8961573330d1a73d831cfec569b53675856ce4bc56cec9b451bec086c913c96b7cff731db10f1116bb988ba58f0ee4c4db1e4a97b4a69240c9f04fc4928bb4d6fa059f877b)
(br 180
(br 254
(pk 7 24 0x7ca6d40bd5c427d55c9d46b908193f85c40cfafaaf28302f3690bc9ef70b256d5cf107f2ae5d6919cb6327fd91a49f968f19b177ab98a0d790fdf63dc7cd3452ae53441ecae834794b1161c7b013ad12d71d69e8049a9fd4dce69b6a43e8f221f934126d213abea4f62e8f7ab8df449140bbbe87e72fc4eb11d8d230f35241)
(pk 9 33 0x2aff32a7f69159880bc1e9782c2d67164cc1213a7857298c496f34987a411072d8721e3df612a7bfdb6c34f594c8936cafc8ead98cc96c332bcc41bbe8969b8eb30c9e5e1fa3df6682b7dcc6db29989d615448c5418257947b053d2687e77d5377da1c96840f2c66779a3c564567173268f32a3ca24ab854687efb43f887d152900485e639a594eba04f9a1ac19121167a1c56834f86663230ead990a9b8b3864e1e58199dae0b7685469e7b6c2a31cc249f0f583149357441c7a1d2305062c124565d64f89c84543367a0d0e1118c1c3c906f5167cc13a258b89bbe52f60a7a107f22959852e6d754ed93e08f987c1e94e229e5f7832466062a96bba6151e5ce271ae56b61e4b3a552206eb08340d0bc9e089be0b5120ba7ae742873c4553443b4f4c8c75fd9233998db247151fdab89317973cd6999e67b983c2205f35fe930d2a8319d3d7591e478c8a4d04eb7369a4d88961c3cfd90aebd86380a894f5a67b4da60d3c95d663153b))
(br 84
(pk 9 25 0xf69607b9a4d9e79206ed15cc3fe1a7d6fd3d1a4ad37c65a727afe9453a6164357eed678ae5c9030f3417804523eaa80a4fc6d05538a9f457b570afb22cc7d050091eaa2979a240d23eeb09074b398f26710e687cb2572780a438040a5ca51674e3061f2c99c792b87e4fd9696319b1e1ad3190aeaad24d49b64d3059197ec1bb466932c8a8aecd678a5b6f3699285c606cf0a93d2c35a61961068280be237c9e9455c8cb19298a8c9f00888e79a2a92ff9b605f4e462781534db26b4c5b0e7f856f618a359b1e47ab4b3a6a40cd4b4b0bd97e9e3dac91ec0c7b62f934e46669c4e9ff93442592d0df2799ef9439819ad7ea93ac9fa5fe918049a3dc789ebf45c6d175efcc879304bd2a979acc83e178bd99e303d3a6454987e4f268863c2225b133fe4c27bff4482a8445ffd9a3360cc0cca84b20be369d6d90caae9198cd35266bccdf01f509ae7f5fe9f934c985588edd31e4fe594510bd9c53cd4a63f7312f00ce675b6b97b1fe4bcf332ebab9cff624d43a3d27f7cb)
(pk 9 28 0x27f0e4af6d702bfc9a2910ec0c952627ffa7f4f57e49eb9d8976c37c9e449858667a2564d7329eb96c6d4fe81d3103f918319afe1115d9e7d30633d71dd020f49b99a4c1a51f4774983e463d80e3afa4d63ea6c760131c774f5cb4da250f3960b9a7993c667348c0b460293fb43db062d5fa7a7a4d6dbe45769879591375c7739a46931a13c81b4e37ea5f6730fca93ea6d2a8ca7f49a047715ed5c85d61ddf2d23ade3074b733380a1c6e6f633b12a7fc78c3731ccb96992fe796c11a4d733d0fb3f0abe73e7fa68a4259fc043259609129e3da0484773d5a6a33e5120567e1c4b69f988f3e9e413ff9417a5478773cb4a1d5442735fafef30fab234699ec1e6b12cc1b34f7fe8f26988450e79fc805122241fc62f2c790d3e58e7ce087e292bad5c979a6e6c259738048391ee64e25f93106bd8f70241d54ce2ff9ba41b0e67f2c3ca7b18648435ffb22c863cf0d26dd28939934bfa7ad5c844df4e72db2cd21dec2e83)))))
(br 143
(br 151
(br 120
(pk 8 26 0x27495152f8b695f923815fc27594d81fa709f049a0dbfc7324b8e1856a27626946465f9db509d2c35c5c791fcb2884cd456ba4d152cc9c769b5fdfe72efcb2217c09171e4da8f1db9974f7cf1f28b6c9a3b871231320c3e454da870b31677b25d4a722afc764d4f75c5541d5a0b5e47769d822b15099cdae526c8ba4e2cbde55ff164770320c1fd2c31eed2a2ff839a9d83258ec9a595fa3da85927cf12d29ceb354da974fcab8a84c8373438d)
(br 160
(pk 9 29 0x38922e41aeda75fcf712f48d49484eb67da9da71ca3cb239dbae9cc77db34e4e13a5a1c73cf8b2d4478f1cc58d5b23962e2b62b39baa8bb8935389676ec6873c50f5d2bbb30b66323af2e2566ad2cb4c9026c647499726c4fe03fa54bb662e4ff855cb18d291ce04737c879631b02b276ce68b1a9d8eeb323a6c311bff1f34b4e13289feb5b9263fe92c9b8cc7160d4ab318c6cff40d2e4981f331fc8919be4262c9f4526771269e8aae56b626cda3c8e9b4021e55566c2816d86d2e4b526938a943f7e274c8d12eb50d2ec82014f51d846b070883411e2445a10d1e5c540a48044376620099bcc3bad1d07895f99c8be2b9a3af24e5d881d1bf976255bd1d2171617938ae5858baf2d4ee2427115fafe5ff72d29109e5e25494ba2c136304c44cffcc39161cb1a5c8ea9164ccf73ac2b2f22d3436d230d23f50549e2986316297d444459569bf9b6d30e217c085452731050e3331bc434b22bc91fcf)
(br 165
(pk 8 21 0x229232a1be3efc9a67f07dab664924ae493309bcc832b8ca8b90fceb735ba6cd2266b438ecd5afcb1e693a43e79f2d3f8cd29f2841fb48cc843f2e1836b73799e1787d3f2178ec8466839eafae48e6c962c359fc7345a2afc84f51a0f88ba94a41a5c4bcb10cd917849d8f0d9cbd23ed22b814f83350d6c9144186b64e5524726db7c39158b4f44b664fe86493ab310ca710a2dd6e59153dd71830987c6faa67fbf0aa7e428b8122c474abf079a3a41b1e7cb58ad9f3ae28f98830dff92ad94a719c918cfd03c5db)
(br 100
(pk 8 27 0x27394fd9f618ccfa6a2a1aca74251b7cce51b331c588544d393bccce832882dd131e95b9a89814df216f0d3f31cbc3542e5b5d52a6e31c5a53b3e2b2c8832728a5bdc78c8c02675b9a92dd625c09e22a9fe13108e451be40caa6d215d48c0fe0f2c635b294ea9458c74bc8b1a41acc0207f3ec91b8d3fbeabf69c3f0208d8b0af49033dc796120cfa3baad9a796ab9549161a40c0fe3c8b7e2d90364cda0d9f833312d8ad36b64f7973665ed734a4b1f1492205a58cb2fa86b25031dc570afcb03e6d48caaa4efa94e9f9d6d70a8d459a4962b6135964c4e334898f82b5b91552631659009aa464e93b087cec1662c698c84f54bcc5cb4d92c8bb5ce2df87cce211b8f)
(pk 9 31 0x20c7192c1ce7ddb649de722f060b4539825635e2c6fa6938560275afe09e74c637c3ebf00c787a0064f866504b5fcb67ab060182c8e1f678964e598b32b0cec521320ff216f773a5bfc84d872317e57a4b71ae3d7e3dc9dc484f8b88bd51ac2983c6b472748ba43e16d2c91a2e41f3e890748c52d74b8162b16d2cf1f838eec2d9a52a7e4721784e769184e417c9942b13a74414b0b68b84e562c2609d35a452e252523155ddb87f741a496367a4ce99d864b22dac93b21f116353492638a718e6c7bd99399ebac463873ac1f2916748bb1acf11cd665017805666705d0fd5a230c6c8c5b90634ac3678a34d6974d8b3a75c7158c8aa96b8fa42f15c7748c964d15a1efcc322eec96d2e25250edb568adb2846315e11090ec6260982ab18d4ffcc963b8c72e4d0087dc0c1b232071e18f3db21f816a1f4022bcb)))))
(br 141
(br 160
(pk 8 22 0x2cc327281258ccb23bae845ff0f2758c3e4f09f9b8c98d7f4bd49fe3919bf072362c87916b8b1715cb37ad03c7c6342d323afd281e33d1197fe94988a2110bfda76a78b31ca3a5a64f4a34a28b36b1929099feb6d4e6c899171a010fb083ec4634f1eb6622ff892c6361d9910df8cdc335a364bee8562ce627409093d841bff0facc81bfd32e869cc8a47618f5d35c472c7f7fab5071d80464437e2bd22206a4d7e0f0fb539976db9698cf84f04f1dbba02f28a2d1734d75269766e434922eff26aec5b661d93c6c274b87)
(br 105
(pk 9 29 0x164bc879653d2f1f4ab89148b7aab40f39164ecc76c8cf92271bebc8ee4545bdd2e5961532f2272d944922e7956dc6790f220f1da1238f52e87223dba103fc89645c6ad9d69c3e09bcd74547ae2e799e94b76b8d994591586d6e4a657146fc93a0968d06ccf33edcb70b06c0d8e417cfb7c35d96f241e3322d94678d0fb174b9135c964132086556774c75fc6749756f021662d824b66e3b48d67444f1675efc9784b276d4516cdc4b2e1c990d53d1218ca3b493b5a2fd95d964b9cc560f22f5c66cafc8ad2d52dd665c66448a6591634b7599883c679e39a8a441a4e195b93896744c88f4cad3863cf96a20d8689c8bb6d2ea28a5bfe04de4645d74b2e892397977e4ca3dc1e84421325ae8fa3b9548b6e811dc385969d725afc6aec5d7f67965ae384651ee4e24f31d5ae4efae82977d52315894d5265b740a5e317a9d5660dbf035ee6572c3e4f3a8cd11efa45a05c3b0976b4c29786908edb237c775c5fead1598e651c885c52184d8c63a267a7afc09e1872ca290ec7ead21991b11)
(br 100
(pk 8 21 0x7afd66cf9029e5648907a25bb3946df19d46b8ca23e116eb15bf6ecfa5e010d946d5718a585743e22b1cf068fccf088fbeb2964523465b753722ee2752a48d861ba4a20b5d52fa43f1c8ad6e2627fa49e77d0fd2e92015984ccea2962101a85faef309f8a6d48fe4f96ba89981b5fb5d53234b9278aa6ee59d618a8318a889b370f5b732c5971b3198b7cf1d8d01ebfa3a43fff)
(pk 9 31 0x2880f4a73288dd14b9c8b8c86c2a319d9452db803b7d7e5920fae6b89d2214809ae961f9076b89c1e565fa7646458775ba5bb0446507d21538a238c1c9d2356b487ec32473c09c683cec0216e4e45c22bf1a0b35c3c270d111e57f31b8a9d0f32a5ebf40b487f748b91f982759673cecc2619529749d79323231049127444efad2b30fdd84eb7c319f09ce22fcd64ea89c68ce8a088360e597bafe89ae0e3365f987f6edb29164657931d86295d4959a8b6c3f1b4f35c31dba5f91160daec5622cf0946a28b3a44b243ff30cb3cb9073320e016225923bacfb0cc6136a71da0e1b2ac383620fe629313e44db245cf945dd8c4b8c1e6db0f22978c64648d9edc037f26fa465c6fca829cbebaad90546c9e43117970f2341e738fb16ae326d1f6df30afa8a5fe9a22fa7630d2e8a676d87e2a294bc8bb084c15e727a2c1a8bd103d88362733a5ed766e39d4e652140b4bad968e29387e420f33b087636ad06d8afda73c0dcf0da8afdb932c381ebf32b3ccc8723adcf735b9ccad915b3c5a1bb3ff))))
(br 156
(br 165
(pk 7 23 0x4be795d82547923887c8ba5d15ce1f8dfa2d715b1ef7e8769054ea9357b8aef79eabf06ff175cc8263572e8e0c1b2b796c71cb32724b8f56789cc8d0ca797e21d9f48c5ac6463ae2721c4e3463f31e172f7b659e34f3d3f269adce2e5ef6c86cba1)
(pk 9 29 0x13b525cf358cc2609fcd77446b2325be4633b0f9d5d2352b016d63c638704d951c95c0d368df25b1fc7d15da5b2ad12d48e43ebb439099016c675491cf2938a3b5d3bea9b8f3ae138b25ba1cf25c7c43a44b7f0d8ac69a30e549520dafa8ae3b82ebb4a6435691d8a4561f2a4cbeac68903f1ab26387cc47935b186d5a0b8e4879715b7d4cf2b864cb5ff8a0ad2e504cab7e1e5ec21e66fb1b5f29794e91903d7d305700ec8a5aecf43323ce5d0acb8ef961ab482c3e34573ad2f4e93585e68f73b961e529f5cb4ce191289d743ebf1449d790f99c673fcc1a2c86992dc0327136eb08d6b7eab50c958976b1cb9c56d2c22b65a1c5448d512ceb844e7ae2ad0d60d66ba971e61c139c8572976b28dfca3a57e1cb38d61cf3331e9e31a1d664569cce69d64eb5d8f269599aa3e636864830fd715d2caad9148ec6d240c7d1e4873c54e9efc325709ed44fcf15c8e2a59e2944596a879710e1caa4cb19352ebf98e8f1b0ad838d206fa908ae471e5284b6a42452df78f3595d922eaa5e0da24d158a461b5d31ac7856cf325faeb39912c9293464674498e4641cce0d4b5d16a3c6c6b0ed705))
(br 166
(br 160
(pk 8 29 0x1995691455a5715bfc7bcbaea2441b3f3f9df54dd29ceb03c4498c8bb041b45caea4c1f444d0e4b83d0ecfadf1bf76026c6571a4d0c6972b2404d8d24ae83aad934d50eff49b4a061519ef7258b5751281206cf8ee733e8ecff25f3fe4b898d64418644d27b2697c8d6ecc6946911339a92e9cdb12cd36aab8c6be226434386a89ddb044b3519e1c4e13dd9042abbcf8411f5a496cffc9a769ac8b8950aff98857e41b74d4e666703d8d290fe0d134d01fc94ec9dfecf41db263608ac971304f0d1e13bdd2f2ef3ef10565426161e934cff916a1c2a965dea70d534540cbbb2ba62d159d8c6bb67035a844c3276368ac1f772216b3ec25d13339ee42f1569db6e6198bbbf8ab4e34bba4bb0f338cf1adb874b8cf26d933ec6778b)
(pk 9 26 0x262ed7ed4609cd9ed49c5db541872ba9eeb855afb65bfc83cd943072d44c6977964da8906c90c18d473dc32ac93afc36e58344e1b094c4f9e737cb5db2646088922ad2c855aa4b645af96be904e1c7596ff2435d864ab10832a0d130f128c12a44b0c5a876b8567a9fc593de5b4e5054dde2436122f64ef4c34c6be59f32b098ed96932515b93926e934ccce5b8b460d1619db8372f0f74d3ac28380fd32d2a7ca6834130f73a4834b88793b987b4d2e20d948b9ce342be09d672d0c3f0ac58861b46e74d7e75bdc9a2da28f36e1cb734c9c05e8715b504be5d7ee5af260c9cab49243d8493825c44e933dd30afcb3f7636c1e1bd341d0e5f86edcf9f5736e5e3522edc1ee74bcdf09cb48bcf934f95bb99cb1f8cd88277a86d83d91772ecfa3d0e62c2b7cd4e6db0568b08990daf3f22c6462ce7a664796761c83c5a6567ff09792ec2b7458897ed4a837c4418b49f4db2e70799e1dd065932811d33972dcd1e08b109ce6c11644ed51e396cc90b26573670af0e72e538550ff20dcf8773b63))
(br 171
(br 106
(pk 6 24 0x6cf7077271ad372d3b74d51f5572753591c5c515b089ee2b9046fecf4f18ca8347e13964575115238ee43f783fa423dfcac07f3e8ffa4cbb8702e1dce4f72c99)
(pk 9 31 0xe5ff8b96b928aecf84d7f33a5c45ee3fe75229a2a0e6a7fb28cbaad7a24d5488eba5db8a0ecf937de632ebcc649aa20a4bd3cd3f907c6809e9a30e18e1e4c47195906d747b9efffa38432ff1ac3809ef33c3cb22b2449e1ad7333fdcee59fea3a52f19866ce0b5fc2aa27ba5d7f4703f98c349a593fcc9cb31b5da7f29d27a1edc6a32674b011655d2adb799d6e2b3e134fc02b30ae1244968399cff3dcd60569cc64f7552e838cb061b54d14986965ae6ae68f3060f4e9ef4f3de34c17c98dee397024d4e959fe4f19869be67c0200b3ae98cf79be1cf3f29d23259fe567f0f78fbe6f36ae03ffdef0a73de77305233095050aa75231998c350c2abba60099d830d0c7e745a8ce0d69b55fcc6b248d74b8b52476fb04a91a1961799ae980a333f0a9993bf3764e41cff72c6c64b748da6325bfc9c87b8e457fe3eba008c9b7ef23edc7bb12b7c7d8721d2681196a1efff830ce3ebfbe5aeba41fdeb23fedcb767330738166e7bb9c3f1ca6c0fe37dae4d7bc97fcf7e78a57f499643c5907b1b1))
(br 186
(br 111
(pk 8 25 0x9d652e4b0db5a0e35cf0726a9ecf4ba28d7cb47afe472de1df267248d69faee72e2459b07cc8b8a78785a66099234e8fd7915a0e48fe584c3820987e7e4d15057e6dc1b69999f25a1c9067aa2952928b26e438b4dbb741c654404975bb5ff24b4c629a7e2352ac65d1867fa66343f8c6d4ec8719c02c7fa2395d18f539453d0775b28a292c15a2928f04d8c6c0db1968ce27245240fcf31cf769ac9ff366bef)
(pk 9 26 0xf3632ea2a7e91a7f01f82650566e331aa5a33de783a602b4cca5cb7698f95be94f048b33ff1e7235bae2ba337c957bb275e663ad72e48ca5ccaf789e8189b3f4d89a6603d2dadfe455ba3cac0525eecee2eadc5ac32599675a63330d77f201f3b16595bc8c771a798ee0f195e46fbc4d9655c81b9633135e3f2830aeb8c1f1e634b7ba4b1689bb58c834ada620e7ed4ff53727f0cca236ed710f80b4dca3230165e4d068ccb5f21c7b716029dc1a640782f2c35c58ccb2c64fd6e33d12e8d1374b9352fcf06a584eede531692c0a568899c9a294c0f0d1960d7f1c660aca88ac6697268c7ef4195ac19ac0b84a8544bf34fc3eba07f6d93b7635aeb518a25c8c044f15c98e9fc16a7bd5f37357f8ae2e5e622dd8ee0ae47960f2d691dd00f91ab4b24722aeee26ba903fde34e2dffa47fe9a742ad32f03c9f3c1e75c574fe75b3767bfdf534e5caa5ef33c360fe3e1dc37c9d5f49d051761c49ad9ea1fdd8b0d917a485e6459bdfc4e93ac862d499b93fc5fbc4d699673c684ea0fe716a2c23b8e3154fe4f0db96016318c9ed2b705daeff0d9a634c85fd3d165db658c98c172341fc413040ffe259f323fa4687f7bf8a7613))
(pk 8 29 0x1dacffcf754b06bea4b5ca91a7ab9389f7f1cfaa973cf3c3b1177d0036e67610f954e5be0bc39b3b3ec2b305b3c26f319a5d251eff1f82d18cec7d0d1dc8693eaef99b44dc48c4ec5663bb4f88c44dc273f03f3b3659506c5ac1a5cb733b06549e010b67e3988ed82c8d48edcd74b788eeca45936a291645c55cc3f19cb48b0fa4476c88ee27e919bccff168da209c9abb1a0b47cc75fd3693a56cf19fcd3f40a79e6629b67b237949a4b6d2eea91ee84dcc66b8f98e47168f65d4f89ae34a28b84bc8959aef733ffc54220a6444e136da4c07e7fb61a2769328fbfeb787)))))))
(br 137
(br 151
(br 152
(pk 6 22 0x19ea9ba8ad93508994ed6f7c5aae41ac8db26b3e9e57e1f1e23e85c524685e2953710a0cf7b18037639afc8403113ef016468b3dad6dc55d2a09ca9ce6d)
(br 179
(pk 9 31 0x9c7544e8d22ca759dd60c554dc3d0d5f3b7453a5e2dff34d3acf7899ef1f8b0c64f8422989aefbd6f84f3a799cd528bd4e4f84e85fc52683ff780400d061327c4dc9ba70f89fba6192314e0fe44734234b30d75914f09a64744629d3b469efea93586fe0d0035d35a6dc4c5a5eb333a29c73919387c9a75b0b123994de8a7e422a019d64193ec213dc873450fa4a18bbedd1e65b1a39dbc5a9b834a8c68321920ee54f3634a75d09a465253726a5390b0916d20b15610dfbd836e4eb1498a467620f4583bb0cb5d1747d14db90f5d5239eeed27d6fca72df918eebb1490613269d6c182974731dc892efbdae22508505061b63a21528a14edb8529a3990331ae9d64201920fe4605db021d24d134ba489fde3b8728863c2a251d6b92a510d4da4b9d1728f1245dbed27ba5e23a10c63de944ca908061520ecc28e9bd13b886e85404818bb20cac91177592f25e874855147d0e28953b7b)
(pk 9 35 0xa9631501ec6c11e56e011518e2d764506f3a51d8e68f91a8d3625037cdab0d66f35e45585cb23b98362cb3b71368d5687d67ef29b8d5064491d29d3d453806f62922e46c68700ad6c85e714fa7bcd4eceb5dc921db28b1d8292439bd84d8c76055dbde918d8361a05ed04cc6078dbf015341a0d477499d4a79a29748a558e448ecd387b96c2495d72d3f1d90bc941776b53a8d8feeb68e9b59b061b06a8cd6f604fde3e2242b89b1fdb29b769eee2546eb61f54871bdb061be704def2948cefa75aec490f246362e8953ae274b31324e0dcb5fb1b6436ba07bdb1b40afde67638b069d8379c9a75aec0a841aa122854e3768378a1b10b9afc1a52876354ad6c85eba3ea4639c5934029f92aeceb970c797bb4b3229384e1f05c7776e94cb34faec76871ead76a51e58b38b053de8b88bd6c45396a317744be8bd97f1b1368fb6476b892337c791486c48deac3154d912f79a86d8cd70dd372887d36adc76eb24777257e28899b634132a5f938ecf7b96636091c4562b160dbb0db650e9)))
(br 139
(pk 9 30 0x7999613da5e3e935c0cf5699030ecf62b318230c8d7032069e10fff962079e9b1ede6cf6d8b4e6c26335207ce18b743fc34ee2da64372cc6ea49418919939ded2eff69ae950cb59ff3a1249c731a940a327b09dea450cf6878c331c9698146c114539ffefb1dd75ce7f9e6761e9d6d9a9cce77b1ecca5e8a040d19f30a5ece6d34bdfc262467d89a48fa87a2769d9a64e2926a74027683c9e0115b9b64ed6a61bc825b8912291dc72a9cf22bd44ad69773afe1a39c69abfd24f51ec26294927b81afec6d1f6c927b49d43323dc0865240314b3756b4d2ee71cdce358d75886a3eba9d268a9de62a0f82afe1a99631387332760a4cff83c36fcbf116542a891be2d3515985cc266519ff6b8231dc3b8d8651634730f22d2e05e73fc1e1f9a7cb920dba015b694e575374b906a2d34fe02f2c1b92c64b826c7b22e82c0a1)
(br 115
(pk 9 30 0x643ff3caa501fce560a706589dca3f627c7b48d3d9663360d6a310f86e982bd39783f790449912e16225f658cb4ea3da5020f4525f6425628f6900c8abca1c162d79a6d458c4aff671479d29c342b75854fa636288d7126afb194bdb26789a6dcb3386c7245a30465187cf535811e140a751f74ba1ce01712733dd36cf15228dc90d6103634c9d9ea1f5b9ac1198c277f068cfd335a1d66fb00c347c2a48894c5a37caba05cb1ddb6dcb0bee89442d7f068d83774d44e8d08c1bd91a645e8834df05acd84e5b51dd7502d9620ac1f2ad2263b6ca5d84d47711211a4b18b7136ba48ac86d95d9a83dcece842a72c775ba5cf532e739d284d9b95229d410ed3c81ae8f8df0caed9e8a72ccb03e76eb2f2458f0cc38629ebb78bcc5476d4e590dfed37bc9e54e5df6591f3a21c7c559b8faf34edbe1dfd88ba413698ec9e872392bd1b486d227f3b18628a41b8abb798a886c702315d1be3b8a9d6d34b8ed76841add66e7590643058050e42bb1889c78dbf)
(br 111
(pk 9 26 0x549a6ff7a84eb189c9a5bdb48c8922e3ea7ebb1d9d66513e9a3d15da489573ada7b9c22eba4515afe2d93c3d5bceb98c64f31e0e3b5ce8c166d834db513b5cfdea30f1cc7d0e00c9c1a2976c8cb71383cb60a878fc0d19255998c3ee68a06f39284c1f7d86a040fb373608c78b1ee39a7452c11f6e32f04ca92248637de6d92f73421cd23a24ffe4bc64ec49ba1369db616dd43eff8a9c7dffd12e8f986baea82d3aa37a89d66518c8ee4516defc25d8f23b568767ba0efb59ffb4e0ba52de1c5bff9ef021c8c8568acc4e3ba1d09af4c698f7d398a89d836e36ff9e2b5072b50bad99453fe4f6a75fddb3663f80239db89b231904fde3b2eca7b4df44f6256621b377bd828f0987869f6a2c1ccf278ece7741e8f787a2ce89e324d7f9cc3257a30ed2f0e398d1093d8efce710d2e5c4653cc61a198f2dffefc79275eea359b5)
(pk 8 25 0x76bed66c226e41b05b62a18c5468a41a836ca4616fdfe62465bff0eeec1b3f18296b5cb18fb57f12b9615bad324f2d857370cb58c7368133725cf27ba42b3a678cb721df6b4a067eb3d3478228effe4641afe20fdece1db96d24ae70ed3de774d367b6c771ab836a05cb069d98dce676caea10b64548d75cc67172cdb7db37630adb96c1a9fcf272cf7b193c9ba8d9e8f691ef7d96ee88a1e27443e27)))))
(br 152
(br 109
(pk 5 19 0x113a40fe657d87e31482c16c936e88ff3f653193373ad3d4919217c8c4ecf8d284023e63)
(br 151
(pk 8 28 0x1e5c53125a74ff6aa905da709c14eb4fd235d5dad6c19e78e348dcb24736db691143c562a6b0fc5a6d3484e4195423fc43a4eb7bc9b4519c583f3f537217a6d1514896bf2ca6ddacf738cd06e60ce2c85ec029ccfae25572b367db61ab75093436ff0e6460bb969fd4dc5245198f2e2ec86a54013ad3fb3c7913702a7adb0faae4a3e323056eca4bb13a47843ae476b64b246c415272b0d404ccf37b247b202e6ea7f5abbde3320891b656f8ccc77bd84fa75b1b5ee3f18b53703f9576daae43e42f1485506e61066d923989ddabfb9d36bd5dc0d56de64486255e6837abaf2e06ab6e6a28f2593ef6ba33206d3b644125d36f2c8b422b88653aa443ef7152363)
(pk 8 23 0x2e89e75b37a91c6548f98d2e2a311f7de48ccc1b05115edda399717bd7e4f3e9230507b4c0916c3edfe0c3eb734c6cbf4b3d848cfae67b698b6c4c60d9db266931df9ef6260cb65fbd95cf060f4c25ce69a4efc5b313acf61fcf6ccfc028c8cc1f323a6331bcf67db24d7bd084ee7b064ed21b3d908462fc9c5525741f413ef3dc0a55cb1915b326b73d926bf624da5f9f4f75249679e45b93aeb06118e6cf5fa16a0cc5acef367c368f7d867735d804558a6d2a1b3d485ed2cf17e1f4ccb6cde460ddd8472b3685bf306d1227d306c418f243a28b569d6e79f9443616d170c2dae24599a101b42f06cfa7aaca6d79ec854b1d35bb9d9f26bcc026719a469fb371f1a6566cd318df8664647798870c72d29b139593a1199ed4d37bff)))
(br 173
(br 139
(pk 9 25 0xa23ccc44c4f9db0c7b13ceca59cbfff1ee74635173b3d86ff21a2c3e15c8b998627c3b6725bdaed4412db054bbcc96e5df98c633b5da2c7d225b2457690929520fcb89b509e15809896e53a4d62353b768760aa24f825f70e4e9cc9c4307ffc6a7635451ccacdb2713e74274fd7e2b2fa131514f987643050d68dd8ce1e54912097fafd3af713d5243631a8ee1e460ec947b2b16d8c85ff071fe37d2d8fb64d4f605215ada775c738024b620918e5b1f1383c1b7b8f77f1f5db244f137b65916ffcbe8a57f09b9c39ede1055cefc5909078569f28f98e6960b0b7f687f91da72550776b4a6db608157694f6a90a858a5f21339c76653dafe0f0f5dad29b109ccf3b92d089e6a62561ee761c3143f3b2283b1fc87818f656cf31b109a9ef5c09cdf4a5dc8c26448a4f601ff2462798ee61f5feb279a29c26db2717687a5f73c160f2d8d)
(br 163
(br 119
(pk 7 23 0x2ed243526c100935f2fb34e895278acc1624b3aa2b67d8629789cd232aaec9aa24b1dd220ff08425ba5735d81243a6f13b4a4ab071cf5c83b5d7e4b610b36c3c1a31aafbc5bffbe5e2fb612783dda0148d9c5f92ca82c02154772b9e652442bb6353d1fb7897fd33fdcd46d77b)
(br 111
(pk 8 22 0x5718ac411f7d83e02838f6c6dc83b7b4fc9a6249115ca5897e4637c8a5ef03ece9e25453df9e017308af6730ac4f6c549a4eb98041e1fa51486afef6a705361b3edccf33ffc6870bf0929fe8acfd316f8ec65965b95e4e7fe3b87ecf918944a26f90a5efcf245b20b5ca462b90d698598291a525add2412e7027ce8933b3e282aaf960bde4fd6fb61dd09ffe23b268aa4b86570e0e6db34f0f14acce1f9b782bbd7)
(pk 9 30 0xd320ff627b3a46f947b083ec3fef796c8692636cb890284896f4dda7faab9609e78263eb96842effd29d6d327fc8f7951a72caaa900869d629dc8675bffc8cff091762ba61ab72590def0fcab815cb48c0276098770d105f7e69d0ecb13c88cfb655cd391884156f9c4a440dcf217699f2ee772cd34a541a8fe17448399ce4698ecaad2f7f143e0f22486ad73958cac27142c16f0dd94508257919fec3f6deb8a25b2abdeff453b72291565e278a9d804cf16d8c4b1f059f616ffd2f211d8a5ae7320d6f9103f45f63b39b3945ef7fa3ce648adc68f94b091450d6fab8c957613645b90fe462bc3013d32b7d815b70e25bec14b38973c9edb18d12e25cb22edcd102cac4ae61d79663511f5085567549cf642907efc29e721251c6762dc873c683b1ab75befb21d7055f66315e45ffa60ed2f0fbc4acab8ce85a6cf6dade1deca2cf93)))
(br 159
(pk 6 25 0x22ccc25369ee6b43fbdf23b6c91d36ad05dcb73afd236933d15ae33f9e499e5b0ecea2d98a1c729fdae0f329eee246fa6d6ca6da5255a451a7b)
(pk 9 33 0x4e952e2dfd1994911c53a8d116fd9169ab4c61f21bd8d49c9b090c6fef20d421cc6a51546a76fbd913dfa77e8b05c0fe5fa7b9c4f5578855ed25ae66319f9ee01fe2d2eb5b7129fd2468a2a909956b93d168a22fcd19ef2a938d463a6c8a0ee5a487cc676bf84e94873c10bd98d2313b5da6639e1e12ee7453e5b254e928ba3225ae0f690f98c94093d99b38919899c864f4fcaa3bbf7c9c813cf25458addae74d8244e91be476960eabf76b9d794f4597f2e199c814f6f9228ee8d361f318683c2a8b1553d234bb967d6a44fe70291476518d0f83cc667cf2590b5c4e4ab20d0273cb23bff1ff44ff656a73d44a96e748cc305eb8ac12c20f33c1ed7105f6015db3e4d619d316189c9f2ef5c7227f6907cf2747a6ba0ecfc7f13ec49458e0073c9ac148c4e4eff9ff443e34ff48d1725ed34b35c3c00427ff4ac93ad30d49f79984e67ed8aedc34d172c13fe1f1cb3efc54a382125269998e8acb5c72ed1d8adb95b82d86cf07b39ffe65b0d439556cbe47a9599df7469b229282496a2bf217fb722787))))
(br 179
(br 119
(br 115
(pk 8 27 0xd576cf8d546e6010592297bd96ff0d4c3c34661736920e9dff3351ca3ea9fe841bbf8bbcd923984631882e5c9950e74615a21f2103f4639713ce23dfc9211802958666b39e2912743dff16515bed90a48c5105e9e9574eacc022956af2c22e349947e2cf8d5cf35ae4896ec27567c0259670469f146bf697557f2523a4e88235d6193ff67f8eea33d41e646fdae83e999a6721244119cc3d0d3527d3abf4b)
(br 105
(pk 7 28 0x24d19507a943e5b41c73135e58248d54c8dfc96b7768941abdbbde1b823605d183c124887aea93d25a57f7d92dfe4b9128ecd0727ce6dba2519460959aec4dc169e83d91ce81e96bfb05ef76add462cb7289cc17ed288faf24727d160f4216caa5931c22aeb82aaa2a81783d5ba4b16a15c66a55236bb960b83ce7466398c949ed248aff7e27)
(br 100
(pk 8 25 0x17fa35fafe08dd5510d83dfebcb9fed6e0d69cd337b4ed7aa4801a29f67d865498c6a35cd7d9172f92971c64f5f86c1e1554affde35ed30ffd6ec44ed9b6c9d61adca857ed7e7585688cd2a4fe1f91f39abf3ac71adc96cf988f8c30839f3eb6ccd4d98611955f9258b0add449c4e93b370fc6a78848467587a2a046264bc5b62fb5fbfc0931258d84b89e693eb33723ebf66e0f7fd14a45a48921f44fe477d294ed73accd41d86ed6a09df8721304e2fde5113cb89326861fbecb71b7fa1)
(pk 9 32 0x9782c9751f34cd83b0c2abb00846cdc2bdfbffde0f04b3e918b64e1e86e51dc49d44724d9c9c7d5682466a178fb46518f83dfe768dfbe8916c292671ca633a178e304e89d6b7c27ff5fd7f6e16cf795c7457f04afc5b1f402cdd915dbeca9482bb177d8ef45d519a8e392761a0ebc857b492ea4bdfab41eff67c36840ff6d3c0093be4865189aa85fa2c342a864586a19331fbcdf438a756a7f7affb4858e7bc7c09aec175fb5dcb69d2fda425c92f52918a37ffe20ec57d025f6675d1390aff9c13dd66e4572c1769f486346630f8124e315f5ef922742575f61a6313a89e492118570af2e40c97e5b5cc627692155246c29445c925617147190bc4c6338c95be12f558a8b49d56718f693ec2543118a0cab8ab7690535d33acd5277d4a73af6c26bf3b41f28856eedcbf1f89c64ca265a392404b7b33b565c49e179ea2702426fd59d09d347ac1cbb493128c5955e34613bc429976d4ef13b8c26b318e05e9ff792526a323155572459f4849f0fe7f34a2025544d2333a4afc4e4d22d2b6d3da82ae2b3ae282c71bb4cf072aaf2dc9087d8401cfe6aebe523273ab0c3d7d93d456ebf078b61b4b))))
(br 113
(br 139
(pk 6 17 0x49596ad773352c9383ecea213213108ef77e5f9221f6b1ac38055513c1c63430c5aee6b30599d0e6b2d89e61838d8b2bff913a838d323441b6242ab21db10a5a83ef60d0fd3)
(pk 9 33 0x3ec4e599df502aa8fad360af2ed26bb4f7739742d3f6da7566eae44e5b38cf849a51c91dad3a294bfa59cca28467623669a394628ce60579b72eab4c63da91338367656a1644677b4539ae88347a3dd2ff9b6ba768d4959af25d4ed1baa7fe1148142a46ddac5cc054b3dc1c0b1da2ad1baba6676d8146cbf31486975ecc341efe31731b19cae8b4925a2945ef5d3dffe73f90ed3e3122baa8b3993e738d2531a4afe4b34f690878f6423b871542258aa59bb968b206b22939a1d71492ef39db79229cf45a834aaff5e452130fbe5824d73bb52f21d2c231389631d3268a44bcc61ac24d05b0da5f307ba4f89c9d3b33a1cb634c278f80286f9103ba87a2cde8cee328be5fe9c4c273028abdeff839a61e0764fe26fa642f15cce1ddd1f4638aeab450f465df91ee1e628ad20ba2a3ba2d343a290ff2397398d1922ea89ca37c93da5fe4a0f473b8c4535d4bdf2877fb96d24aa94c917544f079d2598c86fc8710c359bb8a9d0dfbc9d3eb1fcc73a9efd2978f2105ed243be7148721a2606f6b13ded63de84c7798f22973b0d91f90ee8c39dd2d8e68a34a298c0ad3b96627bbf93))
(br 101
(br 139
(pk 8 33 0x279a61e2741c6b3071c6b2cf8049a477b83cea5b34c9c59f0fd14f86452e8460b2a98b5dceed1a06b4f22454dacc1662bb79c8cc893703d0a1cce114b60ff90cb20eb2d432e8b09a72f1acb83f7e0f8c2f12fcf6b371db4d0e250f4d87635d04154efcb4c1e3b23a0e3eaf2751d429a6c35ee69849a64f26aa9865b3049b14e1868b179b4d364e8d38c91a88fc76e9b530df83b59e9a1ff18c0fa2420b659218b228a90622ff234bb764eaea4b53e574c50e39706c5397723cd)
(br 105
(pk 0 0 0x0)
(br 165
(pk 2 1 0x2a5345)
(br 170
(pk 1 0 0x5b)
(br 153
(pk 8 23 0x17435f2456924cba9d23c58058687611506835a56e870fd3736ee80c6293a67694f49a63c8c33bbe82805698b2698eb7d821c6343f3506a5e0fe314611ca5d52ad92c622edda48bad6dc4aa5d07df29c1a0098c7729cce4b028c512e464d069e67f0abe64599cec8b918aa24755a89b75234bd86ec0aa75ccc70d26ae9578abbf9cdf7f38d5e472ad18af905da7694b9ea0576a7e3e834c689309dd7f18d541e09419daf782737)
(br 169
(pk 6 19 0x532c458a9d1e7451b71b520543b720b0d4961794588059d4e2197d6c056b06adccecf804d662f9c134cbf349a4b3a965ef)
(br 151
(pk 9 26 0x7892c59756ed41cce82d4dd792ae4d4f4ec84472a153969506314ba424d8a716c165290bf8a41aeacdf7d571a46b7c453e90fc8c32a4291acd7514e8717493235ad8047182ecfc5ca72ea28ee1e5064b2274803769d1c93f75072740454e252c5dc5aa4bac64bcfa1cb7ea8b2832743f39bb43e41e7b4475b23c9c53873bb24a2c4f3712712e615a2cf9e7767182a45e77e44a7730f912623b92c564667c6b3a167987eb7c79644762aa2418ee2a62dcd14e91cfc54a2fcd6b60127d2367c83b9829883593b70c63c17cadc94f74c3314bb61c916e663420f16bbaba4aa4962fcd769a3422d14c2ab74bb420d92695d158a725d1640d2642a6e719064d823d378b4a77a369529955d041c556d3fa56318ce2aec69c895acd21d99c027323a1cbb29e2c1a831cc9a84674f5b687315face885c68b571e106dd8f87936c9439a547211c87c8910e44737127d8b2ae47d03fb1b4d64d2125aee4893b7790849abb1057587d96b7136df3592d5c6efa24edaadaa57967c55458c6355f9f78c6d4948d5ba48ebcb6ce6e587234f3a8e1cbdc39d4e9b8b12a10ab5bb477d2c9031f27494f7455b78225b0de6a9a6e0aa14b8ee830ee458d9305)
(pk 7 31 0x399090ceae827ba7420fd048bfbe8c5bcc1cfbf8a590ef4e34d3e6eb305c8b40dcb5f91421909d95724321d9ba3fbcf7fca5e72d8e213935afd8c31a26480a26f231af38f227ce65b17e87f7b10858d2f1d9ee1326b725ae21f))))))))
(br 95
(br 151
(pk 9 29 0xc544d61ce4d1addc4a29b8abf11fde51a472e277de7bc89a372c844c44a0c51c94888ba40efef45715aed3b962939912419ee7bc4d27da0cb6e44c723b20604f0823eab0ceb49697b01478fbe2da52e927bc04bf3b4fcaa7b218727cbb457171476b7619d7ef12e0975349f25a1dcb3dc51a895439d648bd9cc3f11627a481891919239241885e137146b41b4b299b8c9f69c411c6513ba7ed73de7640c3f25def557694824689344c96875d906e59eec30fc767349206847c1f40b23134a955ef3d90dbe310eca94ba2def20c818e379f5492957523c21d84e7497a24971565261d8764a83883453e8703e87f7aa9e23d83e4f89af2559f43a538ed0813557d5a9d0e93ed631f0be2c3f4ba46c5c714aaa94762ec631c398e2a9c942ac38462c8e47ceb3e17a683fa20543f5d43f17e17e9210a87d5dc5a49458de2872a8e62a86df10bc2e43f1cb8935c87c7d22f4b05ae0fc8d0e4b25312a9cfb41f485ea98b0a9c69184d6b6d4a6419d538388542a55b7e5cb7fd5c79694e8c2ecf75ba1d85e2faed5c5d6c727aea71efa41311c7fa0c596ea93b9dac629f78d)
(pk 9 36 0x41d0e7f8c23effed41d36c412b32ccb393919273a450a68b4c1f5509321805075bdc41769dae7372c9e4562870f78872e8a0bb5da72a49bb9cb8a7856ddcb1ee48eddef2799df54fc3f5d1f49d1d128887fe476bb4e4f43b4988ae777e28c3ebac49f5982546482783d0fa5d543516bcacc7346e762e249f5122ae2b228b0c031d99cb73991dce529304fd968a7a339d221eb7261ea8529f116f215caa7d115ea1363ee7c2c5a516921a877b3b41211f6965791f52e7abaa4fa1ce605698cb6175b61a0e44aa413d14894398ffe3a9d8f254e090302b4ed721aa9fe129d2898afc12b3b88768e3913d7e2945a5dac137b2461180b7408f9ce71a93832fc08cec3b715cf26d343a2c2ae59ad2e40d17256ec64984f8832744e6b3439ecbd334c2472d20dba04a4dac93319ace83a6973dd898606c9905f5697b04c7be98f9cb5525ce5e9dfadd0925749a9705d2366eed59a8971bf2fd08bf5f5daa232cea6327f4cff6b024035f8a9cc6ba756215006c4d6633da1d24eaa29d5fa287308c6bded2b74a4b))
(br 175
(pk 0 0 0x0)
(br 83
(br 151
(pk 8 24 0x9d1151723a8c4c12924d3dff25423fce927c7ca7edc77126e6637916c0c3978991cabdbe473923128b9a7e597bca413f1268f8e6d24fadc1fbb16c9af9ba3de1f22a5d24c74445ded79289470ca947745b12a7fcc78fc9ec7b319553f26bcd1cebb7ceaa8f044f81373157e47d2c09ce87c92c70e0e683631f873ea8f64be8988fa8c5b1cd3e16fef13498704c049a39dbe459175bea360f9896d6c3f4ff6c8b2c92de6838cb49a75756f9cc4894947aa0a1cd74c7aa978c653912bb2593e2da8d0f23)
(pk 8 29 0xf9dba362c8a0e3bb4915e67fa5dcb1ddb63927947757f07b4df929087bbfc770fd367fd54e7fc8d14c2a8fa44f9e71568e88976d2642ba366180243ef48e1c91afc120a028373b6e4f851a3755795528a122ee723a1cba772a6fc9eb7d160f27d26f6122c47555a3f091cb5d7f3fedd14d82ba5fafc8e44b372caebd97449f916e436c33d524c68d8442a3872ddb67b43b09dc3ba8d7f075e4bfbaa7b8d70ec300f4a2c9fd30b2428719e4b048a2ade526368b5fcf7a393ebf631a7fe22b99a70e4fafd6ef32d845a2919e6a2c28a6bfe98e65b19efc2d99c162abb00c1c2ddd1e7465e518717f45a6c26743bd87e4fe0c5516c3d3df0e4382bcc739793ebf4b))
(br 151
(pk 8 30 0x41c8b047f1637cb0c7dd6cd64191d7e2b951a0e57de0a65fa42a3b87e1e74aa4c700a24d37688c31f31db9a4c73dc9f571a0ec4945da54e373447cd11f5e25567d3f2aeed22eee945300af23b87e20ee638d9f5db7b89070b1cc69f9134fd7916d252cd2a24b5d3b0c73dfaa7168c476fab7058b68a22e0c3dfe4d25b6d8ee1fa5c8ebb3a5104ce35d14dd82e32453bb6b89155c6ba624764b620d72f41d46ead15e4ae38b046b744a89dda7ecf8520209a2e1504cc652e72393e8b24413671068b8ce7d2165300b9863b5c83fbc1345a27194774c341d2cba76f60a4268a647a2a31c6ba3198db857e53aae3c1349462c542bf323)
(pk 8 37 0x12ee593ffd64a37b7bc8e576c4cab93c8a3eafe3ba7e550a949340245c3f6ba46c40b453a799ec720b7bcc43d254eb0676731861f6b8e5ef31d3aa37c8d988493e0ec1fb131c120b8ee0a6376e18bb40a77697d62f835e48ffebfe994774e248d6c6c3d1c824c7695b93ea30fafed616571ff1d84c3d048e43e6723adc9f7bd092376be53af369a58ce1181f3de88ae4597b60d3a4f91d8ca2029d19ed75d6c031c9891c9e6321675b98ebfb5c96d37e34ffc3e63229ee017382da4d6bf27c124b19d3d46b75d2fdccb69b1daf9398259cf7bdb045b02c9924ff21698c3ed3380454e6b73b16c6cc1afa9d1c84fcef4df29d4b307360d849f2635e5160b6b5d26efcf9048ec5b31c988af608c9f175a77e3b2c9121b5e4f54eb0d24122da2d274707))))))))
(br 139
(pk 8 26 0xf32748c3f268ec5676b528858aa120ad93c5892754d08c3b7dbad2f097fd2f31823058b2d4cf3a30c274733a5e7b0497d00c522b09ffe11298e55ba7f8af17ff4915c829dd05d6d794e922873512ffe8e2b1d82d8407dabec91617690d07595562e09627fa88239b147fca28a926741d850e133187dda0b2d8fb16db2f92e33aed219ee2d8536639aa4f383aab4c639457cb4dae8393a4b311f5daf9e731fec6cd616c2d5901189e2cabce046c7149ec1e1b1a18e3e3af6bfc122d82c47ba5d9181366517da6c862d82ceaba85e27145c597d9388e72f93371a7579c6a3f1ac1ced0fbe59c56c5687bf)
(br 95
(pk 7 30 0x31decc5cf7744d5133055b7da631cf254b37bf7f8e56461acd99cf5720db5b06f69ed8944f7368e728dfbb58ed32385885ece515b9546989805da1fd3912dc814cec5ddb451e4d48c86cdcbbcef360a7eb287092fdfe0d1e5feb2393b5e4515523964ce8a06f3c582325b4a489c94279b)
(pk 9 33 0xa25b596707c0a26e4a755c48f452f41d2304b9d8eb77c8fb0fa731cd8b3ebb26b964366e5b02546fb6de9ac928b36e6628b05795976b285bc307f24568fff18965e6b7695f8d2fd2cff7b034cf5c2dafdac0b68a1fb4b05f6e76bb6d7f5e5da33dd1c9ce956496d4e7b4da9f8ec162b0f3481df3fd8761f7de922eb9f7da518f34df9da8f66e096399131783859ae5641c5b392881fa2edd212ae83db9a2d2eabb525f3f6b70263cf572d15b383e2fa05b7515b221b1b6d9c252dd720ec5cd973ffb5be1fb4d88a27612a2ac8b6c5cc75c4311db8a1f9fbcd8bb04569238d2f5be99a424d32318fcff8c419fe767148e300cb23e7fe98823beb1869db727d85acc631e63bd85abf34b8bfe0b2281fa56239eb998d9ef5fb0c2dfd988ed170e619ed0e090d08c12b5d8b82c5636638cdfe123b492cbb43516473d989166c01e3962e479d4b93efb516dafccc56bad75fd6e6b4396c336bafd8b91dce1152ac85b8731c1ef31d8d478e736b327))))))))),
(br 161
(br 120
(pk 8 29 0x2cd74b3af49b0c9fcf12b177135fd74ab4f1f07c82f0412259f105e77d78a53b548327cabdb0963eeb1375ff5334e83830b1d655e36862daba9b9ea0b31f5dd21325bde0f0d05c3a4d34c32cc9ef1d36f8ab6982575267b4fd9f168abdb156bf8202706bb8df5d69abde25ab912f6fa9ea93c22593814e4ebcbd637d8bc9059cbd3098c98c1e779d4345b0469334c4e931be4ba0bd9f69d6fb1b56ae44951831339af22aeb44b4d07d2aeeff6b88912c4f3cbbe183d27f615985ecec088ec030f5ae104940316b4e77cfd9159b9c9f5d3393d15c3bd8546c32c68f6b36e48bb4c3477dc327f0630e9acb25e9a930afd893c8aacd31de095e55e690e559e2af67d3f2ac14f3502c1611693c16fb27bb)
(br 115
(br 159
(pk 6 19 0x1cecdb29ed4df6870efea655da7c32cb51e3651ee784c2b3ff077f7ae61c121d88e6eb36d7c8f43aec54bed7af)
(br 114
(pk 6 15 0x488f78ff2e1646ebfd6f93e4a196cfc8a7e544fb39839a57b05a70e2dfaf49b311f66cf08929177f99d82c22a2669a4aea1d8826661d89f8423)
(br 134
(pk 8 25 0x3fc1f1f16bf47726f174b6187dff07a5136e675b045a3b88b6c3e85794c6e383d9f4febc2bba9e99c4b0a8b2c566470d3675b9a7ac11f2bcb4330dfb19ffcd3632467c2e1cb24d6e6d3314ac316eb8569b9b267b7c4d95f1129cc679fa6c5ab5b7d5b223ff292f39e193f87f0add616996359dcc3312599dae0fb98e366dd2ef889267bae7197fb0d2f3ae7afb3b0c37ea7ee53ac7cedb6af7f8bcbec7d363bb48e7fe956fbc73c4b3341e470d4d98b4c9f24af4a38cd6ff4fdcecf67ce5b36dc393f8f0979a5959b4c54730ed9a4a5566839172787656656bb0b6e4897a5acd75b6f16987ca09648e2b2783e6ccffb02f02674795f0e9f)
(br 244
(pk 9 39 0x9fcbbb719e23e9eb06e7925d2b569171dc6f9aff62ae294c92d967bce34fcef3959ae64a53c8ec8dc7c723da7b62082e7bd24abaad9b2d5c620b6d912a6334ed2571b648fe17130893b1be3974b4e72fd86dae2af5e3305c93e3b263409e2540bf1c41765873d3a484daeff57e7104e1fdf504c27c57cad3151967927c51eff31b998b5ce58748dac17a1fd5e72bc55fef3144e20b8aa7ad70599c4f9d9898edf34e3055bca677dbc465ae87f28238d915be1beef0dd92ffb6faa6d05cd399c2240d9efb5e5fe265adc099ac61df1cc5df42e8ef358bab765d6d9efaa04b29f826170ef8e71c7191705b050eb37da7edb09aadf881763396df0ec2ae76db05e4eb9c7110e7cbfe6329c309dfbdf6778abeba46d0b5417fb226343fadf4da87316dabe9b804513caaf78a0477206633125aadecb8ed513fc2eb1cb2440dac13d21f67e672fa331afed3f8c611b6dfe69f5d3c3b5f)
(br 210
(pk 7 25 0x15a5718fe6823198699b5a73d5bd233ea763fb1717d609ada5b6ef82e32c1823bc9ae8b98222579dc924987e390ff608b5c374c112b4779b37ca6166a6d5a4f7398bedb74dc0ba1c879b22e35889888be9956fed5ee3898658e567731d95ba662e3ff85694af5f)
(br 224
(pk 7 22 0x3961ad69bd39de0ef941199ff70e3bc7d6a99f70bccfb7cbe55bf13acd3b39cbae05c7dcd17deb72ffce5921b8f4ef1b5b1ac3b6bb9749f66b934fab8e17ff9ca550332292679adcc6b0b876d7cf8d567ed8eb6baf8ef0ae487c44d23bcd0d6172a31ff9fc43e6cda7bfeaaf)
(br 274
(pk 8 26 0x1cbef57b8e3b8e343fb3e37c6b4f6368761db9eeb3c77874fc13c882e09ed988172a7bc2bcb319adae923b394ee09f1cfb7bd24762a8f1f20bc3589af8264f2bc4f1dd29decf23dae7f194ec13677383ce50d86dd66a6cc5863be8207f1ae4bedb31957636c901ad924e82251fba72ed841116795fc727f3bbec764a605ddf40cf967f67abdfecd94e3293f8fb1b5d6578567f35917478ee3b20bdcc1de7f72cef1d98d36c12fb1b6df07724935e6b310d7381f9ff344a9e9b0b23ee73bffc1d93c7d8bb1b477759d043e6a725aeb1b4bf246b4f73a6c3bff2b67d84dc71d905e1d87acb02ff5)
(pk 9 31 0xee62882e0637c5ca46d60bd24beeb9282c8b6cf51d969e0bb044fb984cd61107f4c6e345d9e0f11ee724811bef534ce736866ce4fce79a491be8f3a0a79eacfff2493e1c4a3ba06636bd66a537add9677cb3fa1fc7289ed6ff31b097d5ef7cfedb4de7c2782ed72fa4e36bbe80d6c1370bc2a7ae7afb43a5299d968f75c941318c5636a1fd9f6d97c9e1331a6e0af739ff95fe3b3160a6cbf6fbea0d0471bde4f31b6c628ce263b92f71220bc8e328f5e4776b2bc08c4f0492ca07dcffc1325c39b639a1cd961f2075e4f15dcb1dca0af8541f5fa6e7fb14a3b0ec3e0b84f3f3f876f51252fd4efa9b43fb544fed68f7f8232bdef479577abb8e63636b6e4826be620ef5e259fc13636b9adfee603e45dcc56fb1c6f7a54fcaf133df827ebd50fe57fd4afd755b0ac776909e44c5ce0bb1b56fb6d032bddf43b2fa1e9bf88d518ac8a4b0476731c4b98b239e3f8952d0e7789896d6c1e39c93970c40ebc70bf044f5f9fc06b627b1b5a740bd62bb5cef645247655e9badf3c66d19ceeeb07d9dcf67f0982ec8817db02ecf08b984f139b337fc05c9ecfb9a1dcf3f3fd8ca7))))))))
(br 105
(br 165
(pk 7 22 0x249c48eb244f449c4d6986760a9d96fd7dd8944f0622e660b56477da569b7a9c66342c929dee38aef78ecb436a62f22d25599b1571c03c1acc8e23297bde7b9eaad0faf21fa6c66edc5c57acf0609aceec3fcf195862527b3cccc4731f80327189da7a123287f0e5d9259426d709c693c3f22e32d29b77cbb9eaa67135a874bdef1db03)
(br 141
(pk 8 23 0xdb176bb083564548e110c8b25e53c366cf52b5ded93dc5692d777c4bc14e497d7bcc416b31dda73dd5a338b8c38b82d3d2cb6a72ad663b8ac6d818658ac8941dae960f4bb92af72a6c630743e783463270c27b159b8e0f7bd5afb57b947cef896ee913cf77eba8abea3b8ae0b964363ab0cb2631a941b9e2af1b55e09f0c3f241b6ae23a4a244b5a25779ca59396ed5ecfd736e1f066795e943e2545c175d95aab394ab165173d41c5a4961e4733)
(br 183
(pk 7 16 0x617c38da49655a43a78d83f168ac9777024a8543cbb2bc7ee54fc5a2a6637c0fd2ea61ae9eacf1d93d3d25de4bb15007caf7198c26d393d28597686b483dfa950f530882d2f2221ab2ea9eae249456324b177de4e245d25df618ec34471fc3875aacc2f13a7a4b2ec387b03)
(pk 9 27 0x15a5943bb487e821b3e5ee2754cf5317ef82c4a31d88c46d83438d0c0d8307b0ee89c12303872f95eeb21c77765dd067db5d4dc3f622a150c0f96ee75906c18afc19585589cbf66a7d2c30da50592ab36089f060b0ab15d0acf4ab6d9832b0fcbe60dd62272aeeaf1398184f74afe3bec83154b0ab181dd27c3c22ef9761cd67b82507181a5bb6f2c5d648ed26b3a8aee24be82c2a4e3b21c3cf741c12ed25854690ec4d72b7dd4e48b20f0d34aacf53dc9604eb837aa2c8b49c5962fda1b331aebb812ab138ecfb7b857be7a82dda17dd72ac6c65ba1d95776645ca5963f97c557735fef066db5c12ba9eb8e2a5f3ab102c14ebc83cc7872ef5392ad24888f819b063e2fa44b3270d27d74224ccd6622754c241fc39c4b48781e079ee13799213cf33cc0c1e03f94833dceb09a524f7c0f1f3d41fc318c38952c8399857679eeb36c93c358b928cc26ab12f6867f292c943aa64f098ec255bef))))
(br 100
(br 244
(pk 8 24 0x7623f37940dcd5dd364d878c7113ee6d02340f4e6735566633343f7afde7bfc4d2171d67d92f94e5cd5998ce179cb534daaf0779a5f0d3555efbd9920d98a785907a6c6bd978b3f4826f5fbdef1facf299cc0d8619bad662595b066531307f64189be50b83f15c174fe5f598784404baad4ecf07f2e698e485a4b313ac6893796da7aacb307e128f0f4cafb27b0663fe2ee72aca4cc0d86625f77d66ab1df6b604f4e698ccf1a66a3ebdef2781ee1781ef7b356fbc4c566eb3344e220fffcf13b13ea7c7)
(br 106
(pk 7 25 0xf981f29ea75b3d3f338ca36596303f5713f9acf97ccaab3bda4f5669d65f06e0ecf99bef71d9e606c74b0d9922b98186b96f7b352c3ad12abb8e45dd567e53883a5b1a4c3ad2f06f118ebb9229fbfc36ea97cc655fdadf0b4559f3be98d899acf3ad3faeadf2a6c529def67de24f9413bee189f27)
(br 210
(pk 7 21 0x1582baefdb34b7fc46f98c773485cfbf789e121eb9a117f86cacc35e8912735fef7bed266071e27b13349d9a3ecfb5cc6757789aa7782e3ab5d1e6061166ac99a77394d5cba8f7f825f65625ff66063349bdc1ff7896f79656633af3113cfe27147f1c06c37ec4e95a4e5ff3384ec0def66abd2753)
(br 66
(pk 7 23 0xfccd0fe49298ceb4fd9f2fadf61813f961db16998838f9fd5e125564ac266d7158cd9fe3cd35e0ff8f7735d770ab611f3d4ca6730e684c561b1fa24332a113869241c2e02f6b8adc75d271871e0f5790335be575244ec0c05c9c75e1e0c47c916cab5be32e0cce6b15726d77ffd9241dd2b1b1)
(pk 9 27 0x14179a9c9e67115724fbe797896ce2545c3bb9ecc4b1fca69edf13fd5c3158c498f73d7877a515d9af5b3e5581ad9cb1f7fe1b3fa6da725eab3596622496398d120be59f2f2c95537abbd69e63098ee2aaf40c590cd3cc6d3924c6ea2b9819a456ee27888b39e4ff9a778ee930f695e586e24c0c7d7ab89cc46f90bcce634f578a8ee2bbd69240fde254fd9f7ac26c6d1f4573bdb62aaf70bcff3a81aaf198b97390bd56cc5e483d79e54a7ac45ef4096fb18ae4feef19cee7d9569e6d0ab0469f99dae4a8f0890f45c332a19dbe2253f949795854559295a4d946786725264f2af97ec7af959f278450ff530b87fd981ff631274bd2b3e8f0672f33c3d9bca06a51282f3f8eec60fab29267668eee54dae582e819cb6f81f3d44ecf8ef3f8afef02e6be7d124ff8da668034d83d869366cbdeaef7aacbb8971e33af6a8ab6b8ab4f66f1ccd26d7700c36cf0f6e9d632b032ee9f19f06092ee966681f158825962d6198ce5afba418252dd0497eda4ce54faac61046758cb31201906eaa0e4b3def516c361a6de1882ab157fe25e69945a9f9998654d735d9f2f3399fef35b06678791f2633aadfff63f)))))
(br 85
(pk 9 29 0x1eae4f4c7feec7d8fa4d5a6060925f8377c373f99fdb1f7ff0710727c2130b613b6c967fa4b28b7837d86a6cdb62692cd373072627b03558bb331664c3496fd09d4c035258b2b3e4d25aed66ab6387d797f894d1e38c66c161a7af9594fc555312956936d87eb7d3d59bc416c37fa3df707bb8ab6bdd2ee9f0cc975e754ab09d2897c42a9a4bfedae13d7af89ed712ee8b6ff4fc5577ca5786c4f13e0cc0d26ce306ab152f84df2ba9b27d772c889793978e1f868ee4fbee1c27258ba277fa7fc93e19d7bec5fc1983bb1aebec4590d8ee229318a5f770a66195a077bba50fb1d0e96b7c4a2ee89c8e0ca9b126d81a4cefb97fc63b04c463dd00c377643817a989d765deba7f49977ff9e98cec49871d47dcfe9469389175e566593ec77771563e56dd85b67068891ffe310909c9f12e2e67ef056c0c5b1384f8304a3c5f0acb6c4ad5dc5b69d1ebf9771ae72c95f832ee3e2a967d92ff7b3892ab138aaeaa68f33a1dca4f83fafdb156e5058df2c8ab1fd66ed72cce1565df96499d28eed2ad73a6fbe4972999de5d930f)
(pk 8 20 0x19a69af532bd9f6cb0e7f5dcbba784d795d1dcbbfd82a4a4f27f784bef4f8c3694f19accbec27fe0b38885e0270f489c5661fd98acc9f1957cbbd7a693ff8808eee7709aaf645b3030d617d8e32784cca3b86d834fd751ebbf297943bfc4d4f8df3349c36933031ef40ebcc45477f9188118493d1ebafb251554c2e1889f2eecacd0d99984acf7c3986bd5661c539effb4f455b1a3c7193574262a3f))))))
(br 119
(br 155
(br 114
(pk 8 27 0xbf1072f60dbb0afe7573411b0db926bede23ad9f91b70b44c031d78600f08725c6151b104394899444b4d6fbde13558592ddc855b90f3ab9a329572f621983865a75e0c5b75795616158b44dc36fb07a5eafba2aae85fbdcc8ff8ac724725ea608c3164adfb716994c1c3615d2af6453034c8bde7b726a5472f167c11a4c9140995aeaf6694126becab4f8546ac67400666b2207e7bd95046419d64db71effc562e3104ca4882de283b729d7d855ab04e30acfc67d89565b95f9)
(br 169
(pk 8 23 0x155ba3954c4606be23ee4470b4e9792d24b8e2b928caf9ad0faf70e6c0efffc92ff1f0c0edc7a0ad57741cb247ce4f74b02069b6e4bb61dd892dc70fc477345e689e39fff410ad3a2a9fa2cbe2aee8462ac2d7fa748a6bf2b32823092587dc712f353f489ff9e1be08db65597cd3cf1c9903edb409344a08d06dcaacaa9d27a2c262d4fc542532c655595f6f87ca0a053f4ebde8b1c93ce613d32f9b79a9f17c1732ae93e39774ab9897d2934734b67ae20f557f62525b3502e3a2d820b0f9225dfb16983a63249cf3effcba9e5f7b)
(br 115
(pk 8 36 0x250968ffca593963ee68b49b4e4305b05ee389d5dc0c6f8e42a797356175cbc50fedb0ef6fa0efd0b87208c4a6a5921b8e8b66b647f1f33d1eeb5dfe72d7975e2aa644e573b5b3c417d90c11fe57d9ca628ca0ed75bed37fa24979163ebf3dc65fe9fa048e7f95b8e83b5da69e251177f86b98b2dfe83fd817cf12cb9ffb21aa269e20e9ed39a852983ed53fc23448d54b12ebc45a275d7c1f2a86b8ecf93ed945e689472a59d4ca473974c73c37d47c1f0b3ac861afd6d912d92fc9)
(br 180
(pk 8 34 0x1cda4d74d12bc994f54981fd5a1ac17e87c16d9669343fdab8ed24b090f86d86c43ecf61b6584f5053bd96978ac9f5e5cb71da6dd8278e68c444de52f0db4b0c35347bda93fb90123f72c9e167f81fbf5ee303fb5dc76cdb86d8ab5e21ac3a67fd783f73558476e58411b65d50589b9359161aaee8253e557950c4d507058232ae9a37dc7608aa74967369af855b673a98f790662e64d3506aadfed76c97fecff430244b2d4e9ccc457e472e686c62b0c55b2ae9fb6e4b7da74f1f910cb41f730fcb8a789fb25f3e4436cf2d4c2e34d1c9a4b2eaac9e730df620de7829ccffb0b23e0fe69e599e340fe9311ae5f5396172bfd5ce537df6d72795c834d21b7d8e49e2d1f0e2578fc4b0df0fe993447559a6befbbc80fed92cffa5)
(br 202
(pk 8 25 0x5b9887376fd8fec32f87a4f8b5a65f462b23dc6ca509317e8ad749f4b094b22a55351ca5c1c4b26c876e8bd73d419bf33d642997e39f2b28957ed733c7c0633d66b41c8ffd81f4355b5e4720faa8d83e092549a2d5a5f3508c025895d2187a65bf26c065f49625ef708d267aab4b26d823356e5a6f13d53e1b16495a55ac1328f96e1b0b2faac4a23e7af27577d5a4b3818f8b97286cb2d2238b955644b65ae8b71c9fcd)
(pk 9 32 0x653fd88b21225a98cbca027de2672aa9ef09dd34e4f26e6987c6c626ad3728d3dba992c13f79544b1b5d21fe8c4633f9557eba8bfb0647d9ec16bb48ae0e6eb23fb16a756c5af21be73d38fc4fe5614bda4e567bfe2cd3e08ab4d1a75584efe7aef21563fbacf89c49ac104fd41f55736cd8030f91ffc4db7289626167f9ab5e7e07ffd7cd38ab4d9309e5a1bf627b4ef123b3ed2b7daee5b22aa3989c6d5d0c6ad22ac7e118d3955e2977f8988e9bb289026418916a934621f92af2abb76e53acfbc5ca15613b5b2cb72d3916e64a9300c118496b63d034c5caea817d41b5aeeaaf2ff18afab8965878fe2ac1f8fb942c5596ec52c55b953e0eb09ff2d25ebffb03ec5ff3f34df6448d96e7dafb4d54558d4b23e62ea8b6ea2e38e238ad5a4b350fba0dfe3f9548927f346a9343d357292d2ece2f7b34731fa7ed92a82ebcd311fe2c3f3117ffd5e4b195ccc167e440926eba728d834ab9a83953949a137db3ec36e584960fa3f85b753a3ec4d544ff88dbbb5e6de6872253208d7e4725e3eb7dfe7b856c59ae63995f9))))))
(br 143
(br 105
(pk 8 26 0x7ff85636b3754c43d3a99f14d86c20b244ab3acff02c277e49618d9ccca0e6fd9e8a65fbab0c2673e557acedc67ffbaaad059565901873e5512559b082c912afc42a1b00e7e72e9cff2d1cca21b7ec2c31d65a7fc900d9e5b0754f492cb4ec17582e21aa68b2c9d5a74abe0d85bbfd717ffed72c9397ecf6b977ef2790db20b9297d542a0f0d87a9fa882ed906dcd2e4f05836b7cf5e4be274b)
(pk 9 29 0x7a2e8a78c57d4957d3fb3e976cb2220d9cefafc36099d744dbb3b72ff085fbf9d28fcff8c406d38a3fe3426edb05b24f458eedc9ea5971c9c0fba33a59165f0d07afd0c2583917598c675d52fedc34dbc32a68bcd1898737e4b7251309b46e83916e75259e9b20e65da0f20d824eb3a59911ffbc0b774f75e5fe32eab3cb247f780bc16f115e51a3684c7720c1615bae39171598b0d85cb7628b8eae336c7fef159b76fb0aeb04274b0164b270986c3d59b0fc97e4d2cb490d7cdbb5dcacfb0d3f0ad7c4b7296d79c71aec59a77bbec315c58c505da70d25b4b948b7bc9e9b49927fcf175fc9cb7e5fa482f443f73102f7dd49bbe488c8565b3c6df3b5171052eff2f8b2cf57fbe441206f1619fec4e6430f4732b328b669d92f82fb64fed2b5761a797469efc12689c2ff6d266369c87ef3b8f9e5397c43f2598f1d76ab))
(br 141
(pk 8 23 0x4e5f30d5677b727291d2a0ee594432bf28a7a0fb62787bb47d164b403ff13cab218abfcef1ddcb1a1296aa98b984ceb9ffc73fe49ef9334b6d25ca4ad70f83cbe55b22e5e68abcf07c6175c9bde97035569e07c091664819ef4a1d6fa87e276a767baff83f67df8c43f927fa04ab59aeab5df2549b35c7d92fd249e5585c7bd3d16924b6bb968149b35c705e8b985acd2563bfed32d3accb34f22c3ebf45c1717ffe4f69d1744bf19d24fc3abaffc3cff839ef27c532cc069241d2c3b53c877e941c997f8d107ff1387d2e1b9e25631b20b8aa589c9f3b8d94c86bb32806d3a897d5eff553fcab59b4e0f25b3f8e3a854068a6924b1647d8fed4ead74162e632d22d240369c3e1a7a98d9ebfd7d3)
(br 151
(pk 9 29 0xc227355125eec617bea87e55ffb4e0f0d9642b823397674956cf78dfbb157a72bc27b329c63a0624468731f9762d7697f588b3dfff2c17186ec919224bd8584b7e07da86bd6c9a6305afe8e23b4a51af540bf1e48bb26c9138eebf87e8b0793f6e511c7bb92341faa8835787d82dc84c8971c2b25cadb1344e8198ce64a8bf796e25932f2ec9347206af4fcbedb7888ee68b2aef6259a75e748a9d7f77e0f9e3d89fbb4fc9a5426bf86cd37ed70d07d167c6b5e2b072952cbe1d55533b3e9d3a92ca97d3f579aa40cbf4a49047ced7079381f4be509c27fe27535cab73aafe390fa6d15dae77b65ce0b92fc99e1f7fc587bb523891fd7f07a5eefa5c776224bc74a2dfe504be9726f2c3da57f8c52f93e92d90244a2abf4daf59de3b9036bb964b7b67f9545ccbb3c4ef134b9aa39e7c966cc92485d5e5fe39b61324fde55d9f5b92ce604613a56a82ef918ac75308e2b8acbe0b9de73bf1cdb7cb73a2d2e6381)
(br 153
(pk 8 26 0xd2ab77c7bd25f138d57b091c273ddd82e947b636a720f7913d2c333a2ebd89c120beb813ce9262e7291dd5ae7be39ca278d7c9aa74bbe23d950489c6a2760a5e0f2453f15bb122d3df3d4e412ce794d4bb7625fdd4c5dfbc4f7305a7e5d7b8133902320933aecab692393df2274eb9ffcbb2ac2697a7e5f196a6fb7cabd8496156bb6b745da78f4fb13ae86b99fac5c3695a4e2f6b718c3daf7e0ab4f73194abfb7e89ef662e7be3aec6c757bc1b558ea34633993)
(br 159
(pk 8 22 0x1fe51bb2a62feed749d57212a21b67d3f618b72254c68ff27f9d254c2e4a754decc48b730e753316a8170d74a897ce6ef81fcbb1b537eb6f96398fdae5d85f678b69d7ef931138ba818bf6b44f724ed7f8e469b6d524bfd5e3f3f4f6170ff7b0186afceb49731c733a7f26df2ab7fa7591681917b744bac4fdbf4938e3f22dcfdf9e3de1fe78adafe0ffb5a48be383c01b5434cfbf6bb18e391613cf3adcc2a03058273f2ed795586675df2802f41c24be27238c6170d22eb35d9d5ba1b2bc26018b2f95cc6aba9a3defc136dfe8ea1eab)
(pk 9 27 0x13eb58b87c34939e1f69eb24d6456e7783f7167c73019f62b3bd02d4ed2cfdf8d516a7ed4ead78b72c2cffe13465f11317e4b721a33aa61344d107e5fd4f5c259b494b26c67ff0d6bb04eb15250b537e4730febc398f896dc395fea725f5a00f3cc17d370d1372dff473dc9956f89f9112d34ba3bed9875fca0eb0926929df3fb95e2653dd8b8ace5817d8cec4be0c81fb7ff090d159941362190b92812e5f1197b4137b97dcc5d69197fb9d7aac7306eca1854265505929896fae1a815d57dd87d379e0f89fff2492d2ab24dfdb2490b8acffe3bbe3b9de0f9853c2dbb09abc1fff3924a582c7fe7cfcd2ffd71d64b5f07a82ebfe7cfe949b33c7d8c970d7fb0aa87725a18e6db41dd51582cbe132ac1721a2983e959e4f0b29ebb75993d6c5d7f3d4f731dd5058ee4f18dc451335a27b190daf7e5d826074cd2b5b6e5b6c319e3b9ca17394c53bcab6ce56707ee99f24c694ab8ceeb0e73e09eca9b8bae7e239dbe78d138efb4f1291292f15e4c35f92b3af8bee5d719e3b9de634ab7ebc608b3914fdfe542b84b2d862b71c9eaf4093fd75dbb7b)))))))
(br 112
(br 100
(br 170
(pk 6 19 0x67c0fbafbe3bfd9f01a76ee25b2897483581b4eb3e51959cff8b365a732a499f6d6f99f276182b6ddbe136209d1)
(br 194
(pk 7 22 0x1aeff315131a235bb64342cf8a4c124b1e5dfc4c76904babbbe88d94c35b27d11fff14cff39089777599ece303d387c7574b2bceb67c26e38ac8fe57f92ddf181d99ffb669ce2c2a989b3e8aee387daf7719c973c1b279a00c607ca628f258c0d536131b3c5bcd0ac4ec2fb2559ff9e2ff47f3224b44324ace33ffc47de97)
(br 42
(pk 6 16 0x5997708813c7cd69dd47bb48b99c5b4b11e03fb024f7fdc9f297526b7668d2ee113ad9120d9f09accfbf16530990b62ac0cf127081f8d112b1)
(br 218
(pk 6 18 0x6eeec9742e5deccd3adf6c8499d0fe758e5cd048b6b7ccecf69f8894df3c49c4a540b90f8e25c3017f1bacf6127c5a1b59dddda973dc4e2dbdff666d138e1366b652ef7b1)
(br 160
(pk 4 9 0x38e435fa898a7f5dcc6cf671)
(br 226
(pk 7 19 0xe5b9c775bf2912b361ddd6f8958bec65c72dd8189411b09818b6fb446ed19d92dc12862a613cd30371df79c5440bc98bb981a593ed313adf3105d4427935bbec11bdc15e55dd8662a2fbff)
(pk 9 29 0x4a1724d7731b1b4574e997a4bd5df571c97dab924d72153f7c6f8a977650f98d2e17593ac5beca0931a982feee17f113a4cc0d82f2aec2b3259d637c6b972889d92dfa9bdc2590c8e630889db6ff3139717d9b7288877725988232569c3c18199fe3ecbc4351fcab7d8da2772cc6cf5dc5734e525aef5e2e9b272d9aabc249e3683cbbb29a52bc5b63c6efdf2adf61a89889cc33c52957658b573951272d4c2e97ce23035dd9e0f089f15ada1fda767db27298a4d0c55a0c504df15255be172ed79c7cd2df21b8f53112c6eae112e3abd535ba5c6fb36eee1784bcca0fe53034987de3ddc4eb7c5b39765119e386675102e936cb112e6897fd2edc672c3b82511bfdae9242f16cce37c8e113bda7e5225eb303047bac325f1e4b0498ddce5512530316c6f9eee59ac27a63031c9ac3e1b515bc4608db2970b8607e2fb633947769cef62e273948e1f6bb38912f573bc698deb3037faf39a12868230fa23e50dadcc6789508acc1b49a3d81adf7f9e3867b9cace2d89c11303181a5a4c1e2acf5dd9c4c64f89d879a25a3a67f)))))))
(br 145
(pk 8 33 0x2fff606c8b9c176ca1c94c65599d36a9854cd10d28df8d3607b615af27d6e1cbff578061f3bda7046e7bb33d2f16bf2a82ed927c72872ad8209b7c9e036df27e79348b0df62c8947aeffc2a7fc5906d3bd5c772696eff2a9ada733f2e9245edb4c1720e7a15bfcf6062b8c573d9cf7acd7f5e1dd564e0aa5527451716faec9ec0cdf3fc67b0315219de1f69c6585df4baadc5f1c78d1578a256ec9a362df30fde579419cab0e7945284e9f67d5e55b72338da5e2d82472e5d206d3ccf16e109d8186a2d2c7bc4593c3b4cd330c9ffd8193e55b9585a4122d99cac34edd85d7287f4b93edc9527934ab117096db2377)
(br 105
(pk 9 29 0x490e52d9eb224a46b714cdb01823ae05c1cf108d789f55dd3ad7f777f8b65d0b4cae3d14b93d84e5b702ed5c89579d6091b1385d112abbadcf1559d637d85882d6105b6f954dc65fe418b62b0aebcc44e37c77153c5ca788824f5de7a7bca9778a6ce237d2e77c582be5bf1deeb3044916dff3f89f53db2aa5c3efbce5d38aa263ff6def159563b98d2f7e3c7de8b1beeb90990675a5db75e94b31505c03493be856a67298aad4dc835789ceb315819770df6278d12ef1672d79d64fb4e55b7c60627ab7e8889561bdf2e150b104eb78848fbc4ca0b0b04ea85b9d16b0c6377329cbf1288584157959efb392d92a8270743b5c9ec8966f10ae1bb50e838b52fe527cc33033ad2ec884dcad3806bf5e5a5ef558262acf30338e5b57dd2bc9eecf7abd91104eb1c687598244ed74b)
(br 85
(pk 8 25 0x1cb5d8c53d160f044691d0e935793e181ff98938c0d8c4f303d2ba152069331827875ba88449f33c58abbb27974ab63ef3de2ac55dd57adc17729558193c378669187ada6ddf313586d81a5947ec9308c6bb15d12cc0f943b897ca1f5e526ff59a2deae5547829a6aad847d49955ef2508a0e08d251e2084c9ae5bb618c4abdb36d6e9ea3caad70b03cab5bd783bb1f127c55f777)
(pk 9 35 0x34ddd74248eb7c162eddf3fca2082e419d69e8c84416b35bec32b43abc5b33a4cc45dc34652d6fb0d34cd4f84b2b7bc166731319de9382f1512ad93977ff364861ef69f355e9a0f5f86dcb4798184cf7dd5b96e121a67d22b34a78b72b6257b238223edc9ef1310bed89e24e77de26ddfec2705ca89a159744f4906876193e4767977fb31aa677bc42a696575e277f90c7715511567bd7747ab5362b60869350e019818b7a44e2a432a7e25dd3e7b2cc7444dfb181d7eda52ee436cb5df67799cd62d981a4cc5fea22715e3944865162d38c4b65ddfe606e71befb1a5dd4109cce75bed85aeab6d39d5db2e5934b99f4f3bcd66c98626d15b93c94b3fe5be27b1bb96e975dc96ad8c0dde61a189d606d931aeb3c94b65113dcf303729d645d4577f7c999a2d8aee59ded73593c4fff1f19ea326ce07e9f6c078cfbd2e2c0cecdfd09acd5e879315581afdb2303d390e5b22d285be5181959166577f797e6b0d08cb8c2af9eb6426c17292ececf9ef8f7557ffe1551925b84f2213afd3cc3579444e9254f79dcbb1e4f088ad0ed772a68d68720d6e1ac367d1e9749078b6e719088ac9e9fbb)))))
(br 105
(br 155
(br 165
(pk 9 26 0x116eac58bab5a9c7265e247b33c73c4bd41f57121fe9fb3fdad9fa1f92b96367e8e45f9edb873624f6d87827b0b0dcb3d2cb8917d84ed17d903f00d82a990c574bb6589cc7309a5db6d4e1fb95b316af2aa243a9b6cb2fbc98fe5b87912559a84cbe05e732f92b6476c7f6165303d562ae38ab1f9f63627cf58837ecb26f061835bc587ee3b12ae18c73a8be89bc805e5fad1ec7b07add8b958315979cad47c159e9d607f07f9475aac97af0ef653f2a91213bb182bee52ac4f131d88b44bea4372dfa1fed85aca3a95256c96f3d091eb692a9767b8e391ae5ca314819e3fa351f83fdb2249e0fd5c60fedd563056eab106942462e62256fbc57c608c51cdbbf4ec4f17cec12ad57ec861d93b024607fa5f314a1f95318eca7b54bb23b6dca4ad2af18a44f2e48430e6eedc6ab7091fa13075689ebb7b03cf694b7d7bf)
(br 156
(pk 7 22 0xc0c56724fd29cbae35cac3ecf5d614330c941e1a4727d6ec11960fdd059944cbb5e69c943e25af1f8c88fdd9cabb0ee95cb05c6fa5ca88e6064b0fdf855893eea9121fb9412651ca393d071907da75b98522b27295857ea190b8c23ebb5e0fc4c39bf34fae2ca5b512d3d27b4ed710efc26af5f)
(br 171
(pk 7 22 0x310bf28259e32c785ed43b858120fe9b568a9cc8390bab4452409b9bef656b5470aadeedae6d88e565f11ea64f6ba0e4a4b1a0887d56ceacf3d55a4b4bd8fe1e82e83dc4755a9ec2bca83ad6ccfbb495fc1f390d5c623194c2f2dd1da9c5722a75c5818b89c8723e07f153aa6433d89e350704dd1ca923a8d4767ae297b4bec3c5f4f6839948b817325f5d1ddae921cf541f79)
(br 174
(pk 9 27 0x1f6db0479b3a93ba7aa22ef965a53f00c1c456c752f8ed1c4412732d1cc5d3b1178e4457a4b06ad4fcb28ec2bcaedd86cd3877273cb70f4f6d20d2d04822b21b48925ca1eb3d917bd66972cdcdb6af4daeb0b8e7b5c9156825eae15de5df72d243ddfd7403d259476fa17c456ecf61aec1c47315d069d5b73b5e4b2096a1d9a9ecca0971ddf61a0e1b55b5e457119ca19794c38226e052f9d9cadc630cadd6397ca41dd85a2faf25905deae8ee5b498374476909f5aac54c44030582409e2511cbc9b4e58d77d9e5905cc2f0da53f4b7dca3b558781e1652f12cf354b17c961dfe8d414c155a5c9445f659c41ebb3267b08c1a232ad52e732adb6af229af9fa0df2d295330d3f3b759369037db6cbec8cf42cb0622f7b4efb6d8c2fcf1939c5855855a4a196557895cdb2b34fd832acd5b7ca0abde93cad940a5cbe6a9600cc44dbca94b497b0cb2ca091d665f6db09a846e8f93f30ccf922e3196bf97f1a54ca838f56a30d6e542cb735d7394b73b0883d076bcf43dfca5497a77229f9941e83b5ee92575775e72bc76c018adb6e61af2aac3b617d82db62a6abe2acee34f40a4a32129f)
(br 180
(pk 9 25 0xad2b4e4120b6a74460f1a581aa6fa9ea4dbdae269c33282c1e63986392d5c3d3cd511de44f83dfbc72ef9619661dfc179e08b6c69b6d2741b8bf45df2d125f1d6bc110e74d4cd2bffac75bc9c7fa822097ada564c188939694f8227284aeb50ed5a1a6959d7396945582e621b4db5d866aef8e5b297d536bae2727574112c469e6907e7f127540fe54be2b049bebfb35b27929b3ae558d57f25c1bbe7ee7971d4e7e9aaeddf15b66f2150dfe56d979117e956cf9b0df6098868782b5a7acf7360f3033997c85ebfb97a4e5308bec16a05385e40da7693b59b6c8339a244a6a2b2fd79eb0ca7662ba89217a9bbf4317ea5d7513b6224df276bcba6293c7e8e250f536651cb2fe582cb77bfd6c2e387e0aaede2c1979d62b7db0814ec3b6260b5188d706ba4183d664fbf52eab3c5b3b661806654d989d5ea9d3d30f04b42b2eaac3b6a61627eed92d2e890c2ca4aa991f9511b3d36b7cefaf10d3ad865ddb20cc5cc6a2ad12d2be150ab5af1f)
(pk 8 30 0x4a044b705f5356793e25317975add9456cb2c4fb894f5711299b3027d589713e9c4e11657581971d4e1ae7f59e723aaf2030d99e86f12cfa9914dc4c464f435fa60b1225a9c449f3aad456385eeb4db16713ee32ef1fc114f2adc0c4e3f50d4fa55f2d14c8fe0b89e88cebcf0c4445723936c893b9177f15aae4f5b719a4ad9a556d4e371e78dc62a170b5ebc5f4e05cd99eeb976af23f9fbc48b54179d6951c35728a8259e37dd7e252cb73d8352c44fd5b255a7a04e7854f11992234bc5e4e5ed7488d879e08b3eccc30a88e0cbad2ab25ebe6ca588b71d82d395b10c42da99ebc9936c4f6131392d1f))))))
(br 163
(br 143
(pk 8 30 0x24a898dca1a1531059236e6faea84a7c4ae8361cb24b993aa72c11137f05c7ec9e39829e05d71d2254b1eed625e55d543aee232ed544f3b2235d9beaead5cf50a96c172c99426e51bb0adcc1ad73d4c75eba872acbf243eaa9ca657eb3d3d1ca1d2c2a73279dd6afc1547ec6c12f8a9deb5b27ff13283f13248e662bc4be2a8933cd69749759a45468ff2dbc524d65f394aa232afe85b396265f152acda4fce64feab0b89fb2395cdb276353f2ceae91943dde2e312ed282e2b728b414ccad76cb8e732ad0e25cacfcf15f34a7ae887e5153bc182215bf2ac5b3bcaa3b3b86494b2cf36ffd2ebb4943)
(br 137
(pk 7 25 0xf79e811971df6e5dd8acd56cb6ce3abc7e4f16e162b61029d9566537328898558297f2945a4ca322b7284c9e8139b0cfc65153995651afba1510c596327b4b7344643ef69473e299750f7e1ecec26be34a79442d86e5611dc3f158bf7eeb1f63b96da4f57545601aeafd0f6638f84e65593fbb5784c43c9ba495f19571758cafdbf1175d6780cbb6783)
(pk 9 23 0x2ec3ffa0baa79af3d3ff94966b068f826c6c3255da792cbe5504abc54e3d9b6c3b44986746dba27b5decd77f80c34c7a4bf137feedc5c173598dcb027fa18c536c3712c8bfda9ce5430f956253392de1cc5dae1634b949b98315c271d884ddd4771cb84e6c31fae9da6b4b2eacc87e3bd8be59d15d9455631735789775ca7b591645955b5d0707d253d5f2a8c5865b20e9651755fe1ae6e53b6e9fef7f6007ca2a1a4ee182c0a872ad914f4be633b2897d76ba7b4534d8eee3b49ee6a9dfe87b7cf187cafb13e1c63fe150b6b8e51d84d029662730ff3c18db8990c553d7298e0b61ed8eb1950da4f62abe313949e979c4e3bed560febc37c1f6376244d645c63ae67b0bcab32e1308ee3a85cc276bb3ef0cad37dc4abda5916bb8eb706bfca8552c39ff98556d71fa1e899)))
(br 143
(br 152
(pk 8 28 0x7fb52b9e6911058ad82c2275dbb438877644955ad906173a77adcb3bc2b3ff289eddf5c875ddc3f974d20f7fdc4ef16906656192f223bc86d3bd60fe065d151f9413deab15ffaff72c729b3bdf7d45ed8f7d7a067d4ab970fa07a25fe72fea7a8b4f1a8b89739e1143bc49e172ef64af9f9fe0f7414b9ad119949e32cf12c724f104831974eaf78845125faacc44ee60d5adfed3c58ee32e59debf2182e78ecaf811f163)
(br 156
(pk 7 22 0x2a3b72adf358fd760b9de4b33f2215432ec4cffe582ae59fce537dee34a1de9ce55044b3f2fc7fb3efc8fe4b0076f8c551712553f4da40cc69e82ed3cb97e4b5da1dfe0189d3d318892b05d6f87e9e5c48e4f2cb4e6b05dc4a8906af78a7a09ff98d77b221bc4b2ff5fa7a97d72fda767bfc94ff4f5f)
(br 165
(pk 9 24 0x3940f2ac7f4f5df5127bf503c8b9adf577c26af517597c3b00f642a8918bbc22ff58aec55a4af1f8ab3b7287d6a7e80ccff7aaced443f1c99f6ec5ca15bb28d98c1958799fa6e21d79e9d72aedb2d71c9dee5b1fc638344987790556e2d4eb172af3b5cba800e7f224efd4d765bb0e7b16972c9444de4c36197e530c1c3b11d4ec05e619e863837be747adb8e47ad999475bcfb2c7b88bef9679edcabc5a2a2b7572cca4a01ab4865c43db25b1ea45cbe6a6b1a2767a9fc5a77b5c726b193293c94890036ab0cb375cf0d2730d66e3b4b3c55f55dbab96ad2d80bca2765980c756a306ea4e6511c7d9d05bb8f7c274a00ca9c5fd909c6ea71cb2acf2adb6e53f47e2ad3c277318db85468341e393bc95b2fd2d9fabf247bc7e65139ef0f54deb2e215e5ddb04432b3966447927eb1737ca3792898706e5aa655a1f4855ccb8af93faa69e8ad3f219ccbe7677c8ec5c68b2cea1132a5d82922b4fbf)
(pk 8 26 0x2492fc3510f72ae38ee4893d163b5c4b2254d9695e4e1e4934a51a72a589656156eb729909cab12c69fa4b322d12c3c4b75936a53664a18352494eae2566a275888340793ccb779423a70ac4333df1d41b16d906d25c5ad5cf713ba0912bfaf239b8a5ce5e3bbef5bea3b91c15f2a798c2232c5d24b65d2feea1dabc69665b446d390c56ef85664b3630e2e25b192e311826bb870cac847cf5d87983a72ec569e54e4a884e2d91d246df8eadd09efc658622e9d5db751174ee1c1a5617e64e58b5))))
(br 139
(pk 9 24 0x279c48444c091557b545989f031068b448559fca6793ceb355cad2bfbb03e22766789212d5a57e27f29ed2f3c422c5c73df3cb275a7a4708af29793cabbb0a9df2c131addabc6a55ca0b93f3b551222a9c0d5c6d53d7f45369c97b20476db12aa7a732fabc264a0a772ffe78d20d3c2a228b3f66c48a8da619dc75538ee30a67b85a3e72d16d2559d916cae3accaa27e2992c9c4d97eca7a9a76d791504c558891693dc8e27abbe63f1ce3b527a35bf59a386ff9596ae39e78ee2a65446e387cc715374bc76ed0d10c8339abdb677a6d25c73287c94ab4535f9396c06e7b9667b4a39dffe1e396ec760bb65cb25fb1a5866237cd4112a9e9c4c5823444fe0615e397e4dc93b13cd456e57127322455c76c89ff9be99fa725e117159679ec6a0516c6ffe8e61e27889cb40d3f02fb65f046bcbb874b84f7378a7e5f57aed2e89054e6bb32bbf11b177d8462db30219e1743abd064ad771c223b02e268b63)
(pk 9 29 0x1efbf098aa7e656199ffeefb087a0916876b5fd3ab05793199bf494392b5c2217e2333cab8e2da2ddfff16ef79d45b048df3187f7e67f6b0c228b97e8f4430b522eb7250fc8f45ae5fff99586aadcb94812b3fcc586f79adaee51c954d7ec3a08b647328db119d276a7fe632a82c9ed4e43df8b58b94bf6a88c685fe7844350fef09b2abf0f888ac6f8ea0adf988538236b8e6400d856f9e8e67844cf1f2274a6d90d044326234032787a9561cf1ca2e5fde7fcc2aaef96e5525324771dd5619eeaf4097f3c222d6b86a1c2db92fcbff630b9454e44b891c93e1f49310d45b8efbcf63bd8a27da2e694ca98c17bf678db0b6543e6561ff4dbbe634096f7e3b8b5897e5ffbc157dbd985f79e3dc0b97fe31fb43d358245a5f8d1298538ca6796d5e4fee4ff511f97ecfe533f0cfb553571d6488d445b9aac2db41d0e4f88dca5fbf1ec2e5597f76c30f7fe7bb13fc24cf597d97e5bb317e224e7f84da6b60abd6ddb2b8bb7fd0e223b16824c3f7986644e55350dd23b4268177c35a5cb31aec1354d3efd368b3571c4e55ba4d9fe5de90fd5371c8e3b2786d1316e44e2b7d8788a64a8b32ed71ccf3916a1d666a270d3de5b4b)))))
(br 175
(br 63
(br 137
(pk 8 29 0x2acaf7be7cd5f91735a6ed5d24af0f3df4436fd87337aa756ec9b21c7982c4bbda66bdcc19fbfc02dab96c760417d11680a7782545dcf68e054e9eea2ff158b62d1ddb93e1504eeadc56af188faab651f70e15b15dd9e1d9504f6c873978315af38ffe8f3fcd689f6af02e898676bb282318f23eebd99a8732aeb05835107fb662fb558f8c89add1520cc0ccfc35f956430fd1eff5133d8887b62ad3ce3a8b964f67dd9865a4e09abca29577493ed35764f0b5f6765d8a99b861f4b90e835d4fd9f4784df62773b6cc6af516b53)
(br 143
(pk 7 17 0x6a554ad70fc9178a7e731acf72a91c733ded7b4b7ba7615ea96e9f8af3425f796c619d997fca0bf6c738f22d17efbb4f456bf6b8b5fe39e1976ab0cbdb19ffebf88c598f05bef66a58ab4f2712dfe927babc1ec1b35742bf795e2389936964ba196e8b84ffe31c46bf496a6445a360daeed97e1dc4613558d5835d2a86eec4b8f87)
(br 155
(pk 8 31 0xee2e33527855bde3e49b7c1e5a0e2654e8d7058925ea18fbc26c3eabec71d8b1c9b529ef2a9f8162be51a82c1c4c755076162a9f0d529c3f2505b6fde0f3d92df6c35b83898eea93bcb75d42ac55b107175488f55d72d7857e74f41f2fa1b695d2dc65a7c55ed87e27dd5920ffd9a7491dc3c1ec989711e78752ae0bbacfb6c9a4713caac5769ec78bb1e5d35e260e3a8f68f7e2593dfb11dab6d747baf0ed568f07ec75c5da2cca6389c4ac357d92443d712cf73a39ee4b27cc1c934e1e1d43d28d63c3f11efc0fe3c9a1ea298a8ab3b0ed541c4b20fd224f8d6ec554abf1fcd)
(pk 9 40 0x4767a75da7787cd716433375d6e8a7150fcc3419169daf336ec8b6790db2bb3196ccf872ac45c990d248b1f0534bde94cd6533ffcdb622d2712624c1553bb24dccca4e1fbfc5adb45cc308c3b88c1ea4e628e056a716858119acaa871682d11bff9c88efc1173b9a4e964469ee560cf624bde6e3334ec77cf55b3366cab6b9762c7b1763f2471a7e1322d8bb5387eea8efef6955b6bf1c1fb1bb43b7bd76928f2cb59d48666ff99b7e3deed0eb775f9e67ac99f7147b5cef2b6a67fc92a7b267fab8f7369ac3dce266d54e4a2cd9ed359de1d73f48ea0fe8f2bf4e2d1c4e7dbe67ac98e3d59e9f22c77cb470b28ed79b26d38e6b8b635fc999a1f389cf4da9b5f90ddaff4a67b895d15259890cd6ed691d93ebf4da93447833069e34e7527c3e4a7be97683fa9d7e55b060b2e29e2abdbfdae9211b50d4f7c39cc5a76d4d1e591cc23135b6b32c993c4fc19261e04694ba6522e4e2ee4f5cbb8386becbff30696512d90e1f16c4ed77fa8df983559ef62047cff61b))))
(br 77
(br 155
(pk 9 29 0x4da7734bb3899b6ac7f579cc4f11f4e1fbf41c864d888aa9445b121c78c3bb08cba5ffb334476cb8ead9b0464a4327aac2b52e8f7e3155478230f871177959a55a6d5fb96bfb4ef59ea1f92157b615724891db9cbeb54e8771645b999b1e45981879361fbb18956e71ab83d1e5a0fa19a721afdee0e6223ebf3dfecfb5fbd4393dd1e11a230e5545dcd47b0643e26e226d4a391177121fdc55a0e225e739efcbf0f0ec55a508c8b2fa9e07a1873cd929626c2ce38f95722ea68f2a6948f5fbf76c4ac0c0f88afd3c0f34a1b8efd27f1356c6a55b51f5d3da74920a0fa0c410ab75bd493b6731a89abc3b9e847f631e5da3df6118ca7adf9cb0e53d28660e5b8e5dd98becf64fbf5a76192d3d07814ec62265dd7aa8c4e6353b259f81eb75fc464460fa234a546a4bb11a936e8d6ddb67322e0f11e4856bd1f5309b8c5956e25a49d83d3d57af8bba98f6fb4927171d76d23e7da4bd4430f5f889164587d89cd1ee24760f1ef7e939aea1ef8b9ea2b61bebf473ed0cd9d25fc11b4c593d3222d89c7559cc95f63b5fafe7b3927a4b254d8e57f5a5dabc8921aa8927662ad39abd1753d7)
(pk 9 23 0x754f5d2d1ddb6256308cca6b6b96ae5f92c76c198c9f73e9cd0d9f6c47343a48799a6bef39ffc47f07b8960c8921b9dfebb2a8b5f67aa389efb7f96c6abf6b829ce046657393c46319ffc7695d83d7ef627a1f1f476c445d2c167e8467ff384f764f3f5fed41b550295e7fdd8abd83cfff78371e641ed8c11fbda422ef622f7e4a8f348e49f0f2fd8c08f8ee707e4e697e7b4f1924afcf52d81e862d1ea77b65ce3b5c55e5587ed735ff8af7bbb06b76632749fce0fa7117dcc2de391708c1e92e59ecd6431cb1fbf15b03c89459a8ab1eff9ceff3383076f624bddd1b110b4cdeb65d6a88c87c19ccad5599b1e3b3379c8bef91ffe4f6ecf78b68b895c7922795b0e3b1b5f88fe5912bad392c770ef4895a57e3bfbcffe723c6d250cff3df7e133deff559ef4b17e1d7660e232787b03))
(br 91
(br 113
(pk 7 22 0x638e5b661c3fbd0776e784dd2ce62fa79ef08c732585323e89265b4da09b191ec4bb8b77e3193c6c4ef2aec5582272184cc68747b2873e5b6c0a08c9e0b3591cc6bf513167b061e1c48990c1f0e6b17e4d257ebb81190f26761376a2a737b0235f8e5ef5db3dca0f0f92c950e7b0d93ea62f8b40469f733dee5870d8d41f1ea9bb44362a2470ecb62711)
(pk 9 23 0x44cd8f22e7bcb40a61072d45d3a1e9ddddd51772bb90b6bbe797c33ea9aeeea9db9db84bb70e43ec9b68716b1181aee2a4b2f8589f12c385a96089da3dec7b0f91d9e5527dc760c9662a24d1d8f7774f08b8890c96731d828e6ab1eeec60667d4cbb365766b928b25279e2e55d92b36fd833033b571a3d53de9a251d98d53177e82558a66b6973845832d0bba9b176d9684613891cc73b8dce6b6babcb583608fe7e9606c19ac22e2472c119a9a1190cea7130736edce2544cb18211bd8c0e49899f26165934d79afbea0e4327924ed7e1c27ddb6cbebf2aaee1f54c9a66d13197e54c2311253b18f0298eb1eed4eafd6e6dc38ec7ed4218a9273d76cd01f3da987cd37fef0468f137062edef23b8935a6f3ecf21981a8baa9d47b5069f179dcd078451ebf73b0697af09ecf6a435599e6332abd869e93ee38b51f269f83e2759fcd8f61b066064f54ccd08ca37ee613e9349cf28dae2416c1053513531a6d1ebf0464f0510ccf8b3de9a6064fdb27))
(br 84
(pk 9 24 0x1e25f5160a2c5f16a7ad3b030b6ee5dd89774fabdc72897d7e4d0b2aaed3f147dedb3540a5f6e41f7318efc1198187e544463f5dd56446197b02b649a4f4be3b3cf5aaa5ccf4f196db135e2875f39ce4cda989af7b05e3937c8b7321c7e2f9ed2cab5b84d390fc9e37dc75d83fbf1579c55b41627adb28b478df7692cab17ce408d3d6e1fe90f6e64d2fe889a9f3f334e6b74ebdfca38f1687f25b05eb7399280bcd6cb67956c16daa61fd789f728cb2efaad387e5d828232a21f34f6752aa5c9e2abf67d6e5598b3c96c6d47b02c3e98c72bea21f6fc8e5fb5b8e9e27eda4cbfff1ab3692e71897c41ea8953c425ff046be93728ca3f76b9896879e8aa9308fbc49b53df448b355cc933196b8e9eb100b682635f69db29f9345fbf4f5ef5d82873624f7fc0a51bf60d765527d265bfb)
(br 122
(pk 6 19 0x1e277169e9cc6b6060b4b18af15f8973d5bfca9d05b0367955fecd4461135b71cc97f627ce6f78b5fecd273c6885bb570c59fa5c2a833363c2cb73db)
(br 86
(pk 8 31 0x34ebba4c8fe765935e227046f71bed44f143f7c59f6606bba23754ca6ab7bb4fe5dbde4476e6a45f2a6d0ed0cc79132216c606eae44b94a3df770fe6467e27ac1845b9328d3fbdc74ba235dd6e44b03bb3ddbe1ec86eab8e2d9e8e4606d59a4a4f47df64ba5f2c44627a99aa89be7290d3e5f2ee32df660c966414a6e5fa7ae54341c052efca7b67a0e37df69688de245a683d87f0ecef7f845e21ebaa83a237dd4c4abe646889b2e912ae1e33d8b54f6c322cf32d073db352c3d13baa5f5178b9867ddb571c22838232aea9aee6ab949a606dc8b5b6731174f9ca9683)
(pk 9 37 0x18d7c234a7058ee9b43e7b4b98dd578bdeb7d94d6ecfa299128f51181aee9366b3cf50584bd5b8b60cf54da7b25b1b56ae1dcfeb760b1c44fbcab73a4abf75954052fa3c9da99f2fa7c45a69ec6296582cca2d253b1c46a65bab9117c0aefa33d6e650d92d771a73b78a5d81e7d0cd2446c1929cb40b173d10c2749aef16c17bd29fecab90630360cc896587c4e9393e7bd3de2bb8160a3b09f94e65a68161199f826472980bd56a60c9ffb33dedc74f46065bbb01376aa2dc965b04169d5bed96449b16431dc6f8d6274b0711367abb13ff6bf3b4b9073f17cc0d775303b9da4edbafa0b0b8c979efb7556fb512d3e9e9df284ee6c79658c50f47647bac5a4b16cfb5f11d0cf1606419f79e1b289fb55cd554ced7bd7e6b0d8b69eb7733344e2699ac1b4ecf49882390464a0b9730583d6e4dbb811a799ec716be09e2e5389e73a990666f29cb3fdb)))))))
(br 91
(br 189
(br 155
(pk 9 32 0x353ab955abf4f51ad93898e4b3097dcce4036196591c7e95e0cf53109b6aad71ce583312cb25b9629b723987811965b729f8729502ad618ab4b692191c558793e5a16988d8d46a953f23983cabcb08ab4b07ab4cac35b8156462bf0fcab0ad2dc745b0494e0a555784d779a158a84f6c622b8f045c64f72276bb2c8b5ec40dd87e7bcf1ced5b9579ec55df9884c44311125b0426af27c16cd788c8a59cc2b653942c2bc3397ad817fa9659cab25f88823334b74bc208af822c5ec45b1b32688608d5e1312e102aac46b6cfb0edc412cb158155e2ae06ecbf1f8c59ac8ed9865b2f3c43f394d4267bd5e1fcdb982d665526827764daeefc734593e231e12f2894ca08e53f6140b6d82dc814c45516432cb26a7a4bd7d14cd48f2d394ac59396034f5824d282dca58c73d86bbfb)
(pk 9 30 0x1a481046636b99706c8a4b95b93492c979946573fb60cc4d3022a1f82c56360db9516875fd4dc72fc44fb08879cfa58456db94532717da3cc1672cab472653117f0c6c9f02daca995bde8b0791dc718b3c45ec2b3daccc5da639ac8e0f2c8b6f7969aebf1cb728771db2974954d9e593592c0a4e0ef066960d76632adfa3d5371d44b2cf6a6784d133678e1dd4c92bee5b50ae5cab9facf0b2ac54af2709ad44e8f5115b976c72bdb9d25e24d2ac7615b557a88b627c2490f627a4d37e0f72c43bdb8f9e54e5d166908c5b111a48b829c446b5f83d8e45bdf9e6ccb99fdf34f38232431a567ddf7bc9f2fa8b8e276cd4cd4e515139db99b277c36cf07afc1743e9811ccab25e2be526b6d0e628f4f582131f84da9a3c5b1527ccf9782af7853f33c9d03762ecab3bcb29b49f59df529cbe73139aa9b5b219e6aae3bb33d9a3cf64b3997c4b07938238b34a4f384ed9667ed84e560bb044f898d6c34a22e041b2073f4a5ddf4da40d2495b60b258ad825435a3ebdeb07afc87137bdb255b9c11a48888b812488f2ccf3b05cd))
(br 182
(pk 9 25 0x95cc73f78d35f0e94e2567f7d911db544b9c46a876beab856af39becf7bbe9fdb27bdc7571d7811d4e2caf93e231789ef3b496716444eecb0ad37ef3991773b3d66efbed0fedba997fead74799d667b25b09557e1b303d21cc7717ef2fe7c08811f7e6a1cbed767c5955f5494485ff143f8453f16798199d6ee67797e2c4109c954416bf571a1c4debda894a8e3b4b99289bb053d2fb81955b22a17093f7a3cc76c4b823032d3051235efb8e3b3dfe23f1aa356a6cf0118b697de66ec9efe38e69d356061f898119ac5aa2c1981b81aa62d9de550dafd24d493f59724cab676d9494b88fa5020a1ce7f7036a53385e9705deb7eb5d24d53d2fb1b56ae44b64d39f1573b4f04fd2e3b044cd40ac88ed561cea6f7b5d9a55abc54dcdef278e6c4cd57aa673157b4a932a6c0c4f5fcd6cd499de558aabd25127bed5caf2710ef6737689cec05d78fcc5)
(br 196
(br 120
(pk 8 30 0x4f56d9e57bd4cb16fb18a458983622ef8efa17496c882355cb334aba529f613bb88108d7beca977430d738aac8b18a4e9572d84d96d2f1269d9d05772591208c6b8b4f0ac0b4e0b83db29705a4938b50ea2694b82d2467e693fac938b7d8ad84cf2d99af627b02c237d7fcee58268bc193c2d1b0a84610436cd59aad89b028b6719a6fa39617dafe638b6f5e799c86bf0786c9ee58236e303c3694abbb)
(pk 9 29 0x12c5ac0c2d114da4d66e77d85a1188f9e35af95654da8511ebbf69e1cce1c71e4f6a2bef4bc5a498790e9308cf7c3f93e26a9965b65267abc48b87efa97f1fef32b9dcb278a988276efb1aaf9cacd8133423db3de8b6977cab34c9b96814d9acbecd6796c553521bc4ab155795fb78304d5316c6c17c573287fb626a4c1e8b0fc5a8ec496bc8bf076793eb727a7623b89e504cd556afbb8cfcd25a8a6ccd606bf219d96cf8d9af21edab8caf4a3b19a93088c59e92c3f1d981ab8cd58719e4f23a2cc0c5acf882db9eaa611571929c61de0cab35270315893f776710fdcaf1438a90d5e27515dcfcf1728457713ff645c1731027b64bc5bbe817adc757af9ca564997cc4869757b51ca2687f058acd6dcf12a25adcbfd72729298a33fde72dbb64630fea9b96814feecf172aec89924fee5224566acfa2d53023bb4f3ec16e593c897d59f61152aaed5325353b7b))
(pk 9 39 0xabfdd4c6a7726c7f371aad82c56c2d727a49b3a1ce494e3c587bd2119a4443d0d6a7910e7536bed81b2f926a6f69e3175682c6c869649271ec397692e92a6119a62c2249ed9566d938f696eae3ece6369376b28e6399265a361132a2c8627355f471c225f5055e3925811a7956277686d0ec9e8ba213d08c16766a4349e0c3d5b6a236d660e5ce7088929e3693050953d54590d887770235219549f13bb58b9ac8e73a5db835614718a40d3b26ab64a3940847de13fecb627b130423e0e91cda604d3531af5cd25b38e119a64c11fa99420536c2db8b54f4aec9caa54d284fd4d0e2da7583268acd2225d9382c73db02c9275026b0892fbf341d50fda2d5fd25d6da9d6e2d977361124ce7de77a75ae3566e926d2c45e0494d2d6e72a86c9276b53b5a7881f7cf46b2ec0c4b01d73eea84672d4e592dc87a0e263a5ec29d023054f5865f1a587894b157fb1a7ed3e762589b6d5e7124766b069327d5602849531aa39ea552ca5ee3a7409436ddb99a6a01872b24a0df472ae4acd92e3b9d2f2ac96c44f0b71760dc721baa1357824ab5b98bec6cd25f0486d5a93088d5892d5f1f77))))
(br 77
(br 189
(br 139
(pk 8 25 0xaf1fa0a6b0eb327c32962a35621b011c382cd64b0d989686493fe056509eec5f2590ed623027b79a1a92c5ac6ee36d7c8bcd7313ed21e3b0be1dffe76644f2702cb4fdb325e65813fdee6b36c763f3fda43c3b40b185a361f502e5ddc272d8818d6ef9a0cf11b561b983be9bbcb5c233292d2430d848d4cd4d1ad3ec33287a351f9cd2f4383c444d669cd2f1aedb15592e6db5259cdec05335ecceb7cc4995b91eebd66476bbfc3225af870034b43968765455dd824c422272bf6c81599ec96e6d52d6d84c11afd16489545b4fc9f0599c2d87259259576089513cedb913862be137372b5c877bfb)
(br 151
(pk 9 31 0x17e9b7ea5deb72d8b83e04166539c14c51e5f8ab45ed80a76ae55793fcb259cc6a760f690edb68b05c144d2f93e63b4cb8d55e94815783dcb258fbb8ab54e1cd24d5fbde0b87e55a48ec9cb316ef576dc9153987e4ae598ec2d2bf07ddc265f57f45aa66a8244dddd2405eb36239c79df872cd532747102e6c63593eb06d7d4ea736cb4e7797d16c119aa0f0fcf74bb1740a2c0bb643f2fa9740a2cd513a1cb37acdbde4ad73585593b724fb0d6e6a3b1addf48d79cbf4963111cc2a3b31deb239b6e7773bc1ee76b9acc630b54441173b3acc2a3b59b10461c156a8174b31b727cd24fc7673bb98c45ddd258877860df38a9e1315f473b34393e43cb917b6affbe8117327edf1778b35a1dae62b305c9f54dcbe26af6354d9e50fd572636aadceb57351d8d5a99161e93c7)
(pk 9 34 0x25995d8d9a4b50e057f8443939c5f5cb7ac877535b5cd37f3239daac6c5c73b31b0898bd81b54dccc49f57ed8beff319b34c58f675f78c60462ab0646c7e3126db117f0cd639c087a557bc5a4f817ec6931a06fc3cffe38e64e2dd897cca88c765577c96d4ff4715641aad0d76135ffda7e2bb0c4ddef0ea4af7985e3b5d8a937ed94bb7f9c9f7856e47644ff225a73dd36b3268ae9fb723b04f0c7e21f1c4483e2d8ab55e4f8c57ead26b0416961ca6d8436474fde24d5784dfebb27d1eb306fef947e83e4b4896fc86e74db720182d66dae414d5ec24fab4440a354c4764b077f7dbf82c23f0dcc0305b8907aecc773accea2212e544414c0a4b3ac8f6e61fb18bec169fbc76c3b4f8957faf7b0ab1eeed7939105ce7305abc3f728e31ecb5e29f82992ccaad00bceda84361aac396a38c430b1add8eb02df8abf11ad9a7e6a8d57b166d52a8f88cc3355d886c5f6ab77072aadc77d5020b4b25354bb6c55af89654e50f7ddddfe676b8448b89c128708c625b)))
(br 182
(pk 8 23 0x223f12ac768f04988c7ec54d2d865ab76b8d9a8606835e4be2b02351102809a58da05ec732fb65e20513a06bc5b19fde16e2c250fc9e8b35fbd7e2dbec227bd8878765f4a9e8a956e3a6d92497312fbcd2c0cd29c51669e715e4af736458445b2a906bf45c33c592d7f3bc62b17479cf2e2dbea55955251234b98d916a985c69448fcd26068f05c4a221f9a3de4486dcf9a7340844f7c58b49e88df6051907846023559cc08c11fef264d692753035583e230e69f02d718e695ae735989126757894e66525a1f35a83f27b35250ed7b5704f11c597e78c0a493d11bd81186d7eaa106ab40a2c264b050234467783)
(br 139
(pk 8 27 0x10ebb6cb94c5069f97edf35491ff364ec9f7ac16812df04ddc27edf7b2ec4d844a96438eb5f21e2cd4ca7b27cff3b21eec1dcf49d3c2d13adf046eff6311387641c46096125bed9a7b33e3b4f03f976bd72337fd9f571929d050fe263b7899bcaab0175df1dce117d93ce5559ed9a5da5dac917f0e788263f0798e20d12ab038c58d73d12a18a93e229b97fe8127055ffaee4f8febc0b90f16d52ee6b6921afcce4f8a9aaf1fb18bded92e75bed77354830d72965de23408876ad78434bf5206ec448ecd578abd7657d71aac435505)
(pk 9 34 0x6cbf2b5fe9ef6c3189697663362fdcb7b431c72530f48446e48364476e5f13956c48f76f8ff1bdc911b9c3c7fa048ea9a493d897d5e4f89c625af7a23db15656ff92da9f6ff052233de76af8b00a9704d3d5e4a0f7b31551f611218d96c1184dc5bde77bfdcb02c22b605ce4b6a6cd4c36ef89724755af1c4b4977c371e22ecc221e71c4c476208b8e8105d841e31b71aa96fa9549f7b02e40b56c92aaf34f1471908b892487a5c8907ffec5cee3b4a6cff8b1ea0a45ee4636662e5a9d39692e7fa99a364f8c6d6b5a2ad2c5f16fd8d554095fa5ee707ace231578622309e50552d869f9a9074f495be4fb95f6f607a2c1288c0ba24c493ed3adc62a5c0a6a9ece54b430233d5a7253967f495f8d46b943112aaad27f254a7fa8d49f5317fec621e22556760aa5d7ddc2adfe25b135b522e2aecc721b3fc1b872d1af727fceafc8717d56779ad7e45a776d5e1e6da2ca8bbeda2c9632aaddf0da76dce58cb9d25c727a2db916938e5559889d3f97c774b8774ae59b71615bba18b72d2597c9e447532245f67e6a760e6dd164384daddb03))))
(br 174
(pk 0 0 0x0)
(br 180
(pk 7 27 0xab57bde7b668b662e3bed532ae2a398e654ab4a050ab34839e89e9ff647bcab6de6b55e4361fbecf6941b052a7827abb9b96e70466d70315deb6cb8e9eb1b56ae44f88678e655b498e94c0d536ccfe31506fb49b04efa40c6fb818aee387e9e85ccd3b)
(br 84
(br 189
(br 155
(pk 8 23 0xd4142254cae3a3c5ad9b72ac9e16a5e01b9ccabbfb1aacd9f87ee50f716652aea9afc22fabd6fb25f799a4b619abded90f4eb279345a1fa3cabc88d7c4fbdb1562a1faec2db647679edb957187e8a7fe11598820b3fd82ab153fda86bef8f03e7a0f59a7bbf36c592dfb1343f7d81e5aaa0b554f696c411788f6112ab35f93c8fc22cb6a559fe7b0468b2f9afd85417e518f1c3f73)
(pk 9 32 0x2b11e7b722d02a2dc761965365fff97e62b375611ef36395689eb26ae5103bf1aba463b2311535bb43ff99eaa2adfc6ab3976e5ecbf2fe8f7c5518df858c5effb022fbbfed08755bf45b8efb5b965ac7b2aacd2cdb1f8ab446e571c5a393aab422c34d96c0509bf6bbff05a1c5ae554d118be3965eff2ac2f621e8fb2cfb2ac168b90ee5c31ecb7872adffa44a7d8b69ed94464d85c5a2a961794f1689fa58b9f5b6e7c11ee553979ec67fbbc88dfe3f1b09e224a4735b72bf9560b2a8b6ef96496e387e63190f00bb99d472552582d0e677d92bd8465136c2316c9f7d86abeaf552adca0531afda1d34356759dd89e7b4b31147fd3d5793e63728149631552a7d969fed2e62ed8da9fc70ced41262b305bec7e3fcea9e4e2bc8b4ca6b30cc8de0c61a987b6b7382334a5e6e2cd3369a764ab2885c51f105144f7cbd5f9e8f2aeec871505d44ca8f0ab1016ecab2ec1e45c55b68f2aec3791133d0e2f889561645929660ae065598f96ff1379ee7046ff692af8e4d0a2c37661b7cf2cb7293494eff3b65cb3189fa9b6ce61147bfcab6a156e645d91318449638c553d78a7e1e935828b3282d0e623fcd))
(br 196
(br 120
(pk 7 21 0x2bcbebf69cbf673ad879e32d467b77df4db6a8cfa28b99e6299e9a33e89ae125984be8b4993e4b045345b357ec29bb55e41eb2d858629bb56527d6e4b1adda2d3c089f4176a536cb819de4a20b4e18e88b6af27cbe8b9fcfffa84f6a77abd84f57d5d6cf8d6deb8c671cf12e2e230f6d59ab7bb976117895)
(br 160
(pk 8 26 0x2d953936cb94946151677b22c654b9a1d73d36e38f6646bcab89172c81766a993dc22d8b6ecea476dbaab8845076a9b1c964932d6e41ee519ad61d8199a55c35dc45e16219cf766a2321116b082335a6db65db108ba7ace637ebbdb8394b9db8b2258da2d5daee88d5c64f6e49625966c4224fbd8824d3961cbb8ce9ffb77d096c4f1a21211d453dbb4e84577316d9aa40c41a57d9512aeebc2d5daac61bb510c8d639258cb35b54cff8bcf27afc118f15588c45e6e93c42422d4b7bb87ae955862d41ff63133a4d9a33e95b9aa4b5ddf6f603caa6b355f5cf5fbfda72065fa508aeee5046dcbec4fa5951ac63365a7d)
(pk 9 28 0x111aac9fc0db16f54e419aa78a8e1911e122edc8bbb8eb3035dcff6a3f0ca3f3c5ab4965a2345c6c8368238b13fb1251f965b4edc63178956e2d7769d12691ab164127c316ae7c2d8f6d5af17d6e652cb446545f514982db26249c59945b27fec2d9ef94471920cef77dcb35b499d0e2e6ee657d5f670bd0eef9dece287f20c410b8b6af27fff31b65ce54ae06636caac7b4998b646411add2e0bb955ebbd4f6c1f98a28adcaa2eec446d53426b1694bd1e5916c316a12c21b07bec2afd84dda9957c6a9f0c5adb9ca32b56e4efa6b71d5632bed0ecf8b2b8cc18fcc197da81377181c7b8e45d1711826cfe8b6a55b8e1b225b631689f7533fc0bc19a0b95f6d3912d2bc9568b71d860e263acd3d4bc9f07a7e2d86c11dd986873ef6c6ab127d9c5767ff282c62d545ed3cdb3ec365535251ca798308c7facddc69bb9776061e1ccd8119ab19ff5e7d78e7dc5986ecbbd4c87f1abb6e57b27f3035ddc7136a6f12ef169b57a5f64d2fb932d)))
(pk 7 24 0x4f72cf718aad2f7a6d7e5cabd29ef9726c37b22aafc233eead8af4a571eddee3836551f8ef0d9cb4a4f07bdee60fe4c7b250c0e1e4d3fb3e2c87693485b8bf11be3c44764f7b0333f2e7bf8e690b9561fe69e293097c7960a15cf66062bd5c8234ac1b0cbe7bd8bedcebf72dc73987e4ff9f4b9160a282f49f898add9aefa5dc70b92c9e55b5)))
(pk 9 32 0x206231be9d4f5cb3df16972a9defa8db181897353bef169b7368fd16303c113f957efa6e49b37c6bc1fa1fcc53dea09570e0932a3d6e2acb544af9b41f110cedbaf270abaf7032aa0609d5655d2dca754ddf6629e8adbe1567658c560cff9106bf7aac118a9551687f4db04ef08388c961f16cef047f53dfa44b2acc5448f7c5ec887f18bef2aeb36d8b638c12f16c8b3f7b9daee58df4ac898ca727f2adcb7d47d4abf143f87cc7de4477e43fcbb5caf314ef322d7d925732048167a1c571be972259160a1fc6299e95c0dc76c92e232aa7a17129ef4bd7d4c7bdfabf7036476daee59559c4954dc6288255d3d3553c1a49e2dc70466a69f17322e2353720c78aac2e27df86c41e0cdb66c38a99ac73e578e66695679a59c1e2588c6a11c592c8bfb27bd811811a0caa2716c418d917264b051a9efcf66b4844f677d6baa6624f87efb61339e2e62a4a610513df7fd49ea78cfcfed4a6ab96b8c53b2df527a24ab3b)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1.result
