import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3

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

private def cellTable : Nat := 0x10005b80066c00108f3bcc7a1e580055c001d4f1bc4791e18001ec0008a00035001028000ec003ecedbb4771d93baec1de75cefbad0005a3aaea4002a4e9ba50005d8001b4003c200070739cd39ee61d072e0014300074392e41ca71ce8b8c781c580031400128e1b8500065382e040027e001866f9bd37ede4002c6001826e9b980047c0028cdbb6c6e1b5376da1c46ce000c700066362d84000ce000390001635ad61ae6ae001d86a9a980073c0003a0003f0001734ad24000560000300113800889a067cd0b3c6899d346ce40041e001fa66999336cc1a665cd3b2d000f432aca1a864e001d30003f322c8400100c7b1c6498d8002f98c62cd7b15000b58006b40012cc3b0c621858006ac0008e00040609818007b1805fcc1afd000c92fabe400224bdaf461179312bc40030a001af000268007ac00066000050010b800819705bcb8adc5c96d2e6b61745ae00025001058007796859cb4acd000312cab216a58cbaac45d9618002940013cafabc5815d8002e400320adab5000ad2b2ac15c55e001810008880070c0009e00042549518007715053ca9a9d000df29aa615452caaa95000b08003c14851e0014851945292a215650cbba846c9418005ec001e49fa7d000de8002213c4ee000924e9398004b9384dc9ea6d000988006340034099a644d1318005d9304bc9aa5d00056800734004020003c4a9298007592849c95a4c4b1258002c92448e00175000b62429012247e000db000be80023c000e48da35000d42328c11c45c8ea2c4791525a8a4001ee000d0449118005fc0013887a1d0001480080c0002085a150010921284400042001ee4190520e8240009481a0443101800149003fe001c7000241fa7e0fe3ee000863e8f921a7c1103de0015d000bc1ea7a40019c799e43d8f18004cc000ee0006f000f180082400436000063a8e9800088e839e0001e398e5800860e438c759c5001121c2700ec37c769bc3b8dd8004e0dc36c779b5000691b26c400192001d5000fa800390d434c6a9a5000cc800208d033c6899c358cd8002a4000b2001e70000c192644003f86398c328c5800698c430c65984330c11ae600f02fc8997c500bd80030c00316000a02e8b91765c400382001b22d8b5800460b42ce000a30006a8001e0b02bc5895c2c8ad16e564001f6001d1000fc8000c0a829c5494d0007614a520aa28e000bd0007c142500a227e0014f000af13a4e09e26c559350006e8003009825e001710003012a4a4000d049925000ce1224809623e00173000b311a4608e22e001a30002880072c000bc4390d0002d800034000360022a20881106404004403f8fd000f90fa3e0841ec428f4220791123c40014c3b8ed000cb80022c0036a001e41c8710e6380741bc3a8dd000558002306c1ae000de1a8690da3408a19c4c8cd000dd8007106418e001b0188618003886017e0014a1785d8008440006e00229000040b22c4004382b8ac168550b62a4000e8298a50003e0a22840029a000981384d09e264001fc2589417049800564000aa001b6118458006784410e000b01084108e20400122001c80f83d8006e4002de00015001060721c4003b41b86d0002b06a1a03a0cc1d8640f0318005a40015c1785c0c02d07e160480ae001a50004d052144002801384d000778006540031c118440902104a104001c20010e0781d80045c000d6000640681980085400002000270000b02a0a01604e0022c048118007f81003c0b81d000f801a064000b805814060098006200801c0d80c0700503e0202a00c328042f001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x40030200100000000000000000000000000000000, 0x40000404d401e44444000000000000000000000000000) ∧
    ClosedState 279 (0x30200100000000000000000000000000000000, 0x40004404d401e44000000000000000000000000000000) :=
⟨(br 106
(br 143
(br 125
(br 119
(pk 7 24 0x1fee5ca96cd5b27a998ac218b67b1300c845e4bb6c0e46d312e0a55ff618570e9667518aae988cbb7f8664c69f9ed83372befb34c14bb3ad782b9cd9d596913528bfa625cacd3aa2fedbfc8d5e2f7da77dc0af7e1)
(pk 9 35 0x6937098a99d7dc09c8bca7cecf79fd9e2046ef5e7d4a2f850d9b742bca1e392b99fe481dda86fa659d845497165e5557020e86636cf725664f3087cc26bfa0df0fc22dbeb9231b4c1533b90ded8aee05a70546078f4ba4536a0794fe9049364577ac3a2359866b3bbc33ce876ea1db28d67bd7cddb92fb702389307c674e86746bf8abeb6fdcf719f0cf10518d56ed4ea0f038ae052faab3e779db4deee4be93d3a55b7ffc5f37c150aab3b56c9e778ce5daa85d5fcfbb51b7bb4df53a1783c14ef4ebdd67e05cc1774f899215c9e0f98e98c6e4bedc1243bdd4d7b18d6dd0afeb17714b37bcbb03c0f765f4d6d8cdd861b81e8c55a7158b66b6530f6c3bcad9c3330c45d369067f4b399c2391b7c5f4d34e552e6c64d460f35931c42bb4aeab1bd6648c64b857262efdb86fef049730ce6b25cefc21ac3c2b5e2b3dfa60e76c6650ccbe15ecaa5dbeceaad8cebbe0776a5995514ac95699ca69954f8ac039caf3ebe199e22ac26d5da915eb1a9e3a631b3e5d806bd03a68ecbeef078e7b92ef61165566c54fcb0c5b691d97cdf3aa9f15e2833af9bafed8c4ff70567ddda94deb56d5557fe379e5da69c8a9fefc8dfc313fec4f2b00d7f1da9f6c74a7f85f3))
(br 135
(pk 9 25 0xdd17db312e35a32a27678519cbff88ee6c4677778df2685a53986efd7fb49fed22dbe99c5eb3854459f2b1ace2f627df73e8539e12b65fed45d1759e22ff552f8ce3677b645d8bd4a726fb0dfe2a7fcbd317c6cc2338da749a2a5a4376ad3138ae14eec57f97d848a65398246cef4e8ce5da783d1b3198c406be5d1748ca854443dcf0459ed635b7cb3a29ee4e146bac676a4c2fd32ec1d2ce671dcda74ac6299cfffa6ca745969994df67bb523359cd2dbcf11bf84331b6eefc53754a19f3e4e553ed8c37ce5a6bfee0e7379a69b2cd34d19c593298844e4554fb637bafe1b4fdb0cea567d1477b3e573fcdf751d5a6e4a9f2cdeb2fb9f98f389d8aab4ab1a94ab69b492eaa6c4f1baf15e6d186cbce64eba853af850ba54ecd5421ab18452c67721d7fd2efc232a5eebf5f65149ff5fde9fe6995ffe6f79a99bdd4adb7158ce9e46bd9329c84d1)
(br 140
(pk 9 30 0x5f3a83c73054f3904a3e6288669ce67259b1412f5ce84ec33a8cefb04afe0ff700373043363fd3c2e934e6e298fb178793b5877a43772cd763ba3eff279cdbe2a07a43facf8e6de2ad59ca95ee2f0484c28abfdf4df4629a751f27a4335b4e15ab3bd54655f7d59e59560e7d04c29bcdf532782356d98b3fb119b5512ebe90c65b3f9c27bb9c4f3fd19c2ae62da77a4303a3efb02931b55ad9ee6ebdef2af5f62647343eddcd49ca99bc122f7bdf9ee09852712c2a7bec0f536ccd393caaa8dafc4baf9892e681cac0869ea213b5b661afd9deb38ce359347cbb555f8975f1b28849eede46cfe10ef79d8b031aaae90cd956d560707b4afc54565dd16c4e2c9a925d8b4947cec0d3a45159b20755cb33ab3ebe9a6f8bdf43a159565e9a2a531f4ad6c6195091ad2c3c0fbf2b62cfc748d92cc0ef39deb3a8b080e12d488cef3a81c3a12e563aacd146a43aacf48a8552e64989a811c0595f8856d2aad48efab26a5cfaa615b6a1ab658189729b998d64648574bfac2b03d4c6b2a39cb48622f9c0e56669a7d8c330be8be857b039c07facfa9fcf)
(br 160
(pk 8 26 0x53e29f15921bd817cea70eb324a90530f46f7866ef19c77a7815ccc317b15e75640917a339bde89e73bc3e4e3b1cd845dd6586bfbce0face117f8edef34a2050793fcf2c9a97e622f6a19d5926ff84fbdc8a90db32783ec26b39a8d6c0f7bdc816ad2ef79926a59f1ab665339017df569d029ad19dc6b90c8aaa339de0299257e63887ce6798c5778f6a9cdef0789be9bc8cd67bc21b8acf64e79ce66b67cd890db2224b3323329b6a572f38f32b23529cc28032714ead9cd922b61ded68af85797e8a7a589fb316c1e3b94a2f1380744ac3becff930f3e6f8dc8c0ffb289dc8c3e7d92cadbcff233626131de266b55fb03e77a37bcaf966503d7cdf1195bd9445615bff6d9f4ebb55ce39d38a55f4f28ecde2094b3d9c5f62ff3d3)
(pk 9 38 0x349a73be194ad99562fb744ed328f6af10f73c2b91c9ee15b51868c363757d94120aa3358537a98c50a04b29bd147239461d0dd97e0a27528d9d2a58ce0905d37201844753745b2049a412cb22510bbab86e634b2a5f741dd2964c3fb1ba2b7f0b9efc239144eaf08aae54aad18243325d8a233661952ced49b518cfb7730fdea49cdec0a05149546df61113b154b445937852d6d3a302fb8e5cd4e9a2acd6cff79ef2bf451315a68ce6aa95f611399ac14c33b7ba68a88feb3c1e5e00df5ee716189e7cbf2fa6be8d9dadfc5f1f0b25172771ddeca77d47c3e3bbeb7d825365b1a951f35b7c29d7cd33ce2b8cc5bd3697ad67724eebf7b958d0b1a965720947c5f6f4897629dcd3b44dbab17cd9877f2fcbcdf38a6b3c55f67bf334c630519d8a4f1d97c1ef71e9ef8614f2c3e939ddd3ba0f9537899dde66e6987abb2b1dc472b8d17bb631bee61167c6eb39ac4d2ffc314d6141d0786bcf0389cbb7bdeb5630739e8fabe557e7bd53791b93ddf4bb37899bb6319cef0f68bec6cf62b4d7fe1)))))
(br 164
(br 140
(pk 7 27 0x9e0a2b2acaf791a94f612a5dad9b142e32cb5289eb8af26e33e4ea90d4a2f159a952f235ab3e5dd02d4a2d9e2bdd232ecd8a1702658d9915cfaeee28bfd2cac22adb4d57d09bd8163e55b90adaebe76a5856f7ee13ead224e27d5d9e006ed0b97db31bbfdee2f3d95cd)
(br 125
(pk 8 25 0xf31d4ec0eb79df21eca433245edb7c5220f8ebe6bf9b2376adf5ddd73935678765f9a27e92ce3df8992cf25c9e8fa92af1ba9acf72e4b6679e17d85f45d24dbf85f3b57d5d6c2fd16bb3ea82d95721a6a893de259eb9aeeaaa6bbc7ccd7fa3a92e9a46a22baec1029af775b38d73b7baaedb25d1f556ccd7f367f6a5179a92ff6485e9a02aa1eb9db8d1f13f3d54d7f316c57e48573524dbf9860bfd7cff4d1d8f7a23ab3e2f2a7cf5c837f7d2f874d71aa92019f978b08b62baaf5e561a816bd56dcbafe537f24bbce729a6b05131053df62f3925f66af69d3)
(pk 9 26 0x3fc6cd123777acc32767d2def36c3eb39ac3bf392e232af46bcbd1bb2167b378ce01992d345e6fbd32fc98b32d0b6b607f08dd466bbf55d15e9ab3e6f83e79056cce5ca6adfac9e0bd4cd925d7ad99be0a90de727f88a37f542cdd4176dc5ff31adfb500d54bb4b7d37de679e9ab85fa34a09bc84fce3e16b6d35b6d7f278b67e5e778aeb3cda6a82e11e727c13c94da5dae78224e1bac2968c48e7567876ea745c96db88c223b5facd2192ed9a944ef7cd3b50f554972f918d9c3a2bfa9521b09dae91a8d22ebbf110bc23dad15e88934a23ad9be6b3b54b9a6a8352682db35bc5370a9882a63adce90cdf3eedb149705558f9a584a69e13e0b4e797591f0eb3cb441a26f37cbb62806abbeb3d4a41c24e1457c9e6fb74bfd28fbcd9e2d138774b56ee5f97b05348c517b27a6e4a27b2b)))
(br 171
(br 135
(br 123
(pk 8 23 0xdf2d1bbc42d6c99f928a73f8f5590ad9973b8eadf49f0eeebe267e4335e695a285692b6d92486caca56bf8444c1f494de91558f4b46cd4365297fff4c7259f2b0d5c959db2e6679e23cbb9b209699a73a354533ebf04f14e8d52183a598b43fa2e738acfffaccf94cd7d37aceeef3915499dd9635e882dd3708954430df3c487b6d3791bbd224a5983a9b27c5af1ac821b3e9abd52ffe13394db56443960bb77d71de5ab25f1dd9429d674cffdb1bb345f72928bd78fbe0e737a4a6eab1b0c9dd30865f7fa59c8260d1)
(pk 9 28 0x1dddf3e36d2599b7eb55bb51fd189cd48a7267223d334ace8a5a4e51bf3a2ca4a13e42db2e17086599a626ab138b28cda9d427feed4f46167cc3041255ea546b39d44e6a4e4a9b23bf027311b586e264bf1f783b1b67dfef7ace6b090b5f5dc2267e0855196759aacdf76ade2b813e99c9f58d5197d4a726d52515cde3b33e4def03ad90baf5deb59c5752b7cd913770f99411cec159da4e457216bd7bea5364dd11cb7f837af54e692905944633a0b977f8dbde7296be4e8ee8cbe92bad10dedbab6ab67986e729eb8443d07c55b6e2f7d948d245de861ed9cd3d21d9f4d3d70d97856b69135d4d593388c99a63653d269c1ee9dd0ef496cd560594cada5a9114bb3282556aca45f5a6d2d630ab2d2ab35c0c177a644909f3259f2bed45251bbc82ab5fdd490b1fd5b1da45dd565a5f45b76aa715cb3b9309ae5329d2236ed567088b665164d7462eb77d237c4f99c46d66c877e1928c367826b91baf882ec092725c275328ae466ba51677537dcc1a99f0d2c5e8d8bd3ad778bf969c135e5976929cd3496124b7539a22bc4c5d8bdae6ce721b0ca7c4d14fa3aebbbc7d73d2d0c2ed4fba324faef595d79))
(br 140
(pk 8 31 0x4e55e99ddd3775ddda72f9b8b41e9219be672fafe2d3700d0b679c46ca2376a2677ad184ed90cf58c75198eed635de424752c96738abc6c12de3bfe85dd3e466c6ead0da71c9be1583d90d5b55a9afeac823a472d42bd0c2bd7343d2eef26b9be5a4c0d5940e96bd6ee2b824de7937ffc09872ef0872537c6a36c0ddc7f7fa8bce10bb53f714e6ba9cd2cebf8a8a4ab35344f772c2fa37730faef047437bdae35168b7594d0cefb4d5d6eeda735bea74b3fb8a44dcc73eb4863a9a5b23ab99ef218e4b4d75b1219fc8cac26d9d58a855eec90ae729adf7b0a7158b5e259bdc3c677ac78bde92fbe9bcee46ff55ab62e0ade4e79f)
(br 93
(pk 5 18 0x3fdb61116cea71611b97c4c8c574b7bddd1688c5c5679)
(br 165
(pk 9 31 0x13026686f6729c4e6c8efd2ee3555699ba3bcb558d9bc522f8863d84d107867412297cde4b8f9454e47c98bb3659f9813f3699ea74375f079766b7d0bb886e07b257d5316d3454ad9b16bb96784538d379a9b4d130825cc965a51f11b558ad640871f23f44d6fa1726bda58afb87769bb52cc486ed4b33db96eb5634e84f8b369fb921e13e88655d243d0ea9f3bc8a73f5833994e25f72f447bf70789747ccbb37e189df7cf6ce55fc376e89cbe4ea160e70989f2887c218f68a3d848aa4a2d379adf4bb0ee6509f2ed7f559f24526f29cda6f2564f32c1e570dda28fbe82da35916c0328d589da6bf8a83e94263719c39c7d673644ec3792ccbe0f7b8b4ce77b389dac10bb4dbe3ab4c7a2ac20f92cb587ef17c13ab82d302347b547d2c1f01fab0f34d86f29521127528f6a3ee51d2c276ad213410466825b2edd1e8d9be71379ac26ca33bca5f47c261f0b99ca6eb0c672fb4d590de91d9044b6b1a589e881fa51ed47dc563262dc2a61dc6a61d337d4aab513593618bde4363b825eea8aa3)
(pk 7 21 0x2ee88f72534cf3d7ff378bb968fbde4679bfc09a26b2895d5e172be5b286ceb938f696465192bcd1f0f88cb26995eb3731a746b657994ac24aee64e863d165ae1791a95b6fb28a9e9ab653854a902d49324f13254ed2ad9b714fba23f78aeb20af4d75b7c51f10b90b37cb4789d4c91e86ddd945937dfe0f9335ca26d5907df68fa94334e9bebf85d2cde5f6a4ace1)))))
(br 101
(br 185
(pk 8 29 0x496a13fceed28f9886c9e8b6652989d92c3ac591398e785634344fb737a66998b907746747bfff3ec32587ca23b67b4afe1116b8cd49c9cc5961e28ee3b5f1cca8ff09263fd08b994b387acf3cfa64fff15a9456db1eb030739db3eed57f27bca96d379d883e36c574b426527298952b9c33e31a68ecc3ff3da6d9b151c51ba363b886c35f17cdd1f3fca8593df3dc68f8afd83b158de79cc9ea2f169b8d1f69711a4ecd3c5049cd2de52ec4c6e422c99455cf98264f04aaca046ed2bf875a25b37df98c48456f744a94ec638a718b88ba7139c97c54d6af2ea3edf05a09611557bfcda3)
(br 213
(pk 9 32 0x23e9a2b7ff9bdcbb23469a233d02c977bdee73289bb3e777faf88f0889f3bf81e9b95ab2772d0e4bfe6d8ca8032ed7f7b93cce79eccc36992e721e1368b961bfdef67c54ecff6d825041ce8f866363b61b7c096b2887c1bb3e731222dfcbb1b20a9c828ce61de133e6737c47b6093bbc913f41bf9b6def35bdce45d5e17ce7cc981d13cbedb722d564d69d25d7f5783c55ee2b7be583b8eb3913363739b0db367c1e34c36635f7db8db306fee730f17dcf981f339adef0aed35fc123707a36109bcdc672d9bcbe9a61e87839d9f25df4f352af93512f216939e6e5ee467183cf3842bfbcd704086f24f6cc5b16556720f9ff597bc6ac2761b1dd78ff771cf98de5b1268effe730ba59adf41eba1e77979918a7c66cf3548132cafed49ca171c7e6bfcd1c9d8a81233e54d91bcd441127374f34f3ceb2ff26cb3935c1348256715d86a56cd2dda9ccb335bde6fbffea1)
(br 220
(pk 9 27 0x42229588a725f69a2cf7d87f5d67c1515bfd22cf7d69425dc3e726bb977e5845157fb3d865f7df9ce3e65df3f22d9e748be9a93acf3ab1b4b56624a68f9ac5145567de67ca636a67fcd5e67cd4ed8d4dfc82f2463de6fc4f8a29673194e4866faea5890c9de6cf4d4897da4a6ee79c54a646f7686f7a5a8a2556abb9108adc967d7f29de615ed9bb38a3efb299c975efac9af031dd5ce354864ba25ef10244edb030270b3e961ef9f9c275337c2bad9dd9e6b624861f056b6f17bd12392a6fb2307d4a26fa890f3a2a12a8f97d5b799aa58c6ac413033b2fab6b1752410eabd7f153931244cd47def1883a7a448eed63d7bdd4b39d1f318ca6289157d93c91997224ab79f3b23dbafece77bd2cd48f5e2a6fa563b8a69a6a41d2b114a89918f4d6274ef82b457947dbe1fceeba1deeb79dc853423f8e4f9b134f452cdd83a5633d25b91535a3e1557a311fbc775dac96804c9545efc947da71c94df6d3f9b0cf36f8ce96ee9acbbeb)
(br 206
(pk 8 28 0x3671a76893a794e54a25ee29d1aad8b4a3e312b1c15f1451e18be1f08cbf055e1e20bc950551f6193db32fc1bf81bc4879b35f6906cae6a573bc5f744551ff303fe99f579d8647f3624c72412a2db13a3e4bc49dc6c1ba38633b09c62a8c3b8ac169bf8e6a7224ec1f35abdf56603f4c977d8a9dc8c5c0f41695fc5586d9a3f2c3b09cbed3a25113c11503dace6cf8984962689cdb652e99a6e2512647c246e2a17f3723989ebef79ad1f04995c60f3cbeb3e26ba0a8dd78a786789c27d5d365ef6d9acd21f5789a5bfc36d2896ccdd19c2297442a893b0af986d121151025e4d9e93289fe67715722257f2a4f2d044120e43be736074b469b13f81dab2eb7ff24d6ea761945522a088a8b624777913166c31529d250f93a1)
(pk 9 25 0x31bc4e2cf1b13dcafefb1ffcd21986f25138cf334d6af7fa305a339ad1e10b53505dc49505cbedc62b23ed4a28241738a2c82bb3f12e6233cddc3e389cb6c763d57898b47f35ab67747cf59cbcb7c4d897bc9e0f8a83c76c317144e6e57f15bdf2c2fa89e5b2275d6f59dde76d82fcdf32b28a243195b3d593d10689dd1877ed4e72c77c2f79ac76b5b0f8a6cf3b812fddaacfcbbba1a99b5324ac6307446727a29b7c77b9c1e95d6cd62987ca22615f9b9272891e6633d13b65ef2d1c89ca74b78bba6b6db081d3baaeeb2fa25ef90d88df1e5dd84b307b349e92a5d147cd626f59cdef67d74392d0739b22c9be07ada9694cd937c1ce92ff9b193056a6e6564e47a57237bc770f8d979358f29ba23cf3cf3ae94c1f4e8b2f79ccb1c785e64f2a7bc546fff8ef84acd79c9d809c227375866179514b3cdcbfc8dda9ae0a1)))))
(br 185
(br 73
(br 151
(pk 7 30 0x6a0ff445645769d4ada452a25ee9df664bdcedcf9e387e63dac838f9d64ea1267fde67cb475449b99f51f5ab618b6c7a7ca45ddacbbbb5289dca386be17e8eb8beed7d87cbac56df3ddda54159dec73c3715173ddc9daff329ac6ef7165084e5a2f718f9cb)
(br 135
(pk 8 26 0x135109f4ffef700d5b5632a5b330b8cd86dc79e6b164ca27f69c66706c226f8cffeab76d79e6ed726146bf8a827591799485866ed0b7fc76ff89e93cc334f0bc562e4945b9f28fb877a2ba13f7833d12730bb59f76a2d69cdd0cd5b698b2a51332a3144b6ac1bc2097bcaeb8599bf84ee6cbdea21f0ef44a2d959d9f13358a83ee0410dfe8cd48b2f78cfe6599a9374331a93fb8926c65a3d3bceed977db94ffba96ddfed399f5970aa306621a8e11dd9f37c595d3cc5d7c719791b4db357839c6e6b6d8134a2b9cbdc545907c392d7bfbc2f6baeb3cf78bcb)
(pk 9 32 0xd3466cf6ff4e8ae47defbfc24fbb3d11ecdc2235ebc8f08121f0ca8e58f65a53e1b35fa6d21bd7152be04a5eccaf713dcadb6e051f358be8c467a57968f66e3fc8ebf0b15dc548b5d45386ddab66eeabb4c1f47cbed2093a9445a771bbfc12c20fa32629b7c3da37f994a86ed646da4a92f93d8a6b7fb6615ca9d7b4d7159532713e24f7d9821af84e5355a2585b32f96b4947b4f62a6f9d5759e7215cf92c3338b6d374dccc22d4fff6915a6a53ba96dc7a7f84953ebd0fe218ae6f9a610ccee5cd9874959f1036ef470c3397c2c9ed637d8ff362d5289ae78f9aec33172efb1584da75f890536271ac9be122e737c6448dd78a3e6db1a5e78670d84316af51fa2b9cd9b7dc6cf2f30d2c220cf87fe54c2ed13ffc4c561131152becf37025eecfa94c2e292bb45e2a7b6c6651ba5b9f336de7449ece5e2fb17)))
(br 66
(br 151
(pk 8 22 0xbfe735b0db6097ba5abc6ca55992ef7bc4a3ae61529cbbbb533e54f3fb098dc1f7b9ed2cef3766b3ab0cd93b995ef7d9bfa459a89d484cff69be271219f5ff39afb66b514b39abc971b528bcc4acacf6f121610d866b1b85c449ad10d5c8e2591c849a587ef1ce119217f8ce892f9bfced7335bdd867785def1be7c29e1bb99f3dffe5a79b4984ad09ef0d58cb189945fa296517367c4c847a2c99fed66759)
(br 135
(pk 8 27 0x144096d9b2bfbde1cccdfc26527b0cce6eacecf52a4a05546741ce67f37189c8ac367e74beac6513d6dbdee04ea6fa4a0dcefb9955ecf1b91ff94a5f170f45613e6cda70891781364ff176c6679b8df46ab1641f35fde65262744fe3495b190b2f84332aad9ed3fe0f8ce171bb0fdf05fcf919bf84572ea94c3ef1ccceaf732a89e7fe67f8c4e5299b5d44dabce41f9d679591efc26732a8a17da69b58d9798ae4e50f16cb4f5d7a5338976a725f563a22ae05eecf8dcd634a35630f9e6352b28bcdcc6666cfbca703e590a65aa4b3de7448adeed253aecb)
(pk 8 23 0x4b19eced2629f14ac98c092670cbae53bb5182b467b35c98d4ba9cc449d23ac61dc9d1f38b5ffc31c559f08220cd7cf66ccc7dc7b62ba9a5ba59cbcd9e1ab18245a69eb91fff30ddb591899359ee9522f29267486c5a75ca7025a5cbb52b201b6672453ffb73c549c951c9bf1f152539be26560b7144deeff2164e534d9f329beff3528fceb6635256ac6089657cc2717b37e6367ae267b15b3d12275642abe6e7d9e72b170e559f33bbfe5837604cb52a79a7adca70db9ba24b0fbb4677d9be2e9518bae4e3168e1196fe1596345a6375fcdf049313c7769881f756d5776abf8d9ee4c27591d6b1b9759c552dec7b11af)))
(br 87
(pk 8 29 0xba0f9baf115cb1b399a9528aef78a708f63c273159308f63ff3fc1f10d084e9343b327875b14426e37cec09246d2318ae262a726a4baf67db29ae1bd31b9a7024996dfdce586c4d7114b3fd088586ff0868f99cd74662bdc21a3ee62be954cc8db34be31ed96881cd3acd91652567c98b4e4c2671be764f42c51b8ae1d62a65e04e2cf564a653952374318d02549bae222351be6779ccad994b6767c56c362fb2946361164df6c6d98cb995eecfb5cecf696d269fc4d3a234d59381ff3b82267d7086299db3d2cca275a7af4508a5ff2a0adecdcc2cf8ae377ad866c908b26539a4a3b4b158f0b885c54f6e51ff3)
(pk 8 26 0x460fab1a4a8476f7043563c230ebbfc9e6d4e5efab1a4a2ba758ac359c7675ed3286704e56d658ce6cbba4aed0ce6d58cab3b51abc98432ece211bff06c21bae2967f71ae3b92e1a24bcf2bfddfe3b216d38cf44aec32cc5e33b637fbddd4ccd8525359da6e6b96877b313b810c612461d7a371bde2cb883389eb9572d0aced58c22b39dc0faf9b2716f85aff1706c9bb5a4779d97c26e4265a6b97967719bb0c3be749df70b9c8ce35f0c94ee8462b5cd9a4ec2bafb0cbdd38d97771d138da662d9cb33fec365f8f91f1b95f3))))
(br 125
(pk 0 0 0x0)
(br 87
(br 206
(br 135
(pk 8 27 0xd715b4ce66b3a8aedb744bc88cba7289563619ded32ec66216152e9a6e7158c69999d86776dd399b34d3c274ac50d95d24377352d99c98a25a62b08ef13749f2cd71199d7f6cc4ef13746c9e5a1e5b2730db1718d0344a2a71ceb7328e63c5187fdcb3b5cb0e527ef114ec4b1b154f3759f35b8df5ee265147049d1b57976170b46da467d71db3efa4627fe03fae233bcd733ae7363cecce4da98a559f16bde37278e4ecf7929cc1984fdcd97797bdb7f462a7d11c673495eba3fe6b8a9cc1c23ced328e9d7352cf8ae6167ca9aeb9cd4a95b369ab22b9d5e4d75ebf9375b6ee5cd4b23ae7ff34b9349d898a5ff17f3)
(br 140
(pk 8 21 0x1ae08c33bcb3fae92b145a3a914b3272b0bdef5b0decc3650a57afe3773365d5867ca75673bbd60e90b15dcb9767996541cbcb09ccf66e6bc25a6e1986e7f2b1eb8d75e15db7067599d4a4accb22453d2e473f5850dc3a012d7e06ee1dde6743c11244eeabca87b66ab316ba76943dab24bbd6627319cee1e97ee29df6777bb0a3e2d2639b8df4ee399dc99b35dc62b3b9cd1)
(br 198
(pk 6 19 0xd9eb9e6af6b9b1cabef472a6579b86c44698acda5dfcd98519ebd85676dbab254845ae05a929efb41559e6551f3cf48e4ec36a7)
(br 160
(pk 8 24 0x1f20f16d4abfb9257a79c9a227b9488f93935eee94c2bc86549cab19b1dfed9f0a6a95148851deaf5382e565ce264613a94a37b5e57d659f3ed7a14972b2a929c0f72c904faf2b03ed736b9d4a26cf86e44d70ac2352a67327c0a6db8c92b0f48bcecf85d2dae224ea88ac2166debc59fd9524e8bb3e9657d6329de7d98698ad927c899c938da8a5953046de984c3ca972422825394ce7cc159b3b559e608fdb6679bd859d59fd2c0aa903df6fe448ee5c5bee8461f4a1ed66f5b4d22bfbdec90ada66c64aacd9d633d95c6cf4fdd7aa229d659f36697158c2c103cf64bb5c229d4b3caf5b31b1e7cd9f3b00af61e82a24e1e675c9e60a917fbec8dae25cf2e33d91bde6b0f13a77591c93e189)
(pk 9 28 0x104f10ae9844a6ab25dfe1e168acb0ae7c8fd146153ae232a44bd5a5afe1e6db9ec52aca44a86f8471951521e565384ef13c75c2e53bdec24ba98a52ad6e53b08ac8297718574ef4971f2bc7b2bd39585f5eb61a4a2382d8c573708ad77acd3c26fdd0b995fe41a5fb2ceafa21438b15ae7b3747d2c4d454bb334c1e7b398b54454d861d341495ecd313b0d10b81f2fdc6b123f6bd7b72e5db3ed725d3ad98d899e52cec18a14e6e359cbb216827df8b4d879ec8aed98e3dd19fe043aa26e6b83f48ec671b47fcc4504a294ebde1e6ed7788f705f54af7153444dfe618ba58d73756dc57702f73989a8bfc57e68f88ba46cd36c86e454ea8bdeff47c57c50de7c0aa26728a5dd419c33adb30b123aa9e94e84c5cfaf219fdd2d7a7b9b11d5958fccc2e61e2329676087b3982e94ba27ba0a94eef7bcc9e36761b79c7cf701609ede60f79c6defcf64ab9)))))
(br 140
(pk 8 24 0xe075d446738ab1a3e6b0b94b7f0ab91218579d84ef62a338ce39a778cee5d9f2b945a92ec7737d842a4ef115da54cce59e6a50909bfaef129cee77a94570ab92ecb3e15167a3efb352d9bc8e4179a4c7772cdc52cd13b5ebc2b833ec64b9ba737fa1169af44543be1c538bde57b5a3e9acf360b4a8dcf2f7a4a0bb5bc4276972779a9517b079acb8ce27e5b3373d9661b8b4674862b18cdd475290a5be1b912523d8cd6644b90ae58452b13e91054af6614793929cd6460eb6617260ceb31cdbe77fac7156477e9770f)
(br 135
(pk 8 28 0x2b22779c2ebd78a255e8c07d19be16f188cac0ffacbb36446219b3d79e37c1f0efcff32692897733592e2a779a7e3339b26b4954cde6d9b3cdd352cfa94572d4e61b79abdc6baca7449ade26a4c5daa99a95b3679cc572b79299984ab15b31383e6e8aeaf16a79b6e6e3cb15c86bbce167892e12a6e85694d9164f387ce62d15dfe767f9bae058573af44e4f25c54d647049d0b51cb13ad3ae270db1507ba6e9ae8cd778952f5bce6ea99af49715db356f8c5eebb15eb4bffa21b208ae4bbfd9f1b93b66cf153903e2927ef)
(br 160
(pk 8 26 0x20bcd2c631d93db306e43524f925de3aec2af0d92e72b9d5f5b2432db6cff5395bcf09c53febed7bb0cfeb92edb771a08aeb9cd75b2093b67e71dce5e7610f0a7ffab3ce09625ef130f3baad3a4babdb31d85a5da7477346c9a264ff3358a6f2116dd4e6eb81df382deed8184a53f9e20e7de85985f783b3c96b6636afdb0ec0ecded4460a77963c9b7e66d47f1e44326dfd9f5df6062753ef7b64963744ac02b8c14d2ede725c4e4f39099b3cecec37bc262e9d233ca89e7964d317cf5c52a99ac76835b258eebc1da683be5da5bdea26795c0bc69d5789d9f1b2f255e1bf92bd1bd63baf79fdcffcd38b32d55a75840ebbc36da8a5863d686ef59)
(pk 9 31 0x308129cc2987b6dc1b9571a0a2aceab7027124a43b4d39af49ecf2ce5446a2823314d642e2396a57f9586b6cc9e1eff529cdafef0ae9275853bce483a6d54a3d22bde2b9c5feac9de7351f586ffadda9de0e891cce73f9cd9203dec52db6785dc6ac8aeb3a59b852d97528436137c1ced7ce719cd74b6b11e91adcdeb7bc29af9f0b7fc0b45661efd62a32ea386233619e77758cadeb4b3cbfc2a95459f3bd3be62ae8c824656156669626779ba23fb02d2bfcf3a2363b055ed2df647fcb6605f7877a5a3f58548f498c824b1acdcac129f2d75283d67a94aeb2565d437cf87545d981f8a566e7115ef529c4ae51c311ff8ac9bde857b6233635cdc5a2ccf5fe37e7e22bca3a42b6401f573d94fba8cf253e563656dc99dda215f52d98ed2e2324320a4a6cd65e7891128c9f5720e7b667776a1ed9e4bb66f39e48d16df0a6950ad6c41cf158f81e832ced5054a27559c559678ab0c1e6c3a9acc5b7f792c673992e8fb14f26a556d98da768805a53d9df09d853c23646968fe913da4f6cf30c14d3bc53adaac7b2a6cbb50bf9b9)))))
(br 135
(pk 9 29 0xc2358ae172eb925f4945ab3bde23c2153a056a40ac2ff7bcc65df05262f92dd688d4b3fcc0a79e136e5905192dac573ce1f30d159828aa944d445a40b1ce05ab9c9a75d6da607dd303169a85aa62ea8b93a4353ac8605c23cfa7164ea8c35db0d674a2b30565a6b1728bbd146b8b518b23b3585b2c6b9282e4c2ae46c77c130ce88ada985e496177519ce7fbaa77f4e363db89ca9d66ec5b440ac2b3339cae3a8ea5b5c9275967b60b68549f7766ec63614483ac0ecf5904f4ef3494e4728a2b966539ffb6c31483e791e3e6ef1142d759d1de1ce0b89f3cc541f29da4522daabf743a968af670573589b14ddb4ba8fe33966ba6fb64310567f365564bffe79e48d5e0fb66a229d5b2a7289ed42a2729ddd78b3c19f03152fab256d23763b2f89b1463362b8ef6c94457da99e6dcbf338c3e0ce8c4d3a37704bbc21ac672b6f9ae5f00d9e333c22b2afa490fba13b030a6ec90dbebaee486c27938e8967eb)
(br 184
(pk 7 30 0x8256f2ae75fc5e77bd6f3b8dae536cd5ea547d441e0ff6d45a72c415ddd6d9a4690ceed4ed22a51890b5dd9cab640c0e86d4722f22c8735dcc97984bacd348c5a564dd723fa513758f3f59e6bd2b364e44d75a3e0fb7c2356e6b5c55a77f815e6fb7fb7c91c23726c936b6d2536b8b22ae337d4afb7fba8eefb103358cec0d3a90c65c7f16d09f789de8f891dfe75c3)
(br 86
(pk 6 20 0x4915c56d64defb6cdd976e4a4aaf1db7c5237099bb8eee4bc83e1bf98679638cdc8cb3a237db516786055d)
(br 140
(pk 8 27 0x890aebe716a95572b28d562956cda97cabff3bc4d2c16ba8b8d69292e2955b7c75360ce14a96a1b51baf527c6c4c8a56af165252eb2d91b493ac33aeb1b57d64c5342bbbf4e0abc874ad8962ba71b69579c5d467074df59db2227ce449693cda875b662bb63494d967a94556679d218dcdf0b7fcbb1b2f8ce62a29de260ee11564bc0c297c6c372f49a5b4e5f0f77134b5818ee8c1556d2f3d1)
(br 24
(pk 9 34 0x799ac0a3185cd66e569d231fdc690cb44def14b11394e2aeeb0cea014ad5b5881deebbb0df18c6ef83eab0c60b0adb51aec5562d83e5ec3324a71239d4555767f9cf3acc59d5d8ae2b39c996666f7b4e2a1714837598da58a5a736dcff6229ac7e622c862669de4f3f52798b505c6ea38c29d4d6174b69d219e44c6c9d629bbe2cd470c599d46c520e89aaeeea5c15da473ca595ce8abacdc80f710b899d55e96790d6888ba715463de377742e3b0a60721a5a7452267f0450a31bccad2c1d6062d2cc2e0bd5d3a79f4e116cff6ea49cac3396d62407159a8b666be78967a437d8d8ab5d2f48e48cc5de0569d5675393de6247e71031ef61735711a759e7c318f746ba377d6415f9b6415cd3967b8d5969578a9b518a3ad86ec2339ac0b4dc57178aafe56d209235b6346728f853641f184ac8de44dbe05558ac555977)
(br 100
(pk 5 15 0x1c4bbfe7714b0b8511bca741f0afe67fb64daace3190da706b21aaef13a8174aeb77)
(br 62
(pk 5 10 0x891b078a9ac2715829a2b8c65aacace6b69d88563510313ab20f9afec59f7462df)
(br 90
(pk 7 19 0x713b85494bb4ebc5d4839c27c8c9d60c657840ab371918579cbb4e814ae6d47f394946727585cb41f11bc9849816b139232f8519cf2263990c9d61acaccccbe3816b49709769df07389867460f957792046227eef99f1f)
(pk 9 30 0xbbe0eeb25f1af25219e7eec2048d599a0c7e79d678e4acc318dda7f3a5bec6759de513798c651e485151b0b958a42cfcc37208e07fe5e959c63529b56b19f8d2515235fdef1c4a4d8cd6929b555f4eac9591d8b85c0c17565e4d3a432758a708207ce081f33ce061d0c73b1226bfc8c814b07d2189aac52599ad5967d6c486b38518da7130bbede67978ab2ea2311ba93d3a7979a59b55fc547f25c291c2b39f4e171c937c2f7945a70bf19c618d194b2c1f4e87276c21902e3f325b59e62e726ce0538a740b673e9c4def627f9ac7f71bce79135113bdeacb522333fcc1f5117a59b53a88c5db7e230b169d3ac7fb3fcd7f564ff2a929e73a2c9b555c462cc29b8c5adef1c42e3f9b575452d0542918f30a1bacc4c575136aff167ce44c8611b0967e71640a8aab9fc633aa7092d111bcb0d6415fcd66ef1842bbbe4355bb95956c671d85ac23382bb8b6dad676288f4e2930c86140f1707c724dfcd2c270552b3ca52a376addc34f12146edd535e67702493b4d1209373e3e34a26b2512df7b9))))))))))))))))
(br 98
(br 117
(br 135
(br 171
(pk 8 21 0x32f6991e14b762ce6566a83e11967fab22b3ab1d674d41a4316d558673164d86487c56be1f2a21152aa9190b8b29f2ccac018da2c365637d75add4a11773ee19227f3ed6411486b9cb31337a454c2fe38d97857731ce5d59f514556537d1673564de9ad3170db032b28b679670664923e296c20dbcadd1bb3d7a5ffa298de38a642d48e6aac97d9e64aad8e6c8d8b21d6bfa5ae73f8c363aecbc5988e298be570af57cb84ce2f11b1fceac73652cbd8b15bb8df1303f024b114fe7761733b)
(br 187
(pk 7 25 0x67aeddd547a64a68327b1d12778339d363f28bc325219d30df09c257f68ee37cd6deab3a8f46a3bcd786c72af6ff87a67b79646fbb5181f1deac3197d887fed4194c985f26aae609f33cef57f40f8acfb8f34d0352b1c4f2b3b)
(pk 9 25 0x156cf31458c6890bf4ceaa8889bd35a7b32edadd06751593d7fafafe4baf41244f177b3aa5a8da0463445f9a8b268edbc551a95f4c064d0919ec79a892aa2dfc93dba1d6ff04b283188989bd7382e4da6088513f40caa65fcaac9c69a789e14e98066995a457a56588031d7fe96074d5fc767144a99b675e8f1159e1396abd9ca31cdf3795ea62cff9cdda0a523a3d3c170445b9eaf672930a517b30ae39d59637898165a2fedc1399eee0fab25a97b1866684516d78e6627d244f5501b3942e1d6bd6cd340e8b652b24ffa278af7f1dd283d16a585c9e7cb0b3085679ac0ebe553213d78cf3d579acec3b4b38988a5762f9560eaa45458ad5e8cc300ce5f1c568b678440e5a859960a05eec42cec291d8f5be6203aa8f4b43fb3c974b1498b4ccf0a6f9dcf9c3fe16cbb02cb17d8414459ca6ea2cc4ea6fe716cc3adfc87b9e2f8384fcf3b07f4fafd8c1b75f16db369a24e6cf31459a068d945f0ac1e680cd5979eacb369b3d7fe8337d8f2f)))
(br 140
(br 143
(pk 8 29 0x2fdf415c23e9243796fcfba6a579c16fe508976b38a4e6c731698bc0e53593959aa4b9b09e1065d25649df9151211057b4d1ec2209fe4278600c9a5e8fb4cb09c2defd12113b936feaf4b15dee6e164ef9e2dc5edb708ff4cf0ad9844032ed8ed23b9b7db994408fe751abdd5e13c4becd22f291d1cb1f33fdf193540af6e5d3c8933dbe22b9bdc69f2a2459229d4a43627d30435a9a59fef987b4366f37c03fa62bf8aaeefa5e27bdd3a65371135756668119b2cd269f29a99)
(pk 9 29 0xd9be4ebee110df5f59558dafc8a13968aebf6392e2cbce2dce691d231f4e99a7125fc189ca4ab2be63cd31c5cbf57b79a65f07044d39b2c986cc0ec75fe98dd78b48a7f04ebd345b09888dc24af0acffa5d7a68df4f0c07226695fa6143781c2277366bc5a75418ae650f42accacafcbf26f60533415d5cb992892fc5ef92fc9dfeac94cdd3787b26bf1125f1a3ecf099b551df49dbaac9f162acb088db8d1f03a2d561dcdafdfe4fd26b78925a165ffd97e5a695f613d9a86a0ea945e6ca5a0dfcaadfe5993fe9b30d957549ca4c7c6f07748de55364cc598486fbb04f57cb87a591fcabe39f59e0e3b89ebc1b2729a3e115557bb57fa522d566b7c74b2f12ecf09dd6680b56754d4b418ff123e46c0b7d98a2c124bb489ede57bb95766cf01e589e5e1b9a4b32fa63982994aaee8f8fe6f4486eacaff7caf965562a48239e67cd1b1a96a848ddf6b23b63e39991f4d3cf3d5a59a65e071bf66c2fb1b9a99))
(br 125
(pk 8 29 0x1f56af0135ea2639914d3c9755a24fbbd0dc586bb3024c7898f84fe97cdfd263958c26485aad06d3579ccd6462b996741793f1c4c640f2b84d940ffa4effa8bdcdc63e987d9e178719ff0b4f0ae716a2cea2bbdffcbe83678ada472166cd61b7466523ed3159334d595babccf37aa0c89e38135e62cf0a07b4c1f9a1327b66d24baf516e5df6369a9d0f5062b8b739fd3585657c98bcd69d7d1907ce6bb2ffe534d79d9a5349a5eaf1d83957794973748b0f9940fa37d9157f15bdc591ccdb097f15931e7261bfa9d3993c658627eccdd794ec0e1b90750c0fcebdf3c2b0567d58dd517b806c245e9a25b30dfd81f4832ddaa4e956bbaf8f)
(br 160
(br 143
(pk 8 21 0x17aae5f59ee8fe2b899a489a81e9e1ee76fb59136a435fb5e81efb15e980f1795bec0669907597d964d34b37b0bec03d99ef549a2baab4c350f362ad78aef7378c94d1b7d1d95b0bedb326c59be7cbb912159b7f26312c3c366a1f0c89e523f8b2f3984ee7316415a63f9baa8ee563d8cc18ee6c630aec903c9987dc16db39b2c31fc8b6f825a73dcc69287cfe44f296cc9718e24771acae26a20fce939cb89f5939becf94868bab)
(pk 9 26 0x186292315d27cf9486835e92e6a42e4f09e746355ab261073b09a83cf4ff12086d49161f1640318ca7c565983f3426ee1ed64af135d813562f028432ec634ecb0d89cc8885704e373d03d3c6c3d9d3587abb113bff80f87e98761ba6976276cc4526158ed2d21a2d12646cf73c050f651dd37f726d10566e9fc76e7c83eeeaca0d56558dc1faf0b86e2bcb3dcbb6cd6732a88db86f2d3c01c58cf375a8aff7090c930c9a915dfc27459189b3c2f37324976cc6311009d30fb3c636dba43564a64689159ed5e6c361b2ae5ebfbce8b6ccc89da61727bfd252432c8c67b5409b3cad85b6e911b3cf59511169af9f4646d562b795f64f00c140bc607bba754e70d8449ed9e787759098c82e989f5e6cf238168b878d6767703d3df6faab79559bf9a6f75f09d5e193754aa2707c122971a4a8e508632af3b82bdc7b448e56784cacbe8957a740afb7b8ba8cd236f))
(br 101
(pk 7 20 0x9e984ebcafe3aac2c92e12fe120cccbdcca0a8f4d168ec1efa02a2c7f03c3df64a5f102ff55350ae46aa419b7ac95e0555ac8d6998765f4da216e3b4d510af066c698b90c3f89f591aa69bfa7862d32bde245677)
(br 164
(pk 5 23 0xa49a7b1694efc4e5984545c68faa8668e2dfed984705579efa791664765f)
(br 180
(pk 9 26 0x8b4b7d8f6db97d9ed9b973e46323f083d2cdb31fc2af4d42f732cf3a47e93df2f8bfa6599ccf7ee047613547832e60b4cc19d79f4149c0f5334f3e95ccabd678485e47a6a587abcbe0bcac5a9ebdac9d98f09ba59bca534d0bb3d2ce62bb4a75efb8c5984a4a5f168c8882e4c37d81857dff30a4a652fa589d511f4a6b741a3c81014bcf9c2364d92e5643a1b8da166f83d22992ccbb1325d250dd12f9f6766f88b34ae0eebd9e5f08a99a68da746ed21bfd24ad3aa6fff89dacbce204df1e9dbaac2735698b016cf5669d692041ccadd152c2e6a1a429a8a65b08acdcb9fc2ccd5761ae7580a8a65dc62cfe840c5814e65375227cd355d1608159eb7216f90fefb2161d0816ca69e2206d32785d12a3d5769ac8235669b7c3f0c4b8f4d39866097d02427fa9ab32285c7d3d7d89c3517bdaf55e6e049686e221baf959aac317e892c360fd2a52b356530b8449a3)
(pk 9 28 0x4b1963c2bbb85dcbae7d3558cba5e706e3c9d865316866690783e1741a5aacaca68c64bbcaa5d0361866532637c7d0fc7a0c63093e8acfd1eeae1e14bcb2d565316bee3d8cc55c7bca270cca64c8f14b1c6345150d7f8f6e81e5a6e13f18bd5594efde525d4afb7bab219c7c47e3aae562b24cdf18c12d2137739b8c44264b29089660e725968662761825c7473e963cd619092970beddb1a8995ee2f7f8dcbb3ba58b57f3d97f1946596c3596d8d8bc46df29ae723cef56458decc55a31b3e584ea121ba229968521f0dffdf8cf962fe32fdfe5651beca65feaebc2e1bfa68b47976193984a5a7826ab61c7a4e70d991ae95b18bc22e184cdb8d2519833c2194f0c8bffdee23a247aecd3af1cddcaf5a84cb49c1955746fd576cc5937cadc22ff5f044f65f459cdc617698d95d51952c5a478dd4a9639a8b5b9f4994efc6315c597ebe4788841f754a4e2b29878268f698d93c6ed2e65f0783ac70cf0caa55650908125c7b65fe03ded2738662f2fa5fb8be8f9282742df75e3641d479906b765a2fb61bf6cd7f5793c22ff19079e917c63b0535))))))))
(br 119
(br 135
(pk 9 24 0x9e4e3b4de7dee4b9b27314a0c8f14d8ddd56092fb7d70eeedc2731b8bbf70cc7a83230bc28a4d95f17d9407ccf7e13f0d7812570ef85677b9bcd932aac17fcea3b467091b26c1f2ab9afcd7bd09cbebf1b4183e5fe142c3fd7ddd2519c1f198670497e19aed186318849cf145feb8a9099a0dfb4ed467a2ac568b3337739839fee33336f2d17cde7732afce60ae459d340ebebd35272a537aaabc5a732b25fbf066220cf5c2bdec8228f623636bbedc42f3e5e7315f8c9a6f5547afc1feb2598668582f5f34e68535c5b7a1693c39c4799c1996ce9c65f29ff38cbed36b91334755fb4d5edb49ce2d018249a93998a9599cb1a74635558aed9aaeb393cde2b2fbfc4e1399f55ebb4c2fff1529b3a37f95672753c0884812a90cf8c9a1783952d9ae7311ccd7ddc1fc1dcc4d19d16d761a32fdf84ebf274a5c81255a3c509c4eb8c9c0e6bbd6ee16aa424277259e68f9db276fcbf5f0518f08c65c1)
(br 125
(pk 8 25 0x1592a9db4ec68271e9c6719b631a83755d660a320d287212ca2f95def87f261c96abc9e3be5c09ff3647be48afabee15ab2d2e4abdefb0caa4cc8d969c1853c21ac497ddd8ac3356586ab15c4d07670f465345ed37adcb8b4b315a0a2cf6354ebfc9e3707c12ea3abfc56018bc32c33f813ee9d16704828cbe9a3b3ff0b987a3b6cc5eb3abcf6f73a8ae147b1359d86c20a8f8f75e57e0639969a6e48b7ffb8f68c3b5f070dabcf62b898f68d860a328cdfef78f)
(br 160
(pk 9 24 0x6c87c6722bfd06730a7fddff8424319b857c32ceca59c987f967b9b2de11657aa8e527578a4218d9cbca55578aeb2ab32197b4b2bf5c2d6f7735c619fc6518da68bd72f97755c62fb99bd2d1896272f528434e9c831bb89a2456d77db0bf92a586135583e2961a336226b9afef25039e7cde2602c6c6eee1ff08470be96a85778bed3c8b727b1970eb2762ae4cacaed9f232fb0dfe2d0a4e658ee5d90b32035652b6b8d91d649e5f617ae9219e313b97089bcf47b390a33e7a6f05698435e952089b4b1d89e5f72c538d185f7756465162f5ea95f611ab82056eea52bbdc218067b06ded199556ff056267baa763dd793ccfbdd7c472c0cd53b2fbfcf473c200c2bbbb3f2533e67cae09c30bc337f9ec76163c298bedf59209be743f89cde8cc544be42be5c82466f329cc6f0beb20a74246f0f8bfaef73dcd)
(br 165
(pk 8 25 0x1945fa9b29d87f0ce0b4eb3ce8ee218cadd2161955744b4cbe33cb61cf91f448ee69999b25e8e669ae641c30eda5256125c10a61a0b489c4d543bbf2b25ade3b8c39f3a89e090b08683551699983e6c9ccd8758fb4eeea74247704585a6ab179be089cd933330dccd39a8932191949fb873753b8458e1985e14126666ca4a1bbdf086d2ab2f9cd25616d38ce4eec63b9fc379665821bafeaa246dec199634cc9314c3e1ddecb3e3669cd363338c639a68f5b6368586d074e190903f8607c4cbe2bb4e42c12bd96f208cc73013eeb31fda6457acbe9b8714369a2dc4e666d397ef6c305168f6126f1bc5b959c300e79aee372f932f58667066bfab34f8a3abda58d6ec7bf04b3e19b155752bce5b049a459b55a24dfb617c7a3)
(pk 9 44 0x19f3ededdc6300cfbc72d3a85d96ad45761bcea52fc986c4477e4a25a60fb4904f60e42c330bf826c531f2b237b6138f1de58c779611d578b13abcbe63e9d19bc09039a952a5bfda62715c0369278fe6f0897db319e31a51b4e3f81d84df8a0d85f7796d6e16eb9a77b0cd5e8df63b7f8e6642365c3186678c466307caf22efc764e9b06ddcae32c57fb0c98ef6730f09bea8c36530c55770ee6cadc7fd755c98bd8a962d25e9c0e2714d7c22af22e3cd3c49a50b0b4ca12e3466f613d0126cd3825eb37949ddefb15670cdfe32c23b71fb81697ef6297bc5b8d864b2655cbcbed3a379988f1423891792f4cee2b5f81c6d941f1dcd34eb3a5b64891a6d744cd7f8bcd39d88e3f2c37c2d993c3baf006f6448495e46def7410a3fc9b873ef7169dcf68325)))))
(br 121
(br 143
(br 105
(pk 9 23 0xb70ef2dfec597cb51026ea5b0d592b699bea6601b4bec224d36aa5f01ff4df41aad8e4b999938db7fa5433d79f6eac86d883dde9f3927107915862c8376914d3e56ff428548ab4fd194b3712fb6d5e2cdf8eefa9d089c42aaf165f42cbeedb48e11338676dfdb8e2fb8597e4b33ab7258517e2164cce495ac8b256dcd49d6564fe13e0a39bb26fb28ee4e8a477599b9946db1a5878d35edb0fdca3b84cd941f693b2962adb751b6ca328b707b0b159be62939df6e4576d3e779df4e2b26c8a194dc7cb7d560f9dc3d7f0ded9d4b176aa88b3aaf15e2a6e0f9dd3a124399ec65f99cd319d5efbd2349515977b6de26c650f37cdb0f9dd560789d8867c703cee16e5090ee4cc9b169607aae24acaf9e74b19d12ab03c885b9dd15a603b8e559fc0f31771dc2a5d5cab079de4e717c8b0f0887c69c58c645bb82997493)
(pk 9 39 0x1a534c63f8b25d7ada675567ef4d7f2a45e5f551545b993acc5f6e649a9691d562b7ac8b699898c6facc6b0909c66d8c5ab2afc5937076afc26b3aa5c450baebff3a29263fa59cdf832fcdf229316669b6658bb8e13c334c6104be866312b0f7f90efd58b34f1bfb30df4e24afb9d7f03eb2bd0395e1babe2668fa6fa41dfd97c832969d257d2792e6b578777f102158cca88a225dd3b07b66abb3b4da5860666e928ac1f840f6e81ff616e0f20492a6a2423b88135e07b10caa938af8d21e9a8904b664c2f156b17c55a7ffb415abc1e15ee93da506f1316cdb6d3899ae2659862c8a5f6b9c22ab854ea1fde5f7cdd5641cb052ea5e62497e8123763b66ab7d6a5fe01812076b135d15917c1e7cbf9892790603789b95962260496b69c3f8832a2dcdcdf29176e72f65cc1122ee7794dccda70dd77fc5d151597ceec3eac2ccf29ce240e6ed3e9270a14931b7c7f4ea58a7d94dc4b75495f6e625982587fd8ec3c510b6987cff4d5eb6619ab24195a58d939e2954d8176c3e521a5abe9fc25787d56615f1377))
(br 164
(pk 8 29 0xd40bdcc1235f8df4cd313bf84ef58a69c13d66ea09381fc3619a37c8c11cbd576297e6ebf88b4c58229e5f0bf5c08c1ab02fd35fbcefa2d55cedcf9638d7c49e5f6955b0f6607cee6f82b15855727b66765f88e0a6aae0a01994bfb6e0b64fec1309c5b0efc23541cc9c40e29954facef59ba457d35898d9b913b0a74120f9ac4cdc1556fb6b9911b4ebc8b05412b34ffc39a78ec6b725f0cd535ebc8bd27b87d87b4d769aceeed3a13b5d5626e5c6ac339bfc03719944b9abb8b1ac24e4e125a309d3c4f727bd56937cbe69bf5d)
(br 171
(pk 9 32 0x10556777e9bb4b4d2c62c866291766c4ef71362c0946208eee6a641c24dfaf72f9b81e3fecc3818b825556e4f772f7f117eeb38b48a6b012e60b2959081f73aace168a91854fee6ab5d11956acbc46ad300d7f152f8d837822c88975cb662ecd0e6d99bba8ad6a458e5ddb359cccdf62b388e575ee32849ad25264d7245dce5d02c54dfc22666f28d5b616e4e2e8d878bb563916965f61b95935b65e2ac99f43df6ee45bec22e5ca9b636099d461b397d845aef2a457f487a48bf76cf63116f5a333319c123f96614b7cea788562fdcd94943e59d34567735b6cd39396049c975b3494545e3739b0e1833baffabc083ac9159423a31abd68b22cb22eddda64c2e2a5ce6572ff0afb9b2d984c3e9286ee6c3540fb0c5a83333365255fc6cc2df328eee691026ac55f62b3b)
(br 87
(pk 9 40 0xb9da4d2a920e69be112ec3ccadb774225b9d556b3a6b634942e8303ca45dc738cce0662922d3e8c19a0fc48b09222aaeca22b5211624badf03cc93c11c306e19b7c634d69721be5233a4a4faf0ee9565bf856298632e3ed08a72153aaf771f69f63f2e055ce11365256ccdf1957bb51cabf931f716bfbc5866fabc3e23aa16a2c9a1ec32ea749ae4eeaa319ac64d97199422b385aea76454d8accd3b6bc37db4181eba753581e4def8c6e5ce554d9494df244c9dd67f722cfbaf3dc6eee19a4a7d8511b7c46ca3dcd4ce31a6b104376acffe1be22928ced3b635fcca046270c3ac891b9a9dcbb72e44b162817b4d495baa8dbdc4cec3ba54dd7ad5716f778b4cbf88c56d38bac935c88f49bef7cd6273aace769c9be276d9af0c2716b1820c615774df0a6e339a91b49418dbf04fb86a860c6ac88f521ae9f9d0c6ef34b0f4c59e3835ab26e4f1be5d8e76dace59bbbfc6ffb86e396fb6dff8a15af0e2646a8b56456d759db19ddff54775793ce585a92370786dbe823b7fb0d3415885b8d46c641efa77a755567115564a6fae81e3982ff63abcb4049aaff1af6e1)
(pk 9 25 0x1593595b8d86d18ac9db5d8a7707c55b144d798b2c01ae86fa5250643e4cd3a3f730af9c09adcc950e64970865dfdda475965d618aa7873313595b9e21f7dbabd86d8cc88c9938ea265995bb63099b8b58697fe1ccca4adb16bfc7375651efb7349a303e2472cccd961494370a51c10d90e87c38c14505a2b695fc37451547da3283e9610c45c10ba59b90b3391cb846dca0d2deed983ebf89b8d257755c761bfcc4e66f8ba35b9be19aeafe771c9bd51d5ac220dd52b735254ab21117a083d35ba35a2857fc09c068b089dd7f32bc6afd954986e5606e37cbc2ad9b5acedbf76c615fb71ad5bd50c4ddf725d9cabf8068922e88a74abc107a6b8f08ebda6437d18cc6fff8ad539954db0b1899c37d239a7cb967350dc4506c31d7b4ed55495fe4cc32c3742d34ed335e7d82f895e9b8063644b7c4c8a1109f683c3361a08fb372a9a76bb05)))))
(br 111
(br 143
(br 109
(pk 8 23 0x4652bbaff6cd812ce164a9e98934c5f589f508f3b15f55eb22fecc0e90db65641acfe20a62cfa55fe2f31278af4c2b36f4c57df22c570c1a7dd399b959cc5561e2f9a6e452ea39d2153dfc2c76cceeab5d0f48462a52962d1932f642f2aa66d62ec7c69bfa68adb3af1ff4a08617335f877cee9b94a2a560afd2f788877c435d0678618dac5fd21507a30433b0674cc5d4f0acfd279512e7611bd2fe7243b334c7cbd0cebc3e57df47d21eed2bf91d4ec1ce25d746339216c3363468fcd89)
(br 103
(pk 7 26 0x1a77a2b0f44abd35b1991f4dc8b6b39ba7d2707c40abc5689d992efb4729959e117fb0cff4235f6bdc1ea95c4571b3ed0f37cdec3698dedd1c439dfe375ac0f9cfd03c9c899ad26a408f9d5915aac873d7c2b30b7d333049c5121e15d7c0f36372fb7691c124a90489ca49b4cda4ca4d2f83c066b46564bf1f)
(pk 9 31 0x6471d97c057bd8915fd22d594f5fd1f225dd63af8813a82bfd3eafd9e9410e99845e78aa24ed7f47d0ef979862f138be9ebf824b4bec4717da93a909f37177926f8dfc37be5ff48e5cac4acc191356313b0dcdf41b48eab7ac766eb91e537b384eee0ffd150dcaac6e1c8dfcedd5f20cbe971c7b4ea1e178330f653497d9e6a54fa3ea5156db3e220bda752f75b3752d647c2c82dace72d5b19b9ddb65bfd226cecf9d4d642edff13ebc775b1aae6b8b0dd0f7fb6dc9dda7d27aeafe6503cd6ff2f950a88bec272b1cbecec064180f5d0df877e25a4720361b6fe85b9750b007ae96e7761fdff47c11dacfba70b74958986de7d423f94bdc2b0ad8ebe8f96749f1e9be5473f42a1e90c4e5d34ec45f1ded8be0e15d2358efec72f7da4559e2b8b57879dcafaae6b34ffb3c5e67ccfd3ece5089bcd60cfdf2a37dfc61e799f695f774eeb7cbf9b9e722b58bc1ce7607c862947c16feb2f4d46331eb2290ac5b662ffaaf8905b8cc22153b0bee53b43c0e00ffc5679259b1d4fd9c5ff718b79e78910baf4fc2358779e7fafb66ab1763ee60dc124370ac19cb495c3db652385be91cdb0fb6372dba3)))
(br 164
(pk 9 35 0x1ae974b5e80cd48bcdf049c42232e3761c5cd196ac264e13d2f747d9e35ebf66ed2787755c19902ba0bc9e2c8b69b8e68ac2b3d3219da6ce329a6fed99d4224f15c772f0d7b5671ba28677b8a586374b3d74ad22b1ae117f7f27cb6734677ba2dba1df1393d56ea4892a8652a991fd26b59c04f4e2c06332c6e43d35d5e72bad226d99c7da8f94b9e3711caf7693c5617b487a522b3bbdf3255cbff12dae271bbf959dd49a98b1792cae2ebfccaac56d3f40431127b3de732393f4db18a611d213beb3c892d26bab86a5235dfd1f045194b56e522d9b5c570427bfd56fb15c034ded1ca2f485d4a761d9874a270891aad1f6cdfe9abe2475c2b366918bea4574d7d1dbb4ee6b132cebe7dab84ee4a8691cf1a8449159c4e3b159ae6482f726ab9adf4e535dacf057057d1248b67b5cca8a45e99ae19f6d7f25ba8ae6b8a6092d18ee8b262ffae5613fa13b58a79e6cc22c7179bebe0474b85c4c22d99ac826b272f8b2cfb38194575216aba2df5b62b9f26b39639bcefba2f8654b35c6ab1785622159773c774890514565f0ac7aa4d9c11f4d16bf9975c2b3b01a1)
(br 101
(br 105
(pk 3 4 0x6242af024ce6b)
(br 220
(pk 8 33 0x1c92657457898107d84520f1ea4f856c94b59c408578ed0c2b90c3eeb25bf743fa7582bf256714e0615d733057e489c3be09f247beb1eb086862cf39564eba318ac8a97595a11bb56fb2f8ab95b11f3b65d29bb96716e79d7748f5f24e49ef52098cceedb1907c408a5eedf2cef71099dd4db37cfb2ed65d4acf8602e7a4c2215e58430739d43d7d76462d615c62ef671f4f4c9f513167d6f8ca2715458af86558ceba2983)
(pk 9 26 0x2fbed163b1592ef94762e9fefe6cf23aac4e44dce292ffee822a6182e5f67f4db669c59ad5920d864e079ad7534a53b7241b4cbaf383f218ac13f4eae27fd14afef179c7626d9a11125137f14806436715bec4e22eda00cec0f15b109c1e3b61148af748f89c98adbb15f0af5700613c3d3227481e7d0b948ee4548413f86607672ceee599e8728a96ea506d210d12d6211cf9cbe2975043278ad79c67269a78c9ac85f6ba6a7b857c305c42c722e577ad86293d09c729145f0b8c9fcd6af20cb35d3ba63174337528f97c4e2961191569e481d95dc98bdc8a523abc6585862187aee56dc7a2b6915496dc52f2a4322d9cb737c0f2e84d887ab503d14176f967d8c1994abca52e98abcb36c6523b6cd784bfb52679d81e542b8ce789817ac7ab34867ae587a07f8c182e728f930aeba0cdbf862ff4a7264d27193c1208ce15323b1304922457634247d84baaf3a8679f11)))
(br 87
(pk 8 25 0x3ac487f5d2a2ed28a57f1b91876e4712359c29fa5d3a83eab0cb0b66e4464c3c564edf516bf8a5a901e2ae58609c68fa68431d872d784738661c48eec1370ec6f5ed70cc459589a1f12276ba3352412a03c9aee96b2a8913a6ba957b81718a49e2b866d70eb47db199d670eda4e454c84d1f086c25d1e8ddefb5d670cc54679283317365c31c119f3e0774a82268fb885ffc442eb0df4a87615d27d774dd861e3bbd22ac37da946346152c6093c5d8f9f41732752f74b637be26650f44ed382318eca68f93d56e42a7d52fbe8f93dae65353b30a8ec9e657f9a939ed15607e907c7614950fec3ed1c7fc2527ace37af35)
(br 192
(pk 9 24 0x2aead4db352a3efb29fd22a29958ab5390cb30971dff33770f3a1615355d5ed2fb37184ff86121bcea74fabc1ed28c204ecb0d21ae7558ac90248f063ceab5300d354a2995726daf3848f0613bba3b5792eb9cc4916de741c77da4d43515f88e4c77c351577d0ad59610ff332b350c5b6b9d03a63bec314d3e7746a4f6bbcef116df58615d660e24ab9cb4a3e05b6e2c33bcef5ae8b31d90aeaed25670d3e1d9a7ccb859cd19c65d676922f0e06081a7cede4881a0eb8ac903d0279c851626e81ab3dcebeb0986a54abefb4f98c52133a84e2c35740f74f7d71c98ddc351849cbe9a6931d3edb57bb5e7619743195c862accee308ed993ce44ea52690af937df136b28b2326565a90caac3cd713bb84ceed9b92d3a58cbdf826dbdffa1022f93724ee277d54331c1dd60ae3bbed5cfa4ec26ae816d991dd4740bac586a4545b5c2ed2af2607b5c91cbd13a9401b91b99244a2e585c37af4d226ae5fac959116e5ae2a8c6a27a115bee0e99e70965f7557d6dc5243a62b59c4df5eb18dda59)
(pk 9 30 0x14a1ee2b38bc71db714b66e05ae5d1d9085f9e07d7829712b9a719c52b3a9fc317d3c271f197f8dc2cdff869a376c67761e3150ccf3cdf1b8ac8b4609209e7956d8ddde3622a6dbaebf8ee08d8dc8df3e30dc44d84337fafe371cc1f7c16e7652a3ee4204cee04ee07aeb0c8c4309846e2cf3bb109aad7c6e2f9d85710d9f15043321383067022b93db6ecf8b27714abcea260ce3ebf9746e2a15f7e4a09ff8bda581bdf1559d4fa4a338b8092103a719c2dd6a79f0b4c4899ba918dc93bace607219d4cf8a495a3e5403231318d28a615b182391cccc43e9f02f2dd56891025f18f9eb2e496b0679c632260d219493fb16378aaeec8eeacbcecf55d740f0ae1df752ab3bac48f8ecab3c89d201c58d3a70ce32332bf6cd3a91c266a0cca471733f84f3d9c55e9f41f24206430816126669d05fe632ce523b6370219725069f7ffac67a91ce5a5818c6af77baca7c2bb6cc55e092318bc1e82ee522ccb))))))
(br 112
(br 135
(br 103
(pk 7 20 0x1fcf6757b23884c10d4e22ecf2ceb3c3bee38d524a1f1c4661dff92541d8c666117fb4f1418cbeff15b5f81274ed250edb1a4accdbe38a759f7e158bb6fc7906586fceaf5f6e19a3d7e6292a5b14dc5fe7b781684b3d1e0719dca0bfc77da275c839c762b1ba5915cc2ecb509ff58f559075251a8c6c73b424379d37fd)
(pk 9 30 0x37b5c56b219cde7f839bc39cb4e73e71bfe0b4d7ecf20bb8de024b3ede77d9e740f9bc40bd6cf69afd12ac99fff5d85aff271bcbb4d71af65f6effaf13a126fc52bdccb3bfc19e0bbabda619f5c5b9de7367afc33fdbcef9b1af81fdccb51e6f69ab262d8d0658f5ff9eb0956e11456599697ee6d35646372e161779f4b3995bbb548e18cb4169bce891b38a4a606228ed15913f968b3b9505eb03e0ed33be7d7e271989d2ec63818ab5d9eaae33bcc507b38fed308673f70da4a3bd88f98256424205592d1bd2525f187c2d1d9ff6c5238d4771ddbda631b1eb26d838131267e3dd4b93f48b18c1f6f8093b34d7df58a7d8f03f8e778cce5a949bee02557b67409fb72abdddc15fb858772506b8f047dbd66fc96e6556f844af07a7c797b4b3af9895992b3c21b8d3afb70bdbefa67c1115597d27412fa53a7d858440e5abf13b6dfe777b9b810d9984fed52a684938b970881c73c53dcdcadd8585a699fdeb1ba74523d3bceef7198ccfedcf7d8c7b9cc25889d69a7bdceffe39bde58eeaf7bb780ffbed867ca9bcb40909f2cd4f9c49c7c9970eeb376ee4967f598e7f1f3b616cd0975d8ab90d74c76f9f040bc54dc5039f7945dfbd51fc5676d79eb3d6f99))
(br 171
(pk 2 1 0x1cfbc1)
(br 100
(pk 6 17 0xdf314e84acf055e1a9ea952eb2af6da0e97c6c763737ca835820e3b47f19c781f4bfaf591e4c8276faffcfa1e316f)
(br 127
(pk 9 26 0x16676410cbb7f8a58ae6398397319d769daa27c13e4087fd8c10c3fb9c798a0e6f0fe4874f9ea68de07826987c09d04d5c93c76cf1569525cba6a3d120f86a56370e8b3c707a565674e8ceb3075c8a7cf47b8ddc56662051e6dc97ac6e15c13783ec4acae8fff6e364f29a2dc9158138a82f76ba6a920e8f58e6f4e950cc73ff03ecf31358eda5ae09176205eb07da4568f024e78ed35c9359b15b954b41ce25d9e8f4e8cc1242dc7039d3cacf2419b5a095093e6caa6b49ade5af23cb319c7f3d1ac1c9d157251e09275767369b4bd7ffdb9f0ffed17a6e7dcb8f773694d7fa75da6e1103f1954e6091998fe096bfb98a399ff98a4c3faa9b8bba433364958e68a298b69e83f8f7dc6e0f1b29f182d3f83916536f1cc7ae3378acd6384cab9b86f3a08b16c6966f35c11a6c55e2d67c3eee09f1a68b0f8a65ccc4cce6265ecff9ee1213e4efe9aa3bbb7448721376a2692d3171e16d67d666d85a62bbce71668a699fc563599f1307bfc6dc9244a676266772dda6ce74139fac06e26e4ee532dfd67adf)
(pk 8 29 0xff17cd62b7ac408bdfe37cfafe7244f839c1f3fc4337f3eaf7be17f3e10d1ef7cfe0b72f1b086fff5812d2d6224124d362b9f598560e76d34581b357acedb30cc9e9a0197604ab259afe5d4d4595d70de59ef8b46e0713b6c2a31b5977e86f858ed6b92ffcec223769abd883bffa50df3b4b9d1c878ff6272d37183aee3ce2b6f83d2529a2d59698d40e1163a74983d5f4d1dbdf4e94ceeaf07b5da6e3f7167f76f07698f1f3e36fa3f818c07425ade716f6be9df3ec2c59ff8fe6af7c22bfb6cde6fbdc1162271dc9c1)))))
(br 139
(pk 0 0 0x0)
(br 171
(pk 8 30 0xced9831fd9f3b9c94cb4830920cf2c1d2925af917a63bb4ddd96610d9f4d358a4da924bc337d08a612cbf229a72d3a6350f82f167715d184c241e35ddc7fff01f35ba0cefae0942073b7cec565b6d76739d9543058b690de28b59cf44595a9f77635565c925e9bfc859c586093b9b80b49c5bd66f8dcbe916ba19286e48a2d089b982ca680d942367c42e5b19593d528effe30b434f948ef7c77b3cb10ae56b11879cc4e366561824df4789fd25fbbec8a5d)
(br 116
(br 135
(pk 9 27 0x17eb9be26c582fd704a3c9eaf33f89c93588912797626b3847c49c6bc5e1aac11cf34c2dc19d6ad9718b26f955661679729f7648b111dcb3b38de2786117a64e3ce39a45e3f89b19f9e913b2bad571239cb3e90d677736076dbb1de74b4d26ebaacb4d317fac6fa2dda545216a04b1768b220498c5acf7c531e698e542dd6662b78eeec84e2c93d7f6bd9cd8dd52537c37fdca437cab8c5e2ba4a2cbb54f8dfcf2cdae5a0dabc98aa302bb662d4931960aedf874a3df5c6fb79554d8eed157acec6faf92dee2b8b5c51659f2fe8dc66b969af346c9480efbc946b726d72734d7c92d24c42f102df2921b77716b393cc476cfb14df4d17967da2f99e5fd3149890b17a69bf1e081462933e76c2c6e090aed63196f5a970c1685b9f8aab699ef2c52459367dbc2b98ab38a586e363b97362f1b898b261f682f071bd706c595256a3794a447663ee03cd32dd)
(pk 9 29 0x262e598b69dc6627263cf7711b3dcbc47542191e6faf259d8f7639f59c72ea3ddb212132d027e86d1e3bc330c6c986b337f8bd62a19c7f4d05de29acdeb37acd33f825565362d7081a7c62219d9486d2c715f7053a6eafae4991d911bdc5ab3cb4e91f863fa9f71bec4cea09374944599e8faada44ecfbc4545a9d7211323ca6586f76f30cfea4bd637fd03b7c699318a9f2eb6b8ea65a5c9d31da5d251506b324d9e7ae68bcc70f1562988ee2c0ece84cdc8b2c916ec8712786086c36f86cbe3b15d179f0750737cd60947976656648b3e47a705b9bf16cffd05704c5d9c26cf2ded0d554cf6985b8f7529b316fb8a3fa3c4cd554d62045e10deecf9bd165032d74d89f64318d5a3e18c7cd11613ae2a64320e1935e386f2d1519da6df003fa2a6e47ceba48d2577))
(pk 8 20 0x265d3a916aad71d5b189a735d777d176d92cca8d739aac439cfc4954acc8672ce7bfe44974fb5937366af4d158ef9e0e0ad59178a966113bcd46118af1dc6730aff4c73f8ecd93bbfc3c32196508633abc5456ff6f185bb96655e78e6b2f14480fae2395dd49ff2b248e6cbcea867659e89226b203f8f18b2eeca48b3573f95903b3daf342ba0c55bc198592a17f1959092cf8ae69ffd4face7a089bdf581966a7c6d02aa1e9bd4f9edc076ca0cac773648d891207055dd4d162b7d18c8d4fb9a1)))))))))
(br 135
(br 119
(br 139
(pk 9 29 0xa54e93ab6d29d532ed5759c5a8b2791a99ab6ab12e093622018d3aea938ef5dab4c4f0b70b92b25e08cb09c6f669a5f348a4cf8128cccd85813c679c30fe226199776a7c8ac5a618b3098c67cd86c248cca235f1b87e4ff84a7f49a657459a734d769ce9a7fb702467458dfdf0a4c62b76a6b94d4a1123524562e7d73f927ac87f6bf88c69aed4b576566ce616c37be2477db82b4a74535614b5e58be46797be5aa74522d75c71c41ba224f2756c27d2124efcd00c5ef28d95f5ea5ff82d459846ed76b39abd6751bb293f9ac917564e0ce9abbd309f4bb502485acee40908aaffd2dbc96313af4548cfa45fed4bdb8cf5676b5b0bcaced44717eaef1698bf34d70dd715436baac9e2c2a4ea64ace374811fd226075c4e45ff2ab93b56ad9499a5e95969c8385a0c0e7f0b4e6c272b74a4c2c859970a45afc88c7f9a3e45d97cd5c4790acfe503b38d73fbb736d1b59fd623067c26ef4364a5a5d42f9196d6435cd94c52f25f458576ebc51ca3880cca37c31879f1594e6f14a2c5fb39946ebd13a74f2076b6f5627576f59d567610da58ca424db4715fff4bbf)
(br 109
(pk 7 19 0x4d8bd30197ea639d567284755934206fc5aabed419c529e2de313f48ed66ecc3cf4d529b6d168894a2f62039863d17d65349a973ccb604e996ab2aa6a4a63380646c31e8225fc614a6b0c7b5e5fed9591995e5288b1d71ffae14d9845c869e3978ae077cc2dd43ac53d0338de629d65a63f3d2b2736955d330a756d32a4a74d6b8adb34b975977fcff2171e1396b2d3aabf5f)
(pk 9 34 0x2f84ed70bec4dbca7916ed2bf556d429af85e29aae53a2c46b2bd52f18c437ffb619cbe1bbff623d4f0d41bff93b98565671d16d2a51b3955398c63d7e617eb4d35cf4e30fd9c624d375e2fbccd72ad7c576da3943f97b9fe317e698ff9fe631e19981cef7beaaab8d825c7dc38f193d34dce3bbe2fbfd954a4e53b4b6611278f5da94c27d355c5fb38b9d7f8c116203c78d92b80e5b0ce4fdb026bc5f1fe5f6db66a555eb98b64973601e457f34f77f981310893bf677ad1f61ca01db238fcccef5824cbe6620d7c5757996ef88ff72b2abd3a0ccadb7ac12ccc6e855f3ebe6c48ea578b6dc61f5d8caf379c304f841257ae05efa999a915cf7e317ffcd710d4a4f0a4d30cf40a0ebf55333329cc219e4fc03b2b96dcccc7f3147a99824abd7ed9704a946d18e67becf871ab2ad7a0955e3ff5f9cc36e39d3fcdc73f28a971a307ce34ea78671cefc9f5cd79a199c8bb1945e4f2ecfe5aed971ff833195affe367315bdfc2ce45deb71c48ee701e699f4d0faf8d4bcc6d89fe46a51f9c852d14cb396a6976599578ce31176abf6f)))
(br 140
(br 117
(pk 8 35 0x812f902ca10d2d5b57a951ebd1b16c4e6f6781ca72e79a4d69a3c0eaa2b4b8b08b486b2245a992c5f20588f9478525b991ef2fd2fc62ecbb72a8c97ccb85adf59cef3cc5e27479f6fd5e2fcd3e9b25b98522d79b78be3355d47fd57d1b459bd7aa539864af9f70c73b38bc65da186e2efc3e6fc5e5315aaeab1eaf17dfe4e2f8cafa325e0e3597bfe7fafb1d2c44779cf48bec41100c2d58bf5567abd4abd138ce6f2d29d355b31cd9893da58186cd7a61e9589b2c1cd369089893cff6fe1867733493cb9cd8256399e7a69270de9a68d4c8bebf1dbe9b3cc3ab1b3abbc07269896874fe14d5ea52d2784f4c64568b67957f415df9b1386d4d9b23d9a27a6c791e47c1b12be597f0a1e87a151e2359)
(br 113
(pk 7 23 0x2ff0c3299cbf832adbe6b7b9c9893279ccef19dee2b7db9cd25b741ab6ed37be6d9e3adca1b7ba0eb21b4f797e9ae2614655f9fcd99875e72cf09e9070665f8333662724d671fd859e09719cc9e751114cbf33b7957699ac6b2913026bc9e2d576726269b78539e567ecb)
(pk 9 34 0x559ed970ccced8d3a2bb0b788bdfe2b0235b158ae7856fe025ccdd806c71022b7945e538b27873075f0ef2a071a94d85aecb40739fac1127b90240fa40755cf4397315fa16d64aa2fd335c98becf6231ca86611566bc16fce69562fe9bcaaab3b394e63d8f0cb4a7f9973deee81259799fb30bcd66dc273394e358f4d72d133280c9626e42715ab262ff16ae76794c039a088438f3dd1eff1689d3c7be967b5c5bf427478b68b5ce47d644bdfcd7c723c3afe8fed3398b4a8512cd60396e78ce7dd227e98a7555e2767c8dbd7e361768c9e6f528374f8678a39e7c62f909efc6effccffbe3f25a1b90237fb8bf73699a8e6be6c6c57f8f4de7c97c5f6ec9ef77be2078c731020d4b4fc9fdeef58f7cc7ad219de117e440a9f3766976e32e6f7b9ae5a7c80e6b2c398ce2d618f658c86c545671bf3343ff983a01f8c812431fd89bf673d613839bc285a37057be733bdee531ea3fe8a7fd6779c96f9eb9d16bfc40a5bdc1498547a53fdd1b25cd678ac5a14cb5bc35d705bf6fc04fdd355ace1)))
(br 112
(br 182
(br 156
(pk 6 16 0x4dee9ddadaae31db5494860d521952d2771c11298a8bcf20a4e7f89cfc4cc71bd988964f98f495d68bd70d8b6f46faa55d3)
(br 166
(pk 8 26 0x14ebf0d8be961153b1c2065ea57fafe0c2f188da68bce2a7ab8c0f1c12b38b69f43aaabff330df745e0e93d576201afe3b4b7d0bf3d557ed7db3921798c19b701ea3cd93bfeec58f06f335faab24bbe1e82f75c92dc2dd8fc394eea1ca3d727c6a56771bd60970210c8ac7397e6f38f1eef93bec72da0756a6060c7f3935716e895b518163bcd557e2f4d2d0bca8d0cd58e3638357874a86d0fd65dfceb2cc8a8b49f1a911c78c68e73978b37affba4185f8ac71a82806bf338a7687c90b73f8ee9818336e2d44aa614fe54d458a78316a3fafd27d8ea65b)
(pk 9 25 0x54320f6cceb20549099b1571ba864e45dcac70e2224f2ff5c6dca476863eed952af34e6d37e48f0dac7edb430391e4cb31b72521b4e77c07281521d3ebd36e3dd91f5f9291c549734cdfbe7f8ec9633276fc546ebc6d4fc98b4dbb177df9398da43326b624fe759573b2204aba6053b312ab9bf25f14e6dc93f859889f8c491c5a281a77c0ee4a436060ea0c5b6722c1c1f5b52a7d88f48a4f655b74b7b8ec968c4b68dae066f8216efc21a5af5c09492a291cf55b6068f2048314cc5fe37b6ad0df677d5be32fc99ae4efc583aa84cc6c5abe3b23d1d9c5aef7d8aff7d6cc3d5f0389ab6142046c8aaa0b186d8e980e2d7309d2c710b7dd36c0673606f736eb61ccfc75c277284e6472499969a756ef8e61efd17c29f8408b48a598f377cbe091e82057c970a6d92e27e308162aa7378d9c53e53b6393e53edab92f729957c0db6316bb240ecb0bf27de24b839ccdd8e625c1c1db397e7e7f35)))
(br 231
(br 188
(pk 9 29 0x6a564f5219cdeb013eb013c7594d0db7de2d320e39cf813fdebbf1b7eb79bdc225cb59381aaff39cef9eb04be4d3718561633ad7c1cf779899e58e0a2a3b03afc3e1e84ec5a187bdd37cab759ca68a8bbd33187e7acbcf20f999824db169eff1f99c69655342b8e7afe81270b399ee14c2c13fe821b64755089cd04be45bf1be0a4539a08d5c6ff3b20e6728e700d34c2d7c4e735783e6df9988fd7f8f2bdb6de3d6672b3f45a1b0f9f4dcde204146fff135fc1b2a1b7f828495f02be9bc2398feb57afe3f1026fe909d895ee66d952d26f16c118d197efc0e916d98b66117fb8c975e93d544e5480e648214bfd76797ef92b35e130f8ef16e712297e1d0987ee52b25a5fb797e7e13b5da663f2877b0d04de0eb6a4b94ed0c0a48bbf1c0fd43774352d84f4c6f3603e5a895a7346d6bc9a6fa45a18b6071e9d9f5977d7ec7379d9228f4520e9f81f1af2416c89d976ee334c48e962716cec8fcf88d48ae613b4cc60d5b55431bdb38c14a73bc5abfac8decf627f)
(pk 8 26 0x1738a8af78aebc7adbca76e72538549db617e7b660a93b3c0e53b75d6b9cdb3dc7e898f6b22a2f13b661168624716a43399bf7e5d6247bd0289dbc4de2d9ab63b00d22ace3afd7f52422627371b6d7a5654e6a050f8c753c79eb5642731a430aafcd57383e8f678457c1ad66a8be7af5c8a76e67888387ed9897232faa967e3361b0fb3c25ea8fe44837e0dd9c7e26aba46b629eb27fb8fe8bf918f123541c1a89c65cfcaef81d7a11838e038514ccdaab3d7a5389ccf0aaf5653c36ff0544ac32cc9767bc465c7f243adafd59399db98e0f83ebe906c050938e4cd6f5909eb835360a26ee97cc7d75649c0fb1c91c5f31f5f2381f6f30ebc1ff0d2d591b8ab5f6d9e44af5b1d21b0c6af1aa78bf93e414630ff5b696f9540feb8395937b1d3))
(br 217
(br 66
(pk 8 23 0xd5ae37c748e16b94f1ad83a139cf4cf1e335c3e56c22df051c62d9dbecf3c76e3516e07a49a661a59abdcef04a76eb39e9b31b8f56534d3db013a6c57c637ac6a4f3c8e54a6fe99dde34d6b9c61785ac9bc3b37da60e730ecfc5671c6a5a16b134f3c822dbf01f6c6d4adb7c6a6f71988fdb61d53122ef398bb388c676ee49cd2cde455314cf586db52559638d6a99e56d4d8e829abf24f9a8cfab938a554e662a7)
(br 209
(pk 7 22 0x1ff19cb7b5c5fac8ed5e9aa55ebcda186e998bd9e2a59e227f2ac8eca71b8e2226162d1f9cc22be2759cc2f5cace7df86d5c6824f6f0537cef3995feb132b2bebdff06f1dae6331ccfb788efc3e1ccd454c5b8d5b1795bcf69838be538dd35674589c22075fd8ebd4b27c78a7479147632319cc199e885b7a5d5)
(br 105
(pk 7 19 0xd75fa3cff367f2be319357e1f2fc4bff24e6c6360f979046c838ea9351ea59897d7f03952115ea455957ab62f63d5c08c5a68dc5657c9d7aaf1783ea70a6266d77ce3ac84e7eaf533228a4370414e7a47affc2d0fab23537999a5d5)
(pk 9 23 0x6061a9de7a1eb14d36a6f9ccc0ffd1ecf1a67a8959e14cf6971a4465c8fac98abdae3d55d040b6ebfd339fac8f08afc3e7babcf5931fa441273aa579cab2d71be79270daf9eb3d3ec78d993c89173425e2ee50bacd517a4c61e2c335566f65eb051eb8f1c6fd9b5c12bf3539459d91786b75a254d37f4c353d7a77a47838f5c5a3c15f45ed75ea25789677ad21a9f419de797d52af4036b9a8f57e2082bec5afdae074196f6c37c16f651e111bf48efc73c8ec4d7e1f17e1f1eb6da79e458124d1e45388a4767363ab25f37a5d550229da6f748b037f8567d77e090c4f540a4453169021ee06ff14e9229f2ef7b9450209b7cc6acd509cf5dca271e070a07df5ea928f55c719ea04538f6b852aa3dbc779be2d312fd222dca62db943eadd6dc6f0f6fccf4b8f051be1f529a6f48b9a13af9febfd71b322a457a779a9bf4c9a67c7ab6e5cb819c67a0a6fa48e336adafd37970d48fcf0761609f5cbf364f3c9858db4d7e0f82c592c0e7a9a13a9c07c1ca713e90d4c629da6d22f05ac86d7c25c9f971cd220a9a074b17c7dec8eb))))
(br 203
(pk 9 27 0x1de07d372e0381fd303beebedb6607d31522f238bcd4d3791e4de9e37dc75416cef03e9aa9e84e630dab145a445b15057d37d642a6fa681f97bd9056aa9d9e5ec8a7e2ca81dae224b3fe08a98683ef8e29cf37ebd33d2d8ebf8f299b6536069df1eb3cbfd31bf5453ac85b911eb8b6041c74cd54972eff67881488eb3d6aa6fc4a29ab2a70abd75b0d4ac951398c389e94094e895fea66bd4d058c63489b516e3897eb5fc78228f0a2efb3c98ec7e0a1fb94d70de5a55b6071e6fc7eaf0d939eb13afdfe4c3bfeb0b7f812c4de0b5906f2d2a630a8dc78544c3e8cc2d54d3c736cc2ca476ac988dfac2db637c86d9ed9aabd616a9b784cde629b311d87c3d6998cbfc7f94247138c72d564a8a6c453d0c977e18d6d59cf55cd735eb2c744a0d4270c14c56f193e2aa319bebf03e99a6cf7ad1eada08cafc4e0718c605922db985b8c6ae29415f9bed0ce6535380eac959896ce7f)
(br 210
(pk 9 32 0x5e8d9a48ab94c4d4115517d64d3db2b3064efc79a57ecf27beaa1a455720d882a08bce66faf5b3538fb2a71c6a9c64e0744a1b7820abdc72aab6c756477c199711643114553516d9e1ad6c36cf53d64606a18efabaf4eca44df7c8351b41277f9d95fbe959d70d5c4a7de59e36b357a4efacda65fb993be0e2dd670d5de6fc58378b7cb6c5b4b3606aa13b9a926249aaae0756d77d22b39de53ae53029acf07f35d256dbed3ce7189db94e6f9e8c7315255b29cd4d3aaaf4d2b2ef6909c5b525a57efa16dea6eb8e6278f3e5f92ef9cb48d914b3bac34d22671f9f2db6f8251bda6aabd35c1e2cd3894a7639ee2cf8ed337c671ad4366a37cb432146fb5cec271eb3d1ec423e2d8930f803f27d816982d39c9f6981c9d662ef1db84a5589469c9f355f8df90db6da921bb26f60636b866b9e9148c272efd3e455435d62dbe9d9c70b577df28353)
(br 86
(pk 8 21 0x1f9d357ab62f55399f25336a0235bd714f4a3df4be36df0d4a6aba9c08a9c19540227fabe929c18cff5b5d6df5f9bc6b22488a41c71a9c15f44f1c91620fe7a62dd9a7b62d45aab6361144aa6719a86f6de66c2c2b7c66cf437ae1aa3d88574c2a16b2029e98d9f6db56058a19a09389afe5b85bf9985bd6426fab57f82dd21aeee500e5b96afa503ef85f3a640ebf47bea0bfc8305262d53ad2cae67b6b9677cf31361619bfc366f2ddefaaee2302b300f04159f6718e836d46dc8c0edd814a4c2d3be1b8f625cabf37cc40e2df4c5a829666f738b)
(pk 9 29 0xfcc9fad88194fe39afa6ab81cc916619c765f1f89a68b6eb09ca73d2b67f6385add9aec48b4d192af77c117e4d7621286429a6075812dc0701f4d8ea4c4a1f14d142da1be1f0763a0cda9cc5bb38c096649f3f912a9ca648e9927ccbbec8b68b22f1c8a6483ba4c724707d8586cfc79491f635eaab03399777582f2739a68fc55f9488c2cc49cbe2b0659985a287a7f19709d6c6063cbbe129bda68946f2d31c14c6ce6326b4314d160a917949763b3c53d71689c303c76d45a3d0a8520f9767cd0b62229e9f17f53678f78d81553159c60445951b7f97d9ff5a452110a850d93916bfd759ccf62aa3cd8116fc615ab86f8b63825555b2d14fa9cfe40da759175afeac8de3845c77f9bf8c455d6915674ce6798bc031b62bf18a9cbbebac1f1fd6729ea87e0ab3b4cc72ba4d231d242336320184521af41207395fa0b5b84cd2e5674aa9e5c63ceb83e718b35)))))))
(br 123
(pk 7 33 0xed7e1d16bc4c09bc5b1f8431b917fc5fc525a0ae7272b636cc6e4ce4546c7a711917c2e6eb15c68334bdd702b11ff178f44d56ed5b3389c97daee5da63562229b3e6600f9e6594d36b93c6d3465ee8262ed4a45f0f4c89ddf114caccc5f8ebe29a5f29ffc6714a0a3ce2b9c6c65cc328ada5a6198b719ff525e2076c68f1eb7c69b5e19e41f)
(br 105
(pk 9 31 0xa81dc6350dc44266cd2eea2b768b829d62b48ca03074b36cbc752a69d64238673663ae131527046bc65310909f2e1abb518d560893abd5922ca8811b2d0ce6e8dd6537c6e090cefb7025be103b18d63303a8a757024cc39ac2ce6977e4b8f07b04c32f0b4ac6d7ebe6916b79c7541e41c6fae6576ad2d30a73629328dd7f19c0e56b704b4efc01705e66b0b1e4a84c9cc4dee355291ce28f6297d76550330755e3458bb6f35c246e33bc45fc36993586c42f9bbf3630a1b261f0092d96199c4ca36261583f44bb5cbe03936c6270cf864b826b84aa8e77eaf2ecde37fe5faa84703fdaab208a98bfb6e2fdbe10fbaf153345957a46fe185aab63979574c975e8be617f5fe6c656161138b33378df7d8f2ae945faa93af06d7e68bfd9717cb17c8f96e65597d8e2dab28b3334d17bfc9c274d2fb13f)
(br 116
(pk 0 0 0x0)
(br 182
(pk 9 30 0x632cbfb792e08ec4e1393679be53e2b25f9b409be4e0c63154d37bdd566c45277c637d67cb08aacea5b4275714ffd52388ba6ed4f2bd60e19df4bbad86a650bbb53f883cf379042fc70895098cfb8dfa63ea28387a3b62b6318ca71a9146745be994dee21955c5ed9b633745b9892f3407524a771a68a93c22be379c45506ac97c39c3d3c4c57f1d839d166f93db1d437c064c9f1e179c44582d72fa2c9e775bc9c267da5718bf1e274dff3fd06be4f6bb3c571b5a54155eb2f7db2ed9b6c6fe32d5b19b60e41b587aea5239068f267f8738d75b23cff2c28324ed767a697dcbabc6c12fabf732b27126cb6c6266291c5f71750ea1498fbae2a272f9a9be22b99f90298c2dc19fecfdf824bb1b2d1cea8755d8ecdf398b72787336de5ffd3033ea91cfc844d3b89e87a3a99cfe7f98c7369d5027f112f35bd5483d3679062ee6aab3cf4c87f69de84c716394cb5f4e7561f4d9d49c78be1141a2c1c6b3a9cdfed3cb3f)
(pk 9 33 0x185cd1b27f6187e4cceacfbdc4c6d5a6c51e76a148f7d372af181608965bae1937b7caaaf131dafd1ed7653b53e8249bff5eafee5c6aab03a2d86d3a59f8f51e090dbc9a6e4d3bcaff4f0077e1daab6f2afcb51e3d7ac8a79cf1133da7ee3c8b4ec67ff9ce299e96d382678446ad9ab68b638ece4795fe7f7e3faacd3916a8b463261fe3add60fda907a67227c7aac76350a34c3ac298b02c22ed55632750759c7f5646c125d9e5bf56c5aabae052f209363ce9828bd557ed735c1cc37fc59061ce351e5ac1fb796aac9c29f4ed32b4a3fc2dd72949ca71170db3394d3138ca46737428f43faacd9a77e089b8259f20dbc41a53b3fc77eef5907e97dc414dd44ef33311b37c5b8a572b4f4aab168c67f9aaa8fcf2bfefc37857d3ca28a627724634d49f41379d91bbdc64a737c8a073f83559ffdc40720c0eaf3929d9e11a51f9ff7e5fbfd14d6aa716e8f212058f73))))))))
(br 140
(br 112
(br 166
(pk 9 24 0x192a46443379fe6c350f067adac2c1245d20cb7e291b98cccc2ce4b99937b10a756ea89da4bf571de733706c2498732fa9f37446b9de0ebc54faaf545395992d35e3bca6466b138d4de3983f956b99388a7455e56e25496a8acc2c6a2947c1e2ac92d0e04c9ab0b514582544a378e67f533d64e39825ee372a1557bcf48de1fa667b5da649f2b159afa7983c275e43d45cc39f9ff9e608cb1af945922fb781f5e2f9f8a7348c1ba3964a09262f5e7edf84e3799798d5f49e690887833e489813a62f0a24fc95aeee8dafde28b4d3115bd364bec8acf427064dd8a9614a3730d5a1af588c6ae3bfc46b4b1b2355eb60dd8ae7a42a5e5fc3fa32f8fe682b2fe89e96ab98be853e937cefc730d9905cf1895c78a7d7e9d1b9c5252cbb0337b9ae5618127f2ae8f1fd14ddace3d158db9f43aee9925b)
(br 66
(pk 7 23 0x3f73f35f9692e53bba323d245c78e48b762fb11d9d31b86c7f1e0a6a48d79c9a86778790bca62a247bf9a7551e11af26d9c6a269fabcc0bd66eca4aa5a57df812b12ce31d32b7e4169a891c1c90d22730a721bf203997074b63f2025d329c86f159d4f9146cbe2d94e479f92b168cb81c9c59cd419223e99116d27c4e6290ca716bb7)
(pk 9 30 0xe389577d7e2d55458970f6ccdd8b4dea22a69158f0a5f4e814dd7e3f1b35025c73852ec8d69d3883a59aeb029ab03639c53fe029ae4b899cb58fdf40fbf17e3c1136a26ac73a69330b46a2448a9a6d415d91e93314d733025dbcd736f3d329ca6102ec8de5a6a699304ab6af45a689d9ec739dbb10ad7e2ad2c77740f67003d9d2e7f9f9ae5a79af86f226baaa74ddb49cbfca6d3263b28fb9435ddfadb9ab1cf251ad5b711cefb4d4fb99445ac08bf379cb3d5b4e9688a0e911bc1fc66269abb1ce7e4cb9a629dfb7cef0b67647a1989b4df5c6d62ad3639c5b3078b6fa133398139824ec8537c6d5a633be9c97e692dde0516c8cbed9a683cefb9c8f92814dccf6f3efbe00e5b6b27b3cbee34951e7314aaf98bf7e36a5df6b1a8e26ff18daff9bc9d6d8c04935fd9d31bc1df39be919b1889d105e3323cd30a1e27b3fe145b562ef11b98520e14a3ca934092bef81ff4be51366bdf938cebab87b8e9109e92abb702e98e6071e8accb98a97ef8d66e35ead114afc2691375e5137b3e778dc4dc65f38e59219dec5a4a20919dcecfeb)))
(br 119
(br 127
(pk 7 26 0x69274d6eddab296d26f1b843d30886cffae71ba5bef5c0bc9c21a75b26724ae4af13a4a73ef80e5a6b9b15910c699a8f6ab66d2724e9b0daec298f6535dff597ba94239bb19cde90d169100c22548d94ed9a3ea95972378b64ee0585b10ae2b2635ebb073b6615dc9c0fb8dc32e218d821aa4aa37aee629cd)
(pk 9 37 0xaf29ffeaa3958e111eb6d7981227313fca7ae3d3c919b0d51cb571a6bc1c15cdc7b667fcd188d96b89db363b3fa656463a71e7bef7651c4bb3d1b97e5da30db4cfc650734e69b3e35f23cbe29cf30125c43d9dbf47d52aec66662fe744095d86576cba394ddbdf56ce20eb929d3bc8a2d881702f77fb4e046a98de965d76d934ce2e48348645276aeb94ab77c551e8d5b275d3102da837a6970f57ef26b838dc15c6ef2ff4e9de11cc51f250c4db4ebc1eafcd232fc5f6b8a653dfa352b65db33025f95cabe923dc8e23faa08c249bd335c1c539aca2f8acb9d55889d2524b7e2ef5c6e070f66d9c982955d5b2b79423a442b3553c12f2e9a92567ba53a2c4f5313f9737b1c670897c46d73787a62654e8470397f5b88fbabd69cd2b35655d26cdc89e00eaa942fd5d36cdb2e5516dc9a65e558895933a2c73a4148ce71f2c2adf8c49c97232a4d82193dc65583914ac93d76077cd4a702ab36131bbdf52bed5ea92f4a947ae3fc4f5c440771ace3f94d562b89f660bbaf2b718cce4533747e39b4e37043c2d76d99564c36332ab76556f1cf5b8567fc6ee7739fec5c6be0275cbf2c75379e5965f71cd2d))
(br 117
(br 127
(pk 8 26 0x8aff774de656194cdfaafbaf5d62d9f49f8e7d8f47287a531a9ac9eaafb710cab561bb9c2b2bb660747caa6523caefa10c22d37fafe37a4293986dd4de479fc2bdce358bd1e75690d8866f08f552caa2cb9b96314e29cbf431598f1b378a4f411c5f34a517838e66f9ac4f2f3a85ffe239e6784cf51e6e616535ce056b0ced91adde15deee6558d9e8c5a4c7d33f89df2bbfde211deff41fc4355d514d5436758f3022dbba7dbb65adc37275927)
(pk 9 29 0x29df96b0ffd2262d8c218f57faf696789d73b66578387f5f0457e5fcbf11ac9a42f8e2aba8eb24b1f2ff91d738eabf4625cd2b9db81cc70a759bf7c935be231ef94c91d6738a2d85a76fc53ac89cc6acaf311b2f94ed25fc7d2248839a931557cff2f0999d739fef75cefb76cc2baa9333dc4e679329b3669ab9c1cf70f57e9a77931bbf9543d1163cb154decb843f31b31e4449bfcd6bd13b8c5f5fe69a6333cd48ecf57b03179fe7f7b9b8298d6bcca2bffabcd4ef37cfca755955b484315d67149944ead8acfe733c8dd9e3d6cc57e9b3e5a79346cd3c1d1f67851577e1ed646e073a84361a593c5eff7bfd11faf2f95e6ed33986cced26b1ebdc15b36f2b20d9babffd15899b5b9c5f6e0b16915525e99be4bb38fe2acb5f9bfa4a4a29351f20437867d625f8ef559570675361b9a0f675f49d25365fddf6e0a9637265673c6c69172e1d69655d2fd5fd739f766d26f99e6c6afb1963e3f881339ebc10ea95ff6e1b3f70ce29e0acd89ce66f1b93de6cf118f))
(br 113
(pk 8 24 0x443afd0896cfb590f7fe994126fa2df8fa1e6f96a4e61aecfb6756c61d67dcfb56054b9866c115ae7a67af044a4af071bed72d8efc2c52d349ce6995c2da3139a6bfb92436fdf8a7e4ab388aea3afd7b9df8e17e6e733af05bbf138d9d757989bf3a5655e5ff5da4c557ab0f477aadaea7c8cb54729af06fb7943d9dbf691ce984eea6c6ed67149f6d77537c221205bbfd70702b13b5c330f6937d56073d1d424293067578a4226f98e14bf361e7f025b2e69b5d1f7baac0e4e58146759c52271b7bb78338a4ab661b5646b564c4df69c3f0c140e6ff3)
(br 187
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 111
(br 143
(pk 7 21 0x1fe6b7d09bcba6bbe830ebfa5fe9f0759ac22fb71378abe9c5672abc971fc5a906528c3c271f678ff41ab215e44dffa30e4a3acca495c4710e734e29b367b811023fbfc3ad5b47fdc9769d5ea7d3c0f159bf8d61ed2115e9486603efe8588eae4d699810cca6ab62d998a9e14c7cd3c334b0c4320fe98ac3759629f293173)
(pk 9 26 0x2bcb513d7903ef8ceb9c5b0cd646b6064e3f8e589179fdd277d0665cac867af2d4758225df35b94833ae9c7988832f57d99c70c45cbd304586d8ce04663732b4ce28a1a8431d74e1d6ac91879be1d91fd59bf9491d996798b81e8cce4b1984ec46d6b635a28c467fc63d29d9329ac3fb913a2c56cf2d11b898adf1c8fe0ce1ee2d3981d5c8a6fe18483222d38ae19e5ab247ebcd70f5fda4d3e99be9e168733af2bcf471c332914b50b76335c9c2dd3921a785a64d64873be53eac902503724eaf5948d606a7a9632eeaab190d7bad291169c6ece393fe94a271594f62879949113ae75674ce4fa6ece74aacd2d309d0b0bae7d98b50cfdc2df33e8f48ca419690f396b02381c7c1e889aca79ede08f4cf5aaf5cccc127d272b74f839c971a43ce5ad867d6ba4556722f8e0ae564ea350f3d29ca6adaace5a465aef307385db37f888d6df16a3e4c32e1b3f3751fc6a11158cebbdc7feb93cbd5b2e71eb0df5ae76ef592e91cf35dacd9a6a59af4c33568f811ad8d57f3589b1d56e47bcd231fda66a45e6b679375cd7ab272acff081ab114bf5cfb9b5e63bfc9ed9bed57459cb3c324e54bee907))
(pk 8 38 0x2f43a3d629f290c571594e8b29bdf5436969b0c5239babd6fad036728b665b3295bc321e39ab22dc2cac8b43d2b6bcd023818bdbaf8bb32725ad2d355c7195591b2727a296969930ad571dbb3cb57ab385b352afeb358382a0f32c7298aec5691cea11719c989ccbe9ac2da703a5cac97f5645b653a852077ad9fc66ba5c7a263295ccf627215c1ee65ffeb4c679c65be68fa75a64bcd090fe14b14aa6b4e07af177d9518ca6f830a954f32d0926838acd7a79bc6f6066b794975f3cc3db1beff8540064faa530eb78a2f4eb27518aa57a112aece3ae72bca35c7db31525e9a17959ce3c3337be2759698251f086ce507b669a6f1eb1dc607f7))))))))
(br 165
(br 161
(pk 9 34 0xd88a58a403798c8bdf4fa321f045be55f0d8a07cb4110a4592c78ee5de60f823738176ccf9b0ffee69c660c965a7bbc822796f916c71b46543999aa134116a945b1b53332bebdca6f307f3c41029ab3e545aaa36bd72e2f3cbcd458f5903e76a2d0471df428d9e546ac052f00c1f3c99521beae72a54aaa536cc1c9e11937bec2d9e4f59c1525326399866c372eb3a5b08893cf5da99ca8e08a9070db0b7aad109af43ada75537f986fdcc20304b37d1827a0767ae700cbb79aa990db7d7f0cbcf6651736283e4bfa79bc845111ab40c3ac0e4b9bd7f7bae70f4df6ccc9ef4ccf2650ba454a94e62f37cea260183e4ba691c784c2fef26d43ded59f7bece5258e89c49b632fe8cf7b9c5668061b2356d162d99fbd0dd432ec619b389772c6bf8471535c12e70b6ad9b529bdc3ac353f904ce2f3c9bc22fe1161bde68cb4556018bd876c5328c114f6c03929cc533cb7c1ebdd86d296f3f43e873b6ce2f28ae4601933edfc3e28a5932dbf)
(br 119
(br 105
(pk 7 28 0xf4733102ed535567aa52fb81827645e617865f96e05baefa9bb5bf699fc823317c974d45845b60e1fcb41ff0c24acb4cbf2c36975408c1620dde04a467556660b6fdec4e169ec52d2e61593d296f0acc1d30a138f)
(pk 9 27 0x42c244c5a1693ce8885a9e168497eea27046ed65e52faa8430f66709c5b04bf9a67cece04e66299904b9812c4bfdb01d94e04293a9a1f370ce3226090b60a69ba1992eb3839cf72500e814febe8b13a6b4cdcf7f1da4c21236e2049484f1e1dbcc6c7335fbc8132c69812f6d90264a495e5e52597948e08183b292d89250ea128589c120af87b5fe13cbccd566c8570cc5e82793385f41d3f32fc5f8244942cd32e7aaab6ec5503e13a7da892d57994a4ea47079247cf8a46e29d9da73120420669fcd282d36db4eacaac07272f851eed2cfaf9157e5293178ce553b08a2c12086652513c7e19a63713e089da46c53320e714b797e19ca52b2cb2d7c673cbd30eee71daafa5c3b36274ecf2d338bcccfbdf3894e2dc0eface9d559b2617b4888318449c946978aaebac9727b665f798d9db4f086c6fb3a3c5e8b3520916d7ad6e2fe4717fcadb6728433749e7917e58ed884eb1364e1b322a4774daf9869745824754f52861e7c6e8b79556bfd26f4ea164e9393aab2fd7c12929bd4e3ade84fd26e992af2e083b1b18de42070d8465b1bdf0525d05a66ecd3d))
(br 112
(br 231
(pk 8 20 0x14e0ca6146bd31acec6453ac812623b7b168d66c36df0f135b309bf31c078517a98a7a69d314d1b46790c4df7d24ba4bf3b7754c032fcd92e3c6f9903932fcd2f66e5fd5125aa2d94e63b4c37bf794bfdb2aaf98a9986372f95067ac8cb98247bf2d099b0dcd0d669df9b2eb2632eab8451e076ff9b3cbac54a704e6c32a61ad4d7ba4d47cb02137783513139bab86a65c09f1f4838533576e0d5a5a636a6605ef9bc7a08d5c9e6ecd32a13d9cdff5854c669e7c1)
(br 217
(pk 8 29 0x34ca75652516b14c5eea520939cd34245e36a451eb264582f2a95858befd2c46de1ec9c1cd2768f1ecdc366f47a79f5052c82077952cd57b8e044d98a69beadbca2f4781cc9cbafc452b3ddf3379872d8a1bd31ac9bebca2fc9a31ec5df9878c63c6d4464d67228c6e04979a7749ca39cca98d313c114fcc767953ce661da4a53976375fde56291b495231117d4b2fe3cdebe37ce23d62a3cc46e1c54c2236f593189ec5ccf4c4e5644c7a8f23d7664de46066c65d50d43563e929c5adb1927a3c3ec18b192709e68bc29e65d6a6fad34d3ec593c1b5aa2d8cf98759b0dc1268380f2c329a8b6f1f5de6f45cf)
(br 177
(pk 7 24 0x55c25a4a752f745b3ba6c9e2f295cc3d82db295bc440a5f198f34a2c9e36a613fd60e564a6ef698e69631f31547d50c68a1e5558b4797fba24718c7f29975e93c9a41cef6f955e7863cc6c3e070cc486ef10376e07e3d0453d64de83133f1)
(br 224
(pk 9 27 0x24755cf314c2dd4e6fa92019595f55d7a564d86f1ca921e905b8f04536956cdf31318225e15d9b020700af97d1b399db9be55ee82d9a6b4c587f1be5654c375b59c237cc5b037e3e74c1bb1e89cde46018466a3c4e2cd37e454f7133216d9cb39d864298812afb4aa87c530c7a58e1327052ac78604671607f4cce7323e60dd6799886c73326fd3038e71ec71dbea09051854bed2144193c58738b1d8db662045e261962fac70da311f16140e4b0dccb48b7a73be1ea937e6a0a32557f692fa68ed7392e0afde6359b0f7df3e86dbe410a4c69898d74fbcd7e2dda5f95ceadb7613ae72f8996c5ded8651e6d851fea1927d8ea862d9b56d988bb7cd5cbac16ce1d82afeb2191ec139d591efe8f7b679931eea8b57d5541d39c82c4bf3b2f9b8beac8df41c5840df8d98aa89c26f34a41177e6e24794c6b825f63988409b13aaa30cab25f34fcc19112a363b3cc9897f6e1ce71024a30da4a7325ca935296320e723d38beb)
(pk 8 23 0x31c8b5316d5903bca278446c361e7c80f0adb3525393316d570d4a7ac87f825646504d480c9c089bad8b9efd594b19aa6d97b591e82ab6822f4d2b77e07bf21b530c87d572fe2c487160e2de98faa676e071de90d05b55537c15573980fa62dab3a4bbeaa0f8b6ab91534a77589e1e4e17e8b55714efe1346ad91603399be071a72e684e22279be6c978a27f985b3b478371704d329ab6b3844a95f0979663af875b6d7e114d1b1bef241f32a1b299afd5a5)))))
(pk 9 38 0x3eac9e075242b8e4b224a9991db38b2acd49a4e67b5854e80e412d04e6e269ae05b67309359c095328f4dea5479a663a58ca89cd26b72a63e99be263184823b19eb6990425e3da85504bc8b08cd04f35da95711070a9a53744cd6be2992d594580655e29a0793c794a2d13b784e8f03f4a08bcbd2a07ab0a09849b460503efe5f6181669d4df358ec9697633814dc6c3eaa3b02ecceac97704bef58cefa2a096066e6f8d89c5dcd136d81e1f7b1ef0cccc219ad85a951a59bc7a651da3def7e03d18b88c3bc6d9ca6b5592e6fa32949db33c4df0f11b103f482a43ddac18518c99e5b3827e5fa31967ba7b3cf72a69cecf6f22ac260701e7f5320eacca3810f7dbc79bd1839c7d5f10c2f51936b09cb40f08f6a4f2af3cadbb4fb32966850baa8d8ed7ee232f3))))
(br 160
(br 143
(br 173
(pk 9 24 0xf125ca22b8f68cf10af7078bcff2cd3c463dd1050999959ceffb323bec972609878dbfc26078a4d5a9040eb316dcde07848ecdd6b39be39bbf09758b6d9aa9854cc128d959f1ee93cb3fd9cd21b241b00c1e2ffe45b3748c90eeb13f5c59dd548361b6a54e4b945522f7b83c7b322a4461464d484a774dd3f2431ddf5c594ea48818c672e90cd7083518d5233825237f92e48e1baf68b4f05b35081b53f623123f8c860ace7289330253eef56d18ce2094539fbd646fb2ac8cb959ee8549ae1279fd4cac828c6e5df64b8145ef6ff230d96c36a90886abe13c5ef6ffa2458972a440d5b52c6b3d65ee31aeb04931a1850f3fcf700c1306a662f14e1efaada686c97e48325cacd27d62a42b886f58d55b45b17840c24c959e28b7b2b5655577c57510ae646a5ba00d7c2d88947dd865100dee4c353f276e32efb24bbc4a7324f90f3c64322c22ff2f8a7ace10d76645bfc1ed3914df1fc637322dde91ab8a245f74daae460866a48c062f07ab687c1f9ba4f19c6a4d8670f8667f84bdbdcde23579f61e14abd530dfeaf7b8be888fe9476655c9ebe7d25cfcbba2d958148c093ec3eae2d931f67e15e899d3)
(pk 9 35 0x2b6ab8da9e78586377d30deeb20a4b91844dcc9f90cc37f4409e5b39c58af5824526ebfc2f0dffbd86c1ef760d75bd652d5cf7a4e107e1fc1a5c4bbdbea75cbab6c902acea99abd02a7aadb30f67fb88dc29ac7a6f3664cbb29444ca4636cfaf83ad7ad9bec9e2f0ae5f7ba255ab3e60a7c3591eca7c98248d8689876ca35b30f98f67e4bd51b50f59ee169cd6d99b2fa69c9e6ec120e735be85554ebedcc0c187b57329b1a33dd8ab396e017157aab07fe237adecaf2fd126f9cb2b0dd2352d6c54a9d56ef0995bab218eebda8b3957392e0afae6054d1f879561f07bd98bcedc9eac8c67ca4316eae325b327ab2919600f0cababcd62b6d92ebd17e58fea8e66c6daf8ffe891c37d7887cd99eff90acfe4b6d9fd9b67b15f9856674c1f93197ac6335be85e761fd5d3a4d7b186b26dcb85bfb79af49ed33e5b351486733bc6aab558b))
(br 101
(br 213
(pk 7 20 0x17d853416e0a3191354cfc374f0cb082766797d1d87f7afb50577f963cb0d79da87f1a9f879443e13d52bd04832cf2f30dcc91e986c1e41f715afe7f8cfac572318c9e96ed554a9798ee2c4df31b2643782d32356c9e8b551dd64820fab)
(pk 9 28 0x7e4b335e4ba25119d3558ab84141f3886e89e45a4f272bc77fe6995c32c507cca2b9b3979e678c8dfcc27fa1fc52f2a58c56fb718258a3c9b7f9523b4b55c11674515c375338bfc9632b20f8d5e1f96c712d3672d8aab0f2a82bbfde610c5a6a6dd162959469983e1b83d8aff5670a5af87aa3a70cb7c0a17f8e086f4c5f2da2dfeaf469a09ccb08ec2bab316b2793fe59b3a26cf8c2d61683055f1b9199e25a99581f1925cd84fb7340a2a9d95c32ff2ff9b8c0615c0b852c6e0f91d791616959f2f5a58a5563d0f0bbff611916afec54b30bc91a435583e0888f21ea5686ab8758aeaf1c6b9fed4a54d13fd19067e790dd8a4654aaf59272bf238f1534b9e24bc8a589759aa1398cf91e7591bcf1046c5a5653d59dd16d6c15c11b296889d55dd55d9ebe34e7a3e8c9e823e2bbe67cb25cf5dd61e9fc31d6fba7dd5cad96b6cacc8cd0b70f99f21d242048c122b7ad5ee35599f541f0b57df7b5))
(br 185
(pk 9 30 0x472eb1d9dd22847cc560c8ad767e730c8ee582bd9d2e7897bf80fdfebc0f807442f6cd3c32d99949ef3d72bc35db799f23183e2676eb9c7e01af5f6f60d30fbbc5a548fe5367c77b02f58d709e6672299f0619730c9f93cf607e889f5e5d676ed4352b363dcd8548a7447a7336abd74b64d5f081610c8a2bab6717fb0c364fd330dac6e4b517b0ac1df0cf2255eac357307b4584a955dce0f68de82b6c9694ebcff0f465fe48e1d78067e1dd36673c7bd7fd8a2774f4f6451b8c9c21bb992ead7a3269256c3489f25356ceeb234e885f2c65ff37dc61100d1803e6dddd302c2290c29cda98a6a955e886dcc5a0d54cd6d99b7a7847b6fb14af2bcfcac1b26da6d9aae198bc9e1309344127a08b4e2c2e1e9dd3caa60f9b073914a675e2b8ff1ff8db3486916bb4cf65e6c610c2269ecc5ef5839c5b8b4d915ce6ff41d28379f1b8454a1e83ebb04766006bb2f258cfe8991b3514195290dfe6e8455e64a715ab23f0866a517f603e6dfe2f62a3271a90c6548ac2182b2683a7ccaada512d37ce66a58a099fd45ff84d85c6a5ecc26e3525e4696ab5f)
(br 87
(pk 9 28 0x1523cbb51e497369d0b546085de734d6ab27805a9d34f2f3db0b60df81607baadd6465cacbe4d6bacae679ce56dde32b9ca5d98bac298c711bfac539b0c5c316ab0fe7985891c26d3a375ebb523514b3cf660ff1904824651eeb14a5eb3586544d86c3e792706feb4b0d8b72b799fcf30af44f2d91a1b239a972ef11fd21ab60f9b34a14f6a13996b8debc0fa74272b0f026575e657f8f6ecbe8b453cb0a5e53ab38c8f3ee7f9b2ef83f095eff59d4a1169b0c3665852cafd7a21b017ba7b1b27820dcf6791c43d86c2a523132703ef4a20f528cb95a584ea90f656d361a5d79a62bd720ecedd8c57791a8b5cafbbe1f11bed590acceb9ca93ee8a4319529e2ee8b53a964b952914866a57a36e0fb5c4413d1289585664d86f840c8774dbb3babd48637042b1f990d2c1f376a73f84ed30ba2cf207d73a2cf2f6963713055e93cc61524e3613879a60f07d226eebc6ea9caf5309cc7b30adb36118c2e53ae72a5671b0ad3c225341ad861e99b6d94fcc0eb3676ab35)
(pk 8 21 0x3db9938829e5a29615f997cc67125927adb50af92c3159ab9c49ad94d5b7080fe7bbc5f67c8609e797eac0d95cd4b51461b8bce4914ab92e632b1ac126becbc55b48af5f6a0965726d722cd0ac4cdd5636350291a5934bc4b9a5771d11c584f296452b345eb1edd218d6083431bd650548e3f61a431ede6bf2056b8fd21b0ebcac99137d7dac185b2ac1497486a55f0f3ec2b85726fe43327953441f053ec3c791b9586f855e3ba3cc1a4353aae058b59c6441cef9be77e1299a793be1ede0fd7048271d12f8c8fc1e0f904297890c24a9f61078b71b67cef4e85f14d715a2d8a370b61e8c32a53c8d83c4327)))))
(br 101
(pk 6 25 0x36da5a6bac0ebf5582457564ea0b04820a5f8d89d45e66670df1985765a309b7640f3f0db2906ef814a47f37c1f6285cf25f)
(br 105
(br 185
(pk 8 27 0xbf8d9ae399ee887ea24efd572bf4c229b19d819ad1f138ffa426d737cf6be06c9d157bd62dc5e7b37ca4656be1b14362bdbef6d36935aaffe1eebf094424d70fc295ed12a5fe756db5cd7af21609bf613dcb17d8ad201b0a5b637f888d201af556bf8ac5a833b996e29228811cccbbbf1765ef6d8c8fa8b280926d7c194fefc5654abcbe4b8bceadb961b0aee622048dd2bafe6b3a89e2803044daf7fc049f58245e6f9fef78661a58f1ec08d67ba4b8065f1b329ac57733ac7b4db6d75247a25c12113bdbec37da3ea516950bf8f1b7b0f86c23c617)
(br 143
(pk 8 24 0x96c20961d64e2370476535bfdf61593079548607a298bf66e844575581c23b4a3e143fab801dfbedeb15d303dbe05b9c4b5fd5b08e35558547d2e006576cfb08825564b9ba4e2af6338bedcdf32b0881359b11f36d34b192ea5178ac222755c1688fa0a4e735330290269978ae5383c73965483d65b8aff5f7dd398d4fa2d939de6f950a98c36fbab0a89d34acd34bf114d5769afef134eb20fd25646efd6734b2b2a91797f2a564fc2a4efb37c408b3abbf0ae36d8e8bd87b138240e7247a548496da9556d20b77b52996df4c143f0f2fe3e2bf4223d824b0dbea21f)
(br 171
(pk 8 28 0x1eb0b4985741deaec4cdf358f66c7a13091d41c37ab1addec248eb9f23e7768b8129fae084fa61525a1e3d9ba8fa944ed73a88e09c156efe1706e5d85ccdbed8c99d42043cecb03176093864e8cde43dc1516c6d31ac9b3ec3099e95909081c2c2cdf7fa28acd115c1e5ab630ba3e791e9ac333ab0dfec25228b9cb1bb0812f63e4cc3ce509dfc9b59358239535b28948b42e5196750987944dce2ff6504c12f6966561617fa0474d4b26ff138dd56b9cdf089cce27b2e70f3f0a67b261f)
(pk 9 26 0xfd94ee896225611c5d7074975f2e559aab2209b5337cf40f08e2f1bd325850aeb27a8f8bc238d46c96cad27337d56752901e15449c963d735c261e3f328d81f07e80a61949e4f53a0fa45cbb0b0f594a82387a6bc1208ff09bb8e6e130ac4b0a111b8bcdf0ac3e6b5cacc107c5dff29ab0355b48a86f93367a1bf2f7f0fd44b42f1ae9b0421b817dbb1452c2c1f7aeef89c1ef67affc82d769139e21e416ba89b18c43bf77cadfe30277952742bac8dbb20aca42b7b55c6d44360fd2349b4b8ac852709bc856272d09f6a222d4710a1f0a844dd0dd17dd582d82417b329e41f0a8d89cdd47cf5e93cbb241ff1ec98ac77ddf1c7ba52a3f44aca75dd2935090ea5aa52ed8ac33ca92963d7b185726178af2c12133709e13c8eafb047e1d4ce6b94d109c565a17be87e6b4aad1f07))))
(pk 9 27 0x5642afe2bf8debde609d33fcdb1457e9e1088c37fa4379e3cf0bff5c45148474517bdf15c4f36f608692fb8dc10f3e4951e7a3f2160c9ff1394ca907f5cd37b216538a576021eda049273e7d06266f5c8593c92c78fdf6672bdf6f3528d80f25abd147cff0aeffcf9c48a6a5567b0384335b152519c6e130fe94a9c279c7d7cc27b6b9a706368f3dcd75f1b86de63f08975af94e38b24b2e4df7451f55ecc2fb5f0abc6ca9e66ede23fa94408258a42cd62fdfecfa986debcea0962a74d6db929edf61d6fcf6a5291d8aab16e9dac853c2a2be6b9ee0c559e761706729c85a3947f447a8335bcdf62a8f99064fcf6290dfbeb387f5efb2729ee092f8ce3fb5aacd915c616287deb0e7376d38edd159f7f84799dee9d4728ae7ef5825aecfbedc4710259f0faaeed5568b3b274076b364dd9ed564c2edf2fdae1dd784c57a57ba3f2c4f06e7a6512bd67fbde885c51af9619f33c5b6a528f99c7660f4fd9f69ce25d82544678f8339fc6dfe8f9761769ce229c52bfec1d97bfee2bbec6e6544bb3887cff4b2bc6172abc4c7652397d4f90b1bb4ebb148f9f06dfebb191ec7299f753d6cff999a52e228673d204f7c7b2c0e09a2fb35a758a1765))))))))),
(br 166
(br 114
(br 125
(br 143
(br 127
(pk 8 26 0xabf7d73ea79ef738dab587ff35dd4222f3e879ee2f723f3df3e3939e72e61ccea280334733b1f4bd739adee319a900c85bca11551db5d9e7fcd370f59dff7f29a65224ec8a751783d5b8168dd5805fcbeaae032ae799f721fecb9c93701f564b8d9ca1627e1cabfb8859cb65c1f123e512761d92ecf3766fbc892b6a715b98d09ce7d088db5c3af40cab4921645691c7318e2ce4bedcdc7fe7b4d12a73b65c31ab74df7179fe77e7c05b92a1cc049bef672b5bbf96baf4dd3a8bc9e27968d6eef2786ea7fa27a299f7b89ed367fed6c7dab62007dc27c6816b77bc6300dc9ee73ea07c49566c56ea951a0bdcaac3634763fa231c3b89275ff854bb67cdc37721b9cab4896b1986bff56e449acc6a2359fe1)
(br 112
(pk 8 25 0x14c71df12b3988295b9c97bca453b5b3ead028fedb4667b6bfe150d5568187591806fb735263cd2162ec666e374bc2905ed23e39b8afd5784fff2249e545ea7d44c60d0aafb907f8e97c8592ecf91277976e63598ce45eadf33633f4d890579ace53bceadb0ead39b0b1b98f54ccc5e553186e8599f721bb59fecffd6d8fc73638ab0b56df4d9d91221616bffe9c9760a478e2a36af0f)
(br 119
(pk 3 2 0x1a7f71a5f)
(br 152
(pk 7 22 0x11d23b574a75117c48ecd1a95bff8f1ff0100dee4756cf228d41d1b9d59f2b71a2f3956d8e1ffeead3aa79c9b47e00885a62142c56e6e679f957ee55e7cf714e6d72353a33d4eadaae36e452f9b3238ae36266a7d5b55b2faaca601b48ed70ae85a63f4f35c366fd0c7fa3f1a7669b5c293a297acead33eb92b71f91bcd555a3bf5)
(pk 9 32 0x8ea7452ad0d09d3bc9b75bd6ab9e1a73724adffd12c726fbd9f23a6e5d6f7aedee23a9ed716a68aab4eac3aa9761ad363bddef302652f9acc4e4dba706a29a66e9eeb3b938ffa7d284fa2c8a6508e0d2f61c0e0d9a14de95b85bbffde0b715cbcdcf393def03af6ac3bd7cae794b3af28060adffe9469c6dcf1bae6b8adfc59dc93d2213ef7af54cd12c38aeff6b8355bb40cd4836ac9b3a01affe20d05771cf052ab49ce357f28b6ec3a9c549ebd33de25f56cdd6a5cbb40c34030073ffe29d1712d72afde6fe86514e29eac9ff53469f823aa778a2453874f7968aff827aacaea7038a58715b8b68bbd3fdba0d1b6ecda8e3a470c75393ffc3698c6611c4fb9ca569d7a0115dc86ca913ef0aa17f4538c6220afd370a7365c63fa207fdea450dafbef53ed49fe8e850a71a7ef3cf2efdf1ef9767e2161ac394d12457b94e29e6fd0ddee369de29eada6ff6eb5c892a1f9b59d1d05397943c08e159a4d891b3c5b52ac0f2b2c642de52f87edd67c63fa7d32a68a97dadc68442b1d55394606c483d8ebf8a8b4c76e98ed6f281e9e63af9f6b41b5661cd99414e5551d3b)))))
(br 164
(pk 9 34 0x34010d1ae1f56c398f5b2ac7598997b9876c63805222d3599315fd875efd89d56da6676dc7be3b3e61d356d57fca3a0d2908e0bf08c8fd91c8e89eaf2fd35866a20132ff7bacec211d1d315fd5b14bf90d0192e13ccd5069872f110674f8c1a91a53488064bbed562f08a7a8a763e17bea12457c0d179144f2b989fff51f3227ec655d69c5b617e106fba99a3a5f14e785e8f97c342a6863fd78b4c3c777f6686817bec63f97646cf830ff514c9c5677ba93fe19198f7a664bb3eff5cf8adb70337bfdad3ca9b1d269e2019e4dd59d73fda3edb756c9767afe5726ed8647588af785011c3ccb2aa88e8da23dfe948bfbedc6ab25d9eaaa20a3708e037ba136c6444f13f13a29569ac8dfe8e87b6dd9f56cf10ad75525d9e42a38748022d47445c35e328376e9cd1d052f31da7e8f97934e81836999562c972beb67db527d97bf4225db5b9babad4900abd73afe79324f9178798e9e7bd7c61c703fecfc07fd8297cf334db0785f8e78e925dc0bcad030eb5332faaff891149790e62d6ea4a99afe018449757f762fbedff56762b7eca68e8bdae7930a798445455b25d8767989098ebedb551da3eabf3)
(br 94
(br 213
(pk 9 27 0x7ff79d5545585a3af331d3aff1fc8c61f1c89723b1fdfe05e16dbaabcc5487370dcae79913fe3f38aade7423fef5e7551b15d3410ec529d79dc66b0e26e1ec3aa8a845670dffb3e1f8dcb3bfc3d9f35e10fcd6cff98fbfa825717ac70940b79c1aa772437f3181a48ef4e8f81de121db6e115ec8da6e87a0fbf487937151b7a9d59f15ebc79983f49a7efb9fe7df89a921da6f70f71bfd8e113725c6c553a375f4ec3b374bb02d8e111b0d1b59f7fa3e4becb91f790eece178ef08dd1df9abc1a25c87d2842d425189f50e47c69ebd3f75eaf7855a7f38777581644a5c8915d32ce47ff066863978a556a57bb3e4f691aad92e0d7b93f4c42e4d32bb8c831f61db2941e7bd378c6d1f7ab48a8ff9dce53ecec6ea16375ac7f86fc94e9d8da059bb043d386b6d6735a3e4eb5d86d53dfe368029d616aecff367f9d9812cf09eeff4e8a9bb56d859ee373e3dd3da5d4302337024f21643a75ea724dcf9141e756161ce7bc0f0aff6e6e9d0de0aac9d360bcddc8a9f6e34d8e3e38ba93b9f3d7dfe99)
(br 185
(pk 8 24 0xfc5da95a4578c84977021fcec57fca7fccff3f3935e10fd94f7e7c3f109ba318688ecda8214fa7dcea2757611dc66b15c2bffa3e75278458a725f1d9a7859f1fed8f7d0a958af367f3cf580b6367314763732bdebc83ea15c63e1cec97698d86f846eacf44375389e7ef74121cdbd27bb0b6a2eca9ee5db93dc5ac4acedb29cddab6e3cf99f1d8ab92b3b49c69d5aba94ae347c5735bd6d3965c5b28100b9276efb5d6db49d68929d67696dd599)
(br 199
(pk 8 25 0x543ffd45c64f559acf2af2103c8534fccf20a3b3427c8a16e3bde6e0af57b667b90a756e3a3579d56f79b5165c9459147ec7d20af450e69c15cecfcdacfb0b1e5d4dbf50ae15eac8767ca71ef2f2ad24e9b3ded22a76db36a4eb93ab0b3215d059ee4857713921cd6cf84fb1c8af5f30549feaab511bbcece5106af3f888d2e7f3cdf21b86a25a4b31b148ed3af7f1cf36b0ef3e189fc9e2a1a0f148dc87de16d799f1fc762a64179b90884abcdce1)
(br 123
(pk 5 17 0xbd4f212fb3e6535e3a88da3ea5151d9e4eaf569d49)
(br 192
(pk 9 31 0x7d0f4d0ae3c90fb8e2ca3a905aacca2b92ec5495ddd3a9cf7d17fe79d8122df4ed4429feed823f3a145109183cfa3301e9a7ecf7be73ef2d2681e5afe5e57dace4f6bb49c97cfad2793b0bf3c47b6ff517b9b8373faf1127629f5b868bb35a748df51617b96dbaf643c2d21af1cd2b3e17a94059d8fdff47086d1b8ed7ad20f67d34a72347d5ea287052a716c40bceff3959c1ef7f53e8d3f4c08db34d2f2079e7d3fb8bba22f069811b14beb4f6cfa7beddd615db6fb9e04fedd59a4a536e472f3bfd44db37b38fba485d4793b0eda7de4df583e564756dadc976bb3c6c7e2b66efb4f03f817f264a6a3ea50cc37d2ab328f3e13b2773ea2ff027eac8a1ba790e8b1ba764bb49c8e47687de44b23abc855b1b41328aecfa95447e7dfb47dfea73e83d4a6567c27c5955b6a38bedd47220ce9c9b7d79c331bfb81bf5ae3bdb36ce05cfa99)
(pk 8 24 0x374be7f950ae2a44b962876dd494c8cae3370d8dcf20f32bdc8557fad727957211d8a9c8374f151d9cba93219754509e6476c3673ebec7637438373c50eeecc90abc7e3bdb41ea27cb3e4b994576b8dde99fff7ba090abc6115ef4c985c9db4c94590ea711a2cc9776c8e2bbdde547de7279140325c21fa7b99193851f3678e1c1a83ae21d84a88729c551f1bace36d7e90fce7d415f561058374389fa656f482fd3d7db))))))
(br 73
(br 192
(br 123
(pk 5 16 0x112d34d6baa8ec6da4ca6b21d562c866d38fcdb79)
(br 127
(pk 8 29 0x9ea553ec53dff6f5af40e56b72123e222f3ec9ed2a739395250f34b58ff1add1f469ef45370dd10df3eaf1f68fe99a3bd2e1988443ef723fcadcd6198dd2c6db5adfdea5079125b84faf789e7bfece97b56392c97aef1dfb69a027d93c849735b4e77d9c5d6343bfc74a2c8769a2549269b8b442e437f3ba87dfbc9e8b67d5b1a89686424babc5a2f29ce6a8597d869c45ac5315de69ff95b9ac33f51f755fe01a6be9129759d564f3b)
(pk 9 31 0x1ef0ec3bd229dfe3f25d8a5f7dbe13927a117c34dcc3b192c6d6f34037ef0a24e4e22d1f25e9d371b118be68fd1f0f10877341e72d314e8e941daac5ffe69370893c973eafaa9c91a3ec57acae1786ff6ce15c0f178b4dc7e9d3947de49a5f18df64b8daa8cb9dff8a4c93927b4bd6666a7daec538ace59d0ba8847e5f52b15aebd1b3fced943eff966f5994651de91a1bd7389c8ae1fbca3e53ebe210ce6b148cdacf9847e2967c574d078eba18b51f25c3f3baf08469125cb92e79039453b975290ef10394b338ace4b8cd3a3c7e8a4a6d0d4a3f3aa74025e0d375cebd06cd3947d9f2f8aed308b14fa6d55db3489e7e8f9394dd90b57a6b3e7159ca713d34dc5732aadb63ba20669af797c7e87d434bfd1966db789953ba70490088d7c76cfbdf34eea7153e725145959c1a4496db8f334fbd6e9d1a04d36a41a84e5cd806a5179a63e52affd14f5610fd7269cda024c4b5cb4d38a6dfac1)))
(pk 8 24 0x870a88ae19e9558bcca69d876cea213ab8db62bbd4e67eb391d6b2773e6d9b9c8ebe6212a340c2256e2bacef317d1bd29f79e28bf6d5b47c54e2117a9897d3a3672891646d62acef79ce08e3c25f55b6cb4fb1ce9449d82b846f5e2b71f63512524a9bb29f4e2d508efad81a6e0ef247bffc3f9bb3f84ff3fddea26c37725799f2a53bc4e55b449bb9d3fd940d1d9dffea567c33068dc5512c3ef6c6651b6b0a8ed12d338994e55b29fa933f67037de7e7fed86db9b36dc68ec85b7fe650cc5741d234ffd121980642cdd9c995eb59c05bafa99))
(pk 9 35 0x34dd52af649ca7fe9cadc8a92bec859bb15ce27f9b8b2f58c7539a7d2f58da745a0ceace22c9cc10dd06ce2a69c477ff09d9ff8a2f8dce236c747df683e60dffc373cdb1bba9e66e9c59eb3b8c6c8590469197dcc65b72f4b5ae1afb679a6090b38948e6571aac6fef3dedb474551f0df4e56e46d738b8d9e1b9f0771d6b19e1bdb1998d822bee1ccecda108be8ffcfcbdaf148efb7391f8dcbd8e95bb8c379f1fee32b71fe17315cca757b91a0d13dd9ff538deb2afde36e06fbe9278c5ccffcf9d49d3de7577eb7393de763df8a3bfb1de7e38fde7de2bdc033739377c62753ececda27bded3449cc53f89b004ab62adbc512bbe00cec871b8cc78fd9de7bd890e590ff01fbecf9b54e9ef822ad0ce5b653ab68a79c1162d6e3b3c4dd9c2d688dce4559f29db6b3a0a167b8ab4a922c90e538edbb0d654db9d1d98ff639d9ce4858ffd467c66e30effcff78fbe7be74ff7bcd9fe36a6fb186d89ef71d28719bff9fe119f55b8def8a9c8ffde539699)))))
(br 120
(br 127
(br 164
(pk 8 29 0x1f400b4c1e34fbef3b22e113e9789be8d0741421845224f7951f71ab6a905c471523313e74eef5dae929f74cfb4af7ab4ec89c238b875a8b3e110cc4c5e8a0d0697844334d56d8ffc93a7aa2bdf088feada3e1aa2ee06c5ab67769cb579f4017bcee1e8fd59f4962b97e784b1fd8d55b3886fdd2297eb6329b159ed2f53b827eb4a94eaad5e27088bcfa6e1b933ecb3ca9a334204a711abce17a29dd1f33c9f98d2cf89abc47aa2bddcfb115ddaf9e213ce5ead8051fab0e3afa627621384e690f246afeca93e42188b275ee39898abb0893d3aaa19bcd9f4b56d5e2f513b)
(br 94
(pk 9 28 0x4e93fb559c85c85966b3a0c39266d9cceb8bd62a6785dc66b0d370df394654f20c4302489aec3593bbe2ecdb209b9cce85c016b21610c45bbee3f78d609f49ce92b896609f65274a84cfd6bbe138359f3e06eb8c1f327b4868ab8e3e1ea6eb5c50454eb88e3a5b6cf262f0d1562bd6ea6da3e2b2c651bbb88221d344e3b6c0f297bbd722c378e4e29d7b34e4950021e362ae4f1964943e4022ea0506822ca597b27651689724f5c156ca91b18cd401166ceab0bd5b18dc8f92aa6634b9c349e9283c6c563e1bbed1fd24d2743cf15ea9608d80f8b1709e02e483427bcaa3e5e8d4be5c0f0d4d1b31c9d5622c5f9717b3c652ad26d4f793c238aed9ef728f9b46577fa08e413610deb6c64eb2b8116b8a13198dc260262c7c01dba23e9e3a5dd9376fdeac6831d92d4971fd9f7acae929b51648353e6d798032cc5af20dd5673dfea77513b)
(pk 9 28 0x3146a44824e2f44b92f3a96dcb359cf3e79395e66d45413656b2ade71b8deb947d68320905b5753cc0289e33144d442a6f77c6b1ac9b98733601558c7ce6d3cef52c98a761d6098bcc5e2a3b96359a4a7ef0d7e6e6cf8ef44e49cc04f7ed91265f50b5013720bd66b67dc6f7ece56c6ecd8abecda1b86f0659ef3955b4347c7e46a25e71794cab17ed8f92762197dea2767bc83724e29d0b6ca1b6b0cca666667a3e4b84f939434d7577a8eb58c6b7ac959f265986fd662d13b2177e08da4ece79a8bd6604b209245ab1a4a653b25317b14dc8b1aaeb52bce174485f4e71f2ee9129aac75d239d306ce2a529fec9c1a4593b4ab729f59cee2f34e75eb3694a1bf9d0850234e51256ed2549677d87834da7dce91602ccc44fbf3ff4f3bd6ab9d956c165d7d58a0d56e00e7cee37963efe89c6eaa2f44bcd6762a5a88b2778ebb)))
(br 137
(pk 9 28 0x329bd5a7315139dde414ec14ca349e1cafd095616bd069b0283ace0dad13b5c087069df6bbd6378667713ced959f5e82b742ca31976b3a4b5a32e1641ad46f0af21bc2b97795c6c2ce44e36bfd8fe81484a7342b76f5f1e434a49a6e0d0f158e0f14bf0f2fd6f2b90785859296c67955aca1bcefbb089f42a3423341b60d0b3e909b8fa833c9b878ca198de442ba430b429a198d069bd9c35a0c6e35d2a1165a6e32160f75003f73e5280e57886641fd6f0a779606d969a893b04ad2360f3b8292c671d0fb5a3f84403299ba3a45164523552b816d8da362aaac5379b6ca8c17e2ae34d004e4682a1177ea36fd6908b790b1bc66cfb5c1e291b81ead46f7fde15c140e378d551393c229d32976e05ef8dd9f149adae46b3a3ae20a9e421a6fd6163fb5c2236bf2ed5a3706177e07b3b1deb328dca6599ace2f78a6d344b492255c69aeecbf15cd877e56ffa3c94b6308a1551be3a47f6f3)
(br 152
(br 97
(pk 9 27 0x37d35b2d4ae313aad9e530dde60b1d671b5ae5d854f23ba490758c966a47f0b1729198f2da4555653c12fd4ca480b5cc75f9b4792eeb19674be338a68d2b441bcdf8ee331d83a9d260024de41cab69a755b2f94c9ecf6ba5b10b696131a8fbde462ae41379075253bb0b4e8aab6535fc9e7147def7d82b2cddbc3d55bbca467101acebd4d0ae9b1d2cd4b3d4a15e48775b3913371a0b5c288cf585519bb48e0e9f94e95b20efcec5d9b558c140ed72f114502ee22fad3a75474f39303b673f2ad06809572dae1df94bf2b18d1b7ada62ad7830560fbb043616b39bb4e9e46e418cd6a7d9ac6b26c509b2a3a9d2e5f5d29e71b77679dcbd5e529a6a94ab071b756b5fde3df8e72d329afc6c01ab7d8dbb5cb2e6baad2fca2cee50961ace80becb636376f0744f8a709f379c8686e02d2eec5ee20ae5bb4a0a945eb39cb5c2a1)
(br 118
(pk 7 24 0x1d97efb4e8af8ef22b67230f2ca56e4f6291ace331963a5f9e5dcf5bc8444ef16969b8c9efb298aa3acf966351f629ddbcc50a79c8ea847c93bb14ea598ae2f7ac55ac821996a6b7ac85fbc7bd5a6f0098a33971)
(br 111
(pk 5 10 0x1bd4a4c2fc529ce476497961da5f994a968e86684e49541)
(pk 9 28 0x2f95474dcdda3ef79f9329eb7be36aaf7fa915a484eac5518203466f25f55112b73e0d6f393e679a888576e20eabb8ebd61ae283af57bc712dddca223152fef2d305eacf88dc5548ebbb0bd70673d6d1376917ade653315582837abc6ce6b0eeb3dfbcd06ac6751dd777ec531e3e3bd5a9477d313b3cab2ef5cf3a8d9cf39299e2304bf1a3b14f34cf8ccd63aa89e62b9960dbc16e46354efbced8deaf7c1563686adba4e72b72d427cd66541acee4d6841ad3b9f66e9294efe5fe68b3c169dce1bf10097fab81b8e76329dcad835393ad669b935d89bde48313bd5aed30458837fb27404a6f29e4ca6f75274c54ad335afed71b6939ad1963a5df494cccca396237ef35c83d31d8d115a5dd788dd3a5f808ec57798d844c466328d567628cb5a22cebba12600679cd1a1b92ca34d3197437f25abcefc992232e910d5bce10cb3d71af457c1b8d2f278c534aba2793b070ec627acc479f7e080385d681c32c1d2a747a80a950bcc196cef2939de54e899aa9097c99078a130d6b06234dfc455d9c33628aec61efc11a279f38d05d48262f32ee3e5f9081de71d06b4dc68f989d5e2de4d41771adeb1dd951cb))))
(br 102
(pk 9 24 0xf223617055e4503834a909bc1e371d9eb7109f984c59e0614c1a21db9845790a7cc074632d137a5863776ab8e8a8fca9d7b70c6d33af52724daf1604f58cb44a252369bfde14c9827437e2153b0b5eabdeb078ed9f04e526328a51dfbd5eb7d79151e63e2751bd63b67d67aa14f3a389486655b2acef59ccc68944e2f59451c7459e08ca52c5477ccbf474e646af511b5bcd823c65a85b9a9bcca62b39679df1b70b36a752273b5853ded6dc4754d7089517e3e2d6ac235aa8914e2d33f26d4bb3a8b7d26934a1e488198183d691f154e84554e66f0396642415fbe90fa8dc13fb37b88624fde47e77c79f584c0e1b1d2a9b4f50d979e1e5146e8ebcd8a71181a28f84fde7bce246a304fa4127165f9b40efbbf62a0f17b48dd6829a2a8a3e6f79788bd1636887deb3b171c16a8e0abcca41f3459f7a4be8e812879eb9df1e468da6f2123b4436c7d8aa709a0fa88e5cd)
(pk 8 25 0x19f4b3d71f3b75d6292fc55fc9528fbcd2d8a6ee0c8a53052f279d6aad5637ac841ce203b997f1d098523fea0be088a8454d70710e90a898745026a776a616729451b70b15a368dc6bbb79452adc19b8857de69139d056e11d8191402622f79418d0546adff6f781d4a761ad062ef0b151a6f4899fb194e583c4b1b1f09904dd19ef15f1136b93cdd2ce1e0d6c758db6ef29ef8f9c81e520ae0e76378cce24643a5045e14291e5155a9622a14e95a6e6394deb4e89f06d37e07061b414a8df4cc8329df80ed2e207a30283da58e36655f89fbc29d5a8cf20f59cadf9d8e0dc2d75837032fc982b7f4cc2aa70465230a49c7e6fd01c13ad03b5ca6f5ded12b61f65307ce709522c734d69c0b992fd622957aa3e7f55)))))
(br 135
(br 143
(br 152
(pk 8 29 0x4d1dcbb1a294e88cde4f7f802542da8eb39f900e74e5eff417b0b5ffd198ee6d564570210dcba45e5009524b8bd3aaa2abf8b68e3a7d3734fcc1bef9477fd13fc4f08ff5e7250a51d7f82a9e39018bce246f7797ebcc8ed109e2dce2d6eaacf1a4b9c9529a371519836ce0fc69524baa8afbe0d2d651888829fe2d0d61d73deab2aef39bd4ecf2ffe52ff2278e99f6740fecaa7d71dfd48a6b9b95211044d6536985138d3fa36c4007a634a611724c235fde756e95ae29eac53ce9acd731eafca7262313917f4a374c7d1a539669d48bca72adfa9520a614bbccc8eab7a95136946aad82952f2f89ae22007eec23f2a5e62a9e0ceacb)
(br 167
(pk 7 21 0x31c975fefdb1bfd188d95eeee8956317c34a856ce5f95c5f9d67828dcfbae2faa4d3198c2b3ffab19c47fe38bd7ed315d7b2bbe65777aa4abfbdcdfe67fbd6297753af294d4a17fe8ef4b9feeb124497918574c2f363c7698d0335d91d785e1add17ff291dfcb0ab9bfacf4b006ca4b952f33f)
(pk 9 32 0x1dc8def3255752b0eee2a2bfd5514f443325defabc52ac6d727bcc1a7feb89c270aaa4b36915447d965e0da53fd18ddd8cfbee233ea9dea450cd572fdbde77beac6296b9b79b4f1cfa17cb799ca9455522fdfe6ffa4b9186feef7966aaad15890713629d812a5dc8af544abd58c71723769aae2b82bdd2c9877c394c521a2f7d13bcd12c459328260a96a237c26b378b2fa65317ad9c6b92def9bc15eff41a4eaa5159deb368345eaf00d4aaa275124abb78a78893e6378477d24fa6a588152d54591b4eaa51789cca2aaf5486dd3d38fad753afc4ef369ab6af6ef7d5829ddcd6f57be4d58d25164023c4336127f4e5a7295fede1cb79de54b5c334f1b9aefff7328a71b13aab4efe4ca36df8a7613baa9949ed303b4e345386b08dcab07299e1ca97b93c3ada75f13cbe541997859f3cf2b4cf369d5672160a7297a9d5671a83228db9a74f7bceff42fd6e29fbb14f54fb8414f7f22805571d849752b633aab5671b14ee24c0d16c030693c755b0d5cfaf7c88330064c44aa5dd79873e8d6f0dbe995521ad764e09aa9b2fdbc5e4f21601beddb19accaa2473a1baaa4cdc29ca77e36abc970893d4a26d8ca93196f33f)))
(br 136
(br 152
(br 70
(pk 7 18 0x6ca6e5c53eeca952422eeb3d7e2dbec1291c11aaa49e34ff36d72ed67393ecc88c33faa7d7f8e34e940f5b2922d950af9c7ae92fbd20b6ee4dd2378d0de13ce335f81c4754fa64353739f1)
(pk 9 33 0x2cceef78dcf7de2089b1fd8ebbe5d6a06231335c6fe8998fe371f3ef986aec088d1afec093ab30d53e765c4928bbc7f31eef9caae302f12dcdaad448bed19dce4c7f2a9f2cc7f55c1be327c717b99465d27c65e26b4b6299ed715faf5b767ad8194afb604a4c7530a422c6ddf9986c36f17ff182a0bccc65cca3ad4e303a4293dfe35614ab692166c0c7f7be6ecef2d7c440deb7bc27c7793321ca91b9491789f2f337dba046a2755ca6d2095ef55f765fb3c5eff568da8bccdf6ab1033dff38d5e2c709f14a935b7245aba906fa77799e9863aeb17a32969bce7c94bf59e6789ffc13a37947f3bcb33a9f2d32d54c3ffbe38a0cdf847c951bcd7a2d3365d629c3aca468f9352bf79fec9169155f99989c1288eeb3b9f66a7fba827dde53f672fe11c6c686ef6e08ca4eab3e382ab73145344fa36f9a482913e9df376094ef7dd587476e29139a6cf11d7e198151bfa1d35ca43691fb1fa33efdf14bf6d75f8a5c4e41c71c332cca45b9ddb6bdf55c7dfd7c8fe2336ad3bc297df52a70effb7506f1c7f2ccef56bdf396da059f2117d93c552c5b3a8d0551b1c56ea73b73aaf6e3fbf9f4ea373969a58c89afe1ab384ff88524d13feff5))
(br 127
(pk 8 27 0xabc167abd340317aafec6ba50738ca9a533f3762c8d75a7fa09314ad6548b3ee1ff5213e1356e7b8df08d626f5278d55a729d298e384d87737569cc19eea7c4ca634f51b89e3656e83fb2a41299049a68dc3ff190b4482a0cccd84cac535fbd2c7713d873e5ddfbca956ca70753a3529a246e1bab2ade3a6d26ec771b93954738576b4486d4e3529bcbf6795c4f7eb9dda6b5e0c82e4a7cafd)
(br 117
(pk 7 21 0x1f5ddddac9e9d51165566c495aca41aca1ac6dfc6e3eff97836697f2cfa97ef86d111fe9fadc3735a5a8f0205f85a89576b355f19499c94d26e993cd3d20595ea97da4425e46ac08ff6164ea354f86b2946a2c38e1b7d4d5d7e753)
(br 112
(pk 7 29 0x773bdb1afea52b7074ddb929d62a0d5a1bbdf2a150cd068d81bdc156714c98f5a9a2dc47fa9b037bab506b3dd6155fab4ef7ad14ff0988f81f59149eb3ab454d9b2e2a666de7ac37c0d1117c41b4774b093eb0d62b63418a7dc6b5fef7279bcef1df446eb3a4a17853e8d952546f4e82abef10d37cb9b859f5c61b6f133630b9e63a4a26453e89e782bfc726d5fef)
(pk 9 31 0x69151157e13ee3559522f67b5c9abf558064f6bfbcb94a8de6c966d268db89a5ef53047628b28229789c54f995fe0a8ce436c186cd4c7388aafefb6bfa0de7a957ebf8d46e464c03a0fbc4c6cf2352370253088a8cccf5f12dac140a97ef3c9bc8a7bd3c53bec17abd64de2453aacead41be9a936ad32729ac21bfc82f2ab3ff8c725068f0b3dfee7d61c75f1416f367d8d91953de15d85cb1b3df87699ef2a1be0482a734fac395b2ad32332afc419ae303c1907ef9072d8a11efe0dfac56d85b4cd665f5a77d5a775f60a52e4a33bca4d59f68af13fdd7486b46beee774466b0ffef5ca02e167bf3d15eb0b71aa9c6b778d7ef8a75f268daa623275eda61cde5329efe1b4d4b6988ca7d40668dee6ccac54b37951154909fac45d30a4222aa755bc74bb8d51)))))
(br 164
(br 152
(pk 8 28 0xf39697ff42d54f8817fb8e2f6b9dcd30d4b5f89dafef8fb8e52f3034171d5b3b15b4b1d8fe775548a8ace2913afc3b4933c64a93e76be90088d495332ebe3837edcbbcaa4ae74881af2477ee359c9756c279ec513aa8b8f3f8ab7a4d3340da519549ae5e0d6b8884fcc48b29f469da28d754bfc97789d52201196983402e5de21d6912a49771ab611960a553f6f312f4daf54ad9dfa801d28f9f1ab028054a03d31dfec2392ef91b8a506c2a219bbaa4817aebfbc45b25d6c5e1afe4769a1d93a44e4a9b1)
(br 71
(pk 8 21 0xd217faaf5ce649526bafcfba42ed4b633495c3ac5dfb8dcb9eac9a0d67e12f35ffcc73baacc37e1d6be3dff47c8d3b037f935d521705dbc6f3b052d0c75ce32d32804f26b378fcbfe633c6bfca6af034be698834fcf395d7e524c57c8b1d617d58c4ecbf171e749afe72cab3caca4e8df5c96cff33cf08a955b52054b1a4b010bfeddb18ae6b9cbb119b48ee2d0dd8a2e960bfd38f485ec66823815dc9cd7af1d99)
(br 89
(pk 8 22 0x37e8effe551409dc6e79567e02e788823e64da6b955a96ab488a07eafdcb92e00c661179bddc627170bc2e0a55fd25c4eaa761159e2e3f235555bcd7c4b799f85a0a83149189bbfa801d5abc34bec515f62d29aa84556e37fa75ea2f1bb0e2738d56d31386a0ddc019c6fbfc88e3b914ff6555a2ca692a0fcc00d2b0e3bd6da68b29816f39c506961ac445af04ffe765567abdf7499)
(pk 9 26 0x4b1de10897cafd2175fbe89845a6276286b03172f8c8b402eed8534654d686ff2697a95e6f3a44afbac097bb0345efca39c7fd2025c7692a54b841317798c8bf4d14179df12e110d7189dae54c59a6ad4c3719b9429d2516d34b7d55ae5789f867d59e06740c9707e2533ce2ecf3ec8ef2c8efa48f6e4589f512f80453564183ba648a2c83f1ea4204ef8e1d47cbc71dde37ae542c7f15c159d63be9a287d77c73ecb20fc4f13733c6740cfb3b67580497a7ea3caf93bdb6e93efb7769a01638efd3e4811173e8d2331d0b2fea87ebe4b81777d72ac9c33c63e58f9e3a8b509f1cb3e21935e2c77f17ac182e4bf19a0d559f65abdc614fab5c8ba620cee4a34d8e93e2e111d97d5e3e73d7e3bfa9bc2c8eeca7e20f1cefe27d37c949b742a62c2e96f73c4c9e36758ecd030a7d77e1f78ef0035664be1a8b16be255e9916526982cd3ea4196797bfdef2cf3cd3938432765356de6b3b1))))
(br 101
(br 152
(br 160
(pk 5 16 0x7ad4e0dab397940b3c4a736bfbde788d89d3ca4f9c8ea9a449756cf39ad3)
(br 110
(pk 7 20 0x98d09938cbfe72cf5693cfbe34d1dca7fa41cb2aa0c9d912cfde1925fc8fd9cbdee34b27ae514f50cfc8696e5fa69546e98fbad9c93d22d376e5f95176368c823e406f6e413bab613360a16fa6216b31facecf27a592e68a7fbe27d75)
(br 60
(pk 7 19 0x23f9f3d049706cd20938d836a823c88378c37533ec1ca08ee5a4112939ec35b3e869c951e711c6d374c654133fe8a7ef154d0b5193743690b67faa19d5a94bad82e9d691ba5b3c5555677bcef8436e4821a63a9ab697a77e7bbfd3ab3d134c8da77d1394ca751ab)
(pk 9 40 0x2cc5aa8b091e9c6dc5a1696fe709f139bb49f2cb9dd222cc7f30e06204b2e7dc720db54b20de296c2a2788d2dd72987cccce730acd4975225eb4408feeec0d4eb4b7fa882e3e9c56c18fe2041b8eea4205c44eb56b6a275f99839c2d46a2c23e56604bdda4fb765cb1d3c5dc7e6b6a718eee9189ce4ea99e7e482e770471d8a716171a3a467e483962db92ff56da7d679c221a5479e9836fc170d93e79cd2ffbb0993c9c54d37267a4fd6c5db1c01f31b95ba48aa76a19a6e332afdfe37413fc9d37c456df8d05f550ddc82277acfb9ce0df39e7cf39613b06fe2f594d223fa922dcabc93bbbbd28a0d5a5b5057950534fb237c9abcaabbec93c65c145b9953497396782c68ef8b6ff4b7409e3e7692fea822547cf76bbe1aa98add0611d44eeff29e39f953b16314da73249e2acf718759c9f9697faefb4ea19a727c4656e26eec3acfc8b6d2968eb0aefb892fff59e2462dadb933be10b725a65b952111024f151f304ee503394eb08eec96385b9953a76427c54e5eb1fd27cc92d4b69d07ef0a71abf7d963a59dd674755b4f3b4ffd75882a746a293ee4af6e13ef7d58824d44d3f56775))))
(br 98
(pk 8 23 0x5eac97308b45b8bbbb299840587797e8effe0b9fecb9f53c3f0b82b8c44fa1a62117f996b41660dc6f59ae594a1a896993d87cf1d572e9d8e0d06e3845124f3a8d46672c3f69d5298cb5e69df8764f7582f8a0d41753fa4f794532d0de105c2a58ec4f110db151721d45b758dcd0d834e54d227fe7a243baa61270ec149a585b340dfa7d0693537941a149ec25fcb488440a76e34d7b8bb74e5d4a2ad6eab25c4e1b15d391995c6c3aa89c1)
(br 71
(pk 8 27 0x4e459139c7737f5062925bfe0b71c7e6ed6708609384fbcb94a7644f9bdc1a92fa4eecd41c111c459b374c57f698ec8a1fc689c8c77739f09f4c782413bf38c72779cb41bf74d4bcd06eb20e1c821badcf3d244e9b1db59f44e727dc20a3bc11fabcd7c4a5794975fcc74f31e685ca72c8254fba611d8e9132a08d5baa86bfbcc218bb6b4e8ca8cfaf27da0eb705c8e714dd41b83e50de797f9606cba5209506b0a09d86c77824f7e1b0d23009524f051fab1b8c593162d1)
(pk 8 23 0x289b0ae8e8d4d0ddfaa4aaa88d5b2e8e84609f7d6628df086ebc47573a25441d363bcd13cdd57fe0ae2ec24e5960b86ba91d4b7d51165167523ba75591e906ddc0ee069d0b8b21bf31b9d4227e63834ca2e6120cdaac352c650d17177ff8186f1445d241ba987d64c9d7e023f1a4baaafe77fad35630758a6c77204221660a77a733c6eeb18bc7e69d315a42cfeb15764bb3c222e2c9877fd9c0ef4ffe173284fa763a33c698b4e77057247437fe3b9dd69e6fa2ce2ead657aafdfe8e931174a8961cfb8e1131164144dcb82f7f25cbfa9abcd3d539960dc751b58030173ceee954ccec892678881654b140b2d565fe991d1a29cd345d2258b86a99a6e454a314cd9a6ab8232550c35167562b3e695))))
(br 171
(br 59
(pk 8 25 0xab0d6553bc4dd8eb4cc98a755b4efb528b75c6d3bb6a2368ab267e0d2acdb89a6ce1176cc2d4e37c20daa76915db6299634c9b5fccd32a08afe362c8daa2b3b9035764b79171a7fde63f698dcd0da451f85c6c26f2c2c26e29d2fe6e96f34d14e9b1d5109e11acf2521b42d4e9c594466b26cf0d9fa5bd7fddc3baaa59b5b62a373cbccec29e97bc26e5cf26c7727099e5e79e51b38f254ad14b4322a3abad220748aa63bd6def1d8764c77eecff964b1d651f315690ec0477ab25aced38a7469af35125bc9c7c4790da98aa6e9ed9cc1)
(br 52
(pk 8 36 0xccdca5738b998b5a7087051d0dafe6d9a9ff9af78a86a36166663a965ef9cbb8acec236a4a2bb3c2e55b4cd3533b985e818efef35b950ad286f974181a2e293b816f2a9427c1bfcaac1a3320ca9125e7e846f277bc5ef6113bdf11aedfea515e74d31e5a4a71ad60d15529d8d484772ebe299f60c5a65b769d84e2f79197dfeaa2986d5397c29cf2eff4536d47783699ea5714f08be2edb0de9294ed76297de4e50927f97f810d676f55529c8c5e532734cdcf7cd3f1f54dc9a4bb7be414ebb937fdef2f9a6e23f39a23c9dc9dff7a8dab1b085cd3b89febe3f1d8b26bf31e49ca14cfcbb6b9b53bbe87fef373df4cc553f2729bb7abd74ab3b3c07403f5ac7da729c434d20d53fa3526c53e7906a9a7ef34f5c6a5e3565fd9e36822da2dbb5eb1ed93)
(br 66
(pk 8 28 0x531729236a0bb922537a8b7b607749f65496c0a4fb08d4cd0d48da531ddf916525fb2fb123a9c3aed9baee488ccbe96369a7135a9c53c9459724717aa0de62c9d55af78bcfc7749f453cece1f9d9c8a71ab4fa4b506f5bde797f21e595ef263b9b1d6b1ab5aee49c483a759c2df988ae483a52e9279918b892a9e10166b14e830e9b71c93e14c8acac29aa56789c6c7696228a76060816774db9066d2fefb6b9ae3f7632bd45914e3abfab40b16c4ea54d1b46945827e46b962ba63b8d83f5300a9d059eb3b4b6da673560d29c5556f79124d3961fc94e476a269da609c0938907e0b05cd4d741133768e8b75382dcda6555b4d22ee7bc033453e9c35d214e6d4d5632b19ae1098ee19c13ff4ef790727c0175209b20d9cd39d63ac231e0cddbf1)
(br 94
(pk 8 25 0x328ae785c966eaaf782e8c5f713fe89858dda3362645b59a7ea03be13e994e353f106a75593ac5436ee5e05ddc05e9bd4e46071c571b7bc4c7ff4c2c54d796453df0416e59a783a67731c9682ee3f15c466cc2ffd812ebf59a41b5cc734f063535fbb00b0b92a77d6ba9c4e351fafefe45b3a816a4b97776fc8a8a21a0135236613b725f6a7005f6aa113f22e2249531cb63d422ff8372e962da95493531eb60b8ed15f211c19798efe46c5f340d1715d30afa4044d44e6d5a716e2d8bda6f972440cea3b15693f27dd6ddc60457d0cd372abdb)
(br 192
(pk 8 22 0x15b26f5088db5c6d413ca884e591a9c539a8765b0ffde7256d4a2e3fcda9ac59361b4dae78a4adca47390b9386aeea45a62de91ddc2d2de626aa3549709e652cb1b9a0ffea0aa8dd3655bcb815d65d6366d116685d2cd71b4b14f4a22c6e05a713bcdfcbed558129624fa799b4d0b969442e099fb2bcd7d4c260d1dfd14fae6865e727d49fd33ea994ccd84545e63ed28d4a7967f334929392c6a2467ffd1689a58b6013de2d9dc1db)
(pk 9 25 0x8534491545b4e0ea891be60d2c762a7e5a778be51617df32200a351776d48762b717ad84fcc36bbcff2b1827f68b1b6249c929067ea0ba5d249289cd626369ac19ff5b4746ea2a708cfb2e0c6e3b41798ac49ef1b148d39f8dffd46ac17711a922c560c0b5586a8d9c4626a38456ea3a42369eb6368d8366d53139eaa7133776e48526812b6610e8526a450a7de18923bd94b6b0214ecbeaf90a7adbd42994ef30ea8b0be4cb85b8999d44fe27bcca531f2a0668466d3edfebcdc446ab79a889c231338be5e66ca4d6d3cdd454fb912b6a334d39d4e2ab29d6716f89f64537515d3047bfd4fae2ccc7d34fb69d6cf0eb1513ac5cfab314c2ed1634d08917a18ecccde63c938710e9b567833c4fa5f1b5385afc821c8b489c8ecd3d4a94c7abbccba5949ab6d5dc36368a6f296d282e43609d2d57fc9e4fe694b69b7e616d721baa224b6950c490d2da2e533ec6c83544ed7448a9a95b1a940e906f04372696ff0085c7ded9ba890085da427ae9a531bfa36e738ab175fd3))))))
(br 94
(br 152
(pk 9 33 0x16d2e0822d4b973b9250983518a79613bbc10b7d78e29c34ca277da4a772f35cab4944c0d586dd6529d1b8edcb93d4a9611bca13fe7a49e532b3e3906fc9dda199fdd98e5b008ab0b4aafe87be3918dddd93c222f7d3aa75bce0da514f5453f99a58ecf3d24027e5a1b49a81a3275cd73632b38b6cf4bc79a1140d22bbb16d5b42554382fbc7697d525a18aaae4f84b8834eb3f2ab77022c0f76e4a9cd7454d20f3da47fe31554e6a5f45e753b8d422353491171c64cd3ed3584c929f4aaeb6725d636aa723756c1abaf1d3455a74ce4b4c09452bdba5a89945b8e54393e0588a5b69ca06649f941aafde29dae4e930a6b63f2315c332c13ff4fb2a25f8ce42da41a5a162dc5b13bef4c6be3999cdf5026771fe7a58bc440b0717d96602eea3bea86f58bdc9649a93ba0c6c975393cffad97592fae7daeba4823e74d69b1)
(br 160
(pk 5 10 0x11dcf139b4d217ef3971ad70dccce249bf4eed3)
(pk 9 27 0x1972413325923a2e19e30bd4e71c485f67259b4baf4e19515dc457db8e233fa5ad316a6d1b994577520b5c76045c6075c1b5aed33298e5ab2e2dcf55a993cff634df6f3e3f9982c99722cba28ee96506928daabdb4aaf3f240b9b7bb13a6dc27af188b3296299a18119bd45716e2916506abfa4d26ecb99624fb0aecf4197c06094227d93b6d72e41f763515336092c9a5d7127ef75113918f92ca0a93a7f793acc2f320e5bdc37467910352e791b5cd48d7539b1e748819f7d6d326aa42bd3e3b3912523538d31504649fba0e375acee48dc2553ece71812353881999995a75241617c8d4ef34d32a9269c360bdf18179181bada7e70e7ccdac03bfe7209b84f89d142720de5eeff279946401f314f122f198469d6ff3a84fbceaf419c8fe11e94556c331244808669437c2139b445d33511914ab825265fbc29c688c368d2709cb24b8a7ab5d64f26afabc450fec0f187923271649e54ab6c2fa2f55aeb7bde78b1fe4e5f19830dd75919ac9bf427def1aaae2436e7970da7fe13cb1512d3d1c2c19d71b52c5eaf0f9839e67e99e66c6b8ba2de479411114f565785c83a68c93eafd2678c9574d562f892b73479192322a6bed068928b1fa95)))
(br 73
(br 192
(br 119
(pk 6 18 0x697bca4bb9c4f7e28048a9a293de6e2fd63164ca34bbc117ece25f6cdb790dd9f7b6372167109f552fb4c1139b56cbbd6c2c59463f)
(br 67
(pk 8 24 0x46f13685ca67f46e92b4c7bcd8a4be377dc22feb709d79dd9a2fcb0d92f09799eca236b7827ba787f8893417b9844fc534c9fe6b6d8af6e8062f4e8a512c2c36f8be8fabecbef1bb84fc6b94bc8caf54b136994c9737ccc380b1a97aa8aac09b403774fa11820dfbe686c4fb67beac043686dc2c8da77b8fa7ed63c87ed646eeb6315e58a77f8f2d6f779c8d34061fd333efab5bfcddb08dbdceab3a395ae35698ae012378a2cb3c4bd498b5321933de608b95ea0314aeb616c6c53639642c02d3b0b7b9add1a092e69c8cfbcfa149bb4601088988109ee51b72ebd378853343f76567628ca5ed8d)
(br 210
(pk 8 23 0x7d3a85bea8b22a0c53c4aeb11427e44ffeec0946a0235bbe4cad23716c59fb6b2794a2f1da4a362c8379727a24ab00df6abd548fbcf7b0e6b722758dadca7f9f9814948af5291c8cf2bacf92b71b9388329d2c9ff45a35696170227c0cd6e13ab56cf253b4b0327a5eb8656bf33aa74c9b55cec0d8a96fa7be0d56192cb4e42de6539e48d6769820eff4cb5cfb2e68ec8b584dd836cef793af7b0a288e0c41fb1216aceca693bc8e9f34b4e6d2786d233977927164f78d5066ec77ba84f4a275cefbbb1637679f9eac654d0d5ded3a0bb8ee27591a0c34d62473be9d123b539ef1876d5dcddb03858eea516aeb5fca92953d54753b3dc02fa5e52fa9062f3505e36accf367d9a7291208b567231927db)
(pk 8 23 0x7da4a2cfaa7606db5b1b8136c347da4a2d87f793449f70b3ebca59ef3e8df70b7cc095120200d0535e6be617843286e528c0dd1b778584f88eeb099642956e0db38c2c6ba916023891c4853818fa6c37f7c21951df148753a60429bbe691d495307e52570a55b987ccc858fef5950e27df4f8524d3bddd84eab3b8120bef9c772b72f30c946ef632095d58cdab6d14fa2c877653a96a97eff5f732a9f698a46ca6369125e777759a653bdb8654e7d56e3bfa8dc370129f7909a286d83194b52de6d6ff))))
(pk 9 34 0xd222af17816a66549ba36a50086a75067fe9c36a670ab18b22914cda1bc74c23fcdaad4d18a67026594773abcfd44499b39a46e472c531b8bb3cd34ea0c826e681a355951d455bbf024696f5494fcd3836fb80476798afa8b27a96995fc773f2f8a4f315e5864dc3745475ac70201195062ed2a6f56786d41b5834d7819568c6cb8d164fcfbb385336e1260b59434b52f94c774534e2df13917f4c4f294952cf1459de1d87471ab72426b5390cfbafe302023757da66d0b536e12af5cf7e304cb4e5ee3bd58ec336997c53046b309acc8fdfe42cd99e3213658914a7e8fde0fb1a16dd85ee377fae7352f3191b27a5e98054925d5b29c96545e3b1564d2cfb46419511978a68a3ae91174ccf362af3cb60905fe59c6ab19998d47e928980bd3169f664fcfa9f6d2d378c88ff1d957ab824e34d2c3a217eaa494fae4b56df6f159c35e645611699ffe297fc346e2f55a0df6c21b808b4c9ff1de309b9db0da1b70b4aad671fd1))
(pk 9 29 0x6bb8c0b1b0b86dc7c2c0c65d126506b895205a45a18caf302ca94b691b16452d39d4fc8917530eee0581a24778e1702c893691ee9fe2683a671dce63d59120bcb2a691b09c485c7be7fc0bd6468a29d8e354b4114f8ce3b9c2ac911dca0bc49228a63e93d757490c70ea0deb5305cd4a700a8aad87ce0ed9507c426773a99459f534f3c0dbc09d5ae4f3ba0c37c22617529ba6a3f55868b27032cc8becf6987e6d34e59c419f52c86d09b2fbe534943691a5b48c9f1e33d679c3b567be92996240ebcfa7396b0ec59c73baee2d9b57f495c6d7150ef0e7168181aa24676e71136beb77dd594c02d3292be290fd25450cb91dc77710cde755b0e53495448e083203362acda058ddc6d321601494a62e20d279211c1d383b928db84a2fb1319718dc4fbc56332771dcb5c963a0cea3711b2bde679f999aefafe169481a66ce61929a63f2f3b431b00beda6d23422ad9318e52f7c34e22a499efcf1559c10fccf7c9608ff13f18e8cf827605b74cddaeface79db549ff1abdb))))))))
(br 105
(br 137
(pk 8 36 0xf7801fbc00fedaef292e152d7a277b8146cb89e6c5d2b8c1d567bcd8dd00bec5b2a54af100c33702297befdcb8cb491946b274717f5a5f8cd4e0d931106afdb6e07d436a3c485493721b8b42cda69dc2def691c1aee832b5c89c73eff47ebd794ddb1b96dc40bedce46c733299999cc27deb148b236ab195c220e722e588e8ce394373f87f6c6ca1b86d1cfbea2f469c81c576db8b2b9d4a364b844e60e732b58d353168ae7361c9752995362454f02699f232985bd716832f4a4e5ef2b7dd91f1cad6b152a7003161a11ab3239527f0d63452a4a75ee4b96aa606ad453471362cfc399df53ec4930f0687161e4dea538a6e512db0cc6d5b8a0c72d357e5472c56f55)
(br 117
(br 143
(pk 9 29 0x3e8bb7d22a0ddd4709f164b337ab5a734fee13e0558cd63297adb08e62d355d3427d4469345338a9d5eeed7a4b8ef8949ce2718c1ced37d3126521dc695babd1f16d477b8ee1f7f2edef47c1cef290b7a834bce656e10cc427f4a40f549bda73deb413e54cd0693826ee6d3580d84bd1313abd7eaa6eb6c9a347f1948120d4efb73bb0b3ed6b080ffb47379b877931109632987853a69b16fe55e8fbca276d98aa8e5c3e26748b0d4ebcaf38cb546d6c6a507bdcadc85a3e9ac38bf65197e837d43fbba4e722c24e3956bcc73192e069fccd79e2d8729b6d552ad5f4c7d32bbd3b1234e31a6b2e161101e9a1af794c6d3bb29326abd8cb19427cb36c610d85bd4e66f0592917aa9cd5bef35b4e7641ce11756ef15cc3aa414c5ab689698c6d3ce805d589ffa1c4a52e1b4c2ccbf42636aedf6ea2ad3794a1eaaf535b4e2ec1e7f14bb8de65179121e37512f5fa6ba3b09b)
(br 119
(pk 6 17 0x795d8712914df9dd060751d949958d89bc389337d681af7a3e527bfdceead38b330a5663117b6ae3398527beb4f7ce9a754c4be539de2f3dea68f965a7)
(pk 9 31 0x3bb7a1a2bb631397608ff6ff6db92e4b111b5297e14964e04605ef275a25166d4b0e531c8183789efd3bf18d9403c8138b4a74632ffbcda045653ffbca77fb8106e986d8b36a791bbb8e35a2ffdff4fa5311ce711fda7b2e4c04ffd22d4da696112478cdcbce05ef3817bc52c39927beb44e3255a31c495a7f01c68bb712631d7e791fd5a4e77c712f22c5f96377d56fb98e639fcf107db37cd1eef7d69bccaa3aac7cbfa59145a0e71b6b1feee0715da71b8b4b57dbfdba54a6b5b89de57b9e53a7bfe966c271399ada7269bdf9ef1b8897e1ce2ec260f2c071dda77ebe3bb4fb190747378bf0b0c745008da6be87fa8ee8918d885eb5bcb6c6374db58d6bd164de010f795f669fb8f2a6734d25ecb8dd2583ef4e7840924b7b87dfc0dff08e375496bd6217839c5906cbc2c11069b36819b2b49de71613981ede2969d5a794b5d8961e7b94fbc617c61a6f4e9c4522ed12bf8683d94594d2eb62f796816ff9940396366f6c69638f83437773c512333551a3703aebf7859792fe69558bdc374deb432c494e9d3c9140e65b70d5698a77d4a9a5234dbae24b8f93af)))
(br 152
(br 139
(pk 9 33 0x5496a8e2bbfcff3999c5e2eeae7474399fd81ca1d664aaeab2162e66e35e957ae96d2d3aa2a4ab6dcfbfa621a81bdfbba9d5722db978b6a55e8a92fcfef7aae29cddf42b753b5bff88589f07f097ec77217ea1fdbb0ddbf1cbf2b714e7c2ed52892348eee3ac7a94f8e16eae7e5c6c91dc13e538effe8e8b66f7accfc19cbb526e725124c7648dff27dafd4a2d9c4a95fc6d1feeea52d3ffea3be229dffee6385bf1011394dda3b2c389b9e2de3fa3af592ddecfb8d4be72ff48a83537ea73fdbcf1b946eb972ec527f14eff62639b6905ac4c09deb429ca5ff47ab1ddadca614ff2a5102d2f38df569679d88a9bbd31a1521d6648475e9bb1b7755b4748a62f1009e211ddd53bed57aad278e9bce7fd298e53ab6eeda6a5b70495f7d47c982931c535a63cb0dfcef11b176ee2a6f691b344e5115566227d1d31f4ec5130b73691ca36b78fb29a3877a7c6cb369d062bbc58a8e9bda656eadb5c6662e925d3b448e57bc1bbd421bde7ca0d7f37967471bb37e2aaef1008b46d475f4698a5b485)
(pk 9 28 0x32952befa374ef7f2c238cbfe4bd334fc44f1e0ca537e2d2728472fa3e277d260cf5c47d5f57d85219b093adff476b8d556d314ed33effc3a2af1006de142a429b41b6aa957ebd393a71e2b75ffa8ff006ca2a47e9bd40e198af2dae5aab4e44df7f469852d34e58ff7033a3f18d08f7bd5af4e585e256ee300ca91a270e6aafb5df66f62036937fe3aada6f13790b1bab5a7052ad7ac9a758d155caf731790c5a38998d25d5b7db8829c74745b2cc4a71fd5a6f14e62f27714fae011af14e817ed5b69157192ebf9a3b9ca75562ad771b4e626cbf14b4bc53aad9ca28ffc772e2d61475f5dda4402d355bc48353ab6629ad8cbb56aa8dafd1e5e17cd8ef7ed242c5ed3bed1d0da1356a3b7e5a8a5a6832ad39407199bc36fb8dec413711b7ec770cc47195e4a7d0b05177c60cf4e34376298e8986d69afefba3e283e63a346d7e36cd06a3a5fd5b1d472fb4e37ae1b4bd1))
(br 112
(pk 8 27 0x1fe5334c7f58a8c71e834d7fbedcccc6ec433ff65da4334ea3e4e5fa5f2b193358da57f182b8a8f358198a91e2bf4ee3fb767ae9f35a3a2d0f0aaf8a40f35b143659eb35b49bf6301ee4521ad8c985f8f7883a266b69daec5690d0cc7fff0dabb816ada95fe96290b4528f5e89da067df8c5b4c1c295f541a0d0be258b35a6277db5c2faa17bebff2655539c9aca5ad2ec0337b10dd8595ffe9d489f74a2d8a35f71b)
(br 167
(pk 9 25 0x56a24649bdea3e5df02bae0bc52cef179b1bfe3de77bd85912ca328dd89051e31fb889975e71af68853a2608bc9d627008dcff1bafb0b2263c53f8e393be89177c098b0b329689d82a5151bbd68e9074d1ef7df98e3bcbff78a86f5a15c963bf2ecbef2ab70a9f786b758b0452dea247458ca803bf8f17f00d5b5fc794c573436ea75c65f0cdfe1bd69786495c0d4b18060f2fb4e3b8e58ac7cd3bfdefc2c7263c5d9131f8e5fe90c75a69952595c44cb47b97158f95ab5f71768b5f93138531b8963f4089ba01a2c5ab40c1ce2936a6e92eff3287c79cb6ee236a3a263fb5c35a433628517a8f7fe1ca67258e341abe9d5f89daefb35d6a1b50ba44cc41c7903c5e9679168a4be8e83a08f78d6f0f79fedec097debc78f9e216fbdc97194deb3f8f283ea5780ce395c95d86dbd03ae4d3e2f647c7538a31f69d5e376cbb0bad0daff2fbea58b4c7f5475de72efb459513a0ba677abc638f023f61a8f56b10bd82c2c6ead7f8b52df46ff78a5ea2a8f8bbf77)
(pk 9 31 0x285a8d2bc14a5859eb36b9405d28a3caec11c6c5b1657e2bb83694be377d06a342272bf2a579e625ea71315517a3c01d1d61645c783aca6f2d465d3a0c5b829cd5ae307f2f96a620e9de650983b068eb3e6cde6d7756344b1547a269fdc7bd5b1f5eafc360c522d24d9eb8b78becbe6cbce93288d37fbca72728a27928eca35c69d25cf7be9314fecab562f0da05afc7c13293bfdee49aad540b0b526228e8b49ca51ca4ab8a131ad69b1af5748e0a58a963d296a3c7c5fc0916c4e040b47cc423eaee0dff23fee3df45c08cc1aadd58ce04fbef37ab18da6bf9151d16d2ce54fbfd7a65b77bca3e91cef4ebe8bc3654ab6abaa890deb57e9108bd558ca83429ca6adb631a66fc08371ceed694bc5e723e53fd3788f9b2983af179daebf37d100b8fb906fbf4aeb28b1d39477d0b04368ca3705448da390503fd3e9de591254fb4b9f7fc15215055a2a27fa4bbf844deff1b62c2956b0b51c597fbc86e731d185fd41f73fc770b5e3bbfdac1a302f28256c5a5a2498ee6f4bd45e8f0f))))))
(br 110
(br 152
(pk 9 30 0xd329d8e26d7138db3d7f2f8a4f7c784efd58cbfb395b3b37804325f96a0b4d9e291b088edee330aa0a289ee2328b2e3b1dceab38dcca42d7f1ddebdc757f886086d48ee334b8269c7b8c169533e671afc5c771338bde4f6ba3def2523cfc1d9df3c6e0afec52789ca97df10f304ea5ffd010ec1c27a39e3a61b9a00d6b5c9b4a79fb876e54a778afe2d2a402f31d850aac7375c79eb9c6ad316de55289c6e097daef756be93dc5ef1f9ef8f09ff636f30df5d3a552a3b71992f02bce3e1b25d51556d1f72007e84f3c798219b3e36aa3c9dfc6bf3b8a42e38eacb005470a2a5d7ae20cb3dd05479a538bdf63f897f50534c92cb4831fbc87eee1f948f25037e4b14930a57fae191735d470b85c717cbd5fb3d52ab8bc5b85bd53b9f6a72a9d8145cfa9ee36b8a96c258a68e725a812fe7e11d7e173c9349865470a4d5fbe427078ee316e0b18a875bf23efbb9026665c6f75fd4b571adf1e582b5c6c0a1d6e42e6f1bdf53c547e412a5bc5fccdd31a1e6f93c8fc173c129b53f29a27034db793daee5c3f16e0a4baf5aff67bdc72238b904d074afb1b82869bf4c48ab601649332ab4c1c8356d222d29c031e93e6994b1)
(br 102
(br 161
(pk 7 24 0x31cc7361b4d0899f5b5393c1e63c78226d91d2508e2d327933fcdf5e54d7c8b39b35315bc277f0383734bc1936975e0a1b41721b07ffe7f0daec413fcb3de3df43f7d6f3ebc92c7599ef91305038d208cf7bcc9950672fb17987f3aa8f3981d89ee96af0d7d055edca8159f4eafeaa36f35f)
(br 175
(pk 8 24 0x7faabeca3ffb14c899e414de6296fa5ff5c364e37968aa45323f5fbeb9947554b290ec1dac1493203968edac75c58652d35ef1e0d8449ebf05875bfbd2f50e53ecc77c65d490d4c6624d7c80b5ca624d4334c251f24e698386a53ef19ed636d0c0ec0d1f0656c2ebd14ead9d4fe833767d866b7541706dacffb2e71b7947a39ce70e22b4c5f9abf8476291ff4f93eeb9ae4d042bc3a7f7e710b9e4193f85148171ce2d37683c701ca0a7941a595)
(br 165
(pk 4 7 0x11f4a6f0e8ab1587f729d5b)
(br 189
(pk 8 27 0x555d81c559f1ca2a3f81cb5870d754ec2a83ee2903c2882110781e8a668eaf3df348b48bc55ea73ece811326c9ade31cc8b8de4583c189a5b7e38febc864761139a0c52af4d3f268da8eaf7b817de837f0dc0bef7109d9e8214e9d56dadae4f1501ced5b47d6b5ceabab6dd05be2fa76e2ac90aaa46e8069157fbc913f3a62ec5b0664079a36414d1ddf864c651df5e4bc271539e293c83cbd363b579ef9abf85cf78cce86daccfbf26798ab7ad33236af6ba6b1)
(br 160
(pk 5 14 0xf7c199d32a46fcf4d3df0e4518c9b5b389078129cad9bad673)
(pk 9 30 0x1f44e9ae32f8441e679dabc8b3637c118c327be7e6f21754fa2e929874949828ff09cd80c3b0df1b14146be6416f20a9c457d0508b8d059fae6b87845d7af3cccfe37bc1eaf4b13829686c763f0789a0be89cf26f0bdf9af7f10b71b153a2d83c766f20a9d5ebf7d733cc6ac74e93d7a54aaf54cabcf26bcb7d699e77ed8cad9d8a7a382a3cbc4eb030b7f7abda611d57ff5fc7f16c8a29f1d073456cb5ef83d3506794b7d6daf74e9167ebf91ee63b070d6dabe8578dff991b829bd378c19552bc3cde9a11ff1dbe9f86b2fad8456b734e88b07871151e17e383da6af1b5fa688bffd73df870fe0ca975377e2208dff8fdc4545557d6ccf0164e459ef27c72b68b5391faebf9efc5244a917b2e11f5bcf459145b1d77297298cff7c81d067bcde64a44f956c8357ca7942d954167d071301757ff7be5f075dfc82328f49414f293f795e327949a295464d74c26e21efd356cd68f1532171d97d347e2d4e9521fdf9a6bfaf34d54c63e5ccfabf8ed7ec72f8fde5479e5ae5e7fb88456b7bde547ba9bbbd91fef318d25aad72a4227937afc1e820738a6829fe4d2caabe71968545e9a36319cd4e3b3de3c9b7f3767fa5))))))
(br 82
(br 127
(pk 8 24 0x66641bd35a0c6e06874074ff121bc18238de39de64891896256fce44bf21b9dd52a59204351f0afd27b2fb21ecba956d16d2744fa259d62dc167fd65c2ac9194ec364b9a18cedae7283061db8daeb47d39e869a62d735c685e635b4830031734c44e721a0dd709418ef4c4631f0cdf92b6c76b89de717c887e31ff0de382e3cbd08bf65e1b63c7c45aa1985c368e0d4d32459085a7a5fd053fcecc4e60e478c7f727d551c340e47fe86663cb3dd2fdf3cae05c85c724783c473725952117d8592f12e1eaf23dc923b192de6ff0babce512cebc38fe0a1a04b3404f7448e75534144e727616a5b8dc3341a585ce4344d09404d63badf1)
(pk 8 29 0x3cbf8f38a3ecf91ff70697c035fa263e16ffe0756cedc6379d5ebf02e689bef8706d571835ffae2f66e7cb11f8f367f8dd1f4703badbd1b14a8ebf7b8d6092c654b13a8ec78f6f259ee349b12c389c79d73991f478c601b123f045fa3e68c652fb1b551a933923ea38379a8e517a8e731e1482bf5544a3ccf2698ddd1aaaafe59363e4136832a1371b157f2797c5e62d77748ac38d9ff05f6710b28226cf05313b7525dd1572f1f39551af987631abd1ea389829c9c506f36b2fc1d93bd0579a68abdc5c0131139e79e2ac71b37679229c452736bb3ec5133cfed0781))
(br 202
(br 137
(pk 6 14 0x1c097f27f6379346e8e3f86ea86f7fef3b5f83cab75b3e0af302d3587f12247632a3828fec3a0dacfb4b7d2a153eeaafd8ea726be9cc590501)
(pk 9 29 0x3df05215ee015f976363b1ef372cb8ecbcf582dcefdef7377d487e8fb7fd3fdeb14bc8be4f2d0fd88f3058a05262a328cbeec71b8a956d7a3b718bf3bcf30f1247a9cd6639fbdc29e6a0c7fe8597cf1fb11596053deff8f3a93f1fc8fb7898ab145a8a2cb90b1da082a3ec516898afd83f3dbb888f1497e5d541859f31174723f1e47c486613a7ff30865993c558a7f8afd14f470509cb2247678a8f54a3fad1ca2d3723eaa7c8ec1d65c2cbfc4b3336b478678fb186ba2972fd1b16866038ff8ac7606b2e968f7b9792c4b2b8fe199551e6e23d0b2d1b2a935973ed34ec140fef07f0ea251613eaa5526538145e8a22b761bbfb47ea43989acb82637456da503794373b1687f963faa3dbbdf0608e5c709f2f15449edcf796e7329c04778fe011ac597bc333762dc74192c98b31645be67d7995c8908aa9db146e735d8737bd067f57b0e3b13a24aaf35da694e4d8f6265ad5703e25a64bb3c7f855f08b5cf7aa4bb0a5e4fff587e6ce61de7c6b6f3ec7ca3b89f7dc3f0ae76cf82a78524d8a4796aaa0a0c55e6b5))
(br 192
(br 137
(pk 6 21 0x2766e9a58d63512539c991cf940fd7553dede08e6e0780d9f3c86fcc4e87de9473f35d2df6fc2c9f6bf4df7fb8e57e0fe040da385)
(br 127
(pk 9 27 0x1de59bd6fbfa05b14593330cc239f5ada185ec8d7f9edcf13623cf6eec81c3a8dcef7ac3a26c516515408b2b95aea389d12d8cccfe8db1433137bf8188ffac23b764e8bce5551ca3715baa55b77dab6892ecb47d0bffc6a11ee50ccfa6ec5133aaefb0350306f3a7d729619896731ec0fa91fb145eabe50db89d48fc6f061369828bcf772179bb152f811cbcd2eb475047262d4b7b9fc1fa7b4d344e97ba94d1fdb6b4e5a08dc9dfa0bef3c54722cf797c7b0e78b59c9f63e0f6ef7cff370ff1f9d3920cea966eeb5e712168d23e788de7417810ef559dfb29437ff225f7e67532c6b8f82c729e696114d47a3e5297868387bfeb144c5f2c8a3622a9c97543fa5d1d5b82fad799d577cad3728e75167e88f1b2cfa75167df3f59709e0a6b36ac0df5124f6413fe665985972267b70290204a6e2b72d0a9751b82c185a7f0e4b2167cd8a751b8fe20540d2c41934b7bbed684d2c7f057bae5d0c756ec0445e9aa86fae7b804bcbd4f3ce94f3278be3cf33f1ae6e3f1a62b91cb5c6fef3de3e67bcc3753cd053dce46ebd9fab5)
(pk 8 33 0x2581b9ffd6ba8e2d0f278440d373f0dd153bf44e5a9ef2baa8fa52469f9481a7f1f1960cbea522ffc5a78eb87e5aaab5c9e5f7bfde3c4b2faf2fe091f1fa0d5ef206cbea4370a723dcfdaec537a8e9d5f8455a79410bd83f65e791ef2b4d9f62ab45a6f39414d6b8455e6c4c06e1e7e5f47c5b37bdfea582957cf16a0f4f5523dc87e6c724d06023c5ef2f2ff0251c7ee21d68e8f1b00a0cbef73f91ff3)))
(pk 9 28 0x51c4c7e320c966b55e003e626646e735414e7fffd70c86e4ffa51c5c7619aa1dd786609caffde35d9ff5a61ef3bcf6bb4ca91f9934fcd5e72bf8f00d8f27abceaf3967e6b16828983f077def70504e3cf2c3829c504a72902a3d72b5fd2683fbf0892e4f1abcec3abc633b551fca725c79c5e6adff377d48d61b9b9cda636260aa397cea1aad14abce5ac53b89bcf2bf5a9e7170d63cdacb2b53fc6abd5fab4de79394b7509f3f867ca19e6576cfa74de26960aa067f8ccd23cff325f61d549ea38a46b964b9c4feb60a385b8df702fbca939322bbcd6a19ad14864b4c582653dcdd3acf9bcf296bf0156aa48d467e951ef0aaa8097d7eb561c3c475398b23f01322d0551d9f3c898a56a715fe79eee42a3b170b2ff57b4dc62d157bc2cd695b8f14b3e19a757e2d5e68f149f99504f26f81))))))
(br 95
(br 160
(br 143
(pk 7 22 0x694c7fb654a3abdab02c481ca18d57fe00e58c223ff5fca6993abc321ad344b923bee61dfed344a44a95fdae2956a3b541a9e4eb783f194d2f7b957ca7dff30f222b7db0cb59b69f2cfa199c5847e5a89cd655ff266ba6f9864cd5f)
(pk 9 26 0x12d3a5ebdc8af789806fb16bfce2775d801f7bce7beacabdb1ce9957ae41e866987fbd516c61b5b0699786fbd76d0ca967c9c00f3c4eadb0b6cecf7b4e24c865e73f33c03e6718bc830c77adb229cb4de4ff2bbde7136c4d2cfc11770453b84ca4df7105a7966a45ef76100df677aa4154985045717954edc68ebdccb444111f3ad184fbf589c5a19f7b6d1d6c65ead72ebf9c97dae2664037d9c58406ff13495f6bb6ba257f007e72b622c3af44e3f7db95b8bc69e5f415ac0d3283488775dd58c63f530fe6b97898b4ee1af787d9af54bef5ef62899dca951ad39bdc573282d786ee16c5794632f86a58edee4f71b4d8403559cbd6a66a4801889cbec4ed3db34ea9b69a01e7abdbc7f203718fb2a4cb5d2cbe532f268d0fecbf3c67ff255adb52678665936bfdc54852aa2f4c57184694403bd4f15356137c5ba9d794f2aa05a998bd5b5e86ecd55c3aacec56cbf8594c6be163bb58a55a8e93cbe532ff307))
(br 165
(pk 9 28 0x2ae0c2b1d128213e26f779bde9d33d85d68bd9e2ad8cad13e42fe90754ea732ecadf75ca1dde1d9ea900803f7153df4c2b1200a9885976e7ef3e9c92a40f89f79c9732741260d54559ddb442ddd14fa42e8e642f2a40329d6c5d93d8a3b2fabc1e2a2956b1ca7cbbfa8ea5ae5b385ef72a4830a9d15db09c64ee205b642f49e6f236fdf7e34ef4e6115fb0ecf552f8b9a444de80653ecf2f1534d7a9e6433b62ec454733de4238635369c53ff5c467c794dccdb6f107b614db34a9df8a62a62453bf089cd7b2a7d5b34da91c9d3bac238060a2e34a385bb4f5a294744caa776986af44ed3c1798719dbf28fb66f13dba29bc876bf4427f98fe5f1121e2ead378649c323433e52fc1f2cf7318a60b9956869bc473cbe2a2aa2acf191c3d7f13a24322f1a0bdfb3d442faa552a6f2fa5857e856bf4ca251ce264be177d05c3c5de787132831d9adf44ca907c782edee60a97a0186a2c558a1ff4be17e7947f731c125bcc7bd93df494fed9478e514f87a91c7f7985c2e1)
(br 180
(br 112
(br 111
(pk 7 21 0xde1e13c3e3dee2fd9c527d3db9477dd8d7a2b74cda58e6eb145e207fccff7c2f63feb3da4de551d1c52cf7dac6ba3b3fef1daeb07b5c9e111fcbea21b9d6fb719ad22170bf40cdd6963fac4ff3)
(pk 9 26 0x11e8e3b0881fe208f1ead5fb1cde7b8bf730789be90b11c2663f94f432fef64e32f13971cfc45fbc73e068977572f1d89b0b35b9256efae6cf378fdeb56992c74783ffc7317a894cc620c859bd4710bad29b4fe8c63fb3ef7967d2f9bd9f5567992548f6984d76cf84cc6155f07b14c96c6c756f984bd23c785df7587216f293c5efb0f18d5a2a5a5d651047d977d26e863b4b67978ad3f5111365fdcd97f304751ea8023b7dff14cfe6f20efd3be079f70b0fdacc2d765fa987754bf6f2fda18fd5a604225e37b25ba6cb9f6eb2d1e37e16b7e7dc76eaeb3db8533c54f7e42d471ad394f3318d7549a5aa2ef1f6e7e42ce64df31fc6325ffc784d9f697984ffc766b0bbdd4465c0fbe4b23fe9a6657e6f2b58cbacd0d06c2ca7543ad56dcf3604a62f23c1a9a64bbc723ea8be702668e7be7c377ccbb7a2c69a1afa3b47df9bce057e3ba223cfce2b9ca4735bd6a7cbb62bdd9f0bfbc832ffcc98c2de67d8f0bdd61d990b6dd7bd1d37a8aab24263219a28fd0309a3c47ff89f99e6bb3cd0b34c4cfea39efa2275fbbbc5fb5bde8f0cd8a3b325efef9357aff775a49ef7c9be6aa172fbe8fcde266319d6632b25))
(br 137
(pk 6 23 0xdebf1d8f7dfc19efa667bfdc013561d4730b29a0ce66f549ad91d1d31efda062b985d9c3cbfd367c6b64b48ec14685ddfde97f54f3fb)
(br 127
(pk 7 17 0x30f8f5ae35e89e53af4edfe1120b1c077cbf3cf120d53529835faf727b3e7dfbe54faf783f5c69b9d10dd7bcc72f5e845e6f7ad7fa88a94e69a73dec2cd6115d8b43adee30bad010d75a7f365ca94c685fe527b9738b238d4bad4e7fde8abdf550107dac78e5ef71a7bdf5fe4f3b3c740e3c5db8cd64f31c3d54d2545ea21b47)
(pk 9 37 0x105a4bed778b4eb4206fd1d34b79cc7916f75dd9dd013ba40deb179b2f75de95be55fc9e5f6b9a4a876de0ef1c4f8df87fa34fdfb1e5ac7dff0f7b8adc28c2da6836b8283deb79359bc5514fba38fa563cd27d8f7117f7b20db9454e254bcad73517e035400bef3c980261667dfae76297db18bcde7d95820f47f987608c7688cf2aa383df626bff794cd363ab47906937b958e58b4c0e1620b5ef5c4b3d10c75d7674745b9ce53ab6e9623b75b03c0944354cb38f22785a3a2d1034b6f0def2f7007cd9f69afca85e8df85bfe0b40d8a3b2f4bc6bca26837d834a95b4cc1e6f40591c5ebf94c4daf7e71fa568d3bfeb5e5ee298ad9de67db7a8affd67d8a6bac63325fc97dff6715a3829604fa15a3e73bd68e8501ebf17dd6f33bda061a737b9bdeb51d3a271e25f7587298996a00d6fbe689b1e5f7d9bad29171952f2abcea73698448f96a389bba533fd5af798e9b1e1e00bedbcafaa20d3592aa3ac2f47de8bd17d4f1ce2e31023409cd54eefde08cdbf3ecfb1bee3286abfe67998c0693bf579f61e6f06845e58f3e969e5bf93c97ee4783f0eaaf3f1027c0bde537fdf8477990b086e30cdee4f17d13f))))
(br 40
(br 210
(pk 8 24 0xbb16efbfe1d64bbbea3afe7d45b387eea59c4fa3a7fb98c8daa3a3344b381ebf61d1e2663f457faae2d7d47459d1ec2cd4d73bf849a6173478fc65f46d68e7ce7308e76750202de71f7cfa74c756043f3fddc6bb394084f9668e9a744e636a65de7d3ecb190cc161cfa82cf55b4b1547197316fbcdb6155ca73244df38dabbdb6bbebdb39871c0447b09d5efb0369bbd1d053ca891e77db36dbf4e29c3529f1d55a67bc7985b7981318de3ab4e6b7bd91f1da60b6e1aecec20e55e336efd4726c782fc725d57fa8e2d3f04f9bd47ab11ed6ef7c7c3abeeb)
(br 200
(pk 6 19 0x51e6b5cdb1fc787fee4d9284730f19fedb67dbc3b2b7790a4f3040238f6c7e2a7741ab308b986ef9f4c8773f3c9666f7ad1d79d146db7aac528ebfc28da8dbd12ad455b73)
(pk 9 28 0x27865d15e71819ab6cfb78f0c344add76c8e074c89e7e791e545bcf70a28125fb9141c172b1afd1c8f18c7ec26faaaf5fdd67999fc8255bada452765ef56dafc3971c3bd1e454efb65d04d6c58f1d56d2a23f8055b6d47ff9c0e56c0e6dd27da1aef8d465c0eb25b656c4fa8bdec3805759ef69c96bfdb078a91708eaf479ddee6f20d1190df758086deef86dcfcdb51c8a171c11ca95b5f806319bb7d9bd058587eadc27d44a0456ae92302649f414fa0a8a056f152adcb513debae9f4728033f001baea1cd2eb1fbf2f72f5af7e77aacd39dc6ac58d27cd6ab00a3db5c72eb16ccb899a1ca56c31a2aadcc392abe477b93c2f75816604ee5d7c6323bbc8a8fd5b7daaf4c1e018fdfce399263975c79765e1fddf151d94738b875804eecf11e521759cee5d7eb7bd47159a7be93df042f7bc6b7e0b6179a81654bba4d01c731fecc7fb2822666964b0b5d0e53e87e7df785384568e7192d5a436eee2661d6fc8d7c6148dba3cc631cedb51864f82afdef7303fbd29678c85d35c93b8a992f756c7705840c048a2de991eaa69e3b3da6ade78b)))
(br 70
(br 66
(pk 8 24 0x55f1e4f82eb3f740229b7a0b09ae8264e624771b2e192a4a1e2e735151c65322b7820d71e9f0a761c72f2b79e31c4da66b7ee3a862ce0e145b1eb616160a6b4dc751d5a326170479af339c40fec9cf4331d50d5ee317b08b7e77fa98a59f569dc12b39c6ac2cd62a3c9ce4a2f71a0854c82d2461d38e9e768665c8269a86326b36a8e867d663042f1ea182eaa929ac858c6c27393e2a7ff9dc6038516fde3de8ed25d923a3bbc9a53d1e3ce384dad540b9e3283d473f09b08ec14571701df78c68356b1d671ab099f1)
(pk 9 27 0x7bd051d392a7c0ee3faa3ace711da6b0827d473f09df97efa262e178aec38fce2d6699534ccabf8f348ab1d84280f4774ca2e69a5f678984d7b22e1fb791eaf474de2bf24a2af7deb86bc3c645ab67cbc811c7f88eef4759d1d1d8b42e6f0a3b91d1489e96115318de0a78bcaac106a53a2ef64ad1567da60747a2da918c7cb4f3c71decb6c0fe24f323ace4a69a64fe49d4538e59fc51d67d7631abcd6e5ea2512ef08660934282e2239335bcc2f8c54c35417bf3ceee8282f54de53b08bd5bcf099f5e584a7788c66f516175a04af118cc38e4d6f6167e39a0d5ab391dfa486bd32a79267d6c17e1734631d41477e16c38e3bcdead63e062a3a8d78ef263fbcfa6f82b520c57298ab92db72a59f56905f71c1d79ebf303724b636dfc54e20fc4adc732e29db33c5ec8e2b7d318d7e5f8f01))
(br 60
(pk 8 24 0x5a8e839b7f535ee92934fd84e22d57d540719495343b05cf37b09a755f454a75b702875b586533c67e9c6f64eed729b097b33496de14c951d8f2ff8cfad329b5c98df04bd92f66fc4e88baef6516c778d1c967bef65845292a2c124b530d1379dc97e22fd5c5fbf98467ebdf475760159f5b75e95b737dfa68de7e2fd1c7583ae3df4658e535384fc2cf36c2a08993659b6bb02b59b69bc61f98ce332d30153d7abf5535b3c0b352ce33f195df23b9cfe27f2597e767d3ebfc21cb8f24bc647afd25718aecf8bc6369afa09047642ea9e2bb0cb2c53ee7bee27be6f17f6d49a224bf42945dc8f8e949612a7d725c68333a70cb34f7852b762b087f7187587a3a2d25fd1253b05bd93e9917)
(br 50
(br 174
(pk 6 22 0xe3d217279c5fcb975ce8b67aacdec72ac2e022ac063d54a3ed9ddab9e78e80245a3b7ae3baca62a5f)
(br 235
(pk 7 17 0x2f584839e39992f447579ef47a8e822a51db2f01e699ede4b26a4e7b3e523abc63559baa38ab4e149a14deb6d477919ed3f8df94f99fb6be56898ed2cce59a5f3f194650a73078b8298b0fcc64f16ca7789bd5be3)
(pk 9 25 0x788a92d66b6f1d5b57aac3db98cdbbf25d2478edab6c39be09872f718a905560955779da18ebe241ad803bf15578652c9e7961c54bc5a98c6f5ff18eb7582c8b53099b98da97f063e7c4de7318d4e339d55f71cc78320de9cc2959a9f4779220ceffa41a6cb15be2b3e7d172f54d4453e31a97bf9384c7c2fb5a7771b6367c96bb23f9271faf6cbb38b48aefafb51613bdfa3a751dd46b695a55969acf413aa8976171971a3be220e595b45e2c90ee3f8f5fd6c7d8f179c546ac2167e3282af71b485d1d7d9c53584ee2b75da99045aa2297d325eb3a95be2f23ea6a3a7767d042bbca9b78add1e5d952f5b8cc618d3431992ba71843cb332b922f4169cee2adb51c28f29613db0bea67e475474b1761191e4ee329704c2cbedb15479ba6a42e0147668a653b6f8c41d1c28ee6d55636e3f29b098cd3b6cdd84f9d415859ff842dd6a27c78c2f03d736f8d07e24b190b840f0e571828c6ab61f79ef8ed1d149bd447e41bc499feeee67f)))
(pk 9 25 0x1dd1d9c741875b09dfb652765ca04cf01209fca7dfe53f5b8580183d5ba0ceed0349f1fbeef4c7af1bce5d8f8584554abecb98c7771c7e7357b8cee0a649f250201350c6db192a14d1c6a4e5d5bc798483ad479dc14648f79cfdc61151c831d6017d9787f69c3fe13ef6cee1d632e017d9bf185b3f4e299f877e9c7f71a0bd60bb616940875ecb9cc960b47405ff9fe64f5bb9b744ff2b56bf59ab5ef8ed77db2eaaa38b4d3bce82bbf8e4179c1653f758b31f82bb2778027f34ee68e9a7771de6f314fe5da8e8eed97e41a8eadbd3bb1709b6c3ee5f9f4734f3f558f36c9f47c429277cbd77aaceb672ceb2e008b8bd1df345ed30501c21cc056a3bc6aa647b3c2e63de8eda60580bf1559d6b6e0c9a950ef78a4abdc2bd92b6eb529968eab3a0fce3def6585faceebc4f1413bd22cd671f22d7247df164b09efc731d86eb2ceeb7b237be8569bdf1d4a7f9235166aa6eceab38d71c3563b6a3a9e20bf393689c933f1d2e099ec21475790102957ef290c9052c5a0aa2d34dbd9f5f9985a32c2a20a79778b))))))))
(br 171
(pk 0 0 0x0)
(br 160
(br 75
(br 143
(pk 6 20 0xaa11298a6635fc52699b1d8d6e7364718d5b1b560ff4ef4aad3c39a72248c7cab1dc495b27b23b977ba9512268fa744e72de13af06be89e686f8969f984ce5b6be3bb6e3a4485)
(pk 9 28 0x13413d12266a3a8f8885f2c83f49beeaf34e77f32bdacca050979be63b8d5287ef33b3dc0b5cea525da682abf786dc8899b2c559dffa0ce2262afcd344e6d4739cff771815f30ea63031f23e60608cf56d342561c9efb1a3925e786b924ba099f36eb28a686d0a9673ef1070b1d92f3e24441f2376d052df463489e387069f89fce0bf8d02510ceccfabce74b0db0fef33eeb44ab61b5312277e736e3e6daad123b7d8267d2d249d3bd7b787e8967b4d859ad5efa65bd269ad5a3edbd57b655b0f2d1229c7636829b9e0541578db8af7d6778c8cf3b7983476ee2f38a88f913699b20ab70adde7b767077b7a74486cfd5e0f3edbbabd02cfe345e36af0da3ee45d9d8a73f2d0ca6779ce1cf58207a7393eb7759de7699cce476dbad8ee8587e42da63ba9deb56e59573936ceca64e7daae241038f9adb7e666a879c9d9ff64f168bcc93b84dcf6da3e3f797eeb6bd3eea816790cd17764b97cf79ad1f533089bd44f226f326e78b40b48aa92f8769955ef3f2095dd92e26bd088ede29179e58bd774d6a668f875a940369fdafe114893d562ca6ab258695bd3af07))
(pk 9 27 0x9659c6336a271db7bee69e31f02c34d613edb8c6f724bd72b6ad5e52a0853ee921d83039ce7dcd45b7f9a09def79f6caf7cf1679aaf51698af9a157f6dc88f3c2c154cdeb7bd1f411bf6d9f7b9de26ee32416b7ba0a9f59d3aac6712b700b3fe6db23e363b1b59f264ecb3ece256e42da767deff59f63b931a6798c2f39bde7254939558d575fcdd6b97c9e961b84f38e8eef36d8fb4e9c93699f61ad3f73df9f0cbef42c266cf7e12b67630fbe246bf3323de65eb7fe9cf398cfe2b719e6fcd4ade79b6c9706b42f06624631db4cd8646bcce27be0ab6895b3de61d4d12640d32a95ce7caac1df4cc9527c805568932c88e4c644fd9ef6f56d7d520fd0bcad8b9e6a77cd55ee7f2d68fafe79ed934ecad8d5136ca7ecd756c34032ca62a55be31b6f3327114afefaa3a60d4f07156de548b8cc97d59f66b488055b6986aaaac9e53af07))
(pk 9 30 0x3de7bfdd768fa59925a72a4a69d517a59922824afe5f14a3aca19c2cd34b67c222fd8c452a57f954a6b34c3c1eef5d58f9adfde9665a767cf7e162b0432cb7ba0cec38a0aefcc369eeaf0ff58eae10e27b990ce7c36e120a29ac551d30f9aec18cc9a784d75e198b53085b0fbc4dee531497d1d3896ab3a4b44216648a83272ab1abda71d805853a8ea9454d6e6fa11f7be8e16d9159e77494541e3b417d23ea2db3dfde2acfa0c5a92a749dfa32bbb0bccc9acac6653df05128ecb3ddef0786a94d61117ad053e81bf5562cbde8f9ef4cd5b8e2d4753a965f352d8c4c57553e9d8779e4b6534f6de6052a7d8247ca713bcd6706dd6a4abc8a8b449cc55858b5044dc9078ecca7767be9b34ca91b43332aab23ab62af7176f18f1f553de17d161725155ea5049279acc234def75fc535f34afe1e29208de1ff439236e3981358a74f67bc48aab1aadbeed9ef2fe355516ad914becfbddf45c0a22d283c2e542a41299747)))))))))
(br 98
(br 156
(br 194
(br 117
(pk 7 26 0x67f88cbb971327aac58457f29828db8c4ea23f92f4aac375e5f53e3ec092b9ba112705d2ebfb8ca64da21dd791aa82fa61593e595f565f6231ceca664b8dfc8660969b3cbeab27a3d5ea66f732b0f69a632eaf2f89d9eaba53fc3601b1237a9ffdaa545a6829945ffa4d96844d45b3ca926373284e84d61b115148aa8cb5e87)
(pk 9 31 0x108a9bc8d5a9d719523657f476159bd0e1d9397d5eaaf75120b9152150efa843f71c477de3a7b42b51e58a3fd528bcfbda113a8daabdd2f3c05af51392f89c65aa54a94726c545e054252bb455573cc74e024e4970749fc368f51315790bd74c8310c79691e4388f54849c68f753c692e5c19c290eed7167c2b8276aec5a05f77d29fa3b1d5a316f1668d44569bd0e467dacd8fa41d85512f94c6c4ecf2a55a6f4ea3a2ba734e6f478da131c43ea56a1cde2d34f44fe1c6845a56f57b97ca67b34e55a59e472c7a95d39a278762fa5beb5cbc9ed2215df29956986ef6d7e7c2ade18bb57a8b69b5da4e73f4437fb28d2934760ee8c97dc158bf25f72618c95ec7be78ac1162ed3b75cf1d2479a9a68e35a9f2a216f69852ce267b516937840a856f2949b5d8a11234746e2d02ff8062136164fe21d7637e17b814c6584ef6165c665aa4b49554171cfae40b4717))
(br 218
(br 143
(pk 8 20 0x7245c4aada64b868373c3f3dd287e5a53e0223fa2f01708fcc22d1a634fccf0a617b4e87ff7b4a915e7fea7aa2ddc1a8c3f6276b9bd0ae16e7c19dd4482da4915eaee3f6785a679fa0e9f0dba329f35e0d88cf830698bb5122f7a96d507f2ebc012cfee05e13bba7692b1eefe1125de578809e2a96b9ba78bbd9e1ad25245a560d77007a67a91bb7dc7b678acfc2a75d12178d69a12245b313b845a4a969a45e22b21eecd)
(pk 8 28 0x3bb3e6eb8ca91b91cd679ae84ed0a3dc19cd44a5af390ac54690ed2776777893cdd0afd95244d782fa67dc88892ba545c6726a1d7ec4c15c6ab1ab5cc5f4ab1a727ae796743b4e0984f62bee615e9ea7e21174748b7b153ff48a61f9ed5ee62a1761225def51227fa6158bfa68465518306dab2d3f97a5e292034b148ddea8e8b4691ad485a8585fe1fa795ea3ee2bfde447bd7979a6ff7b2f9c97a542d3b18bd5ae3f175d9ed0fa545fe9609217b89bb98ba97a8c0c185ab508777b3b4e19b631de9f197789ded3820fe5b090e0941b4ddb9f545110a8cd232d118520d9cb3b169cb38b7e8da13cb5f4c4fc3b95e128bd585ef8a52a6e985b9e0d4395748a6e5bcd215d185d123dcd2249abd445f423af687fc222bbdeb47))
(br 226
(br 137
(pk 7 22 0x112639d8a675589fe2244857d845894c572a5477d6391938c6ad7a23d24f71b4cbe44eb84614a8be26fa54823ae7d3b14ca919066f48a2d56c70a1f829bd340a548e949aca05551d97d07ee6ba68484ed7317d2fe9a10294af637a1438775ecab9)
(br 167
(pk 8 28 0xa66c8e7b6b952f725cdd6819cc00c690e639ca0d3262c3ad5e6a41a5e17f941a89fb3cabd02e44ee9925a11bbb5e94772f96369bc151235062dc77a9890e46eec3acc93749779522b9daebe5d6ee8ecc5ae4e6972fa67d25cbed751c224eb972f2a20caa245e1511224ec0dfe452a576e38764ed769a98826a4a643a251e1d6f772ed37f528bcc96da2a21c40e2c54ab4a4a3bb5cc2b4a5fe7b19feca4489206f177444638d44bd5da2f6da7336e1e26dfd5f405a7fb4ec7347bdd4a291786d834e919ed2ce5d4d1664a9f6253efb0bd08fdfe290ee8608123f3b7685f1244952d2b)
(br 117
(pk 7 25 0x1ee4f6384da955a95a6aa7b05517d234b3290ed2ed5fd16895e89e418293d537a89d5b8e2a6a9cca5bd1cf49dded0ae24ad1dff452ab55ff17fbd4494d4ba60077ac4681acaa5489222a46b6300efef2837fcbfa789e5a55fd89ef60d3b1ee3ae24bfe9af3fcbb7de331cab3b299a79899254a243ad4ad35f)
(br 172
(pk 6 16 0x4d5223e3449f6ee95629ecd78f028ac4ebc439d94426148fb40d467b2a4892aadd39f4ef2d135fa65555f64ba44f70ebc5d4966776399fffc223272b5ee1a0a8913b9)
(br 174
(pk 2 1 0x515)
(br 92
(pk 5 20 0x48844b7606bd0d29f754fb15431577636a25da0121da7f09ddf155986b4ef)
(br 82
(pk 6 23 0xdac7bac76065d8a46ea3aa824e6c221891ebd4737b2b10ba8f6870312beebbb148710e39ca08da7ba7cc7778a7f09dfda61ad)
(pk 9 29 0xee2d0b6a9ef4fa259f17889ffbd029a14fc73275c5b94f850ef352a31314652d1efba15cdaee7d37718a505d7139bdf6af7a82fd720c2bec7f57bd5ba053769f1edd75a120c243dcb188efbaf53e9b8c4fe53e1453846cbfaa8e206210a2bb146e6f298f6ef7ca817b155b1c97772f5ed7f05a833b2163bc57f62fda2c120b50ebb8e88a662bdd178b624af0b704a138a3c15c6897b9afdd4615084b4512d9dc23fb8c59149d5eeabed0243729af454ca1131d4f93ca6e5dddffdd0da5e23297aaac687a96bbaa8fe62a7c52e30d1dc5462a9211b5eb0605f71660863f4d9102aaf5224b4a7c5b846d18d10b7b7030d9832047a604a6369c65b918a89709f125085b8d18120cb71c2d2f29247221be0c5bb64357643d750f4d92ce74f5c0ddc833db8468377302f5281109d93d448eeaafb2ada64a25e2c581bb7a931cb2154d40b6393d222752bed3a6f78824b709e3471c6420586a448dda2f78a24b73f9b73e8da5337a1cac7bb11523b0d616da25fba5f181a39f231530a24e532782b5cae4454aaebdddf51e53e3bed1ed0ee61b3446d137a9842487ad))))))))
(br 186
(pk 9 33 0x1ba11ab7ba5e52fb3cc925c4b9238db497d87fdd8bcbd27a2fea4405d295434849c8bc723d4504f4ad170fc3dfb061e96c54eed4c31fbb05cb67a8b6da9139a8bccc0b62bb5a446735a4245b485d0e40c2f0833d768bc0b461a7240c874e116247a4bbb6da72e616cf485dde23243fa494df4ad369492470fcf66da7155ccbd52b3eb453117fb143f3694964dd63ecc8bb76b8f60117458b6f162478fc9167d5017a42e5321cc74c1fe7acedb58e7b474d3d22a530ba4420706a4840e24ee731b5de0aaf41636425485df6891f8458e698fd4c56a487419427da1d7d39805ddb8c20722266719fc966e48c19f92f3e0d074127b1b5dcfbbd679c8bade57db5eac59225ac481a64b97378455a7d46092ccadc60fd5693123253d73a9440d27d16c46f3b95109c7545c276b8abeb3c2283478244b059ebb72d)
(br 179
(pk 2 1 0xb2d)
(br 188
(pk 7 23 0x2d426b563dd39afe459a8cbbb44faa04bbc11af043aa6aeb8b304eb3639ce7748b8e63af887bb16a05171d90f122ae130d10eded06ed1b4bfaa9fa597c352b414d20f1c36b08adbcfe02c4d1e44e47ad3)
(br 210
(br 224
(pk 9 27 0x675bec6c479d934ee3f1ce6f08a92f2aab5c4fcf0251706e6a74aa2ec92ceca613769cbd961b0ba93ee61358905c6c9c96ab22244ff4fea5ee72eb3365470ec96897b99d67e9e71ff2cf30dd61b170466e39c1da7b970938d95adc7fcb3e9693a12f70f4ec2e0886d3f6b8987e2e461d845c6cf4d59da77d975a27a1ceac9106fb8e7324b30eea9061fc7b0a6cb05b84b473a90e51dcc2dcd4648b8f643fa7cac2b10aa556087696369da5af53ec1c7154ec6e96f725a0cc2553f2dc706f84b713f4c9ac71731c9c54c102d8f13c45f5aeff37b158a085b0631ce720cdaaa461b4b73643b57a6f691d439f5847fea560455ea54d16d8877dac7910e8231b4a6a505ee36426485d55c904bd1a51351d8f7edaf057f734bac4fadc706b1c9c821dd5721bbdd8e4f89069cbec9e23c716d9d60882dfe916a43f945c88cda7b27bfcde9)
(pk 9 30 0x59acb9b2720b24a8afa83165d0e3e62475ff0dddb847fe75e903acd51e461b568e7845996e3143c4a4f99d6a3e911965a71550fb69d4c25ee97787f12fa4e54ac58dd0209575b9717939f259c3dbac3a7abbb3b2b3913f5052d471b527db6c18457aa52376be8bd67211b4add48ad2b830fea043f89f1e9674383a41fa96777d24c2d201a92db5f62f27a0c4eb3bb7076e38927891d54232b6484772e04aceba49db835f31633eb32abdbb47e0a0751884da69ea5b6a3a1ab10add43bf569c1603ba5b6c897a5b36e3bc2df3aca06a3b0341899d3e02c8b49f21db6afe5e9a8b7a45efb528853c424e27e7824b570a121df5cb828dcf6bd17d32ce3f1b91909d47a2c8acc08826cb33a8afd437473b2479ea466c5969d473a8ac766f799981213689a1d0fc991a8ec28a364ef339847f5a309d8f4c0bd48a502cf4d0bb4e7f0d85cea3bc6d302548da74844e76338ac178e379fe551342ed3f474ffcf8dfea45d13fcdcf638c6cb25eb9c885ae654b3daf4e45c628f4b1385f3c36ba9185642277dfd412d))
(pk 9 29 0x12ce452dd0123ffc0b39b3c6d59cef6bb48b6fb0d45ffba2752a0c65dcb8bdb69920582e4182d54a08d8da962f517241264bba139bb692565f678aaa4f6e90d48b8f52b9713e98dd2bceeb794b55051e2ad7cb1ccbcacef1553f4c965b3fd44d9a71655cf145fc93c2eeecf1fbb45b3e4c91fc4d2d45a06272b39bf972e2f16cf95263be59a3a77709db9de220a9235a9dd0e8b327591cdd47a5bb8b342c91dcfc77830d55b42523bfb683d967a5a953af5a0dcbd24ac7f2d0dafb10b7012aaa3dd5e9cd359eee01108b95e9e1aaa9d857162ecbc4f0b8ec22548bd9eedda50e0511b49c23aceea4152c27dadd0d24c093ddd967dd69678bcef76a2f1c8b22d1d1c2d57857fb90d5050dafa8ee37d47b49a83f95978cbbbb4d89062549dbb5d81be82e63dd1645b6248059e0bc4b4b4eb3639cedc71fa9231c2555851e206cf009cc2d598accb8ef1ba387397c903a2d6944b1d16de2cc0758e65d47511b5082e8c6f0775c8a9f))))))))
(br 120
(br 210
(br 137
(pk 8 30 0xb3976c3d28955b0c976161998619a74fc7ac73bb3c92c74ec0874a144dbf6177381f849d95c29429d8d67c89c5028ae0323a373b99c91aa057d6f02b58c3fa1bfcebf8e9dd8a846f21368c3422b6bb15858cecf8dd1d7ad6856e3f6f3602ad4bb1fc9109638446d123d3efaab4f50f20dbc399ab4da048330a37420386dad9d0ec4ed3719f6c7379b448441267321b4fa1e36c561a3)
(br 151
(br 167
(pk 7 30 0x1f4895fbd9f5bde5176458e647a5681a9f31539d9d6773240372e1116cbbdd6b7374a962c6d273271ba539cddd60de3a92e5cdd5e952d22df6cbf1e531c9c2254b5bb14a0512ae73254a3ddfc5989a5bbf6bfa8bb41c2734a24434b8fb073cb7e027dbb46ddb66e92ebac227c98f9c65176fd12cfae762805e741006673c7b2f31d9e891f8d8d)
(pk 9 24 0x90bd0a0ef3fd8da7356a74fb1bedd27c80f7e423d9cddcdea263879cd95c9dcb93c970624e6fca139a97a1e1b4441b5e776fc5f80dcc270d0709c2f5fa16f60af9e0d01efda5129bdfcbcff49e4b85ef61b2795b82f945ff976306c997ff54e70dded253e9b591cfa348414370f2712f47ecfc13a74bb5332a41e279b5e9f9ed5e2f3cb7ed6e4bd29251fc737b0d216ad619f7daf521678bd9f474de639b6a86d5467681875a999bc1e355fc486feda4eea7ca96c64ecf1b4de7d9d0db8e138514f95f40c36a533f1d567e55d333520f4738bfb569bca95592e1e552f2a89d08a9af1a6a9be24c99e3dfa14a909e759f1bbd49e3ce0ac52bb792e77088df1d53e1b7b294031b67bcec547485b3e6faa4167e931cda1b02c19902d10065293b3cfcaa1a072f06bba362f7a80726016784316da46cb353e2f5ebd595446dbfdb))
(br 95
(br 167
(pk 8 27 0xad7d277e3f1fce2db1901d7e332fda608bdbf2a6a181f8a010fd8b8e41751740ef95c44ba594265ff634efa74c4c7ee98b1e9bb916c72715ba0a3acf8482de9abd8e910d44b5fa0413fa376ce0919099f81d476a187f8603a2dccadf522c9c4f8bffb0ac45923d8660e16152239177f3b46b8c82f60d322f523f61e5fc497b1d195881e03fc856c76bb4cc9578fe6e80c5482e78a93e89c1d1d0895a35a6bf2f)
(pk 9 28 0xfa3efd1fd06db7749df8eee627475864f088e3a2355a6735fbb449f5b684fad2338793bda3be78821e87b5c1c227b448fec30a3e81c3d54c4239ded44bfc33f1ec67af38c671f98b4d569d1f5c7b2ed742890fc6bd4c81e8909034fc1ec527aa8fe2ecc8647ed61ffb421b8c5dd10987f3f46230866b7529214f2c74c341555fa3a7642381e645e657b0b37b131941ed8640eb89ad8a42929d4fa69a33d29fb390589167b6c60e96a3d599f46425b620bd856183dc2d3ab39d4bb1fdde2738bf770886abc1ec318f4ffd2176ab47732673e85ec715cc9f46865d934cf401e79f6b5251cce3da7d134608a1578f77e7d13db065cf0cfaad8e85e0f0a5f83cce77b0903f8387afc5751210d3fd973df1ed6a7bf5a7640203e986b0769a4aee8eaffd7ec0103ca47fa03faa24fb8e4603ccbd81fae6077f04745e787d53e1eed63b8db183a4a7647f67850bcfaca89049a87e2bbf006a82b99338771b4432cf620cd122b994035eafd5434ecd787a11e3a278ced84ffa850b))
(br 102
(pk 8 27 0x3d8ce1fd09d5677ab3e3d9c53a8c6dbf718db988ab2646e33a93c34c43aa1eeb3e3f3609b59180c425734cbd253e87867650fe3f3a8bc220971b3ed2467b496ae1302588fc7ab38da2f15dc6654941ed2cfd7853ed8d7e8b2316e0e6be983c9bdf0cef57b0fe5cef7a43407b4a32169cd09d9d85b3e697bec2d56c72136c10fe4eaec5d9e8b68733bbe9ac0c650e8b731558bbb3d1108e346ab10d5c349ba6355535b0b0fe7b339566d82af67f1419d4608aefae67d6f06cd9734fecd704d32ae0eca9a4c6d718ce71a773e67dcc57b5bd8b5638e68ab39f8f62dc6a82362083978690a77e9ea6b0db753aa2de3ca3fa089da67b0b726c1260e8b1b3bb72b10076993d14c4855719fec859cd459f378499)
(br 172
(pk 9 24 0xbf94fab5e78b099bce3de9aec09f13ad1fcdb87a5dd5c3f764ad5fe787fda1f867322382a20e0ae4df70328c74d9726b3b14bb67d3a468a6cbfd3ebd9e53ddfc16ee36ba75f65b6abd8e0f3401899b1d4f77e02fd61a160aee32ddbc1b0796e05af0380726ca03cd5f9f80704afcfd67794de0b44faa31d1b43a03c36f493d0f4c9c4af4b8a487c59ec04931b49e9d7951f67b5cf61b6bcd39a8e9d96db8cd93a04c489d267ecf7d057183c470f6fc19c28253a7b1b4e5ea8cbb54608cc1f879ac6762b3d5426018330f03d5b853ec128e9efb4aac5a2e34484e7419d680e8583252680635a3e9d12e0367847552632bd934aa7e326d09bb6095a699c515183359c0a131d033933d1b51d3cb46fc26339ba36824658a4f7be7943d7f3dc5f027d96981d50c23afe33b3d5636e4d4b824a7cb7364a2b31fc7b55928bb120464a5b12f5e1fbb21f85209973)
(pk 8 25 0x67b6c19834dfa607bf7761106667264f2951f7d038502eb8df8aaf17f2242869fa2c67475670f398141e8c4619c8d9fdb05827d06933982f6811eed5e82f65784e3f27b5d8aed42cf905180e1419a164bf020683cfc6d8a36b4d1d769ec27057e42c3a4e87e351d6bd1ab30c42c0a4bab59f074062667646386fa89066de72e6c0a59fce0e81cf6ac6f4ed135d5e672b7d4e664f51351553cf04834e763946fcab159e847fb4d))))))
(br 186
(br 101
(pk 8 26 0x15b4aa93c0e54a94be113cefaab824cad355038b86d325db1452ad3ec742a8e521474fa658aaddb0ae6cfa7229190f025f6757e44d118a333368442ca15d5a7a72204698f87814a4118e9c919864563fab4da1b694b85b8575a2908df91fa24c2aa5ce4f9214499af3b8142e8c0a43c34298976368cab4d336aa5f0cb28a51a528781eca2d6ab63418c98a2c1a6d3a5f069e7d2629144aaecf2fa99b6c0e764c3b0dad33d6c6a73881b0c4738455e6b3b37e19554b865dcfa3d14aa89ca6d33edc9d3895c9844d6928284d9465b1a124a29310504d13f)
(br 189
(pk 8 24 0x8f8d277211ec1578bc3d1a7b116b91d232710f9da6651dcad3fa147c417731329d26171b4191a7e5298afed62f208684cee88ee3f2928c74411a8c2f7b0bebea99e2b690d5257391fbd6bbca232769bce4f329b15a69bded86e655e545e88892888bcac2f32d379c3c009e9dc7773112b99f37a3e62c4e1da11f66251336539c864454421b9e39886b4ac458fcec5efc8fb3c3485048bd2db0b851948b0efeb4dae32d781346fcaf46018cbda053d2bf3f0fcadaec5bfaf44e1e078ecbc4b83ddb1d0fc628b495ec03db098766ed33eebbb44ef58a54508352f654ae700c8554ec5c11ce1e3b618980615c5e4e138fb5d443f65216d85c28c4ba8ebb49f9e3df3f051dc4e766da8b0f22fb53a02a1c32bc987744a23b3d10809907)
(br 211
(pk 9 26 0x2fb6c85db8e329f8fa3f1b7d98316d69909324b572ae527d42c0b670c99c0e72dc27443f1706cfc2e1a2a8c36859f8e32ed67d454ad0314b0c34c9e397c9e0f1b2afcb8c9fa2c79cf47f1b39bd0996e270b8aaec531b53a5a975128ad491fc29d5f0377474e62f86b6dae33994560888c68ed5e0f267334c9cd78252af73c54371767c5a93ad6cf8ce72ee62a64ed3e49d42cf1385c428b5e83c52db329f84e6485833f7c8b737ac57e9da1707c76b43b9333d08c5ef8531a7f7953a1b97b633f056c356a2cba6748ee760dd424d9e271bb04e4762fdb150e691339f1cc5c82db4611ed952a31daa09cbc22a50c9d86748ad3a35eabe8bd085cbe088869573e78163a6bf687f0f1f75c2e272fa32934454a090948ee0b5e0e1950674e50639371bba59f39a88a4c58b37250b63274f4fc3f413f803ad45b93772095a7e52099f97ffa13826b67fdf36fd61864cfd9f2339691da09b47250a139e3a2a2117bf)
(br 233
(pk 8 27 0x6b8d32f1f87b3cba638edc80ebe7357886ae6956c495a8e97df47a547e423face1fc18d9d749499cc5e2fdecdc0f170d03ceec31e990c899d82fb59ccbd884c84266fda1b950dc87159f295b60f461fafc84ef441f9783d9e731b4be2a14b387fddaa9cd22d31240bce190a4290abc1e5f1cc5d861dc49dd3abf0251866885512aa377d3ba757e46ba3dbb54748ee7d42239d73b0b4eb65c3414bda2c52ea24999c2ab11cfe995f97c2e33865f5ec7321ed62b3e192a1f9d86f1d0483f328ed128855ed187e4750abc33991d9cc5512150b)
(pk 9 30 0x5672ee639c49901f6c529d0bafc8241bf2655ddd863682b0776c743409572aba768bfdb828903c2abd191d0485e66898632a25d362b44cee09579589d5454838a77e3bbe436268db684e8848fb6e81fb23b43c650453e813a068e90bc6c85221f20277c70de96de98560d03051b6c9eed1dd7ce2279b0b8d0d8caf5a4539c81840f6cf9a51b54e76791b497eeb0a5baf4c253be38b9cbd4aa66399cedcd3894541dcff1cacdb5485f20712081827b1d8d8abb45e298ac28770646569f8da222f8e4bd4ad71498e6e89b2e224ada75ae6678fc1e2a2f3b828246df46d474e71f0a62276f491572a3b7949e36898fcbecf47da57aba52b6d047e8f8aca511b95fcc92eba4a8d697c2741d215a982a4222369e8ddd3fb23db0dae322607c582e41324e195febc5fc9a122ce6765fc1e1733866885f1f6931c2ebecf0cb491abc4cbe655d07eec5484d476c9e27578ec1e3217692a85da469a574fa322fc8fe7)))))
(br 218
(br 174
(pk 9 23 0xadd23632774a9a826135e0f179f67e31019a62c3f411a85efef40919df6a613cdd5f989ab797b4a191c6eceb7db5cc8a9a8bc172d87e522ee92b62fbb16a0d35efc2e0d2a6f21351787e3653698b7702b7f449a856fde531916787e694e8bd4a2a643faf4743f7b14c1ba54acf26099ecb68b3129c1091c26f636c8e89528bddd3e4a6af21bf04cc8efa512e46f19739918bd52fc17dfb5ca94cad8bdb04ddd16b56da7cbba5d56b0c854a2f11704adf945bd2738cb97ee25f96d0b94e69c456a8db3c1d278bdfcbe9c85c65df655b4c4aaf94d16d7746eed94fce0522d27f493c34f91aabd441a4c84fbfe4918e916c4917deda4890d50d609c75726e79ae5e3b84f493c840fdb710c1196d8cb9c40ff281e2e45df97e6a0d2f531c42e794f61ea53ab6c85045fe707)
(pk 9 27 0x9700265ca9093cac1970954fbecd6d89065c22abdd532cb81290333c1c83156b8b7b629eda5fe75832fb61d36d93e1301d19ecde32a39cbdf28da722a36ee6249d97777427c408e7eb22b037520e8a412b3ab4732b41a4f9bc12c5889aaad03824bd3f9b7040c2a0973475f45312157708aef81c56eea4fc88f91fcad3510308a2d9214ee7064fe0fe64aa9f07a6c4856220ab8df64e7cb92e2d94daf165781715ce6017f317f60e1aae86daa60a8eb6dae36a664f0095857122a15112f0286cabe8a46f568b9ddc8722a4f6bb1476c3474e622089fc5b044acee9144e7f761fc5d9fb1cea4861d5911bcacc803f46f1587d5cbd2bd346a4b195a2416316ce7bb0dbd501ce497a7d7ea490e51177e40c3bdb2985bdb407fdb3dae4f1b1510329a464faafa40103bb67264b97049bd23e7))
(br 226
(br 174
(pk 8 26 0x549a8b822ddfc9bd88e73ce238a86ab4263571f6e911e19dae332d784d54fb35cc826d7a9bc46ad2749d105d37b1feb8d862e80dae65d27152a08d46d179c8517ef6a50685511edcb5c576cab97ee45e291ab5d12f3a457c2f62098aeda0b5d081e915ea751235029555579c54a2f217a8da9e132ebcee3bfaa866af389665fc3f4aae11fd1a4dc30b5372f3f9a5028ee1e9e134234dfc52bb1549d10bd89457c77369f8f50f638a757394492e4227d28ce52d78ee5e9a277ed68ca1cfd092de1dc68bd129d4590a96a8f6541ac4c87ab7996bbdf3d9dce67acd1e8341cc57f1497c48cd4498ebe64715e5c281e6e3d9f81e1a8c7baa23bf17)
(br 222
(pk 8 26 0x25df67cabcf653639a70c14127be7a5f22c7b127d01fca847b2a7209878fb267ea5179c485867244afa0857b62ffa49fae08951b43b03b6dae646521231907a245c0903a25ccfe2b7e8997f2b0ff121fca8dade0f67c846fe0f2119074127898292bfb25d0db951780e533b20dc90713d48bbb4f6329d1ba8aae0f1d8a7f646af278bce4ad8931d5a4706528ac44548bdf6c355cfcfbfb2057c98e6d0ac3b077336c22569f02d4beae566f5cedb2f9529a5d393e54948a2daed23577)
(br 102
(pk 7 25 0x1da886732fa727ddb2fdef1c5455d25a8ac84f5c78e5d85025750c290934bb22af40d6d0acb6950e4f8cb8297d0a49e38bb415f3e96d31ccb8d348d5922b5737bec86d2812dc1fc7aa53a8ad5cdb84e449173)
(br 104
(pk 6 14 0x5424fe2fdfa9f2ffe82ee21fc127e5fd9db687f0a84afcec97f4fd6d244bf3fb6d55ccb83fe953eb39675a912e21fb6465db685eb49193e07)
(br 240
(pk 7 22 0xdb1b203aae4efe3b5a8bd04bd9fa3dbe99d759b66dc65c55c062f41c301df518db707b39dd36950ca42682598cb6c3b42c562cccef5378cbd680a647e19c5ceea2db7347be6703949e82567d61acc54e9150ca4fe136c9342c600eae740fd8b3bac1a6da7f1cc75f9097e7f17becb4993224595)
(br 216
(pk 7 19 0xa67e4945c9726aa51632a097c5fae738ef295ea209416bd50bc34e4766f320bafc07794fc5bab4e5ae32d901d5a03925217952241c5997ea76c14f1de5489b27b7520fb683414c759d5cab94cb66d94ca817d7166345984a23db459d6a2c2ee9f16ee5cebb63698eecbd62d4af9ceeaf49efb47c5e53197d91b716eab975e51589)
(pk 9 29 0x11df7aa88995af426174d05a7d861f899938935729f1ec8a2560a196f3e9a8bd5ac3598b336e555257fa46322029d85cbf2aed8ada55a2f411dc77d4a72536d8ac87e93c0a2e32232a94c9be8a6767e0b82898fc87293da40ea0476482a6ad61fd814fb3f5ecb64752520a3d8a677ce4b2e0eb4858c4213322955028bb6c293f7dd5e9f076154a7642e6dc291e83a72076f01dea42f8d6baaeecf9c6194a082bce6cdca53e0d753dd29f230bd688f5de7159bcda7d14fa80f0ae338f0c9bb63382e0376afcca25c841304ab9920eb40a260d3b193683f17c031a6a174d3bbb6b9cdb2f34c7c364a4ace32ba244baf42e3b6947c3c618a60c40a981e11efc619f8c904812e70a7b0bbd646f5078ef81edcfda54d8a7b1905cce4efed8409b4176c867ee9f108287e4c89d8c929b8bed6366887704db10e199c2053bea863719fba726185f031b2121034f8ac831b4d9ad190cd5c2ec68f5aeb9c1717d515ab504a4cb9fc0940a4716569ea88164a192242b78b3857202fddb716a73eab3c7)))))))
(br 202
(br 174
(pk 8 20 0x27a2d5ebf8bc02370780f273f5f836641e2e890d5744f174dd04b0cc8dc0317dbd7e1b8bd51126aaa0f578dc02295bcf509398bccafc37865405fba6e93e9402d72fa0be8dc145f9e1aabf48377f9eeb485e6828132bfaa260a13423762c5e621bc731d553d476c7da1556d80626a24151360f578027e16cedcb6988dffc85bd29a1b21c717f9e2d34d2ba0ab9c02a52f49717516ba08bfff37eed67aa9889e5e3dd7908434b5707)
(br 222
(pk 7 24 0x766f72e502bd08f16ab804a495363c8e26c5b23a3abd55dae1e6bdfc1182459bfb01ee72f8bc0703fba4f1036b886ae7537584ea613af907495ff1c01af16a21c71500a92ab8bc0107cf1941e8b1b77f2e5c121113a093d9e53152bc972794c559eba35d2131f8a5573b75ea3a503126903abc034d6795711411b1788173)
(br 216
(pk 8 26 0x33daefe4c4222f2810767b7dbf6b8ca683c1df647d83b6cdb8251b3b72a9aaf45f944ec9a2e4f07b1fbb167757b572a9dcc759a6b3c975cebe3ba086dc6eefe59e4b87707baa4b1c9f1655ab8dd32e1971b01006941e412f0c7aad759a2c6d491035fed98e128b30ba928232db6783c9e2f1b776e4e774458d93affed5e5f17a3be76e09557197639c77cf733ec6b356dae725d4917906fdb6ea557845572a67abd742dc45848a844bed74742b548ee7ae751078b5118caec6d4aa25e55af24b8eb3131b7ce24a35bedcaacc42326c5ea4b1c4c599fbec83d9e206bf4d89)
(pk 8 25 0x1f64524255497377ec958ed8e71796a0ca1619ba3b07b3e2e76ebacba1dabcd6ae1b477ca4a941e2612a046ffa01e7f094b69a054252d99229081fd983294fb3490eb533079db8058e73745e5022ccb664975759971f65cefc323f0d7ef52618f6140a3f322cfe81e67047690ce083fc19b46fcf86e89e70fcdd0ffce327f09de7d255375df459300341aa5f578bc1eee1bc4eaa686b12fabf8bde75df197458a4ee14e7d283783462cc2e320f010374ec023351149dcfe4f067575df6931259f4590310abcbfe935e6a2c4e5541a514a4e6a13dce13eda0b878dd2f0061288354273b5783eae27ae7cf07288ee7edb0fd08a9f504746516f0ce2e03e186ba43b5982e6dbfc7))))
(br 102
(pk 0 0 0x0)
(br 171
(pk 2 1 0x2115)
(br 228
(pk 7 26 0xc33fd6932785d8e705d1b5c266426b509eda1fcac06d6b0fccdf7a4071fc6577c7a5ab48ac5e156720c7f1e8b759d77c6cf6e392a61c746515c0385198da083346494ac327a4119d20cddb814673e4136f0e8975d9c5d90c75661ce39bc2fea4742dc2fac4632b782a08f46715bed4a2da6df38bbeecfb128b)
(br 194
(pk 9 31 0x82598e21facd17f45997a3a079250b4f82ee44d23db5ecad3686e72e12932e7294694d3a2f1510918ad513025ec655297dc8579728b8e92045c8df9e26fb19716754431dab9f7afb6131fd78267630cddf504846d16d7d81fe98efa4a82276b8ac659e2dafb2661ed9a5c88c5c0ac0645415789daecf702fb3d898c9e8b691df3381ee42e140e85c0e9d8374cda7cad050904eb5bdea133da6a88ce764275ac308a424c45323dbbd6ed3d8cb8b2fea5f6bae50cbe19b73496a48e55cabed8251edfba132fe1a7e5f1790919c8dd728ce21349f83d9db3495f0cd2db820ef6f1492829958a32e2e1fba9eea981a7eaa2f211977504e5b62da6d3f8140a34cfb9d3a2f550669df5029b8135a0ba30e664b8cb251951d26930cec2ec51e9adf43ab3c70c85db25d7fc7411783cdbe053a2a8b7231c6c551646e42400f1cdc73fcb3adc6fb0eb4d06ccf2e3f3d43f42458245429183ce5cdd1d170345c6e622f0ebdb41a856da784673b67a8b89a8d51da3408e030aa2fb414d0786afb2a8b25d3ba46da1d6758d48fd341e2a7b1b71b6f4bba7a0d45c1e828e89b3d345b3e404db4af7cbf91743d348402a226f54107d3)
(pk 5 12 0x1ad6ab7bb67b8cdfa4f92eeae371b3d83c8c5c598fe17730040f899a7241d673bbdb))))))))))
(br 174
(br 102
(br 210
(br 164
(pk 8 24 0x229e555462f3d93c65f49a33ea550dab8ef7bb13ec9e076885d56571199c5a91976f5832a86cb25e284cf58362a757e754b5d1064df4219c45720cf68d2cdeff55d819f92c62f60ae67d43063f67b4899869097633b6dd447f29ff77ab6c5b504ea078bdecf5c524fb8a59e8c41e31bf8bd9ed73ec697ff53ec6e238f90d6db4a7aae7a9eea8abd50feadfca6a12dc19cf42667f16e77ab68de269633ea131335036d87a1bef81e8a35b139e1)
(pk 8 28 0xc27ca0c7ef52ffdd32423bdab349ab5db68470d97bca39a5bf2e9894509a4c80b2155c89fce1c1c997d272305213a9c5052d5e1ad2de5f83c5d9e10dfaf46c97316793d17b6098ce854442baf527b15fe05d0a29c85bab9a6088dec421a6482fb67aacbc5fc175e5fd57c386d7190a2c347e09231e9c4cabf2442eab8b5324cab80c3e4db04ff42c7a9971afda46d1096e82deaf08c9d16d8644f873754513db031fdeec2ff16d05eaf2a948286fd2c4bbf1725c5eab86b3d879a07bf45aaef935d2599cbf373ed5c01d10ce284dc42633bd8287fea7aa292c7ed381d451a3e57ee47c8835033f621b31185bdc1899bfc6f0a725b93a4f69d70fd062705311ab0ea2846f1899f78f))
(br 218
(pk 9 30 0x28161235110afd868bdf278aeff11931767ea05ee0f411908e61190930b78842b970ccd40a8c78e22f73162141615510e47351189b08fcfe3bc2f07611fce635392f9b8454696ea178137d0a3242a20e22d571bdc453f0d4eade14c78037327c0b55a58d0849e2807149c94ae28dae6b7aa357b17e844ec7fd1372ebfb0b1555e66339cc23bbaf7cea6f369c9459767301b1e1b14d18b1c853782445933397c29114dc146c25132c526bdad40f0a9f754cb3db68f1c668fcfb216527b8fc8c0635853ef0e4ea2cdd72ec5278bdb64561c3331ab64f637496a925ee97e5bc23583a71228160a4ade26be47e6f374641e96db17cb707ea027f66bb5e93e55655d7bdc5e14becf4e81aca2e5d8d833ee297d4b732306cd7d48b29a101d34863d7e7d86efca66f678bc9e33f5b9a41d7ff46a21ca3426e25f3dc644c17fc0bf5b83cb3f0579632ff3297c6ce6095f9fc578cb637d9bd4abf8d9f89afcbe0921628ce9286412964386a81fd54fc2e355df07b1465226c35b9913aa9617053386f0e34c5cd06a583c6414d0311d4c13323f7db8d617e8ab7d52afed3a7792de08e53616e5d4a6f67d7e9abe57fbe6d5d)
(br 226
(pk 9 31 0xb80fc22f052a6f73fc73b702555db4d1f68dee72f2a99b16377676fa41ff2ede5eb6c75a3c5ee3a085c4e01a69cb40c57ba21c0c031e9f5343add3ab40c5e3a886216edc7bd97047d2232b81ab53767597eef10e28570e20efceaa65fbe84b848dbdd3a97a3452ceb338f7041511c1d1eed8674783c345e29447bf72047429102738ae753891b7934f6f76db8d4cd058730ee4a64f16b55cb905dd051b9bca83cd3f661c52aebdfe2cbf88349f3d01f16357bdfd8a0ae5b6fbe3b71a84e0a5aac1e2deae5f03caf7b3fc991885bd2c573085c2427ef9ef89fb85e3f7b90c78857caaca820b7faf7cfb0f2fb0e0b9304a08500ed527d5d72a45167647784b15b18b36f4eb09d45e834799f50bc7e01bf9415fd7adb2f908697bf6d7192ab562117620d0bb0585d4a099fd7923f609990febfdc725419cce1c269dbdaa02cf4133fbf1bc3c2961d2379f453ea916923092fe69cb9ee674b217fb5c4c29871941bd4eaf719c8c157e7d9ad25f8f5d)
(br 202
(pk 9 32 0xda3c54072adfc552c636051b440b09ccbf94f748a0b8fc9e2ab5104d9edf4524e20a33709c0ed71621050901d72bbc8b1ba7e5e2115351bb5e1b4c28715ef81b26ed5c3fe529140ee33255961ffd0db781e977f04701636df161f8cce83faabf03fbe7d1976e0cd5fb3eafe2a8b32b153a36f7c12719bc0efac8eaf32990b78fee8de26f7c125283230d9aabf2fbdf458a51e578491a0c4c6eb9d7f71bd801a2cc81dee966f5fd7e469a5a864b741c111e035785f5036dfbee2cf6d71ae90cf2f324f210baac3217aacfcc5f72100ebcbe28848068b3784ea9b627a9b6f546d34d6e714d03a3c5b6b828da46854e71562c66f4595e2a360f7766f45a24e1c4be48521fc188bc96c865941d3e4c399af15cca11d7f3e5ee277d95e6700d565f0ce78d91717daeaf279baa3984a4a0490fd6901c3c5532f72a1fb8918d7db40b3245e93eee9f2cf2137587150a4587f3334365ccd7beda52d9f25e7a697c321ede19c6c4e2a32d38470dafe7f09ad5f4be0f052ab75a534da2339b4e6f133921433ee963ea775b899923fa59c5a73f18be9487fea098f5d)
(pk 7 20 0x23c8c6dec070b1623aa23e2cfdfec50982a11ed44dd620531326c6a2bf217d09bbc6717cb2fe55db051a04a6c6aa8cda051ecc63c1e239c6462346de5c8269075f868dbf60d00cdd7d8a8bcde07530f74e5f29436eb97c975fc0597abd2da43454262757a5b3c1cabafe625faa2153049a57a17bf5d)))))
(br 78
(br 194
(pk 9 24 0x6109216db4e3d724295b5195b4668ab4f619fc26a0bda0d7b55617693f1b6c92f0d73d9119bfec9b70639751bd2cf6c2f520b4abc65c93b861ea342f1ab69a556173f7de39ea3f27af505c96da45a4f62f1bbb48e2c170c9062e96378500c7a2f41477d9ec9aab6b102e6a367b41834fcc35e04f69d42aad393141be9de370bbd55664fa1746cf5d30d2d22db7d8ce5d3d925c22aebc5ec4961bed721fa36786748f70462db8e884c3da54326440b17af4ea0e8dce442545b0de78eb058fea71a4a654747e376117aa0fc365829229d4f63834cba41a962e6c61b34055d0f1365b1435186f1d3e9229fea55c10cb0f69da7bd5b4b0e8838141785e49d4d28a011b196781e1a5d164f6179026f619226cc7454e9f803f73de3a4b3382f1546cf2fa3b346dfd61cc423804e236cf358fc34be843f19ed13c8c913f3aa0d8e42097f22163fcf18b9f58f)
(br 210
(br 233
(pk 7 18 0xf5516d8244eabf3f84a3a5127dcd3b587972b60c72db461701c345e820f55c1afbe5c6e6bc793c6f72752f6255e14a2d37e670c58df9ea242af61c6a7fd55fce307cb03e24bf83e6913a476a2ba97fbf0b9f91e0f2ffedae6d93aa8ceaf61c828f9a4bc2177b)
(br 77
(pk 7 31 0xde84ef0ba756a0769cd62ddefb0cc3cf91417626576993087a686ba46efa82734748caaf64d8f13c0ea24eba4ca2f7b9098665a7615284fff173df0922e082e8361f52af397724d697b0a21ad1c615f60bb7909cd3aad55ab08f4df922ed30c17df01386ad694f1a4de113c0577cc2b50da3c02f61aa28f6d2db37140c0ec3b130e0c42ff1713cbb3bc2edb753f)
(pk 9 24 0x7e57bd87e23b3db61776a2d7398508866a3c07e11a10ffd134e7c8ec123d540ebbe39d68b2d3cb1ee0c0e8a0785a4fb2c975604aac281d6141b7922ff8905e6993d51221c20496a14c37e37c1a3c0b860545568164a47a0c12071b4ebd55abffa4eb992d868ccf0555bd7b4fb0cb4d55fa3d2dfef648b488b3a1bbe47b1730c4cdde198267f5efcb25b63830370abc9e8f078257769ac3a46249d6f3fce73491f1ea5fa71b7a59c8bc2ab4893536efd8755224f6f55fd5a47ee0544e7cfb5593d0864126c7d85cf0cb984ff5ed032e7dc7215fe09216c67bbbd7e3962bd817b708bf8b0d13b3c89bd3bb4f3972f3f9352bf0e7bbfdb19891bd485226c267540f36cd9559706216967cd59a57ec3a45546bf630f48ade5bee11b66e49f913e51437ed2adbcfcb70163272db694b3bdd405823e91b5eafea5359a7dd1d0bbebd4ea3abd8422e4e51ab3ed1867b4ab06e90b90bb5a74489c285ea5311b0baac873d87d7)))
(br 96
(pk 6 20 0x17cb20a10cbfefbf23d02f68db3c8d447b3f725a7379ef85d9e01724e467199619e2c9b05b645)
(br 226
(pk 9 25 0x39fa4d44869c853febc0a7fbee1aff088c090a7b3394fa89c5871446af489bc34e2960aff61f71a4ee85fa6e3fd8604fdf7d74a7c0e841506a6e5dd2ab719ca0856dac5217fa5bdcae01cdebf479cd574a755a8296c521236b2ae967bf5029fe426060e652efe8dc8c1244956a749af6aabf078b8542b349bf7b4308d17621ef9feaa9f72ec7c2071649163fab4e422bfb8e7dabd0c467c22da829a1a316f6382457cfab506fa18be90838cecf9ecd69df4b1adbda744b1deaed39224deab458477b9517851f2f7e3ce31ca5fbf44c84282151ea27b555f25836fe234d449577b61cba0d1987beaed3fe7485c7f4ed0dab2aebc7afbe7b06c7d53df171ed22fb6203d6a324e3e87a6aaabd84c2f6a2fb77f9f7d49a842f7e0b71aaf0ba4cf48bc11e441b8e7d8b25c844e9e0683d077ac7214885c4e9ad2bf178ddc41a89245082f7e625d5f3f)
(pk 9 24 0x1b42053b5ed1ec3bdc021af0ce87f3f51638bb35e3c1e9a46212abf3736d1264f8846ffc8f7c24636fe42a571fa89bb1607f55065f19d7e8e91e18c3868455de07aabfcf6f74758748479fcb1bdf5561296aedb51d516db97c027b9633e0a847e2e0cdca4f0dd2cfbaa7e7be546e850ae90b82ed2570fdf585da1719217bed712210517a58074faf47864dcbe058201b11062ca75348fc32d5f607806af19373f049bc2e2a16473338a0dd48fc12bf477dc7b824c8744d96172162954a9bd1d461523ed274961717dda6f0081d0a751dff7d0ce28adf0c6c95074421384429676cdcf84254335e17d64472fa1d693781dfeaf0a23aa23c536cd8dbd8e89450944c80f9e0774e2fe140ba7211ee8e1944a3173a6d8061a360532c47b03ae97c077b91a3afaa3da0d1705e43f42783ae97cafbf95bf6e2fcb0dc278b0797efc2f80c680317d57b80132468f5f9866dc4aaf603b113df632768789cba42cf03efcbfadc5d6187f9d6f3fab)))))
(br 72
(br 186
(pk 8 27 0x42c8434d970a4c5b427ef84c665f5ca42c419cccef10869c93fa2d7fc26ff339e86e852dc5902948148dbc1ec8442cfd4a7b758be59cc8f2fe5b5c671504e7e1eff1cafef6008d0fd9ce4272db360cff45a93ed34c18b0ef7d6d85da62cf6736c9da1a3f90b0859ea3378ce0967ce4e6835a3d87a154fc744b0d058b3d991182d73a0c48e727cc589cdefb7fb3ef7415798ea61a2a1e85d0917542aab9ef38cb4e6d03fafaa1921d7392f8685c3f3603e7b1066a81cf62a4637b4c785c846c17bf2741a3d6f0b9def7c8597ee67d371767f05fdc590f7ecfa523bd082747b49bd5e6d19cb850cafffc31320e14829fb26d92fc6dec5542e597ebe7e4b1b0d0555cf5d)
(br 80
(pk 7 17 0x3ffa29991f1f08dafb30bdc1a7ee34ebef4984afd27b25a1049f65cae83fc2e32eb42f77df68842de99a679bd06754748cf63536dd29a5429152c54ef13474975a36816fb00e9ce5d1e0727b4b1c8eb246c46f642fbdb1b706c7ce93e89)
(br 218
(br 140
(pk 8 23 0x90f33ffa2a949e2f0a229f87f5405d2f61ddb3e4a163c26ef22e0ca5723b32c4204b4a3c2fac2922ba80783bb41d1329a6d3e2bbfcbb4b29f8f048b3ee2fe173fbf188d96d035407172f8ecdf8ce0bff8f7f417c2ab8571b8484dc91eef23e5b9872f63f5f909cc5914f84852fb4efa8c056b2115c7332ed06f74b7f82e7e4605b79daf7eb4bf11a157b4e324f1fc21f7c27fe7c2377b995658af4f912bc65bc961427b982a5bdf08e5f388cef71cccb4e1b471e6d)
(pk 8 21 0xa7c4b8650be8987e2e75127f4854139a3a46057b34b9451b40747a084c151e7eff34990fc66a88581dec2a8401e9f438442376aa78e5c52dd0d19e5852df82a33ef6b90fc84d28acfa0ce4ef4bad8b0647f97f686a146741134e91d46750cbda28ad19cebe66fa0bb0a29180ef60ebd6410b161f8520e5f4741d5d6339f6f6c085d8c8d4f68bb6e3db9117eb966ebf37552162a4d1719fc29b2cc243b6e0f0d4546cc88d7e5719cad55fb06f845534687e8b190dcabfc4cd925f972f534aa429e2bda109fb786ebdb9294de14361a11cbf1f1200634e49e96369143faf56a94aa42cae093791a2c6cf3a2d0a0922a519149cc786e36ed33b1))
(br 180
(pk 6 21 0x10e13995322ba3d34c7af1ed19bc4d7e8e9345d6ccb0d4548f4f4752ddb98e350a1f8570a248de3530d563e99153ebaca6ad)
(pk 9 31 0x1ec2f4780f35b6d2af0797e5b3db6e3561dae450deae365790a799e0245f685ea507a3a3682bf1b7ec4254553f10bdf089e15f6579b99eab1e190f2a9b0dd84abbee7c02460a547b953d8490645959a4d6f1eb64abd73e95d910b869caeb1a42cbb514bfb25f44e7e75419179f7b88bd214ef3b4843a82052a1323d09b41aaaad8e815ec1a04a08dc5908a82f54be3e63d5a693f2b7ccd18bc5d684650446146d36e3dc9161cc7a3578c90b3e479c851fe85bc7f02e3a3ac083380b017be726f8b0cf8556586c4b610545b5d08b94bda461f9b8e4bd04fb1e3d8e4290a0edb104d099f2c966f3219358fd1cafa3389abf09d4171569463dcda1e37108fc8fb43a9945348fd4a2a0f2332be85c240cda5bc29552c147ef60b8c9d23f579ed5a422f1ec1658381a7eaacf56b3ef7230fd897c778a9b3d824678f5df382ac254c97d908dd87016c6abe83d8e9a1fc787ede82db30c744c8c2a145d176ae95f9f6d316176a8572ad74d416dafc50316c7964789eaba52cdec71aa0b6cdb2217390d56c9f)))))
(br 112
(pk 0 0 0x0)
(br 96
(br 218
(pk 8 26 0x9e34a3d6a72173643f8baa0bdfbff48dc9717a95874d7f296173977605efe2cbeab96c5edfa980b6297c5226de47854e5cc8be2e0b140f5272e12b3d96dfa8e435b68f53dad51d1b52d05a4d7a3541a129ea71178b53fbf17ab57a9bc55346e3c8f3c7b7bb0fd16f5db93e776ed6da3779eeb17ba5542e52bc7bb47417bf378b5554616d96f5891a464bf3f2d9de293258704a47d5ceed4c45f3912450e88d7fd488fed6c9a76c720b11b78dee3278472fa4faaebf0c96c8aeebed12097d4fe05399bd35dd82452bf61de25308144a817a915eb5d2fe1b5d27b8cbdc8e694b9409922f7da4f9f217f762d97a11ca62f25e24734a00fd5873d4a9a8170a3f258d4129f46f14740a8ac50a48e8853da322ed5cd2d907)
(br 226
(pk 8 24 0x1afb154795ef54795e542ef292ea5aa3da797a537a98ff6c50f007b663cd04e252cfc5e2a6eea40ae4205748dda05368171ba5bd4fc6df7269a4fe88739619bb48cd6651646d42ced4b6c82f8a1f9185c14e4478a9d278a954da77a5e9c137f03dbc2ec3346a29d6c6720a8f3783a5ca1210c131af717afc55551e6fdb024ae3b38a4792e6868066f0bfa84fb4a4090672cf5294e8998e8c6d69e08f63db91939a9f0e6ba6e39a213820b9ed1864f1db368779ed074a746e8b20dfc8fb4ce1e85dee2f5f9ecbf3f768fe71d12ed9a825d5f)
(pk 8 24 0x2ab93786aa91e9dfe8ed1bac9e37aeb3f151b8de646a078b86441996f4e8f44f3ff51bcc7327f0e4c829b67f1e72e0df5fb01601072fe2647cb0fdbd257691e8cbef55df3afd121316a6d4b7faae450088b37a3d1ed8b5eedea3ffd5b269552ec4813464f7f8cfa504ab2f4e0dda727da02c4bce45edb90fc0b6910ba25102cdc8f4d776f61bb4838e6aa6d11e077333802142c8cf2cc88fdb34f7e078e8bfcd69dcba749e0f19628d9edea36a24e4f5aa2fe223dec15b6f7776d23d9b8363a9ad391d8908a17b4455d174ce2263b44ff05733c42e7e62b7814ba3db9261229)))
(br 152
(pk 7 25 0xaff4672f8ddee5a89d058a01d4401b78d04a0930648385139c93d88dfea04a2484e64f5233613199d02cd0ce629af6639c97834a8bed71b0d1902fb91bd49d7b8f10885cdf9452ce51e5126f75f85c55cbd68a7d1b3e3dc790d510986528b2792c36a80356ee30a73dee21627d2f3d84713c9cbf5f192f3cd06993f)
(br 92
(pk 6 15 0x4d194792cf66d04b3cbf2c4c2e9a55ce83c64849e7e9292ca82e3f15d1e32f1151b4c428fa57157b8ca0976c5236f25a6d1)
(br 62
(pk 7 19 0x7172e8841c5ecf558ba346fc75797d1e140a33ea19c5310c85d7e8b14b1c5b9bcd82e77a74c57eaafac5730cd13dd5afa9d3e97d09eaf626c882574e27a990ae4c47aed585226facbdb45d0da11725a250eb197d788fe5d1a48b3c2eaf627e195167b9)
(pk 9 26 0xf54f0b8da6f194880467410487ffcb171d9f399f428c719d08241eaf1ba0a333dc86d89436908fc9903c07327d42369a1b4ab1d7e82050925a31304cfc1fd0804da0a622e7d1b44d8ffcc89f5cf523971a82c519c652d5b4e5f6db4c4ba2b561b3e9fa24c40708e76e8b04a2484ec851b46ec3f884b3ff504afc677d0ce76f0187f5e14fbeb1b43692f0c1233bec6e01628c09f87e8c4f3913cffd4368b986ec98712619ee39ccc7673868dbb685f1ff5236c539919763681608aafc7a408273f3ce6dad0945972ac4bea53e448c919a052a75312788bb1455e39b82ee47bdd814c79646826db561962c522cdc466c37fe447ee192a7205155fbdc5c7af6a5c7558a555ef84e3c5e0f398dcde097aabd7ef7116639b4ec8248bfa8c89424f13c357ebfa9f5d06af8bfea627e1b4ce279757e26462ed5989c8cef6776558a053ce858af5321b47ec53d93be25d3746e322f458f7ddcd268cc15a83be58caac6d628de447ac7048643f96096283a62b2e1fcd1bdcd1)))))))))
(br 194
(br 112
(pk 0 0 0x0)
(br 210
(br 78
(pk 6 27 0x27fbcba6bdc6762a8b634e915a505da3219f50fe4a196f0b20b45908efff2aece0b20b1ecb25d69da1fd596b0d1d)
(br 66
(pk 6 17 0x14e783833f0fe891a59066d20fd42cbbdd488ba4450be9c36d3eeb8e01e92c4c72661884a75229eda5868e8b46ddb0b2c9)
(br 60
(pk 7 26 0xaa054b9a6cb80cc401fd26a2bfc59cec8f377d56dcc4ba724cd97351692dc6ed5516995fe0a85b0d1d06ad3b0dda9b8e6d1d45cc706cd4eb8d544497ea09ba8eaf5232efd9884801852da3d806fb628257f25485d2dd5ea46c316e3a9264b6d2fe0b7d59da46a36e0e18d591a8b0d8a9ab399555045a45697bbfd1d4b1b4bade8b)
(br 54
(pk 8 27 0x2aec53bd9f51cf6ca623b2bc299d635d029a11e0c6d03765e5a4a05a2c13755ca4556a5805f4c457425d31f0c99d45e76462f6aaad417d2acda6cbcb768164ac3696758175b49a62cf8dc621af334dd972ebed1b47596928168b1d47ea24556a5be98a12eb0c7518ecba0ab5f55776b4b3ad540b496b69a04d9750307b22319765d8e19a6868474590c183d5741119886a8824ae691f4940cfbc311f572f5b95ae476436ba8653f7d69db6d2cf6ba6bb4f423828168b495c642858ab1a02bab908e05a2cbaed0ea150b8cdbc30acfb8e8c46a067799c0a5b4133d81fe66c54b4958184fbe96aad3bad27a3a9b71cba2dd86059330ed4511da756bccc5bb0cba92b3ad1605be51d)
(pk 9 27 0x5df099641d475edd72e39da716b6711749444fa740ba16f10bb269d65c3f2d7b83486599ceef339c2e72968cd26d0d956348cab39171ce7bec37e7ae9a7622ac6ed99ce8516178da1b54321e9b48df4859faec38d7621e8d25d1664909581a62713db5eadc6af6783c369911c79566e1eb9459675d2142c1eccd831d959cef0573f1b95a8f2ae8a34942390c1bdcadc31abb5168ea8198e73b4b2ff0b32c6d3b3ea4b05d3f232139ebc1eaaa2718505e4ee4fa34c72dab7aa690c1b4f5216736885e9c6702b78761a2e2b45956c0b8c590feb4844be1c19561a2ddb694d7a915d4f6813d42edb1f23a8b857b65a804c5c61456ff55a30f1dc64f7d67a742e77b6cda0ba30ee6a3a5b446794e4f50ca59edda3b04898ecbdc28ae1df5335064d368b400c5cb69c85a327b394b4e92fd46d42dd71c190b9767b13c77a8eb5433471d4e3b89061722ad4452b61a3a69368ea0ad28ef84ab7ec3d11a28da8b5caad2eb0d451d3398ff4750517bfc6555f51d169ec6d5cac345b4ed933)))))
(br 216
(pk 7 30 0x2ec0e466f10277a58b42afd9fa8e36b3e0aa73b1dee343f270b525d70fcc892b1e49f79e539c9988ca9473791828240e8f5dab08e4b908bfeb067acd04b8bb25d054a3775bab0f1c542aba6211e9f025ea3b08eab83c037d8ce25d14b332e0dad4409d951c6d0482d1691)
(br 228
(pk 7 24 0xef119458f56d38d59dd4d24590f65c491b5eb060b7a95599720d087fed2ad667d91e181d7ab0deee51d2ac2fd5be8ab49565a8cab7b799bb47f150f39cb2411b1d8f6410265cf7ab1d566e436e851d0abc719c860c65b632e9ab38040b69769b4db1fe18e7d4f4a48fe1f975b92a465cabaa559b8db837ed3485da1ec9e9668ef24bbe3681d75228b)
(br 78
(pk 8 30 0x2f7b69418ecf596d3bee394b3a33bec1255fb88deec42375721fb7b0d9f18756722ca0a6beddd48a755b48affa208dd71df6ada62f52d7683fab31c8a077a9b8243d2d5e66b94c0866d8d67228b690b19c57038269f115198f8655d6d2afecabe33d7b428fc80f7e4fc5a1d0aeeb618b60c129db85b06e3b63237e5577753af335ca4506517d44b0515513be0f4e5d7da2a45a46a2e41d0a292d58b5eeeec18477f8a9cbb5e66b95eaa065d662f54b55d65c5d6020e9cb0ddddb18bd525b39ea0b489970f44583c9212ea2d1d)
(br 72
(pk 8 26 0x1d48f73d0f44e8c641e895251514e762096b7151b5631cfb89211ec45b539d9e1715ab67dc491fcae0f436ad34671b581799865ee50dae4721d01d36a11ca288c267fda1b4c5bccefa322f1fbd6cf216fb0c5f66fab2ad4e7aba48abfc0b1a354dea41ed59fc31ab7d9b4ea7ccc9642d34435ca230ebb46e35c36ad570746efb718eae4a3f680c3d452eb0b7575e0f52d342f8e3add62dd47197fae522be98a107fed237fae7039ce90a298daea2d1d)
(br 36
(pk 7 31 0x17585b2323a8775806e81751025032cb8b2e24bccc5b6185df4c0b872bed8e78efe3a2c7f02d2224b56c3217ad5b5e66b948a2d1b4176c007567e72fa9a1756d02d22d32c1300bb4c9c48c2efa3f16828169156d76817125e66b97a9258da1d474baf5)
(br 60
(pk 8 28 0x511c519aefb150d8367a685dfefa55b6cb451754251ed61a69bdaed2e32162cdd6a49ec12ab311bf0dfefa7d072aeb69569b1e141f6103493d3d8b6ad258318857f836ea840dfb2b85bd433ec40e18463b4b0780319c1956f6797eb0dfe439ce543ed18a5956408c70dfe2b90bb4fe7e8e81faad5b3d3465c8148816d2a8659737ab6acedb7d619b40e552465deb7137d04dd600e9242c2d9a6f144dbab019ed37dc7b152e45afa5e1ba9f4d56e55fd9b68f620a6c7528b6ac4ed20315c68161d9e36ed6e9afb3f03d0afb2337babfc6df45a266284d3dac3adb85b055d29f29f8242cdeff169de8a59cd5160da2e09f5)
(br 252
(pk 7 21 0x6d1f829183c4e5f678a93ae4d73129abc5576ae0d72aae3945293da00b1c5463497998aecf5ca4555c3bed3ddc974fe0f333fa28cbae5c7421b51dff5188daed04b89259d751d1b719d355ab948af577975e9)
(br 264
(pk 9 28 0x281897ab7a8a06539c264bb14273976ac9e7e5253d901c970d5d62de75837e94977b0e292eee3e787f343f051b7619bd1d7aa6848a98633ac6bed54848a8b477cac4553774545c068ff4915b3d72981379185c597aad6ae52575bec973d94907aa7cefa48cbaa1ba8efb9452468ce36b942e43343d543ab87aa48b60737a8e2cbfc3d9457ae38734e7fa61ae57696afa457998dbba945975ea468e98849573ac51c478e17835ca457aaafb687bd596ddaa86eeaae452ea2dea129edc4502b9598e36ace58a369751643065d734c7779565f3961d368a3af5b3b11d84725c1eff3bc649e312bb15f41ae4622eb943f45076365f750f4fefab9544c50857da315d0b654453976e787a7b9ac3b0f4e12eaefe5da7a3b3953e36bd41607aeaa4e398120d49228dbea3a2a846d45b0cc76d22228fe77ae52d5d49ce9)
(br 276
(pk 8 28 0x1d4a92bacb50ba3be1e80e2d8562d8fc3fad625494923c73e94963a728e2b3cc8e2dae6ac32e860c96c44d67302ea58a2acf210f64e47b2db0631392ac290bb4c9d4cd20416c2b3d69c65d34860cc0ace6d0c554fd4a31f7391567a250387a2ad396cedeac2dbba2acf32e4306ea537b4087bc4902e4672548dc7b28a16a23ab3d7d2988d142e0b67ac4433436f69408badd4cb8fe5432da3b9996f4f87265c848d490bdca0db8f861970b6aafb4d00c5e2a1eca9f1fc590225b62db4846de0d7291512bba1d9ca5aeba48dbb61e8febace7497516191faae45f5)
(br 18
(pk 8 30 0x1b6b14393d17d9e169ecde96723756dc4091dfa7d675df3bc6da4ba93a932e29f1642fd49df75ba9f45bc3c7230961725c645b0f481b138c659e4f0bd511e285a0a6e178fd8f252a1d24e30b5600aa534a4fd9cb97bd64958f54591b725ddd1ec8ac1bccd72bb4840692d892e6668954716d8f5706429aed79985cc0a4ab947f16da7c8a56016ac695754aa975248a67b92338df6c3a211c55fe29283c75142317da9245618a9cbd8b46ddb0f465c168b2e8b520cb236917d52276e9)
(br 172
(pk 4 11 0xa48dc7f7124477c9b15146dc595d672b95fe07)
(br 152
(pk 6 19 0x8a07db588765b44a0de31b397db3c558f5636eeec183d3739a48670ca48ea3a9fcf45ec551d5a322afa8e8b57298b0d08da8b)
(br 202
(pk 0 0 0x0)
(br 82
(pk 5 20 0x2d39c56c58a479b40a6e11c54f67306f335ca392a4f41027a843bed22a2ca3aea3af5)
(br 92
(pk 6 21 0x65892cfd8a7a2acf16dab0f6547197832a9c8967a351b89231d1b0219b94728a051ff68390ff2dd71c0a8a1e96a8a8efa8e8dab955a62845784abac3)
(br 212
(pk 4 4 0xdc2cfad3e3f524f46d)
(br 97
(pk 4 9 0xde7ec31ae3397da8e2a5d)
(br 137
(pk 6 18 0xc3317d8d1b2307914e5fef72ea2c8535ea08183228b54fba9df8e2dc5903f0c2ca8103b3acedc02627f15)
(pk 9 27 0xc77be2baae4f1b98ed49de27018db82b83d9ef52183279de3bd6e2da63b7bfc2761d9e4f37a5c75256457f855eca68164aeacfec33a925c7207f7af52a7c810fe371dad5d5878e4b2171bec8a368fdeaef4d3209e391a3af520dde4f0fc9fb68a9bce53a1212dd71c4605757060c6ae0c8167b48e36efb379cccc72da6b7f88cc775276e894591bd59fc3fdec9f8c4ce0ecfe68f57572cf84c1556125248ef9daacab464f15006ef392afa9475165d7aad4f6e008570ab373f604548692c5769cb892753ea0aeac25e66b94a7d15165d06e1acb8de1f87e1b65bae392f3e4b0a71849579e4bd0311a6fd90a160b63b1b834eaabaeb53e1fd812ae1bbaf5281bb71c63d483dab3157b3ad877746dc147f2043ae384a7539e50263b0d5a4532b8dda6246e811a046dd4f96d20d6a6b74f379f8c4a4aeb19d4f8ea85d48472a9dbb5878e31d03258c60dda4fe32adeaa066405b625655a325c560c6cc7cf2acce42548246dd72914de9af5db466119f8da0ea858676c8eaa1f9baeb04dd69f3d919b6807d5ea1baaa46db566d7ae38c48d55d02c537b3c125d3bd1243f63f521baeae43f4f71)))))))))))))))))))))
(br 180
(br 78
(br 226
(br 163
(pk 6 23 0x7dbda45e551d7ed708b142e789257b16b9bfc73bf85b2c5434c3ae92e72224abdddf50cb78ce7ae107e5b9dd1f68cad8eeed22d3fd1023799caf693ad1ce669c7633d9cfa5d51f085)
(pk 9 24 0x777e98cd69278d6aec3a3e5f1da758aaa75568a660eb54869951c672f9ae0a737b092fad5ffd5bee7a8efc20a73da1da69686e7a9ae97f753e1dc19ef34eec599f11569cc5a72c3960ed55574cc8f61f0c05c32b876ca6f4b2a43b7339a2461d82bed3e8d41ae70b9c9520a8f4da666529a11573134dfca7eead39bdf1683ad22115e93ceebc372afea5d3bca386ad0c4c9685a84cff69ee2d1dab4ed2dc2a9de7dae4f47da474b92f0cf630e5a7f399df84cf8c95bdbf47d7b46512f844c77d7195af46a5d2be3e2f93d5a3416d78cd50ec4ba7a6e1047ecfc4f7dae72a522f2af56769df4bec3b5d1f53e734d47852f1d48ce61728ed91eece091ce4a12feab39cdddf69ebf432e4dead1dd15abc34d66fcfa6be82e857f2168f93c7b9927a59c9bca94957f214b8977b3eeb7c239be91e91bcae2f46bdd05e1df27a441af774812e60d557d3471a747f749e11ddd8ed22223d8771e964f19d873dff728f5e3db93790991fee10a54cfb5cca1ac21fe19557be217f0e898574f67533fee5585da519dd1696ad26e16b48477d1de39f5c67bf50fd3554bac93490b9bf))
(br 210
(br 163
(pk 7 27 0x1a16e3f46751d9ea3abbe6f23b250efb40893cebdda7c6fad3ec59b255e44bf732b08e4b9746c8dba3a7b769cd7592e11c027c9a88cb416cb33ae73cb87014ff0b5c796ae36e048124be902c5bf95ce361719ee9de8352987d49a68e63ce817b49df556876f525d861d8aeeb3f0ecd737c3cd)
(br 171
(pk 6 19 0x46f53d47584f936413e6cd2e7dd1ec470de4a4bff1f4dcb4f772ab0d8b9229a84a23f6f0f9733b)
(br 187
(pk 8 26 0x2aecf808e1cfbca6f32b5c2e67fd6a8777a8f82f35065d3a919577761734cd2f4edc67e28a37f847119fbd86a15a108ec7fb3176e132975866f2106bb4bac33f23697d719f6f3405b704e771be8afd49b160c9fc7caa548d68975aaeb916f294a977193dfec31691de984c2c5daa3857c33a85bead730cedc2d27537a6ff9941a2662d733dce675c530fd233091bdb891637740b9585a6a8f9a66b1c727974a685dafdd2aaa6fe0cc2b422ba68cee33ab3e37fb82e8c118e91f5487eca0ff0a6d105ce47611f51ef5c3b2abdb0b99160495844b4c37d0ec578535a5ae172ac12dffe5ccc3f71a949efaeedf6421a8e8ef3c2d374f787)
(pk 8 20 0x31fbbf68b488777f0cc7cc7d739a664f152bfaac0efb5c9e3497dd00cd61c9767908edaead11299a3dccf7353bb7a211d9697a8f952bfa449755de51d9cb0e9a0ae99fd93f40c3d444eca9aa15952ad76995ae727dcd41985cc2b1a4f08af5adc5b5e1a9b7033c22d15d541cd3ebc34fcbd1ce1cf2333d08147f2255617762e0bfd8a948fb9f71f245bcfaaa1ae35fce3ad1bd89ec33da05539c849767af5162db48e9d0bb1f0876d542752d10b7333fbb2a8efecac8f0b92ee5d7a779d423a3afb274eceeae8ac3b61ad3edddab92e8e08d7cda5))))
(br 96
(pk 1 0 0x17)
(br 94
(pk 5 19 0x32731196b3dc959da5f4edd9f2eb0eee8d53585ee12e7ee31b737a6beb3ec32d06c7)
(br 202
(pk 9 29 0x778491e8c3f961ad149415c25cff573f4745416e7e8c775463845ed6ea660f153da3a1fa34d4bd432a92ea048f04e91c4bf521d8ce962ed7c3ffb0612e3c6e3b45a69f8ce381fcfffcf61334633a3c55842b351daf0ff48c377ce83f96f5048bbb39ea4384edc57510af1df730e76b8cca4633a89cb847aad6e9a0f6963a5ca6fa76eb51efea3e9d897ab230b9fa752cd3851d6f06b85da309d8aecf0ba69958e091ba752fd48d068e9df9f3b43efab0eaeedc2d2467ba391e3505bd5dfec323af044cb8552e30c5babc64a83dae8921ae923da7dc1a95693125d16434cca040f21df83c73bb2f05d6708ecf19613ef4bdfa3855f82e96553b1bb3e25f4954a95417b41a85af28ceafdcc0ef3e6e80557da219667fd1b8778e8fa957efb3d8ab214bd13ec18fa85188e68374d402a57dd539bea8a3ca6c71faac6e094c98ecf8cfe3e10ccd2ebbf1ce3ca75e2141ba97a91b4e570ae23c57b48f96af0d5cd1d4d0268e7c8c8f4d579f8b5832befcaf32e5630a11fc332cc46e73474f6fb2310b3f9d2d)
(pk 7 27 0x11d5986557338f4a5c095a5c96736e0733f0bbe9f276fadca65035672f7776a38dba69be58f7dd15662929c4125ad2faf7768d5dd1b74d37e7c877c299526e875a99bca4b93c845d1f4792eac451ed6ea862af7cdea7c2f0d27befe9562e732b2973caf329b5761c73ee8d4fa163024db8507b573bfd47316e10b47b06c7))))))
(br 112
(pk 0 0 0x0)
(br 110
(pk 7 22 0x628bcad8ec36ba4417e300b3e666290c4be639fcfc84de10993b14805af2c3240c5f3146396b9893188c83c5e3771969e243250c85f36e7e723b130ba4af61b7378fe9a160c1d8fcf6c70c969ee2e168fdb20a028cc88edddc31483ff167c8416cf068eaae1d7d)
(br 172
(pk 6 17 0xff3d475e28bee8f6eb2e551733b5b255e8f4f8ae774eeb9ae947a934e8cde69ddd39ba937a8cb0e6aac71a8ce6f2299233f814fcabbbc779b7)
(br 84
(br 117
(pk 9 23 0x3e83bfa4c8c1bfd42c7f7d827259a0f7192ef73983b1b96b10ff8e37abc28fa760f0ccc967f10fe3159ce7e229ee811ecbfd37167fb6219827d0b04ffb92d9463c64e91b793456849631427fad0c58e5971fc5f9ce7de3494ef39a25175d6d596763c8e18761084be21769cc3ceb050eccba449e4bc72d4c33f87f291943b1332bedfbdd92789e27f0cc3a752d9748ae93496c3365cd7bb752aaad259fcbf776ad0f03c762bb78de965a21d8f1ce0edbcba2932a1629ce40eac244ecae963fbdcca5a866c5b2556256e928dc897ecb53bcd9618dfc65dab4d1a8db81e6ce398620608f8ebf911babac6ef7db2e2d09f15d7e9ab3e39c2b5fb9bba0a71ce2b8f45a4614b286dc2e19a75efb65c6e3d3fbba3644f9f273eec1711988c82483c76f759c572ebbb966f4944cef26e18de3b91ea481)
(pk 9 26 0xa5788c57e218f2e8f61df579ddba9f518d653ff42a2ef10cd282bfa3b068b8560ce39dbca8172a222f877c7278ded78f1877f3cfaf13b0cd7f08b5d5e26724f4beec523fc78cf0bc3bea7e8e146f15ef1eedf62b7d9311b9dd8ff50c290efdfc88fb15774d59e111ba3dcc62150a1eabc8b7761103f1d5e47d2822642865effba4b51dcc2fe2efa5489af43d97dd3bae6a3807c6686e398bb151e92898f4c586fa0906dc24c70de1df393c70cba04bddf740ec4a2f14fcd008fe5d69cc44093c5ea871e673c882f471cd7852bc5a549c4e61353ff4e51bd8f62b2cedeaf67d4cc33475f8cf877cb46c150af75241e371b5f8b8142ee6fbab0a432faa38a48d34ccce6e4cb1d864999f3f88ead671bb0c9bee179d0c4ac8d67639b2d6e6f67b3e42e3494135414cd16a44ef1b710275788fae347b4e5a3b1e8999447ee51d75673eb196c355a4bd4ab4963273619176711933934ebf4292878d2f742d1))
(pk 8 29 0x967245823967ff45f88f6ba2b8652f3e78a5ce2e4b98371e825c74fabcab83a2f0d15dc64f229acba42894c92e8e14267314a5a1df51d553a2e53e02d5d12a3cc83db3a259b4f866c52ed7e44af19615fb43bfdd1b1094957a38bed239c9309d50877c2d3e1b958b8fb05543397e5c959ca87dd20636e096ef8e6ef05d185d9a53e14eeb3ed3dfaabb63a3bc3da7d1ebf51d5512e785ff7665733bb3f8adfe4d1ff1c527e09bbd9ea38c8ef97d49bc39a2cf0fe46f103dbdc6733f26c746be3aa91a3c733f3798f349ec84f9ec563d391bcb2d))))))
(br 106
(pk 0 0 0x0)
(br 102
(br 186
(br 124
(pk 9 25 0x654b4781dfea488608ec6e02cf911d24bc3f93e71ad452246aa0b8c477c81421d390ef43f41b250fd4ce3c51cbebd82ddf2e605e0b15b1d7a095f6c5a49c9b43bc7f638a440981324b316d3da74e5a70594db626673b947d511b1f349425caf69d1f884a40e9bc55eb4b4e8ed81b280ea30d7ad3ac0cdc32a15a8db470671a09ed440791f3349496a2e4438a02dcc7fa103a8cdb161f60eb35549f3e4de09472ed8dc6c913292359e093d8857c3f5a96e086925b881dca9d0bcb562fac6d13bf63749f6daa7ca904949468f93d4ae345a4440cf9830ac12a62f83a7f0810aea6ff3b76d90e9ce6c40df1ec0df2ca1b7e99276ef587e616479b56ac5138ddae2a4706194fc8d8a33b5cfe7d291f21b4ff2c232a89c6e5f7fbe9f8ec9df2de66c0df21d953ef9297ac7f44b4917d88245f8f287517f4c4fc1c26af1dc94aa295eafc123fa98ef065de4ccb31fc124629735d)
(br 164
(pk 8 24 0x35cbd08c4a25f04ef2093b3d1efb279a5746e2e90befe95e767bfcb83c274132b8c1e962b47dae5147d8b3d546e8f324bbf28af8c42729239d35c2e3b0875d197faf20dea3e5f17f3cbdaa0f5f8dc994465c94b730a95fb4aebdf15afe2126112ff2dc68f92d1abcbfcf1752d7c2b578dd5f62297eafdbc2633541e7e57b8d1e479235e6a573a097d889c1e579d8c0f76f67b8d667c5)
(br 214
(pk 8 26 0x24a676da0927dcab99b4abcc7370a13aa648b681659e955cba3cc97be910882714f240b6904a3cc948855d1747a055a8a496a068c0a5490a467a04ae9926cbfd23a71c9f6f96d96e0f6ab1c85a5bfd1ed38b7779b6c7f1035c95d1fdf572bc4e496d730a47b447194cf4e6fa2d7c4e4121030547266c518e93e2f281a860646a9816f7e925435514e9256db10b9629129f2369137be80b502ba7fa92ef08cafc43a41391cfc51ef60b526bd216292996e51963387a5b5f4aabe76e170079e131497c2bfa967e05090ae96de73628563b7b3e432ef2eb1)
(pk 8 27 0xfa7e5319cc4345b4bf2bb152ce4234ead44795c1db027d3f37417f91f2cff2da4bc522e4434c78aae99277c6fd923ee50fd7c372eae5a382d959db94d9e82f16b97d8b982b625d1fae51027654710339149fc121cd475d2f96a3cbf4dc6710747478860a68f8185da3a3db6d28c7f0a33d6a3f9dba92a3afdddb4a2cf902c02c28d78947b9455e4b9189b41bb98da2632622da0e9c95c63b65caef2dc3d94c2e0f0496c22e5c65048b0d316da1454fd7185bbf51c6cf43f0d0256bf71aa19921eed9b2913e5dde38c59e360f47a8e2ac73959d7eaa32c56f0c5b68fb5ce57e66640c4e5b4597c6c5236c19f2eed22468940b281788fe31a4d121))))
(br 226
(br 124
(pk 8 25 0x13a6d957820f28dcaaf39463d9bb091eaf329525a92e6934246e8217192fcb547ea13977e5f139bdf43ddfc14885cafc245878ec9657192fe8b0e5fb91b58a1d09c8d3587fb2fcf61113a68da7e3e996da683d078c327da08bcde4e13eda6a3c6fbf1b86eebcb0a9d7a2fa5f0756e9bd4a83e246a4be8e21d5f825ea56138bd7e9a5f7d3f0bf6c84e5fae2bc21fb8deafa7db28bf3477c78acde0930387423953)
(br 84
(pk 8 30 0xa5f713681dfa3db9bcec96aa3825670dbeea2c0d1e2994847166a03a864f86dc84be3b364a6c0d67478257be93ec088f0e1300614dc3b320db55eca48cb0ee42b49fdb0f98b0b1967077c446074be6d1b981c50352068fd47b9b47a60446097872afdd0227393e58748840fd7ec94432727a1e9586df11cc587a672efd1ce04a44236cb0432ec331382e5746210b8c9cd50a6fd2502d9c466e2114be8dd37a33f039c6cbead440acfc490665fb97b0f4f78a056f68c0a7e33ebdd)
(pk 8 22 0x64f46ea8b0a6b6d087a6d006a4b91811980da49b94508473ddf8878cc2721e91df424f1be2616c9f207421a94437ef76115c727a617cc58e3f77d8dc42d48af8a195c6530189cf611578a9a515335f66d99c12719eefd18074ed09d5f4f62105987030db8a0770ed3835c9f519ae221b5343d3dd9cecafbbc1e99214eb03411347a8edb03aa043f5ff50fa11df6364f87277bdc4cbf47385304267215343dafbdf3a9ffd4543eee92683f0e6142613bd473b27569ce48428177e1db7e226aef9ec7e96e812efd433d550f60b0e316e56cb8e9f0c3f03ead3be417a1530f4a57283a9a3f825f6a3851f9ec1ec1aa72fe66c3b3ee32987aef2f8f7ea8cc2291e9c90881b0edb02c05a9b0357)))
(br 210
(br 118
(pk 7 28 0x3aafd0a742e5a9ad9f718cbea88fdf65fc5843231b28b42c8f39496fe1ba85b68b48979de5aa388dbcee8ea3f9197e1d45885d93bcb4df54ee80b391abba828b34eecb6cef2d3eaec3f6f51c687f0fd44cadb411971b3e393f91afc656f3bcb5efbedca51ece1cbbcaa84b5159e887080e87fdd46c73a759e2b7b87bc642a3afd8783)
(br 135
(pk 8 25 0x5a8513613bdfe9d0cde66461ba241d1c0aec98545b6c39d9ab984fe209b7606a22761db62b9ad14fa4bf51ba164415e0cef30fabe4451dfead91ea456daef99505448c760e038ecdd0b1630e2b13a0b6eaf728076793d570a96779ffeaea774d955d9f629769d60622b0f999ac1b44eecb1fc3d8316b473b2518b5ca77d3e09a2864cec502c6cefd38b530fd193e9d93515b6ee9f91df303629bf8ce26b67c97ae3760c75463bd048bea3720a3bed6e2b8662472352b973a9338cc9a76534e7e7afd2d)
(pk 9 28 0x2e6501c2a0b8df4ef2099cfad7797f94955e82bf7b82bdf4b2a41cc3dd6da5fcfe137d4b3a9dec3571ef992af052cf7543da394347f57bbd7f1eb6d1e0aeae073f0ccb41055fbdcbc04e646bbcd8328b778b8321b9ec6fed7f0e868fe0d2f5fb3e19967d8f0cafbf617267d9d0cb796fa8a27c82f0251338ff4f904ab9e5fa8b5ffd477e9514e95726a7cf52d2af2c4517209d8ce7745b7293aeaa395c37f95efafe170d058ddda8e76476fa33c1848978df06c0d1e0f50665471bea3b0c8debc1d3a91f2da54fe2b4e03dedae9a8f2ae90a97b15cca5e0bfe9f74bba114b55719f956ae32d788fc11b348af5c4e139a19e5d101c28145cd7048d8fcef17b8c451ffd6d88b042d9613a39bd8a35183e4dfd4109deebf1acf32a3e529b702a08bef46f13afea84757c3b9)))
(pk 8 21 0x1fd63c64765fd783d0482a5719b1521286e4faae479f77ea20f1da09eb57273ba273be6a3e7d9ddaba4eea082a6e781eaa4787298c389d52bf47b3c1e320a29cb5fc2e3b325a557a4927c11d5e9a57dfb3e820ad7f552427993eaabbbb49f5145b74bcfb05dba4f1bc0e991bb2c8ba3c63f04cfdea32ca25e7b5e699ff4552d3680e77f25a709dadc65094b7ad677da48282dbf278cbdc6d5fdae36a561530dd3f1b433524a608e15454704c185fa2d75f8cb3c0e1bccafdba961b3b33c282711ca6a254a6d2c127549c3a1))))
(br 112
(pk 0 0 0x0)
(br 72
(pk 8 30 0x2e800c2b79cd8ff422bf7766f0cc5b2ec227ef70d17c071e272bb1cde074e9ecfa7a4b85d7e4cd7ea400cfea8bb5e0f1768e15e087e7306a1662f58d96f961bd256231fb5a1751e0a7795cda59c6dcf8206a7e3c59312ac15783cdb0a1fa5cfb1a53e542beb09d69f5cc33cb01d75a70a8b87e5d2763cda056f461d9745eaa1793868dc1a01bbb6392ea8c75b9bcfc5d368146d2aad32174625d6dc3beea55e372f854e815191e6d5fab5cd582c636eabbb4b3)
(br 210
(br 78
(pk 7 19 0x15616a8ab5a5187a39ab7190b3969ead198cb25e286f34baed3fd3a9677fa8c748c1bb7bb0e6882bb45bb4e5d31338abaa0aed4b4d2e98bd5ec8459c3d83c73bc6dc5ba8919dd7ad1dfe23adf70978e46ad7d312acfe0dbca3b973245b3de180e2b73)
(br 66
(pk 8 27 0xd906d03bdf05a6d729a1322aae9aa38b9a4e739c36d3e82f500f9ceef02e8535da0bfab65d5878e7d973324c4632212ec4d97abb4643dab86a6bfc0b0ed0b3ac6d05a4ac16cd91b62c6097ec805221a7276e325d1e8283b5d8a7b04af5235f8da3f41b4a6b031d5deed56b0f1c4b828c9747a916483f751d45cbaed31489b233bd4b4765bc663ba83c70b514c9569758663a71d436fe66b954716e627348ab586ff02d8769168486c80e1b8ece544c9671d4f8b716a44c58636b4ed81bbd4fb454b259692ceceeb9339deaef67dd53ae36078e5d2b6ec463221d)
(br 60
(pk 8 27 0x1f91b4869b68dfca945ed6ebf4ea2ca9557aa0c6c1b668b93cf596769d86ddc9da5aeac3c714fa312c1c6d1d67c90b16da701c4f0b8fc9a6e42d4f9eb2ce506769b445462376bd4d87e42c64b497a77561e380c750d988ec34ab374d768ea123522efc65aa4c0bfe3aa1603ae957f53d48e080ff47504bd5128d5b6fa171f8bd22625d7b18919b587f64b2da1d46dc6fa3fc7516191974c46d6f)
(br 54
(pk 9 27 0x6e26ba85d1a4afa96cf85fe3b9eecd92e96773365cae56b133e5b4aba111e185d3e98bf90b8ec3462ba11feda7218344e7775574d71b49f832d3e91c769d279ece567ed07a833b239453e4d961e3be989f6e65970a7d826d27b7567dc6929b2bacbafbbc72eab432e6fa62777862b80e75190ef0df4c44cd570a3d96d05aeb2cd023a85ce6fbf611d7593cd961a4a62e34d3f7755709f690b3e776175783c331331bbba82145b4757223d23df7597adc776babac6a05805873bc141634d690f7badb16d3698e5d619c4625d6da4a11c022dd974d7755709d5210991b6c9ec30555e8bb4e44b9b2e7a425d61cb0296d1a91df313e4a04ba271a9dbbba2b8b2efe930d75a2ca04edc6adb69774da03118828a170ecbaa10cd3a7cb146e478e2ddf4db6259736c2e5a77956fac3a682b4ace77aaf2cd915c466d61ab4ce2acc52dc66cab58651736785cba9a4b3b1886b14ba72a20b18b5b19911ee6466d8311556b2eee88f4aae0a55fb4850b)
(br 36
(pk 7 27 0xba6d8fdb19d93641d7e72173bc45465da8e05090b6e511ca8a7217417758a605474b752767d410bd51e0923395df3b265095818375c70094c739641cec9b2d29d3916ba85df52255a33bd6a3d504e58aa2ed19c8d2cbb673afd477771cb948a0efa27c1144504934eafc7ef7751efd48d2df71cf47771dd49b5818fa8d2cd90bd69b65b8d9c3339d865d73)
(pk 9 32 0x567e627d2fcbacf088cabc567dd53f071860e2b7bd10fcba033e89b0e4a159e8af412b67868242ec56192ec71945aabbb39ad0f29f9186a5b16f1891a2cb4628b392e8c86b0c5aad338961641c77345e15dded38ceff22b49eae4ca929ef8cbde090747289310f521fa5969ea77bd8d27e7da79c8ecf7da228dda58a834b05f39d1ba873a39f1b2f5632c0c5b81633a44d9302d39ef84f975819b26058a2e3ab926367bb67c9e3a82e6796737a9682c60c42e8d1696aac72e9de2eb9b0dea76f0605a4587fb25dfee8e646a217211dbbac73bd52d0b6da69bda4da51c48938c75c1ee320f3cf71aaf07058c6047acf777dd2ae3c5d764ed9a42cde2d73acb2e639eae5783c4e8f3b70d5d6726f69f031865d8376b6456e428a55f0e76e91b4171bbfd57f50a01c5a5aabcf6d7339d745d69d342e64af6e5a84f843369578aa22eb15041e9abf9603b0ea8f462aa6e558d0b5c90c1956b2ecfbd48ac3aaed2ea7b408622b0a9d62aabdc5d6c869c807168eff50dab2e9a70e5abbb4f503804ecbb45ad5c2bab0f1d5a050adb2e634fc395196d))))))
(br 226
(br 78
(pk 7 23 0x390f4ea8c33eaed0eb06171c1d399f670c2dae85a0762c732822dce6097d0569d86a20e98a69571655fba2d8a94d22f912cff0e3bc8f492c5f46fa604f9074674d76989758631737b)
(br 66
(pk 8 35 0x2925247e7f9efd5471b4205813b22fad4643d339d493c2e832d496d929838edf50fc2f071df1066058af3376ae5a4aaec396a760f47697492d14ca47669f75c762c662076c41dfe2a3502c16317881bba36ea862b90ab407f53d6aeed5ca562fcb68970c466de1c8844971a0b5c5ec3b753411c6859adb93c12db3a9f57be7a839066eed3d5c82d7d41eae3d4b2ef14bab03c70ce7295ca2dac0c0f8e36eabab6a991286e19b72215b10e8db084ec590fdde33bb5472d452a7c5a96ba8758336e3988e6622f76a6bba36eab8d55a5ffd4acdbc30635706d918c8c9f112e1933106f5339d1df7abd66c839d4bd412276d82f1cdba48566d0ad894a76f2219c3ab4c7c3649222d5d0a4838baa706db7125ae42f3302c6a9ab945605c9e64aae36bab6d50cba7a1ef6b0fdd8779ee9)
(br 172
(pk 5 9 0x28d39c287a23834fc7b4b9dd966c91df8ba7cef)
(br 216
(pk 8 28 0x5a37a319c2d757d7d8dbaaeee81f1d8757165f52497313f67ce455046dc671b76cea4163aa1399068beec0e98e55ed96a6cb141a660c07532161834bd7547d55dd29c581d32e0cf56730901c17443f910fd7aba13ed119d46dcc455a32ebfc6ec2c1e62af3f191525dec3f777872ffea10874f616b02ab7b9567e7361989ddf5173baea45a0776aaf342e8658e2a150d7949e54825cbd4c4845e40d34bed74782c70648838cbba9579066dca7c0fdd01f0eab85)
(br 117
(pk 8 27 0xcb6c7038b5adc76af01c7ac37d464b9f71f07a2cbb56e811a046dddd956bf0601f567d8d6197cab3b7a9098c1bfcab0a4e0a48dafa8dc66c8b6ad39d5a4a55c3776718d08e3bbc74b00c56ee94e2e0c85eb7e61be974c30a2b217a98b7a68479ec5d3b191bc40c69235e23d8c1f56f583217f82a16c39adc1a233dc5f6516ba8408cc1ef3332f8e0d2b9f7860275607aafbc777512a4a2d8472102d36fc1ac431ab188ec340b495c7491332116d799ae51564098874681076c7ed3527cadda350bc08ff70654352437ab019561e0d2b8370cd8e6967ed0ad89eeab315f5fc77c75eeca4e1c1b4a48b60d5b8e0d0a537743bed15cc62e9f)
(pk 8 29 0x28a33123c1b45d4de2d2accb3e3a9b4379a5d1d50840c72eaad67ece0a5ef0c27da1074e0778dd4bf719680d3356ad26f1e7c15ab42c6de3b643ad1197b38bbee69cdb2c8b732ffea052bf395793d568b0e2afb2183137aa68493a33f407718c8a6bd0760e038ef6fa971bec6e764cb881bb433993249eea1de1bd71d8185b2dc1a6dc833945b0316eaf2ef7619c385433da7eae5432a03b98a9fa142a48e9f0f6559951ca977428db956ad1b721465f96a6c187b570f5e66b97bb2adbc754f150f54907b5633062d4595643671d5ecb3b196733b534da0d03fd01fd4ac07569bd8aaa7201509bdeeff3bc42e5d5541ebf3de5b171c04fa936ba974b4c41b861bc5aa3ba83ce57e2af74649455cc155d314d5fbd90629f517))))))
(pk 9 31 0x18847edb5bc5a2525c5b12e567deecfd9f0dc5c1a646215d2ec3776465a9f276ee6517217bdd9fae88f3f7b0ad1e149125c56a630c6ee65f51c8f3684307be975ddb4e173da08ce72c50fc2c94322e852a0e85ab16da899f369e8f2aab8dee7e46de510deadd4706c5863174fa3948b2f0cae851be755ead5faa89981b1676e1144abd22efca692922f2a3c5e3227aa0d011588c57622e98e79f99fdd8146fcf720c98c59ec7b53158ce2665d777ee11a3e090a05fad38bb9e32db46c56012a05193986e55eebf57aaa755a51e5e7c365b13f0490b2aaa57a361fe78bd041a0bf58a1b9951c3f154b6c5ecbac2b6276e93e6f6db09ce55c31864d3a5a04c917b4f8e1bfddc8a7dd8e434a8db2a57efb49f72e094c9010762cba7a40c18a5f6d252bcc3bf3f776c713308e3c1ef2b3e3b4144ac5056b81f87161723c3b1747d5e96d72fae8c73c640cd24a4c7cbe1757b167b0cba8b63bbb3d070cf269119d88c4ae4898b791ead0b974673710b7b0bd9feec1337db098092dc8e71c7b09b11b8485714265336c686ebdae0915413888355ec26c5f41b9f8781f9598bbb19d049a89b4bf725fae86d17465b564306f5))))))))))))
(br 106
(br 156
(br 143
(pk 9 28 0x4bff8d70a42a2aa4b9f6588544daf3606c4a2368d06d5de70a285dd5b7725ce66b7945e549c75c777b109e9d59f78bce6c63a601151811dd62abab5e7789ecac34022da282b0d17bea59deeecfbcc16f43bcdafa0a8dda057e2857ab3845ddb970683afb567b629a93ccdc12379b2acec424e55b4d19a61a54edaf2a7482bf73ffcd9f2a4ee3d2282e79a72b68c02e4369fe1b9fea3e84467569582af4f9009ae4e36f2a74f34236897961095b5fd4f3ad88749e3a67f90951f44fb73cf73b8bd2c8a34d3789ed573882453ed1582ab51cd268973ceb615717cca26cef1386cbd675eaa589c93d14717dd9e67bcdc8a8e748c4686f4f6b8ddf47bfd2679d633dfcaaa31a20df3e27da7d0a84153bcd7baabe989c9ac15186c562a548b6cf2a8139feebd3dfae1)
(br 185
(pk 8 34 0x1dcbf8d35d4ef3bcba522ff3fc454aaf41179a4d886242b62c534b9199bad159dc0944364ddce623700f98ee6d2f4b4bdcf19ed3fe45397bb5bd4312b3ef4bd9fe54d70da8415bb9a4dd179d5e8ca236b5ca721cd95310a086918e3db75d8da7bed06f4944687a9eaf17b14ac66e53151d9cce4377b1af4476b3a2537b11cdac2bda57976a37a3bc6c4cdd62bc4ed4291178acd2763b57bae091bdd65f3b5c9dbc635cda454c3b63e61534dda8518c5a67693cfc27f973bcdc6010f54c54ff6f165099453370ade9eb8a29b17d9ee42767b0f43b62e23990b910a1c3d2b0aa34b17)
(br 199
(pk 9 31 0x1180b267242856f629c77cff5d9ffe70cb9bab7433bdeaf136a3f9cc52056b2bd76a7c290a85598d6f656ce9ff9fc22ba097a612be621130b428d3fc16ad443d05a76f38510fe62ba8a0b88f389aafedd22a548565e362a624355a7a05cf3cf81a9f1b443e61b56b92b588267af3e12b45ce6cfe9cab84b51d6eb9d573beb455fed276e0a368b75615ad8bb537addc3af9d35121af50baacee43d9d12a44623bd171a68845c4c62cf79fcc54f31db99e70477961b2ee6d1c6531bbbbcd0e33c57cecede2e73638e7b4bcc4b9a4f7fcd3e707a85738b8bac567aee8c7cef33ee251ba4668148d44f689522373979e112e4f3d8dc53e1557799ec8caca70b9574397586c77c364e7253e72471283fc4a73d755bcea61ae94f61d9b226094a7affe7856a2f5f33cc9ea90b9e637c77a4e91816b623892270b3ca73910e5e851a613b39913fe0bd59509)
(pk 8 32 0x173cd71a75f4d21716c765f1b89a1c82f24df359c4bcb1b41ae63b1ea75562cb81422f0f5564c875e94c43b58a83b616ffa72027090e34ff693a8ae2672f27f9ffe66e3c885bebc4dad13aaca6bd4885cdd1319cea313b228bcf34396c3bffc13d8289df5961374bcb085654571e5bca63bc121c37967b0546359ccf367119b79707bfe266bcf04c53f316c6ebd2797f973ce0bdcd6af0d6b8da0a7b717687f21c5dbbd1))))
(br 120
(br 137
(pk 8 25 0x12ab56d6936309f58c1d6cac32ec2ec2a671a3eca9d836fc2a2269c5454b6f53e85ae054ca5db7acea7c68ed3a293bb3e9a07fb7025ec65358063d0a1086ae57bef53a9bab3a29adaea7d4a73009b17d8a32bdf980dcf8a5860e77d1b4950925798502d29ec073b358cccf9b811d257b00d4a4f0671a14655f9d8dbeab4d66f710a6343c1a3edc2b99ede759c2473fabbe54113d4d2941c3d3700c0a33378ca77365f412b38dad71ba6b97088a82a125879f67407a7c533e55b55b811eb63358d60e6c9dd9fbf03eb46f36ba4d08bd4e2329a77e897d8d5b66e2da0383fe86bbfa7cdead55628da3)
(br 152
(br 174
(pk 7 21 0x8d5755be9ede2095289a74350aaaefd57ec19f69ae8b04965355c9e2a9d3bb5d86ed1ba10f77f341acf78bceab4d7dbb4bb27839e77693cbffb794f6714b15d20680d4ccd4a94e4852c07822a144f229c48ceede0dcce83e634a32792e5fb90eaee4b9b4e95abe1986f5c1b6ed58339656a95e7f2d1)
(pk 9 28 0x1a123698fd9ec2b117d0506856368a71131fb4bc0c4377c8d443b4b9f71f06f2e293f7344e96d014886c9cfb411b69f1dd443d820af348f19e729c7b13d54898804bc1a29fba6a71df834bfdfaa8bd9e79809875728bb97f2c96970d9fb3b0ed3c1cf29441ad767e0889bc557e46159475c345554837e6f690f5e5975a79c6d7ea3e679c28a91c6fda41293d8afb1da885e4e5fe78e31f0709cbf41077b3ca1dbce912989f4356033091e97d34551df6b8a756916862f5d6895eb1100918818db8d4cf3889cbe0d60eb9af34bb10e920951d4eeb7bb191eac54a2857e35725f88cd71deac22cf008397e537dd39c77ad1ec4e4a6188f049712525c1c2802bf1d9ad25c46ee964f39a7cfb558f6efa4ba9422360a65606cf39553d952ec0d711b4d138e662aac65492e369c84427094b5fb3c14ece4b7905f67d99fcc3500235a1d698181256a75bd146ef5aef823560dd7f3a44a73ba114dae7729c5961981849f6972b1b7a5aacab199c97c343710729d5a09bfa2f9))
(br 97
(pk 8 31 0xf3b4cbecf4267b49cd3575b19345d96d75e9ad94d3448ed146be967933972f1ac35aeb78a86ae519d86f28dad359dae010cd4f9b0764895dcbab5bd4f8dda7f61b8783597044b558d4e60994bb4894c6da519e77b1a74c02a529c4e911513adbdb1952bd0788e592e6827a6f6135d1ecec9a96e61ba5e7df8f69a4f178ece5a586cf0d2ecdee24b8f83372e373973b5586c3c5ed303c6dc84c1e2b9953a2f0ed76766f47336ba0b3fb414cf2f6fddad3724d326350097fa4f91f2a63bafeb611c1ab0addba56771976c379da67147c4fe23500a9262b9d5b6b81e34277ecf3e54a2f2786ea955fd97e0f528bc9e96ab3b07)
(br 102
(pk 9 29 0x88f46d1f2b6dae5d5b35d7a14ed90f5775ae329fadb97ee8da76e7c853de95a5156ad49a218da5696d5ee3ee95bcb9e255ad2b894127c48e6f5c6d53a3bebd54316dc66a0535a11740a9d81abdc62b75a5bbbe2efd6678bb5a40c2acf1c7926dcad9f21b3e25e0954361bd635ab99e3643955b465c6d54349f3246a2b3e5dd8f692621b15e860f9a7d37baa630c449a6251fb3e46eb4635b25a984a44a67d69f675ca86365e369894da1975ebab0252e44422775d2c77444d25259e3afe63694c15d6d5a44f6f5e938de647e68dce246a291494dd988dade1b83ac4c681bd5d269534b17d12f88f971eca6f92feaca322069ef49a6ad22f5b145e7cb5c6bf6232a27938f96b8da3d37abc1ef33dd28123d389bc84352e685d9b0aeb8dabd16d2fba51799bc6d23627973f4c14eaf4b5c551d8bcbf46fcd7a51a944aae37946fe29293d8a5f2995856975e6b34afe377b17f35cbf34ab2ba27b35a307a3e15856d956d3412373e41eba0aca744473468a356c31dbccf969ab6c42a6addd53eaba94971b3c6b9c6a5326b12fa3e270d619f2adb4e09e62bcf07)
(pk 8 24 0xddcd5b6781cd480f07fb5d4eaa8a6ded30ce968dc9568777e69afd08769d0cd7e8a1f7a684debd494a925d5e111d9ccbf7b1ec3c8c98345ddfd10b23ce4c3372e841e3b56994e66c51fb1b9ccc33999c7f7027b678af988a070e692ae8a5dd81e45097b72ecfa080e73f3210465b4c10eb40915f249d6f0840f9e347183f680e093757e4be3132fd12b4960ebf6cbabd8a26f537a39a3cd342272af0d358e78a4629cb3ce898822a30425554fc7c025edc68947c8ca5f394e23ad69cd5537bb59e17f574b8c3b7b411ec049a56353976a3e4f539fcc6937ab66abd2e71afc0614afcbc55261b29d15d226509132fd137b3e828f8acad46cf53eed359b71)))))
(br 174
(br 102
(br 160
(pk 7 24 0x173cc8f3684d761bae272171efedea947d6d7360b8389f86967996c9ef328fd9926f04ab436d5099a28a0785728f4d4352062969c096d5c94b302d77af6c077af3ca516ca04977957a171b752eed22f1ab)
(br 100
(pk 7 16 0x3ceb82957cd2cf66b922abbf213e688bdbf939c7bb8978bd1a8d1790fd84705c86a01c68bf1ebf4e8dae273b603e78e2aa3509e3a2ab05209579eda4e728b947a74bf5594cbe4ed5420fe05e949f5433c4d4bfae47e7864e991d6e47cd)
(pk 9 31 0x1b35c0ee5ce20947bfc074da27dc25161aa37491d2511ad41b8a1a85b070a511ade5546de6eb12c9f30b3d7eaa0af306cd1b2f3d91ee4827239796b9ede6361e8a06d51aafb7078aa34efb0bec992eecc21bb08283c5557225d214cdda5d41a85c50ddf236a58d2a855a48182e4f8a69a3d4b324bc26d11fc1ec9fc236c547bdc6a09ec6d7fbcd2dde0f4d236a3c9d0f3e54c552e4fb902b5b3cd8436d571825454c537cc9f5f9925034b4202912d13c9ed14bee5c0b3ecd41a2e1aed912cd184f7f6e54fb767946aa58da84b62a9ac8e8611bbeac4894d7e962702d0aadb20da0a8b97746eff6b8e45cd9278bf721387abcc944aeeb5f08398f1cd1bd0571bdd5e394b93dfed7d241074d67bec27d5397d86d267152abdaddcb8bddd7d7f816aa82d727dea5b3c142e9a238fad912d597ad91a3ec7c9b1f3ae36a59ab3cc969d5606b5556f947c4a5122e90d9aaa2a53d0dcd4223ddd358993d5676efb236942c3222fcfb46e37b8d25d5b48b3c5e5e8bd9ec2e493e84bd6d9920ed2a689c7a5bf135b9c4053caaeab1ae86c3a41ed736beb)))
(br 72
(br 160
(pk 6 20 0x1a8b80403558bdc672ad3797c4e89488d85b0d49d223705f5d12ab4b4282aa35c176c84da27b5c6d1b37aaf3cbdaf)
(pk 9 38 0x2e7411239dbd6d8a7c83a0f6b8062796c55ee293bcc955c840b1a4b8ed6d9e41c6c54de82097bafc0b21bfa440845d5793ef3b4a29a87a3d94795a0e87b2778a4c902de7479787af6086250b9edfef779f09d5f6cf47a0b4edbaa32658649e8081b93e3402c2e54a0d051bba44d7b9c4680a8c240b7767a0ef7993e840b9e5fa3cbcf61ef6b4e34993eb3bf6c3daa559656cf2071af9caa0aabd34b636d6e26bf2988183c0cf7a366a1d148174bfc46ef2b7dcffb94455cafff5c9fc3a182ef737815ca0a68a684421a79f6dd0452f227afcbc4f06e9149cf6842ff6b9e86ac28a7117bdc42de1a9d0c5ebf008d41479b348f207074e28fd0d8101aa6468aed5680e83f9d1f128bf46f606b096c0b794975ea946ce4873cd22b1a16b994e6b9cd9b2d6e1bed3884ef59ed3b6d7e8f41aa213ceff19cf4deab2eeb0d84eb42f51e93dcadfb3e5f8b81ede72f040fc5017c22a6a84bd3146a564443da3085c993d7aaf768bca52a713ab4efb41aa211ecb05c2c48f6ed4883c6d9ed2af21178688de4e20f446df75f521e79703aaa3cb338b3efb13e0380d59a42ecf551923ac9fdb37b4e6d))
(br 78
(br 137
(pk 6 21 0x5f84ebfaa333dbc35f4f536835947ac530d697cd684e27f852fe5b9710cd26839e61e26855f83cdc37057b)
(br 152
(pk 9 25 0x35c27ce23cc141cf273815c4ab7a94b5ca50504a5c89fff4365d927aeead4eeb4b763dcf44f8b24cc05099a15164e130d18c3558f592291655b55bf64a28a3240b610175b5a5b52ad86a678f74da8aa686bef4981dcae5c266e20dfb26182c1b50c3dc236ab5184da8da82cfbcd9227ca607313762c917ce3ffcd7f39550d7d96a29164a21213e79b8b0919bd5a7a839b52991e49ff356d1b54642f3b11881c2a818764a3819d4ffa9f233bc624d6d123e184cd1577c16d1b4f6963701e89ffea6ce1986aa4cd3be61a29adc346d4bbff11c91fe696ab2162d8cc3514b6f5688c6fa261b89e74567d5a5196f5be91e14716c8a0785bb3091eef1bfd545b51ffe6467b769c93ac146eab1b56a55a8965f2478f47baaad23c340e0a6a93e3bc6af37d9ca4fa99a4e5e6ab759a51ebf3da29e7ea61eb9ea0ad975)
(pk 8 32 0x7882c89051c445213d7129d02c15f668a4f992314e3e237f30dbb5986f655288dfb224e4e3a2ff399adde127743415f6ff379b749f7d489025540e7b0d7de93a8e42bb5b2049f745340202fd4f5f11781c6dda63222791e82146d1b15569bd54d3e79e0d3d455da4b9a9cd4a5f299c6d71508687cce5a4347a7f8edd7f3a26ca37e6b7d3ce8c7151bd3d954e5a6bc38f9f2e3957868f5da1e1e73685bc2a14ed219a5e838540e6b2fa6e7e13dc0ebd31e36c31f77b7e327972fa440eed31ab)))
(pk 8 21 0xd17a591414e5ea76e7bce3c47a70efed69c5ffee37d9a77d225737e1ffa5e77e7129bb415eb122352a0abdf61b54028d09768381204df8dd1eed55799a842c681d7e13897d8f28cbfeed5a79d569c5c1e8dd5ed39a7bf388533534f7bc084fd3c7a6e91b404d5416c68f49cebf136c873a5547f198bcd3daad0683d1119c9454a17798da29b9711875540c515339528f71eb8c7ab5f7b4bf55bf81b7e34353fb7b86b4a3693112c798754cbb5c4ef688eabfc64befdb8ca212557207b871e6d1df5be718615bf05b779d4d3af13c76d2aff679d9236b5cbcff1b52c9e074ebdd1e0ad7f5db))))
(br 102
(br 198
(br 140
(pk 9 35 0x6eca714f7e2ad7088daf2a48d4ad5a82f2dee2d6a9bd1e532cdf27d56e063ba2dbc9333ba7a0beb4a4cfd0c539a1e8efd387436ffe3028f0a2ed36ae35eb5575f83ad3e902bae846d137f86deabdc763b78f1a82b2417d697b7ebdba5a3e5367a3d3557557fba81df58449bf17b48b6258f5ef4d2a6a535c36ce97fa58192eff56cd4b3431a6f06d5c32e36e4d729844c6a8ef912af5744d0d27cab571df128d47c8c68a3d8a3b4d37bdc8c53b26b477dedcabff83d55c99bcabd11a874a23f9e4a7fba6f1ab6a2fde5542e3556b3e4a0a6865aaef8a4de648f7d7842f7ec2386bff4afcf94885d9e9651aa0e2bd7e2f53aae723b2a5254e9c40eab0bbbf4edeb159f1b97ea66b4893df4371a516f098b8841b2db45ebd38d6548f0a112c78503e78de33cda33af545af540e3547abca72c279b2ae7ab4d3aec0e17752d)
(br 135
(pk 8 22 0x14ea4c4aef24f84aab53e2b697f55dea7fc431a7ca7de7ba1bfff3c55de53469dd2b6f89896a3d0d3694f851de353ec7bdd4422aa0a6cbd63bd89bc779ee11a5469f089a51550d77d7e6f1a9f2229b72ae12988f52240c516153151de6d0555cde49faa59e862fd4e29f3c0b55d22a48b662adaed02eeb4b243d176c0915bb53e7d3999ac7682f241115edc6effdeeab134b104da68d5c645a2514171d53fd1e4515611f2caab524abc629f323d8d69448954c537914cd4d77d2a4d512984a369570aea156351fd4e599de1d123ab69926d46d7c415ee523d393453b64570955ae9a8a07422f58d588f913348a98e3454d1df49752d)
(pk 8 29 0x8fcd5e8b6ab154626d11dea7a4d928be49a5efa234dd70d6ceff0a6bd7d374d151bc27f96bdc6d0db0411cf2fe588c5c774d428ab1b5dd72455851a6b3e3c236b8da9108bfe88b6f77d9ed6755bcd2d9e17aa554b0bb3c5ef33de28bf537992e1127a3e33f0477bc8ec1b5df44dec5799b06e79f56778e10bb2f41ad2fc5c2336a596b92888e69f25f0ec5c9a5ec56799e9e968251aa91365560e05c6aa1a9272290dd69bdcba3c727a5f559f7a186e3e08a3e69341c3754ab913cd7a79c7c140a0e01fee680feb2aa9f3c06d136072bf5c17c234377cd554147a451b1)))
(br 124
(pk 8 26 0xdd8fe7d9376c0cb56045417581495c62be9cb688fa59ed446edabec22c0d1e5031577966f581db6258a4d1379b051bc5deb081bb2babf174166068f07188c41f6c5131f17520f526b4a2b37c94c10975817f26f525139dbb47d72843628dc8c7f2ccef7adf654e31551b258d10e7bd6c0d1f315f66d6929123702538db6337ab5efa0b15f8692253c7d819492a47a12b0c491c57b64b323c7c1485cf247251f1b55d5a8266dd9fda18e482e92622fa98245d230722531db3c6b4075991f312ea8fac2cd75f6e32d48435b6f594c542593e1f2271fdc6e4af6e93ebd5f84a158394f82d1f6daaba250ef5d2d54e15fa90ac7f3e42e6b3789a252d4c0f8886921d)
(pk 9 30 0xa6ab923afdde6d70cdd96ae4dedd77d1e123d6dca49e8a6c4128add49b7e26f1e2e4d5c427a4eb36412a3ec33e5d4e063bc8194e177cf4bb11f25e58aaa7292995fefa15db296711c4764296b9cd61af11e91af59e173b76db10c91eb4e76eff62bf6bae75e91e8f881d6d13a085fc62d83d376ada3b148dcaf6c13b24631ea48575b51f5e9c84a78c4a71e9a2189bb358ab6c2556d3c6257c9a744a9d638f4e206e4a5b3cbd3d6dbbeb406dd2cf34bce862066d46ca777828ac5216d3e4a704a6ef03029f23662aa36f2e3e6fcdeba174ef14e9f44a059f2a4d5c5d6f5fba90b94e368745e9ed6732b8d7b5fe2d75544aaba9251058f68f462e83b2cb3c7c35b251f7903aa6233df242f57a5beb8c3b5362ff91ff30c63ecf6bc12b3e44e67ed86caab6d2a422bd524a744f9725227979b3efcbf170787b057c98a8a3e531fc7b867bbe9527d3b37a5a74266ca7923176fdc653724f60f79e907)))
(br 111
(pk 9 33 0xbbe3ed7534a6ed0779a090a3c5eaf390239fa734e2d7d85ce6a7c34aa25aef5ada3e3907a9455fe170a8f5e75d0e2c50945a8efa256c9e60e694d8fbd42b1ec313b5c24a55783cbe4f34a24abdc84f971aae2f177ec5b47a071689cd47353ea2e49194f8b5ee2f7159da747cac1ad7154494f90e79c8ac2ff47d6cbd4359eb0252b690acbdd2e653ec0c9ca2e5e91c4e70addf0b48cf43d48b584a77c7305cf7d4a7c5b1df1fe7a56d0d8acf8cef2ae729cddb0d22f35ee06697376a08b7c49a5d07a3be5aa0a5b630f7c5fe2d6c891691999758a8256124e50cc5a5a9db909fc0f39bfc7f8fe1285d09d0ca8bde78473b3c49ea0e227d8f2ce8f6b9f674b93e70612a7d878671706f1a3e15adb5ce424ddabe2446177c8fe1585dccbd0d6b89ce49e53d2f381cd5667fbcc73d356db)
(br 96
(br 152
(pk 0 0 0x0)
(br 180
(pk 8 21 0x2abb57e2eb9deaae6b9cea8ac57157943ff6e9324f32d19eed44a3f940e9dde3c9a7d27a38d0d694cc356bd44b959743761bd497bd1b2f57112ea68fbb4d269d390b7767a6c6ada863cb0d2ce5fd45a7123513d94dda32f12897e4cd024c97fbd51f132ed863d7d9ec8c265acf0ed0b768cbfd30c3c9c54669746a794ad1ff13ccf29738125cf12bbdbb47baa39aa836f35de65c16d2810759f5251f0df1008b63f8fb3d5547f4329a9f15834eda7fbba70d593673e99d6502535fbee9dc816cd494ca46970ed2f3e42c9a6e16b90e6fdcdee3dd5109c8dfcc7bf517)
(pk 9 26 0x114bcf3982304ba5f2a953b63d451f29e9dcb87a8f15af176b4cffa7d071a99e7994d7a12abc669de68f2f3ea3d18765eeb8892354a0d3cae7530dcbd55e615437e411d908253c9ed44bd535f8d48cbe19c68a93dc826ff67bcde4d4bdc2bd1479aef604a16cf86a1a01bcc02f152a3e2a2f79d05c886a945f6f3ed3e90b8c5eaaee9f2e4bb47a01ad087ccb473555f9b45fa3f4e598da39a7d19b2ffd4b3b4e08e7c7b51109773f7e2e85dd3f6088d1773cbdd779fc47daea5c5d8f8f388acecf417bbd5e642d9fed0d8b44ddd29a59c5c959dee2b8dacf79de62fafd092cbced468f86c7812b38691bd4022f02ced53079a2e9eca635552319e54a6f11b5087ff70ca87cc6a4dc1a36bcdc834ba0e3db8dacfb2fc5af13f9cbeb8c013697e6a3bfddeaad3d269ece50b17)))
(pk 8 27 0xf112e8f915fe4532a5c6ead15421a621bb88f4baf5044b4aa91449359ec24693584afd5acf38fb8f51594d674b619ac251f2ebdc373e32b247bfaed0132d44ef690aef6aa4bab47be49bdda8c519a4d67c446af567aa992ed3f945c873eea7c546759d3a293d8f5eb358850b7d5695bda0aa5d18f6ff2151d2388c5a04d156bb4d93f9bc7d09bf03d7ec53d844def5be9ac8aad216ed732b412bf59da4355e694d426b7d2337e7f087fdf8a8df98d9298aaece4cfaf9e7573981334d6613d308d33ff425fcc3c9a33bd87f3b155ddb3efa338dcb4557e5fcd329ccbb07bde5873f36f17)))))))
(br 118
(br 186
(br 58
(br 174
(pk 8 35 0x36ee3f5d6da6490bdd860156af51a5b6d0d76a9485ee0a5f9f8c65f21d86ad3117487323f9922dc4a02fa045dce70fcf45eae8057f5314dbc7dbd19f5877695d9102e78645c3d3d6872f8d940805178e03bc8a9402cf5d094edcf5b7be463776db55a2db1c7782c9c09d7129b6daf918c2e3d2f8e6a62db1e8e0b97fd219ef453c7192f58b3ea88761bfdeee5c43fd2a992af8a88833dd395416555d0084706f5c791ec4832316e8fe7)
(br 124
(pk 7 28 0xac7e5f0d8f197be963f9c91eef7707abc8f3b4898b558ead4102a30c744f22eb148dcc5fbb82974c79df6739c8febac733f79c7a2cb7871166baeead1ebee9c051f8af1e56e56a31647f5f8ca1d511e8ca12fd06bd1f8ec32de3d153983cf22eed167eb)
(br 111
(pk 6 24 0x7e8f2eace205c09ac41fd96727cb8c22cf51deb217bbec7f1745c393eaec19f73c773f0eebbfeb38bb8a31bdd162fb120cfe41fac8487d0c6586d26f)
(pk 9 27 0x1ee1bff61b99e769c762afaa388efca387c18f71df0d1f329fb16b4771a62aa54bdc1a567ef5ace0e8572c538ad7e533b716cf9365eb0dbbae8ef8a9163b4f1e2aa38241720e78676965d5cec547e787fda3fd1e823b2983ac3fb22ef25dba461bb8b9e7415eb1465195ccf978af4032d8583ce28fae708bb48c7eaf43954312ef2e6569de756362a7522d8c7f638e6e60cde0e8c63b987e7438e7da3d3208f62c3771dd758af3fd9298efa573a3eed0747b4479768c9adfe389e586533f7b8635a8c77779754425fd9add3a9f4210f16cf39256c50795a6443b923d16ee19ed10f7295b865d1dcfaba62ef0e6439d918fef7bf1e8ba1d07eef0cd5b71e9c5eb7bacc1f9eb0ec7b3c64765e8ac65eb5d1dcf63f2fb3c22ad23624b3d0c8b9e4c73be190f0623d1988c8165d1173beee31ad20f0c31d79674f85d46ad0b989cb3d6721cf205b0da55e6f10e67ce23c4e8f9caf57ec76977231df86966f39ab6ece75d6f5b15da3d79e891e4bc5511dd662eb963b0c631ebb5efa7016535d6737256776b490e0179c7b041525617009dbaeb44aa7c659e3f627cb1cba0c7129f2eed2201673b1d75c583a2cb4e5990e3d1c7ce21fd68743))))
(br 92
(pk 8 28 0x1ee3f5eb0b263296a219ab19a7dc794b136b2f4431e792617b186ca8663e19c7e96a26ec21d9c325ee9b4a0c775494558cd8a77b1df3d678f5d1a71e63639a66247aebce792ec5bda6983dccd53c85d4fb922bafd4485bbd74c558f3e0aabc17bf7767c859cde7c309bdcf210c652c599fab1bb4dab92f5bce0118d758ad4fbccc9d683ad23d3a7b4b078c6a2ed7d61ab714686ee8334cfcf382c96b33cf8e538b4c7ad33ea37587fda41e73853fa6cf90b314ebbfe8bb866c8acf47247e538b41d61a9f30d5a699b16a748fcf1ad72bfc1d3f2a9e8d6c2cc92ca8a7797707b4763f9c388b8ce7cd3298457e8f168aab413e4bc4b31a5398b0d5bbbc022b0a679d201315294e2d628ef2de715d1426f1885)
(br 66
(br 137
(pk 7 20 0x7706832ef54ec2b93099eb143bae96812975663bb0efc26e427a64629b4d74894b45bb15e2c30175a62ee56a9d6715a120f39c0af431a3b1915c854face6f16ec30a38c85aff3ed305f5906619df9c1c94791cde54931961878e22f8d2e9dd2273419e70a4687)
(br 127
(pk 7 17 0x3f6286d0e21d89067a338e4331d83ade31619bf3e057551f06ba058d0c9aaa10877300b3b779b2c70b76221eb5dc1b6f1763d574c7b9f569cd8e8f2ccad6f15dee05b4c63212e809068fa454fb4c299f7242ed26eecef48a2555478a816599ccde144ae11525de8fb1cdec5772d)
(pk 9 28 0xcfb6b4ed3b5f9bc15b18f6165347d72b0c8f6b7fb4cd3599de0d3151c0b29966b955421b0b4b359957e6f7fa3ece5d0747a578bb1e3d2bf0cf73b397130897d9ec465ad15b7e3b29a59ccd6f3a1c5387c18c38351c29adc4e1593364a707421b0b2359cca3598cf20a3d29a13eca767af4463bc5dd3d2f17d929d9e6f894897fd50c6168cacd0d863d7116ad95108de47e652110b650e0dadb5abbe6ed72891c1d698f421d8e7b524257ba8e6f5147d73a3d7283a3df130e9f23ee477ae9b04abe8957a5a8d026ec1d3b7112e99b789bd81a92537d8c62d94e438ad6810acb408b6a494d448faf96e7fab47aa2438ac1d3b14e2dcef5178b0da676ead8f554b40975492999e3f1bd0d897a531899544a6e5d47153937e5383d04ace43cf257eada2a0f4147a89c9b23194e6ed5b1299f56bfdde1ad1a1dcddc1f825133147805de2cf1ca619b14775fb1f920a2c8f41329a383077cf1b76a89e58a2646cf83a31816ef89427e737ab4b5eb)))
(br 42
(pk 9 27 0x44abf0fc439d8cbfd4506f702eb4adc7029de3c710e88742ed16e598bf46c30b963d0b431ffa18d298c8f95d23da1b16b41ab4b56c62b81d8f3db0d7f2f98d5234e9cdeae77db85a6c6eee53db0b152985b8f7eee2ea0cc6ce077487661ab41d109cdf8b48d729883ddc5d322e31e4bb5de2fc33c97c940ab45a8710588f3f1916a6c218d71cad8cf7f3e23fb77caeb0c05d6bb80bb94add2db41bc3c70098e98ee56a11d8c9ec7741aed1e4b5d515ca0ebfc2a56e8fb1d3a7b41517f975e40efb94465773c8ce57768295945fe62d90f9e4a0cc58642c734c5ca631322b29c5a0a7d43fac33ea75e8a96672aad22dd065369989b22b777ad9e438c4872f8564cb39da0bfce506a276ebac8ca7ad1899768298c5d29b1c77af4fd9ece73640b15bb55a1729c8e8e6f)
(br 74
(br 102
(pk 9 27 0xb954e315f94e1b492e50b1ab694905829d9c3a53fd928114f1602c07568102efd1e91016478dab6edcbbe1d48969bb0ca9c7c96d2815d0fd1ea4869098f88b4086c8999b553f1eb948fc523efc21ae9a4b68bee8169531774323da1c5b981b7c816aaba8b0bdf105875139cc4fce99e386067e810595b00b5d617493d8a71e9d016c9d0d06539e853874872b163618f45f05940b4f1c47c175a0d68c1d51478b59d23c279145bec977bebd276ffa623628887e8fd0d747a319a66b118f54674dd81dff0595b4a78e69e18267875a16aba46d0d5ad31a5329cd6b547d06116c6795117743086c516e3d22e9221c70538f4db3de5bf47cbf1a6c9a65ba920b343c314f5a6298f0b2b42472d69b10f5ec0fd6aba6ed226d421ab5cc252a81d099e6fd445a8f94e3214e6d9e5f4b28e98f343176642fb1944f2dd885843731acaa97fe2229f1574bbe4597f5dd3516b844351f1529ca2e6aa5f0b8b5185a5df55d0d4a2a53bc50b0c30327e29dad8941ea13fc6c7e1baf14efce6ba298d14c7abe62a9d5b47)
(pk 8 29 0x8367a59e58eb39197a05abb071e8e5164677f844219acbb2cc53e3ace59ea9f91e6308cc7728f71f97d4fbc63c63ed3e8c6f394e115541b3c5dbf59fd6556218f067f861918d5cf906bf171a7f59e1759d45e2113ca9f1f8b50829c3c81af45e39527b0ff6d2165f4672c531618ec279f832fd1f9e82a231619911fd8ce426caced27a1c95d213f1ccc7470f39198f24a065974b7da88c7a6d273524e2f71978b0deb5d6894a736567ad))
(pk 8 26 0x83624cd6317709e3bce2b298a8bdef988ceaafa64f682870cd13eab4ee82a2ff7bbca8e7213ef395b9b26d51ea2fb205d695b2d8ac0d4f83aff2b589e83d262aaf62a5a09ddfea3a8e7c3b9f6649b48ee7e35cb3c8b7328f4b35d0ad1fed016d0de76f28e770a112bbab572b4a59063bc79f95d8a418999175b51457443349cb14ee2afa569d97f050e5f9dc5c9d702f751fb5cc4eab73880d4a27151652c7742ddda2df66eeb581856630c635b89f09ab75ceed438632ca2cddae5607a1bdcb32b7fd4fa89741d05424593a32870c8b8e3e747d44ba0beb))))))
(br 82
(br 156
(pk 8 22 0xeed6c56011b7418ed8f8b14dc9eee6399cb08aca92589a1552fe2815cb8f3967d9ec48f5a9554f9fc35b3f06737bbe99232eadfa8ee87139d93cf56ca59adae39cf22c7fa5343b06477ead26a565cefbbd0f2c35a83c2c3aaefb4aa3f73083f596d3bb4e4f7cf1b1905b324ebd3d84c0ea0fd4e6367f1e23cfc26968464f2ed39626b92cadea774b70a1f869ada4158acf88467ea69dda7d0fe23490f89c8982a0c2dd128ad0642361d1cbf2772997e8e2598aa8fd3be2e48b73a9dca6d22a0e8d3e22a5372de525f6d713b1ca62b00bba159cfc47743917066f91)
(br 160
(pk 6 25 0x6d47e85ae9a2b2785caf797a857962f1c594ee8fa1d55ff5a32a2f70503ade1a9e8defc873af0d8f)
(br 140
(pk 6 19 0x34958b735d0a0de776a59f73fc43b65023e3dd3c4c8bce4369b5e2ffc4d456f9d7e0215be2964b8a97c40de72b7e52253)
(br 192
(pk 9 39 0x393ce9a7643beafe6c8d482675145a3fa58a53ee43bcf26f023cbece8aced390f65160eb176cf3bf20cce6b6e21d360c0199752788581a837547e6be885f910dfbfc4256db1d4b68ff2c96d23be4bd626b6dd43b145e2ea5d9ee69b7da3afd9c497110e91d5c81d83f39ac8f90ec5075da713dfd194efddf0ec0cc33a946afdd4022b4ea77c9a3d1f2780ff3cb197f8ae6b3f20c7679fe83c8d3f553f2d72fbdf4167876d8cbef7cd99abad3a7d2b008824fec3b710dc7ca7f6d0eff51193c485aab3ea7c087d0cfc9a8b4fa5f4e04ae7e5c69ded17f149d4b4f0344c7ff3a0d2dc934be10c57217d1f8adfe32bad3ac57684e0f935a389b233b4ea7d0656a0d3acf3875ebf719545661c67d8ed08875f38da4f610daefa5361c1cf7f06978872b0f715ffe741a2d470f5e71904a7e4a6c3a3ec572ea527d614f16f258fc64f39327fa90679fec8b09de0712b5e9aeb42b43b6d8714f9e96a6ab94db02dde15b763bc12874607ffc4c22394f48f3aa121d4fa47c53bf160760c832065f77)
(br 84
(pk 5 11 0x15af2324d267d9539366fef404c95ceee8a9d83a820a53)
(pk 9 32 0x69ad0acd45e15158099fdd3f24b3892c686d3a0dbfbea44d6355293258093c009aaeb278bd221152a6887ce7607e4c760138dfb29f7041b399fabc02916293c76cf837d6a8adf53239bb8292caf41d31f2a8ac23dd29f00edf880d2596eb7c57e36e0a91774f1730adddeb0063edb2dcfe4562a72bf1357edb35be9f41a6b6164d2c9736b4fb6dc11cddfc4aa1dd205fc9ad46a36e97a5ea17f13bb241a027a990afd2822f00f8c7c169253147fb09d68fa02eaa8e8ff39e3dd216c54d3cede56c58d315dd8f835cc39568775e4d043b3f15c27f64f154e85773ed2fdc45b775ae4dea7e5e767cf6794b1524f817f396d1f1aa5069929912afc849e2a53010d5f6db774a6015f9e89a342dc7e09b6a3f54150e10ef11a8f7b9bcf610e1ce3397e3e0b75a853beee6d8e5e70ded8ecb31cfb749db3462ba99a23164fe06210671df6a3de71a8f4bf5a15c85eecf85cbe59d1c377e6f1dea884e67737727c7beeb8ab94147f7258183af5ff00df3bb5fc93c5547a04e65b61c0b298047f7253be5b9448fff29becfc9cdc947dde13455b561c1d42adb97ce6e4e11b53ed0f235b))))))
(br 194
(br 74
(pk 8 31 0xfaed67c2eaf414d3d95a647e966be4a45b6d39e45908f01ad41a0a880b427e54f83a3f9eae52e5f58bac08d4213d6331fc96231c334ea296325f30b10b8f535f58700aecc3e21ef84f696171fbed7f67a3eab3fea7aafe3d3d48da75dbeb3eed51478fc23fd60e58ced2adc7119dbf44685049e61a261693f3de59545dad6d97d0544a662013d3488fb504f697c907f866201157d32027e3c72c5868fd616d074dab9297a70463fe1aa3ff53fd1ea232c380535f47f1ec18f6ed417fb4ead4b309ebf9193f93fc7208cb4ef5cf87e32962eb30f658d4dd53e855ebd479ed5ac57689a89c4f7d29af58bb843d605729843a7dcf9067f177c5b6530bb1deb47)
(br 66
(br 120
(pk 8 24 0x349bd54fd35b632625f1a56dbb5284cac0dd32c020a56a304c4ff243f19329ac14a60162b92590291fac3f2b7b65f72413ef12f8a94eeeb92c94ea5804567a3ac1bd4f7c36671d98a0f0d220d8d529ca742e0b9bc3f269d4b07835b62f48a6bca4b9ed2e94ec830a824e9f676644b1d9a4984554061f878bd044e4132670ca34db0a9a82be259fa742e828c4d96322f8b95e39a5c95d)
(br 200
(pk 0 0 0x0)
(br 110
(pk 7 20 0xa662e422ed6395f10ff2bdc71ea3c5b4d00a597f3ddc9545d3423bb51e0b9923c04170580f395abae992cb5549068f4fc20b175292e2f3967974a97da922d8b3012ac1a697ca8bf8b95906c45a3b)
(pk 9 30 0x5b4fcdea2503393922b6485f1cc7b94c7d353e6edd4ade75a441e4f4debfa58b21db76170ec13f4fbdf543c330f4dd417726185d187e9617bbe1fe062bd21fae96a2cc022eb78c9f10b6e1a8f84e498f865f169bb4d0b8ac5b80581940d84b5488b2408eac55970c906a8c5d1ea296c3d31f8ad491d71eb4c30ec5a8ec3bc32f9f9a53c5a0da506cb1539750087fc91d4b54637d13c4ac2129b0dd4c3720115b03151730d7522c2c08f15435562bb412bbaa377c29e11e995354747e9a44561c91a0bdeefbb545fec33b4b71ced2c8741db0c5a0eb4dd47ac3eb0e3e25f150b95b41a4eb510537bdc573765971eaef952531a0e9de393c54bfb90f59efb413c6691ffc8bbfe2c927a945e72a2c7298ae99dd5f75724d311eadbabfc6476c3d20f419c6d24a060ebc57ae362baa9fc713e1d86958046f55c208eb454560ed24b31eb0faf6c23adac41e88417c3511e874258ecfcfb713dbb24a4b0cf2a0630c5f3cc39a1d9962a741e99722045f2bc72d4543724f4b0be10f6f87724027246d89745d9183))))
(pk 8 24 0x1e54476db0ca1da7cde4bf53d56616707863d566e432fa40ebd6b69a59e2b3c9a669bcb2e0e8845ccf722f0f4e7d4726544d23417a38de1ac2dffa71cb97dbf1ad0ba5a882a3db6bd63276c7ba3f4b6d44fa642e5f751e38696f93e9a4ffb43d61e9cfad3a11a70eb69a70b8087b066920f4e7d96ba0bb478391016db0b91b122d5a7e4601078da3c8ffaba6f392a8bae53eb021fb16d95eea823799013fa466b412aa1b1ce2ca0da7102b97dc51d743bc934b0d078e05074eafb191d45d7b778974e24f39f5d304279a51d80465560db6d2c30ec6dbc32e420a0ed96b19e3491b38814fc65543f2b7718ea65dc96f7a8df86ed1a1e6b5748cdb8287)))
(br 96
(pk 0 0 0x0)
(br 80
(pk 8 33 0x18616d4602c846dc6acf89d1f494e4999ffb73daa8b4099730bad33eadbf0e49e749da21bd39a18daabecd24c39e61d7c704cd4368fb94d13b0a92cf740816d77db0cedf4927c4e0db9fc6b3d876c45e9d334e9ad0d9e8f88f4b6d86a4b241a9fb2db6b6ba67b1772b663806d70d56df6c0cd4bac262a4804a769e9f06878582c9a7f1393db6992fb67b5c63afdae6ba4cfa9c05e998b5447c9b4fdf51ca3a70bf05af6b6ba56d8bbbfc3a3ec3b06df1cd86a8e6ac0dddfed398eb40afed7740b3e649db975493100c18b5f55d62d)
(br 74
(br 210
(br 156
(pk 7 23 0x3d60da7bacfb065493c8476f536efbc73d4fe76e55894ed912b6e61f9ccb3ad0fc64b41f9a1c1fa8080b69d32aab4854747a0ce62c1a1fa30adf7275e992d8c65c8b44fd351c59f6b3e20da63ff556a5b3e46e24beb4a1353dc842d327a9fa9c23c229d0b1)
(br 60
(pk 7 22 0xe269cba19f7770e70ded3a3be28bae5d2276fa3fcba8fbba0a75b1966a3bee7c7b171757f965f968ee418277e2ba3ccebfa75ef45f5842e8cff2ea5afe46830d51df45a7e3d899dfa33962bec5911c192e394adc5afb9fe7ecf91e573fcfe34b3e3ce24613e7b0b8fcb367d758b205ae83f77a3a759441fba5a3c7bfbea34ddd34a76255ed)
(pk 9 30 0xa3906d69ac2d5a0588c845c05e931009ee4f234b67df4d61756805a4d4831aa8ed38197bda690caef6cb94baf57d3909c5c022ce69ebb66169c3bf3d5a55b3ecb53e3f9880522895878f17e355587395246473feb6e8d848f4312b6c93e6a0e63d564f88efdb68d54e56816bf5ce6b4786dd0b6e2c6d471aa5a377a186dc33d4ed2c3a16871e2662d6488b6f7a8f9a78f611db6371247b7133fb2c0d22f9376d2e8136a552f5cd8ae8102ca769cb4303ad7cb49b71a7ad64912993490b55b4fed0d74fa1acd50ab5f658a13336c4e3409f6a3551f6b7d0ca37f18153e8c36a70df2e69d9e8fbdf08635555f956757ae3197323f2e6dc8ffa91c3365cc0e1c363355edcac2d1f6d972c7b14b43f8049351ddca85b528b4ead0d7a1a35a85136f729812d587c38e3db0ee5d3b061ccd534ad4d0959e53b6c0b6860b7ad686c962343434706ea80b6d44e914d091d3559235ad025020948f23e4faab5d238717b56fe55bf00b21adb0f5b469f0e736136b4713c2e7255d26a5fa3d576cd70db97d86b1484339c85ea84c64d437b647aa8476c7165e8de1cbda3be44596a1b087475d1a86986e60c3547b5c0306a7b0992cf6db1d377)))
(pk 9 29 0x15e23f3d8772ed8c8f4497dae80bbf1d4cbc728e188e0c6877ec74182484362abd9e3fb0da924fd6d51c04969c5f6868b169f3451e61f0ce267aef522dc96393e49fe81724c91878f5b4ff352c5c24ba38bb5fc19442193a11ac52d15cebb47d7abf62a8fc630384d6f59cc77c3bf6916d22f6cda8d4353f986d31e61e1cc23569c73ec9f2c37b73ecf4097e7763c9f2890e29844f973b1eb697e2fd51345c19f627375041eaf4d528bd16bd3ecb2fca97fb6238ff50ce42c27341f2452edb480bbded22541b6dd4adb3ecd68e5fa3c0425b9c79927913215fd9f25d1c3387ff74ec223d3c540efbec6c8f8b268ce5e691baa047d2c91a95edfcfb2577258b52a0b1dc7e9a963217830daf8be590a80aee98538f55138aed3a8e7141a880b639af54be53138d8ec9e84d76794ca95d74a27918d7ec3f083777d95eddeb1969dda1dc751d1ea72920263))
(pk 8 24 0x5b97435c19bceebf047417304f1f4305d7c39b582bd52defb49588d750e7ac93f862ab0d4767e4faeb023571bb8b3648a3861d06c17ea2ccb66189eb35f3d71c4f31c8ea9c5c94d51e0cf52f8fd9f2c0e9baa507a682974b31730e3982cee2df8e99ea7adfcf5c719cbe695d0ff92a4bb4a710a0d0eb5017d342ed2cc439fb6d84a72a454ba02774ec53bc4ba5a2cc59b08ca167b483f61aa32e621fb443fada663)))))))
(br 102
(br 186
(br 50
(br 140
(br 117
(pk 8 22 0x2bcf2a115e032b77e1152a9815bc32eb70ccc864ca5e36057dbd0a50786f32f4bf65ff0299688a65ffd17cdffe659283daf67bcdfe538d86a9f5eb11546fbf1bd8a9b9707422928281cb416e0c3dd33bd862d29c6cbe74e37abc6e3ec2e0c5a37fd53ee5db18dd3d38b4e6c85e650a37d1034a5b19c4fe1ba3589a77d92867cc3f99d3a7d72e3d32a8e96548c899b2204fa15f6e3fa89c765c616ca3f985a1601bbe3c2b83b292a60c2171ec2fe97c8c16c7e9c96fb1f13b1e4cc8773)
(pk 9 28 0x11f9ec535c15f24b4151f698a92172e0ecf9601c2d6c2dfb0b52d13332977f4070cb3e5b98bb0502e7be84852dbf2484ac7abe7d176564c2f95b3c5b29ca67110b2b4d0e1917c198d8f2bcbea64b3d0cabcbf1f6f05a0e6f61b9769825f63d396789d1f159d258a684cff301c9b0de49607102c31906b2b144dfe13f3168b862c5e63f959f32dae158d3881c7a16d79bca672487170b435e5b2a0f92090b674671cd06d97f99259ceb64b4209f9e98bbc37da4b542b672797da46fe4f5e8662f1e4a58a8f12e659e424790af5859c457e857fa755e5fa395e2afa6f47a3e72aa27699de2d2f90e8cf310eca916bb4c2bd1cadc79a74f94fc941177bfc8f4957399de8379bfd1e2d233614e117934ef5251e41c072b197cc559e3c8b9bcfae68f7f8b6fc211492b138165a2a4cc791ee61b211127484dd9cd7a913e5a6aa2707277480e198f149f2711b6c92ee710e1866b63c8cfd86c8f2bbf2fdae47958da923d656d3bfd94983b07099b24fa3f4a0c653207506c4325b3d0b42d1))
(br 105
(pk 9 32 0x5ef260a1d8a2717b1c84a585877d5cab839e8df4401c5b0c91c0b1de96c3bdb907a92f694bd83788179f87bed5714c690a0fd3e81bf4c2cfef59ec98cce88f65e1e8cba5080e45e98f62a0dfc6386c1a9c1f9bc69460b163e29840ef44e5a0a2a69bd655068cec9194c3297acbc1a27f4837896e03a758f60b1f7f34c0e4393906b489658c210756b4d57143dfd61bbc7104a518272298d1522df6b512829681b8ea381cf6aa438b45357db07e1f82efc4eababdae82fb212954c272f052abc50e5fd4e5f96a3e2b22618418516ebdbfbfd5a11139301fe9f658b554875fb145ca237608835aa7288d2ff0b20a5c82a5f2944b4a2e6270785c7e08c7c547b1bae6327c435451f1548c7836bc7b7dff022f7c65142374a717aae5141bd578a8563e413bd5f5a27079cde4d91f375738aa3ce6827b055f24421ca609b1bcb4e416537b0b1cbc1ad51c2a84bd090bc3c42c9289f8dc43bd7f4435e5eff887271ba21fa14c12f4da3e4ca2be5128a14b3789cb482731c91af25371a8e1342af7f8b56a55c84d0e0cdef11687a0e9139851f40b473d1025a8a42fa494eff56c795e2dc506e1e397aae3055162c17b2b)
(br 119
(pk 9 30 0x1387b54aaf7129999db9deaf138dd8194e095c09738d1bd3987858a499695fb5c129bd8597e346c759545f9393070df632a8eb27b5da73d86ea97dbcdfe09d6e6f639998d89d7e560bc2b55fb6473e55b699999de3f6271de95cbd10c1d94ac45ad8c4c71371b38efc684356cf7b6278a97b3e454d58f05b524a700d7abf87622e043dc2cf23609412b0867c9db9dedb064979eb6c6c219f3af3a3163b811b15b0b34caf2215b8f625f95af986bf1b2a8d33317b6c2209378c763478c41c4e10c63220d2bc587a053b7a77ed253ab656e08c8b4e60a625f7211ec90aca73d1ccb655ad0aeb6856a92b6de3264f8bef96182f64839dbaf588168b0de3837487ae63e1e63945e9d2253b19312f8277a6c419d8f8969d656978cb0cfcc7d30ad8eccc2f0ddce4e5fda68268676113155cd70717eda1c4b52e9de532852cb4f718167cbca65051d6d303bed54e57e0299c54cb04eb9e517aaffae714e4be332aabbce32734fa43bf4e62abe191e2d1fc8832c7a2502c3585afcccdba778bd7c7ae3c53b6db26c6e8689ca5c737ab672bf044d97c77e929645560a1)
(br 120
(pk 7 17 0xfbb68fa4a91153f8fd5e6f7987f1f31039c4de456a4a4c7fe2dd209f2411a625f1579abd6a01c9bd6206ab957bdba94be2473b3ccbc1b823f2735c3b8262f59959f7d179bcce134e9d4b339611ce1ba61973)
(br 121
(pk 6 22 0xc535c57af834b07385cbe6bf9b4c64e46d88a8455b51d16bf6189e71b93aea3845a44e5f1b1556d7ffe14d8b5da46c57ec82bf79)
(br 117
(pk 8 27 0x3bf0c77a7494f33761b100ec7a9148c6ef99983c6c19631f7d188dc283762cabf83436c54e01d88bcc7abab4bdaa778a7d4d2437098341b7ffe6507bcc664a1bddf3331bc2856b8e1b646c631f0efffea6f6e3889e6e2185723e04b866f29c6a5be9b27799464f40e9c4de5a8ed5e10da6378f398765246afc26aa378d8f188aee224b7e620afb8647a3e1e14ff8341b1f5e9b064ac575fd7e77b4c4e5f1d82f960cab8dbeafe83a523c1b868f99ec62cff0ca5f37ab62dd859b3fea7698be1ac42478b18ddf1dfe2053d1955accc37fa310cb2aef82a9f3337d788f7ca368f421030a3affff0c65b63b05378d798e233a5ace9d3bcf2fa7f854261d243d8f0e2c414ac277f23e21af4d97616297f885a70a96fa894f2273bcae730e7)
(pk 9 32 0x310d1bbf55c54c476070cc7f07abde6f2c5c37f99e5a4eb8cac1d0118fbc95c29f4e2d4261835e44f3e3121fa41bfd3abf2a5d49fe725aa3a0b48db78db415e8cea48ac2b3617f1b48e1b5494a57038251f83069518d783d5b213d1c8ad3abd33fca6e098d31069dab68b556290885f4541ebf2d170c63e6441797f8aa3d5b47da464a93e57ec5730ce56b11b9bca9158a81d5704abc1e42f3fb38807628b152fb6c5f679cb5ca745b431d98a5aaf6183c4ed37101cc85d4763838e78a51f4b47843390b8cb5cbec42dd52c762b0dc6a3c18e262959b801d25f58ec31a786262d71007c920e8e64731720b755f0c39c8fd6c38d6f14635e3423eaf074797daec4a7459c7a6c751cd0c83a39c8d378b7a917b212076daf46276318b138765e03990bb1d47ff3ebc4274799f4ad7628bca718afb885f2cf27d6f390019ed5da63455085)))))))
(br 74
(br 119
(pk 8 23 0x7aad95a34bb44a5347c6ae741179c9a73b41e194fef8fc222f52a094ef5af4f69dbf86644d2823d6b94ead423da30c9681b7f2355c2d2747cc772f31ded82b968f48d5aaf0914c1c46ed9ba3b794e522bd11622a9e9ccf929cec8b42f1ebcd4c6212c2d74db20b4c9c35a4babd47cd83586e31b5f0fc348c53c72f4b41aa734a129644bd41366c629cdb914ce4ba4e2124af6821319d18ca35c7b616a446d7efe749eab92e16afa3eaa91395f89d7ac725e918c94b39e85bb646da1396944b5a56e9865cc7e19d188da4d97b8f)
(br 117
(pk 8 27 0x928554e2666bd478c2e3cbe42479097c031b079e9ad5a1bcebedc7f7f8455eaa8c9107e1ffbedf463365eb4b50753ae4987a729c40c0ebd086833c8f51ed9116aa8f29d9e3322372f954690e5364a6d31e977c5f1b06ad651b27d8f558f8c313373d8c8b51f0ed7de6fb253dc4772b9833c904ebca706995f8b59e169b2457d94f7d38f9c32bef48f0bcec91178d9385e6427ef9091ed3cf14d7cc2c6fd2bcd31f1f09afe7d1aabbdf6997c533b928a62fe98dfcc30b8f29d477dbad5efaa844beaf79a394f7df6e64327f2eda74b735d)
(pk 8 31 0x1b653a3189cb99aca532b3bdb3c8f5d1754a84d6e5396a7aa38c6b45d8f868cf9178bca2f6bd5185a7575cca6fa72e321054cc7ccf6862f07abca62b97d1f0718c198bb60ab3d76f659192efcdbc7189b569688cbacf0491d995252f8dbe86bff0c16a363899b87663cbfdb13312fb88c7f12a46311d53929e90a9cdeef31dabd4719038c4dfd85d04b8cf6072aa13fd1b1e592d76fb388ddee360f59de6bf51d5ac31e9c8b83413071b2fcec22ba2ecb14e3ee309a339846340e1b43041101f3d88b559c243123c318ced686cbaf70394c548557719cd5a8347076694253a0d7a54ae8ce09fbe339b8bc33b93167824355ac720c7debfa7b79)))
(br 66
(br 182
(pk 9 26 0x411ad19bd460a8b4e6d45b086376285b439bb6217fbb3f22d9c481843d16509c9443c75aa38c9ec157283a3d00a7a468faa93067472cec96a31cf4a5e6327b289c522117acde7b231485ba9a1c82a35a55294037b96e08ad5e6553b4116d20d6af4ab1f2589a9f0d2fc78268fa264ad6f622efb24126d4b72d55b58b4a09ed54858e93e59b0351c8720d6f886d58828150a8e557b364ca8251ad79ff87a17bd82476ff1b89d47074638a1096e877996a29b96ae5d0bd44971f078875abdc760a6f0862710e64e21f8294cdc46f6333235fc5e3bbf1b53923f965543aea8ee604c8345a50f7f57bdde60a8f1935c650a58c08a15f15e878f8cccc5511fafe852c641ebd14a3fef864dc17d1f823242875a887fc0bc234900ca75ee5d1e4f14e45577987f9e21e08a227addaf548208e2af8c93742f8f56c7cc52923da28f990ca0ab49e7b2fa3c0a47aef35ab11920a536902d8ec54b2f8c4fc9ebf3c83cec4f679e4e6fb2fe29d728afaf5e6313b1ac17148711e5e075890ebd32bf5d07)
(br 86
(pk 7 29 0x61a3eea4fb230716e23aa33c1d54a4abf5cafab97c351f621fec5a62db4b1cde3d390d0a64a73fc14a4839c463b67b2996818d4e5362e621f30cce3e39a31ba1c21ca4e4c32f4b1bdf13a58d9cca73d8ede4073118c5b299cca70d96d1d7678a8a76b19dee712a57e3d5ea9f199d24962e05d0d2536496e6b3a892db525e93481d474c294603e18d97e872fcb6535d)
(pk 9 31 0x1e85f67a8e0b0b8d98ab6ba103fb33e3e2ed3e7b0d396180b3255b1b7944ebd3938e918b0fc4f2319ff8ec0ceecba1f82d1f48a987a5b175c97300e7b5708194d5b675a4f9f9488b61ac0d7296af116aba87174875384e29d0ebfa3ee339724525a8ece62f5514e64b169ad6db4e6ce92a54a1771b0353e822f19678ba6db68f8a82ba6bf881e182ea63b10ea2058c3a8f9197464adbe7838c65696c0736b4901b62a1db3f648d4e512b6b6e5a9cbae9d959da77f8c6adaa38a5cd7298616da7bdb965d81ae51b96a732318c53e49920ea93570370c0eaac51ba3e465d5f18924394cf6b90b9762868ba0e8f94e2a0b298c6e3416d968522fe19446da716d8aa48dce34656d5ffb20a535df34b9864ec07ff24fdca23e87d0c247e4843cb1cccb0c4cd7429c5b24720630c0a5d93e651036db6abbe5a8a4a77269f118a4f24e6baa2f3301eb6992206ad6d968c601c535b70e8d939ae51b5247ab8f2d6e7351628b63723413dbfd572f89ab74e77e25)))
(br 58
(br 182
(pk 8 34 0x2591e5f0b4a5471b7b8d1d88d6a23ce26d522365a845b45b9408b94635505324e243952536a5a04a1d1034911fa2657d16d685aae546a4b982d53f99c6423769194eab555e78a7d939bc89d7a185a32297d6294c1c8f7b3fcde0716abc7bf336ea857238f0dece47fd3ea0bc85a47edbddf6b42ddfead2ec1baf462fd159ccccfcfa0708a95eef316cb559dfe3b35c2a09e508f636aa8f37b4e0d372d414c8de47bdaab6f146e9764f0862dbdc0bf46423822d88822ccca96288de4d0cdbce3ec44b7d13bea6232040941d8a791965c1a273aa185afcaef8ad24d92cc40c7e0a362ac57faefa3c12a7d3af3116367b2e81543477d22206794b8353812f8906334714e4cc53ada29c3a7d9526ae01e93a4a4a8103a59f920b11ea3c196c2ad6e716b82a5bcaa2c95d)
(br 86
(pk 8 20 0x61b4ea4912b763be5a91835fe1789e88ecb50b5d28fa933e3e29a3e87073897d4f9b5524c5a7bbe0396e2066d83a43d5c915433f201f4d88819875752412d6d25968d3f52a72e52e543b99869653b1ce6a39ddd96a3701e880ac4ce19d384e7b462eeefc18c352382a888545c945c4527fa59cd1cb1e3240e2db0d4fe902a3118b4d85b7eba039e42961d116e4b32f37f945ed4f8c661b88e614355b4c320767)
(pk 9 23 0x37646b3b4eff1cc37d3b0cb523376f7df4a2762df11a7478a740887f18f8a723e8755cbeb38ec3b8be48a75c2e1a32ada64b3cc3db36d45d697c2065b15ccc2e2977cc9d0c630a72d4e5c3a40cbea65ef888c6d6778b4ee605c64672fa98daefd24170711e9840cb60c1a7dbf258f3dae7d5f51cbdbf9f66ae179685a518f3647b5b8dd6d10e2db0de66d5a7324ffd7d2ba20f8aef869f21f670fa04165330e0ce6070a06441f90305799bb56d69a8603b2407438cb8a65b78ae841be59e43b0db62d940ab481b10912062ebf232e5f6da2d58bbb8321d139c857b7752f15381466684f27217eb6898772944436296a553956c18bf1f36d459f920621d45cc5ad5e251865ac18ba8f5faf4e42eea443788b763ab4206ad3db11cc1714fb284ea50e1f8e3e6c729bdc213f2eff8bf44a37f629ec1c42793118dcebd174a986f605b148736213eafc3fbfae8bae544428f16e319b2fb6d0c81d8b1c374c1fad4f2a26f72ec76290e2a5f8f84ad9)))
(br 94
(pk 6 17 0x566216e84c4f45e2719134ed10ddb706ff07ac0cac8ffd719f82ba22dab6b92ff0d51c0b731ce2c438a419cdc907862fe31540d89cc5e563611e5b2beecedc0ead816728b61903)
(br 120
(pk 7 21 0x3e8c8ed22db3129ab682191095b6e88bbc317498380e1bb47cf7d741ca4737b71b56de5c2cea456fa19a49e55d391bd97065043faf1dafc1cbf5d8f283a117639451076db8101f3e33a4ac31fbe96a266b9d0e7274331f1f91f26f12e8e6e5e5aa2ec69eb19038a5862612131fa75eb71104adeca271c7)
(pk 9 29 0x174313c9599e7d489d97dfed75d23e3e0f0728e43545d1a0dfe83c0e93376f2377fa8e715794c1c0797cad94059eaa8767942e3d0c7d3caaa8e5635c9ae90d3e0795498f45c07d76797c541ebf18a12b5536ab941d1affc354fb8e591ef7048aabc34da83d54e2a3bfd72b9907041a18ae8d8ddf4032139a74acc8970662d771a4a5a9bb63899b54138ae521f30e7e6e58a1060e70bdc4760e7d196f23c4316c843738b0315ffc2f1bd3e2701f146234e6561ef95729c850fd062ea3e0ef38b04e3d33c5e4f7d8ec855e6eb5d8816fe318b39940d8e370755392ebcfd623d4962f16da2c1e8293f376c4ada40eaebdc6e15dae3d329d0dcbb0647ae741196da3ebf1394c9838be894686ee40936ab945b5eb37b9b1e882ea8b6a53072f8c9eb0a36623f51de609c30561d18acf197ad052d54be8f8571921377442f3f073b73bb3d6d9f916d88c42c6b9516fb21a3173799c96e28b97b)))))))
(br 82
(br 218
(br 228
(pk 7 24 0x36a0eb6d3bdf4bea247ab6bba3fbcadb476140dd5814ef8d4d6dab6c7ff15ca5f425ab922947c56db68395a8fcef9f5817adc914a1c7d6dabf97d7ed7075cae4bfc6e2ac205b0ec0fbb348bcdb46cad74d205bbb223186dfd58683)
(br 176
(pk 6 17 0xf5076d416307f153e9129bb408a55e32338d29a3de62bb99ea7329d6dcf5ea46b875738a9ebd494d1f16ad1e79219722990d1393849b1f)
(br 110
(pk 7 26 0x6d6b63197c6daecf179c80bab5b2d5cc56150ae09a9c08ff7e036fe632f7eafcbe8ef8a5346d860ed1cadaa04377dd02d066d76d15b2abf794a047f074cb80d6102cc75b45b3ce4daafe3c5ed255b5ce35774e4bb27c610d6d7c44d551a9dd2b02c76af3ba97396797cc62f78aff431c50e7896ca539c8b6d1f)
(pk 9 29 0x1b6b971b7391fcf62ed54d2813b7731976da4fe915277e3e457748fb5c3899d169a04feeffe5109c7ea0bf92a4db4bcd37e1accaabdf886a7b11c57e93b0eeb6a93e9aafbfa3e76e3b3f8a59e0e0bc1d4c39aa838872f6e1ae6a502c6943d69e243839ddf5ba91cc35cb4bccc4d85a28c0d69462d4a05ad4439818fba8871f868374a5b6c0bb940dbdbbbc0bfe181194b3c8da21a51731535b6da5e2873d66a03c7c37ad10f3be515a83f511aef7521fffb6a39c0cd267a1c5e722a05b6d1f6ec07291155a5345e111744877f91415dd5ca6ec4530276e3ec1e4f8d5b699fdd56d55156d4528439949691a8aa56d816ff47d5a22b91cbbf9226931f687a2fa32a39ece30a21513da8e6f01c2a286783a153e5f51cf78a17c7c43a882b49ec5ee5843f17632172645157b9450bcdc60aa39ed84dc3b5b0eeb9847f1178a97f356da3b1031b739686d2532da0c45bbd77d55854a20f74ac0b1df5b2aa990e1bb0a8eaae65e94dc98c0e91613798bdb6a0b5cbfa35b1b151a940b48b6872b665d27d81927dde3bf09a574568338d34238ed9e8f692f98d1f91))))
(br 210
(br 110
(pk 8 25 0xada8ac2058db9b7f51f0166d818f43bcd9b68a1b9a3bf5d857f61ceec7c3a1141d05aefa5b34361f6d08fff47cc9e4de08ef601f0edab0bbae04dd4127477d7e36e2b0d8b36d370aa8debaf40b528ad1f61caa3437a1a4552047e04822ff287a8f27db4a51785e61d736e0f48957ba13a14f258e583585c837c397cc92869fc4f0785b1a2f5561d491b686d7799cdff1cada76efaf2b6d3cb7aeeafefb47cfb8773209de0a074d6db0ec2767d02c76c39b754bfe11b649e5117f636e35076861fdcc2635aedb4aad7bf91f5d0b7208b74d79dfc9b1f38b432b1b1ad1dfc717f71a0af554e2fad63b1b5cf2287)
(br 140
(pk 4 9 0x4bd21faff5d357e4d2d9e137116caddd)
(br 176
(pk 7 20 0x26d333eda967a3e916108a84ca778cb238e1ad0e288f610d3775b3aaf74318befcc6d43c07189a9788b1aa59edde6a58a5b834efc338cd98e0ef6d46fd968636f35df3ab084315eb477d52b5c8da9c8dabbdcc7f23b2283b432b)
(br 202
(pk 7 20 0x87c2c24d6625ed14b1c7e8d959ddb9c0b18ff8e3a58e315fbbc139cc21a77da45e6bc2c56bdc23ba2bc2f03077e166b07c334b1d73b0ea8d76784ac78f01e3e3ba5493dc68525055fdae2f7766b83)
(br 120
(pk 8 24 0x2d5941ed1826bd3e5ed780e5e69fa0eb4ef188b36a0ed28a6b86b76692dc07d0c0dd2e6775ae27626161fafe372893359fdb6826c5c407525b693d555ea507affca38a5e956932167c5ee35fb97551cdac7e3d3a83cd826e38a398c41cc80ef63dfd67c1c12fad9729ced6aa4f47c7a31bbe03eda710d4d85de65edce7a4261d00ef6f35155131e8db4d3e8a4b19c51fc72b15b7d2699df45bb71ec829b4464760f0d5795e9e511b7c73eeb651b9c5fabd8e9b442ee307de8c7ad16efb236eadaf57e6cc2f3c3f6b0458cfe5ffcaaf0480f8e7156e3e03ccffa54891c23b6d278ec4e0e76e2d85bbbe3636eadb1d142518a0eb117a4a3779b435171a68c5071b686621b053be8f80f8634a0839b72acbdb)
(br 160
(pk 6 13 0xb7288c0e78754f8ef8b6bb09bb569d022e7fb0946a452b76d47db6dad6ba05849e04a0edb45a3e7039e72adaa7fba73)
(br 192
(br 48
(pk 9 25 0x1066708f831d99d0b3da448e598d83026dbbd09d41d2cc369e67798ec25048e679df0254eb1476ca495b0a3c17ca0d1082d8189d4abd4ea3f86217769f10dca07b2767f776159139de542fa690a7a4f3da583885c78442ea23c283dc0c1856b2e22f5206a3efb07c33b2b943f0e8d386b9456074de77cc26142ef30cd9a813a23aec60f5ce6730ef4c3e0464ef4b17bbb1fdfe8fb0bceb4c30fe2b6156bcd08d8bcef47df5dd9ede54bc50994508ec3b961be161a4a7b62d501d1e363c9ad497b8da3c7ea7d080dc30a36e2aaf362a59ec4941d55c6378403a1db0d63e158605bcf2479ba5bdcf6a49861d339de3781c766db76713bfcb061a8f44de68fb152eb4039c636e857a8f887e8dab4779e8ac5e113388aaa4f38142fa2ba39c210756af51f1eb4f94f2aa9ecf27621c501f6ef64778ef35376c3b95ddc58a21b058adb1efe82b0b9)
(pk 8 23 0x6cea4efe1e3a7cca36fa84c09e9d92cb95a3d5a8c0b760f2c20e862cee8749df3ba860c3510c1a2884ae1dbe9153afe4f6378a03bbb862108aa9f33aa6df98458c48e36c35545e906cce7999fd1f7bb8d0671882f23f61050fefc4701cec9e8465211fb637d884caef0ef15b66040f5477e902958ef159d91deda1d83507795359e77a13818b5e8c377d547c2db5b959818ad05b6fbe22899b0ef14f4452eff1828ad8a3b04771b520ac29798679987787441506f33dc1373ed062b799aef814680a853a365e039e80f8aad38a3e7bfa6dcbf690d6db3c357928f94bbe15854fb9))
(pk 6 17 0x1de19dd444ce0eef52554141735375fc8a361be2a77c6b6c2a8382ab4b409b612b6d4efb5db50d7ccc9a071aaaf75097a3b6796c0581c6d509ec6af2e9))))))))
(br 140
(pk 1 0 0x7)
(br 222
(pk 6 20 0x7da1c4e4fd71516d7acf1b01d89ae2b491cf098e5e8f8c70e21d4cd7138db3d7a2a76e7328a1ca6c3a3f16616798d818e04d78e8b1583)
(br 110
(pk 8 29 0x2d99e0e0168fbeeaa2d876da7d9d85bfd1b343c203dce0dffbed091fe55fc3a5545be8db81049c5c6bbe3fa8e2f33c1d877db6d6d5ee335407820f0579bfd346e70391db6ea480e5e0d70df986e71ae6b1e6167f7445679fcc2842703fd80e19b0a6b0e238f2f321cfe3805ebb3c4e76e64a922db0eeec9f2fc320e870c9ee81c76af4d47b0ec40735a3f065fd7e43bec5b3130e8ae62b)
(pk 9 31 0x532fc1c93ec38aa1610be0e8f51298dabd89a1949072f47c0733e3c07620951f146a46050e31479c48a1d3730f8180e43f24d22733cf59c66a3b479de7e4bedb527dae5493c9d7f4210e0e6b5fd9fc50fb11db68449e5f35efe5cf9e43a1479b80e5ea49a54d8747f1c059970a6ad981a2422acf0b92d47cce33121cfcd23b629a8efc0c4306417b11243693f8e2dc870d5087cf36aadaa221fed7ee62b06604a0f1477886086c54d5566661c0cc08616b072a2886e71850c79854c698b3025367bb73817314dfe732fb3c5eaa570be859e23b3e55bd18a0b147f51d9f5e899ccf6e2314139af59f3bcf27b371eb734398ceea890e2a04b1f6151da198443d50769016edd8190939bae812fb5d91c6e0958a713bd84c0a3c07c0d354acf22cbc6d55e547f1cfb6193e7029b06a48820a3f825a57f3547d3487c31898cc256c9))))))
(br 74
(br 210
(br 174
(br 176
(pk 6 13 0x9c1d5aa3aae1baa557f85e6d925503ef55b13865ac5c62abe79b72e2767bf955d3aadaaaf7ec0f51de62f177979a4583f37341e2f556bb3e3c8f07b9)
(pk 9 25 0xa5a55fdf592038eb7f2176b83c5fe44bd1292261d77f2cf05954683e5b756b65d36068384a33aea975f62e7adbe436f41b617408b708edb3f2453b7aae43e4c944b73b4e3d51c56cdabc1f7a9e05c9efb072717f5b5286eabec550764a0c9fcb9546cf627229cb3db62f8f2440b2b60ec409cd84aad5144a7b00d7f02d2c5b8681c37b6489795bcf9a5ce0d51bd5fc4ff2a8e2fc1ff67e8f3922536db2f4169648eb9ed574912a8e3b70ea897f90bdfb6ef4bf724df287bfe4e63cbfe5c734a077a040b3676ea51b8063f0d4b1ea0a89adadd1e3911ea93c5f85ef573afe9108edb094aae5ca54bb9d921cbcb1de8edfe86e8ebf5ce5f88e64e90bc17a57192e8f2793864c796a751eb0b0cba797d47d7f3eac2d1ee2493d408ebb6479f7d43a6df9912a2a0c1ca563161b04cda102f7a326bbcb6cddabc0372ea234d702efe5ff980b2f06c9ce5d4a37f935c9e0f57806f356d7f04e9ee5d057f3f2a3807b61ac90172cd7d230a8e2ed251da53c9d27bee882fe669e5ea823809aa26466534d1529b2f40611cf7f2f7e8369e4b93a597e34bd3cb117b935))
(br 192
(br 110
(pk 9 24 0x38ce30909a75b1817f51edb79547799b612a920bc894748eda35fa072bcc2e6a422aa22e30d75dfca6a45cb93cdb1630d4e5cbbf92784a14f4738fe340e9867a05b7350581a6bb687f35cbd22fa17396b1f54e11c87ec0d538dbcafba513ca93929ef453c7cfa7bdb36e611fe2f0d5db0b5b031ac24e317de87f8f9851bca13c78358704acf606fb796691f3cc3a469a1bb64104a1a9d7503dfe2f30f568e0ca2b0b0cf6ae0d2f70e8f816833db5efe55c116332fff2b815fafe4ebca58f2ceebaef8fc8c34abad4c572e7f2ae26f66106991c4fe5023f3dfbe7be54a0d52bc2ffabfa78fe517cc1cc38af1be3aa1b08a5e79563e38eaf9455ffcbce47ffd270992c3a345ff960c371957a3c6a9d0257b1bb268314fe52a433f7ae1ed1465b18db9752b3efa8f868e49c10dcdda11b70437830b9b6cafa8c47915ec8f917be1a79cb210cc9d1bfd2bd189e12d)
(br 135
(pk 8 25 0x36e8b8e8aab3deef36ba8e268f328cbea9c7e5cf355a0727535c78413eda286c362f3f2af45a18c9e80ee36b3f95cefacf03be3b1b22a0da189de45114faed6efb751ca38768675b9c0e35db31e61ed89985fd1e5fa27c79f865b6ca1694ef2b5ce4766bdced2bbe911bb3df5ee26320779c11f4bde6d602de530b538d78779e811872693b5ee70d0bb3c05b0fd919289687a01a5bfc5a7107134bb1ac51bb9751d3a171b795ee26cf235fbeed87903a0b8ee7f33e9f8c33d5165309aff52d44cb1e1f867fa711689d05ac2501c1b5ff0f186dc5ebf1b52b6c7953fd11c1190dcb43d25904456c96afec3fb99d106a0beafc4eb974330db632fa51d0c5aca3cbf4fc1b7c34735)
(pk 9 32 0xbd30dae8faae9161d25ab44abc6232f28cd2aed87bf48b07289451cb1edb65a171f264a3e6cf1b53abcac34b358aed2aadb4601efcdb8d4f917bfdee323b79a8c588f8d9e929b27e2334b6d088bc2387b2af136b81ca9a095fc94ef64f55c762d7b85c65e63ed8713a8abd19f2f34894ee3494fd9e6e2abd9c51f5283d9e650b8edee32371379e287d0f09e3d5729d5e8c7a1303b6577cd792e130e361b82f223ce26d81611dee36bfa23bc333e4d77c5da5b6a148f86963f650ceb9872f0bcd40e719685a960f7f85f63176e3e5c9afba38d930f8c7a09c272e461f93115d7e9b635718b608e35497f13d7289784c247630d5305f457791e407cdc2c5ee3231b53d38dacc377cff137bff44704465a51ce64831fe9c5df3d4136a1a9fdfec39f3443f0fe6c78dda6ed9b864c32f1468a26de50d07b142e7979834bc79cf611382fd0f0e61c359e79612a6ae232d6db9)))
(br 96
(pk 7 21 0x36ef6d71b2b6256d816a27933315cba47c9486688f7b69d9f048fcf25d731c0fbf2c7119c8fe9ebe661ee51ae6c8c2ecf7d1ccfcf65a5122cb43f1b4d47d746ef565115a4475adb03c1)
(br 60
(pk 8 26 0xaa679c622616bd536e02d7411d2554553334f2ea48551105e86556b9e7c62f7d18c5e1c72628b3da891ed86dc1b54d0e3d87894551893c7601a95e67b1ffd9c8bda4db8451eaf61cd44d459846b3c36ba5eb96da611a9d9c7543b1726e9cdb96a29d5534129b2174511c8b6efc3ed186e906be5c65f97bcd9e0d4f62865c754ab048b96620e075c72ffb8135cfe8f794e2170d0c93f504f5c5db28ae10de519c36fcfba2cf867e8fbc2c4bfaf0d73253b630bb975fb6ffc3545858cefbc61da3d5e3233b0b13512ecb1f7aec3abdf5c6db7b0bb8409638a47beb9174c46f4f8f7d74fcc23f36d88dd8afa173586e0a32d)
(br 48
(pk 9 27 0xe35797a5e72c2c9e9a64b482c8a5d33d8a3c05c7cf535017b607787ec5b98a59f69e39d53760e038165fa8fd8c80e353405e93145d2403d52afa98bd835aacf3769a62fb1ef4eb8e6abb68ad361b33a9c6518993fe16e76f755c9a0e8f35c16375cb3cf58b29f0e16e7d398497e5a8b61d9e184d5b6855a3b4d413989a2264db0dbf025da3fe1b6b8458755393397e9108e728ab7e11398f2ab0edb2fd5b9fe530e61ea976ae7d934e6ad41133119d2ffcf5aa7ab760e67af4e4c4f2c2d1f2e82e8c3745ae67b5c7ed6672aaee05e508b3f08072ddb099f7ae4f03875b0e6b3a459b754bf72628f7b06f5a3f3fd6a79616c53da93a77c95718839e99e4f07ff1b1b76b989c9ae8cbaa20b75cd4423f1a23c2ccf5104a3e585aa25e9b1fa094eb52e516e16e0e7f0b77d792bcbd1bfb3947bd98704a76e8fa694ea4fd930f571e4ddd682e08664fa8c7ead3d60b148f373ddaef6e6568f20e7dd11fd8ad7479ece4baabe90e7fe3528b11bbeabce3d2d71c6624635ff6b2aed8071b858c4ecd75339a697f98abe3caf7bc233e749af2f7514b3d9ec9f)
(pk 9 29 0x18ac42d5530e5b48aa488a3b19cc4345a35bc8386384da2df223cd646fa32e45c35a9611e5a3502cd9c26bd730e2b6b248c7e0ebbead5edc6ed15052d1636d7058c5ab2ed2140de4f2b3c6c22aa7af18ce281d5c9d411d68b2f75ca49687ef58f02212a3d880e823722b6c8ce55a6af90b40efab55eddef8dbec9d496fab483ac5b54e15eb42da0710c2db1616d140cc40b07694eb0b5c85a671ccc3503a2b642afa8257dbe5160396ab6a3df5f6527cab871b696b8ff225b8d90d40e5d3c8792ddea5d3285b2526f7c5b467503087ec86a92d2c381d8ae045b5a136ec09bbe3f917031190975574305381c7588addaa9c7473af491338dda3391bb17225cf3d5545ea481d77db1a4575f216ec5a4db8ba19f1feafa33c88d4e05155a7222a3f8a41466166e2d468cb95759706f3a5bb985bb63b95cb82d7c994b502cd90ddea8f323182519adb67945cdcb906442e0b7ad376097933cf94d0b4c9e51605946b6599e1755278b4cf96468b073d40e19aa173767151459c91fa180b3fb6dec03b67485a05bd436f251db6928cd0fe62f609fafd01d7e8f916493313d94e9a4c5ea9d7d91ecab45b24cc65cd26cf2e7a212ef92d74b6904dd8a5df3d275ae5228e5ecc45ba7))))))
(br 156
(pk 7 18 0x22c30e7d54d4789c27536202f49174926abe25154f3f6a719f54bc57a9f1cdb4914be46d35535be898fd1e6969bfdf65934a784a27f23df69a5f08b142419e68e45b030270b35a8e8f37)
(br 174
(pk 9 28 0x3d8d7fe456c95ee292a099455fcdf46a6b55154d81c5ec761cc97c4ecdbf8bf8bee7d72ab89344541998220d52ace9f60ec3932957faff520bec6b26c28c0717e58c3e67b3749e5f6b703a5864bc547baff50bfecaa8cf3b6e31db3449a7bc2cc205becb239c5874e866c351d81bd60944a07c27916e7fbe4e2c39e5831b3c0fa9ea8c5fd29e53467272a9f8d2274d6cb0ba21ab2381da7ec798fd7f4a96792f8ced6842ab593d9e8b39a6e1153d455a4460ff6196abe97f0cbfc2c6b3eca8fd0a89b896f3579c57a451ef5f848cf92b69b2785ea908e335fb30c1344049bc3b106cd436fadb4c9f517a2ca3871bba445a3071ecdc36c63cc3186d94217838dc677d07abc058a857ccc97ac84648386c570e0fc261c2c0fd207a304fbdaa7e21794d2686cb97e8ce65ee03bc866bcbdd20bb89cc3219d6ebfb0b133f2a8ab3daf2e8e22a58992feddae37645f52f98919c63cc384e65a5f69a05d15d)
(br 192
(pk 8 26 0x3f0fd5e8c192ff8eab632d45b44c3a5b52a38248b0723c46fbc37b155ef14234d1979fda89b8d94791a8957ed27c6e29f6dce32f04aef9b54d23fe88e3f844126f23e85aa71396e30b41f0a58cbe7156d1b22dfa0caa828c6e9978104a45c7d8735c371f0dd29ef54648fad919f4fc66138128fe8fab6c39686a8ffd3f2db725af8f2b020e3f373b12482bf4d57fd97f14a30317fe325a0f61a8e7181d7f41825d0cc3571b3c0bec471e41d79aff3fea3ef5c18b2d4ed9c26dbc12302594d610cb9c6bc6511a84a9a0b49d3411cfa5187ea6b433ee1a9261bfe08d4b2812f200d078cfb4a5f9944eaa7e1a9a529c43532e71bb9ea66355284f1613fd906a87ea6cf838caf5c3a1)
(pk 8 26 0x1f64bf35cae122b0e2fc7de5aa02d4b91d491c75e8cbf57956f5ba6795505874d7255b55e22366a6e76919255f3df534bed20e03f1932e0b224917d40e197c39a96168f979555e03dfb4dfcbfa2228a856fdae93ea2d2097ecaa45df8aa0ab6a988b53038e045a8fc4bead2c3c78bcc9279c42e548ce0947c4d446c973d9eb051f54d49194d355e5f6245a929aa517f4922b431fcd3128a8744ccc9293b69f2157d01735f7ea37545ea116dbc78a661aa0e7ae1c8f62525359eaa64bed87d3a117a7d95678cb9c5f25ce8f07292a67deda15c395b68832e1210c5eadabd45c9f33d89b81acb4cfc355ae00d4cfb8793e33eaeda17992e5d4956d298db12bef4db4c5a918fd987073080e4fe042d9679511daf65a7137d19c8daef95d)))))
(br 120
(pk 8 26 0x1153fdafef1eeb8c7e5feec2fc755cde57d50bde2bd3d4ddf853bd8b934a8f145cf3ed45862dc55e2c92a98eabf6f1d2156fda59e0e133db1544b70220e8ccf03bc4d927a594d4588beb605b855ed17d437f5a8852d9bbe3884e8d2dccab9bd5573bd6338ec6a4d27364c4e62ad264374111eeaed69ad2c2c076216ede7316d146e6ca5a88f6dd95882e6266555c645213a20ce066562a5919cdeb51364dd8a424c67240ef594cc914bbaf15d)
(br 156
(pk 7 17 0xde9e17aad2cf09e684e763d97b030a7625a7d991568f98c50410cfda4644d08ccc8658c437d1fb2a4aa7e2a65b3c5e2594ecfabc78e7471ed1ea3a5b033251f32b1051bcf174c8d3462852567b5da51ec71594d818b71b91e45606bfb4bddcf08a779)
(br 182
(pk 0 0 0x0)
(br 174
(pk 9 23 0xff309935a3d05a736b557b762b0c5b774d9365f7ac5bc20731d146f13bf85f87f53cc7ef563fd8c57dfab022946ce6b9d7f49ff52b8322f6138bdf25f195557fb5ffd58a1d3df0bdeb7be5fc5ff6717f9845f5747fa9efb24f5a86153397cdc6ec7baa797d8982a0b8d185e2dbf961da437572fec2da5845b648cfe20e26c4cbe5ea96bc33ebaac2c144ec395e0e365f704af461fc7b10d8c8f586c7e6ae361d7b54aa0ed97702c2c62c72db86fb730eb91fe2414647a28de886a60837fb550fc6e888cd7fe2f17cb786553bafb20e36b9421824545b2cba77dc784a3871f60fe23c5b20e8d527cd646291517e6e6994155b05827c3235fc365b8646fecbe1ae130951998be588e3fd4c38db1420d5558ec381727cd952bd7c91aefb77d8a4ca8496270aa2152f6bd3ca3e299e4b17d5f318a8c7a69870f388afaaf1314d17bed7f00c0b11cf301785f6ee4bba6483ad89bcd87e087557c1749433eb72bd8a8a58c4bc454f3cf5c96872995d)
(br 72
(pk 7 26 0x3d6c3bec97a0b4b1ae9db94cd4bec9196beda45b7181c07adaa3afd8f5b24fd5cad85aba62bdb825a48d4a70a73ed8104a072d5242d8279425ca45528b676e32ed0cb409edf65dda3e894c939e067acb7)
(br 192
(pk 8 23 0x7e7b2989d1f1ba3c3755f0de216b15346e6eceed5c83f60887f258f8a508e0a5f7391fbf8dda681d19fed78ff501e8b4e4b1fa8948558f35ee7190485b37d4ab1f6165305c2096a918fcf20aa2c28f616604eecd3d4bca387299eb7f3646f0866b28ba9610cc21bdf6c9954e0dd355df16e4f8d7eab5181f15242f98bae8217a0fb838576a53a61091b1b26160fc61bcefa58a41483bc9efea7f8fdaf0c25b641246a496e9cff01c2a89e41bad97131953824b586e051e96d8d5b736b85495df23f5a1)
(pk 9 29 0xf56b8a918d6b55ca2d69606895a714a2a8f4b1dfa996ae7981606b9c6eb9afe3161cd4978dc8c635e29266adaa202c5ac39198abc0b7ea73cf376a246af3161cb6ab6b4f891ec260515490b664a5b1572b0356d69c52ba1848a8f98e79bb512393e22d7bd6a4b48231037a96ef16066ec6ec1727fba5d1546ec16bf8dddd04af5c9f29a925f69730b4c5eb302bfbede2a397549696488f64947d6bd3765361c1c63a76d464a3ef17db3c5b2999ec5a581f180e03becddae57adb5149cc5b308a7ecb4914a77e524530714a4bfa8dc65ea84349412f14f4954aa0e5b0a6868b0e237dc9f24f8b61fa282c7c0761c2d93f77cea407ee8db0b3651f5fda54527d12b246784a53686ab91404a152d57bac4179b2e34948a7147d12fa85b875fda4a6338a58a3731c201ea9548d85451f4d315f82c2fc3b15a769f102de7a68db5c55a58a094a6c3981365a716ff670301c2993e3662a3ab6b0bdd81b48b65328ff6ba1d))))))))))
(br 82
(br 156
(br 97
(pk 7 17 0x2cd9f3bc848739768f4453bcf3b1ffce643bba7fd6ca3b89bfca63c4bffce353972b14a252ce643b1c43ff27128e2ea04544243808021ab8d6843bb4523d3bd1e0a6a6f1df8e2ce68a8d)
(pk 9 25 0x38cfe823d164238ed9d68f1d9f82824b30acc434e4c9e7ae5f0bc23e79e62ee61666aea585562c4521ca8a41d3085dde0cb5fba8b38cfce4b31b3c73c2e76e5f3ba17bc4ac895aecf1d8bd06a87f490ec52fc9e22f120b95830566bf74b3f16481da3e24bee5c542220676e16d3556c1b6d2d91207f2b2f9cbec544f79deb9ba92167c3b3bc845c0943ab7129a1a3ca956c7a14f12f56966020b8d93954d73696bd15816fe01c70db8d92242f838f0252d86de2c8fea401ad8559f110076d0e655e236e57129efda439662ce8e3d63cd06c375b0e8d45b6789c1ec9596656c255683ff88e7a185d162a2b1031e8a584ef0106dddfd48721a4f3601c70c9ad675f74732f8ab437e416005061b133cb1e7b3795cd56d1ab1ce554be27134ef3cffa395a872926276eee8054756d4526a0b88566f3eca93508775a15930af3ce2719e8bce435b8a1c2daf13bdb1899c9882cf731ed0df5d471ce385e9acb68ac190e3745323dd9f4b2a4262e04d6e351c5c16c92a108f3442be7b9d804e43432b2b7ae094e9fce5f62f1a89cef165d66c48f13bc41d21639debd35a4a8b679f83fe7cf6324f3bc763fedc3e7))
(br 120
(br 210
(pk 9 23 0x1e696aa3d15b12647994089d9f5b5e715acb98f224b073ccdccebdb05038eb2fb699d6db171e72cb8f3731fe869b9d66860e03c88b2fb603e38088239b3c05345b16ef3e758f52276e6e37992e08472792de42e7b0473705768ecedb3e2eb76b3d7e03f4734180f04826edb67c17ca1d866073d3df268f4ddcb0cccaed36ded5e3989c3506170ccd67be83370b7ad323dc10f476153d913b5a4f652cddb3e2b4b3f47b8e4d628ddb6e040ef2873f3010d13be8ed9adb2fc1d4a7d9a974ec459dcb67c99041b343bdb47dc656a79ac4fed20c7ff367803e7269f86e279dafd8a6b227cd9e9d730c850341d7b22b6da3e2d552c7275bb05525fc8dfeacb84a494bf0276fcc7a0a7d3701e59f4db8b3b12532aa09419ac6cfc2e1d0adda2d41ced2dd5b686f38f5c08bad64dcf87634aa5b0ee0c3da4936fe568b97f7d373cc1a5497743488d491270109bec7c0156c0e36fb6c9)
(pk 8 25 0xb52b44cfe7b14966aaee976c71cc5c20e465e792304bdb9b84f992d8c129a1d6906fc835d0d5b5556a7993024c911024e6ddb1d36241b8922501ee990ed47d3ae27e86e327d6b67d37ce225342e8b224ae58e6f62648fd166d648bf2fbbf0fe37db16a206f5b3efa292e96e0c804ad9a3f1a8f82e32aafbcf3ecbbb122a4e535e78e0b75b4b71c76c73911c535b6c715bf18ff4121539990b77d0114a3e8b5b0763764cc8b5f3afcfc913f4fa1d1485c3f9fb6c9a3cc9e38abec892d662dfa91f65899c8d8ec027a15a0d27cc96b8c79634ba8f89ff63b07))
(br 198
(pk 4 8 0xcbe9e6e617eeb1c553587)
(br 84
(pk 9 27 0x174d3434d197faf59f1ff8c71a5c892c736131036c9e704e054a4d8fbecba2397e760acfe377a185028d96a3b1f8d44c643304badf758c824b551ce0b1af47f3b72ebecb0e962b3ecd691fee8e341e042b9a3f9b381725fc29e6e05e527a59f861f8cdafd35dd494145c2b5fa442b053f8471aa0b8161343c3aa9df883b4bd0ccf66682af23f9f4d794d95eb117a648eb4d33305048d58e10e87c0a09b28f949227b82c6bd011c389cb559ce058d65fc7cccccbd8fe044bf1f287ede489e3e50a148a923c0bdd491027796a8f639df9028aa0bdd7e7f730d5e2a4b1dd485ef14954af28c908457e9a15e39363c345b1cc40d4a2bbd3c5db8ae8623e37cd1a8b696bdd0d739b22a14bdd8464547f73c3ab5dd010b65d14ac961d9f3ccd59ebd0b8266f1962bd0116c0b7758099717b257193dc090a5c2d95392f51e1427599821485b013ba2db8d3ad04c2c55aadae071ce5f814d5ee6661f959bdcf432f5f63517c5cc905cd81288e16d2596d88bf9a0205c2afdcc0a9e1900b93f8a97da593c7336171dd9635cefb1ade9dd2b34301f1040c892173986dd2e0a4f3f9de293264625)
(pk 6 18 0x19ef35ea587e6ffa1fdfb08b8dc094283f37af4b2166b75794b0aa853e6639dbb15b977ba9d0ec17dcfd045585c0bcd3a3fbdd7ec73bba1a5d7e4c7382b9733cc173ec7)))))
(br 194
(br 66
(br 156
(pk 8 22 0x2ff15782f4a67bb6680bd725a320cfc3dfb33ea82ebe00950658f3f1571a0b8155388c5ac09411d9afb4538ed573c5e16454c78bc7a64b1c7b97f88b543bb429c6643a925462ed50332cf85e19edbd108ec42545cac5a908bc2f9ba617a4a02c221ba3824de11ca8b349558c9e7b678fe3c17aa31e6de8d427dd0086c3654f63716cbd456789b032b18ba585f34be01d3897ff434ea946df6095571bb5b3bd73b97138d45eada5f2ae99dbb109dc9e65df69b3c42b3cff6e1)
(br 96
(pk 7 21 0x369a0b2f8f75b0160fd4aaec39142fcb35829ed5e359b165e3d8635f52821fcd20f69c8f71c79acb85d14ef0d774777ccd9ca58af1ca0631cd82c08ed6871cf68a8f4c856020b807ab9a6023664177b2b65405a782f5aed0858d7282b50f75b3b)
(pk 9 32 0x675bc4b636eeb3c0e8f281804edf4d9eca92fb22055729c139b489baed478b23d55c762d648912f9ad1e6f13d339102ab94e3b1656a3ba39c3e998b3c22a3a9253b0c591719d784250b65381dc6f58f4591f874a930347bb6685903959d4b6a05ab61226401648c9190c9aa6d0661de8873e6f1ee101c6f3d3411d535379acf6c0d871706d931e3b70b3c02f08f4f6651b9ad1e8216fb6aa681c3ba64b2b5988f246aa8e50303825009b517c1641b103bf674ca915bc4cb86126aadfc9e725b61c426c27d1e2a9ed5f85349e8f038dce5052c11633665664dfb21faf8aa45599ed2d472fab45cbf8d9c93df611c25184546d347a0937a3dcbc18087ac74cc236622cd6c57a182c994b1b9186c0f17719c9c4ca2cb0cbf997030557a5823990b28706fd33226b2f060dcca0d86cf919ef852d6616a2f5716abf9581e1720d65c874b15aae7e21e68872d467b4ea4f411e3c9acfa94b376a0bcc151ebe2dc7)))
(br 74
(pk 9 30 0x281193a919e045034a829a0fc6c7a0cfbf2905191ebe1408bfd33c33d49e99fda0c26cc212f93817981c1ec311de58336dbf8125a85c355ec42485c6fb13a0abcb51539324da83a5f6785f0e9aed189ebeab54747813ff464e483177982eabf78e1aa44c44cc5956a2cf9013a9152e8dc753da3f1aaf1905864f33ee1b6367d06461997d4b6d639f4f4f3093ead42ddc43ffe4e462fb4f0b9fcce7dd5e08e54f61596bd0aa34d01fb4edfa639ee11408dc1e9a1d631091759e9812613ee389ab467b4c275119f8cb589e3bf28556a0322ab3f7049155a0e9ef4d9f15eb3462ecea2e3b4113167816063a984b5579ec7e0b1d8b26253898c9e83f7f8b5e65ab0e3c7d6c2ae0882c12ff85d16533350cc184e7ee5c37475699f1fe2179cd2864a3ad86abe67fd99e5faa2d74c54f723188c91a58f58e928f7f4be7ded08acc46d62cdf4d67d423b19ea44c47eb1b91e262b1a6be4bebbe204edfdcadd2535fca9d1ec1906aa7ea3ab7083d8f2fa92e5ca91aaabec5956b431f9d5a60263)
(pk 9 23 0x64fa7a7b99deae520a311b819176974025e8f4911ce387e0262ceb2f83ba60fe458e4621e6fd33c1d16a2897d4914c7fbe20740b61cc48703a43e38b975661f235fd8f47ef12eb1c8c022d598b3170b5598d78e7176a8e3d2cab5b51588d2c5a4b67abdaf8e7108bec6aaa21173782fe63158e42f35e82959911ab776a0aaa9256a3a5914f61790e38e412177114723c7664fd524acf74a5551cf7f613afc4fcfa6bea497eb0e91df6ec8705f4d5a631758b954fa3235e5d331cc67d467d0d23827f8088d57ecba36a0be39598e13e2c8fcf6f29f4acc71770215990fc7583608f68cbb77c450691d5c565f27805f4760e274be1fffe385c2b6b1504ff021d63181ba60223cfd18ecbb2c1a870f4b51ad65c0205b6d197177fa9bdb90e6ec7038ef92e98fa6503ad75)))
(br 74
(br 210
(br 156
(pk 8 23 0xa90d2789e4e5eeb89a2e6c6cd684e5a139fc27fbc7325491da9a7d1f8d8d22a8ed73dfad37613831ae39cd4ebd754d47bec5e0b1ab4e65384f572cc7f2d42e02198b0a75e85c5afb08e36a513e39cd179e0de3d505d9e9a1ba676e1ab4e252685e9bfe5ceaa7fc5e783b17a949f9eab7a551645bdaa393518653436111729d5ebf9cda6aaa3eb8652c9e639acdb9e59e192d233b4fda6aa34162e72ae4fee3b6b776817d34d2620ee71a8eddb8a4dfaa382ed625cd398f11bfef441d52eb26ed47f991e6e6b86ab50049eb44ec18febdb915f54756a68b5cc45c1825fe36e058edf5472b65b12e1)
(br 96
(pk 8 24 0x67991fabc36ee46e17177ccdda8e4d17bf6b4c83c84375e5481647c4e0f579fbdf0dc791f9e38cd6cb430167aa3a93b69add86b94e22c9151ea39edd1249ce9ed77da3eaa5486ddf6071a277be6476fd9f88ffd9a47f0e4b3d8ca927feb940fcc36bf7ec97593d87ab9ae9a6e3b53c85ae761d3504c3837f25481e196b3767d2cfb21647f4f6e0f2019bf5f661f999fda2a4353f456c9e636e01b90502f299fa0d791f8dde62f8e209386401716b71aadb3c769ca589f1c65081bade3cfb7b5f833055263becd06517cc76b8be9ec8cc9008440b56d9ebf0cf9a3d0534d98ec355c0f49db01296fa0103aa80b3201db387524ad61ef6e89ad9d901ee5419ed86453b)
(br 174
(pk 9 29 0xe9ee1bbdad5046d4ca5b0c6b67cb6817bffa55ed1e9868e6db1e67805fc919f7e696bf816c3a2d541c4f16d0bb0e05f6dfb376ea499812461e4fb673d91e6aa1d03afe2dd9e821a96fb27aafb63589e0eaa8ffb23cc173327c9fae36f14377b4b7d6db77cdb5b605b3ef326e1fdf2a8f3329a3f0ba45addb63d76869ec1641464d96a3a3c320e3cbf51e9e7d81eae21601bed87799bb3e02dfe3727940d473e96dc33080b241a1ab8f810cb90daa3775ec3af409274d5fa3cdbca36ac27e610100608cae679bdb5b947cf81befcb16a6e7b8dcbb7f067dd9fd730a31085c64ba721aed2453febe4aa458097a9e7203e781e2e09f54d5e68b3948804d8c37f06f080df984f47b19488bd053473e6cf45a5ed87edb8f830b3c397a61c02e5d470d2309df9b57be83d229b855a8f89)
(pk 8 23 0x47f1ffcfc1255d6a821fa162b3e1d93f4613e4b3d3761ff99e62e1faf5047617799e6b57b2ae3f96e29cb4ba7b8fcda9193bf57a5d61da18850b31fccf2b93e96e18f7da9516110d686374b5fd5b42ec3a3ebd008ec465acfa09a984618f2ea3e764d91331fccfe284b9871879864fff3637231772c692823e2bec847355ef61fb287f329d91e3f83d348fbf38b142e095251f730ffe070b1de505d1b3e455a81e37628f4d935a4a399ede527ff9958e398bb3e02049e7848c84097b3293244032c47afdcdf6522c7bf884ca92b3e0b83de7c65a8306ad))))
(br 93
(pk 5 12 0x20cf31ebd38a75a67976a3f3586a388dae3617fadb)
(br 174
(pk 8 22 0xb80eaabff31b7ee075ffecbf84827d878a0c9f824041bf9abc851ec504949ef8dca86e6da785fe97f2c6cb988f3704fed9bb150ba33dcbf172797cdb7e04020f275b215af359edda45b0d54f7f7cc4e6643fbd04719152fafd2d7a6384af7d34f707398a43fddff3c21b265758e216eabd06a8bbdb0786f8cd99aa5f4157914520f7026a6d9536cdde5294ab84ba2a11d7adbdb74d17663f631d762ec9ec6131b0d5e673c27b15314dc32592e9142a8d2c9682f34d29090bd5e9a2a023e45489668fde50bb1cada11c11f1cd417365f0471301bf0c914c4c904a71a7bcabf8239f9ef5e79a11928cc3cd0783)
(pk 8 25 0x23e11210b8a8d5b1a6b1d7e5d6065509848bd7a9a2a4dbf41329345de1024b4cb812423b3fea4d0fca578fc6dae0f2bf8d8619afc30b9fbb8f43494845420595046e1fe0661f3cd0c979a3c8fc54cb82e62d65f8b9f0fb8247ed93fbff8dda6504a08d454e23b1bbcdf6e013852ee621623f1f8454edeae01dff730fcc85a09ec8cd92c8595c3b2ac186c248c6e2abd36e20f43236ecbd55211bfd8b9eeb15057962a8339c7d7b3463957f7148a8ef08aebd1b804e6a71db5e4261f32d0fde60920efc8d8e37358aa8e61c3d345d6615d84dd8c31e89204a1682bd1d90fd))))
(br 76
(pk 7 29 0x31c270bedb5c560c40bb483539955d7f312f84e76324be015031cc8796379b32412aae9665efafe5f0cb11bc28a0404094fc870caaea739883373670d661b09d0e62452f8eddaff325c443aea3e4635843c18a736bd551d816077f8076d5728185c32c947bb4c51f2cb93032b2f078736c3674c0e56ec71d9c4c9748d2eb610ef3db5a85b1b2b3fe8e2d)
(br 46
(pk 7 22 0x1c6f731413cbcc14db37328876b47c895d9b69a82de367ba130710e08ec41586e363bfdb621d146cc86b337a6126cb10335a3e0141cf8d9555e989766f35bba0a073cb6cfe0c12f8659ec45328210dda2d918fc3ff732a8e8f10e15cd5716b5b)
(br 120
(pk 7 20 0x6fdb09799b78e4cd90649a25ae0c339e2a29cc9310097c9e2a561f64d3a2ae33d8666d824de0f14c5170332b5e8db1c02f7d9e09416dd5c71ad889c5f59eb22899d9732a9bd744d268c467e788b2e2a159b91c48fceccb)
(br 68
(pk 6 30 0x35fff239e46ac70ec45c67b20e4a8f20d1bd62aed5384fb0da785a18b6b03774374756d7296a073b22d)
(br 174
(pk 9 30 0x7b18bcdda428909f78986f3ab8affa5b3e1a9ea4058ecf6bf985dda09547449ec7e5f4b37b3e44e2864ab1cf76d848d9bf1bc3c05b0f34eeb1ebf093a17c0cc761450079b85ccf36110bb55e2b994da9bd81a3c1505b79f04b1d65c0b65bfdb5d043351c8f010497d2cfbc3639b86c2e00cb4797c6e764e6215782a3c12375ab1cdbf330de8e828cf357a3c1e32657ac3670bdf51dda379b2893299f73fcbe6e83de7b184f9efc13dfec8a0b8510514dc2a174661dfcf323416185dec3da2afe5f37999b3e46d62fcb0e82e0b84904e336d727bdf6472e828dc1e422f67c4e9a333bfbc592552ffdd070adf821af4db9db8c70e192d8238c9a900dfcafe551bbf07abd91c5eb9c6e96c58c40c12a681d87c705b32076d85c7bc7313b736cdba0a28ee661564af41244b9b3d347ef10256231eeb0e02616daf954c7bf410507b5d5e894557a0bc49873c2dcd0bcc93a077cd95574ff614b5fc8d8e826eb0def8705fe60e1913e1d83)
(pk 8 19 0x165c5a09115cdfec65a4a7696ee34ee7d8616ede7b1ccfc64964bfb9ff8f842596e1ea42dc46ed2d37a08b6b500e52dcc2e61b7399408cb9f953947479bd04126173cf8e6f6398523d84023682bf3b210c12c92b3dd2d8ec318ce8dc0a9d5eacb96a3657a3b1b98827093aaf17c7c4b8fcd02a08b6bd2367c3334c33a546f38d08c9620a2a7fcd170d9b71685bc717b433538ef4bd4f0d5881736e3796b2453994f62d312d5acaf8f9ee764b821099612b55eea74957a45328cbfc5417cfa08dcf63ccb16ac28c090a6869773830b74d0494cd54b5058f5b))))))))))))))
(br 174
(br 118
(br 143
(br 152
(br 160
(pk 8 19 0x2bbdcd66f1369cff46f51e829218a1b3ad16ad8ac6aee0ef87e26ec147ee48f512bce4cc4b4f439eee49ad863f9921aa8bb9fc8513e250fe50da71bd0f1d03a167ee7b05f395b9eff63f90e33eb1efef56c6a3e4a1bb5458ad129f7ebab8ee5ed79d45ab655e9f2b70cfee2665a8d4ddbcef5b0cf7a1df913dbe06fb8f3996f899ed2c6fa30cfbc1b46ee2293323b443e1e29fb33dd7c0337cd9a886996da7bd922dab6192f0523167daaab9)
(pk 9 35 0x7fb47de93f2c8e4ba32fbded73fc43c58bdef6cdaef66b1e703f35f65d9ac8c6bfd3af7b5fdc3774d50690e540f939bc50c9ac556daed26ea95862bbe866d39adfeee458510e00f49f88c8b1a9258af7d1d6cc4755af2c6f8c84316e3f92e11d57494590cd1d4b22bfcf1599f29d138abec871faafa991d2c5725cee9d7bcf6ada79e7a23b90e91697dbc45ef51f9be2b7e19ce488c871abf25c96337bcead386732237749594325f7145992ed3a6b474be96d0d4e7752d395b89ee2199ba9a277959eaa4bafc0d11fde77f71c91437a90e771eb5b8ce35da9ac7d1932992eed436fab6db423b149ef7978caf7a286477b8a181ca33a3a2f1bf4a8cf1432ed8e964f6b71503bec8ec51a37d7d257be45a506fbde6513e3d7be6f4eafc54ee8ea94be287f4ae2f46833c518bee9e338bc6450e88be17fdf4a15c955daabb3da77d37ab6f737c1d0511cb7a958f57bdecd28cabc969cdf05512a8afb45ecb551572ffaf))
(br 127
(pk 9 26 0xf79b39866c3379c9e2d3b0d56f51ca5306e7b630cdc936b8e49c34336571893805e70f85716f493c019bd445eea2b611da955d8e338665376ac51789e68270fbce9d15aacef1ef271bd754434f7c9a745d0d1bfe7776c716cecfd28837eba98b91e7726fe1fb8ba7556d3aaabd2a277dcc41d0687de236ab93df6059beff3bfd41b6b86e76ac0b3bc50dacd98defaf539c92bd13b0c0b1dca19fa44771eeee2b76f7bed6378437ba79c4f3e28ee6f9d76862d650c39a78689ff7a4f7f289e9d0f89ef7f5050f23953dda53ae425eada4575e8d86fca0f9cbdf06b74986fa7457b4de135d1cb13deee13e18eec8e59b0cb2e2ad2383ad6e4f378d0eedf0f86fbb83e2869d6ba95a47178c4ac026c6eab703fea3979c50dd44f20cc674ccc344e6f693a9ffd1deab21cadcca0cf15a455e72789fea0f88ad20f93106df03febda1307dea021dcae6956ee041fb9cfaea3ab8833135d7b0f1ac9ecf7d21d5a316f03e77a75ee352e71ff6a88b7a45436924a6cf154d30245771beab7e426ea26f8c8862ee5e55c54a1937d4624e63)
(br 117
(br 159
(pk 7 20 0xab31bd1437be6f89cdd0f1b0ce7b13488c5baee21ee73bd4a099b55d5004f7f7a789e623b87a29a7c30ef97ea07f684f4954dd3293c5e846569d54125da9890e59a0c8ad8d7ec337c6cde32af5551957ca6b5d)
(pk 9 32 0x563f93bae7398ee6ae5d91eac8c6bca3bce86f0e4b86dc6816b708e6a40301a6fea7de987097377a46f60feefc08eff616c163ea7939564c1a4f02c6ea85e3f2ab69cacb502505a2514313ab9e7f705636592187bf47a33376467300c9e10d257f26b55c46ca23f722c04faadc4667ed0017be4f48b67175613ed438837bc50e2e59da4899d8ef7fec7b4eb88ed46562cc14d66f98f07ea6868a1afec769b3b4677bafd18470537a5967e3a4698b69cea2f41bee18486c3b675716ee37918239be3afdd2367a5acf382c37fd2317beeacab8cfc097a027d2b11cd33949f2c682f7924bd5f9d87539d738bd16aba254b1178744af3b926e8da33dfa70df75da83541fbcdf44af521de77752f661eeafec77270d1dcabf1103057bd12b40db6b394abc3bbaed4fc8ef5713a583afce561dfde0b621e134d188dffa266cdad3a5ea336650d8729bca796692e917a9b2698bd81a0d27bba2d738cef555cd82bc52277d331dc9c5d89aaea8374f7a524b295636ee4f71245327943056c6f513839c060d349bcf037491bde0148bd44e9bee237b90e632c1b4a63))
(br 177
(pk 7 31 0x3dd7c2b84772d9d2bd5dd8169176a8b3cfa4a5f29b36561c56bdfa3eaf9758715b1d7aaa4bbcece508e9145beda5a94e815dd248e669f463211985b2f1383d694eae7ea4917b0b0bca57515becbaab56d16d990e39f532b49a949214bb25d3c4fff1eebeded7151b)
(br 165
(pk 6 15 0x769dacb12ddcbd0f0065ff39da466f6b71a2fd1578ea5d00d5ea2969e6cdacbd9ba7497c9e44aea691a2a2f3113a0cd62864ba9403a7)
(br 102
(pk 9 36 0x15446f6631527b23bc49c7afac35e859a3138a1a8bca4bbba6eaac597434de61c5b1f657ab15b437b4748af7bf955139bb2e83e1edc44f7f209ce2f5507d5b32d10d1ed18dd236f36098adecca6f4b8eedec4e5d3786b586d45fe2613ff22d945bb359570f058ab87bf24e9bcd6d989c1eaa50c7b99937d4922f556db8a19ac9e7bd7620df70c387a39a7d94a13aac3d248aa6a432b1898c2b27aac0b6ccf66e8b6bd459780f9b22c35ce1436289ded993d21ae7318d10f56910c716354d298f5860af12ee910e4d695dc70ce01b48c44dad365945e22f4d05750ae8ea948a3397434eb7e2efafceca4a0e7216452cc21bfd23448cddf121659b0b7fb142189d552200656c394c5713a4555ac54caa28421264b9acca2a2393941fe9736aa271532a14953af28475e8cd91d738bcdef70506ecb625d29bdcef4866f9bd3c96558d93dee4507c55e5429283327ce829af5cff230864f15c30c5e355ae018569e917b2f4ab1b2329f2573a9f5fb0c62df0f11891aa6f1c0a959d5ecc49e6f2e90a1c2e9b23a467b96a3a4367b9b5e3deab25c745b61c357e90cadfca89470c142875b299d522c7694d5f)
(pk 8 38 0x3dae4211c6d5e5993aba3d853df866fd22f1751d55968303ca18df7b9758683143378d2f9880b4b1797bc4dd5e8375d8a7169c8a3d6193da63a6b3ce6c4cf6477928b418297447ef3e55b0261a1fa4f3e47492078f6555b79524cd37916142a5eb9dbe1b4b13424b37d8876f8bddb30f492d705035c75ef0d216d238795bf682987053583a849d46132d93b248eef5cc6566f4b0dc597456ac0f3cad3e77a85b9b310f9563e7df8e0de9528bc35b3418aab69a72393cd6925ae6935bdbd4f956c6321778ba9a624e2ea5df8de46a54b189b7a86b1c4e0f9d415357c79c5b1795287f4f7552ec9e77afcbec32ed1)))))))
(br 136
(br 165
(br 114
(pk 7 23 0x1064277266f6283d34d2159e3bfbe5f5d1506c5834ea368a130102c1277d16fb2c794105461b3aa748dbe60621f599988781086af2f5ace66f03b2c546b16c852fdf098afa2daab1d3a4f1b4d56c557e97b66114db78b4479098d458d8df9a456d8bcbe462abf17)
(pk 9 30 0x5dff79dfa86fa711b2134f69ec77829a12f17063bb6d1ec94b8b1c4adf3bd84530de34d9185c77e12bf0e2d9a77502edf880754cdd9d55b716c8db7e27a06a2e25775b727c2a09fa59e9aef1b0dbca13d8df0f112bb8dbb4f671230b83cfe2254daf0a37918ceec89d74773bc77a1616d9a98442df05f510fac29905be2d8d708f7b689556050f1be2e5f63bf2232f9d5da7b5f8d9e52c1e0582c0835167e58749f2255d1ea9f7a8376c22f09128d30f56df3023f2c27a93e05d345584ba5be69f5b1d8574836149f3f8d407e1f59df2efba855cefbb9f709d4fe76c37c3c5d8e8cf598169d06c23d049673f241dcf4bb9ce37eb4ded38b27541f89eed0c53ab67c1705f65d5e7d41af509a7b5043754bf7b67b6dbe1bef5e13f8ab37cdb3c69d41ad5aa86f6d8e174761ca7105d9fa47398b63bc0cf560f7756c6aba6ec59724e63f82bd6f5233aad498673a2c250b80970f34d39b6786b7c173bd4c59ad453ab3a9ebdd1dfc9638d404f503cbd69131adf0666d9e7bcd1be8a1ac8dbe772169b5e0d678a8dd6c273a13bf33c6a9b0477421a80c74ed5a705217b9a1f24decf9a70e8fe5d45b0ab5062cead8ef5d1))
(br 159
(pk 9 27 0x5df107d85930d09cb7a2ac3a3329bc5e8abb9a71a563449795ee7bfdad9a88853c60444b7e85224b83de5492ab2fe5519ecd779c96eed99ec9e11cbded5ba69c269d6f7486352984f9ecbd462ad99bcde911978f669e58e3bfa746d7668546fbdd50f1d73762866907d2562b8c6b4e7355d086c1e1aba4f2f5fe0155c9e0f8513dbc07ccfda7bbbc0f81f19b14e6d3a0cef1ad769d552617b12853bddced9a3bbd9e72b1c897f286c50087f7f9d93dafcf65e13fc374c0b74da31a0155cef32390cb7be0d5e9cd153ad6ee3197ca7b002dff70dd517f1b4322108d4b7ba794cdc614469677bdc7f1433986dacbd6f956616ffbd2669cde260ceac6896c2ef4ada98288c9aaef28e66ad9bdfd23edddcdf455d38e69541eb4a327da7e278f7c36d633bb914a7c4f83a1436f1adbb0cbacc604287fc22c8df5aa2ed1de962beb35da467f387705d21ddde3409153a7e4eb1df06277766f612cf4e4b5fe6aee39fef71672c9e3df0ddf15cca260fddef3bb4f673378f44c1f5a829d51df5026f7d2a23554461f3da449e1ffa8a9ef2c6fb8cdd07ceea5135148bca4b8a2363a967b0a3b943db)
(br 119
(pk 4 11 0x13b37b49e8b5513afd5669425d4b)
(br 156
(pk 7 25 0x44a5f529b362a0c4ba53468df9d16c022b0d77d8d795f524e96168c4dd3221f94334a6a0bedde789a95753014ea353c465e23a9a82df3f22f788b7da37d224e2f89eac9b2cf1f53486804a63515b3d5450c5b559eb8b189ca83476b7c8668046dea1b2aab8b)
(pk 9 35 0x25bd41f458a1a3a71b7c428c5e1b61f44a42ceaf538aadbebd7f8d92d09b60ac75590b4605559f8c3c66f9433c8d1b63f3c81f43343ad56ef03e770eb1981f213b8ac7f4745e7523ab87aa1e31faacbb3a0d15c5c0a3ba14f02b28dfaa264d1ef34d692456c247b6ff3a8fdf44d57da05211d659745e7b76a0950eb34346dda2afadf4b3b73db14ba2b06faff34d8aa5ced2e966fe4d7b6e44bdab3c3da5fed8ead93c9b24bcabd41e323109ab5db33b4f64cdb910dd5aae91576c5e5d3bdf42e7b4b55a6df9349c4611d34edfab348d27da9d2783e2a0fedf1706dbe7acfef762c693e917f92e273b29d2cc549f845ffdcebea7b92e7506e90afab1d567b827b9ee1f2f209430dfc28a0b9e505dc0fdbe3397c029a0fb6d1591f9ddd92e2748b1df527c285734e5ced0dfe2e7162a74f21af705ddc986dbc4bb49dcf28c7f24c02ab8bdd29af3a5c5e2b0a3436fbdd4e708e1346143794e9f4d25777ea43646771ac29505c6d3c0b92edf3982eee143794e82ffe5993c55811add91f4982fa991c2c93270f5eeff638ad4e7494ca2b9cd062ad39e48fb40a7f5d0f)))))
(br 171
(br 159
(pk 9 33 0x694d6cd87159b3c404a678b24fcbfce8aedb69cd6a24d1d01b1a8053af59adef464d75b6d3b66671bf4e70d8acd6c3489e5d98eb3c75c36375fc8fc8e850e58c350cc8ad6ec2d3b7467672deb1c23e931e942bd70da8ab6d3a3a6fb5ddab8efe0b66eac0234bf8691dd391c7bbbb4dce1e545dc1bfe5e17f1a367eff349beba1e0ef46f43e7b1edda8ee6ea823bf9bc98bda4ad87e67008d475877ba6b0b4f2c3f32bb56bb6cf27b21cc3fe6f9146fd4aa5d2a5fc1b464c939fdf494094bd923776b13bca37f3e1bff5134e85aa8f33a3b9a6f658bd6193ab3777bc4fae1b23794759c930c5df465df89ef5d4ea95b30dbd509e1ddd06c92a9e437ae9ca0cb7a0d95b7591ddc37b30de1ca6272ffe509d5198f1269d29ae732a952c2388efe4baa276b714fca7e09ae7bd61d55b32cd8ea5514b0f8c8e56547acb794346c0431ff96cd237ad72981f29e97bc6f8097a542757092c96dd7966a1)
(br 163
(pk 8 32 0xfc565d01ab7b6da8ebcac32fb4e6b06bc8d4331a46bb72f5753a91672b0e2b31c9cd384d2bd0ccf6e446721f26f50f2695d26fb2fe56199c4b9cfc9633dc587f8479fe439794e52affdea1c930f8f7a4711ce11c5e6c8b0d31c35617accafbd26b0ffbb1589c2613722f36f20f8879106c74eaff7bcce7a9eb7390b21c267f2cd38f64d5b8793081f36faf2dce272f93179d4e2d3e16237a834ac355ee9821f9edfe1f8d45c9217)
(br 91
(pk 4 10 0x975402faf1178aa2cba1721)
(br 186
(pk 6 28 0x5dbd104d88e732878d137b321771ddc4bd43a4f6f707cde9647f4d9c58426f1c5e5ef95add545b09a98aa9402e58702d227f22e1be885c9c563f)
(pk 9 36 0x3e9a4ba2651b356c7f61af5eb07daeed46b7f15e9550b8777b1f6f46ac39878b3e5fcae726354877f7945e1babef1ef66790d8f3a46fbbae9dabf23bd29c90f74e02374ba7e4038e1dc8737d5b7957f4949caed4fc8d58ed99e54a4f6c08ed9b7d5b52912516016b72d58e7716cdd1a2337dd909645770b6ed5a19f900bd933f87bbbc9b9259b3e2f468db7c5d7b37e10a60f5ecd87e54c689de506ecc6fd526a500b4e6f4b8e852bca2ca61a89cdbca5d37554e6f7804b526c2ac650c4e500af9c4f79163edfde0928d4a6f27594f27176a1a59a5bdd9f0f5dedb55a3dd4306e1bb804775f3de7704a79724b37ad06cf986ef61d12bdf4e61bdf84bfae88d8516f7943a214f4aab0e01bca0152a3a22efe2b8b653639ad551d67ef5ef1399ca3513af57f557d4b19bad9719c4b1bc97cee895ef476e7258e998efb19b2feca0da29629cd423de5100ef93461343e219b923be9cd8eef78a1b4fa42878e135fe6973bdf860d4384d2dc907cd646017519f3597c4e1aef1d2aa2d062f76ad386b7c59fa8bd9b87827d1772510d976685d5487e308ee943875bed4ae3494f22f325e277513de2c2e432234f348522d2db6b95)))))
(br 185
(br 137
(pk 6 29 0x33e9450d5a4b9084732f7d167513a3a33a45dab8c9ed72f81f066bb3a83e3526e55b1ce16d9ef6f1599ffed73431ad037197cc27a8ea44d864a8c4bc6132b9d21b7b1fa591a49)
(br 159
(br 127
(pk 8 31 0x173f9c55ef13dcc4c5aa75bcf78749d15a28ef4b9ba611bed0c4ff3b23ab62adee433c8843b79beeec39ec77ed46f8a8490df2baef7cdb621bdbe3bf0bdf2280b62e4a894c3e378569f562d4a18f7778dfef19c8373131ec6ddc2ac08f74f286377df294f39dcd8166a54cc376dc42262a777210a7bf239ed4543ad7f56df290cdd6dbb57886a444e2b1f21d02c124edcd0fd6ce7568b2198ce776f8e428654859d632ef588b6e6d4af90eb3f215911733294e658dc6f3866970ee6f0e7bd58e5a1aad8aec6b02c56911beee2067bae836ed3b76dbad45b6b9be286342a1a5d450ee6f8819b1d62ccd7f14f1bc67ab084db90ce6f9afb5056d6db02c6d88b33dd09ec73cfbde2642cd66f1db85bee318d59567e19dd43761f1ded6ef867f)
(pk 9 29 0x351997a4c6b3d9fcf61fd1914873afbd1d1ccd8a832e8f7fe18d886817184dbed73d1433613651ef378e55dae4fd6e2b64f61cf7adc672edef2c274b67d8a651bef6f74e50d9adbb2ae960fafe4f42c15b3deb719bdc6de2563194ce58607dbb63d11beab514bad0f4e6f78ddbb8efc37a9999186f8128e29fe4cf3b58c5afb18d61f03e6709b7c1b27da768eb10b90ce6bcb76afe7aa7b14a833d6da066b41912591cf97b2fe1be1f67ce6d3bfc0f98c72f91503e8cf7fa85468df6b719b28d68ce39993952fdc62f3987db4bd364b31bb4af08562986deec4e5e707c2bc561a46894499be4665156f2fe48bca6f29a7824b0e1d6f7cbfaafee63f6a2f1be7aa7bd8c3d5c35ee567f86b0ebd17b6dab0d4a79bc67367eeed423a99afec437db32e90e75143317779cf9016535e89e6aed778ee630d587426cfc7b7f9bb1f8ce4503588da4485d5c3f7ba79847e77475ef32e1950ca987d48706dec6533b93d5be07c726ccbda136fdb))
(br 160
(pk 7 21 0xc2e5248cd5715aac4b897773b75ce779b3058ef248bdda8bf7a490d16db1b0c4c575587c924573a61f39ff7a06bb56fb0f6c686df79d444c97618bb77365e9f92ea25558a18bc6e8a18bf6d45b1b90976cdacabcf0ae745e277a83ec379c37ddd860b33f08d83785c9ef79f6cfe64474dbceab4f3cf2c13e1ad)
(pk 9 40 0x8cee3c484d6f517a2c4fdbd9bb5374bea28e8d3ef0999cd6ed3d8673d90ba2789dc57681ab6de09996f8a1a3a198f77b7ac50d1d1ea2521d389708ec351ce686deaddb3c45984777866d381f6f84ddc79c9e7cf56f1431e9e7131ed1769edeb35e13604946963de3d90a8bb90e7509b7c7af0f9cc250c32624bb7024b0a31092e6a45e2dab6f59de286894d6a3a7367bc76086c26cab9d1d230ee466e09dad63d3d87c93a219ed413e9e977ae47b821c2d3935136db25d8a7b179e3b33f2895ca58cd2886acf147437c7f0d4e5f67e7298f448edb737e16cdcbb1d4a2d9c9f787ca27bddf4303e5930facea3bbb71473990188584a19a1ed9463a46e4d86d44bc33d5816912709ebbec239cadfe278d05b1a686426d2cf6ed1762de9cde725d4776976a5aac421ad6be8b13bd4c656afe615f475444e7e5564f7ab6c4b8b6abaf4ac66490cf9b5e9918c3556914b5fd1d7f8e50951854a52a2579ca57cb4e4c3fe28eb9f3dede1979f660cfbaeb0e2eeda00cbdc8326de755f4aac325433daa3a96910d492ff6de7813a14929ebf8758bdeeab86a5b49f81b77d2d3a8bd59e3fe3))))
(br 192
(br 73
(br 159
(pk 8 23 0xbdee48097a0c4fdb4fc8a79514d2861ae90bccbae8b519f51e85d338a7ae18650e461fbd8bbda1f37a3f619ac33558578c6b326e8d173edaadb6c375cd24c3e46864a9ec9755a6b66916bb0e6c5431af7c8a0d340a6b6d3a917a9ed2c65aeb9fce0d4f5f7362e86990c9a72860227eb776a5ee934850cdcd10850cc9edea89467687b686df21786f086f9c191bb6e43614b566c98bd7a9ae306aeebd1a0135baf53c322665c00c69a90077a9ac3a4d9bb5ecd3ae1369192aca1b0cde4baf5ae9adb61f381ad70093c1245ebac249ce4bfb9ee858adb2b1a1c673de57961e9e74237ea12f2c96dd3d91b6cf90d7ee7cb0ebdc2192f737f)
(pk 9 29 0x2861b0bb0856fef26f567dda842bee7b3d4bafa4386a2e0d8bd2b973defe5fe4a4b9efcebd61dc9cf9dea4bbbb0a1c9f07d7f5ce7e436ed4892d73754cc7acf9a9171519df66f769ef6610bcefb2e9b1545bb56b93cde7b7d271588f6c7e3de3faa1974f7fb869e5da8974356c84dd987d4967e71ba86d86faed4be76435eef5769dfb6395986ed0af587412f8fdf650e6843efff035b304f66271567cd9fd769ecd850def4ad6e83009bc8dcbfc563fab1ee349ed713b6dd738f5b35fcf3fd228ce5f7f9957aab76a425e3df22bce312575ea7bc1ca0d59884a18344ef4f7c58ce0a19bc22cefe1319bb56da67af5738db66752cdb68a1ab602e4f5e335990db9a286ed27fbd56f3d1027b310e61aef9ca6bd279edc82864cde6472ea825587c728c3b2e708fdf668646fabd1e9ad866873487f7bfc0a1b95d4d5f352a22ba4422f191541458980373b48a37f13415ce2ff78a190eab91))
(br 101
(pk 9 27 0xab0f56356caf3ecdae973abfdd9e07939e7e30fffce3a210e1f8603d751887f507db6055f41153937f375cb93d73bb50cc3d444c5b67ce3438dabc0b56467bc9e7e615f38c5c2d934fd5eee1c7def71f9dc2ec3db15eba7ded9431a0a183c2e9d5595f7f2cd746b438ccfecabe334311d59e93609efc310fea0f81f0bed97e4f8f393d23b6772e85dda8041ba52c50c4d562719c8e7bc59878ee8d45863207c120fab4c583430a03e48c83c0a26cf9bb7c945f95431756607a946d50fce51463de7b04547cfa8e48feeecb3376f3bd55aba76457dc72512fbe2c0b863d7de6b078dabd5a7736d253296873de3d1309a1c7f1642a027bf0e7bc3ec09b6af1951410cfb8f4f7a3694d52b4e6477702fd3dfc900ba950c32bb5b295ee014e97c9e361baf51458a9183d04a1b9)
(br 202
(pk 0 0 0x0)
(br 80
(pk 9 30 0xba3f0d4367fa40ffa9a7e427ea719ca13485ff41e8706ae4fc83d5e54724fe1f69c460a2f00a95eb29bce2b3b283079948734eadc0f0694c5e2a0107b907de70ff06ad3b2d3f243bdc9d99d0346c3cfc215fff1e51b20cfe7b3f2743684779790ee35ce1a7b4182bbbd61795806bc0a77857050f10f1fdab0a6ee2b614d45a0ceb44019de49fd232e0167a0cfca69d5da43a2deafb6182298292ef3930f417d8adae0dcf015cecc7217270e60beb2b8c7e1c879b01a4efe4f69dc696c272b9c672741576bc173bbe95323978bbfe30b9a23435d0571af823362a5dd0c56171f8256b9f44c7e1baf19c5617ab10e65c5909990e02007431971f9dd5f0605dcbf284c2d2a3162949d9eff17828a6ee421ab9c549716d9ec8d8ea65c01af05cfdf605e379da66887388b23fbe9d7d587ef3de22fde3f228ac43d7b892a86765eac3769ef72ea599efe48873556df677ed8268712fde2f7d0bbfc157386887769f90ab1ab6fcb9200ae8a4713e8b16550cef7acb307d81)
(pk 8 23 0x184ddbea9535cc4a76ba8fceece73ecddc3985ac0b0987877764dd8cf86598fe323b921f38ac7739752f7bbca2c32f8041f7bc5677b8d8101fc33bf6c4b72339c586322b850d9e4c26794bdb15becf3f197c5593397d8ac9eaf4d154b0b879b704ee132bf6c286eef59d91546870d8f25fd57975e598d79e21a7c973473ef3dd5fda5795cf7f18849c96be3bb0e13efb15a6931a70b9ddadee1e5795eee2771d133cc8b3c301e43f9d5e21cc966e3694d3bbbd742d5ca597c13f78bdfe2e1d5921eab82e32ef05fdf1d7eb0b6c1ff5)))))
(br 101
(br 206
(pk 8 26 0xc8db7756dee26797d1f93c331530f49e730f6ebc642d7cfea0cc4f777d38bd5f6ada3a870be8796340f1713817598af7ca1cea0aad8a1855a64a20be49c611a2aed49e82af51c8e06991f3476ca31d186e51961ddaaac57009cd5a7730fab93eee443a8828c98c776b38b3e3bd689be85c65e70ffeb21eac0b95e06c30acf41f3dc3f25b3b7af06857d0b85b260bf9debef0ac3f3b9e7e4a251590e6fbb3de0d051761dda9ea563bd79e7960b4747bcae8e8f6887cbdfe7c223a0a3f7d85c6b0bfd2dda8acefb6c43322612bc6bf39bb6ccc8679621fd45738887261fe8864e588a2ee3133871dca26ca186f8c6b07828b8375662fb5fd844c1e561583ccaff56df69d1b21ceff44f348d1ae74f7e32bf66fb7d0b9f82bd15f5d)
(br 160
(pk 7 22 0x476bce2564bb662779dea72462679c2b5dbd62717d189ed9ac1e4e8ef5e7e51058343e0743427b6140a61eafe843d336dab68ebfdee664497b8a19bb2c6f8dff7a745cab81ff790e158683eacabf397f172bdc86ffbc3585455715ed99)
(pk 9 28 0x7cc866279b1f8df260528657bc96a8e8ce774b15e0f0a3f7bc4b9b0b9dcf10d6cb8c6af6470ccc9ef579ef0a673497faf078047e17b9c3f2018054af3dfeb6f29c51d43864f20ff703c347e177bafb087ffe06950b8df066870aff611fa752fd45fde70b8fc6dfe67460cb4a59dc3c02ab6477f81e0b7b8b9f48d6161c8c2e536dc582b9a5193d563d057a86fbbaf91d0f1a9d4b823ab6d228ebd6c2d3bddfe329d27a5aac4d5ef3d10ded8ab66f2a941ef72fa0a5923a3a792b7448ca3b68beee091c9848e6467171f2f7d39efc256f48dd00a946c2e3741df1bfe237f49c433a336e8a3a820cfdd5b225db4e4bd7089f2b6d2c3805b6c2a250c770b82e4da6ac6ccae268d2a825f5285c0391dc9163936c8e2bbb54e9e5fea2fb55a449b048cf705230f718c62b2f8fc9c0a279903daca63d13a6dc8a191835e4f7961e95e7ffe0ac3da1bed91c7a96e31f8aeff298b86d2c9a37c3c5c9832ea636e3159858cbcd0cba6b661e48fdd2ab0df0f4b5f1e736533ddcd15d)))
(br 213
(pk 9 33 0x1e42b3f3d7b51dcd9a434f7cd1d47e35797a8acf5961fb11e5dc33a69cb0c35c2628cfa16c6a376fdc2b3cfa6acf53187ebe35c920ffb65fc9ae5be8b25cc2ddcaff79b650df60f89d24aac19cf43633fa3fb633a8ae9a8e57bfdaff702c2c409dce5e525c1f0fe58788cf296fb3a7d4b3cbfc8dac9af53187efae2189faf86320fdf4e4c390a19c8b6f78d1743d86968bf713aad7a31952f46db3138ac7a714d0d1dd8b0c777f2d29aef4588cc60ddb7bcd3da38a74715f72311e76dc64f2fb09d4ce7887c46777be581346c3086965f1ebbbb5e771d5d12f40f1f2bb7397b2d7f6db857d981eab3d1ae490ba1e64746bf8fc2b622bbfdbe11ce49cb6d7f8fdb36e89adf15d7c5afaab6fb6d8b99f3b9f6e390d3b977dd7619d7fed079ef3a3b930ae1ce42ccfbd45c33a2cee9de338c660af9f6b3b4677bc877a8669d184ced67e07ceef53199f098ae0f43bec27da277b7dc8b3f0ffd4ab03fefc67a98d6a67c2193a5db8fde88f733bb5c7fe07c3b43e75a4e4f50f8bbee67c637789f15cdb14307dac5d598baeff4c8e45de169c02752773ef734f2d445d993d7df0ee6d3cf25ff8c7709a33199f3b919ca1c46be2fedc1)
(pk 9 32 0x1b31913b15f60f76ae36dafa463d32402c3a58c65433f15e2f932b5f3fbbbec2bd76286b2d9f2ed46be9add93fcfdda7961b144df4661f9d909cef878c916e5bd60fb10fcf40b062a37a1ac38a89cbe0f36ed7d725de06a143a093a0f718adf4cd59da8c31a040336a51535be918b664b0e3dab727b8fc7a281bb817843b77686bb5774ebe232767a4c3bf21c9ab6205a58fec31c9de3f2315414b324d784641fd93a4ea09989fbea1fce19272277d2f98a2502c5784ea79cffd4c232ba0f3bec1f05bb5621feadea8455b11ccfe5d3abd469e7c26544ac38ac3f79cbef53aa5bb23b755b09f961cbbd485e3f13d9b49e71961dda919dee4f3954923d519d45e5d0f17118fa870560cc5dfcf25893c632c46ba0bfaa107c43e90ff8c42e4542621dcb8c1f7d8ce64724fc3c830c67fee07c151208d6c709a70fde1774a9527d873e5f6925ae058ee4ef1176bc02cfb8dfef71dc8de52cc3d134af827c3ceecd6f104f87816277db8c5ca3840fed1f943189f2286773f21eca493aa250da1d27cd304c265dabec56f5db))))))))
(br 114
(br 164
(br 127
(br 160
(pk 8 21 0x10252bf2f72bc43f7221330f2464a03fbb48b089d5524c59f6eeddcd9b0e90d5b6bb0805248eff79e1b96a776da2840b29d97f91e43b14261e3f57a89f75477d9977fc75dee9637399dc4c571f9766b6cd2284d7359dc4db33523f078bdcbbcaaabfc92675a44040087c587ea5cfab38d544935522031843c02428f32a5b3eff52b74e38b6b9ae017daac8342095b36728adcfd841fcff31249873daef398425f330fe2cfbe829732cc4e6ee487ca167e7dea21a30e1ddc020b1a9173ecd1e2f4e80d4585ea7df73ce2f56d876de645d557b9)
(br 97
(pk 9 23 0x4587806ab34c93f67205f68e5ba22fb40bd984713ea18abff8f003279c95d8a0f48809ad5bed679813760e8b259aa1bc452ce77aee501effedbac11c927fc1f8a524f683b169aca3b24d1fab69262c0b392ad5b9789e178fc018f1140fc5f24dcea1b9499985ee59f2b71a074e7dd4a55995a48a0d170af341ae413ea5b9c832e522b2f9c79cae328682b3ce658da4249a48bfe569a498ffedc652f6b8d7ee22b4ed8021a72ab7fdd68442c4e4efd806049ed3c43e07e4a31d3d6a56e367bb3d66e7fbb55bb627723cb3de0b210b3f756b3c5705723a8b3765dc15c1f3a599f2e3050d5ec8570f8ca84d656e8bea0beb44c52273de025aab603e577bce6266f59944daefb700d251944fb4a29c90b8474b7190c18cbea459d4096dcb3f39f62f277198fea1e2a187c0b1c90f808473d68435764926adc6916b85b53cdd976e2217287)
(br 88
(pk 8 23 0x3dead8333f6e93b3ce4476da9630677f22c060cf5d7ad2843593fd95b7535f6c1f9b866348b6665fcab012f5d422bab3c7b245b0219b6d543396d8330ef6abcb9c0239a795b0607cdc1be3a28e36b703feed296aafe1f66fe7b6916aa0b13f6c095dca51bcb03e1fa78d0334f7d89c5902c6edb05f79ef4eb9f51c95fdb9f2a869efc65d6e689e505ab8853b83def6c6092fb7b9cccc67f9aa816c73b93ae5ae4ff51f2432c3abec5e65bd0cc6b3ea213512b721af0adcae4e87)
(pk 9 24 0x7d9b33aa6e923d3cfb6eabc3310fbc27f89785f4a09eb89da49e2ecf8cb4451657279b4b5f08f58b0f036588a6bc51cfb8874ed1258dd349e2f7da8b14335d92c2486f5a7da94b6840b55a4ad23885cc871760327424bca20d95ac2db97b930dc8b73841a450f1f8e622fbd87b41ba2898fccaf74b324332b77528339f518a3339694ebd68b39bd5f6262b709a2a88dd2c8bf52b87233051f8dc4fde0cf5c5697e10f6e6ce2c3dbf695bbd4d7ee4b210d3b9b38b22e694a2e730622925f513419ef961fc69ef3ac2170f5adfcad419de07eefb084082502d8e779ef0faac40cea0be477d8fc14ad6b71c58ad8b8b6af7f8d1358f1673da4e85dc6cf48b3ead179acebe60af5a6b419d4e46e0f3284fcc55b5b8dcc79e28b956f29c83e65965fe450e2d4c7f3794e4733bea3bcf33cd09dbbceaf13b23afe12b921a7bd9e1d43ed979cf3f247bdb3223ac07d9ef3eef3add487343840bda176036105fcdc9e7ff450f57888e5e57b910fc9617686e3556ceb4f01))))
(br 163
(pk 9 27 0xa1adf6170be814ae0273beba8eb345d6f89c97ea4b8f04ef52165da75c6a3ab4028e92e11e687c5d611774933743795c37753745e274f1f4f2f76463f8a74bc9fc84f48fb3e56a149e8f43802618bf334b8c9716c4ead132ec8d3a230f8ba9eb9c0a5e2904fcc04a3fab886b493a4f19a0a29ba8a51eaf79bd7b496c47886ec437bf9945ea57da78477aa8e7d45c795babcc2bd96493e61b933b5f66935f5da1f308ef6f89f5e6227b744cf24d0f8fa9fda7df71a7d769ef6f9c4971ab0e924906a687c1a8bd269fb0bf6d61ca68cf503e238bfad2c201798994f1cfde2626f2795ced37719ddf67925de60a15e58834867791722793f37a30746cd89225e797f89c9757bcc1d6eb15758267eed56bcc15be5ed287ee23b4fc5f8ea3a3a43d586e4b1a5d7be6522a8efa929dcf2069b96c464e234b84bb6dcd7c3803248ee8df253148fc4716f75593124a6a32ecf2db7629d434bc4b3716c9761358fc522392d0e119bc7437f317)
(br 175
(br 152
(pk 9 28 0x1b8ca724c5632616c5d14bf80c46aad7bf0a60fbf205891d84a3a2949853d7eaa7e550cd4a167c2ef39bdef768fd449e460a96309bd6756471490efb1f9bf7f61d251dea130b9d59f1ba69e45e2162d1dda8aa7387fa28f0fe2947c940b1ea247bf848f27c875a86542af3884cfc9ea28f76b3fefaec7e7dc34a145237bbb4147e7e587fc5d945ef473cb15d90fcf89e4eee48470a5c99575924b0fbe8f1f8ee01fabfdef2c27aa9ae4fbc41f528ae3ba306f450e779da33148f2df1c4284d91dc8df39bf121b7fdc5fc782cb0bc74a26f211f89bf907f4ce59b3cf1fe9f2485b2f33de42da33cff6aac4f56b8a4ee6b8bb49d93d659bc8aad329763f34df8b944f8ef2d7d6123be4bf451782484eb4adcf25caad6529519eea04ad7d9924198505dbc292ba11f9228efeffe4f02a3a6e259a988bc5b1b87e9e563cf37c6fff972e3924a311a9859fa89ebc7fd)
(pk 9 26 0x4596f48556b5cbb328330afa55a8442ef26fa887fc2d80a4902a30e50f68438d687cef79182ca1f53298cb14896addee37ca5da77bd6e7087d2b9deacf769ac3e33d34f26f9bc520f8563bf93933cbcca6e1bb2d9eed8f10df8d756c2dfdb6621d4f3cbb18b74271e8b0b77e6ce68f12db66cfa2f2380b9feaaa78d134bc8f35e3a8d71c7bd959f7ad8aff2145ab49639afa297a98a37734817fcca056977179baed5157a78bd3164815c85b776909fd0b79e0cd1426df09fd84efcaa46cf36585a111cd2bfb544bd2ed3f098e49284df690a62c21ff11cc7f73cb3c1194cb64767c7986888e69feee3ba587c6500954a4ad6fb3c98f7a69363e59d46e3abb8ee4c0237c3e08e8b4ffa179a97bb13f04526ca016da05ab5efa3a5a80af8e77a56dba151d34adcea37475f6ad96d84f3cb02bcb1b9bb67fced77d9e534bb009d4bc4bfb738a456cdf14936130978dcfcfa3fbf17))
(br 181
(pk 8 26 0x6fbedb37bafc5eb25097a8ddac504fca4213c2c5798eec5717bbfc38a1ca446c31d79ddba46118cbff79a167faac11e949b0e91638b643807cd1d3cd4a2da3a0137c879249ed2ed2eb238bde7cf174977f753dd7ed9a2c5b07c9e96ed7f8bcebf44e7f84fcfd4fa7b979090ef38f0db59e62c56f8df31ff09b28a59614ad3b2ee55e90fe8a84268f775b6ed99155ec54748c150e10dfde463443119be87c217d62af376d2bf23f73fc2943ea5fc632c6f94a3b55da28c7491fabf479798a3757a795e49fd3876c1ef9149b095bbedc16ce6cac25ae819e5b1804b305a55f8bc4e84272c87474ea10c9219a7516aa657b9e414875f8bd1d79fcc376b17)
(br 137
(pk 6 26 0x61c6a54afb8b16ceaf390e6a521807bb25d8edb48bced035334279c84bd7a8e93efe4de3556789c5d7215e8e5fd7617e7287dae9cab1916331b8befe8e90ec3b1d56e35e89d55babf)
(br 97
(pk 8 26 0x10c59d5ea0fb8cbfd278a958a75615f92c04ba79ffcff11dc6c8f34ff790ab26758b79c02e37a83e7e1e4d28442037f650fcff6197ee0aeff72e791bcd5e829caac23b239d57e5e087d59ca039eed1ef2d893c5d4b7f916bf396394d56d9bdf3abb40203358ba7e26631e0ba64933d66aac5ee3bffd8267e2b81993d2f707ceb7fbf4d79c9bea136f1c90a321c32a1db10fd89e5d792affcf57bd7a6b6d8fcbc9bc60d6031bcbcf0ff8b5fb39ce26f83eab6cd8e031f9ac57138f3176b74ff27)
(br 217
(pk 8 31 0x2326798b21ca6f3bed8a2f55b66ed639084cfc27551ef30ffdf00db698a3ae3138a53f15d34e4d66f90e792e90bb5448c5b61c8a7bdfebc1e49df8082e7bf439c94c7eaa6f90916fe10a894d1d39bf25a1f6c9eff76973abc97394d164b337de75d0775d1a92ebd3929a3aa37f4d11c450475d7693f6621c579e90c65e795ee22690a0cef0152afc524d5525de717b14844f164b135569019b64f62216f83345474c5a2f376e1)
(pk 8 22 0xaa3bd883ad475dbde46312d9dc858fb31267e28e632489c5b23216cce57f8462db44912efbeec57a7a49224bbb009ca44857e030b60b1549b66a2492bf216ccba11c2785f77a42c2d6fcfc26527179e90eeba0130bf2ad1483aed21de68f17bd44e716de3819edabf144bbca791fbd66bc8fc8dda0ad99ef42aae33dee4463f0535bdfc227134d27e4d2c60af7d4776bd54ce492ac0442c58a7117a3de716189fa9990e79ae9bc14036177642bf02d8e9ad246099ee7e79619a375532984d614f12ed79739ca4962612493f55d29551643df863ef0fa3a0068cf7a17aed9ee9f7f0d6bd018fc84531fb669257b7f47afcf50fbcd568e80cb1b362ed5517b14adc8a8eb92717bdf6a3801cbc2d28f21cf))))))))
(br 136
(br 165
(br 137
(pk 7 22 0x1eeba1af21e1abd266bd244b886f851610c8a07fa89aba6c1a0f6f95700907f48abfab58a6f95c13bdd9eaa4e745ead8a834d6f7ce2451bb4a998bc54284c9d6a5845eadb3e67cd9841f6dfb8a8e21471fa644b8abdd18345d4b191839de4554a8b7bf7e5f)
(br 127
(pk 7 18 0x184aaf4043c031a99a2f13cc7c3ee00d6cbd15d0305e0fc3e22792e572f5b327d13d79e26d16cf489fb62ab889cd89e67c5a9ce771a176e226f58dcc25452614515cdb448d0513dcc2a37f4710d65420865da75f44ec3a251555789dd9edbf5)
(pk 9 26 0x1093c01362f1513907046e895f83c3734d20f1bbc45516014d3485791eb9e04fc4cd9608e8c4ca62d8bc545741dfc3abc9948a6cde7d4f4586c6bab9ef5a19a2d7f4a7df520ca51d0d4e927e280a344d1d1b7102af836f21a1e26d786bd59f2c43042d6fc6d1bba8975854330ae16d94ef88a59a99de4b367d652a2c23aaae7052792c6b662a4b89f5e2f07de95e27ee276097c4e88890860e9de450d37e088466f75783d44d8fa14348cdeeea58ef9df5162f88021a26a2796746e682afa14be8e556d162f37de2778669d0dfddeb1b5fb586c9d6af1754d2d1690cb9e24ccc0ad646f1628baa2efd208a6d5a8591d9f628dc5e1a156b315a43c156ecee4baf40fe4a749d68c457d178066b6283c8c9cd47d9360a412735e7e1184df260a2138e911d12597d562a2f775e26e25a14f0da28bf8af52a19f902881c531491c775d92efc294262e128d6aacc3e236448a94cbe0a471d3148cc5428a78908bca6df118fef212383338bf28e8eaf2ad10b7c98ddb)))
(br 156
(pk 8 30 0xff23c232c5374bf9a9ba4f23be77892e3f1b8911643559dc2b161baba4c2a655eeb1786445779a230d5f269dc774657679b24d1bab180468d9baf292ef3a7516651e6f132309c111af6ae2274a6f524d2f34e78a4c2be1fd514eadbe0da3528b59aab67f764d11d7c886ec22e184dc7e17191b752f7178b35abd69135a3d4b126c9dfe82e4f559dcdd529a900d9e2a364e0d1f28936d74862db6657d57d2f9ff341b165e86b8975e788c5c8bfb788ebe7f5)
(br 159
(br 127
(pk 7 24 0x17f0f90d4ff53f7ad3a6b5681dc2d7279958a61bf96a2930a29ffea8419b1c52453abd404130a7dc6a742387c0cc6950dfbfb8c2836f71a0178aeb4e9bac2271214bd659123b9fc195b9f51)
(pk 9 26 0x15b03406bff12fe1301aebdc408bbdd8a6de5ef9452379b09ecf4a945b13aeb61c2fef4dc0dd22748b5cd21e5d31efecf9cc280a6f858890bee6f2ae4cbd13cde88e30d0a372ed14bf9b2f5c669c54b1b98ae6233993098db7cc5454384365e854b25fba88a4bc2ee90050cd18f571b08645174a8ae6146c537ce21d60faac535437ea695ea31bbdc5ea5008ddab07c6837d34e703e741ce0df7c467549f16575a0c6cdf4e916fe775179489264baa2ae6e0e74f006219feaa1a3bc0137c74d1b364ff775fc35f707d1fea788680558d063ba355b0afe962610d1ea2bb3fc8dea733aa8a3c092ca23372acb220577c4d2c770d1965dfc372ae198dbb8b28f39afe8aba13c6fa3ff7a9bce6399313d572383e179b9ef8dc532c4e7a89ab46e0183fe530b14a752efe84fc11a275cc32c5e01bc54a4f51420df131d23ff11453ea0ee8518662915c4c15125e94dbef502bfcdc11d1d0f97f476a8de3b94a789e19b238988dbb44460a548e8a47e01bd4de19b0cb1a0fc89966f154f3888bea0abf89d5c348d134613e514f25c5e0faa8abd4eed7329bdb))
(br 185
(pk 3 3 0x41461a3f)
(br 119
(pk 5 17 0x1e4977b8d478069246c5b07d27db37fa957c4ed71e6fd06ab)
(br 163
(pk 9 28 0x46448a6c3a45e77d96c0b99e3370299989479b89829e5dd5292f34c71930cd2a0b8aa44d96f9ebfc82b853c46d486f7a0f82e9aee2c8a67709e926257a266c9f8ab158459ff0a82e8cea791fa3dfe47a789bf956a6867160d5638cdc7e7139b3adfcbfcdd5e83e0a7abb9bce311c4c5ea7bc8f3de83edf26c743f46ab0ee3f3c84a1b949bc5b05b76db86fea8e9124c5c6813e18729932faa0d84ee077d56266c04753f12a1dfc9e7789465c033f22477f973debc5249bb218468945c714ead577952263b66f2a44d493d56bd350afd9db9fe477096af28c88fe97fceeec971bd20dc37faf256e2ca490f22e0bbb879369d2ca4a4c770a0b8d158cdd8513c22f7eab4be4b8db88830a2ae35ce4ba75855a365f5632ee6934449cd570a27a4ee5f32e29ea5d899adef9193c0af10d1323d277a755a6f2f8dff957158f5d)
(pk 8 31 0x3d4bebfbec1f15c5e8f1544855f04a2af7d7f228a4f13fed884fc14876ce22f8eb14bba3545bce2bea2107dac6fde8bf1e21790a4c9c671d28b99f248d00fafedaf52c5465228b17c10f23504deff613bbe834fcd845718d7941be715cdf7ab0e4bbe90aae2f1fa30bf5c150b8d5e8dbdf07cd68235230112f6c2e011b1790a7aac892e7422f270fc5415e71a9ad56d71b3c85c4e4f5eae91e9b7e084da5b15fc8354cba1b79e2479c6fd884ae08e7db62bce973eecd8e3dcd8c9e71b162eafcd26df9f6f15e94c52f7cea25cc9e57e963545c114d18bb57a437c693)))))))
(br 143
(br 127
(br 160
(pk 8 24 0x18926739dd068b22fd179959f016df13fd1b73893b6d39dc40bbb18cdb830b680a254086e3336bfb196883bf6d7b56c392e7deb86dcceef3a2437f513ff80b48fb8ce7d73bbdcbb39f306bd5e6724de59e24b9c8061a36fb3c48a19bfc97f28dfaa673eda14a5b5933ceea40fb7cb255539c0b7892e48b6c9d37ff2743e1ba2852e5e615c5e77bb805bb8b2013907fd4f5177a064cf7cb3f9dda496ba95127d9380187cddd981faa7af92d382516683770b7b6805fdf10c6eee585ed63bff9a066c374037b567ff9837ff139c83ed39565296205e7b6b5)
(pk 9 29 0x3ef25dc93748b2b8034f4b798bd9e5db6cea0e9bed032d49fef7df7299c4ab6e438994ab6e9b3cf5e9162f4f299c4b93b8e57a19b3e968b00bd4a8d0e2028913c68e4bcadde62bbc50e6b492916b97a376c8ef5672bce7aeb71a9d3d54e772e7ca2c04faf3b592defe51eaf741bbb7429e477ab9137ec48d6971e71adf3de25cadc05c9117239dd0e375e200fd11c37d1226f7d562bef76a2e44ab0d25cc8f16439f29d323b906c4922df290f091f7b1c3c4c0b7259e6eb3ef737db64e1bf16893dfda2a1acfbcd5b3607aadee6ea9ce928164b81e19fa843359c94d3baac0210c6c330ae81956d6341a9169cb2f317a3659ef0d2679a2d0ecfa51e50f2ec4d124f0a9657381e359ff6068fdeefb20f3de525c6e69c42b124391483eed220d773de5bcd564f318f58b488ae6e9dccf1a6f9e6cf769b6b9ad564fff15bdb446ce8d5))
(br 97
(br 152
(pk 8 26 0x6ea95da92469ff73803f73ffbb02de51a702dbaf2eccde1be6f1aa510ecd5b44b910a98a51a9258ef28ae11d1a4400fb41f363758e531b26366873c965415bdecb389be0ded0687c4b43ef10b78fc9f835d496391139a1baa51a96891b91b5bbca2aff48df89c6cd888fd48a6fa7512bf56d2236021dcf2c6c8af7d289e573789af86246be1594853a29486c8e9156db322bd46e77057bc632d127f8da162f27b1c6a6ec544ebfd7)
(pk 9 33 0x64723448bc3c6e68f5239a35b3076f12ce53b84756d4b37ca925566f35afc4e1b16ac707c3ca6fe51a95ee2aef5e732bc4bdb3323939e2ef1692419427c035587e471a30fadc36fcabc4937ca5d3f06bb4160fd8e1e2722e246cf7ecd2c6f2a49155fc881e0787dda05bfd163e6589cbadd187299da1a75bd616f71b2e9f9c40211dfe2a9253c841ef23bd3b806d39acdd79cde1e07c4bca13ecc0f36c2c0b0db6634ab420ae6c9f2481f2c92522364f0db74eecaf72e9fb101de2cef0f37cea6e97484fef5b34889ce5cdd361ff957e89264b5f1751207d29ea5d14809ea6faeb4644c86ce5374bd265f492ad908503bb752c6c797ea8915c4e0a26e5ae7a8a521725b1a9657b9e75d359d44e9105bb98b2edfe2a363f6be787a9b31a1ec394d5636427e7123057683a924540b7fb5cba5f3935))
(pk 9 37 0x15765c9b155216bf3762f3a89d9f0998db2f52318b286ade135f149ccd8dc14621a4640bdc63e6ee7e5efab1b1cd3b933c0fb3d762ed7c67a17717887dc7128aefdf1b99f23ed2890a786c9c54769fcb12d55778b4f1d7aa2457fc288d737e51132f89ceef5448bd7e2a0d178aafc3fae3103e1362d70da79bd0bb6bc450fe26ad62f5449cb4e526784f5c29ffe7b635d76aa1a3739678043be78dafb3e2fb78ef3a3196e2aaec628cdf2ad754a917bb1c47b6372adf92ecf18bf2893f04efe5a06bf2992e6b63aaecf361a73160dc68ff1548899e3e7b60a438063aaf392fcd05dbb83e4dfc87edd6bbca42cd6f7dfe722a5f27bb43c427bc831a47b600df8c60046cd0062c2365770bc354af36269c4678c594d12fe5cb8690b3f3593def83a1e238e89e2042166fadd223ba337835de8ebcc031a9d455357e0118c1e8bff36dc941988a50e008cac5066b0d7995e3f9aba5290a3ad9aa9bb00c877b8aaff5c3718b74529663367c8d3aad9d5e6870506b641a83772e7f53ced9fbcf59a5290e0a3732afc892471237536441e01212eafcb)))
(br 171
(br 163
(pk 8 27 0x3c8d97ba5e4bd928b2ab7bdf661db748931cc75fe92445931a79e9c3ce98906ff585bc1af0fd79bdcee75967d61466cd7a5daf2f4077cde1deaa5099397a692e707cdfbd2af394697a5e0d96c389c266d2222c4e6e1ac7f509d79a624f5f33f0e2c3fd46295637bdeef53727286ed63f86ef5ad0ddbc1a924fc3fdb437653a97c6c590d66f1d7be0eb16f5373c90e7d1a6c8b221d954a77960b6d60e75633c9bc7e924eaf7fcc5cfa462d94d7f17b0e459313c1)
(br 181
(pk 6 23 0xf29e43fa12b712d3debbb2f5be56cda4363974bd21c2fb7b8bd6b72ed0d7b75ee5ed100bec34db2da2cba926acaf1d64b2aa536c9de617417d)
(br 159
(pk 7 20 0x109b176ba3764708ec75ce108db8f4bca3770f7f1ddc4f1d39b31bc21b44ffa945eaa37ca6474f13f27fc8ef4591c0fc9e907de4bfa26592f4e475be4484f4e1bd7187e71691bab2ff543ac68ba6946439e54af52117cd0bd56899117a53ab0115)
(pk 9 35 0x12d8589c218b53707c55b3229bef34928243af554fe47e41aa3bcb3c85de67ad2bec9a89a21e447052f49043e377cd3a5e91cec8ef289d09478c892bb611afbf9152f1859b5d03ef3015584b6ecd359efa5b64b79709951d510068ce49164d36eeeedb33586d75ea6f37c32e96da15561194d2f2c389d35e523fa61a50baf2c8ef79bac28b13bcaaa031effa025fdea42793ab6d5659308b793df2c84db2efd17dfdee3c9365809b8eec2fae2177e803f7d38d2c26fb0ef56d8dc5ed6aa795169fcc003c7d2830df9bca3f93366ab85a74b6d8bd4a6f233494e8b0ebe137d07c239bd123faad8edd11cead61c6a07d177a7645fc9934dbba34e88f5b84f238368ea86c27a689d5e68e801bd69e58aba57caa4e2a2f1546d7a4c43359f7bb0b3c51957cc27445e37c9f0c1013a3551a9bd56f79bf71b8dd422ee4227d621366fa958e273a8bf6dea52af9b65ff311d54580455565dff249298a61e4472deaf1298bdb6de97f6db37d09fba2c3c8b653265f36237137c19e169c2e6cc77bc827f694a60169c2e6cd91cbfedb78dd8b0bbfa79963742f8426bea285c9846eda51b6704fbfee31faa8d))))
(br 185
(br 73
(br 159
(pk 7 17 0x63bbe1289b8843ff71b6eec658f7dbab1783484a47fb1d72282f4264ab61d71d309dcd9ae970db91137a0da66365402c973b9189bff08da3a638a308ded0d7bedf0bd0e4516cb51be6ca59117b742c4dee6b13fa88af7d564389a5f88cfc1b762788a344f8477a20ded30b907e5deaeab391b37d899)
(pk 9 36 0xfbd9fbd4a90c068361510b63427f3bb55672c4adcb1833bfa24c99e019cdeb1c2e00b1a911733d99dcfb2f56affb64bb4844b09972135d3cd5b9bc7eed0d51364f36f5c36c2be1cece4a3dea2652daecf0b92d2194c5b5e9e6f9c2fb63b486c58bd56ceddb68979bce4b836948a274881b97a74f979de6654a0376a2d5a5f6b93d88c2656dbbce4f76f98697cdb4ff84df62f7685c1a7ec26306cd67ded8160f8dcfcbce915162960376d12f392ec4319fa9516d0332bc401e79e66f6631ad6b93c2ebd69e30c68c2f92c6ed8be4c633ccd85f1034bdb07c5e8cc344f3c70ee6f4bc43df849b9138d9869ef1994bb60ddb5dab9ca510376ae779db6db58406bd30978edcd9cb129987c5449ed26609448d57559be3776b4b8db62f4b0b9c837319c98ece3a05b26c26c329e83769acde7bf2c37b62fb3314801b919b5c3b8cb952b4e4f06be2f7fdddaf355b49998a433328dd2db371c15fd1d1fbed45fe461a2f42798695))
(br 94
(pk 8 29 0xa2d9a5806773a898bc8737c8cbae5ea69d717c5c734a9244e4119cf1f9e7c622f4b4e34365f6ccb36b89aac6e9252c979e1af56223295e755d89ff56d73f27725d2513b8d9ed26173b63de654a27233baac5b00d577be15c4e08fcadc6e30e6cbdfe4765afed70d71a49f10c662f791ab1b6c35ac7254d997c829ef13295b89d9e8b33e95e523b2c7ee30d99155fdae2f0d7fa49234206a957f3f6b9183752995eec429099b13f4488f0a3a7721c42bb2c2dcca59975a7613621131b1bf88373f0df0d10d885ede2bb4366ed444cee204edc2f706b7dfe67ca9a75ed299af)
(pk 9 27 0x41134b7384bfedbfcc316415f690df988cc3044d5e6328f19b60d96f3492af621baada4d60fb6cff42f33f36f3c422e0674a4d9f4b7688be63237348cecc5ee413728d24864ab5cf3ff349198c2ccc8fcbf459e691c8c52dc6498b28e8338ba5eaed1f9b7fa45ae9257ff17d94468d3a2508162f0eb488a4969e8e86e1bffe11b71d0eb02d228c266c892a192b9b78a2112fb6d38162ddc896cac23673638a5dc7f99f5314847e1a373c417db5e6385c7e36ba309bbb5ae01afe1a17197a86f2cbacf416979f18f3997bbccba5f20987ccab3bb5d128d6edff1a9c536cee40bd4f787cff44acf9dd140f964f7f361393215dda274498bb3178fc52af799bcb72eb733244d6f34136799dc6c8a72c8e8947558d5e9126463dc4d04badccd8659b31b915ef898ae0197d8a36826df69adafa066ccfb3edba82bd16d24b6dc6d5b225c392ea86c272643f619661eacabdb2e956373cab79d1627f)))
(br 101
(br 213
(pk 8 26 0xf0a89d248d273700a0c2476b0df0bc43fe94ccc60d07c6339a57bb3e69a236ad23a21f6d76052ed889e2e6d8e577e62eebc26e1a26fbd48ffc4d2a6e919740262a51b56bdde6a27dff79077ff07e12337dea6662bbcdee199f9442b8fde5e50b97c4e2e847924729718c58877d97443c49f4c68b0d1f9e6c4d833ff1e22e4b9be07cfc870d050f0dd787e1a19a3a8316d58f0930dc144c2b9fff7c42181e870dcab1cc22b8cc086baccc0bfbfa872176c63066d3f989ec8f5e7fb6e3a0d632c72faff5fc971b3c9f534ee343689489bed2457bd189d167df50de58989a5f13719be11e59f1556d22e325de76cd24bcd1d4b69558989c9fb612f6631b75738b68b393ba4913489b31b2711ce46ff07a958c1)
(pk 9 29 0x345d790f7ba755b03f8df6c8ef13b86e8c0b153e85c28342eecc5b488db6e25562a05ab6c8fa42af1319b7e63cd7d0e448be35fe82f12ed1213dc29aec69077d448eb1b667bd59b1b8bb01912d990b795ef25c9e016524a3329429857cf52dc6cca68eb6c1b7286fdef28058508dc5ba25b180319fd1e417d98daac8c3c0bab6059b00dee4f079dfcc1a7d420f96c381a6ca86e694305c8c2ff364e1b82e4cbaf57d213f0d80ccda5f9dfed989f6d4a5d069f8041f5e7d16b5e06cd6475ce9144a94bad2c24b80499ba27458fa0d1761262ec3356b3306a7bdcfb2c65077c4f11387dc2b9313ad4611b4cc05fac2544f07292c9e275e610bbdcdb9175164f22c047fe6258d4d7bb09757c3c93ebc89dba2136de7c2ec5764727ab19ddc9e7d28b25bebabec4e264df530afc125abc8afa8b6961ff3dc273e9c5c88e4f8916472bf81ca2ce9cf97ba6bd42a74bb32889fa5d93ca67c8ae9a9d8241463e5dc975aff199bc9f65df31e68b11c5c792608e7e363e8502e1359f4984b93170de0937d4f79d1b3c8bbe6613f0d9ad5e3f46330fc731))
(br 94
(br 213
(br 221
(pk 8 33 0x1bbdd76f3154597a1e270ba74373f0ddacf2751be8ebb48cf3fef50d8ef16625ce876d8dd91d1252a88d1f944f779464c27b1c975a9e5161718ff899dda4525f21c63b62a0d8e8ba8c5ff396897a89868066eed79d85b5baf654a92455b661f73bbca46ab0343c6ba4894f638d84c5c0b1381bdae44f5f18c0dcfd2ef589e7e89e77391b6d97dc6626de136f4e7a93c1)
(br 210
(pk 8 29 0x310f69c87769745e8e8d9a7e108e7fb13eb61bbcf8caf6ea9544ed25cba43bd54aa2af924c2e51271c13cdeafe2730b66a21f9318939ffc672398207fd361b57b498c3f4921b72af0c7852c163ebfc6e62c200878ef5f7a31f7718d1eff57b9eaf7ddf41b0985be3883ff4d983d84dcedfb13da64929ce1bc5f181eab25c0b43887777f9a40b1a578698c0118c9cc8fa39c27acb2322c9878fc10eb6239254a31bec5c2ffb3eec34bd7de900c5e76ae769ca0405b695e0b04722e1c67fd4f2a1c3512e04332e91a3a7644b867da7d790cd1798648e09a43c33fe179388eb03a7361bb38a0d12a3b138461cdbb8828dadc2e7702df724cd)
(br 243
(pk 9 32 0x5ec9acfc3cca2bdf149a63a193f854167f9b67cf21b07931c6d6ee1eb7b2644fe8ed6b1972558c8b8ed0f2b85dbd9f70290f0dfedafcc1a15377a98c361fd85ad883296f7af5297a4df5f62bed836097b2d344179b27106c2318af1ca17302fa820f19d384fca07af8bed3cd06f04219154a17578377dbd7fabd4a6584f7fdc63e661cf9e78e95e82ccccf939c74467cc987375157816ff1bac7b489179efd244edbec2e36ab02c4e6a7bae8f2abcc9752c35450eb30b63d4d4f52d9fd7585b43b0e0bf6d8716d34be36c2f5f39b75b6da7775652b7c7bc3c5c3a9fc163927c586d846eed93c261e5f79a59b7ea3e43ec38c644bb69e7390586e73566118c79db02d89845ef64a5511b9c8e62cc5ef8997d2c369a1fe50697d346c4cf386fd5d13e4118744e10f2b7302ff18c4c57512f84cdbcc4faf114a950cdd9a2bcc886768cd29f46e7503cbcadcc41f136f82e320598b6d6dfa86e449b71845e6e6af502c6810d75b8b60af6cd15e6a630d80cd2ed179dd847edb02cbefc8638b22dbe078c8b75634db194d078a8e62da4a26c350e33)
(pk 9 28 0x7d0ba3397f80584c3daf7c34a33447c615eeb0db4ed8df21ebc616fbda394610c4e438aa5c49dba7118dc8adbf79fe175d1b65776b1068ca6bcd5e11cf7e10c7dd192d99a89f86e7e5ef9a4915d1d4b31f5b9c65496ba2ea5c8dfe7d261bbb803561ed39f588552c5dd24b9e4eed3912c6bc4e475f48b326e8d89ab6fb6917054ddc8370f099a2c3ed9866ac07992a57b0ff8326f8c377769c96af621ba33c97a2ae355f986c9caf72230df7c931956c7efb173cc64c61fbceaf1525d248d5e657f19d5123631e96e660d39058c717b4a95b31b37d56924689be91bedc7b6d623a00c12e85de631961adccd4a26be191ebd73be524b663524905bba57e1caf2d837af174d45bd2178fccd61dc66f98c1a05b2393c04016cd50cfc92e794b5fd8e018b61a009238d9fbe4732389f3585bf31f92f0da795bdb31c6c5e549b877200d58637f9cae77940b16ceed572de6c3b130e9257f6d))))
(br 160
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 192
(br 165
(pk 8 23 0x2e9e5c933da7968236e322d906fa1a5f0b8db57b5b26dbf53dd5e5fd257acc1bbccf3f761d25db5ea239514ca0aae4f93ac1ac3166789b0203669e46fee82affe41e388031aa66fe44f67c03134b4d826ea953ac25d07e470cab18ef174426652cc55eadb3ab3c35b6e6da089ef646c1e462f57a1cad89b59ee79e14b135141198909af45daafe999836085ba5114bbfc8ef2de53e802837a1592dbbccba778333c644ccf11fdebd5435ce4b80b1512272ec9e36d2db3b976ef864239c5a4ee93e893f84d2de611ce236d6009f5e432caf793c338a270b6dd3d4fe3ca5b596a3cff257b6326009bbe525f98cc38b76fe709b33b93c9716d0434f3e100bcabe0cc9e797992ef45916c4e320faac9d7a713e8a1)
(pk 8 29 0xf54b29150ffd4022d9c4ac785ef81f453b88ba5ae117f9bac06d1c2ba1f9649734260fb5d8a2a4f17aacd86eb30dfb4db439ea439b6f68a86a254a66bc0dfe608fcfd098ddda2f7abe9fca8c16baf95e5f2e9387f2ab8fccac5148d4e9192f5c47562ad222bbbb5a72e88d9fc35e57899b95e4efb7d79b586e77151dc98efe65ffb4f279dd644af84ffc3246f3224dc6e66ec8d6ee44ffacc6b5edc11c69e7da4eb302f5b9c4383585f6c3bcd3ad77a0c82a6625fe26176b27aac4f86e66d6273abd46c57328ee4d5ed99e5349d13faba4e97489f7fb9eaf341617b90e5d27978785432d92e2edfcf2dccc6bf30de254af7c017be79fb09e0bdde58b064cd17b66019ba4d3f8d155589c9ed71bcf))
(pk 9 26 0x2da1df5eeff234b6906d2bcc026b10e635e85c658715009749843402fb17bf2a866376c4837c418d125e4e3c4c6bd0df50ab239c91a6cd4a2b5b138bc2603be4ccec9e44edb4ee6cf3869bbee5282c3668186c4ed802058a92e5f227de9d3cbcdfca948fd4f33ceb6c3be868aaac5cd9b5b97ba8a58b6013c93cd6777d1bb238a94a0b098b8d985cc97dfc9ac5513ea0dab1b31afaf74b14a7f8977644c1a8ed803e572e304cca25c64e3f421cb0eccd9c4ab64f00a94c2d98b9a486f45e7b899945f2cf97db0e92455fed75d06e8d92ef2a12637115186fee1379066713be28333bbdca5ff9661fc402228da59f833007b64bfff506f686cdd88582c87558abfda4ee5e9066c7a8669df7ad45227b96910f45fe7728edf762d496877180c0137629275b92d277bbe35bd75b9eac38077da58737dd9bb3b8a8376c4e8a643621fbb3c91b486c6624ee63366c3afebb5e799b31f4c9b892ff7aff3c9dcfb3cf1226799b57ae97af72f05b69450cc48d04cd6fabaf31ce1191706a25fe4b9dd5617139f816f40c2ff144993c91bfcba17f50f)))))
(br 159
(pk 7 21 0x6db09b0d6b7078dd3a2c89a115d3a0f1646f7f1acfd6a3b8fc1ca4b07e287fef86fda691b008fdeef21b1fa28c2d39bbdcccca4374df3e06bb9e68802db5fc6c844e3f4f1e4845497278a5738bc3caeb67fcf7b0994eef7c4252365634388515127bcebfc7a8d3f67c7cd17699)
(br 117
(pk 5 18 0x3ec5b66db46b1a196506712530f7fb3c0f5f61690c387fd37497ed1f7ebe623a2425d)
(pk 9 27 0xed2b70f1187a446f97138f98b8335fcb3d564f691af085cc256e448c5f7f5149c97bc13d60d84ccc375d081c5cd0f90f653ee921e592c644957f2275eb5da42e4f6780e5db79d08237198d6cd3a07dfdb6e010697896335d0662e35e106b335f0d23bcb495b92e1e198060cfdcf7960ccdbfcc28c0f5f21d04986c5d2677177dc96ccc1997913a48776a0912d3d2f98ed0f2e93c9accc6e333f345b3d7381f7a17fb06912bf9f04d7e887c8333df06278d8928b19126e20e26f6e35f2427c20ce7409a5dee6eb59458fecf3b0e5feeb4ebdf6d22ef445a7f68975edce00a24bc89530f67b3ea26496cf0feccd08be435b0683cada799b0d2792c3c072fbe5f233c9998f3f5747bfdcc49e49e68aed3dd3a2d8dbce27827bc8a64262b86b023a9f4ad99bbe26f59ddef4191b6d3a450b27b714fa9ea452b68dda792e83e8e71bb26bcc02c49764872692ec3c585d1a477a1905df469adfb4f74665798376636caa2cdcc5231be13b5ac36824cfaf217fdff9890b53d40406ce52fe35fc80326f7c6901af89d7393c35279b0678a3c9dca40d19c1066e23762af7dee273b4de12998dbcdba614533e950b9))))))))))
(br 106
(br 137
(br 135
(pk 7 28 0xde3286af22dafcd4f2677bec26ecdf1a1989d8a371764c1ab7fbdee04ebbd427e6315f0358cb0265d9b79b9aa6dff80fbde6db6914eebf9ffa456a52cc9e924ca371782487308aca6a57af99bc55f6630f26a26a666fbd5a52c62121b4922a975518f26f492d99762af34b376d2f5e34d05)
(br 123
(pk 7 23 0x31d7375faad6ebd29829584dbc35b9dcb8bd9e92444e28dc8753307c21bceb9ca6bd1787856630d4a9b6438d5eeadd206e53891fc6c670f3b8248752aadf812e367fd86307cd17ef60f16d35fe0e079b3bf726286c6ec5b6bf2d46a1f962ee2f152cc3d1b8fe2a35ac67a878ef249eb5a5fcd051883e1)
(pk 9 32 0xf2a51af744931124b93a3a45dabde7b1397d7e3527b5cc5ea1cb5218468368e72df3bc0d03e177691cea4c339be1211c4f2e1b81d85ec159ecbe8976aab6cd89c8efa3fb912de13359ec6bea098ea7735797b8368e6f7ab977bcd75a1b9121aea3cfaa9556392737a46fcf7598781e7b8a7f0994ea4537b97a8b2049165dd9ad23bde5f6db1463267b0d363d8466a3c9d444babdbd4b33b8021a2930fb9d5f5ad4a0dd8c79ff0dd84ddf2db8ddfa69946eceb47023a69b8393943cbc28f47559ebde1a0772adbed5a4cc4de6ed9edb358e7c43367dea599bebf179eef61f15a3d463a83bd4bb049bcdf438438bd12650493952525c3704bc4d96dbb0bd8dfa38876f3b87b6c6307e4915a0f879517e8c0e0e73749e0f8c65f52bfcc5b36d8a869ee5851d5b7d9be450f4ce19c99a50e0ef5295ca24a3951a51f66e3139ec44ba9c91a44473bb53744ef53d90f349a63224d633af8579730fb8555)))
(br 152
(br 164
(br 160
(pk 8 28 0x3749e410bdbb0d61140fdcf13d14bb8ee0ae43769e3d5cac0c27c597abb4520b1e3b9fc770f92d04f63fa45248bfcc61be490ddeb68f36f8f427d2cf17f9813b2597f336bb247b0bf5d12bce6f67cf27cbebb41477f32aa49827fc89f92befe051a0afc4b6964ccc51ffcffcde7ff6b66339146fc357afe1a5dbd52def233cc4f92eb68f452412970d2de61f0f90fa7522af6b89c15728b2778f452123ffcd22af7bd7f054b3dc1f1a0dfb6bb240a8ffa140c99b5f0accd77b9453c0b2c4ba3417f23264967cdf139ae96f2051a3e545f61a058b635228addc6ea586aab92592ebd05664b55e7f242f35decde267e5b307dfca457f15c6bbe6bc15e65196fa492cf13bdf04fb3b8d1e72dc835be87)
(pk 9 26 0xf21f23ffe491ffdb054acf907dcde7b3cabdef249a29e0a07d56abf244f05fae6fbd44e50f9f935cacdd9f7f2ab82bc4def3439e6122ac9f05fc9bd35570557dfc374121c141ffa1baa93209ed444dfe0a297a9d519f4438ad45b357a3cc937dee7905d7617fa8e2db43773dee4aa28cea1dee07df7df2c517b2fc6eb2382b6ddc803d7774564dfb3cb248874537efec215bef6623f73c8f6d7ed1ed3c00e59ee3c73e67bc8d855a6b67c126f7bb5d75847229bec36293d24a5bb6a95547ff48f93ce0b6f04ef0f42b4898870f8a46864c158afe54aff2789e798241230fb7c2f8f13c1ff51feeeabb436cda4522ed0f4415cba3c9eeee911cef16cc3acf9324d25b628d45e1e7fff93bc52f50bc3e247fb09ee48c6bd234858d5aa51793dbe69ff557d3bd04a26e338b30f815f5dc266b681413bd5a33aa91bd7095abbf70657287479a1d110eee0f9ef759e452c302f8bd658fb0f2eacf9bf7ba4bd82412f17ba475846ee87087bd7e4ef7d397a8d8fede592d043ed9aadf8d))
(br 159
(br 136
(pk 8 25 0xed35b14dd8dc2b7c59a1133bda70291b4eee1be4cd98111e19da978a8da4a77b8c5752a1478dff7132cc3e1f2df6bfa827428f52a25eacf9668a10984f5be779bb04b032d5862969c27cb35d8df6f3d5132c4b46426f295beed130860daaf292e911b4e977c92944dc60f8da757e5db92e202585c6353a2725de555ff2f45eabbcef2b664bafe9d2ed2d548a2636ea4b4f3dc42d7a6e8ddf74f259d4e232e2a30f6fc5ea19d10bfcd833ed794460d757f847260d2275c2d1)
(pk 9 24 0xad0993cf7d7158494cd4994e519bcd46735dc4f719dec5196d731279ec062a2f0de791321fdd4a5d919a424eac36b9dc03a2f53511a8f69eef66c6f0dfee0b6ebb5e94b2c6c46651b790d99c1b5eb8cd406025e4a671379311f68b3379c45ea279134861af254a1f7a889211794f5bb8d8a13338a9bb0da99b7a1c6835be6b81f9607ce7b433bd88cf63713090f66deee20d6f86fa1f506a5b7d509bdc1f25a177601a6a999bccad221e8fbc13a50a6b9893d9f0d568b376a11774cc4da4f23bd105c21c4ee093789b3e96aa6a0a56babd4df61ff1b31849c48b6abbf85fded0ec26f3c91344e26fa45eec33613ff1517bd55456a30cef2557b5128cb0aaac9c2f2bd709bfc376ade5ae17633deafef7d22cf086638a1dea34930f8f5bd964baa358eb1b7e2106d1bd83e21fdec8e963db4df9bef71ed7e0fbdfb50dfa828ab7ef73e4f7a161b6dddd7aa583e2bae3da5a789e6ba12361bb4973b5ecea77691965afe8877429d7959f37898d9ac6e7537c8deaabfe27b98f))
(br 160
(br 143
(pk 8 31 0x2da78bc4db3358dfc5ea4b8acda9f976a91053cd2c1f51059242eddcfc8280c9273946fd57b83ac564f1fd1df5555bde7144af39f976b4f84725b91e26d2dba5137b0d8ad99be26ac6ff4b35beaabd5daf38d1be3bfbaf8fb7b02d12bcecfbddeaed054b3e4ab27d1d71fc850243e963b91bd8670cd4fb637b9ba5d9c9ed2fcc5f6bbce56768d599ae7fcb109761a2f6297c4f0913fdc968c4e7347920cc1b9d14995f5eb7bb14f9775df146589f1b9c9ad9f28f685f963dd59c857a86fcc5937e4305bd0d9d610311c9702cd0df61f2b48aee0cf0ca2e41477967df99be1c9778a17eb8dc144c974b4287)
(pk 8 32 0x4e17619aeddde26cde76f5e8d4e88cdd12aeb18ee42f235fd0dfff04fe7b5ea7b1dd7c139688d963666a1f258ee85c8559a96c98e7cd9e72649176ff178a5123d7ab66e5cc5f376b9223967b598d9b7af45efc8427b0b6bb97de66b861bb5a778177b1bb4d994d6cf8d7d1397c6e04c13d8bb266a5161eccab7e442732cfbf30b65e56c928706bec4e14d9a8a947f32440d860487cd6233256621963bbf2512f05d702471a519cf37daac1f5fd9f1bc923baf9f9375b30d03e8d5a616f30aec472c7143b92d73dc8dec6cfcc99cd51738dd249c90e0fb661a6eb0eabe899e5ae0adf))
(br 165
(pk 9 32 0x232643ab4d77a437e26bbc982749be2d885ac275a5ffb86be72aedb92ec5024b9cce77f99b0477b7e426e3f3b3179f5369426799e4dd636186e88c99b3a8be8e37cb3ed52cbe51c297e235f76c79e65426bf3dd1b88aa6cbee5cf62f1ba3d3c374d9135a96d9bb56b764734f958642c2182497178bfdf8bdb3529e736f66f10a789ed9b0d2d345e7bc52963c3796d47296fdb36936786bf86d3cd9f6a2f23fcca3c4afd11e4d37e4f7a90ec32f85ebf1a04a3931bd3cd6e6ff72f46cdec327bca689f84c5092fd86ef442d9e7e8871e8f212bf7a83e3767c03965f94d56c2a39ba5f678bc9ed9bcec32ccde43bd52d762a4481f452ccb53bd8a1abea1c77c2f52fdbe22beb7421eb7b43552a79c93ce786fc3ee3ca96894412cf9e6599ff7a110bb54a2bbdc33a9689443eed426edcf4d5e8dffa1bf4a8c5dbdcbc42563c6b1784fdcc2bebd2f6535a71ecb19c17b7d188ca8df797d79c28d)
(pk 9 24 0x53a23dfca4bbce6f49e4a37e56bbbd41a1fe5d8624346439be277ab78357f96617bd441f420a4b61f3150bb09b3ddaf687ced456592ef38f0b6d27e5ea2a9643bcf14075bbcea6f9bc5fe62ae4a8aae0aedff17e8cf2ab8968c6b3c97821df0a958ac307c4bc130b4bcbd414a32c3654ed3cb4bcebd14f3df6376fe3cfc7b31a0d2fa38ea3676b7e1347829a9157d9dc124bbcef71bd2c2f60d0cadef5586f6411ee3c1f462319cbc82edc23b5560b4c92554f378df2ae1f33ccf7c789a49ff4d4b0bc28bfc928236f35fb0c151ef7a24d26cb178db093d05557e3784effcc96d269bf417982a1ced7f9182b7e240f877474744be9c98f278f5fe76fa8dfc247cd13d7679dbc65964bbf1dd863d0da1cea79def1e6cefc53d0cf7a38532e888dea295f8dc98472c28d5f)))))
(br 112
(br 156
(pk 8 26 0x14ccd76cc5bd354d234977d233ca8bb54a82924b567a6930f25f7693cf7cbb5d9e43ea79e28286c4ca6fe4de2b4d48aae016927b14f23bbd82bfebce5c4d04ded617ea9ec549e4e1c6542bd6aa5d9095fae67931b3bd3a21462f06c982d5c57857acef7d49535dc0aaf4f2f955349cde57a693fd477358bc4ef2375db049d7bd1a39fe158d9dc4e6b07cf65d868f75ea247547e5bdfcb1)
(br 102
(pk 8 26 0x9878ce15fe5db144ebc2fbf0ddde56eb554afe33786bee238256e880a6f9e5f01e68d8d25cd985b20e87472f9bd7e4f038a91554fa826c361b34f3cf0f5bb0dcbf0792ef73745b629bef341260a699a076793d5e69aaa3f8b90e4d93a442669af1a6bf239f25d84c162da4415046fff8f3ae364e491cc5cf1c9b86c545b69278dcaccf270ddafc644abe2fcd42798d76e9bebd489b390db5c3e13d69ac134b89c143c735ecf2bc2721922c91383b1)
(br 90
(pk 8 24 0x82ff2b7ccf3d9957dca6078a81e56f2f5e72e37e65e17a12bc1eb9c6c34bd5e01449cde94c56fc03a7583e362b227997df467156660a056da04ccebc1282420abf39715493e6563d80e1e0a82427ab938c68a97e68f31cdf9e60eaadd1505f7c41f307c55f4be7242edcf15e1add768ce46420aaa07d239717faf04f63d44abcccd54bc122b6782aaed2d607bcd125f1ae72376944a390f1c0f9848a43df5b753ac673598932fce4bf0f3d41c9eaa42cf05271ac0ae45df683e4483fcc266c07ad1521c50980f0bcced6fa5f131b90857ac7304262f9155c726c2a37f50e75e9e0dc10f8173c4e130d9a0e4bc3c0f26c50085644976b9093cbe57cd678673613f51083ffc3b99b58abdf83db47)
(pk 9 35 0xa3eb10236894deaa9d24fa33ebde0a4f1b8a5c66ca25a7d5a1765f9f09b6318a6e1b93cf8266762a32fb3d35ef9ed4439af0a82098507c3d14778f7b90aebca39e84da39026e6f03dd6cf3655bee237ac84d96ec15ab2251c1b3c930dcd1e4680455c84efc356ec56395f28f223913ed02ffb5c0be71ee6e1e20a9a69bc8aad4628e2f5082bdcd9262db93dc3cf639135f03d3ff90168ed99edae0f2eb057bfdc07d1e445e23361ba9853a3b93b456aa68ad7f5f1215416d09bbac57ce4d27abe241f2706fdc914272376decf7f27ff2e460a2783a0898f7070f6217cf36ec4ed7890ad888f9718b781691678abe637744aac4f30951df4628ca24e6937f9cd82b4728e7b3421825f7fb5ddd15a46fc461e3dfdf7b147d2bd7adef67a6bce7bec4299f0506efceb5058b3c5651e6b5cbb07f6855041b461b33beb4b159ee5ae5dbfd7e69e31cd50db7815ecc5ac6b349335fa6bfd45e64f07175bfced5d8bb6f5135f14c5083c291adc851acc5eebcf762a517b6610d9e310fbb5eb14b3e20933073667a15df9efb1a4a495c77a7b874e7e65f153951cd6fa6f0d4d17e2b719881e0a30e5bd0886bc46f7eab3))))
(br 102
(br 167
(pk 7 22 0x3b506dfa9dfdcb97f438c64c7bc3d2821de28a9bee9721ac5365f069cb78363c5e2986b14be6f618bc6fa22a8f79aec7b1e46879da93807bf9c4562a6f9104cf6e6bc03d1964797c3508711a7347145471af3ff)
(br 172
(pk 9 29 0xea4393e88d11854b6729dec537c0a637762a75221c6ab60390e5da4a9253a492df26c5119535d44ad93048bb19aad224f15629b8df716cde5af28a5c2dae7aa51557d8f7b846791a9d5cec57d37dc6aaf73623cc6f67d80ee3e629abca2f76cdc635f4df01c2bcd1f8606edba446ad983625b70285b7776b9de5479def725c6cf6961e21dc6be05b7d3da9de806235136438f7219e2970061b5656869be6f6e86dc52c0f0a29a78e3ee4bf311c781e5fdffca29bcc1b7e0ecf06e8d506e8b23a9ceab07bdc9757945c766e400c1cbb718255a2947afd549e0f157b9bde65571e19beeec971b134b2fff8f2d91537d226e92e4f5335cebfbdf0cc36d726a389f8a8f6cebc15c8e87116abe8d615e6f74b7f8f1ff4ea5ae76ccf7fb7298163732aa88f8c1f19e897c3ca2976d9a749705358dd565f4b7d02d55ca1)
(br 177
(pk 6 22 0x51c2aadb31a05752ec0bae275683e439f7e66f21551501e3c07e31b18c7262ad21cdef35f4b)
(br 187
(pk 8 22 0x233db8cf205bcc4e1a217024c1f463f9fb238f11faee22fb7bdc27e65e82644913583f545fe5c478604c110ec31ac447959f7ae1ae5cf2630acbe43fe5571bddf6f3098d7fdf847fd89ef2c5ee535f8aae77f9bc3c1ac307b911e13231033deb9ae1257bdf0d8801aec5f3394cf2340f8c70c8d57216bd50984d3a33343f7388577b7f2791768ca6630569d17aab11b2bb139d4a65593275b5ff1889d3a46ff6f0683f7e2182376198cee6884c34859f7d489e5dd15aa9d45eaf47bdc637fbec1f47)
(pk 8 27 0x1a878c5abfb5e87a881ed71a9257e0d43ab6ed4b67fcb18f993c4395124b14b80ac52de616e89bd7ebe015896cbe438af18071a2a16c3ce28f7509726df098dc6324b66bf0d7193ea86473ca7ab4de46aac44d454a05b8d24aae90d5653155f938452631274b51c557e842793a8afcea1a4397944c463dd98c9621d77bbfc9e6064b3d22aeb72e0725a1c43c78879289d110b7c1a26e2039be1446ab79429439c45e376064b8f7b8cec51097b75ff9be6baa10f552505517b8abd80a8a26f70f0f68a1e8538eac6b8f7b9bc262f1ae7af67e522bda25143945080e3576aada448747a30ca3321cde211a339f6e576283cd6f7963652cdf62ffb1af)))))
(br 97
(pk 9 28 0xd8d1e142785076bbdc4c6d5c9ab67c56d5a3378261fda75037e5cf6db74943d0e4781e58450f7918bd4877d9bcbf9e77905c8e40b2d86fb44976159c849da1e15d597c0f6f479ded38d15a3d428de8e1e1af7378571e2f3d51e01558066f7bae702c5ed7489381f7a7b2a25c79bc5547427f37e03cf635d1cdef381c7b627fb7cf215753cf56f71bd089cacefe310bb4f50f47afc54e4d9f61f0631e56965f48976091b21cde7907c2b82630df1e5c8dda7232ecf7266f21c6a24f665032a1724dddbde96f7619662b38bfc96d77e31884aa3c723187c1a43da217bc87768abedfe452336395f0c7c61593a0707c8dee8f1b28f7b2295a6a2bdaa38d90937a5835e46facdfe04b8c8cf6ff794e2fb37c872268ef747850fd207c13d20f7b84c3e7bbd81f82778f6f20e10e0fea4ecb01fdb1e23c3e0a3ad5cbc8f4b318f28f36078363ca81e0a71a38340fc67a939c6150a85a381fa52da73dc48df6f06cbe6342bf1a5253893155332ecd20f8df973c8290a0879f39d6597e7b0576f6a136f01fed8f20d1dccd)
(br 92
(pk 9 36 0x428def515f97b1244afe91d424d2de2702c89bd76a0a0956d4722b3cbdb9f4abde65f25ce2823a92e1e4f28eccdef3a944e410115722f0dfa395e3bc7246eb7efb21618f3123c8991b7cbf6b678a3d793d122d817c65fcb08ebca8df6f479c90fe92f8d0f22edeba2c57de92eb2955c9ec376891c3d37eac1e510f8a9dbfee3412ffcc7b8f139b0f6b413d5eed8f2eba3e910f9c4643dd17fd3e511b79472a7c87515768166fd24bafef2bce5b00946254a531789cc62313d09a68e5f1b138be440d371d688c60aed01e14368e6f0d97b7246ead4b8f2ffcca20af3b8ca3e2f376a894279dcbafb3c4e2f2b0f22b1d146e4df5336297ce48d7f8a8d3cbbfcd915136f1797f51af0e5e68e5196cf99f5151d5a963187d9e1b9142b0c51cda08163713a24be51f3e726582a138fcc57d1ce29d7bd041f512379a24f7da12ee34e8a45f471b83e466f13a5a24f6f30f01f0f56abd2de6721acf2fc7cd11272d9b3e1fde6cf4b49284d032b647006369263cdf7de9619e7c6a5178a84c6c261f52ab6c379c6a0846e51edb779bb5775fe2b0d2161bede55fd237e2757d531)
(pk 9 37 0x870fe5dda86e349744370a273b5af10f047979c1c8926374d86f1a1f3d8f60715bf0c6e3420c6863c28bacb478368e234b885767111e192d1e26f305365ba016373c07154b7b30fdee47dd5678a82a6a8e351eefce20f1ed7ead92ef38db5c10b7b0ff787bd97a2bd02cd01fe76cc9e75966f1ede4439303c15befb28ef7318790ff355890a8d57e3749ebdaf552598c972fed6d73dcd86eb14df55798ad2cd97da8e367956c4baf1944e2f78ade7132367a69e4151eaf078381e36f31fdc9038c6796b89ab52ffcd7472bde52567cbb3893cb2ed238d929153feb473c503a6a37d6603e183385199de07ab5ef389b81658070a871bede239a053d7fef79c4c651f3d54ff3c93d9f2362a5b5c6a6f18d7eaac3e31d63dee71994bb5f9e7aa792fd1d11e44ca263364d37cde6b131b3c87c68375e47ebb23b3d55f6578d4481a1fe30c63746b5ef23bc63266b8affe1e51b7caf71b58319b5543842cdf5e790c72d4cd5414d7a1d3c1531f9a1288f77e423d9b378f736438a364981a4dbe0cf446e8a37b88297ebd6cc8590e0fbdcde1e1d426bb0fe671b86635455aa739acf6f207912341b7ef7961652fcdce931)))))))
(br 98
(br 202
(br 120
(pk 8 24 0x1304a681cc4d9829d495ae0f0cc929557f37424db5dbdbb4de0a6f87c6a2b1df3c7b011760f9f97e3b4d60f451fb3e9d0f8a80e0f0137cabacfe81d6c54e9decf9be5987c6a0136c853e77c4783d7e6c8d97cde427e262d0207b12668ddcf26956b97677293e828b86f1715639dc9ee3078a40e0245b5886f1e776860942e4f078ee8b07156db1cc56f4e87c0707874635e3bdd90a86d04332b74e8241d45ae51483d8e422a6f87c0f1757b58530663975dd418ade2bd3b73e5b6aa17804de9a0f073b2af1bc4cd49999)
(br 102
(pk 8 22 0x61191f8675c3e966bafe6a5d61c01cd07003ab9be09379166ebc4476da17e1cc26faeb1defa743cbf03cc9b01fbfa7554fc8d46dae847881d3536d99bafe4fc8b564a58575c354f0509e8a0e30f848a355d0df266edc76f21d7863ecc99b8c84baf7c1292956095eeddf640964a2d35219498701f4f4e806eec8c1c6af905e1e26be16a5b6397edf5feaf0c904fe6504f18c0b7d2c5163765ee378b6955bf2198b3be450ff85da058714a741ec4420a6f191500ef67899266bdb987bf4183)
(br 90
(pk 8 23 0x2f551e0fa6bf91a1c790a27e934ab5caabebf140c7e41690c02c39580fed8380380a784f95b825ee420ebf93253504af6da6be489552a3ddf832ef0f81f198fea40700d5c01419555e8f214d6da810385b9335f864ec899afd34ef8207951fdb20de64145c124c27d52f95e1f7a0f719669247162e5cbe36bf2b74d7b108b9576b1ed0b6280ff4bf2a324b3048a8b727bdf327ff695e0726cfe1)
(pk 9 28 0x1f6c22da1f4b495fe7e8304a297f24f1eeb36f0c708599febb4f1b8068f379fbb4535e7ba30066ffa1645c6161acc24db192a37b0afe1d1851fee19c730cb31494ca377fbb452c37d3d877c791f12c707c896f3dc5d218a4fc3ced2620c1d32fb04376117aa898b382be3febc2932c74107f5ee319968f7d0b83e8407e3dee8b2af8e2932489e3259bebc61f7197d2a5d0fc5c598498fda71a19a07c2edb47b099271cd21550dccc06bc9a544efc96014191aae03feec41d7fb0c4cf6ed1bd853c5984be8b3194d20d35219751e02614b62bf2ae1e7b3f0fc645efb5515b6d86c290c7f6383a5fd9241c589a111a2811cca58b2520e2bc84ca8b59b8d55b6f7cc46c6e8f228ffc386824647fd37e7cdb18f572f82f8f31388fe8b67b5fba824f579b9bc1f0a9920c2432521a8b8985))))
(br 226
(br 190
(pk 9 32 0x61c03d5c161e03e0e34abd50020e4e03e100babb6d8a0c8f24962db7712182c07db6e9dd9dd7f375249d587378ea4ffc8350427165cc87b0e422f556dafe833be380e753b83f5c296ae0b0def4de07e39870a42c3c6339f5d4ad037765d7886803bd486c3075e747becdf32c2fe45e190fab41655dc78e31c1ccb85e4e01649f403610eb0fcebb6c39b7e531fbb3b8bc71993245efb6ddfc8524a78eef1d8414df7b9bc8dc6892a638eade42df6db13055537c5c8f03d138e267721bf0a4789941bf9e2030dd0588e14b884c52127bb137dd48abf885edd1ee943485855bc2a655290cb5684d0ec3db1be0bc29185de71e96aad2cfd16a4229773bbc38de17216ad47966070103eaa07047a50d67c845980e1208f6037ee49d418eec533a0ac32d455cb307019915007099f17274245a9e98465044dbc598063cc2df3df7738c8f7bbf13b84ee2cfd20be802826f179dc7bbf12edd0d72638b987e302879e2032763fa91c8641f8e198f5fa08025b81e7e048b9dd0e1c83f219d4bf953c63948f7c97f0a52bc51f5761a276c0177613c76161d6cd023950d6137a49416bafec393c2eaa63)
(br 58
(pk 8 29 0x7e3f8b20fdb6f6f7cbebf81d54ba1af73791ba812e4db710b8590b8f7346f2c7bed1ef852f6173ed3ad604958524edb718125dd7856a8341c2c9dfe737caf03eb81994a79fe15d41245b9936de77020738a75d48f452014104ab999b27cb0ec44efbe291e8b7c2078fdf69d7527eb77db81fb30ff6c338e0eb09c4ef3e4af14afd570e6f8b62d4fe2dc17bd95f875c3f9ed89357c8b6e7b0aee00cd9899b786f2b83ac56f97edb7cbb5126c78e5a884595d8120e9d35bcefa3c7bf55a1c4287f1e420bbbd043dd702a0a74eb5ccc7537a7433569920aedb68718b08afff3f16d2c2e47cd26c105d7cc6c3)
(br 94
(pk 7 18 0xfa4c99a3958a5da1d04f7e5829013213194ea0d4f8cc323fc39044cf796632581996a642e8767dee1f07e07607b6b40cbe4672fe5252c84dbf99753b6ff024642e01638833ffe4ef07c5a82db66b55cfe4d4bc2c3)
(br 34
(br 152
(pk 7 17 0x15eb97c344cd060c4c0fa1c836203fd4d3b81a59278bd8abf55316867501c9b7c3d269c9bc1c9e627755d12b432d45b9487b5d8cc486e09213785305ef8b626fa77278030a338e21c361)
(pk 9 27 0x64d9391f8e52c5d8b802671d5eaa071e857aa9935390b97c630d90583a243bd78c39a87aab5c355f1eefcc0cb27520e56339c03b69f656775fcd1bc63303773d21616680a09bd2cc083a3aa301c2b9a3301f5c3f6c813c0afdfc892878b9fc8fc2bb6865ac332cd926c942e42bf5d867e8f446266c38f5c082bbe3949fc9c9bc2c8b83ec0c2b6f856872cc43dca071eb6d621955312f898c6364fc2e6f8f7df0640f57958ddc3af5ef976053d5f9ecd5344f133070dd0e7cb39c1abbb634b1f80405fd47b3e9a290f83f50313417be6fa68f5f677c2b2c96e0b814dce4ef149f5dc77cef9f4c60a4c41525164987c42266f3b8acca07e6cb0c6260fa1c3f75629afda048ac379a0757afe07bbaaafce401620498c774d265f6b87e659605177b0af01c7752a7c6a090b2756cbb414af2ee0c0d6f9a04f18059c933071766f42315bc5de3bb8de02c1c8907d7637134389e2f157b9bce6a80fae2ae5e164abb4058d5503d3caae4ef1e328e5de71167e843828a412c38b20b03eeec4cad437bbbdd9f0f413efaa8035e16d072fc7b076f8eec432c3be43d7bfae213180e5a8f9598b7166c56f14b1c630fe1024c78317e6988f59f61c3))
(pk 8 27 0x1a8b6bd4d3e45b9de890ef358a991fbdd2d7b701cb26da2e053f908b76c89be864999da06ab5311336dafa2ca7416013200a5f763d5ca5f1f40668d91744a0acc5987be675b9c4859f04acc1e2da266aa420a070f9efff9de3d0aa1cc572295a897fed91093b345c7b5f0b3045a90ff44f1c7f90abd34be896c6b367c334e9132dee8209131e8a4acd8c7f167f4be61c2a6bdf087c70bc844dee0f3537a5bfcf7c998ac627f3e8532ad42dca41a853d2bc1e729d278f4ef7da0af6eeaee0d1d5b2bdb8998f5729dc0f96e16e7b3f816245b158031658ed81fcadef8a5f4025b9b22c81d05be3bbc7c3)))))
(br 218
(pk 9 29 0x3b85c9e7b03cebddbe96adb216e31b6d6e5848f5f17e092cef3a1e0a07a5c0ffe50ef8fb448ac3297754390b678870cbab90caf4efc63892e4f6ff07899d93f8e70e63a24aa954f76f1bcd9c51e09133dd786c22978793cbebad7f396798ebde30af6d546dc3ac0619c3571d456c3a2585be11eea366f14b08255e07aff87ab90e7ccd22521ba91647f36d356221ce4597fa69d6fd86833660a6387bca25df67cde9bef38e58b8cedcc7c38e4f9152378975f6e30daa67586a130a585c7e2a7cb8c3f75bf1ed84db5289631ae4eec25dc73a043ca5ceb9a0ef32621f35bfd2d86834d8f15722b79198f342ee30161e8f7d37cc4b316190b57c83c77fda4a2ba0d0e1ca1cd456266193fb8d7e5f3110f34338720e7dfec330d341e7e41887728c3f45908aa0b6cd996418b88b32962d7dc8cb2c35a13d140b613fcd4bd6222ebb3c2e5f23d355e96de63)
(br 234
(br 94
(pk 7 26 0x1761f85731c3e642b34c78b3e9ea1d843f3f865c81f04f9fe591f9e1098c5a9917164f737a75877264876758db85c5b5fdefb40c2d879c4967ebf2fbc5b6988c7064183e419f8ced90427ffc0f31c3)
(br 214
(br 102
(pk 7 21 0xe32494d1b0786ebdf78730eb31fcdf1ec1e72559607639197c3fa13edee1442c397c9954df161d08ac2fb3514e0629f63899899496677ce95e8703b0e4f329a2aaf6065536194d1b2dae50064273330ec7528786e87afb3e9d37c3e07c0e0f61c6f2910e5b78bb70a4427f8f014d584f48b1877b37a743c6c358a652f9c607823da0cb75)
(pk 9 27 0x719ba745a98eb2edb2bc56bf84a2d55ec3df776b3c2b769945745a742ce392ca49e2d51401778376c6c453bdc4c9557c5f0a6745cdb07b1c65c8a365f04c1ed72e4544be8cb954ea330cb8918e51e14aaf600ee516a4b2c9f81901ad7bb2aa1df093e8fcf4aa322e0b2b2f3a4d0e62dfe3ffb81c328a5fc21e87fc2c44f3746eeec2cb9048b596c35e7be1a7f9ed7c6bfafb158e4d85913e2d6bc75894e988be7ac22fdca71db36ddda49151b678c995da824257851fcffc209c3598028b578c7afaa45a5b6c1de26da117c859fc26dc78072d805dd81f16351ff9703d8459edce8017cb10f89854ffaa44abf09362cbadcab68a06128543c07eec0b1ea3dbe31c549e32ee5ce53a897d9beeec625664622e0080eb50ac0e2779455da32edb725c6b32db53a77b142f8e6f8780b3a83edb4c5dd96cbad54edc0f162cc16d66f6bdbae57d2f8f76c10bed6a65448dc574e8acdf323d2687))
(br 190
(pk 9 29 0xbf1f8c9f2751b718a93c393bab3325d10eb2e82ed1300c041f9a390a750033e56abf2a053f03efe4ae6734c9070eab5e3269c9973cb8761865fe960b8d665f4a475764c3e1f538e0793f9737c16f1cc3b1c072dcd3b73e44d0f9dbbba7ca5df88a9a2d4c8a435c85b63dca5ef2e2107c64de7c8f4fcee9d45cd6e2d9f27103ae4df3b71d6fdd977068bc6c55877d9ba5dcf1081cdf7d8dd7f5fa490d1fd53b5fe3713085cc11cfd20f2e6f84d2cef17a4904a3f2e9eefc0cacd7287c65d866f8385b03b0e1e3d04df2523d81c7ecf974503c71e9bc0708729240332cf04a6f61c147a2ca0c5e0f621ddc8a9920778aabceee9db9f26f84f98832fa771bc7ea63c9a01f274baf534549b7f7c8f976e3d01d0f8380ff452165f4965265c63123107d0e00e965c84fbe454ec8a5ddbfd12df3b8970d1517bf917069fc83baed99e9a63)
(pk 8 20 0x15e4798c2e4f2ae121ddd87f7216ddc0114838ee07fe82e9e153203be418cb66d7afb038ac7b1593f633513c1e5fc3858c1b5a8f456c40b93d65e2407f386a4f57afc540e9a0189bba0261c0e9abf0adde0818c042c67236e1abe57e1a96a7cc48163323124632d97f04010779fbb1ecf978afde71dcb60144bb431a1038ff09de8adb0cb97c020f2161cbab9c322cc0587794072d827c68b2077fc72aabe009cb0e1e19417503a3e4b25a976ba8a83c724ac283c3))))
(br 210
(br 190
(pk 8 23 0x1bc2e1b73bfcba941bce059dcc99a3ddfaa8755a8c33354db76e2d425679dd871bd868aeec377e1b9a0b9dd990120b158696db19f7c829a42cf196da77e81f00a0e3dc8d9afddaa572e2f0d67d129a09f2cd128459b7b9008021f8447b92fdd554f443b0f5a72fc6655716f7f0fa2b8f6c77dea0cc926e1c0f9d4fcdf3bb0c8dbf40bb2718cbb756b0c6f83a9a967643f43a755ac31e967f43ab5efe0b08abfa0f6df41f2c8eadb3eb6ddd87d40c7d729602325877d97740b3a8b68356bbb6180b764502024f165b6d93e81280f52486364ef16d0f8cbec8c959e10712c3e63)
(pk 8 25 0x72fa7713cc866ab0d2c6f17756758b2bfaa83e4f0772eeec971796c4e52c491e1e078bbedc600e6abc5637e1c764aa5b0b6f92ae1d34fb1e0fb0cd8960eeec06ae27eb84f8f3182e1b7718d54e4d4010bdf9574171868db5c4fdb46dbd965c35af5ebf0d878db598cb90fa643e0f6da397b06a2d87cea9e16e7f0dc164a55f0e7dafe089faeee27b0e03d5cac07868d5dc5a958ee1d6da20bbeda25ae012616f0c90c1d1cbe46a894eafcdb43cadc3303c99db9f00e113daeff318644cef18d345d14324656a1707a240e31f761b4b831eda128f60cec915f487004630f9066dc3f21c1636d6cbbc6cabd65c832b0c812b94ebdf61bb41f07be81f16d0e77bfc4382fa90dabd37080f57ad))
(pk 9 29 0x2eb7767caa8dbb1cedb45a8742b095345bb8d545d9ebd6da011b0ac6a69748771bbb62489af6c306666bc0498c3f2d87c750580b18138514eaf772114f95a8ac7e6483a0e3df0bbc1deb54516c0e16dc97dfc81f3f012acfe898ad8604e1c70c675ea43bc2e8a720f90ec419755532cb41807ea5be3a8c6c7155031f2fa07d344dfa7f27e0b0749e450073d6a47b7c9b8405f185c8f164ea7cb8cd801b75f6924351e3f718aaff5461be44792ebd00df227c5b61d9ecbeca431e81c5904a89624d62b3e0c058b59a638b0c972268ef83dd49be319883f59a2b6d67b22b6381eef8c49776438ac9d63f9063207e3b0acb83e0b5c73825c2092315a3c4d062c992630ac1ffa0add0287165ac2d50eec9b6bbced7029d2fbea0a58fc630b70f9d90dbbbdfe8b3103f847bd484c8ddaf71f8ca58b24970b6d639920b3e898c914631fcecb1db6a0c7a2ba7c3fc3ad))))))
(br 90
(br 226
(br 152
(pk 8 30 0xd99ddbded54762a49794971503aaa95dd9f2bf8554a96372e7937a3c0eed554a42bf4692e2a97afd1ef35f3dd0766149d9c590c89ad0ee723504bef32602afd6c555f913e80ac551d2c617231ae524b8dfe9a278b02ddc85c2dc4d222f44bb547a313fd2ff4779abfc479ffa3c84e491af4f08c3e2aafd705234a3b9055fcd66444af8341cac558246d989ce4355e8f6b83456728f320b28c3eea5880e2ed1704e55a9d1e8b71337f899f68e066f3622dd5a7f3ea785faeaf06df94fbcc640b3255a7794e1034c921d5057e6778255486f918c58641ae49f1e41070a6b4268c3d03e1188338f03bfc3fe156fbef183)
(br 182
(pk 8 22 0xc4f44e2aa7d7a687a1efe49ade55f10f7e9e6fa01bf3e8515e6e0a264b908f46163e6c54d073cc025f0dc1e3183a5f629deae799dc98c20e5ffa9d379e6fb5a03eb814f62ed66b5fdb34ea25e6d70d0b93cb37bf555af17d18c170f4d32612f9843fb41a0f13dbdae012a1675fcc4e1a16eee2948a25f49e7d313bfac4f7501654272798c76a1f34335abf26d789e7b4d072f9fe5f0d6cdda938f)
(br 112
(pk 9 25 0x373b9168957805cefa3945d948998255cccccc0426d6396220cff77ef418838093cee2f3d0c5161b7b54393bc1f58523f0bcdc4e2a420f57b3ec57b87c0f8199b50715449ac1f5df72ed701ad072925afe61ae5dc62a13ed09d51f86e82f77ac51398fbe68195e61d88b30fd51fde20107990c9898c1957809b2ed231367ceebf01e6e2aed3b9cb3e21460781dec4c1a1c4ef56e3d013bc111905eefc5f7a27f18dd318096bc3f878c6eecdd7f2bf133baaee6390ed1c51cf304dd3a3d134efa4903cbc37ad1e73943bc27b4b31f8f2074203afc57fc27137a03ef78c4e3fe0b113fdc63fa3fc01837eed07c030d3e878f67980b0113bfc5292609ee45f99743c0f9efec0f8d03e6e0e179da1f77c643b4241f822dce6c51ecddfe7bfeecf9da4c0f3f0bbf5dc368f3413931b83e3fab5e632f7d540fb11368e632aa117)
(pk 9 28 0x4c2e76a2a8ffa0795579c0848555b89d1ce2ed358292b1ef5bccfb0f9474683910643c0b0cc7aad33946a0efe51dfe07f1b5c9ebf86a0fdf0cd50e4344c16af07df91601318728ffa5d41a7524bec1eff20f9839cba3d22be16ec43ebbd1f220f8c675231ac5c355a7e578c62a1bd47321e0c95ff02498ba2e9507c32e6f63df6a47eb85536fe79aa81d897c3fc3ca9bc632f98863ad5f81c7e00a3d5aee974be62bf038fca7e864a38ab2264a5e219fa05576f4de091383fdd9efef8c65f4f03c8f26d1cd6ba19824d7b0cdfc012aaa04a7a2cc4bea5721bd5414d68f3306004be5f953974f56dae915d52b8c91eea0df6319bcb9d87bacc46ed544a2e393caa9ba148c8fe26791f83a0087c16ad0ccd65f2e74f4485c6b64bd2e8630520c634a3f8ccc97ae4bd41ff203e8e31cd2a8d0875dbbe02cd478cfd07c62d6f11e904f6e20b7a3934abba0f8163d35a44c507ef94728e528c1a9a737e5fa8ebe03febba7c86bfca3fbee32f8981e0b0998d54c45ddc59))))
(br 202
(br 136
(pk 8 24 0x730866ae36f3bba010f3ba0709f494ddbdf718a43e0eeddce3f41e2c8baa7bf6a240787c331e0a2ef18e34e81db34787f6a2ced82ad9b3cf55214f308fd18b219028391ed83d74154a76edb1b973f74f97d921809124e1977379190a2c59678bd557e540920a6f211f83a3db8bc57f1cd755767dee263dbfd4a075ceed415dc1faae125ac7b8f13f6c291b35a30d67e6eedaf0d91dc98ab431ac548f0ee3309b3123f07c3d7e376d8b20aaa8b17)
(pk 9 28 0x6b79933f87ff5a77dfec452c0c9e7990ed9459738b876ec3992aedaa19fa0dc926e8a55e2a459f8ae3c3161c8c4d40cb218bede24755fcbe8ab08f362f123156fdb3dd0413c11b67f3cdd165cb90e92558df414de1f0871eef31fc56a562018dbc6a9fe5d8f249fa657f2ac120a79ee569991209edc7afec3bb59a19010a81f4130f85b37f20182b118964371f82db9758aa567c9fefbe9ed34dde31c7e62a01bf36c47ed8bdba47b1553daf8c2335e8f0beb8c3dfb082500812c51243a25164565d79ddd176373bbeaae0a4587c59191dc9b14bf624b58127f06655da13ccb8a07a98f0f3df0f70f2e721ffc2c505013dc2483b6439bc0a610ffd23dec0a70933730a5bb099c183a5e825d9118fa024705f26114ba05fe32e8f3e4dcdb7983feb33c621f7703c3f62d7557ad9e3bffc1d3b4b7004adb6773f87f3d7f505b60176e11975dbfc93dae35fd3e5576783e14e1c38c557553ff3d1661d73084b6c9906db55ca066483e5907))
(br 218
(pk 9 33 0x486d717d4361cdaae51edd5b3bddd1507c459bc2459cf76718c7f48b2f43d5e2a0fbba1cc5e1d5b30c4df818d0e58b629165377ced5f22d7bda8e4d6a383e2adecf17b7e610f82c14bba2da18c605c798455e73ab15873f817a381d3e93e3dcb8160d6f71c5b5cbebf1fd07b6611579d8745a2429af1d9e305dcaef87b705b4318cf3af9473f916a3a0f6cdb8e516bfb8d5f547648bc2c4bac391aa5718dc588d8afc0b2c8ea8f61d54bedb01ebe65c63312b3cfb687b7d771bc2b8f291d91d93231940ba83e074e20fd1c764520f91e12b6405bbb1637a8e3b9872b29243bbe7b72432f83e6b30f5e4f678698934c577847b1255038f7bbea0bd6c3966ae06f18ab5c0ba4bf5e6e04ef1b864a4125ef988343e364fe0b8a9643cc3eda5f03efcfa7eaa1927d7807c166cff62358797dc6bf15a6a244d6486dc3d5e0fe1d07842af129a172fb6dc22c9d5dd3e5dad1ced4d907d1eaaa3b6d418cb90f246e5ae19164164f153e5848741a242263c6bfdc6a58b22fec5672ec76c3f15b6dae9a5f7d19cfad)
(br 88
(pk 0 0 0x0)
(br 160
(pk 5 9 0x55413df52d707fd2abbc4f071306d570f98593932615517)
(br 210
(br 97
(pk 7 23 0x3f0baf43c35da4d0f984eeff67828d83e082e4c179d01d168437b64c97e55e8e0f8cbfcde6e03d741f8f1649a0fcd139d4ef8264b6d02c4d1e7cab6e344bb51b195f85f6c1a174cafdb20cb663c6ce78ed6da36e0a0b073bb3b22deae56a33ba8e13359081c0928e4fb417bf10bc8ef4eb142e2ddec9a1fc23aa8fb622c6965c89df3754327a6959341f28e6e63)
(pk 9 36 0xcb64d8d9275ac53d8b2a383989ad61c02bf799ecff0cc1faabb53d7e2372790d8cf99e736b4ade32b4c61244ca395ae4dc07fdde7cb8f6ff278cb9751cf6f840f58b5b845c092ee44864c5af3ba7c8f68232125e60f8070947e30079777657e1cafff139b02498c321a422e61c3cde4871e775b3572b4833775205976fb0fe77d871644fa39b3720fb5c1c3913e05e7865fec3b610df97f342189f05909b271679dc5e3276e3c8d41a24592976cef068b89cea0130f9d8ae5fe0f024e1cd80b61f9703f1e2e50fab676ed0d9ecb0e43a0c8372eec1cc3c64f00e7b011f85d9e321abf9dbb8c1ee5ddd47aad5c638b0a878727878f5b69aaa8f18cacad017ad096c9dd471ddec7e4799116ee5b8b220937b8071b935fc59e47e7b277fcc7f2fc6d370e3b20736e7bb3ec561de61f07a4cd679563628dd7e7b7bbceef879835a61f8c03c1ff0ee373b26ba3993cf5f088f5fafe262dceead0f2b23cc618b4741a3dcbcca3aa990b93d05c6ff5f81f6fdf))
(pk 8 24 0x838b779a3c27c632f83e36e1713551ecfc325f0c67d0747a797f9a7dfe41d1ad50c5c0d0f44804a95a8e0d824d434d27ae868125f2831789c2e319dbf512058ade67bee47ccdad30e72f7d34638b07b766a185cef07c818d761c1fbd03fdd8eeef7ccbf958160e59906a38abcc673c725dbfd47157be56d78e4c95fae1a8903d53fc347aa3af8ceb7647af5b14bb2cc0f606c91cbbd874183bb6e1)))))))
(br 74
(br 210
(br 97
(pk 8 25 0x756da490d5e9b6e7a790b376cf90918b396793d8388582c064376d666c8ea0b22a9f3f3cbb4e3344fc2078b82dd3566171b479c4f77e67c837e751b9e78f30e12a3915c89833b61f22df651e681eba3d4927ca09183ee31e469d47b1aed8a3b9719e508dd991ecff0f6b76b992918f0eb1607e1c035fcc3e102c649dbc8b6d22d249c57b476b81e9e7973cd747a12f5c8bfd1c1f6dabfdb3ec83e344f03e35f261c8afb216b9a83bb84d6c8021f6b82c03376fb0b93d1f5a51d16d72781663)
(br 187
(pk 8 22 0x721a87b8cc395df0f843c128d4f7077c841f2284dc868ee91af56df81f8f2b71472af61cdb4e5351f5a643f30eee395d1160caf46bf4798a35fed748d51c8cb66ed329d5867967c55dc935695715877da45aee3820161f049555433b245278c39516d713cd4c603f85f6ff67cee43864c69253522bf2309e12f235c780f4f3f2af198609387e4581e9a646327e141392ebed0bb5f22134c85d7e83efb66530f3e3bbc8b22bddce57e913458c1e4eb26ad3ad1c7707a3c0fd790e5d7681e05c581e2e0ba8ee472462b9c506654789bfc1f55d8a17488fea8edffe33098c09fc35df23350037e3bc7b0efb6868b36e8e11c1c26d8b9b644d79cb0f5730f2261aa3a98d147736477624a25da2c922a7c9aae13db32b15c63bb98c6b57b)
(br 70
(pk 7 21 0x90b55d873a994d578f61c5d40ffe46fb62865cbedc2c930b287db1d43e7ddf83c217b62e1763707d5e8f32db9130f85e6757d838f5c6e5db6abc1e01e2e8ed761c57d1de60fed4d8d87bf3cc3e41e0abc4c07fb61c65ae170788e1f20f222437b07e3c7b7983e7923137db0ea6632d70fc6af41e6aee1a98c08731b64e76dad)
(pk 9 30 0x2dc07c27b1ae0c912c8f491264398459370fe3c05d6b3e61319062e2cd1e0f8f4f27b35898dd5a1767e8e1edc419fc8896d99aed01c3e5ea780f070947a7987e9e0eeda4da380207059061a0f2ea6bb8afbd0d6292ef3d50f6e643fcf1667e76c00878b87b7612344aab9bd07c9704af3768f5e739b97130b8c81c5984cc1c05b60e922595501dde2c7e41e1b839dd9e078b8ca1c5eafee357908470752cf6eed4641fefe0b07c87350bfc227c8732b15540e6d4646e00d1db62662c83a7b0ddcceeec8bd4daf318125d8f02e2ff5e6305b08639ae36781ce6b461ddc1d6da00a33990e03bb704a13efb0786bfc015d6d8f459568c68fabad4ea458618b7779dda72fb0728e3512ed4fb5fc0eed52480e376ca39fdae0d059872fe0f2279dafb68b3272fea3beddaa451205878320e0f8f44c6ecf808ea672bbdf84cd630ebadf94580803da799cd333cce797679dc73b6039ec187b71c8081e9e03bb221e32f58926a078b957008b217438ad8d45bddae6db97944f9244e3f7d9bb02d9e175fd524459ed8dbabbac78410105d687ea398fdf))))
(br 202
(br 120
(pk 7 28 0xfc4783e3cfd6b2dd483e4f629097c9d26f30a9b2cb9b2f587ee6cf6b976798b9c442479b80ebaaf719904ccc126e7c415fb5c6c8a2a173da3db3df07ddc049b867d6732cdfc98e1f1ec4ddc45350ab9963540fbf76909e436db461b9c4a427cf1dc9e073f1f909996b8041f04e317fb)
(br 102
(pk 8 25 0x160707e2dae8f76a2fe05d29ba1e0bbb722c9c153fbd75e7130d5c0f14bf4f90702cfcabd876db8fffedb407b744d9e2a0971a68c2c70744ac3c58663c8f4f26916bc4715f4a6d7fc76da2a90ddaa0cf93b702c2b873889c8a25cdb840d1806bf47bcc6b540f5f06ec24d4277ac3a0c6e469255e7180c8bd6ead80761c177ce11b9c4f6309b0ff73f9a43229ef065ea34eabeaa3d89e68f178641c553405c5a2556d8e1b03df81f7f007324ef3235e8fc557e8faa03a1fb3df1881df601a9512abdac198795efca681661c6de60f579f9bd01c6b629aedc6b09581954a81e36fb2171abe8e21619f68f1e6b74795e9e3f8d80ee25f3f5d)
(pk 9 24 0x13e3b3ee8b4e8fc847ba3b0dd48f6296d9870d76fcd1ecf155eb45a494d14f9abcc97a5e8089f1b7e6aba10c95268b8dd84ff8fb6cb982bfe314d3279c4f90fd3de583307c0f8fdb6f5b5c6e8cca4be624ebb47efe7e8129b5726d6d05e070f6b97cc4975e021feda1ee69b3881f21174611d2c1e36a64541d63fba497be2b72921055193cc6bc5d825cc31ab86555f3ce5dcd3dc1f907df6dab258b6d61de642c33989fef8a41c4bf71b514839f263d79fec4e60221150bfd0520fc5a2554be9246ca1008aab6abefcada00fb9ef5e0fa3e13e91e7c30848ae3b6dc4265e68b179dafd86c6588122ecf08cacd2bc547c9b5d00652848666b5db6e6eed8629e279f987140b27cc0320fd9bad7225cf0c5f665748cc2541bf1af45e962e27aa188c848bbaf1645e9acf01258aa4d7642be5517a2d34c35e0b9b152f55e02fbbf1eedb708fc4cd6bf324f3290b38617ff2799b87fdb7ac963fbf8648d5871fde72d0b3e6dafe5183f32bf7f83ce6f723217f2f5afff6007ce68122660167d8723450783)))
(pk 9 25 0x2f96a131739311e95bf4177659e9aea6b4929d6b9ed8aaf079925d21137f8b23712fa959bcdf6620e002375a3f62b8d4fa1c577b8fcacd7b77f9ee355d8b3071fd5b327ac7e70c0f1f45df93f913e36eea17e8e3dea4ada5d51efe1edc27cf291abc7a13e0f1d91a097551ea18be32bf9eb2fe1f1e8dd05ae8c0dada7e13e36cfad4323f4b3f2ea44d9f439d49fc0f179cbf9038a07e918ebb68126bc5d03c4fad5fe395fadc73ddf6a197c022362ed6061a9ea2dd91d91ad134b6e1d9f76798c85d57523713619160ebbe45d1c079ab0c7bfdc70160e7fb10b68c664622efc9ee18a30c66a123f799e78e07c1c4c6ea3b6a3f8c4fe5f9326b708c38e1731c3cea90c7ec3008c6274d16ac20e00c5977cb20baf988db3d1f06618e4c8fc735e2dc3ad477f98fae5f3087832e56a5698c755698e1e2e617d79b3c6319492548357e7580e9e4180988638b45)))
(br 66
(br 202
(br 102
(pk 9 22 0x6c16cf66e8efb1a97f0928f91cbdf10da112e6f185e4e1921e460e0c9f61e7b0716c6d044c2ee3f6a8a1910e16f0ba8a4622ff90a8ef74b138f06d843dda85c4dc64baf15bf0c96738abedce6baff16e96307d84426c074f01eaebff7c6485e1e079501f8c56cf0b93f5c1961af0ceba0a3cf657b7806f313bb57dafc1faa1743d7c0acc8d71ef30493896ffecf8666f1bb961665bb0ec65526651be74c3090649c0fb255e3502cdda43076d4e661b09bccccab99364e66ec2dc3ecf15cca1957bcd1e666d8cb53767324b84fb7960a65379f8b31fabde6651bb9715d7296a6f2305229bb1af196d06a716d41f35bae95b7c26ece6186655e5d478adeb1ab6aff0705f71770e16e0b7aabdff0e26a8a965516d5d166455a98ad93fdcc73090b76f0d4e05cf08713796e82c21f258e6edcd916a1f228395b70e6ec4b5d39898b756deb90c99b1)
(br 84
(pk 8 21 0x26849e64b6f32cf26ed97c093765d212f8b812f617a6abc46f77e3dbc466a905349a0fbf769b68435af36d34a81e89055eb6dc69aed2117993cc4266a8743cc0508bc6a5d552784f01320eb6b6d8382e2f8d7cc9e27492af340d5f559ec47e3d7e256bc0708b53f35975da2cb0c6f0a84afcdbdf03c2b378c011371678890978991dbd516a0e0d6bd3465cfced8121ab790aa81f7e2e1f8350ff32d4f3c2f58d823de80fc282f5bed3cc2021907fe66ade6cfb407cf124f9ed9b3551762c9)
(pk 9 29 0x196103732c5042ea3b0c6386ae2243cc7b5cb878d5b3492cf82bfd868236cf4d156739c42e5e15a102ec4576c7be15f017fbf7614121aa7f37e0b501ab9098838ce72c80f85571c350c4eea5bb719700b975feaebd61c31aa5e2dc9f18838dacd56c2fc718f185fe236f1fb57e01db543e60398b848a467d878dc6c27c6a557982d9f47a8e3cf0dee0f0572e8f67c8c625b51e4f81f7e235f788a927e685f8776a51c043f610485db69aed55b5f97d9f03c998ab037db8f1ca3b0ccfe13df69340e843e2ae2b891ef57213640b5ee130d8459db29402c445fb35e7981204e10f67d9e048385b63a276c369d22d795e0f6b03cf6322e23359b2aacf038c84fbfe582e825521c2be1d0acbf2f1b7983e774a867b48f9af3816cf2f45c9bb617bb402af15f88890ff7c2b547f8b62caf59f1585cf6364f4b3f2afaa0a0f7f201184d661730935215cb09e09877a398567cd419ff8f0fcf60a8d8832c35e8235557be8479984242c8b707cc8566e4bbd2bf3e4609ccedb151dae42f107154fdd49edb63781c5e8979d8ea3aab5db6bf18d79081f9a2a31012ffdf0d874b5c24b18f8b845efec9)))
(br 94
(pk 8 25 0x11e1a9cf881cbe2fe791f129883a3cf1010b9c97dc6621519318559eda9e31261a38d71ce610582e2d65ba86c0596cf101310f644f8ac61aaf1dcccc784be17fe4610116ddd9db84f9b502d13d487ecfc70ee67c0e1896f332796b20c321519bcd870b8fc0b158863d34d8cb8756b0164856f31fb1d473c84f8b720e1619af0302465fe0f3abcce5b75f275b1c6df641240b3120cffb49a3662bd6783c4dda3f30992cb80b012bc1e9a34a878e1f)
(pk 9 29 0x99a81efe2f4107de8fd9f7b9c58a599bc0b0f58e14d17f64dca03988a8252b0c4cc783718f0828b3010c7fc9c49e176066b478fc471887c7217619c0e11fa68f5daf307f1c612da1d1ec4d7c0785dd5eb67c9e71618983e3d00b0d1c5fcac16e658723678b6010b20ecd1f84facdd483f0bacbb1d9e0b86b3d35dabe2fb1d1eed1516dff3ccd8f60131242505f1419d43411746ccba8f58600bbfbd6ea3d009c59e3f0d95b245997deb5eb0def9fe6c59b6ac0cc3ed1be130965d8bb22cc0e5f3251ea3b1c6cbf97c02ea3d1931618b561e39fbb185da0b6977f09bacb91b3e2d498f7d4c1ae536aa3a081632dc27c21c20f578282532a6bfcbb37a3c0ea3a09ace21d0b6017754713006432c8ee9583a76e67cd51eea56602551c999e9e6f5e18bf8b6b2e1744bba01751661bcb2f9d70675618f40ea385dd4f7613005ebc21f0c26a750e8f40eacc750f8826dff953e3a8343ed6597c745)))
(br 120
(pk 7 18 0x16e02c96adf1ce165144b09574f5f7611eadc16ed38a74ad195d18cdb515eb5971f42f2c5ba34b678c645fe4de9d569897d346c14642e7e4b09eca3096444d9648848d82bf73cfa6e1d3ccba598b25db974b1b8f4968c5b8eb549b1e717b)
(br 48
(pk 8 23 0xce68dc2c9f9ac2e15b1fcc1ecd824d7227d784861e8961c0eaf2b39117bb0ae3990fd7c9d647235797df4e40bed259eec72aaa0cd1904d534fa373f211ac072cb0f986a5b98f861588f1f030d5eb3083b0e8e52d7b47f994b16d09f8f1f93d478fc02f5aa8d505e6710bc952c848dda3d488b74f656616585548f8b61cc4c3a7b2229a8c9f599d67aad3188a5cb8e5aa9f3148b08f64479647a1985c6b8e70f23ab124de31fd38a8ec32d459e13ce2cc3221d)
(pk 9 24 0x4b0fc1c7bfa9efe5da0a03f989e6d54acfb342b27006bc5a87ff55e0b16a06879cbdfd91c5e5617a2517349bc6aacf2a6cb9ade63705551715b8d456e8d124f651ca454e9742ee44bceb0b91e56be1cc78fde61756afe2b43cc9579cf025f1eb1b0f579c9ddfd3cd7dac90dd49ee38f7326b70222bdcdc15330472846cb9ac7bef846b7fa31f4c825ec7d9a327d8f70214c74d0cdd490b675b3c02ff31c1ce4e27f8d6e7097fcc4f30c3d84f613e5f23e6abcfc3f11cd67aa81ce4329a896c6343f5f20be9bdc0bdf2fabf08de1f83aaa3de6e3ff960797f6289c23b59edb1a58b7552fb8d345d66230fcb6d0f61ca055e072b314163f3d49f62b0bacd843e709170d819125b8fce38f459a7c2b1ccd63918dc0f1779805fd0b8dcb59611cd7b0b73ec14b610ad081c39fa39c3eeb330d78746179b9158dc590bb10f4459656a7161309a8de27c625f62bed7aed3db3c8ea93d9004579bb12565f17c16324bdda8b7504f9331d475454b3e9647aad16a3dc235a7c57e14d2f8563de6cf0b8b205a2c3a63))))))))))
(br 118
(br 186
(br 156
(br 127
(pk 8 27 0xd3a102b43995758aed72610c26eec741bfcfb8b5a210e82634ca2a837f89ce4e2fadf1dc3e7b510ef8e1c6b427d08fc50fdc14c46f8021a2719b14013891f733a39b385bb10ce0131c0ce48162b61de548a759edf0458bee3e39b9c1a7ecfb1c6a5a3b1a5c959d12b7c3e37c5be9c0cdbe361b4398bb830ecf1b78c7c54765adf48b4ffea2de099bdf50e37e2a8bfc43e7c77b947762837b8a1b991f39ed1a91fbec6d224f0083a01b3da44ed7528a8c7dc7fbe91f260f8662a4f24927396fbeca62f07edf67ae7f709f5c0207c83486a21b8fbbb104f8ae634edf286341bcf5fcd2770738d6b9c806270cc571be65712b723f4af58a9ec5e871f499eee497ed8f)
(br 117
(pk 9 30 0xd8a48771c377aaa35b37d94d22011b2b2ace8374955ac26f2f28c53cf60b5e23008dab4c52d5524af422fa21a2ca7194150e2bb8c43918db1df49cb9dcb81a4d0e72e3513056b72a57394c875eb13febc53a3987116394bda760255cef2b5ba4900bc456c3ab4ca01af692051163aa89ddaa5cf0671a5d66d4ac729d16fa62cf76c7c6269d38a1b664f678d6c6010374f8bdf3633dbe9d25ca908bed224c926f41aa62744cda9cc399c06b2fd8f9ec311b2c1b6eb1c9727a45e508beca6bd0183787af3de0d2b9399e15c694e5347d8713b238cc8fb489ea92c295fda4b1beaa27dfd9e351f31f71ee36963c31cec6af8018d27be805ef2aaf94e924565d653e3975e1c2faee9986a6449c78e3af54ca3f951e0af489c8eb41aaf61d882bb1c22af13b753ad2fe5e2fb5fc53a49fac3af497489ef39a7987f28bac6bc9fead466c2ebb9def275529af5f5e532d2a1)
(br 102
(pk 9 27 0x23957c35fc9666b7d4928fa2d4715412b61fcd53afb72e11719e5877d7f946bd18ec2af671e3904bbc508e8c7b5c8f2709cf29e5471e5f7b82fa9f6d524d78e2f889f654bae8e47d7a2c27098d7237d5e72d761de5084cbe421ec9e3d0e4792e1be6c9d8e628748fd703b473784f542b6c70e072a899205a436383a0193c43af5e34e863a5325c7c27210df2721e5d1d486c52ad791f638d42229c796a6ec0b06ab930d6e35a4d684d4ec395b577bca6c436e65147cab2c0b37d8e90d04424e0a37d796814c74e513cbdd27d8ac38160a5363a4371ecc1b47471a06a123ded2d1f41438a38d1e5092e0daf08952b03b279e4033dbe9be57365738bdc61ae3d0e4e8f8a1a0c226f6397d17220b5898736e355459463e01a08a83aa551c876bb1ef4275541f3768e085b8f2a5c6fb37be8371ef641791ba1ae0c7e2c45a30a7bcec463face6ec46d60f9cc8769c8bad427bc1a8456286adf71de8b1de8c566f47d75bded3ff9a18d68d5ece73c8fb1e84f7a3d871a35bb2b391edd91f1f1ed0e3f9670da384781a2d5759d8721d75d68f68fd3e38bde1f3dfa76f8572333eff7b96672d38a18ac3a6fa3a40a51dbe8fab58eff47aa98b2c87cf)
(pk 7 27 0x1a4fae73c50c155f1e8f97cde0d00a94a73d9381a8ffad26a5b1bfd0714af0d0572e822a350894e6f548bcc38a1c88f7d7de95e13b7958fe2bc5bed5d84e8cd297119b56837c0ee9e3c1aef1aab47fd261dcca3c582ba3d9c8bc73929d08569bfac415b7a1c2a8f212d3dde2620b18a1d5))))
(br 160
(br 143
(pk 9 30 0xbe764725c0add11ce5d378455eed1dd0bdc8cef5114325c7c772337eb46a46c3b828b64b969095abc8cf79ba50cfaba7d08c7c0f960bacb3a7b4b3786633b660e520c50d2c97f39e7f73f3de0fddd1f7ba37fa8b994450c5a133d9fbcff677607bdddda7ab862cb2b130acbcf7542feab8fdbe5d08de8df1dcfc50c1f37a74f66c0fd995707e29cc287da4925e353543ff71cd1fe4924f9cf71bfb327884c57086d3b925d85b1fd0305b5689c49e59aaeed1bb5a46511923769b0b46f133696ab9dbbb48fe95bee190cc85877d37ca18ada67ce3b9be4fb9c36f119453b976cc4d1f36ee79c3c77f71be90ce653bec6b286ed72e56d2f53300c4c676473b1be3f9c2ca6aabaddf4e158df1fd2195bbe8ae331dc18ab8ae5627cf3cb3f05b2b299beaafe4644f8f975f2f248d0b42d9ba6f25cd4884dd472999bde3408066fbca0d367f917b28dac2bb7994b336c50502fd1394df2c6c6a26c1552687ee01ca5a1e15bdbbbcebe59c367e1a0f8062f39a5909668e91bdcbfda819f9c2377363794cdd5f109ddf60f57b2bb50d4d0cac97e75783ca6128bc15dd952bd4380d934b52bdc5ba0c5e0a0f57beddcf64395bb4657bae2eb9)
(br 101
(pk 9 29 0x36ef73a3e9d130d8786c1f8a6c864d4a60fb0ce40f2b8dfcf81eff790da317658ff0f1d8b82d0f0a0df9d3a770ee6cb52d86adf78267eaf2878700d4a43800d5eaa65b30739c5dc5299199c8ce2b83cf2460df19990c9f8cee5d9ca2d83314c2abd9f2b7133724b46c38bbfb9e7606b3474e6ad19519e4ac779615bbc94a152d86439d95b422aa3becc7e3774e69cd8b8363ac7e56e19f7197618ae794b69c1e3bb3e77fe0dffa328fa3a792b3c45c3b36cf82ee41f4b261ef3fa49431a69db329cf7a49368f85b87194ac9e528877fbec7e6b363b0b46b666e93c440f876efee7bbc9ee37c9d333dcae599ef2d5a72cdeb3656721ccaa6650cf7961580632990ee570cccab3966439d850fd24a9450c57681a58034ba99d5cf04cfc142ecf5f06c1f7f83ac2c9d6c86cec7159d85aa82fb94ca914d745f3d11c7c33b94b2ce64af5572e9252c653b4aeef389d1)
(br 169
(pk 7 21 0xba1ac394c451f3743b919ebce7321cac5e33ce95a1e7bc1eee3b874775d47c771a76a5ec2cfc2377cf8ee230f961ffd33fb4069323374da3e20c995907f5da15cb19f43fe1e979a9eccf8ac2b8d857cb8f4a9ad0af86f794e8835451f4b1783d942b850d47edb457ee08d5)
(br 163
(pk 7 25 0x7f066fbfc2e17f112b7d3293ce2fb72e598a19ba137707d58c218ecfe77acefaf79e4f794309b669d7ded0a1acd8a0892e2bae73bcdd2a55e0f8fdbe62b2e1ce5c37dcf7a1eb4e40ace3ff7737c50da18a9e5c11924ed8f9fee5fb57bc46f78afdd4a01ad21df66c77d719)
(pk 9 34 0xffaf27bb48767c8cf2425485dc601a951f05196b93a14e6c765d71b5b93cb353352bb41f3ca3a961d850cc927a314fb265702ae9e52c3b9582ffbb508d974250c96f7a3ec567dda798943fc384d0f9e0e6653f4b3d8064faf52b660a8f8cb5cd40adfe6def3d8cb5dde8832e15ca777cf0c958b544a91debc578a2569615f02657b85afb4f09bbc7623791ac5e962d8b9a82f738f4371f0d87dddda25a1cff267dc1a3e13539f9474e3be7d699e03addc2e7af7a3ece569cac7fe79970caa5be5d650c68ee2b71b5cef29d7af747d872341fd0f256c8ec2c9e2f6b7232a4ef4b7ba941f5cec38d0f2c3ae707c6d128fdb6d30fa725c37c615f763923f52b394dabddda354ef381f735a15990c851cde87f959ec7c2fcb86e9593c220fd44833b99474ac69ff7a1dc9634ad86b9ca6ed5e9d819224a491d62642c8700acee5cdd9beed2ba50b45d95bef5176a3a562867c8d4de8561d493a70332a4c9e83f2d79c0625d68a1a4379f5c2a46bce3f6da19d98b8560efde3f84cb4773d25c021a16c4dadcacc803375ee131bfead3de587bdb9e33c42cdf1a76ebd25ccab5b6a593e3e578f75d92e657a5e1df3db685dcd5)))))
(br 172
(br 120
(pk 9 27 0x3ea75ef359c8e5ed2caded0490fdf517ef8ca3e8d0f1581e7f56c6a112eccaa9f436654e7374352d544eba1dfc516aa6e8dd7303c6865752e3c32e237c743619cb6f392e274b2b7425f8698fef0db9a4379c1b5a6f088aef1191ecfd1e4baa76768d8f1bd4edfc33724e5e56b87e345f87a9974361fcce56aa8e91dfa6f38a308dbac75331239528f1b5fae73d8ecbf5d13aa9c496f3a15f0a6ed3f195eb974587a4ebf15bbb0efce36adfb023ef03d0f35e066fb7b633df1eed450cba71230a04cf6e5de0958c6af29b533629f6eabc79b1b8b5bbec9866aa078d0d5555b38befb4a609bb8248656aa869636da42df61a5f55822b43332286d4b3e41bf022ee8c272c797db38295715a64330d09bbcd6fb365d6116a49630784c6c7957534b6daaa5f053f8f8a4930ba4d8afb0d36f2ab51f7bcf61b7bc3465469630deda0f5fc9e7b4b359f8bf271d0268c96ca35ae9f9c8d685aec57ad1d15cf71e23e7ede19f3d5d6195bab4de1a7b3b3de141fd75e73d82b0c50c56f7976329f85737b7c8fd68726d5b923f60f2fe34cd782b6f474f29646adbed671faaafcbe3b0517)
(br 114
(pk 8 27 0x2ffe8d0dea6ad71a3e910f1941578454703a0d2bcd9f85ca3855141460551d448f1437c3c77af068551275c748ed50c82a8fbe397d616bd7883c973c9663f56aabedfe76193dee49c8d5af5a4682a2d3ae5074c7af1fce68eaaf69fe1afb11eba3aa236ed56a0b8df5551671420bbb5557c29877f42236e426537908b3ef5bdef7737e2100d7c27e52fd1885cc59389e5d385cfa7e21ed14e8bfd22d710f18de19b0b5fc1a3fa494b4e9ace610cabd633f34eca2b8df45da46426397e765e9ce8e1db794c10c777f14796d907ecbef30e536cd7b448ddc6fc5066535fd1f35b3e1ffbcdef59be4cbf5ebce351bbadaa3c76bcbf95eff3b4742e8fbe855d)
(br 90
(br 159
(pk 8 22 0x76a3b5eed64c42bb4783a1af794de547da193770287cff90c777b618a399def397f9470a8cf23dde5bc44bdad9d5a0da30ba90f4315bb5792249ec90fc490ecea7d5b7e51c7a651e75d0d36358766dbc089bed43643ef97f0f01bef237b8ceef1975df606a7c1ae4d6835b348a24df9ef1d9fe1a85c865fe3c079fd5a1a8fa74d6797b90b0c85b923bed3f23e19d19dab4ebb1d1744cde56bbdda9da8752183ccaf7768699)
(pk 9 29 0x1c85fbbdc86866270559f43007da8cbbb55c27f102bb4648ff7bb517d0952b384e4f298d37affdcbfad2fd184db30d6510afda1a43088c9bc5d6ebc44ead2347b5de502d873636d23c84341f7bc973cb4e5d6bb37fb9c9111e54c0eb28de6d5ae4d9868b91f9c1a379959c8e0bfdf62b3ce0a37504f7f3b911b889e4ece505cad8604c6e868e952829176ae3230897dbc67ce82c8ee32a522bd672b0d7f3d816ad1591836e7e5c27ff04dc827262f4736691088ed7b1679c4fdd9f522eec65c7f65d68b7d952e351cd8f21dc924868b32a0bdce2ce57764f6cc56fe7721bfb20a161ae3cc8ffda09bd8f2828c5617bf05c368d2e1e0858d11f169169db1a7547fa3fb0def9c478869fd3afa8b27b0c85b67daff2f8f2764b877930d92479fc497217f60d321e19c29097554fc19c6c227ef7cbe1fff87f16bf9b507d1d3cb0d7eb383c8c791e5b356c69b51dccbbb37a2d5a4d9f173d5c1e14325fdebca8f053525372194b87e4bd50d956b7b4726a485bfd9f3c829c4de19365f0d831f))
(br 98
(pk 7 20 0xb9c1d72499e9bddd80b91c9ce2628864bbecbdcd628ec383a1a1fdc930ef0f270cf5436be6b4641e33394393d35b5d229d46395dbdc775e0f6afa7006299239a703b1e14c067a1ef244be4af4a97d89e8f577d7f8af3f7d9b3787268f57478feb386b793e27492a675747b3aebc5b1dec9c0c4baf2bcff8cfbbf0fd7d745141465f19cd91fd670f847c973)
(br 165
(pk 8 23 0xd4fec331ddebabd17792aa724ec55d763c193b57bc6748f9952c1f28ef3e5079da9871fbf2ae1ae247d107fc38211f7961de5c338d68a2ef00636addd63666f051900c4ebdadbda947c45177ce8fe5f9a955fca59eb41e518276ae27a07fe4aeb983da32180303a33ae95f7ad6e63e1c265f39b143505ba3faaa115f7a4b90544ca2babcbea3b9700cde1a9241e6c5e937df28bf2754c3c38ef274619de25ec13992eaf7760f53)
(pk 9 26 0x4107be954ca3a0a13a2ed43d4490f5f91f75bca9243c878d87f3f1aff22dd9277c2a3a568feb6e1fd52ae13370483c6134ea3a65a247d5a27376568c115f2e57359c2b420db662664de1a3b3daa3ab38ef7915c2f934647b9a59da8515a49215100d7410c3f874b39a7a38d4abc7967a7c77e062edbb2595c7786fb57641af6a7f0abad02ef7d96739b2ea456351fd675a859c79bb8e8ef47f257433836bb1e5de28bae601ded4a6d739aedf8361d4883e9d724baa2518e9cd7f51cd68cf106b3f3397a6cf6bb7d86bd0276b1dc32b6e2ce77d27d49673aeb0e6ba9d2b07cb51d9d3ace6cb7803a8dde6b606b3dedd8628e6c03474debf59c6a2f4df6aba06eeb29debcab9dd02b3afc340b1a89fc4e813f86caca4879e82746fb510cf876cc271f2d567275a25159ffefd6d782b42c559d8621a23f94ccc3478793bcad9aa97e4328e006fb0d1394ebc33ffb971a9bb779473f8ac5d731e5bd1e174847aef61de37e215ec8610ffd69c516aa5f3b))))))
(br 137
(pk 7 42 0x1c85616959cb7c99e4ee9659a0c6723044fc9e76e655ce34552243878e7976b89c2b3503cbc2b51b5d22598bc873e43f1cc3ffbb5050830f1aff05c31739cb5c5e7cab696598a1bfc0234568efb2e976cf2fb8c8427557e3b)
(br 182
(br 177
(pk 5 14 0xb5da55d0e734ea3a82794b79c8f8513974763ba1)
(br 159
(pk 9 32 0x1b0449a4921cb355c028d91c15ee3337aea455af793c4e10c732f47c299bc660189d9ca5d9e55468877b06b0f2c2fd991e232ae299f93051a4f118de28ed3a06c869d09b5aab432789c145abd0b54c2dc72fe3c36220d8dab907875d11ec3aeb5e441a541b154ea44c388a38f89e5f9b4395587f7c2f1bd9bb84e35c98d0f1be37c2d08aaa5bfc69f85b67398e78aadd381b467f065c0dae2eeb77eab85a34e639844fe0696e39af1e514f23c7346797ba886b1455573630b90d5422c76cd3a7a23ad772fc047732567686f5bcead39b4e0159834772687421df0e2635b78d804a6352cc27836b85d9bc663469d771c3ba1ad1bca95674910eb438a6438ac7c1e64910d0f41342d60a6b93a44ded9a74f6795190c534789c14b41b1f11878be3a0d805c6f7d858ecd633192cd1f178aea2cf837dd8a7b07a3ce6794ea3ad715ed)
(pk 9 36 0x1b1f8df1b21c113436fa3af756c6f8dfa86b3d69f93935721c462d2dbb9cc43cb0b5b509e288716ecc691e379b0539fd06c69576834ee0e8f5dd92e2d94c5415e5488058e7314d0e646f89a0b5d248563ceef779ce22f164124672cd8e2383119fcca19e8e79df7fc3fe729f87e7d09cfdeb3594c4c676f4754763bdd9ca14fa540b0404cfcb4f28e8cfb4260eedf3f2d2d51d7bbd67379ddb728de8e8eef21e851beb300b81b38d0378cc67329c5ae5a56fd09c2bbb672837ce47978db7cf664ed1391e28df399e6747b0fc9c6fc195bbde1f8d475da2f06990cbe952fe091d07a4c66150e47bdd8a21fceeee5878138d1ee663347bb4f2fb2d0f089cd8ea3ab57ecf8fc8ecea5e9c0d68d1d3fcb5f46a75dc272d677b9043c0a0f25c4ef3ab5be0a7535f84f86936daff2ccd60a7e1fe9ddabe208d0fc2bbb16c9713a58d0cdf1f8d7d13a34ea88cf18df6395a7a84208b5eefb71b0e5b8f97e8f5fc22018bcbb529fb5cf6a2d3bb4844e4bd517c8f6f9d8eea2bf5d)))
(br 127
(pk 8 22 0x6f8d6293e3c6ac731d742d1ae4ed3f06aa4771156c07b7cef5a27d51ce198e846e8699ee55b6290aa9431de8bfdf62ebca0d0bcba23541b5d79586de046ace8dee40a19daeddabca3684f75e1dc3d578cc30fcd39bf145bab58655cfe61ab7fc5db945ded41eee3b83e292336f7b8de970a86889221b545d50208974fe48c19579d025c31bc3517da85ae5be550160f8d1ab1d1672c3ac67240f93ed39856ce95bf7b477b7c731e50c3fb0ce41f0b1f)
(br 163
(pk 6 25 0xf7478446756a0d570d1bf395dac58dfbd06a458ef1539ba9247f7999ee9d62fe1a357846f7e75729ba338df26c3276bd2486f69e273279e4be760a7ec539)
(pk 9 34 0xe508289d7522ed524bc4222aaafb4123e3e108de8f95f1eba6f8de76c30d4f9ad6297ca2a77710f19c5f4a4bc41f4922a8f5cebf9c435f66ea0cde538ed468e6393a09edda6c0d035e63e57b7c762128657aa57ac74b3dbb89ccf212d489caadf9f51e1bac6ff0d647568bd47d4cdf6924447c8b64d1e7947d7a3bb25f63b99c6fbeddeba924d885249db23ae704659ecfb5ca36bc6f9186ced46c7b23af54e0d31e3e4f3d95f7afaad10c788f36bd460a14353a758af5d3dc8468860d4d78286efeed48574b341976d98dfbf7b9ba5393e448f8d91bedfe21a39f67623e6cf691bf0d06a9d5a5e2e8bb7e3b8d2cdf4de0b8627abc36a8ae0ca4da739bedadcf29251ef7af1df683b91270db0d5ac75335ce54b66924de53aabeafe964f06cddaf51dcbb66ed7d29ca91bc6cf036ed6fe3ed0327a99b66c8ebf8bd224b9a915d3aaaed678ed7cfc1188995ee4baa9cc0e576afb1784361a8bca37eaebf93d8a62cb398f83ec7efb1fbf261a072b394d4bca964f15c5eabbc9edda0ad98ab8d04844e3b8b))))))))
(br 156
(br 106
(pk 7 22 0x1c91eddc152e3d47164774b751e576376fa86437686ee43f511e6b51c0c443b9ad2f59955b4e9dcd636797bceb47b39da43f763ca8b791e1dd09edef2ef0328d576bd5e35e2376c7cc48f0290919aceabd67bb9da6f2a7f82a3ff5e29d2d10bb4e28fbdcc5c967d055ea21155731fee4d5d77dd4839ce2f7aaa3ecf1474ba3cdf57a77b4c4dfa7)
(br 98
(pk 9 32 0xa05fa05e2a8306a382cd1b38a889c4d08b3c189e2aa9f7b40ee118a0d44f63389c6ce23b30b922b9c4219ad09ebda4ff70638bee427f23d1916ed751d48c6f48de8706da42769fb1ecfbc4833b1fd55c088e74e2756f827429a5ff495232a5c78283fb1769bef1f73eb78de138f63908854cffc00e3ceaf55790b7cc7ed693b0ec8b9a1a199190ebfaab3e94278ee3db34867347ca93c498691837dd5e4d13420dbd488870e13aa6cfc754b37b14c0a75e22dddd91455a74e211888f0ea11d6591e4cd8741512d25aec677d22e744d0b1554a63547c3d9546bd5788f5da2d8c186f98c7a74a6c722b024d6cb08ceb46557563815fe3b7d4eb0e842bdd85763c969ca49a1cd302cf61d5e8fb498ad45b91622d08ae4f016df302266086b547e3d841d0d3a8c9467d2ad3883bad4923c729bf27f82d13a18f9101509ef030b73f9447f731be16e46b3b4e35fe96c50db1516f06d3bf1e422da6f0f7a1ba9cc732dd9f417d438844d069abd67a3eaa231b4777)
(br 90
(pk 8 25 0x44848c238fb795a870b6a93cfa3b1ddbc684f970edbd85ee475a378b485520ec8719c862dc6f6222dafd4f52b59cf3ae054e349fd569c3b14f560cad57e062ae3b1a1fd50e9a4af1a274ff10ed4c3bed044ff0d6f2b5064eed5eb4e549a8b5547dda487a644044b4a6d24f47c4f92bdccf94cd6839ca341b7f25dea2fe33438d6c53a0fe3ed3544f83894d721d85eebfbeb48ee8cafbd47d9e57f6907ea3d92e273793da4c49212321d5ebd2a243f517aaaf459693b15b7ab3e2532a951f2794e2a2f492343b06621b0821bbb4e8957aab80e54f09f0321c771aad6229c6509daddc5a3b362cef510c3b8b5d642ed6cc3faa2eb27d70ed075b49a10d2e6bde9eb1f2ce870dd787e5a4eb0a793b9e1f8de6cca4f197a8bc5a3443a7f18f)
(pk 8 26 0x539cddc3626a15151d551f2ad7bb8ecf73fb9459f68d659117d621d3ad2647acb79df0e6876ec3f618318e2167da7053b8ee6af4e71293c1b559ed255270fe8f57a1cf555489a7b68e6920ca9d4144c5b9de3ead31cedaa69006367e1dd7b0e2d197d426bdfc272f4583ba3a3e69a44e1d34f184f9e3c8fddafa828f69d7f10cd168c828d34e286da7e6b6bbb4f6c54167c174a437d43837a5db1ff1086742776ab484f2f53b9db1068a589588b2826a51f718ab4a453aaade56a5cb7d4f71e6b67c6a535e8c2e6ecdc64f26bd46857fa924ad0daa23d5ba1c43e79ee439eac55524abd063e3ba539a82c51d8b41d5518d788789464e1c12bf2217733e43b4e8b2a2ff5ba443abe44f56f9767))))
(br 120
(br 106
(pk 7 25 0x1daa75c7041e6241486fb67b4b3e27575788fbbf21b03af4926fa683dc69d413298bd8d75b0efdad9ce367b3eaff3853aa86ab6be8f93d2567cc5c4dbed154bf15cca2f488a89dad9f27a4ae4833457bebcbe62f3bb50815db3d359c4291f6f25b98f60bf4bf17)
(br 98
(pk 7 23 0x1de43777576bbdf0e6ee1e2fe1eabe90c90d9c7e675c9388af357be7e0ad79b0fce6832156df8670ad7fac67d3a54059e67a435f099dc6fbc45e1487e877004cbc45e271b0f1fb8c75d2735fa089908ef5f34af63afcdf3aaef9dde2f3a43db028fe73233bb2766b92c8e462bb48fdc63525cbede675f898f9efb2ed557e2e3984fa4967b1)
(br 206
(pk 6 22 0x1e4cfe2ad8bf423faf629ecdbbbec452a21e3052fc05f4af1532172b58e90f6c56f8f760bface36223d893a46ce5f)
(br 90
(pk 7 31 0x13674d7dd92ed74861a62aacf6db8c4e4f32ed67dc097d7e3387eee7b2138de40131af410c45c7a147e4179a0aaf31f117e772fbf275312679cfb2b4343326450c96d215df3c8330a5f75606913be9)
(pk 9 28 0xf5803b60ca490f1f9c614f27102eda090865883369af0055e4c8f578c55e84de26d2832fce730f2e3314783e6a093c7e20cb6b0af6b48ce17c67629c4caed9a3f753d97ff42a6432bab9292b3ec556dc1d18d6df66ece26b0afeafa219d16e4c38dd6b62da62017a9addabe91feec2862845c0aebf8cf8f2d1e82fa320a0575074e217832a84efd04164315f9f690782a3df64471b15784efd55cece08fbaa3d3beaaafb38daae90cba2062523133772bdfcb6d5b1d63e3fb3c98ca082a3d8eaa07aea670d47c1f2cceb548d39d69ee316a5917fa4bf4ec7c47efe5937f95563897e36d91f6bbfd9cd35729c0f172fe444ccc7c447d9c96692659fd5eb09acf1e7123f6c9ae66dc10a726648eb43c98a11717fad771c61a90c1b19fa05b7e2421baacf57aae78e7b201753ce596062dc8d8e7e4adf59e827d8e0e9dde2568792eef994a6cf05fa47c889aea3a87abc2e2a5f00a44b3a12310e7c8ff5a0df8558185d1f399ddbd81)))))
(br 198
(pk 9 30 0xad1bb0ed7e5f31ad1ea92ee8c3a3aad3b7c0fe4bb7c5b7e5086edf91eaeaa18c949f91193a18625f1b3fb995a37cdb9f91b6d94dda915a1bbad3a931286cf6a1d1b6ad2d47aeea252cda73762d9cdf92e90257f245a02c7b03324557a6b1eb8c279e8d94ddd108b7972d54cd495eb922a7263ebc639e579759d6bdd233d8af97e1125e3e2ffb53b5cf1d97d1f5527e3a0d2ce0d69686ee899bca5317a25524e68fada93ead16ee4d78ab6c8ec7cbe6a1aebd17b4329bca7bbf06b78c9ceb4daf224a494886a47b1daa2ee794e5f6dc8648d1ccf7183b261b11af7d7b804018f05492cf61d0d9d2189a77ea1e9aa8e6f12c76f37e3bd5055ebc6be59f14af462febfb6138f934017d67f68d26c68353c3bbf8bfe98f8adaf17df95e6f90c0d47f4afd18f24bbdd1e71237d22499292415082a34857c579dd5268bb7c303e25fa29db55cc25fb508919edee713b5ed1a827341b7e8fbbe7be797ff4e35faf9a5db1f11fbbfea2151a38437ee64864865b6a8762f1d034df34f1d3c9bd3456bdda46cf79cbe5aea0ecbf4d088f3db670085c9e59d7dd40d5f992a3afe010b97d08af6a46db2cd1f7a94e5dc7)
(br 160
(pk 0 0 0x0)
(br 125
(pk 5 22 0x1ae4b8a8be69ac8544ca7169d543465b61eaf9db3dc68f857d4b323)
(br 161
(pk 5 15 0x20ddc1d72415ef75ab5047b70afabbaab94e59bb5)
(br 102
(pk 9 31 0x4e950895e340aa2172ed129c5efc92bc175dbf67822118dbf5f17c6d44357f62bb529c1e9d72668df233d23f141d1bbff15cbb08d1e7b77c3de4981e7c27e54e8b5eea279af431d177e3c465f4d1a6f7563ab417b7eb3bc4343cf6962d8fcea4b81f8e764bec53ed197fb6cf6990c46a7a3947e331c6e9a1c8684df51def8dbeb6c90d7d496906dfc76cf4d0f78fde0143d9d6f747b6fde895d023b2e9bf162ff490d6ba5a4b9ff5751cde464efd68dbe1c1d507e284bafae32f8bb4728e75ad147b38f55a753b22eae3af6a53b6df907626f40ae9ae3abf9da87af4be8b9101574bf118f63a548a9bf5ecf2ff48babf57cd23b5703efe02c754e51db0f40f5d5f1ae4428c7574df67c78dbbbe0fd758b81d1c0a8f7515e6bef1771c84fcb0e4dad17f8c1adf8a89d7f2367b49812fa4534dd94e757316e7f11b6d0d6761980ec4a6bf8b24658a6b93875b4355cf7a4323a7f1a1d8cb14d67b367bd3cd0dae22789adbf5e47c8b8cb36967d5)
(pk 7 19 0x1f4fc5c68045aaf7761e8b217bf8c14f2d703d196623f13efa92e8f34f783c9c01cf0fc85eb7e3d46af8bfb67bce3f567b16328f492bfa92bc9c1ab30befc170f2cf16542fcb5fd53d5c69e4b3b)))))))))
(pk 0 0 0x0))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3.result
