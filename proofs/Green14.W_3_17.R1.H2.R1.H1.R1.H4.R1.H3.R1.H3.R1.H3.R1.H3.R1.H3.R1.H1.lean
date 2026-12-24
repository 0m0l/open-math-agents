import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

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

private def cellTable : Nat := 0x1000c68006840040a002087c9f1800189f07be0015e7b9ed3e6f61f47ae000d67a9e98005d400336001af0000e8000240003e0000f001133c2f0400414efbbc789dd3c6ee40006cedbb4791d9800761d875cf2bad000d43aaea1e674cf3ba47a1d18005b40019ce7b9d000878005d9cc72ce6b94741c98002fc0030200178719c538ee240022e000da709c1386e04003260012500029800101bc6ecdeb746f9b980075400354dbb6c6e1b5800509b46ce000f3000588003c1b06bcd8b5c6c9ad37ed61c86ae00167000ed8000bc00054d3b4d000008008a1a468cd2b446a1a18007c1a067e001b66799d8004f19c66e000a866999352cc4002accbb2d0007680069c000f4c9b24651918003b99063e0014a6398d32ac64001c2001346298980052400086001cb0002730ac218660e001e860981800744003c4bfafd000242fabe1805ecc3af4621798004cc002b8bbaec5e17580032c0015a001cf0009c800719705bcb8add000412dab61725acb9ad50005e8007d4000720021d000102cab240004e001fe589618000f96057cb1abc5995d2ceae400364adab5000422b2ac16855cb4aac5d155316aa1aa54e00165000438006715053ca8a9d000b98002ec000d2001df00108292a4400418a3a8c52945296a2400360a1a845314129aa04002d20017e4f93d80060c001349da744f13927e9c400282000a24d9358001ac003ce0022500101262981324be0005e4b92d266964000e20010c4a92925694400392000764992524e9240034891a444d1218003ac002dc8fa3d0001a8001b91c46e000150000680006c00432002164591522e8a11844c8ca25000fc22288400052000d04390d21e8611a42e0006c429098002b90841c8ea0c4810526e8240010200190409018005f1003fe000c5000631fa7e0fe3ee00159000a61f27c4003ca001be3d8f5800110f43ce00093000e18007dc003e4779dd000198008b400008759d43b0e91da740f039e001ec398e51e2720f238e000f6388e11ee700fa37e001890005a1ba6e40030e000e8368d91b66c4001a60008d0003c80016c003f6001ee348d18007ac0008c6799c340cd1a6664003c065994350c91aa640d631c6b98c378c52066215230e001370005580024400376000542f8bd17e5e0c02ec60975000618006640009a000722d8b58001f8b42ce0008a2c8b116e580b82bc5c95d0008d80017400170559542b0a9800378a829e0011f0002c800580a428e001b4288a1800650a027c5293d000a913a4e0a626c56935000aa8002509825e00097000338000c09424c4a925000471224840013c4791c2588d8004fc0025c459142308980042c0003200214218858003308420e001fc2088180015c002303f8fc2007d8006887c1ee001701e87910e3c40016e001ad000730ea3a0761cc3b8e422071132384002460018f000dc80009400058358d50001180087c00424338cd001038003f06418c328c41a0618008806017e00011000050ba2e4004342d8b50000b8000485815c2c8ad001070aa2a05e14e0003a148518007485013c3489c1b04d8007104c12c368941b8498006140014c2388d000b108a2204810e000b300044082204003ba000600f83d8001d03c0ec1f875000640721c40014a001460d83580065c003ae0020100025062180320be0003d0002805a1602e0ae0009c0a8290661403409c1b84c108258004440039a0006408821046104001c6001bd000e003a0e01e06c0f835000bd8001f4001f00b82d0005002a0a01804c0c825000ad8003ec0033e000980380d01e0601002e0016b000608006280801c0480c028050220202400c3780430801

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x110000300000000000000000000000000000000, 0x42069421c44040000000000000000000000000000) ∧
    ClosedState 279 (0x10000010800300200000000000000000000000000000, 0x42169421c04000000000000000000000000000000) :=
⟨(br 102
(br 146
(br 113
(br 139
(br 161
(pk 9 33 0xdb0943eaa5a9fc6a6219150c7fe81267077ff8debdc3510987b3338cedb8c5936cdb0ea94119718977c1fa6202c21dfec79b24d161950907e43d6dbca655855c9a6150f9b7a6a585c6fb42ae6fc521af6d712d79ae4bfe307e0eebb415c83f53ff20dfff98779897f6f2931320a2cb56307bdb2676d2eb862f9af4c6b5c6f0e53122d850ae35bca4feca6ff8ec29bf7ffb441db61bdfb1fa143b5243df63b4d548a57d0bff262fb14ffca6c37210fb97fc3e2a4cea33252530dbd36e0c2d530fac42a0d02038d6ddd483f764ce45b8c256df5de229b92168cb91c9bec66de9b094cdbb795821f6c061a156f76a8b2aa972a36dbc504c919cbbd334dbbb0839f933a36c94a6b6a885b5337bd6b7978dbeb0fa1ad739363f485c6474bd1abda0cb2877d8c60d526a6d8e4c3e25f86494ddca8868b55eb8544a1aadd30ca897ae4a7f41a5daab3cd3d2670c4356f6f895bb4d86ff1023266baf9496a19eb0c955bcc951cd68f4071b5326233a4425029e86fd8654c4e9d2bf0636d7d7e532922fa688b851be6434d6ed16adcb2815bfae0f)
(br 155
(pk 8 28 0x3087b43fab3b64d143efcbf2b6d21890775ca25e8336ee21deec2faa20ddece43b4c48ebae1ca2c69ea35de2b917f3f4435d7ff889f16dafc67b3b0cf5cb8d5185eb3e5eef0be89455519f8c779ddff15bae2f4faa97f859db770ef6f0bc34a41e71b254435d8ca20f1587243e0c29bf5ab79135437f5ca28e87a5f8bc9c1a0d33c27a2b79d77e6ee07a6d9dbbd7629ab0c158d6ff4c2f533cf36c686ef3e814ee136f1fb23903de77dae77954fcf3c27bfbb17f3e5e7ad12ffaca6b7e5)
(br 159
(pk 8 27 0xbceb3ff12db36e8d0e7706b8cde18f8edebfc5c91e9dd7ff1dfa09c7f60d7fc8b1594f7947079b89c01bd3afe634c74ce19f725ecc57fafd0a5fc3a08ad465fe14eade1ad49381d1aeed676c72957ec990bec5977b0b7179364da1f08aa086dc670d437c62d4bcb9e6700e3ba338be7f1f1b867095671a6cb9c671520e1f8920de987ec3b9166b63a8d361f439876fae7c274eade79807377db38b759fd7f8bd7e2987e3f3220396aef09d4752fb1b522c5e1646bcf8d85f6f078a34ea7ab7c1a146d50e6ddef5f7c271b64e2da4cff0f43adaeba242575db6e4c81a7a87bfd0a0dedb6fd606eec3ba9102a564be7f1bd126dad1a75883edf1855bad4a413ffdc3)
(br 169
(pk 8 26 0xbb4ea1eeba937d862e9bff43c31937cc1e03cc803312ec6cb55e802b595c603d3b124e8be07991f2c49ff52298523d870ffa9d61dcc933a143b43a2d847a84b05475f4d859bb3720473c0f28dad48a74cbb301fafcc63f0103e89dfe2458a4f5867aa068cc7bd871b8d96a2150c653a5ee5b698df35a1a98fd4c3c9c03d7a64a8b07c7e325a254169af609625bef54fc6ef76a31919ec74e79137b90b3b243441f5a5726377630deef0fde8643eb8ff0f2d5160ef12bb2a5c5763616b2962d3f79ea2fb45de86587211dce4d45e797bc7eda436baeb54259264bed0fa38861b5b0201cb477f54d86a632a2d654187f1cb516a8963f37cade8093785d621af9486c544e0fdb)
(pk 8 31 0x1dfac3b9de4f76f57d8622f21b1fdf9ff432509f084f7b21ceb7650bd7fdbcbf2ff25e22f75cbe6483659b1eb845eca52ff89ca55ddc8a66fbe31d36efc283435f84df7b66fbd25abcf5262e77e7e35cdfbb19e2f67664333665efeb4ea3d51aff37763f375bca8276f2113e5233457ebfdb6bb156f8f9d63bd3e41d1e8bfacca8bc57fbb5d77da4286a35bf8c3fe53b94c4c9db1bd3a6456501a3d5fec7eb7a8ef417a759236ed13852a706e9a7dc375c557a0f1b947ff03c4ecb049d0cedbb50f0f8def55febd437fd7f12d3)))))
(br 151
(br 120
(pk 7 20 0x16350dbae0625e6307a8b17fa9f3530bffeb79c77e2f1b3a5034f447d62bb7706c9e458d4f8fb2f4f4c7540b77a7a634fc4e48277a1f35f6d907ae5ceb8d1594d3e9fe2fb3b1abbcc6a39471b5eade8e8ebdd866fc6a03a6c3eb7bed3d552faf614635ec1836a4b6beca57d6765922c6a1a2b29bd5d70dade322fe9a1afe645b7)
(br 180
(br 133
(pk 7 24 0x9d16dc82d2107cf632bb40adf925b514ac991fab7a7ebdc389d0fdcc18563dafd03a64ee59707fcf4da8dbe02eed128f5f46feb177f5d6b7b1f9076fa7ea369bcf1c91e8dde258fd7e333b2c59f50c46547045de9929d7f651808a4b3e24333dd8de0133fd46df4f)
(pk 9 29 0x5e837c53d3a5d6324b87d55deeb2acf98c0d5ba92d293ff455e482611c4ecc9e31b4c9871ff537b2abc47c77dee62648bdbc257fd8e245df8990de62718d41cee78a7d4d04c4ab3dc6565390b8e39d1286241c179d2f933894311b483a8dde7b55318aceeeb372929b0600437b2499c6bcf529f71a6dd6a306999922621c68c82d7e45be6da53ee34e99364dec87f10fef8778a5646af6e34d82c66a3df4faf5042c809712be94e47223a3bc9fe83df1a2f058b8a7adf5d348beb8c6aabd19e1bfe8957e1daed6f41bcf7091b5c69f3bbbd05d603b394dc487c67ec170be2536f489436b97d3b87dbe2246bfe330e59c87653548acdfebfa84dd51926ac6be83495ea170d3513f1a6ba91125d36fbd622468a4bbd2017aa0cb535b1e08a4f99d3de81551bcc9b7c025b5556fb3b4f58f0fd70bbe8a46afc8b43c3c52fa2579ef50099d8238db1d9638b0114c3a7a458dfb57004525c9ddf1599dfd149296a13788c82c5e9f5d98d7ba60b234c932570d5d18b2c7830bc383ff65510182c045f9d156330990ff45251e98bdf864bd9d6f907eb1c59477e5a95d8e2e8327f84c16ddcbd459f5545d04ddc161319978a50fd74f))
(br 186
(pk 8 32 0x1a6b95ae41c2397d95deaa2ecef2933658ac262f3263f4f12867047b00af5f4d7d61f4495d4607ef5030d8f51f44a05d7957b19972f575a94d8e3b9a30bca5ac53960ed95c665631ed0f5bc1f8deda49ebbfa4edfe29f11486adb4b1e983ba92b0da631c5035bc48e0fc7b1bd76a3a047775948ade2da4ca6557bcef4eb4cd6ae4394965debd0fa254704b81d89402d337751bea977a6d6f44b8fec09f1bfe00d8ce3d8deb7a757f8ad3f35bc4b9590fa8da7be10789408ae0f64ab9ffb84b9fe4759dac1c6ad48af031b453e22f6f8772b6e17ae5c6eb07ab5c48e52a8eb798cbb691bcc9a050f5198e894c6083f3693d8048376520f73ba625ca75fd93a83955ef9d656aa0fb79f)
(pk 8 26 0x1294dea0c704871799e35afd62508e1340a6d72fab6b705e5df4dc6f1a1bd4d033b84e99e3830f60fae4ca79f7c5d72ec256ef51ab29a90cc4a4f1bd214d8056b9bb87c82413ff77467a99a422470ed6b87d025c32a6fb94fa27a9dbc6527805ea3da09bb94a42fd1ab5bffea30d00627eca3107947c4a5353179e82f575c34df4c075b8ebffc100bcf0ba985dc635032783fa64d92ade13572ec52590142b390d77b1f8ab3722c1675de9bba25ea135fe2b0fb4d6f29ef80df7d483f5fe1f15a750b760d4f2d46f2d113765e320b71ffd6f0022f5fe2475ae6ee8917c7c560ddbd0a37fb43af77dc69b9f2b9d7d7209709d5))))
(br 123
(pk 5 21 0x1ebd2e27aaa7484a69fb4dea6e4ff769553c165ea32b98dde8683)
(br 135
(br 155
(pk 8 30 0xc8dbecc2d623deb35d39e5ef3c4e29c4e5ea6475a6832ba1f9e4ea506293d8dece44f4b959e613dbdff2fd4a00698a1afd3a8720e52ed9764a179f8b96be31e7dfce79a702718f3bf4671ae8e15adeffcd85679aed4c5f89dac18384f72ffa8de7aecf312e4714b6e8945726ddfa141faed55b1fada9f85c8d473cd46f3c6f4d896d7186753618a048b438eee312ad77fd6f51139ae69fd987af2877191c1772537d87229e13cf46718f4cf3f99c2e6a2f07a79f030cc3b8590f7e9cf5ec6a7162f07f4c1fe0e35c2fc26d8e4a71e9e79ff0f50305e4e543408cfa93a0dc4b72d)
(br 105
(pk 3 3 0x1857c52b27f)
(br 119
(pk 5 14 0x10f05a3d29224a606199e6679937b1ae420fc097b52e5009b9755)
(pk 9 36 0x2fa08fa1e9b1dc5e1df08a56ee2fdae2249d66aaf6335165698a2bda7e9b23a5ebd3f96463a7985a3e0fd39e6b5ae2d5b535a7445c189583dfa424ce448c4893b913316121c8911ca5d67f1094dbfe6de15ecf3294f60cacaf6529feda5fae6de611ce517e3bb1cb535bc7694dade5643aecdb592d4a53f8d57b71b08057f94c18b6a6b07d3b12c2528ccfecbdb1e6f98acfe6b61bf10ec935a0f6d02775f10f04772e4879d638d59eccb6d6472e7086744ff9fd7b474564e992243915f19bc0786f07e2f615d856ebe3511a93fcbe9bbf485070a292749d5f8729b895ef28de65bb2fe1c6ad6be98171237aec36e67318cc6a05ac968e99d51c460fde90f0f53d399e062fa9226622e31282ff8debb3394b5ef610e53956b8fb4c6f7fd3f156bd44a3a652f2e54a0163f28a74be532116bf938be36cee59e329aa5c41112b29d4f58fda6f98b6a6b8763f1f32568dac063b97f0307cddc8c1fbd216f63cc46ff95025ee6c332f17e42c72d4bb7df6ebf52deb903c4e51c252df17a98a607d7c367fab465ae7fcb27f20efb192941239a9de3ebfbe53974d7585f0f0ef4996d1b4d8b6a815da6ca4eed35bc4ebf2e2ffabc57b29b7))))
(br 155
(pk 9 27 0x512e32e35bd3aaa6b77964a223ae5065353b4d0e270656b23ae4b3f62a3fffbd46b919d6d53823af4668a928f8c53d714c3cfe75e7459270d4393b4a295178b8d7a6a879d743d16b459ef0479d86516ee1bf8c38f11af78ee1b551af0610fae8745a786429db3189d963230938b44d1b8d3aeb9981b33078d0a5fdde07afdd7bd827a88622703d5457721a6a815aebd0cf8ce2c65365e289b69e9b758def3d39e5a536169f5d0f7789d6bbc4c6863b89e6670b19287a74870ebd88eef55409034ecb03d9d9ad5deab5c16b979e05c292902a328d03b66d929ec0d250f94a78d19d2e2f321e7e02cf7c623ddb3cc1f8db1ab92514de30587d3ffb36cde133facd90a56418b8d1b8db4a076d0a08e4afb4d94a9f8dea3ff17bef3fa8d360b2bb0a1eddc6ee6488e528ad3a9b4fd7a64e1393d302771d1f5615af7e21edab228782cefdb4fd92f3eecc2616beb34d4c35058ae353d6f02cb9871b576274091ede9c9b1fa8e20c6bbd076e5e2814840bc9206f67497e6bde28c2e932f5a703273c56c677c31ad6435ad70b51cc70f2da96d5ac1d526f48d6ddd0c309352c98e86d48576b332dabf863d334d4d3cb8db35dfada8b97e5)
(br 170
(pk 6 26 0x29a74776ebf6fbad7dc6ca379b1bc48be66a21b37dfc17da09f2ad17f0b6d722f00717bae6b4e321abd)
(br 159
(pk 8 28 0x2ac65dae6eebb370a5b62eb68c87bf8d0b46b8b2ed0cdbcb676838fdd77d91d47a3fe16473ff762d17273bc5f24cb9d0061e347f078b3c6bd159a8b28207a783513c23ad00a1549d72b4eade1aa3a2706c1aec75eec038bdef78a5c59dfc67783c7cdf36ce2d4c383e164343c0f5705b0cae71634561f649aecd713c772f2744a8742ade7798dda0b17becb55e8ab0bc1fbd76bbe24bde9a77080cbd41271b889bb17efa3a0fbf827df75a943b94777845eac81a023eb5d121018ac5e7f4f00e5aa7a6b4198ea25da77e5ab97e7f77aec345b5b94ea0b2d678bc2386ed94727a9e8e97f465ce106ab89cb84f6f4ae3283039e9ed2907d8cbd7a4d73a6bf82cdf5940946bb23a4e0f0596e32f563b8dd6aa316d5975808b3471af048eaf42ac9e6120b44c35f)
(pk 9 37 0x2fd3ca68623d95dd720e3ae1c16722b41ade5f83da6df0eea675f785c9f7660329fd85c9ceb1a4fd7e2fb611d7d4411db92ed35bc4e5341a0862fb080d0315fbc562f92a243545be27dd8bfb66fb4db61b0f0d8473510215cf4a78b83fb5ccea386afada9c5a0611dde32475c6db00f5f6d8d58c89cff050f43a2436a23e2f86bac8e86c2389c350eb1dada8301c3169bed03dacb4137729902344f7fcb81e00eae4e2ac23af8368b706b8b17fbd48319b17fc42e5493feb40df6c065aa886a79789e293d20d35526eb1ae8798eaf6f11917bed80d3d04203516e27b8b40c3611dde7f330580bef409e640a7b1ddb94db0685c7cbfb9516e37df6114a1b1d44865d95d76142b7face2c5f8af6d3ab7b098e0635f79b7f62911cbf325313bb5e2b42e408dc6b12ebb8d44678d38b05aec5f4ebd))))))))
(br 185
(br 117
(br 153
(pk 6 24 0x2e5deb7bfe2e5b6471dcb9532e53d9c9a64abfc2fc6552f63b7d84badcffcfd6b9166c6e6a613782f5)
(br 135
(pk 7 25 0x308ac5ca6668c8d79f9665382410ca9dd22a92cca5f212dbd114ccd5f3cdd7def8dde236ba35d02bdb35444a5f94e1c2f91ce2de7acb3b7a5f37d92d84cda32945ca45372f01579564dcbb0a7ec76fa2e98a6bf0b978c8e53318440979f94a50e83d30db54333f2c9b996efd0595f3731ee94605032efb4519f5)
(br 101
(pk 4 8 0x1eddc9e1113a1dd73717)
(br 143
(pk 8 27 0x17cb88b0bc3ada378eedb03c96bdac88194d0394a547e966d6377ba652fbc8cc4bcf0b94db8a6ca52b94fdc6fb796fc134ca65fc263f4383d29376f85f8ccd466ee28fca66ddb55b56f00e523a3b92de79ac5f6e40dd3181edf7935194ca8507ab335d186c774097610b999b9966de7aebed3f79f521d7abadf1ad6b9bae97eb1759d92d7ef98a7bde7a1f2bc8b2ca64666edf7591864a65f5d6ff5c51966782be230dd51bbeae8368935199790351b22c8eb78adbe8230efacea9e653793e9909ca66a65893edaef5518f)
(pk 9 34 0xdf448d156ef15b094a14f78be593ba3de91d60f1e953913225629db1e7c6278a06f0a144efb0d77b8cef893220f3af307a301e44f1dbc1a03f0917239b98c6b8becc528ab786d91cdd3c2fa913a081e2f75bd277f1cfea84ea6f5650b79c9915be3d85d653372c598ca5ff03c022d97b3aa314a9a1dd77940badc6a2ffa7ece464a341b723ee8dedfde22427caebadfde77f193cdc02bb7b1c991d195291e9fbfe37c8df9e42b511ec394386af50a3794dd6e3216fc0f7db080f8fef655ce472e9bb4c819ba1c67b8f6c652c228d173df848396d27298f22f5cffacbac6bd510eb2c25337167c8ab2ffa5e94a0c775519fa726598d8f06dae9cf71bc50eeb8b744d6156be5ee6c2782eb5d1ae1125ea3d91c3943a072948dbf4d6b7bc4bfde101a0a6c1edb532a58bc08f95366b258ee5fafbac5ebab23edcb8d7f94c966b7596c5e9bc2191f09c9aa96464d65fc4a1dd72e86aaafecdeabfcfbc67d4b5bdd6532ff78d717a0a3a1961fe8d8893b9a93cdcb811d77e532b8bbf5c4531eb794c238360f046e8183d991e5ff4b323206bf5ed84e91dcb3f4812870db23bc8cadf15e223abd258cf3d265deb7f5c4f3533)))))
(br 118
(br 204
(pk 9 33 0x437a58e9f87de5ba89a6909e7be6f97895668f46f6db3b6eeb519d6df12ad75196d215da220805b8ab5e8cf512596d46595787d671228bbdbbc84e4018cf4de384a2fef87c35eb19bcf691e923bdcffa8dde24751f5301a26e4351ae8f455e8dec70e4b6891ed47c468eba3842e73512a32d87dbe3497c64480f512e57b7a5478dbfb60b2a61851598ce2a870d77545e941156ee30bc2c48e71d1a3cf55f3ffd67afb87c8fed05689bcef66dec15955d0fbdcbee3025da661bcb6a2837a5d6f11e8aa2df2a648a2262b0ed87de79e60fa28f1ba1f6da3d79e0fdc8cfd332255f36472b1bb9bc89267eb03f1232bac8e4a12b6ce0e5612e471c9d61581e4cfb6ef05b23acc963344377256dffca33f7b833d34489614db7bf1fd071ffc570fc43e2a74a2b7cdfc21583cfa90c28df6e2ae305f9eb79b66f7b85839be17ac71edaccbd5)
(br 216
(pk 7 22 0x144dedb13c69bb94a4fe1ae5026e5ca7ea49a8f6d36533d8727d283f5fe02eed07891de797d0de54fea33678defa53a99b75e83e310aaf01c66cf1b5425064ce0fc9e6efa819e63794ecd6f0ba89f6e46e9e36d3ebc5ca89738d3d7f8f66dbcd16a71bcac2bff)
(br 180
(pk 8 28 0x17ade3d92bdd559167fdd59c8de1bc72c354663abfe323776e2f61af3aca84f2a361293c670e1bd9e339a2249f0d54660b4ce1bbabd7468968acc1aaa9b40b8c67a8dff6725caa99243842ba6194ceb7ef8a371ae54466b328ccf5bd9cbaaa947bef75d6105a04641e37712955d527e253aa045e4dc3294363369b771b357212e15d2b069babfc8de9c4792913363787d72a25787ea8678dd6128d0cf158e4aaa35d47b8c8b0cf65382e1c250d59a6dc1dff0f8a8df02f7fa5cbfe1a059ee678cfd4097c07d65d615f1872f7672b97db3de283aa0dacd0d07343db72e00619ea282e347a3502f3c4aa7f5)
(pk 8 34 0x12bcb7414dae4874fea87d8ce03f8d7454a5f330c2854bbac6f0d7b83699d95cfee35586ddaba2f6e2799639d27992b8dd612d12e2eb6fad237f227dbd3d2594c550dedd6f3cecf27ba81e167aff5970ea9e99410d37556815563a0d6f6f950cff255179f70edafb3caf6eaa0f50625f9ffc01e6f1bfcc1bbe00d0e818a8cb0bdd6f5540acecf42e681b442ecd0792cc7eb1d5bacd0e256ffa97b4e1d66486a2dc96530062e29fcc0f0969c85f7ffb0acd0ff45d15534492d7faab2911f8da1f1bdd353f7cd4efab9557b86badea43254ced3))))
(br 116
(br 174
(pk 9 33 0x2f43b29def7e7633c0282f77a464a645475a6b5de7c798d742263fbc56baf492ca784077eb72aac8e4c34b9f42c825b4df851ae431e00e031163b14996991e56633eb7c5633745c8dc21af9e148d7d41676dc5200d156f5326d72595e8acbe69bf8e6f9f549981b9bda3348a666e25598d4794e885df53f6f88ed576899f69cdf7d29aab1e1c7a49b2b866e5b438d769bddf6821f5d51298cc5fc4bbea553c5f70c53067c4280bb5724b6388583df41083d59f8a47c6bbed0e3314d15d01f843b69bd48966976f4a2df78ad2aef79460cba02452accd026ccef27fc343887df3f180c6d7466b359002b341d4c86ef5ee38d224a645df0facda6f59f1020fc3e536147a94e8cd440fd0b15743b69bd4adee0fbc58512b5d0eb96fbb46bbec3b517ab4cc8cd0147916f572fb1ae33d3f512181cd31f43834cfed7843cd399fbc3e4596c691d1599a90973bc91de9076b376abd442c5b5ea585e08a45f089e8dcec1b66b190fcf1f5f7a683747797f7192ed385c654ef73fff56d530ba2cf917d4292ea2df2986b3b40c38978e0d4bf8e5)
(br 186
(pk 7 25 0x1b4cfcc8d8da5b66b8fcacd8536d34fa09df9477cfad725b0a7ee3417b9bd3995a641c1fb8de7a0bdd85dbf67a9bbcb0b4ca724d39d32beb34dcb882a595153c8529aa7d90bb4c309936d35384cddf671f919a0bd55f747909b2575f62e6536cd4135957091629d37ac799287556fb8df6a7f1)
(pk 9 37 0x18e0d323d569e84c66bdabc8b0d9defb25f4265d25198aceade4e8943eb363d56e1caf4258537cc9ff8f3a8258347872856f9495957b4638d411515adf9455dfe37b847bff56bc8ab796c67a7ea2b9fa2933149523c4c96ed654f0d721d563bdd0a75519f3e62195869287bd329c230aeb8d957a4b4e2883fda4fa7b64a7cb8df6e257d5165278722e530e1b93eff8b9b99835b485718730e77a14aacf08a1985599935e9276f1b7c1958ea424333d05d7fba6d9ea74f82dde79a0d4852bfd4595c6ea83455b5d34f378a307167ba8ba3d746416ef71b7c99d9159a7a87330c8aa7c966e2f032cf29673f353023f6e294bb3c64eee8600d8ceaac5d6ec2322431f543929a6d4e42a0d74018c86b19d55a9df07e0d375d2992cab05eee3799f3377d4327aaa0d162797267276de7507807f67a9be6c944ae2e303dbfd655194f4ebcaf15d29ba6a7fec27bfe190d79b8d46c287fb1d8ca5d1e52df43450b8992dd6ed51797b93b8471951a1939466aada686df15d9e6e8b3fe07cf836144e953e70afb517697384ebf2d329376f8ac99cc9e5169d0e25f5)))
(br 94
(pk 0 0 0x0)
(br 82
(pk 9 30 0xb32ce298d427e6b68e277ad20f4559d59888229fe08c18222382ae2ba48a6d4b3d339d4aa5ef58baec481d08ebd1935b5d68a9cf5cfa453b30e7a79316d660359e6960f023aac9486612a8ebf40d729b7bbec7713f4d8e531304d7d5edf7a957ac1bc20dac85d1d0ac514c774794b1faf4358eb323a5ff20baa9bb7d15d6260994d8437c94e6a7c7486f173499ca6814c5bd591645fbc8f7e475ea7d1353adedf19024faa745e7986eaa8eb55adabd1b2cf4ff3e7ee28e8a36df590b9b86bd5032cbeca64ff6faaa9dee8166adaaad6f22cda8fffd71bec33451a37f5204b93b6f29bdd0706e3211fa9f76a9dea2e55aab5b57a2d72e6e6471a110a3f11e894745590cd8abd1b47ada8198b7bc494993055fccb27526717164f61b1ddfcf3acb6263794ea63afd82e3a992aaa5f29f092c1d169e0f2f65)
(br 120
(br 161
(pk 7 23 0x1140dff35f8eb0af741ca5c241fbfdd66dfd9d6330d7d86bd9f5e1078f45184a044caaf4dc86f82be2587b20fd86f590de22be0daac56b7a67011f4873d0abe827cecd033d33d23c1274dc75c94a8e1bb682a654c8a36117ba08576cc9812df75bd5af4d66e1a35c8b9dfcc1b52a723d7c755940978668b)
(pk 9 36 0x35d45d9d428a7adf60df57d29d7836cf0cc782c26111d29cf759f3531701a2ae2ba99301dea53175903d810dd7566771b0a3d09a14662a2b0e5ee32b78b8debf7ace94d679d48e88af8474d65b556290adffb22a98c76cce7ccc8d48f4a8baf9f3baa3dec71062b1ae8f751b2aabc37e68b2357db3723c552bd90abe9fa08d1ae51e3c90858448bde2ffa429ab8618c9210cc28fb1c87ee3323c4d3e2be286b1e33d6ffa7dba166bdee52b23ade32fa0b2debe3341614fa99be2262d5b90f60debea5be5642a7efb3594fe60477fca9ca2fa9f098ccd6c70fbe68f2e4e458fb1eb92dbdd849fe2aaf4f97c66ba0b5e8d7359d58e1d3f31d5697a94d753163a6c1c751f3a39a93af67cce90e96d048e936a7df4d1d3e2cbe6b8a810d549f30d0e781aff33557a7d55d658395a393e09068126d49de9a40ee9f36b1d235522efcc4413a9badb62e13150ab9d025d35542c855523a35c094ea6c160d214abe3644568f2938c726b37437528eb6a2cdbaacaaa729a2de8eb02362923ac98475d36881264c2ae1ac9788a3ef6c68dabd4b07372e309216da1764cf9b7e091eba221735de4df53358f9c790b9a6b33445e5ea2e4e156b2be0678122d03b3))
(br 121
(pk 9 30 0xfaaa4f0223664d6b7a8ad7579f616537689caf522d70bc22782cb826bd08fee023a1e3b8dafbdb4f6135af8192a8796c3abfa15529ebd23a2776abd84cc199ad9987d42e1b06ef56bbdc777d8d75b56635c706c213038a0d426b91dfe8c97c16475ff5bdbee3517ab0b1ccdeb76f93bc3589719071aebd7793b6cddc8bf609f5891c1bc25a5350d4499da2fd1ae123de819c134f4da08d7610d2faaba11299f6f296bb2af58f9263bc6bac64262f1d88b157e9aa0b1d84a61abacb0f0344eb7afdd65355ef1a7de36c7e651ae3889354f1b6362622a7876a35aef529b4ccd7936e35bfbc6f02547428c89c6d43d7aa363f8bd4a682d31793cb93a4fa209a6da6f529bed959d8685ff41d1aebd5d22a7a1e0151f70ef82618a8917d57ab4ca6162286d3df548ef17599ea954cb0b4dea536030d5f081c1d517a8b4ca50fed04849e2adabbc8b598446abfdda35556f20e1b05852348b06771a7eb7bbce2ebcb7d190f137b9f4a4354cc37e45f514916a9921e7d04f6c9c1632f529e9e6c3)
(pk 8 28 0x5d54093a456ed5383d128c89c536ed327fadaad79b12beda6531d5b1fb3b1b4646f215eaf6f3cbf0c2af9ba9f55512e31779f723a55718a8ca9da715ea37eb219b625195ec7560b5c96de455f653a3b4dda2db6e2bd4f3d6b275bd5e26ed34087753df145b8392e51852fbca04565ef8da6ed6fbd5d6474b222147864afb38cd5f319854bb4ca6ed4575a782aaa6ef52c8d8369e11d75ee6f9d59d6772dae913d4e4a68afbc7))))))))
(br 95
(br 203
(br 173
(pk 9 28 0xe3b9db2917cbe591e8d7b9b70d926dad11d517d3f6e821f29ee9eaa342bb591cbeb5c5632bf5bd441b9f7bd78dc2f3fe4db17dba096d144aa77aa8aea1436330fbdd6f57f5c233f91eaf09dd51997e9fbd57c1a96f70d67c352e578f90b741e4785cc6b5da98a2aea8ad74303e5d6f43a0bb506b6b24fedb31ad7434512abfdc53e5962b2fb7f2acea86dbe3203ebc1d672f74388d80c03b75d2fd488f6aad3c61872334176b287de5ebf60bf3b3e4ed7e9996f132a3c3141ad725abc630cfa6a371991fece3aa6e47ed85d58d06b2c9c8f139bcfd3623ea8bdbc554da1d92ba330edebf6b5ca5a62e6e2b258e42764af6354fd6f47beca7db0d78abd366f7221c78bf53960f10a67c83b5cb8cf296128f9b7314da7fd7fa7d17564ff0d3f9eb5e23ddb438c92d3754a30a7afb8be1ca0ae43ea25a25fb36fc9dadb4d97de5f64b7dca36eaef8be5b3e57a3c8c9897eb)
(br 77
(br 120
(pk 8 21 0x3eaac783357bb7e634ebc90d4b9bbec47f5c357b29c1b553eaf35173745944f56dfcd0aaab7afdf6548f11abef4375a8cf4fbadb66bba0d49db60e92d7ee3153afea6e2e7dba75d3fdd6b7ce88faf5a527faf6e675bd7efb4f502cb13bb4febd35ba95ccb7a9d7550fbec6675bc966332134f8ff5e0e837b46a2a7cee9b809578a01d0271062ea354eda4475ad545d7aa13153e5732feaea848aafd60e2b75aac28121e747ae024cf09dd6abbeaac3af33aa9b94e555b7f6c3581c6b6d64a9)
(br 155
(pk 9 35 0x11d3a64baf6681551170c87f6b31a854ea1c7769a28a223f888ab6e9ffaf28f928cf9a6dd7222e6d546e4a5796c321fda9a22d671e4336ca50e0fa8fae2b5c83fa6ff9f7715346f7592ccf065445d726eac94db5a496757cc0975b4e4a2dc8ea17ae12ffd36ab694ff8cf17c8e1571895d6f52d42ab4d34dd7a1858777cd66813a57536f2755a55ed06458d4339b67ad11ab259ba3d550a51251be9c551dee2a237a747cfc520aadf5539b8b85f4ceab94dbca1efc6f6f2cd1e590e50d7a8a333aaf683438d5724eca451975d4e8f48a9633d3f22d13406dc1a5554b4a5c5253c5bd97b41c08ee79456b22ad2d2a9d6a06fa76d8d7d89438dfade5be7e7a9dcf5f31f96131ad3d4da8bca7ea77a87c8ce3095265a504769ad2a25a55204995d2eb83b14caa4d15360da32a451aefee8dbb6b6b949a9d69469b0f919c4a37bed7ef2869fc7971eb5bc8faa5380735456e0b57)
(pk 9 32 0x320311dc5afe9d3cde8de85cb3ecb758d566bd9751a6d1e27ee364a1f6c5ea957b465bfb72dab6ee94f445c895446aba6f3ef21375bec4eaa961aedad2aff22d02e6713acd468a4b0254996c3e1da7446fe45eb11df2bd5d657a8d16f2e54db0ff5c47ed87d0e243664675b3d66cbfe7e2b3ffe56f4f93feb066adf9e688ffa67975058abae13af0d556183ffb665f51a33d2c1d5b55bcb9bf0f82d0c810b2b728b61ae67408cf64747a831aaeaf63e9e83ed65c08ea7db428de33fae799b1946a6e8c36f297eb7d834b65efae831ab4c1b91d36eb5bcdba31668a9312b7df6ba8a54157ddcd549be687437a8ee830add454f947756336e2426e37b40efb62a34cb8b54559fa9e3ca713570695e2d37a08ec90723ba91a0d42a8d7e2e5aa60e4ebae3d68c986d501d75ad8ab4a3508b85830b9509db8a67ceb86f2130a46a28bad29ba0eea1cfb3292cb9737ea3150faa97fd646551740badd49d0cf024fd6893fc17b6c8e9faf6a317a232d332e2b3d545b9b6a285dfeb97446ebdbc52833cc3bae5a9ad44ddf68fcbcd)))
(br 221
(br 41
(pk 9 27 0x7b8fe455aeb87dee6e35a676d520ed9da26a303b4e76ab81d2a860df29f2ae58b4a8a4753ee35ef2c6e6467a9c4e8f1aa935557bac3e9b0d43fa037dd069c35957f41d29f6e9335adab246f5fa7e9b412d93fdee9f51beee0eab97c277ac780efa96df34797d3e4ff41cb09eea191fd625f68ae5196090099ebacdc6a23995ac1d58388b2d01397746dabf902c722fceecbe2359f3570761c29bda3c6a63afe024af0cca6b07596deeeb077338da6305a18d580d748c75eb553291c7a05e25a1ca14bddd058da113186ea446d65d3523df6193d512bc391e877f10e1a49caba0ced6b15c9b4a653593fc838f2da6a475e241860b23cab074b56913e237cc8bca75518d45b749febd8cc5bda5b61cdd546416c064741da4c5a13c7a0bcb4d0c23cd552937f20d5c6a5fe49b83acbb32d2bac9febd8d5e5750e0eb2d0fae60327f83aa4c4cb852049ac9395764a7e8f3fb7d66aa41af2ef693fc8aeb01c8e95ca4eabe377de5a181d4ea88bb2fae0f)
(br 29
(br 120
(pk 7 26 0x2420b20e33c8e84d0a9fb7d749fe9b4f835fc1b5ea7197d03b546bcb15cc6a3b248bb68bf7a2ea2326b4afb0d03b5e45bd4d6a380e81b0195d4ebafa6e81b31146aab7d5ea70bfd75f5c9fa88bc3)
(pk 9 32 0x47fd35e5a88de726bfc8fb315ade270cc2afd3f2e17d30f8aa5c67ac7f171a2d2eb0d8a00e2dc78cd47484ba937582c3ef70d3fe5319f4d68b0e456e36eae485d1fe23ef2ee8fb0ebc1d16d043574de9c0ee5dfc1d1328b29fc56b7afc265b3d6bd465efd4fcbd6497b5e64fb96658612defebda27ff74cfb3e0d2a6e55f1325769c8f3241d4787cb664af54e726428df7b5b51fccc770129fe909b61d3a7df28bfc9293f9b2c160ed99e28e9e254dd0cb833d67b8acb85efc4aaf76b4c2e4ea72aad85e7cf575fd29c7723a3952b406de87fe9ada6bdbdcbe33374fcd3cb0ada6852e0daf1b744aa9cbdaa36e8f58de4ebc9e6da496a71bd55d63d9d3c6177d7957a2a8c30f68b312096f7c2f6f0fa5e883a8ac0612e59ebf35c54e5eeffffae31d1500e4b5b540a74683a3e65fae17cb4f51411044bd51d72e1a6f2f807870b8476f895a65ed15db8c1f24edfb3b45d96d61304731d5eca4b90e85cdecb43a2895befb4306f69dc2e555f6e0dba65792fcbe0faf7920e9acb81d257684a1f075eebf8a6def977efacc95576b7c4ab5dd74da937d87deed30b57))
(br 65
(pk 8 43 0x14785788eeb44eb95ae6b12b4c3502b6a630ba9cab4a47506868afb5143a08cc65e41df71555659e5b91ebe077ae15c0647acd0dd75eba8271aa2eb6d91569d5d7554fd80d96b797215a587dd732e88ee5ead32c32e65b72cd14c9d7371c9def9fa197d5722712a8df6b4a8741a1a2fb9bbc8cf68c994a3d96df3fa9cf7a217eba191fda0f23df5da5f130963580c6663af72f775fa8d960791e3b833d9371ade37824cb468191e6a519529f01a04be15eb97430bcf9ee1d0d65c544adf2f77437dddf663a1f0753fd6452fa42dc2629c6a15f69b163347baeb797bb84cb6a5fcaa890fb9bf6905a6270b57)
(pk 9 32 0xc67aa5a2a152e1319868f527098ad6f7fd46bf15af7923d57b41a2e0d1723aa49966dc6613538b07278a2b079960788b96af2dce5d68311bc50e35abceedf22c31985c35a6f57953a7e831e4789bf82f961a6aca715ca5e8b84d54bd2a832f6d297d042fd703b4e5eaf67f37745698b69d695e4beaf15ca539b8cbac5c2e4e6039f5bd540b41c32308ed54fabc54868b07fb8232ade4bdaf2cd68b97b94c06e900952bd0e85585f28ef74ba2647bb618871eea18efe1ccabe555b519a1d751e175396599d48b1971aabdce3bfc715bc6f43eb91e52c97ccea5fa39d62fac1c69b8dfaecb1d4b8ea2add7e30bd151c6b74a183f3417ba8f75c07b33af02520339192fe6598e7a7a5a46d1c4157076957b059c76f22c38a9177a7496a18b64b5cadefb12b6d4ec9794d8368e52f41d3b96604a0d02aa8a748ee6e1563ba2875ac0eaf5944469970d5ae6e2a6b718da38844e97fd7b659f81d0ef7a6acbd454fd9545d4b9699ad6b895f68a6eaac0633cc754e0ebc91e672c2664bae475d69b514307fd))))
(br 65
(br 120
(pk 6 16 0xf9a3c5c077e67499b157caaeb1723512cc572e060c55269e82c0964bb4666b01cc9ab9f3459db0ccbfa19172caf63575a9d0c8ffa8a2bd7)
(br 233
(pk 8 35 0x7d3eb29ea772edf259b997b41d43a890611c7de93fcea1551654fa9cdc6af127fe5996be2d2763fae0f898ff150c64a7e7f758cdda3555f4dc1d28e599453b65c8ff27d0f8ca7fd732e1c2edf5f21580c8c8f868a17b784f34db166fd4e989bbed285263ea1c8b77d6d57394d67af68a75b141a51c092ce5789fcea98394e4a0bdf9ad721c92c344adb64bd5bfd65393ad28cb7b3efb43847064ff969835b91eeb130ba2f5cfb41d51527ebe0bc7c3f7027bd9729db6a43b984ae48f2a0270183f456b8572c2787059ac812cad7359a84d499f347afa285fbda7c6a5965a04168a5ee9ca70ffd340649cf9233ad707d44a921edca031db59e989bbaff53b4d067b71a74561da143905f5c8aca1d09ede0bafb757)
(br 257
(pk 9 44 0x59bdf29b77e4589cc6591f775ee54ff5a52cdfcbb7d49ad1a91d3ddad064672d54638c6a5eaad7095bfda17820dfb0376c4aa4df6a2df75a0a8d065aad75532090ede68d4176c50be984590a1c8ac4e8b8fda67bfdad2837ac1b46a2dd585c7d6a0c4a3541f523fc996185e1cfbbaaf886aaa5aad779192c96af6418a87d71e46bb4cc45ebaf807c356a0ec9319ea2d35a54183af283ef4e0bedafd1e5f12adeaa5411df74296af17d8ab5991a2af48a648ceb5c55546a865f9f2a86a8acd0cbedce3790a4eeb34786b973482644aa77db7f2cf70d12ade9d233b24d66719e9f80ea230931d19a8c40cb6f6a35c8ad7e3593395512f65b966ddbcba183afb2750d46257dafdebd66d86d52f6b5df6a4cbe35272afddc4e992ff9dda6851397d0e3335812355fe5c7c204beda1dc6256fbec0969a1417bdfba8d6f43d0187bc7dec1d20e5bad14c75f6ebe033dc50197ed14f942cf732fccf85d80c776eae1fc16571a9b971953a8bb4be260fb28cf1dde53f06abb2cd66e2a370aedbae9d2d4ba9c8ab56f3293996184c119b4eda7e7ddfd56f20c9c7d961cbac4a8617a309ad77dbcc7fd)
(br 269
(pk 9 29 0x11e4ef50dcab31c9cfd695f64750d0e83452cd695068a865019074fdf6253fb4fc7dc7f0fbc54e3354a7eb83a2a0ff967e09f6abda552b658b5b8cb7f5f27d9597e42a15a26b2d4cb1e0eb2ccacba723d1d3c6f65a0f9dca21f8a6547c30bdbcdc646fe7e81a52fb94ff9a91d599b84f14ffe485efcdbf21ace9a6238737566d8ffb8e4c357b1dcdd472d455148383a0b4ff0b46b4e3c1aed27fa0fac5359235377075a62ec062b51a3d0a275f9ba7efe4586370fd532af8dede7aa1a28acdbeb219bda6b7af7d7cd23c8afab6a35e56bbed3e47e98cc3eeb93e3794837dc3f04f50e97c54bfeb76aa91e8290a9c16a32cbb5f77438d53e5efc8b26679eb9c6bfaa5f96fd11d5f5b5658be356b34cb7a672a5c2a155f1ab7570b5f46ac0641da71e7f432b83a5f13)
(pk 7 33 0xb837dd214c4a68f6a3b62b5bd7e3e792653b9f35247544bad16929949caaea4586353360d0e43a29185fc50423f23dc68d7ae193f83a5925afd7c273dc6d385e7c8ffb21ca5546a5f3ab71072a1397b82769b63bdec1633d6ba7e2bee7599a2895f616a979339ca34dd5c176ddc895f68f1913e58b511b2403a978af514b59cbae8f7be994e5c9713)))))
(br 233
(pk 9 30 0x53e58b4bf53f43b1d2c83a33d1e3535d3a931baf8cc69fc3e03f345a8f5396d3f5bf29e7dc266dd79b654cb368637eb3de7c16ebd9a34bbf4c93616f2c6bebad921f4fa1d50c74cad7f454fadd4e0ba229318eab8ee343bdd2ef93df2ade87da59809649ad02b6a3394cabf5265f2751dcae3fb1d0981e29cb3293fd49c38b4cb1fda292b874798f8640cae83432898e8d54f1e5987597d72e65a9c66df098cf5787cb3d32b97d1e7f43657b89c5a8acd31d7b97ad6518f43099ee1d15facbe51af1697db8afa89b41e5a9ea8dde577b4293cab4195b454e8f13aa9b9657b31d485e574a72f619d949fe2b965f1acc74dcb253dd0fa935147ab8b4a759affbdf71bb35fc65dbeb2bcdd6b97da03450e9d79f81d7b9489d0e6e832f9acf55779ed17ca404c52cb255ecd2f71ea4c1d5e87cbdeb83c68a5925a4eaf980e5ec1acce931d2b801f2dea0caeb26b2f51ebe35af7c8390b23dfcbd0e8cd59872522a1ab4bf4997a261dc1fbf5997f9398ea6cdda6132ff88073582d4983aed3fc383e857cc55d669bd4aebdbae0d0e5bd708ba4cbe5907619f375c9fe6b51075d6bd94b24ae0f2e939)
(pk 8 21 0x3ffb79635750dd62a1357a8834ff04758ded32c75ea8d45399ee836bc534e0f36d04af1e65998db1a4e9f00ea20dff8cc61245a3c16bf53a6c67bad49a1aafd0696b2ccb3394fa19cb3df394337d30758f35ab8406479ddc64ff6514874f7a4cfa7dbb0c439ed508d1efe1aaea93130477556ccba520f149e55d4857b39315192f79686aab46dd103d6f7cd6687eb97))))))
(br 221
(br 155
(br 173
(pk 8 21 0xbb4ccb1cadee12b943374dbc8d44c47be34d9f7b61f1b75465e43e9bb797290a8c9cdb7ba14644ed30fafd68bfe3da4a64db8c9bf286b794cac1ab9a78f289fd7ea4ba1ac7906d6f26eea70d58c6b0b2df9241c329c3a22fccc77e7cfc43d9739548cc8cb9f5b7c191aab20cda98b693d49cb9b8846c6eb09d494444b99e8a46c236e359ddb6870e478f988ce965adbc60eadf14a45647ce993047449d0c1fea36886c8f2eaf552cf3233cdba74fc7ac7d183f5ae5119519594615a67bcd92c3e6dcc4a7d7)
(br 179
(pk 7 22 0x64861f09b6d0f8cb71eb7966572736fc48fbf2e43a872e9b578331ea70d23b9d9eacf563efb376774451ceca86b5b5cecdd6b8eeb94fc4fe44d8ae2f44469fffc4a0ea903f44eba8afecc54b3198f0ee2633ef4a21af29b07628fe2de5c7d9cb6cf5e3377452e69d2107ed743153d5c634f59b3d7c921252174dd6fb38d9ca9e5)
(br 170
(pk 9 33 0xe32eb88f618c796d73b6534fd91cebd10f8839b7d702e8a7e9b792dae4ddffe22c5f2ccb252be7c1f4b539b9968f6b039ba4e1bad75aea928a1a62c8e534fd962afb57bfe271de0441ca57a1571ad1a81ce34ea1bc89c966e6b6760ea046afe1ff8c4ca21392c25a33a13d83945165246119684b46fc3efce5c38af794dd15e88d1e7f1bf5c1d26ee23cbaf7a8f3fb2d21259928d394d0e28d39d294557bfe275120e22c872dab588d141dcb3f97f1e727725cf594c3da1495f6118a5a7966790e2529bedc6161189d750a9fa1c7712a2b6c7c7de5f929e6c9d0473a9893b6c693e27879417198f67686cb2cd0c678035196c39e8507466cb5d07f2391d539b92d4517ae5b49ca41e419443e19e3374fcddc4681ebafc771385b329d4da9d3f5f89e144ec1bae2aaf479293aebe983e4b532b)
(pk 9 34 0x36f4d92875ae9b00db61f3182c1fdca8c39ece52115b01bc4777fc96252d09eabec65e4b341cb36e17a213894b39d1ae32e42ddb69a7e354e0d5733b6e98a8991d3f375553b6efc78eda1cdc35a65cdb20e18ce94eaae37587d446427612ed2bf2b1ff330af310b942b971f154d957edc6bfb78dc325b8f132749f87d4432349431277ac5d724e87e870961554fff1f5c5bd2cb32769a98dcb327718aabccb43fb07e47c5290347d5d7eeb0782bed8fb3b37703c555ebaaac3b4c4564b6474fdd69b4ea8cffb6c94a63c4bdbc2bbf7d8a31f5c9391f960ff90a93635b99714b9274f30fb6f4d14397fc2f96408d7194cdbb7837c83f364dc312c944bfb75e50470d5bbade13e551abc23f15d4e9d77e4eafe297f4e86434e94fae656d8cf51b697d89d7e52eb431bbb73fedbeb94e53e3075f8eeba870e29c6e032dac2ab8db5c977d89c2c856486cea45a1903d75783c9b13a27b))))
(br 143
(pk 9 33 0x791bbad7b92e0b12c8df6f2b789d47290f05362a5f89e8c3e8a3cc3e8afb06f6f5acc641fba0d515bc4e7f6e69d784f546e5181d7c79b289d4c4596c30475e264ea88cbfebfc168515768ad6f5fa8c4e5375c782b1ecddc66d34389d44b5f2ed8b53f1a0d865328e7d755e1f373245c8cfbf20ddf6cf690ae53682bfc96876d2b8a1545f61f2988facaf47b2dfe13e659fb62a829d193cc564b20e0d6e52a22fc330939c65c1e4e85cadc61bcabc62a2b191737db0be9accd3852bd4cba52aa378c9b90708a161fae758c81b74b9b7555e521341bc9b906be8711bec8f6494837fe0f0bbec9c0d1bf8faed332a0dd652a7ee32ed9077da14653abaaf450f837ae4557baf666e0f63ef7376506c67ff446eeea719583547acdb2d86455f26c321f5ca9315e364720e6dd1025da2b51c785c2fc616452bab19398f531ad161c659d1bbeda8af66e9b7dae916851bf5e5946a21f273fe868515a06274d87d1f7f85a5d729b794119439b8cd5e8ab31587cff7e29899b671c57689d46bf259b8ad45965997290663d022b4563f5c260ff5)
(br 119
(pk 9 32 0x20806b3dbe8515adec935f8f86f37153f07c9c9b5b27f4f54abeeca355d514f94c5ffee6f8ce7ffee34f319e2b4e9bb82dd6cb5bd7fe49f23eac33ac4e459fa31e61a37bad7545eeca53fb1ef4436cec6783f156bd8f69b2f9ff4b5f8deb789755bea32df681be5b6eba3df6bf37769980cfd6f7515fee3298b88ddf59ade5b2a28ed9e65bd302af28f8bfca5b768accdd707fc8a89ddb51ff9b76f428ddc96a60f8d07c9c1f5f07ea94e3cc6b70f3bf35a1cdee86f7fd614aa82d0fb6b371a8a1456535fa8da64393836e887339d0a9aa18baed6eac2722a1f356e28c0e0d6e3b855af71eba6b5f2ff0ebb755c6b329a8b4d0285eb9bc1f2f6798f2e6daa1884933edaff2fe0993c1dd732adaa0a936ca49fec708e6b05bae87330b6a41fdb81852874e8070a0fb6c3b5ed3a6b64baea30bf6959252a3075daeb92ee5747771c186881dfe2f9bd4cb3d46b91bd66bfd6f4ea9c3b42e726d2854f545d70e4310d41b24bf6b29f59bfb9729d36ed1321465c536cea545c74dd52559f14c12a82c091b540cd65a5e2d022dba84c6215c93e73a759e6fb6d2854fc56aaa378b5f8cfed3e61a82cb3e65514d6babe7cd160f)
(br 179
(pk 9 40 0x4e99da7e357a458cf4defa425343e75fd416d3db42aea0a8a8d8405efb09bae8761af5eb433fabd3efb5f84d6f06970ba1ae7b4ebf916baf4e1b635ffebb4ca6a15eab78772efb5fa7d7c5a4e7fd4c719d675dfbfe7f45db53d57a8fe908cc3e2753f97d8b6e85fb5a67fd4c5b447fcc89d6f5febfaf3ac6906aa563c759b9d5ff5ebd48234a6be6d9776a9c59995bddb5e520f8b31f7f273ae196d6da9c26eb1545ae8ddff29bad145d4fd73af441e1ff5f94d3837df94d5fe4ce188e3ffe4b397a916356e0e59aff1c97e5b3f8dab8d9cae9d2356b5d47358df0a5d865c633a4272356dd5a42a3466daff09ea4a5fe19f0a6ee8a9089496c2df7aa8aef5ad36ede3f8018faf6e0e9f98d75150536ed2706e9a0df65357a1de4be2b94f221cb90e1c93a9d92bd84ea24b6faf7842f772967e723213c1a3cf9c51994e2e2675b776abcdfaa75c30b8c5f62517f3f662a64872872a93bae85154db7c4b3ad30b7fe8f0f8cc548b17326fb438dfc8d34d9c99cfcd4ca298bae18a8c394db8dbefb4289456de0dc6fcdd62753aaa7c8f2e860f23)
(br 160
(pk 6 20 0x1768d7a0d0d3f4fa1d2165bae824b47b6c5c34eba0d1a6cf69f83f6471fcad7f88c1cf079babcdfb9096148ae336f7c366eaf37831fbaa0d1f793ce5)
(pk 9 36 0x228ce78d8efb78949277b601e7c46f26c8e7da1d7b118eeebb714959fc079febc6ea614e2f680f5aefb6380f8a4b433fbb46caf33699f35cfa9da5c53f203dc6f34e170d76c654e03dd7578b9bf0c646f539470a18ae44afbe33ed3adf12a9c4e1d94a14570617ed29a8947d466d3798f0bbd53e6eb44fd16f96afc7c11d7dd169fdb682c74507fcad75d432fbb51f9423c0f7f647aa344eb77a9ffa23b916191f3d74d05845637159e69f8ef6f6513f93707e255fe33d3682ed6120e1d8defb719e6ca1f1dc56b7a7ecc6e27cb06adc66820eaeb8c35d747d382cf52a09e7cdd3f654147baea712beda6eda313a90bfe6eebfc68cadea35a1537769686a5afdb6298988383eaf1dd3f519591e1f11d99c7f61327edc55d73cc36a8cbead35f948464e3bb2c96292b1a9677544193bc78682343ad76487ccca8febe514eb8fae71b4d7e273f9694e8ce3aa516e5c4ce7fce3552a55a75bcffa3abf8505b4477c83c7ae94a2adefb2704f5ea7a228b77abfe53c91463309933872530a5ca26dd55794fae23a098b86c791f5e11d12ce49309c032cca8be5991dd0a84f5434dd3aba138a8108d968b75c620f5b))))))
(br 239
(br 173
(pk 9 30 0xfa273af35e5057ea27591f49ade47fd29539d754526184e505af6d355291c63d0dd66e5c2eaf377ab4c4efa86b35faabc54e3bed97fa4235697fc6fa2b4528e992c396dabdbe719dc35f615a98c9c3217ad6945b94a6d0774aaea789aa1c35a95ed1e14fd59aab6cb973d6323fd29c523efccd35191ca6b78c92cb794cd74dcdb558241a732bac6e58fa4e98a1c3929fd50a82aabf2af19f7ed9255df10e1cdbcce614b795b83a62fb6990fbee3797abe6a627d9a4edf43bcabd9cb4d02aa171dbebed486bac8ccb17797696c34961f5782f1f557c45cd08feaa917ac275fadf498375e519d7d9bf9257dd3261ac56468108d993b04856f87c5ca61abe5d6496c1f8deb7b6df6b6a0a2ceb7509c077d9160fcb67da21db6cc6c95bcf9ce992b4bc5a8e813a8c47cd96ed177d0d8f3e651e5abc3e534faf9498647c169fe769aa891e85648d9928b5de322c3078e3f575857be335187c8af7fa5b5791436aa9c1f85eff23c3edf3793ba66ddbca6159f7d51ebaf99ea342b98ade7d2e71a9a9d5e0f1164ef5aab4c354f0bd7)
(br 101
(pk 7 21 0x2aaf0985f342329f955434797e6fa8a1aff34bfd5d0eaf65eb04d3f4e0baba04686d7bc90e5f6b6abde41bd665f12e898d555150e87b6758b99be72ccd29d034082d0686d33ddbf3a193dcb95ed29f318ed864dd4e57f253eb804ab9f31b3af0c75c795dd78a0f)
(br 89
(br 86
(pk 5 14 0xfacd2f75da82f2bd99b7a3578b29497c0f)
(br 120
(pk 6 18 0x5529b7d363511a9cddd6668dae8c98f23aeb3753adbf432a78a7da266e59f505da75555b44eae75aa95c5df4a611db57592a45f86170bbafeaa9b8e98abbd7)
(br 155
(pk 9 34 0x2746ad6d555cbc94cdbca855794bdd0dd7139970e131750366655d5eee2d6ee38b0c1cdc752a8a6b176061d5ec8191ebaddce93596945067b6a32aec0cddd19c3a56965431dd7b23e06b6a0ce64c333a1d9dc4a27cf2df657551394bacdcbb0e2319e877e5b55ec67b284cae1675cbdf989d3d3f8eecb11fd7066e86bdb250e429184c8fba01dd5026b45a4e465c7abcd6f12940a2a62cb334d757e5d3168a5fd3aa936dc317d917ac85535bc8cca19cb295f82ccba77dabcdc9cca6ac8f65ad2da835e94b25e27732a62c4426865597e198f28f882c8f3b88311ba15e3d1d1ba7e273f88fc8b6bcebc32fe2845ba9ead31aad771bad6f7b94d3e33df6467795123ca6526e2d3ce795d962a8d92b6aa4d6d0583abd67633d3f4394bdd545c87150bdd2ed39160fc29f3c0646659dc22418ef0215450386ed3f9a77c41b3207eeaf568b30495ccef2dee8a2ccbe58f16b2d797a9fb282fc85b53a3f2bf91e26860125cf33f19ea759b2d028a53d73ab)
(pk 8 19 0x98ccfe1f29dba7cdbaa5f2a991bd79ea551eedaabfcae37a092d469f2f4ccbe1bfaecb15db9976c8f7f2e195794d4e4b5abfcab23a7e9b2d09a8cdc0c44fcbb4feaf20e8adf19d32a8be5ceb29b8c4e0b4159af7ca18debca33e2ffeb2a27e8d39daeb8a17538ae5f72d2d9951b2d43edf37fafae3b9fceb8f2f6a9d7af32ee9445d68ebc1518a359ff29545d7c2f0c531713cd))))
(br 77
(br 120
(pk 8 23 0x2933ae39e330757b4083427a3141a8aceebceb8aadaa183a274f5ccecb199495c1b15026f1163cd6574331a8e030986f5c554e9f09aaafc4e7f659ba2bec1d2b915482bd7370995e8ad81f274eef815dbebbec1b1e0ddf23ea855d7769ae14f53747d789d0ca2db074562e69f59aed53a285b52fa9d435396a7cfae13a22c9f3a2e309bb50cb52e6a0aa62d6d55af566114375cc69e8b7ccf743a5f3ebb25b6fb3f99adb7da3cd4ea7cc9c327d1889c6bbafba247ef949d52e89cebc2d7af4ae8b)
(br 143
(pk 8 24 0x5e82ca4515ae6f42f5d74ebdc554dc6e2738b8643bfafd1426233ec788ce310dcafb36ccbe9bbcbae75ed29e6888ce3e6d9dc268f36f2c6f6f5f97f15541aaaeb7db23a141653e3798a61aaf47a2b8de57eaa18a0c543eebbfceba285eeabd1eb7b2453857dafd5436cc37116ebed8d29a777c6ead69472c9b8f453af663f898b53f098faff0f77e650cc796820e3e8b138d7d8811f369f44c1f53534fab90f9503e34a7be26cba8b7f5)
(pk 9 25 0x7909f8aa55c0da7ca51652587c6407b6a53de8cbca8b0ab2f018ee5b545ba03f4f448b5a29324a55deb02af19371f89e225e5d985aae1686788f9fa8167b5ca9ac8e378f5536cc40d9e983f4e518a852767e1bd4cff87fd71a4b1976a6d6bae96bae67d543e4db7155a50a76fbfd3a2ba2a8df88cf5e32ad0b2295f9536aa1a2abd1ad984e854eafdf635080d6945d740b1f4fbb5e25aabcdfc93a7aed96a37ad75192d5e516edf69ade53eb804a8d7fcfbb536ba1f3714d4fea4fef90be5f6d30bdf84f54ba2adf7abcce91ad846fa1765bebb49794fb5423391c3995461f1967633d3f758ba932927f8ee13976abde50ee2c8745af6357f033d456eea2bb555d6862dab898f53aeffe8ded35c9ad4ecb455bc5baadf65152b94dda32fd69aa9e637acdbe86eb1a139518f)))
(br 233
(br 29
(pk 9 34 0xaa1bbada8c69951e4b2f83abd5ecb8468ff27f0aabcbe8a4b65af6bd35aab3b75cf975969c7ddd6c5d9dbb5b9ea2e5f2d479fc4c2a9f5fe5d1efb6db24a5beaf1575b99c164b5abf2f69ccbe4d60be541a1de54eba1d29f3b0bf695e2a6b5ed7efbbbca3e29b80fe55adb53a420b6766e9f0bd9bb68906a71751131f35eef4b30ea7de4d67722d52ffb99d82ecef6ca6c076618aeaf4ffc2b2cdbb7a1d17ae2b8c9d7aa8a6ecb5115e7c57a715d1e5c4ff7f7583c17159bbc83acb5ec8d0237572eb580ee5cec52cecd6fe3ba8e5aaf0cd36cafb7ddde4356d596bd8ee7bd55d53c79744c1194ff322f2883f8997c9d4d63ba8e2ff2e3c0ead09de9f35d078ea05fcca560ebd024e90af3b06ff9743abd80f8543f5c59e57badeaa4b1ae8af57e519b8bf4bd47816a4ebed13b3b578b8bd5aed36cba3cdf277965e53e994baa9ba3cac4eb01e532cef44bb7e3b6e80e7f659db1f6611899757a7509947b4caff14b6a2706e5872f9662d6fed9b83fa6eb29bfe8ab7a1fae6760eb2c01afdee37277a8bbac260fcd20c908caed266ea22cf69e46729f4321d8a177f23d5cf75f22c3c3)
(pk 8 34 0x4fa93195ed3e6eebf059c9a9c777903fdd0cbb4ddacb6760ebae352b92ca71337455d0caf81f3faf632eb9765a7e4b2fb3b5103d4eed1a370ce571a7c568647f9af301b2cdbca1a542737450d17aa7894ec940d6d56b9bb88b309ca65955f81e132d3f8c8afd705af635baee3f286af09d0e3cca8f3b9e5f3409696d5e3bbc4d6ca5675c9bcb74a71c5e532d10fa3d3717e8556b2ce599479c391b24cb76868cf1dee9977e08d9803a9478a72c165ded075691ebe79860742a5d7b43f5c2e17cb4732d1eaa1aceceba3e8a1bb5d41f0d0784c6b0757b1184d7e07c5cd))
(pk 7 27 0x54cc46656673dfc9ef4536158247938a71417f77f2fa8d9da1bb54e2fd52ad7bec5b436e175d2f9fc4ccba6578ab6c68cb04aa8c97b0e994eebf158a72f1e5a45860242c1545cb43a251cec8f13fa1733bfa860ddf5bcf9a9f5c65fd15080d9dbb49fb35532db8ba1955f54e2a2b5145eb81d174ff0791eaa558a818b8612dcc981d2aa4c660b098977b57))))))
(br 230
(br 120
(pk 8 25 0x7cc2ff09e6857dbd4e98f5d3d48f8c0ffcd155cc92bdb57a22baf0af949b4a15ea5636f0a0a6d8e9fbb5ea32eb539075e872ba42a97def90a31cc9ce91647439df37f23907217edd63d967958b85f8a7ce3fd4df539a2fbee182b9d42ade868299c377d7e861d8cbfe1f4fcdc8a48e0e7d56f20eba5729aa7177d07e3dbec9c3377e749d1779956141f9666dd517c7e812ae39bfd64ea070cf99ed6f26745eb8aa648d57c5ad7b1f8abacdf2309febd47b09fcc8f0ce71dd262fae64c0c5608dbec06855b7e6ae64bae092940a1a8e31)
(br 155
(pk 8 28 0x3e1728c5f4c56aa8a4b9d1f1b4772e42b1f51ed9b7e441c94f612c301a7b4cf3659e652abcd724bff13634129ef4e7e4d8853cd745d5ab8dfb214dc5dff5349b1e61a45a1c3b10e464e3eeba1834949d2eaca6bc9a74e2ba7e2edc3f0bdbcdb12907326da3d91d54772d19e234e9b65dd74fd3127616cc1f1e686ca5d36337e1edff428c8762b25afd20307e2476474fd3ab7f1991cdc99c7b4db6c1fa7e4db23bc87c6792d7eaecbd62ff292dff75b3915c941b9b7907d070bf1bec9b48573b64fd946236cb848e965b4e4db7167f1a157e526e8a908cf13b239920c1ee77ae18a14afd47f5787de46aca38c7690aa9684b96fb2430cf5bf1983b8c5f3db0734f1e65a916d72c3831ebe1)
(pk 9 31 0x23c9b0d1919e3d9c772f49498fcacb5a62e727b66da58cf091eebfaae85fb4e30daf0f82bbfe356f437d8ce3f699ff28c3b62ecaf57dafc3eff9375fd60812e3e9b12afdd6a77dade338fcfe6fe42ba1cf23eb5d0d14fe338fd96f1295ea8d54beaf9f0a4c27373ea08e356b9d6dcdb9b5bd54a84cf30cb72d31568aaf0f9b8628571b7de6aa55fb63f480ccf79a08ab153f8dc8d7fa6f7c8393a90a7eede3196cf45872117be231b53e7d7439fc45c31e63918a62067edef9dc6e48e8517093971b26ec59eca687671fd8d0a80ddb7d87f8c1fdf1394791eeb9238343e829b123a0e861df2d0a37c6bd21f3fc39bbac2e975a5f436fa3d0f7e13f51ebf309db6942afc3eeb6f959f76f13af57d94d1ed9448e871a2e135bc9caaeb0fcf51eb214f8af8c5c5f55cb4110c62dffb373d7287c9b4e8bf5937a671dfe1cd)))
(br 212
(br 160
(pk 7 25 0x13a3ed53db1f8ba094b353d00698bfe9b6e250fa7c8b5475576515cb8a4037190ab4a7a154b27608247854eb1fa0b29900fc2eb9492c99d0cae826e3563d8ae620ae8d7282e3258e417b3d4cb3d3a7f6506a98c8943975d0361c9369873785387ed559f4dc5d464b718d58ec32f3)
(pk 9 31 0x14cacb32776ad93e668a5467d049de57f84545313ffcf227fb10ea7c608de7093e6454b5db1461419f1b84f954e9c5bf8c4c0bf1f96553a8afe3c6143e6c320f5ca717e4e1309c9b977d8aab97fa63775dc6a31557825ad9759ab8d32aba7d84668a7f47bc4394c55e137692c7b2d373692b5b5f85de6007ff4309cf32f84d1effaff3427b7baf3a2516f17e37fc2b6e2b9384cb4274171c79070bbcd0c539aeb8a86d50ac631957eb6a3a1d86c1cb07a2e0e41d8e583e6881a943acd3ae0fb49fc578f718392b2e15c52df9c8be2686eb9bc3393dafde2eb99714a6dd54525c5714be6b5f29bbed6f25bc8c94f060d33fe88568b214035fa1938b929aab7095ae41d0a254398de4b57e0b25938cbecdc6f441b65b393cca6fb37737194e968d2e89baeaae35b288ac365a1ca7eaf78a3c4197ca5314e296fa718f8cb9ce5d7c209cc9c9d76ee138ddcad19c657e5fc522d4fa7f41c45b81abae9d282a3947e62b5fb8d9279ade0d2961154530b71b8c95d54c9a3fe9771f91679fda1bae0f))
(br 179
(br 166
(pk 5 15 0x5143a0d726e9b270c4e359e98fcca59caab6fbed02d3)
(br 169
(pk 7 32 0x15cb59401bd4feaf159d22f7d91d04397d75b1fa6cb6a31ab4284ff8d37bed363f6473b56c466425efbada6c8e33d043e5b42b593b92638f6db48d5916901a9a6fdfe36c5b8528d4d5ae82cd19e4b0fb699d75972750a4a03de5b80bc2ce9c7b62ddcaabf563a40633d843e4b29aeb4d8d5b69371d9c74e37fb)
(pk 9 31 0x9b4e8c9967ebf290fa8849b2427ea5f2d09e0b7c9ddb3ed53d505453a9fb6925bb46acc2678cf5862fcaae14239f992b87d46bfd0490e14df5885eb371ab0e483862df369db25243f6326eb59bed3ef521fd30dd293ae8bb48a554e7aa9d8eed5709db83cdb2d29c7b664c5467b1d6bae44a6b199b87e74db1caff416d2a72a8cef9b731eb9f54ee35e8cd750e1f649a0de5b76f03e3c8fabdfa096d78bd67433460031fa27abf98c5fe4eda53a4603f3a4e8389d271883e9f5d3d305f357669bcea8d6b92d447778af4c601d0e46126530686022ae38a06212bd5261cadab35132ad0c4c64e86909c1c8d6b91ecffb78b79c8b920e90ed2f50c5c1c24cdd31258aeb613b6721ca19736fdb09c4c3d5acb636c28762bedbc504310e446b7f19f308367f364c1fb683c3bb39484bfe8cdbe31ab4187218f591eb97d5feaa5ac8e6e03c725c89dad72d84987d04c9b694c5d6b7f5cb8db9d5ae2aa26efb6faffd3)))
(br 173
(br 182
(pk 6 17 0x36e4207f1890ed8d15a7e32f265cf85603d8ee390a17ac9f530689d697fdf84e3e33642960f69b0f8dd301f4e29b7)
(pk 9 25 0x2da1ed6f2329df55615b63bb2de252c927e1c1ee8ed21192390a9bfb699157c29a2ba9faff0f94c48e850acb93d872bda7e4eb46d9ec3555b3975bec462477aa14a6bfc3be3023a882cf612698a14b448eba7df286f15bd7fb4c4f3a4fabcf1facb417db4d556f4fc48ee3bf0b8dbf48df6256d968693f861397564ff638b6bfed5bc64c945432dcf85a4e870ed4cf55f19afad32d9eca6828a5a1a33962992c91dd79411a6d0af2344e2b4f8c90f6f334b8679666df81a9de3c4e474a436a945ba9c3df5e3f38cdd55f41de470bf5b4c2b53eb8cd29adf153682f235fab7823938bb8c830b168f8368aff2dc7871a70bb716cf93ab7d5215375e36c4ff35fea75bc774587207e2299215b92556690cee1f579baf9f324251cd71a6c5c665b57edade5342f5ca7335f7af02159064e1715aab186b4dc6ce5d6461ed154eda49f9769a9188a6aafa3da7eeb0bab63d9191f962dbaca7d7a22fecf7dc90468745051d0af9df52156cc9eb6d2b790aa6bf7df18c938833916eba1a0555ada527db6d7fade3ac089d768a8e313260f))
(br 191
(br 89
(pk 7 26 0xa28ab7fd2996bae5ca9f2d1e25abb3929eff28d191e0f3d78c53df1bfd86efb36e37da8ed8df33d44c8e35345af4126c3e355197dc682a7aa2988ca864a7a6ed23d7eb3cae3195fea74de5a0bc84fe24b38ea84c13ba5d2cd463d46b4fa0f1d5fc5bc8d5c23522d2bb71fd7c51950f95cdd57ae2b8aee93ab6e1cb8b45ca747)
(br 77
(pk 8 26 0xcbb305a9feb29f57a355d1592d36a32ffe32e8a65d123fecf565af09eab7c8adc27290a6fd45d694ea22d971ea77d87d7f97ff0737277c80325aa8a948d2a8bbe8989d6571b694c4c62b25afcdd27224e4b85c4c2e31698a94bece3aa17b7918b2db6484cbf52709a737454faaa3d5c0b02c3dedfa9d4a3a6b7a2b7d7f95d4fd71c1c164b3722ede5bd0e9eba8577df6e35fef994d67252f55312720dba8a7515659f3eb8b95ca43228c79315235daaf1775e14275329375c6a5732ef5928b0f5f9fd3709aa9bf5e7a970cdd5bcf9a989c272303389e04620f)
(pk 9 29 0x5d02ca8e32ec9058d5551eb7fd45373e9bf92f817e36766bcb6f9bbf9f556bcba65fa5f19cf8be26657186ad0adbee0e8771aff1fc48ed31140be6ce4a54c5314e14ea2ebf6d91e4e0f15723991c46349d36ee50a5d272747bd351896357fade8265f19726c6505f604aff7186a14abbf9c93e8721c4fe5f54c6d81bbe317d89eccaaae6da907944338278b23076d93fa6f25feddcba264b659b89744db826df1970acaed35329d1e0f0b9469e8c4b37ed28a8cdebc5f258bb2c5f9d2bb284e3e13d380faa34babf562ba9c5927d1edbf56325acb4fd6b92d54fe2cbd5959b84c9da32e5541c5f955be88cbca598974e4ce796eb7a6fd586b54ebf43e5a0ebb547951eeb92d44dc4a135c83fa641d5e65966f51f258ac673eb4464b93b9b84c255bf42e0eada84d744a6ea4d5c2f6f0ad510751fb49c85cf533c637df2ac52de32b92df3e2afadf7cd317d94b8c0f938bb7d8ceaada622f5672bfd4c6edb7d89d4e4ddd0757aed2ff2e53ef9d7aa1594d7c755265c5078327ad1719bb86433ebbe6f83d56748b2cc9ced1387c6679571525916aaa3251549e9c6eeb32778ca4dd7f8ec1d89fec98a98d139)))
(pk 9 34 0x14401aea156b8726ee864e86eea7db29b44697320303fb746c8e6de99725613ab92e1ca2a8cb9901ed89de52d3f1a49b2d20303d72d3dbfb1b74494db36f4efc2755c6d536fac3b90775b6276e371bfdb4e6cdbe303e4ea61465536a2e121f3d90f7e1260fc28954e0f93a2917b48b3e53e484ced6efb277ae0deb29b8c3e909074fd0627856994b390c43591dc1d920d250e4dc3b15b6ce30fa2a9d72d3371293be96927d71d79d5fb4939b0cf6d8ac4ec32392f5c49beca64ecc4b94084dd72d1a49d15703fb7462c5df9d6ca7715c1e2ff284ab97d9339c994de497a49c51e46e183fc612a8c973a5381f36434575db8ae8a0ebae172a5a6e134799393dfd05504dd367b1397cfe0b479070d66fb03c278521b2dfe6543a3efc8320cf6567d173b4f6c90bab82fbe323c4c6fd65303e3b42819f9a9bc67d2940a8d0a9b3d90f057f8a6e993adfaf9bea5fe091c8c1c9fe376dda2fcfd20315048f3a85139925bec3d9fd0d0a9b5feedd32407e4569f5fa8c1b042603c7beb65945b94f7c1707d4c9615f95fe6de4bae827b551238a664c76f)))))))))
(br 203
(br 59
(br 161
(br 120
(pk 8 24 0xa2c2719917519bad74fc9d4fd7eb6f71fd2c0beb865f64cef757afaff22be848ebeffa8868cdd77b8f9b76f1c6eba0c96a34fc3ebd2faf6cb28ea5efb6049505ebfc7bbf36a0bd7f92bd3dca8175e0ace85e1bff8f4197edb52bfc395bdd764cfb07cdd3aea6d8d06f5cfb98872ffaff719bc458f5e97d7fa7e2e6e371a578f92c5f2af7eb20d1638cf9f5a7e5b0d23a592f2587c3dadb1e47c1ba69f35f024757daff527cfae5b6de310c8bd7f8aadebf2b16d3f519497c8e8b8ab086aabaea785)
(br 155
(pk 8 29 0x23d1b15a4cb2b3396c538441ea85ee4d682f598db0a153a8a2471ab5caf559faf614b6e8b4d3f5520e3e35c2f6d9730a5a9d06bd14e5834ccaff1064bd45d6337da1a0c4626166c35e72611c6a8ab4613204a29796675b0743e9f88387c6bd522d38b8b4cc8b962332e0c29e2a3a33bd32d7a563c25e5e51a64ce7b0f82d5e528ac4ac8e0daa9fa9c3de125a17ae0696cbd6ba2b7)
(pk 9 31 0x145b8d05f5825af4c4a69923e0dc629fb61412d92deea7155569824720e0b485465b25b4d5e26aa08f0722abfecaafb52292aca3cfac54df690d436151046bc6a20f94c94ce08f0970710787bec87c510cb22511cff85bdc0b356192f3753a9148be9ad0be7dc78bd5ee0ef71ab873117c6eaaa4ac2e4e8bd50fb2bdc9659153783db0a7fe111769876fb150fa9d561475d7aade835f65925b2b4d042e543942e58dc5c8c2d2e855388e992d8d5a6aa820976fecea4b1aeaf384b4060be64941d3af5bb496a35fe82d32a978601b25d01c35fe75176e1de745f2da149ffb8759fc31987c87464b13a41f6ca91f5452ebaf05fad0ca496d3377f41110a4f72e4b455a6e821335657aa9b91954be2fbd2a8ae5df8dc2383e5c2fb7eb4109708cdeebd69abd0bd713ffb175790764af46f6515263d7168f872bfc1fbf21d1b2c476f0be2e64bedffca759924b2ea37b9536c69d6fbaf5abd3ef2cc9b785c7214a8d3a1c916eb451ab5feb619d6bf2332cac2307cbc19fff163)))
(br 173
(pk 9 34 0xb8fea33776596c1f8ad3adf42b253f089166c680e3c1e4ddfe432d06c1e34298f25168684e0f630e6a8dfd5a62df362f3e3f8f997057453b72f14986d06ba869b2f82cb8d7281a07d1b01a7ebc1b2ff5e8b6c777aa74562516dfa285e1ce442fc8e0de32d7a7175bcdc6f3f0b62e3f55228115ad3af3269944be7d0606edb8fae6dcd8865e9f078a4b50e5a611cc65183326114fc6b9fcb0a21a8f57b4cd622fb23a78b38c6c31bc51446b1ad0bdbd968303d3774cb43bd9c69616a898df652c7f5e07a0c5d0c87cd8581ab45eb792c163bb2cc9998d34fa8b395a8a521d8ad3d7abec3693a0d36b781e3e4fe5fa0d5ae9b51aff412587c393fa62f5769b9b7542424a7be3169ab7b9461403feabd54b7ecbfc5f941297b8d3f5192c39371987d365f3faff4143559f15e0fdf17eb)
(br 221
(br 155
(br 77
(pk 7 24 0x130a898dda2ae4b190de89787cc6178580ef13af5e2bcf9ac55b8dd64bc6cc18383a0d864299e5eee1cf08e40ae8da254fc3fd71d6c91a0ea90b86799bf064456f5183071aa1c795e160da72be7c850d7f5371a992f11a0eae84d3f2ed3acce5eb40dba52bf330bc5235eaaf133f585fd741b4d1e0eaac507d44f113bd1363e0f8ba5bac356f2dbd729a617caaa8fcb)
(pk 9 30 0x10c7723aaaf3cb38f198d4ae2a17cda9c4bca152e0cf5d47beecd5e329b294303a5e8a17936177a478970dd48f5d3ba7e2f63f2cebded3e658bccc47d9a183c862651ca5eb24bd529f2ec1aa8672cdc325c5b6d016a6190d96ca41c99d3f15ade6d1bf893feb99464b88d4fcdd4e9bd323f939288af947c64bcbddc162e33de7a6d4e9f0bb580b2e7728bc58c2a8e80f5ae7ec0640d9233cdde7a9d36630eaf4ea293115eabd17ae0be18990e0cbd35e5af60f99b2994d6ba8ac060ea7e659f4365ab8665765834bca41e93938c1a2a2fa2515294981654b85dc9a8c1d0cef50f09adecb03eb5d6fb12a294aa3075e7907658be3d4e4307d5d962fca5ecfc4728a1a6ccb43f532d1f060f93aa91469451d0bf8c6790f3b90cb82f8a3932f4ccb9f94e8f170d178cd3ea3e523d7411ce95235433582d3f0e580c1d3ef2d5c1ae8f53aba2b2a1e5eee4747751d80c1d4fc2227e297e490d141fa2254fd97d79cf))
(pk 9 31 0xdb7589d2105accb8b566e31abacb86dbe05c38f79ea74dd53297d8c650d8d4b36f2da6169947d026b2eaa329b9f14eb7d4cb145a9b6e4fb2e08c98fed32d3e551ac06d3f13b43663538993e5e27ebf69c34fa8c4f5e058363d5e8106c306abd3f141a5e0f7f17ef9970ff545a352e172af3d4536820e9d6be5391da4c2f96a4ca2b66176b2089d3a17aa4ef190472df2ff8512ad74d85863f4f53b94b998829d409735a93553708f3e290d8a2f8ab2c1e13868a94a49cdd17566a2332eebeb81a5505969ffd8bf9f0bb75ed49a6dd74797c962afb6727993e2b3a15a345d31498d8652607a1f6abaf44b514e89392ecfd44f50deeedc30f90cc8865e1b7687c1e34431ef6f4c03abe0d8a135105c3f70cd4614337c9c8c8648d7f82c262f1dd977a2b5fade0f9dbd66f54db1920eb7aff2f47df6d35f8ac9c9b6532d054cf97aa22b70942b4d3f2a512bead1833417ba8ecd3e3d8ac83ff4fc6f326fc7fc6c33fe54bfeb0abae1665a3835fcbf28c9c8c7fe0a927ebf6ee7596d7e4152c93ceff5bc8637ade0b1aafd0f653aed6822fcfa8e5fe49937a8311f18350d66b7afc162ff1a8e0f0997cd))
(br 209
(pk 9 28 0x3df29b84fade343259b81e5dd6b5caa26558f01eeb1f32e0bf89b0ac12e659f4575c4afb6fa14416575971986c23a2f6a1aa89c8a2f4e1f3ae3d5cab5e083833ab3c3b03cb9776cffffdb65df607a8c092d79e5b0b9bd45b93aa69b656b79f77e106fc5618bcf6596d45bed25fa1e17eb4dfbb7c7197855521487ea526efb453215cbaebdd44dc5e862b649a8db65a1303d1e328afb270fe686454354f97d0dda5b098d755152eaf53de8ca82b5cb61b3cc5571258a6fd3109eda707db6493bd72eb2454f32975c48ea24bf521c2a9cbbdc4aafd313f445a65465b5e866bdb6ca376993a9cca2d9fa5bcf3ae9884db4a15ff4f8ccb56bb2c4ea7280dc257aafb339163dc657d52a99e5165b2bd4a8b46446f103c9bca42d134faeeb1f065ad15e32f668de0adfa142fdbd3258b3b5c9c57ca2bcf8ccbfd)
(br 77
(br 155
(pk 9 43 0x344e9f0e78ad3af9acdd669dfd79d63e4352678351f3f0cbaee8333ff523fcf5bc33c5eb6b506b4a3506d3af65914950c85835b8cc320f0a8cf79e1f4eadebf4319abaf433c4c598da591aed96d0abd0969fae8a3353f6f360ccfd2c2a0d4270fc0fe42343e7ddfad16c54183ec9af07debd7242962d12afcdd91d69521519648ea6d9abd419926c3f4e15439f01e16280cdbfb42a6d5ea7190f82c97e2190353a11326b47ccc2ddb3848b54a8d366496184c5374190fae0b07ccc557a1b575d0c0f25ddeb0a4d754a1e3515d75a52fd160b25a7d4eae64bd465744e88eb5a879ddde29d374d9646a1303d7a8a875403944a374a2673b61a8a9bc649ea7571318f8a6a8d5a75cba2aa4d6ae43830bcae0f0bef6146eaa8d725afd6ad41a2f9b4f82c0c1cba571f3326d44ae831513068a84d360fceab5d4e9fa8d91cb64b0e56f3ffea3b8de75e178c2a2df5ef4b896ba1a2e5bca069553a7e4b5bd7ed37db353e5ab294464cc8ad6590aa7d4594b25e2f634542f956f1dc96abc6558fcb)
(pk 9 32 0x6f837d5c6fb5d680c52dd0a1f57599d3a1b0aa44e9f40ab84edd063cf2d6b835964b5aec911998a456e8378c579d78857ae2f2e3f8a83cca1bd62bf9e371547a28be6c526eb5c4a4b4d87c2b751eeb1982cf364989d3ef5a20f990bb191e5bda37101abc291a9f8cbcf514d965e2ebae8bcde18ae26039ff8cf53acd5e9d1a275fe2907bc452dc54a4cb85f2cb60b452bfb53e59aabd3ac7f19abc8b526b36035feed4da7575d74fd14111bd365e76de98c4636e7eeb5519e98a75bef57683c4fccc28d3d5da131abec56a24e6d9b6f3d3069b9504764987cb6b7afde7a6d7a23ca75d1a7c03c4ea56d2ccf0f5e8bca2261786f1bd703545bb6c7742f59b66df5e497b1a8a68c27cce1a871bda8d4775613adf6b9745e831187218baeb7f1aa9727c53944ea2f3c651efbcbcd))
(br 269
(pk 8 23 0x11e1ad01a156bbcf19edf78b2a28d723fb453e5150bd54375ccbdbee3fcf93eed823f8982fc1522b5fb84b4d6f2589d94f5a702c0bca7f3acb2be47a2c7f9e9316e37a7358ccb85c1e75d956f09bed144e6fda47c3229ae7d5c655747e59da5e5eef4da8151cc69f2c98eaf60eaf45a593ba1e1341a19076585cbc16074c82c9af454f141f20ecb17e5fa197942bd72e0f8d2d2c306f9e8a9f05fafda456e19a2af6ca5e0f9b9d705070b9955c0f6584cddd3a8f42adefe1776d510f299205665adf433268e8a32b7aaa3d7c17a4cbe131a87dd6aafa2a556e8f2f43b3fcd)
(pk 8 25 0x2ca951bcf074d6eb8231ea4c6f8f86d52ac514998c98c5928d3aabb41683ee0af54baf8be8a57078b21752415f2a175515e9d0c6545dadc2a26139fccbef3e06aca7d57c4ed2f04c3f7a20ab85cdf82487b5e7914de45a23234ed51415f8d4d6bd17e50b9184c9fdae5e953aeca165165233968eef3c0f5ae2a857de59563caa0d078f8ac1f9f0b8557e8c90bd4545dee4edfa627bc2b7c833bb2837977b85957efacca171a467455ae2a8f4fc26db0fe9e686b9656b8cf4190731d35a1ebd8671e5186320b0757acb218ccb2bd8b4c9783465c64b168fa8c16c9353aab4c1d20f14861757658bf2fd)))))))
(br 77
(br 155
(br 119
(pk 9 40 0xe4c056b9074c54ec934d9ec9d2502546798720fd0a75ffe009bc5243d0204b6941ada90a7a9d438a629ac049cba0f1ae304714ad1f5bcfb139ff5107ea5d70e401f512b714998c931a27cb09c556a6044a9d1aade1335dc88f5f61c83f6498cd7204b2c6bcf71919d91d4613428ac9d250fa6d6ff26d9bdf83e9600328f6d92798d64709ae5361b6340572859d0052c4b988ac537e1fd3021ee8ddb1280bd4a3f6135fbc92c3fd61528c543ea57e678bb167c9b647698cf09a8d7b5fbc92d721f4fadecb159f9d75125b243e52038369cd611c3aec9ba11ca5db259a64e9fa9d681e1adb41f15bf5ed960f99ae4b8a42c297aa9cf38a0046edb8cfb12ffc4673793d698f96d233df95585837ad6f36e6cb697ca242d343df77243d65df57d83abf0e4047729549a9cbf9fae5e536a35bca3cb1e2d08b250f1dde78d703d0c96fb19e0b5f8ba7e9b47d5)
(br 117
(pk 8 24 0xdb6a5e6e542ae4c2bd73196569ad0eb95ec03d1d333cff2aa5c81eb50a82ad01978d52687615ae4b289498d2789c6555841b0aa752c06f2615a86f638a4514db51755318c91d5ec23bcda50dcacfcaa9b1637516171c55e973ea5a52e61d323a599f12cc8e553f065a51551795ef34deee5b5ec2211d3f5a515322025667d9a1b9441ad4a7fbbae5bddd6d5d70e4a4b57b326ca3b91d668a8d78f)
(br 111
(br 139
(pk 8 22 0x3246bb4cc8d4d386630c98c570f0ca5867147d80a151e96c7219f5cd3f1359f378bae4ba20f8396d2332d9ac3e4e2ddfa93ac344efb78cfc1d5993aef5e26b699497835a7840d3dbfe2b005e290fd9e60b3ed667bf13887b4a2e9864eb501b4c311dd144e5e21fa784b686bedeb91242d305b8c5ec3d7db107274bede3ad3d323ba1e5b025461a17c3117e23188b349631e1036198c9d1463526baa6493b0a4b20e3da8d667510e5f65fe12d87c9de321fff30b4cc3f6850e7d4c2a5326cc29d3275bc333f9f)
(br 151
(pk 7 18 0x4e8bcc9f1510bed26e2ca906d6fd652944a5fb0018cfdb17a7931007b602048bc5c67a7a9f83f0113db8f6d3107f3ad32efa8d28c5c725fb4e14f569a7afb098d7758bd6f8f3e69d452c863d7)
(br 121
(pk 6 25 0x7da6e4d2170906a80c4a6b1794a4844b857fb636a7fc3d06d383a04ade5b5aa4e869570a786a20306d194eb600948d72339e2d3bf23db32dac317a4264539aad429eb8a13)
(br 169
(pk 8 22 0x21a7a1a9a9661b75e8cc27f986fd321e643e29005bc51449cb8b4e49d7d734c4eb8bd44abb3a5ea2d53cf7fd9243bac643c3ec975d1613adad98c60e54d382f4fee233c02818f6e0e00d9c8b87cb6988de1db0f8864cc6a281518526ac9097fdb244a14dffd5274ccd4eb3ade2c9b6acc3bc3c81fcc356c60e8cc307309f3522f8a14fdacd3a5a8de87938c9523e7d9f70c501c0cfb6359a9d3145ba610f93b77d45ecea62b5dc60e8848daf9933b227494acca77cd17d7db0d53ab6a45945ba1546aa322706a64b0a7a51fb8fa6a93377580993bb30721f179163279919d66853561ad38773311)
(pk 8 30 0x75eda936450a35cd6f9adecd2df7f7404db46674f45f9787a9cb23e0bcc83e5e7e758bd3c18db68535a95ae183d50b9396bb76116b93398cf315a1a75c2574944e372674e83bea13971b793c609c7d9307facba2727e5ff64d8baa3f3242610185cdc264ce9d70975dae5b30934067cdbad2a3350b9b8a551fb07e149dc9027c4193850f86243274e92d926a0483eb30c1d9ab6a8f4c378bb093c723d494b25380c1d49789c2f3f3f2f5d63091af4980e9adb450187c442f0356eb7b24573f25f10e49fe982366ba17f198d6be547e2899214b8e93cd31518de4f25b0f183fa66e69d388b869ff5c32276032dbea6ed3617887213a7e15d75ec5)))))
(pk 9 29 0xcd788d27b0c78c90125a53b4735aeadaa3c9d5d5a8ea3174d139475b614358651815560f788eb45a6cb6f50a9b77a5da63eedadc87a7219434670453f2d8a8ba78354f55a706b6d66af5a687e466326fb6d9724eba90a157a4f192dfacb233449b36df745c685025d659556ba0f132d3f374a8eb6aa73599209078b4d55d075911ac3465cce0e88eaac6ea7197ab4cd7e5e236a050f2caf6295f665e04fc59b06ca2191d5b56493c6b9ad1e0f5f956bc66bda62d6d5d326f9a7d946ac4a3baf5154827196d81efb69a283a59432f29578c243eca830b4393a9b57bac4fb97fc4a698f8de884aba860fcf3518a84aa3d34d96c3eb31a455dc20f84a965b06e6990b5258516c335a9b616ba0699c50cc17e79665c549b1541ae5b8ba2f058ba9a2b03ea5ea0d7205c312f186a3a62c793aeb5c8bc9611d6e4a8f4c43bc8e5197266f21f6169a424b428ad1f4e0346533a8dff1446e44df6c1ab6194f3d52c3267b0b2390bc60d152e0269c1e2c1c1a8b3a5299d0eb34359ec8ee312a15a66f3367fd7))))
(br 161
(pk 8 30 0x47a8b1e909211bb6c2c06bd69b2bb54e1f175c91e546669b2872ed45479e6e37fc6f1286bed0d5e2f53f17709198dbd6a3318c6189fc66597da94543cb6d332434fcca7a9d61af21999d80c75d789a428f423993463528f4cfb1a291f28d6c1ec69dddf68105a62aa8a33d5e8f089a7f7709a7a9d2a0472f2e579c1e8f2edad0a8bb2a58a72c5ecbd954d434b25b9f948ccb9c932db6b9798cfe6dd1a2b2d0e836e2aa7e6456253596d46c21a2a6ef169a748caf06b7698ad725b190f84721deb0bb54e152e4b43a17ae0b6bcdcb64b43b2d928a6320e47dae1f1565dbb785e479f634b22f5454aa16863a82d464b0f8a8985e8683555ea2c660cdea19ad8435db5e0ed3f538ba8dc62a57f5c291467ae0f)
(br 143
(pk 9 33 0x1b49f9fd0e574796c9633de79e7541bffe07c3e3bd455122bcf11cb6f933f8ce61c84989bcbd1f17a9097b8d3ac0687be459bdb11967933a8a6cb6e33a8de1f5e94d43862f3429b647a86a536234280f79fd8b418a9d32e4fff581ec634eb5ee517b36562f41e4b3713a1f68a5da138cf7681e877da06f4bd2f0bcd5365ed114073f09ee90f062f52fac5a270758ca2db866e13f521af5a6f50be887c406004fe0eae4f35e919d666e330245e516f96c3e5719be64b5e803079a64634568f09a17c9544ed35e857e6fc793d5c2569ff232be1846fe7aa1c797bda9f85ad78087f330790c9c6afc260b3279199f0bf2c004df6d68bd74265b5105afc20369b2de787ca8edab4626dbdbd3b7bca5a9d281058c96c67b49b792327294fddc5732df8cc285e13a964ade3906d15a5794390e512f29cb16d985b967a3f96a03a8eeb0d352f66d0612d69521c657f4382d7a2fb6b0f03a677e60deb4f4c687b256dd430670e52465e93a660f301a8b4d027ad9a6d462a865705aea17ae0d5267f5b57e7262f1518dd60f11bc84f9617d9902c9517cd0eb7bd7aebdb71690c64e756f1bcd39b370e44e71dd36facbd069e8997)
(br 85
(pk 0 0 0x0)
(br 119
(pk 8 28 0x17eb33b2df6f2db79ea3ea7ad181e33cb6e369a1a6dda1f04706fdb12b8d7fadaa5844fe333cc5adc3753a942d19e72383dbced8ec52b61f1e447ed19e376d9469d3f22c541e656498d42287510251e8cf1dc66cb2d968deba0115379d14bd555845b6852da6d2169a1e1f272f70c22f6ffd0e378ff95c633dbe9b4fdb68500aef58d1587fc845316793369b99c1f9ea1e797f47a2721e0fcf467943ad3d871dd026b0d787aee5510f8f344cc6b3e5a8b5a30cca7ae25f693edc5903caa1af60b2140d01429937ebfced272fd6c16a4d3a71725964e51a80544ba3f3e156e15eba1ad16c96bd9b96a189c4cba3ca4d1e478b555b8d4679a42591700ed9ad9645a9d7fa74682cc938a0d9b4f40f4fd5)
(pk 9 35 0x1543b99e8779e552f4db01b2bd48a5b4bc02909ac4a5a1a0b28e6d0f5ed80d0eca337a87caaaf42a6c9637d3635af05bcf48496aa0f046dbafa21f43f5957c7082faab2d30eeff0ab360308eb46f4193fc183ad28d45e9ea1cb57882c033e9b03c3544b838e1dfcba6cb51289fdb67279a0cc7f607a8c9f350d74b2cb4d442f5a291a33cb30bd423f68f5ca6038a9b0da737c015aeeb6499640f7a868fe5cbcab15364db0a7e2e5b2c8ccb68c1a46a2ed6e75dd0203277689f980faf6d2153ae594b61f76e13cc7f0475ab91aa8940632cb5d2d4b634c3ea0169c79da2e263af6cc9a1506a31dc3f83f7d36613532d6c4ad35bc35f153bd5450ecaed10e2f1996aa2eb060e3569cfbc57b51970f9e2329b0f96d7b4ea7ad31d58d434b557bb50e2eb3510b99ade468785c4c8a02ba4fbad2d1fe48f0b48b4f4bf87acd362e5aaff7f36ebc0faa3ff68a7d5445202292f01eed2d496017a8bb73085b4c6fe4239f23c4d750f0dd715))))))
(br 50
(br 119
(br 120
(pk 7 22 0x29332679c1ba6916857d8122d629b7e42eea45aa07e1648535526798cf51bb48e8d3b6afdb25482207577eced85f98fbbbc62f959f359ef74c456e3428564f7e7953bb4524e0eef82c4eb72c933b222b0e4c9bdd316f86a1417d60adb6ea648c5558729e9acb54e82c0964422047e7748b13fa86b6d)
(br 165
(pk 8 27 0xa2206e3ebb4f5ecf53862878d5b2ae4394f94ffd0e7bc28576f0049c2d2ceddd32e213eb3acb6826b5c87efc9392088e0368dd51be94e588786879ad929edb43c9ae817686c58ee752d43e8f35bf8f2810ffa89656088233d40847db046fc1defd4ade5b57e4e40a4e5d6be164be870e52ebae88c1c264b0fa8d72a21d873ff07e3f90e43ceebe9b21d6907ccf43006edf811efc072d5ffe317e026ac15db288fa3d2b274f5e3758629b43e14c975ede3697fd4b83a750a1cade4f8fc351fc45695a651ac84df50d36299cf00af6ebae859d742b289c2a429e63548779d3695dbf09df3878220e9ad6d2d44e11e3c530c271c8ebdd3f965943108fc62ccf8a43975cb24b650deb5bc07444168f24e539e4ff2cb29ac2394e4ad)
(pk 8 33 0x1724f47d7e33cb51aeb5d0e20f969fa8de5360f9ff07c11d2dc6bf4db22a4fe917dcb394b67baec13cfcd854c50e816990688946a2b4dae4fe33c2653a5b347f9f37dff5296c3e9df3ea6db4fecfa7bbe964076687f6fae3eaea94fb70f3ee0b1aea25b66fa87e3cbf4db8dff1ab42a8d6f2944acaa233d3f2a5f0ba29825a554498e684cfb3add3e8f05b287de7ac08efa4b43b8c3e9f0153a1e0b19ef3d1f546eab0c0eea5061cf516faf61feb5a522cb50305ade274308fda7a87da964bafffdb29ad308a141f894db7d14e592c7dedf942d19be7925c8e7d7ab4d316f83f207289591c9c13fa9bef525698243cf6e065d1553be99e410c7fb7071544548ce6f3a3ffb7d67daa07c798bff11cdc225fed3b618d)))
(br 143
(br 107
(pk 7 18 0xaa03aca23bc81eed088d2940d2f08a1e874fc1d1ddb9953d1dd02bda1e5f088bc6d2e1df2c2608ec0645af663089ad969f3729568aa0f06743c47556abb6b796ffb5fa6d0a8713b4cedf509b2f7c17b711dda6e458445ea4c0f4fc682cca6481f2d30a56970be584d0e939)
(pk 9 35 0x5a223528e5a26630b6c343a8a098f6d7a431341a8cebf957af6b506c7a7c5f47b018bc34c6520f06e985d0dbe13f516b960d8a87a8e6aeb98d0eb4aaf64a934f96907644e9190318774d6f93924e4874743e51c2d7b0be28177a438365fd28e51d6a2fd5e22fb43a2c3751e5760c57fbc3438ee9f51022f50077c68ba7cdc2035a350ee3116baeb4ab5044871eeabd9744d96179ac6a07a3cb6a0e1a1dd765af65a863f45207bca0bb629d58771f568bd3e6eed64c51717ef643879144c470470bd008896d54a1e6308eb46bc8d416754569be97bcbca21d52e96a18d412acfc1dbccfff18de7c6f7e14c3099713a5d1e319386a1ca5969f2ffef4c8c25b6cbd977d975b93ebd8a1dc471968e315a750981e044691d657b872a343d7efb8f43823d741f5846437cd071e178363c855f11c8a6a6322a1f923a1186e52a9dc5d3e45430589811c77f9ada5b55f0bc2d6f13877193adf47711d6f159b94e53f143ab3a53d024170dd743d68dd1ebd877759ba3c048b3a803948e8d506eba1c462030776f966d))
(br 107
(pk 9 26 0x43179f177fd0f27e2fc68336c9c178f1112bcf11abcdb1a09e3d3eaf076187ea85fb46b0df227e2e634f6ab0a74969feb2fc5d3a87ade2743199db6ed08af60e97c6a2f6586e534d045d1e0e8bd961b4e03b55969ea1adeed5392c5d3c6579258d4357b2eb2106a306d3c5cb7693cc7e5c5ff520a3a51ef9161bad0f6e37cbdf632f75ed0635dda1f555265f0585e1dd7d0f110445d1e9ea7a1bc44c7abad3ea4c67bbb6282d5e350988bd754dc6e2e9e4f994c92e9f526587abca50b949ac6a3fb6578bb2c336dd661bf22cdd3e0e4b82c44eb5a8359723a1b76d48d5eaed06db6b26bc2eca9e8ef0f0456a43c4e3c06e12c9bb2f6fc5685931a93aa7ac97194e4df8f408ea5a51d57d1fdac0655cb0f9567c5bf0b26da57ac93eaa5e3a89cb529ac8e5287e0c506bd51f4e05972aabceba35c9b868238f8171e55cb14a5e2e9e0f)
(br 83
(pk 9 32 0x57a452a4329305ef4a46a02c94522b1d5a454740e8be73c2f271a5268a9f9163e23a28fc2ac750f11d7b4f8542d72459b792282ebc5b61bc899d7ba06c37da7e0b64ae9925e0f4381d5d830f512a7e03b23a1e1f1a4750afb5bd7e15eb5ad31397b06558617975d154bc4c83f2af4f80eafa182c544e2e9f149784cdfc90785cb6885c169f41ae97a034fee02fb4b8387c2a1da964bafb6b4fb6e3ae5cacbd633ae6f438356ba08dd7e2a871ae0b5141524a75cdd3a830e4070de52835e9d7fe8776f587ffacbf2e2f8fa1e1ab5068a1986552b05a0bcc2d7bcfc16822ba35787d8d2f0be7ebf11d1f173ae1a5506b978a1c6babfe8777da746ad0f31173d6fa1a9d4357bb54e2b418ac28fbffa7456855fa8c96f7768d7758cabc074187c4cc929457d82ffb718c40704063e4375be8a8bdd736a1322c1e75d0f4d3c2f9743a1580d05f6bd043de98c6a1407733c51dde5753ffa11dbe9fcb1d69f7e9f428ad39e9b0d139dac61cbd5d611411d2a45e2ffdc6d3a8ee2f29415cae27565ee8d0e5ca74f80a0c2f0c4f2a35792d973f5a60b5d57e5)
(pk 9 30 0x864747776b6dd66b2a978b9216e74a091f85ee3ec5433692c557b151dfa4ff7bada89e26bda930253d40836bf4ee1aba44f526c62943f113c1e84cdd3f15326e3170bc327faf6b975bdc8c4fc95a551785e260f0bc2655864b3194b0ba88b1e78db56984c8bf50d0f410b791725e3b91d01d060b43c3f3edf017f75adb419d5f53c9647c34fa1e2fca8709feb4ff96c569a74eac28682f207ade2d2a2f6ff5c635b509a3ceac943a0c53d73581ebe51d0218fac6bfb82c23a1bc54ef50bef55e230be9e3bc3c87cfae9d5068a059f77af143d92baed539d5ea555f2d8474188d163c8ff205aaa7cbe0f0b950c9c3150255e87a0d467518fada6265ec5ecbd4aeb28e52ad154f97b5e5b7a68776b4083d648b42c3104dd4c61783c07c52f50c8c7cc8d0d7af17748a169238f1de0c272d87fd4380d115a8f555ea1d1506474ea37b4dd65b768b53c4f5f3ed7ade079d7be2a6dbd423adebd4557bffee2ff9ebad4106b52e9ea2faf29f2943aeb7d69594fafb1ae35259b8aa7d76289e6dcb)))))
(br 107
(pk 0 0 0x0)
(br 86
(pk 9 25 0x1f6cc6d89abc167727f8279afb2bc9dbe8a1b94a8551fa2eaf27f97d7adf599d78437c89fe553a44ebd93cb6798cb08665a5741dfaa729c4c098a6b22cc983cf22069ef76f83d642788ea45a5754ec33eca5eb5139f495e5462d5e2ddbe5b40f43fedeeeb3346aea0b297c96474cd0989d54839451d768b85d7d7fbca0ae85afdf18f09c36bd3e0b2283507af45c5f9a3b8d5894be4f4fa906b6d43c0723a4b05a7cbe1ab2242ab1f86197e327f5744243ba95e93fc0dfabfd721f452908511f73dd4823fd046bc07eb14afd8c52547d07584965f57bdfac52dddbf67ddbd3c4e5d2f8cc3eaf47884bed16cc7bf5e5116da526c9af45b7e85e268a6abacaaf860be8e93fd953d156653927daead9f359c3dbe3ad6b3e1521af8b6c0c7dfffd86add2777672a42f298a17322c9c3d6603811e1a2c5392170bfead84ea4d153d3a477633afb42ffafdcf713a9432de52e4f7eb2d8d5154f3eb243c87c3383ae2ce53f63f0e7e6a2c909d485f15da43290896b7a5e9162ec65ce51725e7c7071bbe7dd19b664d92fb05edb7e4cedf0dedf7dc2f5e6ad)
(br 119
(br 120
(pk 7 24 0x684e7ce741b14d6860b833ccb07e314a1417f6ed0767efa2b4e9e61105bdc5cb49acb6e31c837c8dede17bf2cfdf3e7316164d70d4b30203a29ad7c076e919f2476c505d52883a7de482dbe85eb4f4536d)
(br 165
(pk 8 27 0x438cb0481b6d490f6d2720d0bf3217ca3cc7f0f64ababa22a8f2fae29ebcbe6ce496c90477d37707c26bb1e9928353927a02dd5803a60f806e4cd5b707db28c2bb4c7eda4720d7db2d53a2c8fa6cb69cf5135db414e4ac5a7c530a3e7b653b48723bad36cacf64e971ba3ba1ec942a94ca5a1a006ea9cb757c65ca0a7de4a40b5a29988d5ada52f590af30662dba9e823e50f4314db44fb64b410e4530aa3ff0d716a598731fc2b83b2217e1d690a6da6786b3165b358272438cf0244735998666b40c6a8739e1a96799c521663fba435d5296d36d4a1ad1b82fb487023e3f7527c8493f71718b51e225df9bb56d1df26fc1edffc9517bdbc28e9a1cebfe1aee9f56a04bebdae5e435e1c6643eeac875243a4e49d40af633c064ddbcffa976d0bd7)
(pk 8 30 0x2a87452d5ca6d57acdb5227539d729fa603ed47bc93a7d51fa6b9656d496df4fcb66ecd1511a6cf6e31f675464a04a1440e5a7423a8a8d0bff36d36a347a1aebfd47449c35facfb0cdbaa4e971eb4c43b13f68d2090f295d19e029cf1f6dd6d42c57682d4e8f790e8207c9ec1bf44ae34d9bbeda14090741679ed3cd3f09e8cb619bca15bf4e1e76c6fb8a8ad6f5fe528b2cbb057b76a9d1e1f6579529973e65539e4cbf46beda622b09cf3b6df4de59b73f12efcb616fd3ee5b721e1f4fd0ea4cb4dd973e866dfb8f27b13949e64676fc13cd1d3)))
(br 143
(pk 8 21 0x29cbae8502e0c1bda9fbee19ad92f98886a1eb7bcb6d92fb5fb2c199382fee5044116de5e3275b7d6438721a1e8719be68e8637cd0f439b79411271aa32953fbe08a1c8eaf69f03c3e8f2921c12c9319ad961688a3c2ea9748f2986ea43526752fb2b2d06eba1cda0d79759d5749391997c264f979563d0e077ae0d0791f05db146456d4388b0186d81adefb4310336ae8478f319d50f32e0d9277)
(br 83
(pk 8 31 0x16d43cce62bdc425c24053f7daf60b511b4eb97aea1f0c6ba1c1b65ebf356270943688d75aaf16fd16c521baa1ceb9b503d64605481736a1e27e497ae8980d521d1ae46432d6317df4661723f2129f48e0caf13c12abae5a1bda13fe8b6fdf6e31c6a03db5d4108d8c4ef5480ddaf2df3ec55b21e834397c661f413aae9f7c98cee04ef55ad32ebf17bb43464870496d5a416ba863500a0cb6af790afdca6517554dbcabd0e820b5d418ee873e21c5c649ff48e92d4e1a9b4137791a8cc5eaaeb96e59144193fb8cd965b17b8cfa17aab2d74beeb9d19adfd70beeaeba79b6b7bdc2715a9b3cb797f938e4658bdd77550975bd423afdc6c893e1433457abdc165f11e4907be75c542391d1a83a4f658bc668b056eadf43526ba637d89e7a0f)
(pk 8 33 0x358617ad648b51d1993fdf3319d453140f658270622e1768ba050596f7058a568a84c8c1a8a4e17f96f88706770cd161ce9af9b253d658230e0781d6304dd439e52be36d688f283bc51acf9146706322b698baf66e5b025be8f19a7d9774265f2787264979d351e058a80e22d32fa048b19f5c5096ffcc8b59f31617a18ccbe8a03a0614f9a2a7e8201198c2407e49272c06ed17154f9772c264fe670450a40aeb7faeb4333b9e5f5d74f969b4fb3d16ba6c3c09a0d966d2bc26c060e96fd4f8129d43c4e45ba681e6b64845d7b689edf41c388b6d058cc265a5f047e62dc95d439ab3ae435a1343cc96317e0c8f8abaf53d7b4db75d075e43232bc1e75d1fe4553feeb5)))))))))
(br 212
(br 59
(br 160
(pk 8 26 0x3af453a9b40d0f6ec26f0c506b8894da46e379076961518bce8621d8fa00c1e83d044bf67b28c7261850be57199a529d2cfeb862835c44a1da58ce4de00c4618a1ecab8a0d8e7f7d876640d37a990a537d876a50de768ca0baf457fae24b2998fd6785d4c35d73743ffe29d18a6fb459f70a193561b9ec9485e34f01e06bae4f40c5c657a8636b0a6f0e496829d0de7b2cf530ae0f5235687cc425aaceba6ca44d83db92c2698916ff8d598cf9929d23265ca675e0d0f719590af3)
(br 120
(pk 8 29 0xaf617fd451e2d8dfeaa82da95733f50747b406a3a27f214de28a964ca4f691786bf35993b1c18e122c57798d336ff28bb54e528ae5cb6bfd6f1916eccf3611f034c92d54a8f303b18ade79b79b2a9581a31e31472f1ba95c46f25867fe198531fcc4758f3e909293aa22ede9e278ca6c7b7192c2f1ec3dd1fa37bb4f3067effca680327f6f4faae4841e0e747cf09545f1f964c2a57454b8b731f991079d215d2a190ae39b14938aefdd7)
(br 118
(pk 3 3 0x37615155)
(br 135
(pk 7 24 0x37a2532f14e2a6c5323419c7544e0ab729a941309fc3e9b414e8d57a2331a0d56cc1553af14c5e599672d7c9b41179f6be1852b8d684ea645750d7097c8b96a3578468bf423862532cbcf3ca682325728b9d23579e1efeb1d3f2943d824ea33f2a6cca9b4b12b8d9279996fdf60db726eaade9d57)
(pk 9 32 0x2950a2db348b37538bd7fa0b1c9c5281a08e5c1c57ce56669ce89eaace61b8c8627b7afcd3b88b4a70827836338ca6aa1a9d1abc934c9ecd7fc855371bcc867d869bd12c1d714f70728ed218872a4f37884ff32e392535a1b9e606a9374f5ac9ff9ff133eede9d0941b64de2c676760b01d14e929958530ef451539647a1ad4cb789445ea5d4031fbb7a29d4562f0da652f9e7265adfc6478d4161383148b63fd20dfed68361be64f78af42727ffc56834d84d8c2725bed853f79e1f4da88b8a4cd8fc555e59058bf282722e529f4e0c05fdb4ca512a9ca6a4537e45b794596bcca871e12b4f241bc65791f6f7fd3f79ea3512586b294d4e6e9e5786b1e9b5d0e5954e1a2e5369bccbd4f4a6b79168600cb4afd9c98ca7c48c4280329be62aba4b3db282d923fea7ecfb6ee9b20e9dc641dbc4f12dc46ea569996746efbbf09d7e459022743d1e1f528340305b24529e6b2d4de1bf393ecbf52d379abfd)))))
(br 77
(br 160
(pk 8 24 0x66895c1adc5d84d6ff8033d41ce94c9ea58760efec2c5896374f1dbafff518950c6e468510943d0361188ff9bcae9b7d1ab43895847bca18fda15466b0d6695c9d14c6287933b83849a5aa94abfc6ac4f1dae23da1d840332a149e81884803190ecc686eb94b0a1e62194e80467b838724ef5c25c25614a7d5615a8ae5550d3e2effa624b429b4995e8c934fc99c527b4c53f4411a78f8de7ccea4f2b8deb3e14f9cf44f4b28deaafd8fadc96341e0aa2f3d855ea1a8e6319eb0743cc98d5b250e253794f8c59e56f3)
(br 155
(pk 9 27 0x2f4f289289f7e5f8bdffe31bd9c8392b27d4c17cdaf4355e630253a039d25be067504c96190cffafd3ca71e0631b0ca6b987938a2dd1fe40060064e13c2bc56867a0e06a15689ffee0e40a0792aac1a3909eb45f690649fdd10fa7ea32d895e7a9df35a2d53918841c9d4c5fc0dfceaa435af45ef9a79b9f312ad2a6d9db0a06a71a29273a8ac5a6ea71443c39efe0b5d733af5460d0e1ae1a296e29270e4b29e97f3af22b13d4dc6478bedf964786a74fe7565a28a6d65b78a1d0641bc44f4c9d1079687298ac5c96ba4ee34d87c25c0fd8275312dbd5e33334969fbf2f654b23505e51774cb88b40494693d4b15a88b8036d24e1752a6c1fff9ff0e50d3652a987ddda6350e1f4d92d49acdee367212bcd6f34ca6fc1ad35ffd86f0fbecd6e3672798ad3a9b5bd7ef31e450a495f636a853ff0de4e253374c839d5f8ad729f6eae0a799c9c65922f1f6571a0d8519152587d36c903dcfc76276f44f33eede41ba55521d78ac19a2e670d554f0cf18bb073a59e33cb62b4ea16fcbb3d27b1eaac1e15c94a6ff877d7)
(pk 9 29 0x288ba5d94a32709cb8f8cd7e9b71ade5306d3f923d0fa6d7e26aefb19174bbd2dc4b862d869ad3a3337516998d7e0057fa6c9428c94bff4688d2ba8d7ebda18c9b93adee315d950e4b69a9970f843525c1e3c8dfb0a6642fa61f34d2c0f71afde79a17138a66e01f25a5ed3e381a2729a3c7b435705cb51e64dc3e2d83d7f9a174b15e9c53137f067e514b45e456e3207b8c3e00e55293f1f654f54984c5ebd672a2b331a18ad36324b215b4accb4c7a6c97190d66e36509bfea6f12e6f19617f207a8af68a861f37cd0dc220e4396fe313a7566a21383d361ff2139bca3a65abfaf0ba0d72321a4b15eb90592dd7174e83de6bd43518ada6532d4f13a83d359ad77fd361a6ee306a9b1d6f1784cae07beca85d46c2c94384f0c1f4f3cdff718566f23d7b7ef1aa00abc942d99674ba8dff4557bc89db93261251532c04013765573cc1ec6f53374b07c2f9496f2798be9c006b6206753227538ca47854d54544a13808df6f07c1e798617d114c56abc62d986aa185d5c577e21e1371693afc0f2b92c554403f65fa749dc279ad700a8cdc545eaf4553aab43d39f)))
(br 160
(pk 6 21 0x14499de79ec392d253fe2b52804f330a59ff00d3142a0a7a0f98c59504bc6acbe0034f5a79897ed0fa38fa7b1a3a68c9d3ff0a6f0c73ac7ec298a7a07a8f54c92e27ae95310562c0fe3)
(br 135
(pk 8 31 0x1d24105679abae74c0f16d943103d06cb6393823af8e9c237af45e2db2ae4679497c5ea3a99078cb9868c0b8a86147ca6e07a1e6990a6d31189c02b5d84ba0cbfcb7d8bd468a32866e25f23091d79fc1f04fcce0174ba51723396728cc27ba1883ed6326e2bcf55e5b556295a45a237079fcd3719be5af5e22d2ffa1a7146ae3cb2f8bca65a00d1d8e379505b5bd4d5c5ec71bcf371afd85a62503cff4e29b3931d98ae65f1a7a1d3c6ce53f79eff86241fecc264f3371495dc70d55af46f1759d5)
(br 86
(pk 7 21 0xcd078d19e9d5bd7e25298b91e521a9e148da22933feb3914b190ee8a63159ad33587c97ab49f5ac53e21395eb44c7998f8c452d58ea32cae93fef72440e196af5f3164c070d4834b628f3e327f89fe8ae355538bade2129d2293993079171c2d2f665e18cb93d7c318bcb94e5)
(br 145
(pk 8 26 0x10f945ee375caf9a0d8a0355e8d0a6eeed295215cbd2c77d89466f61643736d76114db80bcd0d17a2b2d1eebd19d0edff03c16ca5292d6f3cd7e2b718959da3c4632fb61371f38c8f875e0d2bafd844e6607d6c966e5a55e5f47894bf23130b6a61a250fb09bd39f666c353afd1e25e584a272b75dc60b09d4d9400a7aa207ae5f64e52afc56e30756f4d84e9625a9abfd)
(pk 9 28 0x3293a1b354548bc5572ffa744142e4745151927a7a41a25fb76d2ff83c876f0be121e6c832d43b18ae87e313cc7ebec3f601e2b8ba97dbe6876596abc5ec24e5a98d15949ee31ace427515fe98b64f1509b2b8d84879aa614c9da6864b5159eebb8d6f07eaafc6acacbf1bb694c5ff66a086baea715a88ba741ed379894592a868475f92d8fd9a2b9687b240797a7a5334fae2c8981abfb521cb24a6ce4f322d6f4eb8dd77cc565aad3d2c613a9f28dcba3a894ca1fed84cb63faa0d74aa7176506b3416332728ca54cbba628b4d8fcb26985b8e0cac83130699544679bfdb8c6ea645afc3969c304f150d3af9ad097ae9e9194f0625517fca68a7b71bec01b3920de611c5337b79f66790da69ec39edff7d8a903d329849b8492cddc3e0b19e334da9cf3523719bd24b1709eea6c1679b241e33b1b54ffa79a71e06aed147b58d77e55399c9d6928f5d5fe88aeb968ad95a653f9a18944e57c7)))))))
(br 221
(br 77
(br 155
(br 119
(pk 9 34 0x13a35f601a060e8cf0584d316729ea1c3b4eedb8d3f298ad3eb7a8c1db6dff1f1a64e960d9b36efcdb2e0976d450e98876e315a153ab7a6ca61f2a0deb035b48d5a7fff5bc56bf5cbed444edc4db8d73b67fc95a685298dfec86a37182c56eb25adeb57ef30850179e7f35b23ae46604a7e344a9b0f84ea652bafc83445a2dd5a9024e4c019d06e9a14a66472571ade4f47c01a31ae179f82c51db12adea36eac9f8ff93cdf82ddb1b4e66866a6e42e2640b4c54391733c20ea2bf5ca8cfede6c3bb97f37752c3b8cc544bf3d066b05a2afd0afb3cf40e990642cf6e84b36ebca7b3fe20ee30fbac668a2b3ff365af4572250f7e547b65ca594a0b36f4ca685eb995a6e364a287d72f29b5183a2b34d3a0d251aefb273ca948cebf53ade538f0f31f009ad15f34d949a3f24a6a620b03c259d09e1c9bfb15b8d6f5f94aa322b71725d5)
(br 117
(pk 8 21 0xe3758a9798d4986792de7ae58688a73b0ef9a875ec178da6ba2a9d857e03999ac5bf227bf8b67e718b4a7ad9af55bda6b91ae2a53539ac4e5b8f23c5a36b34a6b95b519b0bed694d65e8abd31d996e76ac51ae36845026335af6c60e9f94a8a1ca4caaf5e7b360c17956994c8eae50ebd90b1580de7a0e7c34c052de79149f7b23a073e2e1178ff4e852d90a5c47514bfb6a2a66138bd3a35cfe6e5)
(br 118
(pk 8 26 0x1361f00bcc3b178a8cd5ef2a3068b9ed720d4dae4b5c67a6f349652d12d84b0a6dffc15059ae2f4da1b3b5d5b435cd57b36d44f9ffc962aeb5a43c0887c0714f218a892fa81bb78426cd56b95b695c8a8cc4efad10d6e0d128c8cf02f4c3b61429bae53c9d276150c32e4c1659f6b8e4d3ca24ab9e303b32e36983e9633c8e190faf6c29b6762d4b9f85d44a234dda64f42d394ea61ec42c55c82c35d176fd4966e2e05c322f581b16e94c03a2d020f)
(br 94
(pk 0 0 0x0)
(br 111
(br 82
(pk 6 23 0x75a1fe2368a7f49b23a8c839eae4c7a99137ddc7ad1cd25aa8720da738ce3bfc23cf7261cb08bc631325a9d3c7ab6f8cb802cd5393c23c53cfd3308bdbca21adc1defd71b3)
(br 46
(pk 8 28 0xca7c6a19eb5391ebff521939470bc5a643e8ed93cc6d30eca53ccdd594a3dbd49554d31f6123e8d14b623dc9b0196d14d663788d7bf4fc5af0f8c69dfa2d789f6f14a581a02a2c24e43c2635d15bfd9b62f6690725a2a7cdc276e37a9523c5e17b6c8541cdc45f898c0908c3457cd3f6600379e34555e13096aade61a3374fc5c86965b29f8c7219517196d7e5f8953d4e272ff08b90f4c251c8b5d0d8468728aeb2969bcf0bce4d141d09b4e420995479212523efc8f1f2d9ff27db30a884de793d3f5fa2b4c7562adf69)
(pk 8 28 0xd31a16b94e51e8a1898d3109809a747b6154b147b64b5dc221e355eaaa7e34fc726986990956cdb15a27fcc24a3e4089d8c24b6f309bb4efc0d726c24fe9c32c3d65b6993f9f309785148ffafcc8a9ff1f4fd4e254fc2a1fa97eb781312cac056f294b63db268a3745175d06235ea5b4fd4e4b5c7c255be884a6d8e4965b5fa7e1f456d2a49c2f3ae3c3de12da8d3f150fabd0aaabd36d45c65ed50fa17c49643d34536cd5a621d9c61bf338efc393878943e41d3f4c43b457fcc6a24b374f0188d5587b4d0a9fafc3b272fd444786f52926c894a5b19e03be6c8ea34fdd61f09544cb4c1c54a1a6e9e51c227a585f548f5271441d47c40c4ef312e895a61d94a5b6108e0b450e79394614758fdfa9219b9e3544f6ffb)))
(pk 9 50 0x8790609ca745c1bfebf23b0f1170cea5a41d15edbd4f34e876ffade1f4fd36a72d20e93d725b41aa9a86a64c8eadaa73de2857fd316c91104411e183073bbf804260dbd8f2581e3ab0940f1dc4e2e4b0f84de5c582655878d568325b99dfd921acd0fb2ada0103ef66e3fb18da47d1d02a22a023660493c1d5b56481efeff8dabd51d4454dc5582b449e27d5295c67594a657a4327102df3427530cfa9ea6f4e7937190894e774d9071d5aaad899780d2cccc789d85943b4331bf8a92ebc8f5b49ed01a149b3b9babde2e67178da6351c5599b44557aa4668a89a3ee99a0714b5944ff3e36c1e03c53fcc5687c2b1838c97a0ce3a4c9ef100b29b94ae98c5496bd8a4dbc9c591d0d7cd925b16c1ea73725a8ae94a7e1f154fb2e7616c35c0f299f364cd6a03633bc4bc85af01f06b36766dc35e87d95a6161f703325f31383c091b4225eca03ee837a24f0786895940904ca6276511a390a32b794d4f1566bd01d3d33))))))
(br 143
(pk 9 30 0xdeb915aea6df6335bf0bd5ff3cc02132da144b2710e8c9690a7ccafc87192b6e4644e2315299481e42f5ce12536dab8a39d2b326cc64e52acdb42f58af7426865c5bd4c324fbab15c9d8607a8d3eb32936fc8cbedb8564dbec622759b8d72cb5e3dfdb6919e2b75d0f5ae79aff61484b637a1572e33ccfbb57a1bca827b68f5bc4e334421dfd6d6bb0ae4ca5566010de9686236035d0bb7277ae8a9b17a3d5e33a61bf5a1c6f69adeed6d89d723e0024e5dc6329d16dd57a287d7a9fae2fb791fc86ae452d6fb63fc78b45ecd8470945bd71bad0c5d06f22d5287f513aae8aaf199b766bffae20ea2272d8cdeaf25e7fde44e461975c6f0ced1975e2b1c8afe432f47865e47f86ed17e3078d031868f21d7af6e33f8b7461f2bee48f830dfad0738f24bd8a634391e1afb51b2d488add46ae5ccf8bd5)
(br 119
(pk 8 24 0x1d6ed6e811289c663ba1e37db0096d0e9d1a1106f148084d36dd6f2d9501b4ee2ee9d7943de98ca19dc49db6d315a620b4ea6d6f5fbed4653f21e6dd49c3027ca860b3cc3ea73e0cf07c4f6d0a5304fd5afc4e008dd6e9c13377992d0cf26fda7925cf9e5fd46199e6003270d25a747161fb97f07c34f625dec4b7095289e8fa1c6a6f07eea8c572974782d6e00b2e29362b460dbd917d20b47a9053b635fc1f1a035fb8b79eddda874f7ec16d268f1b0c7f2e134fd5)
(br 107
(pk 8 29 0x6f068789c6aa637afdb6e319e255c80f28c87df53139c7f6bf65a1e29db12e1318e2e6cdb57c321eaaa31ad38b6265a06be5926a3434fb7195796ae5f7ead32cc7caf09f686f579563c465a41de798642b5ca679bd5f6ffa6ddabf30c30f84c29c56fd601e4ffadeaed7db4c83a6d0ebcdc9f371f4b12c838cde7bfec931953b6cf2dd0c68b86ea4335ef3d0a6b41ae5e22f43b2c4608e8f7fc56535f8deeb5ae1f51abc96860f36f0190c4c5d3c0b91b406db2d1bc7778a058e8aa39f14fcb7c27a712bec4097d379e9b768bd1e4f7586e5)
(pk 9 31 0x22f6986aa9c1bb08d497d68aa5e287655bd9da784c2bde69ea717375d2bf083c011edf6aa6ed36f9507c2aa5215c868c9c8d5e9539bb081fb65782b7426bd2947a9f49343f57909fabdc253ccb0978529d435ebb5680faf7953f5cca2f4332948c8bd75e903c56be7c545d45da277a8a3f5505a294df66bd24d4e9b41ad2a1c6af2cec0f375784e8c4f0ac523a8f17a9d55e72c03ebc0f75e371aa35a05c7b2d942f02f6ca89f8983d7a155781f145c2d2a3e57e14f00faf3272c7168db5a9b15a363917c57a1f1e6462e13aa09c68bd0d4e2e90fa95eab3e5589e1513f2baebf1aa1cbad71289cf376a9d72f50d13dbae83fe45ec73ca7ebc2666329775b6d5e862776a9c64e45a231723e1d57a9973e4fb2d0f1d4a157083c6e1f9f5e84654c69f84c07fabae61a73d56b4dda7a87d72b303c7743d465aeb9b970cd4ec2afca0c898bafc7743a6d3ab91287d3e2f13b4d46cb47f92a8d5b)))))
(br 107
(pk 0 0 0x0)
(br 86
(br 89
(pk 7 23 0x23dbe2a17ba799bb24b6a86b905af66e334f6e2a9f5ed0f16d79c79aa26fdd138890d1eaf05b257abda7ea9f61cb181dc3ecd5abd2e63134127c23a1c503ca2b6a729bc807c552f165)
(br 111
(pk 9 28 0x33d8e5f25b0affdca545510bfed721f519e6f56c201db6530f698f5475aff22cab635e81f36e284c6fc7e330bcab0a76d7eabee7bc2855a94fb8f2f68cdbc2caed11d4e17dbc4ffdcbeb5c264b3731b28a80572bd2da52b33ae146a6e8675e513f088e1a5fdd2e07562ad0f296931905a9c4fc25e2e51f561f5faf42b142e32a70abc215791c678da6b0d8f065d65e7bffc3bfd99314c7c60c9d5867ed44961a7ab0baf1b8f7ffafca50be29566b64af6efd0627cdd627d55ca9f6d7e5ed8ec96722ad9312bed7fade854eef886c3f4bebfc3edf655c820e03f57fae496af656f8d272fcdceb2f3e7ab718bad8311dc276e0e855facd7fa06901be6c96d2c8eb93fe221f2d8de630bd12883adcfa8384f94cb3e4286be87d0f26764bec3122b72170f595e9f43c7cd)
(pk 8 25 0x2794c355455855e87bacbe6da8bb4df34cd8a27de8becd52273af7c13c74f80b05b69762ca72a7755ec74d83ae81208e1d2eefc5f983d17ff55ef705a7ca6aa4e45993078c7516ccbc5c8eb28261d20f37298ce686a9ec2474878c8d4551a89a2a7a1aa3a1aa2b8b412ac8a099a88e14f34cd1a031e334264f798f41370ab2faf0ab4b0ab6d8f795f0c86b8983beac66c547be8476295608ebef562f525509f544f2f371357b089c97e22917dd05d481e160ee278af21357b292cdf1d3f0c194e83d7eaa8143c226dc797c0d4fa265586b665e9f9c584751a79f67cbf29f580fdf23d499af21a5b614ff638b91d65c9)))
(br 119
(br 155
(pk 9 28 0x6b8cec37011b15e7ad7791ba94255f84c96e31384b4e138f803b744cedc63900f8a54f380c2986d141c9b539075aef22a1ba77435ccf2046bcfcf396aa4f0a500bdd576c8e82d36a32586be9a7e9f1b79da8b73ce5a9d0a7927a7e9bbf298a6008d0030eca57b82f6d55a6cb5f9399d99d9a82cbf7ab2719e1acfc75cb6483d4974d320f36aa2727874538d7194dee5287c67a8c96b7afd9611cd69fae4165cba0d7c943c44777915a0d0d144a9b34d7ea715e7653cfc2f0a6ddbd541bf60deb0ba9c79d5a29166b36c2c3b4d8369c1fbf658033e337b8a4b89d3d8739c87be4e9a1ee87be30b959b7f66760bc7e174dbdd45f6a507bf3d46c674fd7298a1496e30ec569d0d174f1b67b672da5443e1a8533b27326e817c6f7113ed74560f92d724676d3a62542afde6324bdbdd6138ad4f2871970fa1c0975b4ee8030d498cf0352fb6f7a20b19a2a14a7d7)
(br 135
(pk 7 36 0x1396dc64b15a1ece53ab7895a63d9e6016d82db6bf69a1e7774e87238a7a7164756cb4468108eb6b1cb4bc9ad0e52a0c0243e826b43c677e532eb2afc9cca33b9f73acf61ff1fdb4142bcc295b2acb84b53b5c86db4e8cf156bfa4cbd9a89714a7a30b9760b7d72dcf4d5)
(br 145
(pk 8 25 0x7bb34a519e5fbfdf6251ab2719b6d3a3d90de6eb06ad8ad6f5f833c045b1ae38b83a061d9760c7263eca0ed4b392e76c66bafff0e50bc609caff5a5ebf71ec651f799ee3451ffb8c7b159e6b7bb54c1fd32e1d7eeb794c56b8b4ca51ecb8cf20bccb68a256dd18ed277fd0a812f96d368279b8da6860b7d8ad3ab7afd4653df0a6fdb69b12b4dbe8b4ece54d7edb4f53a52a9cdbe31ecf379eb5d2166adab96f80e8a5deb4da8c4aed13)
(pk 9 33 0x5f6765dba93ab099d7bda1e6df9336c76279981f5fe31bad89ebf37f717d7f6f40ccb2507d44098a1a93d160c454f09adf4981d40afc4af3d0a5b7ba8fecf775b1c5cd60b5ed49d50ddee134f66a882e18ff888b7b8cbbad4572a3db79e012d8963ccd9b20822dee820623b6854ebacc942b8d6ff72e8a2500e50756dd6f457bf684f6fbe07c51a8eda94f4da75e7ae85696a4c3cc47342f0cbf5b07f7defa60fa28a56ba8803d67fc7d7b22d52d5d2ee387b2e7be5db274ccfb1d9d68ce08f6aff1a0246a25023f93114363f6992c55a8d6b8cc26176eb881f2e022d95a931ed15be414517aa4e13882bf6db8d9c86fba7ed3370ab3536c568f6ee5cf7aa29a309d3851d3408ee45bddc652aa22257dade03ea29ea33d869b8551fbd8dca6d298fe284c04abf67fca56cfffbed951fff71dc23a88ac025bf28763d8aa9c9e0fa0a90eeeb4b0bf1b4df6df1bbcd4c45006247416fbdd55e979e2a74a04a914c1844ebb69d73a08ed60d8153a14165fada5c450d7531d05e48db1aeb295b4b8da3f0f92d3f433cd6f5fb7ee90aed5317d3a6d4176fafb3b552ac522a9957dc0edd2729d160f))))
(br 101
(pk 7 22 0xd76ad43ca80f594c112e4fabdb8776535552bcbc2e665d8308c5e264fc38c395ef1411d7c32bc26f5538a8bc5e3cf72d1557f5c57c304d5fd69f175293f962df5e33138ac776565bdfc8ffafd151fd645862b41bc88c875327e144e5d2ecb0350f0fae23e1d5325750ec79a0599a6a75c471984e262e9fbc9167c74d2a7ce7c36e84e6d45583860f)
(br 89
(pk 8 20 0x5f2d55199c5a1e832f9ba7b2956290536cb0c46558b7d4b53d1e2a82015c94d6f2589d55d7af79194becb2479f23c4caaa77ab6d145f6e4b09b2c5c4e5517d5f3a851984d4e272acc372a2156339f23c041e795798d9dbb5a6c2db5504cbb2c665d9f228dc27557ca747e52d2a9dd6c450791569144c13ed43cdfbaa716cf80b2375d14b6899da7e869b79e9f11a0683546df5ca855daaa2ef31e172ec7a1e828aa72984779419dd97dc3516ae9dc4e873ae1abd7b299db148fca13cd)
(br 143
(pk 8 29 0x662f15aff7fd6f5c93afc543ebae359ea20482cd32893a75f30f93fd5615690e3ccbfb32baa1d9232e5c190c5b75920f48e8ccea87eb855baeed8a1383c65fa42f9290bb2bc8ec9d429496dff0f9588f1a0f0bdf9167d6f3eea90bc6463aef9a0cda36a0ce81a73cbf234f4118710b9674c20feb0ba2f555be15f6b51e632e9bbec27067543d92873b82b8a4fe571be65f1dc5e198f098768753)
(pk 9 33 0xc8558644d92b90fc7a1c11cb0473332e0486166b0be5590e57ae37438a68fcc92da239ab09605150f3ae868b1d5993d35f3044eeb413047db75023afa194b18b5d61315230ee521dfff5e02d92222fc340992666eaf5b447e76b976aa8ee6b40b2cbc1187453ace8798ac7abdeac198f1322c332f75cd6419f311d0286924d7c1e6d85e0b02cd6a4ce2d6ac1d028a876769eba1c9f8b05884a84948b8d771d01cab2938f025f6b57b08e1a8d5b59da1d16184f8f5d0b8bc16bab929c3c4c52ea190f8ead767c1982db66b1abefe65343c36c33ab25150e7721847f22e88b190c1e04c54459dabd3ec91dd0f439d4d68a8f8306d4f4fa7ebabd97b439dc8ebce588ab7a745d72716bd8ae589d020b08f948321a7c8e87c54d6bf65a92f6c8eba2a03b390f8be55cbc976bc86635a2df5643eb841e4719ba357fc070f82b7527233c5d39e01610d73b5ca931ead4a9386eb8470b11506252dbb9216a9431aebd953c1773b5395714cc7abc913055d520c9ef565369d38b8aabc271e4541aeb2c391fd))))))))
(br 230
(br 86
(br 111
(pk 8 27 0x19b7e6d9937ca4048bb684edc1d921f258d5a8d7f876988aa1469c6eb2dff7ecff9281a5ea779eaf0fa7e98b2392c5c4a9d5fbfef30bd5e6e6343c70dbe3429752801322fe921be87c6a4ea7f7cfbf64e66e538df6bf6fb29bfd784ffb838021a6d92b1c23a7e7fcf3bd26706a583fe7fd833f435ff20fc664975c90e757f90ede3692e22707a304b87f64cee30ed6f519d28d5aff4e845f53f5c8e45bd0f8731149f70f0852644a6b5fea33ee15cb8c34230a128dde6648897e2767d9e6315fe1a7dc2b09ddfac6dfda62a31a916356c2bf5bd3ab95fe618ac66d9ff0f8ddf4f)
(pk 8 27 0x6d9c61a96daa9eb91982c3e0895798f2cbd23acbf1d3e0dcd17252edaff51ae87d364b0d4109db83a15d6f12e27895b82eaa5e1a4e0c97af8039404df6254113a8e1bcc79bbd2634fef917ad7fa7ef2822586f3dc6bf5193d745c1687af6b9088cc3eafc251bc805721f150bf35f54e33525e8cd869f6d87641cc3f652bfe4ebf21ce87c548b4eeb173cdf418a788be35d5983c19ada0793fc07c55980f2e4f97ff6141e6678d9a9b13072bf75a0a6c4a3bacdb9be0793966a7231c628512a6d9a9f796f86baca44e3bacfecbd97e62740f759bdf91ecd7da7e1aa37975ef845fd8c407ffcfb6664c6ac078991d65c9))
(br 161
(pk 9 31 0x1688e478b54ffd216768723076da2992c8cfad6b83dcfc4c5a2ab50597e3edbed89591d6b9fd850e0b862ded538b454b8d66ef10d4394a9ee4649c7c18b919fd62e2adda1a865aa9ef4eb4b023a9434fd728519af4dbdfeb85d7ac932ce596b9babc3e1379e9fae6a85ede083ad6594a13db197192c3e9fb2b7c5ab2775ebfcdb98ae53a1dade851584ad3bfa301faa6eaf7a50d4ad771b4c2aaf5ae5292b3b37ccd3a458d705a2a0d0ec72d4262e2bd543ea53a8343a28d74fd725a84dfde2c622b0e5190d553d31e4788e47a3a438056a5c999151f7a551f2a9a996bc8a5e5eac8b5861513058c0796c61923549bd580b84b8ca5242a369995565b662484761295a14908e4f6da66b1eefc1aa4ea8d319591f09a9c5c51895211adc9617dbc8643c6e111e33c977aa4c5f3a1ff3ba922c6f7ec29e8ac6ad3ac6b44ce25258b8ab0bad91d3f5ca17aff44fd7a86830d258bf584d556f230bd2f0d78a5395fe7df5fccdb4cea338c72855bc4297a3c8b676bd31b26da0b25bae6db7d031ae2340ba6ada85318c485520d6d88496975dd6817d98d3070769d2bf6c34962ab7baf060f)
(br 155
(br 197
(pk 9 37 0xba5675d665e2774c7b193262547baec9297fd6f5a1afb0981c97ed865bad207845d91c35a3554f82c6d8c6bde53651aa89876b791fc1cdb0f703da42e8c76c169f179b873d36f1525bc4b0a0c52d06873ffd726e741a0f097a6356a35bd0aaa570c0b45fb62586353ac94da145b6f1b89a1cee158956f43a0f2c860af6d6ae591d549607b250e8510fb7d77074fc3ecbeb1733a52b6badc1d9c8ee6d92a15f6c94384fd443de30b7e795d5e862f11b4568f43c394f42954d612e87fd418c3f6d4e179b2621f1a8322c387b4b13ab6978721f25a7a86830c41e2776fae1311a67ec03cbdbf8c25e98ee8579ef140bac3575364743eaf2c82c4b42cfadf947338394312a75b4ad1a9f719ac7ddd48f8eb1fbf068cf5ed3f6d07e7ab936d3d19f366d87fcade0d128ad0ae335adebfa70943eb79766cdd3d7184bf6b68dfacb57233d2c456471a5fe987d36456b4f4277a8ed499935ae2aebca20ee82d944a1f435f89f98b8a3b9ac9fb6ade2a530e1edea26dbcebe62aeb792061d0bd729d2103b8d45b696d56a9d7e81a629ebade41ddb5be3c9b2e8d1565bd20b2d5b5725cbdd557)
(br 173
(pk 7 20 0x48487c8547b71eba33d3f4ebcf25a143e4e8ae6c862b3ec1e8789de50e1fb780f2e15e993aa7647eb8dbb96989df66379e4b51a0c2515c7e5896c8edbca7180f53c78bb4ca5966e87bf)
(pk 9 24 0x15991712f287c3b5579e9f84a571a98b39439462eaca512a7e7dddb92db487fecffe470aefcffaffac325ce80c2f7fc60bd150c62524ce2b0785c569fdbc179d5be145c970af46b339c9a7e863536138374d37f612aa9dc2fb490709fcf06bfe9b7d92d3f69adeaa5aa75e8f83ea7e315d667649a6d3e2b36f8d6f5f937549714cbd62b93f1aced96f22f6e4d9b8b92ccb8a65a76485ca71a9b26779eeb0bb75704a349641d7b3f5bcfbe390185da61722cda5aa87df66565f927fd6f3dc6a50347c1fdb538a9681f1b153e2d174b15ea9b7c679866d3e7896dcffcdade174ddf837af2767b029a3573b61342aba7c5cdbff87bfb07efc252da73ef2d93e57591d5ebd40c55025a9fc0f0996a583e4ded94e96bf175690bcc519d8fb6f8c1a41c4b6614ddb865cacc4adc270bab9d322e76c9b2536e757e75cc8ee852b32847edf1995190726713bcf27e3e25229947fc97f362ba6e9c869b6e0f9b8b8c89c4a4187dc6539298c4ed0a71df8ee56a5f5)))
(br 143
(pk 9 28 0x3f9b67b4fe7eb5c756dd5bcadec28f599d7fa2b8d7202f3c3ae3dceb73fad74b1b952fe8cebff8debc01321b6a69c99b6ddbab1074b0f6265c2b46aff5308f93170734d2d95465357f90779e9f81ebf718cbfeb7a3d143eaf79bec0bcbad761bf3cdf61f8530efa3cae2f374c481e519a2be69d75f6cdb323cc7c33662b83d7fa145abd45655fe4e03f093a19fb7fddbc67913b4d0d4d15df6079d7328765649af4c621c87adda009729a8507de49d3fda591c838ca7b29a439b30a5bca7e2ec8e5c9997227196db8e407ea2d25949b7e49d4184467b793920e3bffd7f98c1de791f80c1e79d3429ff272d79b150c96b8cfdbb92622741e57f2cac0633d033321847e58caf13bfe9bf51e64ef961718f9ebda2436bf5866f77c69962907920364ede78ad863c8f65da51f6a593324f2452c60d30c7a2a153abfeb2be1ceb1fc6a29878d665e0d6d89ef403f087d5e79d1906eb299f8eb2f9f04cbd5)
(pk 8 30 0xb96b80aaa6c66d376bec354614b461f12cba595a56396ada80ade5df612c06a8a5b5d5c45013207cb8680357ad5434645e46747bcf19e9b0b8ad368f45b96519edade0da3768ff4e6d92bd2856fb84bec2967fac1f4fe9bcc788bea8a5f515fac662e009ffb4599f22f93af665d86dc55010d297917a3dd75181ef48cd79ff7d93b2d4ebaf7941812f5a0df756149608f7e799b6980ff537e7e17d99168c3e790fa7e9ce32e1787bc4df873ae1ae8fe05c3455c8047a5fc2b8a5b46d3797a87e3c43aa8adf2aad1a4fb4c962ecbcaebe131de2ed57bd2eb3f85fe44c05347b69b5f87d553f7aade2eba1347ab80fb34f883a59d664c6638453ef55786bef8c1713bd067af7ceb822aebd4fa8d6a29f4b28095)))))
(br 120
(pk 8 24 0x613730cdafc5cf32fffe2a1304c726dfb93f0989ffb62e9e71ce837a9c26c279a6c646cea5bfa1a8166b1b0271c7fc6253539f996f4cf867c6cea0da2cd39c76689fee7cee89eff9d7ec6a1aed358f3a713c26f72e2786636a76f9167cf348b8eb6e8fd6f38ceadf554dadf3b0a0f4b23a8de852d426df0d63d6f05afc611a2e9f94cab8e35c41febdc9c113a97b8c85eb147edd4ec313a5e9ea04424ea2a9f5edf32c82d8ef48cd759337c366d2eb06fffbddc1b351176f0b4fccea5940e7e6fd3917dc20767ad2df5bc1e9d2595306d844245582cb217cd4ff2673265392b3)
(br 111
(pk 9 36 0x520d80edb391bdeecaa2e35fec93a5ffa7a5abd21dafc13e1db4310b3ff1561d8316da7a93b81d05f0fad72379d2aff5fb25161bd33887ff7d9ab0f74fbf0ec029eaff6686a8e14bf3de14a2de7427fda942f5eaeb2e39f6b638d3abf1abdb3aea9be3708dc35e60da70df354cc36f1f32ff179e62a52a622287a3ca7690ef0c24ceb1d73a22db09fb7679e61933bc3ff90d928b1362f6cd59d6cd1a84d6b8aacf0f94ace5665b2cc3e5296c458436141abc942dbc867ba7b096d4eb340c154f110637f9d7c679a990d9ab7b08d5a7729714bb5549e6dafa9c5ca72e30ec16bfd3ab32762b8396d17bf5bc5f29867fdf7946ad8cf7294314f34355e176e179fbed15be20f549c6120e1b0a1dd3c2f8a61a2718e493b14d339ffdb0ee7ded8a6fcf317f0bc65fc78778a7fe1e14e15f6db3cedf67903c936ceb23a64b2cd25a29072670e584de741cadac62fd4e368652cd451788b59bd2da17c323ef4c627a938efc5374638a29593edffa217f48fb2fc935643d7a8a4c6893fd21e3cc4f9411a328a95d2cdb8a6272cfdbfa2900a7546ca770cb6c4ebf51b2fd9f33ce2996199bbe61af0c8f3bf0ccb97bee536fb29bf87acb9a79f)
(pk 7 27 0x550cce3db4d93edae0e79a14bf87a067dfb116a68a265e19df3368cdb42bec111dd4cb6c2df0df2753c8e3279dc4ca7f3069e41665445c66c3edeb013b0740c8b0d656fbad665311c93341a53fadb0cddb5ed7fa08697bd24ff5d23aca4f2eebbd02c77527d17270eb861319c79ac3b5bc4ef4af4f32c94b6d7cc69f))))))))))
(br 134
(br 186
(br 155
(br 111
(br 121
(pk 8 23 0x92f1db6984f451ab239c58d70f5e76dbbd7a79fd8f3c2888e6ae0bac59247234eda271f2480e11d2033bfe62b4995ce2c44b4c44d591c11ba8a51fcf6600e6d64422326ef43b300f39e3b9d259c09594709fbfc599659c44559d26468eb3077751d659fdde644747228fd80d4e6b309f7124e78d53edb90abd77ed8d6434f45f738849db3ecc9cc11a72a8e4116e7cecc6fde3a43de33ceb0706d7a776980e6b5d13cda1dfd25a94fc674a29fce3ef06ddeae5276669)
(pk 9 29 0x1f110246d8f486048db120726d6da16da3b9d21dc7d672b8723b845967155370ef3f27b4fe6179e2169112f698d8ee74b8b06c38daf030777cc096456d3a4394fe8e3988b4d03f393f1b4b2238238c3e2c7d48e606c7d48ee5708e4f719a4e31a5033cc564b06de7732b89c391aaa93cdda61f89f9ab8de751cdc9ec673a43d27c640103d294f8dacdb967a6cb1987c77fb01c26c5fcdcde2f167494b18a4f6ce92274c4e5bef027b99912823eea4de91b47de207d3d54d6f11dfec4e1cbbc1ae36696980f7a0f9854bdd7a27c92635de278d50e375de6f140d873f99692063935d1d669d2cbc58ee049c411b4a0f4595e9e79d07eb4a693a5020881c7ddcbcb36d2e8d2bd4083d01c7735cd336f0aec507738b18366301b49cc48da0fcb21c9ada6f779d4f7a8a1cff10770ee8a33e8e7136dd20da882374d6d3f386a2f614f112e6c6a5241da158fc6f066e337990e4a5340602f3c53f6456daf593b2941f8d737d3004e9514519e63f8936c6d44a903fa385f6f3eefee199d3ff3f3192c394f066dfbcd3517bbeee8b339d15bd0a03a7ed331bdc924b79ef127d9c08e998ddeb5ce6890f90bb625005b656570774489a328bcedcb95))
(pk 9 29 0x323f9e892da6e32f23ab35d8ee8643ca6b4085e3d468aef0baba7d848f1a5669f0092ad60b77895f6c281494391ee604bc8bc7a7ef26be12249bc5ae9acefb1a53eae24a585d4a27fce64172ab3bbd9466c281a38ead313167f9c7df9d49cd025e4f8574c9652acf1444befced302ccd1e85e8c6b4b0be10e292bb4521899b7dfe3748faa10cb52f79d91615143b4d3eb92b9bdb86f47bf86f7cc928717964fe9f5ca2bce58cb969e172b89e5ec2ba256765aa04611748466708e0fd5e3c4f17ac8db2f137907d85369cf07574b3153e6df7852e97f36ddf9647bbc1cbfbce132ba1c79e24aea4eff708b70a66d73546e8f3dd5c5c6aef794fc3e7f25b2d7115a6ecf4e79d720338e7e72ad6d7cd713cf768a2bf79de692f7ec0ff9fc9e4bc15f7a1efe2bc31020f4dcab2d855ac590eecd6ef1b45e7f531e23fcf4705edc6796da69fae5744c40fdd1271172be6f287af53f5267377ad2ad7326354d87c9252f1154363))
(br 165
(br 58
(pk 9 28 0x2cfbd8e7f79cae2f3cf3e178b7ce6b17577f2389fc263ba406893cf78aebb24bce890ef7b1e3e7750f79e8e09f88ae5a545a51c54ee439b5f343de4fe2f65bcf95cc7916f9c5595cde28f0f431fce130ab57478aaf42d81b2d3e133faef7b9962df33a4849622dca2d2485bdf958eba770ef1e7888eb332aee59665e7f3dfc975673e4f87a791cd2455a60ea0ae86796aacbe7db1e92d5f31b416131577f8a1d7419cfe4c1c0759b183b8e22f5feb5040951847439d235c96878b63d960f4dc265779d3c3307c7104b9fea764ed62b22cb1f8d8756bd96c3639615a164aa58d70e9b0ada530b6d63545af119bdde42c2a59493cb73ce2ce551c9ebd35d0f06ee8b4de3c33f4815a4d0e4b0d9d728ddeea73baede557bc2a13cad8ad2a1eba2f13162b4567c5b51e59553b8da0f57419d0e87bd20b3aab87715f2bfa9)
(br 190
(pk 9 27 0x59b34e97a6de70220b1dcab35acd5d0e24e597721d1fde24bf91f7a21d5fc887f9c567c57863f974a50cb2f25838ef7a5be8c521e8b3e743a1fee5d1b5d8b34e227523dc8897de47a1f946b528d6de2c2390ed6f2795dc364186ae32ac97975e72c353dfce3aabcf8db5392d0f1283f4913adeb394a015da7cac526bd2d4d63bbe6b46ba1e1b5da250ecb178d6969e2baeacedb16b4c045e5296d769f2a7b8eef9977438bd0d0f3a8d5761b658afc4e2164a854d60e82c6b95e4424562d494ea1e9f4d9fccb0d0ec63dcc69ebfdf770d7179fcaf4e5d753dc95768794a0da4854c92da6a3138985952f99ad3a5ab1c2603e9e894d89cddc8e8568d481d9dfc4162b2f44c1fa209c3cf7a722524fecb38912cb0e1dcb2a2cb0597735ab854bc1c728d618b67de7b1)
(br 100
(pk 8 28 0x14e0e9dfe211326f99ae1c26a3a3d74b4562c9ee131f1ed462b2db0a1c7be537a7c57e7f976cf3bb81211fab9ac22f107e5b38a8d8fd0e326a3c7a489f9c4a9737609e891f1d924c9733161d4cae91f866c4a73ff4e1440968ace2f38ae0995f1f9e3f772ca6d0e2d2f0268e99554f8cc5475db28e5be769c2e44c6271b856e576851292d7a86aaf2baca12a7aff2aa7f093e5a631560fd76ef589fcab950d77dc1e731778debb279c42287326754f8bcaef38873b99e270931b60b4c721649ea2332b9fd6d025f38779cea64c6b84d47479689c3d)
(br 90
(pk 4 6 0xc72ead326b50fe22db107a7f)
(br 42
(pk 5 13 0x5c61fce40b83f978a06ca862b0989cb5668f)
(br 50
(pk 8 25 0x32647e7774c56f0922277e58de77f89ff2a1d8473bbade08e5f712e2f169a62ffa1ecff193e0e29e1e15f14faf46fe72b1df55ff3fbdcaef3942a822709a1bca8ef17baed7aefba390bda65b0aa787d5546b328fce16847f976d47ee58e5855c7a1eba5d79d6d2cb28ac23abcea2402b787652ac49ef3a1eca11c6f51aaa6da61fc27f047eca35db192c4aa6cb2cb074aea321bc6e872d3ef23fc854572c9ad03767e145bcd62eec9994b76d21f89e24a390fbcc5d57024071bc8eaab2bce2f3f847374305af5de3cf62542f4f045acf387)
(br 250
(pk 7 19 0x36d6854cd0f0e4927f099b6ae6e6d9b8bd0f5d79e18eb3e3b81cacf031dd4701ecccb79d3ef30e207e71091dc56ca86255fe1f7990f12472b33cccb0e2f5d79e62cf10f9b77432796f57f80339fef369a08ee87ef1e2db29c7d4686ea79895a65a8287d0920771)
(pk 9 29 0x40fce220031388d9bbc3e5e8b2221f2f7cf712ce62c770679770fa0a1a8fe7795c45e3b9a971650236d53c2ac50c26f7375838ae930db7b0afb1603a8f06738b40ade390deb2076e23b854af947165e2069fb3a7878226e87b287d36c88add8b2e287acbc9374eb072cc9d9fe0b7ceca1da6c031bd0c3eb8a9dee8783303a059177a1eca8639098efe273fc3790d6a9ee22ba1200f0f74d4fbbc6d10b7a01fc9fc8587035fea13e2cb32da433bef40eb5365ea493fe4b3cb3cea7c894a20766a779ca2d368b4225e5ef62c5a7c597a7716a1ba76c333cab8bd3eef433fa084dd4644111cf9c2b8784d8e81babd7baeca68cdc9fcfbba484726fbc74be435dddd460ec7251c3168f89b1dadadb1ae86b3ee21100fad099241d7ddf6d4244d8b24edd839677536a31b58523f59c1c87e4dc10eef0ac88db1edff5ab16a35d4113bb164a2cd6a07a6193755a57f822bd3bfcc7978b281cdb00e1cf386a7bbca8c751df9ddebbb915aeb0a18f7f3acd7586d7652749464c727aa9fd1ecaef58966ae59d83a88960aff103b33b87db6f3))))))))
(br 145
(pk 7 24 0x1ad75030d87d5de75d9493e678aeb65fb39e6db259765ecb51da66399788696e63016f3a7ea2f7a703f63ab8bcbba8e79e7c1d2f92da65d8b5a77a5475179c7f47bce391987d3edc63f9caf7584a39949)
(br 135
(pk 9 32 0x124756dbc73731ccce9f38046b87b8e7ce7382cedf6155d1b7a5de6dbcef49b872fb1a58e59dd01c6d2dad2c58ea77a59d8e2bafb5be1e3ce6b291b5366e87a4ab8c73cf0574ac38515a922a8700b3b5e8490dae96403e7c77dbbe282c9aaee3968db96867f06c34869f3aea29be38e2fb3ab2cfe5e16525664759daede92da18bdde7f65855baf8ba8500a6d5dc65b1943c55e977aed8e6e1c8bcea7f2ee597df62db3438101940949ad2163a48d95d0c2fb30e692b3f39e745b4ab4f494a195d8ee125b3f8fa1d0f072cb19a8c498a731ae52408fa1cf3b7009fcbf0536fbc205ef3a48e9575a01412daed774c5f77a1a1c690d9fd62c631dcc9c8a2a575dc798b28a29df82db519e741c37f18ad12b37a5022cab8646cc7c279c7c298ac7271661824700950f9b7eebd82d9da19777a5128a5b40debbcbd104a8ad136271611de913a2a1acdead9dbbd02be638925700ac9149d0a1bf8f2cdb61138ac83a24aeefa717d96c62fbfd5)
(br 164
(pk 6 24 0x1217fdbea23309ae89d4e2a03accaa275d53a2a3ce2415396c55677a5515ef639c1de76ee304cddc6492b0d29e53b9962c6cbbb2d)
(br 174
(pk 5 17 0x824762876197ca7ef19a898d62cb17ae87d94b4aed3)
(br 105
(pk 7 23 0x1643dad1bc15e8a6e57b833fd8e3db8505a53b61a96f9ea9b9a68f2d5f09aff17bdc6ba1e9e41cb5954601195177a24ff05e22f2b84dee595dcaaf3c386e6f1c8aa39633dc4784c7d24996a0eacdf665145ea343bce878d5cc4f4b5d)
(pk 9 40 0x3e83f6df1b9a4b6bd43871a31aeca37b105b125b58acffb2abb21e9cebb612e131ae5ee5d09eb48fce94a68f68f4b6c29b43aede916af9fc8f8a1c44c66ba2f1d206c59c55e142b99ebdb891e1fdf4107a28e1494c6f27b66df9c85d316251d3ca7591c9d17a515695e4c5a5e2d1379d74858f0eefe5344ad3db43cae69495202ca253c02b177a92dad6f9fd96f39129f9bc498227e9b8f6d745b8409a7a1de6b32c7299259046e826dc0a8ea566e36563b0bc47daff9c82ef8f0de29ad8e37a3f2c452934b0ad37c8769a965b09928cb6f40dd050e777c8dc47bdb53b19da6b7aff4f1b6f1525632c5ad8c3888f1876320aff4395c56c6769a481f69b7c19cfef752495d8c91d611269c0759b2e16a8aefb5dc378233258bd4e13655d5cb4c720893dca69fc56b438d8986e2516349676ffbbd48ba92826433942be47eca5124ae2f4daeaf44c0f493a60c6b4b8c2a48923b3f84d969d3bb6e35997773))))))))
(br 178
(br 174
(pk 8 37 0xbc47a355dc2467837c7a1f0c96bb196583625f3a394aa37795d724b195da1e2647b448fb31476fe71c5806709f723f4d7aba1f59c8159cdd6c5b6981c52d3ca372b1210ee3cefbb5eaeb2bc982c26e1232a2f75cf5fd2eec779e82195ffdb2587c6f1b65363d3ffa2fd9c167b5983f30dbc699ed04969b05acc6f1c8c2dcacfaf7bd02ddefab60e7ce59fcf11e7b1fe05473cf1358dd81cf9e7ea967731b87b86bacaf3d8e295725869773dd1f05474ff909ed52c96c3652272c02f72ee2f58bcea273f1)
(br 180
(br 160
(pk 7 16 0x2065aef794fb2d461913fedb427db5b8dc6e5441d3c0e158dcf7546bb111d150c3e2e29e3dfd5188fc2b624b23f087baa15619ed46dcc2fb9c8fa7b371d8dfcd1c4f218ff776d5d5513)
(br 111
(pk 9 32 0xf62b471a86a292c17a1b70f8a89b2d044b33ca3d52b93f36a780215d48a804262f14afae8c96a711ee0433c11ea8cef457e305ff3b320bfbd2c703d95199d4ae4a551845a786ea87157058475171d880d892946d5ae3daf6a3810ec693fb1dc6b3ca4791e526e4b639543650eca3bcc3fde2cc69c603e27893c017fc018c9ccae984f2fac58ef3bbea8043b6448a540e167de54073cc26ca6e332943e0d326f14a3d63f44ad8a49e1a33d465cbf96cae0121e9ae9a032f22e5638cd21c214af3b09e66593b3a512591ec6aaa8a44d125a8dc65b59ae913e230a88054833e897947f3b8c0117819f8e18551b7fd16241b86a271611cfea3f12ed98d1e629c20d8d0d7292f23ecc2f2aaacb6e59a882d748aba0d8f517fc046e64b7d1c52ba330ce0dcb0cd52596fbc748f317d9bfe3694b23a6779b819e1a8ec8b2cf3d16128bbb81cbd144ca28769e3ff4ef27816695dc2a2f9f)
(pk 8 24 0x41cee2469bcf3658bd1e011e72be247e38596eb963b8c79c17f0abc572f26b34517b2d1ec7bd1074fd91bb259663e5b034a5190e867e765fd23f2914023ce0cf8b6bb32cffc13cff427468fd32a882aec759804162f6587708545f6ebd19876814f9fc262f47aee3741f200a95ebbc5e4b1a33c646615130f94a38b825f65bcb1cc7f84b6ca9f2ef7445572ecaa24678bc66cb4f)))
(pk 9 38 0x190982aeda748ecea6b1b401a94f593d603b8de2815bcb619ef0c96c9e8178b8d6f05d57b82a4b79d96f17196d3ddea373ffa060071f5570900a8d6f2dffdef7a1ecab7681718bde2a25b7b9cc97672eed3218d13d7795846f1360b3580554395d87faca32a7f2db8d02f15eb4cebb38685995db9bd8466de51aa8af22194f3ad2c86332de8175884b0b4c9f6f00862c2529fc6d38b2b8ccd6a5b8a5ccb63a78c7b01c148d4f5936f599cfc4191b1dca91e2ad3399ac070ede25b59b8c67a7f46431f15c9e8635aa2ce3cae86f9f782254ace9f9786acdc603bbce2ccb0a8c3f443fea4aa59ff47bbcac185c6a49b9fec9556f6f59d661d8d714d11792c161f8a0f8cd548f648ee017a46d06fc5de0b0c8ee73b3ffc32561c7ada64081cd68b7ab50e2deb31bdc62b8f43f2c37e579fe8c76ef1179d6578f2efe4eb0b5bbcedf7ba056f2d8cf05952257a81aab38b3baffe5b79ef4b3b4fd058e5f40d0d3633d2d767f106aab8df2ca35dc00f4d85e67c38d0d67158cd8e9f758d265e97ba2acd6b2d95e5e72bb4cbbb0dd)))
(br 210
(pk 9 28 0x9d0a408e4e6ba2a6b248bd4a9c9ecb072b3f88e7d6076498f44f2b9fcb6bbffaf4e2c1d2c87236bc58ee814eade37f19c6f140aee36d6ace0e4db40cbbbe65f735d93c4fcb24acfe22d52c2c6409749caa2685151793d96b12d2ee2121701ffab58d67248557742ac7c4e259c1c865cf8e1e3d24fe700ec550245ade8af38da3bfd5be21ca7c92aa6e103278f87d9855f998c96f3a1e8163bac29c93bcedcb566798ab8c722f9293db64959c640e78b0a9cdc7b0e46327df27caa8f732b895710ec26ef2ee9f4d856ea2c0b8de45dd7c5dcc6b8948e636b149db5d8b4073cf655c46f758b4aed9e7bca7d7713d6c2f66646115248be66054e637586f6d81de52c570cc0d9c2513f6cbbbac4f5f43cc6b15da7c1747b0b1d764f81759ddf54e2fa4acd156c5bcb71b968dea74793dd630ac4decabd27a9d3e24f5aecc7b6f3be05d6924de053ef26375bf826b3b2ac5366dc785c9546bb2f9469e494ebc977f1008974fb6c9feb3655b02b175965e54e5e1bdc65708a06b62c929f4eb0bac0736f7df4e7e7c9)
(br 214
(pk 7 24 0x2784fdb5bd7144a62d4d36c238435543913eb4734f790ae4fb6a74bc08b3c92ef29c650308fd5af72dd1cdb03967be638a2a62b43959d6f16993ab9af4be7f5d86bc85df69c9e4955f1172a29d294bbcf7193cae3b011fab3d9e5b4f8a873e7)
(br 218
(br 98
(pk 8 28 0x13c225d3d51924ea99d31659db79d7567a6277bdc76e7f8de1caced336c44a7d93e358490c724cfbe15c37ef8fb6a1e1ba1bbe3cea9ebe6bd452fa7d750f79e249c2f93a1ef3b9fee30ec6f09da063481c23cba8db4b276cbebd3fbc93d673779c92aa9df10448d91fdee678dbf6d7239d9e1261cb8c19fb6490e591c6aab6980eb39b73ae7fe720beb5778c3b1517639bbc589cfe59fc58cf307cb7b778b392de3b5fe779bd3e6d9579c254f27b3aaa4927ba663719e77105c44f025dcc3f)
(br 174
(pk 4 5 0x37c6d4e52ef29f7d)
(br 216
(pk 7 25 0x92572aca1af20d98d72a31565437b80e5cb94f2053a654254efa1f291bc2e07436a53e5dcb2ba2f2d0c5d3452494517a9df577c58bbf9288d7bde71d78cc79277b8cd3b617ff930712433bc5cc5367)
(br 90
(pk 7 18 0x38c5d67249cc195bf5682d14f7aae31cf6c93e27fdb8bba7b7de459f8e7c5af127af85ce3dbb10c9f897de5be4f4fb1d150f0cba5d732fb1c55925b6f9b93d140743c4c65f88c8bac58eca09aeefe2256a9)
(pk 9 29 0x3f6715672798498721a1ec95549f0d0a606c45c5b51fd0442f5a56211c6cf381c4fad7495437bc1cf17b8ed8198106c577df76c07553cc395c41fb8cde0bdbe2bb2b7e0424ce971ac4739f79c7353b6aa039b83f67a72242e36efba0bd74b6f9e7c6f9d0078f195ce0f90940182aad4643d3eca7d2a7e6dd1c09e627b98af756121c88fc2d379f2786f1bcaee2425f05bc96c557479f737ef29505a6a327efa74f359cb797557df1262ce9a9f77fcd14772b8bd3d79c0393dd240f93bd64ea16a0edaceb560379e00d316b48b7c48f135c50f2c8fab882fbcbb93c645736d68ca8cbe52061cbe0ddbec7198dad2f0be7c57f259fce22383b2a28953ddb6f9d56731fc4e9794fbbee8dbf101de6162ee274a7c5c771969ba68f675521728e9a7c770477d6f12977207c84af319e7f832a095fbc7b1a3b9d76c4ad359d445a65b12e0fcf379dc61b3785a4e398bdb2c593099fc5eb3b9fe79f8b0112ece5c70240dc46f0e5e769acee7ff)))))
(pk 9 37 0x37faf29f59d556122e23f5c4c698b19da60fd7f817971579db178905bc805728aa3653fb08ca88620c74fea04865f4f43c81bcf9c1db3951bcf610c4be7fb790396575d93b670ccf96727730b6ba33518d50f79d7ae62dcf9bb393cca7656379e6579d7f86b1cb46927d6ea84e6fe40bee2732c98ecca57426f393f39bceb4f34dbfff481491a3f11eb162aac6540aad374e9297d66aa9e081b092d0c6f4eb9d9974fbca04dc34f324bac11ff93e620544e5dff449297de4fea7451ccd22daa6e13898eef393d6249f12cc4eaa6e5f7943c5e4f1c576cb47ac5e7d31c8f2278f699b868abe61261e832f7b4c92bd79d3f66ffb9bad67c943835d637ade810ed446924b08c89f8f4544f632bbbf6d5567e33c5864c0a74695d16b1873679dfe2bb27956193ec9d99d2ffac4a5d627df05392d7882c36b3633ef916de85b94d27985ac9ef93dc93ff0e2fd88e4265747bce05df53e3909340bc4549e490dace1d8de019e76d2f76c0e3e8bd9e9f152bb4d044e1301dff75a8eea3d977))))))
(br 158
(br 170
(br 139
(br 174
(pk 7 21 0x3ce01e19162f40876dcb487da5febb584aab0edc1efc8d722f4fc7b63f2daab6d862ed2d3fa5834a1dbbcfd60c44b08fceb92dcfe082765b7bb6d7601a2ca890ef5a695888c2387792ffce5f80e2209db19e5b70611f5d02a3843dae446bb63f76a0496f26375c9d89414fc67862bfc94ef0477601867692395362430e3c015b0260282418f588634423f38d)
(br 169
(pk 2 1 0x16ddd1)
(br 180
(pk 8 28 0x17600aee8c756c7ee30133394068b94167790732ad825bc69b1ab4d3f7da0c3141c25fad85b5a564b16a8db9df02bbeebb7931dd9c8cd84b6b9259b940690891d74162b5f10f3ee32f34df64b2d98608462464ad1697d110362baf4bdcb29fb1d2481862d373398a718d8cfae7a4dc92b177a0c4c6182fe38d8d06a2f77cd858fe7167e3f930aea7ec7e75fbc0778b31ef4b9f72d106ebf78bdb97fe765158f)
(br 112
(pk 4 9 0x31c3b1c22988622b11bece383)
(br 163
(pk 6 23 0x51123cda7e33d7271dddf8eea32fe622dfbb96675152a42d30ad2c37bb25bae8329574b50730b997e2325107f73d3122d5b1277051e7f)
(br 145
(pk 5 20 0x48b1def848a96fbb891c1690ae947b43120e3c83bae5f3b6184bedff8ee1341)
(pk 9 34 0xceb901dd73a1d94d05ef1401410393ac5f1491f70c48362c7e4583e3004f623de929483baf0cbe2f1efb4362b870da42ba474ebe3f39338c4cbe1abaf6243189d48745803c348845f7874cedff1e08f1d033e4ee49f33ba08beec459b1794d923b8625a439f5ca0a58bb17ce92d6c75f8dd6b15cbdc5f84f36e737d894f7896506cb1c92c59d44a5f5d450674137192c65b38b484dcee3a63c87865897962264f94ce6877cd22005857f887c2a3749bbaecc2910e4e6b941191f2bafdf8c630f50c9dc959e252321c0848b24f31a97d72b15d9f31866774147a423ab78190e9607bef4098d0c5674ac1ab8c5b95753f414091d258ee01c25f1183c7a62eb098bd0e26fc20c394d03625270d742b3e21247ac4bc87d723e2496c9652d1112d048316f44eb7083ad2b09ce1d125b2c4d712bdcb411b740a7ef9ddbf1b967a7c99c66c2477608efce1385bb9df94319684401a37bd8af8232c9076e832fa44e12bf2fee44c77f5b3b4dae5f608eff0c788fa4d0663c52d86614fac5f64534bfe5e0ef7ec229f1b4df65611a197c261121ad4b0c6814fd36dfae908edef2d0b18ec15ed1)))))))
(br 141
(pk 9 39 0x144f98d239358cb3b027ac8336c7a7a812d40e61888be0f588ee1c595fe6349fd4c3b8759109d64c62301f747f3315c4db907c9cc5722f94fc16130d964c6323488c02bb639fdee9b4b12ef4132ec52f04cfe98bdcaff620f9ca00f574b1a3186996f41e8d4268f0da4241c56b4a22fc9d5c82b4a4f28bdf6b618efb00ec7ee255ead1584cbe01fac636e792f1694ce3ac6afb7a57c5e5b627b9339ff1da989eaf6354fd361b41bcf4d479744c4a6b3f933bac8b3723c90123f5afab8c8ba6dee1a3cf7acb28ef6e2cd8a0536321af7a31656c53c8864441d5e90d8c372c98eab86c220f1789d4b231b99aec397600e01e1d8e3258d926352fbfeb4d60796efc239434960ef7ee319dd17db84c87651641e5e65830e61db1df60b7cc8b263ffca4604b06fd5c1b19484261a83378f2a06711b018da5b15bacdc2251bdc8b3771c08c88b5a63455e81e2b998ae54a7d7)
(br 145
(pk 8 30 0x123c4c0ffc7b3cd962c9ef754ac7e4cf04ba465b128a6267196e74645e7dc519825fba9cf8ac10f3e489184fdfac5ffb9ff82fe4fa276c8131c83ef7ef393886f3906eb5764bedc613c1f78f04d95e7454119630dbbb7e534131e102389cb8469d131a08771a890ea68322c99c7729434563b2f75b67f47847d69215c462bc0aab2478c3df9e1a015d92cb2822bad8925640af8c89ca7d7)
(br 169
(pk 2 1 0x1de63)
(br 112
(pk 3 5 0x63aebac5ac62761)
(br 118
(pk 0 0 0x0)
(br 105
(pk 5 15 0x4975964b4962b7db6c4983194fd051e07bfe27)
(br 174
(pk 5 15 0x195f3358f65aa6c5e5a8f4fd460395a03dca6d1e6901f05021337)
(br 177
(pk 7 31 0x46bf0e6532471773a53f74d8e6536ee31dc97fd8e03ad4fd362d534397a91229781ecb119e77e6385eb56cc7e0ef7e834fd37ee18922cb0597c661bba19c10b9232a1ff2ab2ef6470c7dcb629e993ae674becf341a31933efe2d7bc497fb794bf29e1066563c535fa5846dc8b021351)
(pk 9 35 0x24802ffaecee14eff09e92ca8cb6f98d53698e517698957fec4fe30ac4b67f00876ff9b8d91cf838499bdcfeba226fd2417813c61d86717b948dff5a87370585ebb022d530ef373ea30b5eee95c9fe7576252e5cc04b59e6537cd0e352f82f293ef9a1d764b37ff96a8163a7e9bef074265c5acb044ad2de53f96b3e4fdd4fd36cb2ef99971c966e4909bed8c71a8ce82c267f17832fc4d924774fd7211efc2067eefba0d465c494b075d65f15570a37eb608b0757057232f9431078ae1103cc74e93fc785dbf75b0975222306d440940bec3b20eba015a00ffcae7f03c2abecb3e8f0bef505ef142eb7319685e961d80e5d3ac0aff059e6245f3bf2fd4c4bffcf8574df6562481bba74d4c1c5eb471ad65762c98383d0771c22158703c455acb3f95cbb92132592564276ea625c9b2adc81655f2fd948497ec65fc7837f609d63f70584ed1e2ea25b6581e52b1cae9f128561f2963f675259b9240e0e407f98aecb0621c95ff4582168baed7ec74165a3f2a0cfe572584cdc92810ce2e492ce50305b4cbebafb5a828f07546630b72fbe1db))))))))))
(br 178
(br 120
(pk 9 24 0xf722952db4cea52b089d05e78693d544187bf0ec464ce073ac9c59c71fa587752a9a9c5a8e138ea2d30eb23338b6030a52aa2573abcb089facabef141c48d9321c33d675bd2a8a9f3bf51d8f287bc3a0b6cffe4657aaa2ab5099063cdc152fd6f8713e547996a84cfe6e37419d601dd51e19d0e7cd4c8381550757c279e90ebd0d9fc46837963ed0a63b49e8e82333a4fec7f980c5d2c76d9d44ff338b4c58ab3261e8ea19d7ae9a09cf502592f056550ca540bca0cb279570c8d6131ddf75d6d8d4b1bb17a24b64b416108ea86977b4dcba267f1bab9d42b1e14ca8afda5dd5318ca64dd548cfe1bbac780f145fe56dbb5a61af25713ade11ba6c1945b8bd3d870a9cdeef3cb6a2bf259fc266e576dacf4f34887dadb32e7c2727cbfaa3dc55d09edb1899307a35319522c3d8932fd4f2954ff1e7cc6951d7eea06741af909)
(br 180
(pk 8 34 0x2f89fbd0ed32ca6c56aafcc6a3b1d7a2f79d1e8cc828f865299ca7dc6a394a8f5fbce335b375d79ea2015d92cfe137593cc215b3c8fd328db9461856090d553c4f5501d028715655c8946e5e5b51b090d6bbd0651e7cef7f8a09dc6e9a7551862f9a097f0a1c962a4f2fc9e271ffbec4b18338db8078a7789912bacaa32589d0f0c86c7f3999ebcbf371296d055486b49e64af17f9)
(pk 9 38 0x17eef2d30ab8c2062563d8093bdcfe8918d2d1e2559e4ce2f1b9e287a45e67191b1cdc5eb15c9c746fd9c88adcac238321e04a2679e265bf2fa1e810b0957fd628b753289dcc74b29386431b93fbcf827616e2f8f4c261ef09e2f685adf7ebc013211a1d75212cbac75ab938bfeb5c59c9e60144b8de33e456327d225f1790c4c96cb1fd12c2a2868f178264667c8009fde7b7ac772d57b294d6fade0064b6558abde765bc4c62351adf06e3672798c92304eb7ba26f4a37929513a62dbdd5e631a15868c67271294cf317b7c96d3af7bb8d9cdd807772012d478722b245eebd658471efac83b2b8c1fade25192d92cae837e9e5f82b04e47856bc52e209fc72c56bdb2452d7a1bdf299362df1dc23e31075740971d332cfe9f8d436df1dc64aeb16e78af8be7dda5fc12daa37cafb19f79d125727fdd04efbb0dc8fa685838becfebf98dd4d32a2499ca68628f2ba0cc66eea5bc3f1edc65189f589dde747af3ceadcb6ed2bbe6bb2b12937546ee9e1ad32a5f985ee5b678624ceb5d46134115192de565b259220a83f1595dc77f3ed373)))
(br 186
(br 145
(pk 9 31 0xed4a0fdde79a9a3d31a757aa289009724e2d99638c62322f582d3d70e3ba04ea11ce98eedbda428aae19253c444578f178ae5d4872af51e2f3183c47f5845f3788bcc6b943c9c01e5c26aad92ae516b2591d51c5e11318cbc57fdc17234887309ac91e6b45eb244c6fec7b3f7cc8950f3dc9d365ab2cb65f5d3dd5c7f72609f7d2c65276b31e1b8c5b8a00b2d9daf51ea1bcf1ec6ae312a2d100ff7529934751a045e97c5e43ac88fdc87df0db228a79b2cb632a613a8c5ee3f19f0e68bee7f5c96f6ca2452729b2c277bdd32bf94aa36da6dc683764fa09032e83fdc461c9fbd108d0d8c07bfa3c5ef39238421c9159e03a08948cc639a6e893ae940a1e275c4f3088ff1e25f9cbf845e8643fad723ac8d4c2bdb147f39dc2713af05f1c9611a7dc633d7179e0ddca6c771a82ce3df0349757158cf5c71cf31ec1911dcdd98f2137d7c32cb5d4571a3f1f96674beb0ef022456cf75312e8c18e23571d96cb867e72fa1ec883ab88bd151e48a427f4f8ce10b8c94db69d178ee816163ae5bb889eb1dcae4a5dbdd87c4f7612d9d53f5d1a97d0e3bbce4892c4653af49)
(br 135
(br 151
(pk 6 20 0x1bfd6ba2b3200b701bb117b7e3193a271a59f4adf07a3d92c57d6a337488918a9b55115be59242d6f125b1bf62737b8c92512a2a331b2a2dd8b6ea0bc04b6b17b8a7941e1925)
(br 159
(pk 6 25 0x9d875c4ea253cd0f1587265119384e91123728138d5e113cd3f23adc48c308c1b65c7b11bed9c7ee32939908cb9469b57bddc77a78af827230780f2bdb978b1af43245242757)
(pk 9 35 0x22bc47fc96dad40be6116386a5bec1c8c48c394c3991d18ac74a48844025a9de3168b4961e43a8d88ffee7b8f348b094a757cd7b6d8d502c8a1ca65c12ad5916ac6f4a3309294abb7ba935caf4667e3fe5912c28758a8c83aedeecb0885e8938c60f06c0dd796f0978e2d02352cb255c7f04aa2b41dc397291f71ecf31654a193cbb62d351ae7e6553166f4b500b1fac7fd620b615d96d125c22749d5f329a1c9117a0596f49fc0f5f38defbe2289d8adf7ba8cf3123a43c6cb03c4f84aeb5d2c23091f28c6fe1143d9dac45cb2db192594e6d0cb90bd9278fcd122472fb7e74465322c0da37623588a05b658b1a261caf10fafb1274d9c69b75a050d9d8be281e327f3ab2cc7648d259119fc5e912bb709b5763804b86c6f12a36fa192cbe2ddd8b2640f4517dd0b8918cca6891c4f315a0422bd43cc2bbb1486bc5c2fdb2f91d196591471cea88d467ad70ae42a329b7cdde23669278e4b1226489c9dae483891cb2b40f037762f5796896ebacc3ee2fa294c678cb09e2b403bdc569118e1c6fd6ba2f3ac30c98ed02251cc8b7bad3aa8d8fc79a9bcf5749)))
(br 141
(pk 8 35 0x2bcb943c83aff719aaff58c7721b7880e331a45fc90ee2611ec4bb00b276f157fa49627c5478beb1ef63962c79b2ec5f8f7f5d21c9d1359e00d789c695d47979d621d8d0d6f7a6bc569d236e79d62231398dff1793ea8c683857a05f5fefff5ad763b7fe613c123e6ceb130d9f353006eb7650795eb4209054aa241c36dc4e299a536336ff5a1ec90996b0b2aaab9856c32e621b2aaad757e14fc0798db93c6573ee7b9282609f9d7aba2303cef3197d690ea9e703ffe375cbdd3d3655438f3bdac5f03d5c362c954653f1399fe501b1fae4b600cc75e91d59acae3ff7fbae8add6078feaa87a32fe52e01e0eec633625a19df18d0eb3fce3df5a244ef5ab96c874efb865de5a82f7bd12aa95)
(br 120
(pk 5 17 0x77c1526038d4b6b94db6d5c874f150af5954557c7307b67854ac4fdf28def848753)
(br 151
(pk 6 34 0x43fdd929d22dc7407457ccea7ba44f78f43a7eb890fbe6432be19bb1eca505667ce195ee584d13d62f51844960476d1e133cec68a3bc0569228200efb72c6a95c92f1)
(br 160
(pk 8 35 0x3c589e63a39d4276b1a4e658c3827a39790f0384c911bc78c6f3b24f1c81a98bfde3e6c92443b6e4618fdedde71aecece62f8a7f44895be79c4a48972f833ada8d73bdac4ea3b8e80e9fbcf51f7454395ca619c7b1d711ecf329402bb6fa439409cc9b8c7717924beb1f998c75f3d78ea914da1cae7312b7d04645e18649719bce0179eba8f2d4166bf763a42ef457ccea2743a7e2f4daedbe821324de8b1c70ee51255a15c7a2bbde721f0c0ef3a039747a0a18bd96f3be6909ad8ea3ca2bcdecf750f175f8f0e57db2ed0cb5c67379edf44af4fe534b)
(pk 9 38 0x174275931c4f322dbea31c86f3fb3d0403929e787af20e110f4384d7b3fd78ad46bac28a5a2312b1c323cd21fc9fb65b94f1603e48491ca585164c6a4baf2dbd36cc9e20661e92ca59ee333ffdcc2dc38e255572920125b1ee2b43292d5614da8967a49bd187765871ee24b186c49f3f8998b44cfe5714683e28f7ba88c8ccfe1337ef01b56acf635c46f3be25715bbc7617ab54686389dd129d2b8772b2ad9e5b128cc2279caf3f4d92c5e133752876a2015dbdd7b1ab1f92cdcb50594a9fa08ccbea34dbe68f658bcb2f3a189d4938acf3aa1ddfe3745918cd7ee86f38bc1ce5a1c166ee5b19ae95ce31d9ff6cb81f95ef36515a98924f1abcf4129402b92dbbc7bad24e15da1e53190b12eef2ee4812cec668212d1cd636a044677dea285e3c5ef394de9638b69feef99d50ebb0bbfe52b92dcc2d89fef9431dbbcc5634b2423bdce633769101ac1af0596cbec232331a42776789032eaaccb2bdbc1fd5103cb72652527)))))))
(br 86
(pk 0 0 0x0)
(br 210
(br 66
(pk 7 21 0x34fae0c75fde7579df7902f8c9e18b4d0233d76445cf23bdb10f4c432daf22d976ced11d4a69d1bfe6dcf9955e8f0988d679b7d738ffe79f58dbaf769de4dbbeecb5be57eb8dfc46486632e78cfa1e348afe49c6d9bf5c1e4889153)
(br 120
(pk 6 14 0x5dc23ab69d30e5b6eb40851ed2063dd4ae9f655d3264f55a645be6bfdd6799cd3adf6d8cf5c9253)
(pk 9 27 0x27cbadd845779ed652deedaf79e4fad8ebb0a9b2aff5cbcc17ed8f2eea8b7c0bb4c89b812721b2a78a852a8b0a5a1e49d93c922a6eca112de57614c5cf93e20e7d842e4927b9bc9dceaeb84605f324724c90a553ba48b0aa83393e48bce875e15cf64e58bfe712de815be2cbaed278aae4271c8e627591d7ae39c32d579e73a6312cfe126ec962757d176947c93f546e4fa4aabaf14aa4979f382e279fca4dc3279e4a6ebb996257c46e5c917e24eb09bbb7243918fae4f9a49e8f3b46427e47b5d05e75151e74a4cebabb769932784d5ee617f989f09b9d9e1cf27fe27a44eba9992548c4b13ec68624976dc962f47907549e5df8ce8c63b2efb45ded750dcbf5c58cfb0d793fe45a8bb792253e30548c4fcea4b83833a6ce6864f0eea675e04910e44fbe146465722d7cfa8925851e64cfa7eca731939347b2c5e759d1bd897692b3fc5d72949eed3ae7317a3d9465e49223f610e5023dc322c18e7db9390354a7a665324a8762d4923c87022a2f79d3eb159edfaf27cdcb86f5e9e71f5c27f3b614bda61af00a24533da7c54db4eb71d4c89c557ff233cc23dfeb)))
(pk 9 32 0x339eb80ae40182a275d278c9effd7aeb2d943465a636db93c6d1dc543b23f1b7549cca5dda76f932de2dcce31337c1e6df9c4fc5171dfe4f2ab3eca4f871c1c953b0c3a6f95d872d43b39a1af6a4c9eb3c8b1c5932eaaa7e06455262e82d376938147f16de038673a68b847519ce7a117a6c19e6e83c6d21c839f03c0d2fe46d3509de7ae79f39185af3eef3caaa39f098a9741e658a551a0daf156bdb845ad4f1b8bf5cf207f6bce27348231286bae4e490275beeffbe63343cb634a0d3e2fe50ef962d8d8f3a24189970bb73c9e49f4c5a6efe75cdd3cfff9cf732ad75de73f93d5e2ae7e26da09d7ed7796b293d5436ace47b6363bb4925717bae8f3aa89561ca24a798c69e0c4f76f3288892f103bb7ae303e4492d0d3dde3553d7cc871d9224618c94e6b63c7393ce744f27729901c11ca0320d54d895d76392427b65c31f9d33ca1c26a62d2a7b8dfaa87a7af3a89b702f3dda733cc34924f78e994ebcef6e589eedf12a29b9256892516f5e370ef02ef455f059026423377f0cabe8cd35332b6d5c0122d7f98fe25305dd092b554bc79a467f254d))))))
(br 118
(br 170
(br 139
(br 174
(pk 8 25 0xb3c75192c8ce23f647319c722ce4ecb6bd8ad725a25acd863d03567120d5ac718f7db62b04ab744664748b1a475ead9d83ac77fc662b11a19ecbfd3affa4417de61259650fc88908c07bc96bb1218f6762f5dbfeb325b1d72335b2d20d1d79e9c5a53e3a3d0ddaef40fa41a048d8f2da7b05969854e983ae40b35c25489cc5b79c7c963181fda594330d9ca7f488f7b7c8d81dd38d776a1a27dc0d8f4c6c720f78ac834546860d8324576f779cd0ff8d1d922c2bb06919907b4e9cc4a12a748cb30e8ac23b90fbd247f9c66b6c2cec5e07b0fe98e5a2d86c22f42a6d4465ee1b7d59ec43d921df2cf7fae5e74e90e6db62515a8b7)
(br 180
(pk 8 19 0x1a718986f2635d8577d440b49125ac57c6067f38b5b12f65d96c5433e39e763d388f868af4b2281948da9ebe66379d92b436177c655050379d44e386c716a49f4c9de895b20d382574c791e348a84931f42f5a1f1aea2c25b2490715054ebbe338db453dd8936201150f8ac65dedc320d24929e9188933afacd28d891e692f964b520c538ce3458d2b4878e22db9061c079581)
(br 210
(pk 7 28 0x77d9e86fa2a5977a0652c708967c56facd4cbb2301fd35069d0ca3dda2a45b8c536f93b0b3c33a77bc36e94ef11dc41f4daecbedf5391636a0cf98c6c4a74ce02e9e145dd3a0691129c69d4908e24372581)
(br 204
(pk 9 32 0x6101283230897d92f1611d9836e9b3a7ab6a6fc0c3a6283cef190cedc3117e247935aff88cf3198d22bc92454e9448458e4fc6f9c331cd69e6b17fde744fd20859b7b3beac4ef7342a1d92637c3c6b92486c7ff8c6959e90ae4e6850c513763b0bbb3a1c48e8a32016ecec22416686d7601677de891be15e80234f3a2fda303b19aeccb2436718d0decefa467d59fc59ace34912c780efd3fe3536cede4d60caf40fe31abdcd71e77e39ff6f9537e8d3f5cb4c1a1dc10b5e316c4b1c462477ba7ed3647126c2253bdcc33761a5256c11891ccd8f3989577c682c7091d24a359f406008070c24271cda09d2acc696e491aa15a6c939d9c54343144a1d3d811c7f48f56a3d05026e2f03ccd0b156c7588deee899a7fd716e00d72fa966144891c0f2cbdcb633da38c870584b64b6e0df9c30f1d9c16fbba42012da0bff76b93c929e71da89cd0a18be91f904b673429222a230c43512f38e4e324ac49142b4c4ac2b93996d7659e8dff0c512431afaa27b)
(pk 8 31 0x79835735301a65f48dee19a2530f85a535cbc59907a637b88c8f832c80fdf15618ebc9939a7ef16357b98c85a2dfef3df1f8ffe7fce6d33d8cd3994ab90f9258403c7710c8362ce47061f247bc5b356697c5e5922fb9258ec21b7603dbe894b11253a1d07de40dd92cb2cd29ffd6724c100f09c949c6c62f00aeffe4ce5463ffcc7a3da20d0a1b06ca94ffeedb1167298d4be0128a0f378c96c7416faec2d41676bd3277fba8deacbefa2ac53593ff62bb1a99a9611638d1ec930c32c71529d4f9c1f27f4471433e96ce8363bca42231b422196316b6243874f5478c6303dd299ca4ec41f4064ce794f522048f0de46d2931ffeab17f7c8a1b77e9cb151348ffa9bcc87e724b70ca9d14f340dda6b25a157f94d036625)))))
(br 141
(pk 8 24 0x16d3d2115e8ad7b19224be6836df2a450b21ab99a0d57810ae5d1efb9c6bd330ccae463a4f720e6b7eda2578b258f6232b96666815a15192fb7def621d7d22ed3add139a87d685516f8da5dc186d02b2296e2f231cbebfc7d71192d4cd89518d0c8585404b6435d9710e2fb84689373321c5f5319bddbf6216d1b9a811194c7b225641bc73dc04b66fd8ad1c6198711f895fe2ac694a852dac447f587d458edc1f412a79c9298351455926e5363a8fbabffc570f62edf07c696c2ad5eda0b11f8dc3e0b811bd899aeb39a08c82d152c57f70b868573d8f9ccb60d4b5a333ac966e460d252705ec72d456547a46c8b0c35b3192faf6f164581155197b2e0dacc450cfd6b39a45f70bf76a66685855d7620f)
(br 113
(pk 0 0 0x0)
(br 166
(pk 5 18 0x10cdc87bb2ed671b2ee2b70d65ae5d65c9741ef3bd76579a48a8ffcae4953b7d66777)
(br 143
(br 96
(pk 8 22 0xbdae90bb62b87dc26cedf1b46d0db63e9c61c8f52456dc5ea2c680d88bd31e4e45116ba365e965e986b43888f47d36368adbef76db71bace368131ef16271efbc352189dbdd827b3a153a6eef724bc5af575de87c71149c6f3a2edb3bd6bcb1d7645a1cd2139c6908a2653a29ade6cbdf73ff0a0e2360ea06efaac1bc9259712e51490d69d9c0595e3c4ed393a563a7593b6bb8302f3881e0f50e361f63acef72590fbe8a54f759ca24e1c55cb3a8966743889d6121cbffbebb1d38e4915e1e081b3adb633b3969b83a7e1f150935c44181e3693070faab09df1ae20ce818c4491a567bcf5e81eaac6d471888dabd03c6d5a65b1a1dbcb229d852777c193779e279d6f92c0f7076996c3e1d9970a2ac9b383113a7ec8b7cac49c7b3)
(pk 9 30 0x1df0674f3976476f8542cae17c33cf4677a1ad32d041a0890c4434c867ef07a0e81208e4867d2067f38da6d8597caf1e2ce3c6d1d89233769e82bc7a4b58309ef1b53d8a44b2d8448d128d157ff8b1d6ea48b593af983c86ef872899082c3de19c1786707d9db9de23d3886a1445b65392453d1a5f307ab4bb28b6c7b35a2aefbc8a91152b05d38bbcae0f56bc59d576078d219cb859c5fbdd6e90d20f7fd0d66bd088e9c91b53dc7e305608748ae3dc72b8dd0d6a598e6e2b515d912b6c8ea3270d8540ddbef38e3d11f98723823678499152c0f6ab0e3ff36cd79607abe2f19e6186bd0be88556cef2e27274efdb1137a6e5908e17526bd0fb99c3423deeb244e251a940cf9c31487ab40cf7c5079de368db6e36277fc2281a1bc5e3955947b641ce81ef166ff793b1409277a81a1c78ef5a86c724516ccef479c6188ddde7173397b2a195f8a524c2d4a99e0db1ee3583833964d681a2d981fb371d183613c5d390d22ff160a498d1b291673b67277ac9d5feff93ad0b587f3836ae7fd1e59b7861bb6f8d0359bcef16577fd0f1c764489c6d43916f981e352fb6c49c70fa09e637ef5dbfe866b06e7ac76d))
(pk 8 27 0x23fdcd641419def2596e24efc9d88f1fb88ac7b1df0564ba6b972d444f7d385cccbbe79b6924e9246d5c1b749876c3e1a33075963df7bce0f8d8b7ff3a5e79cc096472c82d4497f407f8dee41ca54fd362e5bdb35bcf39b7d454effa0bd25f8f447b2d91c83fff786cef811aef392de78ccc8812067469ef024c67517c762b23c3390236368bfb635c816b219188646815fedf47be917d6492336e47867deffaccb2326f8e1043efaffa3d3ac7aef7891cb25a8d73597c961f63d177fc3eb3965ee829b1aef4aeb276df816ec779e332708fdb49bb))))))
(br 166
(br 136
(pk 4 10 0x175aa6fd24d179ce6df4301c4eb3)
(br 113
(pk 5 14 0x43952ff6ace33058472d79caeeb24bebbd6f)
(br 192
(pk 7 20 0x15c5d7227b0cdc662a57ed04fed07d3f6e490d66be4351735e6871e30045ca976edba1b93ebd22435aba86367d115579230340844e929778aeb3d925ab71c5728b2b0aeaf751d43f6457a3af18a53c2b14cdb32cc72273495e0f6face87)
(pk 9 27 0x1f93b9abc313dc245e741c3e8a861d8f63786279967e33396f9a07b7d4e0884e0f14e4e3240b7150d796ff79f327ffd3d3a83faf15c03fff5ee910fff139e43fed29534078637657b8ce33d94aaeac9e87e4f24eda63ac3fed22f4d1d576e6672d35fe73193bb83f71a2d84b63485c3d8bb703dd637f25dd3b1cb4ef5734c513d957f40159b84b1cb4aea52cc66abc02eac6700c272329f967e4b333c1ff2638e114e6e3884502c7614f6bcbe348c966e6ba08f5b343f3cad939e6df1bebfdc679fccbe32eb01fe5724583f77a05d359a5b17c90fbe4271cdff1da7ece4b6bfc81e98b7559bbe689772ea7dc93cd0207969da55be09f83de63d6988f08ea8bf4ffa7915668f69c8a53d3486235093cdbe34b27bc079540d78c46e8f70f69ed5ea72d83d87fe49c64b37697063763223f793cf5b1f9393cb77f8a977c67fce207ece5035fee35343d87bbb7ff4c1ec44e97cd3d155fee345b228124ec0f3b5e6c92ef7c2717248c93c5591793599e6df4ce073b55e912b))))
(br 113
(pk 7 32 0x1b60076d7bb8e546c2a232bfc560ad8cb49ec7aa5df62c39e2f14d3ef8ded339835869212623f0ed6728fd37c1e107dfb67b0a68ac1e5dc31382ca4b46e5ce6f7178af684f1391ddf34a0481f8852236381e5a8f6ed59f7ce6eb1705a05f5e23657)
(br 182
(br 136
(pk 6 19 0x2e20b49779eef21d05a8c975e2b5bc5fbb0e514ef3306d69e69ecc77a9bff06d77da20724a9cc9e27)
(br 96
(pk 7 23 0x5f2e507c69eb279a66d9c56233bd5c6eb54e55ed1285f5d8c2dfbfc96fcd2d11e49b7150e0d192cf6c165b612d24a2aec4e73538acaeed1b00671140c933a735db260384f670dc8e8894db2b86336ccabb6d1f9cdff0ae718701ccd2b1c8a93ce929)
(br 206
(pk 6 19 0x3bc9fc7b75fde078ac37f22b1b1196b08622a4b01ec26d8c5e4d67a3d08e57aa03eed0e2514d4f01ef239039b7d655ed)
(pk 9 31 0x4488f3bc6f13e53168bc6d3336aac25032d038a93a462b3cce629bda4f5c423bb7584e007767684607e68f3eeea84f3f1ff03c0e98b713dd74603fdceb11e11b81fde2a03e9c290038f40f5c8d66f91c9f34959c2bfdc6a8d15a65a2a01f349271a7aa8ad4d3983903492bbf28a0b4fd46c24b232d38dcc4e4f3cc0f1515aadbc534171235356705b1cc88f5722b5357103dbaed8496272ff99d2ec5aa786bcf2d9f4a9b69bdc55d671d52d47a57c48ac4e06aa8e465a6eb27d84857376d8c01ddfc610cad84924f510dc8c5e5f64bd36f08cf3cad04b73aa735d7a28cc56edb600e4e1aadbdebb1a5927980e6b4563bcfc62711bcf15b3c0795857031c70cda922b3e684e03db60d24b080fedf989c271cd9e1395a09ac03d38464a48ace8a77ad15890c607bb47cd76db5de364a848d22133ad47e64c19c9db79dbe2c2381d9e1195923c1c59ecf53aa89c5681f931b692b3b98360bd6fcd45053169adeb3ae4c624d78aa9c6d49e8f4e6ed0e44e25245612f3a062b53444bbc46818725753a9aed614f57631db903bb584872db19e188e26dc782cd65a55f1773bda4eab8236fdf678ac4fe46db3))))
(br 136
(pk 6 16 0x106ab0ae80234b64b199ba9d142aa0fbc8712f494a5b2a975376ceaf38eb764321f7f963)
(pk 9 27 0x553b74d36f3a8876731b97fc7819c7ce60fe473b6a91ea591ff447b9afa9bf3c67aced3b55cb8e99f8bc3e81e3d2d7c82bf6a7e73eb7d0fd4e1b70ea81e6e73795176d78561c8562f584b54e7897ec317759191e85d5e461c9f40edc8b042b11e39841fcd17dbbdce6335781e0ee2f685346f159c4b680e0dfdaf3c5e39d7bc08cb876faa680faf8336c1a37e73b7cb18562e8bc36296b71c4ae82f3bc8073af6a3de2cd208fb67e46c26b6d9b93393fc0b0ce5b03c5e55a75d0d87676972b08e08fa57e775793ed163adb7681047ab6f70fa6d44d7de3363b703fb68534cbb1ffa5bd3a340787e4dd181bb63b06f95ff9a0d4495dee862379382733cbe9ccb7673c91eedbc9872632d4519a7e731183e668dfa2b6980faa41bbf3c7305d3886cee04ef0caee3ea968bd458ec203d8ec2dc36371bc796de7b3807d9e09678ec6fe48116e3dcff617937d796388c64a6968daf17f9ac22db36e04e6e7fa173473f26375733565846f36eecb9fa6d873ee66e385b9a562db3d4eaa1f479726deee7fa628579329ab787282b9358be6e2f5d4fd36cd0cc11babbdcbb4cbb5c80e1f86c03eff5bca684411816395c6836cd7306f9edb3))))))
(br 170
(br 113
(br 139
(br 133
(pk 7 24 0xd62b92ed7cc5349d833a06537e615f919680ed4c6bedbfb3cf7e9a03cac99c32313acee25399d86741397d8f6b8b7d1e94a010f9bba27fe0ec9d045feb505e7294381e27638d0557e640f51a88f66b6389cff7227cfe33d3fbf5120e1bf48251fddb)
(br 112
(pk 7 21 0x1c75b1db4462f24b1c008061faefc6abd8625b5833accf40e7c327acafa4234eace33d9da8b09928c92a2c708bff04eb415f0bf6c51951a0088c92a2eb19526d866fc47f40936dbebd23b98cc76bbf099bd383b7d29eff0d633862db2f8d24e63bd23203c3)
(br 105
(pk 6 16 0x6ff342badd2bd2ca9af9cc6f063516918b5240d5a85db3ad49f69e924cf8115f4fbae1d8e2cfdbde16996dfd)
(br 182
(pk 8 25 0xeb718dc8d24fe1f4840282078addeff8e31b03d8e2b2ff6cc7823540c274e36c8b355a253ac9c64bfb385acf979ff4f8c950a76d04393fe46a703c4e3475dfb2455de9f190674f4b4a0cc748591c3e03924dcbf6b4f4561cb3958621aa621fac0f37ed1e2efc9d1a1ca894ce0e536e5fe12fd240f6d8944ebe13856fc52ddb65f88e9c5fc3ace6e8196cf8a733eeceb2f2ec5407b71ac567d4c006ce55b62317ce8465aa21a1b718d72d44d1d)
(pk 9 28 0xf7412cf8441ff8d759253e1c852f69daa61a493feb57a8118c3d30cf8cc079bb80f5db73b4a66b18db8d50a79df97fcdbec34baf097eebf714dff1ece60787a7fe0c485ba4867ea0836361cbf2b102fa77db02733e408ee54bb6b04e7c5a097f8e24edbb4bf8c71ad443dfa0cfa06078b5634188c1b6e1a63f79466a52c92fd6d389cff8da758d72d4d6b94144bdc649ff7e19768ee8115895161a86c9db627efd249f9086d35ad308d4b521474409acb46b8622523adc53c29f0ef3adb13af80234831ad6bb48e88c1fffb7736c36f4c25ab6c356e0f36ca633f44fc08377e6b4127f91d1a902b50309d39b6496144bdcc750465212fbb4a5f4be886b3e5aa888d8ebd418057f924345ad39c62b1251350ace8a7b567128d82ac70d448ded8a49c567694fbc354ff0561d1d27c8e84dde4ff12e4968d6be07)))))
(br 169
(pk 5 15 0x5ae30fffdbe254e8b5fc83807ddb635dd6f3d8e27)
(br 133
(br 155
(pk 6 17 0xd6d6547da7469d138275292bdcb84e13fbf9e13bcfa23589f089fbfeb1d77e18c9c2d3620ea5074fe336463d27c52df9ae0fed8bceb1753)
(pk 9 35 0x79e52bb4c7483807ddbab0c41635159da5cfb94cddccb2f1fae2718c5f67befa3d27dc254a253dc04f7b6a9b384bb608667b1bb95adbd67b8cc1e648fa2475fb9c594a6d728974d0daf43ed60f9197e071121f18d0a799c65277ee67497331233fb8d5698e9acbf1b07cf65ee5819cad766ee0782c1f319122171f8fad4d89482ddc890fb5aeca8871959150f91838fdffec8edd582ccb24d36255d98e9bb98c361d1ee1db24d6528d505686d968f4162b4daec8733532e1649d023e3f8727b0a0fc7acb7cc894ead3771654a5c599f09dbb32011a82c52a2c6d65a7d0abd918b7dcf701e67ac014486d36b92943e2d2ed631f88cbbdc07252b460ef921b088b693428f60ed4d6d41683128d4b90e97c5e2cc3bf8b42f862b9428950ddab4a5e7178da875b57a403ee23158d779e82c703f080ffb94a4381e9e8ee6b5916e5a745fad9f2e0a970e8d716e3883f5ab9766313eb92ebf35fb9fde7b1c9c13e5ca47b128adbea30babad4188cddc0f19e528fa75e78d700b1d96326b75d13eee20a0687bf5d83d431f17ec95a642d11d5c5e8406798d466b6daae27ba942a1f630cf2cfe27db))
(br 155
(pk 5 14 0x199b2a53538ee2f2ba1a8bfe07b6c4e812d)
(br 179
(pk 6 26 0x17e57cea238beb617a502539f28ccc1d17d8cfe133ce925a0bcf9dc81ef18e9b2ff9c26812d517fcc8112d58f3f0c9f2703db65ec5e7f05a069cae5fa9)
(pk 9 31 0xa6540b119c664d9dd6853198cba9dd635614d8665e2d2930e35b1d7ab9644070ce59c46fc1da14ac5ab1c02895188ca59d1253a908aa8c561f067db0b94ff38198e2e1563eb3b0a24c85c9fceed0a86323208b950083fd617db03db38d72ff9d8e79c9cbd979d66463ed1981e0ea9db8ed6e2538b515cb6c4e4ff6117ef32302518697684165af9724acb246e5ca995112872c2874daf492b91adb58e7483b62d433b1c492f20a98592e41d216f8cd361f510672982c23b1c6bdf85c558beb2bdbecbb35c11811a8aca6df058740f45e5f40c16331b831a957c3ea30bcd71a56dbf6382fb58492bdeb20d39dc2d4c6c061f1ae320eb724bcf0c17ed29bec3e2d7ad498d71388d0d4e497f0550c0742af83ac22738b779fc5d489d59ce2d76bfdf36992545842a5ca62f1b5b61e749c72ca8cb507b4e248ab597f033e0e89cfe9b1b144dc5402249dc659252c2be43db13841892a7f3b47d7271b75123a275eb6c925c424695386d68544c107fe90bcf518045ca906041662453eb3af1fb703eb25c823320e4e41c24487c00972968d8483ded7fb41582c2b5b6b95392449c757))))))
(br 185
(br 143
(pk 9 31 0x2942caec0977b83aaf31bad0de70bfeb2429b9df39d6af0787d029f83bcb38cb8bf244561d80ee7f94930fbcf51a95964ce5fc0a9853fffbb73ce8144b7cfec2d339bed953f5ca8c5cc607a58fff1d12050bb6758bd02261a1706d64c6528ab68bde9676135d409022f5983c59c56b17ca5154c1b48883f7950554cfbba636d990a2de2a1922b9429cc6407658b93902a33a50efb31a89486dd6ef199f3867f41bcf0dc4e1c83d0ce637e342bcf1be140afc66179519645ef14772980f13ed03b2771bfee0ea234a15f67187cdb132d9c66ac8efb243048b4469cc90a984fee13bfe821f0580e8159af456db7bf93aca9ff29f9ceb1c6a61cacdbec9578ad45bdfa75ff35f58ad05beca895c56607a15a6c95cb22af7dbcef705a88aaf5b7467d9fcc9d61bbec6ab36dbaa761869f35f40922271a5926bba1076ff5bce731964996d7ab96da24f3b6e0e5871edd7867c379ebf6597d91de721dd2e3d6b936e8bdc48e44a673498f)
(br 139
(br 116
(br 174
(pk 7 23 0x1da5ec4860f7913daf391f94682c8e921a725a7cdf1ed6c7fe9ee49b5fe0eee48782a2ed4796efcbfece6e3546bf09db83a253672690a147b0e43e25410956d3eb941ca72cf06560d48483a191d05a7c96caf48ad726f3a7fd47dceb7319)
(pk 9 25 0x2a6709b38369132f6859dbf09c731c661c908ac2945aced63ad90e7ca2ca679fc8915f7411acbfc501f94849164ad921eb2938db946969f9c242c819f04ee4ef834e3ac52a66b434f8adbe829b6e639229f5a55d652426b87fe1272714dcca974e0ed36b65c98f0a9f2d9224b43413d9ccb9374515629ad9fc1664e3399e7851267a46fe7b6fc4a151926c41ffe126dce6833a21ca78a53478e9bab925bcea24ec0d95693194a0c561dbaf097e673e9f9c98dd6c48e33391d166ebac5b5251bd2fee4838613091d45a61cae29b299cd0ae34492cd40ddf8589b516f9c89f8529e249fe31238499cc768f06dfd2485369e4a51286a21319acddea34787d7b1a45327e63322ca7ba6132f774d3a4558dc4c6eb22c5a9dd402e29b8dbfe41df39d9dda719510f0a748ab159d499c6a0b25acf76afcb2533bcae5309bce861b3a17bc67a241635c1d00af505215cbddda2acb1e4514f0a483b24a9cc76637867d8c925fcef1a0f))
(pk 9 32 0x479fc4e3263328add59bba25eeed4f4c6db1ed4573e52123d7e49eb36e0964db1aa72594f3e0bd84931e86a70d53371518f4e49190d3708bc98fda354198ca5e91303585fddaba4b5137152cb1dacc70397c5f0876eb3151e3ac671fe903a2f19ec2636b0f69b491667c8f61db194af8b1bbd304591a4869c9f29c55a0ae5c2449dad8b99f5d497bdf9950a27db083cdb72e4b65fa49b83a04f187c74ffc33ce39d8303b495c4e6010fa42ff89e184f1e478d1ac317db7d0637ff8f6e347f58679d622571fce3cbdd8fc661ac9309cbed45213276cdcc7ebf4e78c9c981c6b0d61535eaec7b1c35135ca7cbea715ef1c6fec8b1d7592f4af5eef2ed20e0b15a88cafcc2a6436eb925a7c542f49539650e5f81114beeb0fb080e35db907d24561324537058d9149db60d8cbf865b71e2cedc1cfcc4e3229c3bece60b866d9de7f2994c792c69127fc3f0c1fb374d7d8345f2cc369bed9207288d9cc53822cd7d361397da8e11b92ca544c8343e69166f45343644e70e0d8f14ad8344ca216f717f69147a70f68bf2864ca0d7327bb7ffa24960f574a514ecd7c26330f8451e1b23a1adb2a409fd12b36501c8a6b4e0f))
(br 135
(pk 9 32 0xa60480b749b94ee99d9985c83e59d959d0c71c2aa637f2a24b1901fce05a0ed97e911b564093cb7ab6774624bcec6299b87d92a311c6b0da2adbc75ec6b84751676322e55b1d65259169bece7e73cec6c93245923232d8fe75301cbbe46bae43e3629ae4dd362abd98c93ee5d5fa2938f73c85ffc8a52acea22b5ede4db5cbdd26fd125da313d39e713a9c6512a30f8be112244ddef01c5dfa1c6a41c54cdb78e6ee32a35ed121f4eb08bf9f28175924dd81228488137e19a0ae97197915047490d85bf3b7076a78e8165979045db6322a174293fc9223a8907c8d7eececcb35c59ba2ca1c9302c22717af8db4965139afd253891bf19e9d7d98cbe322e2fb58bf021f51bf854b2a2c7370ac56f86cba5e2731e9cfe0f18fe7864290522114da1ba718ead98f9d85b277fdfc36fb84997e679154de71672d0f283b41bdace28867df8ce9d03e42e6453f93775ed94e62ea34d89f0887833afb1a8c6dc271f1b8a77e85171234e35c59821f4932cb60f31dde17489523)
(pk 9 36 0xb2488a85d66a28a468f43178b64ecb79c17a24a91e8a872991d419ac363363847e35f94894ddc5ec9299acc67183c8f86c74389dfcef0d956e76a4463f5289c4a462744e1fed4303d0701e23a20a6dd47b4f226960bfb51fbe17f8f2c4b05b1c3e8223f3ae4bf17dbfbf59ee7913a6d2120e0788febef3ae7ec9318fe27233ca444adc962e718bc5d1e07951713cdf8b88ca6078bdbc13be189feef5b51e59c16fa7e3f9dc26a232f2c23727418ba19e948827eebe4129e58646fd7e704c4e3f673ad046a0b7a4c628d7233d12ed7bffc833af3d926252948ceb4b3b50e82f480f779cd153f9d0fbdd6d2154c77129228f5f13b171c76f597e52141ff2188ee2559c159512a7e9b41649bad4514de74f3ee48846cac7f3854bc4763cca660993a1b2c6b9ac2f8161ba3fe272d89a8c8e94dc6f7170dae9141eb347b2d0de765411a51ed866374b79cfe375b3ad7cc7ee4c6f025347ae4169228a420116dfd7223a922ff494e7a420180e0e8d7408265e06a48b7297f7791d4289572830772c4933c25db16fce77fb848b6d242d04cb27f23ce92d6a31252c0fa7))))
(br 95
(br 221
(br 120
(br 82
(pk 7 20 0x4516fb51e2ab8b3426753f9486c0adbc55b57ea2df0d291bb586c1fd4e2f6ae91687eb2be9d157af567376d79da36e36f8bbe81a037123a15afcfa3b76e53adfc266535cfbc58b38edc6126bf5994dbeb6464563)
(br 105
(pk 6 13 0x8a0df6a3ce681af6d8344efac2ca73b68d19259b97c4ec778b11a1fac8f2e1239bc12bd0e0cec24b0997db65abc5dd)
(pk 9 35 0x18c0723a5f3afb45fc35e1f6d92ccb3e4522b195034ddc6df25bb407235ec3e2a6a0540e65dabf6d89ef411fcdda2af169f088137457d9c34d276899f6535f93e69513701d0e4ff1fd19887fa5cca1a6e83adf13a058e6e33cb17a5f3a846bcd68110961229a426336392d96db438ba7f83255022ecbcd0692376b3422756d8b9f72c262b1e1c6657241d1edf5e8340eb4af60115af19e2b5faa8fcd61f2749c27ca464b1d75ebf4eace630c502c7259ad744f3e332ce26652edb22fd3ee69d46ccd650c9522f68beca1a4746909beb37ac2737177680e4600868c92db62e9fe2db089c31258bbe9d5b6cd1b1d2f9dd6fa91db6709f2394cbe752281c2a5cbbf466db0a3f2fcf9f323a1d3584e2209d7e04138d613a8bb6c22fb1e0772c2f938aabd95db9a1a49891b1d99eeffa42bda7c4f89cc6b3238247c0c33c692c47d26cbfa57dd012f998d66bad60b794962b235275b2dc6df01d661da98ccaf816384cbadce6356dd380d418afb1abe94d7e45d78cc3e16cdf5a7095e343e13a3acb09e0c78357db64b17099b91e5f9398c2f04dca7345f9f7f)))
(br 116
(br 174
(pk 8 25 0x941f14dfa1fd4ea3ccb8574641f1ab384cdc5270b662515b7da7232f1683142563a884d3a748d60d741a9175afc217284c56df40c1df5a081c2764cea4836731dc1c26a2bf75d562db55a74563922acdb9675fbadcebc4f5cd069f2e129ccaf1a2e657fed2bd21539ac3e4b399fd3e6ef1683bfc8239d7afdbe1a2cedadf5feba39630765fbad36730f8c8e35e6471a0edb8957f8cc1b3a4efd87)
(br 186
(pk 8 22 0x7cd5ff4077aec1fe6d6632974d12e5159ee9681a703adc641163bca63244da3250e556d74e326e368dee29d40ef836cf93fca63233d4edfc2225867c2653d78d86b7b894ff94e3633ed109327fbc8da812e29c3e3b408d53a25245cff5b16df5b0a787ca8f4eace4886c1b133cb7076df69a74e65314ecefa3243d83d7960e65872e7cc9119398bac1d0e9fe1d76d61ce9698f673122694eace8e93e1753be83abb94a78f27f922611b00f6727e74af32130ca286da764ec8eaab19fe503c6b486f5e73583a7e37eb18fdfb4ed2cfcad3244d607ce63b2456c0729d99f301c0959c3)
(pk 8 31 0xddf544679cd7169bec3e864399326ef91ba197027e58c9138e8ca629a58264f6eb2f682f943a5399a09da412eb45aeb0d9b950c791c6613123a14b48c1c1d32b6c74fc7b377299b8df1fa6ce6b927f4671a04167f6494c8ea169c3e0d53c138ca8b4a1a291d39bed0a3894c48d1f70c967e31eca62a9ffd1710e7c3a14c6baeb29b4df4e6fb0f8a92396bcf981dd78b4d3842ad394362e073af7e1d71649958cb419d6702ac665226586819f027da3d8ab5c4838d57b19b0be86d14567f698941d15375ca6d0edf4f9bf462d828f228e30de120dbb491512246f9159da839453fc1da671079f967d33b709c6e60d82107badc33ca99af0c6e3fa6b19ea2df3dd6b1c83a6d84367f0d00bc85a5e7d7b4557e59d)))
(br 111
(br 133
(pk 8 23 0x12cf617ed5106d783b79804851f00eb60baefbf185d043725f607cb98d8e733cc0ba20d4b7d805be42f5ffce6c951359bbaf51f9aed25b7c4a5b10728f1bb4666efeefb0087e8ccd2b1073dc6805bab7093775187f6ce31ee5cdde7531518050d14079f05e8c2edb5e8cff7335406107f7b935b8497b369daa4b68a3309cf31f0b8e9f7291987d15be274b00b1d5f7e00e3d824251dc33c0404adb6c6d4fcbac61b1696bbf077b3c7bc916d12df96f8c174e1709163ff95)
(pk 9 27 0x45131a2a9f8ac838a43b9f30e7ce976fd025269077b6ffcbb499c653920d038645cacbf377375ff147371a3d7f6736cdcb3c7d106f598c2e1b0aa3eda06db4f6324ce45631583397e3948914bb3abfb3cd03456450d8f3194522b3375dcd273df7c3b69319e015ec5c363c1c7e774dd06189178b4113bc6630ce0fdb4015b549a08123254b6e4967df3ec32fecccdb96101d033e45a73ece610a69399975990fad2aabb6bef8d923195228a8930af8b09175cea62c90edf658b64720e47e7fcac48cf916045b5212bedb872373d8677c1a78c56fb0e5a652c9ba2e99e9f8de8a7d8f0c1b06fd5947ad020e91734eb6ec74116d8e3e3a481fce7c8f8644b0a46fc718d119f0f693d062538d8a0dba0edcc3e7a5757e6e5b1b073694b68db0c6348916049ced5d18f8d3f371e63e2afbb3af))
(pk 8 29 0x38e25c67f65a1d7275a4502a3f4be09dd6c943dfae5ee48b8f34cb6b04f1f46139fd6c965ddb3ac68dcb9f59aa63f8bb3b5c805843566a2e37bae9c6f7676a22f1f4e408745d615392c1dcb29804b6f7823fb188a1165b2999538d89cf1b719ac6bdcf75ec9cffb9d8138dd3b3b9b167fc6d23a0266d106b4efb51008cc16b3c1399d0c64866670980e474665224724d622f3bf562196c7f824ef56a251f837763c1d2faf4debc1a5274e79bec16015c87d4407358ff80536c9313c796d6d06bfabc3557dc91e1b4e138d40e47f5a8fd14e5b29a8b0c7c116d27191e3efdc62f9a0e92cbe63ca59c8532652e54f2afc714c32c8e9b0072adcbaa6c2cd2097cb133ed9f49dee3ae2e382d0286af53cf95e0d7f5184cc647df8b92d74dc541ded))))
(br 239
(br 139
(br 103
(pk 5 16 0x12a3ff680fca8167661bf359da4e831dc8e8661b35b61379)
(br 116
(pk 8 26 0x6f8cf2260a7ea34fbd2c6730e4a592852450eb62da6bfcf332476b8df802632b150709f37e2a658503eb7d17e59d6d0457bec21dd38c9871c4c6ba1f24455f7297e82fb0c32f4afc16f7c99ca5a6646d9587b4f70c8330e3d9d2c940be7ff09933866ce35313ac8eb1faff0d4119f85678a77e45fa71951c602dc43e537ed16d3ebd4fddab953933beb287d67959f3860f26c6fe4374309837e4e6fb676fc55a52cf7a37409d2c900266263d0e2db7cac5491659d2297e7dcc499ecedf6520e9c913edc4a61b6616c0ef74da8cb07bfd85dab3afd14e639afecc0d82b3a8d726b69ca0d7e3d96d67be6f80fe2c870e4e6712cdb83dc1ae4acb3419d27)
(pk 8 25 0x104de2b729af50467a7e37f2cab944afc8eb35e90fe8e99ae3ff9eedce137ef48a60f06ee990c89d6c671e218379dc79221397ba2b283abdfa7d0d6b1fe7c5584f48cf680d122b0fbeee0fd9d14b4a022a37a30037f053a37eb3dc67b46f3e417b8ad46b90f949d6ddf61b845fc4985ffe30d45fa0096cebc26efa4e194559ca6fb1386d98ddc4e8201518f653cab4168d0e573c6ced3f2d4d681794d96d84162741439bafc0fdb06cca27b9412135f986ea05d6b4820f159b9854d0687a7)))
(br 143
(pk 8 24 0xbe0f32e0b8ced2ff584e65d141398d2ba852fcff675ca7e75fba04716ba346e9bfa41718686ccc783265820f370e9f47f6ec20e9ad024b0d17267531744e5648ac6371bb2efdc653172c98cb535bb52225bac2f04a90c3787d69f8b83a815d24592bd2c98d144c4787efc2fee87df7c6b6993e2cbf2b319dc32821f07d1ddf03f7b4436da535f922eb34fb4dd043b972ece796da264f8b7ab31ffc48ae9385d2fd2264dc6c559ac5e930a60eb776be9da34b3ce7c527e1f37e09a745f61b8432f9ae9749ecce30d844c60b64acd7fb65e86c1a2e33ce6fb2a51ed5d4128fab29a930b6c353a0e8ba889dd6635b619729d123a258515ee6eeb30fbac4e13a145d4504dddeec234b9416fae8f6521ca62f56a34e89c576f2ad)
(br 135
(pk 8 24 0x4b65a5e52a5740db6a26ec2208cad2ae56a6cdc6a19532ea3328095d5a28fd374e652722ad4e67f243bf82d0c09c16501973fe0ba7cabdbec6aeb150030e9d82215ee7153012dd6723002559636a6c46b92d9e55d85ee5d11b6e9d66867fbf2dabac2f7e11c151ae89c2efe3ac8c362fe4fa1631b58370cbf53488a71505b6c650aba632ee59d7289c2adc0bad26353ba6919ba7b0e7dc25a9fc1e19602f75d2abe81)
(pk 9 28 0x14eb62ac7efb13a3c2725909ca65b41159d2a24b318f81d8f92233d9ca7545361b2b82fe94b75b8da6170fc78abefe80489d5c042cf599041d6bfe6ee07a8d74b8273eac41e9c022d8a19532ec13acafb975c61f03df4a78409cc7c3001eb074aaf9f43d93bf88a8f1af4b08e4fdc2370920edcf7598d5068a5919378271b7d362b370981ea62cc3848a8fb98c35f69b49263541a1cde18ccf77f0273eec39693a31e0b03a838dc91cddc6f1207a7a632c8cd924884d0ebabd653f8ca7e44b08deb2086b08c98cfeba272451ebe27fee6b318ad3682894eace1a835981e7fd7d1e1b2cedcbf5edf633572fcb9eeb657b42a8286a33fa2a9df76c33b61fa0ef5804b65276ab887235907fc56851d89afd666b232675c58423fa865a89ee9f4df2c0df5beb3b4509f2dfc25a8fd058cc2675fb9b91efe7dcb1f56c68fe5727a72ce4efd0c456b36fa19d5f31dd6d2d4071989dd67f6305c357286630f8cd2dee27ca277ac7fbf76a445caba744e5b7bb2cb55eae922378f8206c0ed896c2cb31ae96a328f7baff9))))
(br 203
(br 141
(pk 9 28 0x1b9a0bcabab30b9541a1cb68a07a6c03a5f29961c8ab49ad4989d5c4886c313389d7e82234db7c4afb453596e3c33a206e8d781a8f9faf82711c5d024c1d69506872f88dfc5605bc62725207922271a5b5116c109e7e9b01ff6654b27b022dbf4797cc87716c506ab82d755e7f0d898be5a55a1315f483651aff2484febaf76e323d16f92c4a737db8df77415c57e322b37c21bdd4d808fe03fd211d7af2ba1b431dcb234a0caf2fc79664f6bd448cf48ad5cbf5d01d4974ae57cfd0a4e47a4452bafb1cc9c34fb8f15ad15c40a9514fcb6b5be834320ef2630cd797cdc5b740227ffd9c6f80fa27b0e4f37da0bc8258f1fe6c02dc9104aa24ef2df412328c34be641a96133c819e429b229ec26ae647194db7f8cff8973a546f7e510aab9fde5be258d1dd5e32cb3feb)
(br 139
(pk 9 26 0x27e67dd197b9f6f594233938cb4dee20fb634c304a2a70e46d267133c10122afc5376ce718376d67fb1f6fcbf33d67d5fa0a45681e36cb69d217fd757a147ea775c2b7d667996d681eba34a70b29fdca306edf1984c282b4c9ee651ae12ce369d2443e07bac66fcb0775fa4838638c6a882d461cbdd7e9fa0e6836a7f20d1a77e81267122e9123c6fb5a9b655c96c0ffb1e612fc04b633d059506354343bc81f3e04e3521515a3dbace3014d8b63e9f38c0265e92441b9a298116a8fd7903c4e47180a8bac0f5fa9deecd130684ee9a51c2b6613d8040ef0a89237e0d19eb039c3042450653499df601b3b7c4896c071edbe3693a18b79401bd9f288f6bf7a507fe19e5584fee61308ba67df992d97f044e808d1efc83eb33bca89ad1e3d805ee27212a09efc683301b7f080344c2bd5fa8a3d6c8fb3672330043b31fdf8d9a612938044e4d328e14119b3912b8cf6617595d39197c0d1ddee8f0141438ade96f922b3bad06b33acd953f2da6c0f2f95)
(br 135
(pk 8 26 0x3e695ffcd9a983bc58bd5b4bacf2ad41881ad6e9b00608d584cb927b8a9ac2e64cb6e3593b082df522150ec4e82b51222a7fd7ff44893bad048c19bd74d128ead0592cb00b0be8548c0e71be84654b57cc229e8eedb375d66c38ca2331d4d9b8d4bab98618cab5d6fe2d0096c3ab82f4ae82cbd4543b590efec245834d96a35a714e7194f96fcb62b37612fcba7a24606b39679d2322c30be5b6d77c82a1d5d386c4e1f31b2d7728c9b846a71966c5612d4fe0f059c1e022ebaf72abe4181)
(br 133
(pk 8 35 0x99c7e3c8ced34f5ff7d8954496b6a6d7203a73ce4fe8977b09d64c611c5323a3c0423eb07e09f46bc84b2dbf1387a55d2c3714b20786b8d1f4e23dc61a9d5cada83ac28af2a37d57db1ff8f862ff415ca8b23a7e6ef7e4b5b5164bfbdadaa288e53a80c2fc60e89cf3ab5b5fbb80200c783a234125adadd23d17d25fa44bb84571f2d2f91687c685c1e87ee15d6a9ccc5153ae4e4d0a2472320e9b24e435b65a1f07d644b9cf12ccd0585e56c1c9974fd44a51eb41d4d85e0bdc2e4e1f07e1aebacd68af2faf481f9a175f09c368f5f8cc166eec8e08e96a37ba6d8446eb53b2de5e92dbf80cf05c64ff39b7d7ec8ec9317561394fd72318fa2977ea6df6257b804a8f723f8cfed32efb4141949c7150e334ba45750d844607804beeb792d99)
(pk 8 24 0x274361fba29bf04d4e4b6facc4ab6465c5fc09ad31e4799933846fac3d647bec304c1df72ea3cba5d964ce9d571fcae4b0fbec357a8659db2f8cb2e15fddb74e33047d419180e7364b1975f4e6b951418b8cf51418f1925ace2e1b2ce54b3fa4dc0d25f8d16e9745d14bb67bf5a7d86bf82f74dd36a2814183a8b0c1b637918d7c2a1b374789c1e023c781efb51599de50686badc36137d19ebd288debcd05df48c23bf4f4773fbac45a76e5f718c82d46db2d50c4e07c399a38d68ad3af16a3759920971ba8dd6550c465b00b09c69dfa91)))))
(br 248
(br 174
(pk 9 42 0x4995bf49be64ff31d08ef483adb1a56962ad2d46581bfaf647f58d4a4e18b77a0673d8695ff8b0997f74d6c7103ca6be9a2daeb18feea06adb6d361f3c5dd22fcd9a354374b2c59df8f63483c5b83019f03255a51a81f6d1092bd3e072c5ace2c5ce95c38dfaff14987d60e072b69c967dd78b072c620fd34819ec5b749186503c7b35499cd7453c7ae6fc44b31ce756748823ca35638469159c39419cc0eedcf4716514559d3adb03cfe513da1afebdbe5717810c7f7573a53d7cc659641cf7b3258ba88fe3e1a6eaf59426578c92dee18b2aec30d247c8bfcd5f2bc34ae00a42cd4e8f6b951a7e3529ebc3e40888c86c7834c7e385b1e5c83cb2bcbf7a2fc33dd00194f172ae9181b5e911697f74f7f2a757cfc1187c96a7e8286b92ed10f87f135d8301caeaebcaf231763d7c7d83e0e1ed2253ef819d5db90618b7c07fcd3d871bf468257ad98d6728f3426f2bf2097218f65f15876eb3aefc4a41d16f96db896e61726f34c94448e557afd0edf5df7ed)
(br 120
(pk 9 28 0x2c1ec1ebd3a41c99cb2524b6da081dd7b34a5b6b1657dc46ecd614da75b6563741f77d8a2fb1b1c66f5c7ae9da4e8d6852d98c6cc3674120e9f0678cad78bbddf48c375f31b1d1e47496db098abe8bbb46206f6a3d7496db174f9f6af2c83adb2586cea8254a3f42ec600eed5f43a8b0ae496e6738b0d8cc8b66bef593efa157dba5921fade2cc657a2dd34b3cacf715ed2363e51dacd5f4fa04b61b376def81d91b6e9c41ed2e9f38763a04a463dd9f2e15db0bbb5b883c6730994b7d316da068137a71b97ccb4e1a33156387fad5c768edb66e9d5c45c8b7d2ca9cc6112b85c53af5c5f54e63088ea15f9a9d5f290483bb53ac947b7da64ce73b3996af31833a3f340eabe06cc1b336299addb65994d964b37fa474af9f17056e3486be9c8ac6fe4781b5e33f34397c8fcd2d502c7258dfb4e6c21cdd50fd62e769f3af4575bc5dd2cc3)
(br 180
(pk 8 21 0x2677071da3d0476fa2d09b1cb9974c5afe43c33a9f4a9ec86dc1d83b03958699ec3546b34dbdd338e403b18c93def894dfe329c6a825287152fa18b9fd1e574e8f77e2422bfb7070e6048a0f6347624c1ad3006fc5c9625ab85e7c8f1324217134da8d7f9a170b98d3fd36a357953ec4abf19ece4b69ed3bf451947f78c3b0e5215fa9a452bc3995338b4ae1366a1992cb1b8f71)
(br 204
(pk 8 27 0x1da3b56d92c20116cf63b1a51805fbb98054409adc29071ccf63b4d8b68fb91db970894b3d3244b813a257f2118915b3e16fa58e6ee2d2eac765cf77f3295692639a0e8a8628c963b20e2a12673c7ee33dd8e3db84a2d1191c6b73584030471824773489708e1d9203a2b3473f2195f22899fd8c5df738fca0a7c5496d34db25442a132d73b38231fce3f72fb2be68709b257fa7e534247731d8ac311cd8c732a82647baf064762935d1cf238ecb97c5b671ce08aefc4fc57dd36c7e3d922012d93f72bf12b8d92fadc63df18fcbf19c3675c894963766c309cacc9f3992d7ff437573d8b3995c92d7e8257df15c8cfaaf6f80802bf3e992b12c67285b6d478c7da39dd2e48c3de99767d026539b1fdf897e42a9f1fdbc12f71)
(pk 9 25 0x1ee5ab2d6740b9a14a6a222e3f319ba6c4a59e6290a14ab3849ed0e0d375926343a3c04d3abc8f15eeb2acd695e6ea4228123dfdac5d33d9367b98f6e329e14c6aac58b52d312a041dd9c8c18ee976ce3d8ec96fa90a7d0f0cb38b98529872c7e3b2b38c17caa2af1bd39444c57752e95dda6ec7e13e33f88c3a48c6b578714a98ec852b1cc94b6c369f8b0932bc85a72e55d667377516474d8a914b49463ba15a309318dcc63b394ccba60ef9feb638dcceaf994e35b7173fbb48254b629d5e1cf9b2485872d91976ce11ace74a562cae9d28765a98fe2623ee88e18ec735ad3b62c573194c3ef7769c98538f40c33f84d5ebe2ceb77c0ec04826e4b37748442fdb90bab2476b57a18e79a323a9bc242b97c7e452b9cece26391f4c1566ff5852166967c7fc61289331fb0a3c02be64992773d96742efdc417bca90a2adf7087cad61bfa00be8455cdc612c7e1f1adbe78b573a67caf19e54267953e5a19fcbe2fbee68230125a1d758eaf7909b28f6df432ded067857f405da7f327b8cf091fe87b9b2b848fbe2b95337b4ca64abeb)))))
(br 143
(pk 8 22 0x1fc3b3771981e133735b1cb8699613519b6c2345a63f614fdf69b768d139123a3c1f5ff5f188575f187683cda08319094b4d4633c3ebfcbf737d819ffe69268392c4e8331d9c04ef1f846fd06c97d862560d5cbad4633c338fc3e4b61410e77cdb16d9d364b15a8d044e352cefe831bc32ce26cb04f1ecb03cd22e13d9c08dc5d5355fc66338d7e2eb49f8b950ae5fa0735b95d6bf098b63ce3af13a0eda769cc33a04e33697e5acb6d8a8cf4fc5d94acbe867b)
(pk 9 31 0x1728c4e5a13cf8ba425202330d13ef2aeeb29451f1916b729e049106af994908d0d8ad726df19047c87d65f792457f5e370d0cf1a04afc72147de4be57df8cd67178f0bf5feb08edf4863d0e5abdaba186df69b2457abaaf65133ace257db7d0253628af66c7790d318cc67b4fe16d59e744e2e324b7db6d757ec76eb93ac7d965aca419f23e9dbe0f8d0eb858f3197eb42bd32ce3e5f6528c6d7e109de315d78cf5fa8c967f191715fb44c659f7fc67a8db60785d755ccaffa4502b38a3018f0c92f7cbfaf0046846c600bad7c9f2bd98672ff808cf4fc19c67d6b398c372ca847df9ba6e2a18565fd7919b63dc187b488af5f80955b4a50e57800edd79a4fb8323c1eb937659963df9019d690909914bfaf1ec8d6d23f24af87172478caf42b4d362e13267431507baf5aa720e310374eeb4db2c1d2d25a8d0e2e2a1a6eae2748c08f4f1e5397568a5c80bcbec5cd383b634b23c68464e5b708c93d8c72fd))))))
(br 203
(br 59
(br 143
(br 96
(pk 7 25 0x2f0da925b8c852e455f518ed8557659b925f50498a1f0732ef41b131149cb8d7c18b689df4eb3a3916836a4ffc1fb219a86904cfb571aa92d4e97a6e85df4690d3044ebb7e5783a5a4fe8208adc90be7c0e5ee2a335e34b245cdcae0f)
(pk 9 24 0x3b97fe72913af4e648a0efc6923fec4e4b758f69f173edb8b5051e390bb99f45d140f1a5d6545aa447d797b74e62e11dd69f3ad69165242447dea449f274cb2a88bb6c4f065f81e8617971a4357a48f68672fc3a1fc33bb58c0af757ff3093645965fe4e2f29c8f6af413e655e72d0ce033be6b67c9fb184ea47614d79efc7b0dfacc6afb3c561ec760ec62e9a4ce48e49045aa46ea3d64290bff4fa1a75da3b08af475bed69cd066d215be4fce9a48683660f686eb5feb3acc231e82e3af0f6b34f92c5dda6e0f215a72828683089cdda38acc9c2d76fdb18e3825b429cc7b0db4df6df18ce939834ee962d9cc9c6d08b24721765075914d89cb4b14c68f06d6fd67d1f3ad240fc79a8cb6317af4b509a3de742abca93ae3a8aaf1ecedeb59d237f6d06d6636a7d39e0b7a4eb45862b9991f7a1316975f9c1ca2b19227a51e7a58f2c2ad6435f89d1504c64892cd75e138d67d1b8a410496af4a7cbe5a51118fce79d223776a1fd822291b7a491c95a07))
(br 135
(pk 7 29 0x1025f8ff04eb53e1060ea265f77d997ce579a8c87d962b9fcb994bc45a248a9c2f184a936da9c91c2f3d962ff4648d23bbdde90fd78d604117a57c5f6eb42d3e7245e97d7b98d5e92079c252d6671ecd6f4bce5019c98d57a590587c598795c632659b7b945ef5e7d5b28e5994fe572e13922af4ec1371efe749329155dee7f372483c8cf3dd69b412c97cb4f4fb95)
(pk 9 35 0x372ebe079cdc25f69b245951574462f0596f685aae542ac6171304b372446b6d06711a065dd68a37631b880dfc5732a588e15db5390454e6d37da6cb225429ad1ea45986bd09c230764e962f199651ff48a4b2d876fb2c8cd05da8f2f9ba045ed33934843613a22da6d041681258b84cc8f3a9cb286baaedb71a3d1e97d022a131a5f89db64b245e71aaf4be8a637a454a57190a8f5d7d5e98de92e952594a3b23c94fe8103b32ffcbb6d7a635d1ab38afd6323e0f98ffe8ae2bc3ed3e83c57814fdb6a7c20b241525d6775a9ccb14556bd22cd6dd0656a2a04bc599085c2c8e96d7fc96a28aba327f2450d84357d06bd0bd6a2df381e6e13f700fa7058bd74bedb1ef80d68f61f29d3f5b30182c3ef4c78ca8bb4ed0bfda1adb53aeb19c71e832ce123d3bad48b6045f5d654fc1e7597e138ddb0c5153919689fad511b27ebf32650e8b45aaac9d3ae316ed8c92283c265078b5443939a6d14464b658605acd75e2dff133c3655ed140f2ffa14f1ff5ef7a26fea9d64b3be95af3239842d212446a825f49)))
(br 77
(br 116
(pk 8 32 0x1fdc7a67112dfa7e27655ce17fc69b8f09929c47295eb2d0c7f5b52e1779590ccd8f35e275ea2965947c2e0229d6cd774bd8f29d87ac9f12969795d5395eb68316abc4a1f4daea9cb6a341af78dd6bd9651e9204f4659e7d94bb3f75e15ec3e11d0d547e5917079e493e793eeb0744e8f2d53ae8b9adb9844e345a4b01fd6518d4787d0c23af45cb20bed0fe5d45e7a3c1d3719e36b1fa4211c0f519689dda0b1bd3a292d0cb201758989224bad77ca0ccab912a5b8cbb3a650784cca3e6525939e469e5d7da2e5853be4ba5c3a5d27f2ad3b619db1e6eae0bab95)
(br 96
(pk 8 25 0x29521a7a629d5694b51a91e2eda552ae4189e69cc5dcd0bcbe4856fc5202149756af7356c57c24796bf91ea516e596d7683c51ba0ce4b1927fad2805960796d46c8a0cfa5572c27f9f0b5baed8701aaea5654e169439ab1fbfed339924183bd2855ca895c34969f5df20bc5b52f4ad22dfaf5667527f2569445b2274af66b0d2cbd375e4bf86cd14e1afe495ca89ade94517863a354585697b74865aa5da0b8f05f0bc653c199a262d2a87af)
(br 66
(pk 9 30 0x3eb6d4496f3b250e1a11d5cc8a42ae4b275fb8cb69e8cc2032d628c9e71305922bd12cdfc8bd8f59bce4882da687862e493b4a97a0f3cec6172be59dab22bb2d3855e67c8605e6a9cd65b610992c54669f2cbd35e61249f435e890751ae5c6321f16c2227c20fb258ce1248809461d78af1289d7a8f5cdfb253a3906bbfaf5fe41d3f0c5e92f63de7ae4bf9deb3e9c6644e6b318d099e72e6e79c5ca8bffac963f6fa1a3c6d1a5b62aa4c06f4f685d646b2957228b83ea53a2abd31abf2887f448cfbb4dfec490d1917372bfeace9e97a1a276b33a4eb1143319673ac3b27524306db44999434222e79bad0f8cbd0d3c1fce5cbada7f642a74c636bed2279d9514d61894a3c7b579bb7c4e138d1c9729f193735b6c23abc99d957f9ff1894e4e6ad)
(br 46
(br 186
(pk 8 28 0xbbceb4c654a579ea207892018af49224f87d6cae7f07cc8923517e10742b36595386be4368ac39487f5a570fa6c656607bd2c2f265fd1697e50d45a54028707536c2a729f293f6e4fac9fc0f430455c275253f93347709bc8c9fcdc0f79fac7d5ed498d5bef3a9cfeb3008ee252bb09487d699e710c6eb31d5a2d8a75d11169222bce45be73e9f9ae3a522539dd0e206b5e7f489f48ad4faa37a9b3acc96652bd2d287117936e19645b9a1303ebc53bf8fe6a1366924cd599254e36a2847295a795716cb46bb73ca445433963c31ad16a8f4575bfb226b6143ed)
(pk 9 35 0xe3b65c9969c845f50c33f6126aadff39ad37610983a637930bcf69e75ebb4fe8a48d982fdb7684ebcaf0784bd6a7067feb88d2bd5b290fb2de93f9b714ae5922c1d0093f46eb5136e9e144e1d3ffed16c33b41e7ffc9c607bef28fe2f3b4d2cb8704c45ad63117c8b4bde759d4e270bde4a4d2dcdb0e2b62a08f3a078126ea713c78578acb71a7d95e759c560c523b893335e73192c5d4efa494f965c6db3ce8f5a6e2b663b0a85e64ddb61e85e2f67cdc22f4bb4c679e2ad7916bf85e263cfffaf0ca4474d8493adb8f16bb54947033fee30785dcf24aad462e1265feb69fb8d4e8f429e67324b4d36df128e42d8225a3943510f938767ddb34e41eff97af481e592b9fdd79213d9c76805968779e488bc687dd6b3964b7f62d8b57a352c2647a1a4b8c1680edb287d674dbac9254867f27f9a5adc12b76df91f4a85edca3d6f2873e274ab2a6c6b9acfe66b76450de5daf4a1c27592e2d9038f09a8cdbf26f4e7b))
(br 82
(pk 0 0 0x0)
(br 36
(pk 8 30 0x324923c2bb67f3ee1d7964af53e5319a499ed44dc1f2e2485e567c9f439f7daeb28f6e9ad392d274bfebd31812388345df6fac9336e3c85ca3d9a4e0eddd6a7e33ec49869489a6fb2b089f6a568b33adba9c26862efbe315f92e434ad270fe8a0b526c27b19372d4555e5abd4379099c69147f68dc9615ad8b69c6e26f2613cd9712e768061ec443dd9e13d5679b4c4b2a12ef8499db0a1da3df6391a62b3a614b5389dcc2df9214fa4f1e37e0e2e47af69c5b9f0047b6fbfe6ecb4794a5459e57291e2aa41a416c7e2affc7af5443953924c61325a7d0ebca72487c969d1731a7dcc5715e3ceb7fed13ef3b98930934eed488bd1ecc68a693cf91dbbf)
(pk 8 29 0x3697fb196704a1948440ec16254ead09f5b74bc9a57a8657024cb76c39e4255b6e113b448ad15368a454115a43f6d56450e98b3e0b435e86913b6442276a97cc5b63214db033346913a1bb4220b644851b4613d8b370d2098f3891e2ba18ab34a6969277c8ba7c38f6b230affa1c2adc7b0937514e469583b47e5a404efb8c2263078a53a07a198c265aa3cb5030887a1b5ca9d3f94f15d6fa132b84703d7ae379cb49a4a498d9e29457a4f309bcfd8b07a2d2cf71a1894af3e6d1683d29111f67e1cb921d25b84be49b0b9537ed3ce6eea39069369d22d9f1d6068607903113224241e84ac66454bce3d9161c0ad6ce97db2627cc13b1b4d75c1de606f3a849ac0f3481211646cc250cff9883883acdf772e279d15cb7b479b3fca56120785f8c5bbfc6d73)))))))
(br 68
(br 143
(pk 7 16 0x1e466295a2d62a8cdbaf3b49127418ea5b4ee8305a1e18b58c4edb438c1b2499c81873b1603ada834384775c28b5024e225b41e65244f314324e7a963c43450ec08935e295d6ed651927fbc86a7e24d7c80c45b68b43381d8f2cf7e05938b9d6d64fe044716b1bfc7bc8b8a96a8afa52cb32568b67c5aed862d6322a181c43ed64596631a83cba868b03e9)
(pk 9 35 0x15e0b62633f26e11c4e07a092403e92343059e99f1baf892124bfa5f6521ab408e0cf9517e3c0b18c0f8a7bc18ccbe319dfb464ad290756d5d63338eac66325f43450d768d416f207a3c96af1688cae506574028b95ff437924abcbc9fcb18d3e8a368ba47e45adc5c5a8f868116abfb4ed07b2c455a9f89dd611416da9d02ba86526e1996fc8dc1e8f3dfb49f2e8708e0ca74796f9d97e923f2e108c239f08c6d4fe58461d0d73526f6c162e5385e7f28bde58da11c1d119529c54bc5391bfec896546631dc222e5b656d9989f8aff84592474b5199b8bc1e13328b74f1e539767e04e35ca42515b651aa7db66d9543af22abd725799a18684c5e4e02311e2cf823746d22a3a9f869244eefb31846af8615590d0463ca56fd5cc3da51ae726df1de7d02474165a9ad7b29e292c5b9cb6dff324cd1ecb07567291a97c5e0b74f1e5911a198d460e89cb5b88f6fda654fb7c963dbfe352f94af2eb1f36c68666dc7a481e59ccb4e326f9acb635d3a324682ffa0c5bda1f0d08fc8a4448a0f03b0ca74917832477cbfe52ca07a1817db1f5e122db418d78f11868c87cc9ed137f))
(br 143
(br 41
(pk 8 24 0x430ea284e6040f79cbbca8c3f66f167181c1dfb8912d5a82b6699c1109cad216bce59e3c44262b138768b74fb5e0444e55e34c60478facfb40a2e44aadd4295fdc6f3a19dbeeeb79e2af28a9f479664b4fdf6df6e7539be8e46315478bf96752cc9d94fe3ff6abc152ea2cab924569da2bd77e5983b5d59baf8cc6c896a1c8ac039fc55a6eb584bc58ac22df7fe620ec9cea730bec608dd36e3c1675649f61c8316fc7f4320d796aeaf609c18ff1604bab1ba08238d170dfad02a523fe8be548ab4416eca2efeae20974329454fbcbe83b40dd104cd798dd640a2e44e3750864ec8903713acebec72730c8ba0a3de514dc33faefe3d)
(br 65
(pk 7 18 0x5f93f1f8baac4e9141a1cda64bc583b6d79c0f0dabd03fb4bf1b4076303a5a65632943bf96d5f86721d7eae78b5ea0d660783395ca84e1a8dbe2d07027501d6e0d8f14a4bb4b484d0c9eaf57ea4d3e3ba05924895d684eea1bbb4dbd64576b18bf2e6e5ff6a7e1aa0c0933bf82659bb43eb487572ba49a93b682cd6c978b0240706702d7b0341bad3d03a772d2457515ca84f02b5)
(pk 9 26 0x1ded1fd45b6ed8f79cdced6336ca97e0eabd0263369660db6d01c19c3929ad1f9d5afd69f6b09c8ba697adb7fc4e1331bca1a0fdc0cf757d7ec943bcf2042c8fa3205ac816e0baf7a49952672d22ba06e85b6620309fadbf0d7d87c640f6dbdc1de321c5f572049dc62bfddc99fc590641d981c2f6dd78b566c676af62800e756b78d0e810e4912673189cda0e46e570af6b2df81fd6409e7bf7516bac726357b439155cea272f63e3e767745757951d8af3f993e636bed921a2fc4591b6bc58feb494ad1cdd499c3ab63758ca5c35d7da759fdb9b76122ccead446d2717d145e7daf619f21b549bae8339d5a1d920677579c762ceda54274ca7779e5a569fdf6fd1e2a39166b5e70390c775a506bf99706418584d7b5d818f52720755e63658a8feb5e703c07526bac885b75046fe7478b729fc8ff22aed00ea4bf24a8ba84e8a0f575e80ebf97ace5e9ba7d0d02372703c2732435a359258c5ae587c637f2f44eca07628d506e30f81d5e2d2ba29763c0f4089d5ff6cc48a04b492f23293918e9c6b4b756d4203197d09abd0e52bd0556a8f01d7be703d94ba5e59f2c3ebd97efe22a5)))
(br 119
(pk 8 33 0x2394b19e2ada964bf4b0046b08d4bf7f6597fca747bc0bb5365c1ceeac11c5d694f72538a4c6a0b2c9ad0b4f7e2e11ca2ff294e969b0edf68312d4ef3c6d197595142382c11ed39f194eff8b959e4791a2505933bec56c3da3e790f933976756c2353872f759d3a18876ba81171a93896cbb62d4b215c083adb047a72d980f08d5741e0b6a5e7872df138953adb79c02ba354e262d4147a930b9abcebafb0989515ee1a29b3952fde435846ab31d6e89c0f5b4a2070fb6c5c3b0bf191f0211ad591088a96fd2eb6cbe0b5189d0efa3cf6aca3e197524408daa452b2c920e5a9ad3611d0c53140971b714a3ff044ab94db2394a4681164b8f3d3717e997dd962e9abeb706d5a3e2d174914f1709747f1fd6943236df99f)
(pk 9 33 0x8c172445e248c77ff479efc0e179b56823fa86751b4b233145927167fe1f9f3ec0a1c16522ccfab33e8111dd03c0b4ab6ca57b5d0facbfe321a2e8113fb81ebe099cbc47f44e5a821a1f2497d6c5d38ce6b9076296fd5ec6a5f53a7e9b0d0474913a0e58ffc56da0ae63c0c8d17515989d0e6b5d05a0d1e6fee232ff69da76c55ed4e47572354796c165f03c54462608c4e8af2f3ad5d6ffb6c268317a3c2307948b67c592d815e8b4f3dfbfe273aa1ca5068a5f9ac8c0b33c5b4428dd47ad56cb31def48381244c060f1671e5ff417ac9517cb5ff294fc5416bd17f6a18db5e150b4b930880ea4dda5d04a55ec3979e010134e2735bad149179004aaefb827f72f1a82cb67b83d5ecb5947e514a3c465a9ade796ca78717a0d9648bec6a1d9b97d0d84273efe3d3a862edb2746f7ef743244662967c93e2963cb604f74b194bf693e3e079c63475c7818c1ffacc6dd3a950235c5e6107a74a74b23d664e613247f69461ac78d71a4fa4435861faf1db1e5a2329cba1899053f1781e8779e48847659b91e5c3e7923497f))))))
(br 221
(br 68
(br 143
(pk 9 26 0x44eb4f8ac9d04b5c5a7ec0640888693b9789ff9dd7d85fe407318ff5e2d03d7c17d1527db6d3a07bac4e6e0cee30e37e23c5a5e8b6943b9aba691f5e0d270d57c0797b698c8f2fabd020eb838bcc685924cf98c6377619c6bf2bc1e137cd71c915e1376c3174fa0a985b1b0e46d2ff1cfe5de318dadda531547a450e1673f995fec9335a0c7b6c5cdd0ec898c4e13a460c759797c6a6efb38e0a1c0f2907574babfcff066313e59041621444338cc7b4394de975b24a413f25b67c9f758ee5aae94aaf410750c38c0e2854b41bdb3497fe2c857db24550e48b6ca6072fc9f45eb27e7422bd8cdc60b191596c340e976d93eb44f85dd578b3f596c3c722b6c3b51a194a7c5505d7ce18d8fdb66b4926f381e353e6db8d3a8343922f398c0f2ef203db654a319a1bdc6a0787d0e2f79de58e8b7efa531046c7e5)
(br 139
(br 174
(pk 7 24 0x59fdeff0c53a9f8971c261f2ce1db700e851c9ef44f39ecbe860076ea2dff7098034f7ac645b1aed0278e332f03ca729d6dfcdf4d96d0a59efd44bffb40f06e520d1e121bcc081fbf7fd725f92fd)
(pk 9 26 0x308498447bdf790d195128f597cc7864351fa0f7670ec6e4beb2181c6e461a1971fd262b671f9f38ddee2619a8c78496e5b7ac070d82ce3328f769675bf49da9f47a0925fc8bc6869f4507592c72596bf8a98c87da45a27db718eea1cf75f0998e6386c65f6b8f1be89fa2962a79df21b7005f7ac1bda462f1e467e39ac312f849b8c071c464b61be71fdf54ffc2dc23b8bcdd8ef70044ca4c78f2d89ff719e11612498e11e33593eb675994321411f2c9430e57143fd21c8581a9f38460364bf69c1fc741077ee639562d3b84adcfa642f53437697e8835e30d8d714910932f96dfc5b18eb4dc8a8ecf96d126644bd7116af93ed6ed2984d1e2d2465c5fc6beb3ce34ae22ad466b47969dc244be137a437923499201e748d8d0ca77efc5b016812f5d1a9f51d08e120e2ac63f48558435ee45ace188d43d076a49fe0cc55f431ad15679d4967b96d0bbebf063da4ce439d29d1d24bf83c2fee5a6257d718f6a25347825bf820ba714f09d7da9d274aa186e5))
(br 145
(pk 8 22 0x3dc924ff9c8a75979e7fa123169c48ef8cb7123c60b1bc08f382cb48cf659ac7129bf1ed85f6e98e8105c32f8be8a2609a7d8e9e924be865fc089ff3dd530fedd8d9514661a819be260dd1206c62b69b08969c3e0fa750df6dc67227741d9a8fefa25617b86a07d67bae99231fcb65fed024fbd3dfae402ff8e2c4cc3911a9e72ea2869d7687cbe331e6f82343ff9e72759c64235a846dcca5ca7db1be59e7bb3e31fcea6438132d7d45e947c1)
(br 141
(pk 5 16 0x1ee2a41c56ca52afd4615afc4e960104c63f1952ea26e7ba98ffd60d5d862f86e1)
(pk 9 33 0x9c9d2dbfb8c5d43faa2c94e8ba1efc2e0f05d4e16cb43f560109c470be10d86919b6c21f175105c78b4cc0788a094c0d972a5f09164a936179e9c6a3f8227fc2b4a7122fea61f18dba194f025f5d19008a855154e6e0389c1246efcb617db4dc3906ca9140eb4fe159b29c4e0f01e2b94bac6861a5e731916a71fe1c6a4919968a81effb248c2a43ca5a491785edd742bc67181ca69106d0f03f443eb179949c2365a72fae82ffa54a78141750362df3a4b281e7f4182c235332c38c6ba54ba4e6e2d3c5dda211c14097cbcf994fecb17eb41dfafb4389c9f82833194a3cfa54da245fc5d929d6d87c22c8aeb098f2804772d46a325a5d0da48637f24b6c659d96abb062ead5f16e049b6e827b951241e8f2979d0fd253811330bd240b2a234183fd61b3dc9c1b1753808d40116e9e29b6c9276050e5332522112d26b23a83ba6d8ba89bafc4e45a72481c5a5b7b8eec64133bf705804ddca61fca650be9c1e3724e585e8203fdc6bae43e326eff3e37654d87ca68216a49b94b7e4b19209389380d964f8bc3fd67f6498ba3d77086a7e878e13)))))
(br 143
(pk 8 22 0x1e725a8c81e3a7c662db0c9cdc27ed35995fc2f2ac92dac65fa44272440e00e5492e329e584ea32584c07917ceed6e47fd12f29f4697fc65fa983e57ac13c781e9f2d57b5fa2b239071077f2e95b2c777180f876484e1d81196143bf868d5e72d515453d318cc264b1e7eb6e372f0ff1ec8badf4b563b2afd4cbf4923dac038c95af033cb7e3db0b2404a93febf0bf08c97a8b18ca8132fe7b68bfc682cc93194d9cb99e867ec2e541bd617c20714a4833c6bf2eb18afd2fc5345b9945235757ea3b679ecc24a44645e5fdd0be59f2da5b6fc6da15cff579c5753d07a5a78d925f9794889f35d3e6bab69cc165a4e2cc604b99d307130775f9de9862da2f1dc68a4a8775d0256792bf4fc0ad)
(br 155
(pk 9 30 0x229b6274af9cc7f7e5deb2d50ececf3e59c65e2d493597f854ea245cab92e5b85ecb51249b96a2ac2a73e05bf3a9c5f222df844775eb3b19e015cbfe1a1f150757546331e16efd720b4e83a4b518b98c9cf9f65b6cdcb5fc7f158b92d3f1c9b0a8c678f86ae59416a24fb7270d5c6c92d0d1516dd5183a0b7d94c08b57e8f866527caafdf69fa6c3e1a27434783c8f79c1663371302ad3a271129f384f44577e1ae07045691b434e3ffbec271c84e7b34932d925847b0ce7fcaad38e05e4e35f926f506179e764a748e8f6c935c8894a0ce37f1520effc784f942fd3a6799408946d455397e4edd5ae4d65fe124b2b3b3fa0e7c8a5d4fc57cebd0a978da1541dff40a6d4594fe834b0bdc60f033cc8bf8c7b408d5e43545bab6764b41a6c0f267865394e5b30dface5a53f008687df60f53af)
(br 151
(pk 5 15 0xba0ea2ae48d6cb425e3d794a3d66db03c2f95962f)
(pk 9 36 0x14fe46ab6fb516e5aba08f1c9bf380c6e7b7194c011faf16d220b0af23f29092ca563f3209de84718cb94b6c16956eda9b8ab7594a3e75d794d7b53cf94e9fa32bccc131992c5c165bda27ebc1e1986cb29cbc1794ae12850d6be9c26a35c96922e30fa1bb464525dfc0fe8a3551f35eb71e1c58fe6e135d1fe77cb8c6ebaf3ed97ea467bcf3ce5d46b6a2bd75a7d2412c235eb60093bade7a3ca67f291781e11d0c645d72db1a1bf9295720ebacf34e9fa6d46518756b5247f5329258681eba158de9d3e1f27f1c5b375cbac4a4e79cb5034f5069134cbc52771a69bbfa2292fd6c08b6bfc6205fd6badc912ce3259cad6c36749d126ff7c2b7f27c3fc63740a8b8d7eced741e062fe259c59796d9d922bac708869c6b4a0c5a7ca9d785f9614f46bd721169c67a8ebcfeba1f6eac16b603f8de7a742da26596908478f1a774fe2df94d87c9d1a1131fc787175e0f2983e16909e514dccc238bf683f0c53b751a198c0f295d4786ede127caf13e234ba770952a145b274e8fe238ff7261eb5e8b7e42dc2f23e63f9f94f362d94d9633c169d03c3fe7b6cebed479ff16c9c689fa75180e5)))))
(br 116
(pk 6 22 0x2fc3b199cc91bf03c4e9d59d2c3eba6e2bf6af4a713478029f5ebcf58bded652a29c06bc7953aba4802642a017931a9d5efb19248d)
(br 46
(pk 9 30 0x4f86e4eeb09c8da491c6dde909cd3abc966bf25393e5c043ad4abb8dbebd2d2455fda5785d6e5004c9e49681578d3293a2eaf5a277584f1e4b2be9c24df8ba9e8c0f125d652f2dc49f3c07852dc9c5d94c6bf2d247b7098fc9f2febd940492574ce935ace45bfe2f5ecb23507a83676ca17896cb14157180ad619f2be04811895f4e71af5e741b3bb320e3c5afe479385e8f8653a44192a0f0990627154343a055c0fe4719f217a3dbfd16a1a8df42a7d5a488bc1d79e87c6f229a92796e9f37fb471dfa75361a90b4cddb65cfa0f06afc3b2738dbec898dda7696c088fc85bfc26ff585e977d5a2db3a292d3e49373ed781e37eb1bf1e6e4e7585c9c9dc670d5c969d65465971cbf6fb2b198e171bdb8fcc22e274a947956997366d83da720e49c2ee62cedfac48acf7e7bcd)
(br 96
(pk 7 27 0x6b06a771b26bce6bf79ec883a71d380573e487da0b3ca9d0d5d763c5caf078af3ebd1ba7a74a7d7f0e64abd0c9838689d8e5e2eab95106cd5ff9cb29d5e07a1d981f9f66abd69da59dba4251952d42afc875e731781e76e49e72cd615df53a9)
(pk 9 24 0x3e66f9c447a1c226338b2dd27ce06212522d22458d0fe701248948930715395f8cc679733693aaac0f76884b22049f31179cac458707a819165a04e50e577938abfe6212f3ed8223684ec61b45ab73ced70e489e708b98df7c09cba5e7ec5bc9f3247b472035f9894424cf309244ddda8a244db6609ee99be77cd6636969753bd21f29402fb947b16e5ace79e1c5a9136dfc8adcaf8f0ff1ecdf23ead1915b85e73fa3d7a5e2ded16ab9f3079a4ba0be2acef3d799adc869257b597402338e57bcfd62e179b95e7ccb630bbadff66a14cb7d7249731be64a894db1f370b9cc72579093adacf9895be34dbfb0a8b80ad36e9c2e91103f9acf1db67f6595cd659fd09a3cd23afe60f2bcee47c30a73e7113ac2e4ea72cb6c3d57a7d748b12b1c424aa06113a5850c0f244fec6524793e690d29faf296f7e186fdff0f883db538d35e41b736c7253f9e1a722278f2c82b9a6fc9169c9071ebd1943c706b7f66fb1bdd122c61be4525a3357efb6f8cfeb8f0d15099222957ed01e6d81e7352bf2ea7d96047025078fe71ba915fb42b5e4f9b9b7c6a70d769b77ab459f8c1e692fd22867b0cec9)))))))))
(br 186
(br 185
(br 98
(pk 8 31 0x3e7913ce5f45271bdc61d8236f17ef42b2e4f51c54647cf9a01d97942b812ce77047b55e08a7dfc13f9dd29e72de1dfd719fc923bbb59a2aaf7321ff58fc6eb6330597ccdf72779d45bee31dc9e49156519769da5c6f5d8f033a3d5e3b41fabd149cac6f7db8ccbb7823c1ccd57b991efe424c7e1c9fc92a2af79c771ae0e84716d672b48873373e7750423963564877488dfde4f9d5daf2110bc7bcefb7d05bcdf0f77a45acb6f306e4f9aa24b7d27b1cfb945cb2ed4fc3023671a48ea0a296d927d273ce59fccb0e8cc276b31e7cb25797c5d96042ffcf220f2bdf4dcb2a76453e879d46f0de98b113cfc40f35e9f2bb388487200d8cfcff6441f922d35fe731236f38f2502fb3ccd6f123)
(br 182
(pk 8 30 0x27de2158527b286b469bb3805214fca55c9bb29fe9c3910c7140d93af23d692da0f00f53bce71298714fcc5783f8c07b4f244f90be456ce3b616bde240eab653a559e1c80f7272e9a2c1c5555ba6a1e71872d2707e3b7853e440eb790e0fbfcc93220f1c5e643c6456423c929b3872f9b34e9407d9e03dc9c96900f8578dbc8587719e6bfee85bf228f43150895b8ca474a86f35fe7702be7f8ad9df31dca5725a5b49e603ecf0e57f87a0b6afc89767d48471cff98b4fac5023b88dacc89092c457bc8f4fb2681bc4b4b8cd258abcbfc1e1377bc92d9619f4e7f0933cd9bd64383979ae54eeb820c8af5a1ade59cacb6e307a91)
(br 82
(pk 8 25 0x98da7cd6c74782caf09c5768279a1265f23a5e5b3f9472378871b10bf622347a8cb62aa741259e6fa2e9e1ce8f9435b1c0759ceeef1681f583f0a925e2c26a5f351de259f3e40c44475e7e72ce19aeb67bc53eb159c76079f66f01e52492d8a845f45d3c3be51468ef38ee67fba688c23f369883b287eb79e693b059f73e757bc502b3a3caf4f65517511ac40f2cf471d5276006522379c3f7d282c8edd5c6f4b1cbe749fd6f408eeef08ac40f59f0e2b)
(br 133
(pk 8 26 0x2bdf54ed35bc23a0b9fe2711f872c889ef709fe8cf58910fc2adfc54f3b8e7c006eeef10ed023b9228603ade5615cc5856fbf679ca2f3c3538b8d22a9f5bc773f8bd963a551df6b7a44eb2440f033fe3a95a8eeb056fa5d31cfc4e27b9bc65fd1dde2825f3c4b8c8573eb128e554e5bc8fbca761191199139cf99a6675bfbdcfbc24eba399abfe429734b6fa74aa2c778a9d6f51de6644b07384f1d1dd34c8c384997de2cf32ff0f4560f)
(br 161
(pk 6 21 0x191b9eb4363f3235242546f02d721265f1bc67eecb359475b2bf4c522b43922eb47bcecb2d81cfe0cf7bf58def3b2cd65b7517e8df54e824b17)
(br 74
(pk 8 33 0x1d646f25bd96fad3857d924ddc62acd07e11c7997672b759e714a3473c898523bbd7d1778a9e7c2429cb873a517a569f06fad02873cca48e964bc226585ea4ee15a44a29f538bbbc22f26788b96be08e7cf3109244e664ce95d61343924222e47b8fcbf87743923da17b347349617d175bd3e70712657bcc774099ac3da75a91591ecd5f43c3115f4495264c5d3e13119583f3a53cc23e2484165df10d4f1ba0b330e4d6504f32d233c23a8844ba360d978578cec33e3c56fd22e9ac164915652cf8d47708e03af5e917cfd0c2e495f7d8b291169e31bf596d4bbe5d62e03a189849f275fd8f0e2b383f370989cb4b8c6f3cc3bf5d1cba112a091d7dee370d89f69d66e2ef29f69aff1d7679d2b99db463a58251ca3f69bc74af32e9593e91122b79be7)
(pk 8 27 0x520fdd28b1271dc8b11c2960e693cd6f155d101c4e03cd30e19ff0bf603388aea1e815bc3b40c5e736d23bbaece1387b911c1c85169f3f5bb165390959e5217ec51ecd27217f4a8103822b3a1606ba57bc899032f5bc467cc1e733ccf9a4433c0899f671395ea5031de6796688a50f676f9965dfd6156594f83caf78bb11c60f1daabf9a15f60fc01ade0381259facb2115a41114fcd035f2ce35d74922ae37953a7d6f0981e8785ef387560f5d1ae2129f5a628469f6b1e6ce275bd6cf3335e7489c42c5bb0a9c5df6ba8af22af395ff56f17c4c57a900c1db98f388e69c4e94f3244ee7cc5e08c1eeb7dade37a1eb132674a078cef3b8774580f4bc9cb6489a68e2c807a2af42b8399fe64c7739b695d3ed0afa577a19e7e23bb83f2b)))))))
(br 113
(br 50
(pk 9 27 0x32fa574105443fb99fd62ad363cf280e8126dac6bc261df2494f0482ae866538dade75920ace192abe169f985d7dbea741248bfd34d6b67feb4ce641c561179e2ac071ae812d4467f2426796a08c94a184cdd4e4e17d6717d4ac33e192a0da8b5802561adbf5871e19f33c5287a0a8bae9c6b7993e86e6156d3358ad67fa4fc6f0c9cfa01dff1aaf4f9f183f8706774d3a4a3d6878acf343ca067f5993590bf40f4faf3ad4e0142ade8714fd7672d4af6b2b8ab092502384d39cfe9e659e6b432e7715c575211d9da8eef074770dbce0b650b951b9bc2bee2083de61ad5dcca3c3384ad0a99e7f099845f6e4faf1ba1c024f28ef83eae2741149708e35f7854de8e7f05969de27d7da324d31174d169b39bfc1ce6a39f177cc2e777d27ce6113709b7d0fce7d2b21939ef94f3f1)
(pk 8 24 0x6454710f47e1da7c23e23796ac715f3969718be0f1481ef3864a9c1e9c5687ef90c1dace595f2d3472b90d3cf9a1cafb39689fb476d78ada6fac8a17281c5781de664684bacfa77398f983c5628f95e2ef4eb1ae1c56b3f0920abc4ea72ca1ebd1597855855e528cf8d91d3acee43f69d7de13ebc5548876b57191215f4aaac3b01ca3f183cae3bbad690a67c53acfd6c267a1eca8176ef8fb942753e26905fed65617d2783d7a325a27d3853676151c6fa9b0e08ac8a56cf89e7cf29737c46f337cac2cf475a502e60ec735a55e1b27b29e6f9f4d2cea3a1d1638c36b7f8030e457be43d9fd62bfac56e9a11ce62eca7737d6f68fddef98bb28ee29af3f1c9))
(br 221
(br 77
(br 136
(pk 6 17 0xb66e2b6576a9c3b0889247a97f1717987ce2892e9d0cddf62eb95bc1dfa371901071b3ae5be2d93899e76559aebcc2d92467ce593e6f)
(pk 9 30 0x13f5e2f431449d4ebbf437af0138f34b38933ad0730bee5005855ca7378b54f6f992439c4446ec23b94a8f51d9afb7981385399f6ce1713136eb5df42201f2da49b59e99ded47eaaf29678ce5a4870799a2be5b793e9b41c53689f52c9cf22967d44caff0b9bc9242a7d4572bfc6f5ae730d49c66fa4b12f284e9c4b0be6874a2cec023ba7ec7669cd66ca1109cbd4e495ebbca3f45a44ebcf30877300caacac26915b3348f57ed15f85be37b1d36f49969c11d781e9b4787c23bf994b84ccaae2ba49943a4f28c5f344f865ef685207eb1d73e3319519847d0d67099b8bdc69b3cddaa23793d4e493eb3545849f5fc24571701f950ddaebba668b94ff595be3083e7ca7eb1253cafed33cab023af6e1995c2f07fd01e9611c5725badbe79e53c809147c4b0f9701e2fda4f2bddafe655d2eab9e67f1784f1f9a4886fabd3abc6f5a5244961d823f524af3775805f49eed51d484e4b53922cd280c4b9084e839bfd6b5cafb39e46bb7328f90afa5c92556f249599222bf9ee83797b99f6b))
(br 95
(pk 9 32 0x893a8c666b768b8e9caa238b7d4535afb8d0acafa617faf27dda5cb381c1e13b4de2d6f07e5b009090072f83c01a05e2c22b49e603caf5d6e9b669bcfbe20d6193fc8ebc59937db8df4f3130af7d8fa39ffacb36575e4807523e75eb3bc84f7cf159e6905597e1acd675d5ea8b24a4ddd4a2ca19f69baccee15e010793bcb7de23bb3609843ec72d8cc5d95f53f0e57874eb0acba441ae1a72ce40d7f83ce6b7a14913cc6b8737d4891f16298132ba479b2b7c81735a445537ec6f80f5864960eae9ba0b7c5d4e52273cceb48d1c819e653e251ce679bc4918607ece2e37cd2453e799ade36646290726e4b4d903cdba157028279844772e9bcf34e3309dfc112903dc6a24b4fafbaccd0e93fe2dfcb1cc5c02c2b5d02c745292f8cd36b9538a4c3f4c75a4f79f658cc773ace4c6ab35a55bd8fd7b40b1da499e65fc85cf7f2b63589d363e7ab133dc3a13a9c6ab5d36c9dacce6eeb3a0b1d725f4b27f7c2fda0acf319f68bb757)
(br 68
(pk 9 25 0x6ff618cc9e130e227179695bc44f309c1e28ff594be23a1c4909a9c9e59c4e3b96ebd959a79a1fd279d5e49c701eeb17375396d042620e4e877f1fd95be2e1351c9e17956cd1dcd2089e6eb2957ae947ca63c32f807cd43bd2813a9beff3eca11271587dda4b1af342786139564f14fd3cc27752d20bbab1c55ace3af6b2279f5897be02e020fca5616ff6af9e6fa8682dc9241758a56c966e2ae9c01e71caeb3cc53ada91698740cf8d639fef9b583c8b031dc6b1116dd4815f43bed0c4937520e2d6815a46bc7478ab3cc24eeab89f2743b7ce957f8b60eae8bb293c92cd393979757cdc6349693cc8c6fcc5bdc265b2f924b493dda0eabc770ac5e3b0fe3beb4889e077d67cc1e522ac5304b3d3ab8cf57a8e59dd6cd3a91d2f21dfc40fafce2d28f3b9ff5b0ee2623c9)
(pk 8 37 0x9f046699584ee7d6f3ce2281047b49d6784e2e490757567a90aebc557e75e8ac4e15e683aba9b57bb6ce077753e82caaf862ce57c676a7871177d2c593d690924f526f3e6f31e53f8545ff5bd724b79e9b0f807849acb6812188b220ea8d742f6e7539a9c77faed172cd24260bdcc2fe3cd3cc9f52f4835af654f23d9a00af5ee00e58a66dd6f9beca9f4313e13e6b68128b7d493cf323124dd5e37804268f6f8ee5b173cc2393d221263c915f2cefaca2e66819e7c018c93f97ddbe1dc226f27dac38ad93e2385a6c1c9cfacd370ec6fc219e1d3afd24fe380cf3eeb37a72781f9cd249f522ff6873ba261cd4e271dfe9448bcfcf47))))
(br 212
(br 135
(pk 8 23 0x22960eb6aac3b027818ab0e972219fce7957649d45487613ec55ab857c8bbb9070afb87186f49e2dfc57cb5214abf78aec94391922019e72ba9df32d20c557bc99e70eece48f071d275438e955de67b8b071129f3d1c7486d0de719e74a11e33dcae2deae870f4e9491167434d9ddce950e2700c424a419d0ff38af02788ec5a72438f1b99f30dabcdee913bbbed6f3a873c19cd6f11da1ec890ece812ba146f06ca3f9c46cc81881c3df32710e4feea122126ee74ac901c23753a502245c6273a4b5475a46f59e85ca0670720fa909dbcf08b4df60dc3cf36721ee65f4849c5b5e2bf793f489d26ee3e7c65779de2fa9b398ecf2e3813c9dbcf32b)
(pk 8 32 0x16637a079a0187cb8e6325759c734849c66ffe4710742b3fc7b97e0e39952c583be337167fa5d9b79e2a49193a4ea488b958e6a43ce01949ba0658b2e15372b5ebdd67ed167f3b08de012ce8508eb3778d9073fd3967438e7c648d7822ae965641cfe2e3240ce96e132f8cf2709dd2a08575e6ee8759e59c28cbb3f0729de227bd16700b2566f15e958ec1b09a15042bd9d255e79fea90a55fdcb3c33c9e19e757b2c6aba331655c4611d0d931eeaefa133f9769c7faf11847bcf390eaeb488188d0729a385f2b08f1f921d4619fda0f972d86fc24b7da0a78b6ef3bfc97c5b5741768c8a3272e5ed99cb4544baf0770c755a4736eee0e4f7b97aef57a1c38deb3d0b948777bc83384555accefa86af53838abad2f3))
(br 103
(pk 7 28 0x11f9a8679bbe8e2723a2b30e596f276df79ceb7f5129259dfda22f5b72e45c1e17ca3bb81e2609f890cd62aed2594acd17b092275adaf0ba48d603801d695bd0281845f3a39e6489d20791dc9da2848fe916c3659df845911ca5178c9d8bd1c5e82b34389c910f9073735a0456cb2d9e6cb9a65bfcf984f227f709802dc3eae5791d4f)
(br 95
(pk 9 29 0x1d601cd76b256682bd51f0922cf8ba9c51f84e123fe90c6f1ddd6a77d3ae47024f0959db44ebdf14d2454efa75ba66e580161246bc772c5c398548f308f911e5ccdf727caca4c2f3bea721cee719530e585c1efa7da228b7d6f699e7b9ba1ce3fafe3cc021f1527cab5712259ee93e52b45b5e412308c1e08871235a411272eaba8bb5acf22e5daf1fc4ca75a61078463efb28fd2bd222ab62d8debc3cc8febec5bda1acf9772fc4357d8fb9a6eed151779413cd3c795c82a72de4e2d95871232db03940456d9686c7ec2f75fe4e07a2b8c56039d7c58af74a044240778b51c22b36b0ebee47a288c561365956577d3240422f1651d936d15c1fd6138b3939972cac26748dced270795f44235909e082b03c9dc6ae23cad694759c8f75eb3ac5b98bc9348b3f3fc3b156bfced079d2a8ea12212f716fecea19fd64112669d9e19e75d9ee603d965aeb24ec0195c424d6b788dd2de7583d5e233fa1962ce98707115a9a3fba95dda33d47523cf19d619f0369a9c3ee38574d40ade15d9c117272158715c1fbe158fa576714d273ab2c2bca87f1777)
(pk 8 24 0x9f0e79a4915175994ab33f0941d1b163ad4a37ae844911229f1239567bd7b1ff181db5a91074fbcce3294f3f266ef8dcd6f49e6a757b7c54049f1e7be647488f3e339a28f32340d0f088383bebed0c7ec33ef730b9924fa6f1849af84aea3c26df1dc0275f93cc91a26392467ce2f151cd246601d22af3dc4d1e2711e6a9cf7fa7d520889c911233e53841dc457f8de1d89ecc9f61a251ed27d5efaf2497999e79c83a895fe4f3244e6b6384d9e1789bfac7e12c8e70941ce128e945ac07b3985f4cf0bd177d6659b2670986512e63be8de5b2704fb41e03c7dbdc675fd6c237a0a8a8c3e2a4953be92c5cb66b4f)))))))
(br 178
(br 174
(br 160
(pk 8 22 0x1f80b75d81880195bcfcd07ea2855dabccdca33de5ee7babe7c0159e7a5b68cfe573db2d0e9e9ac665f4844685651c53ef73260fc20c40fff8afe711eea7d2a8e2ee3d37119e5761f371d9ec197cf44761894614978ce7787b618f496b3958678cb4764980a7ef2652802a38d25a95c56528f69fc850337610fc0b5179b93693cf47f7145e4e3d11ae4717ba141fcc42645a3fa27f099)
(br 120
(pk 8 23 0xcbfa867f2e54659c47f4424acaff715f66dcbb5f1b94d59d6f7932945e4b4dbdfb4fba72132b995472b8cf23aa32d92c36830983683af3eabece7b0ad065f5ea1d045eb39fc26577964c570de575ee5b10d65f5b50766519ecae51ec67c4523d5bd3ec9dd1588270e8eb329a2b0f47f8319a7cae5f638310eeeecdd3446b13e7473a45e5a4a388cf60ab8351ee976a388caeb164c74e9c8e2d4e8fdff02dd7bbfea08c9b9f7cdbc02a33e66f3f84c58dbd5cf273e7ceecef793ed062560aebcb3f36713e314314714fffd11b2a7c9fb10df1f60e22c3d21d9d1c7d37a0a9a71)
(pk 8 33 0x3295fc987c8cce4c46b6ffad75c8838f8ca3fc25e7a153e7d0f991e7c769884cc2cb2d11bceb5c02133200319ff5721f1ecaf47b86899b36566699ac220e1db84acff4acbb9b866693e1196c8180ae445afb3fd78bc9765751133be6cad2ccb15de475861359a7c64ac8485dc0cae8caf43ed23d8203f573bd863ddaf3ac547ee7d3a59a5f5cabc3e015890fbdda9b5190e7db95e34574300a8d62efb7a8e3781aae0edf45637ade5d57865f3ebf9f4ccd66e9fa88baa27f7d19aba3d28c51597d0c3ac0a2874dcd6bb51d1fe45da3a3cbccd37cb15c55bfe5b77ad1fd77e2b179c194de6a0a899776f2b19f3ed1a9)))
(br 120
(pk 8 29 0x28d9cf265d9e64f428bebca6bfe1d69ec700bbd67ff9339e62ed3c77470ab0d8967a31e634eb37cb2c298d7f928e5df958bbc544cc84ce8bb787937786d78a993cef8f70e0be8f6787febdbeb79943c11bcef162452ff7d7a8df487e7e65894d431ee1c41798ad3395d66df15f636f6e75854625b216629099680cffc127eb161265100dd34ffc394d0e572df267347eb3b7cac51fff6790cf75e5728fe90e1dacd474122ede7ba596f37b2c7a10746c5e4357a0b15478bcc394b94853d7514264b638dc8a90e14fc3497de1ec3b719e6b38c8e237acf0fdd84faf2c4aa8ddec26eb7d1cbb7792fdc5dd9eccba28fee2b29576b1af2782c96b79648b42acf0c3282eb1bd466b7b95f0a4b377f03e83d622c5f596e0e9be36b30d7957ed)
(pk 9 28 0x4f9b86fe4fac910fc0286196441e93c917989e560bebeecce68ceb13ccd104c466e010048b770ca304ae5d950af3fee191a434f2ed7547eba8dc339a7931bba88bfa322f05cf9dfe24f5216a7c26230bd4967f384634c90c1fa7db9e576f310ca7ad3cf367922372dfb470a802a2812942384d46dc35764f3d86e65c8b8d0e1c0fc5b2bb23e5d4024f2bf7c8257c9d8eb470f309b7fa195a1bba8f3e9b4195c261a7727c23321308e015e8693c52e6a449f169bb8bd0ca565af0093e14af6100b393bfed113e1f9bc3277e6a1454021af3476f1bbebbc019495de72ee8af59456eb2deca3d8763786bddf4aace75a7d882f79caef757a8cabc8ae34574f2eddf0c41bb3d8020fdb866c56f40c3766f5bc922f304dddd67da15fd6dde2f3b8dbec26fff1edbec7ec72f8b6fec2b97d7596f1d94ab3f21971ace1f5ca8922ef588dfade759d19e7dceb5704dfdba5b00ae55ea379dbedc3a2bf36ec75b757952ed3d943bfadefff176a4a985ee6e87e59a3cd5c1ded0b63d8c5bef727aec2b673ea4499d957aa30d3c4ca58b6cd7bb292c9e575dc11be3d)))
(br 98
(br 120
(pk 9 25 0x3bebd3e57159380e391090240ecf4eee565f0fbc9a15bee33cd55876ce4e2c072169fe653f0713a9cdc276826f195561d8ace639bbb9e6df718a80ea69f55ea7833b4dd6f51295a6734f94d3bc9d054e3783bb6d9c617d5e8de4f3be9c34351cc7964963fb7154f8d8af03baf1395ada1fb38bf3e2a1aca3289cad02325957ade0660c99cadf3138df678529d466eb7a05da038e6288f45f9a0c16ed3bebc00f6a93644165935af86cae2bcac4e4cebfcae79ade1a2e1c924543240e9cae4929b0a46778a2b55f2ca9d3e6b63b2caeb788dd1cc9fb796f3257e99778cf31e15abfb46fc903bbb672c92bceeeb380401a04e62776b254d556df206de139092de659f2f95d923213f68e654bb3cce69fae455065b4291ed9dde1f0ed9c80edf5bebcac624367211451a59347)
(br 192
(pk 8 28 0x335bc32792454962353dd8824961788def32e22cd1dde7acceb95ebc4ddd46ed1524bc9b1f93cf3416f9970a1b98cb53b9a062a4927869b92dbeeee43d028193c6f3a96cdd0c964978abc3f10f459da7daf79307e576f8df034f4239c90f09c8cddc221dd69245d96b91e6dcaf3e09f765720eed79b7c4e34c2857a459ca6d9a2b3e4fb70d1de9f24a1ef3436725c81fa77708f070c852e68ad1a1876570099ae617a22d8f86525da43518cb71653c336719b3fbe0a990093ddb5e4f83fa705b1b27891b3ae58fd2fe93e47b2cc8a8916ec94527cdfe847e259d5efe2f7699623a7bb03f24594645d5ffde5c81a1f4eed08e76c308e12b)
(pk 8 37 0x1a6f232a301c345cdd3e4fbb55e33652df719e234f5461f32f354e019b868eeebfc623767f90ccd2e9f3f87cac535a7f437bfdf446424633d9f08b17f33ea7d3d5b247bc1cc03207bc93b633a7a22392ce518f6ab2ff11a6d72a30f8b9fc343937669b50f7a3de1ca6e14f72ff617369946f729a5b7d40971cd4a558969f7b94a1c85783b389f669b5731d857fcd6bae4966b41958bbdd3e65c5769032f3cf9c3432e98eee3bfaf773fd7fa187d3ee659c8c91bb26c9fc7be4c5f7092d57ae446f3de70da8379aa75ae81199fcaeef0aece79af69a4259fdc40f35e445cc4f888cd730e66d4b962d55876eeeaf243768128fb584276f3cab0bd4fa1e5de5cd4e13b1c8f346070d370fc1688970fa7c96bb53ace19447bfe9b868766f11e67fa1555be622810ed7f86347)))
(br 86
(pk 0 0 0x0)
(br 120
(pk 8 20 0x6f5d53aff3cce682321195d5e194f3bf283a59c659564ba59ebcb6ef4d88cb2360769cb183ff2eabd057f8f6eee38da731679a0623aac657fc151d8dd89df14815734eab3e6460d88839ea61c76bbb8a69978b7d15e641f19a361b127d2cef59c96cb4eb3933a5cfb08974e3b30b996faf3cc0927a6534f2ed3cc2faf6e2ed9cc94e0df694d0e995932ce18d893eaff1629cf7d71e9581886fffa9a3d86c968f56f1c899caf18dd8c23cafff993cc24b633a6d7f9fe9fac924fdd84c5db3925721f57b72bdf)
(br 198
(br 226
(pk 5 19 0x4f1eeb679c157ade3de489e968f44fc8884a1803d63112d6f48b4d67a143d96c9c6f)
(br 185
(pk 7 24 0x1f67c4fb7a319e133e941d3ce4e6456f65a07c90cdcb9e4134f49e9cc8e119384503948164c5fef2dd9544018eeb78bc793c2709e8d72519504e88bc3e51b7243672949e64f21317fcfdaea23f990619dfa55bdd35922de46a727bbd48eb3d78b1dd0f08d2264d8e3cc917f03b2719e87964e2f12f91ee32f01d635ee7f83b98b)
(pk 9 28 0x620c4020629f4b178f49ea31d93ec9855cc93b790bccac5a620c22e3f73715962a45ce4ef3436d328d9c5a6487732d2af19359c313c5a0c761dd6911cf93e322ec6771b4d9c844b4ba418f6805abbb4271e9a3f64c22813996917bce538d88fc96708da7069e8de3a61ce6124c1109e52ae8c4b8b4ee8f56734fc946bca20c4bfd34d069cd3379e33d38a9a3e9cd4e9f2941651bd3d278b9c4ec595967f16230fcf989d0279a7a522d9919f52ae86b071097cc6f1e13658bc9f171d85b2b87e212597f278f9aba3fe97b3d09c65e4966e2e9f2cae95dd341df6a05931fcee3603f5b66f9c3b8369ee452225876833ccb67cdfc0709ade1100604772916df5e55fbc2f8ec656f17bc88d1e8579c7759ced48884a7ae90775728c6d1eef0c41895abc267bb93911e480fdd2ace6f750da8960147bce855c94aa242bb55c3df91bbbca83e5c7df26e666bcc642f3f88cae854f7558f59ee583b8cb4973ed394f3eaacf7f279d3e6439ad57868667d4e6e77002a684e33e4c9e13e8a943e7d283b53df595d44fd6da58cece5c66eef4fbcb4c021fac4ac40889d442471067793038277d279596958868de7b5becf)))
(br 222
(pk 0 0 0x0)
(br 210
(br 192
(pk 8 22 0x30ba8e3e7f92ecef1a70f93ea23b30f68a72bd1a8bc5dadc9f51bb45d22173234f0a0762edf4317dd3206476a737bb7d398f6df3ea58743ad1dc82ebb59eea7dda1199244fe2f1b8cb372c2674b0af91c23247a3bef84e68d4a2cebaea25a7cde9c17dd0ecba9151a948b2e9ec3f3a9b8cf6571dda15e4c7724bb44311a1ea724dda15c6264887c9e28918bcbb4f2453eef325f1228f7f0a496e122ac22ea352d5e4de963bbc7123dfd3e4897f087723c55da3ba1e9f8bece112fefd780ec62b3e4ec3259c3f6fa670abbbad13e6479a8f0aed4ed1f9165d8629fb28ee58bdfb1)
(pk 9 24 0x27d0f0867a8ca4b9952c5bf217b70b16468388ab6260de98b7670aeeeeaf09bca8cfa22b3b4d210edccc3da0967b1b29a1f768c9b97d8fc042e79810f96c1f0b538cf193ee69fd672d50c571304d945de4dd4e5b6595d463c32a2c35e1719ed16fc7bc19f45465b35bb5e4267f17a7a76ab970fc0708bb728c9b8bd962bc7a04b509bc48f09d79479a5587b9b191f2bc97cdcb6cd0103fb3802a33a544969b19374f84c57ed00604130e8168fa720ebc8afe43b3bc4af5bef2bc0157434788c2600e6947b4fe51f200cd93e5c01324fd4689266e90a6c7b3849cc7c795ff0652a757c2f13cbeb2c26ef2959d9af122f9d6c6e3d04d9aaf1ed0d026b0f9854e1ef357afa788f8b91bb4f2a22f4fd740266bcdfe733cf88c8bc783119ef105a18bcbe7f1c50674844fb027daf7699b1e788ef29e2451644d3e74a17ca18b89f3d8ed946fdbe7bb))
(pk 0 0 0x0))))))))))))))
(br 120
(br 146
(br 118
(br 160
(pk 7 24 0xc9812f9849b22854f41e9b2227e70a533df7c74c521f781c2bc74ce6e9b99a6eaa03d9e3aedaff29aaa049ccb837f4a60c7d4fb15bef73e731334ac753377fbc2e43f21f2991354dbfadf769318515ec90c5cdd93007189070a3da0bddb6aa6e6cbaa25ea55488537aeb9fe1eee048ebb2b88720f53139ce917248b)
(br 171
(pk 9 35 0x274f53cc909e7963493622bfc1f87635dce1a8322ba97b2e37886a76d9a26849ce872b8bc8768f4c9a9329a35d06f51580b362ea120fecc0be5d9e5b19410fa0c9ea210ac50d3604b7dffa764e9acf52f3d20577ee7b9497c5f22432cfdf327471df0d662b35a294a881273dd0df1350545ff556cb73c0be61093b915c91d27aff0ec1f9e651cdedb3a97936db6ff4d01bde5d96e053d2ecbacdcedf51d7fba6bdc6f5300fbcc6f6fb6e8d3ba723bd49ac0e39c44b6bff07a7799769f41243810cf35624871c9da3ba68b11ce0bf58ecd2e27efa2ef9e68694d5eba3279b6c6f029d4bc6cb31706cbceb925d1761da6c65035d53645f34f50604844564f6699c97842755507ebfdce8b19ae741134d6835d0f93cf31731ecd36f7648dedb3adbc3a9370ce752cb5d5ab4f42122c22535bcbb02aac94ea670a4a3a743d6475db3c99c645645812aac917a058eb14195)
(br 100
(pk 8 26 0x1dbb617757b9b7840db346ae43ef705be8a81cf98ecdf1eea812ffa09ff533dc545d5585053c6dffd0ac989e5642993bc7517bb7963475320b5d29a1571d672b3c7b25a9bdc2b851d50a049737d5567dfe1ee65daa74f36cb837357106fdff9549a0fc6254ad12c7a697c3eaf02bcb35ee8540c166d973262fb3618fa5c5516f6ed0bbbe9c03959b754da5d7643ea59761429e62683f159d5ce113a0312398ea88d2a7645d405cb05ae993428a8eee0b1a591b35fedf1598465cfea29853598c5ea4b40a2a0c09326752a3d83fdac26de6b7db2a77305315f9b0a25150d66798aecf3a996d91e6ffd9e1c8366dbe02fb82d915b50d7b03a86bdbbc1638ae8d2c8a05665f6d0a6f)
(pk 9 31 0x599def5f997c6fd99ac6bb12fb47e36a1b63207b3ef1edea8a342a6b4f36cb955ce19579f5cea7326b3c56a60a8621cf7abb36768194dbeb1453a506bd87a7aa6203bebb68b0ef537393df515967b6aabdc374d29cc30cadee79a087c7bd9e34276da40f4ccf52a45ed9ea641abe0936d25c3cd16a77bc293ce71edd43371d0c1b3a0b0c59deda898ea68aef36dbf750bff2748b2cc311376ede1de5d9aaf41551d46c36fa0698af61b45d90155e818aa8e5315a293c18ffdbe7a88ba68b32f3ad9730ef07a2a4fdb00b661d51435ab518f6818d15ade5999429be2cfdb63a1456cd157baa7fcb9165374d6c9bcef1f61a9824331080f57cea3a53dbf9206b9c58b9cba622b5789a53b9b3907e4f5bc16f2e962b135bee7531bddaaa0daab6fa293c3eb3c39fb622c1683455527862db29fb8312a26c1555044d5c9cd5e1f158aa28b09db22c1fa0634abbe2f6735186c98de850bb9f6604ef15611346f21edade7376af2b9058640bdba3a08a75e05fb947053df7c9ba72fbb55473c51162a5f7bb7d54eaf9e491d057e6aac71b53265f36d1673a785d0c5604bb4d945b2d7b23a22fd4e7cd2f))))
(br 98
(br 86
(pk 7 25 0x16735557a41d78d7526b6916ed46a3326220c9cb89a41c9dee0b0c56f71a9c6afb851f7ee13a146f0fa065c6b5405cc53c85c889ddb1bd4e8340c79819394bedcc0b531e91170c349e5d9dbe76d09f7c2ac985c2feef497ff4f37d85dbb7cc994ee828aa55db4537e9ca773217e9b94cdf0745d4e73299384e1a26afd84e6a7cec142f7aa23531d5b7bc2e773371d926b)
(br 95
(br 78
(pk 7 25 0x1754ecd4dd3d76a11c8a1d40d3a2120dfcc5595fda13ba993408ee5b555be8a53930935ee138d1092da73abdbea639f34af7309f2e3c1af517768bae75335967939da6a751dd4bf84e35232e86acf1955170d7d46f7ccab3abf2df147f731930d4ee6e45b8eda63aa39265de8bb96ae1c58d53d5d39c7c315)
(pk 9 30 0x2ea89f36376a75676f48ee02abcd5550df35d4327243be32db3e74e43824f69321e76a24747f3b99a05676e71e14fe63fdded0d4aa0af981c1cf47dab0d54ee04076e8d5daa3408849d4c6b9669ce6ed6575e9be1afaf52983aba2a3e60ae7408c9ad072d161d453ed5565b99d7c3e16b965353a6c3e1a4755ee2c5549b3b1a5e940c6b65bd23576aa2ed583a06118a3fc78db65aa9bafc5d7cae2a349dced4770386b0c1dd5e6a3484723a0ebb57a4c66b01d164321d2663151f35f98ed53abd4dc5ce6b6a5aa06583874db038a94c1477358d82af7cb535a3c3ef757dedb41629ada55bf7cc1dedbb65b5ccea9d40af514af9200e1bfcd16faa125331d5388482ad5af51eed4d664c0d834d465db4edd8b01c6789a29ade9d53914cd28239be6822b9da9376a6b31bed167abf40b2c16c923103f983fd788d171ecb1a8d77a9d5fa041686660924dd41d271501c7700edf13b6d4257e73cb0364e7505326c9b6a9))
(br 77
(br 151
(pk 5 17 0x2d737448bbe96a9f1988d76755e91604b2574bf6d82acf)
(br 212
(pk 7 34 0x10a83370d615275502892d4b286908c8de02fda892c551ae81bb1aed538479a006abec2c562df90173b0bcf8a628479642999ac8b8e53b1bdfc7f02c14d24f8c8d2ed455792c35f77414bab9c962ebfd9a1fdd502cd1f1fc12596393f8633c477e02b9939914f)
(pk 9 33 0x44fd40d12b686b6cea47be44f4eb984fea0ac92eed20e286f1739df6a9133e03b3427af408ee139fc7f7380e048eea77d8f12df53e6606a8aea737abc91feac8ea9d3ebd1993913f5749e02a9956e30a170b25c96a740bca3d4fabd9a4ec92993e427a416c1476ab715d4c671d114093af49e450484f0c5bba02dc42730913592dbbf3225314c15e63989b271763d2ef2fb7a8693c073cc33c969f530540b26ecaa028ed6acdc55eabde54e1bc6b3b43769e64f01486dc34e6971dccb3f9e64f8f3345df55e1382a7cf31de14070154d71525b57b8edf3ca3df4a65a85e7cb7d784e3bdf93c4f86dd6e377d0d53b2ca7c8b27e59978e336b012cd5c96c6976af9a287d1257d54f9845bdbec8aff3cdc7556c61213a98dc9ab8afc6eb22e29a14022fe4b50bbf49394de4ab09a0398fd42717731725d5f12298d13ddf15ade7544afce61d9ba782b250227976a6fb59ebf0d5567387617f97f8d4fdb4c6d3907aa126b15afdf767a0c6d49d48f4a2d913323)))
(br 59
(br 182
(pk 6 17 0x4e89c56b7afebcbb6e11d514e58a67c5d39c8d5c43aff5609e2e38cc835d7b828fb2302a7846a65f)
(br 54
(pk 6 26 0x4e0b1f06ed5746b96a29d829a86bfab9e912228101cc63b9ef7a2ce59966903f7f00f6d644cecc63b9657aea3f824bad629e48a6548133)
(pk 9 32 0x1cf76cd732bd3d54dc346f6dbec631a4a4fd279bd451a8be165ddd63863014d237d59740bf65d2c80a83cd85d059187ec72b97d146903f75509676591a83aa4c20167a4ffcc5eed9a332ba84a060602e7b0ca768afe1131cda4537e1fbc8362824aa9b7dfb93bd593a3d141eabdb48a48dea73006139bc9efb63389ace5c6798ee138ec0aaac0715a99763a93a7a025fcae3bb22336b14c31ce6cd13fe905a1876b7918ac52d7c7409bb0bbf8e71895c9c77b88092ba9c6f7bbedb60f4a7927d02aab343ef7578d42729bd2357ba2b1dc6be6b43b6839b9c8608ea82b1c9ff7669d4babe550bbb14ab8e77f2701c4da15c6b7dd95976f3369db83334f5bf57be8caa9b868defb6d8fb669bba96aa74f8ff5e3acd81f75374da94450587d4e9f57b0bfa91d6f45aa2ab88198d4b58bf7615f2c8c52b20dfa7cccc9ec32f45aa7cb88c14551f4daf4d67319bd40a6eaff715c0abd1aabcd6f7617695efe5fba4e6d9ceaa6b7d118c9b86bed3e241e70a7cc0eb33bdd44c637bed55adec9bb0aefd315b4ae056586812db0c554dcbf0fd6795)))
(pk 8 25 0x521f53b31d645da9baab3b4565ae87387455f497676171a55cb1653cc8df84774aa27f729d3eaacbc21188e076da0a17cd3580a66377be3805f99513c0f54cbf276fadabe0ac1aff2d0635c8aab5bce76da755eba1ba995ada39f7d678ea0922c4e4f82aa5659ab7a748b2317d158e665d14c8fe8351cf0616b69f6e8cd8f0c273e60b1cd6f6338d4a62b65ad5c18468b20d480e01d3df565eef88323ba2ab2c2b6828e7837d7f237e5322c09c9)))))
(br 90
(br 115
(pk 9 29 0x7ab9ce60d6da0d7e5d7acec1f86b0a7956645d261b11cf714f4f77f59e5f97ee673adef51a5713f842eb9d043c65fcc42ad891af6672a489647e65518a6c5f13df1ce11c1dd1d27386bd576c2df333e6abde0ba7dd6f57f39c666e39df96226ef551b03d14a04e737c8e0d7e1377aeaf4671440ba423ba1a9b4f5f33ab3b2c80b235d409ddd6f837b84c11a92e5a845de176144bcf4dbdd5e1aa729f7c0f5b89f91a6c5dee11aa088ab6b20c2c1181084e3a554d95656fe6f88f220a722e753868bdb9d7acecb50d91bddbef9bbcccbd9625dde750996a10bdd7c9c139d4e615ff88c57062e73bbdd7b213c2dc6cecd6bd7a5b23a8d8a44e1e86a0d74cef7c1d33bb1550cfbd034701d6fbdc4e111ce7379873efd564f37d548cb48eb023489e217f09ccc33a381b4f556b6b7d06268b)
(br 86
(pk 4 9 0x2aa545becec268177be60b)
(br 103
(pk 9 26 0xd7b9b84c24c39552c8ad7e0ee1758b9873b6077739d6d2e9b7e9e39a057e03a92dabf988732afd439fcc3164a9c83f229762adf67da957fa7ae4193b93dd62ec06347b972c46426b9276ed3d85cd560c64675d229c9921cbd674e2b3c7ad7ae82feb3e39f92ff3424d714c5856f550d7db9c7bce8310ef3bb67ffec3b95b09d73e3cee273aaf1bbc39b3dbdb55ec93a57338c83d791092940904d6733f782c26e703d9f3bf08b3eda35a59bae84d7fea0e75f9b8347fbedae0e1c9df9235df6e3a5d8994d504cbd84eda1a9e3e62aeda52bbe9aeb04c732ade5d6c21b0666abc169f5f84d549fee77aabdd558f766aa8f9f79cef308ec7646da212346bae84d02e3a52eb41ba693c63be0affd3adf1765fac56b7ec8448baedce6b6e131941b65624b76bbd5e04215ac55eb5dc99a85ddecfeef73a7db239cadbe00c48e37a8d7a0b1f1cedbfbaa1cedd6bbec26efba7303e5fd53f05ec7cbb9dbe3489f727)
(br 100
(pk 9 31 0x6e0d2739bf6d7f277d05edcefe39d7b8a4ed97abac7fffdf8739567abab65e60d9dc0d13bac18559549fdcdf00fd57f7adfa08e7fb0d273ebcc773de0d76239423366ba47f1ce4fe90d28340bd59ad6473afdd6d9418ee8aaaf75de39f4bf0696ce949d7fbac6f6db6504eeece5fd6d2e3a8bbecf35f89dda66b9d4ee637eda6ffabb10361b96352c40edf639655ef7c888958c52a16ebc3219b12a5fb7177b82d553c197ab089de41bfa82ba7d8a75cf8362acd6ef4ac72dbe597babe88fb7dd57d738d4365d835111fa8c56df2764aab5b43018d7d2da8ceee0ec5515fdfe7daff57b7d7457d58376a9d44576929ace4f3279c746ecdfb19e4f6454e36aaf23a0b768739971d0facf5b48e92d7fbdd4e0bdf5fa7c57fe6fcc47fdcef2bd1529ace57fb249eb69e65c13dffea04e74dffd359c93cf35f825d67593d9cb35beb1730fb32a776ae8cdd6355eaa75975fec9d66923)
(pk 8 33 0x1060d5624e2ebdbadc6f56f777ae5be66751ddf30241a273d5b62b35294b68329affade7ffdc1b9afa676edeb11448adc6cec6f6dbedee45a0db2eb1ce36ed1563bb084f4edf17fef90739df5310b938d1de35f6bee8b6e1b90ba4edf9f7d8d56d419efd6ed29c4c11b91cf9ab173012234f7f37ce77cc35de0bc72bca73fedf718d17551cc4edf616684f54dd06e727ac5fd8f04ba547f0d3701b2773b6d046f6cb8d4201617ba8b7d154e4ff5955a2cf71a2dfd2febc664b05dd5d9d3e4c72295cb20d637a1d6478f91)))))
(br 86
(br 115
(pk 8 23 0x450ea0c8a5a9eac2776184f7b6767cec4529e0df9afd3cdfc2baf25ec4854b9f31307a17348c25b2864552665d3e93c08a4475f333c8833bdb3b45437517a9e9e8b586755b5e977aab22811a5162aa7a1b0bbca4bccec07cbbec7569e5d8a0f4cd550c2d61db410ec977bd07c606a909ade2f5f866ff9737db93397f0ad9299f55e4e3711dfaa4de938b588be18433752bd84d7a9e93916e3aa4faa8ae76170d28db84d9d8bc9d5f94ab92a5af0cceea97f0a534f1b309f32e8340bbd74a4dbdf0bcdf53550db229326349cde5f49c75aacb1178ccd68925bc9cc9a29530b)
(br 109
(br 82
(pk 7 24 0x2eeb0d298f9a9d9eaa07a598a7cf3b3a42a22cebbf3326729acf7d0d3755207029e22cdbdfd977824d496f22d60e1b5a54248a9e13f99d7be7cc448ae9042c74f9b5aebb4ba1d76a27f8585f8d83aced17e6ed4315b41b7505ba51da8bb560aa2cd6ed4162ecef64df817794ffc525aa0593)
(br 105
(pk 7 28 0xb2dc091961791b02c338eeebcd0b85bd5a08c93fd7a667d0d3ab76a6307f738b7693c5329af0d60426ad59d84f14fbef6030ab458e4cef2ece4a538b0db6c67747d94feb019161aef3757e3f2bd744c147ea4160cf556d)
(br 91
(pk 8 22 0xea3ab76a27cec35ceee3a748d263a212924c546a40cd2324e4f1529badff0348dbae7434e9c8d77e97e640f3b036a62674ad8b04277330744c1fbc449996a591647761ced4eef0ce7dda1dc3b745f8cbac9e662adb4faaa9c756b6a62ffbb51c422b485171a996abfbaeb6c93efaaa5ab354e63bc74f98ee691c4ea0906b9dcdd458e55271a86e6604baf47e677be2de4e4252498a87a137f3323accd4c9eb113f1c33f275676cd76826cfd50b)
(br 77
(pk 9 29 0x1653cc869f7d619aa799d8e399dd7c626fcc35528691a27b8dd433ba66ad89eb3ebc536ddb0bb32555e1a355d1bd67812c7616c9c7f54c0f56daa09d3912faba212b5d7a2ee671565a9075ec3b99cf853123363b7139760493a59f98a6dfe666dce6b14fb6c5c9fc72c8e23483d148243b9be69ae279bb6d3075393a5fb378f08a61998e77bf352146a5b57852c28455e32664e1e4dcccc8dc9c1da625a82cee0c76d3e31d9cb76dd9ecdfb26c586f031dc6b9c5afff996aa716c9d8ec268fc137435c54bf2fb20a8d7fb19e9d4d8d2db6139a141a89970254e0b750cd3acd6d8d469b61544be96af2ba04996c86b345c18a741eb72079cf5d1309b9546ff677359e54c4e9d5393c334eb1c693f743bec84f7cfa9f025498679abd82cdfaa05a7856be0419e30216d8d28f4c9b954489dbe3ab04f3479f93935162646821eb0b234dd120489dd635cf8d5bec3741d40aaada8b)
(pk 8 32 0xabed05eeb936fe8667af76aa9ad9d858b54581702aad7a55b686834dfb8d932246872ed4276b7843ff39bdd0aeb103668dfb38c4d5e75bee7cafed06ef8369c15fbcec2efcceee10c4b71311a0ddb4f99adcbf2ec8d517b539bfd269deced754eed434dd6dc20994ff454fa16c8b3b76abcdd4c5a866169e1aecd2621627c2aec08f9f594dda2e1bf3591539070d5b4264f37c73b99a66d5298bbbdf4ef1a8ce2498393e027eb34559ac2c3abaf13ca9f5c758416716348cca6afba67391523e7b62ea7c8f7acc89fb6b3d9108e7713fb54e778092a9f2e170cc4fdb17184884b64d610858d44fed53817be179f0bbeb1d0b9bfd7df6ac15331a2d9cf341ac7e7def295da9f578cdb99a1849775a227)))))
(pk 9 31 0x4f4671e6eba20feabc8e96a9093cf78f1322d504dd62f9a178191e370c6ff33e654d604257c53a9c582d7e4c1cedbb0c3ac2d74a6db86425bef998e87c546a03f7955059a6b1a86d724b0f8ccdd3e2af2f991e178e22ba8bde8af4794a33614859abf41554d89ec79b8a6aa3347d7afc5313fb1ae4926e6776a11526823ab31d3a8d3bcd429fd2f0cbaafbd1755e1896ce69b5c87d12df5e8ca9c5d544cd6751b031ab8ef993b22287e77b0a9a481e4a044efb413985facf3298cd2e167bf6a66998a3d77e3aabd8e8595d2eaf1d70191e66bfd9336da21462afab0d3ef99ac557b778152e6e736176a9d553e59f5e775e8dc332eaaed6197aaf557bbbcea4e8f5d09c2e243be442c9535854696c96aabd3a9bb22f747a782b62c24f5394d36d1fbbc093aaec51bbdc571c06afec6bd9a8f68fd8ebaefdf2eb2651c9520cc1bde327498046b8d473ba3cdd14ebc4c9e9d5c35ecea6769ef498eb2234a05928b)))
(br 115
(pk 0 0 0x0)
(br 82
(br 116
(pk 8 30 0x2bca7f38a6fd092ba0c59ff3ba813fe2e7329abdcefe17b68a120483d7f64cf39daf5911bbeb35678aa7d55c6154f539930ed6f2be75de8a7b875f1fcd545c546bde4ce668c49e7ff3b3adcc378aaa322f7e0da9ade810493a1e93a33d85c637aaf5768ba7d4e1dbad6f3981253b68a7b25e0386b17739de66c186caec24f4c58d2e3b027fc0edcfe1882dde5727bdd8496e3a4777d557f8fbff8ed3ea71cee65fc0ce3a6d5d64ceb3cff825ea0f56d523985fff751f453a776a7c1b6e048a76f06d7aa8e7f57f1fdcd449e16adc5453ef7d7bb34df9f07a15d906e9c33d1d3fee619f57686b54bcea5d0c49fd67aac49e8139c768b)
(br 100
(pk 9 27 0x40ce636af55561d5c74da8a8cc73c16730856c5bbd62aea1271d0da8c4a319ed674a0b31fc78d75ab084fb73779dce93aecf109ff9639103bb224f25a8cb8aed9531bc18fabec3b9d591cdca9e6b3ffeaa3f87aef399ec06fff6567b26758f37fec4d60dc4842ef4c58849d28181c555af637e6cbd4a64f048ef5ece956ac072db62d90ffef067768fcc986b87a53204121acef03df077ff9e6819cc641e9936dafdbe83a20f676a096ca3c38bf9036ac691fc42026060b0e2818d3de02591ed06a093f88e71d7da9dbedb645cd5401347c586cc996acdaa24717db8e9bf67df83d3b9d2590eebf752f04fffb739aea0c1f5f82ce65908ea31ae8f0245eba5de4bf027e9de9639e11b8d668eaae334bfd40bf35bbd584ae1ad8ef9be04d514c963db08c89b32bf5ab408ec2139aa83f2fcd2df07a757f06ac25e1a5305f9cefaaac6cf3fff6e7)
(br 109
(pk 9 25 0xc88e651a76e94276b7ffd60e389577c2a048368b35c74afe7dba53b1ce7527615e3a377ad9e0e79b7558d3b9339be0254256f279cd44eedb79318877d9207f61de17d95a51cf1b3f9690c49e108d2510a7b78abddda37d9e7773fc1b4f326710ae442afbb1037445dea1894ab0927fb392782422012770f67091adbcaaffe0c739294fe117aa2cf5e3a370c5be9f76bfece6cf1627727845c76c241a8dd83dab163449e81f932ab36aa636562a1058d49e10a9b6c35ea0dce86e89551773fd3b6f1346f1ede2deb03039e1de06aadef6f6686bd53a4fdf36593301df8443d012f2cd13f1b27edf7fd4ec210c4df449359cade82096e02708091a5faec65056b82c665f09aa86971b88ac4709bf06ee93fdf550d40c8bc889f796e4f2ed784d4dce0b7b01a77fe7740f22ea077299c5fd427376ad95e9211968fc37debdac1c2108eb16a3f29c845033ac5)
(pk 8 33 0x1b226f282f75344827f60fc6f0c5ebff5ec9edf7780d4bffc2706fe2aaa3d9cf6439373677c220fd76ef2caf906070ef911fd55ce8fe03bcabd14a7e4c6457ccc530affc7b4e855adde9b098c7765bf620d7dafaaf793ba9c54364f39ecf0aa62ce954eefcaf2eec86d7b77a7c55842b5c1258382e13448e7b9d6796ac6210b7c833b9b3ee0fd1603512f2328afbbadf07a4f4ebfc0c0db389ae0ce7779dd7c661b5facf40dd4172caf855f931d68fdde1b0248bbd51))))
(br 100
(br 117
(pk 8 34 0xa19f0dc9b9f152dbe8afbc16013be29f708cff99f431e9a82a163a9bd4839a8307e0dd90553399a27f538b3d4c53a77974d41b35f4f51bdd358fcf311a583f3a55c37b261edd46c9ecc9bd41eb0856cfbf1fff5890d2d9aa09bd647574ae531bbff4e833584d371af52ae6ef8dc5435be573a83f553a5129e29a24339a9f6fb093d7ee644bc9e5fc32f3f46fbe27e82bd4792db27baa298d2ae13993c79e686beae73ca7cfebd8fee702fe94f145e3703f3da7ec67326b6f791536350f6a6e0e36a64ce6460d38b7c2b299bc452b8e273a98e70fecf1ff13b6d28273299ce6e38b7c6247a0c1edcea25729a0c68d574124cb69c5679f45e1b2bbcbd57fb6939df8e64659ec98ecc67cd27)
(br 107
(pk 9 22 0x5de3a1cff983e45eb0de671c53f539ea424b2358bc425ceed42f3b9bdddd43bc087b71d37dee35f4e7105ce5c13b29c38ac87b353ccb8a7ff55571bf3e6764eb3d5be36359b25e237ba99b81dc7ada58ce82df5fe737abdc6a38dfbbb9ff2bdff7327cd62f0d5d452cada4e3b5277adf84fee71da7073938622693dd62761eee7103dddcfbe0ab0ec9c2fd66b39c8ceaac4dd907b1adf39dea82799ebff063d6de24b68425ad02751dc47e3d8edff1bde49e6e4b3cdbe13d39ff1b12bfc868aeb1dcd6bf0d6f9e7b22586f6f93f3894dbaaa9c9a5f94cc3a7238b65ea27b88a62e75c4fbd9e0d8325c57b215a6ce77b8b8d5e2fe6989542c64cde75ce417e36b2e73ec5323ffd0423a4e3481450d2671a4f31346f109388dc4e836b279044f731c7ad4e1f811d2ee73a89a09dce343bdb6cf3bb9cc739ba061789084466b5b53e813d8e678b4e45f70bd4ef5640e15b7b522ada1a474dc466b06c08d8af7d53ce473bd4dd746f21253a7cdca698b359e2fe6270d9ce81dfef)
(pk 9 27 0x2c6e9baf1be161b1babfb53a9d6baaa6b29877372a6ffab2ab1dce3519591751d8619554f1455e2ad6155ee7c6a87f4bc7bac8ab7d66aea86288e8a6aa16734dab9ee35035435e5b7badab1d0635c0dbde6aca89ac3e3dcd75f75da8b8aa7f01837536f9e60fc3bf99f3b69d294e50675df9cc170b0e3559afabd9d41f9cc9c691679393cae13a99f3269e6df188ea0bd91b1a4e6593a95c710e79d28307ebf1ab647cf1c9d7b1b95286241a46cbe7cbb3095a621da24072cff53d5e6bf062d95faaef83659ea64e298349c31399d78e9be4fec9d51200c3b4c42f67e73d346031b6766fec857d34018a75583f0e3ff06dd5eabf139b52293dda2e754fb58aa8327578abe93d93230a627574f81b9f1f08e0d59278465cd6f715c5cd635db93f3f08dd41bf533bfa64c6f398ee355da733455545efc58848841bf99558e9931d216389d56d7697b810cf135422ad559a9fe512ab9e3c1889c8ca34e4f86ce76387d777cf9bad6789de2c546b14df03954df1a2aae0da8da05afbc66e030c25422aeb07e63956389d210bdd133e09c62466034f0688df45421279d4774742fa737c4ece5ee6e822a74ab80f91)))
(pk 9 39 0xfe6b0ee53b1ad3b2fedfdef7416723794cb091a39d936c84208436749daadfc350d55138eed9df0ab2d4e2dfa529c9934fbd5b3b4508e109ae1a516848ae93ec319cd3b0d111add5449e5e1ce293ce9511343f4187c546b0ff123fb7d1eb9c1fa89130ce22cba4a7610a2c7f7161c69c7f6ca0ca60fe7c55e9ba2f6778d618684deec2cd5383d5ab021bd9dc23a897964d64f2ec5419d43e2a17d0bd37627e447f554f8eea22a3fddc701bb3f4d6737a8ff12a7638aab8ef1a6f603a9cbdc1de86d45e26b1de591326bd1a4ea4613f7abcaab9cef3d8de1a868841b1422ba5e5d9f0691834a9cc6c97bbc5421535e93cb257418b38edfcb00dff935b4ae41db9b3955153c8eec25aa9c1dade557be5eef0be28a7b2fe0fe9d97f969d118710697938bf5bd9aaa5977873c3ec061a0e93fcaecb7389c46d1f85f5e2a37a754e41ba7c23965316c0663a0ebfbbd96e71dc5589cb4e38a77759aef0d5507b0c731feebd5af61cf2b9d2592e9cf0d9638bbc54468b0be9301ceabd1b81))))))))
(br 118
(br 97
(pk 6 19 0x35e3c0bb536d32eedc5f2a7b8586cdfa3896c75237332ccdd246173979478674d8a02d390c532ffaef)
(br 139
(br 109
(pk 8 29 0x365310cb74eaa8dedbe364416894303287c616b3f1b1a7d487e2ce382c88f2dd84ef6166cfc925f2f696d97d29d9382d55a6e7046493811cedb15ad70672dad5d3bef508472c83d1a562a258ad59123a9eb263bef61b0582bb4ed75117d48ebb591411bc4d44aab6d672a38c16e74f096a6b3b6d1222a983d5bcc9be6b5d67a744d159d4dd55672a74e48e736d7b19f522d57d2f6925ed93434f40a75278ac28d92ae3326868502d1c228d7739eaa70e39ed28ac4d6cb24c9a15da8fdf)
(pk 9 39 0x676dd554edb3996c6f2ccdf4d144187ee8502de65a90a216453d06bdee1c6fbe349df92f5629b590334d7d92bdaaf68d676d9baa0c4097dda355ab7ab335ac9ec5b36f812871db0eea4f58e9f6f63493887669e23c66f7be9771ee31b45429e6b33a82e192584b6206f6a249613ce0b224f4f46ed6e7071d33d7b4dfc9630dc4085a7b037ab2d41b754789f7bd306f79d26333218d4dc5f76c1bd5ada7523c6aed27a8554377b3261aef520cc682d9a47542896daceaa83279510635b3a386ee700a0c2210b64d98144a1bdcd34f13d8c9ea046ba9deab6d99d40d29996daa93ca82873bd46bbe6836d8ab76adc6c7b49260e83f79e75024924b5539c37ba1c9ef6a8e6321e286b05be5239cea3ec339c1d29ef39a84c6df51ddb7b06dda81778596d91649ac566c06653135671b5ab23a5fe32aa76989d04e3a2aa35ef8be2bee408af7826b70dc309e0ce3057d628de9f9cd850a79bddb6a3a25be47506869b3189fb40fa98a872855551d0c56529e7d2793f5ab1f97d55dee7b1))
(br 141
(pk 9 32 0xa61a6397c522d9a8458a992d04346f3190fd68950b6cd62edfe300feca998c5ef9e3d11645de2c19456d848186f497b370d2da2555480b8a8143293731956cc5d7b179a8bba7954bb8c6871ae5958bd2c2aa8f42aef3d53b1597be3144ab1d34c0e43ef90e162c6f7020afa80e6b3a5e961c98a27abb8f61a038e2e308b7d93060d1630ec2de19a62b6627af50c5b28125d99cd62e3648a9708fc961a1f71bfe3da1416730e4df8159a79d62ea4699770d433ffb30e2b32626836b7766c20c7e6e9adf1393d4d7cb30afd57b7fc5eb12ee9d6faaa0f222cac514876cacdd348b533fe636db4cddf35195915d6a441c697744b643aee7ad0a24ea8f1b0818aa6522f4fde4dde944b0a0db68675318878abb83e4e22f1fa8b8693d91f73d59251cbcf5c73644ec2f4bacbe8306fa98c81d335ef9eb911e62b662f857a66b7fdc6a22a32f50b2f6a42a36732cc16f7508bc4e5c7528e088d8d2f9e6388be5deedf1783edf0b158ea5264c3ec26e90b8db637bc5b7fac2ee603c3cd)
(br 161
(pk 0 0 0x0)
(br 158
(pk 3 2 0x185ce24c3)
(br 82
(pk 5 21 0x1783d22c53bb3efc0ade2b059058df33a8dca91d7a42a668339855be83679aa3836a6b1)
(br 90
(pk 6 22 0xe76e639025573decb2bec7176e63d9bacea63f78685da73d0d81b8edf40c517ccc779af7e8e1ceaa1b8fe79612e62ce24a58e5734cdfa6cf19be0ab1)
(br 143
(pk 9 34 0x9e05ea8925871327483e19e3bac35eeb3ef3ae29e63bfd5d61a4944a2c39c7b675869ced659b1cb98e73e442ab9ef6db2f22acda681ada1083d025073d228bc211589d44a4045ea7afd794fcbc1e9487c3507021797befc70bcd6661272fd26387e63bcdce205a6e7c898e8e80911438b4d673a4d466db1bcbc5c75702139166b603198de1f41c0cf396038d232455208a2bcade37b6d066b0f8c8d2df7595b23a8c6c2fbbe0516ccb317cf5b93d17ba82f5ab6031bcb501d4652716f279812362eb30f837bcb2f4924bef73a8e78b0c138b9ba041ec17fd6786c713a9362f1bdc6eb24bbe1d1c176decb987173a2b4c049a86ade348ac1e8bec9b225e4587c6f6dbdc074182db239db21ac8bdecc738bc8b4191d2d6a8e7327517c2f936ddce8afaf99d4d5ee1f0d75a0c9c03fa4b3370445e10a883f79e271a46c1d76a04bdd06475171c6f8df4c0e3489c8b1c434fab22f7599933a8eb065edac37d3cb1d427f5eb52011d381296e0b196c937e78df1c6f0cdeb7db65efab10237c062723a7511067ef4536fdd5618df49731f49e7a3becceb23a837a5d4a59120ef66b1a68f1e2f87c8bb6a301eafd9976560d992cd2ce92cd495)
(pk 6 13 0x1c64787ef76e1bcb9ef02be1b37c8f54d47084360a358bb996627bee0a4e0289ce73480540b9cbc05015cff44b02a6ce775)))))))))
(br 154
(br 98
(br 139
(pk 9 32 0x30902dc2729bf86625b20edc63627f1f21334fe456f04c3363fcf8dd24026087c029f94a62857a5946bb3b5e86d92c8a1ea8c641371fff4a4ea761399a7ac9655eb22872901dd4d322b77983aaecab5b5de7d30919e4fdfca575071f0c3bd85b2895d83b7e8101c64b55505be84e661d9fcd39e96adb279b8cfb6f37408768b3bdce3d06870517e6301c8b419e6ea533735a7974dc19f7f89a9d9e8e2818da9d575f6552cc1a25c749ced6da55c8a0483635e8c6166129f92757ebfcf37db0b8fe8dd3c144842dde0384f67a0b0afd02bd7a4cd77bd2bd07ec2bf1b5d2ae49a88fb275f94db921c89acf99166643b6c78d28a2989c268ea4f7e1da909c834f38b23a3544a0b65decd25ace13a9bcb980ead9a36fa6661238b64b2b56f4a2836d60c98482dccfdef1605c1aec397e509efc923)
(br 133
(pk 7 25 0x82aaa3df5f8e7910ca79d43b358465c824f570af058f0e66aac28c6092067c574fa993f746329aefd20934550dad91afd96737aaec144f6245d7fbed6f5ab32efc37f411fd5aa0422d748fbde423cd513357e2eb783f025acef8217555f05cfa4681195182afce6f2a26b2ba991e664f576bb0cab8e9f27)
(pk 9 29 0x17e75cdd35de68cbd257639912259127d36efa492eea84e8b09e0ce3798716597f7d9b6c80b7f7180eaa3663a05073e01db68c25eadf53f676fe1b65af592332cf797e820fdbf0c4f9ad03435093363c9dde835216435277ab0d40dde3f86c170d563cae49644c69f049ea79bcb993e2ef1dbc38025b98e937e9b7abe86a1a3ee82fdda73caef2a4c6a41a964af4072d67c66fa796e89148da1809074b6aa1f4319c38e2a347bbcb8a45198f34271b2befb2441f30e66a2cc413d559deae38509fbc27fa7314a4ae8b919747ff2355e97c4b65bc970b97c7cf2070082f7e35ec8769889c96ef7a403047f2fe985cbb8eae27eead5022edb83b1e3be7c4e0145325d2fe10d2ed15317d2fa49030c46a62b98d029f32231aea8495cfe11bf2fe1c1f876b7b708c6837f4fb156d3a853259f515b9cc3e810ed3fe4f265be570be12d5ea1a891193925deaa0a4f)))
(br 121
(pk 0 0 0x0)
(br 94
(br 135
(pk 9 29 0x5d8bcdf6b497db4c4e89669d433ea01551470233b5f6b449d544b515f625e206ed9a2fcb2c5499db2fd29e8b375b9764114ae341aed315b56f399a6a76271fac08044e5c57d8aaae9ad9a3617d09ff177d8bd3a1dbcf5544bd2011386d62bb83ab75f358ccbb8b96a1b50ad88ebd5a6270db2cbd12cd1ac55198c1d2ca935ea7eca1f175d05eddf60eafac467de0b8eaeecd7049210b99d443b6eb91387d8fc6554ef5da117d8e9df6d196d791175af7bb81d5b17d76bb8112e6eed492375dc5f6b3bc129cf19cf4aa2fb7cd09392707492bb177a116b74bbbf2f0dd6b978d85f2eef7d9771987d7aca2fb1c709d6d19bbcd6d97a9772d2a128d4de4b27a6e96d5c37bb554f5213cc1fb64bba24364917453c9bd18cd744e5b1bab8281989c6cb5204b805360fdb229624bba6ef3932f1a87cb213d8a855492f57d8c9d4c6a32bfd)
(br 139
(pk 9 26 0x2c5b9d4b645799924f5f5d05b345ff25d4917d2df4275880a3658ad4bf109e658c527a9a25b217da776894129ae86d7b58992c5b205aa2d3026eb68905836a658fab16911d547ef1682375f06125a6a96a4f57df4446e9608e68e6ffba8a66789ecd58b587fd7e967dada88db3554ea0fd124e2786d5569575ea829cf58d08dc9ecd2d512a11ac2d7475272fac903b25e65115c5a7e3551bd2ba17ddb79b0ddeacd509ada6358aaa9d5183a277d05ae8cc535f02f78c264a35fa0bd2321ac0b72c6a86139255a1242bb074bc47418af6326683cd034998c8d91ead4710bea93103891de7a2422ce64f552c8dc080a1d06fd2b619b0a2492c92f6c883b325e837a5552c2d54c31d32a293b27a9b8b52d3625b084b1e9ad92c62903920dd08e2c60e7ea10a7e5309300b3515546ca5e2c2f0c2734f339b08c5f54227ecafb3180e357cfb5c9ef119c3ab40aedbaf5b2ef326c5ac13fa93ca6495523a1955f3ca1388071cf41945ac2c07f848ea73cb51944af4258d97a85b20b24be836713b5ef075e9ba462f6ef6efa5dbee7a77afa859a2fa79142c53d95d58c3)
(pk 9 29 0x68b55b04e34aa5e7382e32f9a7ea55bfcd1479a3619f785e92ba05139e591497f2c0a9edd80a335691a4a57a48ce2cb21a360d6ec2705fa5fa49775452ae552ff78ffbcc271afaf509e04bbc88e3cd52a7e05192f06c23bbbadc0cc8d5cdc4e5c0b452f8fad60a0d92e04e4ca528c8cae02970bec82f3cdb2363b204b7054c5f1d7c9245db30c17918a62cafad72da2abaede798d7709eaf98d914fc839637f2867aec9de479a79572eebabb037e5554a0d970ca4e3ac49e3ec965b52a04662f4fd62fa5576ac72dbe8cc3f84fb13e8dff1987df46aece66b51797a94c3883ab131986aaedde27fd17f02bb8bd0c234158a9970bfab0734fa243f4b7a33a98cb99c2faa5f6380be4aa5546782550b1046906ae685e0555172ef3d0144611a92eec72fad80fd0fed12703efa0b02436ae5dd0eee50b3546d544ea309c7cffe98e25ab0a882ddee32339adebf2aabae99bf423497a9acbbac50c5c9e53a1)))
(br 116
(pk 8 29 0x22994127d566bea05915eae92586bccd2b1e7ffe73cffd16d2093becd3282554f4e7cc42bd054b2ffebadc6fea2caedf95e712751482f3c09a907e8314c0bcf02b706b07f57a156a31469b74b1fc4202db7fe668746f8403dff9155e682d44f3615dafdea4f24aab238e02b1d857555c6f57d5fe52da8bde0d57e5fd5af6cbd4341649676c7b10ff5e106bf8ec501728179114898fe8b15ea6e8a7d43fe68d32e76290ee0402a0bfbcf5feceeda27efecabf7771f6ffdec7271163c8d06ddabc1a3622fd5b20dd8a93229e49042fb989e927828d2661249ef35eb39bf9ae6293d27300a0b1fc972e92d77)
(pk 9 34 0x4eb3b349248eaa5a965e93a4693bf1d06bd0848b196aa253ef527024e63fe131cccaaf34d93f6255af2052427751257782f3c3aaa9549d9427af399253eb18279a9098d35ed92bd05b64f339bcaceb79257ea25dd6305ac9f249adf4ea1357905cd07c62cf3ef56989c355efa13ba1fe7c3fe9eb4ee86d7235d6b87e7c4e2ad912caf4356d17f3ebebde390266b16577a8ccb55f4265c0a3a90233477bd8696b2d4eaff6d7d41964750fde934cd6192af1c64dd21b18fa6055097fc64073599cc0bd5488183ba0154a2cc724b246aaa7940e9bea42cd3ae44bf35bcc1d735fc921e7167d12f26f514b5adac99b0be92bb974ff9fe04bba8d9227e057c92fa5c5d7f13e52c8be9d6fc7f2e9b087c9255410e69775b4120bbf8059d83f2eef4b1c4c3347f7cfe27718d53f4d869ac2634be91605ef1fccbcd2fb1cbb998ef8b5e177cb4fc26357fc362e35a90ce286bed8b703aaf84436dfaf7d2ee6408aee81448baec36055084ea95f627d6b17cc9b16e048ab7e79815fc5fc74f)))))
(br 143
(pk 0 0 0x0)
(br 158
(br 90
(br 133
(pk 8 35 0x103154576f735d89f69e9ebc99d567b7cb3efc5754029d7fdb241b9515da8c4d0a5824e0773ded13c2ce6be589a8ab148dd6f55d1990405df86fb5ee7ccbbb1778b24f6c4b69b41518d211f52fc6c8aefcb0d25639ec994187bfac15aebfd36b15c9931095b469093038beb56b5d12b97baffec3b98f6ac3774eb414dae4221b3d71c66892dbdc425fb2283793658ae8a8e45235bd020c82d3a3b51d7e04a041e86c05af84547676810d984b22bd93b966391a7906a89a1d48fd0562d92048f4ca832e2b6d914f8d6c6a9f615a7afce6cb39ff04a35b2da55aab5f0d9148d12f75d19e108d77c836c71a412adec36cb1a5def5399ad47118ccb864162305)
(pk 9 31 0xdf4115bca935c82c92a2350675b56ac075eaa8a93c63a2dd9f0009907681a2ba5584b6aa2712c657584158b5624fbb9799f1a65555b62701dea47e0a8ad72f7615ee2b227f7fc8eb6c4eaabb7e1ddc593e4777c5c35049e699cd05f3790d3a4227fe2afceb39976723771622f338b85adca797ee2ce6268aaa544fd8d46ead8cfcce5456301c51cedaf3060ab10bad04344e15871c4f9d56f51348fef62790e26a28a8acee8308a62c0e374113514c7585577c7f28d3c9f972d8a8d605445342bb297eafb89138f4ddb72c8df1c761537ac9c9c59440e6d9b8930a53b9bad8a6970ce11bbf8db11f86b739a78c21a2707e3b08aff4169d56fcf45fc393c34262b0ab980e26884a044e83c8906f212395170b20dbe7317611508a046f0f77b57d470a9e5fcb20b612480e2eef5527a7c8c4b1a8b89c4d7d9937ccfe3ba7ccc1085da69b768691a935eb2d6d27aa8a9e44c6c09327bd56f6da0b2db8ad55be2e76df8de05ee1a4915b1056f2fe2a11bc8699bbd624f05))
(br 141
(pk 8 30 0x6397b63b768fce6beef2da711922cc746e07fb06f129f83f5f6d2356faf6fd94ef2f08bcf074fbf72d8825efbcbc6a52a8c10bbcbd874b2be084b20727aca577b8bc858e5ee86a860310af93d4f17611abbd36caaad9b10bea1aa4f7ddd66b778bc2c2f449a420cfcaefb2d8ca8b0af86b2bdc17ea09e3883ab1bda62cb6c7ea2379eafe44089c6e97b2b9186c448e73a85f55ae535d5caab4c34bb6e1af29ba948344b675e3bdc01227d435a65f3731fac74def2cc55897962595fa044119f529af59daeaab4c342396a6f7b22def4658b1e0cca4620af907d5eefbb88d5cbf516d93d5722cd6b1a12e8d95)
(pk 9 28 0x2bb0a98ca2544c78151c538a12deea2cada5bf7e03918656cba7b79e01f6fc86477bdf8120b24abbbda6df456119822b9397bb108c4582f70d79e5b526108d58f0354ba530c9a45199d92a0b9eb2a348cde72b0868b95415be4b31d24bc552d72b95d4296ab390d91603ac542df518c8cd44a6519536c4fd6d3328d25fd8bd9d73d3adeebd3cf1c22593ec6ca96d966b118bf75125ca2becd6823507a0488d7f46164367995cddd3ac75cbdca906eada52eda8814bb84344fea6e28864037e55125b6f95f2a88ca059108a8e5a8bc365b2bf915db8be179a6e85ef2f7652cac4beff83adf07a10e386e34f5a756f40918a33205009b92d12df11bd2c72b857dc33b7f65f97b2b4241b1d621cbdca6bfe322329bc9b843a65fa8709a66e23aa31c5f54663ce534938eb6989d7c2a5e83612bbcb646e92ea2c596fc57c7448644e4683076772f8665f039d5425c02eec6e36a2f3cb6bf617a4662536331706f1ca65ec8d620cf5bcf3ccb6db5da28bc04dd449b7f6cb11a8b0e50bb282892ae6393facf875990c94a9dbf299551acf2b8722e457b8bad751d54f1d6ae8a495d13883eff6f5279baac3)))
(br 139
(br 116
(pk 8 23 0xefb78a4ab24c96bf23a2407da81236b2f73de7a816e37f2490120579e81077080abbfa4f21812716d91900b3deff4945acef5e92c1d43a43927783a5e829650204d3836ef5a93d2c883c2f9b24554e36355123a1c412fa828135af67c71d35dd8a015850fdab249e81024d62ccf7225113bedde4f41585f4059f1a9ac9616778c3f38706f220d8167a4f56405f493c27fabd33)
(pk 9 29 0x1050711d5f3b4491ff0df9ee4e4ffd2ed3ccab165bf756d62f93c37a607c076cb5e498b2ed0d27d12427f2701d317d1abd63f00bdd7ec9196122b7c07199f2c9db0ec935105f78d69e8ab40b706cd79d93ec227248d63e0d8f07f24c8f35dd8d744a3a66f74bb3bdfccc4f46f757a35b56f49e652adabf7938b1986c6b80e0b02d3c92fa320351a8b5f86f74127f059cfbc9219fd27af4a5071f0c2686a0c6abd290dfbdeaca5baf493c364ba3803ddaea3d00e95ddcf4b57793d988cca9842a65910a89d036ffb879b7bf2e7e9846b8cd956f6c89ed710fdefa361536a355b4fef237793f87cb6f743b0b2e98669e15698ad2ca3c09eedf9f05041c692c42e9e11cf8dfde56b94aa20368b6b7cc2b0756d63d44dcb2f483ff50e0f5e601278ef40bf94ad300a0af41e89d95446b93eec071fccd47a7))
(br 133
(pk 8 25 0x2f3e4ffb93d915f7d41a2fd1b43939cc4ba7206ec2f7ea308fc93c731f2b8c94e2f3e1186d4ebf01c7740e44fa79bb6ca7c66ef0b167dc148aef6592c6402c21aed27a9d91824fa9f1cbf15aded95f4517e7a0135916cec09594e792df4e2d1e86d965732fbca82bbb5195d1e8a23138d65d3176bbc8b025854e1b7dba0464d271dc391a56d6c812355f8462ea77d9f22ddea2337cd04d6c95d15a38355d41a057ed931d02fd05c3)
(pk 9 31 0x716f717272bb24927d25d3f934db94f6d1184eed5393c47040f9adeefe82b882c648692358d1af2c66a727977f46cc0c14bd1ee9233f2052e2b9ae1cd923590bfd36ea7058560a1f177d1193f22191273230286c776f91bcae324f0f92c922e23410763d14e2edd0d915e814ed4b0f8cc46360d8571465ee1dafc4e0482dda8245cb0b6a781bfa6ca7492f8f76f8e5390fe92a2fa052e1f478875f22d311589c466eed6bba5d3faed73de1bd3d2d574aeef2a1c61b645760a5b6f80b2138e9c83f951324cc05b69ac9ec7778ad1c6c8ee0b7cd92b92e812eb8b1567cefeee39fd465913dd8e2c915664c0948f24e2b4c60cbb0bdb5875f03b845d971b1feda63ad4f4c502fb5e3dda041d76a716178f5f65da9124ca935ea296a7f610de597a1f35fddaf86d1e812b95b4e2d7a5d37e3a0592ced14a5465a9508b2ebd0580e816107597de4d8b8cf6138b5c9772c6a81fa7d7901d9da88d57ac26e492ff1d5c0b17135e596274f48c4113b1d84ae875eb5a621fc6fc8d5034e64d1c662061d0de5d4e7f676bd6585c6d74591595059f))))))))
(br 174
(br 96
(br 134
(br 155
(pk 9 28 0x478ba7a368cc3e2ce2eae36dd2423554b559b2a93865910cbbdd7e5a448e57539c58425b5cf418da5af7ae4163bece77d2794a4361741de795619855cb36e2904c78dce6f3df6aa8b7261659cd1ebdcaecbe4f3c68eb741a8f63f2c8d50c6f2ccb8577e6b7bae974f783175c86ab810958244b2fc9a8a33d760b2d9addea54c8794aeb1f907ee86b35fdcf7f0358512bd659ad5e85910ce8e77bca846607318531e1b2d9f68f5351158cce2d3f01cc6b9eb91303601d4e1af63dae416f3cb7d723d9d844f23576a11001bde3c87a9b6c223517ef3bc3a1c5e5c5b329e8e1b53febae868dc2e1a6f660d9f9cce331961fb5d2f7da8f64b891172c9f889cc35b74477f5e183375a114eecc1104a8f73c29babae161cd4cdc6f0d1eb696c210d131446d48530def1d53a22dbca5e0d1971e256446d2b9cc6a7f0d40e0b0d991efd73cba888f2f7a2e78d520fc52fd1e571863ecfdc2b01d846adb0dfb0b86898b9ebf2da7eeb8697ba40db62b4490ee786100ada36b4ac06716d92dace53111b94e7a3327fde8a0dbec353d10835db21ab8a267eb4afbcb0d7b5b3644084ac122d7431b4fc317782d497ad)
(pk 9 34 0x3e0b82f73c4d572d596f13be2b76c9ce9df6b3a8e038457a86630d43afbace1700db67303f2b308dab871b888f57ef639de5bb9ecb17b220ae1f8ffde0b8f1794a016147a33b315c690c560731a8fe45b482411c8bd666dc7996fde20e6dbee13b3dd4c4a5b4b34fe9d73de252bae65c468091b1a85eef2bb72e26bed15685dee5707ef22b6cf5c18f28ac5e7f2f622d8ea3e2f132286d09b67bbafe52c9b4561676a70f84db60ebfb1c075cf76a11319be3496dd72ba0b7ba2545622eebb2a850eec27f96b95bc6f294bba2c8b0a0d04e95375c023682d740fc697b75c6d05b6cc7eea38ca857c4b436daee4789e972eebf1356b1cfb5fde8d4ef8a131485e0804bbbdcb21b09ae7bcf36c82afe2bf14b73bcd514352eebf09bf8b3dbcb0c6db2acd15eeef2eeb58c03ae798c4238b41085720b3a90e2accc7763f90d5e1e293f86af6c48f416fbcf2da9c1af7b1887b6df5dcf48657479b83dc75c85c689a2d43b31b4bda90bd8f5c77f8a936f8d566bb45639bfd7478217fcb208bbbc987cef8f7bedb0b1cd65277dcf3dd6a1e2d1358afd9136dfc16be055c12d0757d49a0cfeb16f90d486c5c1acb3502fae41dcd0d5))
(br 146
(br 94
(br 119
(pk 8 32 0x2f62937455f7d06f93cdd14b9bd72c6f8e69bc96574f24b0faaafed97bf743c8b2a9f6e921f20fe199617fb446edb0531d15e5740aa287d380ad63eb2e5a840aed580cd645bd48c14af72c221f638150f21dd0148dbee939bd4cc6597b2e5e9980bb63a54dea02aca936e1e7522cd6ba16419dacd7d21e7522f6cc7f4e98b3b7d4051ab732ed73efd9cde4e2337f17a111bc210e7c3639ce734197b7f2f8e9878e61f9adeb3d1eac04eb0d3d43c238668ce10965124b28c5fb469f5cc16bf14cda7e76dc96c1a3e8aaac7539acaaf269fd172c9b85f35eacd69ee588757c43afdca0bbed56f511afd3686a10fa1e7add788b6a7f27308842ec5bf8d8b9d306dac3e8aa3510080adc05aa82555f27b0d36edb1)
(pk 9 32 0xd67d0d17fd7396acecb276b745deeaa13b7b5d69adff5ee0a46178885e1f85f94317a40563f7f01bf5757a330154f2ec8c673a9d54ca5ce6363d6bdf45e8974a4c2e7472ecfeca1b7bbd545dacddf031cbb61b635ea35ca5191b43d3f416122beb348caf08a9bd2cecfe2e4ff5d02b7d568414e0af5687bb57dbebcb6ce2fe6337f64df57b3684050fc1bbb015d266f3398fee97ba39f68b3b655ec183373b2a0e7a27a7a4f4cf5d2750d615567f055eb1f873c633f9c47f890b54bba5da38ff15442d414cc3664729e6c30e72ea17abcb6d476543c732bdc3ef55da255eed555ab39c166cbf955658e8acd5f29c2faa2efa7160b0c4895ed7c0b02cff557b39b99d3f2d5eae7227b42339d0ca434669fb4dea55a7df02e89f4a796c479352da6c0a7d0dc4a089b896f9be0a59aaba79c7017f4dcbc55bb5f0bd04a6b1d0aba7d26e0c1ff908a85ead96de693d17e505f316334a61a73e56da0822fb13559073367a5f336ec46774af45b0563f0bea6ab1cdcb85d54aabf6234d0a66caf49651435623563d1cb))
(br 98
(br 115
(pk 9 22 0x2ff44b237a536f730a9c35fa595f9f4bbdd9122890b9cabaa2c842757161a8e785b2acab39e8a5953b5ee597eec44a5abd6a12d55ee11e73c2c7a67a5f1aa933274705afd5e8d40211d9624e2dc7572af299baa83f51cbc5be8e98914ab2d455a3fa441cf555121a1f839c01874e73dfb1a9f58cf4cc5c3c2e0daf7f3e87d5c3506701bc72fe9e88823b6527030f847a76526c66d81d967dde85c21ab96f5060e39fc9558e8b6a69fa4e7aafb996bd4e31d08bd2dccb1490b2c96fadb370e7bec6932e2816c693932d4efbbd32c039757b28477ab1aaf56a0b86755676fab6aa7455e8fc182e166655318acea731a873cc746122e2f6a8b8ae0c830393d1a3fd3b8783097ab3986720c2c662f2faf46b4715efb067501c6f4dbdd80c6630f95d8cf51867974d921f77da2cdcae1aa753ef)
(pk 8 33 0x1de5d54ef8251cd7769df4987c96ed5ee33639cc464197d36bb39cdd546d418665de8dcd54e3beeebc0ad6a0e1e9f9ac34fe36845b6b9583a8ecbfa7d2d8a2ab6e1fa6b912b34346f6398eabdde223345659c77b57bad5a142b049d5913faed7a2302d4ba9c6d6a1e73b1dda9fc665f76b98e6a66dd83978cd7dcb2d57fa8558cb4f549a2fbc6aaf4541a8e692182ea2df7682deafa2383ef57334e61572cab20fbc5ef75f57884fae75141611922fbc5d912946d228db2399666ed5460b0bf979a16cbcd7329a4171bc0257cb0fd499f6f4d34b0ab3515f1d0f0fbdd0d5ea3f9))
(br 90
(br 70
(pk 8 24 0x298a1d5d22ac36f577402f8ec4bf9c75ddc8b1cd5e0b43ede1a81de376e707eb9aa6cad42e1a8ce7d8916bbe6b451ff29c76847fba0b273c168aa13fa90536cdf22685fd95469c7dade655a91842a11b469ef3cbe85eeae5455e0b1303f5daaa1813875ef2f177b28438e5517005ce7545435f34cd38aca5f61069050da6c5f6fdecd329726c6b7faa7a4fe462fbcf7487553e245a2bd17df6e9e71f2c5286a153d1c57c3c77cf414052e698baf8beb522c36bcf450b2be88f57f7286d132aa2f68b529a7b1)
(br 100
(pk 8 21 0x69babcdd68dafd4d8d9f564cd0d753282994ad5469015e921e2ebb1b669d5ce39d7c0df1ddf32814170573d1c515acb8e29351d6c334cfb87b2814bf6208e43ce63657d8b29ac217b8e79675114ab76a0a43f1fbf8fffd8fe3efeb2dde3adf4c4fb6e535b22b284bedb25341fd19c74b9969dea7d8b8338da8ac36ed39dcc8c067ca8a8610acf3a4c89fc3374a1e5951d0dce09)
(pk 9 34 0x98e6d3156ba5f2c7edf53d1a9cce467ca4f56c143639de8d3b18aa273967873a8fd73b78b535e518484769a0bc96c072f8595a5b0596ac72f8de2309fb80be25cb3d2ddaaf2cfcd32ed2433ffda2b7c4580a2e012b11b6d6279df53b70053795a85b2826445ede0987edb1cebf542e35e00c6ffb5d639fdbecabb2fbc842219fd428bf60aa777b47e2e231a149e511b22d31aa2df682b16d21b10fc4680be4431aaa13b796d35e5f21dd4f4458d68b83836758a2b6f80ea721cd685bf751f8472d41a8b3abc8ea3f9560a3f999f79a3f9d45d5437425f1fc4c8613c73e8e647447d8e49e83a7f53b2a9cd880bbfc761e3ef28ea7ab050be6aaf1d39f2c2e738d50c137f6fb288d4282bb797a86b2c12a385dde16bbfeaec3496af2f755741d5380414d6f1084bafe9b7b8b74c5b0f0046b8a3fd7d8874ad1aec6f45abaa3aedb6f36acf23f8cd9abd165d2355d2e739ac2efbde17bb3de8e45b1258b6bf280aaf6468416c15ce175ab11321eb16535bbcba2636a8597443d46c538ed566ad59ce2ec1437cef996f38e69)))
(br 86
(pk 9 40 0x39cfb0d0de255bd3ab89cdce39c7d9d8e7335cfd047d261db4d9f6bc71629949fd1b5529c3ce708e135a5aeb53aa146f7ec7e0d2e43dcc0d292f5f827b60d2e9e92ceb746d4fc2f365919bd30c33584ab4fcb29bba36b6fdc5f84ebc23845ee3682d7ba31babd4eaaf7179cf8e5d1461e37765efbd040fd4ed7108f90c9ad79df17674fa3b5ed0f0c50aaa7d7977b1c4d7669169df4ed7c388222ff72939c96afcaf105e18e2c526c2a742b7d6978cd7ac8b3b25a6dde34e65305a7a177d0cc68c93fc17741a3e82f26ff890ebc696397e85060bf90bfd242132f0bccc9e9f61e2f8604b71fa342f08e87e239c43d4f2d79776cba73abdb97594027d5d6ca6d76ef35ae5425b7b9793fdb66905f2977ea2473cf5b79110afa2573a1a917ca101298332a18e76f7e0bca4b7e8586e17dd8b8ab644b66b033cf5e927b7ae76d86213aa39c0d39ee3f46921b99b47382393ab79bb9fbc530cb7ad4ab429884d977cfa2f07fdcdd55b74e0a3b60d4eb56f157906879697e19ccdb0b21f447d878d8349cdce5e20673fb94a75529fea9b1)
(br 109
(pk 8 26 0x3bcb5ce8af6e0e5cbdfb8cc3386af16bbcb7ea43350e25b6ac73f114b7044690d5ea60e2a71b06e8426337b8d5961e779f6ab7f219b49b4e54d86b2618bd56af34faf5108fe77fd34aa809b996b2ce2aa1a1ce9d8afd42129caf4231434bd77c78bd4d63652355dbbcef157bc9fea5ea326360dbd5bc37aaafd15911aeb6a5b4ef2cf2fb5e0e2d32b368b5de352d9fdcd8e7888b39ad657aaecea22e7)
(pk 9 29 0x1067f1cd0629085fccb3353b2d46a2b0ae1ff4cbf514e38df7cf5f717177e57ba6dda1b32bfafc5d3f7a8cd04de18cb9a29faa7673f2ba1d374f2ff75e4c3b07ec783088ab448cdea6b659d5de1c4cec6abd4e7e5afca779199657a5587137ef38e8847f5fbdda6cedea1e9f61e21efeefc703d31f697483722038670d48cbfaf26b0846674bb55ebbe290c348b53bd4559ad96ef45a767d1ff287d042f8e41b7198a54d4ed0c8d5c3fae88febb54ed04a77df20d53bcd14c3a11fc526eaef751051a97a53d2ce5cb14cfc53420d1f157f4526629c714d265d353ede96f878a6ec1bf795ce2cb52cad5a93451aaee5f93497546779e52cb51a9e5b9f5973474dd2ce59f5ddc525733336ec530f0b636f5337bdfdce2943db4ae5e945158657bd3198da7f399f7d584536ebfaf02e355c3e292350b7c530ea8dcf28339bfaa8a1532353898aa1ab8847bca6737ab4cb286f743d74661f6553abfc4527aa88faa8a4368ffd28d785c35e2d554ed6ac6db92bc23b9c39ebfc453be22c35e30c514329f763b0bb4e90d8ac539ab892d5e738680729f59aaadf4322d2108bbd7e7309d0ad))))))
(br 118
(br 141
(pk 8 26 0x199585de0895850a1fdb12ebdff7ab19b343e00918beba5e18da0b6305d5cd2611b1b3ee835d2fa162a8843aadf4287f6c666fb6c5c04960fc5645c3630846d1a4ae1b5d515de985cc8afa16695cd62e10a7eba6cdd8d2195e5f085443eb17ab3588d9a3686c66458693f5ecbb195db975ccc7589a6075300fe406f4eecdbaa37a25249b086e63431be254722764365c1b6b0bfbbc86f533dcaee62baa96a28c92ca6af66a195954f2aecd25a2abc2eccf76f85f1c6416bab15e9795e07cd6ae5b5da84a4697a665f5ec162e0bc3f70b80ae9ee64f7174df90030d669d25bdd36256e2f15d3632d95edef9a2ee4b51acd74e6321f66bdd366f1423dff5)
(br 139
(br 154
(pk 8 26 0x1662f20e10bfe015b05862aad216689d29f3d0a9e8767d5baa419b05e36faa1c79050aaad45215a79e0586d7b17fd3241b78de08eece94db3b514177ac59ac72d86cb74c252f6c6e0e2b4853d69a756f0dad751bcf5dc5dc1f83e4e0e2b2f9c9934214859aa2ff810a5a0ce89514b6b106d68cc33b32f886473df52916236d64f4141cdbc2df7f919be411bb2f2cc00cbc212ee013681bbb63b3b5112919c5eff94d2de9b70aca41eeedba09ac90dbc642bc22353)
(pk 9 31 0x235539ace6f8e5abd19a9cf491a097c7b29058a63c6567669bfa865466e73d31770386323faf214fea5345e7dc116b46c6a231d5a9d8cd625f3ea2c1f79068aef3d6c4be3191a094c623bc68a24a51f11ec1e8c9ed9166b7b8cb34dfd483faf26d17c4611d142bc8c8c754c987ca6561b58ea747a2416aab394cef5a333bcc7f56ade4a4d24fcbc0a02853c2bd2367602978b7365db72fb1c36f93ed10bdac9e81512b3b0fb847de2d16a36be91bdcb3b7f53c8052b6cbdd672cb3514368f77b1d448dea1605a7ed31780e1f39c1b33bef63bcdc46056d99391069f862c8e71755050a118fa254455c740d91d1ea21b9e8dcb2894789a779ed0546f3cbe340e82808bb9c58c755b6ef068dd893d5532733cf518d75b51567164b6da08cbb5452f8cd3625a2dde3dd0bc9a64f46e68bed3f703f7b1aa15540ab150b659a3289b399a5e5ecf53d97b630dfd057b2a62a918144a734d9f4bd677914fbc35ea8229fbd9c3))
(br 145
(pk 8 31 0x7d05539679da19de1bc20da997949641677a42be5c834815bb9c66337b51944f52f4b2438e02b58317303784b88673a89c9ace25a997c6def63e4ec863e850ae6de7817ee37cef73ad719a9d36a2325e5951a143ef71705c79667bfa91ee7571ba42f70fc2bc3638bc575f51d77e22cfbca25ce6860b0d83f79e37f76310fbc6fb75f39cf52f98cba6d97042e9b1c9e581a88a6d249acede18dd6c2ea643a38a6ec1ad6bd87383a3792db6df51d215db2d7b6e0b1c9c79781add8cfe780da8ee7172f31dd0ac3f20d3657f721bdc7cf785cd20905361b39c56254efa98d77)
(br 190
(pk 1 0 0x5)
(br 170
(pk 7 21 0x1362e2f192fb642f1a0db926fbc166b449a9de3574e96473bf1ca317ec93a59eefb87e083614319db978b8d8dc34643eb38366d0c2ffa4decbb563aebde3c2e17dcfda86dde6ac4bb88c0aa7)
(pk 9 36 0x8802ed45e34e71b6ebd51007bb3daf6368e7cb18f1c9e98d69b7e796c52cb826da7bb20b0ed5cf0db7741ab9d75674607b01633a42a272776b32b10dcf8464ef29d08e78500401d48d2338bc64a64619b3bdc298dcb3db1b29d3058356d42320de141a8839e15cf48c6d36ccd7b5cb2c0063544598d5107e37894b5cadbb6446b906a98e73d978d372641c2fd9610f82db6b3dd2f6bbee119b82de4d857b6cbdd66b3ae58c0d51d675db1ae51e2b0db2db2dbf3fee6977028bb7bb0b8e9b615ddb0bc9b1a8e0289505770d2d58ecd4788e1ad5948d22fb9c0740585eeeffa02b6df72c11a1404377c0521b9cbcf12eeb177b3b4163ace5234ab81b0c643ec75ebdcd6ef412dd99145ae759b7cda36f35b2738cb19c5e8217dd8d572726050b3c4f1d3428c646fa05178ae86a8dd774e03f0c0b567e6699a480eccbb8ccbea6803296590ccd89512970747b936c8c78ce375701b3531e69599a8374b9f742a7e050f8b63c9fffc6aa9d627397))))))
(br 154
(br 94
(pk 8 23 0x14c5ccb38f9194fd7aaa555ef898c961fd3f43d3a5963d579bb3cfbbcd233b096c02895578bb508b732aeea397e377f7a46435a6892eeaa570514c1119abb35770c66bf978a6e60145fe5e25dfd4cd088bafd3129a7486277704729ccbfb88bb2f2d54515eac2a4c3665e6b744fd0ae5c3b0d4eae98fdfd8e5dc66533eb769bd48c5306ffaaeaac7ef537b13d4bb7a4148319ce97d6f3096512aa64c236c72f76278a0b9b34f3cb7a99fc05bf7a86d4751fa34ca414de1a9cd4536f163a097d9aba2f190dc3af)
(br 98
(pk 8 31 0xda477108bd4167f1fdeb361abf69883536e2fb428dedf9a7a8ec4636af42f6b6458e7d5a0ee882c671e7dcb2ba7e16fe86828bb2d056310d979abe77a289ffd69a25475ac882c8afe7ad2608e50f8221b350d2ea1ab5bb50bef4fb06879f58d8e5f3bd713beedf68790ab7876757d8960d1237637a829f45e7d051b5e78c907a68793b550a4edc4a6fb5f91d7883849e80bde0ebd22ac6d20c12c8bcf0fa285e367db580583cb43c05819dec602d785f8e865dafb737cc8de23d67f8d1bd1c82ae47a3786fb8aab0c59677753f23e95f853623532b9e60aec2435e230f97caf052bfaada25cc5c7e97c4a27a8f5b1794a86e6f2aac72260afc333eb9ae22acd6fe555aa2656313d056e41aae5bd46d0d97)
(br 90
(pk 8 30 0xc22ac3d9aef45516ebd61bb117ea8914ad96a5fbfd784c3457f9e8ac896dea6e2d8d5b423f4055d9a421155846feb5e66a1ed35fd1017bccd86371ab41aa3a25dec886cb60b3eaea91a4aabb8cc237f0842394015f0b7d71c14fd02e57ae58b5550f4fc35949d6991c1196bb309fc3d2436ad064672ffbdb842f3d36f51b8da8eaf431fc4c1601192ee4583e47d015bbcf00d794a57e16f8de5fad7a96a7d0b0d09d885f0284ebdcc4351d96dc7560e9646fde1b2ee0b63f398de895d88c03fd16d6ac58e012e32de9aa5508e1092cd65b39351ef454fd06861af50d84a0de0a5b43d1506892ec68cf05d57a84708436fe39382611f30dd1995eef30faad0b997df94ab8e7acd9462673f1)
(pk 9 28 0x11c655ae0a832fa18bf052e133feb6e694ed9fe0b807e6ed215c933a6ccff190f8b97700a1400f2aa90de56dcd41a097ede3766bc97bb6a145cbbe339e71c51e10bfe97d68b7d3b25112a805bb7daf4d8c98dcd2fbde77e6b1c1d582af8bbf5680bff2760c41fd1305e5a90afeabe8ab3ac781970b8bd9ac7e9fa096b1d4250c81afdff38bcf2f8ec41a99bf9b8800be8160e1876419759e5a3323035fd03a160f43ea6aa77805b9c58eacbde44b612fbfc471774f25d94150d9a5d17737ca7ea2bf7a5e2af5ea8cb2ef31d06c3058985e13c73098734071346e3b1ac2d0c1018d298bb29181b1e055f0af3d80efb231b06fcd29a7ea3550bac86206fdb799b93b77b1d7b0b82ad521340df42400b0a9dd9eff8625a32714d8b9d56f537d9f7cf1db1d12f13ead88c4a854ea0b98dc36f3d0464a65a9684c1605fd3e970db1))))
(br 158
(pk 8 33 0xc223af2daf487540efd7c5ee322e78abdbb7c55617dd7dfb2d942ffdc16b943c6a750d5c5420fd5d147f835aea32db2b7c22cb3dfefc8dc14f503496359eac5bbd24b19ae22b5cddbcf44b2211d090ef6ba5b5f90784c70b021f5431b21bf87fb14fc4afb258da1b448474356bc8a26f12bc2bc9bea348d5d158cb83bddf6aa4187ad0030c20d7e1d88d2a12d9170a1d4417b6cb7913faa5acb7a96aef58b6d42c23495f4988d6b9e9f25b5ca1d120a430aea9706b6d85ee6ef3be1732deed37da6c5bda16c1405844d79ebfaa02cfde90b9186d758e17333f93ff24300816bc44d51a41792ddde563)
(br 190
(pk 8 28 0x12126c3bbf782cf79b2cb6728ecfb6f1bcfa839f40ffcad95ef7c9336547178c45dbfa3d77839fa0a5dd78de0f809f7c964b79505869c2435e3b6499072ac77f93bebe19e71c02b08de18907f2bf17af9b2a75a17b59926fa460b547f741e569b220b5bcd62315971f5e6be8859170b2d38b5135a3df43e8abd084bec88ab571e6bcafda1f63edaf283198427987bb446360b776bd00a0c1cf7815a596a0119e9f94856f6cfd4d8c8ba089784ae25dc8feb7d1a888d8e5f2dcb)
(pk 9 26 0x2a2ddb340d7051da1e851bbdf4c26d1c05b39075e07eef86658d7bf0d4dfe41b659786bca3277deb787c55812bf26fd322cb3cc78c435232d17cfeae19036dc36bc6f0596b2cae08d3b08015ae9fae46bcf698fb1aecdd9b92c6f20d9637b5996aebffa06a0e832fd5df7e6e257b2a0cae5a23a2007c89a9b5cade2f5eb64164b6695fb4ef370456fcd2d8395c5725a57fa5d87c140895f346f6596efde41165f72fe89728d713e8bcaf8fbb32ef4bb7d35a62fbc57fd04976fa1dc18fefa1566a0abd35b0996bef4b1eec0fd84b2d359d440269813f57fde1fe7b5e1799871cd19776012db09d5de31d165fc7ffa01818de8c79f4bbd34db1d459a1661659a6e2d8e0ea892c2123cbd7a86331b30abf915e26fd11196551f82fd243069b511195cb5460fc5d8296a8d7af4fb0cd311ca2eebd7e9b6686c486be3cb61f1184544b5466434d4068f65fa5b07fb21b9695c2204df842835147be96c0a1f2e1bf92ded2b)))))))
(br 78
(br 146
(br 116
(br 166
(pk 7 19 0xf706b34108618b96edea120fc443879cc6221dbc66911785e245cc3387341cf47b375ffa60625becd5ed907e86e7fa55091b8e67ffb0e439b532994bd691b891fa1aa7066fa52e572d78b085153f030db6433beaeddeb6842f99d29eee8a8607e02c3f5daf6f77cc654493b00767836eb0303f0f43dc1a1ed30dad9a9)
(br 94
(pk 7 20 0x15e6648b292cc60b658e2cd06a1e5ef705d7fe507e2513e5c76d363f457f17b668d4fe84836e1eaff969c1719b34de7d5c319165c335dc513bdf662d3450657fa245e26e2f50b7d155f6f31cc7541b497a3e7fe9a6e9b598daf9973838d1d96755be109d2fa8312a9)
(br 70
(pk 8 21 0x6d6fd5008d8b7637c51e354fd4996f87c369955e2632e1f4b0c01d9955fc7f730babd7a46751319d2b94fc3ff4878cd2e1ac2c066037f25c33585e7c36cb2bb1f29769f7b8cb084cb347fd779fcdfd43a69747dbc7b3ed98f1863d98ea9469d8d4b4a2cfa2ff30ff3e1377a3cc7aa6efb4e659150ddf54aa0b4557146ae349655f70ca5cf6fe53a07ea15ffea3da06b7f9fea8621a1a976ecd07b511b5e224e981a19cc3df7fd069c74bfdc76ac0de7bfef99d2a71ec9413b5ecfe596cbbc710e786cfa51ec3f00fa6a417b898c35423da899feca73668ab0c355e9f87d723d99fea2b3fa0672b01d4e91)
(pk 9 37 0x5b4aac2f8e86dde1266b2d84ec01a9371c4f563077ff4c4b3c620fdbe7a928a74d3ad907bb8bdc41da1a6218895ff4e9d26307e6cd9f54326a4421ff8e80307ed97071a062a44a9e93077cd0359b7d7e988c73ad307ed936a1c2567bd42c366e5977a94369a85f4ac40c81b269ed9bbb8f557aa8ac6d9105a7a35a762fc761f3181b4eeff2195b4c213682ac157c754a937a46d0e79d2efb68bd424217cc860efd69d83f5390a77677171d76a8ae0e5395090d145c3eb96cb1a440ed4bd7c4b8b7d6d31bff0fda451e6ae402d95db0a934848eb2c5b3e5aa84b25aec65a56f4ea7a76a1f5b4c6b350bb59af9a9da896a369b7a4bbc7199224fbbc665e2943fdc34d6f7b95c6b0fcafe3f85feebd412b8cd217886e19963c2643650ed477941cf0b79e7f52f523d95ddc6997d3b19766910fe866b67653961e07c0ff2956a766b57fa5da1ec23187e31adfdf141786879485e7c36f112abda66d73))))
(br 124
(pk 9 33 0x98018acb6b99787cb8c10bf69f69cfa25cd1aabc0efef90b497b4e5469b76aaf198b8d157bc5e7a398d2738af2cdaf482f7d174f53abd15889cd361f25a0d5f4217a286a6dee1f2582c424268f57dd58494c2288f90671728c892f554e0dfa79bf33fcf22e567d70750b19d5594354aacadce2dae77305eda82f24b44a6dbeaf455fe52f6735b46f537f40ddeaafe63a83615fef482c6a2d63d4466bd0fbdc02379b8ff0c35daa7578345d0e37b276830defe1fcb9bae2332c9761d450c37bccb068d9aca58921a28cc6a0b7b957f47f550fbdc96594521cccdd4eaf9cf04bde2b4dafd4e731bb9ccd2d8de5fc815d522734bb2df30bef43f06bdcdccd5b358ab2cbd58da8635059f4cd0eaf41bcddd98198dd9a841619bce684cde8e3edbce76fb09f4f6ffb6911fb19c1f894a61aaa2b06740e1e630ba432f3a46bf4c6c7eed4eb28379a13372e31d1abc77e5179cf72a16fa2894af18dcf5431976fa296d2f1a09eb9d6d2e0f58c018e7711a965be8a31d53743c5f4729ad)
(br 123
(pk 0 0 0x0)
(br 100
(br 60
(pk 9 33 0x29b1d0f4fde2bd156a2af3eaa86ab86bd398d662bba98f593911d5eee0cd12e70ce0c1c592bb1ce68359db4a1ed3edb50ae369cf3a8d40d0fb35f595066b8cd4eb2368ab31acc756fe1fce22129e290c34b9e8e3a43535dac2f63f78fef12dfb89f8690aa8fdde8aa7156dfd31425d146584e77a92c3580cd6cd59a8bc50deeaa6357cd859599ce66c305b226535643335d474ab8ef71fc360d38bddde432ad5c5d35dac5d7f9b21f88aecda23faabc44269e3c06c57f6e2b82c660719a5c738d698c61af52197778bfe9e2a39a473b34cc51d422ac238d521c7eaf5c4fe8782c5ed377a986b9ef471c4339f69c4672ce9c8e8fbb4b83bdda6a32594ecf5c8af941ab351a3ce65b7b8bd9545eb9a1a4fae73d83594fe6665f15929ce7aa008bd1595ac556da7d77cef156a3a73d72bd804c75911b44a8aaf66b4c36cac2596fcf8da4e703f1ee7eb8b7c56e0ef52f5180196c6f177071a486bdbad)
(br 216
(br 36
(pk 7 20 0x164b686ad7ddcea9b5f8bdc74d5acf32db53f39b1c5ef283513ea95771e479ac6d5de59f517ec7e1a690c56d419ac59ef4daecea7b1695d57c417834d7797387d6d77a0c2e1aef571d5d080e6e0d9e42f361a2f35c89b62d39e173326dccbff53eaceec15fe97550d3889fed57b19b2bef79f775318d9daeb7cb)
(br 92
(pk 5 11 0x3e5ae68765aa9b521c6b22349de2f0644b2ecce9)
(br 95
(pk 7 24 0x1122b8af529c9931f31b8f9edcef1399645eb6a8e07ed9388b45ee91686e5369b332e1c748a6e71a566ae4d8ac0e2e9d5be690a7e98b7a84735bb573ad398bd6d3a8b6cce9073c3efaf539ab8d45a57ca8343914e0e1a4cee7133dc8625dda487b321f29f5cf2c87039b5)
(pk 9 28 0xfe8f4f8bdcfbb52cb1c9664cdcfe8a449f5d2ae1c63d6639cd3740e79fcbbc54735a2abcb22bc7e50fe1b2e2f4d92d155e6ea1f9aa944b6d915e6c311a05a1fb86b2ad66f98f8ddf370738393f00dce3494d9435ff2c837e2452c9ed0db2749cd68b4638da3ee9d244e5bdc5d5bb232cba1a6cd7946bb890f7615cb9ce37a689bbf26e24e6f987f5da15c4bcfaf57964ed710f92d5e571a3fb7036166e5931b29ad1eb341ada47fcc072e7e94b1683d91d22b9d313ee5528734969f57a42b3650f967f3371fd5d7e8a0387e073ef67f34abd94357b5b51416a168fd31663598b8d8b32f71d1aaeaf66345ed46b2cce78dc0e1ac5e9fbd416e738855fb8b17b2866cba4e6b4438fbb0bd6617dfbd487caaa83168d0b40b7f2bb1dce18836ccb3bb6c839f065f2c5a47abae74507de55edccbf532d4ce617863a7dccbd90b8695a6b63b0e529c02ff9cebfc682b3fb5dc46597509d2d393aafeefa69b5))))
(pk 9 23 0x1ee753bd1e8387ada1c455bf8ae32c8b0a8c173e1091b0b8c42f16fdd30d7f2bb16845cc73bb5b834dc572ff770dd3ef735bc4bbedf878ab9729acc576e1b34e0cd3ca191b9639c738d2e504b68d5fe2b0c4b81fc1d08377c563745eea6aa47b9cb5c94afc774d01dea7adb48fd30a17395aff0d9b15ee22ff2f07e039a434ef8aedf4d8bbaae73194f839dadc515ff8fc1a36aa51b7096cd95be12faad01663e3ab335bbcef11833c93634fe2d6b26f2a73dbeb5d8e8327cfecd2d59ec66fa6c2c29955fcab3500ff358f7774ca6edf59b69ef27e09d87e71cb069b2570f7eaf2598d4ba7d0e6e637f06c84bc4574398c35dfe1980cda5fa1a6ddaaf1fd0df5446d43b3b51abd14c6368435c3209dd11a17ca739453f598d5b2da43f1c4707349ce4a652470b173ff12da73b64dab42ecafa160bdb94d0536f13aa0d0c39cb8d790bc3684cd8fba66835e84cd7d1a5f765d2ff0033db67ca3c35cbcd9e0e5db64af8fcbb3cb79b1ced34b3ee123d6b7c9fb83d50aff457d339dbea27df22e07e019456cf2963463b9c965b6c94dbe1aa12ad1a2ae93fe4b4aafe6a39307e3db83e68b48bf49601e1dbf94fbeb966d6ab)))
(br 88
(pk 4 6 0x2adbedfe55c57d95dbf4a63)
(br 94
(pk 8 29 0x69dc474f88eaba4fba4bc2f5a4ba452f1a82e3d0c49d285767cddda91d1157c3512feff0c46f53b0fb2d0903eca755769917bdfc9e86da7061fcf52f1fee9f5b91d35ce9c4ed4fe2f5f8ec3be1ab9ef742f9f455787d94b4b987ff70fabcdd56de0d869e4feae2bcc5abd943e3533042861f81fdc5abdd6986a2b7c5723a9fa08ca9df50c960efdcd627aff3e18f95113d733357b2aaec81b106f708abbf92d4fe4d69f57aa9be3976ccc6365df311b4a5455159b08ae17ca659f20ecc1623a8a2feffa05b580e08a7a667ad194e960596dd24fe385c7f0472a9bd734336535068bdea351995c1fb1db85fc4cd178ca9c34665b44837eacee86b572c14d433e9f9439aaf552a8d7b97896f74337c713f2fb793f3d3186555ead7b0d5183bb)
(br 119
(pk 5 12 0x2250d4eee9747c6a8acb41b28cde7bd7ac7)
(pk 9 28 0x8f35d4ec3e1d83f2da7aae2871e0ff696441636c0c454cdc66c882dda8d779638bc6d8a2931b51145298de0fc3b5bf2cd39e80d9038f78b65ed36d1094f4b7f3289597117ba7d6305a226b86d6288ffa2f4fd8e17f94fa8e4797f981aeb4bede17a761c7674184a8979ebb53e66bbc5ad18f1de46dba57be8d715636a7e9d4f435e3e19742d35cbc96618a65f5cb7318ea853b88233adf318de0fd7469ea778efa7555a55cb1b4ba8c09c978dee974d589f97d143fa29de587e7cbaeff2479cda66ec7af06c751da98fbb48953a340b56ee9769bc92c5b9aaf1cfe855a986b1c6be504fad97550d5a8f1de5fe61f91ef9d1d933bcd4351ad979aaa6332dcdde9fbd2de81acf01dc74cb13b32eda631ab63a8e5310817e57cc3b40cc69efd51abd3e4b05bdcdcfacd4f9ad16eb19c1ad0180ef5372967ec70bea87c6b764d8bc2101bfa9b414fb34bdf365bbc5b97d574f9a18d5b86f1e8d574035f8ba1b5dae7e9fc1633518b7957a08cf97228fb4d54df1a12adea383f5f83e6e2f5bcb84b55b4e9d97596bb1b46a86a3b1b9c2bdf59afe0ff21fa9d07ecd1a82cb2af4f61855e80d76f3c01c78fa5dda92d3e6ef7bad383))))))))
(br 134
(br 118
(pk 7 25 0xaa6cfd326389b99fe8651f3fd4137615db1c369b32638ade0d86a41ea0dbe5516feb18a66378b64665a567d41a11e7d92e0ad8fe73753a0c0e3747f914823b279cac11038e2ae0565ed31b4a7e98c03)
(br 90
(pk 5 10 0x14afdbe2b4334fead7584d424d5ab41837c50f)
(br 136
(pk 6 22 0xf2a76551aed1466ef638d203d2eb43407508bd0ca68aba1a365b78b7b83d519773a456550afcbaaefcea390e1e83)
(br 112
(pk 9 27 0x3c98aa43c3edd8e560fcb56d59c24cbbd3412ab3fc349a793b0941ad5b643eace8313b2ee1a5fd55fe690f84999307a2bb8954368e59fd6364ac0e5f9ddde4c315fe00cb48a4ab1e8a4efd3714d1cbb9d4d21af16eb5ab01c24d07c1cb316d1dd9ed9da40fdb22b1665c89ab32b0fcd367f84df2e0eb8b19c137dd0f4da08c8b9bb1cb7acbf7480387eb17032ef097f670ac01966237f822f58451e07ea49a0396aea7dbfc75576cb3b63969b2bfecc40ecc339b50b7e92c5c681495dfbc98ba6c1343f8f571633c0e9c6f0969f51dd5e4cbbaac025acaf25e8283485b24d190f82975fbee178d2cdd65d7f8de22fd1bde575941d7ba7d67df97f711d863ec81d69530b8752b068062125234fd05d4cf823711c1e7c4d0d298af1c2f1a4bbb4d361a960bfef591f063657f3f0440cac9feb41962d3ac741383dfd38cbc1ca504a62697715ad206158897ea5a69d5b475eb2ee836e7b)
(br 88
(pk 4 7 0xa67514efddabfa8e551343)
(pk 9 32 0x5d1e5606aaf3e6e8abb437947a915c4c207660fefc2b11fa5f8e394bfecf1f403b7898d99bd4d54343eaff532b5b5931ec57450e28f2cc7d9569f4a66e655af26b6d2df7f1f4fe5aa6ca019a67d530ce2dc70da9665d5ba67d2ade9d07e0f542b90bf2fe8061f09aceaa221fc3eef59ecc5e0f4427932d03fa1f10927eb453ba7d570bd973e796527d69e63d485f8e565dc2ba98d14cf64d09f0e4c43f54d3766131ecbbec85bc7d94578184ec5ed9bf5d0c47b0d0eccaead1f9a4530adb26efeb569f65815c78a6eb7d467e23f233af43595accb358feae9f7baf65dd0e296f1107a3da8427063f856698a55c2b6e3eec8bf62cbb9f53b31ec534184cd22dea47b0f44fd9a1a259506aa131ec69113ea9db1c2235cf8d435154213652f0267f5fabab4315a9b3ee2180e28de86a61d55c2f7f1eca64cd1fe3b696f83d23cd92295aba0b1c7b09b696f9930886703d076695a29c1f0706eb567b691749a9b04bf595e6fd76cff4f435b20c9fd5a9eacfb8d981eba8eb423af07169a42747000c9ad91d84456751f46a1347d4ae977175c6fc753db83bc585f473686c9eca71e82a14d9ba18ac5e3f89b7faccb08f5a56a607))))))
(br 118
(br 139
(pk 9 30 0x8dda569b1b50e5b78a08cdda9d84666b2d1d41ac7233b46dde5ffbe44dbd461370a90acbdee5d96de20dbf4f7a60c456a621b4d06a94c363cec8f54a6c7ef2634bdd847c867124506df67f820cae1ad72dbc504d6df2a93486cff19617786d4f76f729a8e7e0768fbc4ac1fe0f54914286c31b41b142f1b14fe8c6f151c4d7070df39e76b14f08473742a22981aea388ade4c1631e99349b0eaa5032305d1c23df14cbc030727a69d0edee5b17fd1b50a48a0de76115b98a6f7638bfc90c36df0058fc8ce5b4fd4e67f8ac41e6d85ee2f0ad4c9af26dc18c9b0c0ec9aa4f12d896f9bd9ca718cb6efa6d3a87199bad590fe233de0d867505a7a30f8f9c007672f05f1ff429833ce3938622723c55564b518373a20edf5b2191f916341d8f98515bf6783e5bb381ded137670eac7db834c86d250255b89fa79dcc8c459eace7dbd8da2126d0447e44f88bd9da3d15da5b5143a146d5db653d7df7f50233b9379c22016e0b25aa8ca0ac24bb7542a25e7cd91e3735cbc8746a13d7e90b14487d50d687bd334cd6c717a986d69bc58e28306e7)
(br 143
(pk 9 31 0x2083646c63119f5be8ba937a435219185e8b1ae4c78245a3c63f3b202d8c030348c3d31cd231f79140e087d4c706c37929a0bbe1c0df5a3dde2305b1cc746a489dbea0f40189a5e51c30f90d4d8ca25d4a39777a3cb61b4cddea8735b1ee94777ae8bdce39db28f51bca845dda0394ce631e3dec2328fd667f80379698bc071bfaef9ea3648e1c1846ae10a90a6dce39f8384759def471739bacba8617d1d94195dbe23f3abd50e225118dcf9610e29196dead31719bcbb5742256326633d4e2063d6410fc189adde18c7c8c5ceb1b1d85d9322bcf347e46531a40d5cbd31e295cd5b4807836f980c35470883f0e786cc755ec8b3a067daa6e3b556533e99fe070471a01e0cd1ffe9456df269ea1e84d0164d1d8062cec6f22edfb780d23a15e8cde51e4311c39eb4a11ab916f5778d5d4fa38bd4b4227551dce3a8b39986aab534147bc82cd6ef6398e6942977a62ef50bb1dd003d0bac5de4adea1ae3b37ee83b5708dd6b160f4fa01ade1b559ec67539c339b2c76f96cbaa65a067d317cb520e21a2f23659687bf55d63a0c211b9475abb178adce004f7be6d)
(pk 8 34 0xd4a739fe53689518457a0f9c7645255976107dd2170389a4b3b47ab1de779ed5085e3d2d94c22f3c7c0180468a7741a1f86d29f78bd2cff22379e0fd74963eef2b14ece1715d5570cc4486aabbd5dd58fe2176e0fb9d471df47fa21fd28e664748573b7cbc6b367ac4d29a85216988d67398cce77abbdf6287bf6a7ed379c5dd70df466a2df39deabac60c65c2f0dbe852f646c22f5c89456d32594c075bc4ded18dcc1fbadde739bbead07becab8e2751586d762f51cc6f16f87cdcf77d4398c3ef16f85f92da7)))
(br 154
(br 98
(pk 9 30 0xf973342f519f449862831bb2eede0fce8b696e63996e6c30e6a9c7bcf0b55ca687042e1ddd1ea28deb5cd1e64479726f360cfb54cd79c5dbe8f4dadedc23feb0a99ba6d3f5e5c976dcfe17ed5157a4b41b2d849faa865747b2b371c9f1e7c2573bd48c96d4d760edbf926273037a4ee061917b7a9a7c07110a4376fbead67fa8ef2b6aa8d67d5e86834daf42e0ce9df39d5212458c34525a5709abffa114188ff4cbb1e7076fe87f4669f1ab19c3e77ad53244aec734d6f6fa7735041f0fcc6834da244fbeb087c3bf3b4f7d858fc96755565b0c5a6047ce4d2fe77cbbc6a3896d63449e72d9a66ab99a63862e9bf067d6836a5d818894c3b0846d5bd9686911bf964895d5f06dc08ff4d3d5bd3a18b2eed458e9b2ba7dbe8307e8939c28c2865aa6bf3ec7e52ed3e48b085eb4c8b62d226e8bdf4ae2da98b4ab2272c1fbb076911137fa75b891839f14c79700c0857f97a6c1dd56274bc3383b01e14360433ef25c17887cf6389dcd2c25fd3f7603b2f5acecfe8675779972cae2422f06779e9b2686b3a4e8d65175ff1f6df5)
(br 166
(pk 8 29 0xf6f392cdc40e7d684c509f3f9168d5565a53d196d6f381cf17a8b1c66d6e9a867f521095ce9335e53d698be2c3826f31e0efc5940dec2399783f01e8e3dadeb4a7f1aa9af2de67fa0622089f4e26e854f9c568625b7963a187bbbc40b0d81d558cd38dbc7ba39fcae0dcb524fa0673f399303f15e17e68bbc5e51e0e2b51f768e7f1fd5c1b96a4a3f9c74d870daa9113ce35d0de2b7a1ea765a4229b479ba7a55f9316c3b7770e28f657d43d4ecb4a7a10aff05eeb0e7f69993bb00cf261ef2e0c43c5ac9d8636f1ec5d857666c7bc55ea5e9676c73265a53dc89222b)
(pk 9 32 0x1f4a3976fae50555849f7d57d08862efd9f6ef128f423352f110908e5aa1e9d2cbd28627eeb19705c0383e715eb5fcaf131dfe2e64f811fc9b0aed0f2abaf9c5bf5de565b5bfa615f8426b92d9fd04b58d774188197761551ed69425d2e3339bd2879032f77f8a29fcb4a7a6d175f58d222d27fc72c2f5fe34af438f27c24554356b1e50c2a391611cb2109756f11fb4eede91709b192236a3cfb0c5eddde5dfc8a4778bd48a44d6a6c53e463bf1be5aec7d135b4c746b1e83398acfed3cd27c4ff9d6f0854839325adcfad1487e2bbc662be8e6d14c34794779fc4fecb1e76e3377a87c9544da604cdf838d043067932d9b95b2947cd3cee65df1c863765638690f0f89fdde10fa95c7f1b8662103b7e635ed7a5c96aa15d8f3ef519c53c9931f08dc68579fa127d430cc77ad7942f5084bc23f389e73cebb20e59bb7d4ae93d11199425e1794ade1a0195ef3bc9faf89e4c659706fcfe2e62b8bf289bf537cd7d87)))
(br 234
(pk 7 32 0xf3f5af4071965b28bd424fad21f09ba843ddd85127d2ac2424c47e7f0847baf7071a57f93a9d65ca1c6a7a75ad65179e7f2c2322ef75bfb4fff89d6f12fe1c07111eeff9359fe79cc7712b8373297b9193afc94469d7ff12c3fa879d8e1c4daa11c2aee1bbceb562ebaf2bbbc4ac2348a3c3ce4d5de8e7329)
(br 86
(pk 8 30 0x40cbc9f37ba58b5bca7626bccf464eab045558067cedb6610ecd3ef21a4d6d2cda216d9be7e4d12df2cdf4b4a7af76d2896fb3fcfd2977f3a1e3e8060f50f6d2ed33fd4e6e1a2eb89491a8554f3898da81adeb88de6e00ecd0f676da466aaaf09a3dda3991bca8512df1b4b5224f503850bc1b20652737dba28d9b59d2b560f53ab420766b72af6878e7e740c4d518d54e1f156ed56f1986cb2ed05abd1f669144b7d42131b46329dabd1e3517c0ca51236b7c8d56fcf381c693e7c1ceaeb)
(br 136
(pk 7 31 0x15e17fc35cab88c4ab88bd5e111a5be1fa55a7ca8571374573fd7a11f38afff1c5714dbcf456550933a7c7634a141eb7c7bf265fbcec60ec62d318e756f870995d59590e5756875b48c261a13b42a3cae2faa5a1a75e5ab96ecb50a7d7aca0eeabcbbd8e4d0bb0365428baa95fceea2d2070c9a1d8d070f)
(br 210
(br 206
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 170
(pk 2 1 0x8a11)
(br 58
(pk 1 0 0x4d)
(br 124
(pk 6 20 0x7f34849c4b25e35e529dcd9e74d970b9ae53be88483233ec78ff5e47c3b33e81de5da9d4f4b50f)
(br 204
(pk 4 8 0x8b0f09b943ddc646d57ad317)
(br 88
(pk 1 0 0x3)
(br 72
(pk 7 19 0x17778b8cf5abbba5a9498bf923cb5acbb8ed37f07e016c96d06c73a90ac77778a779df066a4317399180fd69d4c7178f110b72abc46210da844f99565e364bc61af65f78034632638450eed3663f941d9ecd4257)
(pk 9 24 0xba7daf35ae4ae9b655e90366a1a8c79f6ce5b0cd8f818b9b94a0159cb7e46cad1a9ba3d5fa6ceb3e66a7df5956719af574b67d5b9607cba7c3f176e27dca170fd1eb656acb535bb4ba21639fc6a1ac797800b28dad6ca6ccd17c7bc5903830bad89f5ad6478b9b2f2f9dfbe8bdfcf9d9cda9e7e9fc3b01c338bad7258d73e79a76358855eed430d6ff030f98e8d58f776605b4cdc0bca0396c6a1afca58d63ec72d7695c26aaaf4f851fd3ccf95eff0f84cb54e598d7f43e5b5ab4f83f294350846fcd9b3abcb3ed5575bfeb16748dfe71665ca440dcf354eeb7d5500366b73ea7c4df390358b01fd99cd6769895d640d4df873b353b4dd6aab3ec9661e90cb5962f033b9a14c9a3d7b3fa0ce279d9640c6dd4e3bda5089abd171d80e46148bb6b16c5b591b0fb29eafb576f9cc7bd4331f348f22fcc55b2a06cd2f0841d949f4848cf00b096ddab1cd9cd1579640c8c6e2308f0a9c10fd2da7ebc2ac42496a7570b94f76ca9f179972c3f23d157a3517b2c2106729ef21a9c212bdfd913260ddd1091793f5d085972ce367fa5)))))))))
(br 92
(pk 5 13 0x1fe0d3e6e5788fce6310e0bcb4c9a87ae9eab5be3afb4ae9fbf4784691)
(br 88
(pk 5 13 0x40fce01cfb71775a3c5eb8aa93b7e85233a95c91)
(br 98
(br 186
(pk 8 17 0x590233e85bb1a8ab2d5e90f92ca5cd0f8c9e59bee5b3cd789aed1719fa7131babfc23f2687c019fb741c178ed0a2121134ece37aff4787fe9f43eaf084d62e27e3610bbd5e353bd760119e5f9244aac8caf5a37eda226cf84df72c5a3d6f57bcf00a1855f688399610b683d387e2ca1c6b48a3d5ecd2065e5c4b2015acb14e1fb4d55ade017b9ee5df48c76b1ccf156157e71c6d58619f81a1c3dddb488fd6c2ac4394cabaf27f79d5cfa0b8eca5ad4e726c6709304e4cf1bd3fd9)
(br 258
(pk 7 22 0x14fd6cf7b6942823cd479cdee5d2f53bb43445479ad0333fc9be491bb4c4dce6f24670096c910fa8d9447ecff2c58038f58ce5795d6f0c5b25db67e8547e0c708726dcb7b58ce850dbfcbfda7710f39b7132556bb9f2ab4f949225c52bfc01a1446ed7937197bd9c6f)
(pk 9 29 0xecdf346ff5e4213eddf99f9cd7a4ffe84ecbb8526ee86ba6286ef5797935714108cc8cc1391f3346a0e7b8b7f426b9b084db3ade6e3783ff2621447f69c6fda3cbea0e7dcbda4d9797d0d3cf6d10bdeea757bb58eba1a0fdb2365dff63c7ff394001c5ca5eed1febcdd36234887260b47b1fb64661ab881687ca37fd4db1c46edf3996ed2911bce5cfa7d18b1d3f1aa886bb1fa3c6ab89f61d799a5cd98af39b394dd690c39c0d8eed1992c6abd454388d558268ec55f9cb16cbd93654a9cdcd979fab7ab9de501bddf4dd846b00c4ecf78314931266471b779deb5967d0dcc418991d84d24eece17bdde74c465210fdb4962ccd08ce7277f8ca1d3142876a5b4d563dc9b3d167c8ef74c467c980fb58ed3d7932926c72e63a29220b4f5f50d466bb890d311ba97bbe8c8b9f46632da4dd0b7fae2461ee610fc034d935b4a620fc2ace223ce8aafc8efaa2866f9f093b00657823ef53dddbcae9b768838bcae9fcd1f70e3f00311001ddfb898dbd6db24d00347b697930c7cb19c18c28b837cd7699a8393f95e727e9c9a1a8521972c5ade1f90337ae2fa5)))
(pk 8 30 0x13e7a914c6feb7a7a1b0e77bce5fb66fdbe0fd3a1ad9c769ade9ec38c6b679ec2f55fbf8f39150ebf633894316376fac10470c366b1a4fe03b1e84f38bf23c3ee21c4dc721dfd0deed31ab667cc7bd21ee9d6865f5e1bc30858eef3f8cade2e260c7775e2377b2a7c071c4262faa04eefc4d110eb879fcb1d608986fc1dfa8b64daf69f9c19d96357788fc070853fe4010bff9358cd7beeba34a289434e2de7f5509d4dd3eaaae5784edb2bf1909b1ddeba111737555bd429f5a57bb6142379d228f))))))))))))
(br 90
(br 146
(br 116
(br 159
(br 139
(pk 8 29 0x12b1c3b6caff5b473806a4212df0f245f68943a7c73ac62905858c1dfc7ffa4fa85f7bc63cfeff41a8d6f4ebfe1da1ee122ca0e4b45599c0121fff1a83766fcf8bb9f977be0b3fa7de7cd9779afb014fb9f2ec768797fd0ec91ea293fbb8920a2992f403f412dda7df54232bfc6abd44bb5b2df452450f2b867d802e75a9f5128abf5a7a49d004760fd6f1a8cddb0b8ea0a1e9e90f73a258fd14b6fd15a7c1b4598e9f06d48c8eadf60cbb79e165ad997671605644e72d87d72ef2d13)
(pk 8 30 0x63b9d22597bb1de95ae1b6686224715bc4b54f8daa11722d3f22c1860d4fbee584c8a5edf46a1f488b89183de06a94d8361a0d885ed48d7b90fe8ad8eef5bd68c3e22efe07c3483895056f8b0e2180eb3d8e18afd318196977a7a9d43d6f4396a5a133f8af7c31d4dda7ea37d434da096a5a9cf778565ecc7f1777fbdd315fb6606b7a1ebd6769ea749b861d8367d7f8a103df5248eef2dab409d8d8b6dded2f77d2dbde611c891ecc5961159ffc4f4b0b7cf486ecd80cb4b61d967f483ef589befe7fe1e006598ed48839d61676ef2d6031b4fe8793bf495ce39c87e78e7b3779686a2be883e03fb0032fd8402df5fee75eac53a5a50f5bd3d1ce6d22d9d8036da11d25a61c868a9b171305))
(br 165
(pk 8 28 0x10c35622b10969873831095becc6641cb3b9fa5897414422ec16da8707373dd43b65490e5b7f16d72260d7ed1967ee1b4da08b61cd48cb65de1b01d6d43ceef36b7ae4c7828724734b966d13e9e95da25de29b3c45dbd4287ba5958b1cfe1b37098f8ef2db30d84e9c5d82cf907c47f0cceed48ead70e7daadba11de927b3e90964bf5dcb1fc14c60e9f02be859a6365986bbfb221b08e350ae1ecd65ae922873a56a39302986d73de24e72e9456bf490cda7e1a830cd3a30b4a51eafc9f0b19eed0d519238f8ed4211ace7acdea5b16cacb50156585de5d45a1cbbf57780c5aef058b61f88867f02e30751b01d8e5)
(br 135
(pk 6 20 0x141d22fd2256af3c87498766573f53e8f8d4a2f76c86cb58e9bbd02d483e653f27b0f004a735f682f137)
(br 192
(pk 2 1 0x543)
(br 155
(pk 9 30 0x59ff3983f73815c1d7effa8c656b922072939b0c327a6d67616c3192d96bd8b122051aa9d76c899bbcd37f32bbc65c4a900922c366006738620ea194d87984654ebb29655b59dacd967f645df148a79ebbb880566659ff8ea8487fcffe7f1d524581f89db226d444dfeaad1ebdc31762c02325340cfff15aec1fafc73c3ecf2ec4c1c4255248a1ebf29c86776e7435ae6173177c76cc45f52d566bb59e7fca4359e8b03f0c72207e9eacf39f62dde36b747acea0d763fd89496987004b17f62e948ccb6b920e8741a7a0e9fd0d660adc734c53d77aab2c4ac6d29f8effe58922aac5687ad7c2875dbec3107ebfe897b1f6a3334e80e9159b3b418da39de7a9148740aca79efe171190747bbf1d7da8acfba293ef2d5db346a5ed4625518a050daa4fe7d896e93a73f9e419228b03f87c316abb0e79e678d)
(pk 9 38 0x13fc7008dbb2d49def2d16b62f3db27f2eddea4e24f5a27aad97f99e4e8f8b7311e2331a7f25d1835bb2d2d8adb2a4a32da2c78eb9fd403c1a1ef10cf5384299f8687e084e9872ff4d806fcc8e9d0b21a932ed496c1ff683529bfc1a2391d5a52d96a4b22cbabdeead7e0b7a456eda11b8de75465290afd5583fb928584b577bd233588dab32edeaa359afdda4a45b228707dfc1f90db82e08354278c15125a1c16ed2ffc22b189447feed2c67b644bed224dfbc87365ab9097720ff096c1a7af6b647c162b5f8ec50d1bbd7aba0ceed428986523782872eefc53da2b05e9976bd8367e25fb03a0eeff12aec02b173af16c4c393676b5c0d8043b525e4e5bab484915caf6218f779d65676ed487de0ea1c69db05e787c67a8d7ecb0584eece79af7136b315895b2b103add030509a896d5a43d0a08621f07ed3a726c9fa8d62c73f969ceca10acd8fc699))))))
(br 124
(pk 9 31 0x3cfbf59e11b43d91dea1320e892d4dc86f516ab5d91c83aa970cceb5d1e87cdecc1b9ffd30e7679875d06d0d82deabf20e4bb34daaad98628dc13aab22a972dfb956bc4e785a28dab6a1e9c17fb4259bdf7c9096d46d9457d89576596764b4db0b7c681ac3f40eb751afcfaa39cdeabb47aa1676a37384c9cfaa8a87ef2a8d7433739bd5ee2eba10bd25a84d7cd605c05da4b19614fdde6efb8657816aae4f5a20fd381c971a77fcc865617349577c7def51dbe5950a1e1bd12f579e0a0b5566b5c9b83ebebd06c50156c961307c37342e877e0de5f1c610dfa320b7d92cdeeb9cf71979e9082d465b15836e53f00873a31cfdf08e77e594512a9c2e3e4b436fbece763abf2ad2fdf62551b3b0d8bfdec77d434fc1b0b61d51a7ad12181629730433172daacf5caa776976faa13bc6bd4b539b0d782f0c875ea13987e6c86055789d88053bcbb1dda9b92ce6337a80a6bfae70dae821016ab357a825caaafd99f689df148b360d7d66f95396d43a0d757e8a176b02d0642b3075e54e4b4d86e5cb)
(br 123
(pk 0 0 0x0)
(br 100
(br 117
(pk 8 21 0x33d460ad4f7edf0d6e320b05fe1d00d74b417a61682f4e42c23afa805fa1cfe4339eb4e7d5a3565bf2fccbf67cbfc89677e690e5311c4ea53903f7d5ca62e77fdb2ca0cffda6fd076d2ffc8970d6160eb2c384fe9dfbfedf12b092dea1a641cacce7129d5be6e0eb226b43e6d563ec3f44ae57f86dbf542e598692e6e71d6b2d73df82865cc73dab2ac18079b5e8d6fab563539c522dd668e77df20c9739fd4f344cd2d02be87200d317d8cf2583b94733aff2ea2ca6e33c1d1a3b154aa0aa758b366c73fa557512f2bd544aa551b2e00c73a3db)
(br 115
(br 180
(pk 7 21 0x5018cce2daa36fb43a857401c5017553f864c74c71db3a70bd9e43f72aa6d073ef93dfd4448bc300633ca3d98d0276870dfef36aadea7bd3b4c01ef887d520ed34492def4610f4dee026baf1f5ea988d8be5)
(pk 9 28 0x7e534e683159be9a8e5fd997f46df34e9d842e01c75b690920c0743e980bca0d1b7d0bd98d6e70bbeaec16ba5c6ff6f94d2dd32fecf2fff10ce1d60c969b8603d3ac19b45b0faac69a6eabf717b0fdff5caff588696a0cd7543ea1db2860ce1d0d7aaf72e5687cbb65611c4b28935bdd0c1ff26161cfeeeb65cfb15f639db9545b119c55969773387d843796c361faa79fb738e7732c5072e4e77f874b5c52cfd41b05e53ee186d4db7e1d6ab65ee7f51d42b8ac4d60cef289659b2ecb33792d217db65159468ec1bdbfd6caff79e37bb5b58fcfa977e698d1e43a839a667966e6004dfeaab0c56d419076c86aff2e068dd181aa3a5a28d751b1fb09cca6a1e2f0c733b759958372e87afc6d8fc0159159ad1542bda8d6839dbdfcf85d769c41c5fdc351fcb65d0c96c8a8c355e0769c7fc25b942ec88e2f3d4ea3bdd853eaf3a58fc2c647bfc6f12a7c16a36115afdefbe1765457bbecb60b9b07cbfc3fbe431d9b231107fb0d2ec941a6fc3f171c75625951c3bbf43c2eb4256e1a5fc535a0dbee7ab03))
(pk 8 32 0x33386f329ce0ea1e9bd26aed4d60ce1daab23a453ab21f36ed7abd58bb1f9473e03f7e0ea1a8d373f7a8206d16a8e79f7a8cde78d54743d79146a9b22b5bb54e9fa0b28bbd58fd8e954facaaa6a6dcdafddaa7084e6f532973ecfbf834bfaa652ebe14f146b8338da0b2bb55eed435337a8b876872fe441a400f34b67383d4fc0181c35a559aab7071a4866d5139cd6bbf46afc218db1ce751d34855edcbf7d9f0582c58d6682d7b5c97d4456ba36ba6af3266e527f0bb41b4e7daa7da38fadc7655f7398f7fbea1a8a393e39caf11b4161f39c6afabb39ebd19140f287cad440f95e3f2cc057b16d1af739e197b0d03974696e5993fbd833af975a75)))
(br 193
(pk 8 31 0x1a5577a3d3fbcf5c434b7d80fbeaa8f666b69bd41af665c2e7f89051937e0a880a5b0bc38c24e2c024fe1068fbed17285d9556ecd470082a8a08cbd4dd952cdf43f70ab77ac5cc4faa8ddfcb365f735828686cb6a34e224b976f3eabdd5ed30d2d4fe6d2af68dc7f612e8a36a8b655fe4aa36a2bd42ae9c3405b15ecd68232ed79bd27fc4f5a11dae5cd0cd7f790f8450f5d9d2ab0eaf7387fa77bbec36c2a1578ca8b2bb59a73dd3cb35f60f5037686a9d54561f654357a1e0b7baf46dc7)
(br 94
(pk 9 28 0x2fd54fa07ed387afcf4b76139dea371baf76a9c7f769b9727acb913cf76be859ac89fba6c2a37a9f6fc354eaa418364f56afe17748cce55bb2cb9c2eaad9435faf96d7d1cf7f94866cbf90feaafb85f2ff32f65ec6bc3330bd889eb9dfa57bbe6df449657b0384335c66a30d7397bb96908804165f81db2a7752a8fe1d0580385ba577bc170756a0b4387846769a0e210b4885124ebd200d55adee9a865a5ce0846c7f4339e53e9ae3104298b6b053bcb169a0bb59d8d77f08964109d2363fd0b225f5ee28cb0c0b2f44ef17c713d085fc73864fe5df605ef2d71a4b370fee719d31cee90df4f7c371773e38175f4675eb58c75f793e62035ab1ff2844b7c57aaf555df8fe05a70ef6e115f4182ee85cbf05333bc4f5ceef08b1fafdffe85d957a1b19a285fea9da76263d1cb)
(br 117
(pk 8 25 0x3d2c2a3ef5500aecf9efbcf4f9f36e05b9caaef9e9f554d72a9b477f3383d0746fa60105ce7805ef2edb8df4d9a2473bdd4efca9f06aa8b9bd7c2e08507dea2ca69889deea02fbcdc91de7c7a2aa0ef50bcfa094edc2e83cd015766126682df7a6156bbfa3317d6c49f6930b50e86afc5c6b8da83d05844b53e367cc778d70b552e1083d29307b6d2da1d348e6739cbf2e0a3277e69df3ec7ba085acf234a9df436043f3054f410c182135b1c69e3a35dd646280a1bbd)
(br 115
(br 170
(pk 6 26 0x398846ba9c02bb01cb5e78215b158d28a212f987c16a36f89d0ce33c3bbf21b9c6d0433d5564eed9b64b1a25)
(br 165
(pk 8 26 0xdb72a3a3d0846670d751e2489f78181b34fab2ff590ccf0f2ffc5b986b8b50b832e74c73383a6b96a63ac8bd20151cfb3af16333bdeda617f02b27a31d35c756e71efd7a585ee595b3096c3f1f42acd26ba7c6fbb28e1b27a2bf49fcbb591fcd769ce78b56bb28e7069cf7907e9fc35182b1bc4ecf741ea86d8dc4a8d0cfba641dee51eedb97e6e0fd1eb0aec3e15ce797cb6a3a0c0727ab4b23987dee5b0b3e94062d4dfdc2b5b16d81ad28e1603cea8c4195d5ef005129cf4fd715aebfc1fa8c3e20f5576ca5b1a0089fad576e66e37a73d460d77307e37ade0b51ad8595baa4196cea33397df3088da893fcf89d4f4b26eb7890b9c48b66f43faca9f5a0d8453d69acf039f61ee7)
(pk 8 21 0x1cf7edf79e0063d19edf07e9cf87b2a9c1b5c8de421bfed7516ecef1775642ca3e39d7efb2ac77b7156fe6d805f5711a32f7afe24e6106c06db5b39a28427f15f92bf2bcf15ae2aad7376db2e33a0396a5a3bfca7576b65da2c48fb892d8d3cf2d0bfa474b57ab7a4b50f158da7a03bece67d5b07e277eb9c16020dae6ef2d5c83f6f80539e7f05d3e98371b794387a9c348a1b914c2642a128f4211bef2423e77fccab3d3ecda1aedb1b42cfb74e7845d6f473ebc87c6797794cb4e37015e97a6d6105a73d12dff7)))
(pk 8 31 0x9d5793a1ae1200c569fa9cb2df7692d9a6e3e250bae29f83674b2df539f5bb1c1734bef35da5d86073f4072bd30ae4257fba8c1ced89d2e5b7bb6c6794a4b63b347c02c2a3a9c3963f768cce8775cc5fabd12cd6fbec7d4ea343619f34edab910f76a35c5b52b0aff0d7b93def2c83f3e9d2e8673a8e8a4b7dabf2817e3b75f35095b7d469d79a85c1b5e6ef598b2066d5521e39a8eba5dea6b5f)))))))))
(br 134
(pk 9 36 0x343620ef9d1dbae9714ffc8d49e958370f10f5b19cb0b442f2664da8ed3f3c6e1adb3ab4c5c0e51c2c2b5579538c8bbf94786b56010f9bb09fce2d91de7a28d56ae426d5197b94683a6d762d8602cfa9c2bf37e826b5e85d5b12f21a41c2396da607efc5992c66c29fafc6d72f2cedbfd22c3c7979e3120e5b9b167dd04b36dbe83a2e16d57d868378bcbf8ab8445aabaa7177f2b2cde3e9524f96af4bcbacbbbc45b0d7c2feedd65f5ebd5a8edb41aa9f17b11a715e3427917cb6cf1c86893fae8985aa5362ed84154264cb4277e5aba729ee813b5635b4bad07be6f9e37b17398d215c1836ea43a16990c4c6fb6b32d4d6f1603b1d962d109b4bf03e2eb4b6a572834da1e53c16597de5e3441146af7f5b84727be95e9160b3b0c4436e56175b50b2cd62262a1f797b4e07ecde2164f6c4bda91b4fb7437fa66062d30d8b8e0fb4d047b8ff896cf70b0856636af85de3e4a73deaa6f7c2d5c328f3ab787d76a378b7043e7bd2c8ea1610c456bd5d6f9ad36b179639771b0b6b68f5c82db042a38154836177badaa1ef556e98fe358e5ddd6bb7958bee5)
(br 154
(br 136
(pk 9 34 0x2daed6f5fe9d6e2e508bbe1296761d85a4b9775f23d37f9caf11a3d4e7a08c96a8a528df0c8bde4fad63846fe7a44cbf16c5d16b8aef08a73b0bba846d7846cde5b79d3ab6affbf0504dbb5dc50828b85a08472d41b79c9e895053a46fe1087f2387852f3c1506931fd85694312bd1125dc561f2e4bf9d0f1c4e951d7cbb5e90f5df1c05ef0b9590557ad72d77c533b5da2a18bbbf17059f10f7f7796d12520b5263fcfcd8460bd0f9c533f2be1b1fa2a6cfec713aa2ee9f17128de869eadec72f943df0e3bc153ebb3f92f2872704b79c98ac3b5fe268946d1bd499de2ac365a6b3ef3a281b3f8ab2caff20e2577d5051c9cd93ebb86f44aecb49771b53d77fd8375082d8ea344a6eaa93fcfd7461ab94529623cb014f27e777b1cb5850c46a37330a6d7f898809679bdfe837fc011322c305a09197f8c41d9930c388f476a37930c5ccef908dc0a5d97d44331cfe46f3c13a1518da5a890056c2f317d8ea6f22c3949122ebbb78a446ef02a1c357f393451dd57a8d)
(br 171
(br 165
(pk 5 16 0x1032fa0bc83ac2b10d518f34712bd50ebb77b0828cdd727cb5fd0c26237d)
(pk 9 35 0x82050538567e15fe1f12aa91ac45b41c6b829658e11c3c2135bcf4169a8a429b433ceebb19d66bfc3f0c7568751d65da96c5b330865287599f8280a02df977c2550069d69d88a57ed61188e82a1b1ee9757ca3af629f3cf8ed48d62213af6fbbaf155629d4f4393af8661ba4887eec0b14615d8ccbb0ebc866d1239ac23c71a4be8744ac491ef22bbf2c529e79b7f09b8657b9351bb65a0846fe00fd4919fd3f763e4fb5919d8ce455f7db1c91cd20a7e5dd62140652776bc2725f79e5224720eb7b4cb2cb435129512cda33fa42b4393af79cba619f815e7a08749165ac4a352119998ebe7f08d68bfc4d12a4235af0f4ba3e57974bb3f412338d4bbe79d2919847461f245967f9b27ef3876529140585deb12f9220508ee9fccd5a5abcf862d9ff508c012df9d7b63ade52a24913faa8980761918d08c0a06dd015bcb545464b12afd853f5cfd0fbe78acb11f9221dbbd36c8e7f638a45dc5f397fcfdeac23b7cc26a79fd2b796536b95141228156f1ae7651e7d7128ebe129b50ecd015fc3348891ef63976f38cc917da931a9d49f1b02bbcc7f9aba5abe877977e16de71b3cfbeb8a6c913bf2e6279e19f48abe2132fd4cd77f5ca3be89f9))
(br 145
(pk 2 1 0x15ecb)
(br 116
(pk 9 32 0x3cfaa3f99618a5767f1abd069238356b9a0b635f65afd0507c4a96655d95aab4d994a6fc7dfdba299f996ebcf14acb8aff99b1205550d4f57a2daff3b7d89403f4f3d76569b5104d5ff94cff7fc3eef4f402b88ade4d45361a965fbfe9b5ca7e0579e656bb7d43a602d637eba3a57f2e1fcb69f8059177acdbea15afa6f38ccb5440a7d2e1f4b7567edf52626aee132dcaab4d8c9e78d2d68c7f73219e7a976a32c72d0bbffa829aa9d77b4eec3b1925a7e86737a8b96c10157700e96c9a40c2108e0b9d2406678b77645aadbe649d8a8acf79efb0c4ef0fc3e412ef4663daebfc87bf2fc1faff5ae1f5c805bab59ac5e78760a338458b5286d316a84646ba6d8e014128e1ac5128a21a85c257253e796cfe877784bf3f1cbf0c1c4ffcf82e0e21877018f3c311f862a1fb03f8a434f57ee4c0fde7ad37630f9e9fbbed70a6fd0e822df9e3b16c02df5ad5194d67f19bbd66a3a7e4856ccb1555dd9696a1dad71d59a65b0163f0b4150e332d8a72bcf1200d097b623fb84e17aa8fd01611d461bc2b35da8a18c805717fd2159ebfdcebccd7d1779ca3a88d13)
(pk 8 27 0x65cfae57a5cb18252a1b7c48faad27e1cc7ef2abf8bf210bf9d3663dd27e295fe792cba4f6bdde35d9876b5c6f29545ea48bcf05a1aafd17eb491515da6de7bd5073483d70ff9a2614967e779ea358a0d3d2fae8dabda1d4739aed4282e1275556ebd7e118513f5eabd79e52b2c5c2659508282dd9c3c91359d2a3a4217b12fa1b2c0ad34d805e7a292d9a16cbaf4916765f65bd2cd58af6868adf79e829f00a429baabb7d43e504b2d589fd47057f5ef3a7d77142135a0563f4fdeaa35d8d)))))
(br 118
(br 141
(pk 9 32 0x291b31c073a9ad7d85ba73c1fb6572a39486cb54d92ecc5f5dc2e891bc351b63a93612d57a9b5d8611b4c021f2915a6c0d4b9cde78477ab4c9bb5c21332ca8c3e01865dc72e97dac2f873420ebbdec1f0b03586dec46da0e68bb8be15a1eabeb4adb5dd42cd0094acc910fae9acbaea0b2d8a20e10d22c5c5eac83f2d5ea892f99a66f4aed8e8a0b5ecbbc35885d6847eb1b6dc47b425346f5c8d2d8cce6b32c4baebacb417e7096bb8de2b2da8d7515b6eb35b4c3cf1a479a0b5997f7c6fa19bd7f9180cb8ad7b0faeb7d155ef2c2bb58bacbbbce645966bce00f06db294662ebbfb8af69904f3e9d0c3295c8d9f11f0ab4fcb6c06832e12abc23a8e24c7bd244345f17f4cea11c910d058de359e8bba1dac2847e19774169869e7a34f584b6ed4b5439197b1238f36284d9d3633869ad36db51ebcbbef9122e2341295ef342e5feb7b8af058eade769804b30d3f5e8683f9ac75edeeb47a7ce6d08c0fafa0b4cb9066deef3d9976b568235633869072979c83bd92205f59ae2d5)
(br 136
(pk 8 29 0x5fc6720e2b0fa24659d96a8b5eb903f3f51e9803b6753583f365b31cf3a29770d8deb9a11b5b67535b2c682cc3177aadb65872890dbb6e57e10bbb76da0ace2cf1ab1fc344d50592cb6cb1b587bc0d5586b441c3208fb1c6d19bbd67f72f4643e8a0dcfc67b3b5c9696acb05bbc35eac25b508da3344829ccf74d9acb61abb1c504ea5dcbdf7b2d8e831b4b80a2ea1a716dd00551c22166f0d723525a9c34662b0df906837d426e10fa62d9158376d960b197bae9cd671717fcd1)
(br 112
(pk 7 23 0x1772d358598d79f76f77d399186a5dd6c1a73d33d73b05763425dac4676946af3d72737d615090e0918da6b1a5da96a5b677062d0cdd4d78ce41589a6a2a17bf9ec25b08c6cea376b1a580d9d8fd79eebeeb5d17)
(br 139
(pk 9 29 0x37bde7a2fd19a7e7db131d6cb7dde0dbb06d09c77d50e52462dfb9ac0d91d380b671a77aa10b06517edede4198b51b1591e106d0c0abb8bb88d6739ad75daf679f42f2878e166df2d6107f1db2d351b3591c5b1223aa3b657a6b02d0976bb86a6c8683a1cfa5b63e796a63a46efaa4f4c74484631866b06ad0c71f118c483a8e3366b0a9ef62f6f5588948c23f72ce87474db4c90aee08ead19efe77c5ddeb46085b2cd8fe7b34661b2d48c6937fbd7b3a8b7ee2cecfd316aee59f47368a4665f15856f3d46a396121cefb36193f9898f54866bb3b37e09ac432ee46f79e96837148682df08c7c863b08cad7225f523d6f8943ef7c241acc665a23f09351c5355a698d399adf45db0a5be5a4d0e4a6b23a6d46ef1a20edf5efc8c751db75531368431b1b4b46bd68b7)
(pk 9 31 0xd0766ee977929a1f699d64629b04862ebef526c474596434551c76e6388e04e61a8bb55ec8b1233d4651cd4a3afb2c3d08c2ca22332454308e2694a0b6cacc1bea32d31bd676475a45c39a174b382f237974db2c2f8f9a8aef5b05c02176e351a66f78dabd82c523e11d15ca7ecb58fd2ee1076e5b11b19d84c7a28a32b94db4c3e9f905e5476cb6c6d11f59e7e97722defdc0d6e41d06a811d9b4c6a6c23b3bad84c739bd43919074ba83acf0f9720846353696b128c3eef41af97702cb61f5db6d7b7d79f7226aa18c439af4eb8a37c72d7aae4be43f39ad3337e977084ac06384ebaadb41192d7a90d8513eeb902e894437f4535b2254ea7ac25afa5b508ca08dab37ab6c6907ce6b4cbbf9e0d9eb552306d0aceef65accbef2649fb93addb615aed46bd2fb6d55bdde58f0c1f08c6ace6eb4a3f5cd47a15e9977df177dc1405a7)))))
(br 116
(pk 9 28 0x82ed5b0c78973f856837754eb55bf16dae02ada8c76affc5b8dd2d9d86e82cb0c1fae549bafeccaf7028692df6a4dbe6e22fb7bccaf18702fe2ed877a75e383fe8fc6436b5d72ca5be282a396a875b5e774d8a3733036af9e4565f10ec27636b3b7796d7e3fa1eef07ff65aad75c96bbdf1ea98f7a1a70ead8a1ccbbea25aa4c673e167ce0575898ed2e38b6e9b69aed428a057ddd06bad9416a15ea2814264d21c3301fcf0adf664d499160143ad7878ff06ef21f749f1b1f7158eb12d4fdeb7e51f12e41ff9cf3bc41487aff7c878138a87d663f2ddd2c7ce789d716ec43fac87eef12da7fc1c2b21dde980186c75d098cfec0f58e0ec381b865958a1cb5deb9698cc149f5defb731c8743f096deeba8643fc5a6bded117d4cbe7822e71c87ae9980f422084e428763ad74e9c5bb4f16c9eb052c41dd5d1bbcf5ca78ad218280adc6fd644beca1a3f3ca20ee2ad8d1fc12c3bb5aeb93c4157f98fa643ef2261cc74674121d08d9bb1a2fdfc56fb5c96d0542ef63a1e7e79f296d5af)
(pk 9 41 0xed860b0eafe3b0dc376a90ad744a8c1fb4cb56d991fed725ab0b2fcffd6597ba1e335d0766e59435513059617a46d1df590cb9c2d3077e4b182f7ed27f543ecac24cfef7eddb43ebcbf5bf393d5b48fcaf3b62f785fed03805afc310876affaca52cb6d21059c5a1cb60afaf09f7ee87aaf9dacf3ae4f3d5ca01d0d571c3692888456dcff5e0b05cd897ebe1efc96250d1979e5b5d79098498da26fa87ae16d8ecddbe86325951d55690f03b16d26b6ca6bec5755465a87906fde42633dbe719b1c07a1142433646d7943ff09bcbdc8aa5142fbe675f0a5f374f75b06f097fafdb8feaa1321d7b8b22bc99905695e1d93f268b59b2bc6209b5e19fd7ceca87b1ddfe2064ee476bf2d1a50e9b2ac10b2b486febaeb0da1d3794d91be70abb3e7b111f80e2f884bfa39e3e5458e5c6fdccf8228a9f7921de729bf8e33cb021e9c19555e893fa846eb64b612697faabb95fbec345fc424c0d2af35eed12795b7b8365a874bbc2436e7cd07ea792e3fbed3795623b0fbf15a419e8e0fc6fd6db43f9ca3ef8abe2cb1447e9f01c2105))))))
(br 98
(br 146
(br 95
(br 115
(pk 9 28 0x5d9eacb916ece2c6f509aa2a8cf83fa7dd30bb9a8c8973e58cc05fd533cbf86ad5d427ebcb99c6611c6aa4c210b8742eae9fa2b7d36a3ca44fb956bc31d83a710611cb1a14ec2d957455bd5b7fd28a113743cea1083ab6a988d4b519e1277d4aa01c2c46309733b0184732ee8cc23a4c52755e5f4363c527fa5879e7d4c741d29d888d5163994988bedbec239b2858a1241d725c9663ad32b06d79569cdb87a2bd4356caa6b4356f486ac346127165952610183549ad292d85755ea76519ad4587565a888b7e42f063e65be905abcc743605d50d0cc45763c47b299becc742ea75b0f0851606084a6836f9cea37d9baa97c34227959fb7470309fa535385aabecbe1a83372ae5a298e8d4eaa395c2108c38dc5b10bd4fa0c1d54dc8b5a58339ca4c85831a8421b1e519988f3b)
(br 94
(pk 5 21 0x752b9272ba737a9567c36cd0f8ca9df5f322bfbb401f2fc82c66af51cb5)
(br 99
(pk 5 17 0x3eca6b538d5a1efb0dc0d6987b496829f11b34530daf79084ddeacb)
(pk 9 35 0x2890f7dabdcc22a1215abdf30d6dbb54e6eaa1f7a549be82032dad2b7df67bc48ace72595d5e199f07fe9b86dd459b715690db6c745d359729a186ae5f3454da09baa9ab5db3b4184235067ea1aed846d5a6fbfa73a2c6b1a750b516ae3ab1174e21e2eb50c235441aa73aeb4d4e5b3987caeb6a6a3ff68af142ca2fe60baeb2a2d76d339ca6161087351bddb65500e186a8ae54e0ce6b2da287df38310fe86969cdeed305d7801985da8b6988b1a82a39a05a183073260385c203184bd595e0cc7419d6d434ea1b457d0846ba3f0e622fe9723abb578a76b46ad7671754ae2d5c1c30c999cf720eaaec2c7d1ab34e984275a122ac1a88d5869d42116a6b9d87ffacd512b921aa8a1cf06160584261233cb67d550d5ca096aa128a34eda9f99c2e3562dfd35fa459fb611410bbeb986abce718ec184276c52eb58939cee8f1e0cbed720ea8d9acadb5abb374faa8439621e1f0d45849c9542c5e0c6a7d63a038ac35e91092e86aabe9ce41737a421603526d3a76084a2e1e5ac32efcd3e8a467d3efb8bb3514dfc837bfd3adb2d4230cdb5bea1f796b4af99efe43e798f31d03b141ff4a1e2b9a975fe0cf3475f))))
(br 77
(pk 9 35 0x8615cfbb54e6ebb5527cba930f9da8d6d8b688d6fa1116880c23a239d7aecb374c74f566ac9f0b2ed971c5d5a6a9b34d3f1421086175f06ceca765ba6329f8c24e70f38b39dda834db1c87bfb096a2991ae4b61f2188a9c87d54567639c2cea6b7a63c7dc3e48b963d5ad40c46f3ea332e243c5583a73a8485619f769d242e7032746b80f06a33f843e3dfaa35bd30b785633735d8430347a9d31d1a855c3faf207ccf2caed97d590383659d5467d7f2e03b735d87d969d434196d46ca5f086abad33f888f21071bcb82f3189730fa77e873cfaea5c969a42d977f0d708352e00d860d3f072ddf6da546dfdb2e5e50686db0fa8d77ea1b66c37b0a6d763564741bd49db92d92cea340cf73d78da2c8d7d98e8ac8cc21ceb62343d74b53f9b81d7a56842332f3e02d365679f0f51cb50d499ce267b890f7f7d2d7610ad6cfebb0726ac2131d434d86b23971ce235414058165c1d579a70d36531d469f445069f1d6a9dac3c158e6b87)
(br 170
(pk 5 17 0xb4c5f59dbc82b2c237d3314ab52ec0d9a02ab9ac9fc7206fe175f3e6b40587)
(br 59
(pk 9 34 0x19c84353614def030d0501fa7d5414565d9d85c61f75bc9f7bbe8473e828d4bb985cacbadc0fea81742434695a147051ab340b9f2ebb794145375785a5c6915c7aa80632c379c71425cd7c43cb9bb7c56ca35457cc6976a9f4d91ebecb6ced85be2b0555db03f6b043f3504e78f76a356f868575619ba7de9199d8f06329702bf887c30cd9d82b22a126b7510c6b76ba5f1705bb535b1cdcb88acddf6bcb74c9f5500b15d4abf5be6bcb07d874ec21014ceed8e878ed4e78ae1869bc19f45deea26b03f878d53ef9a934519e680a335b230691e052fa1bed7fa7ef3d45712594aa7f29f570b90305c78d514db756691fa6348ccb4d67f2b88a8ebb258cce35cae350161e232c8474fdf6a22be541bb53085fd45414d97c83ee7f2d7517dcd15fb55e0ae1e8af9bb52fd517c0b9617444b20b41668cc23a1ecb2e236b16a2a18167c9b15e1b70145c4632fa5c50f8347a378d89)
(pk 8 27 0x33b0511ecec14335e63a02d559164d40b8733bc239cd3af17f485c87f46af4dd451f343d0d5e82edf567d8f7a4ccaf11cf70d71cff208f3b578cc5c10dd43d8423a1df67ced5acf2225f1f4beb5daa73757bc8f72e29dc0c40653b35664c210e6203518d5fcdf607f6db9b64241463a5f0859da1ea8865a5c68df654f8421aaf374543e06ced446ac2397deacc760cfad6014369da0cd6224f80bef37470d8f15bb50d42c5c3e2cdd273ccf4fb3b2d8daf4b6cd68a5f01b76061091e9f2f8476fc3d069ba38b4442e9f0897dd5e50f9a0ccb2ed58536aa0a9f2afa423a297cd64e7bab372c08e7ebcab1ecb5d2e974397de71cfe57)))))
(br 134
(pk 9 28 0x136bbaa354fc3e82f2b386b6d4e9f29cbcebdab176e0b3aed620c154e2edf6dbfa18dd5c02bdd6753a7d54391745014cd8edd0f059ad468e736515ee8734107aaac16b92e17350e7a0651f29f62a19941429dcc5b9f7bae3031086cdb0383bfb194bbec2141aa1a03417ea9dd7556e0dbdfcf0b88fc22b9510f869ba0b6f4d68e65a2b0f805f720c0e2dad7f2796e02d1d765c2fa61a41847fb608975d86d82ada08ec64c722ec425617b8b1c5afe43b561fc17cfaa398dc3642206b6ebbbc5a3e7f0d08ebfd065c5b39a0e0e7dc10ab8662f942b6d81c00e1837cf2ecae892d17a1bbd03375c5b7a63dfec49fd8f1dea4ce2fe8ca282c158d4ba8cdc16328ab58e109f4fab514bc65fb0f1feec2b7b87633d3682c741aecfe32f374fb4433cb4166f4e17a591e2f3719ea29b1705aeb1c672c046625f3e364ac5eef17698862b90803376122978bfd3e99e1743d36a3a393fb48c81dbeb8b2c5bec212df705056735a6ec735bc8cc5a0bd71baff0fb6575364b028d53)
(br 154
(pk 9 26 0x7d2f66889fc660b0296a8ecb34e6c645d97dbd4d128788569888f2a68a0a5717f79a6212ff2e47a6c5e8210a296b2c8f2e5763e5168235f54af2ff6e3b0b4ba8c169d3aa0d0dbecd5db1d0f4db2cc710876aa579f214f25c1dd555637855ba8674c8bf4b40e3702a8876cb1723103bb29be9ac05c289022f3d0f879a21b1caecbbfda7067d28db95c3edf0e7c8f3063b14d4d03baa57850dcb5eab0e6ec64af9d2d2b96bd50ed121f82132c8c3b38863a435ea66f2ff0d5785dd3b610d1bd67a1c3f7f95d967f358bd3bf554b72805bb44b7c6f551796a073e1bd76234e9705d3ecde3aa3b4ddeb092671abc94d22d0e530bc1c10de11c1fddc40294edf48d0f191bcfa8f90ade30e563805e4b9866d4cae825a9d13eef0288cba8e0de5fea3d76c202d792d9ab64fc4b98469b0f97cea8f45ebb27ec26a2e2748f2a893f8e1af3c9bcd15d9a2fa1fbc22df8237d0dbf9f5)
(br 115
(pk 8 30 0x177548a5987b725bae1d95ae2f4a0fc977a63751b238cd9da1fbcca3e16fca423528dba9ce75e07416039318317843f57fdd96ad95bc6f0fa9ceaeb884842734f8bf6932c30cfb994b8bb31dfa9f199f69cdc1018d43e735c455a0ebc9fd90afec8c7783f6c971c2a717d7bdcca5dd75a6760ea190c5d3e5b077c8390b5187d7120fec83334712c391aa65796a8ef2652f1703ff70d5514db9967cf2fa1aaa6f14441a6e8385f6cd38908f7cf3ea57)
(br 117
(pk 6 24 0x375d83bf45c5e23639e57d04a320befcb691bc425b98594cf1e7bd2c23327db2ad02c7f5bd161e35dd22c3997e864bc2f6f3e1916fda20769d4cfa35b666fab7d125755)
(br 170
(pk 5 12 0x15fb5da5fcabd4e9d44845f514fab446db)
(br 116
(pk 8 26 0x8a73ca8f75d1477c339d7bc994d7dfd6541c3d751efb35a29e78fb1f343cf0761beddb73ed4568e62dfbeed911f7fbecdee22ee696f733228d78cf65a7533e8d2bea8bb9a015d9bbae1f2baaa75b2c726d961a7cb81ae7fea9df61a33005eebb6c86bbf35d75319177f5def763a9d6719af13f9a1af753f9e379d552f3cf2ac31d8ed5060eae8bd424af519c426c7a7321e5d036ca24ac83ef6f9f74c3554268ec2f9d33fd6f5b00b9f2ef493f5e4fd3b08e7676fa24aeab0473ed)
(pk 9 31 0x2338e632084ac969cc1d6395bde3dda90f5bfb52617e13987c203639b95a8e5b1eed6bc52669111863c3e0ba70d03baf372d35bb5352bce6211fcc20bfb14074bd4e17a0c39f218f751a087e3d07084355e619f5f0323542869787e47dc576cec16ed7220ae1e79857b97c354e6b83334dc5a2daf677f4c2d61ac74fa9de6e8b66b16c373422e7dfd460b4341bc970ef5a824b375d8de5faf64ec651ea7cf34ef491ee163868bd1147c9ccb5c3e5c97da039ad9fa42a3f71aae2b79715abc96d34517a3d00829bdee6b796d8e21e390fd1eae22d94af3d36012b1346afb17e6a0c348776a7334b62c9c596c3ea751d77bd14366bfaf3950e27e1f084561b5d3b476fa5c35b34dcba6cbebbf219b75125d3f0fa6d85be26d1c0b18f9abe33452d27e5e7b8f8dfb42f454c41c6b2f0fb7d1283af3ed385fed5da934517b1c6ab56afaa172f955370de78ac5ea7798531c2f9a3b4b81d4584ae8a1782fa342e3eaed14662f53171a842db35e6866bd3f53913543507a7d7))))))))
(br 210
(pk 6 23 0x2aa3cb62e55f17958f5cf1f5229cedf6e555dc8a02884dcde86eb6d9b40778b0675ab7db22535cf)
(br 134
(pk 5 10 0x17757028b6a9ba190feb692986b4feaaaf6352b87a21934e2df)
(br 118
(br 66
(pk 7 37 0xaa5f411957c30d7d50ec9ba7bba848e2430f466702bd598eb3b58b1c22327be6caee1b3355e58f6be81512f1871d5476b21c1843f58dea77d6394f6689ce4185dfcb9caeb102be8cdb60190d683653769bac401845e25cdb7894d4d6988c21)
(br 116
(pk 3 4 0xe757806d90e7aff5)
(br 92
(pk 6 15 0x1da7b19ed6fabd47c517d4dfd90ea7bdb2ff109ccedeb7a8586bacdd96aafa052f8e263db60cf102d1caf37738edb6b4d55f475a39cc22eb17cd)
(pk 9 40 0x8f7d5b8ab50af4369b08eaafa76d7b34b2ba0b865369a060564c1bada3529a4591d112c86db2c997b2d9d9ac0699abe6dc3ec8d504dbaf3088802dce71b82c3659ac43ec8d75d028d4b6cb29af5358d95dd43b7646a050354dda352db6c6cd6535eaea57333dec4ed34a0c365eb9aa733074b25f57b2cdd55036d8d6221eae75176bdc6547762cbedb3270f6d6760b16ad9a37aab4c39ef56a3c3c321bb54d078e10ddb6ae1dda96c01be815424ea2128194db6734187a2dbea759768e7386caea1755e96acd25539e067ab996d4efa66874fdeb5315f0d9a6b65a9c16bad91102a0e2914e700bcd7541191719a155e9f87ce65dc366ec21141c33b6eb7d8e0f63cba39fc801afbb54eaf58b6dd67103f5ecd6cbe9cdd60514cccaacefb56219c0d7af1aae87c7b7fdb67a4bfab7cd9589775740ce65353aaa0c7102f889b1f6197814165f23aa70dedb1de273089f5eea6df2ee4d228b815689df2c71944a890c87203047047901af77073cb272cc1c5d60e4a8fda0309cada94937ab4e7ad2f9339adafabd0289ad940d06388d221))))
(br 202
(pk 5 19 0x119d91d724b412da9f092f96b1d3ef21aaaaad0a5dc030a6732383)
(br 158
(pk 7 31 0x39c37c45144fabece7af1ceaa5c9f572aa7f284ffaf8abfc82347365953fd6bb176cbdcd9af25846186cef6b364cc878e7abf96372ed434af34ae867e57a5795db24beb3a867427d978cf69e2cb63ad8fe896faab2bed230e8f2ff232d)
(br 160
(pk 0 0 0x0)
(br 178
(pk 7 28 0x1ed04977143cddff4d96b83adea3794f8de73739de41d36ca7535b2d75b4ed97ce7198e70b43ee78c937550a659a6baaf0aeef1b0cbec258b721f6f15ea91476796bb9ea3c188355b9e5739e38f237b4b16535a9843b0758b01ffd4f876b78d739d54bea39acb70641b9b2a6ca60a007ee488be1d67)
(br 66
(pk 7 26 0x334dc5cf55cb1cedcef573bccafabd7fede9921822e1b0bf92acd9eae7b9e758621970b0e9cb5b2bd4e73b2cb9f57c487ee1973e2ebdbdddabcafb5823962168563aff0854e25bee58c9ce879985cbf471cea3abd4c199f45de6182c3ec29b5c94c3343739be0bef34e9c7cf6ea83fb9e77c5050bf62537b956bfb402fabdd3691871b918e2112d)
(br 50
(pk 5 21 0xaa3ab02c37d6682d9d9683f59e46a76a27fd67933a8a7c3b57b9bcb7c6f5bcbe115cf)
(br 60
(pk 5 22 0x1dc56d1798ebca8962d75df7fa7479300d3ae6c71bc3b5bcbeb9e1143ceae7)
(br 40
(pk 6 26 0x1e30677abd1e36967f8b78a153ae6461a018a6eaaa5aba056397d62b38de39eded90e422db)
(br 146
(br 116
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 94
(pk 9 27 0x2d0687836ae41cefdf3ccfaf457a145510bb9c5fba98b06f3b3bc44baed4dd9dba45a85f35553f1ba7d6d608366e3d2d41b06f6d7b07e5f084deae66b98db3cc1abb7d5f39e287d3ea16aae323abbdd47cabfe85d55f5ce7abb5d41b327dca65533be2c35da8e284cc11570b9ee162f4fed83bd4a63773aec5db9cd78617aa2b8b5f50b1b3a7be0d85c6bc39b011e182c2035538b5e9ae5f7ce0c730d5551c63a36c197c662106bc31aa9d36aacec165f0bb6e8e7f7520c8386aa73c3c0b2bdceba5f51fbc3fd83bbe28283625a0cddee43aaaef55397d76a3e38348739a42d3abaa384065b52fa8ebaa13a72115b4c745ff1636aaa650e82bb4915163b582fda2b898bb6a0b518ca1b9cf8a236bc51cb9b8c86a7eb938b0f80367653ad599fd02c5ea9577c4331d02e8c1aa8cc6f87864afaa6b514f94e6c43ea82cd6d3227ea8bb45ced0fbea1e515d9416868aaf7d6f8062bd399dcff6c2e3303afad66eed6fa9fd6c41ce1b6d4cd33e5b63fd39e414b6a66668591473e9fd2dadd5881d6b106e75f0d7f5e614df3a94a5739d8f54084161132991b5fd46355d3a56233034db5caba74e69daf8962d602b727caf8e78d528e897cb)
(pk 1 0 0xc7)))))
(pk 8 26 0xcbeaab1769aaa2869f54a5ed65f1b976998e85f14af8674a9aaa7c1478b5e58cd57aa9b97c1193793231470fabc1ea7cd6f25fa12351a5144228e6b4ec392d14eb0f057b260f4abe205234fbcd1d7b69c845a602b35bddd0c22b56bf0637fbc5e9f8d50f3a84776a17d09e93a829d22efe50fa80a861b39ab8075b8695c661d421143789069f42a7e3543cdea89bcbcd651782d5f8e015f477773838f2abc8bc167f5d82141977c72ce951c397d6688d5e05479b42eb420c8f359d9d2f2054fb1cbe91)))))))))))))))))
(br 96
(br 180
(br 134
(br 165
(br 146
(br 190
(pk 8 20 0x599f4af7a4b09bcb64fe7d4318d68bde4667ba5fbdc273f3dc5b7a9e43820c959c0c5ecc1d75ff7935ffbb221b53b5afb94ebb1cfaff96658ad6b8cd92ef51d49919ce4d44b4ba5e3559cf89fbd65b10eeca2b7a5130e6315b26c4a03638cc8744ab9d5061315ee94743ac4bd6600e895c5a026ee3307af4a8598394b1cb337bfe8358f5ccacff05b4426bd9ad046a59894f2d95)
(pk 9 30 0x32de4a4525615f883d178afd70ad3d661fd622b572d07b94d90f951cff1f33079bc9057157d5d3fd84c183d6487b5d9d2d56b89df31598d057179ba195f5d5d583725cff4ebe946cd56c62d8afc999641bf86ba9d76ca0bdc6f0fa9a3ea255cdcbb82377b10996859a7c7ef6a8569f9c9acce1884ecddd75957690a25710932da6275e6cabdc15dd412d09bdc8257649b5f97879039ec03e51a43b2d8c3db28663ef2f1295d7935c4ea13598bcff93c1cba52862f0d65325693766a36b8f17311bc560e7f5ce7fbae7d29d28da188ade6ab09856b45ac615f932c26ccea1ecbee5ff28a7dff32bfeb4b1591a97bb12dbddf4ddd55b1d4e0beb9fc7ff23247ee8ff362d1a64ac5047b6caab153ffef94c9f2644baab87fba1b4275e19922675f2c1a86ca5e5507e08aa796ac2a0732d88499d4fe1898e1ceb96ae5e596cf39274a3e72b0920c07a57818bd45983f5dff2b3280447ea21dad8baac52ebb2c5ecb04cac655681a0cc6a3b2556835d17a09693a50375cf629dabac5e23b83d658bcaafae5343b51d45663da0c68571ef241bff3ffd75998c5624cb917b2acdd4637fcab3d098cc570c0f41b2b0d98a1f69))
(br 169
(pk 6 21 0x589ee5b66d912c80c1b16b091bdc1dcff366c5eecb3fab906622d7fce22c5efb20716b190482f153728c6ebc3369a22840ebb099fc3eb178bde14c975)
(br 186
(pk 7 20 0x10e1543a115b2a8e13e1d96c42f5edb58e630bd75957a03ac72cba2629db9ad13f1576a9f4da1bdc3e0b2c98cfe5773b316d751bc0765c796649b3151dcaebdbb5644196af6d03de8b3c7f3e5ee55a15b132d8e4f0fc3966fe27d08ff747f65ba86f870a098feae7a63c8b088942fa3b1c635a3ae445715658704706d8ec411cc98de1ea9)
(br 218
(pk 8 34 0x3ae9b438935ae52553ebaf7208bd6f649f350eef0624b1632c5c987c493ba19ee1f20d8b2df728efffbdd2038f104a8ec9f152495962254f0ad31328bc9e8631d89d78f73fc4495393294925b2b4181bfe875b5ccd9009c9ada3501de5759424dff194d87d54a51bc6c1cd9ca7d747775d6392e0fff23f20a25b8735a4f50a1dd709a3cae52862f06e06cb0a55a4917ac627c42963225e2294f2dbbc39e11c5eb364ef256d41a1cf71261df9310dcc11cbd960398dd42affc29621ce2594c91f0d95507bd0e3d6596d0a7b0b61da6c53051ed391aa9daea1f656d428bde23dba43ba3d0d54ab3f27e9e13dcd0e2f410da0c6acb3aa18f69fa6dde0b3faee5374fa1577)
(br 171
(pk 2 2 0xb9528f)
(br 242
(pk 7 19 0x8212dfdf417948ce85124ac822d570588fcb65447b92bb423189994bd0c2953b5ab117a78412fd9b31717359beecad51dee64b9341ae83d6393ca50d063cb68ad069f58a85750f9615750bd66c9f1)
(pk 9 36 0x1d718fd741cc498a0ca94a179bcfe29ce6fa5660e9fae39227efa567237a916dd023d73f90a45b98bcdf662ddab0ae44362ddaeb89c994a638be85e46b0ddd0aa3cee18f92560c11db2a437852e496126f5b393f162b966550794da46f1261bdb216537b2b63b2b103d9e0e870aaccf2b272652a9d943d3dca5d70ad99fd62835084d0ecb21f1d8d0c5a2f3fa84a562112c243d4385594fec6861fe07541261cfcc1c2f9f18eeadb04379422d37e9cac4eee632943b23f0ddc833f5dd92d9ec2e2a15a901a7e3794abb39331e4a7dc1cda4ee9b7907f571519e48ef05ee2d730afaea3a1c4df7e3873571dc6c75c66132ca62a1412b622d2f65a150ffe75c39e852cca562e6bb15d62fabb5dca31c3179d28365927c47d73290998f42f116c7a0cae1da1b2b2ca506ecc732f42a786f659fd0dd4d92b8ab9287ca9f429d49ebb80e8455c3e82d1fac1d6ac36a2851dd662b8ee1fc71260c2dad5dc11330cfba1d3e19725453ef7d9b107d3de46375fc4f18607)))))))
(br 163
(br 135
(pk 7 22 0x29370556aed85eea72cac42f6f9250b08f6f771a9d37bea1bf538d416f4b392943e336394d87413a82bc90add4e2c661f377a4a4b31452aecb01de411d620b5f9645ebe37831b8aaaa6d04eac735af4070f9c5a0de92c95deebbb3)
(br 145
(pk 6 15 0xcb63acd1e0e92c575f4845e35f5cebaefdcba3fe58ea5e8375c52c6e923dcc64a0c312da622fc2af6038f7d7a38bb8ebb865df9fce6c95745a1)
(br 66
(pk 6 22 0x193b22faee1b11c6d3672ca3f4d918eabd08ee6340c4ace7246d2172c3eddcb19b05a9c2ef437e5b50eea19f1eb3383fba0d7b)
(br 117
(pk 5 18 0xea66bb4238b7c770d86b222b53b75d9ca3c5e17d9af683)
(pk 9 32 0x1c6bda717ac22f51b12796c96350594efea5042b7405e48ac7accdf2782dc62b63a8aeacd643b58a5e52af46a0b7a5756d429c58f61f47aa9adbe5902f1fae6ca8e8a38bf5647a42a379eeee3794a5b614ea2bded77887c313fd99d240d8cb251c52a7a296d84fe27fb9ba90542a1bd8de7aab278da73cb3a388b74fd0e7ada3da17ae23d1b1ede93f96cdd7e4f132290a734fbd89ebf1df7c1b3244dead0aeb993612797bbfb15a51d7b5f817067f479925e199dc26be2917e3dd4bb81aa79c5b64962604cbc48e41cddd9c95291dc3e2425e4b332d99305e914acae82f224af250a5dce2db25b457887d74557c0f950ab59642f19aeaee1913608664f5e97c6d5d6329eb9934e1789e661f2cb65771c2a634f5125b789162339dc4d07c66f56368bdbb99318e9d0ab693d4f51d685e4df8bf9694a398d36bb2a5dd6d2ecbd4ec4f13638cc6d2faedf96d1567219caf97847233a9c7b2de48cc7f82527161f31bc47775a10eac76ee5f135427f0ac4a9cd606f2514beb1134296336589f4af2215873e859e20bbd09b41377f1bcc98459147af60b1b5f5d56245b1cb6fc2fa958c19770bb86e87aeb357)))))
(br 135
(pk 6 28 0x23d45294272039c98d77ba9379eb4bbb09fdbb2c015f32d64ab3f511df9705361f3eaba857aa75d79)
(br 169
(br 121
(pk 8 25 0xf72b8057608afad7168bcaa08895ab287de0aeca1536c20ebcf358bcdc620c9501e894e0ffbe52a9ec17f7ba90fecf74f0b7ecfe2f64898eb8a8ee988afe24f459d7268f613cbd0cc9f175d55847fe59d0929c3d0abc5ee070da17fd8f66ce4a19931378c138321ba9845efe77e5226e4ef7d9ff2fe8ee86831bd0bde5cab83af3cd690a6d157a8f4fe2cb1cae90ae9ffdc261f26d1213075975584ab7655ca4fdf29c595ac755152f9925e2cd1c5ed3e1a62eba9)
(br 187
(pk 6 14 0x1d7484aedc09fffc5ee8312a10c51e95d453773c5abe2682f143ae7acd3ca7ca0de895bf50a7b95cdd0e5f0d4bf550a072093d42ea21f7f9)
(br 220
(pk 8 31 0xfa41e1d1598deb9364d5ead7b2ca6fe9f5fc5afb957773c98f19ef4663c97d3effdf6b68f62df13a53d432420751d067531a6de543de1f625c6df2f6767f5d98d0ef29b6e16bf46a570bfbf2c5b8e2d1352caad7ccb6b16d881b2bb2d7aa171c85e2cafa865b54f73a8bc7b79ef2fb8538d8e6c98df54742a19fcebe22f133ec01a62648982746bb2e7d8a0d0e85551f72562b9f421689ac962c62d03942ea58b5962aecb4f2245f04b12e7991fbbd836b4b142f897b6ee4c60c8b7d4f5744d21cbc45294d9653da17513d5b66178987164f7b9bbc3b195)
(pk 9 38 0x2293dbec7ebb1bd0ec9509c9a6deac1eac572ef2f37d7b3ec63b18ab31b5c2566779ea33935c95d31fa6cc53aec907aa576f566edf4da1d9d94651d09bedec42dfab9e9f8949e57aacb3851b2a13d6a585f4e612bdd65143d7651346a877d4d8554d52c5d7280c96bab36b1695cb38e753bc23943be4f1ed0ab33aaf6be113dfb2df3711fbcf27a1fdc2f2ff909897ad2bb7cddd465277cdaab2a150e8a5f58c3324c63254fb92df60e794ec7714abae5d76fac24efe34f5b484a710049a327bcda11fd1d0f55839ff606a5f79f92b5c629f13bfdc41e2a1dd7b68fbb6955adaa6895315cf038b5600d08caf6f177d56c67dc2950dfaf363ed6e512defe4aaebc312101ba4d694a83b1229590cf35cc9a1162fdd6af600b770add7ab676a74da1d94d7f42d29dbaf1724e93ee4547639429e75d42be22d087a9b06daae1955a594743f717ec4b6be84fc95bf67d2fc38b72a14bc571757dc2546597d2a4f7b9b8fa5e6e36a3aecc6ebff2aa6c7def5a577f2cc2240ed95f43af6426378b093c0bffe635dfab5627f32cd85bdefaae77d08f1ef5ec2e58a12d778b4bc5aefb69d724645b74a12d5f16bf9f7471d6189ec679edfd913))))
(br 97
(pk 0 0 0x0)
(br 145
(pk 6 24 0x8b4e37b2546bb511925a1d912e785f66a32da8b7cd69fa17ae0130fbbd277bf98c86b2520b6395d42821f)
(br 133
(pk 5 22 0xb4cd57ba3c0759b0a7a6d3d2ee863682c96573a9f6f6412f3fa9ddecb)
(br 153
(pk 6 32 0x4aef76a010bd6b719ef3d46bb2596c020be3419fcae17bfe83a8906bbf729fa4da28991ee671dca153f169fd84a6a98d62291f1c7560a85b2bd)
(br 125
(pk 7 31 0xbb86a5e2a04eecb548f9bb92cb654c7eea15ced8e528da33176a200d7e592587ca4b4ac53fe588faf9a030f8cb094a336396c96aa59eb36b8540e9e17ac67ff62ee2a1f8219df00b2a5dc5237f6b6a28da6b198bb997d3a9dc2597ca53d56185e1b0fc39072c5f556cbc55cfeb975dde9b)
(br 161
(pk 8 31 0x54dc5e757dafc2c952932ce4a294eecca762bee05b242396a5963a9daf8a5d20390c5eb9fd72fcb9e5515669e8572586e2b451c5b73e197d9117f25062614f5df776718bc03994e93aa4e8eb4d6f496d9d89af72a35d7b04ed7430b5ba8dd73528e891a999f7768738df7140d5c9aabee3cea6b05e1418647fe81b17957b9d2bf43173cabdc6bb1cb286831a96aaacede3474380e2688f52f717beded462d57d66bb3ef5cd77a7b9eebe1b3aea3953a9ad0e8ac2c647baebb88a550dd7822d4559b250ec72e7af965d7573246676f98d6ba8d4ed0ef13772d5da8ccbf57457b93f6e6389977610a978be0775cebcf417622dcb)
(pk 9 37 0x2087482b592df7baed0eb9589775cf659ac5e0bd6e1e37093fa29077bd98aae4a407faced3f07dfdb36f95571e30be1837857b5a74ae4a53f63808a47cbe3ead5779e21c7cd85437afba8ef2964ab96c10c3f6ef06dc9af6b53f79e1f150b4376b8aaf63bae58e9f87c053682f129a3906ec0117aecea8a29ddcf45865f1315c5f91112be2d8f098022a362516dc8a47c6b8af0536c73fac81f2b94a86a57ee33fa2d8877dcf7d1ad50adfd3147c198e1b3bfc4fe82b3631d4bee3074c62f2c4ac390c5b1e2f2ba1d7716304effb20aee25644c617fbee536a4cef2f43e5b7173cb30025a4d2a252cf8d7b2e7c365fd38cf60ad50dc19de07157bd8c873f22b58015f35ac4e96453d0db08d50d5ce3455ddb8b6b9eb35ecc63e2ab75273041da507517bd66634339329596c2df7d0a23cae37be8025ec23215df296e5dce6850ffbb67aea2bd)))))))))))
(br 163
(br 74
(pk 5 17 0x365585e979e8351c7715b8cb6133fa193d1e82af)
(br 86
(pk 5 22 0x17ebdaef5e8315058bbe94814268f2d68fc4af1326cd31acde44d)
(br 94
(pk 7 23 0x10c2f7b8ba15a62bea4ff39904e31b64bcf2fbd2835e862b6217afd5f42438a322ebb90fc95f0606caafce6a74fac4dd5c0b17617d7a4b25f588f64ff5141399775f95f2cf537723382de5f4d386126988f658971a4b6b1a9fc4577f2bd3c9f05)
(pk 9 38 0x82a11b3d75a1318e2b25757ab92d9b88b2b16c78bc162cca2e32b1c9c2af6f73354443da74c2a1db1c2fead453a69c32b0b6cd0fdcbb05a0decf108815ad4e6397ec9ee16a5e34873ce920ea77bb275e4eacda631c33720e570fbc6cf0a49a1eca0d88b4550462428bd0c5ce4de78d4f1f75a2a8267a8506598933641fcd524c2f460e435247a0a028ab36eca2cda31bb4cd75e0bd9bb278aba3d3646c6964506460e05e7f885f115d493b10b9b3a6a7358aac4a69bb1a2c6320a2d7721b3628beb137660e574359acf6d28a269777887bd7208f1d30af0a6cf1524dc62763d479716f9fe0da1dda9cf3e8c5baf06acd0de7ae8d40a5e2928a2cc704cd22c561f31fc40a5759e1b6b3c50ec43342aee028bb7eb84c94726074c7d41785ef72b93b125dca4984c948b5ab3af0c866697ae8cca4fe13318d8a49a75b80e75f2298faa2f9285e5cc34ca71b34c14c6d47ed1f8d2298a32792b31797b87b215fa8f66e5b7c80ad65dfaec89161d2635d37741f5c396494aa758a3d1ecdd3af51893f7c36a45dfa7c77))))
(br 146
(br 118
(br 94
(pk 7 26 0x15069a641233fd51d3288d1be625a56ec93a515f6958b556100e9e1cb51fd83857573a1c8ddf13dbee66fb690ec547bf534ca2df339b091ec1cf98b34e54a8eb1622fd4e6262fa529ee9ed3cff02c5a9ae0fb2a3bc5a1845855514a47b69cd838930a40f558a6be93beaf2f763a8fa3f1160e781d8555a84a7567bd730732264d8ac2512b62d14690ae5c349e07431cdead34585e8e5231)
(br 184
(pk 9 26 0x90a190c431a8b81a9d14134bcfa86b8a9a8a835bce605b30670ef6206341eab88f46b580f5ef1ea849cc1b21b09037dd3c0f4c826e68f64f2943e9095db8f589513701b0f449b64dd0d4d28ba52b93c27632da56faac59f9ae7fb65150ea9547d6e4fd3cbca52e993261f277d4d6562abaa0882ffa1e8ac3fea736ccd8a2fa1eea84ec24fbc653a619b556d959e4f1340e15acc362cabb3450c7a5a5234afef2743e0a1653db22681c05458366c4f2d95d9adc199b8643d2f95c68157b86bd44b99c96da483abd143186435a716cb58834ccb60d039361b660d570b46a786b7223dbd1f1423e860bf4399078f44d95dc45d58cd2bbb58977b29fbb41fa752e9847e74ad95d639daa8ec908ac1cbc51c680e3113e0ccd1b46c4f64c09cf7a840a5ee1883cfdeac3e45c85365bcba64acaa1aae06b72bbc93dad3bff)
(pk 9 37 0x557120adca6d6b883949336ed2b5c7b0f7719eec580eb894d6a3f2c2473c6a8d3bff398379fe6f80e748d33102e08e8bde99c0e269cdb4b51fb47e2f7bd134e4c74383339aac6d3a4070adc8d25655698b7c5cc86f672f71953beb4e684ec83d660ec2219f414549da21f2e1732f717a9dbf030afd400436ae17c300f3a0bf6688d610f8ac1ed9e57a0bdc2b2ab882f7269fae4b6a28233519685c1441572a34b2515da19af7bec90f08561e87c131d903ae26ee2f2b9b56d20f43ed1f8d21fa8a4c9ef83680e86341e9bb82caf678c995e9f4c822ba0858baac685e06b3c5ef7d90fd505e6234e46d2ea127269fa0a9c24c65ee1af1706584ffd9231218345f4d4ef57fdb93d16b82c0d3f1a872825f337cbb49eb727feaf753aa86b7c2b6483d4f5546b67a8f664f13d66a76c8363e5ec1574ef830e45aaeb107ea8e931d0a99a8a932c53ca2571b016cc0535016ebc8a5515cbdd54e9089785eb97fd05079a5c30dd074bb175ae0aa2ef79faed7a93d055e17d5860f805faa7d3b3cdc988b462206748474c35ef862a6b0cc14393795da7eb9151b2f15fd4366cf4c5ea64e06397fcd1f9bc869eb31a8b)))
(br 94
(br 113
(br 222
(pk 7 28 0xbd1785e0a1def69019c58e2657f6d21a5df641d422cd131abd14cb460c954f4334c5db97b2853f7c5abd969814fec2af4f9cd4857d436957d94da194a41d4515be737db0a8d67bd55f7eed15e9c4f49b39b4e257ab5cc641d463255f657a7a1a88bfd95794aa203a7a9d5ec7b4d90751bef287b6cbd46fd)
(pk 9 28 0x65bf2be5f568309344a1970c44a5fecabdf67d6e323d5d52fa8b84abcbdbed5cd69e073cb8d02e7b165cf663a0b45bec65b4b09b8621269ea62e1e650e4a6ab17e3e1a055785ea8e95fdc97f8483a297b257d81c5f3b5940ada5155c87d5578dc35ac44d5172f08781cbcfc849f8defc36cf2fe6c17b5751a930d86f09358bc52b074843101d42bb3ffab295068a4675567b02e24b517e1836bd44a20541cfe985c9e54379f60557cc5b183e17e9af451fade32734db64eeea12f4a58e3d87c6f4daaaab358bd0f3c516ca2bd38d2ae11bc3514f94bbe0f80a5cbe9fbb5361aaf318afa851faf422cf65340a734f295eaf2631daada61edb252bd5a723b9ad3d55687a0ab89f2115f1d0639b18562984372874c52bcd837f56349e1f294e7be0d2d6193aaa292fa845a82abd0d3caaa50043e52aaba52d7c219cadf369f56cdf8e631ef40a632789feaccb52df8c66f0c6f066cafc635fc4a2c345fec93d6f63b39a766c8c457f52f71))
(br 86
(pk 6 16 0x53b29157da78a6e2d96f86aebc8367d85bdd5e1acd13f241bbebd9785edc2f44d501d06c7)
(br 117
(pk 9 25 0xb93f14e51b13e0a6cb60d8969f84158f4c89e3106e88d31bfb09e584b98d9d4b2cd2f971bf388bf154f5cd9e0b80a9f1eb707da7c7ae917154dd502b731eef9f7d4256f87bd3929a34ca5fb4dd57b151c40e329a77e6503a8973f47f632ab7d2a5c0aa751a2bec4535ab8cd3f3a964fec7318145eca34b786ae97c0a90a2b345467a8d67bed2c2e649baa25a7fbfb20946c536ffe8b84993d4aaabab03656743574d395faf85e278bbd43555cc4e269c8c42e06b2fd06caa7a3217cd989f69cfb42abb21d2360dded8c4f66955d5652ba7d069ebf9153d5eae8d5425f08e576b02c54dd853e4b1a97d42df4fcfea75526234ae9ed9e2f674a91981c2e748282f7b5eb99c0a330bce786d6412629cf6aac3bbf59e11418e26375890cc1a9eca2e3b8dfbf69ac86d8e296b2f4bcbf69d9e5fd1bb)
(pk 9 29 0x3a5747d69dab76af7649c30e93da7c5515b87bf506372c93edf83e2af7da474a8539ebfa1250bd44597cb8aafdf4cc867bdfa84a913d5d6d3b2c97a86d7f8e0daa435c971f252c70dbd4d66eebfdf05a9c3b9a645f33afc3e826efaaa0efdcbf98b0713bc3c4fcbe3f3c988887b1f8943eba63aaa6efb7a9dcaaf24aac46241b8321ed99e9d5fc5f455f94931bda78a4c22e878d4d6757a452e953cb506d563a67abd5d02cb57a96cddf6b5c54d6df5e85774af5316f96a9ec266189bf0622c722f6ae5f51b7c9608a0e878c2452e2c53eeaf4faac315dfc0b5e97b52df15c62bb2f9fee40bca3f8ac515d420b2cbd23a5d4a75a8eaf4973ff9051fc2fe18153d571c4babc54be4f1961731ace95eaea2a1e0b0a854b9311bf454a5e7a3d3a8f6f25b5cb344a9f8ca0bec647346b4d84bf8aafa2c727dfc1a1bdf3d5d51fc0b552d8d867eac0abb4f037353e5f43d14713ac3a12f))))
(br 86
(br 113
(pk 7 25 0x1f06f7abc37bfe18a0d36ef2f7bea4a56137e7c5c5f867764af50f2d2f8a847648d179ff3b82d7ea331d7d98ddaa70acc53e13d937c14aa2a9793c56243e8343d7a86c902fd13c3b8da236477a286e6279cc774c5b21a818d33a3ec1353d7141893ec054e4d948d05803920d9dffb64a5516125)
(pk 9 28 0xbadd3f779dd3a18b24eb12731ba78ddb2b664a7e5b0e7425b432e8f5de64c4d286bd9a9da25cbeeec4f250bc12e5f7dc52a95cc4d5e825f4fd7af73743294f3e8a974fb641d5cbbcc84f3989d399afa9b6c8624ed08b94af6a889cd5127bb51a7d2789f5e8784b944bbc54a5b2735ecb6f7374fefaccc99dd4af6af0fc48a77d66435f3a5511315ecbc4a9e27de9313268b05e64d7b3bdd2ea9c82532e61714f1b5d0d878b92998877736721cbbd0fc212b7cd25839b86b0a8e48e65c27868762687cbe2a773267301d54c687a6711627a62771cf0aea9d6653b2eaac738787243ea94e4ffe48fbffb25b85e3bef8c40da1af60dc3d3d6f9be36916a1203a88498d2c99bf9234467152c8da9eaf6c953b73578957fb217a887c350331b655e399dc074c50c1a9e27afcead418676368bd0fed3d7ba753d742f4c53d176cae96a1761ffc8b676b2a1778d0aa755e4b13d76196d72ef5f89546e61ef6ba622e9d432594a7a42f2b94daa86e102f4f00a7bff4ebd235c1d21973fe8b6177b7096cc6eb3d4ed0f4d84ecc6f252188727343df05))
(br 222
(pk 6 36 0x2b645e40d6669644ae5c39e3886d421358801ce4577d5e3fdd169dd16e0ebf6d231fd8f7734f2cd339bbd487ba50ef60ef1134071ec6d5ff2959e9d)
(br 70
(pk 9 29 0x2245aa7aa21fde53a9f5e84c523b9739bd49fff38b22c750914a9d3ebd6393df45f0f4ab572e9b421e8b57296523393c6c2564c27a3465ea2e64d5ef1294fbe82d4e45fffbc0103aecfa63f2e4f55371bd7bd49f2fcea6c5514266ff895e03de877da43b97c9e13788772e8785d9764da677fe40c2ac39e11d9140ceea7522904cabbd3ed34d92877277fed93fa2b0bbc26a75789487a2dcec42e047ffa9c2fdd2e1565f3d8041653faa84a069cf77ab93d4576ea15059d5e5de27afb35ee2e12ce89e7569bddfc2a87a2c9d176eba9e88b865d45137ab7cff8feb145b221a9b49bef7a9ffda4b16e12dd963153d095d269a674e8558baab7504ecffbe0a14fff1c6c867589d41b36aea19628b06e28a562cb12ac25fcd322c73279176acff712180b95f4d92e5abcb457ad565a53d095a72fb398da13377a93e62c432f8672d29ece8ea4f748b1fb44aa054ebc9bd49fbe6d58c1eeea9f78a062a5d15f5cc2d9fcba9d98e93bee1f63f6fb986bb494d30934cb08f932e7aa7370d7dbd4151593de21fa64a1b6380ebbb3)
(br 90
(pk 8 35 0x950f324524c0a33c6462a28637bc96a0ddd2e117d8fa0aca2fa6bf459d4058aa12fabdcc19727646f1af55539ef839bee1e7f6a3f64422af55698b458e9d94ceda4c8d0908b778c41eb1da8fde4d7ea11297d14da9be86a2af2fa28988b08b733f8338b4ff75c1d92df455797d55a62ca72da61fc743ed880ebd96aa4c6a3a51b4b4aed7b58828da8457a8b5084c9e1169e4a02d79d2bab568a69097c5963a84f2f96a4bb679ff9d)
(pk 9 35 0x2cc622a955af40094a36d8a292962265ee4ed94017d294629f793692e2b9b9429e31d52771b51782d142645a86c4b19f08975971de63d7a831dfffe48aa5d8046d25c92d35bdc316169bd45de5a72135f3a40a46ac249f18a842592a7bdc5dbef5ffa06d313efc43c635d59bfe547242634c4b2c0b915c427f2426bb44a8a193cbde2ca8a5f65814a5a6a12da5f6268d2bf0f464cac98b291c53381b4591e854946f5bc01876ce4aecb07a4ce2b02807671199cbf24961f657895c0a868b30fba7844fdd3291a54e31327bc18ac40931d29dd679209fb82fc964d0ca215a1ea2311c56912693bc15e28b29117c741c4ee99d965cc9df730af788bc220dddbf40da792cb5d8a86b4e40a2b07a156fd31792f567218ef9d33a17b2ac5ff3dd42b1551a32f17dabd7fb257912d9142771b1c5660ce81ac1c693a5de5eca2b044149df10bd4a1b2dd4c9142575d5ebce4bc4a17f588d2cea87c9e8605b3c3e92b7de4a503135f65ec0c7fe5584dff508bc87ba132cdbdc5cef91778d265d94365814ea07)))))))
(br 94
(pk 8 29 0x2b8a3f4dc2b5e82ed22af4bdfb6245cb22b18d45788f8e2c4aab8557fd4fadff2769a45703879074b83d0d0afee11f1f501ccd5f45334bc5782af51e19f69c87549e732195cebfa82c5e7f7d95f6257cf8af9fbf15ee93f965dca57b2a78bb659f2a7a8dfd8d775674a3480e7519b1db2ebaeafcfe55875e05626bd46e51e85ec79f176595c65e68461af5e82cb258c5413a4b1aa06fae5f41c727b4c5f3276bf9eb06f4ad58bb2b2cebdd79635dc552fdf6d3af4f1bd723a990f92cd31c95cd39f05ff654bfdf176ca9df434bd8a84e46a2efaa74c4c6d32ba2fabc828713b46cd386c735a2ad8b0c5446951d4241e818ae2b3cdd3102d84b18540e4f39a9)
(br 84
(pk 0 0 0x0)
(br 190
(pk 7 32 0x14228d796d464b4f17bbd3669e547a153a1cafc4cfb20c96cadca2f47a8a0cea132bfb9741790f79d65bc9a1ef2ebade1db8c31631725a0bed1e850e4af85957e5c1e8bd1ed35d419d51454362b09a8d05e54286a2df61326cd1d7759bc43e9f326a77d)
(br 170
(br 135
(pk 0 0 0x0)
(br 74
(pk 2 1 0x2605)
(br 182
(pk 3 6 0x19aef791ec0a6e2b)
(br 82
(pk 7 23 0xcd17bbc7ba2e6cb2335158bdcb98f422dfa63b1ec83d2c566ef78b1c3e6efb06379d06d785738caecaee288d8a2d9bd393be7ae52b68b4bf9122944ae07a5c5f893cd39e2ed35bbd444d1ed046946e8cc1d692ee57e33ebc95f5c8b6d1f4faa378d9977eb83d50ac54e05e36f236aef5cdf22bf7b8a84d6ad1637538691678fd01c5427067f2925)
(br 70
(pk 8 23 0x21acf355fdd7d661937d2c306829f78c63c7d93fe1569b1d93af6446e570287d720b71be9ed4e7ffc9b213b53d12daa2c887a31882c7c74dc13b71de334d4d77815d8b088b36363f89a62694d58a42f73bbb2211e7f9a67b06d5c9422f1819fc55e5274a0677d128e6b1b4caee94cd2fabd62bda9df40a57a12579932bc28eb9b5152baee34c55e4a4bec751ebaec4d61669b9d74796d8e7f2f89b3a1342ae9e26ef266ce9fd62ff8765cd937ed2b0dacc42f9b5038f7358b837b5e43147837de5b1b4162b950ad99b8df37ae2bc12f6a4478afe2ed1505f5eea9cfe8b)
(pk 9 30 0x10ccd6cfd0d46aed05e536591176aa12085bda35373d3eb358e83a6527621173d332c6f6796cf78630d47a087cbb4dde34ed2807b57c7a5b3e2bb5882863cd0cd63d92a432f159764a6ebd367e82afef89f414cd5d9ba77c8901bee68ae58554ed3b910b8557d49bc8142c0508bb51a86f7d988fcd63814bdc3153a5621e9de1b5e5ecd392bffe5ed96b16336a0f5910dac10cc29b86d7b6280a57f95dc45882ba2a6ef9a055182c6dd9613717bcd3582cab168d4251bda15b13cf377b8afd2f7dec7097c86228a2d63910dace88b1287a22d7757045b71c49431698b9d2b142b64b5ff3ec7d3f5d6ac7d0b4458e33762da7252388d4f4748173a7fcbd3d1b5b485f66d3919948549feb3ddab185f1d930bc11b3a76155dca323febc4dc542ff3cae1f8194edc6310c6b6287562a1e8bac6ed2bdc63dbcf1a6b2bf1c38978fbc652c71ede7bb4acb3cfa22dc5aae57aee4a2e95acd143ef3c35e25dc55ffc886f5e15fa635179e3327f93ff17695ce33714d8517155d79e188a6847b53d1bcfdb27df15a0bcd75260f542cecdcb2bdae8cc31152be45166cabc8a632a7d5737b11b9f4debcb5a657a7eb8d8be07))))))
(br 155
(pk 0 0 0x0)
(br 171
(pk 5 25 0x12b34392d599fc265743d151e2f028f66fe4bc55e529f177930c44d5fbecaf75)
(pk 9 36 0x5a570a80b8d714347aaa5b1eae1f6814ddc162b0508c70405f75c53601534942aea15fd92d1fa62e2d8b95c3613f4dee29a54b657c3c4ff2615b3df64a27baa3eaa14b9fd14be570584c31976536adf34d3c17d1ff7bc9954acab711b2c654aa2f0a31d9efb3af689e81c7217f29f5dc5e78d985990fb764ddc3ea122f07ae347bc40a57791a50a4f40ecb1b4693d930fb588bb18eba7d792d7426438f2b95e832a9f7917aee756f86a2cd303755de3525903af6faead099053c5b42150b86bdfb5622f4578abc9e2792f5de4ceb8e423d768d7b8bf66cf7dacde53e5275c932a7ae86c5ef3d769b514e95de5ee8aa35c92c555e589f60a2f2be98c6f29d172b4faee74a850e5be64c3722072c64d17282f75d792eafbf05df4caf549ef2cd3261a7b166353a1f410c5e4c9e26894eabf7dd1cf73274e04ada5453f554569a1a6cd982a15d75d773aa0d8d46e37da156632aee55e4ed1351cc987de2cd0d3bc0af12cfc94aa151aa84cb6f262b5fefabd3e647933ecb6bca5e2f282d3538bb1a8d471bd7e9d3a84bee1c8c696851ecaeb3326df3dc6b353e26e1))))))))))
(br 192
(br 134
(br 165
(br 154
(pk 8 27 0xcaaa855c9c986abad715c7d9673174b705e5365dd49ad71acfacc163cb2c1b38964a3f896a6a5196094b6258aaace52ad705a78965e01478b11b768912d94e6a3af51ebb4498d6712fd068982dd9d7e2dfd5a2b258a5254300aecb5c35136243e59629e5d0fb98e4c33bf13113f562256527b756bb65f897e9f267b9e20def5c529fd96a6642f5cf29ae59c804b6592ba0cc61f27fc8b3cfc83a8b244aa33faed06875ca6ca4c659fa1a5ddd727b7)
(br 186
(pk 8 27 0x56576e395ae9f8eeb14344b307293189f8e454a4968736bd27fc839ba3267f966b9850aa7973d8728a53ef131bcadaa725a24ae6e3e27b295d12b3f70c7948708ab93c3f04371553a7ecd95ee52bac27504456c30a58e44b90485277870cdcf07a0191e1768ef15a6317fba1e65cb43996ae3fba9f5ac31e58217d0b1ccbb10c805468f2a58ace7c52bde19ee4f137332c7f0755c64e4ca4c715a2bb7284a9722608eb39f27c9f6220a7dccdc3ed90f413850ea665ad958c353)
(pk 8 29 0x2daed45f4aeca65844a53c2b75155ae276b32ecc41eb9fe8d8b6729f87c2f4fc3e8f4fe57b92edf4a963782258e45b1a4f99569955d62321cae51e4fd26eb897044b53b247acc942b41ff9b26e2ac64133fcdc7b24069e2b5341512d3d62b33ae54cbb1f73fde2c154b53a1dd77947ac43d16cf95d983bfe634129a01734482d532f78a8cfe869b290f98d1e8ff95e4a78f75cb8abac512ab8439f8a7db2132d9b992ae4ff7081c10a6b9c3de4d46ebfbae9d50651951ed3f0250a2b0f8c96c3b4db099234631276718c9eebbcad58ee8698b1fa1e873aa0d3e855c4f29f2b0ac6315a247b5da153f008e2b8ed3541a2664ec9baee2993f29655c5f4a6d21e93167f8988e2da54e8973c0378b3a8f6897fca698c566f)))
(br 135
(pk 8 35 0x71dfe4996e5e015d3258d42bd1dc156f14e6334850f5cfd0a81795fab54cb38f8b60a1d76c701ba14b59a08b70a269c17b75df716bf9766c6e4ddd5729e0c5344afd7682babd8cbbd7c53f221fc973d0e8afb718d4bedd6d411fd8d8e379b42a0d212dcb3e9ceb9e326e375ab31b4c65f8614efa8e8539a931bc65b29b21efcc61f7b99312a241debecae8673b0d88b16e867f2bb0a85771646e779fca43e87a86fc822b677baf95cbb8af368665ded5)
(br 153
(pk 8 27 0x1aa411b347afd444b4f5ae5e1be6ca28aa45c6fdc9af4bfba17e50f93fbb1bb8c4db386f4d8d242bb83168537eb5d0e909fcae9b71b71edff0d6c845924a6306c9e27f41bdbd51b86ef972ef1ec02bb75d62854495d469b5aebd2fe3d944aff98dbe1f73410693d55729b65411cc41d6c7a24dd73d46d916abb1dd758b396ffb9c6006ce4e6c2837b863f59545bec72fd5dd73edcf31f9)
(br 145
(pk 6 26 0x2ce03aa765908e87644663f8675d8dab9ef3c36fae763089767f8317f1f2c6317f5ca5ba1417a1ca496ebb79b00bdcebc35082cae31e10f977)
(br 133
(pk 1 0 0xbb)
(br 166
(pk 6 24 0x59c98b667dc7949cebf5a4dbf95c5b851eaec612fb9e1bef68721f97f4be82ebb741855cd42bd)
(br 190
(pk 5 26 0x9f84deff5687d7ef15aedf519774f5da1cbe632d7a10ad8baecb5d4da0ae5de7f)
(br 158
(pk 6 20 0x285d739c509346d52eccb24c953455b255fbc2c95c8cbbd0a7525a8af466cb2d17becae2a132b2d9d7f7)
(pk 9 31 0x9a0d84caf7eb9eb91bd745515b2a29b64986847c3415087dc6b3aa43eb8f613196cae787b73853546a892d745e75d42829ecbbb6722d2c4b5de7f2b43a6c266b5119a2ae8bfec865d87cb1825fe595cb566b9eeb9ced90d06c57eea84c65768ca175d965b3f92cb4aef76cacc37bb25baec673afd84943564ae454fe116e0b7797b22bd5187d670d1fd6514a496aac2615729dbedc6269f6349ee494557bc2a6f2588b4f497670fb018cd210cdf9b3ee40f0889322a0bca949ce4a448a93fecfe4fe427dae78081b9fe109a7d8d4361378fb27e4acfee0d8365e26308db8496cff7edc178097efb64a7a360086d985e963319e3a708127f0587cd425324e72f0fa4217fb8e7bf5cfbd0ac1b25bd5af5845ebf3f8cd4b39f1069c259c80af57e4f1be12fd487e2ad43838fbc16fb388da4f61644ea5e871c766389d56d5c86b391125a1eaa5cf7fcb4189ed91bd7ebd9d4d6aa1f39cabeec2b35cbbd3687b2d0d0ec604c66cb3f8defb6caab0995fa6c54cb1b42718aadce34557f77e9842975d4235362a8e6ce43f0a1573c16a2bf59dd8cbec5b59c4a6e56154b789d78f5d0c9789f96155a295425b9f946aef7df)))))))))
(br 146
(br 165
(pk 9 33 0xc9ff883b89b209b9d0caeb3707093793ce4bb3d8723667cb173a8d42eb9b9b2aeb34327c11ce6f11639c99c4706965ce1002dc96bb33fc3b09db0d121c6f20e8f545de4b07aa3accef188a53bcc4819ce7f58b2c0a133ab650e73fc2706b895e1452b84a5ae547faef2633664de483ad75197d2106ca87c4bbb3eae4ee515ae90ae483cf80912e1cf6598123d83d0f97d722f75063ff0093e64a2267786d5c00d31278bd629f672bb73a0b98578d8b59a8ea1028a770e81dab326438930843bd83a0d92648f6e71cfff13d0fd73a9661e8ea37aab049059a2aff92f64442f9de0aca612fb350906277884e20d9b55c4c986764e9087b2964f61ebac475f6546eca22217814eb0a267598091b5886764ee042ae2f5dbaee708c04b9c313c6cd62dcad4dee147f7b91eea5779ef762a5350caea307e0144b99943eb3396d9aaa13b00a193b1384cb187eb9cfcc2048c3f5ce6c4fc3ef2c72b84d76e641c276b5d54bbf7153dee536960f931f78243d927c56e7112fae6856c9ecdefc13f9512864f7d158721b729a0f566751ce561bb0a94fa557560f456b33e9914ae966265c92d5ec89f548b5cdfa8ef741933b397fc3963)
(br 161
(pk 8 29 0xb92b0064ce6b31d53afc1d444d25b7d9ca8c6597c94773ab3917b71460ae72b8de908beaf43284bc4c4fccc11435ee612eefdc617b8bc97b42f96cd6a2c7e352daf51c6f5da09ce3ba42df25a1a9b28a8af1192d8ecacb518a96bdcbe66f40f96a7e908c7ee6f84ae135aebb655ea094e9caf5535827dacb3b48c732f2b96dee2a4b37fb21c988316339d211509bc4c9acd033a8ee31fffed767dfb8560c222b05eaf2ae60bdcc1261a70c85e550e1f0296d72c2bf538e7ee7fdb844941f39b2cb50cfe322a967d9bc17b73d80a9fa9b2fd)
(br 171
(pk 9 28 0xdf2f20b9e1b2d5588eed06b927dd43e871ce0aa6fb0149099c8c4a69dddce233af0c2375e0c7516d9ae78185348466ffa1b9cfecb5c43e229d0092f3bf927de4cdc28957cd83df5d4740ce95bec959a1d558233e4a5780be58c8611f94fa744a9ba307171e894bc1f88c0aaf63ae2015d89bdc9f016eca9dfda32d622343e7c6f928abddc1cea8739caeb5d360a15a9a1f134f70177fec873d859b7eec17ae11824eba24fe7384ca5611ec365a3baccae5b00cfea90f517fdd74c47b793599d2a065721cea0531a24453a2b37857b95d5ae26a0a6c3ef74e90712d39842dc0d06050692f648150f59d1cce4ae8a9e9d28ce1fed769d20dce59eb8a778384bba3c41376b10295bdc833d8ffc1a060543b22c95992853aad032ef394494d01256ff9d531112ec0213b0e405b890f3159a8ec604d4cae2b58845129d31814dff4176e78707e34bdd3ab3c77155387c11aa25e0e6fb3fcfa27675599166fe4913f681a8e31a06df7db89472687b2bbf)
(pk 8 30 0x1975c1582a2dca25922f50aed7fbe3db34b91b227c42351c120897af5433e486b344d790af2af4358b640b947958a0a0e7e88f21f1ddbe9b9f485ccae206a6f2ba5708d2c57731bc22cb75c3eb112ef42f58b2c6f3987eec53a14d85da9d9b65d712d861dff4e9d48387c14c68912afe9cc290f69d7588bdce33412868564477192660d311a8de1f398fed90f8eeef6f97d2d037da8e79ed02898a6a261a76721788bfe298094eb69d3ef6512259bc5625dd996e73187b255f8c84fe8ff85eb6359f5d84456732c71d36cd5089fbba237be812eb95c025485f7))))
(br 153
(pk 7 30 0x64c258aeef050ee5bca08ec93eefdf413726234d623b300486c7af26856f84f64e626e72046bdd5424cb1160a75830d29487ab815728f39805d763a636685617193d44dcea5cb3419cfc567a9a1ca6bfea11beafe44a5263)
(br 154
(br 135
(pk 9 33 0x14d1ce68302ac5214da1cbb88237a98c894f3f7c6f32350fb8c7b4289aa35d3aace5dc0a90e3f21fd265a5a8aa9043eba7535a6c96a559969b290aa8bf344dc3ab857129216a090e90a98f6b3e3f555e8d471c112b64e4c3b0d96a5dcb213912396a48923796afcb5ee46ac759d215283e6cdc8defe5d8de7f1aa89d4bcbbb32ecb52c7f890085e533f97cbb92c1b8f5e912ad9968917d6ee863bb298760b3a402253f8d45bba0a14ec97709cace011bd12ae5c14efc6fb14c50aff8f68f512012da6dde7f2ee252581567af0654dbeef5db258ea3acfe40deb4e6cae34b4489433ff1ed06bb439fc73b100bcf2ba6cb6abf42d43d48299f84d8787c273637e3ca9178280a209ed6804b95f3643b8d770a5bafe4198947752c72cffabc5c871159dbeef64c185d7632b3c02a129b3fb2ecc0558bea3d006a377abde5b49477632b3001828bfe4923fdd578bf6257ad51efcbb47a3928afde49a5d96bff0416f7cb6fd477fd487c4a7fcbbcd8e3df433f87c2164a0d5e269d50f2d77d9d8c872d02b8dc25066314a5f390768365b221885d6a6ce943e2559cac43ba977576e2a96202bbbfedffb)
(br 165
(pk 8 26 0xca6390192cdf950613eaaeeba0ac963b2c9224c39fc78a58ca8d062b0259298b2fe84f248f6533798ec4331e2c977572144bd929a77cc5076642d9c31b93088654df976016c8ac94650558ace012ee8924b98575ec390f6258e515c44b65aef163958c57b3178931e7f824496fc9e2227c4f15b32a2795327845622617757eb8bb0082be8bdde821163b247777f2bac4b566ebb7)
(br 133
(pk 3 5 0x3ec1576f2cd7d)
(br 159
(pk 6 28 0x3793d2b1343917b75fb64ea893f8bbf8a8c53964fd2c0964a156637a386834de2bdbc7ddbed9a3ec9fff12a1d46af59affe97e378956304cbdf)
(pk 9 46 0x5d8bcef539fdda251e8f62fad962c8beba0c23a898c3e10937676761d804ebc13ae4a6fe39d7a37d803bbf9c98fcbcf7a5f6ba6b2ca8d8f979a7f3cba921878bb4fdc6012def94c222f026fc1794c7b515196734fe890844c1786bcf4fc02ef4484226593fa8d97f4ae3ee8eb4bb5d2d4b65f3ae5e2ce59fc143caed3f259dde429b79367263eb83ea6bc585f9143cb426257dafceb5e2beedf4fe3fc8536c9d95e1c2ecb65f3d894cff44f5c313a50f6a6bfeb3bec2687afdf4ea567db7c2fa3f88bd9ecbe877db132c539a5a5758a421349096594db3b51410996d622f2daf0d6f812fb5dc052596afa3dbedbe31d1cae5a2efd74f17ef25aa2b3b6fa8cb2ef2f9fd8e4927842012eeaf132bac5e22bec47b258d456cd79bbc9001a980afb9ca24efeb9f66366372789ec6c7410d59cc704dba0ae7c883e72c929b17ec42f04b24058f1f4e6c6b46fde853c9bf96e34294c09c35fa6e3f34056695ee6facbb30debd36cd5c87c9663410d2d58925464feb8bb052d996134f4139ac4b5debb99)))))
(br 100
(pk 5 16 0xa6a9be4565da4a7e5f2d27814558ca6af17134e6ed)
(br 118
(pk 8 28 0x54c805495564c2bda6b335da0f5ff0297a6dee64927c85466af02a1aac393c284acae5a1c9bacf25162bb8c9ea2f20e9708b59abd3171a8b7d4de49eb3d3a53515066e6355348b35327a75cc10cac54c80aa6a2cf115452b8157108aac385c8b79454c50fb4879d0c7b36790ed9af28dbaee167d9dd8128727bfea179398bc29beb3158d26337800b3fd720b5ae5b2edf27a2a25ff6ca8b1bb4654d14db8abd84393c9592c6ee2f6e39d9928c6e313685534a69087d86e27900c8639455d92c54ae4f51551739acece649dbb24d)
(br 158
(br 90
(pk 9 32 0xf1737d8d5be9fa6c968a5f0b971aa0abae0ebb7979e310eb5609f6265b1d4a8e692f26bf1342a2e1d70f8cf831af14d3dd242da837a7dd627f5de52584c9265f2c9106735fa9b0c39e54f512e19df09f938417bf416fbcf1516a7dc4c233e4c2af880be709345d7913512a684daaa1456f93d45926b3d3f5d8a92c69768af269fb257e612ff2cfa8d7896aa9ffb2516c5c70bcf8ad74139955769e5549174ce16254933edf278eb5e2edc27ee26e4d6f9e234ab945c2e25c945ce536a5b09aab24258a00c54e3491cd3cddbf7e1cc0b7ea2865349e1b5e4f94d6f8cf939d05e0bc944f7639fd433e22bca0ae6febc1aaf5ffd918be5483589fc363317416e0280b5e9e371d37fe24f815961c39541724a7fc5d445dd00be30dc602a7dc61b51152fc5176dc9a3ad7b25beca3ae120cea6d44f348ebe4ac0ccff04b8acf7bf4fd8ebb79e1378abd424b383a48e0fe25a9f5f8950f0c492a5fef89a55fb51d9)
(pk 8 25 0x4f97f620650c96e68b7bb994385beb3dc1c65049e0295553732d7beefce207b062793f6224d6c5811b111bc95ffe707588af794493f94a6df821b3c9e32a2df7684faffb13ffee6868398b2bc57388243ca26fd2c1c45df77e126c70e77e2f3173e534734f2fea93e5434af0497edc4110ffc7938c1dc45fcfec8bb7ef28287bec5c30cfdf8712e0f505dae639825b26902a53388cb99b93c1797ce392707d47e4ffe9499d44bffb1cc034180bb204b2ce975))
(pk 9 26 0x1355e82df2ba3cbe050e78122ef11947a46e651cb9f2c93c0ff34be11c3146ecee15f672b052eeda2637fde0bd5e5f77814ac6fb897f470b82417195a05d93bd5c04affc487992b3a1ed927bead5d9955d96bd27a0a5fb98de8b2142ecdd94c73915d5fda713a8be028d57a8a5f65f79de1d5838ee029b925f53ebdf5629dd26bd452fac82f945a059f1bf6abeda2fa3d5ed65f89a2b6c83095a1a64d76074140907ecb3798eb3434d83bb53d2f13f5e02acba80a7f570ac2dce67f2416bbe7ece86570af640a2d4aec93a87a211108b1587c5b7edf13734468a8f2b997e83be55aec74324a2a591414c7733abec2f4418b72194615b35e0c82bed9c1c8857da2d31b8b3934e49a2ff342589c975796d0c92fa3bad7d9366896d232fd31e0e75062e65d9777ec23367116af3e16b1cb95fb6060284b2b5efa57b70d8a35f1e02abbb4052e59c12cb51caf5195e96ed20abb2c4dd983))))))))
(br 186
(br 134
(br 100
(pk 9 28 0x12fd5a1ad1a9acc7745a9ef485a938e2489265fc8fbb6f97684321ce5d246d1433de59f2bc904175a5b6f992a0bd7b77a8e1f7d98e55051575ee5b5a2d8631bfbccf8389befe3504a089f7b7b945d45b74f71320dab318bdad8acb4e08b8f612ac3f971323ecf23c9a31fd2d837425dd38932104dad3f540d7fa78955a75519f69d55769b412484d9f0bd6c867f5da8b7c54e78f27df6d63ff96e09854c628fcfa92fb0fa92c62a22e89953ad3fa29572b7c2fbb7947a7c2c77c78d545be7327ae796591430fb28aa84b53ebe0d93c561c1527b71bd543d5acee749159f610aa946edf6131d186f76fe0d92985466219732aa7e9d950c1b13caa183795e2ef2e4f93ff6868a13a1b113e0db9cea5c411f7df24f248a8bd826a8274e1bf7cdf165d7dcf7b9efb4394f8e6e55036ea5d9456ff85e7cb903f9f3efebdc90eca99f45db85df64ab3b7c530bb0fd249cd6779738388ab2edf7daadcf7f1bf7854dec4165f57)
(br 190
(pk 9 36 0x168b993a94d8466e35d88bec4d4176a51c6da12f43c2f50859642f3516d5b1e0bb9c7747dd2cdac3e972f5dcb1c742fe8a05ff6861c43dd515710eb32f4795d967fc70e72e7f7bbc6c42484cba8567157bacc9eb145630c7ee75598d4b6bac24b658bcfe577dca6596977615f0bae87d0f2eebd9c59d4bebb44a8d14feb1198d4895703ff4be96ca63863e8ad9aed73cea132b865ce5dd426359d14bee37df7882a21db2c1d2efa3fa944a2699773d9117a8e637db8d672fa87c85bf430f1fd20e894da744a5eef655e8b64959c5fc8bab4ef7f44aed0fee17b9e79571271c57133dd8c0fa1e871ec6aef25a8c5e5ca644a4aee085f634e14df6b3bdcbd0482e7519654e24f906f1cc2f738b3fa937a48b5ab77ad1c673bedeec25eb305bcd1c29d0ae7a258e7f32dcf745a7f53b0905754ec8ae796becbde62973c82a75abb32eea198b174cbcb18f7f282fb612d571f54e182a364165a4a9caefbb19f)
(br 80
(br 136
(pk 7 25 0x1f57fa099790f54b681c16c890eccea0cf9508bd7c6eab9617c70c8b9ba49f542aa492a2cca62e1b2f6155a7318fffd2c5b24d21603658aa9d46a236fd0e4a6b92487d7b518423501cbedc4913546e3c2820271dee45a12e2776f85deec26e355d5cf5c55c2ab3b0bdc1b2e0fcfbde0b5198cbf6622c459798cbe82bdc35a1715b1)
(pk 9 36 0x179fb8f2cbb9cea382c371e39f1d140d8134ec3e2a354fae7f7aeccba10eeea04f6e8bc1d84019356ac561c94c8b38edadf0b544b71b6f93d84c75f77172dbdcc212b838abfa6d0db6d30dc5697c5b1e7d00bdfbcd76615e44c2ea77dd93f0429824eb425d8b9070dcf09f1b8afed3b5b40196d9d05947c8ad79e853edcf3aaedce5e2d22c395da8af54e0b0ac4fdce5b1dc73995acec17f4b6fba8cb217e38ccbea16fbbd144c003fadd84645d714fa8d0573c6b973e84e70fb1fc91e2d1316916a3f466bb4fae7a84eb0c19027ea2b7d05ee597a5a72c7358333a0bddbf4ed0e7c13bb29dd0bcae7ac1cbecb3add0dc1087dc1e8d4e26a0ae27563bcc7812860b5d50a7d96ae0274ecbca3d0a1a2843622f86c9eb1630bac4528a8cd74be752f13cea255e86d8e33377d177917e5838cfd39544f2fb9e5d6387))
(br 94
(pk 5 20 0x249fd7402f4b08fe5d625b5553e59963665d087d95ee2afa4f43)
(br 90
(pk 7 34 0x64be9f7f2d90f1b27cd53f4da9300b7512ee2fa4bd22fe390fa719af4b43e2abafa5d1316fbb08f11689b9cb80e96dbef9de8786e84184892fe43d8e8ead4700a936e793236b0aabdd4e1f1a8aaf5f45c37664f0215b94f71267ec4ba87c3)
(br 210
(br 50
(pk 9 27 0x9396bd86d361f22cae2a5e9739d14d61aacd0e7cfe04973945acb37027e93e73be8be447f27d6dd166fe577d9ce5dd7a321b5087d73df5750d95847f2fe429d08a6e359c021f0d917c46542c3e573c9e0cf8ae46a7386d60e4faa2a2eca2bfd328250dd450f89fddec88075a8a5f13196dc085fd0c7fcbfa796b510c96c67a15f65dd96ec32593cbf973cf9e430e9f7224324a8d557d763c5a27d7585bf42a6b33706eef5a374ec9ef13598e9f63cefbd82c135ba7dfc6ec275762c166b6f9fee78a68b38feb743de4657a855cf2ee612e45837fdfb23d73c1d2d89a85615ab25977177529b7d949ef15dcb0de43dbbc48b15432d3a49e5127d0ae7a9c96b2c1eada98e8c8b88503435ebb55ed6ac9e45b3b5cf5d3a5420bb071434ed7aed7223a9ac4d625e1640fce4dbc797d7af3c545f9f32e89969e17e51bf8ae8de1ae785304d084c2e9f5cf571ce10a2d910bd1eb560b40d9150af4befb5a2d50b2237efac593)
(pk 7 21 0xdea33c5d5f7e5be37c7611f7667ffa5322cbb925bc78b23e794b1d722ca4f5cf0c8bd6810bad0ac4f1570dd6951be4fcb77a6c543e739166e5759be90e3d96a85e2c81f9bcef5ac31e01ef54242dcf2ad897))
(pk 6 17 0x43cb9ff53e1c6f59576ef2e2d9f63883a9916ab093dda8b728b61d98b72217d893e0b15a11567d7c6eaef1)))))))
(br 146
(br 94
(br 170
(pk 7 23 0x2745e7b05fc8a8dbeab9e4bc0b7132e3d00aaf6258e3996b17498c3da2c129ee8837be11b2c5e0558becf9716fa2423f739887f896686c012a5f0fc50beb13c8dbc5e92957453a5451e9447c89252c70b7d5f0a7d3786589743e5ec4ab8f25e893e2f8f41fc23a62972dd0c7629e257a2aa37622c499)
(br 100
(pk 8 26 0x6b1d8f6dcbbc7e119d76dd0c24c67a0a7b4c9fa25c6f439da7714c423559f4dc947d514d81477415d9ec3b1ad3e841da7ea2fa5b6509312b4cc8de9c1b8cdab1dfeac1cb6a2823da9a5eec9f62f9b945ac6f3f6ac6efa54c4a254aaf4c24c7db8aaabc559544cb643f7b89e25698aa9e149f2fa8e857ba9d420b2bf92bd954ef72b9cebb02a7dcc6e3eaeac93b1d8e2e3a5341faa8a8e77079b5d9629bb951c895151a7eaa4f0f9ce29cddc103f295cca3ac4499620fef41d8e79899049b19d31d919760e2b0a029b2aeca89093434151fdce0e98d563d21b5e9ccf450ed5801b575593ee714d00f4cb86f37df)
(pk 9 28 0x4b0be5ecb7932ca997b9ce9f612c544a25138836e2ca1312fa4f762c38de97a0b6aca38067902bdd12d32b85f7ac70762bced11932f544e2535ddc6a3bbcc49d0067bda415b5651413f9075da267dda814aef73bb80398b28c30a8fe717d3b89f32c2e72e53928671f8d6c21fa3c49739895ee851bc345510b8d8df0b7c05177397b42894554ef76135cf9977a37320c9737fa39df5e4e682f75e9ad43c1e7442a86251e8147b63399fe735353121b2f644f57b349666c315f2dbe2d815b8961fa721ec97ca764f7f1cfee98dc8331615aed34d94d156ca14de22071433b962cba295d316ca8e67fb7dc1c4b558b8fd1cf96c72f985f46f29a0fd7ad915057b8bec76c877761d371126732ab1fcb54e78cf7a4ca46f135dc5ee378e767f9cd8e1b16a2c97f2d8970dc169c33d8eb1a25e8bd08bd919fd62a1154119638b55f0b8d866bc33453c27a7cfe1b6158a9dee2b3ad950ef984eadf0d8fede1b190d5e6c8238fd5582bc57a4317972fd5)))
(br 78
(pk 9 30 0x599693d044d657babc9fc2cd15370c6a72d9ddd4494a3155ea25a7f3508feea1ebb5563783f1169cf2dc6f556bbd31cd161466dbbc4e64b55637abc6f72770239fd31f14e53d9a66e9ef709e4a640ab278e211348fe2173193bd1cc3d92e48332f1ddccb2a1ae5e2da4eef72eb713677e8a504ea4f5ca8495c8b14ba54e87de35464c6a1f0d8c986eeb24e90c2192f43b898726742766ec67556379dd4ed3164582f3b8d21f53b512bb6959bc5559d5a62bf531a1e525ce3a25a385c47b27a85ee4aa4e62e291d83bd1f838847c421379d149bb18e68b0ee3ea9cae7722d1258b1d83d584acff5076731344653968fdd407b9d59e253bb2aa93f254ec6fb560fffe0dee96621dcdd55a6633d7277c0de596845e4cb6777158a3a7b98735b84371d8ae247378ce8b55e65fd2ca184593b556f29d3984cf67fc3eae2bc11961351beae8acf629326f14dd89fbe6f90cddbe33cb6af610ba789a1eeed48ce9b9cdf056cc1d541f962ceee3b9ed4eaac962adf195c44a1da951deeafd9)
(br 86
(pk 8 24 0x38954aecea5de114cc4ffaa9077941649ce6f5084c1f9cc2d525b3b9f494afc25e7d738de824b2c942a34161539aea86df76f9f5bb297cea5edf642e1398ea16988285e732faed6287bec3b07e267fd8caa39bead7b92cc6332fac40a830d3db23dc1f3bac4966e39cdc0af7ffa09d54ae23bbb988517465162d3bb98ecbe11376ca0b19e9d873611d9bacd8cea13ae48325e1f6cac4bec93a8144c03c3c733a87e70707703614c5ee00d042355970d2ba324bb839cc772acf986eb3402b9fd16e3a082e7764d08aafa69af111d728b56b57c37d693d7111b3cb3ec47381c0563439d)
(pk 9 35 0x1db0977aaea9d72b1309287d0f02b2fd0a763b3254ae7daf41077ee1706cee894b2ce7cc90fcfba6e659b7e621ea47e12689414c5cc227507fff556c671cff6039baa8e73789e2904df71279df33fdcef559800ce7599791776cb0287d9bffd7610a067771358555b4dcf6237253d5d4ff9ff2c476a76fb29a133bba3d74aaac9fce894253885eeaa140d96113b9660516acca596231b06cf6ca573de2489250c8364aa693a4e9943d954f620096d76e73d4cb2f0432a70ed8eb165bdd3e05c258935f6047b4acc9401e9b99c754ecac0be1173bd7fe57cee4b83a0664e9bec46256581471159d40e6f89edf0ef2473fb6985cd2292b3aa1ef529a399ddc739d2563095d20b824c4a77709e4ac4717322c077d9b948255ab3a509b25f6e6c61f9ff39cc722b3c5382855e5b7d0f5785e367388d9a1757073a74bbbcfe5712b1fa188df6e73eab0ad9))))
(br 154
(br 90
(br 135
(pk 8 29 0x825f44aec6a4b5d0883eb6f117c6536bb5512a087c6adc57b701047fb1625f4c9f8b8de0b8716d9e1d347b385c123702567557f4351a29629251f34493743aa949ada6bbdf00206c597175fe62b357b719ea3a2b7c92b15eb2968287775da6c02872eb385ac1b157acf7db981df2011ba650da637aec027543aaae4dd36cbfffa7899117137d88dd775f6faf46f6624cfc04a97a46a24dd1bfd9757604e9912df5a5d2fa1f346eb37db4d74e60a7921d7d946d0da0a5dc05f17f7dcb)
(pk 9 35 0x3619c391ada821194f932d7ccbc72bf28fb0f9ab36c84637af27d1c45c3778f2ddfc3cafbe8ab1589a36a1e1b2dbbc9edd8ecd11e13282437f22609afe04a1d47358daba5a83acd11bd2ef2d8c8bf8ea209a0a5fc22773446198aa3c130888bf0fcb7279de0527898dfbe2f6dd9577014bbf88265782b98c76efa920fabce6a32bf0b2d8e51a7b4cafcd65416fad10ca357bfbcf05195eae4b34f6390ea5474d8e3bb5ab59a296ab95eb1c56864f51d7cc2b43e251bcc39409149fd96f3cb89bc3fd410174c4fdf249f7342754434f2d5943e0b2d77b08762b3082bc9b653f59d47099253130b9b7ec4655a2ee08ffcb5eecb60ac714afe2d233c6e8b4473c68c6f184165fcaaa3ab08a1b1e1c5adcba6e7f049868e014fedd960b778c8dfe452733fb1cbe4f5551c4ccb040ed673115a48b46433da8ccfe989cec47d2844dd8e1377a19fd965ad91bc3e997))
(br 210
(pk 0 0 0x0)
(br 98
(pk 7 23 0x5c37cf98eb1c4a29e48de3c530dad2d87cc97c96aa2e0da167cf2af05013c1c1bd4dc1fc4458586f8dd3b1a68e793356bee48893e049164fb66e2ae374f8ec532321f961c6a687aab44b644b710ee6213eb4aef2bb78dc44227e9d94ec14465f76a254ee449d12b1fb8ccb84831219af14ecba7bec1239761b393e9257acfbb2ce4d73)
(br 86
(pk 9 22 0xb45df574d65f6395e17b7412eea32f9249e2e5acd1121728fb322e057d5a1b5d3a5e58e5f57b8ccd822d3480b710588a1e7c5e3f5f3e877784d8781d0512b7c5f5a17597db093caffa17cb6214b9a5aaf131bb348c9d015633e8261af14fe84c32922988865453c822ec3670fa9e3b59c97f6289925732e84c461bba5957b77d94c32e627cbd761e5f58a08da57aee16b9a498fd3cf25cbb0f0c7d4397ec44f05518370c9fca4359118225c2608adaa29904bbeccb84852167df4e664250280b3efbc6712c9a17f200b5e4adc6ef282c2490f65ca6df5d9cdb21c962d0a00c8c357d2bfbc6e75665aa827d2e1d5afb1c1b86195a57b990d24137e8dd6e7cfa53398049ec2862e0508e06cbe5b11d80bfac7132e20ee1ca6c226987286615749f3daedbf55a9)
(pk 8 24 0x639776caec5e7f4b015bac46f27be8c925540bc4467c12946f7928c143b0dea6cd047eb2df60ff1217888cf82571bc1da9931d3372f3e412bb09b8645d24fec67556173794c8754b11d9f4bfc45d4b231469f2d9d4d6378886776aad12d90edf65afa627edce6aa87b4ec453fa2d918dfcd793f4f8858e1120d887cb96c49df0df842f0cb10e89f824a17733c7ebec829eaf13c14aa2f616f93c365b7dbeabc0adc029751bee98b22dd7919f55492fb278cabc4905119b9ceec052ba257602971bdf7ca9)))))
(br 100
(pk 0 0 0x0)
(br 190
(pk 9 35 0x3c50ea12e0b88d0ec729aee8f18e8a30e25a3156ef5713505c7e45dd3ccab43e43af59caf132ccabe8529729aff83f515c54610b249689017c86c94a2928a2b0edc6579254208f094ce225172899262ee80a1b07acb5092574be10a18cb186523c232bacb7bbc95d42878f0e05f0a2abca6f72bf8925037503f7971b1e8ebb8924b12a245ca9934105f8492150520e58ff0c47672efecf812491c561c0251252b974b82ebb90fc6838254e9798de2052b97d14daa621f9f32629bc447eaf1ec26ef44b8dd47710e571d9166314a4aef44a09d5c6a10ff92bd0e65f567f503f2dbc544ae418f2ce0acb2063b3c6e69c05156f10d7d74c877bfd868fcf744c3b2cb464a67b9522d479f2baee06c8b1295c35f51ec551e1f177f345124b493265d299ddf62ee9ec97d59da6e353d9e85)
(br 178
(pk 6 24 0x2bcc8ad9c47e713aa8487c9674a5627de6ce0637bdd549f792508e1c43d7a79549faf78b346f27895e5b93e63a3967fad31edff)
(br 86
(pk 6 15 0xaf27978a9d4b57743c6305828ea2643d891b179a31f62d9446178d592badf2face0550ac53a253ac0c38d09)
(br 133
(pk 8 31 0x94838bd215cacf326a30f88b8525b342e77184946ff225ba90a0185f4c329f8215ab82e0ab15c96a75b2af22fdccb0de5d3a257a5058ef72bac4a85d5f0e150b87c960a9e1566bcd9cd359fe8974e21cbffc7b14cef819717d61417bb4e7d62f2a759e757fd3a58c38f79215b4cc7be00a4a58c3a75be86268667d8ec600c5631ba8ef5412bcae5046d56d578ab1bdd924fbdf64018adff22c7b6fa14c98ee4b53beaced343d09)
(br 210
(pk 8 32 0xcd00b5ec898e9c4b3f88ff3ddcaf98b2e21c54647b2ccb3fac88dbd9cae659645e572da492fc8dfe887d9fbc09167f2ea2cf3efab4af79329a5a7775c53e0fc444f8ede2e7fbe84281b4f646caec1f94a63abd1ae69b33ef25cbb8b92db19d55a6d4252aea25b213321f24b34bb2afa59b34b829e33eca6d3f0934b0045fe34db7335e497a6046cdd7d404d6e2f8bc367f9f47b674c5d9845bf91bc0ecd6289154dae4b3a493e960396704a893d42fb5ef11b9a4d3f5175756b8b66624f8cba55503367aacb5849eaa2f50aebd5e2c67df1bc4f9355ef234ce8947b)
(br 161
(pk 4 8 0x2d195564a850e3dbfe02b7)
(br 158
(pk 8 32 0xb118492908d22476cd7f1895917baf67f5d9f4ffd496cb1eaa15d76abd51e37b924a803b278c4a4ba3046926eb892c2f2af7890a828bd829dd04ba50cf9714f7ca128d36059f15644b25f570ae333aaed7144b0ad74e80a4b757282a157a2b7fc89224cf893e4c90c89af22f8d5075495c8aa6d05764d22675eac904a9344692dac911a0f909fc252bdc978c27d684f47e2a231a40a826f5e7a9b527c58cf8a804b25b71c16bb64f192d12cb3fa0aa895ee32a1788215f79430a82c38af1b151a47ae8fc49878bb243b244351b13abc426bd2d12ae9b3935e43f234815167917497c4b82bc6d9df631129d415d4c70bd5b26d25c1bb56e0e6e1287e0de4876df3c51703)
(pk 8 22 0x458839a767854c4210ba7c455ef145bcbea63710450a378289a5c43f1188a2204af4be6e6ca7f2596ae53abd3e2683f7d4c49f7d22c9f3789a01bc9c4aacae6d477a9aa742d10faaf2bb2db22a6f113b9922ed073b8ecf2d964a7d4e6f8b4ca9e14212bc9bc637d9327c3b91e37e46a1f15779760afa221d822ae1a421e3e0e57e441087079fd9795db266b2bca7d9192228b27d6b1c45cc5dc465af85cd6a31e6cde9ef0cd92f2bc14d9571d9441faf49d82251793355f7145a284ec212f80fa602c36776cb7fc4f11df220f9072bb7c3883b029317c76ec24c2245f195e64e3cd1deafe215c76393bc030eee64e4fea691e05418f405024da78f9fe0de4433a767f53c82f64c3e352b976ef7f134441fa1a1e0882b83873c362375))))))))))))
(br 134
(br 165
(pk 8 31 0xae3fadac4b2528a6256d5c48773378629d82013af768f738a54d3bc0efa131581dcfd058ceb5d361f0d5caab3ecebc86203b2b641f9927973cb4bba8562eb93d8c9df704c44540d8f594e63243efaef5d3237955139c2a5e75d7594fa5b5d9639e3de4c962d008e4bb9fdb23d996082a0393e0ab8c94f6cfb82f73cf928ef4fc1508ac26320fdee111527ba8345e9fa6c717934e9f472891dd0cbb7389e3e1281d053e1bcabc8760fd9c9d573db9925744aed0c37726e779652ed3cca965ed883f5518e7c73aed6d0a5d0689ef117a7d4fd75d0a9b7955653237f2647a6cab3f79652b3289e8f7795c773a8f8950ada4b7ee0c54512bb259d4564f652a29ae767)
(br 158
(pk 1 0 0x4f)
(br 171
(pk 9 32 0x1d73aeb9e28d9c9e2b252597a7af56368056af6f4b3b2b9ad0f14bfb2fe81b5a5f6310f52773e96c317c577c2f4558acedf433edcf130bc52e35d92a6cb6571f4564ac765804d5721a6b26e8c10c3c5ac60d5f6fa087dce64a1e08c7ac5be5f038b7ae4d1929a4ff4c5bc59da3f2445047ae5e86e70aee790c4d0f198b548ee573f871cbfa82012257bfd41327ae7db9e3475d97f58c2bbe5fef0265eea04bf50cbe03bae710abeb18ce4a7eac4be3bb2dd72684aa695d73dbe6f039feb27bcef252f437a4ebfbb1c757f1bc379d7df0f9d50f7bdcf3e999e22fc575d8c2f53e44dd9c26e32b8ddcbbb3c339cb46f65d506b1e5743c099456547f51573cae751fe1a93c81d0ec7412f9df96164b5be5f29388aaa93cad63f60a969137ea8c6f01c6d319d4d63bb1cb6f75cb7d0f5d87d0d04fef2413f9ceb952754fa37e5a6d0e579f)
(pk 8 41 0x59d1e5a7bd50d6c9677f2b8d6cb5c9fd0e0aa7836ed0e15a3226ce9b4339d49cc53151e09978568bdd77ec7f090a84c83a3568b65e1c4ac0ad6bbcc98c6c0956a1d54ca85721f5d9ac4d6c98c448f50cd9f654e3f71fe284b73ce63ee8e5e03b8ce759ceabda1ecede94850e3343327dc791eb25b2e7fbaec4d16d18d4c61f455c86a79de089789ab9ed9451bc54e7d73ecb4d6379fd5c5a47d9f2c9b13cbd2fe8bb278cd12a34590b64962a63128bd361151820aea872ef78a1d1574d62f4da8a250455b10ad9d753675c68ccb64b17b2cfea3769fbdf7cab94df2ce5aa127a887bad20e89b3ae5425949e5e131ddb2576592feaed069c2f1939df6636fb1c87be8c8d2ff90b65e2d01435dac5be7dd53fb2caef2a79f))))
(br 146
(br 118
(pk 9 30 0x868a57d97d0ac1fa5b30708c030cb9864441f2512e9c35e146f0bea8644a778c512a75542fb9ef064180491bbc89cb64555ee2aa40193c23458b8760fc699aaa59e461896dee2a4b51b3915ef9064d92b66742e4dd102a090e755e51fa17b58648c54a67b96d393a9629e16cf0aefa2fa8fa2f2ba8c8ce2910a9c349e17889e5ada8fc3d94a249eb3c2371144ac112f19a2cc9803e60ebbf7047e3da0f47e5381c5111fc487c66c96ee2f4e91929b480641e72f517cb94db811fa93f45bc8cd479c8d40a6b0f94c2325094892b3a52d8047b3d77c1192a8e47e67f8aac96e27a80676a227d17873c025b9b299762bcd4f2af9ffa96fc97c8ce8f5625b2bad75c8077c726cd9b219ae6f99be6e8460a5c68d549e5dfdce5b87b5c4b600d76aadf7aa5b64584fa94c6207fc8b62db70580ea3a7b5e5f2b8960aa3669ead64f556c8ecf54849e52fae121cf6ca6c687a87c8329fd3da9d8ca8e9b1d80e827dce57625a7845b2aa5c3399f992992c561f12815be2c27e8d378cd4d995d96d465f2d6c869ac0a4fd4605ab0ae71bae251551295c39e4f3e958a8bc6f42b26521d83f29f93)
(br 78
(br 74
(pk 7 22 0xb569f77af600caeba730671bdfa519991322ae63f2f779dc1e862e3a1f59fea65bd4449081c6ee943c3282bb0fb2b19ce7360ce0e79d21887e7aac819c9bd901f5717a9974493ce9567aa8ee64c4da1167bd4e95913a4a728273cb2af712db26ebb7b9ceaa330c59e1a1fb64fe7301dc74c7591658e9c061d91a90ee269d)
(br 166
(pk 8 32 0x295d658ba52ddc23bf8af92010ddeab5a379b2aebb339a29083f27a2a91bd0dee6734edde2a3f89abc877a03b2997e26c84f2445ad1cf0839cecd385237b9cbc0ae8a4c1ce2a71aa9de72c67d94191bc98b560f57b4184d5e1eeebaf1399ce8b00626bc980e3da9dbf4a5237c3c2f65556864f78865ce43c3fb3cbb0459c4ddf3925877b2f1179cc879bd4ef26c9864ece2073f2e3d155239f2576378574ece68308bc9acf3b9763f87e21)
(pk 9 28 0x1cf1f556730d37c134b97d3842320398ea8b1cb48dae4fab6938eb99dd954778ce8e68b339b090bc13037e21132b95a792edf03bf55721c11eb3af26b1a07633eafa18b4e4e610e5a8e7904ca33f3e8d4f89ab9f52b890fa8bb2a1ae546a3abc34b704e79c93d55ce8788f5c2489658d5722d1f2e9f2b99705bee74e8c99ce87d9ef7793373789e9b178b49aed14d385f0dbe1f54978aa6ca7264d06c72e226e5bc4276da4b8c332d8c683608fb133e1965752aac6f907b14c4b71bc02df0be0a8ee705e9ec9779cecff18d13ee7d732501cfdf2245ec7514f928ce5a75927365278de18aa84332ef7077e4ce97abfd415929ceef8793a3bbb0073a54a848c8a4da98d553a7ba9c8b291ee0c3b16b9bd463ce45c8c1f815c96a719eb3c276a495955ebb1a73a7c5601a711cf73844968a908aabdee6fd9)))
(br 86
(pk 9 29 0x19fb29af5b21c4bbb54ea124f9b273973993ff664dc5daa714c6f6e22d9200d1ea25711dca4ce53d931170f5a22c3f0e2ea64ce9e77c738156a4bfe928fb6c895765e82df4fd5334b899cfd8de1f1729bdfeabcbecadf1a2f19512dbca8d7637b7c687d0a9b6692d3e2aaf5d27abe1973410bd4c4f2e1cc4a5eaa3bb7c3e35155d258bbb54e1113a14186f29d9d53ad942a1e1f35e72f71282394c185fbda58cc6f0c1dcf4ce6e9162ab6e229f0586f754cdfa7097294ee6116755307e524f4e71a9b3739ae241d129d2e0a20eab1720dd58c3886c16378cd42af53862d909a142bf6a32ee8bb47db9c0a1f155382fe90f86ca39d065de7218a853c2f9f05ee7534e86f6780efb1c416f153b06ee27727a537d814d69f53b9944d927cdefaaa87b9c1d8c41fa74b8770bd3b45873a963b1)
(br 82
(br 166
(pk 8 26 0xfe2f9fc360153abbdc6f639f65e39898e715763ae529f640ea36a4be894f625a64c17515c948c5da4f2b8ae3cab9782bb32fb9eff42358aed14e73e118ae23756e0cf09c89069f50964c834e062d9372329cdd5d429f118e2f75db296ac5a3fa121eb51fa62d0f2d24f556b56354553bb3cb070e781f3919cbbd5d914e79cd8ef261b2d27916220a12fa252833fb22ebea2b8d73d6c4b15a5dd9e0c4729b656c9dc0d27fbd62bbce4bb1aa6c34339a9f17416efa07bb109ad7639ccb8cb349ed94d8f8b5de961112d60ed9672ae108b43357378a61ee7)
(pk 9 26 0x1ce5e2306e7cdf6308aab2f55c9fca6f9ceb4ce4b5eeed1bebca1250bc3cf5f105ca4c6dce59318420d9dc6d08949ccea23dfb4eb7c18e72111b4bd0f05f125a6337855e399adf7d9cf763ecb59515ee5727a85f53e36a752a9c4e6a7ce45d3a462d4499fe235d9cc224a29e746f14aec53ea1d90f37b9c313d6ab15319f64633075085f3ea29b0844652a9455d928be36bd595cc3b955f5366e9f7397cc6878ab288c312f63911d43f3d5f434222e750998caecbde673b208db86a7c5c22d9a5f7bbf847123b8bf4241de2bd51f504d42f100bddf53e4a3d49d2ea11bfdaf82636878349446cafa4f572d2dd8166fbd46eef3fa1e63d57395c259f5382ce64611a797c2236a3fb26a11dc79232ea45f1712bea7f64cff257dbc53a9e9160b455e956846baf2b8e7f5398553c2a5f484af3ea2ed538bed47e5cf53d6f44c4fa9230be5b10e69f651951588c57163aec3f83))
(pk 9 33 0x15c2531158035565a0b258cbeb9c47e1d81bb56312353bdc57ddb373911f8da9f3ecdb9c02e73de2af75756da54e2c58da4f2579333908c62f26eb0608ffec7212a0cdc3ed164a34eb0f20c0187e589fcb4b47ecb69c84ece7108aac97c4af1544bc9a42f75d8940aa773121739bc8a118b6539c916f14d8279adf4fb9dda3ad3843ea0beb1ce50f1d50f3a47152e70dfb499c8decb44ce53c87f62cce4720fca7210971691d739539577d94e6ec5b6929c895e2f26378733a1120c0ce2322d316b56311bc00c19b9d2f72abbb0654e6e5a9ac27983c4a7432db9cc4ecaca7237b88def264eef872c8bec978e832c743769f6c4961337c0a584f79be55b826054f097dc25aa512e39c7611ff9307e0dee2e71700674abae3af26128673acec1839fbd360b57bc594cb58c57bae8dd3d053393a809968b07f07f63787229cb12522d3d833ed4e41f8de9d73119b50df6786d23ab2fec96a7028b9ce342107e9d556df09c18ac6fd9)))))
(br 118
(br 154
(br 80
(pk 7 23 0x37ef0583536a4225b69785f043ebad3292d638532fe98dee32dbcf32448b6a0c65b87e3da39a5b4142db72e6699b6d6b10c7a8be3d51895472942fbb22c02ddbe53cd34d48b82e6c1774a240a5ad9573e90dbd52a8bb4e15624f)
(pk 9 31 0xcd9db919378e8f546b919f761aad8dc91cb52f863b7f52f13617cffd5156bae43e19e34b08fcf3d2b48b046ec7484bbef4105a9823b3bcf893bd046ba0c5ef3cc60538b64432b519e5f1b6c477af5cff4eae547760b67633c5e89258050494056396ac4be5b2d5053db2853e9bc0b2d5ded92d2fac45e851ab1d074c6e2dd35897d9d8565e4b63b64fad337a0d51eb76ef7da24784a908696c3e014dace4ff4db976a637821c767231f43a536fb721f7b2cbec741320c9baed97f53f418ac6e4a4b2cfc637bd8dec76f94d04eacbd98f61286ef16abadc826a31ccc80c7797d12f66ed92da5866cf1de5f7619fa411a85f5023bb250cd9d8e53510d4db646f42aabd7cfcd3bd8e16c3aed466052f81d9e8943e25dd0bef61a632924306ddc251e90cfa17f7ae864030c3a07463cdc731df54c2f33235106e5b5d94c34022f31ccc8d128237e6bd433f40a0bf3cf3c5f0a57f223d77aec9bcb12e7e890084b540a576e8a5d8d2f9ea5e32f3689776285698dd3dac0755cbe0b4786c64a6251997))
(br 161
(pk 5 15 0x6b5392df5ee2a43975537418150ca4ed251bbb40e85)
(br 170
(br 141
(pk 6 12 0x5190c4e988c7deea31ab1371bdec1a641ab415a919bb5372b98ca9761b31c96901aba0912e647ae8bfdc2df76302345c4f92ed6213918cc92ca97)
(pk 9 30 0x52eb979e5b47a6ca24b2f2b85eddee0bc3ef03e5ee22cef72ce87358cf2d97e246f3a5d36b3c5e44fd20c7a1b6e872986ae45c3ef488c960163a85f7741059915d8f4e07d5cdce97782f95d866c419177bb24ef57b39075a0294fee330a0daeca500891cddcb615c7c5ef3c021b12d319815f485326315a8d0496f72a0c46fe4b43e15ecf0d4505464b6998f4fbe7d06ce93215632aba2bb3a57794cd6350c5a72858a0d8bcc737865a2a167ef63a1cd6363e51d31bf9e3779e83152df74109a82188ca5921438cc534cacef31db89af3cd6a2b91ec3e9b2596da682bb15df04b5a044bafc4abe68c67d32897bbd0a9fae4272c73dd4c5c5f571ede788c578217c52f60a9d1553ec8588db350a9d1ee193f2188c1d9af23650b190e54c99a275b8dddf1a0871431a59ce31ba738d0fc5864dd2c0d99156bb41b4e50a38a9e7a19c88641b7de363a0bdc2c6d0ce496258c51abbcdd0c5b83a258a1beace89229ecb625ad50a17f8b345764fa6ca2cac1f064e6361a43fd15058dbc6d95381b2fa243d326e08a307ee6c958652d93af))
(pk 8 34 0xd9ee1b6ca988d0600c371f12b8d8c25573cf6a085f29be95d42a6a9c9629ec8aabcd9ed1298f2463aa0fa0bea292c64dd12555702e98cd2d83f25a2ac467215d916f129f226ac4669b2d87ddabb5122d147125872465aa755578de31fb8c60a20d4fbe576b2ef654601fea145defaaa148b1bc65677d2a2f698d3dd92cd78bcb8cb836af2bb985369832a744322e96190fc4bb2379cd0685134c66e66d52b))))
(br 153
(pk 0 0 0x0)
(br 86
(pk 9 27 0xbe3c46dd458e5dc6f7dace4fbb5882f4f2a9188d6211a58ccbe0117b1eedf6dc9e94e090734ef3360d7b358bc66531e5debc29377cd518d046bb761a82c7588a7358c6358888b10566e532ad13c4c66a19186d7a1f0e211b72f23fc5448fd92782f0b2d5de6e26828a3fbaa7d88d7626814692159cde09a88de90bbcefaf556a7687ad05ea54c2f78d886f29889f797e8fa5341967af1bdbe7531a0a6cc9f6052ab5adcbbcf80e9c4af17a462936e530cf9a8f0282d48dd8c822931b7863781d26c0b17f9ea40eaec18dc68666f3190619ece06e6bed1208897c6f8e5dd3fe427976a32dae41636d787d0f12b292de963a7dde6447c7b45c253627aee893c6c5677306d9f16ba0cfd88049e2d6351994ca64333e1f1b41433f5060154c2ff141638d067e8c9e39f5163a6ce6a3b385b3e2f416e13ea9ba1e5235639cd05de2f2d7d865dbedd14c9ebb5dc6eaa5a4a2cb29bc798fe45094f370db258e535d1786a8d551e5a26657d55232ee7)
(br 78
(pk 8 26 0x21c16cf8ad8c2bd9d30993c771d284c9f5dc7b6c86a08e97c4c8a90089f2f8ebb79378f6d90d2eeca33719cd7a5a3ad9cc7f13cf79e7e8fe9f96e709b42038ce6ead65b9ca4217d3bc276705dcfc6f22aed71d50844461cfe43ef70d508debdda2afb0e2bd8df592ef35a6da6135dbdde5062a8576f882b8e77f52e84a73b8e993293bfd56bc984a46b38de3d90fb239dd40786718bb87ff776a5fd4e93d76478c3ed3d48c9fa1551ce4a0ed48deae3372d3e09ad4d97727bc5da2aa155118aae7575c457be34cbbae86c0264c211bf2cd927cbb8a80594b9746cf5f243a252231bd5c5a6bc3342ed07ea6285962aed7bfa86b3950927beb35542264c9f3786f525e8f)
(br 159
(pk 8 26 0x3c46cb1dd84dd309b3e326fb718c030052569a9a8b1076cb25c63daecae9f2e851dc9f57ba9923934cac2c74dc6d937128dff4345d3e1782339fb12a6c345dbf7611e69f4d39f11e593e292fe25d80505e7bef22bb279a796e212ba57196dde3a55dbab64231a13f4cde06fb1ca050948d0d8e7f2e4d80a5fc4af132bc4fcaf481568cb379fdf6328db22b375da7c9f578ac9683a61daeee71a6c60dd9428725d934ea2b1917a7c5e8567)
(br 182
(pk 6 33 0x20e68a6e8cd8e5f0c646fe868f47179e2d828c793e42202fa9e7bcf2260297b75895cbb877a6fcb18bcbb95d92b19f738de66ad06e547bc5ee34e7cabb41987a11ce9e2b)
(br 154
(br 90
(pk 8 27 0x5016ce74a33514d86d62f57f4b613c89e28958fa889131a7dd912cbea2eaef65b1d941b3e91e68d3cd822d9cde33e0dace293fc4bbc02bb028470d8e5f27c479637f93caee64011eb5f8ecb3220dfac70668a46c73f96fcbd734d35f4307ffb065f133d7bc0165bbc14cbf132d3c3bf2f4d76f59f0b5f569aed121a4f59ec402ddb8d125b2584de2ba327f6586aee177af06fd4f93ddeb5b8fb747d47be2bb2f949fc148f44c05862de9847177caa33c4e4c6997e41f7909e398e39bf96919e2fa6e861b3ab1c467f6983a5a9eb114a896987c96ef22729915af55d31fc5462472da19772788e097)
(pk 8 25 0x9f532c8de25a0ad7d91ce2453ca415dc9f250745e017d2e41f112dea9b6396c4a5dc3f761130574bbbfb1c361f1bcb6bb78a1997d8962bbe949777de579ec7788d1e55df4a48c2f97a234d4d746f2b9e46a88450c5f9a0def512bcf00aec2725ee386fa23d4be9a6c0afb2ef3f62209772e054f06602de7fd27bc8764665e2c72fa1e86b14d9acbbd793e31ee80be5d266ab9e79e43a461c56489f128c6c8f6bc79d32d8e9f527be93e5c895943178b20aa4518cf2d5ef27b2727a9a9195e643325209d58eb9b761760b5ef15dc415744845ddf222292ee86d327fec4fd7d268a3308a24fe054844a1a4f7d2bd8b7))
(pk 8 33 0xc9021b3c2a1750b4e7e1c63af1db0e9d830767718c0e856c9ee354d371d4e65f78a248c1c67ae53663f7578aedc6400fbaf466c45ea1658d46e0a49dc3acf023baaff7856c9daaf1a2bc6e995ef2263df8cafa883d3718b96cac3713eed2af15ea8504b186b939a161c9f2ed9f5053af0070f44f51a51f21d2b7e0e21dcecf653d4ac9f763185c070990fc47b6cbca25a6a15c4aea243cfa9a1693d12a2a15346abc9413eae6e5db39239023a3da1164bc53af29f2682a565a821d95c8b0c4645db20382bcf9a7da2f1be58c8161c17768cc3b990e545676937d4a11995cdc877f08a0c64262b2d13725c6513717287b422b3c541fb8d4c7976b19cdc657172513a3271153759ee312844ee0958d3c394b)))))))))))))
(br 180
(br 90
(br 134
(br 118
(br 136
(pk 8 20 0xf563615c0c69b986c45e2c1b750570fbc08f7cc58e6b3b8877c35529627e605b7b87128a9e86c5619e3ff9030bad16b9869250e710cc9f9607eaa88c8aa23ff248ade57c0f40a152b3a558486ae87a2b152d86bbc92873aa897d75b4a9ae341ba440c6f1c2fa1814490b77aea9c66b326d1c27be81db308ec75d01db3497fc662fbfe87464d22c2eddd4f760cca9ac0a550ced267766c75141d32840a56f2a71031b4301dde749c58d2abe3d9)
(pk 8 27 0xae0c6f0ceb15d10ad3dc1c761126ffe12577584aab3a9e62b26727be623f4c58c54e58b0698183394e6cdbe1d444529bb2d74acb12ae3bfeef16aea3351168d857c1d67912341b328316b1e18165565f4f41925690393164bc96cd64f4def912e61c4890cf662097765af60719ec914455ddbe87a037d0f8cde63a447b8e3358b64af8b1f32a8a110589f0d84f30471cb4661b26883c736f184c7dd3df53fd9fa8959f44a34219a2268cf49f75f02a8d624f50b588fd9d9509e177b00bc9ef4e584d50a4c7fa032a34ce4d785de5ae5cb35ec9e6b77c12e83aa3538cad81bb377aa8da7ba7b717c55d4372946611d854447ee35d26a09d45e1813ca96d9e354377bc913f57b0f81f4f26a9e067511fbcf2256dc6eb731562a18caee13447e1c78fff47))
(br 100
(br 113
(pk 8 30 0x6c866ab73c6a63a908547d6a6c5935d858eed417b9edc9283074bf37ee7c480947ea15da897e9eb9294425ac6783a45c2862d32332e79ad4434b854ab157e5ff9e492292476ed42a66a2667002551437290c346fbe8a3e24d38d82b398c8b37e54358dad1352498cc3e47e2d5adf560ee921a9b38b0fa1b2a2bf8542aaa268364f510fa4df8e7926f8dd30cc892b4709e1fde756e7bac983833925475faf88af56269542a87bf6b63f1b199cddc8b0513d7e6fee13)
(br 94
(pk 5 10 0xac51b1dd0c1bca5cf35a785c048b8fde2c0ddcf7f)
(br 82
(pk 6 20 0x370026e367ddf59fac727955c4f7a702a023636b1ef4bdafaedcf2076c583bdcff166c88eaadcf6b2e791f836798bf88819d226fb9e35729942cf1135a37bb)
(br 115
(pk 9 27 0xca51a785765d6063472245c2946d474f13d07bf2d82b2bb22dca27f5b98e3b7fd8b3838a683656e686f16bb3a5b2eb539056ce5477364c7dbfff86b7c1ad2424e1554f13f4df6fd36f2eb0d6c93427d1db25bda41d86b8ad3dbf062fc56f777709da8dbef22a1cc2a37a69eeb20c6857648317e6bbdcb6011bc56ffb656ade975c7a1aa12e38e9ff55bf2ac02da41639b8ead36468b5d2836b309b35585caeecaa35d0cb61f05977eed306cbe7217a3acfb9e06c76df1e630ae6cf71d3e94276df67673fdac1d1586b16fd664d419fc1b2a958958fcb46f4c4a684b7ea3bff73dbacdd5612ce426e0e58b6d2f3ca6895e4c3123770adac269261f715195cf418b84d64dff1ef1286e6170dae7b097b6e8a51859253c34015fbdd546bacd9d9cd0f647d2e174f51b1fa18ca6c35b2f73fe5f1)
(pk 9 36 0x922246b4d3f12925041d87ddc6ed5cc46d6458fefcb9e315b16263b34714765044aeee2cd98a6a7855b84ae956f0677597e2d7449535a9d14b6a325bdc81a25256444df8448ad9f7e5d7b5c49e0ecdab390c42bb27106f1f840c76549fd63ac8f4b9551a7e8a5f5cb285fdd4ea3dcf06e191251d27082acb8985353d9ca192c44952e5b59ec2497b84f4d6f732ab640dc4965cc37c447531fa5606f733cb682b89e2d4d53b08653d9c88fc6f166caf72a4f11f94d0b093435bcfa3b4524947b3cfbe213375555679ed205f649e5b61130706c7692e6866eaa561ac542bf5cdd8b29c8ac4ae0eb8b4d6f19cb9f8aa9b86b67fe062b56697596adfcdd849e862b7fdd2553a5859456a779327bfeaacf35fef841bf512958e51f7496127a8e0d9a9ccf74f7fa908dc4c4f1a5fe520613d975b4c9ab506bb)))))
(br 123
(pk 0 0 0x0)
(br 82
(pk 4 7 0x6163a89d65df2a842a5d4e49)
(br 85
(pk 6 25 0xa3c0c2a6b96c819568ad33aa62c2acbf99976ac770535d980be2389d25dc1a4dabd9ad15e20b2efee43bd599308e5b2cbd2f740d472f99a85058e5ab1)
(br 97
(pk 7 30 0x5aa3a1fd5d85fd21a8a280d3f2e2a32a3538eecb6fad0d2344d4145ef359d6ccfae37a53f3faf62b6fa9d36f2bb410dc2332f9d236a0c1d7582d6e786a8d476c81d268eebf191af665cf0dc2e33c9e5cda65a66704bfb73cb61973f7cef8a3c547f5678ba9d2e31dd24f9dec2e6d35803d60a5dc5a2b8e15a1)
(pk 9 32 0x3bd062dca32356119924c9b1c8be547278ba18268e654ab27be9cc92c2da5e9059e2cbfcd4241e916b561894e68ee32edfc7fb9e5de58ee06b39067b9977a7e663a32e316afe38bcbef1b4f56753cc543b2d1bd4245d4771d22d73c771b01cef3bc37031b4018e70dc61703819e8e8a7894ae3453cc55a66e9e3278d52486a625cfa313da386c6d2685e62e0c05f7bd58969b1633380ef3d1585465349e330355370d718ab5d903aacd23cf189fa66d28971b73267324ef84f5cf456583d2942ea6fcc772e7bfad598e8b4ab71d01ceff132c848ffda973cda01c66f1bb0b4bae4fec2aa45b4c7713576a3bb53a8d46efc26869f124a8e3b84260652afc5a5f64142fb4c9fa493d626e45a7cb2ee2aca196bbafa9cebd650ad4ef6b172fcbb8b82fc8ffee2fc332fd3c9fc9e11efab9eb9849bf6f99bfe38ee7f7973ec4ca86bb8ee13ccf2a652797769a18ee490aba57c49262ee7b58f7b9eca199dc34fe6bd93d258dcf089d24f65a8436ef01050bf5fcb19bbde43ecaf74315c787)))))))
(br 123
(pk 7 28 0x50bf6b244d7fd6da12493da624efbdcd6ffa2b244d177fb3a57c8bea2ef0c5dc5c9efb2cbd4e97d5a37fb4d65a9e82ec471d7bc59b45faef910e4437fc4f1b5dc646d73394e43ea77d19868bd1dde2eefe2bd7724bbd729b0fae8aa9df45dcc5dfcb1d9af1)
(br 146
(br 94
(br 117
(pk 8 33 0x13d444a5571509eade6b6a24ca6d723576a5b6c96576f27f77bd4334eec75893cfe64b25ca305612249edcc7e6e344f0d79faa7258ef32a80cfb715d85624b49f5d2a71b61699a7be837193c612f9af65f3c56574f9fa562177f2f7142c4f2fd4ba9f40ab16b05416367d0d82ac4b278bebf9d47d7fef5d1bbe38d79a1d0143504238a9697cd3d71bd2112c9d2ef58b345282c7729abf3bdc5877fb66af9b3e20eebe5ceb038b27f22455c64f57ef675a09bb7d361a2ab105a9fbcef6b14a2828d6bda7cc46ee2cef93d9a2e7fc73ad5)
(pk 9 24 0x2585cf5669fd86bd8d90fdc4856ae91fd7bba4e7babc8bb1838db22113ab3b5e9641d3a5761e2a174f4d986bef98bef3c6f795dbb1fea89ed68a7a4e675976a556d2830c76db6ac6ca725ed2721aee93a863a54ff1437eadb5ad8fdf3521fce67dfb56f16a37a40741aa9d4e94535f78fa0b1b77a85464f4506dd4cc5f37df08e1f5122fbc661b27b4dd61bedeab0b64016f8d0ca7b4de9af3bfd43ff7e52085a9cca4ffa515213feb9866329911c02458f3556f537bf34dea8a16262bf54efce43205f78f83b9997e1e16af56c7e670296922c1698b5569e8eed3939a1e36545902bbce65f21e16d64c4015f02a193df4efd364b1d4445b587cb8be7ab5255ef2abf814ef9ea1855727f878c71a53943357fa8b52e69f68869e9b415ca2bd40a76970695556e2d5874beaad6278b858a69c0b63f34fd5a1e6bfb71b1))
(br 98
(pk 8 24 0x15475d1ca24a3f070d9dea3d5369f259ea58e0d5f2db963bd6b693b93f7c4aaeac1aa251eae97277ea9ccdc228e5fdccbde8a2551d0f4eadac8a6c586cc886d6d0f90743e3d2794970cf5fb3fc5515460a1ddd16fa29a18a74974c1b17cb6fb9805e9aefd0ba54a5484369ba38e63128ed687b4e627f65bd46d44bf602851c1536825f2e4f737072913c9402b9fda7618542d596b57128abf5193c160acd0d7867f77ba8278abec142fee280fc85e9cef38ecebc41b257d9a747f4539a028067d32e677afbb58e3ddf5cd3a9cf4f50f01d470c25a39b99cb691aaaf583369658d26b638aa18eecdbb)
(br 105
(pk 6 15 0x94146d5ed754720f4c166993c65dacd7328eea0097de2336682cba6243da6b4a3df84b4251d06bd97ceaba77)
(br 182
(pk 8 21 0x17dc772cb17f2d18a9c39419dd8e74ac576f323d44aefa6800b73b86ba5058c719e0e96ba3d83072fe3764ebbf13175ec87ce6c3ee3dd5e67ac74c5a327f53bcf5da6da6c3420b2a115d97b80319cd3cc483ff8de3584e60b5f828188df50819b5928b62a1028471c4fe1b005682deebf3a53ce3abb5880e0dc0d4ef705afce959c815a7910277c74eee0b398159c86af9d8d1c01df71aa3369320d5f3372cce709fff500a356bbdc65e63e6353c6ef51fb69f35c9b9e61a7cea82dc76848355467a9c167f43c65857f4264e9b83ac6cf)
(pk 9 34 0xee01ec458b0be5a77156ba0b18b2fd96336f52edd2955dfbdc5ca72ce4567db4c4feb730e7a3f69829a3f33381c9cd0f06c1495ee74965a7144f58b4c5e890f5ab63964162b5144bb567276a6675ec0a58c53a7e67589ff6d38183fe9ebb69e592abcaf0dd88d6be1713a6991b075f3257698e82d9af75d5ecbf1402e980eed40cda1aebdbc5f335a8ac8c957d89dc35b2d89671c798f3cb74c19ff16836f1733cdeebf3a53bcc455b1177bbf844ad1b01cd6af5fb3b452f9ff2c914fb5a7772dbd58542f26361c928da8b3f316aabd53174a27dc58ef48e96ec1b7f28c16da23d3247a65215518b391c43b3cc395c5da0e877bf35abd04ed1a337a4bec71ae9e9b1cf09f36e13cad09a3fb10588c7effe5f82a0673614d8357fef123982d065f199c357eb12f471b83bb596212a79555fb2da3961510ee5ecf062449460aaabd1b3bbbd48a05a706c65dac7e6b3a57f06c47322bea20d9dc0c53e8ebf1c4e95d836cf7532994bbadee5917434ee19decbe3682d060d25a399414206b4ee83a217d3d9)))))
(br 117
(pk 6 29 0x168a80515de5dfae9d19125b8b8daa77d5985734774c7d407555ab6449ebf3bdd6c22e053afce7f7969e51eb95e7fb16a909ebbb98bb8aa9c35ea5a4fdf)
(br 107
(pk 6 19 0x5f34c9f5e2bc4ee2d5bfed2d2672da317a904bae9ebee29ab90c728b5eacaaaddc11d55a7b3e706c6636bd5246b053642cbff2c7)
(br 145
(pk 6 27 0xef6e1d8e32e49367e9f7bfc4b67799e750060db58bf3a2ff6977eba624eeffa8dcbb81d6ac5de8e6fb99d7a1452bcbbc121efca59afb)
(br 118
(br 190
(pk 5 13 0x3e65dd0361dfb8805661cacf53badf5de2af119e317)
(br 86
(pk 6 20 0x4971ef8725b53b0a09bacc9e15a71ca7b8c543ebb679bf3ae671770b768ca88491c862ffa0bcf0d06b3f9895e22e75)
(br 158
(pk 7 26 0xaf7af6973d344a6b2d3c5b8b4c4abb20dfc5d7fbbac0a7abb4a9dad975814338ed5aef02e10b6bd3cc7d01aef18f543af7a4648b02bce455af3c6ced6cf07019deb5ed933124ed9d2b37d842c5f2e158e39daf19758b924548addc748ec2ab1671cc49e15c180a3130bb7e676ef8e9251078f65030386eed1d93d0dc1dbe0ecac0abad312baecf)
(pk 9 23 0xbd86eda33cb516d5a81f9c8b3becce323f0cc3d3595e39225c7da59e382c4495335682d24e377b0beb3618d6fa5b38d25a744af76b706d9a24779c19d450c16ffae972ebebb525defa331a8aae81433e351ec97c2e38be31e7065ec1b24307a7b27def8602abd8e7d0b0d4192487764ce2a6bf9824c7afa4a12c4bfe9e87a430dbfe19e9aebd26b365766b456765f11164bf9c2a5d1a12e18e90b51a49e9a206e196545dff4f387b0e04400fb8bac86d3f86b6b3b21998a9ad1612b6411d35b5da6bb302cfbe741acddaebe22da7068353d0d4eeb4db0924ed3b49e32495d1d30ef52a758d8924de3163f363948daba1b3a5acc21af5ef59834925346f43819df9a758b5da9b79d0d66eb3b735460b5396c73b2539da5675a7be0fbcff4ff1c1d28fd324e19b3de7d4b33c2d999c56bd174d36752fa8ae53f5db1cc90dbf8b7fd4314e857b54e98bad549ecd2b))))
(pk 9 24 0x37dba28cbdfb5ea22b75f8df7cedf527af541cfd2fa591af0068b4ca292638d8b914d6f717657d80e90aaa783d33d2d50f19bdfb6d5a3d6532c51924916bf860b02af65f86e33b10c95ff557df993f657d53757d7c62edefd6a35eaa9938f7d4512501af61bb991a92c07280d7b51a0a7925a654f9dd2c5ea2e2ad325925758f422fdb4552b4dbcf27814b6823ba1cf314d157b544ddcb7f7c617d97a9240241c56b0909311f96b25b9cc1682768df8c18c50eeb7ec2b4ce5abb3ce32df76980478a9ea68775a92d91178dff19e5b4382db3eb5e3ef8d74ca33b56ed2d55698a3052caa96b7248bbe36cf59502d86bb5ed9fb1915248bd1cfb0ce1c7a99a297cb4f5d97dd7aa8bf424396c316970ef471b906ab2594be7df5907515c8a854c96c5c2fefda2495edd1eae555b2322a37053ef2a84b9f517d42a3ae9b924bd9f7fe7))))))))
(br 134
(br 112
(br 186
(pk 8 28 0xaa1aa749167f2b947fa0d65aa5a3ac5be8af4828ec9ca625428fd245beac16a46a7cc5a2b60ea71abd582cb22263d091b4e905ca947052d7ddd176f6665edfcd286432ead4165ac4b53722a1d1eba268a50e74965256254f75767642af9fce28184f37435b507151bc6f7245fa37f13c70bc83b825b69ca13a4226902266a149284bdd3a1c381ca1156f75d0d80e5f584a29ead1ea6cfe4d13ff8ce332737d91e2f845f0768e32c65f4ae0b2d3421b4f2e4b60b5080e35caea3b0b2764fa72ec32eac97617379e60b70b924fe36af4b51662b2229b427d81c8f0ea180b47410dd7d554e829e7d91e5cde292a478add89750cc4f38a062eba1c56916e25c445e577)
(pk 9 33 0x1bef11ec1be34a81de4ca51987b8f3adade241b27e9f61cb63cf28ad3ef231d0e070cc73cf329c8adb481de80dd6368470da3ceb47b8fc5969c95c4e60ce01eda1a51622c03f5c193659fc6a549d914d6e158cbddb3ff16d327c4a9c4ea5095b4ab36569d59e2a012242c36b103db68e2f75c50fc4a13d659e34eb0ad182d0cf650baf64588935d836442a69323cff193c7ff0674c49a0085685f50d3602c02695b48b295ff1c764a71578c288749437fc64dfac7becb9d1c372c954be5bee509526a0d0e01f7d0d0a7322d31194f28ee3158339baee01c3315a62f726e12e9544f61439bbeb5b771bbf5a1896793aabb87c9b010ddd8e9080467b5cf95562c51eaa1c714340ee227cddac4718fe8df5d61d9c587cbe27ad199b89e073fe5eda5aa1d68eced16076e89f8e2b2a057ad3f4787c66c7e8743134074f0754637965753e1651c33cb880ac504b6bb147829e42f595398aa550b3ec20daee67ec06654dddf4b40e458ac7fed7133c14fc9f85ae50d0a7b18e07b17b8f70b5b6d200e332a45a083bc96d222e0cfe51d061c33e2c15e3d50cc3d2cfb68b56c85ba8761238ec9d4b3d772cf5b466877fd0dccdc47e4f7897))
(br 100
(br 113
(pk 9 34 0x1f773d9504924f7b91eae784ca96ac49e49922b1350a736ca1a067ffefc40dea95006639524ad27fba68d744a893deade913415183ab9e79e4965de113d833a6278b2fbbd54d61538df871a125cff9a28d392a3774f0e29f198d776a05538892b7b171b4308ea2f1747050b65f6ed585eebd676e67197ab294dd4e23a73ed593dde78aae4724b20cef16bf4593e324c911ee783381fd95023e48994565694ab7e3ecac3bdc28fcb29cf2fa2bdc26713c524a3a067fef64974d7b84ca50e98ef12adcf2e113efe62ae4d3811f25161e6b9ebf2ac7248ab78aab516f89a5284ca68adee2f910f40f9575bc49e9f1461b47372ffed3e5aeb5a5788d847538551606e8feac28fcf577ec74a69d64d2ff7cd92fe6373c5edeaefc34b554a6bdd427220da94f15cfc93272a89a4c92485dbbec6b5f32609e256b6a0543655fa2bf97b29c7c24d312e7e4a8efb83)
(br 115
(pk 8 37 0x1137eb88470934c5eebb6c86886b5365951bde8e398e79bb7c06d6d9fd89a0df796acadff28e1e84c7da7b596659750d705b1fa6cae5ac21adf00bd3421a62823a842eb28b37d6ac2c950a8d7bbbe8e3507e8c2626a8514ea75651867420b7fd161cd983096b4d2f72cb690c57241e8eb88f7590f5768316aab5a3d3ef29b7783a2e3a8d6c8b4a81e95a195dbe6c85469bef659ebf55431529a2b6f8b764aeeff16478d68f5959b1d0dd682a5a9e1a0d83ac21a1efd95d95be534568b911b86af62e6b7f1242e1afb0f966cc498f6fb094a8774a1598ea3555949e866edf2fd641627acc5926d1c1a6fde5ad95c427d0b08b8a5bf0742f95916f9a4bb07e21d427f60ec3d95b9856a682dbe26bdd9143b64b42b31093eb)
(br 111
(pk 9 36 0x3edf68e8aeb1728f843108e86ca4f28f4367ade576384d117794d28fb20ce3dbc424d7b1b2bf2a27b5bdd741bde0b2e7083b73284f58bdcf6fba6b8e97e2e535b21a1175af6126e3a0d0e275c4a2bb5fb6d2ba86c971d3ec112b6acc9efb9eb7992eb3dbc43df4dff81b19f6adbe7984c71557795949bbc22595ed1635a0912b9e5d1eba7fc3a15e16385f28d636fe2d8b293ff807256d77be698a84afdeac8b2cf8b1758fefc8f6e7847135f64f364697eb222facba4f8a09db16c917f47778aa9d55f35e89e710b5a51aecadf5093f9a42a0d8e6857f16f65472e2cb1f9254645bdd050dbe9e55656b2dbb486a4d01657ecc73d5ab9fd8fd0df7744f3d5916592e890d86bc0db491edb51e7dddacf7c235934bf7f23dfb55fa358ab70e2cab9e0b0be3f2ca3c4d6fbefbc7f22de2262b9f67844a7279334adab56778f9162f42469ee2e269cdbef16ef5cf07436d395b726ccba51ef651c6c5ff565d34892ba261acc4a39732ae8a84de2dead6946971d5bd318f46b94745b7de25345791)
(pk 8 25 0x2f60b2cbec6457c2f49b83757bf1b15c4d42a38aebecaa74f90e28a98725766b06f1dde49224bf8278e50f86c6917598f34fc89f719373d6b924b66e5c9cf373d94983b7e2ec4898a5752cd367160b7d2bdc4eb651b1ad13863c599ef92cadf2948f2bd91a5ff37c4d7eb8bed84dcd78e3ae250c56bf1ab7c8ab3bacaa7bb3ea0cea4b794fa0966dd55be8a0ef788ac22eaec7a106a5e1dfc20e3c362e3509827d6828750c34f))))
(br 123
(pk 0 0 0x0)
(br 98
(pk 9 33 0x5d0308a7d0c5ff6a3eb49d7162bcfdb29b43b27bcba094af2c74fbed84ea7dcbba00e713532d521de9557c574f9749f2eb4eabd156921697bc5c92a4c6be596b731eec574f3bc29dfdba490d6c9727aaadaa4c6a9b371afca180e755ea063620dd4fb690dae7b0b8d0c4d7daa9b93d035b41b1b4716d5a1af7822692eba9ac156fe1b81bd22eb9e590d966640d258e5cf613fae9ac925abe3eb729d27c8ae5cfef15e48b6c319dec79744b733f7a7c66c71a88b497a423839fda9ac2e6ba06b693f92df2f97f942edc5b54fa9e875e964a82b0328e4f2496a5296d4494ac9dfcccbee47ecac9031cf0045fb99702215731b13434166e494f0baff653d0937f9613edb85725b56c81fbad06b2cfe167dcab5f3deec5506ca38d81fcd9481971f63fc90373509ef055deb2ea134e3a120e98e94af75db4e5249a8d3d05a8e75f12fcd40bbd1de0b24952949f0e01d0d4f5f71ea3a1e84be61245cab65f634f62c26f8b0bcdd05)
(pk 8 25 0x2a9e542d67881ee7a6c03e3bc58d2bd0de5b26af79626677fb86ebef7eb2fd7714238af942c7ef0584708a7a1b5e8ccbbafc92545cb10da22c685ee2e9e1563e53bfe9f60f5b237956e46b49057acdccde4a68d714fe0a63dd2c49ef56f18632d89d25dce2d42f21bdfaf8bf6d4a1056c8b3c35f4bbedde36977861effe7885414eb02a18690ceac02be5cbc6c46efee762d63910396265ef38973c9eb117c3d1c57211c5de5e21b655931e9c58dcf0b1f4b92585f6a7028add173fbc922efa9f53af42382c715dc918eaa892d973eda5c166e1c5777f57)))))
(br 158
(pk 9 33 0x1b879c9742bdffbdc664597ebcffd89deae0b658c95613ffa83d43028dd249e2e31c9edd583d6502d7994abfe2f5ef7ecb3257e1412bf8c5facb102aa93d0cbfbd9048bcaa1110f65c9c68e7aac5eec709343d540a093555d6e5888a19fcb6cb2bcf81e8148b0745e7f5d1720aef22cfec75e97bfb249d7435e2e5fbce056eac8b059fd945fd43dcf9a4a35d75a1e5297fff1951d05545f64fb432bada2ec72f8b9eb192da0aebdc5d84b2ef1baf9d62f62a1bf3ce33110bec8b1cbea1bf58ba24b64b7bb650deaba5e21e1177b8d26f54b4a15d0d6ab11a51433a1bf22dfc3214adfed12c25b25a8e1cacf7baab6449f695e4502a1b1cd64f770e9c5b9fec8af7d5962e638af595f424fab80a9e0b62fbfd5922e4f77a15cd89c5aaaf7b40e1ef4677a7c8b5e6edfb15e81c9e572be186e07eb1a4febaf39e73fb2a2e0c3ad5d5f7e03a8e0117b756df6561044c83d41bec969f76f9)
(br 123
(pk 0 0 0x0)
(br 94
(br 117
(br 186
(pk 7 31 0x38d12b56ba9cf198476139acc36ef2db8ebc58ea2b15e9490727973bdd65af8e2941598bc4a5b517dc4a8d14dca883a8f913dfc2eeb27b8d7b148cca8078a1af6629b11c5bfaefd1bbadac3f94ac5dfcce9fbec2e5424cd6374f576f9f5969ce34fd8e1ae5e52173d8a6cdbe452a71a75b2254fd36fb20e372feb228aab905769e44debed5)
(pk 9 27 0x77d0915c4f1ac6cc58e363a6d8b79e13e2a8c23acc3677aca9de53efa0737cdf79a74498b3f7d8e352ca297cfe57614fa75552763ed3d4a149577b1c965f3f95d5599898fdda4e3cd2294a4f1c9f5cc337bd62192a17a94e3ab31128e61b18aec731d9a73559867437ac5986897f6621900bcf47a52aed9a9f53bede6294f2a8b7cc7ec49bacb78ec799284cf319d1f731570d7f746dc2cf896e47a9e733cc3555a9a0a8d036aa7c6636732959a0bd91136785905bb5199780eb3044aeef358cd664f5f3ed8b8ebc471b99d54ce39fe6283372e5cb8e84ec397da9d710b6dc555a28cfb3d450613b660e9d6d2a7e338c97d40b05e5da1384024f5134e46bd4fa1ba032ad563a54a33142507359705fc6572d8ab406cd7d8cd14316551d905f4e6c42b4669ca2bd5bbc2e62551519548697ce92e5ab0e9a733a2c4ad19571d4e0720eb96fb2bec6ee3444f7b75f5c42393d7aed467bd5f4aa1b5227d9ea70d70b06e8c03999217f3bc1b35cbcc7ba39e377d17133bbdc61b540d5f9d061207a30b681eabeb59f6e9f61b94b3cbde67b))
(br 119
(pk 8 26 0x9cf1170f04703fe7b5425d54dcfb741a71ad29b9c7364ceda44aeb7db3bfa9f3ee69310df70680e0b5faf6ed1bc1a4cbdaa3faf6a61a28dcba357f5545657abbf1cd62a3260bdb54f5d286651b89d81c2e44cf434ffda5d649e6e7fed2831bb89306b94b1cba19ccf75e5eefb3fdf871afcb86a9da637143cc7f759101ce21bbf7a85e50e73d662ced28cf2954237015fef97498affbc3e3db7cc9014e7a8c7fedf55f044bf869e0ddcb653a01372e9b53b4551837f545be4f0d41a7abd3ec34f992bd5f8546eaa9c1a6e8b0cc2ec47786c3eca389e6893d335899549e6f4877455666b1fd62a76be5c7fa709373)
(br 113
(br 222
(pk 8 22 0x1a332aed3982a9f38d3b455194ed153f54f19e85e848dc31af3e7be3fabd361a6e16b0f16a5cd635a761b2bcff3d0473337eab2fe2a93eb036bef457d3ba219866a1452f789ad7bf487a794ec5f2ef1862d7ac6f7da0aaa6c36dc52c51b999568dea1af122fd3bd3f94869ebd0473f97fde875e6121537552a86def43c6804713ac36336c919e7c1b0caaeb52855f7d477fd35afd05db44c7bd27a0e0bbf8ccbf2a1849fdde2b424bfc897c0752329160b038a67c01af22f7bb46e5e7f3b1687f4fa292a0b073fbd957a758bcf8d3424c069e13e5e5f15a11fd488bef13fb4161787a7277a19fcef5f87905362f3f9076576a1b094adf3ed79429ef55577f7b)
(pk 9 26 0xd9321a592f1beb5ef35a0cfe86ed034ab093d4e6e52578a9b9995e15ebef0a25e6635680ddef26a3a2fd0e3fa654a32ca52804a6b8c67a76e2df7aa9c347cef05e9c9ace670e93a5f77af58ea21ca7ee32de64fe4fb7292e13dbb0b65eadf50f685e1d9e02f7d33426cf006909ad360ad09a31427bdba0c1d76a18a55224cbd436c8d70e26aed779ae1e0472f170d6c9070930f95f120ff7d51be434f3dbd40e9de65542b42bd7d22c8b0c644f70f1a377aba513c2c1a01c2a72a9bb2542bd08efab92cf5245974d81c2e172f27a1abdda178937317bb89e294bc5ef4665f2abfa9c4ffa3a5399cbbbcf627a0e2c97c66ef57bea3397b0d4655155cb70b9baa9d693b2942aaa839951fc31297bd953867eaf6ab2e49e3da8d4e9b0fef8892eaad4fea73384afaa34fd078ce7844f57bbd12c2f50cc67e82cef867693c5db9e2fea721e2f544ea7bd5076f8f5b8af55585f6eb4ff8cc2e78fc0ffaa9c5d2127d1bf))
(pk 9 25 0x5c4ba3d3a56d205d10936f99a34c3cce6399279eb5e32891db756c7e3b28fc28ffe82cf316b7af53355e5b15df164e4df03afb3cf8e7c9f0d3df6c596da3851f8b86d138f99c1da785c9e1afb331546d757b6b17b2e32a768f5124d7af52da8b7c1b1a4f28b1fabf018a239e1b5e8d26637f01f338b8ba54ec36f30f9b0f62f7d6d6c8b9693a54ee8f6d4cd53b4fbacb64f578a893075d575f84ebfa5c4b97b7dd93e95301be8d1857cb49d22a9f1938b6cc537d55fcaa9fa7331147d454865d4e47a9edf334685dbe1ab6acdaa6fa7d363cd4d1706ec96cc864fe5eee2f773d5ad49e5b5ab1b7a9b3e2df0e56c5899cb57496dc93613d50fbcfb0ec2b568e411ed54bb6b864699bf64fa94c93349d8b79db51dfe2d558939885dad167d06689cd2dbf4b9f7cabd1e95e9ea73089302df6e67074ab9855e32cf15b9414d9ccb88380d3c5a836544710f4671cd3ebc11d5e7b05ca3fc230d56b28f14fab6aa513cbe66454c56c4f8f47d05f196d5e0a3f2f448b19a1a2895217da7f9a61df016efba2bea61a7bf))))
(br 70
(pk 7 27 0x7f788f6b4a01398d71c5da3d25a5c76f84751ffc6b63a1ef481dde14bff5780e9f2bdec2f4e08efe59b15d3feea7abfb7c6bb3b7a49e19e5f258e0cef998eaec74d7f126b4a0101d7585031976c781c63f25762aef01c2d0c56cb)
(br 66
(pk 7 27 0x2d51ef7625eebcdf57326caeb6cdfad287562382d8e2cfa3bd56d2b933b83899c3fbe0b75950b71fdc2b362e05ac7bc77efbec362a2efa11c6b8f6578f59a92f6eb15172677bbbceb0b89639d744e678f6515b7d4a9dadabd1ecaf313ee18267dfb1171a5f61cf1c4e96cbbd3147a1a7b0f167a76db963691675)
(br 117
(pk 5 14 0x4f2db1f678da935e8cc684d4f2fcd2b78578eae9cf7df627d3b)
(br 74
(pk 5 17 0x1ff59e126431acae30554abce9454f611ed0f1582cbcb3573f8da6ef5)
(br 92
(pk 5 19 0x23d3edf5263a5115ab912a8cb2cd19bb564a7c87be36c73f855f906ef4be43bb)
(br 62
(pk 8 31 0x7fc35ec5035b44f97dd28c8622e730dbdd9a59c751bb4168aa4e969c83d4c413df455a2d0ffc4d358767ffc45c693edddd6f3fe22ba7fe62c753b09f62f2ced3d0d455da229dfa39162b27cb1aa2efa7982c649e1bff2c7edc1c393ff424eee7a8bdee2f8e389642216ac62b9584bddb4b7d558b89bffa39479887fc62a21b47059931a5c1d6235c7bd391d28bb9a92cc18dca89e61a49d87df6111c531aeac17734585cac3eb357bfb3eec5e2da549ffed55587259224a51358e49dbe8348fd759ada4e7473fe22bd3bbb08ac8b4fbd494e95a05ec5ee1adf0d5b8ab62f7518c59da9c2f3e6b06ccc6fd8a1e4f1c4d7e392f20ddd15a2966be0f48b4c4e95734e42dab42382db4acdcff27a84ac439eaadbe79bc68ea5ea6b1743d925bcac8b2cd5ca1bb1ed33857739d)
(br 113
(pk 7 23 0x17f59b91d1a54eed5551ae53eb21f09e54cda72f493fda9ccfead3617b593e6ba235bedead4e4ff5a39973bcb4f9f6a9ce62a3d58dfff3cc6681a79eaf7c1a99bd2147eb28a5f17a9c3d2bc3419c545ea7349125d3f7b43)
(br 206
(pk 3 5 0x5fad6ea12ffbd469)
(br 210
(pk 5 18 0x44ad5fa194d06d4a011bce95e24f12b985a5d72f29b12e15c5766ef555)
(br 190
(pk 7 23 0xb85c622578933817f794a7f2eb89756d2ecaba18ba531d1a933897eaf5e41b4796f0b4f5e2a76f21265fa38a5fb2187a3ebb57b82c550f45b24a53d4ee693b3f6643df2bdf454d390d82c5c66b46f09324ec9e253a5134fbff81eefafcffd60a97d911e97b34554e17e178bd24c77cff425986bde77fd326e3a0f58ea72f8e21b0937fdd6bf57)
(pk 9 33 0x4fd9a3466a75dbcf61897ab29504899f512d8aabcfb17d9a34a52bf0bc817de358f0a8eacbe9f57bddc24a541d14fbc60dbaa77473706834367d855c3f6cd151b8087e25da76b454e0e3312eb7f99d4e3516dfbff9498e47996db3c4ecbd912024b0a88ea71abb51d37c49931b31a37ffe1cb4e4693ad86fc26d1112259a41c557d48fa374ecfbc74728e9f459ff0ed85c6ca1f78a9d858bf3d5a77ada40c0ed7fe3698ad1aea13ff754d1c1b5f93fdeedfa765e9eaf70c0dfbda975be8d55f472677091ac7251e3d0d6a9db2a0bc515ee9e8d298af46f8d91e858cc8b617ba2abcdd31064effefabdabc8ba3b296c6c1698ad1f6ccd2a767497a784f8ff8a31a0e53ecf073b255c1c4d0eadac37b3efd4a7b4722c874ede2b469e3a5511f6d1afe0cf58a86adc661f5397de28aba9b47b8dcff284967899cca95573fd3af2340e2bdb6ad08e5abd27f7b9d29e127921da3453f7bb5c750d6a7ecdff137d40a56dca75d61f0d8903143ff8e56f788d2a7629a2b8b83b8cb9921fcb57a726dac70d9d2d97593d0d5c16b696c89aafb3dc6ff8e2a11a13b5396755e2b79314f2ccd229e3b0f))))))))))))))))
(br 90
(br 192
(br 134
(br 118
(pk 7 27 0x21d509e4d0dcaf8ce7bb5131cc955685dd4355753f0fbbd05214da58a3aee5ce3ff8bb928b7b2279ce3906fc89e0abb5dde90da85de17f21736972643e1abac720ad4f5661cb65fff11e20af302b321772fee9ea2bcf0f82b98bba84dd66736ca8948b952ad38ddb26f16ac569f9cde4c72a750bcbbcf3df)
(br 100
(pk 9 34 0x39e28cbdc26a7612fa19fd445dbbcbe93db2735096de2452792df4b6f12509eb94fc4d0f8cdf94d15a6c6f308ced2df512bb4f9d23663a4d2f96c6d5999343df86f010da541c972f76acbfb10daa69fdb8337eb394d15aea28337e25649a42726bb5d3fac7dc4d4fb98dc6826d9ffe12ec8b3dff35872269e74745058f3121a38ba7ca3f927d071aec43e325f2ddf856027f6eba37b9c6b2fc12b73cc3e7373a949bf230936a8ab059e9a330aabcbfae97f4237617b9661f1b378b36e545a5268d6e69e676bf2ff0c510373a39471ad9f10513d7f041b099ce269e6f15fa7d0de5438e2e8a9067df4a6bcf788e4090987cb61a1262da1a0812b3ce7ff8c9036e40cac4ffbbc49a6539f6429be4c56269b8ec26d505dce6f3cc1763b71cff4fea120cf93e64010e2d8e6476c93484d67f4facee674839d958873337f8dc4c5cf3f5882cb67f50af4c9ae87d7f9ce254e41170fe10da6e7f588998467280a6502549af4773faf6bac73a5626e9f2efbee1739c27754820170b74f936fd6813c153edd8ebaca2abfd122550a6ce659fdc35b2f20ce3913d7e73794de119df)
(pk 9 42 0x2293efdee748cd3d5ab5ec6bb7cbb2a0a78c31bc78a7e012d2837fc166c1ba38f31f4fb75126f089af1673805060b4f487a7ad5a7e2a3bb6487f8d992c3ea3987dcb5aa735e90f2fcaa6dde37b09fd73dbe642cd3c15ef95054e02f95d00df893cb49d22adde1c866edf9fc14bbee15ec9761bfea7078828e5474379bf7fc3e6f0e674a1e0aa38ab39372670e4650773d04b85a9e22a32bbbf6faa955d42573bc582b64da1281567a8e26876379ce34053faee4117a1014554f621bdcf27ec555a88f1053fa08450345b3398a8b18a34cbf2a3af887881c51b0505a7aca02bf97e0189ee6ba8683673caa9cd945cbb86be8de28aa8ef159cfea7508dad627eaa9c5cf2343e4f6540c55677baf50c6d5dc71eefb7e81a8b0a9c4d2069e825fe52fea869f135b7c7782b0c537c69e65f59d693f9213)))
(br 146
(br 165
(pk 8 28 0x3fb28de08fee758a1be9120a59f7f80b7200d51715f02d08a55ff84eff7872c724b4ea32ce382f204f072c583d0932d5c9cebfd22309c26e30eaacc1dee1265a79a2c82329fb8ad70fbef19f5fc2671829c68b2ff866ef7025912d3cce7b68dab31589df708f34fe327558b2c9b4596372c899af73b93bf414bc60a5f63ae47743198731c3ea3aec265a548979b3399a230fc13c42d30f95758e5f24ed471b4b41e8aceab39f20aedcee77e2e21f875c8146d11ada45ad75115872ce57feca0dff)
(pk 9 30 0x225761f00a7e48d5872da88adeecd1984d477fd66fa57a2b7c87bb1d6ccef588d966542b96330537ccb5ff20a956c67f1c04eaefbc5926d024877943c0a9b025ee3684d9affbebf8be056487c095a6f856df02c18d27543bca626390fefd9bf7e7fe89197e5ccc41feff8d96f76397ebe368717627f029ad031b6e25ab364506188de2b2ecfeb100b6746872fb2ccb82c924342119ff1caf5a2f7061bdf7ea942caaf0489882923e7085faf4fd46c71bceacb152d098cb196fc384c4643dbf461fe63f486b45a71c6daa509583cf7eab9c2f9acb98782b1d6b969d4fa46908da130fb7274a1dfbb00afbdf0cfd0ce4504bfc2509ce0b64899284650a45f4123ec7abbf707d255ff070cfec93cc3921baffcbf39c3e82257d8ad1c245f6fad1fbdc3e739d45416cd3caa2e4170a85f5929b6c87dff096eaf595e69c0fabcc867627f39d7ef71ab2d943fd982b7d8e86909ff5f4173))
(br 153
(pk 5 17 0x6d7976dc162b610153d541b3659e8e7993fd939a08a6c5144f5aa1)
(br 154
(pk 8 27 0x4919ae6af51c5ed5e73322b2dad2795e0a6fe57d2afdbcdf9d45f99ef2ffc5ff0d0056b1a9b3abbd66a2494c4e6bf799421ab3c85d71fcbb3ccbb17fcdf814ea90813964868e51ecc34bda4a1b3451fcf5c49b1162538eefaf0150d444afb4f05fcd58a3d4855fbe4f5a017fecdfa7ffc5b8b182f127c73124bf8f0efb967571803664886f58d1c4173ca7fd6c78ffce69e1e3965b316e013e30cfe51de2ffbc9bbceae35feb696a13cb5125b336639d9c6f35b650e0a55651a63f975cb8b547084dc09431bcfe4959d7e299897fbeb68df35c6b128fe44c5f4fa2c3a09e6893729524fedf5c96c9e10bed0cc9b102128aee1dbbc4ff5e438289f942af88161cdc68daf21351cb577)
(br 98
(pk 5 11 0x49198abd22b4dbcf4513cf359c27add6ac8c39bbaf7b89ee66b)
(br 158
(br 92
(pk 7 28 0x5aaa2e0a45afc4d3cc57e2bb19949d899608922665c71ffa692c49a25f10c8c6a9faec96490d1353c542eeadf08ebca25e979f21bae7f63abc333e5f413af93cfd9e44d4fa0d049e45933a8b7cbeaf7d8af080adc77)
(br 116
(pk 9 26 0x5575c66df44b2ecafe196dc6268adf65a2abcc33596d6bb7d95c62696ac414f2e6a265ef38c0a3dc972b090e2499c26a2872ffc980125515d94aff9cc31191b2cf24b8d6baed85453139ce8aab5758e528cdd70284f64f14b12d54acb8fb8619968bac4e626a4b7e8424dd8bb71d71282a186bed4282491353c64db2a12a2190dbbcf7b894551287bb31dd7a113c0b844599836b486fe71d108bb235c65a3343aea894d5fb0bdd24e6f35e1bd78832a82f18dad70d2b65fef8735fe18a375ff9e37a22d9b522c8b9221924e6f33a4ee11b545f107267a78f0df9075129adf2530bc9938ef41d2f1aaa6c937e328330f95150bde1c6fae57e9e89a556e2b517b92ebd498d57a332d4309be7ec193c76e32fb028cca836f25cfb578769094acb17c24feaa190ff6052a8bd8b22df51d737e45a8d44c264c75a2a79e31ca20e18aa88acb624fb89afbd99f)
(pk 8 30 0x2795b657f769f2d6bce632ca27bf924dd7a8aef2fe3a7a3ceaaecfe0b6cbae26a8c34bb824f0af87108ca7c16c4c76b0d69e5cb15db649641d12df35bae2b24a7e84179fcb1c605085120b459f19510d27a85d765b2952ffc85c82aa508b86665a4b657536250d057932dbc89f54c946328aa286dc2196c925d12a6bc92d44642f8ebb39fbf5c2e6f7e0cdb934a17f0ef3e6575cfe8605c2fbf13dd5e8a4f0ed85b2269bad0f186df1517d93712a293e8e13)))
(pk 7 25 0xa68c8db8b1d62f73671f82d9c9e5248c239b452d1ba7864a9768a7e66bcd541a3249dad767279a8dd8652d844366d50d8378def24a7e5a0da1278b3d7953cc7258bbc55cc1927edc8d213cc929b792b)))))))
(br 134
(br 100
(br 94
(pk 6 21 0x6b059fd7b6f8379ce3bb9eed4dab2245748c828d46edf516519bc5950a87a35bcf0d2b9e2e4fb131d3fbc5812c8cf770157b3f9dc749ac032d5ac442016a93d7c6f0de2c7)
(br 113
(pk 7 23 0x2aa7410da0b9d67650c9563a935e977b84c248b8d8c9bbdc142ea186508931fd858ecaa709bdd05737624b7cb43495430bbfcf8c236c98a31b09b7d0585eea733cbe1a9475385776dd8ed30993c9a1fd3ec72d6b157bb4c9fe135261dcff0f284fe3e86820eef4ab94bf4242e3200d0c770293c493553bdd943254be137338e8e67e3ac781973fd5a8f91)
(br 111
(br 68
(pk 5 18 0xddee1d93574559505a6322eb9e58b1a56ac1cb261589da7cd3df)
(br 60
(pk 8 25 0x83549232a737150087234a73ce77b7b96dbddc2efe4f8bf4d591ffe8449c4ba73ecc2af2221a60e6d3671c399a8ee59ee7762d0e8e7baa9ff283b9ce5d9465c756ad91377d1ae8e1b709b3661082838b65159564dd84fec7f10dcb8ade7892861a6a9a63f853eb920e8aa2bd284a97b8e7f21aa914756dc92f3d3c9f50ef85e9c3ab37cd26163f79eb39e6fa25513769a7cd713cab2278b99e2c98e72acc873e98392aa71701708e71f5ab2120c82e51b)
(pk 9 27 0xb9e6e199c15eac3aba11afea08de2a7bbbcf05c7d7225132845f6432badf9f698360fbc1cee3e73dcf1b4425beb62cf565c43bc4bc6f6f72a8ff7bb84c66700855b72f6358d9c4df00ecdab1d8b1b108926e2ad85e25ede271413781b989281b535b2dfd32f69f8e26b7cdd3673cd278b4c24fd13079f50c493407109ba6c4b64d93b8ecda89ac8bb160ee6d78eb7bb81dcb9bb28a8d5421b1a591899cf12b4c173bd9d4e474ac9835c493b8d8cce2aa70989fee5ee08956769b9826bd9124c6d554287471162f7127759c558e5ee8e58b1ce89fa1c9074fd72825c897f1fdbb223f88eca4f151be397b593e66d3c5a27a68ec177268a26877c671ffdc894b0e4559cdbe261f31d8ee13134ab51cbdc36fdfe7cc940489ba627c4236a61359eaeff34895a686557be76a0969c83b3339307043470ef7b0d26d6444246ff4a1b855a8eed58ed971d20aca73dce4b1d86c425eef1606d4e6710971dd9b223e8dab9d754759d959125962dee2b00c1eb4d3ddc3f)))
(pk 9 29 0xab739d235434498572bb1d50f645e97ab09a7ebd87171555a25e91a9fdac10af96c3ab36b7119cd65c2e6e49f734c4d2daedee4912956005bb089ed69f8ab43656faed36d324bcaaa5859aa499f1d2b2669b983652996c91269885eefa69a785e84a9679b81632b569e008cf7913cb8def3c1d6457f96c55f5eeba77452cfa1652ce0da1d9e8a9f5565c264c819e698aed7124ae89aa111f83f006509912a2b9d1c36859284d9f477ab6765b26967268696b25ad596cbe13676dde79cd0dbe4d8b35c6f14cc1f4d3d3e59e64326fd5a10aabdb59cd3cb65f4f8c9b50ba2859fd746f738c064b50b9cd33778b5fecbf5470851473cf81de1aa2adf0d6e76fbcf69a79727d5527aec1de0307e2573bcf6cb7dddc4ff7224367ba1f66c7edf2ca8ed907e2506db8da69b9e0d70b996c804b2bb5cad773a8d36268268fe92e71bde2c7fa36e1af92362c6fb564d8844941c6e89b3076e644951cc83fb8fef7ca0ab0da0ec26b40ce9093848189a41ce935c3e5b7397fb29dc9fecad5d50767339d95e786bf95565ab3bc30047f7d7bb23ae402597931d644553641d66863bb765509cd7417141af5454663fb779134495b2bf105))))
(br 123
(pk 0 0 0x0)
(br 92
(pk 6 15 0x3c464c0f7e65583b0a885a6c7bb206e7015fcbb3bb64d6109fc55ae828ee335cf5eb1c6a6b698215a69109)
(br 111
(pk 7 22 0xf72ff5854e04a493bad31349eaa6e63acb0cb4cb2df65a066eabde0ab05c0ccbef14e410b9e9836540429f3f269de3bf8bb534ee9def57ee06e935d65e1051fa5f566a34c5eabdc554f94baef86085f36583d38b40c6a8ac26f3e651ddacaacb3262abe4f877a75cb7d843635c92357d78a06d337555ab7f)
(br 101
(pk 6 18 0xfe1cf0fe4b559c16aa43c3c2282f989ab3b4d253e2adde589775a51aedd7d1487c0d4e4fcb)
(br 97
(pk 6 22 0x1cfe237f8bbcc8acf1e30bf905431125c6951fba7d473fb7c3e82977b9d2df0063287aab151dcbf73cd626984ccbba093f428aa7)
(br 202
(pk 7 28 0xb3e100a6d91d715d876f9bbc1f801b5c3ea332d47364906d3d0352635c8e92c9e892dbe63ab8b84788d391fc863a35fc67edc4f32e2ad476a59f3f6e5427c5df05359f68e7301514cdee309fc15eedf2d4d63377aab5ebebccf9e22ac667f77a8e2a6b790b28f0c9f82a7)
(pk 9 31 0x171ce7f15674bbd462d70bdc073bc55e585465a5034fc48559df15565a4e977843c617a39771dfe2be12f09cd3e58b2ef3120f59d90779ee32cc37544a2a17f72fdcf2cc1bf13b836561ffc4f101c65a7553e5dd472d6190fbe4fb5838eeeaa062525acf66f7448ace6df791535977438a0a073f8af4e6f2672c1641df436d30f96a6b514fb7dde2a862f420d5253e2f054e17b12e78692067177bfb08d424c613172c55b37a493c2443f2dace92d279f10725587543de6cc0243de549f7a8d3eaac3e30951249691563600abee724a7de37b2e57721e5f8665bc4b9e34e77950ef4d887b9c8a211dfc6cc1f973d3776f1678958370c24cb9fc2452f18212a748296935af62ad47e81a641c022be2a551bc59e224dc24bf66819d25a415ff2ee03af6e3516fb2665e4562a3b71e4f351a1a066b51d76737bd98ef017e2861da58ee5e886cc4a3ffb8c80b54c347359758b7cbba9d0457281551c36f1643cab052e7d2635b3084dcb497735af62d57c5ae7659a4a282fe9a8e2fdca7e5a4bb9ac159da1be87d912957baa43b1410c926854e9e21cef6e5dc92322abdb225cf151b0da82fc51414fe2d7dd0405b1042f1a10bc30acf90eb1a70d34733))))))))
(br 146
(br 94
(br 222
(pk 9 28 0xe33dcba2455f5a76ac112d5b4d4f4d0bec807ea57fb22cdb5679b9c1987333fdd158e6b7891be6a1152f89e05fb284be6bb11ce172de527b340b962bdce35c55ab199557c52e59cddacd7b9555e9ef217a2ba029633eafcb84c21d293bca74bea02ae8896d2f575ad749d99dd8ae9b50156ad62cb4fb9ccb74bc5b8ec749ce012e70892766d4b16ca4f43c2100c74c322b2d74331b6543c21437ab7d2257b1cdd6ace6e307ed36102a9c4f738e7a16c97b2e57fd22d506cab7b8619e712bc5d5596c405015ceb60cccb7d05a66e052a2bc6c9e2ad6f10473286bd791821050d7474df02f6a733ac9735586bad9d64f17539b8defab1551b3ef885e84bd88963f3399d55f4dd9a82af6fb296de2aaedafe5880b95be8a73b0196391431fc4555bc4e95f5a42f8b948cf39bd594effac88a8b2d762bdd527ac461233ce69b2d8cd7a289727c176a8a172a75efbeceb17ce72edc7ff10be11222adff505f35c74238c25917d9ac364f58e53cfd3e97cfec735a9cb0aa6f0f35d886efe5d8fda32f345436ed57be9aee95f0dee77)
(br 230
(pk 9 23 0x1955e1f0ec648289199739cbb4f13eab3439fc4a5b89d7d98b172794b674cc76b2a88c4f2fd0a1e33c55de5aaab69bd43092d75a49eaa878557c5a86ee9316662d30cb995c269c9f55df3f4a109693a436236e373fc516ad48b5fd2b582be86ddaaf669ceaa4f17232922c71435b454d6f9a1f7a219755488ee7d30fa90c8b244b9069ca1ed08d8f54dc597aa9d7a8a057782c5dacc91b9711daad3007d46ef5324bb4f99d0f2457c175f450b9ddd3531633df595559eb5e35c10919cb4e9949f54e324f075cce353755237fb1076caef17e2b4c36790da92245115f7d06c1674e9afe2d5d09196ac096b34dd34734f6ca91ce5f17f98423a48aca2174d31ca86c2476b19e233e6690d2f2a47d5355fe946b27a87cf329bdd0e745aaf56569f88cb9af132956fa28cf35948553c33f54e508913f973715457daa77cb)
(pk 9 35 0x13c47ecaa144a18e21b24449d93d94365dd665bcdf466c7430152223f5096db19d1d6d8b13d744ed91da47f65bc542b11a7c991612665b8d4d1d2cc58445f4311fcf7709eeb9d00dd347f2343ca4f70ec3c4b8969e3b36910f1916191261756da7c983b00c04cf7701444da6249d49d98495a60edc6f3d92fb3fa7bb845e60ed4d5a42e1f80930fc4f05650ee75ee72727d2ac24cff3a50b89d948ca6d29f3a1eee67fbdca48c054ff1bb47b84997bfc194f25037c769c196d2ef085e4dd288fac2ea6bd48bb5613a6b296c476a22525a857b5d4488fca42f9afafb61437b85586bd4e7703b2ef26459e6255d84988fde4018eecb4119669635ee70146b1ce23639c9a7f3a8787cb4ac5b963c64ee143768a879af94d51bcf5a10a992445d81674dd3c53ac40b6b9d76a1aa94922a127dfe0149e73ce8a948dfa62c5e7d6d9df)))
(br 182
(pk 7 22 0x177662abc97072c5a757fb8c32b9da4ebf748a8c2b3e11d0a9c43eaa7f0bc9661e66523ea192da6cf3ba909f3ba6d91e70a7e5279a7caa2df9294f94585699b7679828602bf96958a1e028985391231b5b9c7426137a7ebb5c8d287ae812865a522351b74122d31509691bdb2c3a6e7)
(br 107
(pk 6 31 0xe714928425a4424ea73c491a621b1a78ebb1636bbdb212db477598e3a095a1143c12a2c77648da36a1129bab3c26f1509a60a0eec5f65f)
(br 190
(pk 8 27 0xed16b9c7d1d969d6e903e3abb47658897de33a029c5d34b496cea8d7144b8dde2af74d9dc3252b202c32e0bad292d200cea274bbe96943d4708e45ee09f3a36acb4f803b30574d17cee86e949d4fc11cff67d2da129c0a4a3bb85a099dd31664a2d9d02fa8e70b67402f21b66974fbb5f6ef0424a46645f6267d2bc26055397c6d7222a9f69bd6c403fc2325c4a00c593ba8426b12d2d34587734c94da29eb1680ef29750837e596cd1dc4ed9dada82b330c313fecafb11c74c956397cc24f5268aaf3a9acbef985cca8455661510bbc19de46d09d1cc9d85ff7659712aff2ee15c50401a85e50d76223c877ee0a38cee00fd44f61455d41046cdea3b8e21b58d39ce91)
(pk 8 39 0x12278b9dee5eff4a2aa41e8848558676763319e32114eb1c5aca5d3103cd6a0ef28a23f1df58420d6f605b69690a81684738989e5273ad5a7c37bd829695f1b877ebe0e1ddb22ebfc3bf1a296d4263a784cb49a4819694fbe9cec741737536282197d9697b881a44d21637278b46ecc3e6ba3b633aff55691797d09ae2051739d03368a5ee82b8bbc270e8e1d767ad3922931e29185250cfaeb659a5b5593eb966a28aaaa6db29d75ad5b8c6d278ec66ef59e2308e583b80fc0247c0fd3d3f5c9f4a9b005d28ec4a12d5658b3ec1f991bcbb05485b50b690064b11f9e682bb1bc4aa59fe7ce1e11738f3eb1559dce96da023f4db10dbc5e48da9691cf3a36fff221df0847ead3)))))
(br 153
(pk 0 0 0x0)
(br 222
(br 141
(pk 4 8 0x5dc1c9fe726877da426ad245bec4af5)
(br 86
(pk 4 13 0xb9190517f3d9e4975895e42140d3ed9)
(br 170
(pk 4 12 0x1b48a8cee53f74db3de4c56c67f38dad9)
(br 198
(pk 8 21 0x369e56955df74a46dce93cce62e9f098146f625233477545a56e442e6e33e22a9198edf4da18bbcb72d077e2b3824982d343e7589b836a478e00ca7221973b885c4a0fd461378abd9a4fc169ec8aaca5d773c4a11ad692c59d30e13779ccf12e57ad5b4096cfd28caf50992ee79954b90ff4266e36a7b9c3efdace27b28a4b9921db9d2ef6c97721d8fe46d73b3473488abadee77)
(br 48
(pk 7 30 0x74d0efb2268945cbf1d5d4124a850ddeaad379d9a039accd6e19f8c395e17084f1df13c7cef9adabb9e2b157acefa5bb2e77b9b2a685fac39c8d85a682535f611457bada6e5ff228ce921fe86a0549738e72e39de6ca1e92cf9dcfe237801e98dec4f2beaa2575acf911e5ce2359dd6c88249b641259e23368006e7af791bda6cd37df329537d22c7)
(br 135
(pk 7 25 0x322e664830e5c760ed2762ef1452ef08476b15fe86fd2bce36accb5cedc4a0252207f670916eb9190069b1bca77dd6d3079b9c7981f7c653f4db8c1fb656712b4cbdc38bbe8c89b5f17589b55844b777922faeb598efedeec230934652577a1eb3d12a26efb6f9a48b2315)
(br 78
(pk 6 19 0x10f0e75dfc48729c775839d7f9d3c8a91151cdbaaacdf5d35f32eef6c8abdda6b3b35be48bad684c2523)
(pk 9 31 0x13b26b08ac8b1a7cef70cf598684d92ee0e2527e3cc0566bae3df5191aeeb3291370842f3d144ad363a6d44da60924c39ad959c08dde3b63b7e1cc8f35ab1189265de6e52b3acfc478a851656668458ee714f731a65dc1728c223497a5de0ece794238201589669e5f2dadcfe0ec4ca72c76c8718769970d61dfc4b9259aaeac5687376cfd738172491a1f08deeb2fa0abc26d37d59c018eeb32e2dc372ffdf73c50d3e226966e7e42908c57bf9b943e2117a58e5f0ef9611e6a1beba423aac019e2a11b14aafb18769a2498af3bef9545f646d0ee45d98177480e10821f23b4f771b401a1ebbb9c1da44124b814dd77399be4fb3157d3ce6bad6769bde07c74737d0996deea3259b927623156338036566823b8bc987f4f5d2f96cfcb655ca13157d6692dee526e3b046b88144d5ca84a51d84deefae3f2f16534873774a25758ded359c9159fd81ccc92cb68a4f0996ac5255e6eca7888fe8bb0e0a651b55dc74a2e58b006af09be977f279369d34f13ba973877b375b4dee1cde3e750b35e4a5eed3759d2c0c21c7613258a83b4f297db8a249acca68ded3759d2fd84fdb8ca8cb6c75ae9b4150b9d9af769acca68ac6f75efacf91))))))))
(br 158
(br 116
(br 204
(pk 8 27 0x10d2424d085d754ab90bbbfdcb6c7f21262ae724495cb9c71a4935622d92d3e87b7c097f27db8e7aa27d255569ebda3de7cf52d9fcb8ac2f716f9ce43d5ca4f0015265b616fb74dcf9720abd5d7b88393f0d25e44a73509bfda43615c80549af496f7792ed115b27d4e3492dae402ef43cde7cb5628643c94167f2252c838dcac2bdf6cbdd7628c99f01d6ba2a1e4fe3e51253c875c894935443c0abac96ee7af)
(br 154
(pk 7 31 0x1e79fb7af0d37b2ffdf599c8741d9d82a846ba9303ffb2584feaa1e1098d77d92d447610b24f3c100f0f3c543144fb91bcdaf4645a5c057a6e8335a87a6dc6c70167edf27aede7ac41dbf9762e4f58b7de7c30149ad91b9760a50992065d476fdfe92192505c4a82fb6f803ab94e66157f9)
(br 48
(pk 8 23 0x79c4ecd3c1d140751cedf5af4fa88feab940a0b31d154466cbe22be8dd125717af9c7fdf3838af26f83f9d1594c79f1253c760f5be93b00524f1bcee9465eeb9aeac1782413df8fd5be32e0eb166f96b8ec9653572c6751a0ec9b4943e75560393d46df24ec031b3c1d5eaa58bb3e1c578537cf1a580d07cae89263c56e4f1bf6c3f587ad78373ec88e23b38c6492feaeadcc58b5d0935c7ec4244d)
(br 36
(pk 4 9 0xda98e69aac95a8fcda59322c019cd0f)
(br 88
(pk 0 0 0x0)
(br 240
(pk 4 6 0xe9c93a5d281594b163b)
(br 12
(pk 8 30 0x11595fd6ac9ea298b74d06ee8dcfe8a0507416aa04f9e1ceeea12a3b2221dd28b16ae1ec43a5ffecf3b980e269746caeb28ecc7f2a4c37af025540be7873cfd89a7321d9336a1a6063688490e052531d7407326e9a79dfc6d40dff07e6d3f67310907adf2c589a25b3c09d894d2a17ab22e3a038158eda5f67322d686cbf84da3f5d1d80e2b2d2783d0141f9288764d75c1dc755d592764f59ec2fb58b1081b8779ce90858ce8abfcf56cb2a2493b511b40a5ab3de740c76268adf673f10942124d39c3)
(pk 8 29 0xca21cdf8d91308be50289a2120fcbacab89bbae075582bed5e519924dd45b27f22c4d1b6ab5fe69116e903f108877696d4992df66e66aa103f2ab94666ea12c8a8bedc74278e21eebec26aa64d97a686d569fde20292de55e3a56ce52d79340c4d7da8ba4ca6d084766d25676a069e6cef992fb27ae8c9b876331a628534941f9cd7618e0e646af5509719b93c75b7ed02591552d3cb26ca707819b50da9b4e6f11d89a43ae24b4175a2b3b09b24b4fe75b2245b8d94265ab8993e9a3689a2baad7f884bed0fce0327ea13b749b527bce2490e825c9eed25dab06d764c8da21cbaaa193c93b19458423b575623f0cb8db2f5578da81bb44249f55b19d7fbed8562c26916730ede7026cf))))))))
(br 94
(pk 9 39 0x7779cbe9b12af53f4127aab64aa1f62908486c4ab77058dc8ec1faffc9f7326b76a892daf6baa361433f954ffe24b000dcb7278cc92633923a42df3c5b1fdc79fda1d8ae92c59f1617783f3fd7841eff633a4252bbd3631d2f94a9fa6caaab690f51bafe313f22252ed246f84b561673b7cab0e7458bbcee98b39c21612dae92d0cfee657a2b1c9f425caecf38ffd6bdbd2a4d8ef12c8fe6b5f6eef146ed67a744b840db7f513d2d7aba55ca44b0b996cf3fb8fe6422e5f506423a7ebb486c5c6b5d5e593cc4be2de959e04bb551bedee4b3ceddbebd96d45754289552bda07faa5fe3279cc83a27b4a512b0bd54232bd2d92d8e497baebc4b954fe32bd79c6127392cdc55de86ba7324a2829e72ef6f906d4108d91d6fba6af492fd2814be7382ec57b5d431778a84ff3e2f80e84524dd46737aa6d3fe20b3c6286a66fb7a436eb067c5fdbe5d7da09cfe47fca17de2cafb015544bd2332d924a8149e2fd89e3e7cb)
(pk 9 33 0x5b4ab949e279545c227775bd50f74d2d509d37099547756457cf1330996cb685ff1f5519ad542ec9abefb0d82a8ea12a047ca6e057f057d5d6abb2374b03b9f943056bac257232b3de783f5e80a5b25b0974db9c372a7fba02629058428e0ae77bae41f93d0f04fc7eb92cbd2cec56e7fb01d82aeaff7bae41fa8d1ecf71967c52cfeb015ac05332cf19277f1f56e374119a1ad06ebaf373bad2c2782bf9ccb9358097fa117dd6fb5151c0a1b67645ae9696c9ea12ad9af00a0a2ea35c47f2b2ff590b8ec7fa15ae9b79ee730f18e749d8b772175dc12ed2c73990cd6acd6e35b4b27f29a5f7507e19b3c3bfbf88de1e7b952840bb2730eeaf0ed715ab74d7cceac67259cd14afb3fd49e51eb2ed1d242f8dc67d6aaf15d616fba539877f77d8b1617bba517059ccb49e4b8627b08e2ffa6c546684172bfade2135d50b7c2bc25b25bdce623f3b9765527621a78a517db90709f58b826f9996c96aab7d9574eb2abfc73f707f67f68b20ed47679fceabb50877ed2d83f6ca8e26bad5e8a73a0f9)))
(br 182
(pk 9 26 0x124c81b7345f6b9f553fa1c19b06f776f4aa94a3d2dae43fe72ef1b719adebc07dadba6d7ac7e48a28ca1d895f0f098dd9ac896ddeaa375ff7505729b71a1c8c5a5ae2496cfd3eaaef297fcc96c3ec93519e74211ac4fecb27e8d369f906874c50dc482a14fd7f8cb4cb6bf08f30665dd9b1fd1d67699d2a4b4f352d371aeac250c04c2352d466efb15b50e35cc2be79f3b4fd78c9fd9636b71ae29241469d5ca6765b63a42e0e46730d196972bfde796c6f5d801e9d550942649117fd7b0b24d6733fcb49e63b9af8c0131fe159d926d31f286098e32923cc4c63f02b3b639fd86bcb4afb91ba4a096c3e131bda6a39f9852d3ccd4858eb5cb6198239646acd2699be93cf9dae50f3ceb64145ef2ff36847969f439ac21c8de95c8cce9238e6988d4985a60563af97f898470c2dc3c6ab90f9696102aff647135daa7ecb358ee132f8da65e3bf97124405a384f8dbf9)
(br 190
(pk 8 32 0x5abb48536b5d724b02977f47709ac5defbba094a012d99650465a037404cfd9447e2a28765fd2fa6c67853eb90b67c02994d9223b0ce52f9f7cefbb9e6b6323e3424f92eec65c24a0288e8c1f824fd893a0ec8dfc894917c92c38e194f09977d8f3a8e2d407e48e160147a5b66918e4ee97cb897d42b6acc217f588fa52a7a196c094fae97d68b4ee0ce84a572bacd00898fb4f8264966b77bc58f5e4161f21222eaf79ec7e5b5abb2589aff94b8d678ade4463bb093c4b67)
(br 98
(pk 0 0 0x0)
(br 136
(pk 7 26 0xaa1927c2ebe8a6e1f125fee30e4391812ef65126bcb8c303f0e9b12b3b4571b8eaadc4dc093233793fa17132bdf5685c14e3a2e0f994365579be13226d0dc372db1d055ee93f86527f4a3b1f5bb1c2619c6f0b928dcee3a52ccbc26441279fc9a06a41dfd8a1c88c8a9fb6706c3bdd8e92357bed6743099681455b691265d43c47b275)
(br 135
(pk 7 24 0x334cb625d2e333fa18cf2d23881542f3887b179fd2812bd6557e3bec6686798a170559c2f7477d80e45fe95696906ffa5a38df22d350ac5b2b88fe5fce51cda79cc78735815625d2e369b531c5caf66b1d9fd15f6f2aa45a1caa019d5a7fa543de7a9ff852c76ebdb3466d9433aa1ed3509fc3395ff42e87ae8152503)
(pk 9 36 0xbe0653c8c935e08dbe689e6e1b285246f719e6ef35fd32d8f84c750d8977b23bc8da6fa3b96945aa7dca58be973295e86054f1296caffa13456c81228f5e19ea12927f0cb453677096c85d0f291b2c76b5ec8bead70fb84a1eef3fb2cb40b14afb689f044fc7e578242664233690e2e9febc03a9432302426aad3f4117d33ec671c58b5564fecf9a79c6abdaff511aee311dda8d9287a1c21455c96a5b09b3b19897749fe6adaef28ebec7024b6bdf4866d176e6548853912d233b01624bb45e75da93eef9a5a96933b79ccca3c75b8fa670e33c6e211e7136b22a1f2c332951e84ced9705de412da1ebe79eda79c470c2db77f04d9ab39fc125c7646e7f2e372ce5b6c918be38056ecb4348f9ff843ad2b12921cbadcc98848d2c92446d2971d449336a7f77975a6713ce19d0c8c5a449ace3b829f2cd6e4f198de82a15b5de36922b15ed1caffb61285240dcab412d4d6fb43da75eef003c8af59648ffc927faa219491bca1e0ce2119b470490fb202542055a27aa96be819d068f94870cf909b09b9e765a3be924ba068b))))))))))))
(br 134
(br 100
(br 165
(br 146
(pk 6 23 0x1dff49eca5c955a7bac92ce6353dc2d8e2daa751cde6873655c1c7dd0eb16135bc8d555fd363f9e70419fd86152d6e5ec550f25b838d5e50d7584b19b2bd5615a1)
(pk 9 24 0xf704c786b38875615e67ba53d838d729c2d69377b23d1b5082d10bfaae116967ff991ff38f9c08ad47b1f2263dd9ee82357093bdac1f47fd0b6e872c7e82cb4e059aef48695eccc5a92248ae386f9b07119f3d0d1c2abfce7872ecfea3842ea066e8affca62da7508cd76263d24f4d9fcb2ef2ba986f8f0c9528fc4751be8450acad598298ef38838a54189511584cde570696b0f9fde2b4f73f9563f816cdb995e536f395c0a0eb1d0eb3198a667c377b5d9c792dee1301d058965513dd5c325404b7042cb4e37820853c6e1bc778b9a9cefba3223a65c2366c953c5244b51b6993b0af84a99ee59abc106ca386cd2f129e44b5d4e3365f1678b72e9b8d76b01289bd966531f4cf709a3b64bbde82c72d9ff0b738fb7469166d28cc38b5b29bbfad06bad0c8e20a2b425d2993c7faa78abaf5943254f16e82f565d8f75064594f0529b1de2a741870ab1ff3884e8e7520d0a1c1d1e346ce19761ae751a4f4ddbc59ce05f10e793c388a84763a0bdc612f16b4bb8f23c69d9014b2a1417bb658e355d2d6b0b4cf359b924348e2f737053a8715b2a9ad1fce3b0a837e2a115679dac373595bd9dfe976a79d16652e415dee70e3ee7fb1))
(br 112
(pk 8 19 0xc7512ed4c2be224c84fab5ff2dfa495d8d7676c76e4fcb5459db1c9a24b99f70a094786150ea0add3c4927d089f94b11ac56853f51bddba0a8eb4a491ab28eaa3050e80ea851d3587d9435cde7e691acdd6435866137fa0168e6b4594711f89a1daab5fe37bc7fe14380cd6bfd0e8eb6a8be374759416baa1452bb1cd7e46b1e5ad65e235d08d77fc39e5675dae536df411fd24ae6e51e7e8763968b5ad42ca35a7)
(pk 9 30 0x1b5a51a5a1ea4c6b8d467b1cb60eaf51573ce727aed364d8cd9c1584a37f5d0257a3fc55fe278fa8fd3ea8fdcf75cf733e92de2b5cfeb943d73d8ea2df434daed0a08a11b1420afe2dba5b058d5242d6ebb3980b7504262d4f5306f660a4f515cf50a0b1cab28f70d742f4aff4f4359b64157aceddef14523dfc8f13c42ca47492f123dfddaaf46b2a5de45123fc52cba8ff058eb9e51c37056b22c05ef44a1b1d0445d0b64feb47fd68244f07e8512bd5fe38a192515b2ef6fbdc7f0489d50bdd083a37b305855e760a28e0aa3134123dcd73d44a15acabe1646f5c9ce02e763fc1516e02a4a858e04ae782d77c89e320de36dd14ff0e6100a2ab9e365add4282a24f39bcb655c35b0ad47837e4f7c750b2a0aed0f4e3728cbe9e02a49cc4982ca15754b54e865ed4f427fb1)))
(br 112
(pk 9 24 0x7d5943553c8741786b4f7bd2e8cc335e81e9c01d4d85915c4bb8af9e7d152fa1e84a1b10b54d422b5d32479ad9d91f7562a393c34e38af7a17865f2d73164e65e97e8574a6b38d3f651ca652a8d715083d438d2b393cb44d7d828ea4f26f9153c6ab65e6b2872d2c8aec87f57a47dd2193e09751e5aa8e7f2e0ec476dacbb89da9d69c2ab45a2d86ed4bfeac5f15a117cea3ac79fc4d5393d14bb0eced0f645cce2451bf92ad09542d9d95c8655f1190522d1e2c9994233fa589630cb866090b20a2ea12a5b51bc5174794c5337916fe0757a39e856286fbc70e9332f57cfe0db6451f83d8645914e25dd6905cc750f3173337f2c767635552d589bf7aa1a7014d222d0dc60606cb8ad1775c54f74bbe91b416739d4b837e576439ac145b14339d8a3ad23aed4ae8a597a46d5db3bfa2d6e2094e54ec19cbbbce454e6b3a96475ba73438d2665086a03adaa199acbbf19e2754528eb58e6b7b8a94cdd7c38c3075331ad397cc7ba37536121812b4f304fae63c70813424d11)
(br 98
(br 60
(pk 8 25 0xabda34d9ff2caed908bcbbc6f4165b72d416924db257613cfb957bde780a22658bc11fdcc02a486ff264fbbd0b9bac1ce2c6baf49efa05338f51c7d5db7171922d44d682540b2f95e18378ac4d1ae1f5ef9278daed45436878e13ea8a94c1097ca01444ade5bb57787d94aea25cdc2f55048936949c31cdfc10934891b547f70d76b0dc6c2789a897d8d7551b1d8ccd6c751416505952fad0e7fa5af2a392c54dee780bfbb0c79cddab1dbefe5ab88446ba8ebba7)
(pk 8 29 0x1cd0d761b3f9ce32fbdda8b4ef8f2ecbf45a9e37aa5d2a37552d155dc732d1e5a92bd16af817ba36ac1d0e4f1da8c7799cb485f62682905c6fb258aade8605b38cb06caae8285cdd1e731ba3c9a33cbaa6822da71b951af78ef279de2a5c14fb4546827da72a934dcab16828d9cc6ba9351a0b2bdd76d394926575d3fa8917e2015bb2c5c472eb2e1cef23c64dc15448fa74187877b931a63ca77376a479342eae820eb2a1d74efa3f90dfbc361b96ac2fe35d49fd2582c6a493cb2e1eaa4f152ba1fd59ee78ddbd1e63dac5505157ab2b9accb6ebe13e1e735d2d2e9786710b5baaa0974be6f73c5a92173cab8f7506dfb4ec7174beb5acfa6ec7415cf2a7d173e70d8ed902ab836058711))
(pk 7 18 0x19dcf377f554551cd6bd0cec49e2a2ecfedd62be0ca493c71171a8aaf515f5e6845f398ddfd7b151a4662e0a39d73c5738dd10f5f0bf937655ea8e2ab1c70bbca092542bd01d477bb1c63f95727aa9ae9c0cd0af9420a57150e3741997348aeef152fa1bce39754373caa57a711))))
(br 146
(br 94
(br 117
(pk 8 33 0x8a2dfd5527f767d5951284dae15ed4ab4227e15189baa5f157ac485efe77e50bf42bd2c8cddab9cb5fc9869c5d4b576686af50bfeae922fb6685fd651a79f45f798ff4eebf2ddb25ecbe36ef4e79c5ad708e080dbb64e9088d75d76a33025c25662f638da5b0ccc92c894f2a2f8c8aea68457596117cbdd1bb5192d864cc8e92d84dc090425f9a0e775885ba85fca10715f27a8dde22f12bacc5fb4ab12445b7f292095615ed513a855bfa2cb597)
(pk 9 35 0xbc11651224cfe9ce448e2ccd3c59bb45192b5c06ef1e75433c25f427947496f72fb1cef6e64596b1717f35a1e68abb5b279178f6856473ae899b46f759bb4e7279dae52587d7a8651fa6b3e9529286a971ea71976caf5de878d576c72787c96dfa137a7308dd486728da52a258e732e2560378a3d7db084737333be2852dc65957c32839fd0c7d335edf0dde6e71f7bc5d0e88f51532bb908b8a95ca42a2735dbe8cf6fa0bec6d058dccabd3c2c8db24b55797dac6394bc4cde85c5c99154fa10bd0c9e1b0f8cf35a8a42a121b98e78423852be869d2e0bed1ebf69c57b58c9bb14975f5e85cda35d08de19069ead88280d39ea304b91d7783897dde5d44f1861267315f73c8d83b0b99d8944bf0f2c7e895213bd7554b152a2890932d84708a6287b35f50cfe1b6edf056c53c2fe4aea8916850586de4b633ce6bda87ec58f7acdf61b50af5f49eba116b112fef737a757))
(br 98
(pk 8 29 0xc85a2a2f25d1dc6cd1b592c88acf3412e48bc9fd96577a87fc2f709e879df47e9913eed059a77f92ffaa9db2891d74ddd6ba258546b0763969ad365f41cb0b7e952b98ef25f433e8da58668e48bb41177a3cef0498624f33c455ce9e235d60f1eb1d912916c32f9deae0dbbc7cef822d77fb996ef449514eb50e8e0bf3547297bbbc56ec7f17a8d85ea4b47b1c3e5f7b83747489773225762a0da3d96c7e893ffd3ccaff63ed77eb71f6145ea8cb53a1e98a8ebb2f8b79a86ed578a8ad6f6ee32b93d546fdf)
(br 66
(pk 8 31 0x39ceaccd7bdd8536f4bbceb3365a3a08dcf61adb5be658d6ec2eb1a10a858dfc88209538cd9d9ac26ffd5ef4b7e3c2a6b58aed428f7b82f1ca3c35219fec71961cb108a13af2cd6f4a909b64536263ddbc80986c8c537c5ef44f1aea15538b7cdde1175a3c26f2a7686be7fd5d0f7a865be37ec5b8036114fa804a6d497142d95bd6f2027bf24862aaf762d60ef153b085eafb09a1e852f95dd48b)
(br 100
(pk 9 29 0xc77999fe5bc674795ffe00cebaaca6b693bbbdd76378b8767d8f32d2d89af2a33a56e7fc946f3bbb9c4fc2134eb6ee676ec777b65ee322ac5d94473ee442f57beae8d584de7bb85d6c6e4fa314799d743335e842f65edadbaab229bffa8a850a7331fbbc5d54b70b295f04a13362372d2798e8d58e5b551cfdf148f4322e38b22c2fa52a896cd61b5b1e27bac2cbd835cad884483bc963422d8f651c57caa6e0b8747017dbd88cde31e82c54b150191d1b9ceb42392d428fff837ffc4aaf82c2ed3d85e51e3dd4c673282deef2a71dfa9fd9615c3b2e73895710e75b28e8252f09435c58e013f801facb26bc9df76f16e1a7dd4e5b4c84fecf6cbdd6bae4ffb48b2a1659fd36eb1e7f4b99704eb4b2abaf324942dfac75d9fde55e5b6e1a94b5433603863cdf46e65955ee72246aeb4332e8abc9a7b9e638a1a6d042e6f1292c1b7ae49eb71551e7b2afff09a65f59eac943e2a2d355d8552c18497a2aec6b9ed05ee574f0f61bdb9fd5587b1da8496f2ca1f7babf0847977ab292d965744fd077eeaf5d8a84af3097adcc122790a2b67ad7794d87cae6eaa7389a378274ac2d9df)
(pk 7 27 0xb7971ee19899761669bb690486e335be4b2a1bcbb5fa515a624f398dcc825b2f7eb04f7bbb7adb934a1df4285d926939c37326eca5669d5efd64f61013422eb16397d7a85aa44bb56ea7258d2b0939e9da15b2e0e82df11f8940be3388fc3a5eb1dd3b199907771613afcaab718033a56fa384da0bc8cc4aed0a8f652853c27475e88fc4ab7b8ce71ed850fec73f5)))))
(br 78
(br 124
(pk 4 7 0x6e7f5debca1cd2d53bb50f)
(br 182
(pk 7 23 0x6124a1fd6cc412d53f12d25b1bc4d21d77151cf42878e7368bbe48bfebd49eb4e29e31ab34bc921f5ec6d5d40d0f59cbb8f3f3a1c87a11e626f52b9e7d3f915dea5dc79e7738ab2c6f0996a868c112855ecb73d53cea1eb)
(pk 9 33 0x364ef375a495d93cae1343d96a678f9ced5dd7a23a42b9dff1984de751cfecb527abc684f3b98b5e7508a6755eb2d0e878ae69fdda17e48cdf55daa84d0f508da5dfbcbb156cbbd42a3a91bcc9427feb176b5eef8a1ecc9e37a0b1d7b64bdc5554f1573fa8ecd0b5cedcbabb82f5de84cdff84ccd39c5f96193739b4cb878495dddbe775972169c65a1d9ace4f21fe94a1e599b487da268b6a8715dc5aae77d3af5e71e732efebca3368be840628fd2f518f6b8a622d37f5259470ea2f73a1d67d9ae2e663a353a58e42f6a84bbbac4378aff08b705f473759c6a818ac965ddce088673d4cd71f39e7599bbaea84973132e2bba743ebc2e2d8e76e2e82a2bacaa634b24c710a8e8a66abc667f6cb24e62fe7125770c9b898bb9b4c92b124266e42c7fa893d6878bba386a0bfaf777bac5c92c93fbd50ecb52659d45f4e43d085d5c17786f38cc3ec9479757a1ea12917be84d4e6fe20cbfa84dc26f3f6f9)))
(br 141
(pk 9 29 0x2f9c43655c6575ef66778665d68670c5b44af6143172fb2376a661b1508cab26d2bfceeb0863fd0b1faf6bcbedf51b08cc391d651b45ca4b61f2596a795e7f75177d65b20e1f1779c1666bb0e2ef0f0cfeceb36a3cb5213cf7a522ef45673aa84a83257a996d05ef0ec2f21f59ca51e368bb342eb68e13243541797de71772ec24f5d0faaa84c3a859a754784ca4fed6074b2c747a10ae8b106ca5f55dcb157e49c5bb5795d29871b477d797c4d38b2c87de51eba36949d45f0cba867f2bafff3852d880e9d7bbce1f157959c6f3aae94a3cb8eb0af9d717a95c5626a4ece95673aa3de7223cd9a759164ae8daf3ef81bb398962f3aeb19c4d4c46f4794b8d03158da755757f63d85feb21fab7dc6fb01c2176aef14d5c3ff59b43eba3789af28f293ab26cf056c45c9e896f87df6ef40d715d2947b35556779a389426dc91)
(br 154
(br 210
(pk 0 0 0x0)
(br 98
(pk 8 31 0x11e0afa06e3c3251c665a9649e0a825e4909bf4ea6b3ead1bc447911489972208970df96023e2a682ca648eaef1132dad0f32f1c213bfc4ef3ab21eb4054916a625c23c3ae4ca3f91acead67fd023e6848a6a385e227544be687a8484219dbbcf31d952247b2c92824b44a7bede66f97637ae9ad71278889a5aa32ce4f1735bc46d3fb2febee1486cb644df0517aa2a82bc8decd2d49e82f56879fc214335b1e1c878bb534179ace25085ba621d97ca3d1a193c6ac963924ff5e853c591fa77970651e0a7ff26fd516d124394fb2d6b14d91cb0be1d48486187d0f6392c5c9165997d8b4b62ec9daec92cb649a420aa378a24195a909249efb79126bd97f4ef2d94ac7cd411356773)
(br 60
(pk 6 19 0x7dd5578afc233f4f35d416f8f639d9cbb94cfaaff2a2b15ede2d151eba5a5b25bcd462acbe29a9798956f7d6397d04b487610afff22e5ddb8dd2422cd)
(pk 9 33 0x17617fd3e5621776f84054f24ae237530a7f5675d17db816352f92de7f2495d8536ea32fbd36f0856213cc9bcab0459d0de75bdb2a342fd0f805624927aa8991ff6a4fa057935924e67baf484df5ead49775092fa896dcec474cc2f96a8a90f92f14b09771aea12a28acec5f622ff78a4bea2ced75eac5ef2b8beb0bbe19e6097442dde6099b89784b802a93342284b9f20b1917f3bbc278e0ccd60ab696af56132eeb17a514bec7017bd68ba2f7abbfd6709a15b2c74ea896bea092571555091dcd0a238b017a562ba52b5c77e72d8cd8536bb4eaf6cd79779775bdc62e6b73014b55efaf3946d014a2e6ef51ae89e212a97659df1433e4ba9219658221d79fd142f452fd8b73cea12b15796465dfe279c71e779e690f2c6aae8b6f135bcecb1ec16ef736fb35b2053c4e2f34277ac4be7f78a8af4b535965f4b1aa496390de3e71bc1092668486f3bc68c4f7318e5f6e02a950543e4a15d79cb9473785b6f9a221b8297ce6867f27b1d045e251bf88d77d1bd42789b816a86f2efb2bf28bbaaed4e63327be81543960d45fb1f16c8c89596a38de2f3cf3f02a4a9870159a91))))
(br 136
(pk 8 35 0x7a9c7483c15792ce2332d6116b2fa85b67910140e43e4a28670c5b442f62cb533d4da2ee0a7ef0feab10f814a50a0e968ad5c26364e2bfd712bbd50e2d478dfd17153313dffe1c466ca35453ff9c545dcf516a1c26bda9d787d0f2ccb8ab22a73d6ce5c7cbe814178ecac4a9d3bcdadc7d43a9d672958acf15bcea60bebb9c46979c0a5b588422ac36b887df41d2d50ab84c55cc2f55425d8b40c1774910fd53abab3af2bc3aa86685ff0f97254f54336815f489598da13b6d2c8a85e72d2e718cb876eaaf38da897fc01b19d914e8bb9917771b22f3bccaed959ee298a9c864d15960f0a0bd9b984d5203888ae113d800aba5e873cbfb742b6465eacb49209aa61e5b56b2bd996979d4d3aa1718aef88386d94aeea79fb)
(br 159
(pk 4 11 0x23d5c9c6f365017edff65bdc922e32c7)
(br 92
(pk 5 12 0x3c80e8ae3029ef04ef590153d84226ea35d)
(br 98
(pk 8 23 0x5feebd39b0a3d3faedeeef5a1532c7485473be3cb8b72ec7a575de68145182a78f33785f7096e8249178cc67922052b93e18974e295c254e5bf411196489b9257c221b3fbe99a112ca1eb5913be3cb8dea706cb56d51ea3c6f5397b589a528633c8e8ccb6a2fb1ac785e9ea3134b55392c21055bb8c566133c1b2ad94fe5af4e192da7828fff58e47b59757c074ddd283bf559cf5a339a8adaf1acef3720f3382d910750c5e3d94beba2bfbc150e248ba0ec8bec74b014efcb2f98e81dc95ca0b35eeba16e3dfcc78543b64164bbb218145e5b6456ac6b80e5aa1db2bacb32176c884719160a43a3aa2facd199480b4ec70157cc74d7473bd4e5b59d745f5d42aced626a1d917dabf9)
(pk 8 32 0x588d25b5ae5e8aa25f6397522df002bb63f526494859d8d466bab147bd6bffce014d5df0c639fc022f02a8fee51f5f202991771c64f78a97ebe0b2c2aef7b9528f728f57fa2bec071c4d690f59de9108e8927b2d46050bf95ea19fd84b6baafca0ff8cfacab2c5cca8b0b8d125b433fbce790532ab85d96a501d6b12d1891109960abdccf39755cf34161373fa2455bee3279229616a36b9733ba69ea66c7434521decbe1c43897a1af7e714fc9d66483962219a1)))))))))))))))),
(br 126
(br 146
(br 155
(pk 9 30 0xa3ed4f232f4af4af3f36cb8650727f6b90e6f0bbce4736eab3bc9d482ead697a5d3f6140d260c8a4ac28dedb6032d4f306f4a0152f4bbd315fe751ab149393d3d2c88d845604a057e4b5238c9e947c75df37a559a673b516cdfc9d41fef3ccfc54b514ab8a6d74ff36d212587c4ebb52396a59b95bcfe18c34fa57a3a7bc0975c04d9809bd86442753ed6b3a77cfc6d53b1f7deed67a2935cfb0d72939e997f1764e2a393bc36bfd23992b31e18fec6cbc995ebb51a5558f63cd2cd3512db28db8de2752295b0d7bb2ab6dafee584cc7a55e8127331a0c69085b67f3739db29d0cc9cdb2ed87b50032e818bab025027989a51855c24e4db80216377f1beead7f977e4ed47ced7089fe9613f7ce8e73f1fce4f2386fd936c39e4baac73cc54813db5e95def98d776a27bf9b84380c00bb55240c3ebf7a52797a6d0756f613fc296a18fb536dfd92c8eb7965669eaf60f49d7a52d53f0263cc911d23e5)
(br 165
(br 133
(pk 8 26 0xdc369996b258d02b6a6b4185f3a9e6b3635b540ac9a6b66daa06fbba6c6b9ac549652a2546be3698d499adf775d4da06ccb4239d2e672d5b37a51dec1c4b2b6a5a9e9acdde5e946cbd1d2c7da8d37d26c8d5e48c092f65937711a09ac832119152d4092d32447da8b266bbde2f65591e96f789c5bd90da9334d7f1b94601a1536895fe49d9bba7e7a7e658b6d93f3781207239468137819558f7d346c95824ba3398a9)
(br 103
(pk 8 23 0x2dec6db42c4aeca3015e8068c66b6eb9dea591cfeb5d660e746c3de89b92e4d70050a55b76d4599466d270f461aadb6ddc5b6ddd17799db73f2ab0636f2b9d269aa476da7a90aecc45d8df6d46bb25f69f83d5e98d6f6da7ac065aaeec946f562748576156b6894f27251d09fca4fb5bc6cfdcf5766eec6ba31a857b3a96abd293321d7a6ee6b8a993d595c69b0e5cbbc9d761ae35595d28e842ac5b5921627c859f2636ee284ab34d29331de55950cef4748b5c94184244decfe8b21c27f27534d31b781)
(pk 8 31 0x326a44f02850032abd31b23a73deac0269a389acea2f4554c4c0a0de950bbddac393181acc57157a50a4a992f736593646cc4e39d5662d58e46ef2c8d58a57a576a85ba4497764b635676a46272e998f4b49a88aa16fc823bc0900681a04a9bba6be6275213fd867498a53fc5adae20c388d068198cf4af9a42bf9f82aa4dfd27ddede11d9a6d3d2cd186d5ed035b54289cc67a50af8f0221cdea2dc64215e8d7462ac870da316d8ab3316459bab63b5ba35d498428151af467665189c0909df3330cf6481c8e44c190fdebadb364c9b36ba9f22f6364d349e5b6dbbd19df272333947da9bb998e235d120113a93af6b8a6cde94f536bf2cb1ee452a37cc379bba3562742ae4b2b4277f)))
(pk 8 39 0x5d9659452ef0d88dead0290ae80979afc21648f6529646f2d81acee560304223676012ba6c395fe1f1eccbe937bbaf9645f7527e3314dd5ffde11f8053679aff0f80256ba63ed46307530e1b6fc368f76f738735fa47329beedb8ef83d7208cd9a3c52399de8a42fb70b51ad5af60159bd22b4c57e33c4a3e0fd1ed56b994bab5ca6c89824b1499408a5f6632338d27540bae875ae726b9332675bd3f6c96abaf3b605f6531adb76335fb9ceaef449cd66df1bdb65b6e4e523afd6f40a6d66d91ce6aeba3c7b29402df1bd4437894f209999276b9e49d725d4bc70d6c92baf65f1b58e8f4f47ad95a06d4e12cd0635095f3ca273aa1d729b00336a053f416cbf994021f3708ef4a066657b5aebf4211347da95)))
(br 102
(br 186
(pk 9 26 0x9e52a8d458496822715299023bd653635649819dedc9b7488c2cc28d589cda5ec3c63f393177aff29dbcca8e9cff6b3be1dff2f92e9a5a87f88d4edf324acc4e368b30f2b9fcb4648d8da379a6aec71168e63d022cba48fef2746e57ae39c3fd0c663f3397207de590f84d6eaad029dba215f59433a1ea27d3561ee758e77cfc491fe77ef94f6c6d9ad6487b186493765da94ab0321e2474a257c3a57c9a134856369a2dff5bfde40ade819c9bbdb6529707c63358f1d449330f96a33cbe0eb1fce1734d7789b74aaef177d11f9d29d54cdf83e4ba17dd6146340975d57ab7969d3671d7c8e9271b50f7d34a074fec90da065743c583ddb7d0359c92b247f78d28a7634aea82fb29ca0459c9164dedf4eac1c2acac63af4d15d6642435b1db4598743d7c493bcd43ef486dc74353db7d3ae9a2ac71398fae0f)
(br 178
(pk 7 21 0x2755412cfde5dadaec9c7162cfd2e2cd9c275a9e5f43a7b2085c3f327db5cab12c25d98f67ba2979d1e353ccb52faeb72ce5429829e01e4e6f00e2fba4469891601ecec91b4279e8e4c3f3ed9ad05eced3479fa011a9a6b08de87aec87939b7e71661cf2be34d4f5d59cd5852794fe6e1b35977947be9761ec60b5f3551201611bd3f5196ae9cd445567df)
(br 210
(pk 9 30 0xfa824eb5f7cdfcd53c9ecf34fce6b38d2ae9f47f8dff2922cfeddb0ade59d121ce6d34df0ff75cb89bc691ed4ed6f5da8a0a79be5439debbcc6f2f394a1d54ba0c4187c9d446e924b17ece79aa8224ddade139a53cd842ed3423f2a5ea7ba9e571295deb94d9e6011a55bc6f34d4161258a946b7af5e7fa18c63f29b27efd5268f3beb38ba0c549efa075cc7b3e98c1eb7ffc1a692512855ae6f5577be751a521ff5066fbe8d281e37bfe7b0d6ce0ff03cb53c540e1e6da83a6ee5b3abfc96b7a7e9b51551a55d15613ae9e269e63cdaeef5e89a1fe038f64da4aea7e4feec4f2a6e34bbe7d27ffc4943cc45d0283b607f8d2efae22c83db682ba5aeb8dfdb03d4ed761cdb2a7926be86947318d9ade37d3ffe7516bae634383f2e09bbe9792598de59b4d15409e6aab3a2499d2ae28264aa328143c757989ffdf23a91f9940e3aa7b08ea69434bbe3c85eedf46277c38d296e484cf661f9366fc10ffb380769a267832953)
(pk 9 38 0x6fddbbc5c5b0f1a56132b4d32437d5275fe79bfe0e904b69fe792ae53cd216e2d8de67b1d91c2734a6fc3d443fd8d55ade07b76c27321c5cab212b9163dcc4319383f9d0bcfc6e37595aef3a1c7b10fb32703b1ff434a2d974fc6ad3afa735b507592b45193d3b0d50e87be8ab79d1e3d9d25a920bd1dd1c85c6ad56061767564735a7eb22ad92895ec965ded96666efca351a51bad3ea975cbe1ab494d81fd11bcaad358469a34b0416cd4ddd36a40f20907c9b9fce4c929b1bea8938469b661abc936cb67fbe6f77ba4d0b950a36f8e503633eb6c9a39ffc07969a681ca51bc53d764a083e6ac448e47f8b8d2a78dc81af93cd34732e9d55b39464293554b3175feffadee0e74aef1bc33fe939490b034c4ffa62735becf43acea61649d3d17dd475c959dd71bd75ff2943c0853832ce1e13728deeb87d74f2356d345b271a6971a6c12e8dedb2ab399))))
(br 190
(br 156
(pk 8 23 0x2cc0789cdc15a4f97d0eb246631a8a76064e91efea51de67ad13c5c8b988926c939693c3fdf42c9fa6d44545df68405dd13542462ed089a6e4f7d93bf4b45fce77867ddb65e70d9a6a630e5f7d8b79592854fcf307b1ca52d5d124b9763fcd342deffa18d6de8495ff22752574a53cd360134d7da12e83aa4d7a7514afe5a4624beaec367f871bbae2a17d0fff39909a2b4c5c1c8ce1d57d317262dce8a83fee9754a36a15e39932d37e144fd7)
(br 165
(br 177
(pk 6 20 0x16669a5b03de4c6ac54eee7f98a6d667299a6aea07b25098dd4d9fb0d7bb1a6bd5dbc69bff16c9c1384e019994ab7df82b31b4d1503cb9bf13adebb490b7b252bbf6cef7da7af3fd)
(pk 9 27 0x2ccff94b7f9c924c45952dd1ecba714387f90e5b37853746f3193dd91ef24b32e376ab3283c14d12cd980663971364ad8c01f5c3d98cd2ff994397cde703d0e0fd0a02494690127104e7ecb093d9b21e89c311481ea06c6eb8acb543cd95a369c758dd72672b207b28510f5f73395d756452fe15cd8fe0f4385bb29e87a0250f1c8710d93d98efb33d8c7e7aacb89a6b3900be675c99cac4ce1f9670a2779c0316bed74d5971ff9922559ede0b36794a5712cc9db236a1c215ae5ae0f3ec36ca5b07e379517d5c598847f866ed537426cf9cb3eb9f62fecf9037b243eccd3526dad189e8bfb27770e68c04dbc36ef224d356779300c0f17dfc2b43de7c9364c64e17d8dd73beea844e9cf5d86eccf391801ffdd5b62e3313ce711ec6acea2ed7abea15cbd2faca04bf4b665343975e721d7c3385ba3f22dfe723125fc98997bc6ade75ebe6572496f40da6855946ca63dad32baee0e36a2567271f307a87a7bb9657cfeec5a849688de735b246d23f0d20070a251ab5ddb1253f09f2ae5e90250e1b77b1cfe0fbf))
(br 171
(pk 7 27 0x324d2d86dd706cfee4ceb667233a487c6f06e8c4fbf1c4388ff2d1393f0db2d9c4f59da69465a6941fe34bde27cc41ec029e89db0054c659d5ec13e57f09a9eef2d75d063287fa198be69a23233b3b59b296a4d0f94c6f1289ddfe434aca9fb6d7601ba1338092489a254a337751fb)
(br 177
(pk 8 28 0xdadb319a1c5446119ddcbbb7af7ea9306caceb3b7a44ec7bf8477b38e99a90b58c4e23f64a1e23438abbf4f58e5f0ac6f5d9d7bf134b3d91383c53e701ea33a89b9536ba5f93c7f976a6367e87d729f81e5193d2536ba5294c3ff6cb78ebf4b5a68b659a7b2aedf6528de27299d45b1fe29ba02fae3788d743fcaafcb52c9c434d2feec69bb2751bd2416fb2d45ab61ff421a687fa426eed9299992c3e0fbef9cbe8f3668c4e639bcf32d4025bf23d59a6bcfd599d7aca7559b1cbeba4f642bbef3648f7775d4d9a5)
(pk 8 38 0x5589e9bdb26efcf2362c9a5778de69abb242ca1f59e2b16e6213a9268189f7eb93ce3ffe9e5b65dfd530ac3eb9299f879effe83a896498d56b93d8f2fa7eba9b79011b292872faea840252afc695f43fd95de9bc22d30a4b77176ca5a335d2fae43fc6940f33d926f3bab656fa1cea37b646c8394a015f89e3afb2bfc241ca5fa5f4492039fae83f779847d3d13c1e1fe3676de7f2b3c012b23cd2837366dbbd4cd368cdb0053fec53278f62780a6d84f334db783fcb76701cd18044d75d3db25591c2729ae4553abf1294a356b3a6d3f79134d37fe291489d426c863be47be525670ff3ccb5f083f1a577aecd34bbbfa207f93b1cfe9fa6d852c09)))))
(br 69
(br 234
(pk 9 36 0xd6a51e37bed7ea31196fd07f83ff6524bb06bcfc5604e4d763a987f9c9d09e61ae63a99a6bbcb5f241a78a7e97e537f167289fd0a3dc25dea37db39e567fb0a7e9a51e5257774c879655f480cae017a68cfe63bb0ff63bc9b9cddc53d76f946bf492d1bc5df9356791bc024f14e51b17656bf1ed93b008dedf5289fff0368acf77652805e4d49b27637996e24e1be625d8f4495303fb385fbb7934d17c9a35637b7cb4eab3ef0d536533ccd34b46f5dbca0d0f2feccd2beced4c652b84ad7177e92d528375d0e1feef79fadc5a3788c4d2d57eef5d79cbe533eb72a3ce4e9247fddbfe8f43669ad911a6c9b37727b0ae5d7c7126f5f62ed241e63a945f2141efe370ff615ea1eb3249fede064d75b52d43fdff3a4e4c02be3535bd20b7d8a8daefa13087ffd0cada47136b243de46baf5e735943461b37c2cf2b235cd9e41e4d9aa4867bd95f43cdf7cb2768f53f59dbe69adc29495a2f8d7438c9bbf91e9e2fa6d72694878c80d5)
(br 223
(pk 9 33 0x7ff7ce7148dae56f0fe7b0ff5f0dbd25964ed66db6e647df1b6a53eed1e81e39c5ff25da79120f0da3d2dbf01edfbd31e84521c9b795056cdbfb14a6f2e93fd12bdbae7f2d5c87fec83fc04d95d1ab4da09fc3fdf6078379577845fdd8de5b3cc4fdb5316ece052a0c489aa34c53affa6cf36396ae72d59bedbedb6fde59a62414f296134a14b95b2bf4fd6bae584d60143a8de4925a95d42eb964b7e80ff89db7d41295672a3f92546fb6c93f28d7c3fc3653b39689374492a296e7d98fbc6e69449a113cd58a7e4593ffd0be7f1fe909657237f25ecb20f5096beb9cc8b380506f4af4647f88d3607fd9cb3b735a92cf9265a36a1edb0a5bdd8fe5bf5724117df5bf90d5726b415d6d81f0e112bebadc73a9dae59c64df1ca31909cbebaec935ed7a8f46a595ca24b4fe924e60328cc07049e35d66727e6457716beeb9477a890dbce519672985242ba4d089edc7f9b12432dd36826c8095fcbed50cb7d9262b77805b22a79b6d726eeaa82bb27b09e4dce71fe3729af6d92db0a6c54c988ed717d137a44d09e5e76127af576922744e3fd0a5b7dae44d09a27556ced9653652925fca15a43fda47)
(br 212
(br 159
(pk 8 22 0x2fad93cb5f09b93f1a521edca51f04f995593a149ef566a3fcd946594923d05de8ce1267fd71120f3f9b9ae1a524de86a248c96455af80684df2cf9c32826ee9b614789cdfec4fd6729f6cbf46e0df366e012971c4e1399411bce7a8cc754998f1ebd127ceca9f9bad84e49f99126cce9d0cffca3799ce250cec9a03df64989c2de4782480cb5d253fcc675ec5599e35a084e5eaca5ca41015f16fef9)
(pk 9 36 0x23eedb2bf159f6fff504b33bc803599d3f5f4095c6adbe271cea61b3b5f49fc46efbb2d8fe877a5de27fa5a9f4de7d5ae9e46714fd8bb1e02dc39d48df367934a415f895369d39db2ebbce857db293c93671d7bb792facd8eb3a083d420d2df89de4a659da698fde17efc02255c9e60b64997791d7b518bf6727a8467a146f738fff449d91fe5f93df5e50bff61365053101f71791ab373cca551bfe29532d2ce4e2feec6f009bba6cb6b93cd46ff8d589db24d2cebbfb28fbc4fd7c36529d5cbce892e2a62741bfe26bca8cb6fba11fcb8a913c1eca793bd1a6f917de75901fb231a626ac53a17383fcb3a97d9a514bec6ac46f2492dfa644f14befeb7ca942322fec96cddc4ea49348952bfe192730dae4df784d4f07f81ed9598ab826f84d5b34d14b316e0b3e57c4eeba856b9249d9fb646913adee9ac477677b2bedfc33f45b6ca3ddebaca4f37414dada47))
(br 256
(br 133
(pk 6 29 0x5ff2bf37747a9b4fc4e5aacc36f3b6de96fb7613f93d48e318c69e3fc5fef2fca9e7530736717b4fbd0e7a33f9bbac9b252b3a91c464ff0af6a0f18c46b31b93fd14ad)
(pk 9 35 0x37bb3cf83b256b8deffb7d0584aa82c24f39d7675d75045194d6b9e776eba3c272ffb9c9edf19cbb672ce4907a84c72e8ff75c4e7f03cb54348e2497bc73bd496997d17f6727be9d506326940ffba07f99b3a91d4207b0a0df55764df3afb3b6249494cf31a50094a274159cb586cc59c69b7b1bcbd870ff615da76fdb63796dfad72d4db1fe3d94ca500a0b095db7d7bda842386d24b52ba3d72528058506a86bd99d76ed547b248593ff19234e3bfe5aaed0e34b747948593b006c8eb33b19d7fb24cd347b0c5711bd675ca4a0aef7c5ef250f48e2cfb2a475d2312182f250a49bedd8576392a9ab27418d23aceaa3565d36fafb22975cff6d1bc7a1c39b313dbbde03d7b09303610ff195f3776abd0e4095d1ab31e1c6fde2876691c6d3bffe64bf8b3a15a792317ed96dd9ae9a5a765986d7f29fa0c9ae6eef5e98c3fd05ff47acebafaa472066ac369a5167ce23753e890ec9d4c6f9a25f4dd3600eac1cfcf237aa6d938dcde55c269a2fd09698506ce2f9a55d95548e3576a6e9e5df9c9fae416c2ef11af7efd83fc9d7cd123d9bafcea2b5c88fe9be9efb03d675095))
(pk 9 31 0x2ef6f7d122783dd71bca51a55bc6addea130aed0e1feebfd6338a7fe27b19d854c8f0100594b49cc675dcd8b4dc8f3573f052b5fe8d5b848d53f2fdd802dcd35de98b0a850e9bfb09093a92d9a68053f4daf6a12cbfe13b72d43fc46bff216d4dd3c89c369fbec69402efc707f93d850ac97d8ac92bacb6707f9943fde4d60b5f9957df685bb2cb1d671bd7a1fcb8bbde50f159d50e4f7669aeb87faffe81ea12d5d617381fefb635f9ce591bd672d5d50f9c532a29bbd128f574d35e42b6da487fa6cfab627951286aece2721469b3f0dfe53ac2012dae576db29becfe1fe6e5293c695de13543f449273cdd653e95bf1b86bc790abe8f5f6ba4f6513c1ee7321de4d6e75c7f93c4679f3b0924c34250dae09ac6fe0ff295f7747f372732568fe6375fed23836649acecaa4238366f5191342c247fd27804c219497d93c6acad34c24f34a2c9fcddf7bc37924ddc272b33a747b3a56b965bec930df3f2d7017d7ddcef528dc49899b31c6c497d270b2be697cd5)))))
(br 58
(br 223
(pk 9 28 0x1679454092e17c96f93c3e495a11bbf1cb31196d08d4c777c0aecfe11bae2735bd2ef50bec57e8c7bb06118efdb35a242387fa86cd8f0f1deb35d82c09bbe4eb83c630de5b415d0ff206843783cf23574a0d84a617ef39f1c9efabb3f8ac3833ece6945d83c55b7c711a540c16aadb13acd02ebdedd515d977f536b94483fc046f0cf5b127087bb38a3aabac283516dc1274bb33d3c5b5e576cd06815309b6f3d25a875ec8b2d9d283084a6ef408cdb9b659c66b7a899e26a1e2537c9173c9253114ac605d53e87f80a0acec24f5109d6f2fbab16f388f7a721389a98ade38bbca6b4834a1fe98ef824f279269914ca86498d182d6f4e8569e1376c7d1f274d83dfdf26e1751a76e87b3e93ad21377aae5ac2b5cdd8ef49fea9e77fecf26338b59d85449e79024c6e3adde2c6f75d714e84a23fcf354b57b73a90d75d4143b7c921f4f41638a0db6fb155ed0f0ff75c6af4b1cc7a10cd76f2e93c93fce2d7b151aa1ef4a85b6631b3ead3ea84092aca2bb18d120ddda3d5ddb0a975bc6ee71953e7)
(br 245
(pk 9 27 0x2d72594d6944d2ab776a59a4f9287ae7daccb87f9ceb385c9273acf742e6949e09ddaaad184e0df961278c8a97baa53fac75d21cb994558b87f8aa8acca6f2871a543d92dc4651da54dae5da9ec61ab1e0c1dbe5343d8eba321fe6eeb974a86ee763bc5a1d7b6fb6ca793de7d7916e2684fb0b955d571b6277d59d85764f2d8c84216ba232ba8525487389fe84f94739a82c96df61553ea7e8f5de64a631842df35a0c6a9e3759d556bb6e6cf48a7025c32c0b1deca76ca35cd6b91ab6ce717a4cef012a48cca3fc52854943bf9d73be04e67ba5d04977e624c0df40f3a976cd0f3c8d8ab5d85cd2842a4c40954d46f1aebda937cc92c72cdc5bfbb53e6aa3f636d8b392f227c3d75d78f5e8b259b1e515bf2e2291af662a2fc55064bfbde613d8d58de216e2abbe4f37dfc1f8a454b88c6e17523796446bdaf7286fc71d2dfa11de5b2497ba2944e2505af6bd29a8812aadf5c9a539d6912509c576631242fdaa93736d42b479db7d8d5afcb51a9d4b215a12acfb2dfbe7)
(br 180
(pk 0 0 0x0)
(br 212
(pk 9 28 0xfa7f2d4b28f57ee716d0f8f3e9f5ffedd71491bcec71ab14f90cee98e75cccfe832951a48660ffbfefa3a3f24e9340951274e2f26825b598c66ac6f248156c6a77c2b75e05670ac7f863f383ff1ddeb381f8f7f1c6fc9fbe97ee775d679896734adcfb39c6ad3682caf3925bea15b7e2694abdacc5a6ac7b511bd361f5cad7412cf7a352baeb087fa8dbe964eafca9e2c18d988d0e5a53d39c6ea5be356b914c18dea631c695debb51dd2d652ffce639ec637f2fc1e40b8eacc4aa35240cd597082a58537bef26738b7eafc6315a06354fd065aebe39bfe73aea1f165c4b8f33a494fc4d5fbe9ecf26ac0b7796d9873f96508446812ca09244d5983cfb59a1d9263b5b2a7a63b194d7e8128d24ef5923cd4b323167ce7101e73bec6a836f88cb2877f37cd2d53c83fa4c3b185ee94d6751aedf40f526bd08434a6363c79ce3fd9b29e4cd0643d680f59d3a2df930f67932ea2b3a1d8f0259b2a1e3ddc4c7319c43a7c9934b3ef856b3490e2b3eb88b2cfbe3d969039713e9ecfb3ae72cc7153524e2261c3fd0f285d20ddd88d06531ab0841b4387faeecd7a31f78b64e79fe96864b9f60fa47)
(pk 8 26 0xa56b93dd75239246aca6bf1186f03d361f7f43bce35329987ba109cfe5cbf00950de2711f90b63d671bc0f04ffb8f13b29b8f653523fcd80f350de9241c383633eb997ce28bce93427d2a199ba3d48eb5cd60b1aa04a50b89cf7e63d0aaaef87fae831acf9c07bf893425375c377381848df711edce564b7d24a1eba6b50a88ba914d9831fb0aca60ff9df37dd73cee7298420f56d54348e65791a90252dd42335d598b8cbed7ea4727bb0dea10d66e37e71cb3a1e59b246adf59c2176b1ebd31ee8cc379703c835d2308f280f59c8f9fb7d061feed5fc39dfeec2764ace3db7d7109aa663bc93754658595456773a9ef0de5ae6ff6b390a37bb7ebfc53e4b8a99d5beaa079a5)))))
(br 47
(br 212
(br 98
(pk 7 23 0x4d51974ec2972667207dabae4f510a4b951ab6f942b426c485f2b48e2d4b0b9389354f2ebb7012667f1e5b9936cace333fa6d1eaa871539313a87ec7ceebecb25a3340a7a46128b3f31ab326ed446ba273f96e5)
(br 154
(pk 7 20 0x5979d8ec607bb55e89ca65aa15507f825f4213f88c6e615359d5593cc27b7d1388b1c46e7bbb04b557632f265dfd83c19f274433b2a432a1370e4cd68cbb2779c1beb8019bc6f761caaf2d65da0904ccfeca41ba367c9344e5aa1a47)
(pk 9 31 0xd9149c47fae884cf93bd82198827523b270a29f5614ecc0cfbf16b073eb8ec1a7a5f6318d48e9ea07e72cf2553b063fb52f389bf31486f293ea0ecbcfe44f7ed7c276cdd3647f85bd9f562fa78a47d95519279a6a49f4ac38fb42aeaa8dec608d8c1e270ff3d26945747e20f390de41d98759df340c4d7d958c6319c4da409061c6f74a27a5979c56369c4665a8b274bea4779cb555a0627006268ffb19161fe6d356043c74e97074c503136e24189cb51355483ba379ec82726ba09035496cbce8f34d25d14d8f682bb612ed3c1a9344e5aa14c691cfb5540a3e7a4595412ca2bbe3583a57e1c55be824989a5abd2d5f9cd6638abba8f631a5009c74784226af41e1758e1de72331e9d94794548136863f3842d903d4ee06025177e79d4c5d5d9676e4f55633cca6a477d53b418af5c11b1c6cc73521cc70b4931e0a7aed45535f496a128d59b463b1af8d643be6be40e0d3d7a59d9e7331b5f5da8d294d6402e0df6a4b57a4c73b5233508ccc5f592706d5f1a8ab3a4364ff40dda8d286d198e4d24be2fc2a93647fbd22102d8e9b1a57d5a134727b285eb8be7da97d8f1f49d545d4ed06a4703cb4bef3a7a53ca6cbaef38246e5f2d2a07)))
(br 234
(pk 9 27 0x1e4a45237350d4cd8ebd32fd1b2d3caf8a684aa2f36eb8292efb1e8c9ddd6759b7d361ef19d85247f06d49bc787fae8e9b89e637c0dbe491ab51599d57efb2ca845c24f903ca4a6a118c7b2edf2ffed7c2694d2c7f5d0baf93991c92d62fae89d3a5375c5d4348e3ed48a58fe8a44d248e2a27531acd950a33d7efb149705a91fb514cbf2efaf2b6a0cbb95f6a1f3dd832a51eeb8f6755f89aa179ca86783ddd2929973935106a9354486fcc85f28c6fe41fd284ba496760b40dd77a53a9eb7cb53aafc27243a73d3a52df649b4935fa359c3fd02192dfa542f99fb056b79bd76fa726fb1ec3ffce24accddd0e5aaafa7fa47d90c6834ddd376f9c1efd662edbb9c679764d2f453bb94ca9e19850ba4298b092c9ebf40a144dfb59c2e7f79ea8236318dffe8023348e5d1257d94a67389a8f5a1350aa472dabe836f94d456739d549651f97dbe87fd0b4d1697e10b08cf05af92cdd026ca91eca67da789a27a163c273ee3fe8dea9a5)
(br 140
(pk 6 18 0x7d906ccbb272cd4c82eadf2cc6e27bf1fe19d919025b2a5035b57a811b43fcb3533acd80e7dc189a13f93cd57d)
(pk 9 31 0x47a0e44d14dce654f52f38c7d75e8e75f036c271bf3ae5f653f94bbb874b9cf6f16653565fef8bea1248de652303d362ff93fba89229cb665fa84e7798237d49513cb6fa1bcb6b4be57e630ceccfec3f61feba296fafd7b27842011939cea9b7a58e811261d6619275c85a7ed02873a81226afca85e08b3bf6f9ce2983d704e6d598cc16575f0ff01fec6be3fe7b1277d497be70246ace718cbfe5d22d5e81e1fefa9cf79f28be525b6f8abcdd3b53edbaf67f16c9cbf79493eca8df7ce70baccefb4f3cd2389edfdb323d52089ce7ebbe9c62418d91df6beb79707fd239e75309fc8649af5617a10bedd030d833f23fd428127b9c81f6a6b3f832f21febe12972e4d4b3cabd76a0f21d24f3af7e9be6fb1946a200dce811c439599ac5c2bfb1ce667058e7599918c4efbb6a9bb0cf3da4b24d91d2137744afcb2eb88d84022e9999126a9d5f69b0cdc81ff760942b4eb9035250d53aa9b28b465e97db296a752caffe83fc53e5daaed446ae70235a65440f29a09514925fcba15939e6db795f12576ffbed3682b39ce534f4556f51027ce5d791524bceaacafa4187a47d9))))
(br 212
(br 36
(br 98
(pk 8 21 0x2aa744eec803039465ca6365e748e2d4aacc6070784687df97ed95e949a521db25340cad71301a7548d2afd48ff30ccebe3270a2aef6537c9464f646ac9a318abde29235d8bace075c4039a52721e799694dd14a3c877f1988c54dd029d4b0be56df2ee152398e2fe45f1fe556e3750952ac48c652b62f8cc5d7af9b3b3fbd243f7bb531948a83c2b03ece5198d3c5f096ebe626821fb13903bd2934a292d75f5d4fc3e1fe237947dda94634f5e90246664cbab4a45c69dae903f6ca326a48b1ab8180189560e81326ba9e812461a52153d7daf9f6c61b292ee745b1e3562493fcc1f6393cf38704209b7649592d4461b06d4826afb71654c96aa523f78beb61e2955603e91cdcaf0927a1096903522bd7)
(br 154
(pk 7 20 0x3ffae638bf3d877cd763318c8d7a87c70ff59d4548eebafc8774be63dd08f310be90e07bf969e4be74b1d43e717ff9e0609be70480f191c40389a4e1c516f1637553d80fd9366754548f483c2b557dd92d51211ba4ca365a38e958f7e720c0314da690e5af3948d4c993d63b8906633570f)
(pk 9 34 0xb250a9175d939691bce97d1996ae8b2a2f4885a3f40c3dfcdbe2a4f79d7e357f6aac2ed96f93d3d2b0247d8a7ce7164c04a489e4d59c557b2170deb60b64719e07fdec21bf0782100caa4d05c9fec6f806a2bb9d2ab4b2fc27f261269d59e26a7ea33214ecbed1eacf2d4b5e742a757e42807f4366d76f93afcd29f6f310ebe33df447ed9478ab40c4d3265637c1ffb24eba894846f612feee08a53a2b09d92c4eb3d6b928559d3f321da682fc3c0bb163bb93424c21ea5dfaa2d23e2aefdfe1bf6901ff68311f9e7eb73ecdf1c9bf7e9e31c9eafc3aea3ca417dd204c395bcebfc233a46d49af9a0ee220d7d74d58c9b640f086cec64183fd50ff05cf4e3ad9b563cc3ba5f340d8c7b0c70e7109a6acd93cc6ad42ba269688691c03d5f5f96bcff68b007a49bed9a10ff3714fd59cdfb897f0337d3cdfa4709c9ac62bd721d4cef79cc7748cdd72d418e941be7c742122c694635213dfe293d87b2950aec3fd0a253cc6954607a1d5591f807991bd9261fea3284b8925570f5446299d7d09afb63ad72493846b4aafce487ae412496a43d238b87fbe958a4d2acfb243c1fe3792cdc65e4c6d54a98b3ec8b87f8031a537049f6d935607)))
(br 156
(pk 8 19 0x10f63ac87f8bf430343a149cfba40d6903eb9b24e50ba49dfa69a134139cec66eebd1fe61a17d0ab1183c6ac43cc7a03d95d01e1fe1cf29bd25a69abd3aec6a1b30b2d58b42d922afa6e3698fbc5cfa1ab5f43d4259ad0db063f918bf0e71d59f5cb5611cd346d2fb8ef9cc8fb19615f0af7d36791f285e60fc11198fe7284b942b42efefb54509251e0798ccee1cae5937737c75d8b8cbe992fe71)
(br 159
(pk 9 27 0x1b2c24ba1172854d3649278a621287aebf3cfd81f57599dbe87baef4b1cb304522cf9270ab5a7a503f39fdf4fb8f01e59d0bcc0b0a42d0e39e3af7e29adb7cdff23560fb9c4d21e4e6b2d7635f7a45f7f0be39eb4790bf38c769b04ef3fbae638f14bcfd1d71f5983ebe6326d251e237a5e7073d6de806410e38eef0093c5ff287b8e8d59a94612b657d7e0480e634134a5998e6a64a0f79923511acd64528e9eac6aef2979d8cf57e920824c7f994634afa595a31a3d04595f7f012af80c77807c3e397cb3e549af5d7249de5fa3242bf9f98e69b03149f6be82892e63abbd23193f5f417f205471e7d9dfe7e88b17e04d2800d4ad21fce6f09cbe491bc4d02549842a3365645ff38ab5e87103d5de9055ce8a45f10c0ecc2f8ab6341812f4ace044ce9ff5cbd17cbad18c635f134b50efe024218f02de7e8a32747f7807d9b7cd2c288793968b9baf6812cbd251afa42f3e5)
(br 165
(pk 8 25 0x40d7eccbbfa517b6794f32ccac7b01cb490a03be679a62b3f9db4a0c3911bfe4151a94385f872908e845fbf6033febb378be52213d3941e5f88c56f3a1d4c79e066ac5f43949d2ba2b1b407270d58bef3a1f6487279e856326c903ca63788d0e649b515df97e4e5a5060180181e2743fd89e2715324c6870080f6ef7e5fa993600ffe6c89cacc859353a5e96386a3fc9636bd588c5f1c93fbf16685365f98d2459bd150d29498ec774c72fa7a4b5eb8e803556273a534d878e3a875fb897e69a3db24bf139bfc82cece4842e3af489cfea62fe5023964d6fb5f11b1c6db381)
(pk 9 30 0x3c9b4d3cfb2273a4f31a54e9b2b6647b5560793b6b9463fc33044103cc8d287f94ece810b7b234ab8b0b18a50239364d932925ae00d9c8ad3f3cc02893a57fdde34a1f5db09a684f04e7a229950e243eedf4b4695e2d3c4fd645f277a4b4fec75d93c5fc2ed546048c6323fdde53438a931fa5d903faf3bb529b1d55b9c3f9934a3ddf9b2ef3ccf273b1b3959cd58a13237aede44d09fe8f6960ff42bbc4636bca1e5229039164b1a543aef7c44bea3db389a23f0e46f12132b6b5cd345a9ec931509af31ec271ed7ec37613f91ab6ffd8c60e9fb2b277c6fce9cf80c21113d7f2637a0969e49cbbef003b3967531521c7f3894fd37d45e4c9e25419a50717393f2541298abeace27301b9c8be3a04a05be9d15248c6e91cfde5da99f6ce5d8e781f73e4a62c7065cfe4032d13cd29f4df712889cfa509ce2822bf64c4e74eace34a4efd8127b0de778da5f5fb7c8179d66ec696e9e72fa1c39e2f8844ef4a0a7ac73f969ab3d58e7ef638cc5b0798f6732a795de931c8cf4f9df46377a09ce07bf97e6945f13812811ab2494cb62afa82f488de70af1e0c7fb70b44d5d9fc9e5b2cf46270d2f78c63fcd3446533cc6acc9ac6b63f915b3)))))
(br 100
(pk 8 25 0x6ac7b5d7b490e4138daab76118c8c43f6d6c1c71c7f95c6efef484d2a89f67e9b264199bf9fb28e084eeca3d0e513f5bebaf161fe823895c46545f41795d34a5c46defdda3d1a575c214f21432a33cd6ffb3a576a2b024b9060240fde556fb6d0aa628c5fb56396bbc81ceb3b1f4a681f6b6d4d9049fc87af5245d49510b3651227df3ed3cbdaa0f9a5073d950ab6bed6d580c71795ea1ce9a2776ac6ef18c1250884fe364380fd7b30dd94d4160df906ea86fbd8e9689e4c9697c6f744fc731d6badfb2e7)
(br 107
(pk 6 23 0x634f59c4d3cd3f552c8924ea916bb1349e694b3ed4a61af78c748e31e53e7b677d3b67631c184f635dc3af96812fa49)
(br 140
(pk 6 17 0x7ccd918eda31c2a0c9e212268f62b7dc0c3d63198cf0ce9d839f3d4086b8585c84bbc4ffbb31da808249bed0641a7873c4d079f7bebe59825f407)
(br 112
(pk 6 19 0x7d6ca0d9da7a874138b1a9ce7484d415df232fd39d9d832c6048bb84b3b7ab2df941ac8c63fcba1cf41f5ca4717a1054cc5d686a33438138e418b98ce21baab18b9d21fe895f)
(pk 9 23 0x3885fbdf3139f422ea303c39e03e1ddfd72ec09d474bbd0f350f3631596918049d6f650dd337dcec097cc32ba660b01306353740bbd045b2e6cb9ca62cd57df203cc77675cab3ec427796de82eb7288307bbd8e892d2a76f98c6749d5e4e062ca0d12df1cf4f4eb9c421ebba47150783dd95b501e74a1ef9d5273d5c751c45cddd77795ce90e788459176eadf523d103db6af6c728ba5b2557553d10fb6a35ef14cb2170e5dad72dafc594f1ec4d6f83343b21357651f97ea65eca8ea2cad58ace963b38b257738bb5917f22c84d07a84b38af7b4e57b694ebb64c6a1330eae92794dde256cedc084d75dde836764f155ebc9e5cedf0b274ba9672ecbf7bc5a0df65b5d7d91ab3bf7df3632ac15cab1396b55766eaccdda9b8de24df1fe2098df6b5c02b9bb2e40db2712fcc640f7c4d7da780f01fb36736464a967523a057a4f555b55d90e5de411db80bbad94e796a056d31bae039b8f310957a723aaeaec51f97ab576a678bb2edf0436719e8727faf4bb038abb5efb35f36c356d9d566bd7ab51a85c261c211b))))))))))))
(br 134
(br 156
(br 118
(pk 7 23 0x17a2139c73faaf866ed74f5c2490da3fc1fe667aa7907e93d36ac8e9de36512e7781cef2e4422f660ff371bcf9783e2e339e81bb327fd17cc66b7d5e8d2735d6d8da9ec3810c19673d5107f8f9ff03836b335d0a4f18b2e8c6d351eaac24f6486c6635248bacc5f18bc7)
(pk 9 33 0x4274af85e00e52a1d06cb661b648c82c7fb6dbe17b9e35ef0c6bfea086e8fed617442c631f6a331ae597a416f56c927b0f40c6a2e270d9271c324d2ac785d1e2f526492fad17fde6d04675ae877fb33930f8ca9319af6491a4b542a7e2f4487f9de2fba65038da59c195c9ff4172f24beae98c3e5a5ea5a9ede85f59967bc6bb0a93554f5f57a495ab359937b07e3cb31b03a1fefa9e0e6c6348ff27c3c0ffb3733973d49b2f6839e964c89ceffa2d4d6bd1b5ea5a42cefff88baa02d07b607370d2ffce966ce6fc0b02fbcfb553abf35a14c90e8e70f2f43070cc78c9f57ea43d7cfa4e01eec0e8ff630dcbebb0fbeb1a3d6d5980e5a10ae87b94a20847fc385a87ff7b6dea64d694b4ad7439bae8d707a492f18b139eb3664f372f76a892ea4af60b9782d9da24d72ec78211f0ab83168b4ab5cf135449e171b1b5beffe482c8767a712ceecea5a4ef03af46a852ce1e1fe6553b5d058c998c9b183fddf8ef53a46340cae8342916be222fc62ce707f9271cd639ee78df7c83541fe4e2696a06579f0647f87f3772e270fbeaa89a73afd7a3483d2d394b9e9e97995d42fcec750ff3302e1d3e21dbf73c4e333181c638f23))
(br 102
(pk 9 28 0x2308fc93eb44e0d2bd0c5df9d59223bafb1797d94f3d9aec1b6318f0ae78aeca7f2d0dbd53e5efdbc8b5a6869b3ea778e118ff16d9846495ae5a87f86cdd8e69a8701d8c2c8456d48cbd2735196fd6f2d45ff96d9781298aea7d3a43afd5c8543ade9fb697b9214e4449c8763b9e01c11f3c3cb82dba6d96de8da5cbe69ab5cbab5792eb5b1dbe1fe6e87ef092fe3506fd63c2f4b96cdf284423f247d9a932d50f3bf1cfb793713503f39e55c3191c38b22b862fccf9e57ea968722e0e7bd76bdc4bcb6911f9de27ca9e86241d9277969ecdc5e594387f976ef07fdd2f53ec95df9cb4ef8f4391818b8f16c48de870ff01c6c5db36b1689d5c276d94ecbd6b87cb532dd192d4e9b6ca01192d8bd498656b0c7992275743dcf43fe8075af388d92d01a08e218b4c5de8b4bc5a019f7e611b269d8d2572e56a2d4596926b89c98d25289a82f396a0eaa87ef4d435870d5ac9287b1c7d5519bd8f1ea730fb6d55f728ccbd6f8ab19be77e5a9a6a1d8c6343d1e2f43bec921f6e5f0ff4f)
(pk 9 37 0x5b9e98cbbb54fc3ec8e1c80eb5d8505ea6e8f55012a6879245a024fadb3bd8c6b8cceb5849374fafeb6af5924f61e33b33e628813de1082d3ebd43e7af564ae7979f5667f43cdb2f3688faabe0c5a3d3a7577bd5923681210ae797fae0f6b9e4fbe0255ce70ff174a64e5f7dbd592b38d50f0da3dbe13d52b9cf8e6fc3863273a89aa2fb7aace5739ffe819a685e36a3bcd6592d5d78f5265a2e2dca2ac66db1b433a2bd90f638c583177a0c5dcf2cf7ccaa2f559dd75f1fd0f2fb9c878ff1ad73df59407b66fd2ad19dd1a8661b39cd70ec653bf063ba335db257a69b663d8bca62ebe9b8dab51ec6776afb0faec66bd75cfe4e7497e3d9a694c5f0318e1e75ea9755cb3c72f85c7f9f5cf6f176f507e1c92ffa3c6a5d8e2df4f46bf5cd3487b7066e7a1e6b0843fd0ff5556f1b77a1fe8763976317a7873dd0d8d4fea4cb4ade67394f33eb2c18c622369160382139c4ea24f3cc22bb1e412097555127aee4af41c997634fc519fdf4ae5ee7af63dad75c87cd3504a6aa6e4f24b1c075a0ff138da4750e1d267c9a695d45be1b27bbcdcf301ccd3e01cbc8de7)))
(br 146
(br 156
(br 118
(pk 6 17 0x81514efaa0603aed7b178d4175f412da8f8d57b1d50a9e0e797de86b6b9b85f03418e2f4a1db65b810c58bafd0b3e4c5b7be2f8bcb62eba835af845ed7d6bd09751e2f42fd)
(br 94
(pk 7 25 0x37dd5efbe95d4456ed459f918b2060cfb177f2fc2e69c73e8d36942f7da7641af93fb56f48dc697a8b97d3dc670cd44fee121715b9319e0b37cbf6b83b0a5142dc9450a34bd2b9350bce75141e13ccd8fe059a50aa2c23e5f8d2854c44e79acc34b9844bddeb6df45cc912bd31bbcd65b5ae9b2ec316ddf5840ed98316fa16331185cbcb564f6f6337a416f5dfba7d4f)
(pk 9 26 0x1164f5d8c5acf0c4e7513e665f57794e7515d6308a09f49c64afb71178481062d92ed4226b6fe5639a477718df4c82c026e9d2ba89717c32fa69ac715aecddcfbc735e91d526334fd3682f21b2ba897e4f5cce0b40b187cfe139ae4cee9aa7636833bb5ca11751cedf399ec796150ef822cba887d8ebdd9731cdd50a275d8cc8c64c1c0c18b06f03079223039944205f45a0f7e058e6a1764ffa1ca7a8184236b6915a882d3a9b08b98c7e5b682c2df8f064cc4568b01c5f6318b59e18a045f30f7ef8ff03118423ca2e3c2cf5f835fba89b731bc1dd0df2959d83d6ebd19f24f08b0a85f5717aa3d7fa62819d29a321fbb5fe0fcb63d80549845e4d69b19802fe2363a8a84f2be8200a62ddbe4f6609ce62b41516139c9e0c7d4e91cdd45c21195cca33e3167a81d16852f)))
(br 174
(br 121
(pk 6 25 0x6bad3f8654d0e7a73d74710054a2ac1fef164f60483f1bdb23fad81179080ce729b331ddbb50f4b6d31bb526731d2d96a9892cff97e8d536df5141)
(br 181
(pk 7 24 0x28eeba6ede58e038125d908aeb62ba3398c8eb7562bac9fc5e0693363518bc5209165b6b79fc83811ecd6d01bd2bd229dd176ee4394d9a25ca36bb7c6033d295c4618b0b97bc8a68030be054b7eed45b89d6cad75bcbb24d45310757ea350a7de464b7f65d8f8a4a66301)
(br 155
(pk 8 22 0x12a5037659cf56d4665a96cfe0c5933809ba5da9118a6bb55bd8cb47c8114b9db9765e2e2baec3e8943bd28ed54dc86b7a5318d635c020b52ed4636e0f4bb71e99896b37f529e91683526f5641c678de0894bd288cfe52896022cf95b23d3cbd288c037b0528093e96d62cada62f233ba3b517565347b01dde755b44ff318254a7a01c62c22210b812b95a822594f82cf3deb92fca16c7ce6a300b6447e2b3c8b6e83f3d2a8c7380b645d5c7a5a99)
(pk 9 29 0xd6518aeb6d9778d77637af8b65e9bbd59bb507ebdbbc7b17f644676a4ff5b47b29aa4b3198316d19c5b59cf42d2dafc1fd1936fedb7a51e947b15a6c8cebdbb52d293f824235e97e45ad823845daafbd275598d421e1202d02b65e0c5902ef1bccd6a2faf56652b976ad62d96f6498547edd5b6c56d24ecce5018a683af69b70976b77942fab8dec671406b6ed456c74d8bee4c57892338cd7a2f87364336320ebb43a0d7b4d8058e4dd9dd1471e995ac892f11eb2d1ae56cb941c899b63d10b6be3d297866b3873c82536c676caedae5dbe1f2582f7623d15c31776cef2af851dd97524b3292bec025d8f81fdf3d2862cae892d8054a6fd12ec4439300618ad8a43f1590729ab7b1c217d8d44636a8805cc81db08152e75d8718cbb811b50e6f2ec3ebf79319919c22db39bec6a891bc036b887bb0c5862d24ca031b5062bb2adbec0263b9cbb0eb6c3ea33629022b637e50c5a7ca20217fb6d8f4b0edf2f176ec049e967df6db398dea3de14a7dce5b2ec31601ca37a9b7))))
(br 154
(pk 6 27 0x3aefa3d8da1c4befb0fb2a0634d00cc6ed43df96e85515985f0eb604d346545369f8daca2f0085f031edf566b7974bfd73ae4d76add0b7ec24f3cd42f529)
(br 182
(pk 4 7 0x651b3771983ce8fed83f4f51)
(br 155
(pk 8 22 0x4c4bacaa61f5cafc650a8f2f5126e756493db2337301231627f5c50c0c394ade9d5c8056672ea929a1728bcb42f5aad71b87137b7a744bb33951311bce8cf29976ed872cf9763e20e77c84f2a64ef5d0456c7bd28546b866647a5b3259bbc85fd7418c652c940a0c7b2fcac19c8b2d417947a59f27fbb52981c30e50f93d7fbca62328f9d39842c975d0ed99e93a1517bc93b1eb9133b1838a6e0347e5168b53c6d892ecbbbf796135f78556a32996ea9aeb96a4f18b77a254a989f39d2ec18a8b251c78737a478aad42acbc778f8af5ecde94535d7250aeba00e0572b301c5f0e32a67059c9ad75f93a35e5534ca5613b32cc4ca9ebfc4ac643b98fe5a2fb78549dcab7b2572b6a3d314ff10ea7b50ae18b51a944b988b8f4a9e1b05a988781d9db)
(br 161
(pk 8 24 0x89b79eb0432979dbb1bd92a242ceb24b9fc46fb4c58521bf7a5298bb4872b98f4b0e5ef5c3d2af8bc4aa2eb9bb85c66b794ef4ff0221d7fb5176667f523d5dfbae908472dec65cdd97eeba7a9fe2551418b7aff157a54c591c4aa2268f73a3cd4dda9ccbfd4d18f4b1e17de9409207ae3d90aa4e76b8a47c318d7528718ef51e2f0f776a22fcc4cb0318c0e15eb9d79e8a3d0196a7f5ae2ec9abf4c5d700cb2a24e83780d771244a8c3e2954de8f9c4c3bd282acab5d0416bf4c51e5f633d28c594f6c0ceda939ade062d4e55fb7)
(pk 9 34 0x6d8f30e835dbedcce82a134d2d515ea157243955731c08da2f324c7948e8aebb660f4b4a06038099e948fe5d2fa0d6b9bbb505bd27f3406a4749ecb48af7e038d22f23ab387195b76cf2813596a9b1562c8e95d1c445695e92e99866a4bf2f9562e99c0c599f5713a33439acb5f746592f10aa2f537731bbd76c065aad75d615ecec1992b90f7124ff23abf5aebd17dbc85055afce92cb69b5ae5d2f2ef90468867122b662761cd6b5cbf352596b6d8e2bdbd49a6c6f17bf8f59d1a69694601a047b3f801e16eacddc53401ade0311e97a595b9d5bc5f81c75815f2f519ca37a95274722f851fcb6462f6b6e946c2d65f9bf28008240181ba5aa8b406989a68de59e9d656ddfb77a5032bfb31176f3f842356486d8e233268920352d92fe1d8c5e5773176d9411781252ba6a6db66cba94654d9232152c57b95ae6e9ebb5b7be63d28c5996e949030ea606c35e141e97a0c855f0f4bde90acdb6101a7a371127fa247a50f56ac8ea849d832ababdbb5eb97)))))))
(br 118
(br 154
(pk 9 28 0xab067d744e1a6af89a63080e7c4e109b452634fcb50dc18be3e292faf6d6a4c9fba067f4b71bac97666b3479e6c241a3cd37e9f7ce1a699415993fde8329366de9e89c7b614d9e6aab4b78decf8e067644e69a04933d9b2c7d1fb7e0438cf4ea40af54997c4216412fb9cacd035fae2f39e6a64087c63bf554f16776a9f9e633c7a10c86aa7ea6385f6eaaf5058e2c26a9e8ab47976c708e79a7a10bd555f4a5426b86ac7f48a46c3564c6f4ec38d2607d7ca5e931a1eccea0d47db211c55bb53a9646b86d66852d5ac82c7830d4cc35cd6c74f3bc9e6b47de8356e8f2f07836bbdc99ad42413bc69b8e3fd426a0ffb5c3aba7650ad73735c85a4cdf9b216f419ed47cc75081e6b5daf4ea19c079a4819f8bf1e0858e6b5ea6cc9a9da3c669fd9902c7284cdd17c59079796889a1f38810da5e69a6fd54c5e96ebf4843fdc2483121f76a9b79cf4ad9f176649ec22f37ccc3e829ff5a47)
(br 170
(pk 9 28 0x17e160fafb1cb4733307c01d18bc1fa2409a80f4bbd28591f3d2d5641fbb82b0f3d4f4fcd9b88ba8b493617ddd04812a2f5185eeefc7143a7b663fe557a8f47459efd2c7a50062ec7f381b5a03f1c07954f47b34d3ce2af4a920d50546891ed0a5c5674b3206f39d4e92e69a048f6534f48e864d669a528f40bd2dd3fef393e0c9d40ace5341cf89ebf0934fd76fbbb1d8447e9b1ed04d3546a2b38554c923fcb3ef8b24f04d5fa7ae5c1cc72e174670ad1b0a4855da92d84646b1e324d3d4233ca551aec9632ef4fbb51f205da8afd3ead435c542a324b4f4b652972787dd356a6c2a29490195b7c3f7ebb192d51f3f13c560854924f5303398dbe63d994c4b776c149345a7ee6f3a6d45b618aff134a517d0a77f093ce1997ba862c5c5cd36fbb8f87352d83a0df8a52b0cc3e82b07158362d76b090c4a3f771342c6134a6d04cf1ce7410cf85c853315198913d669f8aac24d3575063ab0da2604a2596f8ab4d88fd3f19e81615d93c872c99901976590da3d6d4e62f4db83acce5311f8ab411ab087f93c3a084f395478e63e5a0fa78bd3ec3f41fe0fffa191f484b22b4493a590e8d351ec70d862d0fe707f7d3f7ba47)
(br 166
(pk 8 26 0x8f63cf542b78429f779e69f8d5ff1540d92bf291669277b72caf41135c6e3e166fc3174217bb2061fff4499f18f93748187a3bc7fed86aef5226c083101d7efface873a53afd5da050e7535af592ff9a6862c713cd035341fe542b155f96f6cdbb3c276d9346a9f297a50b9e948769a18b5da7967149547f9c4f5d87f967b7be19e19b1e845cdb813eae47f82c1ff7e5e8430e2947526c62d0e57de05aecfbdec36780354b34f4212709e7c9fdfa47)
(br 174
(pk 8 20 0x1b702deff1cf4a3696b8e474dc5e7a5ba108dc6c3ebb1fe6b0ef5f058d735b18bc3163d8e2dba4718eefa4716cbb64710c59e947b8336ca342734f92d764d0a47499f4117f0a5c656810ddba8b3d15dc781fa8cb51e493739303d369faa2ed23fd00f0ff1c9fda47478bf0a33290bbead1243f2ee38925a5235f7c83b25db390aa47aa2f1b8b655db8f5d84277fd5239438e7ded410a90c94ad1fb3)
(br 186
(br 161
(pk 6 13 0xd5657c3f2adb8736d242f9af1e822d03c7c2a7dab671463e3525191ef42a1ffabb18b6f824c2c38b689534ea6ee25294316bb1fe31b7)
(pk 9 29 0x41534ccd4090beec81ba36a8c37b734d1fe5dfd01269a3167a53b51aa935e9e9407085f58c9fba8fadf61baa312b64b26eb531d3618b6c9d52129a8f402826e7a51f1ae364cc2b891bcd35be1f7d16feee35cdd210095358c7810257a2d9797cf4a8f49d6e6b1ae1f34d31d8cea2a921bcea1d4de3fcd1f87f98cbe825283f31fbd764eaee91d4d009cc9f523b4d1d53b853102a851b23a82bb2f97d906de940783748fbe4131f08fd1145b6371e081d92e4b61370d74fce8da25478499f1f1b5d39bead02ea6b6546d24cddd210fa0b08dd24be32a1a367550f4b922e77b1cd34ea6b0d759c02bb8f5f2ce258247b262fad043f447cfc3eed5f6934383e2a860ea2498117bd1d4b78f96a9db1d0f48e638ff3bc6b978b45cd6b3a1ceabb17862c1bfd818da0e9078f6f87fa858f743bb99508c6ba2f2f80eed4d34038c59e94b8de0469a021917ef0b8ff21e91dbe178256cc291e746c22733a83ff656751aa87d115a1b9f0bab6c65c1127dd4da1a87c3fd74b2f4a1cf2e9567488f7318b044b376870be54317425d2efd171a6951b4bfeec090ff43862db8d9634480e7d171edd485a470ab36aece943862f6d8fe7))
(pk 7 23 0x1e1fe4f166877fca68da8da3fe91ca473d948f42ef08342db64c6d6a9025abb01cd6ef2f9e967cdb4f8c44d291f0b18ff413bdba8d42a25aaa9f0894ce812bb3d293fa68921f4c40fea9292c1b1ece9025310ff509cc976713c34d238923fd7440a792accff934a47e9a4b09a1feb325d9f24aa5bd90dd48ec64b1b40942aece6b33d2b4d))))))
(br 154
(br 98
(pk 9 28 0x339810277c63b8bbc1faf4b5849efa484d2df8093d94bd53d5080911b1c6f6d5083c2fc09a68425a85118d354aec1819d02c708592e3a03af4a45e4753d4e8cf5b40f479a46303c636e829601e757445f37872065a109a687fa6d3d51a050f509ba0ae22923323c92134b7e1fe4b1795c6f06b097aaf4b7d5530531e292f11fd23c1e2fb934198cfa3e896396a6dbe0bc043fd94e4c6953641b7c3e1fe7265f81087e034e87d7d0eba528f118beedb9957e8f373ccda86a800f7d4744fa643cdd8d28700ae8bdba3cb58e1ec3fd4c4d5bc66085234adc46c70bc7f8c87e4e01c5fca8f18edabf1ed423279c82be3fc0ff0843ebd4783fbb1917938a152e72179a407a867e2fa866241a84a181b654cba10c39025307efd0679a6233c160f94a9baa31c9c04538f45313992e23279b3931ecf92243fca6075fc661ff5a47)
(br 112
(pk 5 13 0x1e4d717a80eb56a47632fd50ff25812523b74f8bca77c6fa853d7d63231eca6c7)
(br 92
(pk 7 24 0x40bbc6957679b7508c8def5617d03d4f34d09f5f631c487f5509bf1f48e17e046957a87a858ebb7e4090e8fc7526bd6529a757a9a447c09e6b49bddd8f030d2aebd5683fc695f4097977a1eca663adbca472f01088c9c1d19793024d3456f53aa06c6a47b)
(br 94
(pk 8 21 0x1a95e242c88d45e925af6ecc740ec939e9eef0a5b8d83c318ff27801aec1e33ddefa419f02446bd1a6fc5ec097837bf817add2fc8246739376a34a7c0f17eda9ebbc1f8378e9b516e4e076760b084d613dfaf536a2bb6151bb50ff5d19bed08c619a169a7d27902a58ec2df7fcbfd9367d542799a6a99de087bd7d85498cc3669a078ff2e9783fe7e2fac8bfda85ea55e90433c678e3710a3d31cd22b190cb4d14b54bbb3e4b3c2f0efa8bb82df6ccf85e892fb5d238713d58c632777a7d44329e7988153779a6bed4a7a6f)
(pk 8 30 0xbe52ddea8f56b9688c6f6ca91cfb8fffc093ca473571d29364b653e095ea62c81bb7cdda90217ca77c649efaf5ff96a3496b8e812f9bb51983383fca40c3d029f5fe4bdf7d89af26757ab6585f46e64df4f03aa51a4a47135f43ea35da7c970a7fd48f94fb423f93abe52d93ad50ff06bd4293c8c4f9881f9983c45840efb7ff97dc76e8336caf4b5f6a4701374be8f291ecf07e23291f8e9b2077cffe9d7934c4ac6ed3404b65e4ede6c8be1b93d6ad7c3fd8ce3789a7496aa4d7a1b27f1ef4c0bb5198122fe3ef96ae88c5fa1215d6fc7f23c1fe8f0f4521d1f4a5b77cb6affb888fe047d525f831befe0937fc98bf8edcdf5a17c7fd238a478f3214c12fa3cb48f9b3a8ad48e3354e3a6f27)))))
(br 166
(br 102
(br 182
(pk 5 15 0x16a089b671a45e1fec26946f7a8b33e79009250adb61ba5a436e168ca57cd06edbab2934d)
(br 186
(pk 8 29 0x88be1e35656b272050fb39029e0891f8ab1c468f79df31d28abce47446ef7cc0947b1d9374f3aab36a32ad874b09b3c34af3ba9deb50e5ebbc62cb358b16ed8b62a86604043fd369f19a421abbb8cf5feaac9c270076719ca9462cb36579d6819d62c0ff18b7ddb36c4e33b277d393939feb5365dc3852f3fece019b6316e4c59c0608c9a7a9a26c34afa51f4b0e019276e0e8521f3959c34b310c5b1cb16bb79cde1d4e963d2d3bb9e7bbb78b38deb214d34a1a58559b6ddf7459039b71e214d289ab6064085cd2a62cbddb36fce1bc470cfbd55a06f2825d9f14b67f5)
(pk 9 27 0x1542fea69a2b2940fdb81d0ffef0ea5cd28a54387cdd56084f9eace2f20f2555e763a3c62cb3976eb6f3fe53459ef34d24995e7babb149a53255214ad310c4723aa087f8a5ba7272b3d98dc961a5aaf9862d0f153cfea3d954be6e2aae348b2070d2a787585cab3269ea6508974f992ae64bd43d2af79ea694efb31a568aa2f18b39397d7a994bd8147a357cc352f2fa3d4a553a8d2d9e1d606e948aa316b497b0e7d4387f8a97ca4657507bcfa3620c0949319e4927dd80c5d527925765a50e3959e2a521ff46195d7e8cbe63ad543d3f248a93451fddc36205d5643fc694f51a57d258b4cf43c077789f31171918b85db2f8bb6cddff63af4666943e9f39aec779a5409688c3eb9fa2d8f707438ef0b669604f61ed68456f07e00d7f8d6e635dd2cb6d7fadf027f199cd7487b5a6cbe824d0e766467d8f0d29ae51cc41269a5b39951ef26ebfd6f39a6d124d67b3cfaa4fab307eae0c576642e8d2fd21efb676b0c583a3259e0459794fbbc66bfc5e325f4c72967206ed5c5d0faeece3c2eecfeae5ff1357f94a63b66d95c4d653503f66b3ad6395826ada485b204cffa0e4b80eb38c8d58e3fc6f27)))
(br 156
(pk 9 24 0x5f818bbf088c842b5c3a1904401fb94b61f1ec9c08fd5a1508fa801c9fe9e662f53ab184a5d92e19aec316babd062db87d6bc116abad92682a22bb42409024e5b190b2237608dfaea84272c83173f2ec67bc5585be24dd116111b3ead508742e93ade2e560c56ae22fbaafc1b875086716aeca50f47f16fefac80c08938567a40c3c3eba5d833bba1e249857983aff006799d2adeb688a2499df2030692b26775134210479fe03976624fc3e75085b6b6bea850f136a82f64ad0fa1e03842268d96d06d17f31de3a87542833640e8f4837656bf00e2137e621f43f8ec0c27190622db649d0ece49f89d16c670a3f37ba15bcc8381f916e62b92eccc1f64b88256b4496c8933f2945467421f8bfc93cf9df44d3667a0c4a86b45bce316295037771693924efd1f98f42108d1fa858e5af095f14a18b7787f8a83d085b287a85727d1c49c9302076f42d529acb20b6da7a33c926f74fa2e2970a06df988fa8b638425ff987285035b50ff43c7108bb51561b676ef155e8be3e6e497d062fce0de381dc99b207fcf4d94c7eb6d9267949509b938777bf0e499c4d660e270ff6cb9fe10bb16db158f6316df1162363b47f0e190ff263216471737709e7adf0b0cafc1eb67d50373)
(pk 9 27 0x35c694d610b6c220846948379284e21d0e21f83d2857e8b01cdb1a5f52efbc53922dde835bc457c0910f0ffd19062f6c563cbd79778183ed84259c316694b393118b0fc34ab4b387a6d88e52df8f0277a0445aca04e6694230f0d20721f6d07e9313d8797dac5bf3206842ff1d109036b8652e988c87f872f2be8f24c28d935af8beb60c87a04cced506db5d8d68b0ff7d5086d9dbd2878423160c5824062e8f2a096a8f26c7cea87bede88c811fa54f7bc1d879de9e8422240dbc11048b3b2cf5cd7adb2f143b2db170b9a5c70dd6b803f5686b048c597c16c719ebf28cc93df207fea58463fc937424dd5bc1391f0ff41862d3163a927077b5cf4336df917833a14ae189488c9d7f0e0af6f1437e26798a2dbe6e64c879bdae31d752ee3cb3e391e2ff2267db811436f6ccf42db6763ba6be77e0779ca4e6bb03)))
(pk 8 27 0xcafb3a6eda0d3f4daed0e3517bcae975245a6f1029eb513a9efb42862dac59e05de73318670ff0df8e12569860cf97a2f4f9941ef3a7e9b61297fd8e5aaeaceef790ff3d84d5f8cfd3e8bdb3996da589d4f3e9977a7a3db7d672a154113f081241de4a56f89a731bd753f4daed8e810aafcf339a6d763796a489345121fe4b1c9f4925ad3410b02b22cd9c759d5f0c58fe592f4d8595f8779062fce5279c71de54811a5bf2cf1c9240b4d19dd2fc664676520bf8a98d45f4ddc9285db0bf02ca44a8cf665573cff4fe4908ff6c048e457ba0ce4eaebce248c5b2567bf062da6ad2e2d28e0bea7e2a27995106d243e0e52d3645976cedf34d8f)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.result
