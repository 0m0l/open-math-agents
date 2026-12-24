import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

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

private def cellTable : Nat := 0x40033600083000f480018c0007ce9ba50010a3a2e81d473ceab9d0005c8007ec003d8e5b94731c9800184000d0e3b8c721c539ae21d670e000e4709c18001e4000ee0005c6f9bd37ede400118ddb7500065372dc1c06de000f7000bf36ada400146001a86c9b1800251b06be0016a6b9ad366d61b66ae0012300099352d44003b60021d000f9800011a468e00228689a134ad04000accfb3c6999d8002619c66e0007a669998006019865e000fb0005932aca19664cd3b250009b8005e4000be00053000f78001298c62e002086298931ac418e61e00074619858006f18460cc7b050008d302c01905fcc8afc6a97d800554002b4bdaf500058800531785de000a50004e800191745ccbaae45d9712f2b84001a2000fc5b96d8002dc002d8b5ad45b1692deb440019e001d5000fc8000840001200226589618008796057e000005795d2c6ae16456e0001c569598007995855e00044559552caaa4003a2001c25495180080c0008ca7a9d0010029aa6400078a5a9454149800774003be001c65194528ea214850ca9a8459941800314001b49fa7c5013d80050c0033e00031000f12729c4000fc9ba6c4e9358004d1344ce0010c4c9312769813c4bcb3a5c5f12d80052c002bc95a55000778007040006600024499258000512448e00204489218001692047e001d24791d8001a91c46c93a35000b02328c12845c94a2d0004d8002211444e0017a449118002d400346001b3000398000340044885a15000202128410c41c86a0d000fa20a8240012081a044390121e801103fe00117000a98007140012c7d9f5000c81f27c0fc3dc7e9ec3f8f522a7a4001e20009f000438006a8f03bc789dc3c8ed800378ec3ae0018f00033800758e839e00042398e58006d8e438e001e0388e11d2704001cc6f9bd000871ba6e0ea36e00111000cb1b26c4002e2000c0358d58005f0d434c6b9a50008580061c002c6000550002c8000a4004420003a328c98000440041e002170010918a620c630e0020b0009c18260400036000162f8bd17e5e0c22ec63974320b91965c0cc2de0004c2d8b519a5a0ce2cc67964340b11a2580da2bc7995c4b0ad8002f400176001b42a8a91565440014e000e8298a514e52400232001cb000e48001bc003fe000262789d13e4e0a026c50935000571324c4002c84b92c288951464a40023e000d42489180051c0037e001b82388d8006808c22e0013e2288911e4409021c4990d000928007340014041905000c580024c003fa001ce1f87d0fe3e0801ec408f42107980063400102001ba1d8750ee3a400306001681c8710e6380781be00177000470da36400324358d5000ae0d23440034e001e5000278000b06418e00034188610ca304000a2001f01785d0be2e06616e000aa168598003c85815c338ac1b85510a2a40035a000c6148518005c85013e0016f000a409a264002cc25894138498004f40034a000c81184508e224002ea000ec10841086200480fe00199001168008183c0ee000480e839800840380de0020d0001c06a1a0360ce001d9000fb80004c0000c1785d0011105a164004320000a0a829056144000541384d0001104a124003d60002e088210461003007c1883c0c81d07a0e4003080d835000ab0320c4001c60012e0581502e0a40017e0019d000428001f01003c0881c0480d80034c0032a0008b000360120400a01c0580c030050260203e00c298042b001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x10000010000300000040000000000000000000000000, 0x42169421c04210802000000000000000000000000) ∧
    ClosedState 279 (0x10000010000300000000100000000000000000000000, 0x42169421c04210842000000000000000000000000) :=
⟨(br 187
(br 146
(br 155
(br 119
(pk 9 24 0x6d61a1b872bdf10e6bf63c14ca722fdf1a9e7c69ae8a434dadffac34e1a89c3bb6c944d361ccaa4d594654e8bb3573e2932b0a1aa9c9d0670cb351493ae7da334d89b5cc151d98a9cf90c44762f0a39ab37e9a6c547fb98ef154e804e1c9a8aadb9fd6fd44540102ff5b35cc869d539870732032977ae8d33b7c9a6c0d418cd387c382b0631ecc9054e40a94bbf6bc3ae7c150b249d615386c76158156b0c1cf651dfa3d7900a758a9bb65f2b9b9f9a93bf163c15b0bf52beb57029eb516b839afc496bedf8cb2a4e9d8a9b779055168d5b3840bcf8e7c565c2529573a3c72f27a1b054247adbb9f2b82abf28c2b12fedf44d7d60eb9aa50dfc963d521cd6fc2a8a93a952dcca1b860a995c92e4bcd5b2c799448a373e5725274b4d96bff44bdf4cc72526bdd1ee7d74b4c77321a49955e4c9a9940572ef21a8d25357e9d99a53bdaf3fffc660a865ce2c99d15534c33a5b9a6c5877aceb45abf2847a2709b743a23fe3c860af8a4a5019d3a13bc38b5dbfc8e7e1dd28b09693a4c187dfe1392524581b855726e4917a396a3e42bdfec7844c21452b0ea71e93af231e1654178468fefb)
(br 121
(pk 9 31 0xe8ff64a1531bbc73fee6e4fb3fc520bd17089a3ed1e31b3e9a894370d9b5a67406759af186354dd1b8dbb5e5bad52e53cd5ac514917d663f8be447b6754a3fcee1783fc7acff333b64eb0566f4068dca7922935e243d9ccf59dc25848b7329c46ef8fbc21b77ad1e759af793086db53533edb889d6f5aaefa0bcf699ec5ea92de9c1b9d625d17bca9ab1177fb61cee6ff6bc2dc57d65f60302b8df5c7c4157c7d67766bea736dd2e0dc520a6067a74dbcf8afb7316a245ccf4b7faef5b5f1c22d902a93ae793bc59fef5815f699f415b61d1aa37c20ab3389b70e61da294d4156f1a60bc2a94af2d479ab406efe18eb53824a4673773e4fb6e33455543d79eb456bc07ab198cd8539afa72d87819bcaf0ac6611e930374db25792454aac788ce6ac793ea739f69924243a9cd7d0049f06f0182a95deae02b52cd8d7a5178b6a03869aa0640d9ad)
(br 113
(pk 8 21 0x7fc987361fd0c50c3a39eaf466d7a55f5ee99d3057f7d861deb2923c062bc7ff6e1c1cc55a340dc6d741a492dd2e68ebb2cf67b0ac76ff4a95496ee137b37a06e2b255f439b098c7af73363e2c5a9cd7a5b9f28a3af6e7bcdc4e8bc22cb6bc9215056958f4893726e9d0560585295944a17e3c5e8ac70d7a842ae3922f130f1793b867986536a171961d9b2fc9d549289d5ea299b0b8ad7320ca4c611dfe13f11030daeed5370e9b5152bcde09c392438e4a437ca744eedd8f57)
(br 133
(pk 6 24 0x15593f1f6727754bbc012dc3adca4a2cbf54aac014a41aada36cb875a25971a3e8f6fc2baf596fc2aa355f5df98cbf5d2d5eb47f69b9f7b9ccd79f1257785f7a4ba8cca1b6dc2ad7)
(br 111
(pk 8 23 0x1bd0304a285ebd1dff0f1117fe1876bdb2570b65cec158d78de156b903f8914b45a0e2239bfe97f9037704de92ad1be253eb05463957c47b3525c639270f525a6f1968d4e8e09ffae9eb2bd2aec81c5c0652ab2d533a5bb7fb8ad4e0ac2f24bb0f781854df2e656bc35e2bb77fc6bc882a5bb4d82a8a35ef8b47528f550255c2aa92295ef896aeb5fd8611218a8e67c36928a3b073f8f4453fb8cb44557fc984c88ba33bbe24d82e60066a5bbde215914d62fc497bdf58f575aea70bded280ad55dba559b60185feddfda36bb08ae8e2a0bcef353461d15e15b5e35126e8c51d95caf9b9c39d64d57ff11f1f5b5c4dcfaacee53abc2abbc65d0f5e15a52e8aa57b698ca3474dd85f12ba296fc26ddcf47c758a1367ac2ba5194cb)
(pk 8 27 0x523abec0d8f50b65ecf8c72fcc35214a8c158e415e1e8426e49c88b5249971e527655c7d3d85638d195ca603123b82b5489739457fdb2233af2ee2b915f1f624f6a363026f249774728c4d914497fbfc5709f972bb874a82b28dc5329c896f30abc6330a4abf79164b8bcb74a3cf19defe2f88a658f71dd6dc6f2ebfbd89b1bc557d27415123bbdc70f603255a5d6d35e637b81dff7b255f51f5c05400f7e4f96a2279c25f986faffa036cb873b9bcd782b12ab5d7792b6f4e235fd0bdde6bc924a970d81657bd6d70a9fefa18c6312578befe22398ffff35e8e05995568a2bddc332aed35))))))
(br 145
(pk 7 30 0x1423d4acfa7365fe30ffa9b8a4b4dd8aa4b572740ade5b77b984ed6985cf96928fa1f02dad4e7eb7eeaf5ae0a053e535630f8aa6d31ebdb72f8a463bd4353969e49a828aad76fd98a561b39196d)
(br 161
(br 140
(pk 7 30 0x25b970ef674e9dbfd5630e6b77e454e68dc9d28ef92cfc4ebc9062bdfdd9cf2477b71bf44f3ae74e5c97030fe97627bafc57fc90ef598b737e6f019371159b78c5be1e3f990cd8ab8a4a973ad)
(br 100
(pk 8 23 0x7b77e6d5ecf70199f7fc76dabe55cd1d0bdc7752179277ee45f58be5c3a065b57518d9fdbe506770bb6adfee1cf6f263152b6e51a4e844699e96d5d0315319e496d97e21e56fda596e77195f5cedaf72ba5deb330b85066c63d03381651fb2b99bb6492aafaa28b4b893ecae519157d51960f196d32a06d63c8cc7aedbc5b3288c9194b6d2f816453b7c417f8b9d2d3925181c55136627c43b6c0b35a2e8851d1496d6339c45b5f18196c29167aced0322947b53d95422c65bb32da07c38ae51519162de8b0f1019d3a68c49e41503147b4dee4cd9efb38e4b4e85eb70e5b82be26f83029f141db2dd11918bb40cc65b9af5a1aca36c14da8aa86acd946cc5cc67c4faaf1368e9696d5c3e890169f2dcd315)
(pk 9 31 0x317ad9b8d7d4d48a973bbf5d81a93af59cde32da2d4d43fbe23eacd6519ce51665a1d7452e4dc5ea95cdbe6ffeb6e77e40ddad28f38ca552bc3b56329db7f7f8cc45f75a9be22e4a328abb8c545a143e5682b11f565771829467a1a372664bfc54484b6671362afe7bb69df8f54619fc24acee1cd6519895cb41595e1eb6f8822fc4c59b7c7e0aa3728c1e26dfa4fb3fcbf6ff1f8ebdf5a1159c90c59edc3de30c6b5f10a3d6cc013b27cb4c0ef97182dbf3e201eaca30bdee5bba6a1315ae4fd2aacd5cfd7f3e2cdba67f05e70fd6fcfd5efac4ad96cf896b1815c9145bf8f3b8c73fa396231f5942b6479d8cce8ce6b3346a6bc2f5e81c4dd6faf7c54abd6ef73e32c2a98c1b9149f03bf649b55b2d3333966ca93ac0e51914cd37f89e8739d7f266633b57988fc005d76cb4d9b6019ce2a22adfa7c4ad45adbbf47a7f1f1494563d43525199ffce5577c51abadb3e05e287e215e777e5189f9b89f794e6076dcecb4c9a9d8f56917e9f1626f6f9adc612b747d87ba34cfc95393a6f3b7caa52e3e2170a975ea2957b73e21e7c42b1f14b91136720f6dccbbfcc46467b415df3dbf97bfae31e4482ea35bd7)))
(br 143
(pk 1 0 0x135)
(br 153
(pk 7 26 0x391c9197230d9b30bb515b8a48d2b94648ec4c49ada300cfed9f128e56e9b88f2be3c2dc9a6a0b098b945d1eccf676c4df1b15efd2d452f61f55426f2a7395d0b95da3770977763c7a4a4cf2b7e8671fc5829237a229da48f51a889acaea74ba18486c2e337763088a6561f990c85)
(br 179
(pk 0 0 0x0)
(br 165
(br 135
(pk 9 35 0x19b3b85e4546a62792dd2dc56a9319460081deefd21bbe17adc67a3cb58beec77dfedbae67e92ddcfc8676f711e722f8ffe21528d6ae81f6e61789b2511313f39432fbf8ee736b8dbfc9fc52d75543a43c29217816153e55c86d68b2510ddc457345b5c0b22fc44bc32a070f555f712ddcfc777c77f98b3198e8f3f19b1cb394e62909274bf352df986e8424509d7f5f1872d59fe0162f57334d4ef9c31bfb08c39fa5b8f49275730a17f2bcaef7e749f9067462ec9ace60392833974e4aeee490a9dd526374dc393a72249cfd640de40ac940b74c63b99378b4a9dcbf1e96e17f182a3b9252f88257331b58922f4ddb77adbfc7b4dff9c5f5196989be172761ea745ffaf3c94292a9f89f5e2bc2b7c47ae1ddc66f8ce61dafb187447239f9b8f217b7fedd847f5ac78e673312374dd9946319e9ac3c833fbc30e56bd69551330bd37497bdcc62399cc4939fe939cd49a97dddb)
(br 139
(pk 8 26 0x241215949ebbf7ace5f8a913b52d30eab942b57c5c60dff3e456ddfd56152e62fef6e8ff0dc8ffae926b14e258f7b855ae6b0a45e14ec762d449fce414133988aaedbb5d751a8c38a5cf3533478d326a25034305738a59869b6ae3f8be49f2fc1595f84c224121e760563049f957b72ad5c2bb8b8415fe8b73e357ae6dcf70eaa6ae0315ee417f39f11ea84c676b7e721cd9fec7b9ca426ee974254286e77f7708a7e4aedcd7b1e8d44d85eb9af4f230ee73905df)
(pk 9 33 0x2ff0338d360f00b0f5f287360ce9b717f8281ca6cace5782b73ec2be5195db3854bf06717ee6a7b634c3cdb3d719fa2a42be70179d37292db353937c23cb1e3c5a6234b4f1e4eadfa9cfec28d4cc15f12fd242a0536c15c35cc1fe8ddaef5802da93a8d54e660abe2f0aa720a3d2fdeb22c33628d44ebc8158bc157c57eff484b6e59ff0cf928d8c4372e367fbd74e7c44919e4ad48d66a0799d58a94d43a921529b3c98edec96f7c9a988e74a31b6127f19ab854b4cf9075f28ef99ff85d8c2ed14d621af855b3aa4d6cff086bf6c19c15d963ca3154e535f71555f39da11f48d17efe4934db396ea90e9d30698aaf819dbe834d7dcf9578afc7853c388df88f946a6aa111bb38a32aaa5ae337ceff2735fa0cf8c6e46eec5730fc96b8f2a4c6a163df28346fee7f18f7ed9eb38c417e2a97b9fc235b5f88fe014d4a16203abc237e257dbfb63d01d5c2ffc47a579a63c9ff8c431503d3b1edf725eb59101172df3192ad49db605b1ee3538b6ac8a575d3b459f8be0f77)))
(pk 4 12 0xec542e3e8d335b1e67c47a56f925752d9))))))))
(br 170
(br 180
(br 161
(pk 8 28 0xd9fe489566bf52e4d76a0675e9f2abe737af7f26b183ee4661492be5133291fe7839c3b9e08df6641cd5f49d7e9cb9f1f87dcfc693fccbd33b60ce7b7dfbeb70e4de70fadfbcd6e566aa6ad862a6ea97eeb934cee90d3722a782bf504468472d75d40c52821f6f9ced6b709175b3b5e48a4661d908ce6e4ad6e090dc2e090ac92d728ff30fcb773fe8f973c859b02ca671fa6e1d7e8a41c79ebdb19adefed2f4738905331f82b04eb8a5be4f816ded68d4600ce9d3f148667fddf28f99e6f268c2b9ca1f90e5aaa38f135c2ecc0a28ef5064e819db5c699b9df234e421ac3eccef63f8239169d0a344687dd19eb3c5a062c3ad37c9f3ecf917f9f3521739ee90c3ef6cca973ad62360e4cb)
(pk 8 27 0x369532a0926496b024525bb5b5f8d04c58d70650f7cd4b25c340d9b0f99af88819ce5e6ab14bf5b2ef051faf5be9a51a6a120f88d31b319cd117e82a6adf73a0af5aeefb64d5b82282b3f8251af5030fe4961cf2df2fdeb3fb9c9ab373e3191962a48f66c0b18caaf96fb58bee7a7f6098485feda834b3a639c93d701b36a10fa638b2fca95b86392a14dcbf7e9689b9ff616f2d2a8b40cca6303b6bc5622af96c88ab454588d3952da9adf44b5f42b5d6fbc5b862b36533a7897cb6fe4ea19cc6a2108a43ead5eb6aa116f2c794191873c63112f9c8b7a161254c936f5b56ba5a6abeb65166543778b84aad7fd7c3e9bbf556d76fa5a6aef169f8e60631c5b69d395994e7834b8cdd))
(br 186
(br 209
(pk 6 19 0x155bf041f2ce775c79a129b36819d8cf5918e1a6b22cb1a6ba340f1b23a0db36776d918dff9e27cb2d13cd331a5f7ff6ace8886c8d51b46ef)
(br 141
(pk 7 31 0x33f5892d06eb7e293bf75bf5cf96fde4a75f199e9c3bfbcdcf35b2df1acbf45a336add0ce2bb69aa067641b6911de586c77ba419556623507a36f9fc29e7c758d8e7e0c55e76a8cdbeaaed1b4ca556b1ce376de67d7a1dd209175c0676a9f3065f6bbb289b5e1da34d4a3ce33b3af3275ae5f35ddcb8e1f)
(br 163
(pk 6 25 0x1998c455af63f0b6848d7704d5bebc27fa093d3d60e867e34520ae702516f91f933dd488dff03ed4a2136b45b46072350cf06ef3bef43613d73bf64be8ea7)
(pk 9 27 0x3d35883faffec3f8e61518a4f6821473e7d220e7c39c571608c7e729d7d76593dd9dfd393e0aeb9d447e5f96e1c73fb8e1f8f92dcef5efa5cec44b59974c677b20fc4b092a14ccfd9ea92556eba0e6e78235c5952b769eb8acd66332a6a4b8e5f39fe7458c6449ed9c73f2e3ed4bbc38f6e770e9acb1f1f968c7b2970faece1f7f9d1f251b6a9e0a5945ba65a6d9dc565a2280cd368c8d51478c18d531a6e4b73f4cb4bea283346967f3cf5e791c7c5f5a7ecaac58454d8fcecd5da7ca0cca9aadce7dae189b9ae1ac56e76b94d82b7c7eb9bf4a309b60730fe5f8e86b622bd14bf466efeb391bedb463d96bb9d6741c9ef63f435d4b96b7d6c365f3b6def0b8cc7eb99465b90e79ed6851adcf22e037e9f27a5b9dcca5f73e25b49faeef738dab34b778fdaeb25b1373d4a96eda257d0db5dc566b555fa3f4377cb9047a2d8696a2fd6d7396ee2b35c196cb2654b6d1f3f43e44eca2da7677432d1eadb5c22e6a6b2dc2f31a636d0fac89173d96a5d2a172dee93))))
(br 198
(pk 8 26 0x651b56ea31ea3c4fef3055489cf36bfe4554bf47acff3fc723f4c058ee9b8ac0d4ed844e091e2ca47ba28aeb5e3c316838c666062ccd5de778b2bf162088f4c65163e0fdb0789b999cf90aacce5a72c97d303ffe1f58c3ead35edc707c2a2d840e86d913328c9dbbdac265b3d70d3cb645c3bcd6b7cb7debd1ce554396485162a878b4c74e1e3c248f2c8f0496eb459ac34f7cc21f45e3f51f326f6c97de470f3d16dd6b90c3e155765935b619cb9e26435f5b92c73f2e397dced939c2535260fa3db4f2c88a8fd81f399d7db52d1d3569b3def96e6fad305d645928de68f16d4b469ec16653b59d19a1)
(pk 8 26 0x4a0c72dc3d3088f96df7c888425b19c35a5b51b5c66f9c790e0fb3e51a7bd1ace84c6c6b9a1472ee83fde3df0e956ff3285ed94d1fa8a6a4135d15adde0fdb3b110f00f4ba7ff0e71a4c120f930da8c51c1acea3a56df32d09aea94bbd676ce18f87826b0f2f81fcea1419cb5d2e0a8b4f3b8e35db2858fda07ad1fc44b2b6a125fb1f01ed6242de5c98630f47316e81fc91a41d0b46a923cd655ad862da5fb508987c7e972dba738b9030968cbe4687d75428b2ca7a1903962767422b683134f652790c89acecb4b773a2ca950bba5643b6ba0f0ba6adbb241bda79e56d2e3f053931b6a9584994447a265f6ccdf3))))
(br 114
(br 134
(pk 6 14 0x4f82e3739d67206eb9c784efd69afde332d2616f186c7a1b9c6944f2f1922d431150e7a6b9c649e942125c987e9fde2577a7b915)
(br 166
(pk 9 25 0x9a89906790fd6666f0927cb28bb3d79ae3282500fcc99ca12bde71c0acf39e5a6ab3a4a32e4321067b1a05c3278562359d5788bf90a848ce4d6d9f07b2ddc1ebc569c9653cfc305bfd6dbd7adf999d9b7e9dc2f3ac2a932de11de9c5eba63328e5d0b5cc2834f3ca729e594f1c3704e8942e5dfa56d711a523a844c0d95317eaceb3e142a7875fe0674d4eb7ad844fad3b9ed48c2269aa7a9470c54f127b3ed709ea89782c20dcd6264f93e1bf4eebf2a5849e674e614f90c99ac541f1f991df1e66d2f18ec73eb7e54eafb5159d29fcc76af35c71531dcfb92185679990352988780d264f83d0c0af5d357e8f46cf37188d6d6486514b02b66c2baf1cf33d0bcf34f9a8439f429f284c87b8e1b8c877aa9f28ddfa56cf92f090669e76c8ef3278b37ecaf0f284de86663f4b359309f50fb07bcdae819bddc432215f2fd89a69dcec156f1bc8cc48e1ee4f66f73998fd34e4c56c1edf11e268e0914dcb4f13137b5dabe6338f1524fabc6c387379ad3586baa4facece7183c4c944686a1579c9)
(br 174
(pk 8 28 0xc22ad50353798c3519d4e2fac8f30a868b2becce6617d65da0c6af1fb10c7d2e833b7b269678c98dee4199cfab2e753a199f4d2321e3c37f1adb174d1696a939c02f979af186a068b13ede6b04578f2c86999467e73cd31f213f42fef17e59ce73e3e1985141f543c695d49cefd39d476c67c3ef4dc88a64614b7ed0a0d033199f549bce4a72ffb4585e323f74190acbee9bd85ff6c43a5d31fcecce234d2d459c9ac3c6f4d4f166df128ccf88c87e675ae6c784ff4976283390ebda2c1e96a93d09862a328f1fa5dc683ba6b05f34ec8ce463d37aa6497329c8a82ca26ab6487a51b32a5d61530f7aecf)
(pk 9 33 0x2d989bca99a764d46292e788ed7cf3179162a23259f497c5539ac7e0f12e1a41b99ac61c9d3accd3c45ce9adfeb71c4f97114bc24f1f54d942108fa23e30a1637bf27c2ff6b85e8ea779ac85ecb0d6ff4dc464b868ecc9d2285ec7afa71a86092e48f4830e7bf47e13f1db29cc2f53ae6971ff9893e76cf6eedf135397b40daa82b6fd9f8438d92e285f3d8f7e994d6b63f2f8349827c7fe6f71d6c4c88452ef322ad8f44c1a4f92c7bf4d6658325b7fb13cccd2efd433a897ce506d9315b6f88878e39fde1981fe66b6aa4854e4eb8e41539c3e3c4d98b9f333ad3571a4cb4184226c3ce35c7fe6e725f197dbeb60f311377b08f8ef2ff8d648e22cf7ad84e49f07bbde6595a3a4f2a4591d260593e5654bb0f9bce46c0f73b8cd7ef132cbe2722335a5995d435))))
(br 134
(br 178
(pk 8 27 0x526410b1adaa6a5f2bcd6d90da49de26726d58d592d918f30639818cbce050356fdaa6b6c86d26db3fc0b739cbe769dc1f626ddf3d9c91045c8a83d0d5b359e5cea2df3ba06221511cac7b7fdbfce4a63906572d9e04299d05e46940b11098fe3ca10a88d3c798e05429de49ef7c1589bf437ae056bd4d5853702bac950cbe8363c2e1b193b9042d0d45433163d8535f67be30365ca7e70298e3ee71660d2b0b86c6489217b2615fd9144151e6d51459c9ac7f8b442aa81551e520569bf59eedf800c51e166e255056ad1eb6b7e75a6af74ff284471e7ad37a7017ae2ba0f19de7b3)
(br 186
(br 111
(pk 8 26 0x774d4e69a8025a86db4451d4e87561506355179dc369cc77b98504ddd0f9c8c2f14506a37484418e53c0cd6e1dce47763b86059a02b5fec1b260b3ab94fc84d4f7b22b55fcc85f114bac9e2a8b2f9e5ec758bd6d06b7e4efb7acd61f4188cc5169cc9d11c2147a6ba286c2e76260d7cff5a8b0aaa152bd7914465221a28eb29cff11c5480c6bd5ca436a71185f7a5551fe154e6efd9febd0bf181b1b863251eaf5edbfc4dad9dcf22dcd478158e22ed43e9597c5adb12ff6348f06e1c4486631d61a1cd2a6bd052ee718d14da9170e6b2fbb39e2c946be68f8cd50bbb091c6db4b68e6222b27b2d97e8931ebf63ac74dabdab047fd04ebf5a395463908c71fe0c567cf595d6fe5457c24f11f4567ad)
(pk 8 29 0x27f0e3ecf40c361704de10d17dc2be4d62dc68fd019dd1c3acf47eefe5ce1d3a790379c70ec689453cedc677229af4bb8d7e8feaa51224f3b93ab02a7756aab870db9c8ac28b06ef9cefb0a2cfd59cce7b3411836ae52e743b6056847d3d99fdaa566fb1b095e6340def3bf687a2e55933b8f83bd6b7dcf562d9e146fc592308ae68b564ef5f41613b16fb7388c9f051f15735f3ed8b446f74417bd0ebf8a847d68cd69e267cae17234f5280b3cbe3f11769dcf29a8e229706e196f9e9c4a0a869acc4ee17473c8fc4535b77e9d897d91a85dbe833b3b88ceb1fbf63fc9d5ea3713d7))
(br 218
(pk 9 34 0x290f81a87306bbcd6c784314898359aae6e55f38cf6a4df1faaf94140c05618abc69da66b8e6ab17fd988a0657816da72da899447dde1aa2b1cf8ed114d40c0b2bc285e33c663b6fb6a158fec0a8bfc85e2290be3c156139cdad00f8acdc344ded3d8f6d4a6702c4cefd056a3ae4f8cdc74e1be2ad57b6681b6ac79180d396141538fbe23b3fe299da37ff558f5a68f6a2d058b4b59e0ac677c82b4e4d26cc62a3c152327ed85a16face1dfaceb54a89b331ada989ad44520a93d6b1ed873bc5a380d0302bdf11eaa33b3671d39ab676788231328f48415b36cecdaf5353dde6d43fedf272174ac035defd4d33358bd58a53df2da817f127c674223feace40b11a438f3d31e4685cef107cec6526ac4be4c0d439b7d05034582b1edab6933ab2720aa1fb0433c4d1530f197d033587d8f02cf137b27ed427cedacc6631763cc3396d0379c39824cd6971af73a2cd6ff87ce42bbe32a2c5c979b560a8f2149ee4edc7deb48719ce32353a5)
(pk 8 31 0xa3c62729e25137ad161573aef6d099e89b0377ce5ecee33ef93b1955e798f259b56356aca3bfc6b472291fa5d166b66ccfb5447a7894ce578f53dedc71c57b1e67cae3d46f6c5a36d7095ec295ef8b3fc2a4fe323208dab6ad7b148b5c8b6d1e329e8ff71a42a265054af97e9348c7b420510c8f0b5d210bae667cc2ecb50d2bd5d2a06715b3e41cd81695be2155119359d896185c15625128bd7aaf68199f8e1d7aaf885d0f873d64bb417310a913d932785e457b139a775a4135915b44c527711f38ec4c6c7a53bda7b5c363f3b8715cfe748f8d982db63d4671199d0da3be2fd4ddf29f19a7bd915c6efbd))))
(br 126
(br 186
(br 206
(br 178
(pk 5 13 0xf336bf43e59e67a979a56da65715bfe632fa50d88c2ae3)
(pk 9 29 0x1ef636e4d53c54abdbfe467533a1cf0a85fd667f81a88e13e5bcdb93eaaf18dee67a227cc511937291137a8b9d5e0ba3451edba6f749be8cf61bfbf548a5452b3dcbb1587ccc1eee4105596510f4dd76e6f38e37b6a8063d55495e60526e24a351399f8cde86a66233bf733cf500d4e1095e3db99732926ef3ba0f839adfac7a82be93729119dcde6d5e7ec94b77555e2ac8a67262abc77fb5f59c57fc8d1f9b3e18d4dcf13466d51d866e13536cff2912a3467df251ee3154bec68537761c0529befd7afd09239bccc1e46468a4d1dd1b0597cbe29fefc8d2bca304db53e17bf6675b7095dff988446d00c4ce092c9491cb23e4f25a21b1f33cb2da7747432bd9952de150cf46057468d41f9fe1fbab44776f626eee4cf8b1afd11a2af325dd252e89bcdc6aaac9f93cbdb68b0e6860f22afa2d5f119e4ecc5349614c6d18f43e4fc2068d9ddecdfde4dd1fe68ca545c60a6714ac962a9ddfdf8421b1806f39baaa578f50d4032abb726e52a3c6fba37ad2a61a91c54da9bd05de9eb3a2c52b15061f5ea3ff3fc8fffd23c6674d86ce67510eff1da80ce7698ad04360f7b6ce67ca37780286a46be497bf16496e8f8cdd5e0967f7e4f57a386d76a42aeb))
(br 182
(pk 8 28 0x13254b41312dca37eaaa4bdb037cdf19aa183e4ad881a4d2a3f430e66bda5d0f1bffe12939a334d378fc3ff38b3ccc696c21787cde1bef1f1da29332dc951659378505362f0d7c51645f1bfe5bbf50d355344daab5496e7a2c9860c55458f5521b5b332dcdf4e1ea0c2f73ada5686715544c6c2d94d4b779a9d752c1eee0684a55162a907352ddc6a22a4191107b38c564de1b20ff4eb8e3f4341e558499b6a58563944892bb)
(br 230
(br 98
(pk 7 28 0x6bdadfc17c4af0a83fd734d47e4b71a1fad992fbc8b55f99807743e77edebe91ae113d86ae5c0a8a02cf29b1f915de2bfcd29b773de946057af3fc66abe7c1172e0854f8aaf9cdce7b66d36cf2dfc731854c695ee328c3600b4624454179a6e0996ab3d)
(br 50
(pk 7 18 0xa79d58fcee9a590f8f34a08483565f9e2c8fa3af4ef6b8eadce8d5fa4573e9baf4be7589b084ee57cb0c534453e0c4cc65f2cb8d2b257ed12da6a3643132cb792cde4e73c1b820f5f535ecb28eb61f513d)
(br 210
(pk 7 19 0xe3638f52c962a476f115b6113779edddf10f52e0a1226cff2d0a9559aadcf1699a5a52381fa3ba9a3e5f163738af82bd3118e699f2bc41e0ff9a9b72d55fe8ef84f9ba7c998d93c8ed23a59be6e4fe3)
(pk 9 30 0x6d3094faabeb13e36e2b16f7ff245fc5aaaa85447c706c3fcab290b3be28fb73e58c003ab28edf883df83fcbe77555b7778a459c021378483748e74da0c45ec961eb6aae8c0039ebd314a3cd3ffa2bc95fababd11ee7c3600aab40316bf42504c57b9fe0253ea3d45403406d56dd55331bf07fbf477470e6d507fbf5689fab75a6855a7c4bcc7ea01be20063a6d9aaa23d35456d64455d9b8634d6790636771dc59d653441d5c7042153716b78b6efd3e0066f70e9a24baa2ec4a120ae1d35078d4d90df137a6b0a5663405f8a1abf56ccd6fd449679f157863536b231b743623f00c51e3196528cf8f8943e634161f88a3ef45b562d9513e55bad847e578a3d462475fe956621f432bc8a23d554a8547ecc7c8873fcab67fb6e4a4f82aaa27edbf436578032e84cdf68efca37e9b5554c523cdee6035e2825d6e312bb4fbbc0844a187dce0a965338fda31509aa7c482bbd84be0065925b61b13f7410aebd6a01899d459fe08455fa758019bd68c2241b04c17c4ed7585453774d96495a34371bf4132ec031f801bcc6fdb73d675adab3e5f1433b07f8548a57b8c4c246bc01a0a6ecdace0698d130052d55085f128d0de6294dd84eb3d))))
(pk 9 25 0x67cbb3d2cda5d4a3591ac89f4351b3b84d6888c160c2b1c67d69751cc6bbdfa770a815ed2b0a8abf788f985444d2ebd4abf5bc9e1fbcec22cf453e155dab155f892b46152d26b746b59660be1b8ff0dcaf00307faa43a54884b206ea3d3148646ab21afea6e7a43257575596b21f77984cc6cde10b9f0a4f9719f38cd843fd9fe57a1aa789462cdd25cf5375b0ad393704240d2d3e4b0ab23d02cf432d14b6efd0a7da1d4a53cb7e8e7971cbd9e0849f3d1280367c25e70b3c316428425a297e86e5bf61770237eb3eba9cd375ef38f4525ac356042cf92b55fa3fe61869c9f13e79a7ed68fbf36d59567a7586d655276165dfb3fd6d3ec29a931d878cff3ad376aacebe24696e5783fc2154a3a7ddfd102f9e591f9bd6751ce7962328f367539454f35235cce31aa6fbf20ed28c764ce474f7ac4c942f6d55bf4a3f336aaf0956363be8d9f14854eff8c17f99fa0189))))
(br 178
(pk 9 29 0x11d3a327725d2c8a86be8f416793dcbd86c09547d4b1e2757a2563ded062aac3946522302c2b6c75adfcb2de120c8402a514782d7f85519f00ca67500ce675af9f33cd147ac3439b640b4d52cd5f633e59419367f88c9e058eb64a8315664f193f7d964c58f39256a9940b0567a1ba118077a3d3363e6eab2ac86969bb36cff4bb373b9e39560b4d42a5f194f4dc8a1f41d549ee46dd9bcf1e4b15ecd33ae7c2a972f935da67cc46528cc889bb315523ca36cb6f3ac873ce86069925b698c3afa4dd153ef402b25e75cd2e22e7fcc3c7c42854f5aaf6e519b799d5ea5ce537e30ceaa7a311b1ec2f78f756837ac14e4a377884836e9cbd1981b069596bcd8f7b25a17e965b3aae8985df956f582bf302b5191ac35f5cf8fd3997e57fcdceb67f914827abd14e7a597182a0cb8a44ead13d3aa74773bcd1fe8299d61b62c8da8bf4370c98d71af96ce77cad524131b0adb9d4d57bb4f3d53bc3c06c71396ff9ac9679b1230346c1b836c84d64ee2c91333917)
(br 210
(br 166
(pk 7 24 0x9f00a0b4f86f5d4fb3f1cb535aff333b89d0aa54cfb641b3cb3b1ca3123799f4d6bfc5251ba1d6e28169f772788899ac1a6f14a3904f4cfae804bacc00d00c7737d54efdd379b099dde62a8894f1d745c863d4bb8c5273d13cc2bf4b56c02eeb3557e4059e9d9a8bf7e47a4f8d95fe236abdbef14f4f17995e20f7e2928f361bd9c538567a6abfcd63f6aa5)
(br 173
(pk 6 25 0x37c71454e3d1379d5ad9bd039e76973599f415b0d91f6bf5f14d1fbfed9378989206cdaaa006cc9a2e464bd191e424d5a1f)
(br 176
(pk 6 15 0x15667b39d366b37a0c8cbf4840d5a554423386a1ee8c53a7c48de0b89778f50d56ca327d3d032bd8ffd048f9a3a1)
(br 182
(pk 8 26 0x7e834f5b14a8aa2a67c26eebfe6b0ab551e955a2b64acd718e78ea2ba75a5c14baf58fc0b66dcfb3fceb510d1e9e56c3ce34533cd4acca9a934d30e6c2c7918a34d499566b0ab8ac604cd4b39d95c393a260f6174df24a95b90aa5da1328f5c626a731d9034cd6cd1890a87319f96e3136c9298d85d8b556634b1eb8ce4ecc7bcdabab60096aaaa75bf67fb8ca2959b3313319c9ac7ca27296ef13538f424159b6f10c24a4c6e31e8998a891)
(pk 8 30 0x1ca19cca1ec0d44deef26a2a51ba77954a167c4fbf5473c1e396221a89bd84557b538294632ac5666a7135a163964d27dd6668f33fb427035d9fecccde6d973c95542c7b69bc2986fa6512f3eda55a329e06ff8c6ed45cfc53cc2544140b6c86ecdb032084cb25dbdcee433bac45a7e6b1c520d091ae352beb5f50cecde6b40d347e62f7de3cee879478d28a25e8215a126f33515d1e8dacd6ac7166affa85771e27e1cf1c59ef333e75b9dcceef8184fd0a6becc41ee32352b47aa1f2889f129ab6e707989acccde444fa0666f69a98f5bfa72bc4ee6ccd94ecfbe29e2b3aa12bc9afb6a828bcf73cc67c4544fbf546293f4cee89d6f8e474f18f4c4f86e479e26b13f744b9e9ab6e297798aea9d6f364f3b2d3f6aa9556f3355cdc0b)))))
(pk 8 26 0x2bc4b1a297cbbf7999a19933e6d9ea2cff3acf39aa1a8dee463e674dbe6699e6520a63eac76b6f66f05590cb8d3de6f59c84daf0562cb15107aac483aca6859a53b90d638de4786da302df10030483c9422f6e14d5b07a3f99e6124c6b6632a388ae675bf5ff359bd39a2d34c4b72ca8688324caa331b037d61dea81be60b23964dee44d0a6fef170e7f38e326b3d6b2312318e119f772ce910c48c6c0d8b19cd0f56fbc2c8ba699f0d9df6411f0606336f1bd9b5b5556748ff16ca6a861b9e02d9fe33aab37ec8ea119a85c3fb3de6c1e9ae75b190d92d64deaf048c5ce73c0dedb7966d0bcad6cf61e8377b1ee422acae6db8e4232a8afa19e971cf3a699b62b6310b89afcd09c8ff6846f3ef3687a5a7))))
(br 118
(br 186
(br 143
(pk 7 25 0x268aad72ddeb36a463f7fd2b6ca06b47b087cc53516fc5d054e4a26c7e53c18c48c3f28f5c3fb6775925454b7e55dccccd77acb99f9985c54d7b633fce73ad73ecff8e6b96fc2bd65b99adaf83e77eee9a8c67e818425b97d1c594f84eac775a4a0f20be435d636a4c6c799f9102b1c8fae630db0bb26b164b84ad8d2a557fd14b7458d7831d6c15559ae4e6a7654bbcf)
(br 141
(pk 6 20 0xa9f7cefd7c96fd9af56c827e3b39e89e4eb5ed59ad2cb651963f33230c41b47d8cfaf8a2bfeb2deb8970d5b35a5617cff39f9f459ce68fce6c711)
(pk 9 28 0x413b13523c199f31a06a0a9182ac63d18e7c0613a2a7e7ace8a4fc2475f43991caa1f1fb5d849b063828ee777ef380c2d31a71df2f8f3ac3ec66f695617191efaee592c71fbe7516475979a06ee4072e0fb3cf934df12d368dae1a7ce87f35f6a2470e6d93781aa8999e678c7854f2ca75f27f0e4527a19d7a8f173b061fbdbb0565d2ff1ed8d3533398d4198b09d96445ac1527fb9a558d92c6d799dcee37cf3a47578c73c4779a91a73ee334c77a11f48e6b7b73ba30d8a1a79b523c9db8ac7ee773ee31bea4a6d2b2fa5cd69a941dff65b6516666251f331bfec2f8a69286cb22eb61acdaa84c6ee1b41cd61715b643e9a81b173bb46d726b1bf52ade623bc5944882eb71066a1a0baf85477f60ce685ccfbb8d7c58a332ad4b725d3e4d5a4d36aeec68d4be9a92e1a164a46c2b6c9af885fe17715566222e9be49a868fa4a6b1ed48f6dabbbb12d887371a656c87d0306e2cdeb7ea90b22ef65ac6970f6d96e9a7661c11f425362d8b2fa3c50622654b2540cde9512bd68aff85bb5e3d2ca57d88a537351356326b057d30e7c4b7ed7821b1a650d9d67f92fb579856a6793)))
(br 176
(pk 0 0 0x0)
(br 166
(pk 8 25 0x1316cf7acbe763d67d30bb07b8ac3e75ed067548ace542cf82a0b2e73d698888347e253223dec4605a9f1e3bfd3585a1f1c398e6b5785ccdbb9875c3e94f3d0183ce4af410ccf3d2937326b0bbbf133b8a48ae58973cece5b39ae2e6b0fa731cee57f9877aa05151af9b9e959ab8496474d6157994de76e4d753f98771c39b3e0ab6cd736d93b4a87c1a626b37bfe81a6b54ed35173ee74a25679bde6579d9ac0b2619bb7e9f334d433a9cb5b5e67e8042ff4f133e02f5ddc8e0f03ff45ea4d5035d8f334e9c4a52579ac4d6402f0bbf29d6a261763ccfb36590f415ea9dcafe3)
(pk 9 24 0xc53cf58e685cf8fc8ac9f18c8658766bc7e837aeadb5427a11b5ad8c668be9ace49e2f3d264d4cfa8b1e66cd98d0345828cabecf7fc2a9ab422cf61510344d98fd2a8b5f5ff315b4d5f0da15c9438f2d334ad2a6b1966aff8fd36a43e0698ce78c279ecb136f12e7834a34ba69ac2a1af0d4d35f1bcc465f5b287681a3e641c73566d8f13ab59539da85ae4f721f5b2faa7d944e4c5eb3596ada2c46f61e1acfa4715148f4a1f8929c68eb584624c3e12ed193b2f994a1962311ed54759167649aee1d9897cfa0f470a8cfed0f8683e723b1346e6f128c69acea0c4623cd6dab28e0f2218d3288c94e4b499d854f38e776f0b3aa8302c467282b3a9a268369fe2ab03529dc55ea81683119cacec714ba6d4ee73962237c9ad9fedacdaac9bf129c55b228d282b844c627a226f23bbb8ea415069bd1ce5ae4a598b17))))
(br 166
(br 186
(pk 8 22 0xba9e71a06af8de22ae67d741a1ab6735aebe61aaae727d6c147d2d2f608f5b3c704233faeee73fe9b49e33decd64fb674350aa9a8cffb199477639ce1e13779633e3e0f4cc533c2a3f5153bdbf5be4d70b78b54f2798b679a8be7a86ae67199f8ac9fb504ed34de6b54a52bc8e96e2b20fcc4cd623a9f9ca2525f3b8cfc356d39c7d662ce33ef3109ce9f1fb5ca7e336adbab225c73333ec2da6d593b0e66f0994b8c4ba22a4b18cd459c4c2a76d729b3bdd17)
(br 210
(pk 8 27 0x1685789b79eb9c52826adb3e76ae85408454c4cfb089977547c5aee173b8a4459e86e36dd5e9ab9c2ac2daba3f48540320853a6c2f2c1fdf06fa75b5e89ae947bf7e47d508de3ea3e602b4638de159ea76f85c8fe60a2756ad95ffb4ef37174b6794f1ceed533ecca250c727c1b08b59f27969b90f7693717337cece10d6def17fccfa567a69f5ea74d8e4377412eb31df6b7c11e53b9157b6ff29fcc0ff17f99f085428e17206eedb83c29bffa0563b64de760d2fc3e839cf17ebfe67e7b36d87e3d70b991a9c538f4cd3c4b4cfb56bfe6a26ffa5623ca25a3acb61bcccce9d38e768cf91e1328fff424d78b3c52e7718ceea6a53e4e9b1b)
(pk 9 31 0x184facda568363dfa152c8d5153b74c214d3141bd667dece43ae19448a7966cfac243651499ae6da9aa0cf2785358ed64721e9405725961f30fa0a508dbf4b24bbbb782a35e6ee9743e593902c5c13e566bb7c3738421f152799a3ba7746f4f99f63c7a591cf35195b19ed40c465d9a726f31e3ff6339e4f3d2790f69360823cdfcb1fae6b66b07854a4b9ae15ce728e5187c9f0878c374e12eddf1e681afa792fe65183d8f390bb69e7fbae6bef815f1bbf14b9cbd34c3678f2dc6bacdb6a5cbdb71fe66de7674a723d1035e634ccfdd35fd9af6c8ee42e6bbce781ad566ddfa9c2e97c782ac4c7b543db4bbbe7be3aff2060d5902b0cb24ac0cd6dfe9a62e30798ff6759859f394777eb3a5a8a5ce1405c6cf55aff97e6291673d2d3ea0c2c82a4ec33ea8b7c7e6b0b8294b82a19f4b63899c9ddbc43473790191fcff54e0a6a96469fd79acf7be7202ee9880b18a79db3e9687d1759d66dd3627994733e772c9d362abc6a72c8f51cee0f762c948a13e8b82a4d995f37)))
(pk 8 28 0x2f933b84da5533e7935f79df0d8f71898c9b5818be2cc189b8d8f9a03769e86534be86f341a6a81b1ee71eb7dc66266c9ffc26c61e6b6b7e827d0d05318a8e315a2436d660dab3fb56fdff1eb17187a1a1736992fa189a899a4bb127bc17266b33e6340ccceea466f30f07af761f317fd2552ef6f18ad875c8b61a9cd0374dce863d053598d8f338b2d83cfae857d612c935630f6ae496c2b3b156f386436bd0328d35736d77af985bc6186ab0a1628374b855eb77c105e0ac28a492ad39b2d1248bfa13284215379dbfece78836fe182b2c38f61a894606a5563deb0bc51573054d678c734a2bf73b7dc50f988b3c56e3359deec76cd520f37fb))))))))
(br 177
(br 159
(br 174
(pk 8 27 0x16a783b1e7d4093e4874cda8ece4fff8fca324fb2fd52f34b8495b35ef16bbd7c765f5671a3492f89d3c67946c7bd6dadb875b50fbbde6f72d0c26b3c47d26e86337cc6ec9374fd2dce00959f8c4d6a52b7fded0d6e4f79b8dc39909c97e34373a58a7f7b502ef3daf876c6ef070ca40c99613ffc247ac2050745916be2fafc2aa2d2b6a97de65faac74c7ad2488b92550bdfaf31ea09078d0e7b4821364e1d61ef9e4fa231ae8c7b669ff2f90f6732ae30aba893fd872cf35f05eb22c3a4d749949cd27e7f27a4ad15c1c635163dd8cb0c2ba2c9ee9525d7fe33d98d34b2ef6baeba7b4967157c7cb718f572f8f4c93)
(br 158
(pk 8 26 0x1df388a5dae17eafcd3c95dd0778c4cf32739d0d2b522ddff04ef42f572d5d05a65c52dc9b47440b1455f361b2f67b8cbbbe510747810164b85495f9d593a1482bb01914452ea23f1ea3b9c9e9577ce8c8ecfa71e8c4bdd57974c61a6868ead053d695c44be26c542bb947a072fa38e8868b8598ed35e82a8affb6e7619406b535bec2e77e89c4dfc2ddf2fa1a6a3f15cb7cc2b874b414b5138127610a8f4ffde16b8e3a1952d5332b959cef7f3b40819cfddf1df1cd4e7a21d8abbcae0e3ccaea22bdd71cd43a81623e20fc4be67cfe41578d1932d5674eb2c94657b5c370270f843ef996e1309ffea495bb1fa389)
(br 166
(pk 7 19 0xfe0a92815d4fb5c7ec233e33fc3925650229b0591c5e73e186a13e298f550551f689f2ec09ab211b4d103aee1cae64ff8989048bf0280d68b217fb33cc57592b3816578ed882abecd8e1c16fe20454ca686e9c8123bcce36890ccbe454156238d33de204c933cdd9aab22c85575e6625d9abbdae264d58d3e57e48aff6cf1d9b6ba4a56a48e367d)
(br 140
(pk 3 4 0x12b594b6dc97a3)
(br 134
(pk 8 29 0x40a7440addf611361d15d3989e5b018c98c2f12ff3e852288b9d85987c9f7a2d203136ab6663908db85d70d93deb5e9981663c74f411610eb1e59d519a27b19056086c7b0c0eabb5c99aee7430ff78335a6380caeec9e0a32c7b7c4793eac73b3e30d8fa26ef59d3b1ed5471b339ce7663e916086e9c630bc4c42a2ceee2b36d1f52a316371a9cdb77eafa4ecf6b87c9f7ae1c9e7a2233e7139c063d4f7640f798f267b1d94d139d3d6bea6ae71f8ed6a474d5cf051bbf467c7cb21b63d7ad780f7c19cf0f93ab7e14eddebda79219c135d0cc79d1f4829eb585de26dbbf814b6fb9226ef3b196ccd)
(pk 9 35 0x23c25d6e28fd560a1f6ba5666d797c27a2c270fb46bd6adf04e4d884e5235fe635e2a510df158265c0beb1ece31b1d69529b0da8cf0fab8fa67e2ca729f8f6e102ae9afca2ceb1f5ae5f516136fb5c5662156fcb1107aee4d6587ccc626314bcf1f0c1b71bf8bd0af9b6718c26ef7d86deae5cf27b136a9b1af3ea5c7e7f6fc708253ecf1b8b3caff5f4670fa495e2bf98a5ff1267a7c29d5dc60b8613e556b8a585050cc6f327f815cd91e0fb6527d8aef313e4c6711e34ca9e32bc52abc789f3d64fbb930f331971dae059f4153da9d0599f3e6c2fd63f682a9cee3636d0fb0a04ca5f6bd393e3e8fe4d65b51d31e11f6a12c7a5dc5571fb1b7cfe9af5b08fae37615c4b571eb8d6ca4d3a1ab6abea6b3d347ed70f8fa590df79b520d4b1ec2a230a8894ac3eae809ed9a39c3facec635186df2a4ae5e209e3207bc769e1f86a1f5fc337f1d5a2592cb76a591f9446d5c17f95d8c410a12151f4cdbfb4da7c8ab7db78e1d2d40b0c7ab8847ad72d40be313abf17e1506e9ab1e1b7f258743ed72c8fa5bde1fe3d480d3dab1f249f573e20ceef1f618971c7d137ad85dedf6b8fcfe5abb27c35d519))))))
(br 166
(br 151
(pk 9 30 0x20c7996e1cb4d0695947f4867b1ca22f20c6da47e33513c993b4d1c8787a0a5bb4fddf4509c7a47a2cd968c83c3652548fce547554eb3c9dbd617b5c6bd9b693e5a433d97238522a148ff6b7f86da5ae7f1912621cc76b07f156a5c5680d44acee1d9b4adb25f7cfb9d9adeccf86fa82a790905662ea6b6b999ec2d38dbedd466ea36af19a0c2502a2d232ae2a4aaeaa1fb87bb486314c4d61b57a627d155141968f46ac3f77e9fdd4cf993a99e91d87881d51b1b53ed21b578fdf79205196957c21a67079aaf2dff72d31f8c9d3153135deb7fcecb47a3f53b0b587fa9d25711595fe40e9d7057dcbd6b96b3c6191d529286009ac485fbee81152b95e18bf3e66a92e86fe234fc3fc369f349084f25ea5fac7917ad784487eec4e1911b2de6924976a9155d3a23561b304867369e2834b7ebe524cfab93)
(br 161
(pk 8 22 0xbd82660f0cb7d36e934524f8284b9c3ed7056f2719dfc9bebe332df7115057bec391229332b97e39cd8f2f77efcb5c5af70a332fc54bd7bdb92564f9df0a6eed2695caf493f96a025a97dececeb043e12d7877ce1ff335c6dd7bd554ae5a4f9fc141b9af1ebce1905aa45826641971ca17f39654e9bb7d7e28a2b87927b1d8aad4a2d55783e9afee2fdc93a2afcf98bf33e19afe0ac39e65f8bf8259c66f3ba7982bc904bf79a6e9266baae549acaf2eea9e49b8a974ff0222a0eb95f6e26beeba18ada7673cac14bacc0a7f5a670e7a53993877595e19f2db8f5d415cdbf5ee6dc02792b94cb)
(pk 9 30 0x2f87b857a2705096ca56823b3f1953a88bf53b367f054a8c83d05dc3b0f6617eeeae778c9dc7eb5ff12b544cec5bbe571e92fded73dddf2cef6c97d4e1769b43e2735ee28722af736f744657336baee7cc19b75658dfff8d83edf5d5a4b0fbab6be4949a884bbebe750f5742f4e696e7416ddafb5dfb1afde1f5ebfe265f27d4e959dc25ac27079695ee72ba8b6e773a9374d2bd2135bd6f83fb5ae3b12662fb8d96079aaee894e5b75640b74c0f5d32eac4395913ebf2511854fe3f82c29b723629b6bc95d164957a25bad7db8d692209307b6e2777acb7dcea93b5d25ff85972927d04e90f494e569a504409f5f24082c66b48ac54674e06a27ee846948119f4aae649257af4cc9466bf04d392dced72ddb896e8fa4915db34dad71eb36a7664adb857da0883f79633575f5ce0a270d9fce5e63bb693ae328c36833929b2ba547a4f9fced044e4c7744d63f36f7a5cef329a98c3)))
(br 145
(br 155
(pk 9 32 0x337844e1782af7328755292b54e41e3798277bfc8e5db94666c74464a17cb1cac5aada795e8d90757cdbf0e26ae535e75a733ca675c3cb4598939d4cb7f84e93a7c3207be84572b6e79393284ed798baa35a713ab4395b7414ced3a6a80a6e80d36f49cbf4594e645279a74d9dfe5efe95579df4274f9e4b65c822f1873b16874bfb59fec2ae31ab29c6c5f208e81dc20acbf085d45fb932aad14c436617915c8beb7d0c4760c06f2fc67b935eab4beb5e36cbb0852fd577186ddc3e7a9d6d2bf2d76615effcf8946830bd7d41a73d38cc5fa1b13eb8ecea929502d521531a0c366bdff3d64e795a25ba17895fcc45b021392eb9d6f4d3e6493b3d148e53bf7128eef836823a97d7d34938e8c845e1ded32cafad50ded1875498cb8dbb949f038c9af6d5715c9b0bc46b0709afe60ea59be2be5fa9e92a6280a0cc237f876d2ba6b960ad0f2cff57ff85)
(pk 9 34 0x3d3ded2fb8d06724ea5d7d3aefb6e7bbb0fd28c8b3ce3ded61133fc126a8672bce5023d6aa0cab0f87b8cbe2f8e98d64cbbe1b37fa8f20e2c9f9dc2f3fa0257135a2ceb84a82e7319dd014854ed75e8fc7a26b3e61f9dd7a4e1dc97549dd9b68f0b6bccaf119acf5c675575d6ddae7993905fc94e46658b588ff96a4acb7c5f4a9cc63973c855c3b65d4ae621473a597e8b6d573b86b073d01e0c0b2c8fa1e42ad5d799fcba95aedf9a1d8577c3e80c75df0d93e80cb8320eaf803be809be9d1fd2fe8bf7d41a73798ebbf7adb82fad19df0bc7fea650df397a77c67feea1b5c6fad79bd704f5b5d75e440990dcd15217a2db729b2d0ef39db6766c0e9bafa80ba87d855cdf15cc93886754d824d849d2521afb6e79feae9d89c2a18c9af4abf31eab895fd016b87cfc610f7aaa4364cfed76cb9c1ee2a02ee2f934beb42e9))
(br 173
(br 163
(pk 8 31 0x1b507a4c36a3f23f2a76b2ff118cbfe2461d01538938f0527a214dc36f276a4f9647bb50d501718abe363e9c64409971e957249249b192557c536847ff2d79c7092249b6efe148b493b54f1274b20086d376627391c9ea0dfab7edae729570ce7c724fb07fb6e2760233a73f83846290f36e390aad419fc9f6d14bf58fba38daf695d6d55b6fae6d42d2666e36ddfa2316890ab5f49a6a5f2a73fafc5fa49d6d7514714ae9fc29dbcb)
(br 155
(pk 9 28 0x281480c6a6dd2e7295c9d4497153c57cbe257854b7aa3bdcaa8397feb1556dc28bc055754cceb3002755782728e5f5bcd33a1b433a5c2f539ebc3e403c383516b39a8aac61ced34e8b7e17aba395e632d44ea3ff01cf7892aed3187275e457bcdd46997ea9d909c138e1c33beb670556796c9951c79ffa88c3f1a35e26b242ad1aa52ac7b4fadf12d78aa728c7ac55254ed299d0db8c4cefad5c9c46aae2f662763a733cb64bf26c4e82b93e2574a95e34dc6aab847ea8aac7a12c7ab9da65a30e5f86d04ca31e8c644d9c8e37b8740e17ca92f25f3c69315c332adb85e97136729cd19c0d51c36e3769a466ae952fd5670e66e85549318a5c532a3aeb697ec205f24bf03abf24edcaa9a7d5f2233d7ee7ac0235f4e6dd8c29c2bad1b31c557722fc66335539d738af7f3510997ebeb5d4585d33a5cc624885c57232248ebaf31e98d4ebeb0bfcb)
(pk 8 34 0x3687c7688d63bcb3611fa0a8c331947f52ae3175e4ae4e73875647a23ed1274c4e5dc5077f5f2d188ca3406f889d5517e25aef37bfb09bba0ebdc548ec605475c8eb57c675652ebac087af707ac8eaf78d44ed674ce4ca4c73b191e24d1db389b73a0f35c923875b743395f9610db5e49d0bc7e823df61b733f7f29286433d6d5d5f6592db7971f1ea3f4170efd3d894bbcd7e6d13ffd03b21ef1fe2c24b15492fb8a43636c96493e66b3d86deb4ba498cbed9478a05ff13ab848d959722ba199b9cd61e41f0e4782147bc75d0aa05248e1b138f5452619ca54b4db2590521ab98dc55a09b9d4bafaa20f96fe0d7861b2d341052cb313da723d51714c6270720a5ae8f47ea212c20f7bb6bcc57233207e9)))
(br 180
(br 163
(pk 6 20 0xe332ba6da952bf181d2c73b497ae4b3eb7c6bd987dffa2c2b83ad01dfe48e60c8309d21de9959a41616b3ba538163e96898fde6974128db52d74c86457076923)
(br 161
(br 185
(pk 7 28 0x73f3a769fe6759d069ba19cb555a89457cf20ef98a5be75f739d2fc4846f3b7caf02fdcb075ce8509ee8f9e3769d41c970567f3dc747ee35128be3d5a303c325a181d885f9eb475da13ff39c81df3241e91f2e1fdcab073fbab6713c7e60c40fb891b51de29b5069e2572dcd88141f5d19e61d6b20414cb491)
(br 64
(pk 8 23 0x9e0ef73fe7bc34f28912039603a5eb8c5fdb701c18a86f34b3e8a476489e0edfe301ccd9b2301c5f1f21d5aa4f5cb0e80f9b07416ae314f3c8a43ef74b8070bb5e65503aafa60d3d021f54a5db702da335a566336adba0dce3968a02338cef64e8a4f5abcb7fc0ad0f69ae64276266d45ff03a6e54ebbb2af7c7288a86cc52b53dccd2e863e93ae71393d6a290a4ba7bfb4f5)
(br 53
(pk 8 27 0x570b0ee34e3604bfb5eae3288e9fc67ee3b19d10711a963e1dd141c310e5853e5f1e73e26b12b5f3bda927e5ce2ff38d2359b20d0e89477c5f62cd1e958c5025d87d961f73c3382673b660efd16eff4dc7e450ed5a025195d7a7f09138286998c179e919bdcc5e6d5119d95da5bf74d26462551c68fabacde6129b87dce2aed6b8398ee6a4d78a3386bd3cbd883e295495dd359be3e09d810ef513ad79db9c5f8919fb8cd0c2cb199d61282330a8676ddce2aede1c2700bda9d605f2d5259197c3a6ce0e86725ed19c3799fc87ee0e6df0a46fac7b87e0bdb8a75453b28cf37f7184eb9c62ff53a9d82c5f077b8f30e8879cba3ce6dcdbb326f0db4b5bf7410de6add575d8741505efa79d)
(br 42
(pk 8 19 0x74579ff765fea2ab54469268ceee9bfa40fd2b77be0e4b866f80eeb45e655e9227ac6433ff316fa0b9c29e6126fe6f68ed3cf6fd35cb1dc10390569885d27df72b6905b4cdcb0a1903ffc970c4d5ac89445acb088502c34bb68a3f36dc51bf937e317d6b4fc5265968aa62df3b2f81656e35d66dff1908b5a1b5e757996aa77e9adc6a2f728cb7b3b6f80e759af6f3f0e6b844a49a92e160bd9d8bf1214c338b5090586276f8fad6bcc41eafe4d4af74df415dd21af697b0fc1113cddf3805bba27c52c079edbee37e56f373a1b4aeb697aa20bc733b4d0dbee7962d127b8f9ad7f9d)
(pk 8 28 0x14ce4d55c8338bb52f81d03d4fda9209041dac57d51180bd749b554bdd4f24e7f33dcb6e905ce92fe755d15c1f8db55748455435118162bcdded9b0e927dd4e5f92449fc6612959248f435310c54339f155b9f6a2ce322d0ea9dbfcec1cab008ca553ff516953d526e8eb565aba270acba76da8a193bd26d5eeba87e66f8ce5c136e0ecdc9e0fc60f97c92c5be23692577464d64f22d787588875b39e0ebd738c8a487ee9779b7c932cf7ba1243114f12eee58c79c64be1268cd65f7eb9d68f8d109f6091ded6563c93ced984938cee92c973c45fc96958fc2f2d55b9f7c157e21463a417999c6f3a782b8735c1ea0bc15e6ba5f3b0889da7d4bfc26e8756ba768271b53d4cab3a46be75ca3)))))
(br 155
(br 61
(pk 8 19 0x25607718f7458b492f9c8aef72f8bf2e4422df7180ba9be955028e6c602c0729764914dbb7982b8c64af2c66de7b7ba4171ae1c95be525d848678c7774a24ce52eb4070749a03eb5e98dc6ab8c7c383e954c6faf6213722d658665cd2ec324476be19ad69ca96a9fcbedf69ba136ea795495d7d4b815d62d77d4425683fc153a5d2d8d7648a99253affb938e34af660a264587daabdd8dc39165568c46725f29c8fb)
(br 82
(pk 7 34 0xf71578b35634197c63959c94ffd1bf4527165afa1f44c9ccbd43ecf118f8c44f7a96aa4925d88c53b35eaacca80ca6713fdfa29718392ea7dbb7cf74f1f305f4476eab4333eabc643d72f2dc6077f0efa9d5681c4748e1f084433165a691daff0740bcdb9d390755e162a9f6e13febcd45255c495711b4dd)
(pk 9 24 0x5393ab8299b12a2d71d8c4ef36fe71ad14fb70511ed511969a67d199b2bb904ad457326dcef7c959d82b5748b6e883d76917ab49a495ad26cc54ee33f8b55c5a26e022bfc8bfbe8e546a627f6fc066b8e89aa03ead2577c8765c3326cb4283a4b57f65f480e6a44929aa05e6a21d08ad3fb4b91787d40a4c58144a957aa495247dc452b8cd1ab6a733cb7dae29760e053b7ca19cc6076fbd810f519e32b9cbf452be8af45e6d3551463d701f59a8cd7e72c605a9715889d43a41aa93ef97eab93576088913d2614b69b3f56852794069cc23849d3b34daf4e5aefd072599bf8b77d446d82755a7fbe9d4245796cd8a4e1cae1552225ff6347d41d752fb6be41c576fc589a674335796dfe09926da915d3a01c5296577cc6a925fa8afaec9b36e5a97ba4ac369edd025a0ac3fedc7d4bb7f93acc2480f5d7b3513a13f58385b357603fc90212075a905c53275335d66e2c7adb757aa8075f72336df9aa5c884ca993ee4eeb)))
(pk 8 33 0x63e74d40e236dd75c392c4fa877d9cbf4e7127f7985ff675e7571544e3f3ac58beb4ea8b0a3d9c932f81df26b1fa9f8a4be31ee273f81cb4bfed17be25f57621aeb0874b4dc53940ee32d13bccfe0a825751f63f6f9da6a3e654ba0c64c41acc87d02d53eaaae317c7f334b9951313287503d443d20e69e1c0ce2f955240ebf4c4d60a2349619a9a57d02ae29538877ad70530819d07d4835ab7c52e34b495381cc5f281720975da41848752d254eda81f3152e4befd70e51a9fdcbd029903a9dee661f6aa05252dc60fa6433f1ea396229e2b3547d2fa5b696988d25f269f898bb4591))))
(br 201
(br 82
(pk 8 27 0x3abb68c4657a0c5eb872276e4eaae6bf9a5c330713b9de7be2494cb20dfc25c71c03c74b323f37ceee8290753cd2bc7d6bb31eb6e3bdf3542bcd44fe0dc9f53bdcbf3e246792db968aeafeaa94b8a32424bf9639233add9e205255cb2d5192fdd575ee864c295d3e3eed923992c88879354bb1e96d57988a0ceb45ae67d7a0583c7d15f8acc63f4d7ba1c58093c91738ae3d9a274fc9b5c9a4ed50528aec5a5605e9ab9ca6c44247b5232df2d2bd747e8be307d66572bc460e1f289d88d067f1faa40b31a561372bb0c5783e93f88163f6f9df5047567f6a95f1c516f98d1f9e4cfe2fd1382a78b5fc24a35d0fb5fdc22ea959d34ae5787e90c5d3f8b54af49799698e58b07b647e395f31a9c7f96591d)
(br 96
(pk 7 24 0x13e489693131a75f8a0c3a2327b48fcaf764504a4b4bf8b5d51071e19262cf8a5ac8c4a466816fa9ce52c97529374bbee4f355996b48743e271f82b8dce86df4a7b86639dbe24a834b750f01fc3a4aecd2f415443ad2867589f478213f1ba8244e522dba3f5709d2738c75892b93d07a944df8efdce2d7f8454dfac82ba232ba287ca30c5f391d1f93)
(br 169
(pk 4 12 0x1903aba0272af52d240b7531d128cd)
(br 89
(pk 8 24 0x65c6e3506058ee56a963c143662239a072f8edff1914afa0f0fb1e449b24223aa73d6761f055dea3b2cfba5862557d7a6a1f2bb543af76333ff84515355f5b77eb5c22bd3d3f8497b041339b7c7e37dd878c892ec44af3fa0cd4b8df74f9d378cdfba07f98e98aeed77abccace2b8e8ae4662d5971c5f71b645ae31d8ed69ef12757d7c50295ea399c7aa3b5f52bc50edbef771473e343ab33c88aae3997d7293b2ceaf5b55c6a7221f2ec76528ee283d771a8e6d97e9d53a028e6ae22bd071b7e32d7eafa72959c5246a9d395ea5c221475cb38f5c3397766a3acd40a4588b47a952bd4ef3053f84a02973496f9257b81cbf11260488bc81ccc9cd688b2a406a99a11624069dfa1155c29453af31db4ef80faa75ba2b93ffcf)
(pk 8 23 0x198983b1ed2621f148c3d13943ae37566cb54d4bef74304dcbdc869a867cdf2d5548c39d8edca23098e8b7dd8fa22d5a8a524884e0a9c23491196511cbb0a48daaf708c90d96a5cbd7f33ff7ceb7d1d891af096f98afaa2be70e5745089917c3c2941099a3874d43a05a0dd36254bbe315c74f6f043a234adaa6672cb03a932d2b3b4151418fa973f859571f4fec7cf17b96b7ff9c7)))))
(br 155
(pk 0 0 0x0)
(br 208
(br 103
(pk 8 32 0x9e220a7d44bef7961166aafca6efd2d18f74de4c6a3ff9205b465583fc3af4554d5b3a591e4fc42bc757823eeda2ab6aa9d504722f297ab4674b4c0b35b8a83617611d936855d5591e52e96d52b9325ef859514d58ff6798782b8adf4a2ca1bf9b604125ac45a92d525138b0daaf2668c825dfa05567cfb9fc124cb2361e4c6838efd4d5b53876ced5f7539fc595740b1e324a2063b9096ae68b24c8eaf45b086c0b070b5a32207ddb3409ad2e322d4baa4d64c4557a09024e23c3f30517a4d467f7e8a31243131b0d3706d9cc68b4160a7f4b97b0dee1f3331c5845ca7bef9280e4a8f34d198935817e8ae24d6df0bd9b253318c745a687e9)
(pk 8 36 0x2880eb5c5921b612b3a0cb25a3df88d30db1ed77e91c4869b30a77d84df5977ea9057ee63799b69d04d67b02a0de71d5c230247973557e7f1da519164982981255397e59194b86dfb34c42a55c7e9098d05ae95261b6aa395626ec95f73f87dfa4af3056fe936a6bcc36a7497b4723896f889b55cfe6211d21e2d2cb4a6b7ee87d23b36d567f97c4fdc94c5029b2c23afd04c6f33911d7e1ecdfb9ab167bd3877ee1f716a432aed9c76d62d005ff6fb564924b23334f70925f54d61b68c641e44f6597f0e52c3169ee4e6b4b434dba3dfb93026442666183c2225ee570f98cecf38e82fd5d1763ef929be0f9a6f85d229fe13a52e769583daac2fd3f8297bbea763c36829a294734dd6d4b62a3))
(pk 9 29 0xe861f66cb504577997cc837b297538b2272c14f33cdee65f21d4954b1ea7222326cadbe4b72b8c4a11d22f037449504b3ec63caf0bdf1714c672a0fb6c96a9697538cf508964a21bf6974d0f17c65894e1d1f4b2bd34c62f7ff2516faf090dac88c595f81f4097eb2121b9ee15b6e620ee6c2657f8937f48b15d9f519c316ffaa526895061ad0134fede67c55c8935ee8286622214f707da6d436ab0967f82ba60373fcb2f9e5565a0a120ebe3b437eceb44497f3ac97444e1b2ac2947ee67fef9aa7563495a8b7f2d45060a8649e99ef8a5f6f989360abb4cf95d2497d3714fedf2f98878c8237c552ffabb6a5dd31f4c605a0dbe28c22df93ee5bf5a1233e603d2c8e68cdeedb9050c8bb445341fa20e418499fe45d5c6627c41f4c7)))))))))
(br 197
(br 159
(br 158
(br 114
(pk 8 23 0xc9d9de2ba3e80aeec85675e62dccdd0896b726c5baeb336e8ac500f6eef13f59b10b56425bbf41fee7db723eb84263018675fecff53381fa01ffc6b98da1222a4843c80c80d744226b447154f68cb448662adba5c4d2c24c6768e80d466c87de67a12eb73147111547f842f30563daa83f0c7e8b092d035a120a34bbe62609ae85516ffd0b102a8d8ce50ba6ca167c4199b5b42af15e67cd337d743788ab99d89757ca6722b03a1a99fd52e97da32bdaa0856b29ff3ce1878f529752cb9b9dde863d4b8fa6e0561b32592e1adc0f99b3fc7a8e654181675c3bd12a3edc1f99a0c3d7090158aa8499067628bb2644778043ea45e93091b)
(br 106
(pk 8 24 0xd19aa1eef0f68064f8f81f0d415cd92ff03965f109bbde75613121a62032ee76121d131b8cf34ce9327ef9be0e73a634f3dc2ce3122d57e2bd58070bdb7c2c64be0f2fd3d9a52bc4f6602aed88a166ae94e3e1c154319a225813a3d33a4c8312cf114ac97179e82695cfe63e2179331a172dd1c49c395ee8cce74a1e0bdbe3defd9c68e78ccab1731763beac5584070abbcb23e2bda327c2b741e056560fabfccf319cf811338d2e761507a7890c92bc232c688d3394ffb1a2c8a270918f9b8a0fb28ee5ce7df0c5db47c60a95f3c86ffa7af8eb71a8c1e4fef4a7d)
(pk 9 29 0x128957aae5ea2848278c764c3627abf7973961309c32bc1f156cbbc868a80973ba9e1e87c260ca226c9c77b6987825f138d07877f166cb2aff3d09474f5d73cb07c9cfad79b9de9e131651db92e4b3ddf129ce26aea92dc36d55541e074317a4ec303d12e9bc5ae75be2bd4fdb84f08162ea5ef1467c555570bfbd516117d4d8998b8a616a36b848169f2dcd1edc0354fd0f98175773a3f6b8fa5ab8db21f475096ec20f13f740e05bbca3ab37096ebbde7bf0204c056a70b68e584b6728df190953021b2dc0f44af474b83c2654c3f303c26510f81039142a96ae22e6fc385193056578cb652b1dc183d010f9eb7c88c40addb9f2b81dce6add2ec32ea54585445987d0498c5c3e71ba33e87d71febb26fb70f529370745b9c188b87cf6188ac250da3ff86568e7ece2342e22ae36e7d578f5cb68db7738c9f1134454fc4af059ff3578c0b128b95f0611431702c4b52634e69e97413ea54ee1ee8c3d3283346af7390d5daedb93063461bfe6df8d161f111f40b6fc09211521d541e71a5dce8b43ba7e96aa01a3fc1e574182bef2a4a96def5debe8fd3ce7970042adf2bdfa3ef99de54931bab)))
(br 134
(br 174
(pk 8 25 0x14432ceac67ff207670a9213e83fc6fdb76fa856c41b6a5266a2e7923f198647cc24d8f37ce7763f4e6869720b31eb1ec4155f07d652415ffb690c2a7add97e790c2a950f9b398dd9b7a20af3984fc4ed8eb0ab562dbe764f82b5f48ad91e82aae5f9ee70f96aa3b55a20c92c97c9d5e85eb6dbb5d447fec405b50850ce592fbdad5e99f0c9ff782a1eade319b9e9c86509927cf17f)
(br 186
(pk 7 19 0xf8a427851d2b404779dd1e2e087becc33dce63f7c5870b657be37eb3a2a0fb7c4d1c2ae7314f6dc9b07f44c6ffbbd069e575ec082173d5497ef2bde96a0fa7d1d05be5a3f404bdc79dfec177b229f6c229f56d6c58887d0d0ce45a1a7374c3e225b2cf84cf859e8956aac849fc61b2553d6fdb9d990c97674e31ae319ad77b1edbbf877e34fd7)
(pk 9 35 0x4746743d563d84c676975542701adbfb6a51efd149029f18604819b964b533ec7b5c0b7e9789d36335794ce2042b6ddf8a4315b50af6701ad0cb54ecbed763c8159477ba2355687fe22079dab66c137c74e0cd163c6cc0aabeb5e83761198979f021089af5faefb643a727f0eae36715f57aa36559fcf4290d67137aa456d77c537e307c36555023dc79aa648d55e5eedddf88c67099db9d3fd10c356f5ea9cf450d4314abc799f5715d6b363340b1ebd7eb9c1b3bef3f95f6c67ece8d5572bdf166daeefe84f8d3e163307dd95eef50b8ce99cd56d1f0c531bd7eb3bd82f166a21a6e3814848171bf4be9096996d150cc55217c75c59c79eb3bf8150578fd67efc6aad05a33b3643a73e8c6a267d85aedb9145e21b4677e83f0218d69ea424083b6cfacfab3d2e8e5f6b8ca543f8582afe4673f83701a079d9bdf052617451c368171d58ef7d6c3e2ae05eab64af5a6abfb36a71fecea87e41dad08864739a739b3fddc7fb7dae318fa5abf5442b07363567754e74862a98dae7df88cc7d28cad0cebd3197dae5715054a2ae284557a0dedbe2d70dc087a636ce8159d6b857bcc2661ba717)))
(br 166
(br 98
(pk 7 25 0x25c453e5d0ea4be05b1e1703fdfb51c64862af6db87a6704b510e5fcc3b86e29888a5efa719f92b20362b2ba1bdf39b5b736b3e5a88938a92674fa34db24681625812379225156624a056428f9deb1fa5f327caff29b77bffae66dccee31a667c0b23502bf0ae94e2b3337461861f2d4e7fa3db746a82be93ada808fdeed9736d123be5cefbd1b)
(br 182
(pk 7 25 0x3673bd37668ee1ddfae4bf35b1484b7c54db73054d34352c88bcce6ceae5d5a0a8b4ce6c1579fe9b3f23872b99b652ac7ac83e7d18d62c2cd9a9435378b2cce8143147ae79d54badf15057f648b2365496bb2491)
(br 206
(pk 8 23 0x4ddb50ceba2a123d366a544a31c81625d219ea5d8d9c666fe60976c0c193e543ea047c4fa1a19d5e0aa05ec88ffada3bd84bf445e69e3274d929f5f257af96cd9f336619d7504be324a81590484b3d2a1f2a855320cecf0ce19766619a24f5f0ab1c32677405bbd1d75b6056952cf8af3675a36190c8df0c329f7a4fa3fc0b2a98619c157612660c9fbcdbec222a9d77b07e396d1d7c33442feb9da8cb3d8bfa967ca92bca9e31b7f)
(pk 9 34 0xecd913ecf8cfc1b8786ae67517b235f2d74670b2698a5b5ae5a968f6765786a63d68ee7887c450586e28cfe05b5fbc8163fd6705fa8a3386e228e63d640b86a15ea90374d940d48c68d9d653d1c5586a74daa55e77af9442d61ac09f4d8373a6decaf15e422118f2bb67ef12f8c83155267c667928ffb7114870b0371902fccc2d9b27ada389d749744441584a7ca96b8fdbef30933109032135d033713fb4be2a4355d513bdee59463f316f8b6a96bb6ecf8f4ccb55d6fcf0a6390d55e617e615925d9e62e1c455577ef59d375b7fc9f5f12f7b5db3a0f131a04cf2e8c51546766c9ff20aa3415333a0f10e606acd995c3a5989bdf274d82c4deea0464c4ca7fdde949f1f17fd82aa267c155b1c1232e766cca62faf23495f296611f766ce2581f31d33a50c55d59101cdc7e9282b6bb7f56ebcf1e7990e7a899f252ca56a4d56ce6283c5b47a12595b5498d1b4ffe5d5b6dcb52e86a918acf3bbd0462873c5d5f51094121c06a9a0187bc60b6ea8d99753fbf115bc226bece2a4786b24fa17e6f1491b0d502efdbec2d01a33816baa91b))))
(br 174
(br 126
(pk 8 23 0x1b50def1e92d1854eb279d64e663aed9b75b179b267f6724965158abda5faf8be2781205566162a76f353964cf9907e32c6154adb76cea745a05de2e0bf6f693d9a19cc6c799f1307855b39e9093e3f63e592d654ee34313e296dd8f21ad0424d9df4e13b4793e3fc9f7a66e34b27259e88bb627330a8bfacf68322e797c0b895917d8f0bbfeccb9bb192a78c1e55c37790c64486860454156d42ea97b7ad251aa2d8f03d66d8bb1ef5ba6954b9d97c4cdb0c398b67849cfecb993eab9605716151e94629f3c243490eccbd931d8a8b6a5b545d109c204fe5a78cedc664e94613cba0d394f9fe6dc5e484372358b73b09b7191385e3ff3718a3297e8264e45cb4f916c2cff7ad3dd1e323f413aeac6344fdb65fdd)
(pk 9 26 0x1276bd72e17db0fad1e32455f4f5c1559d88a4ee720842954789b4ca2dec624ee3630ee7f4c18db4ae1afaf36f27b31b58cbfbe6d4f5b33b7dff0a85e5f337b3b86727c0441ef3d938f43e76b21be2a64e33107933a7aecff857cc32de3b662ffb0dfadbbe78bf3bda83dab2624cf0b5abf32677bdeccf68b2a966c43b6b997cee7a7f08ec1fe3099f973714b5be673ceb24fb4b0b2dfa94b2bc7ed1b65317bc2ab65e6e9b4667cc6bf10fcd7c7798cccfac2d02cdbbf7de231d3a84c93cbe959878d0ce96f61f3bfd62a38e1a7b9d0f83d8f2ceb97e9d9fe53a8cc342157b419739cc83ef12f0c5e759c6b22fef84212ee7853e13ffc974b41988562c2842b2ce1e7087cff3db17e0be1999c59d2113a9cc91663d160ff67f8caffe8cc5f279f75fc09d76b4864c8aba644e2db9a588beb25ef90716f62cded102f06a76d79a544e63168f52a1fa9331678c7e71b08a9c7eca1714ca62269e75bb209c67667fe38fffae7159c573cc7160fdb24aa4b688cf8789))
(br 123
(pk 0 0 0x0)
(br 118
(pk 7 29 0x2b82cd59e936ceb3ad7399e854ef328c27b42a2bc59b39b4fac2e7569a38109b15426cee4da02451fe10849f5715e0318d3e8c3078b3e61399d5ea417e35c564aa03632806dbff5392ff22f5c8cec72389b2bfb2806f6c2b4264496228f4649ae9e276c2979b5444550f3554e61a9406e2b3fec60fe304d042efd92815b53916f7b457879d9521b97e627f191b)
(pk 9 26 0xc2cf5e6f40d14e6da80bbc7cb1a81b636f7948b48787cc8ed5bd069ad05877e74e30c087345906ecf32610bbcefb663f89de6300d7e385aa75cb069fe9074e7a2cead4b79966e895ad417ea427393a58f4f986aa9ce2773e3d5b9b9b7cd9cf7a2d14bbf73e7586c4daaa8356005fb9fe59d5e9bd75f2b744f936fc51d760459235255968b61a0452a7613476db599fac253aafcc553b31ae86689c3ad2a40234d6c54273acdb77d6f8b465911435ce59c3b184de12087d75eb0f1d6b4275361b16436455d13a25131bd75504ea3e6e3131f9eb73cb0dbd84ff9a059fe1e4f5aba2c8fe3c1579bda735d4bb8d2c9f4f538a6acde25aabeb63dff6ff319078c87b426d14aae8c8368f0da89f374296d5d5961662e77a366f6083dc3968fc3626daab37b0b9c822fde37907163f4ad05014a98aaaf8b9d4e5ee3c623e590a7f4bacc46d8c2c6aa4523ae09f282458ff27c6faa83c97e7c5f593e2cc29b6a2630a73fcf64abb5c7d)))))))
(br 145
(br 155
(br 153
(pk 8 28 0x72b52dff0f4c696230bd5db75d3470c972a9c6c5a0daebd275e6b77cbddae0a34c398f506ba632cb465788c6177202314d3667cf5b9502a77d798cc2ee8da67b249581ac315c2b1fdef2a1b2958201b472eb9b90e1d072efd5b92eae51a9c7a551c3c90357bc5db0f4c892aea96a95e1579a54c67f256b9eb4c5728b53a5af78a142b4520b6cf5f1a2ddfc7d11bddf5e0532fd1ea2d2d7aca7fdaa431eecaf57341b6e328b2d2778c73e30b809c933a0d480edd24737397197ebc9769b365eb72a2c7232864eb1a6c85b65b9505e4d92e809e914eebdea5bdf)
(pk 9 27 0x61960a5712ce54e4e2a8e9c6c90760573076ac7f8b431dad1476c73e824ebf8a43bdf5a178b52ff37eaa96da6fb6a4be22a97c29c8a14674095e3e93a922a89e09af4e3a8b09c82e5571fc2f32b5e191e265319da0b8ae34e362c770cf59541d0b6fa90c3a5a925755f99aef5f0e0572e2aaeb5c2ac30cea815fedb35d14a72749ceb2c277a85b05b75cd6dca1791453be2eadcd967da5aad7394b6525c4315b71600400db926a968b457ccd779968aacce753bab35cfe922dfcd4ecff2d556db9ca2036daeeadb9d61a9d3a292285e51852b27e91f3e37c3a9275ba93e72b3fc9ceb7486bafe4b8c5559d79f6ba9df15f20846ec80db14901df459bebe2fd5aea9c0ae1b5f080efac9d27d16ffa732712e4f730bc61db410db2d85e80bf48a73a729d415a4bd222eda0230e2cedbfd0564fa587322a9d9fe17f50214ec309c8cb71a8e70aad5c2753ad9732dcab67dcf8c392eae17840609dfcbeca676d9b78a5ccaa968d7d62d2be91d65f5c798a5565a85e99d1876fb5f657cd75bc215282a4529525372dce4efe9dae632771ecba857273ace5be866516c2db7a3d))
(br 153
(pk 8 28 0x125dd0d843d355cebe5a31aa0d7a3fdcef2e32be6f41517b6e33e64ec84c7c8f14e80d8353fb0b5ebe5423db62332033abc03666dfbc58733577de659250b4edab8678ab70d95e572d15539a33a3d79b542e2cee8f46ae7dc398d746446724e85e598303f0354acd6235cc97f5c3b8d458aa699c7af2d6fdbf6192dc5bc1a9c32ae4a4afade6d77fc8a590a2e66cadfdd06e299449631f0bc2ae32c92f7464922e579295db77982cb)
(pk 9 39 0x16ed65b6fe1359fd4ee1cca0ac3eec6b0fa060c34c628ef8cc2557996ee8d6b6e4767e610eb877fc3e235f2ef3e3fb8e736b999c1556274b5ea51683898f524078b102d61ff72481ddcab7bb18a935ad3186de68b1e9df68bd3d5d274c639c1d751bbd6d42a0773ee1ceac60d954b273fb86c8dde855c3bde566cddb675760f57dfdc633e19f6b333917aad12bccaef7ab0b0e0bf9f252dd33a06a2c386d376ab477a0720f69cf954eb2b11db2cbdcebbe45715c6ab9cc2fb68577db29cc36637be12da736d46a7f6122eb80bfadb0a3596e6d7aae9d75c15aaaa770e1b73e4e319302b875d5388c8aab7147af33f965c69689d2b274be76267e770637f05229c393f546ad5118c7ee2bc9275c51496e7ac3ce1caa3af9c0aa4fbe10fef40af717834d5f69efae7177c4ebdcef740a7f4a13f9a2cb32fd826150bc3edf0eb6e865f73bf84dadc67185709ff1fadd021b065ac3c1db8d262ce95a042141a02ff9687d8765be3bb59e952dfab6b8643f964e6f8941e67cc964a32ffa0d01432fc2f412d55b083ddfb9cab4e7e68d43eae074c92bcdff1eb9cb42a2cdf0a97edba1ae6e70bc7ec2571e8949dee9)))
(br 166
(br 174
(pk 9 32 0x115b6bcc7d255b6a54eec8a127993b5c73ad72316dc8ac52819641e336fc88c14afba9d4aaa27152dc88fd9b3bdb9f4139492f999dc39edac57d90af1a3a99f11cb31e9872829570e5ff6da5f989d799c63b29740dd1aa46bb27d2d023e902e4774e4b235d323ab6b979b5c2a230a2a52519c8d43514915a04b0e83625f1f18bcd523e999dcf88cd532574927cf31909a71fb1e53dd6fbaffc31eade413b1ebe427eaa75b0ccf730a18a230abcc67cf78afcda2745663c4692b0e75e34dfff973715ff2a8e41446e7ccc2a8149c275d702ab8d966760ff2fc2ad53174daefd5f585c69735727de6b7747567d5fe2f3d9d92e6572ea75827f4b9a084bf906fa33ecc6774815d293cc66cfedc5f53bd64e7acf972165cf015e1536a14674cfa424faf4b9b660ba8e56a415a1d76d847a39235f92e5a7479ef3a5387aeb8d4b65aaf4176e05614516dcd8ac4188dc6961c6fed82fac82ec976dc8af5bf9b2da765f2d49c9275bcccf8145fdb3bb15ba89f5ceb767a883ccdce3f35c3)
(br 180
(br 139
(pk 8 27 0x35998a5750128f8d8edf275c54137c82df3f9e7778d4339add8bed75a63675cd431cee0dd31b782646ad7f95d52120a27d90f91dbc9e7784d90547da3f9ce8939d8ee751197273a635aa6f334adeb23d3fcdb9bce585447d73a6be2b39d2736e64cd8f9c6ed057bc417984289cae1f433b9c7e6bb791d993dd9ae73b48f74d6a30c3241ac3b139dae231f574ae6bb6ecc244e0a8d7d89e83726686d547186aab4c45e1db723fb5f4f7ce5719938e56a1f59b2914da195c7e147229df15d1fccf380c728f444577ef314a02fd2752e555d90dfcaee299349022ee9995c38737acaf073a9471ffa89dbe92612979b591)
(pk 8 31 0x17e0ba284bebcf13998fceb86764b8ffcc3e4ff641b59d53de6de920d98623495eebcf9590f9c272fa7ef866893dbe6b0ba8a5dce87c60bf5085f5f8cb46f8b0f2b36fae4ae1cf39ea71a184dead8fc3effa89adcf044191196799989d8c94b5de651a7b8d252b19e6c9d4186a2b9bfe809fc41c376e714bf4b5d36f849eede1f317bc2435b278c9cab9b095c7ea2b0e3b5a4362e9bfe6b7387ee8e3432452586795fe5a7525720c5dce35e7adc337dd87ce74adbfecf666d74ad8619c2a8cffc4fddda1497619d61f05275ceb9bfebd2d66dd33b4b7c55513920c8c7))
(br 141
(pk 8 26 0x2281328730bd2ae35f3e6e5ff046f6d8d71ccc83f733e35c174c17d916769dc628f74467d9d77d90ce5b6c846f48676696b267c36da5b4afd9e70c6bd21f369dc73da3c923bd98a4b1e1fba2ca4b686d75858fe771e33ea8b9bd8b244ee4b8f24b4ff8f9260425a55c41fb25507dc59119cbb2f7aa043f95d65aed54ad881b763e512bdd12e73771d98b5897050c47492c52dad5438e1ab7a6b8335449dce796621f755a92dce0bc19afa47e6cdb3a6598118b48f84845cffb821ba35c739f77f3a90c463e686e349d112d4059b02c96edc8d64b8f442492eb751d9c92e3fb25b320ed1cef8e7a75b3fa1968299bf40b7bc24b9ee5bb904446c1cefec7cc45d4872f49cf8b0f52fbc584364359252af)
(pk 9 34 0x2483b76b892b5ff97e058a6785c824672324fba6d579c7d337c05676b2bbcce6ddfd0223962b9db9d2c7edf3f89ca9294922167d63f7388bf4fe27405d336bb5a0a3e995f3fa85a910a5d424cd85d36b8ccaec212d78233451eed2490754af619e4189ee9b4e654da62eae9bb02b24f4f7c758535d52ba3ea495d7a727ff09897ee7e3354466a954af611520a010cceaf0adc8cf3670ec47d3b9532493742e69fa7493bae97eaf2fd859549cf4e7f71afd2bbe4731c63aea2327725ee9cce2ef796ff96adf99a575cea4aa4b4c4618e2fb1d4e7a81a9d49b57b7c14cdce570c51f43ec95d3cdca11eb927dc3eeafb1cfef842e5f5196615d7708db2ebb2d4b87fe674179e90474c3192cb5827f096992457a33b730d91562bd902cf33f08de9069f1e198564f36b74c25449eccee7cfb0fb8a08a440b0fd488baa7e84b0fb3b85c5fab9c6cf308504ad467b730a4999ad9b0b95cb50fc327abc7be1d3c44a972e9b67ce5854cbfbb55d37159b71595edba3a55ff0dad96a7ef89f8588a9399e2f4886d2a6bf7d46196df1e9ee1552efcbf74ca9f36c98a795caf4a87dff2d5b296f))))
(br 173
(br 141
(pk 6 23 0x3d51275c39699fb2afaaea08aeec932e056b0b9fc35bdc6a95b8d83056bb9cb4d2acc3e5a86bae7dc3fb8edeebe1ae582ec876d9837b74cbf6cf732119865e9)
(br 158
(pk 8 21 0xdbdcd525f7384bcdc395ea174c365aff93d0c13b34b82aaa3234fab097c3e6b8cc9ceb4585fa9717e240be8b0d54330926d3a7f1989cfea2fd610fa393a1ce849e165cf4a84bf5c54dda374d06c2d9192f87f877fce28287327873765f6cba632177c568125a7f7eb5d852e973c1480e1a8cea8e418fba65f31abeb65ff2d053b0d3e1f9c139dfd119893fcb15f9c8ea3052d70ed62a8b)
(br 153
(pk 7 21 0x7195c2ea940ba6f7c241936be930bc9d511fb8a459909a7f525f64039a2cc68cef5619ecde63f3adcc9d0a232aa1774c2ae34a25fb0b719985f9d1e9262caf1c5925fab93f6f2c25e486cc6e28af3e2c8ceeca351182db)
(br 179
(pk 4 10 0x1ee152bd162361513185c3a6b)
(br 165
(pk 7 26 0x34d992b051d995dd34b1fa736bbcc7ffd64d74364e5f00f554174f64634b763b1792c3aedd9874363f34c0ef72d70e4d8572714a097de612764647a2490ee11d65a48744e0eb8bc3bcc0e5bb446aaa98e589f38ebc574d2c26d8f2d75576c86cd65f5cc9d738523a7db)
(pk 9 34 0x5770ee349d0bdcfa55732d3f92ec6ff9af0c57ba09bec932bcc32b184eae96138e89b0752ce1d8cea579fdd6d9cca556042be6f0b15c8d9943ee25c5a56da9e2f731b242f38a31c92be54e1c4e1da91ebea5739d1a6c6ec33daa56da635859949f15e0e1205bdd9b2d42f6b8c512dfe18cd9b02d168623ba3f89efa13f98a815667649136c92967a714cdaa4ae5abe85fb56cba68643973d76cdae9b65e72dae5184bdc29424baaa635b4b43056cc95dc21e70c97965affb465b8b3faec967c99d15db540c5b34793ed1969a9caf6f111a9fea94ac2f5f5e6e2a1ae93b3c7e0b92b4beabaecf583bc38520e19c38d0efae5af84e38d0ebfe8bf5b3433bf5e645894acb4f69e682f72f87f2cfe319072d0ca36670f749647ae73ada97e71e6a7fcb1df3b44f7b71c0e9762dee0ae5dff11919d039fcaf11bebd741596e0ce676b236ac86ccf98dc5055b0a65ba686d96b))))))
(br 180
(br 161
(br 103
(pk 8 28 0x537ad1a9cb53f97d6c2f3b05e76c5eeab1362dc1df36b58537d0a5bee462e2b47ec5eb39581ba2bcc6375c6312f59adae9acee88edb4f676d2df6dfa848ee56f336dd119d746723bb6e3202f3387f6d2070940919cc769598cd752046f594beda4e6ec15751695b8e19b736e6ddcb464d1e3eb2ac564e89b24219d71ba3dbe20e9fee51cbec8b99d13b7a6214af8db97a0ce12230bbdc9f6fb78b8f87075ee397e2df7185cae2369d505ebb2b0c7d76cb)
(br 82
(br 119
(pk 5 12 0xcab4153994bd91686e46fdf1965c3e6fbb04eb90fcce5)
(br 185
(pk 6 17 0x3876dea51e651f89d9670fee7be913afe25bea90bb4bccd745fb914fe5f80f56292222bfeba178fc3f4eab92edf5a318a42996075da230b3fb8a811385ee76e697627b4fe3)
(pk 9 35 0x3b35c2a1f57eb8c077f799ecd1b540efd1ffd193ecdbf5d6c6754ba24f14b7fdc518a4f4e8c6c407763b959eb0c50561703988579925d4492dfca916d5a7f193c4bdeae32f67349310f9ad2e551da89364b18dda5d2b314f8668c672b310e9fdec0e6535569b366b5f3e803c5faf69455c3bdf38d35f7cf5cb93a773c3bf0cec5bcf69e6f5914338ed2e27f596bd552d50e95d732d35f49d28d25bef727cfe26d0cf2c466bbd8a57ad62341d750fbdced36f91a19d6318cfc72d1159ceca3cdbefb8ce50a4efa849699fc15b5ec6d7d73cdf6b12f5628d15c687ae2311ac6da62432dbe1fc928cc40adfeaa971a19d7697aae198fbc688e78c7ecafff322cb4c488a92f77f0cfd6e36d3f957a3c0938d567daa19e564f4b6f8fcec45a2cbc3916f727502daa936c911dd3cc3f17e889d078959c9d45149bff7c6678ceb8a31ffc72b13d6cc5fba332f85e26cb50103b7c5fd73ab13f8178c230c9d5d37cf01c2e5dea7f764f1caba7617f377e5a92ca5ff2299a8c45ebd7ede7466ba837b4cd6bd73af8985a1a0d77dc4e12387ba7622fe16bd77ce1cec9b0bf90d5496a32eabe9)))
(br 68
(pk 9 28 0x20939ca3f2d4b8285aaaa7aeac1d730e83b36828b43385db529136b6d1a8b302eb80f2b37882660ee2a563e5b4bbb142ab4b93c437275ae0bc95e8385ec2d5251ef96f6e5095f48cdfc240a4e8176e66d2172b3968dfb98752e99d7fd3984db32749cedb48c45ca7fa5633d2ee092efffb9ed045e1f37c15b6e5a1209179116874e56baf49d51316d3b46749691d8baab567c40efd13ab9b711a63f17fea40a043b47d7fcde3165a378914ac67a319d136abe2aacd8903b7256eca7a89cd3df135afabd7eadb6a5c3a1fade25244b5edbe6f8fb6fd57e053302a5c2941136cd0ce3f13f5346a304c91987dd1edc4e888fc15eee441eafddf204ccdbc9a20a1f585efd1f78d5f49f28d7ec2db756719b0b467ab28469b32f5511d3dd4292d7d50a41482cdb704bb17185fc524a11d2fc259b005faae36e2782bd36f44e57e88946867397f1d8e8f31c166519ce9960513a88becc41a5d9816da561982e5bdc9744a4d77628c2b693fc337d3c61687a36613bfbfe5a624b8b4bb6dd)
(pk 8 30 0xfe9cfd6cff394279297228a50c95ad077cd4e1f6d2e6ae41bd378fdda24df095eb4af9bf1e239093fbccdfba7e413693c04d193e1f2f8276a19bc284ceec14bcdedbe866672281056d5394d65f313b4068999a31db33aef87c15b57a6b3ac59366d28b6f5b63de89fc222415a0226ccc1525e6b7ae4b9f1bd3139ddf20f18524d824137eb7c59a0cf08bddf10954b36d217490ebfe5a686731724fba51861cae3a2407d52b4bbd8fcf622cc7580edc455736e4e9d97e4d8cc7413e6116b8520c16184545bee659d40f6c0ad62f))))
(br 155
(br 82
(pk 9 31 0x697b877e20095e1cdaa2332b5cec9d03a49eb07301daeecfac2dee921d127d74e97f81297fd4877eb25d0607c2b4764d9b76914849467593af633c2fd2292c9b387da11452e75024e0e3d64e51a7ce1d69c39918787a7570459a487506efc9d7b2b8bc2ba9c4b71fafaaad525a9d9c78480bad9d54bd168980c1d1532fefe64953915e65adb97ecd8747532ae0771995c92e6949665a0703a72772e07e30bd01bccbf136f77f156af7d09d79ab81dd5ae7f3785ee332c301ce32bd3957737b5f5e62b93bdc24dedb94e5aafa6cfafa89b07d1cf6a031be4946a9102cdabaa5a446f779874b506ed70572cf69b094623116d4986435a1427d5ee827337982b76ab31be2fd3fb540e178a5852a2345a0daebd37a0552921d7b9ca0bbe015a0c29f883b7cfecc9d7e9cafa51a4bdc24660a19890fa5228f8acaf225a33cd9ca7ad8dcf9cfafb2e4eb7cefa9d75c5a297ac99d43afab2aa5aa9223662b2743a99d3b3fb0b5e190c6feedb)
(br 89
(pk 8 28 0x2d81c8a825b6bb7c284a39999d68f3acca6280be271ea88de67f092bbb028b48a077c5e662edbfa4b64edf416b30701c2b7de67f096b97e6fc23171b6506f76b8070a3abd37b8d09630afd52a81256abdc46b664331a6ab6bb54464aecaf74620abd3293ad97253adfb130edb266771477fd7dba64980973c3c6bdc823abe921f3059639d057238fe2fd0720f8d1951466b4c57264072c836d32f814c9fab7ecf58c6fa452f8cbdc6a61554cf657a3bdf226cdb71ad50c511aeb2ba61d7bb6a4ebcced2d56bd5a3da4bed76118c12f585478e6480ebd5720f1c3)
(br 96
(pk 8 25 0x198ff2c96ae135a86b629219bc4e2622812065b4b5fcc5a96851fc48454b12d1aebd8fe3b25be53875250225da844fafd5d6fb5f6892aea9331f49f2d6ceaff4f17158da63a86d7074cd0dfcedbebbc609d694eba8304b52db5fae9a54b93f735f482699dc9732213865d5361113e13730dc5f48ce766d87eb405edcf93a3949b24b33ddd53dced84adb9317364af46fd27cb6fe71b9f582476fe1bae96e1d8aca13f942833fb31fd5ea904917c50f4962b68f5c1268d982b15f52635f127cf8eba4bf46b393e8702eb25b5d6cf8f19cbf52e863a331693ba672813a68a957c476fed70eaf56c477c1253edcdbdb57ea7aca76341616bb7ccad2920a5f19f7)
(br 111
(pk 8 26 0xb15962b82615aba3c074bb6eb4ec9d6b8a57a0740401554b5ac5573adb3fb7c1305523aa68f760e6f89fdbe8399d00ff16ab11daf8b48257ea0ac07625f37b7c29c5756f8ec73951d5693a29555736dc163525bac9f5852e7c55092d57a4e8170aa4456c075ad7f6484d9829758adbfcb552e7c4da5498d1f52ba49fee8baaabe227d4240ef73fb7f9b751e3b729052e69b6ff3bfbb9fee7c4b7a7afa3cbd291daea744451eaa92ae976425a69b394ed5c9240a5d727)
(pk 9 21 0x5733fe0828175cb555826f4bf01d680e3ebf48b4b84574e89d39445cfbf8ff7412ecf58e49516245a855d147b5e181584e5be8ee021c894e8b5fc396fa973fb3fd85064eb540f6cd19d561d74b4256cbf25b4c5a7f7ad943b0392bdd24c6db9fc5227395b49d5eac3aeef97301def7d20cbb0bf4bf71581474b47ae5c4b365b76014b5117eb5d61faefae8150d5740b6ab0ab86fc2f7054b984956aba418609cff0d3704dfbed700f6f9f07773c2dbbfd08062bb6f7a6fca1bd5549d2c9f68c7d02d8552daf712e0e2bcb0a03db6b95224feba3e3ebb65286cff274b6ca72af5ae34c4e136124e8c9ae4edb1a6dc994b67d822dfc57e41485fcb7746c85df17e47ac08b4235603e173ebd02df4bd270c49a1a5babf897862d0a271689a92f85bd77d742b)))))
(br 158
(pk 8 30 0x1d4e783311f81da32d3865f05fae443f3bf864566809853a3464f9151844698736a88c7d5e875399cd584764e1dacc23e4dce74370e1cd9990646744fae993e3f2fb65c39c87ce1ce60cd6575a2f5ae45eb3bc5d462cc268a72b9f5f5b2229f8e9d3fdacb43efe6dcdbd1554ff04286592dfdeb155d309ad0fb5c0e633591fd188227e31e73319257f2baadeb4ac6682ecb65c316b929325d13373af43e4e1fd01aa69fe635b52fb55cfb5c3e4865cb55643664b9993b64a3f70b9d161073a130ab9fccc644e808fc89215a1f55bdc8a8295890d784cdb2ea9719410f81c28832cef7ce76baa5d34043e7ac4f98fefd73dd)
(pk 9 28 0x14ced8a4262fd52171a9cb4fe4509ad8c84d15588a023f79b0a58520a45558fcc57648645a4ceb1696a153fc4b263e994ccc72434c7c3d64d8db6116c852f7fea725dd0981f96cc446bd93919115fc83f3866c8876facafdc22d69fba4b46b6958fd1732e331d5116226b08b95b2df77519df1192d2893ee567714555e92c0fd32bb9db4124422e32d052baf851a5bfe94cdd354a560ce874dec4463a3f7dfa1228c4f7aab22a731c97eccab3f631c6f4f8acc466e520e6d532cb43382fe41d93797a4c3396fd13ab97c6344125709c7ea32f969fcbf04d1220907d9319db5509896cdc7209db4e4589ee85a8fd8c1163d1eba3ae0a54ace6b2d36fa9c9db641332fa9c285a9136993acff55b644dc54b15dca3513914bea2e35d053353b7f9fafb37c1196666519410f8ff0cd63789db2c39efffeee73da1dd1d4d6de1743417c5e69266f69b9d68ccb47423c653838455c2296e981c3a95622ecb4a4b0a11436dc15c6570e9281d443f1a8457c462f3a89c4dcea9515b149d363188912ad017e6e5916abe26d0711b0bb))))
(br 201
(br 96
(pk 8 28 0x73a5ceb1432bc8aa71caebe281d2265dd531a23055388b1228a5e72d6c0ac761157c6a9cd025714af5f15beac4772e0c6db9f4a6676abcda4aebd860cc34b9308a2890a59619a50b3c3f8885fa5c389b22a092aea9d6dac2a5888caf19d24a3a1448f9b5c24b5335d251dea82b414b750f0d87c49b16a8fc64461b22aebcc3e2d4a2e4b0b8b4fa8757a6368c462bc192dac9d3e47d4088c3a6b5f5b22a788c70c6d9a7876a8d36fb5d75ce261b0e964442ea23f35a398d8b2e92f6d0c9d5e94db8acbed973828e6585ce2d1289122c7cd61d6f86c7e8f24a2271f8ca3875be6b0d8293f4a2fdc92ba8631b16964a0a66df3f8227307d4318614a736baf5fbd4ae8d5c68091492246615be973c2d8ce94d8fc45be2905f76f)
(br 82
(pk 8 26 0x2e75238beec0bf8ae89a053c760b8cc1c301f7c178b15c8c2357b5589f10b8b73e2e48ed7502a97f1fdb2325781c74a23286b67277ee1762c4e48cc5d1c129eebee0ade613a93aabc465b110fa377988f545b9e8e5a3d397995e2327619d58827453e59efbe4377e8ce2339549651dc696ba0adfdbc8b491bcc9c88d19d2cba231c0e76d6139f12ab451e2328b831f47e4c9701050c9dcf09fb4c77be2bc0e8ac271b88d1d74dfefec4573ff0e4f34c8113d522bdf49ee8e35bb2f9a47c1735995d0f)
(pk 9 34 0xaf4ae1da3118fc0f577adae67dd86d8f0b9ace48a4727128f874150c0e19c7d234abc5244c66f0afea9686d52fb5c8775cf9bd068edf11059e080cf22bb35b7d0d7aa23f5b4674c61db8dce2f1f5644e1f4a6f02c0e1d320af3971a2371596528bc36177adc579a88fcd6221d03ad89cbe1f3b26391dfc5a469224ce55b5d0ea43abd2f5fc4fe9e234042e9586c143e55a0dd906ea524f5b8dd7497e64ac77f18e2f39d7754e8f1a659df38c9ca4b66230503ada7c108b79a53c4629288a4889d2eb6f337a051cfebbbe5b3fb7dc509f3387dce2736eb2a7fa564f0a6f4a285021718df88a5e64552d52541256e78e4f6f1cbbeb48e73936ff14b8ac3eb613223ac48308327a5768b7cd623416729141b8f1621914703b872fb4a2d3df13bf7107ce6b6ff3871f3ddbd7504953c4f4b1786cbeb64c2f4887c4d649c17853de2e4800f0d2ad1e6bcb5d6fcf0db9c5e436f258baf43acf4a921207053785dd63f0dbc117bcf484fdc3a2299b870141e79bc889cb63e696a95c3c9e4ab6271a6f37c5c686830b8993e58fc830f7bbbd9)))
(br 134
(pk 5 16 0x1ee44af6aace87cd6977385d028632da8b2569)
(br 103
(pk 8 28 0x12be273eda30f9acbe0faeb27d64ab96222a68a5e162ab47ecbea702d68f35967e4115c97da30f8a7a98d02e850c36fb11eb164b9ed5c98c88e4aeae4648a6313171b542122927c2e2694652d16865f116160a0f9db0b1950b9c27c8d87227ecd6d187cbec7a1a58ca840b7f1ecb5455fcc7ec73b50a2d6746585b56ddf965e66bba287670ba1b6a1f2fb0b5d0d88a3ea8631c45e6d5810e49845ac72e9a0c3e5d59752fa2c64d9dd9acc2ab220354a5d9611661b22d2cbeb587f8744e7c9c2f3b26c748952c45e605a1a0577647c7da897c36a16aa089ae8c716c7a187d6752e5d76171969f7)
(pk 9 33 0x1dff53e2447d5097ce292915455efd6f8998c094a29593abf8769415d34a914be223108db4a8286c8a5f7cf531ad02d761e952f5407a5327bba18894b6f40bccf631db5d1b32ede1f25bb79fb84496c4c67160c977eef83e0b2f5ac8a756f40aebcdaa6abe3ef1c1fcca39895ede5751054135be24a0f860ee5a5d84bf3f9688326716597386441ebaf36f82b17be929cb5cf97e451c99b620e66b3e494d6ec6bf897d7a66e59eb04fc4885fa5a1f67c7647b762344f7afd4d6f887350a891506259697ea5f112bdaeb3a6350db3c58c708c86c7cd48b876da2bfb334852af5ae8e12969ba9cbe8b593db7866dfeb7428fb13a852da30bf541a5db38c86d674b24c8edac2d72f8cb6444b227020b82e9bb0b77aa7b53aa50232228fe618934b0f83d2e862232c2f340b54b2fe1fc2bba9105624264efd41145aa4e2cb414c3ff15c6d882fbb7570e4ac4af664b8e41df1a6049108ad474b754dccc3c0f45ddd2114bb7c6a91b66f5d03cc9fad1be23e6ac7285d8c6ba8f16d3eea3)))))))))
(br 207
(br 77
(br 145
(br 119
(pk 8 40 0x13f65aa230e89b5d29b868b3c81d24e51ced7c504ae3d27cabebdfa17364993dd8ed16fd31b650257d23bf72c89434fafe28979e177bb6b8a57f3a3927ec835047e3d136dff92e959d98ce455830b76f24f55d15516e7cb52b81db413eba42ad62d4f06ef8de5b8353f5c927f59d2ba0415be26b24c587fc52cb681c3a86d2790abb9efec976baf8edb2df0f0de5bbbb8a83274be72da0d07ba85)
(br 143
(pk 6 33 0x39d1eb45528d4ff310a69b7ca85757d4e6c2796c96e729ef32fc5b0dbe9487ae4d824113c582aee799ad64f3f62d069e83d57391ac2cb7b84e3d6ff5)
(br 155
(pk 9 39 0x1b76f4e9dd2a51a2cc5cfa73300e5ceb33a9b93efda106e4b8214bc82b12eff572d49d56c275df6918609dcd9dfbe92eb9a541584f2ab6fa281293b9d579706afaab61070292e0fae15c4683423e93eab1cf53b98b4b0afad7ba7516ab48ad2ab6b995d86f573cb7cb5ff84ce946efe5c0e8b1673b27613b83bae5f8aeefcef11bf28dcf9d915076e30eff88af24ed38df827677f70b753a54ee5f1198d75161d752d00504773add4e9b3ee0a83b9f6ff273aa54e54e070e88daa5797c1a96d925c21cb84ef7d1295e652fa0d2a8b490eb8acc613f51181d1e25faeb5d0588eb74e4465bb4b3fc3a9bb6e6322b089b7bef987fefe1fd28df9af28c2171969a6c014ddcf8574bbfc1a6f1fe8574bf1489b1871fd3a793b329157d5596ad786218fa5933e5a9beb52a54ca628084ede0ad205bea0bfe77558b7d7f3)
(pk 8 33 0x12d7df5ee65b792d6ed90a97c159a1d164de1a394a31fb043ae7e4b25b797dacfd396ca687bfe830fdfaeac4fd3d9fbc8e53a317ff7c3d758639291ca5b5dbf7d34c16dcea39c262143f068380d973c9a668a4b75d41929bded5c0d25397baeba95d06b44b9325312faeb5d39939cb3aab81d2b3c96a4e1ebd97d16d953ae98f9892de9a2cc180ceb77997db2d2691509fb414ad013aebb8a5a0a0f77))))
(br 159
(br 134
(pk 6 19 0x624ab18aa31fb558c6140bb506d9649d4854e76e32f55d56f73c439eca4bbb816393dfc2af8cec9d9efd0d88bd82a170d9dbde1d73d93b442556bbdf2d93)
(br 158
(pk 7 18 0x1761a5dda7a543dc255ad5ff28b29ae147f825d4fb622d065b88c3414d4b8fdff319316aee5ddf2eafc31f8aa771166dc54d477ea0a5819c3ce517da34fe31af12cf195da8854ee828e0f5d6fad)
(pk 9 32 0x63f8b767a1874b5148fc9c7af63fe15f50457a22db60f0c63a82ba597b13931ecf6ac495724b1e4d6d2a5a0f2caeea8b769042b7c285fc3982b8b3c66e2d5d8f32a8a0bfe95a547e2bfb2cb7c3f2b8a56ee8bef69ccb57fdc5419ca826f7e9645f7b27266d433d2e89f1a51038f614e6b66221ad972c8544d86cb553a0a2c272dba8eda433d368571b7e020e94f1c3659079c72a4bddd7156eef66dbb341d5d2fd731e914e9fb07655c561cd2b37a2c5f4ada63d250cc577091c3d7d099b7f67e4f0a4fa2df963fa7bb07eba4b263b93af4636f21cac7715106b44ed906770a0ac7573b516f8b8bedae99d85cb23b51289e97ce6727433b5dff431fa732d394f3976d1defc709c57bb6f17de6ffb7d84292b2fb28bf3486da596221e3de617253b9524a548e9592bdb0b4f11559b0a81667e1aaa427719dfdebf535ae968e7d04aebc9c78b92bb479cde8492f35a43a704f2aeff7ee8579fcb60c83c79d8fa171b5b9252b3796a8153aacb2173b5f4143a23af5ed6e279672a5cb56dbe3f718991)))
(br 166
(br 61
(pk 9 28 0x174de95312efb28b3052d2ea6f1b7fa18a2ba457b9686d3e67bea75291edcc1059a2d9275e64596797fcca39293946f76e325cae5aa732728ab397a92f75ccfe1cd1aa731396a6f3948a4ad94b89414d33267b4311b62c8e48a674ace23c0b714d67672a9cb52282a6a5a087904769a3c849ae497c98af75ae3bb6ea860aee5ddf1e613fb96a2667115edd4ace592d7144eecbd6525bdae693d32f57edfe79ad4450a6ff79394e296a594ad7c1e1dcbdf7fc3bbb349cd6fdbf0479293bc725ba6766f3b851ef9273fada88296444c5c9f2362bf54e99bc8d2ad9016622fa53bb676cbde3c37abf4c1c799fd950b9d11943d30d357047dea829ee68d5f6be3f9ca822a337643650b5872a3a66f273c9ee082c725564e9b1e94f6c47274dbdc6a68cddb54be65476906a508299b496502ba9a9e23e90c0bf2be1b2560b33e2bfa62316654d9f1e0aea95ce9814bea7966f8e39d7f82bee1bf1e97247b7f40a9d25859fab6ded2f717fa9f2ffb0b2f931dd94a14a7b2fe6c7909fdb12e9e5445f8697bd1ee1855eeeb2a5923c9537efcf)
(br 47
(pk 9 29 0x37c76ba7373093371c4a5cbe1fafd745fc2df798ed0679e41fdce88de82c292d9311ebcf659749c71a7a9eba2979afa57511ebc24f2622709e6f4c8e97666f9d6e72a14ae6123979330f18a7852e69a1fee679519e718933ff93cccbe5df6764c7fc2825ddb0e9cfb9a682a5d6dae0f337714fc6aa96a4b0aa2e34264eb09e44edffd5b330eec3fa7a1347079e52c15896b8454db989dbeba0f592ce14a0ed26b4a3a7bf5f2120a2567b78299e946f27799d455680a8bcb2ba9dae592d1eafa1fb5b683cd7b66d0a2cb1049dffc9eccca15e5b784e3f6d09359ca972d5f414cc1ffbe9a696638b53dcf5b11e97035419bcc5afd4968edaea5bbe44a10bc775f961336c99f118aaffb6819c36c7b483c792a60fd9a49ad9952a2fa511c7ac3f24ab6ec977730b0993a6e0a5ab65a96f689bfbc791febcecee959e3b0593c158c3)
(br 96
(br 229
(pk 7 23 0xa98cf6d0b97d6ced25be970518f66e79dc9becf7b5ff95329b7e4976b3a916b93e19edef2c08cb1563c2e63dadf29a359365fbb5db3a0524ef1c9e8e77591dc95fb35a3825da191c82d72c8fbe02cad8878be813fa5bab08aa0a3f4ad44edbeffa4b64b26535a5)
(br 173
(pk 5 9 0x3595eec6734f7b45cc9c903c292f0c6f2cec89595cf)
(br 201
(pk 5 11 0x9aa2b6e335d6eea78158a4935bc7fdc930df2b8663dd47a8d54e756f71a5)
(pk 9 25 0x10cc24f664f265fa195d6c7f21db53a3a7fbf0b0f736dd0cae82664f8f546589a276f84f7e5fb0f11144fcf51221c914d3fa54b52e275b6ffe96c244effeb8ded925932fa7844489cb564339a966f11055b27ffc9784ecc2a6c7fe19192b0f1dc6ae2b7c227e591db59dfaebda3520346a0ffd08eb97649aefe4b231dacc702b733327b6e765366b43f6433f1de13ff444c876cf687b486daf68e5ce5b919a1a0545fadf6bb54c2fe230f3e4771cbe9e5aff91f6ac87eb65933004a24dbe66dbed9cb33ca30dae45b4fa6725c149d33257451c7294be25760d9cb58de778497be4d4fff944971fe4876c4af935b7d2c6b9a8f74f67b4bb4964c764b8eda0a1e3584dbc1eb25eb7d341ed92573cf9da22eb8deb2452dbc7bfe536df7c9b3b4368ee9888a47ff723f991dd9642e476d0f23b59353d1d7c7b2aa38a894b44bec1e5721db3bba3bf8efd4aa79d9ee47a433a3ded4f20e5afabd4b8989765be0f19cab0a8ad92dc9df9cbdae70ce98e5282bf2ecb69a96d6134f252570c8c9e260f59289bdecccb20f21db6b916d3567))))
(br 82
(pk 8 23 0x5ad77fd1447df6a9d9b4b15ecd8e68dc47b6eaab5cd6f712e022a617ff67b9bd6422c26f2bc22edb731923ad2cc2fbf37ba65ee12d46f4371ca92b92fd256c4c297c51bd64b7bf3c9686e9964af3b83cc45799f76dbd9d0d6eea272e9af52d9b0fcbecd8f48a1a7adb69309b6a39e44e0f73e90a3fc1492cc0a4fea89fb3a157529055c6292d7566c69ace96c02fdba28f13f8f470b76a3898a5443761607c0aaa6172b6e6de9c228fffd1cba47aae554fd5b51130dc37fae500e84bf7fcb4dbdd09b8613adb087ab2a27914b6e577ea425ad67308f50116db3c84ad40b4e7ff3)
(br 54
(br 173
(pk 6 16 0x36e4dfc6b579b753ab8f5e6fd5f40fb641e116bcb5c277fcb2954d126bbaafc794f866c85)
(br 229
(pk 7 28 0x792286174d2fc463d43399f3df4e59b4beccb207cac5f75ba35ef9ff3ddd8332a54c4836cf74bd935d76492cbfe64aa536933de11e52b2df9e65b64d64a2662df61766b8cc452d0df2335ff60a7b66e55ff329d823d3625917d29ef8a0d9fcaea9714944c142b0647920ab54ec360b6fcf)
(pk 9 26 0x4f2291e5a3fdcdee53605fb055f483793de15b27bb496f92b0f2c96dac5f71535be2d7b830ab24da961e0a12e35d46b6f66c3ccbe98ed66392c6fdf2d50c5fc27908b1cf77a6f6647729857a4c66df090f239e8b4664e12c287b4876c9e66334512fbf19cf5b824f2badbddd16a9ef24339262fa1e138c95125ab23c8892dc9dadb5a759db4d37bf413decb360a2233f2c0b20f1e984ea6c5f2a897ec46564b7f2c93a5eb6ee992ca83c7fb6df3584e4059a5a0a031fe339ff9a63d9f6f9ae145fcd9e6de7be98d6b26d0f8e05c5552579bc95d8954ac7af3949d84deb67237cb055ee141e7cbb3e5c53952b8e6df7c3d7973f6f2476b14e9fb74a9ad2127cbef73ccd3dcf7f31335910becdc63d615b5f92d64e1e2718bd9e95db9e4964482ae2686fd6d5f4dbef83d84e47a11416107b6a38913f8dcab65b36ecc1e12df3592964de223d5ada6ace0ed989889affe2a83cf2863cc73909df4b7fa3d799777c0f823b11272d8565)))
(pk 8 20 0x77e2c9f5d481394ae7c813d797ed20aa729e28d52d09245daa2cbbf09dac6c6cea9ceae9eeb324cda50dc7f974b44dd5ae0ad2de48ff4915fbf22deefee8e02fb87816f63f89d49aa7a4fffb364757337b7167692d7e3087ad1db6526e91af534cda4aa11e96b0c121ea3f53e76895f5a11fcd72c6f7cc084f48feb21ca2b4a92af3e5750c5cfaad4295f92e05ad21ed6dcdbc91fbf3ee4b3354e6c9e26c2fe6dd0f5c7be6c52fd6f9fbb76b9115))))))
(br 173
(br 135
(pk 8 24 0x459d4549baadee7f14dae734c7428f10c6cfdcb611e0d679f38f0f7fe24f7d722fa8b7163d6f19be2fd752cb1e9fb70482668f58f41ed9213ec86fead9e98cdd4824ed7070a118df79ad9d398f5ff328af8f6bb681d1e283927bec97eea2e26e7f51085aef37509923d78f4bf1482fc6db965d863761b154bf2fa6fb09f1725ed56631d1f2aea2c797d84b56d79ad8fc7a1733864d45e9)
(pk 9 29 0x197fe1d8363de69582aeda31fceacdc529b7fe48e2925db34e6a23d071059b1e57bfeae11fafb09cec25e7a6508ed38679810eb33cb5c27154332bcd7539a05a309e4ca8e9f57c4a30d95dfa123dda1ee0f6b59ecef6466d1d8f24bb2bd2b5f4267bcdbc6d8317095270a82afea2f32fe78b768f7dcf64f766fc23df157c7b9f6c2be7aea54e43cf512f31e95c2e1d436d005dd9e66124e43b6148397e5c107e5878a07076540aabf4c07b66bc33a8905764a39ef31bd05b2b6673985cdbee5f0a0f8f566d72d5102dc6863ac210719c119bf8fe928784936d74de1b3dfce7925b55e176c9acbf162893c0ac92811f8bd58a4d7946ccbf41616db8a8bfd72785f8c15a93f87b8ab3bac795f34f61d591ee6d64b5d051a826897edb8bacdaf01a9e81735c574c7f0fecfdddbaa19c8efd8e55e751d21abbcc769855b3df643c23bb7fc548614a6c7af70741cb28b2f9ac0701ff13bf79ad971e9))
(br 180
(br 61
(pk 8 27 0x1244dac15b74e62a85b454dcd7fd9b392efb3dc89edcae31492c47a9eed844b7ee18cde950bb16fd88c58e69ce345aa4a3df25095e3ad1a048bd54d28528e374e84156d9b2858ca111578cdfc61a9d56a06729f460534c0a0b726b8aa975f09c05c5b941d2fa4b56541cc8ceda463496c97c5513f71430d95bf3dd5ae5ec5bdc473c9f0ca333a3ceff09e5c96fe0995812f28a799f99427620a13b3e6926a40afaf823fbabb0c65be2f97bb8f7ca9ff90d2fd902129591644aa1ef265b8a34d75e61cdf12d3fa89ca01e3be972f9e5ac2f5acc4e4be95a5d07a9d94c7)
(br 96
(pk 8 29 0x31f5694a97d24ca4b4113f152b0541b7d2e39626d45a78a84464adbb4ae96a56e39a4abb17e187b89f65fc27b7bdb0c74e1d17a3bcea189cdbf1f52b9ca0338e657a5668d9496bedf19598cbb20a769b425483bd3f617f372a0423abad196a26f544602b90e7a47513c58bfeccadf13f70c6be8675d155d322e19ee5ff62be84eae5bfb45f5a6ce5434acd188fd81594bedf3b4b3c12eacda9cec0bee222e5ea582769ca6d973de0c97be8104ff1d5106036fcac39db01002ccf716cadc734007dc3afd1cbfbac937cf76686d24f851d6128ff393fb8c15ebc7)
(br 68
(br 155
(pk 8 25 0x22ca13e3259b71b24c6cda88aa3e906af4baec58e6d1855e9943c56d91b51cdc8f95b3fa682215b36fb5c574ae98e61f449d5b5745568dd36cf3a63bfc3e79d1563b8d6c98b8add3959aa932a4b3974d1aa55d4e51553a3d79f17cb46e9adb364ad702c25d8f935e2e0c639512dd2ef4cbe4795b64e8f057203a85da5c2bedd2e4af7399603a5af425aed1ba61cc578b4b913a9ca0932722dd52a09d9b9f6bcb2747244eabeba2fc720fba6fb0aaca0d3b6628e6528f2f9d961d2113968f4bb08df8d30674b55cab5f4296f5cd7d203bfc3)
(pk 8 31 0xea9a227b8e9c5071ac5cdb8505d88bf0c075adf08bdd374904f6e52e62836f82d09a5948680a08c6c2e69fd0662658b0632ab5a54be5b24d2ec757c57d3b290891ad1960720619cadb82996769a975e9397e549f85214f7ae13b2d73827edd1e569ac8a19f18b13999cc52b2f9f1768096a26c15fbf079a3b9616a80ba833ad62ae7f1395bfc4f33aaff2afe46bf649aa97e554ab9a1d7fd7aaff7cbd8ec1d3a2775c8b554b5f2d71381e09b713aac24b4ab434583aaa0100375992c4e13dd03b7f8aabd7ea1bf934ecc4be72bebe47e6b13ae6a96d20edcbf1b7672c27ba7fdf8e0e5f7f65fc21e7d98db))
(pk 9 28 0x53b09a6dd451f0191cdff01938cd1cd680dcf8fd758433a6bf982926d91dd947483f5a91585a5e6572fc49217fc1cb6332935c29bf05301ad7b30b2f55c9c5737e00b6e46aad47b49b7a8af6cf690ad4b6b4ea7566a91185c66b45a6fc7b273354ab8cf493ed8cd6f7f8338c2142751f4e4f87e9eda2d0a071483702d0af52c9f69b37fa194795e89d48fa4d62354bb00671fc7667fca3c9c3a865abab64fb69dc9258d6601fb3b2d0e68e4ff5419d55e577fdb4a3c4f7e5b2496aacbf61798913b4bdb94ea393aad64f1829db9a357718fdfa124e7562d562b37ee7c9f7d799730a337296877e60abb2e2bb692f560e2afdd7748eedc04474bd599a56d93127f3ada3f4d74d2a26fbb5bf44e455549fc65bc2ba4ff31cedf7c05df1dcd45ad8a44d74933d0d944f8e762fe9310f5f85732fd74effdcb49f799e7b77f))))
(pk 9 31 0x570aa47ffb94da5ce53a93965340ab42f7262426ae5dc7a9c7a758e477bfe9eeb44bb7c33dc275c72f9c90eb481c6f7bb4a7bf93de6c4d226f77981dbfaa37bdc9a4dd6ce8dea775476a8740e4f62d26b579ee9a39639d878f754bcd8d3c56c8becb539a0a192c3c55053b722a453ed5c36bae2a5dbe2fa0d64c5022c8b9efaa3103e0bdcef48bef627341ffe43996bfe2ab7b46f89acc51631b6e750d4e5f92753acb4582bcd2535c5694a3e2f763c94b21b6afb1349da15ed59686455d17fcc72f325fbbe3247ecb27188b9ca37cb8289b3cf7cbb3463a437e9b801f7050914b303d66393544ed0cc68b31189dc71ca2c4fa934bf2468d88c61b54464521c97bcf0f47e8e235d538c62e0aa4fdc5762df1eec6439e57f56f2d6b84adf97d7ab99a672289b9ea2825933138fcd69adf1377f8c2e1d219bc7e953597d07a89f9b8b26a9b3954e3d4acaa3))))))
(br 47
(br 159
(br 134
(pk 7 19 0x772a1f114c97c773c9746aee518e471f808fc3abd5f52e4bbe0f9dd216d2b8fa2a4f4b8fcc22b0c82a287ec4d510f817bf021955f798d6f3e930cee3be3d44937d25c7480a743fda1b7b7e8524537b6a7105de922a2dc226fe1f92f075c4f4adfe173a67e4af7ad96d9464323e5b77ffc9e0b07e39aeee25f631bdb68c87cef8f0d85)
(br 158
(pk 8 26 0xed2a833b89ae64511609c6124a22b996c9915ca091ddcac6318266adf98bccfc262e135a87e419f563b96aabc2394729ded819d6fd7322aad847c2abcef4635f77cc23fc34b9777c2e575584af83d0c7dff3292f7a9ee347e9a769bbf5c61521bf8493498af418ed97bc1cc3ebdd53bc0aebc3250509b60eef99029757ca7fad658a13b261f43314d6f8bf2c1f444f8b1dca92bcd6c19c297860a1f2da029a634f616ff790dfc1f55878cad195e1d18d5f2785079847e59e81f4de59ca0f2bb8cb51eaf56d0212f3050dc7)
(br 166
(pk 8 26 0xc7eba5483a11943e07f5ddf84b4c90c4199867758ae1517309360b9fbe441e23f86f94aa498565ecaebe432ff687724bf21aba9c949f52cf924bf731d8bfece537adfba61f4d6f85c5f974482f65aa485cbe863220d19e578550ceff9690ed81ab7db5e71c9887bd730e6270422e80816c7af5d34d32a7adf83decde36bae3832148abd6d275344e174beba88bf2c798fa0c1e19a1492bc0b0b9944a659eb9907ed44de964f8f0caa51149113ef4be4f813b2d0f87f6cf07523e953ae3b6f13f8f0b8d8322cc0eba3a54aef96a9b6496817925b8f257366b843fa48528156ab1e0b4f9ae4b93d3dd)
(br 126
(pk 9 29 0x106b32a153196498e41af7691dbd4495bab65a471f3b0df25dcf95d57f9646ca13231a508f92e4af90634ccad9c160d8de1f6d0aaec9e999fefd2a42b5d074438f04275bf4f359121497a4e8ff0a87ec324136fc3d86a5bff329c28deb480db03e892eecdc1b0353785746616d4f88502b27515b0a71e2d1247f937ae97746a9487546aa9b05476d5b413bb083c8aba1f4b4f8513b83c49d725de098e49dac796842aa82b24f9b8c5232474f7b02d52d55559b68c642d58550dbe5526d498547eef2fae8898c3aaff278e8cf968e84a13205b370220a2c3e972ced193b778c6d5c217ee774336cef0aa217db563e198952150efb19779d8cb246232deb73d28c640b1e64c306ef073d53098df2c6865644426155f512dc73cd842b2c63458f56c4f683e40e8cb2977e8d98f67faf516254057a83458c93a596fe8aadd36d14dd17)
(pk 8 28 0x61762a9d65f1f87ec641dae2b2f47412b25bf297b1afb7cc7cd4852f57edf16db35e1bbcd732432fb7d7a272fb6c24a31fa543ee322d85bfc25be9a3f4ab190676630a9922c64c43f4ff18c2474e7c5ed17fd8b70cff854c82bb4298f19096d44e29050fb6b3e941ea53121988fdbe72c92cd1199cede6b7ed751329dc3b1227318fd357a5f26868b110502c3a2d1517045a91d13bf40b017aa5a29056f9d85d6c93b43e32362ad0648540b6f98c3aa2297b71bce3855bb124e8897cffed6102dedde1d0f38d852a97312f9d87724921562e78923837860eb1a0a89b08f45cf7b5bf2c2f9659b53fdecfc9f31136a2108c69c494be6df2d44a653d6cc687c1e770db6a3dd)))))
(br 145
(pk 9 33 0x268b71e925d4be1ff558d74bba4e3d70ea0964fe5a18a57d6f8b21e1534d8a57e8b5f55280d0c61d05745531865bc773506b4d2d741a698f7f8d57f7287af20999f30993833340eead2ae196fae6140575133ff6496c8c907d43e6f4b83ddc2df7c5bcb79f3854917aa80a677dcaeba4a2aa9fe06a459907d6506dee70a9e425db50aa51f5cd375498cb712bb3be9021321e69260cad6c8f524ee0f86079483e3214593cfb0ed6e79e90e9645bbcb7c4f5cd934bb1e423d8d53bf5ce3f412743e8dc79ba0f0e97e8b02cb57b99148f3efadb0bfbe96f67276a9430e98cae9a0cbfdd7982ba9ca076218bd9e8c96e2d5907fcc95bed713829ced2fa09fab55216d5067909dca5a9d5f125f5c28a8ef016d2fa27df0e55bf99e6791855d4e1427df1dc116a2d95ff35e199fec2456b985684f2efe9486197aa0caaff9e82a3c90c55eeb98b7656a82b973a936cff25f0a0282728f4aefd051afffdb101862b855d7b90e5cece5ae7292e32a7fa6e76653aa75b29511b5403586b767f9caf71cbb9effa0a57b64ba674b52718f996f7dbc2737b65e66bd68f4065cf)
(br 166
(br 133
(pk 8 26 0x556896a04549f6ce4b5169470350dbfadbccee976d4182ede0f308feafcdbcdc8ff8f46747e6b3ad3c5556b9e6478979b408a8699f42e15f523667ca933bbf202a3af52cb0e76231fbfe66da2a6b69326c919f1e5f0a8cb4aa47dd5258fe962ac44f823d0ccdcb4f9a24f2779ab8c7cf19f6f154ee0f31923db92f96eea8bcd844cb52ed93b19cd8aafba9fd4ff5495e92c788f6a98f056519561dce87f5ff667c5b3fb9230f56cc78d3dae696e760cb9bb1d672b48119736645f395b2d3ac67ff3c5f6b1fa5)
(br 151
(pk 7 27 0x793c1f2c7cb5d0676e98a8e6e744791d699d31196999b6506339e1b1c95f6b5c83b6a2765ff607c917e0f7ff7c0f653db5857fb08fe9b5cfedfea4b62df14b652d42d267d36f42e5a3d09336ff394ec7ea21b6a97d1c636d3d644bf72c97e23cae92d56b8f4b42ebe998299f513b6ff39436b6de1adca793)
(br 106
(pk 6 18 0x1460b9cbf229dc2e5715cec98ef347e196b279ddb6d87c331c8fa4f91375ba4aac8df18c05651d34d5663932616b23f50f)
(br 205
(pk 8 18 0x269486e3bd81f6c9bfa771f915aee3269325378cc533c268e29b9ee709cd3cbccb6148fbe274137c9adf8e1e71b1e4aea5912e6c7ea7bb730b257f3ed2d91c3cf6c5344c41db6f6f892ee7905f3b48e13e653ba928541edadf4179850de9e4a9a24829a4ff49a5ef99889b6a553cecdb6d211fb7daf743fc4ff6f973a49ee69c91c3cd6324d1527a52db7974de79cf5b094126799e71da4de5fad82b9d077daf)
(pk 9 29 0x51fecde5d22f183c72f38cfc72377939c6cbd1f9d64fba9e7f46f2541a279a89309c51f4e25f307a09cf9305d989f32ae229e8ef7d6c4d260f337529199ef45ecb505639ab74ee4b99cf2e9eced145efed1e32891dfca7e38261514f33ea378f8f6ec643e9a4ad27a0f974a4e455db1ccf92b5c3632ba5938dbc97fa1726935125af935dc33973cd7137673ed36496de7a5d4fdf39f03dbc47a7729f928ab92e6d7c8c92f398a7db11dc89689bc3e4bdf3ba7ad92fae3f6914f9afc67cee718d83ce56c284e914c545af46a05b7db56cf229b0ff5f4277671deb084e2efcbcd1a9d6372d65adb69f3341af7f2bcb4535e4fe87d37092ce1dd99165433ed21b6fb9cbe275d8e9a4b0f11e588fd81e3d6b27954f6946f61d927bda3b9d210d81a9e5d41ecd1e7bc52edf7239471fb0f4c72933104f3ddc57f87a38f8752925766f5d133107f9ed9be4a6b155ec4d34be8e26f1cf1ded95224d2418e39a25925359e479a70f5255c62a73cb55379c83be390ff993ee97e5f3384dbe9f2a3e679bc1e4bbcadb4b9dbe62950b73)))))
(br 173
(pk 9 35 0x147e4fef895cc7f399b468b430521b95d5495d2a578173dceffbe483071f9b57638a8a99e367b0b16af4b93aa28163c0d5ff1e89de67f549f17cb1f1c06baf3c0a36e71d0af9e876c8175650f203f4ce5ae331a6354905861cf7393ee828fdff924586dac02fb7ecf2d1ebcc244ec7ae9d78cca1b1f99b9cf7b52517b25d1f13caf8b4774cd6275c8aff67f7987dbc2ffdaf9d40af520def1667d8f2385718173cebb5e6e75b0fbfe6b0e81cc892eb3d1c0d5849ef26b73bdbb2eb681dee2e0d3869573b64edff27b297c3fa4f632b21b5759bd8cc2b5cbba4547a5df319bf85ab8cfe5ad22a258f9a73a5c1217f47dde641ed6920ee9e6fe3f059a0fdb20e09a55ec269327219116674ec9b3ecda723a7bea1e0af173984824af3cb7d322d7e19d91f9e4d61e55d642a13ed1e53c75ce2ba7fb3193e54f6ec086481a9d8fc3fab7fd733fb5decbf9a4d0feadae1f0708b03fc98d6bbe3242a650fbaae6f77fd743ad926992fc5c66d762c0d43699d3b4d6fcb9cabfe1f6cb9c7e6b3b31c10af2b8527a7f2d0abce7a0cb56d2f87dceb63f0b998cc339d34ed0f493)
(br 180
(br 155
(br 61
(pk 8 24 0x4ea59d95c5abaa9e3a5ccc33ae0868adae97477d4b5bef253ba97d28bf2a4a8a6d751d2acd93ae4be32472373a4b7d25524bea94d13630e5fa8adafa22c7f726a2cdfea76954b6522c3cf5ba395731a54be02d94bf5b26754b0525f4d34a1d9259168d2a50ea94246398e5f14e5547f7f64ae91fdd97ebaf6d522d088dbfd7d2752e13ab84e94b504649ba4b3fc452e8f6c81f31c8ce92d4dfe1497a702adebc3)
(pk 9 25 0x1d68b0829fcf39739fa716dd1e6dfed2aab0d113c318cbda2d2c20a19125a92ae4b37e16a4e0e5ddf37fa3540a02928337efae7c452f6ca253fb5b476f99465a5987f34cf4261a728ab8b9b1b0a2d444a38c857126fc2d49d8505a3b1583af7f31974adfc0686a92d3fae96ac2d189b6d413c7f769d512f0c65aa75bedb1fa25e628f72beaf7684fe16d0a53fdb4ae234936fc4e3a123897b9efa304858111647a48744eccbeefa8c76bd512d6ac22a733fdc66551aea0ad9da190f484e7b12a20adf3b0399557d4d1df75c2bc7315f029e2c2cdfd5118e60d35b2d22bcc9c56be653b4a235664ebf53444d3381ce0efa5c27570289f9d1873fa891dd848824e4c220b6cbf22d6c24444e952f846391dfd37d857f65ec769513b967571a976f84efe62b666d25f96dd1fdceb28b98553fdaee352d06cff2df3e14669cb93af92b94796d6929d9fc7f271fef41396936d766c2114d186eb))
(br 161
(pk 9 30 0x16c9b9015a85332916a6f560a56b0d429762da6e52273b570b5d4a689b57e4955d48cd210554a02ab27ca53999915cdf29707f97e1d198065b8c33512db97c802963ad5ca61937490b8b3b8ca3fa86aa911e24fe4e6966acb99a69e5b51486f6667f7cb5552236dba5e8bf96973c8c9d92eac799ae321dd3aef8d5457f6bca2126686b7a46b513957d22d2ccd8a9c8a334eaf52e7fd169cc9c8b6519995b198f83f0669512d770418fdcc4ec1cd6329a13a8cb39097b273e35d052c4bf27501417184a422277d4663357da19dda71f2aa9e4d64fb1bf4461703a19d9af71837395a945ee12b424abb5d4827d5df1b5edca0db3aa181f488af6aaa9dbfd6dfc8299d20b9090a47d6dedc686179c0af6496fd49efe2867430296c59e201949fccc57ba2b84a1aaa4cdf23217137aa4b5d4d35d12ee95183f92122bd5a9cf98649f88fa508e939b9c72529a1d2f488fcbb561f8953ad9768fb969fda7cc579acdb062ba29d506f3294d2d33625a5444bedb66d6245dd2699991996ada4abfd45e70cfe6526f1847d852ab2d37eb69f17593ea2bbaa55)
(pk 8 26 0x7cdaf2a702e85ec144d819cb4cb56d25b59e4db4ee40b042ff5ba1383492588848297d4422b4c5df64d4e51793296a4a0fdcf7973d8f8fb7222e9aac5292c45fdf1454ef7ee3dd7fb5c623347975055d26893fa89cec4b487c6574b994f722836fa4c5855694950b698ba9950ce47245045c22ece318e2c553b2d3132143ee0a19e4ae0761662bad93315506929753b7cec2e325fc2113c9ed893a7f5d614132a4b7d2e833b0b8c89db)))
(br 103
(pk 9 26 0x1b588d30e605b9436a8afba27333f8ef7de6229a6b336da69755d7cc72c878c48f2c73b44a3e54dd2f88b46593e46d34d6d5f61d6e4d58e1b5d515b4d63fdc51929fcbe82833b194d112d40b4bdc98ceaa62b9bf5f16fa18f263d5752caab5c731b467f2513110fb0c924838beb12f92dc6ba68a12e49ac3ab231d25a6e981a82bddbee48fbfcdfb64d4a08f576633fe6b43324d22d29365dbb5296a0574f61e6559d610e9640ef726bf8cabe4776df01f53a4d2f6444a4c2fb46173b46a8ea9d4ed351d02d51132abc4bf11956730a33a6b0381eca4a0ae74cdbe1f3b1cb4db31191ae694db7f9cbb27b9ef74fe1d4103baa5b7fb7c075d1e45aefb6ba657090e846c4c7f528cb0f8e5d8668de7a4c66d4a315db6119adb4c9e6443e368cc59337fec8c5d414950dd30e61f6ff6c98d8f5b11e104c3ee35c56fd35e838f7bba6d90553ad96dd30f17d0c881ee518e6a58c6a75b138483acf801ea5bfd198d8554a7bddda16689523a23e31147f82229398f5ef9b7f9cae982989d653e7fad9f15a9d68836eb74a96a898fec8f)
(pk 9 30 0x7507eaf432408f175398d751eb555d21a163ca1ba8b53b61c7a74e3bf5aad7921309b3a0ac92af24c6ef36f1744de6ded622d343f25e45762df3f84c747fe792eaf0736465aa9a9fee5b091fb7f8a4e40ef70a315d0f914edee06a6b3fe90819b25be3b9672392247b64dd21e08aeabc229509d90d9ef34ec5b4b1ea688e9624d5d1931a76d9756b491eeb24c3d2efba49cb7c44af4d051ccb22d896495bcf92bcc7a5050786d373abf88331a58abf163d521b13f7259db6a0ee92c4eb215f7abe0dadea92db589ef37d8c42eeab99ac756b0f050a53e0538f7c7ab54367663ec6fdf0c6ee93dd66389edf909989cbd13e2d8da24b3f0a4c92669efe63924cf5715ece90d2f6c724390d48572644a7fa7e92f505e61d6249578d669908783d924f574baf504526b27c354964c42e1d3df496c3c29df1b15e6237dd8e2ddd173873c4c4457c70f48c3a114b5d2ca387dbe1d11c90ca7adfb8be321faa19dbf5b0acaa3)))))))
(br 57
(br 145
(pk 9 27 0xe5051507965ecdeee96d63d4a8730ab3ce528f5dee30e5b9bc2b64ec4a868f8fe4c9cffe19821fe7bb9015a2f87bde10c7852ded88833e689e7af21ac8a64efce0cb95afe6250552eba6bcee299e571bd893a26865adbb9de6e42d5f8b57de64ead1e80cfe61ba79051201cba08c41f4a75bebd16e2b395d3c98cded90a990f77f9a6cd78af316c87b5f7c6b8165c77ea5f3b5cc97ba725d26cdf4e9bef2865d5779cf35c9b9d2c9c5b861d0568f0a4b955ff35a9d165f95d843e13aca185b86a19e85533e8b3c96e591ebb907d87ae5744a73e7b4863787a2e7d5bcefd2c346a1cc3da6bea8b5665c1929ff9a6567bfe828979c6b827170916722d7382b652b612d452dfed6f226cebec97492d45b8a601a74ae0a590e81c65b505ced2792fbd855dc4bc308664afd3d4b21e07efdb)
(br 159
(br 151
(pk 6 18 0x1f419ed6e95965be72ad8b53b6fad83b8cb61e273cd148e174d31408757a2aa2cfcf31dc9ff8c679c18757c2d35689fded6c9625031c541f07a5647abd2419dbfe8b0393)
(br 164
(pk 8 22 0x12a5b97fccc619a24a1f5ce1f0728bff35ae3bd22da5d2ad53b0e87bf9ecf47697e307f7c763e891dcf07c12edee580ff353b9d6cee1b718fc0e8e79ffe045b87ceb0db5cc66f254b3fb8cd791535be3f3b81e48241f772f95c45ff9d8fcde962bfb5b260fe485cee1d25abb9d736ddbe7f15c6ce7a709d114938d5a93cd464b5c5abe4a2df99c7d16c095e5173e915c95b7fe49df24bf9eeddd)
(br 60
(br 166
(pk 6 11 0x13e9e38be3e41bb12854c98a54df79be6e84e26de2f8c88f5556cae360d8b84fc75d1307e9)
(pk 9 28 0xaf3199f5b379f12724f89f40b419d9806b5237cda8867d3ec032347d57fa1a8161711f8f25d547ff62f9d98d9b02d0679e3caf9e11e641d4186d34f9fd4e3e83c67e2c4fb7a370bc91915eabf23ff8f0b8c97ec2c7d7b0f8168359d2bc6c8e92a70d98aacee49575b0785cb56d2aeab5205c7e2580627dd6a918d7f191fc752b18f1e09e33e24f932c4dcb39fd4e322b87adb1e4fe116dfc1d0f7ba261aa93d2ade1ba13e25f2bd069e61e30906e75b0b098d9693c86ee630fbfe628eab4196aa71bea4122e21b698c72b0ba88a84c2edaa9475a36757f309c6f260425a7d565ae36dd0d1bc9ba1b3a54c6b3a1b175766cb57c4c7bb2bcbe318c9dcbe7982ca371a595e0b422bd3bfe8329e78547d3fbde8c40c5a85a30e657aa42a76831fa56f62be3c5f953cc5ca95d411f29c7eb70dbe4a87e3efe4fa207d6977fe15322f8cf1a536e5721d5b7c4d9caa77183675852d4bd7f16e139d14db9f8e75a4c263fa5f67389ad82a7b8cff37071be191f099cce39e2d8dd561de784bcd6c2a58ee975237e0aaa71892fa8a034dd6a4847e515a573b0db8e19e6a95b090f30b07684b539a377185cbe1b2ba063e9))
(br 229
(br 203
(pk 7 23 0x4a9dc959e628315ede2963c9a5517c73256023b9bc9c9e942a9de2c2773be5cce497f2dba2eabb1e2fc68e6340b0d85cae3d1ebd0676b998f9e71f38ef444e39f48523b123b787e4ab44fd36e18364a8e5b57f605430f7d8fd444c1cf7d6cab4b89bb87f8f07)
(br 34
(pk 7 24 0xbbb75ce8aac8a7291f8cae615a3b12470a055cfccbdb61fadc35396cf4b6c20e47f6270165a744da2361fa587c9d5ccb5044e76074d4193025a6df8f5e0f35e4e95c3a3d47431381c7eee2b84b8cf72d0cb99065856f92e89372725a09842944989dbea7038aec56e628a29d4138c970b7d6d46136f92b7a13a748ad7cf)
(pk 9 23 0x9c07f61515fcd02148916fddc98ec5c1b86718a5bc27ddcb0ef0c275cf93e45ee8af25c1a54e522b0b461f2fe917d0d28771c8a8323afadbfe3b6f6121bff2af60f9da6a5c6c9526b738c3a2607015de180f1dbea296624baf8eeecc3ff17dbe5d953b474525d7af60aff915af0e5d7515393cf16e25776d8b763e3dd53b1e1d1e87d24ffc716e2a12be5d5a9ff470a92a194974975f4537ca9d2ff8ab848fec1d4b97c6c4bde8fd1b83824b744b495d24cdf1f90edbb1c6243e0594da3a9d743b34243e05b8a0ae37b7fcc6873033a0c6d3578771e4041c9ba5ae86ee0aaff86d1e48160718f955f2fc8e2a03c58de5f4a54fb01d8425dda3204bfa4bd3ba2d2d06d2d7251d9ec3c41b14d88b2b9ea20f5b25c1ed25189b539ae3a49e30529f244ea21f695703956a335dc76832ddbe2e5107d7e58ee7ba30c4fa25edb7381c8a3b7f27852dfa1b4f98823e77be4ff6038af82ef1e35)))
(pk 9 25 0x4e45bfe5fed718252b1b2d426d3e9c132e764f36fb822feb9e70c3b9fa42664d3be395683ec2fe45db0b7da3fb4e1193b0f09b27855b7b0739c7f248913c257050178e78be6406a9582db2782ed1fe19056c1c124e55b6cd771ae14823ed276a7433cc1fe7581c07fd387464c539828db4a2c52cffe702ad1cab51da08a4f30f73e07b60f89bdf8e3b91cc9ceb73da3a54ee784f09ced79884e58774186a35b07f7ce713b9496bd694aa687cbe6343632f61f444a893b82a9cbf6ddaa961cdb45a770d8b9b62ce3f63fc322ca91b4aaac52f36d493b8285c747f3271bd816da9e953b8c86ee8da2588ed423b936d31a1502f2b8f18cf154399253d7c36cf863a17eec58c82e0b05d75242ada5f0eea84b8ff6ae02b68e8fc25c6baf71c43071dae829e9a0a1247961b27f187eb6399d96a40936fa9fec2728150a1cc7a2aa0d4ff0da7fd787f2b285c613123d7711e199d24f05431f91adb12f3ef49545bf87fbea29a25764f4abd86c87c6e349d255fd34edfadfd723f3898d7977389bb93c4c3b8f0763)))))
(br 166
(br 212
(pk 8 22 0x1edbc4fb675712df2deba1ea9d5d069ed9d52f94df554fec952fad334c0fa69aa7542b1ff5c6acad8b365d313bb673b4f1f40ae54296f66d42d52fac9df8d3094a87d06596ab36a12d2632492a4f5742e776d63d9b19d9026a48e1f6c9ff56ce832596f11be85b391ac785324eb4a7fd377ca3a9c4f9d879076e4b5f93dfcb4449f0db45b959fc36f96d3bb0bf67fc64bed9d8f0fa531e4a9099b7d4e2d93749224cf4dba1b1ea84ee8e6f2b85ca5462a5cb1ee759b2d34ac36176c97d2a05f5)
(br 182
(pk 7 23 0x6695878eede5f5b112d9bcecf31db2dadf4b6f35ace9ddb750a9dce35ec50cf207911dc76d36c1724a82b6a59afe7847987dd3cf486f26a7cd8d276b9cb14969d68b8d6c96e455111ac989c8f0c1cee92d8a55b58454811b)
(br 227
(pk 9 25 0x3cca30e3a4a5608bd9892f4cebea705519873c6679ac2a0a1f4b111f9d8294b47a8652ccc45d43cbd1be5ac93d1466ee4f3aad7692cbf5b538f57aea5aae6225a29f701678bf9674ce1e155df087703ddf4ce5f196c85495eedfea76d22f38554d5b0ab3c7732f76d269511422cb8e76d9379283ec5d5ec453f5b03e553c2b3fbe3132f4def6f3862c939ce97f31f96a1b9ee9c467909a55107c4d6496bf27c5b5a83dcea2eb09ba949e6b6c4649727c4f3c969fae6ba2b5e2c8fded3cf263849eeee47c8795ec25a14b79ae6bf8ceb436d36ac90cb2766b2badb0931acafe7191b37c4534af6c88a2a3b9371a791e1e92a4a2a966d424f8153a56d3ba39735b4d4bf63364e958c9cbe43ebd49471184e05f1b6b0ada5cfff391454f949470f93e9d5cb7df96d691dae0a9ae6899dc921e62cc867bf93b9644c1ec2b649e726d39296f9dd)
(br 62
(pk 8 22 0x8db2baea1829d64bd4ae51edfe93b726744f2e055d5befc3d5f93e136dcb55a3acb55146e4f97e972910ef5fa4f96285ffb86c3ad2f5408e34af77cdd6998aa73dfcc66a745003ae2ead27c31387a44434ed126a7a598fb2ebb975ca5b3f2d9697eeffcc877a3ac674fb716a5bbd3ad45fa4f94a8c4e8289db73c8fce51cadb936f858adb96a877a7c92ad1e3275a34b71b84cb6eb975389dd70ca78d8dbd11e49d4e5a257edbba4baf5be760f7b4701e29e128a1108cb9e44bd4554d2296d997a3651f305139d4f4975a52d781b9a6c573b24dda2dfeefccdbe0a4775b6729f2b6bdf30f3d5296d64ba6264b64d26ee515a393dc7095ba71b7668d5550dbddecbf2d0905da3345e7)
(br 17
(br 257
(pk 8 24 0x96b99987ce56c5228d2e887aeb12ca5c6f62672dbb7777b475ebcc7a6f752ef187f417b274467aedf5b19ed6109dc974cd8452972843cdeefc4e7588a6bdccbf923b8d154eec2456b9988983fa5ef9c6f9aceef7f25389fbf7906c29b475933cadfb7f8f2b528a8c6bee64f8b27a45005856c7bc4272e4513aecdcda14a3ceb40f31eb29e12514a266b2383c4db44e1273a59a7541bb9b48fbe263fff146789947d93d2989d9bccc1397b63bd26b279141e79c73225e73da7bcc32db7c15bfcf3e733229bc4e7288a7e2fa3d109e9256c48e551bd6469721b14998fc550f117691)
(pk 8 24 0x104b71e86b248af62bdfc94a2393ca7ca457a4a62bac592317f3c4724a6b192fdec52b3a7d15e29a11cfeb3947ee7b09c1d51293f575ca12514f528ad9e5c6272d6f8c51caa973abac5fe748a22eb9da088c54b676165c88dce5ada6e7709aa6f207e4d632361ae891c9b91e49f4b2e4b584fffb833ae74efe67b1192855e676f7a7095a7c64ccd6f94bd9c8d22b2540a9c462961615571b264d6cd815cda56af09ac95f48943ceb92c096903ce903d4b273a792df73b94e36252d6d336cb7c1e574aa698e3c9e862d8e810fac691b24811ae191dd))
(pk 9 22 0x3abacbbfa6bba96bb712f7e137f08ae65afb8efe5c75edd7e2d7ea88eb5aae6bd2c57992ebd2917a529f16a5f9b7bb4e016b49646b732e8f82b5db40384865aa5b5c95c60a12f3695552ef714b097f3140ac2a7113cb6849759b4b5d14ba5dc7964e52495a50a8bef96ce593137929f427f1fc62bff1fd4f329b615782a72a92c8a5e6635eeba2be9e84a13545749c7ae5d7bbd889bd3c523625d5e5aff8faea1546eda6c39fdd6f7235aebb9b5188a06f0c7e7596ca49fa422369b926437709d6ee6054bc25b2fd0caf44869774aa8c689fdafb725cb2b6c034966cae0dcc575d56cdc4b235a2721e2ab64ee5f289325e16f8b2c48e4464dbed1656826d9ed28c52d4464956e18af11ebceaafeaebbf6dc144ec036ba88876dbe12660a27511cb019b9378d4c03b99053e3979c9728f9f2392efd269f7a2f4998bd93dbfdfbc9458f470a927ddd4a430ebd331556dd43f728627053aedd6a1fae8ca7a082b7d14bd5d3969daf))))))
(br 173
(br 135
(pk 7 22 0x2ec59bfa86c7e5f2c8d9f71f16c5706b166b2fb1e5b2bb6ea9595d1f8d7ee631bc478fc93a8b32464bf5b2d35bfe3a4f15d2a4e0e31bb24f385ce30cdca9d004f2257373e9bb9c51ab7c3c51bbdd2e63cfdae097f1d60f24bf5d9a5d7bfb09f45ce9da55a303535a2cb5ea26d6c3e5f331f85e182a970d9da1e9)
(pk 9 28 0xab6816c7837bb13c938c837c7af145372a3b5f9f25393ffcebb2753fc326fb678b44e3f394aa8924b44e3f513fc30701ed9ac35f527ffd6de6f8b6a540fee47437152a5709f69dfb0290692f71c51571a97ea4aabc07ff99f3e71e4b82cae787cd63a493ddb21b3e725dedb2953df55f35c1d6cf286d1a5584e40d59b36897b99f5d6bb3633c81aa1c1ae95da31552a6ddcb6be4cff50dcf35b65ce5f8b1023de2e7aebfea2e3152bb46f3358deedb5c563db25f0f874c807766b79bdcc6d95d0fa55c6da37c58b93cec3ed90ee91ce6d69667b838ab5c152902aeb690a3d23bf82a24360c8fc55aeba0755b671e9fda78cabc795f348e1d2b81da52534ed6420c1a547e8b92ba7f6d02d42812f82fa48aab7e0a979ad68d516d74e7ee7b991671ddb2eabc77d441667f3df9ced64f735e10b2d6578e9c68cba8750d84be57e90cf4ec8d95972549dfb0f))
(br 180
(br 103
(pk 7 25 0x755097cbd51f7039b69cd945db34b12f78c52664adcadf258339d9eed2f7349a8b1717c55324ceed4d093fa5a88cc127cbbf2293e453ed52417b14b59f2d79f2ab8645a688bfe0ce11e36f97a7beb6c321f4acfe80aebfef612eaec0f9d85c267314a1b7fccbd432f4ff7452076d71a28ba9a07890fab20181cbacc879fef885e9e385ff60a728c9de1)
(br 61
(pk 8 23 0x259af48164b1f2483ebfee1179b91a6d39a08e6a7d9369c3f8b22cecc45551393251290fc2133861dfb11b6baf334d8e68cb417fd351662df115d8a353c65f1904b94df5a1f8d75214d232625a81757b058611432a9eed8d675093b2295947be5be531c750a4425cc9d34b5a2958f3cfa55ee12f671a75165b972d833a082b7ccc48067c65493169582b8d1d7ab6d2e519a2cf)
(br 96
(pk 9 31 0x36ad9acccfd5b8e339adf0fd2eefe588d68d9bd711cb3a876a4731a7c6a6bae918c6799f9123b68b826e38f9aa961fd24597a3f0ff865a8fb23bb23996f93f49c5695b64ba88fc656ccda6196c5cf7479a694f49118af1c972b3bfdb85eea2a19caa2c2fd5ea847ed90e64ff64d5f4acec7bcf32ff85da4f61566b58900e353d8f89f1de2fe82177ec722c8f3da50c9f3af5cb66605c2d2059afd6f8888a4e011c9d88b54be321725693aad92b8a76d79e258d49f342b1acfef646718297b3da54534b5750c4eafd33b698733d2e450fb7c80d0e397becd70a0dfe4e97fcf476619a8c309054aed88af734f74f35e39ac64d79a1725dced28a2d4ff6abdad91f6dd1c9ac643e7bdb8559c7b3b4722cf2d051f8be5ec7239fa8cb154ba4dad96d16834a9adb2f6474ebe49eecce197a5f96a66b6f3691f914891c5c6b7b056f85d2aff8aa5a8b119a7b22ca2f742d79e6ddeee9992a685f8f9d)
(br 136
(pk 5 11 0x27d097fdf528c91923ab93c1dbe669a4d17)
(br 68
(pk 9 25 0xae7f055b3b4b99862c716172799696f87c963cad426c876ca574fe9ed78e16e13957a791e49b2dc04f644bd971af491ded3414fc768b15e7bda358611614f2fd399ca5a26c277903ec627822403bd09e5c35914d3f20dae82574b02cf3f89c3fa2487dc34eb3b69a58674a2449d3aef95d6d852a26d9033abe275ca5cf6eb0ceaec8664808b92d05874872c11ddb6121d1091cb016f99cf279af2a223230e173b3587caeba4e117b2093b5e68e5134d7b6ff5a7513b3cbdf69cc4d1e977788fe5703842b70cb49e7bbbc5e44e7ec19c5f50a033427431711d6e1e96d356728b7da4ccc4ed0cffa19fada2c79199f82a2cd36a90bb7f989077c557fd7a7287f341f6b5b21afbdc72dbd9d50d3a2bdeb0be4132ef7332fd173c4ba1a67414ff1c974bf7238a45c6bd2479d)
(pk 9 22 0x9e8eb6bd257a5be69311f0fc1bfb2e84d38fe96869abaea5bf6d3ae11474f5d0fa54e5849b16d725f7c137a2b8fcfffa2bfb0b3a7b942d455b136115dd7d84ea4959eba4f0ffd9383392c0e86d75d6fad89a551672c22e4e6971f88efe760b213ab9447f792e5139c9e56c3abd404453c8674ee78e53fad9bf28adad25b5ceb6e187eb98170899e54784e12a9433b4ac3efd4b5e9caae238fef8b56c14aeab5e9484c459e862961694ad9f4ceda65ea79e4a228cf43c61b9f27a039723b591c19d848b430eb5de6228a05df033ae2889d9387293adb0fb1461b08c9cadf1480cecc144edb901436f9ca272221e32a9d114522721bb17239ee45fc6d8089d7669d40a798e61b666294d37e28a74df729156d2ec2b559c6c8e5ebecd23e11627b951f80743c638f29e53edded4792451e878c591d3e68a3c3cc77b4fe99e59d33d3fc3dd0b368302cf88ff4ced1bfe9535bb3491e889d35ecff7405543c5a6c933d6fa6714fb9ecf6878969f18ebadba5506932b1523fbe7ea9056f9fdff53ada84551a6fdd1647f6f3289336e7f9e2dba4b95c9c9a66be3195e520ce54a58a50d74c6834aa2d845f9d))))))
(br 155
(pk 0 0 0x0)
(br 103
(pk 9 30 0x63d5c3aea7f3ce489c152c3c63398736ff6a867daa5f41947ccdbc90f3acf3badfe09cff058edf0a98fffb634d9998b7fc591664750f293181ef36a8ce908d28631cd70c3e5ea8911364930cec86b5b5931054ac65458f11e115cbdda5ac2d931133ced91cc7dbd536767cdb2c1424869426dad9095b17fe40bea084b4150c2357efc232502bea05bddb6a45f28846dfba388db427e22fbdd6c451d2dffd80f4718b93b172bd84fe592506c2e632f87ccc8a0a72e92395faa264b3cd7619fc3989c8a766b4d6d3239224d5bd91c944b38f7c5b2d19ac0b2f86d1c4af891e0ceaaf0d9fd34b26bf923dd6afb00b396cb5461b6be26cfff613c785dbe763207cd3369f7128387744797267cd607890daeb467f039289b643e22c263928d)
(pk 8 26 0x1bfdd25bd7bf2f7f6810d84757a672387e45c92d14f70c6f7f1bf09d4f6da62745a8b0a052ed5573aa3991bc756f6d3171c5f6948fbe5e9b4e69aaf6b225e10b9c9d51adea5d35cfa4ed3db1153b45feba1f9887e6721b358c5de923a2dee5b0f12fafb1a6f7c4eda7b3aec9eef6b2816fc112dbc8fed144b34c20f25f31fc8eedec822725ecfb96caa19d0ca3bdcb3a559c07a2ed92cfc29860a27413fedf5ba21fcd28b316b95af18f5aea7f6d2a7dc4b77fefec8b4793742903c63d6da09144e3f02e13cf7c5ceddd3ab32e95e69e6632fcb189acbe9a8b922e88db7b987d954f6979d))))))))
(br 87
(br 182
(br 159
(pk 8 29 0x16ed25bf317e18b7dae982854ecd24ac3de9a0aca9a638374e771e6b4147ae76ac76c21b5b13778f41c4bc3d71d91129ce0e5d656b86c4e1cc458c2707e1a540e8f7a2dd1dbc8e9579cb3e23b736ff46a15319ca4a13b7a55398372e53ffcd7a5e878a50c0e07c739c1eba6d36c39d61d28f3fd4e51c24703850fe590dcfb4972d1fa082db0c83f6db4db1aa5f783a4b265e9fa5d6d44f426455c6d5161235d55a1b1e829d96e6daff47098aae647964b3f11288c8789)
(pk 8 31 0x739be28dd31976f407d7096d668d72c8fa455de5d16e2bb5848f6c5ab20cbbd2507356d849bb498d31dd9b5df0cab511371a5964c6dad94322efc4e652722863f2d6bbaa881cdb05d3695d25c9b0ad8a88cc655ec9d965de4ae40aed2fca865b54eea6b5109334dd2d0dee5ba3888f9b44c570399a9c7ae2925deeb476bb8db5745a636d335848f6c8f0cb732b65dc3a3cd766bfed96fa5ad806bee4b23432ade4371c96cac24bef34f51ef1db5c87c195ba89e5b577be2bab3a51b09ddd877ce4477aa1e2c92e39d451ddf725d596c4effa1b5cb5d4243624b90674e64cab31bdc88c6ace6ce11dd116e51de9ee270638e4a5ef8afde16fd33584ffec2ef0568ddcf732131977cd256f))
(br 227
(br 159
(pk 8 23 0x7c96ede873137b5b23af6181f6fc7b8e0e6f7783f2c0b248d927a67b439e6524bfe432783c77783c3eec41855ff4a6add3786c141e058e6432f69334474f8307887cea7fb2eac875c70aa9e4ad91aa487d06ec4fa37332a68bf41a1a6af88f741e648d53dfbde2f9f9e657037b64fa9d840dd684f7e0d9dba66f078550ce456e0fdb41e51333930578a13f306c9c26de3b9e79a8ebaec92ae187c6431b25fddc770f8461b8dae12728fc764c46aef8472cd05078b3de4e64376bd31db1dcf1747e5e9)
(br 180
(pk 9 28 0x7b5bbddb24d6b3b03fc8eb2c16e993c6288f74c825dc5d36fae4ea75b86710ce97f2bf00eeeea1cdee4d6b6cbd97d8cf7849a550d7bdf14ed372269cfcb8a071974d84550a5d3b26d1392dd060725e70b73fe472b77bef0ff493d952a4b7b691f082fef31399cb6f8986b6f99479a6907754a87ddec2b63bb924b37f277fee4d4b0f8ae67692c46725bf1361e74eeb7ecf67779e3413dd54a4ba647f73b23fb5b05614a9dc13a4b7de1f0aa26be7bb4b37064a4973ff1c9d8c95d063f358f2ee5f12ade934efa4bdceb1c129577c092f5613a557599d5ec2826e3f3925de770382aebdc7e8f34d91f5a4740a5a859b6d333fe6d34f2fb491c734b831faa4b4da373a03a5bb20ced6e6515fa625e91f1cec8557b8cc1db5d34ff6738293dcd3a691)
(br 158
(pk 6 20 0x3d2ce56cb4152a1f03ed87d7d73a5a6991faa573ef1ac9a8fbe0bff3197d26197677cf27c303c893e0cd977)
(br 134
(pk 5 16 0x10d3d35dd67446d50da04ca3adb4a5735e4af4efe71147)
(br 174
(pk 7 20 0x2790c9f2ccd6d2ad90f8796bcf76b70b772868d1dd1194de64195bcd27f7e92b73fbf4244c7a86756f17ace758d49ef2f8bacf63b6f50f3a5d7b5f02aadd779d0fed15c9f6c4cfedf4a9ac3e1dcf596d15e6b8c7e5f7bef1c8cab2c6516de7)
(pk 9 28 0x63cda266a0544f91b3caf5d361435d41baad97d2ce496b5149e58444724c73eebaa211ebe9a13776d5b827751db4d5967cbb95e86cda3457857cb5bb64f2763cdb16fb4b4cc623c7977ea434b6d2d6ce127257aafcc77d19ee774d71a85a36a9d9afe243476d23f63216ee98afd55590fcc9bf1f6572add4252ae288adc93b09918e9fb9656721b2886efa3199e4bf385726728e9e5b8c97e6b6dcb4452cedb2950fac87ff7ef21a598c26ca325b571b792eeb3a3bd48ae3bea454b4acf2e925469f3475b3ad5ef13fab46ef23415aaaf1f3d542d5f6134f194b116f9aa8d77ac814cdbfc4ce9d1613e5dc7edf4b84dac8f6c3ae7c327f78af2261cd86b7cabc9f25846b7f117dceeef725f44e6b0fb64ee95595bb79ee7606f9cbe7bbbaecd08d5e7ba8cf273efb0ad9b7963b721f191dccbb22fea8e488a34b3cfb3df7824edbfce50577a55d36fae86c3ec2a2d91ae68f36cee49da47322c915b9ecca5bb0bbc3695510f97cee32df6d6cf50f))))))
(br 92
(br 180
(pk 8 26 0x1ffde3cb852f599dc64f23f911309aad76691e041d92495d14cf9090e6281527bcbd4b4f14aac4e1a77ef8074b069db4c879c2633f7a203db0a6c0f0c0dcd9561fbafd135a497b6d69123fbd9251d3ca7224fd1fb924340a11d50947d239c037aa31af07546d2460687d74ccbe5d9af6da9e7694b68eab36894b01cc8267875c74d664f2205723347ba47190913a23474232955e81c071dd2ae77874b0e5f0f9ad75c68ff0cc24c7ea72bb9ce722138cc71d8923a7bc8eb3b1f87556c282834a87c6997cd6df252d6973d130bbc28779fee6f9dee519da4f2574fdf5)
(pk 9 26 0x4d4311265d0f0eb36d21bc9a5bdf379ca54fe94f3de650eb3b9c461b6a88a383ece92c250fad6db3a0a12ab63c36e349249e9de3a5fa9d521af6570481f4a07050d508770da912b58e43c0d0341c1436a159d0088c0d1d24f523fb89412b60a1aeaf7d2d97b129b4be1a794f6f9dc4dcef74d13bdf79d406c977ab89448c72abd11bddedbfbf16992b9dfb4ee662b878faa75e9c9a6e9246c0d12222bc709f5efcfe0726fb867640d471dfddbdec7a8d0299b681fce9a12d50e98c467f03a793cb53544ccc66b4a87dceb1e94ef256f111bf643309ea0a229ab69e7f50b540e1d1dfcf5b7382849d9e4c69aee23f603aad4ea93ac24b7243a494a1a3d86b9d1c73de80433d2e528cf77b0b7f8c0dc9392b97e813fbd81d3daa3ce918d28751a88c44f55e4f3b3bfd277993bb64e58583cd69a69ba25ea23117b81a49124c929086cb5aa4852889f5e1a86de27c7695a5a31184e6aebbd5c96690d079ae39ee0d1143470a0eeafea5b4a0d7788c7ff7134d1af9fec86908283fb4bb35d5859743ce4bad607f3e23116cbdf58a0054ef70ea42437f0527cf41209277aa3))
(br 212
(br 120
(pk 7 20 0x1c50d5f318fbbc64e40d769e515d9a509cb54ee6e498e0f678cb69ac731e58a33fbbfd9a41f4aef3934c74f27ea9dfee0c0fe92ae49e5eddc7ec92535b641e5df6405dc0d7b6acdd3171e4dd2fae1dc666749bbcb4a4239da3f079263b648faa241092bd9cb096aa16b8f49f6923)
(br 96
(pk 8 29 0xb6a225861f5ea9c7a0a19e373b7d2ccd340d36e636788f169912c84faf2df557a2bca82b78b777346366bb081b74eed9da22069ae3f9396a599adfd79dff15eb6445645715dbe38aeba1e7788d1dac4a5cf8c48651ce7cdeb57c44efd219ea84b77a1e8030b55a24a47f12cf3bb651c44d61487998e8edb227a56f68ceeda1b3fbe26b4911ea5d17d28ee551c4ac6a8faa220f6cb462335e90fd0d9222590db461f5fc644b099335f124be4bfa124c844f92f8ad25e96b9252eda9edab1ed71d0a99335ac467c52fa931fc7f0e9cb6b0b63da3a92da510e8cf23cb259f96fc9cea1d9525973867a6a852eba928f599de7706fc4b7ebd6b2788ad6ede4f7c66fb)
(br 165
(pk 6 24 0x3ab6728d3ea3e8344fadcbe9ba0f114965b4c66996ea96abadaa9ddf9b5a12345bf78ea06eab6a23d9b35bbcd32c9e6a534f887eb7484fe3d50a51dfadc8cd531f3707)
(br 204
(pk 6 19 0x2ca79ddae663b4f127f3bc1c44640b75017a4d6750f349183f1c777225559fe0c9e77d9)
(br 114
(pk 6 18 0xfd315ce4eaa069de344778de97a778c153b0a6e36eef1ef1bc8f52eb16e7a0992634058c88f470f445379e72492335b64959b3bc7f9d75c9bdd)
(pk 9 28 0xd1641a55ab90d6a446ef5d927ef4c5bd7f925687ba4642339ea5acd9e9c92ab538488c64d667f2cd9a474469d377ea77838068ea551cee456de20ee92dc4ff5088c090d46e4a769a9d314bdb66bc39bbc4a1476cc5bf77b78b7c9125bc97a84c25d574fa0ef9e0e8e77b78755c4ab77516f9b12e9c2c2377a375d2fba87368c3c25b7ee71a623390b3243c571d337de5fba93c6f1cdb7943a6a7bf08cb7358de4f236d4d08c778dbef29dd57c0d1e8d6b1ce8c3277886a50346cd2ca68cfa2d25d503415ff119bd2a8e2d4b56e6b234ca6625e751d871af68cbe321b11edf06947aad4ee332a566285bf5554b5414cea5af531521035df896baad45ce4ceaee68c4f86b61d3143ece96c69a6975d47259a9692f8cb36b71bd247aee4975875cfb230b15f9ccc7d0286a4237a9c487542ea491cc92be5f81b9b1bc74b64a1b3bdf927460716755aefd1ecdc03c0651ef95091588c07ef4c5004eb00d4fa06dd378b64956e0fa957e0696fa4b3b858a1b3bd49eecd359d1931a19adb2ab50a425ad2ea23da36bbf40e2d6eb0b9b9df834745b84bb9a5677360d366d6ed29a6b6161d750f12c678ff))))))
(br 62
(br 103
(pk 8 25 0xdfe7b895981c37f27c83c3634ceb0ce8cd9490a7d8f719b55d2e29f693e2406ed15ccdd40ef70ec717c8898f767ec2b93b901ffe675892ac36ea758756fdee12bf2af8ef48090f7fad035ec2871dea8dfc225ffe9ec9abe9222a6c774c86e568f088f880cd771ac3c8e1d1ebc0e5e8db4994ee1a3909ce645f8939a6bb136388928c3b1f6fc0d25323ddd07a188b3a2baf7178b654e228100cbfbd14b8d733ac0dab04a29ec997a9664aa84ad44507cd3dbb9d968299b5e039afdf)
(br 145
(pk 6 16 0x2fd0cd6ba796fb68b75727d4e0a7bb5e536e53b89b16c6a7ebac2d4fc043ae1b90eb6bd6a5d2c96e8d4a3dee5adfe52433f03c1af614dbeb9aeb478cd3db)
(br 96
(pk 8 23 0x539b73f3941e94c06861994dea5cae7521ad6d87faea2d24751289161a9c4bc3b60aef8ce5cf14eeb3cae5aaf4b76925e30ef16b2286dae1d2f55d45a43c96120adf2dcfe9096847dc3fa7033b6fcc51e37edcb452008b7f49f21eb9455c6be5d4e4c511ef76f9af35db3f54e4bdb5fdd5f9af2ece64d571367ec6a5d9e96909d6dfe4f87f0cb579b6af5ae433d1484e246be5c27e5db6d93)
(br 159
(pk 8 32 0x9dcfc36bae9ca76fd9e12ab3f8a5c60f2d0b579b5e05733b2d6bc98a127a2bbb8a25abcdae5a728f67c91dd3efa43dfe07e903edf81e7e149afe6121f1e88afad33982757148c383decbe4b34134e2ede8258da6582713b41fa49ddfa909317efe12156b93ea7418ca3aad753e5c869eefde626ced403149af675fa36e7f8731424861e43da2d402f6a7369db1ed8c28eb0507)
(pk 9 25 0x24226d21d1df5092fc975609b65ead94825ca397f48f2e4875cd2f67e3c9d6787e8e574844f0c6575be9a2edecb558e55a16725485a525344556b526a78cb32ed392109d76bc26276f968496bc64f0f4c3816db5d4e29053ecf67a2fc48521e7fdbc263e976b80f6c86fe4d0a3ca882d5bac5a8cc2ada8a6b5c87a4293d3f97e2fc4b8e6285a95da5d643b775e6ab2d452f35d397fcbf243e153b07bd8296f65c519436903d6e387443ea275b1dfbaeb4cf6bddc2f6eb31f84cf424b9db13fbfcba49b6972fc967e51ea727e187bfa6dcbf1395dee66efda57569bfd6f7c14a734ad0927c4efd6d5d450167bad4cd212d0d8f4a4ba3f0ab3d1cbb6da5bfe679b7f914275c664a6f3dfab5cbf09a21c94a59242b8c39ea05b36f76ff487ebdbe1fde895989654ea7a5ba7090f53e7be91d636f32dbcc275cdb84d198ab7)))))
(br 180
(pk 9 22 0x5d2d65dcc924cf7ef2523ab8e56e49e33dcf75bf3a25071ffb9919cf4e485a49f7325a7ceb7f3fe8ee339d5b9efdf9424648748c6abafc12e34ae5bed01d2c28b9c096c4b697b2daef21cbec64ee3b8fd42926ce66fc70faac9bd3330aab73c77cf5b1f87f58a5b864c6ba9a1f0d39d13ec7ce5d137384f99856c15bea313f2eb4775b38b3dd5eed94b74cd9664f4bf6ef1ddac13eb9c8e6597d3e393d1c77dababe2d94abbcd6f78102d38e9e6262f8bf1e7bbcd7da4fc23bfb5d2dcef4a3f9696e1f4b722d40e8fa4e33ba4a84e48f3fa91cbd7277650eb8e7723cf770c9e43d2ea5737f8e67a0cbd2938ff4b47f992429ecfda638faf634f76479718c798fae6b9c8ff68cc7e5fa70524b5a96e3f6953995ce969c720e7a8b46e9fb91)
(br 174
(pk 8 25 0x10ef61cf6f9bd6e9aab0387ad7758cbce8b6b73f21e16d052a3468a3a218ada90d8ceae34303aad044d69ece4679c3cadd34e5330f8fdce91ada98deddb483e19633daf8316841fda2fed4da0e9535749ec28680ddd5347eb755b69d6146b7ba006a76d40ed2d7db84ded3c7411853df83505ae59b63f36851cbb4c5abe8fdc62a81a178af66d9a05961f82bcb9c6f692dcf4ddf3ac9ed727ef)
(br 192
(pk 8 26 0x2ab36a111915862aeb6becc64f92811dd5cace65194b7591f42fcb71f4b22ab8a63f68d2f5ee69efbc0d919ed65745bf57793fbf73a77bb8ca6492c649468c615bc1b11ea877f63a4d113c8e2b9232d3757784658cb7c3a1e4f4b8cb7d7ab878959c7d23502d5119e444cae7492c8381e07cd4741937fe2286634fd240a8956b48ac3a0d964b38fa69efcefc29ecec4813dfc928bd9120d8c12fe25474b7963b6f5d0d)
(pk 9 25 0x1ac7a0c8e24ba653d2a1a6aacb461b3190d71e2bb90376b0255918efdc1ba73467d16e1b04ad146eff89d7ecef3e2d21a3a28b5c34ca7bc7b9d02b3af739336c83877a4b741b6ace8cbbc4eb6d703448c7ee724c17faac69aac634d8f0d9ec8c7d5d5381cd577fb9cbf8f66b839c903b3f13d9336594fec796eee6d44657239137d8ddf9dddede3ba791ae36f89ba62276328e81328a1f96f0db46c796ed3d4336ee594d408fa2afc4caba07a1999ff486c466f2dd8f6b16a4f0d611de2d771dd278141aeb7323a856f7e2bedc76968d3a96c7f92fcc13b43b0d35b64f2238617c3488efe206bf8b5e70fc75340e154e5d5340fde155ee8e45416d539dde65f5d5b87aa2a16d4b875ae773f9ae6d4f88c7d2dcd62574b503ba8ee9fee16b7a1b5d7b6c73de434f821bdddd93c12ee825b81dceef6d9a4c5f3b8358574ec8675c716ef875de2d3ea6de587c9)))))))))
(br 37
(br 182
(br 159
(pk 9 28 0x9d12baec9318c86cee1fed4bb3fc77c28b28a8f24b08525e9243be161d6fae15e88384551e7a39f7c95d161bdb37f89da4d3e61b6d40b6ab5c6bea838e85726295b5f47d0579b5dbe8ede4adb56c0ed720428cb4b7c7d798f52877b983cec1b8cb682abf5b6109b5e243b4b92263f22414743148ee5877572fd0c8d709311f9c4c8ad70e92b4b94967e28ab8747a0b0c848a8fda2739367fb5c7ec20e1eef80e570a1e8d8af74b9f7d593992d2e51c30ce50aa3b69f1ef509460a05d735ed945bce9bbf7ca24e3475224078dc597796ac324c207c784e51b652035288e8fa86dbb5c00c7a5af98a968d5c5759ba432ca3521cb2c3ae612226f3ce3ade6e09cd74c0b0f8020fdb497c5165d593cc74571b051e8afde4e6e982816635bd2694a0160cca26654576197480f7e8d4c66f138286d247aee8e25da515b7783895b44e3d1871fa0937c28eb68b2c83c48977c9574c52a9459dd1d74b71537c8ad)
(br 153
(pk 7 26 0x4dca8a3fdfad70db8d0cf7ba3bc51a699e482b16f6744b5bb7fcc8ea31891e729ee1fa8d8c592dc39bfea253695a3b9d5d41db0cbee8bea1da8d063f6f9938d0de628c9b7d6d07aa273329683316ff796c6b18e5c9a2c57328eee166da5)
(pk 9 35 0xdf257445506e76d79a188d0f3dd8c361f0a5c994077717c4b75e6294336f79943e776c8f43bcd0f0d9cab9ded7254598cee1b26d50cf892b8f5b77735c1d2c77f74abfe6bc596aef1b5d704771b539b516ef0f18cee89457e684765d33cd287c778a81dd43e96b47b6436a261d0d752b0a5cc906d740e76637fd7d397533430f994658b08ec72c52b038edb2572f91309308f6322cc86445ac9a943125c3de255d3cc3c4c27161d6c88ed591c9d88a2dde071325433b855d6d82a397995d37329e4d61e970f98dbe3d1cbb39c7b34c3de77db055dc6573bbca30a933a9deb746e126574c3e3e2d61edf20b103c74cd452cef8b3abb32134ac8e91d9565769616a9096dc4ef9719c917d52b1511a0d414a18a8501d23f9c2a466ffb845ac82ab435bd72d92f2fcc1482b2dced39d5636497b96eb632d2519d86cdae4ca35be251ef8f33be741b102bc17b91fce5b91878efd4455d31da186db64bbc7)))
(br 92
(br 180
(pk 9 27 0x15c6b115d328f3d43fee54a854e277211a23cdb18cca720b6f988ee96be23191d5ed2f9d6c667ef5759d6ad44574b8614a29fcee4d4b8c4ae82057cecdb5be2ce23ba17f7316727c4e7eeb50e9154673eab22ebc71b5ca6a537ccd567718f9c8a9a3adca3f61110725bdc3ebaea5f396ff79ff2a55c3e03c7750e92f0c8ec4b983bd41464bf4850e590fa61323a48e491f4fe3e812f8a4248e3ada694acd87d325b2bb5c93be767f17d28383bd324910d239ee24574a5a61ab4b111ffa82401765da72eb300266124e728f32104d8dcf9e425d9f5ba9609be9cfab82976d816148e8ee83a41127866dd2e37fae2d09ab6bc15c97d4b6e605998caac3ad77ba3b5ec2457ba2df01daa960ac4d4574b6e6ba0adbfcfe26fd31a0865c0f426b84a7c6704979097dc22e68d7bf27ccd846fdaa90936087dc970a2c39901deedf3349da36fdfbf5ae8082b0b9466c22727c15217ba0fb30a5d75b4ae7282adf3e096f99d5bacdf20855b2bf7cf)
(br 145
(pk 7 21 0x1526434d62302cc68b312f81ab73c4f0d92a72db792d3cbee73ca2c67dc6ffdf2727cd2dbb8a3168567a055bda25f65b2d61754b5cd56149ea1ab8abc2259e793b27db6d1dcb5d36efe772a50cc40db6791fb7f9c9dced25b47c4a4e6f278295d0c1ee71f9dcde27d477f6af)
(pk 9 27 0x87748d1fad888996f69a48c8ed537fb9734b98e13ddec28d2af4d3130bf9288f125d7b41573dc745091d5d75a3ead53d919ec49752837340e0925d22eb16a9da5991d949b708ae07194147b6419334ec88df7e71ce6df73b3297c7eab9a4bbe5b447ae93e7f03b5c466337c718dce4a076d078a6d9ce45864a7866a97b95ede519e50db535164ca6cb52dfba84ab5ad91875393ee828b51ef19afb4f7fd3e55e868f246679750f22f09069bce5b6b83866e7ea51b69ac14c2ec5783b46b69becf62728d24fe3a6ce9773bf2036fbf1fb8db5ff15cf5bf24071d1dfd5e94b3789dae6d4ecde270ac077f249d86d44de967f578a192e75b3fb541e29121de4bbf509a55e32da1e8389c077f66c3d092bafcd2158afa9261335553a54616d166c4eb6da337462a90d8fa265707d689cde9568ece8eda4880fec62d2a115ebe0ad674edce2f8f9a5464fc78263e767f324f3183e65a576da50d)))
(br 227
(br 166
(br 116
(pk 7 24 0x1f33cb24d399ad1c3eeadac24f964f0d25f784cc94668932ef2359de3be392a42b53b127a6a59e54fec922314ab85a5292a92344667c67dbc52894d79bcbe2924933dc71bc6c1b1cc4a01068d6b249da39ea13d2df037bd5e6126efe6f7792e373cb7da7ccea966b1fa19c5fa28944c483faaffb487ed3deda1b0c86c9f86610aa3)
(br 237
(pk 8 22 0x4fe7c9cf26ff6beddce79bb82a964ab51139f48d7f30a5d5a33efe12474fb98f2e705139152e6bd3935acae959bfe188c338ee4d9b5746ce75d13252ba5849fdfadf4bbac4fdfe26e4973cee8de4cb55cc15de776d3cd5c24bacc26575d7581ef27e653dd44fbebad2edf016e53ab33c9b41f5aeb74baf3a10eb72a5d478eb4f7f2efb9d4453c1a3958e93cc531a97d4bb9c1e3f1b39e9cdb8482eb92e667587ffa0a2935eeb9c266f6c3583ceef6594773a596de445cb5ce522b68272e456b8d823b6f68e9a59539152ee96d3c1a8e63a53e1651ac06620d33165d48bce475f9f32c2fdd4ae6c1fb65b791e61e5f9139f147ec4c941b0c928ee307898cabd1)
(pk 9 23 0x8f45844d6cb9cb8b0e3e0a23510f39df8a78d1fd4658be0586da4b0ea77b829192fae1325ca326f85447f6cfe4b939e614a7e78637d44ff2dae44b675a23f2d932ba9cb6fe3ac1bf79f24be6198a76e0dba5cc529f39f09b74b5dd728bbcef57475b7ca5cdb341445e61ffac506c31f9dc86fe43a219ff9375a8efcef76d3ce39ec1a6f0ccb92b6bdc3fcb9aea292b4675106912eef90de614a253dd6f8c3a5f6e0174eae158264e29057387cbecb39f6653a4bc92d6d1cb5753c9477323c6e3787ccdc6276fa6bcd2c9e965c292d5dc5d4a8696ef3c84eaa9725dfd7d053f2bfca32d2e667f79aecdcdf4dcf3977fdb733d76bcda205252eccaf34db6cde15e573c3b58715e7f4c4bff2567966e19349b7c9ad72a3a81b0d867827ea5227f1ac84b3fcca32dde4b779f8cfed10d3ef69aef738736d6a6e73f54b12f98d7d38feeb10d79873ce5cb0e61ffb6eda47df37d2eb4f27796a4f763ae5c970da8c0f1e4d7f7cddb4efdb8528fce3f9291db12e8b9c465874858f6f89de6f73ffae46fd5b739d5b74a924c355723ae9477c59dc676187515f5b773f6c9773e525ce588cf7d72a55cd3e6bffd)))
(br 145
(pk 8 24 0x5ac29cd353cc5e62c8cbf89c27a71ff8cdb2d28164ff73dcbf5633e7e6fad994bef70852c7ae71307828fdc89a7ede2f9bdbe729e590698b183ee305d702bb93d731335a0c950c9f6c4e085fc62e4f231cd6b838da7a02cd65f3907db138fc636f1330cb6fb9fa89cd0edb5d560cdb2b959d1baa5eed93b865c98c7cbee31e4f4b619ea1e139a3955b5d3f7c76ba6b960a8342e9)
(br 159
(pk 8 27 0x1b495344e3d572e7044a63962baf8161b04bb8c85ce4e17b078cbb209d9fca6dff6dcb41638338415b42137b5c4f0c5a896889c140f122887b6bfe867f8e0996058ee2bce2389222513e4b6a0e6c605b36aed57b39f697c6498c30dc54dc927e0f2edf40bb6493bbda6e255a2526812d8a9173cab7b0a257f235d70723816590db4645192fb1e96f337ae9e63fbe1f5b435ce0c7ad7328fc8a2a5aa3f84f357a2c14ab548a88e3e15963b22198dc77e986669777c12363b931dd8c659e1d8f9ff7731a7b8c7a4a1297a3066189afe9)
(br 173
(pk 8 29 0xf709b686c982bebc1bbcd454f34d64dc79fdee13d7419e4b209b5b6a8118704c674e71724bf18cef6574bbec930c19a8b5c541d8f33e1b433deec719bd8af343c1217c1568abfe86330fd219798f84dd35d3e5db7974671c3e3b863b6f1be2c151162b248b5126005dfbf8ffb26324c32189fd8f647be2318aaacdf06137c4fe57c6e3952e664bb7847a4bbf2677efeeb055ae0f3c1550bdcde640515d2e73687f5)
(br 180
(pk 8 23 0x1ee32ce69c8887dd35b0f36fdeac855c83a43e5a410f83961ce77fe0fedc9bc66ddffea39d3ff7355ee44a2bbbe4d0fa588850a3f32c47ccba97eceaf76e391d6cc6ea4e7ee2c920572f603919adbe5b75f736e4db64f236f1d8b58a02c7139e62cae97196ff25132922f09d495ec0e228b16d7e4d228bf73d94975ffe714785d319da239398c63e752b6c9465482ea2bd2bdd1fd8eada6e4559ca0b7d1364bcb3311e8f3e3fdcc83ec267b66b52ea4eff22c14eccedb5e5d28dcd6f7c8a2df500f1fbf4a84ee4a28a13b5ed56faa48fee6bbfb491d2a8b5d2bc92d82999fc6fd56e36fedc7f75f73732cf)
(pk 8 27 0xae09a2ea8ed7926b6f9fc5d3f47753543fdcc4dfd237a78cb4eca5cbea9568fd84ded2fa5c6357a04646fd91f98872f7118f2423c9863f7192fc6747b8fc523bdea8deebbe496d9a63ce5289552b23b37d2ccceb758444158bdc4f48466f31718451fb373f741472cba19c8e65888f73f26caa310e391fcc45beb629616d23c93b22a6bdc236488f396f87c8eb2224dd27c4ec3e72c4f7da473bea4ad27087974caa70d98dbfce5be86c21f193b6b136cf395631e72507))))))
(br 212
(br 96
(pk 8 28 0x2ceab0b66c9352b768cfe1b419dc13928b39a11256f1c626a869dc6536e937646badc8c5b92435de23cee9a6366d530d40dda901f981bf1359de4686da3119db6a629bbe266821226315a7c446d7a454ade9c472caddbc5f3ffb11d24ca134b0d35d65a5fcd97b6682291d02752fe62cdb6a5f23436e9943a4bf0ebe5a34114be231ef459bfa87e7b473d053948e51f6c92de4b939c65de7a224885ec6585875681b94e620d714478fe48771e16b8c4648904847e3cde460378a3f7eacebe2d5094b616a72d08c8f77bded4471f1ebe2d189f5ba47ca848f0db4875f1491137a5da3eaae0cbfa48f54e663fcb35aa4c635b78de465173a5b91de3cbac7fb34c58625ff696d3d45931f0ce2b91647db28b46e975d1906ed152bbb66a5)
(br 120
(pk 8 22 0x3c4b8eaedba1874fe509be1f2124ea8250f491cdbc9ba0167d0a501fceb534849d929adaa0eab99242570083bb4594d7b4b6b8ee624697e0adae8b126fa7269b2ee921d471dea4ca47125f9bc7eb4b7ea235e93cb54f4674a33aa52b29b5d0ea424f8f506ab2db7a9cee96da92d7ef29c12ab1ea6b6e32a76a83b1d5cb4fef6d737cdc25abb6b656cec6494c79dae3d09396923)
(br 204
(pk 7 25 0x1d5b53d83834d61f483eed529edc82495aec206a8b2795ddccd348a01aabffcfff38bc4b535c909d564ae98cb4605bfe1f474183db26b2d7b3fba9cc120d391ceeaedf1399b5c4e48c928488a6bd8165926fa4bf66d4e7f39764d2316d29b5d2058348aceb370fbaa052312bf8efecb2310f8e83d9e4fb6596f9fe49ae7f2d49cf659a7ef)
(br 228
(pk 7 17 0x46af52fed5195b9a5d36085a569aa7d08d159060e5f15c0f85952ee5d1d3260f4198b9d2ba9558a7a88faaeac2d1a11e8ca915f4b58e9cf08dbc3e9598daad191a6b6945859832a754d63f3780e464f271cedef16b9e6a516e3b671f4a6d3ceeda6a994a97cae070d)
(br 240
(pk 8 26 0x2b86c47b9d6c8ef8f4a8fe462bac98f6b1deae1ecdd4be4771f5d5de656d51fe3a468ae1a2b8343ba40e34cb064351c447cae830f2b7f64bda21abf95f1e1f5983e86893641a0e4f4754848cad01bb527c742b8fa0d9e835d318cb7ea8462dcefebecd618a86adabe47d1de478eb4898ae1a076cf7e6d38c25de2d9dbf3c4d0c778838b7ef0d0f5ac8b5a1de2232d10aad01d873316764ab2cb78ec3df21f5fc263a86a77fd423dbf82ef03b0d381f5bdd0b6a3ce1a6df6999e4e796229a234f0dbcf0498b3b0e2caf92e54293d03ff42f86f79bd3771b9f570aea22b9e94db69ff4060e9a4046c34cc44b5166b0973d576f0f49f55bb87a2433071d1bfab642323bb0f3fc7fc9)
(pk 9 30 0x3df53a98d27c0b6d474de8346edf092dcec456bad2fe0f87f2323cca951e94f376a8b76f3df78feee264ac3aef7fccac28674f319dca6d2a1a119ced3ae3ea496d60eb677788b4835061272767f0f2a4571d692346475c7a9ee94ebf278bf9756e2a56eda1d23036370c61a7a1ea62bad28ae2dc4d748bdb24dabb4e496b0e92cd6df24cd31110e878b73fbafb15292b77c874ace6b13fdb52302aa4ffde13e8e3f43577b69664b461a30ba9cd94e64a966f49ce5b98f1cb3db6494e1464a71d14e670b39d98dbdeb446ed4ba4f968ca797e2955b9e4219d22eadda7aa5efc46a74d11476fa889fe1befcb465e77ebe5a3691adce0d0f86da70b02cefd4e3a73c181b8f28b37b66dae13fbf02fbfa9de8d6a9b387501b36768ddbe8335b5dd66e7f07))))))
(br 62
(br 113
(pk 8 28 0xe8f5e73e9eb675baebb991adfe30e5fb7d6a3a629d93ef30ffbe5f55ceed76ff4049f73e9ccbec71872d49cefcbf473b79c6a13129612dd2fb6cb69f2fd2c61c7a668d4a4297918899b4d35398b706cb0a5e7be35ebf2e661cdbbcfe866ae30e792d5ee8e96b6127e2e6cca3cd363f11187395be7698a4b8e036e65279ab36e1afe7ed91a271872736625791f9730d1ebd2e19be8a115759afa4fb9f39f2b9143a8e224f98b94dbef846d9cfc314a8c072dda5ee2f118fe80d8756394c6f216d5a39871e49829866451cb23a2a684cf61163c99d9d4dfd587af865b9463ca3f3e6de73570c7d83c5a7f0d4d4701ac649a48cb5349e7efdcf75b9bfc15a2dde7)
(br 119
(pk 8 23 0x4c4326ea629cdfa69b45bacb51f892b20d45f782accb7e777bbbd68f2fc4dfa72b9ff6a71cfbb9bddef73c5abc9be2a52760af70791a28dbc29079650d6e0adcf8b23d7fb3f4e75af99e6e7e9c0df7f8d7bc9cf959cecbee28cbd9e498da67e1f8cbf53fbdc81a435f679e47ef30fa381c1e40f78db89fe7c7dd51c252fce0ff7f8527b3d22a52475e90353e7f7b9d8fbd8b98fa516c59a7aa79cef22e6b5bc73f73056dfe7928d99cf89f4ce9a6e5ce74bedcefefa27c8cf30c28fdb96a5afdefba73e5bbcdfa0aefd7)
(pk 8 29 0x7f3b5ceb0911573e70ebaa37a72d46a2dfd58a48a1b1477415b6ecce7e7cfefd19cb880f3a5cfed792e2499d538516425d6114bbe92ccf5ce755ba89dfa5a0ae303b4afa699d399d6739172c71ed99e97415ecfe276b8687bde5d1e65c98dfe335ab9f272fc52fd2d3f848c38257d3d4e673e79d719a29b73f8a4b70f6374050e5c86964a1431aeb36bbacfd2d29c9c8a0ae525c4f9ca14340a3c939dfbe791db71874bef8cc12d3bdc8a05add26e95c9f7790defe62fc488aa3cf328f5c8677eb86cae5f9363318cdbdde72fdca3cf5c34ba6dd9bacfd5d2fd68e4eb1c853d115b7dfda3cd46724b869d64b84597035fd8dc56d28c7f2bcd2ad986bc9ccbcc577926392735f97d1b98828c3969e479a7436def3f)))
(br 257
(br 17
(br 145
(pk 7 16 0x4dcbb9a0230ef3191e5cadad70518f9cdae4d7df1c8c8b2f29e73c05376f937d737db5ddf034f480db1fa09cea677a8453dda6df67907e8ae75f6596c8a9f2db7e6e1ea195eadae0eaad6c2e1)
(br 159
(pk 8 20 0x2ea54bada591f8d31a2db5558a25f0d96fe5c0b6cbb2b23b1f3a3eb6c90aea3863f95d2c745b98dff0eeb92edf3f82ad92838ec5bc1a6b465f2dcf46e865b4a3bab1923ce61f9676f8c72f48dbed167fc1ef6075f6f9ee7a18ce12fac7b1e3e7aee1149145da198a6ff51073082990d87fbe7726f1c8df698f3ad1c30efe07971735a12768e2741009373084cbdb09f0acbecdd736f9bcda4cfe5b9751f7e39ffeb62dcc98d2edf35e6a79ff763b96f64a4b9479c4c7adf5b7be3426769e0e41aa5ff474b98dbe9e96823ab228c75f47ed725fcc0ad246c1bd2dfe26629591)
(br 166
(pk 8 22 0x128fa68c98f0d3234fa95b5d423f66335f269319d16d368b3cb2e76f9d3d96e116b906c97e74294e96b6df1f8e5d605c3dfb9c32728e4a6f59f91f36cb51e87a363f6151094b6ba6e62f2d223238c7d9ac12b2134530bda5696b8a6c0b189f4f696698f29b25833691f9c7ffe693ac74f1327fb19b64b6ae4a259eea15ba07f9f69d3314d6fb78fe66df3aca337adb682bd71ca8995cedf5ccf71cf23f6d97c692e6bdb2665f7fc1e1f329d8799ec40fd2a229b7737fb0b683cee642377e0f8e2d5b5d6313f3587e266b2d4eb1399a5b7c317e297996a75b1e1af0bd72fa7a3f20e892b624fd2516d728e499f25949131eaf91)
(br 173
(pk 7 20 0x56393adeff13cb82bfe4bc373f3cf76b2f93f64b7ec63e71efabdc24bee76d7915039940d4361f2bcdac936edb1d426b6c8fcbf1643d27547319939dc67bdd9a495939c1534f2691266ea4df6861d5587924c6093df5e69173cebd317d7e75f64dff9ae0e458e9176c59458f9479c45d11fb5e1947493)
(br 180
(pk 8 26 0x113a735ec671c9f4b88d7bb65d31c90ff7f96e9c975bda8450ffd726cac38789a5b4dbee434edc4edfe07396e64fb9f17c994414ca973d56be84fc79736fbe5bf72319975825a48cb65b66df73ed7009e544651dcfcf4ac4d9ca47dbaac8d056f998b6b5f6519a5da70c94f6de467bfc7247b69b2e5b319f8cd2d344d3f492e26b666a2796f8ff5daf1ae8aea6bf3e4f9e74e00906ded22c634ff69232a73b27b16d4b9ed170863ed2c227e22cfe68bf44e46422947fb9d96fd939f98477496730c9cf8cd7af6573a6b07f2ea63897ece708c584aeb7e66b47833a8ea2477284fceb8d6c397a81dee5f11fb3b5f4c3be659f37)
(pk 8 26 0x76c61f9309993cadf97c8a6932bfe23117ba49b24cd53291e48c6653f6f518c70863f73dd7fd88ef6c22692436f1be454689c888c3aa37231cac631963d52229af327d24d66211ebb4620e6d2ca69bc46ba94186734b4773e928d2291efa5b6f114d37c9d4630a38c9bd34c3b446b1519af4ad56dbb9f6679008da3e2cb14307b465f1146c632cd108f7bdb6f9887db52fbdcfef368fd83dd4364462af18dda681c627622d198d2b0fba6863159922bf49d4b2d29423325bd9289317d1c8e1eca6111639061e790eb48277f8c7b44c46e79cbecf))))))
(br 116
(pk 8 23 0x2735cc5873b96709e4f745b5e0355ffa3ac7557962aaa8ff3cadc0d2ac95d6d259f881b93b475b696e3f9716ec20d37a389b6d8dc8e5bb087cd626c7e26777b1191e1eeebf8b5494af69038fa8d16fe60b26fd2c82d784deab054def26834ec77de0a4bdb2dc8ff1b511d6aeaabcdca77b7cf25f19394f3595d1d2e469caf7614505f6dcbae6366b3c837565593606fc4124a8d4b7994669ca4577a7d4e1306889dc47f9fcb81bbe667928aacccf2972922a9de600b290cc2b5229555f9ca11b44c3a5c925796e7f758ef482980ab9b0f3154f3746a6bd7d758ee1b9acd3391ada3c4d86d1cbef3e40515be9a04b0dccfc9744fe135b0efe9734f81a26db2e1374e134b915caa3)
(br 171
(pk 8 24 0x7b5d8ecda4e4152ef320ed25644baf24df7cf35b8c7ed0e88b4ae7ce7fdb5ca738d975e63bd21b0d15c0eda5d97693acf29f1cbde12dbf0e88c2adf3ca59bce507bbcb706a1b4993d96a277fce4caef6f8350d68f9e2381a36d2baec61c873c4f976dd479e451fcfafa4ba9fe7e73a78a77ce534f9db36ba6ea665ba7b9dff02fb4b18c7cbe991da082f79de597384e73291cb295bb7b6104ad495b675ba2c7fd96794265151a67a0b09921b09ca9a65139bc362ce395d964c64ac8a2c3a154f0d054c78683d1)
(br 105
(pk 7 25 0x11623c5916c695b64648e8a476b433aa39dfb28e922da708d79d6c2f6d24feb8aa5cda4b8fce4b6f8cb3da4b28dd2e237219b9d95b56c3dc83d1ab1ee99d965ce9a8082accb7a49a36a26df5d1ba5db24f4a264f86c23373986e6764fb69bed6e192ac3cb73d347e637bef2e6257cf440fc2da2651df28b0f139d2ff2371d773b4793db65c0fb65cd2b3f0d)
(br 94
(pk 7 17 0x1c7844f1b915cf9f8eb006e63f8e81b9d6bf0489c9b1469f3c8a5b773968bf1f8489d1d6a1461aae134068083dbef70396a6fc718717f852cb996a63c9939f39a7082bee3223ba28c239b96e959dd1dbc6fdd79a23796e37bb8243477e74730fb79895bfde793acf1ca1236511fbb6bdb)
(br 61
(pk 8 24 0x1ee0f11e12576ce230ea2c8e45cf2cb67920789b2944caf6670113e6fbe3add5fc8b4a1ff788b155591677be8b2a325c71a62dd53de41e5bf612dbeff88b55cc9f6ca33cf3e11b4494f76d6779c3f3c999cb1b89eee0f2dcca51cb8b55d77eaa946b4786d574e394259eb5691318e844d8de7e1fcd0fe372ae5c9a9f4472ba47fdb4bfb93deed2f6ef394b82cb3bcbfbe2d5454e27133b4b4e646ef273ecd346f97739905486eb6dedce971f0b23a182a779e9a4af72dd1aaacbbbe4bcb37ce5270527892df7eb886ecd65b9dccd8a8897ce42c5328b367439e3351d712f3973df0fc5726df971bcd54f978e24c70f27865bc5bc93674a2cb191adf73bbed9ae9e45db3913a3a5fbfaf)
(pk 9 25 0x1eeea266b43116386fcdc25f257b67acf05754c03573b30bd96898388c4b9e5a86da2d8ea26dd76c81e48ee4df61e3b6179e917d3d352939a79689d35efbc0f09b35909d4425ae5183b6fca192195a22f4d34347530c59d6fb6d349e4d52e34b37c9c959f96f5cb6758b0715ceb6d59c2928cbe737d2dcec2570f928cadc4f8b30eb98d9b3b473784733a3f111389b9ca32e193c4d85ca7bb00cdeda9c6e54713a58b728f5dd4df07971ae16373ab6adf2286d9b7b89de61675a2dbbb5176daedb9fca3799ad1d0c9f4472b0992e69eecbef78b2493d79af9f1d986482a3b18d68e9e8a3f4d3a95d1e592c9c755fef8eeab096b9adb2eb2ff11ac7f9716ef9efe63fe3c3f5725c292e0e31c337cae8664864e6b4fe221b4d4f92e75a1939e612b509dbe298e613086f390d2c7e6b37a686dbe729d93e8e4d84edf7569405cf74e724cd132ecb37b7dae868ba26f89b0914e53b2e77490cb8033c6dc357d1f98cbecf24b58dfbe34db9fef161cd7d40fe70b76f13e1ad71f8d97d4e62b6febc37)))))))
(br 180
(br 82
(pk 8 21 0x1d27c96bc4f6bcd7ee3f86942ae6be1143f5e5711874e57b9afb53bd21135f4adcd7da195083a1af72dc44f39b0372f9cfb0fd6e39d41fdba8d33b9acbe8606c93d8f945ee39019d5ca51ebbfe11a4bf8dffa4669fe146a3d25ed1dc8cdcbef8fe3ebbf886ba35d3faf41aceb360d11ba4af11a046bd5dbe7f6b16e8c6764b9fa88a3ba5de304db2b9674f29e4fe77afe8ae35515af88cf6d3d5026b71995e65b9d7fe7ba34638b3a996192c6b9a0d4f5a8b7766d757bc90ef3c24b7335d4da79507756f745e6a75b0f9fcea24295b4d28d06cc1f13efae89f66d6e75472ddb64b1)
(pk 9 22 0x69b31b48e5260755cb96c2bbd045586e104bad744e093de13956d3dbfceaed4e926d7cc73bce755b744e2dd6c451d3dbfc4ef372004b7cef2b56f8e755ad4ab3f03708a3274f27313df4e73fba8744fedbe55bcd113f0b49567ee73cb3262aaca33af5e733fb5c7e6b55a9c7af28cb1ce139e68eb9e77146b6ab4f6bc9a291470d6c99ce2d65947833a3f268f5e80b5c1556e54f80c9cc65a52c4534347f6601b6fe5ce771996ef3e74669ea3c0d2932b8e5c292d5e79f19b771df483492a17bcf3dc1c5f3bdb1ef3d0cd6b63f69c23cf499bda81b25020ffb9acecbaef2b2e9bebed18e16b449f8504d6973dfb92e3b7dc94281233a857cc23a072304b9e9c47be901b6276ff3318a8cf2971fa9c88b537e733313ad8fd4e2d13aea5cfe8e90b8d0dce4fb7ceb53a8c3adb5afe9fac2f255d544a35fba79dc4e52c773198d66544b708b918ccc7fb45ba4af8ccb74ba9e398424ccefa755a888cf0d6a2b501b2f84a44f92ebf0951187394cd5679d745))
(br 192
(pk 8 27 0xf54250c0ad59493f88cf2b720f53aa34469f4e7077216f3d420703e3e917dca17f49f8235bed3bf1cb4b29e5ce654e18d5193ceb53ba8fc3e6b6d7b29b5be12879d1c92d1db54e92b795904a1f6c2d24243a26693ebbf074a40eeaab1b0fa813783d241beae75ec95b6e8ec72a32ced492868b2ef57b0e847a53d8c3d3ad13ce9d6cfe6b093196e3f193641d3467a5dc575b133952b31a4989dbd9ddb43d61415b13cf129f9cf34753f6f348ed656fde5120a8ad915a5c64c6958f0da38eeede67f4b3d8909bcc46b18c7b5515b73a22597fc251f49c64aab49ba3186dbcc79a53eb70d)
(br 174
(pk 7 26 0x6775cfa34a97d24b246be4519f486b8f206ce8f5422f8397462be24b0fb7506a3e6690a79ed0d16aa763cfe07755df6328c61a07291d7d965c9e4519e5d42cf4ee749559235aaa127d9d5b872b72313d7dff6bba6d27603c1aeb654eea7b7223da985c65f9daeae6617f1f97cae3c8297ca3db7395af6cda4e5d5bdfef)
(pk 9 26 0xeb4277834466b13c0a9cb70d9025bbaa34f619035715fb8fa8276e74707e0cfe7bf4c0977fbb58f777072b936047787a5b7cec448d73a7a3e93a9d4edb534b28d626c9dfec779ee73111471d66eacc6228e5a3e956be2743568d4ff6fbd9dba6f90f87d2f83b6a1a4b2875c8fe2c79741e0d97d2b419b32c64f59d89656eab1666e31633dd2cc7bc11958c664bed189c80e3c341f17c37e218e93dfdf981a240d1d3bc7d47037486f6a193b0eb462363c3ed76cbdd017b7c4d263de0e038cbdcfe76d1b651baa2dd6744d56ba758c8fc193f46e83314d6fa7f78b78e11b977eea773aa3457f306b78ee0ec321db004443f3bab92eeceb41738456e620da354e7531ba3ba7bddb56c8ac8d53b0f7e404279fde1af379e3bcfd3d0d8c6322e5cb2ef7727db37f96d6ab70f9effdd168d6f278c631cd4097ddfe21db2989dc4634c8a82f8b9cb779c72e9d8bee476ee47b6f891a5b223f39f6bbd843c863f378fa7663ffe5122d72ad8cc306038e83fde31a1d7f3d6731b1eb51f38fba5b86c9))))))))))
(br 182
(br 159
(pk 8 29 0x23d742aa97c50dde275716db1f5f163714570f17455d1b36c7aa4e51f0661a42944b252dae190a3d2d8d9375b8b7fe71c5b572d1eed34ef814c27a921b0aec7b5be1cd7d0f83dae8f5634775fa296d137c5cfae65aa42156b82aac7aee1907dddfa3f09ed07a386dae2402ad6bb4e15484ada55b731a56df7c90fbc2a6d8b04bb8246c5bb4c7186189a5bb8d4957798af51c3e3bc2c6ac79c5761b1def98f3d130707fe6273cc3c97b676b9a58ee381ce34992bdeb23cc7d2da47a63458fd2a2bf781754ef073bb7c4e3a5b2d8a91)
(pk 9 28 0x475b88f7987df14ab6516d70394724f8a495c47a3ac8f38ef71552ab3af8aeb5c7e51cd194c9f1d2234d94b653dc9aeea864b3de6338c5946a5a0c4796e3219bac26319bcf68b2e46bc77ce05a0c47f1125c9126f7b116b49ff9a95433bd952d280ce09c0b1f35b2e29af060aa2c2635b19771ddbf2d5452d7a72906edaa455b1d9f8e78de679c311c71cb1aeb08b0fde7b930488ed4a96c4db5dc83054acc6e3779f19241c711af463da7fe566892d52ba02beb7c46771c456ce423447e456d1377a1b0839aa6526caa51516472b7132edb3dcc8da7066228e2cf708a8f548b771f3ee618bef4d16fc609cba0c51964ca0276629a225d96ae08adcaf1c5bc318c150c3eaff408169574d9b68d7a23c4c44b4c65067fe2cc5674b7ea77a56f))
(br 92
(br 159
(pk 8 23 0xb66d75bad6c9f8f4a63f545a3a2d276f83fefdfcab108fa4f053b839056c5a24bf04badbe3bbfdbf18f5731eb4243700ec7b8e79dc165b0e8d80a0faeba07ed9dcfe2bd5a59df8968ce7bd3ffbe6fad47fa4d2e3251560ecd8517886cae46a244e5fae9919f692dab8ec6ded7a966f02eb84ae89e38ec7e71f7aeadb6a38252ab6ae413f8fc1c075d7720a595649d7739685139be181d4bed8ccd8995c36449e6f076592b8c145235eb4c2241d15f9b07133d)
(br 145
(pk 6 19 0x3dd5d2dee15253fcf6dd340f82193f6f9e472a5d0c9cd90507b5c7a76eee70ee7a4c1f3795d7373ee73c9247a5ab9f3f07db0f5d43d57da09a5bffb)
(br 173
(pk 7 19 0x28d5caf7b8ab573b435498ca1d1aea565df747927ba687925379cc2263376dab69ad1fb24bd838abf67bda8e8653cedbff483beac61d696c899e5b40b3cea6d38d56c808934bab5d472a81494d26e8c15be43a8d53c07ab094bb6ed3df975856dedfc8b1f03b56b666a251b9f5715)
(pk 9 29 0x34cd3b4f195bd6d1d1a84e4622da45e134931295c3672b6d5f67b1bf57dcf71d1ef1ed19461932abd6ddfb7cd1bd87b54d3b281132503e68ae46310708f251d08df7efce1433dee724ac7a8c0a7a1f147340e4d46b6a391cbaa362196691d1a1e2b9192677345aac149f4bb9f1f9dfd146751aad90619fcea65844c5a0a9751095b6f9247313613ffdb9f9e3289e6882979e764ae3adbfe5b1f16a3bafb25a3ab390635368527c35190544cd6c3ef6415b77e00c702d5c867f2399546456fbfe951465ad95b3947cb523fb8ae0e752628e68c6acfa472f66545aeb6a395d34b393c971c648c51eab27d6dede451a190d8ce43e808fdec8897275d2b87c249704278e3965613fb2e9f9df8a556f23942865ee5da2cc2647876daf2eb689ca01f551136519c849284ef7356d844cf70c8fa48eba07925d75dfe715))))
(br 227
(br 166
(pk 9 24 0xee3d3bcde669a5a26320d7631da2d77ae6772fabf9e0789ffc76f6da6f1f91099dc529e30e2fd6a06aef6d6f82b5de7b71c88de8af0db6b5d2edf3fb4835840d326dd949251dbbd6472de7b5ef9a789db1e48ad74b87f6dbfc1e5fa8b9dbe2bdec2a966bcde4b19a2ea0594824156c3422796fb9d6da4ca321f1f96837cc37a29e97a5af1c700263dfc83d50fb64974f75988fc8d7bc634c805ea9897e77196c91e02de52a2bcc3d7bf13ea2b507aa2c25fcf4a6927bf9698c91867ea4c6c92787abd724fd735f48428e1f64f9c3086491a2aa05a4eb3b91599f0d9db361e8ef84a5def66346353e1502c4602f0b1468349a957125293d88fc1eda2532259a7716598efee6ae9471e497d83e1a4b92a92cd68839fd49241c74d5b0fbd834544dd2e27bd71a67421752d2f4b9b35a937792f708b515be6196be8ffbf0425afd1653e2336d4abdd)
(br 145
(pk 7 20 0x4de19973a6865362c0e059345465266cbb98dbe755b71828f6796f68873de67f7389c3e3f623f896daac4e5f4fdb52c340f4ff73dc1f75b6e32b98a19da0de64bec7f310392e7af75916e7a2dff5f534b6144ef32dab9641adf6f)
(br 159
(pk 7 19 0x39cc225cf84c9c1e613d0504a49f8279f2c12638e0284c9da738944aae0593e18ce11e86cb28ebab5be7b1f9641f6cda9e327766c82ae8ebd2cb7c633d0701dbeb644ee14ae761f474193fcc45ba5906c99fc633d18f7c05876cb6f30f0ff75ff02cecfcd18ec7c1e3d2cea96d1c8e9)
(br 173
(pk 7 29 0xd5ae30edb87c1516ba7f31fd4649fee63038ce393e0c672e4f51792ea795c27694424ae9aaf22cf4cdaa48d5d81a95effaee101db4fc3d8645a6878af68d06950fbfe8b43d24f6113d936a6a0dc54a87dae3263473b5d7bac8c6ba1f3b0533192bc7ede3a939c576d91f90c28276a6fb)
(br 180
(pk 8 20 0x1c83b82da6658e3257511fb0898b669d48f752c4c9c4a8fec259489e3b0b54b6aeb0899fe489d6730df5bfdfa12d75596ae7d2e7b0e619d3b13cf106f5be9a4bd247e3192bb0898e3137844d1e78afb411bd13b0b6b6f2e7b1f89bb627a6c674652fda5858ca2c2b4cdedc80d35278c4775463b1362327de6ba5488d5dae5ddf15e481cfe2d756f88f7d650916a14a2ae34dafca226d7770188eda6df054f459c994d7bae7d7d7b2b9870aa22c74d056dc4f2e5edb3dd740e0676d9c8c9fcdd6fd99b7faf5743e3f111192a89374905eeb6e41f764f7b5727f191664794b25a2e4b546496af7cb7c97749e4526c9646099ae38ed7875ffdf29a5fb6e26da4b516a2727f6fadb0899e6457de7)
(pk 8 22 0x1d6495dee110f334ab5464c463a467b2379f90c3e7987db3cf1ed96d68cf957952edc5f62bb79edb4992d880d4c6634150db4c5f123c5c93d83cdfaa47357ddf16b83e0476ba8e333432728b4a07b54aeb2390d98de666df4d1168cace4b4af713d219cd24aa44e5726394fc439f732e6e42644119f2e49192bc724fb8452cae1e4a87d3d1c46db2a8d2b62ba4564d8b2b3a789a5640fdf08f2ca6b7e488ec594936dee07a69111b84293207aeed2dec92899b6fbce3107))))))
(br 212
(br 96
(pk 9 26 0x13e832d9f423e9b236770b1574c8eecc732d343eb7894570d11ed5c789eef0a5dc31c7dd5733098d9c8594afe2dda3f9f6483e1f87447c937a1ac7034259e3a8e2937a6829e93d6a0ea5dc7ae0b49b69fe4bfe5fa6e86a2457092fc4bc56a8fdbeef77e27e6e435d1e9dc65fc52d671643e8346529d6df22b13e65632b39ec8f0cf7821770fa3ad7090dc71442ae23d371eb8cb55d6b81a9f923e9cb0b39ea493de8b16fb0e91bb516a4f8e1ebf91067bc8c80c92b2c2daea146a4f490dd4be519c1eafdfc479b2a92239194a2564f7e367543e9539616930d59b0350dae5f87ce638bf77e27333b8ca39251d648d50b7ee91c947a456c2dae1b63c64a3c5fbfa848ce32d1488a3577e767593158f44ad3ec6aa5ec93de456c2c7e23575b81f4a318fe3faa0f8d84ab55c0ad59b8fff107c94fa2513d193c7447a422d19bd2a833912a345733772e98d52efc44c64b692638ee9e93f11b27fd2cf7bef284c7a5234de8e22295bf5)
(br 120
(pk 7 21 0x695cc9de3ed2b6efe0ac783aae5b23cf6e44b45af42252bc90ca3432b45ab52493ed31c3f47251206b1e72d9165f17eb5d3ce64bbf691c44f20ad52d0c61d0dd27a14a3b7dde3d394c51f5b76b9fc7f1d2d5219b83d7f23)
(pk 9 24 0x6d57e616ae4a0f88da6a4d23a7791afb2dda51c47a8479552c8e529d44c968c57cd8ca4a3a231255dd56e1d6a4971efe47d22533df99b739ca0da501874b4ace7f4f102d372341dd507005f563ea405e920dfcb2069954b6adca91091a6cba6cd9ab09d531ed32a63dc9abf2751d3d9bc8c6aa56a76a0471db3b6b1ef9193fae98f543aea7d046aeea325a8faf90ef7e2032351d77ef90d6c9699b36ea0e2e98f1be3dcc45b743571be56efd03a18f4f95a8e52dbaac2116727cc6ae964460f89838efde47fcddc6ae0355c7439fbf5909a90dff3d4efc0efe4071724d3097bdd44a594703b6464cb423e8ae463bca84625a11932a39158fab73a88c3cd22368ce40e364a9bdae12da95d168e830f88c7d0384697541f08d4b461b67427abc9112d459fda5d4e9ec83c94d9f64919e72b381b066aa0ceee78e36f572255dc3ee941969fdb20f7b253976189fe7a49c83cee831ffd96535a4daa5ef3d874947a92728e47f1)))
(br 62
(br 145
(pk 7 23 0x97db88d1a92edef77b2d4071bffd5ccda6792cdb4d5f5c61fcb2e64927de6b53979c3d06e72bcd14b697df10dcf8f5016b96affae6fdb73cea7f2707f6c2c3994f3b9cb5f6e454d0a69259f9ceeeeada9e2757)
(br 103
(pk 8 26 0xf331f1dbe6d66470702a56909187720d11a483cb703bab48896a9ada8e759276e1279ab9a6ac2b894b948fe97271d6ba976ff32a2da4c62ec06ab03c72e93484fecef48e295d773cc25fa86ec5d623211cd493ba353acbf26b9444b52dc0e8e4f863f3fd3dfb9b7134db98ca69b29239872e6e7de4b988a1be26dca4bab527c0ef713197744290b783f6a207437fccae9852ee4051a93ebd492ddda631bb05307c508ad33decb7c64da94637b0d207481e866bc46f6efdd5fb7407f3ef273e8d4bddfe764fcbdb)
(br 96
(pk 7 23 0x36e4ce4eb40411d1e7ca3e6958498d1ba352eed4737cf426ae43771f82837dd6bd1c7a77406d6298a35661f84db27c5b1a67a20098a7949144c16786daf727cb29ef35b7e8a51774bb3480cb06944e3bb7d08afaae799fde88a808a533a5b721cceb3dc3ceceebe97e133d19eff39fd71396d3e35eda028d49f5e9157d9e148597)
(pk 9 22 0x1d629038c969cb446bc49993edbfe111f09fdc227e148237b3c8aab79a5802d725891afb65d6669238e515b3322bfe76d90f83ee49847ba4e3f1371bfe07199a5f4b73c26cf6901559991547d8eb5b1175d2eefcb601555fce7c97b65bb9a3705554cc296bedc7e6dd6ada6dfda350b64ae65a8fdec2b56efc51769a1e2d96a8f018cdbdae12270577e2d688fc83f63bfa23fb9bf4f7692b9643cfe5f47f1bbadded9e47a30e57432c84f1ba5c8de6283c94df52e8627054ce83fd3e4beb8fcb52fd5516ef47e72afad751db84c0594bdda45abbc5edd480c54f7df1657e2ca8dd20351ed7758d780166a23f6fa2ebbf5e69e5727cb28d44d82afa1127cb200de89c8e30eea0a725a3ddf4b945aedbdb1af7721ed1fc0446aeb49484b47fdfadc2295dbfddf852d44e2d4fded732fada6008fe5709115bf03b490cfc7b7a265d3ad3de62630e5a82bdbf4da600db0d))))
(br 257
(br 17
(br 140
(pk 8 30 0x12c372847d908b342fea2f6b99ca78fa43c796ada2ce391fc9e4219fd14a5205e4594b4377e359de66e50937253e919423f00634725f2ef79bfeae06c8cc64925577de2059d62bbc9653e491e53e95b6adb54cc976a16f250c017e8019275c4611ed492976eab1bc50add646f4fb46fd559fd68b6af1624b7973133b8f96e4577bdb6a392658ee056b3166f8cffc96f62a0acdf71fc770d35be6bf781bfa28d295c33c607b328cb36e9bad4671c8f5655a39859ad16fbe91caff83c5502d2b394960189cb52da2dbccd44d24dbd86c9eee1f99b7f1e2d2a7db7fdcf7ce0a9bdee391c6bc3c150addefd6f91c9cb5e47977e9edf5bf5)
(br 126
(pk 8 22 0x11874c8b74f9ec1ca1921a9276f34b378489df78965eccb3cf6650696e0b1379e7bb6122733235ce23d4a13f0fc1f0aa870ed47b318691a6132ea229a196f1be7994b7c79ec4e5183c4d9e4ede60ab6be9147f1c319f89d3d05b773ad89bb93cb2d5459940b3cbd9423a27d7a4c2612a3752da34bde71190d56e365cc0b77e32235098c776641b677ef2414079c3f397cce70f099ee08386d332eb8688efc266655b034fc9f7aa21915035dcef0f0b38aa775e9360ebfe3b892d2bd3dcebe9dfbc88b94152be3e9)
(br 70
(pk 8 27 0x12f2f2c65fa6cd789a7836079ea2bfe1ead3b96a71ebb6ebe92c4e897d2922cc651456606b8d4d12da4b318f9c57e606910c9dddeea22dbce19079dc33a4e53dde77bda783fa9de9e82457fdce0ff77618e8854ab23396a9d4f41a1d25f99d449e6de0abe3ef1c822de88fcee0f6c8cf689ff327a53ae8c9e66a277471fe90651f9dc80dd24a6966e7c30c0f3922dd638c8b384ffed03e0ae619264bcf39c59ddc9e34ded63169f9ce3f1483cb76bf78de5a632d20d09b0f7e1f9671c9126eee1db)
(br 210
(pk 8 27 0x79cb9dbdd85b2610f28c8eca26476f0983dca7a9fe4bbb807decbf383a0d5ccc5bedbde4b9de7ed792c4584a0183cfc4c63de9e77699c0fcba2394f25f483c44297a1d27251ce0d7d97bff0558ed2e2999ccac272050f71589987bd4459ff9de26a2ef04da113b0f25069ca395a98daed23f616c9bd3cee3bc1279320228f5dd4dfdf6c1ede8e638341b88aec0ddfeef2f4fc3d7584c7c3d75c20dfb16fb231bb8267ad90f9db6e79b65ea3ad936409987f6c144ef30eed05472c5b2d196bab1e579e48e46775ac3)
(br 224
(pk 8 23 0x2d1e0fa906dbee2a7be721917bc83468fa50fcb4665142e43eef11ed19974850f57cb8db76cf060fb3a7b5911506590d11a1373026d4b6bbaadcdec79ce31f0dec3ef881c7eda1a739482963b614ac98f30e5b756cadce7792afbc9ed2722a0aaded5290646a19122cf8c10fb8d2ced02da0d1c914737f4c0f16efe2dfa8343f4a2dfdb4899a7bcef1d1c89c1e190d7fc7af63f39ccddc813b8e1eac8ee0572b7820a96e6dd64ef448e7576f277e5aaf4a3b71fa5ddee73cbf49f318f27a408b294a429221db62d3757c8b4cc5c7a54206a51ced426cc61ebec00bca887e664e4f7602d42ca3b8e2d6f34adc5b9fd56070e9186af)
(br 238
(pk 9 28 0x2e62a9b946076d06a2bab9c420183d4ff0f88a723f07911dedc3f0a7f0c3ba88f3283c95bfcfed23ac2266dcffde2735c7a669261e26f079289bda8c587589d8ca32dd8465e2b393b9ef9cc3de0f1339c4e0d77bb820f8fa40bac5a49fc0de718c7429593bcfcf91235e0f236cf6ead21d252ade4ab924b0ccf4706919d922a3f995a4af615b8ca764422167453bb9c4e9724bc932d9b40f84ee19a2312bf49a4fd1fbf15e4f816aad619731dcf7b6d1d6482bb63b492e67b725d85fc126930f34da4d8443c32940d3ac71d075a51daa4b1634d0895b732c7b9c7a3b231fd64ee7b8e1389165735bc1063d27ae711079993e8a84f250944541a6f3212f54dd441eb5349f9dcd31c69bd26c3ddb0c759c1237cbbbde67f1d48adc6fb7e77a7e95cc6fa237e11325d45c689b1afb7ec2ec1e4a3191e2dde49e2b3bf07799d9140a241334efd6e12c5e91fc1fe0084a7c9231a3ab25cdde4704e711094105610ea7b689db2f1)
(pk 9 26 0xee0a87ce43a6fab16fe60aa5fb86f97ea4a0f16e7706b9fd83a96df73ae65a89b6def131161f97c209ff9447ed2050e8d2af41b662d8ce42ab28983cb2772dc8fce4598c64ef19d1af3c9f87bc8fff115defd61770426c0aa36ba89e477e1fd73ebd4bbcdce056b23556a45b4124ed9373f8f58f0f6ac1534c5bf9b5c073f01ddfa3bac758547aab71a3e93cc4d3c8a514fad9115e2d33eb1eab798e8eb5544e7f5b516b82ac21b8d327c4c8ce937efc45c6aab1bd407790b3aac1a1526ce33b01d1ab6f927d553281528971ea22737bcd6b0dde2934cec6759af11708992f3c1f80bfe1f93bd87eee1fb08175eaa309f827689bd8352ae39856a0f3fe948e4d89f6ff13b7e27cb92e537a2d47ec23bf65cdbcee4b4423c2cc75196e2cbac51a7cec1a4b9e957ae5eeff1f9df8fdcf842d7bf2c9d9670b31dddde4b092d3fb7d84cceb139379c66eea2dfec70438ada6defbccadf3dbb3bc34590f3d8353c8f26bbbcf3ded2e659266d8e5bf06e8dcbd12976dcb5efc07148b58091b6d67)))))))
(br 159
(pk 8 20 0x837a48064041d56b9b7c14e5139b4fc48063f5a87e8a5540ed31cef3467ada150e93e4bd816256b8380f1c4529b4d8363177091cfcee610b7d0631b1f5bf7a31dbf090fb1cee006da8f4b527daf8f1365b6f89b9de643bd2513622ad44e27d5c9f845ab66424b686fe2d43e0763d5603ebbb8d2af0c6660cb73d251c3613c789cee3b1a8ff8f9b60cee5093739fc0fa8fb603fcb8dbe6512eaa79aaec1d255599287462d71eb21163ad96e0d7d7fc2a958991)
(br 145
(pk 7 16 0x4bbb898fe0a974ce9dce53f02ed5d1e55cdbcede32593f5d9f27a264f7717fae19ff9ed89e477ce861eedc2df22cc33c0beee7d04f2d23ba18a454793b937383c1f149dfd8eb24f3acdb)
(br 173
(pk 7 22 0x9e4db47a6d666d5945b652eb60a6c8f93e35714c613763236c99a7b84925640bec3aead9190f0afd52e139277eaf71426b25b6318d98cb78b57b95dce0e1c87e934a68b5474d03c91ca495f858f7927e05c247a93afb0e9d34d497eed15)
(br 166
(pk 9 23 0x54578791efa972023d515f57e8d4f73fa293c9c7294456f0f8a31fdd7b71fc4aeb8674daaf73e800b915575b53545ae593acff916de484c1e3afa8f50db415ad19952ae592d3f8affa975b3fe7a6dcc80b3fb5dd59b87372f55e7f75be494b23f854cb0b1cbee7bbaeb8ebba333ad3f56a433ddd6338461008eb46ed309f81ff779969f4f77c9ee36c798f59250af75b8d8f5d317b8f684c79ed5f9b3dcfaa303c8e55924735f1e617ee5a96464b74250bf845affa3d03d1f4cdc33a154363b9597bb20f190f8de439e7fe3904988815878fdc9be9ed2f7138de3e9a2be389608643cf7933144dbd4333234551393e0a79130cb95ee41b601652d90e592e08289c64232e073a23f0f8c82a5d140f37a5ded6d9b7cb6a21f26750789b49ca3f792d8c84ab59e3f4716ae51fc6cb6b3dfb5e2db920fd9da1ba64a6d26df3dcd192f5d5d32cc7e7)
(pk 9 24 0x492baeb647fd22613b646e4053e4975fc45be86de31471d0884d0cb56d92a90795e32622ce7ba39f2a92b89b51f7d4f74f9f17bed4c7a53dcaf34b22bf4864975437b30fd737686977988899c8d24c761e4b6ca262df3b7b88adcf2783dca15fabddaa3992231d954607ba632f74ad066345925c9efbe47227bed24db616c80bf6694d4a696151263371c2345356cbb24f6b26dc24ad27b2632d923f9c624a0e45bdce43e11d2624f834932a69fa75921d3574c76b85864f0c4f162bfb27ec8fc57625d7b9a7f23bdc4827833b56723ffc837ba49fdd368d8493747cf795928971f497abeb916a4b8e9acaeb038ca8e3af4915b4277f4d45817dc0e6446395b4448664b7ee72833ffbe15e0caf15e0e8672d3193928e388c651963c92f585eeba72b675a88fda3efc657b38f5d25fc667bafcae959fdee696c3effafa5728fb002298e13274923cd17bd6e9d51cae72d27284978861caffa31aefb85e2f692229eedb4e6e41511f99926688b7cec3b9f6c9fa472bdc7c5a4ba24b122739446b64b331daf15))))))
(br 140
(pk 8 19 0x3e8abdc9e0ac71658b6ad1a2e483e15393be908dfc776f24b4b54366353cb2e3316368da7dd212c8d36ceb3af30db8d19db5efc15f614dad71abc39f968d19c7d314587d0ae936b24636f0d8afc7919d5bbdfa8af07ed9fc4eda1b63d24347cf518d5e4792591bd68c6eb8f13e595b82a46ab579e7f1f49eb768d25aae74d7b4ac5be3c862a2c869f2c6da90d02ffe916fb45ac5a5)
(br 126
(pk 8 26 0x13f0a48888e847e3ad64c27a6bc0699ef003015d69f0cf38b36c15650628cb6af744bd285ecdf44b20d8e24955b5ea5b6d42aea1b8321b8f164eb4689f5b9b5559d57e292dddc57af6d24c716294302ab0031963cda9286e394832be38cb9dde77ea0aa04de4af6c7aac8cda96b23ac1a35ea313a029f63034c65676d43a1fbb91af603ea97eeab3a232dc6cf318fbdff0d81cec0d261968454ef1ebb9f115f076495a0879447eb61507ad1b72ce9b9af07fb9c1a759465926c812be3e9)
(br 224
(pk 8 24 0xdd2134690c1dd465ee691de79990fd8a80b2e87de1c8541a69637381eee0afbc18fe08c677b243409ce8c253e4560dfc61c4ab73bc4b0cb7459bc1e0d2ca5469aceb280a7ffa8a9bc6f3acf1e748fd299895f74f68fd8941a7a0f875644ab707db005822a273cd36cca3ea047a7f71b6b9cc4b7079bc1bd318f1e3b7b6c96e69651fa7ba695b1e440d0ac70ec58a9961999163e06a7b14dca10707904e51339ef03768c672d2651fcb8ca6ff4ac55441e278e12b1b78e79c1d3183ddc3d7b7fb7d1de45a61266eadad91e499de1ea231b79a33d238edb128351dd8c3d5de4f4a73ecab0e8558125b8788ed6e3b3184f481c3a6f225096ef6f92d3b13fd56b2af)
(br 70
(pk 8 24 0xc7de9686431b0578cd51934f9879cfb4e37b29b19a2558983cf4f651158e431ca5b486db244641e0d119656e16e955be22674d9dce5060f6cbd81bb3bddd8f8ed0db8c46966506890efec77233fb196d152dcd1bb19c7349360fea5b3288dbcfda1ea9ba05df84be43f7706bbc1b8dbf5d1947881d35631a7c6df48c8e9d46c6ce7dd53bc8c754fbf8e9914ad6e3cd6e7f2d59578c6325937bd82ae423759edb9fa7f79f79a4c65941bd9ca7cac63e73a9656e752df6a5)
(br 238
(pk 8 23 0x64820d256dd1e0444c6be43a4dceb2d4ed6d0d49f3180fa43155e08e93d4f816974c24ca26b3ac2db393e690d7b0e9be84eb8f23ac9d56e3b84d8f7a96fce63a6928f2b72856648a13195e2a1d6168163cb72537964ec7a92fe653ec915558f3d36ce68fbf19067a8f4c694eba4ea63542ab6cec2cdba583062946efdb3b99c94744b8f21a9fbf26992537f320ece89be9579a48c4aead75b9215921a49d82a72b19c9dfe3c1530e4326c329411c33d117f1d6716a8e068b9c19e25f657a69fd8c8e0e3df577e4aa2d7b6593d96fbc8c92447f6d06fe63c8e48965d56e5b0fc2ac622234bbcc1e398e2bd6749dfaac4622ea75152e69584b22bc1dae11b8d4be9765e2433187cec078e1571e318909f13b5d5)
(pk 9 20 0x77e3f3ac9f613cceb22b48fc0d44ddec21faacdabd719afde8a75b9f26eef270289d3e55bbb1cb855ff89fb99e9f6ac639277f54f12e742c79649feea2722cadcee31f39ee27d3145546f3825e8c6d1053bf0734b3114702ed63c57aacf451f987ef35589c9b24b5c1ef30c619ba6752e825973e4dfcc44f241fdb65cd1ce7b6519564f9d61679207242ef7fdcfd60956b25b77ef22296ee603c4888ad78cc6614f2d1adbe494b7ce28e8aaa2737bce1ad4bd308ef633f18ef65c4cef9e4f471f955ce4bb37fcf8fb079de764e199fbb92dd40ebd3f92b0d11d63ac3aeac630b1f7800b1a8cef1967bdd643ff64d66779dc6748e1e19546e415a22d5b9dc45262387bda33a7745bbc144fcf045b947ff6dc3a8b7ef78941cf20f24f3895fce7b7e5bf2ab84025eeb96740e0f7b51d53bf7be907ceb3cc67232ff9dc540351f3b933bf1bb6d67)))))))))))))))))
(br 217
(br 57
(br 145
(pk 9 26 0x268b3cc35aeea17c7ab20ddf1883658c44bfd550d630c5cee5bf341eafaba08e7d23f9d61a1b6b8f406f3cb9d9ca791ff0a5b7c6b253f835bf34c81edf310a277b1287abe631902c2e25a16c814f2e762068e60bffcffadce786df095bfeb7998c9c626b1b12bcfd84db916faeeaf7da0d6ff5bb8c3606b116f06f37ba68c3ba8e31cf0b6895270e614f59885fbe75317294fff09c7f5bb8c83d4bbbedfe17b086d3a09f7caef21395c14bf9641ab21de88a867b3c4b93b3c0af226d3477be3d0af3debc25e932d6f0570d07c081ba5fa71493420ebe95cd5a2d292dcd374e287a190606a80bf5cf8ebda6446794a3d695c877e219753a0b08950672a799d73a63193cc5bdc3597de6daaa542b40856a0273253745898943d640f01a1ffbae2542a295bcf36fb0d7d507bf4ec39869e4d6f613eb7837b968d90c970d07bd95cf40f7adecd78516e0a612aa029e7b4e82a8da2e5cf76c98e18cb78158645b649d6f3952a9b95dc57e92b2ddeef5b590c9b364731ac290e023fe657dbeda6c93054f76f763be7493dc7bf3fb7d83fadb)
(br 159
(br 158
(pk 8 23 0x6ff4ba20fc3ba1d25cf2ecb8a23e971cc9512333d3d615be0fe1112e8831fa29fe64b1929b7140b54b65a37c4c69ef58660dd81da11907e88cc3eb56ff55487e64a4e4f0973a585db2861f8b0739a18f990eeb64be76c207417e84a56e7b601a84ec5c52dd352e13c171ca81dcedfec20045e764c113276f5a698d3d6ffe2e8fa0cedaee3090394658f4ab2ee8daef881c25982ebaf31ccd5ff87fbaf3973ceaadf055b8e5d2e97ed9e62f2de6cf38e450f)
(br 134
(pk 7 20 0xb64044426fd60ecab30a79c36a299d66455541bb9c7d33e3d3fa886e1805952fb667b7d4525ff45eb84ac39eda59515b490b86e0a68af49763b31514373b8d252b2ca08ca5145d894c86dff2c9fc7a0a2a97db57a3e0a515eb2609bc25edb470ffb)
(pk 9 26 0xde4199f58b935e998736bb64beffed538864cb2fe31154ad169e09bf82b3cc6b6a5aaacde925bc6494abb279665906958887db527d8798bc1bfed50e9fdecbe1e6abda8ad83cb43e0b249e6ab0f6dc15edb464c68102deb4f0ea1b8e388b4a952caa56d25ec1ed55598816da9e8f74475113dd31a597c447ffaea737c7cdbfc8ec66aece822cca942151d1649975f132190592a15a903cc6ecda1360fa54d613783eeb8d45974544415861d254db0c98649c776c5c7695f605315d4356d49f4b7151d167609ccd2b4762ffafcf571464816631e8289cbedae3432bd06f69e21cf1d2489f8ff6c3a854e5182b3f95e0dcbf0f97d0224646c40aca0c4a667322bec98d165f324a1ff81faa07fcc165783e2bbcccb6441dd2bed310b95e593fa4be56d7cc2b61f1507c6c41997fc1e96ec5784fb3d913782dc32be554296e282cb21b29c7f71b6c1be776464d90d8cc0929ecfa7b959effe5f9e0d3157cdc6da67c36661993774d5493e8559593dd9061f290afe73bf67af7c3e87ffe7b6bdb1ffd50f02b747d71998eb7)))
(br 166
(br 151
(pk 8 29 0x5aabd3da42e763f11a04e7dfdaa5a69661921cc4ef7149eea70bb4b7cb4d34bf313b149876a5879f22a1fcb5ea76d215496ab5873ef44616b5f1ec2befe6057a92b28c1b4cb8e205ff41b911ef74d096c97d3d1d646b189dcadbc4b6b1395d8f322cbdcb5ce273b513126c1924ae2a88f6a99f0be3c72e73113a8f517e64cd3decde4c3abf9327fb13a8b1e9251623f8cbdb55b4a33cae8e0b2c6b2f7e5552d3317afccd21e66476f0dc3)
(br 133
(pk 7 23 0x3116e3edbddb2450d95c1f3d3f89c17da5c7e665f355e6e777e233c96a567333aa4aed9c3edfeffb36b657817dc71e71cc9b2dee35ef6daabd0e64bc12dc18168d5edff1fc83f32720a29cfad34b36f453725c29b63894722ad90546a23cc9e6573fa39147a0ad57fd7c5e8acacf)
(br 106
(pk 7 24 0x1d9529f4b5224b3b5012d9485cf6211cf9816f7203743b0fa21b2eb7c3f1c6d25f60fea394ac211e9ca0586cf2eaf6d65f30993a8a87e457b7b89d74991c1e4acc339aea8fa425c4fabda6db476f)
(br 88
(pk 8 23 0x144fe0f05539d8bf243e1b206eba9d576384fb41394efe30edae32bb9479e359fd2aff8cfbaa53543c3e921b660a898952d4e22bf898ab3c7ede4f476d6f8ae4e3ff671a824bf9493ff75fa27d74844c2f19bd509d9ca5da72d49229a23f05138e7da7bf439a153bf9bc96df25bffacbdd3e628cb14a0b64699291d98d734fe0a2627379b267cc4944e7b69d4fe0bec6ac70f5873cc4c5ed10371733ef6bb2ca2f380b684d99dff56f9e61413a2525d79829996717a1e3f71bab7c15b41767ff2f5fcbbaf37)
(pk 9 27 0x79b8d4584be324a151f9cfedbe764533131b4e788a59cde39edb6b8cccde6d0adf191167ab39ce73e453b718f7d828fde428f9d1b96a369b9d15be07b59edd6510ce91decdeb7011675547f347f1988af2f3e7756b84a78b38bc6d34f4d7b06742f7989ae8c43eda8edf3c8cba8544dec8aaa9fccf9e6e395eed28ec7999186de7f63f0f9d914e779fd209e65bf66374799e4bf5095b1e72751bbd69ba5d1a96a45714143cf64e950f9ec677c6b7b9e4ae67c8acb0ee6771ad52bd25d436621f69663fe8ab651296f1252ee72298cd2515effb5bdccdd4de7fcdf3cec3ee297d2a4daf4b09a5bcd6c96fe6673dd1983c7ac2b7ee3cc56382bcb72d9155c53135ae86dff79fb6b91cc47c4a1f47310795dbef6b6f3764ac973c7eb6de12bdcb40b8a57bfe7fe3509b592c7c8e1e6fea73ed35c9f117ab087a32c2178fa6606e464fa887ddff1a27dd5ecaedf7fc7ad51f7e78c8eda1f2cbd9147a5a9bde679db4fa739c591493f44cc75eb8defe539ff8c8d5af15e0adb4f66e11678b2df2abf)))))
(br 180
(br 155
(pk 8 24 0x72fb8c9c399ee4c27d1ad8492a841127e2ae8aef39635e4ab65f992c380ff2399a0e6ec18c1dd4638366f35eb7c1cc49e72d74272614db8b01c28832bdb2955bea0e6bf6f08c147add4735d667af8d397991ad16fadc713aeac21bca6db8a22968eba2bae93f61a6d1cbefe47a26c8514e69b5098b47d4a30bd452a736c0a5ff9209872da74276dc83f314be52e07053ddb2223d14bb678ca2e34bed955a582abc3)
(br 161
(pk 8 34 0x149e6201b4724867e72bfe5f83ede1d2756e8a56dbb7f96bd92d8a5d162d0a757ad477cf6aed2d71b7517b961d39439e1828ffdd6cb4af11a2c3a5722dff317d061f07fb4695a2de66bcb5ff1366231e35ceb62402f5864eb5c7ed2643c9128f3b7d6c7ed754bcdd8146bd5ad83cd21b4bf8f7964b12073f828aa5a8a555ee067e252f72bfab7c763bf890ca4c659063f9a113b1f05eab0e856bd35c419541cd8d5545b7fd63e2c46618fc763e11bd2ac2b0728db664d334b25c37c9ff5739df33ffbe4b728bba095de3)
(pk 8 26 0x90f97b0dcfb1fa5c964e7be29ac3f45a043e1fcb4b9892ec85d067bfc4d7a46b17395c64198c33d83386bd25534938d7e6a71ac1c1f5a6f945913aa5993d856f9eea1718d7d41fc5a55aa2ab8a0b6cc44692df2dfb256f0cb48fd052a1f5d0339425bd9117385e8349f7259364acc966b057ada3255b6103af8c43eff97c73b70eb8c0eb72b03fd245d92a720fbe262f31670bccd52297c98d6cec8bfe0735d12d80ee47ee35d24b792b484c4829a495ee8b96392ad7c27c6519ef7472fe45114179b5c142412f7d21996192c3f15ac4ad2326b7198ca8bae7dcd)))
(br 155
(pk 0 0 0x0)
(br 208
(br 103
(pk 8 22 0x5b6cccbe1eda6d1da503f4898ccd3485e32176de3481a715da448ce583e77aa07f5348b2f8b55a5d8730f81f7638f34bf26a89bcc17412d36a87cd65f0f8603e6bf90c27269af93fa3912384ba999adbe39966ffda43ba45413f8988b092c915c143e86636a97c3612ea2693b226b4a507365344eb66663509d6c20acfe0a22ea1b28df11969f731ea327ee572d68cd79b7f649e613aae28e5ac0b24ad8d9ee6b7143651b543f04098ef7759f15929c9c15be35bf85a4fb8a729d98d8fdaa71670aa535be0a7f36db4a471108b9715be5aab02cf8fb92a1a5898cce26fe63dee05b8aabda27051895c6fafb)
(pk 9 25 0x1c99883c49260f5d1676897cc3eb5d44509e902d05f2922979a541e249a63fd07e581eea971c2b382b4b0f0fb4fb852f779c31e4225d62597ba3a9cec4b34360aed8957bb44d5be643571e515ae82315b55e12dfe8456c36e2bf47a62570f3ff99d6a929af07a544d04488a7996dff6354960cae5f2d9b529ca76a22762bb7a2961274beba0a273b51963212db9a4d9720e04c2fe171296a04e5456d169a5f05473fac8cce9bee662752e8e0a271acc96dda8a69172dbcf682590d97c1452ba969a8e7fdf15e3ab360ac367f4b6ae16f82a1fb0a55c7c7df99ed885cf7594d225d16489fd35efa4df05f2e8d48a27050f9ca091144e97056ca9d2ed2747bda57095b76a2695f2f66999a658888bd5f705cf6af8e1ea3))
(pk 8 28 0x59bee57310e81c25d46b96df5b03c881fb27b8bfe7a475ba94f345c046d0f71a96d2d96ff45269336938c61894d2c4c96d0dbedfe22c2a232d91ccf318a5b6dd493df66566336a898b65be824a323e1123189b3a59d58c1b8a631933387dbfc8b1c3ead99b61f72d884e7c9a246ceb5568c6d36894b715b22785641f8e092df575906ead94d4bba610a272def92b114b134d7f2dae9fdc6f882b8aff87d2fb)))))))
(br 77
(br 145
(br 119
(pk 8 30 0x7493297c4d52491fed3fae81673343a9ba198c5a523d2dc1e250380fdf8961b8adf2dc0b73a631eb686902da06c58d81a69fdd726fb9ae2bc1b7cb7d8809ae4b361d07bd8986c7a631683b49fce5169bbddaeb20d6b2d2941e1b06bd98dd9b7042b5017fd2e0676c98c36f7390e83c28e4a1ff8165931a2d352a76e286def3c9e21a7ec855fff7154a1653df468b3f55c15cdb8a833f5372d05605995a366de68b154af7150649573d6f8b0e4c9e1a1fbb27a53d8fd64d90a050db5b79061e50667dbc2e1b31b9d4585764d676e28fc77a57a3b722ab7c6f260f3dfd9ec36729735ed1c852ff5)
(pk 9 30 0x3d07989665916948b0d1fffe311d1fdaf0352c5e1fa757d0be5bafc3a1b3181fa77cc30db71483a1496ae1be738528fd687f5f8315fd8c49c5f390b96e1b7b829896f51849b78727a1d4596bbf4183c95ae4eb0b7de46f6f87fa7cc1da745f2dce755f642bcceb1052543539a2c9dff5584fae30e5a8152b842f3c9d4de0d329fcbf2f93a17a048a630eaac1506d761df034fe5f1365f8a556d72296a178c3b093b0c4b93aadbe97e605f79e2dcdf188a959df188502b7c34b727ab9f19a95681a7a8ff07e7b2c9a4c4bec87ae1e82f57bed39d7503397e62830fe56ffb68fa6b06fdafa7b791337bdc9e7b3eb18f67bbe068789e4e93b697e6b07afa3f61137bb938cf3340f31130681c2a833792a79e62c99d06bdb683deebe89b0c36bde82fbebafd14a2c3a05b10d8f5062a95cb7405ae4eb8d4e69a2bcb757b85ed2275bed97bb0a69d996793dfcda4cd995c1))
(br 159
(pk 9 25 0x336cd2b41a4bfe655b798b227051e98db4432f82ad9e94ec9fec5a5f0f2046cf71c4abada4aaeacbfe66f62ab2446385f950592e87a31283b1c5461416ff7fda36c855ed9a2c1e9a5925e3075b4146d5c2bb8d447a94b24c9ee3079da491c54364bddd716ce9aba56f1062dba6f3184caa27114347198aabb7cec5c22138ba2c4c15045f9e0f5f47b4f578643c2e3209e85f7f7b02d7d5fa8965be772ccd9c6e9abca1d93646c15172d87a0d24594ad4d92d0695964b4159ebe3d2785cbfb45b87ff36a7857d8be449702b553b9e22296d5d25f3a2bfd968fa0abdbfe6533e7629924bdf05c3e3adc43f616b376d732a692b65852a8b12accc5ed7a2be2c0adff6cb69d2c9fdbe773c9f04834582ed37db56c152e9a62d932a046c8e762e0a86c2f444c1c45db2acaa3ae296e1b3292ba36ca56aaad9285e076186ccac6784ed99645930e2b33dd31a156faac0b41af84e5a889689a5d067285edf55f986784cddb0f1fa4d6cf415764f5bff92e1f5d82b061b0baaaf30e83c163e9)
(br 166
(br 151
(pk 8 22 0x10ce98ce5cf4d1cecb5525b41e9598423d6a59ab3cb62a4757256a6c12967e2d76ef913fbea2bed34bf4ba044e830b9995daa92233dcb696b30ac8cf9d70b786bea5ba94ad8f07b692c23f697d2bd52b9ef246296b2154b2b6de52df07df68ea2720af14b2623b0f21db3e4bfbe2c9f8afa4596bf3185447ae4b2aaa68e649d3f7138e4fc37f0dec979e65379993)
(br 133
(pk 7 22 0x41fb4bb9f37e758f4b7ceec87bb49f9b2d9c816d78b606adb3ceb0a7b667cc909ee47aa71f5d5ab5fec7a520cd99ec7b6819c97fe31e1b9eca1fc36a10bec9cca89bdb0f695113cdbecdf071c02c57758296a56799b4a4adb69452af906a6cd93f177d8473c14cc655f02c2ef31fb4b1)
(pk 9 27 0x3de34114baa89f2f66f2641df1bf99c76cc6f5923c588ff9be7a5714e2a3af8f9722ab593c283c6f0d9f6ce7caca25d3b315169663dcd3db5995d37bba999bcbe4dbe8e0f11f1a753583c6f9ee2b7cbef6bb6c4f264f7cb32882b1c733dec9ed96f2faa2eb3bf587114027ea74527b3d01e52b32cbd1fa353947a9599c12b93dd51f7c66d74b0a5885c7b370ee84b54153a6e3d1493c988ffe409ffcc9a9f6d7e4f07ca92c7a956fb99dff6bed269d309e55ff2c994277257474e6519b3cd61c6ee7b793ce498279f2e13f33cc283c8e0ad73b7ea69277f6c6a57a4af504e5b23f1ffbf016924daea25f2357c8a8df7294e75ac2e07a3e92dfed17c95fb6202cf6f1bd1c1eb27b3fa098b64bed2be83c5539358fdae41f351e36591c3e934dca3d4152eda52254ffcf4d29b7b7095da385d6d2ed91fa4a68ea3b4bef689772c2a266b63f7fc2e1b697b9951cfe95bcc4828c564d636bb7b693319cd2db5a56a26d0a1e757b4192b55ff29b1fbdd6cd69af91512a7bd9e5be2722a3a8b7ad)))
(br 180
(br 89
(pk 7 24 0x16cc282b6df2292fd5c60af32572ba5f3dcb3b2681e54970cb6ca2582b66f74ada350b9f405398382b35ed79a0b892bbf42214fe3b9725afbcc0bbe55f18f30e392a968e58741914d7ba64e88944d70a7f5b7b8611fd17f0422a7622751e690c156d44250535be7af25ddcf)
(br 61
(pk 8 19 0x98893455b65b09f972956ca0fb0966cb82fc502c72c42573a4ec7fe3288b66dd2682ed2f7052b83a1cadbe7ba557cea6f4acfe11976f988297c8b1c317f0909fcc4e9ffdb5c7b93a2769a11e8a0995608c4ca836c4e9d764624c44ca118b41473b3adbf88284e9522be44d82ad994ed34078b6609fa81f7ce29c5724a755f25599d9bc72a17b8ca0b8b1c5632557fa639cf)
(br 96
(pk 7 21 0x4877a82cfcd9c93f8c9fbe7b964fbd5134db1ca4c721898d06e9b9ea9597c4d8a54d9d5bc31ea2e53cd3798bd9ccf0e7af199bfe75656a8295c723a23492d8b8af9a5f1ce9a12d9a30ecf39089fa697da417dc4b6f917b3137ceb2dd97d26c9ebe0a396567b92bea86cc6672c5c7)
(br 68
(pk 8 26 0x3932873416fb9d093ba16922c9d2b3ab94a88cf2857c35e94e6291bf40a9b14dcd12ea9a40bd4526665508b93d9b358ea493d424d72869295571b3d472eb43ec223d9a68f168fa85c7d2588b0b8b3597ce5a4973574634d93ee3911142e5ae2b939fcccca13cabf46fff59c2b3b9e6b279ccd0449ef4b62e2da20e2d17bb75876ff093f828aa2ab0665867933479d97cae125a82ffc9d2563af72af7c1d2d3b9e3173a8674ad746669c08cdb75ea563f3caea7cd17dc89af90713b8a65433b7c7d73a5f6bb484839cb66cec73d4de44631f98af52ed77e9c89d0c24febb163b3bc469a1a0dfa4fb5cfe6fad2b8ce7aaa720bcd5f8f8bb5eb8a9e7223ec02a6a5d6a8bdc9f6b8480eeead2c6fc4ea15d484fe15c7)
(pk 8 21 0x9096bdc4e127f287abcd247573ecd2aee33dc3349a7ddd4ece571931efdd16de391ac8a2c52652be6c26c7346e88b0ce85335e686656f9d89847d9cdb0fe9c96a15f10fdccaa2008ca067396db8ae30dfdd799d866169c762437e148e83727d5c68c7d392d45a0c83579df7e13bfa020e03bdc013bab1def9eea16a9688cfe12d1b7cf01678b41d2db76fbcdec0bbe2cd527f79a79e5faec8b3be74965aae3bba75e30e8cdafc3346e4396fbcdaa2369508fa63f89d62cec67ecde657197c8c7)))))
(pk 9 25 0x1883c8afd4d03ae86b266252da0a4d2bc163bcc3f5f192f3056d1b0ad97e0587967dc9b2adf4b1e618eac4637bfc49cdc92a18c7ccf326333d3f899d623c92c3333b08b1db0566d9525514f7259a22c12dfe984cddfa9c15a1cb6ffb0bb1e493ab645614135b6496ae59165b51666949bee4d2613a4eaf6abdc4e832c98e2c2f3b1689f7c63ffa566126338e259a3a3e59f91daf04e6dbf625474b84d4d95e19745b768b6ff52b96c99ef347694b296de2dbe25a8a47ad566fdbdc2e0f05c4d64bef34709cd2220cbe242716df22a68449c152a5a110f5d09c3477be95181ba24d09b6ea1d09e9289122e1876e2a54a8149d873c22761e09a71fcaf19c9690e95c453638c68e0a9fee491eebe4aba079ad9053648bcd044c276cc68628c318db33052ca69dcf1ae545e02b1f3c2aa8936ff3b4a96c57f56f0dfb29e698762ec7874fa319a4ff70be4c4edf55889bdac09db41c5a3c91eef8b5649acb2576945b656c3c2d9a6f5d6923d103f65be8a2687aa43af895e624f571318a783949d46f261d7bb18450ced3d4e178751dbfe73765)))))
(br 87
(br 159
(br 161
(pk 7 20 0x522dd9a5a864fb4087463152af5c5bf837b0ff99243a365a79bf8af3c0bf9d10a3ce9b757335bbfe5f9fcb6e82263e74482aaa9ae97f3d255893ed8d74bea203f153c3a172afcc0a64fa6d3da7c3b625bb0f)
(pk 9 26 0x25c9e797c860cde9387c9e7abe84a69c5960ff390ed936ff81be7dc51399fb0516e5a57235861360eef7ff6857405cae3112fa6be58ce7dac2151f3085368f6df83fb222536b641e3ec1f86970ccd07dbc86f6c620c36633257b55edd83fa49725e1cf16c7c148a636574f7f8f6ffa9b0f3fe2720ed2fb84836f5b36cbbd8da1b43c52e17864a90f0adb1a59e65777b7fbda9c72cb9a599942de1db4146b3c20def692f39a7b7fa1e24f967989ae9927ae86d057d73819dc6a5f79059514f734ff879566f1049d9995ecda3e120fb6f383d7d1ed7619fdfa32ef3784e113e1db0ccd16659362793c170ccc6419bd13272290eace31d1173828feb64a26f090d6c643a27f227c30721fb143b32cf7345f0f2ebd83eba943a077984e54ae7b8606743d3c07f9da900caa79829d6baa72ff0a555aaa613d084808b3de25336c99d82d709335e8aeda5fe707c1f6bd0c5eabdb27fb5f4b64fbf3dcd26878133e58835f4b25adb8d154cccb2a40669d8cb1888bc5f29b2edeb8a82762d16e4e221b3243b621cacf02e65bc320e9a2f87d1))
(br 180
(br 182
(pk 7 18 0x1a4fa6fb950a9df2f731ad8b77553fdbdb716eec940e53a48957cb76b8d78905f2c96cd05984aa54292a75e98f8c324432de03aea5bbfdc3f959a391f495f29a39b6ff81cc6e34b0a1f1724427ef0c14ba99915be97065f193b25e96bb8c97e71c4a03b9d2fc7d5)
(br 227
(pk 8 28 0x1cfcebf119e44e9741b8a58731a59d81cde92652b87c7b971cbe6a84e931a718c69ccd6a937bcdef7ff1ee587cdfd46bc6bfbc5ffb9e3adb6f850b78129c427f131f5aa964b0fe96d45ba7bbc3ef65f3fb4a534d587d92412f5adec3e7f51ea25bf63a543e321cdb23b2ceef5b0cb788decf3c6edcea27379455d7d1fa497d1c39f76c66300cff6f2e4f3789ea91c7c66146f09e7bc814cf9ce74ddf3da39367a4f193f0855693667a0dec2fef5a39192fa077571aade71c07ff9855cbe8f8e46377ec0a1ff5a738e691)
(br 47
(pk 8 25 0x8a5a0a9d02124a2aa54233d45c66f318878c703976493c7fd49e8e3a1484df44f72398e6b779be19550cb7b4be2099a1ad6f79ff0716fc6114abbe78733c7474e79be193c3e3f96c6844de12d75eb0a58fc551319afadba6d917e544fbe23e4a25bbefd51e70dff13779dbaaac3e5db65b6f71a5b9a79eb9ff122ea3dbf5a5bc223c3a2255b7ba9dce076bbab7c7e6b0f8ea5bc8671d349bdee337a543adf4ba18e48aef4bcb410a054f0f93c88fdc612ea31b33f6d9b219d2db8dca5ddf07cc922e4b4e39dfb)
(br 92
(pk 7 21 0x20cd334b3acedaebd25c88e4655cd3743a03c9430f8b6fe6612df02cefd9ec17997bf50e4a333f6ea567154e51f8ce11766d114e87eea276bae744d866db540b1192b7867d5ecbd86ba1fcd0e6f658baf785ad0da653fa453da8e391c07761d3aa0f7905945f33953acb25c891e19d45e22cd5b19abcf)
(br 62
(pk 8 21 0x9aef11039d87245ac772c86de039cc71d8ee86488eae519ea76b852aab31f49e5bf983a949f6c9fde0fe88b6da4cd29ddeb67c59afa26228614b59ce9eb6227ea57569725e8fd1e5921d7a7f93d1cde24bbe3a89e7a696ed76fdbbdc378adc0e77e94a8750c3e31b790c864e975b9e1fbcce5de9a7f961113430fa481dc7aec68de01dda79f2bee7335b8e267bb9d74df2448674192c7fe2952df7eaf57ba9d2edfe5aa3aac4db7ca227ba3f238391411bd865d963acdfde434bd726ca9e6df779da9dbfd2e12137448ab65a17cf790443f1d0d34d74d35bc9369cec39dfba04bc9542ead9adf03ba87d1cedb714db778131dbebbce4f5b3e31d9fb)
(pk 8 25 0x7b896ee391e0c63667becb651f9d6f9996e8f1611f5a679849b27bda516a41c73942f1f9549f6c764cf734d974c1b9ef08fc69928fa1fe307d36542af785529b47073ddf2234b4f2b96e4b74d66923adc8f0d3d2a4def0faf8ae97415b494d20dbf1c9a0e1f7510fe4944c0e1f75f62feeb4817bdc4e453c4c3ea3c269ef703b1ae45aab4199ba6274b09f5b9109f53b4a98ca14a6f2efb9ae5bde1f4c6bbf491cb5de950a0387dd2461131a5f84eb6799))))))
(br 145
(pk 7 29 0x41cf4a5083579b5c0e82cdcf2c3b4b8a657185c37b26176be8bd26c9c4a7e2a895ac9a5992393b0fe6b7d240bd2b598d0daf8d1cf2ffb836e70a0b36daebae37e8f277345bffc0446e74b16df4657fc4672e74b82ef87e8a2737a57b8942f1567990b457f34a595f585be0aff86defb472b61e3b4d155ee960af33ffb)
(br 166
(pk 8 25 0x1ce88dd322bfe5a3ad5cf2df72a74ad502d2a773c0be7815acf2df3a7aa664f25f4e38fc864c820fa57144cb4f688f2cccfe57b09ac95d93ced321ecdbf613a3a543e6b3b323b6cacb482696e4e31b4ba0965a45b754464be5732859723f12dd3dfd97caf696b3db3e13358cb65c6d72ccaa3cd048b8557e473d335619d5ac6b266177ed352e172ba88d6be3265224b2ca4a05ff2d33b02dd36f92e3b54ccff9ced1da52dd11db29ee54963e05479a2f5cb4b58780b517b8931cedd6d727e131fbe173646c453f186599f292c83e4c1b6b6f)
(br 158
(pk 5 12 0x762207dd7ba5a7a187cc607b94dc196b6dcc6a143752f9c9347)
(pk 9 29 0x6d34e0cb4dc574d37d95cf6364187dac2e754a4d2636dd115f23f181e8e9cccd0cee343a27433187d044689777db225323ddbc6f22d9194155899ade61e7cc17892f52d98a33f051c828878af46b6bc4c5e2713fe67b9eaaa0f50b5488c63f7f14f0c3651db16effb0444cec2edaa851cbe81f7079ef65ae32579acde97347286c21f6b9bcc7bb35ed9190bbfea294c7844edf5b4b4d04bad1c65aea2812f8a347727bb5e2d5157a09ec982edeba7f0dac95207cd491399baa1a588924df1c0b5701f25eed56f87d06636c8f8999da08cdd7f2d53e4aa67d9b7e8a31b5d68c872cbafe1109266d6bf65bf750ba5355357c6ba23236a57b12934b6fa386d75679c1490e6e813f89461d2a66b6575afd738bc2e5f1922a08f62f26b3aa21115d2ac86dae0583a353c2ca57b8591e6eb19ee6436668e7b96f53aa4f19d77c7fd1679d52828dbab92cb3dd3e1b781c2e96a8a5a7cd2bba85d39afad50f61a50d8287d1c5e1d06fa257b188de66b6ca690e3a7911ff4bce6faac3ae2a0819cb24a1f35b6444ae1e4d0d98d7a9519358bb35649bee22eca7a5c4e0a862283135f65))))))
(br 47
(br 159
(br 161
(pk 7 20 0x1ed99d77a17adf94a0c1556aaada5c96b7e8abe96fc3be622b7c7d5b5f5a30f875e744070e9ed6e3620fd87907a45b8be6202c7e18c95ee75f22fc92ba2cb6e9a5065115172583ce55b7b22bb)
(br 113
(pk 6 25 0xeb5452dfed1a485c5b7619aad2671672a9fe62df114d5b3b116fa112b9d8993942de59142becd8f8de360f98c1cbd330f)
(br 89
(pk 7 30 0x4aba60598daabd033afa729fd05e6df41aa4b2e312dd3b3093778cd014b090c850fafaf902caa1dd3aeffc923679ae87f69750c0eca9af6053dcb77995b44cd3e6ba7f5e8b5ee0849ed9b7e78be821e4301af783c763ef625da9b93d990d8cef7b0a4b8d84db)
(br 65
(pk 7 31 0x45c337bddb74d6e1b66c7d33e15337c505ae1cc0b74d5612632b837061d691384eecef3265075421b8b9e2534db329ca3e693561a059b05195d2caa4aea73fbde8cbb248631ab6129a3e929ca65322e77a2c8af63b1f0707cc5ff4186c45f65369e5bef03f74ced)
(pk 9 25 0x17c1556137d7fcc2e7e0209bd23551e4bb5e6f18fd8452e4e114b87337a5bdb953462ef0f3bc38cc8aba66296a945a0f0bd8b78785def612ba7f691335e092712b31299b9413b313369c073ca72f89eaa404bd455f60824aeba26ffaaabe8aeb73660bded3cc3c17c54c8b8dace68ca7b302cb2ef4b11130d8ceaa17d165c1d0a4badc1dbe8a75f310f95c6342be943740b4788940aa57fddf0cc86f0904bd6627a44a1e090ce11703c5a971386f66bca7808ebd87778c608670c1e0aca4b8e94e5ae5b66a8cc365bb9f9e6f36930b97aae69aa83c44872c9cdb3520183d7ff6bd89c245d5ff31201d0b6706c3b6cde5d26152d86c5e4957bccdec1ebae35e6dab6330f99501378c38df3c9cedc34d309162c3314a2a6f7a761efe985fcc25599cf77bf4aef67683c6614597bb4488bc2b77d2da6eab379d8737e96fdafa129aa6c3382450553a4b5c6774456bed4e6599621b699459388a29b82275f415ca412dcf6bcbe84f3db77c9b)))))
(br 145
(pk 9 27 0x3dd0424cdb695be1f85e817197c0eab1322a0ebaf44e12aacc6da9337cc4afe6be11160f3ca492cd052fb6cb0e8e76aaace529d97c4ac23d62056312ed0e91b85eda270e96fbe55930bf079d6dab7610eb7ef4620bae8b7b7b8b796b24d558ca02be9cb9c95e6ba17866da0b089d5c836c98a59d82f535c06a73f99877d7a43b65eb29152822bfb5c3abd6d5358d2b8a9be4ee3269e84f549adf0a6fb08781f2c37a43292d59cc65a330a2c65e4d60670a8aa5a6d75e926689d2d52194b4c0ce6b46f6ced53d7dcc4193f5eb0bdab811feef6c64545a55066b29b13af4c4646c7f590b2554a614b26c1b5bb7dbcd900a8b4537a021b412be13ca0c7a399ca612a85797270be4e9a17a099516d7bd6d0295c7a6546e7f41407cc05d9ff85bb0f3ef8a542a37b5e790e61c6e5a8974a2f0b619eb3fc8737394ca29412bbf4144ddb0289bdf3cd8cf)
(br 166
(br 151
(pk 8 35 0x1fcc26b0b89e054ea7fbddfacd9cbd552a1118e7a639f3151ad946b76395781a90e386c66b635c198fb1ed3358c38abe4ccb2e981aaa4fa79ab8cf5524d70a9ee185ced24be4fd90fdac92c46b270559658ead63589d4d9958f6a95e57492c98949e67f3a637e0bdac2e277239579ef2492ae0bd94733daa35fb267b1fcd2592c577c5362711e574ba48fd7d6bed0928172a6d8f74d42170dbddec63b44796f54ca1e2dfb6f)
(br 133
(pk 8 28 0xc33c94cdced52b3bebc7cbde7c1ad92c8f1d60d58f033bfe92d90787abd2784fb47a537069badfb114eb266b9d6e73333e4689caf0da4a883d94b635ccfecbfe1cccabd9e1b6f3dca8be3e2e91e9ba8b9c75b7816661702ed6213056ba59689d2e66170786d4473b2d6473f1af484c2ae3439afa45138f2be829611fb24fbd02ae7095cb60a0b1d7a5ce66391e7644ccdcec4627e2bed3599)
(pk 9 23 0xe5ee5f0ef8e78ee393ccb7c5acd11769cffa5b739303d6fcc8ee30798899abb4ec7e90a7dd0c4aaa2e37eb7c64ce0863ee898652cd71a259e273e54599375cdfea7b129712fc6de7194fed6c2a543e0abdc736534edec3daf37c297666ead726db4a9847de67f73381e8aa71a7cc7f968eea825726b3239923af80f4a8f6cf77bda7ceff39ce595eb7c7a45336b9fe6e6f1f8de0f312b85521616aa087c9fed2a76dfe33fee735a696c7d7ad728cb2b9ed1d44f49edbbe4b6f11bcff41c9dba6ea837b8161e6df7ce66df3a71d3cde4bf193e549ef68a3f53b9254d3177e476f1bd999472d779c847bbfb59ab441ed21723ac91e5cbe3233db2f8d5f84a1e1b2f8976a7ae93c2a95ea5d07b30fd947276263e0aad99c71c8ceebab589f6d1cd6de1c878b3b53c4e9a1b510aefad)))
(br 180
(br 165
(pk 7 23 0x25ad9d4eb0c3a492bcd644ae4a5b0772616f1d619ac4e4c6226b7744df7f8fd98e4aa1552cf8b1336a82dbe2d30464cb3168caf11c70fd756fdd976683a17a6e34589df26c83bcdbe7557aacc4de2bc57bad0a525ea8af6622c1625a3364947d37a5918d5a1f73acaa3cf)
(br 121
(pk 7 23 0x61379e52e1f39310be3252eb1e02f89ca39897df222124ad73355b7cd7cf27f18efc86b501339e3f3587d1d142033cc51e18a54601d8c908bf26b9a28c4f2c22d7f31693e1c1)
(pk 9 30 0x2d34f38b61afa271d6bade09d98887f571cf3131273e80a194a08ec835398c8a85c69226f0827bd28d375585e2dc33cffb9eae998db237be2b54e5874f11bf35a2cd2ca5182f021ae2e73d3a1218f9d8d734615b22fd35a0516ae399219e31182e720e43315f00f02636c9c946a12878c76be1203ab8e6a4865ff708f1c939119919166fdbf3c3945cf5088d24be3f7fcca6b7b87c758d052627f6902c8386763bba131d2ae99bc764db64576974db29537be5160f98fdd065955c23b7bb65057585d345a545c861f3e65ba6be4731b65d472a91f8c96d24c940720c8ae9da0b4ba6d94a98a84076522d2b7c4b6cdf3f541f47310ccc989ac3e72d9419744c536dfbd4ec479bcb0eb97ed309a5cd1149b24c452f33b476bc46474b7b8bc9a944aea9686c2ae75df19a189c1f72c20e5b23c971b7d7d539887c4e2d76f319c361f88cc74264bb32d48a5a7653db6179b5c2780c79ad1790d1e8845a2f5253ad2a96230bc6fd5625bf3c666b4b26d1090fbcd1647b64d7614ef8748eab622b93e779)))
(br 201
(pk 9 30 0x3319b1a76e7d7d41114bad9447e2773e4528a5fe1b4ef6dfb7f81aa735b261fb75bd346c14909d6d5092574bdcf7273c5aaf4529e8fbe516fad878335b5b349b1d0c5875a5723ccd56df6a88c0ed7694abf4ed352f3c8e257d12d29e514d2149fee1d02910fa4852f36917f2ccd74456c3e821e2f0c8478c88b1035134cb7fa0aa4ed2b541446f722d8c3e92c32edb0d817af9db54ace8674b99969b7d2d043e8b0f3cd757a29405d371a2c0e1d7b89cbbbfc8a869622331f9c7ba1933b47313ad2dc6ba077509e90b62e83336f20d888b3d5c9e2bb793618ea9f4d5df189aedefe23eab7cd50eb131a1fa91d84d3c9f0d8d369fc4909a754ded63192ac69be68f70bba89b6b87f6dbc1a92cde9e5a915aa070ea691bfb93cde9a4c07df7903fd4c690c1c9fa4236b798740d5355e7b8de8b594723bb927b9a618fc288feea974db25795de60ad50f88dbe4d7622b61f37)
(br 155
(pk 0 0 0x0)
(br 208
(br 134
(pk 5 14 0xf622177ba0a88c8b3b4826bcd265f02c70da2ceb69)
(br 103
(pk 8 25 0x269a426fa450e6273fbe4d2d65920c7fba57be424d294365912bcdd8afea4d290f0bfa5d709a5b6086bd30cbada726479c307cb06b51d2c534985785d88a5aac7a3a05d5e6443fd8f52d13914ccc679ed0a61ae88f0f9e6d6fd6fa588b0a09fc4c96490254b92fbaa4ec8d187965f11931a18161f69f73cc8329b508da626dac724d33b6a392dfd5a533e39c22bac822e4c5fc637b8d9e63fb466324afba0d39250fbea8dae50ce536d50d964159b1f5ac6305b7c536df050e65a606a2229b4131921f66d425bff9f2af3b31fb23ad560589f6866793ee2518cfa26cdfc40ac6fafb)
(pk 8 22 0x16565d613f736c95ea199875fb967b915d14db788b3439758dfeed5a224bad7c7eb96d0bbdfa894c8c5524ba437e14db8e5b319ef6b54c41b22e4b1fd4d51768c7bdb7f2f8de6497519a07bd9fd6419bba42d75b46ae31fed291e1312cd07abfa52c79b1326dd936adfb3d9cc920dbdac0f2f9c8e7d8c63929eff4baf7da1165ac9eef6278432265adb11669b429f9029b92faae9ff7c390f095ded4737f491fa9d48823a498c659b4ae97249a5a97b279b4c33fe96864743114127cfefd68df131a56487c0b69f720986d8370cdf8e764967cb68f3726a299b2193631dbf84d64c295fa6fb09ff5c19dbf3c895b6fed11e1ddf62f)))
(pk 8 23 0x34ba6be1ad7c1c14cdbea7ffb16ff0bc5f9a5dda1a70c591b0991134949990984c88f81bdb522f82c1f631764b486c3e331c8effa0dad42ea8697740b23eab087da415f15b1174cc62fec8cfb916960f825d09b1231d63b1e8b7b92d061f7c5a31186dff2b9d764d70cb63a2ad06667316ca2dc6c6444cf32bbe41e593ded836f9120de3c43937768c787e116fde6934c7ed3ac3eff9ad2fb))))))))
(br 159
(br 119
(pk 8 19 0x3d88a5543ecf6cd2a69404ffde31eb84ea803fb07ea88cacba3e0571c0fea9872e9916ede3785e0adde0f09763d87c1cca490ddd0a768831f172a53e5d059a3812ea2d2bd277e6337f78c664771d5c5939cb22badba8e07dbf1871498dedae2de1f9865d5195bcefff95cec25040f3cf641b7aebbda345a55be729d807d210a18f83e0ce2dd2aa1471723c9151af7b4bb9f412c93)
(pk 9 27 0x30bcc570a98b9dc66577c33087cf44a0e27ee87a4c6be1738d302cca4bfd019c6217f129fdbc9707a94457f862920f792ffbd04d2a031218d9727129d9bc3abd662cb093633346570f7b1db4624e7590af0f5b9a4ae12cff26c17d547a0a5de30f4165916ff9685d277c0f1d052ccf6b5020ed78e3b4905ee9fc3a07778d845e1866918a84e532a5972f47b0180b0c5e1293dd0283887843215ec0e267295eaa77bb02995849a3ca6cabdfe6117a54240bee08f775077c5a1d8e0fa1dc27f413b473def89c9b9e419a083172c8ca552af4c7cc0af945a3b9f5e9e8b56e39d5dec3a5b81c4a151c7c0b2c0f1212fcbac1f1b03c96e975ee69875c96635d6ba683c1b5b85c946537662d275b95cc5b2fd194a85c1e129679a289d2ebe8f4144b3c3d8b284b474f60e7fcafde1e93728574bf32eb309471653ceb67f86d1ccc285c0bde5d27049309ccf9f3dcd3dbbc5ea3c952503efed3cc7a3db4d5bcd0cb70b9f48e529a5e93610791))
(br 145
(pk 8 27 0x3c936daf4fe7ec25b0ae973874d23ccdff9b2c4b7b4d979df49bbe4d3d039e9264b312709d2b329d4276bc55e6dbaf5b5162a98977fe3d5b9e36e63119e6d8fdc65713b9c363d0556c9a4c30927734b72c9f82a5506621fcb6ca792edfe9ba2c94b573f6f647e6cbc82a9b95e644f96ee7db7136cff3adfc3f30e32f9af48a573186ffafa4b276f96c9b78ec76c43c30fe98d2a06a0f05b6bd718c70cd9e73662c55714db065955928998a5b7cb676fe2779fb)
(br 166
(br 182
(pk 6 24 0xb5cba8fa3f6b91a865a61f622bc0a840b74c57d2399a955b0aaeade3cdbe3877e6ca2b9966c968e058aa26e2a0c4e86959b2de4776157362323b28e5880b329515)
(br 227
(pk 9 22 0x6ab8a4af4854e2b91cd4be4f6b73c22b4c95c315f2c5366987da52c7dd55d1ef1aff73b366554c674e2a0d021cdf2721f54996395237eae5b6a9f2d5f607cb1315fd317ea90fb791a9bdfc95ba6a17b8a9061f078fee7bf2d83f362bc0fa95715e460b3a67714ae962a99f515d924b38b7451bd0f13591071ce455315b430fb61cc84537ee71161872a6e5de67911965249f1ef99d69eea45aae6df690d3d2ccd344e4fdd4a617b9d8b334b6ded22c9906ce5ae152da5093fa6a5a89644e773c593dfec736e925b5a0af54b24c37bdd3f494b6b230e3de32e7b07f1a3cfc8b31c8ce8a80fbd334dd87bf042ae3105949ce2ca19bc2b6c66c3c5fa3d5f9f27bd54b15e33a54b13db7854f92647e29451efa13591922eb12e3b6a55b29a7249178eb22efc0b6c178797594646bfccf37f1de13f2dae81f1cccf6bbb48ecae7df)
(br 62
(pk 8 20 0x2deddb8f4f4a058cabfd1c0f1faf9218a951fa85649e2344364922bcf5c8e8124acd491cf44b9b3cdb7f5a4da7b22b6792f5bcb64c222a35f745ac366d2bee02cff87a0c0ff728d24b6453e037d56b93ebf437eaec6ab643c41b7939c371cf7e22135d23c26f35d009fbf2016f2d78d3389d3d647a1e8020bdca8dcd789cc03e7c1e592fd7545d63acfc3d51df5a0e61fb54a35514b96ee9444edf053b02b799f9ef71e46c79323bf46a2ba446a2b1c6ffeaa48f5)
(br 212
(pk 7 21 0x2cac9f4de651dc741abfcb4d9b2efcba6ea1b21cf24a7cf63ef143ebf436716496927e4fe4f836eb37e591ce2a7d5529b5a6b3a37a3ac81f43aa5d491b72035b8f35564fe8134c34d7e2cd0924817352755d6f131e3e9192502d5b3a4f862fc59d74f22363d3e94866438a9f9209a94088d5c39a97c82ccd8ce9)
(br 17
(pk 9 26 0x2bc446fd8fd9d19d15e8ace2eabcc812da0bf9031d0d4db0b0376d92409f414bac75b59de45a27de6e806e7f4854d9215aa851b97eaff37e5a4f9e4b38baf22929b11ea1123baf49847f75a563e9e501714ec79ba43d25d92822a1cac97e32cda55d3f710deea11f57495ff4937edbb493e465d4135e22c7155b584fc759e5d79471bd645ba4f33b23be336eb690da48dfab9e73c45d974d7d73b9311393ffef7490d8d75d9e4ad90fa840a62e7d04d7b9dc8463663d5cefd9e6ca394b0f30a195446b7c8cebb77e4ae682f62e7da4f194ce1b79b519d313f51037d36f9cb9c3e6541c720c10f7fcf6d79f7e834b13b9ced1dc9943e642d096fa8badce178c66e28a56bcdf07c84aa8e52c091bfb81e9675a7c45d736e0ae0c4fa38b7de497d3d791be0a12571fb5c4c554b62ba6537a6ada888b3c9e64771d64431574c23db423e194dfb4d2bfcc9edbc86c40bf6bb0b4e18c93239bc4efa571df141b033aec2f3f3cc1fbe47a67)
(pk 8 23 0x63521515544caf66f25c71cad25785953749b9c9f4d7476c8f81fa9133796ac8872b1b354cd96569fc8ad8595f1e1693fb3b0b017523efc87d13f53b439153216acad82b3c3dda5711b5d75858d7d4a52e975647fcfae6492d2b3cccad56cb79ab3cb64cffb91fbabb46466869605848afb81e7ccb2d9115544de09c2f6bb92c3aaa6f513b1f49678edbe9fb4153227abe3f5))))))
(br 180
(br 161
(pk 7 18 0x1ae120f89f9c16aa26c555e87ec545ae5ea2926ea020ea8c80974fe6b304f99c8eed90dee279e148cd8ce5a42f1e429e77d10fde887d125b22efbd4f33f18c7d66caf154e7d90de73dc67fe6912fa03fb2f4a4e51fa5b5c2f356884bfd9dd0a6d9ee79ff9af3df)
(pk 9 28 0x3a6170c8d36f1fb7ecf535e6161f74ccb16193e8abee185bc52970fdb26e72da5b90bc2724f694f7be431362233d96c3ef6d96a85e333bd9ffbb7c53686e4464422958aa1172823a1cfb4ba0891ee2eb744ae765086f654a93342a9d4c82a5612f62d8c7ec4d55116f2bf65be751196621d393b2b88c97361fbdb084b6cab1741a1b918dfc4ea2e741070e7a89915e60599b7c15052b5d0444c0b74d35ccb139db541f652b88c9b2ba40a6cb8d6d1610aed08cff15e65548fa82f8a2ce40e63e99c2171a8c36f89dd3ea509b3c6b686771a8b5d131c70c4ea268e2d6ccbd4aa45f14d91392ab9c73474cc342c2c46156fd344e8b309e5c9078c87ae0af537d4f2d5ba74db2ae4b096b98c5e3fbae6d2a610bf8a4afbfb1bc4ee2bb0c94245f4d2a029589b555b20a99d3928828bced8588077c61bdc17b2af52cfedf512ba6a2cec248cf))
(br 201
(pk 8 26 0xde37c588c94ec4c95ee9712f98bdd33790caa72b7f9da2e7916b23cdf4964e2cbdda47cd50b88df2594b7c43ad24ac637bdd0da53db244b6f73f12cd1c54a259a0f9152e0a2bd99d89b4d0fe5b7b7c3a43221f414c61b1389b1f9bd2d358a8c9a23ce1f3ee37acb1a19dbe22272433ead29e96e754b542ef8bccf35d63c4657a4aba6875ee2275b71c1dc928d6dbf1d748a4d8b69033a543ed92541110f)
(br 155
(pk 0 0 0x0)
(br 208
(pk 9 22 0x2dfb9bc2e8143714172613623e887ed29ee2abf883336f07b9f2b91e59778ada27d44af65b6ce27ee5731fd4c7adb78b29a9babd2aace02f6d0c4e456f4d4b2c844afb4da9a22a24ceaf74d3225dbe391c2e9a5792879ed248fd4dfc56d31abb4fe4bebbe1da528ad87bdf49b2f6e47fc4eda1b64d2cce53b18fd84d157d116089c140f8e75df2e9fb5e079c8ec8b7dd49ab6df8e4dd282615bba75950381f2c8f0cff9318a354363b45e25b6bc3631953a85631bafd16a28475cb6fe112631dea089416681e0a3f5d4d2521b99605dff62f269043cedb5d46244595d1708f05b54236c570cd8abc0b7c40fd5408a4443987e381e827f6a8988c318baa684789715beb6294588b0a087cfe264b244ab7b21f3b43da52b50b5445f1408c98c0b07d67dc3cd5c256f6a6e398e2b8f972eb1363d87a857937449b6360dea8cce333c96aaeb464ad69a6a0815abb2097591d990c9fb9aa0b3e272b7be24ab8ebea4df1edf02d9f05ef313395fac2d57ff64d07e7)
(pk 7 21 0x632aa07bae38c76f6b1c72c8c397eb518f3fc571b12effb0afb5bf74bb346df64ae9ae81663840e5d176930bcc3f449b048f6eded435d557db467b5a65be9a5d044e9a0a7f0ba8b4fb90dd41fb2324d692c93))))))))))))
(br 87
(br 227
(br 159
(br 158
(pk 7 20 0x5a66e70cd102af6d8254d81c19ef0bcd1e8afcd8cddc5f3bba64c0f99763bc7dd32d831117a5a9cd860d6e19032c1a6ee96a2ef1fb8a05ba6154d5eb55b3520f59b77039dbfe536d95eadb19ff169f16cefd13d4957c6d7090a9fc0eec5be60fdd199f9f40ad83e38aabb84a899adb99c39a1cf)
(br 134
(pk 7 22 0x1399dc434e6eee28fc297b9adacc2fd59e8af4e7253753915d32f96b38e6a969921de80aadf64f95dfadba351953db1dbd9ddfc2d8e327d250a50e79c66ddff5c8a9a9ecd8f2506e7f5f47ebd6bada18897c36a2c3021f9cf4498eeca5b2685ef)
(br 166
(pk 8 21 0x4e0f990c89fbd5277ed0c8a5e6155f40a7afb62ffac5fb7e7795c2aec1f05e047d3faa4af7ac2a399b4bf34b6bd53999cc7ecba6a2cd9dfb268323f74c38c7a53b9e7b333bbc1f1ce9e89fc2c460f549ed78c385cae76f3864f07f1f2c5f2f60c6439a59d9320c63ffe92810aada8b9f74c55419967b7bad4e290a58ff5a849e059f49eae6520ed9ed5e0f998d97c677a152abaea22bf983c64f6f33b2f96995ae3283ba798bc7)
(pk 9 28 0x19177782fb457865b1cc7d045943c5d5777ad38bff05e690e58df3daef66d433fa89bdecffe3d6c175a3bf6679b29a6fe99ff761fc7cabef2d1e8aec24f8f78c661e0fed539907ccb2d290db2b63f31aa2830fdc7edce9a22650521afa05b58c17778faff83ced353dec64af1b041c99679d58f504aba205516f18cec772d9b09fa9b749a64e2a5a19dcf572687b5ddc05e5c19d9948386e2ba634d2c5ccaffb8a15318c7b4369ec7a846381aa97dae79deae876ae1ccaf714cada5fe74b56dc60f7b1f466384b633bf6267b1b2f8c8d78cb79736502a77732d71464be0ae9c725bd95d7e5cc7c4b3295d360341b086cbea2449f6c5f3e2643c1337b0c97b09b1a0daacda7a39d8cffc6b96b24af0fa3c5fa3d63ddfb36a92ac6c61d7a5f2fc1b8ca3b0f189))))
(br 180
(br 151
(pk 8 22 0x107d48bee0a13a5c7758ebd0929611909fcc4c2751134b570bc73adfea17be867fe2d050c95fa839cf4ee44b8e077673aea6939f733511f23f181484be63afa5bfe1f68caf07f55b239e988cecb733f60aff166be9fc9bd129f5c2f09d6ec22b8b8f797a467ce333dfdd58f78e4b7f0bdfaf96f1f2b72b93052ab6bc74f513fef9edb2e997c64eb6ff7385ed2ab53b095c29ae6bcb7f3aa8ab72326f7b9a0923c60d3d520976572dc133585b217190fed)
(br 106
(pk 8 23 0x25cec4e77eaf672ef9e09e7ec93c6fb61785d6fcee643cf7e105532be378ee7d13a9d6d97deee8d3dfe6ab1df3d744eae37a7ef8df1f685565f09130b8cf189eee39a4de3e19471d92adbdcf5d6608afadb0a257512b316e39afd93f7c72ee0a0e5bfe73bd3cf5a84e34ad25f0737924f592f195e0596ed2651fad97c496cd66f2dfd812b7722ddebf7124498d42f581dbeb6f701c2ef7664aef37c0867eb8e2fa851dc64f96e81ba2041c2cd)
(br 205
(pk 7 23 0x26f546c277510ba0c0e6db6e7c146daab301cc96dfdde195b9bee433a4df4ae989b8c836f1b45571892dc27a2bd3935ee825fda40e3d6cca42683fa7b1f99a351983a3aedb38fbce3425aef351ab3bc81e3df0c6c0946476bc8167ce7b01e9fe9471b02df5b4dd56fd062eba7895e059fda76e7bb7cd)
(br 223
(pk 8 32 0x96249263555fadf6cfb8ed7c6452071bf3465aaaa97c0e2913c773853de20cd33573da50cd5c279af674f7c554e626b3e36a9e44647a27b5b92fccf3417f0666a516e4c8e3fcd6ab65e6950fe91eea4ffde752ddbc7ad989c8fd4a76e148f7dfb769094e76c133b31a591465bd1c978241be96f09879f25e421063cb3f027da517c971f8cef5b1f11e5e92396d066ab88adfa2559b44a5f98f79a4ad97b4a8257cde5b8ee5bf1ad87d992c8abea8f3afcf622c7715ac0e772b961c2e4a2c3afb1b6a567258e66d2a8c65fd2473bebd78555b91d94dfa23195d444e5f37d063b926a9ff6c3bcd6d0fe5937493077971e0cb7b205f2db79c57719dd56832fb65bfd30265ca91ccc7c13b8e6b9d564ddfef09c13b5bef373)
(pk 8 28 0x18d42efd42ecc55718c88dd32dcbea24bba793a932385f693f7c9e94ea75a1155f1f624b314abfc65ec7d37b7dfad705c9e685b93a0f9a9cf59dde61f6ff5e906384d6ea2fe25cf7995737489bf119697534e6c284d3cbeda3bfbef15c57a727d5671899cd55aed51f56c7224174a2bf786d8f37dc6b86eef0faa74a5d6649c2c77edef56e25addc68e93ec0d72668c6edd36c91ed9c8915d3d1d991d7c12fe478327a53f4e4cd6e155425f539ddeeabefb988e3afddfcee1714a89981b8913b0b496f2aceb072696e83094b379c85336172056e50a7c927aed39c6bd6fbd83800cb0902daafd1481dbe32d94ff72f79c79add3fbcdaaeaf9cf1cefb63b9bfeb7796e196f475b0a3f81caeedaff9)))))
(br 158
(pk 7 28 0x5e87c6e5b4a2779ae9c53cefaac4b33a05572dcba7373f7816594665d317cdadb549cf1dee77933de58951a63399a3ab5dee234b5d091ea8aa5d37391a1e8f371343c97eee7cae1f616607b5c57cd753f97c3eb706b32e31ea899bfee998cbe95d819e344e0aeafaf394bb587cc6797fcec6b96ee0c93833bc4e7623d2a9b96e779e254f8630ec91)
(br 141
(pk 8 31 0x2ac5cf76b79cd5d1de89255c1b579efa6c274e582bbdc2edbcd7724bdeac45d9ef7cd70b990f8d7b22352a4b64af7993eeee7cca57114e63f4ddcea232bafd0fb7c958569b5e4df4bea5d4bd50fc67bc4a76db6c178888c94a372416c9e5c56fbcc64449bff07dcae846af15d298f4a97c466b767bfb26c08b695aa275eb7fbdae2b92cb5939c816b4e65a6e35aae295ed739c4a19d8ae9cc2ee288dbfddc459774c6bea964b7b86cf2d5650cb24d6e466d56d3cfb17ed8be73be35998e1de0ad67732e7491288c2e57a4cd1ac8f2c67a60fed6c9b29a97ec7232448e3222d73ba582bdc33def2434b4d25779dc14243eaeb7)
(br 153
(pk 9 24 0x194b8cc4465747313829067bbb4e1827de49c97e32d51469f13f74ea2eaabf73fc864951cb08756ed6c8abaae68db222264fc084caf359b06324db51fb816a97f3da5129abee7bdd591ee279a32dbb8c520a1f6c86c9b3d1cb6292dcf866c8ca7a692b54ff745d4f570b8522658e9b4737194f25ea397521a5056a816af0b5264dba7f268ffdc274a11ea2b8f8e6593e182a8d94e29ee7cf57665418d3359646415dca7fc8ca0ccadbcb152af50a05ffe98f796662e4b1f05771b2959ee29dc4ee35aa6b0f83ebea9cc9d8fc4c323f6c9c898cffb3bd7dd2d3414729eaef7de09bbdff4e61f7b3370cef43117922b93b8fef796778996ad7272d8535d992f7cb69574d2c2ab9f330513a5b5b65c61cdedae459a77e1cf4d029592579f8224cecd61f5e99915beb744727f3b4d02cbf1cabccdbe1b515b15fd5c6578e4b2cb6447543cb963d1a9153542d713a899b7d2d28ecefd93bd5c298e71ffcf99213933ebd64f67a77edb99cb3ff6c419fd6748a5bf2faf328f5ff66e199b959eb7)
(br 135
(pk 9 32 0x3931ad368c7d63d1e206a13ffd6dd3257148a12a10fc5db447bddc54a9560e6368dc6af43f8f52aeeb9cb15eb725923ddcf4d74f5db9a5f38d447258716adf961cbe2377718956f0ca2362dd14dbc51f8b7b6259a3913ecffa85ae8154b8ae34a35d5e85dedf15b6dd3cbe5f91a4ab24f16eae0bcb786442ca786c8a4b252a3f02457811cb8f4b25921f8bcb71678a4520cf35c1d7668b22e1e9cfd113bebdc6af47f0d6cbeca3219ef0b73b8ae4a4f3539afaa2b6e297cf22dc945b9e8481d3716e17cd26a8d39939dbf61caee1cdd3333bd6dafaf22afa5f971cf79deb232ec1684adc0e9b95daeef7940a5a5cc61732a78cea8971168c94a6dd30bada540e74d96491ada49597fcbe76451977c1836bbb46e29e44d892574e4a597d74bf3b228ca5d0d7bce16424522dc9c8a35eb9cb5b4a92b550dff92e9b8a1b753c97dde33e5f5e9ceb95177aa5ff17ed937692ac64b5eb0adbfe249bc5f607f2cf95bb54ed34a968a56c964b8dd3715deea1b2f8eeed0e5c35e6371ad1e5f3b4371b252d2fce31e595ea54956deee9aec90b86dd50cbeca3b833bc3fff9d996b)
(br 103
(pk 4 8 0x239a32997796e8672d61f)
(br 90
(pk 7 20 0x1e44db69ea7a68ee15aaaa92fb779dfbed726a7d102f9eca0142be5f3a3bf5a9db79335dc97d964ca5676aa5c64779e22cc2c9294eeee3965ad94b86c64924a32973588c93348bb53c49de2e4357)
(pk 9 30 0x2f794d416561190b97cb2e309dbe437374832cffbb3095dff6f90ed9d846d60cabcd1f85dc626db5fef36486ca6bd500f6d44e4c6ea86c2972a15de6df6cf782afadaeead94341ae8735f4f31a4ed2695cef768d3bcfe571f01bd5f723b8af96c9c6f4d6e2dfa8b73f16ebe23987df16ee7c250cfef338dcf936ea4b3f518b72fa537dcfd112c8b0aeb936f7851f787c7a3f334712c309137dbcf82db36845cb184ebadf336c92ad9aa96c205999ce61a9d2b3c24b30daeecee2bfe5f6c8ccf3ce4c6ee333896e84cd36a52ddee23b6d722828f5c67ac9cdb84f7593bf9f09331fb1e72a2922edce38c7cd74ddcbd866338d4709db718d999f6bae9fce37ccb7e147385ddde33eec5bc30f5e69563ced344643923eb3fc0b6a98c3fb4c7a59638b1c95ff613b6ca1b69d7e26330ed64d4e69edf5e9afde71a577e6b070b7da3bb6a3422234a7a9d345719d6e8b73a91df0445eb7f13acf0b735feb28066bdd69baeb6e8609d70be58a7435dda9eb6632cb8cd694a2bd139156d4ed74f072db5d2deef33bf7bcfb)))))))))
(br 237
(br 159
(br 135
(pk 8 24 0x255a630d82e658f0853e892896e956e766d372f86e194f82768970ab8af2e3787c8b8c1d256d259fb8d34f4253badb62fa5c1d9e12ba9a7632b6fe195b219fd7ced2a9aef1fd2a7a596dbd6e204b45d3caf138fa1209c3e2769ff3fc2d5b99f0e8758e96a855c67dfcb6b213ed0746ceed7db8be123236e94bf2ad74b285c734174b2fa5cf44559d0bc0b764ba6b0a355b5f78a2432ab7112a46c57efd27786dc65bb8a0d89d7c457aff9bfd641944be95ce22d70706c614b3dc568d2a073b3ba6fb)
(br 126
(br 186
(pk 7 26 0x17a4e6ce18be956d85347e05eee951f99586589a3de1e216f3dd362f79d25ff866ff8a838cbce2f9dee9743cda9fde4b77ba6f3250930e0aa396455738f9744bb43e8128d39a683c9507c791dda69b4c7e456155b3554eb510b7bfb66d0dc3a4fbf495b0e519d3630e1f1e84b1f9fe4f0548a833b5d77ecc3e5f6167f8482bbf8c9633e3432d254d2f49d6cb7de3d51056f)
(pk 9 26 0x128ccdba2e1b1ccc6b36ef3be559fe67fbb2af8cbf284366344785ccfa6fa49a77e1676961ff8855a5c2d3e2556cf175a48f5582cef5d0dd394e4ab70ec5da445ff2c87c146331f7768db07de0bae8d80ac69577bfe83d190e88d9f4c705c3e76cdadc1f3ba55a4ec465d3ea446bfeda81654add4219d1888a3c7cd1b1b8c5476172f7bc2a0e07c34e382a888b9d8302db36cba69e6baa2c232ee418b71507bbdff0f82cc6193bc5c2af89de5482ef7ada41c9523999e548d9538f8101cecca3b83228a5ff3787d8f0d8ef757a699ec254a52dfa60c8fa1b1e654d3b8943c67c605896787a9e8eba15d2075f25ceebd0dbbbcf96e70579877a18661718e64a4b5939dc7bfe4f5f09cc8882a771963c523e650d98f8e5084e67bcc79dcbe1e77b682a3a883ccd9fe5f171d))
(pk 9 25 0x957b43078971c61dddce1ec776a73fe3e91fdc16dd0c9e9648161dd99ea425075792a1f2f86cafd203c09a68ae9a49477baace336925096d173493e88e934280fde16a56173a6e98a4712a247dba9d556bf99a4835b8cdca2de587d6374c0e7fdfa7f2de48b7a11d8cbe58d0eff296f313ed7b1dd1c74921d6dd85ff5b690a4aa53febe3192dddff2f89239351dec1cb70e8497d018b74aef5a1dc72f8c912387dbab65b8ee556d5109252eaf8f9b741138a584a35d511f46986be9e4a255a4197d6eef192496fb44ada2e6bbf4520e61559ca1f6e85c526112a70bc64bbb4970701d6b319a5492ee5f6d3d892dd842a8f1eb8286ef7fc3e7603c72fa68b7323fad1fc9db55d090ca51dc2f18a836c7959ced31fb8d4b610aa8502590b98c5574c3e4977254d1912dd51056f)))
(br 141
(pk 8 23 0x24b2bfe4979096176715dd7ae7cf724bb01ab288d757b347244223ee98922bbb9a5672d36ab09cad8cbbee987c44a35f15c749657f50be725bbb4b2d243a5362ab8a4ac786deebad5515b6fa39bebe3b227519f3b55be395bed2544abee9cdf64d1173e23c0b7511bdcb712dd6155991645af2f30ebaa48295dce9bde0b6df7b555217ba65f43234b747739dc3a419619ab0c91337be9)
(br 153
(br 166
(pk 7 29 0x63c9e7999adcb7ce57b8a44c2a0a1f3599af455ea169dcfb63589fbc729667ce54339f9ee2e7793e5bb823f5b1fc51ee7ffcea44ef09b938b346c6613ae74cb53e8879729eb26bb369b1c950fb5c2eef19f768fc63e67b5e1872d7eb9a95714eb5f5edd1e9cc2f5102ccf87dd4edaee3334b38aee867476fa1889178d)
(pk 9 23 0x5235fb8770ca4bf77ebac32dc6ea2f18c8f71496b20bc3e4c7c84a581672ed2ee2b1e233fa56792668c67ff608e265ad8ec4ebdea9e4f865971c93af140a46235c6952b388f154d6a28e2e7b9a7b9351835fbeae35d323e3c0b0da6a788daa595784c1f7ddd9140b4f2bce4b2969adb9923a6eb659511da799dd27c311e0bca32d263211eac2ae21a5b2ae8f2dfea9a1f7182a5258a4959b02c769ee99ac5a64e7a92dc6a75b5d9a0a09751724a79183e511922a707ee844a4bacd6cf597ea714a54cab6ba33349614e35aa65753cadc72dcf7fc051f4787ee2a4f390f5db097e1f25bfa8adba62ff8c4c1efbad193dcd62e4bdb8cc6be79adec64ae7f5f58547a82bb864478b587c328f990e76c459e86be89c5b59139f8b3c508d278cf7964f1accab8d6ee2c857bef))
(br 165
(br 145
(pk 5 15 0x2d9db9d847ee288c3a963fa0ddd35ee4064ef30525)
(br 166
(pk 9 22 0xe4d31aa9434fa6cf8eb966abddac67c87448cfab25b38bf7bface50b9d57859ce455e633e9ef36df5cdfba47433b2c3892b6eb900cb42b75ae4523fccf8d95e640343a119f7719f5da7793a9af753d4ee31ac13344c44daa7337622f18d71f9d3e49fc6badf08b5b69b7f9d335e9154e5362a9da69574d344635168bce32bddc124a4626de9d353cf3b907b467731dddcb03725de9af4ac3f591d065f3b5d3b8cf6944993e19be4f2694e992918b4c5f276c75df11431371be4ece53de69dc8f6dacea5ab62705092806bb3c6bdbfc3989c98245e99d0a8eba2d73f7ccba365da7254d7a28a7bde779108b7eb3b9eb121553e28fcd5537c5e2de7053e5984d9f098df7e1e575c9cadf1cafc727eb9a880d6786b838e470a3a73e09f36cd74b764f863b1f3a72a135b74ffe0f424cddf947061f4aed0cfcd3561935ac6b22265a63fc75fe8f)
(pk 9 32 0x94717fa899b4365b725f99f0d8165f05f8f2d6b08b33925da6fd4920e2fa4d588fd7672da6e5196a372ff7e75107d5b52cb36b6e7e2337393751adef8eaafa112dafcc41ed03518d9b1ee988b3fc79b6df3f97fdcda2c3c19d9641529ef345f5e886f7794b17b9c9a3403c75b21a543fb451b95c67626d74b3f8fa126363c975412461ae88ea79240e35e58d6e63a8494be05ea9e1ccb4f2d7582a702db43278cfdd36e8e47ffe7dc0e4aebb423b597c9f7505b54e66b66d9a4ae514fc681657b9e74864b03c76d17d3cd78288c4deb2d0a63895d2eb0b1365a7b8d9093713f984219fac0eef10bc27a23bc449342568cc257ad1bf5aea3f751e08c72f952639207330508cd3aa5e308b8dd79cea753a893f99afa5bb151349acfdd1c4641a3cb16f144b9a5f5d3f19b947a4d3c8fdfaa235db0774c35cde313199fdc6969cdd935b3aa4a37ace269e365bdb8b44c3679396d038e8ec9bc7ce3c8edb7049ed3db8a59825e6596a0b9c57ce64773d10fdcf52190d98577)))
(br 174
(pk 8 32 0x7987e144e1755914aaf36f9fd4fde76bad71732fc25bf35a4feeb1affe0b9363c59e71e85ee336adc5b8f9b709a5b3bcdcebd03aadbe963eb5c0ab5e6a0dbe238116eb22036c552dc52d71f26f1a9cdbb18e75713b8c479deb7ba5bc24a87f68f4c8143f5bd432e70558e88d6e374d1b8656e3b59751185ec21f135f0736fb69fd2e26a71afa9df2c59830ab1ef91ea482ba65f31b91d35581d42ea519da6a73199439b0b7d6c2f73a7ffbc53b5eecf5adb6cbb93ff34e9b6af8ed61c767b3c2669e35cea90aba6da3d05517158f3197c7477ad91a5bb7fa0c4ee77fcd617610f8fd2db5dc3)
(br 180
(br 161
(pk 8 33 0x3b31a4999c15b7f95f47ecdbfe57a84108b96fb47d23c746e742d341fc47c20fdf6bb8ec67b4fe1d0908e9512d4b75f16fc51f1f372906ca7b824a7a824b3a4e1f2d68cfea23f722d7cdb0fc14124ebd43392e3e14af85e14912dcb40df9d6ccad63b320ff6b9c7214dab709b7774785e6bc3fff936d9f2ecb5a332a73190fc11982f35f0483b77e96e8641295f483ce7ade466867096d271042fda3f7142883b7d719bf83a5ba0dce39ab35e674efcc791f89cfe661d72cb0ecfef3960047d16f34abd77b9fd2e5fb325b6bc882cd68bf46e8520bc5775b30a7a866095744fe4d3bb6d7072e9eb83c609a460cbe2fed71865dbcc3a4e6510704e4f2a239945dc9097cf2db9d8aada821ccca6ba8b3fd3620c88463eafa9e190edcf)
(pk 9 30 0x1fc17f7359caffa9c0e446b1acfcf2a264112df4a0a9c2f61490baef982f4b6ff539179c14d2cc272a53f3a26c336c66ee4b272bb6b7aa20caba0ee9ae832a92d46a73181cef926bcb8679c2950b312d981ddc575f07e4c07a244291ac4db06526e4fe92669503bbc52392bdb0cb25dcbea7f5828d1b327dfaf8829eb5b0777ad01dff32a788fa96322dd7ddcd01c0aee3a3f5b5509dc15ae31edd74b739038d6466ba87769ee326d36a5b6f2446d095eff8fae9898b7ba6515c8cf3095d19edf7510d6b77f20ccc1c3392575a3b9b4b7db96ad8518dd8b716e7f3181c461734caf3202b96d53bcc8cd02fe4136eedb0c8232226554a788fabd228aa5f2dc9a7726ef0e81d740b0bd85d78c1ccef322498d42ae519fc0e336cd6816ef0c6cfdda496e9b095ddea3d5dcbeaf84dbd6e9a5aeb5d55512576e8a4a98d7a75b5c4a99dba8ae938b44e7f5b36895381da4a32fbab912ecde6a72289cbeef1d39d511ddb13c315d9b2fa6e1d22aadae4bed751969c0ef7190bd7d395c65ac27f333b233c3910fdc8994d6ef1dddade91f))
(pk 0 0 0x0)))))))
(br 182
(br 159
(pk 8 28 0x30b5dab408737c4b5254ecda847d6d426c6a6975c6a9b548541f5f0c8ccecbde0674be32990f954261b154caba32ef20d7fe45f07ccf14950735f07b543ee2ed36899a5dc140ea76b89b6cde6541f780b34fc6fc2378a6f45a5fa25d3b93956d7130f84e8ad990cb6ad998fdd32fb0828883c4a8f254ef4ab2adb8d4373adaf90e62aba66919770d33bab386533c520669ebd720c482457cc1f1f84de1079291505de5bb64555ecb3cd5221f9c1c715680ad0778f1834a87dc6adb36b81eb729b3792a9c2483164fe58ee478671cc5bb7f4432839a61e9bb)
(br 153
(pk 7 23 0x238a6c555b9cad93471487b0c794d095a270aaccd90a2da23b1341bb8c6a8dd77fb9f20a9551154eed94e6567471174fa9ee15d51d60f36559f2c7be358aa1f3bb8d75de8e65a30cab65f91a9a4cb446baef5926867bccc7ac2a70bd9b1656e8e3376e326b189ba366dfb9fe471977572599a8ada5)
(pk 9 32 0x779a073a6631fbe28103aaad7161edbafcae686ff994df2d99259ee9657038b732da97fe506126617d984ad16e66bf01f8c72466845eeca0e6ec5f95d6cebf8aaa0081dfad7696173466b575731365b5f6e378ba7ee651cf57734ffc836f9981d032a6c9dc31c9ac20edfb96d4b4cf5b957b2dff02af9041c22553ccc84683a5c71c547b8d331ad8ab9d3581f543e1905f5bdfa40e35b19dfb246998f542a749617532b9d0f935da8a5a19ca52d96bccec4e1b1e8fcc657516b998ca8d0f84a5a6ef7112dc227fd6ecda9cb4acee748d72d947591c536e1334cd0ceda9b7633bb7c64545f192295055db085a9584ece4ee961b752bf78656e19d5437fc09259286ffb55ee5baf465d42a4c4a3e2df676874358d6eee9b4a5c0b6585ff32adb54ff90334ee12653224cd432f915ff8e47da85b5fef4a69ea5b7277b7c7cef2d33b8496e9aea4719619639d97634eca69adce5b910f)))
(br 77
(br 159
(pk 7 22 0xe75041eccbb356ddcb725515eb088742ef15edb08169c2f1e83d7c9a77a1bd97b757c36d7da20b32561e32db78ee86f71c49776974cfe0e71d7a4b2c073b953a5dadd6ebed1b6483776b87471cbca92e081527f325568be7d0bfed28557ffbd7d29ccf084e6f7fc7f8ef8a5556059dc3ad75f5c70c952da24abb0fa4ba49736aec1c77f14eedcf)
(br 145
(pk 7 25 0x5d7b9ac7297c5b85cfbda683f62ab493de6e4da6fcf715aef2614fe31dbba69947e4b3cb0b8abd6d263667b09dc7e2aaf5bc77821b3ffb29a962aa567b8d5386cd677752783afa26651f96e6f616d5737c3c9a6f405ce897db5cdf7bea837fc5a0f7ff8a41c34f1073ddc9b7b6c2a52ed32bfec2eadf3785)
(br 166
(pk 9 32 0xda8e2d6855e7bd91cd9b7571a836f87d6f3a7356dc57fda4ca71b1cec81da2a6c91f9d770dfb24784c6f41fb1b364e43c43154f484cdff33e770d90f64de5aae1dabc9fb3aa1dd5e1b8d40f1c8e5beb60fe9a0cd767ccc26eeda5793e07e649b28311c289f1205aab915eec2d578dbcc8e7779ae8489ff74b93df8f7831fa85c57fdbeda0f4d7b3b7502b420f7557b49d46ceaca44128327b7898548c9ee9bcc520a9a43666bb0b7d34b415ee0cae127740af934b41e6f3cca904fe127b0aa5c9d444b97edbcd2686741b09ecde97433a8b3258509db20ee6952d7fc7699ddd815e3748579a7b777fd0ce6fd926af85fea0f2247418d92d377dac13bd6fb0bcd065ae309bbaea3a782b692c3c83d94a9d97d6433e837147d6abdba6729dcf335b1188f6f94d82a57715d36aaf8284e68e6546f597fc7cf57b53dd26b29b43cb637acb5a5)
(br 173
(pk 7 23 0x7b071ebcaf18c9a026d75c46bada831ee2abf38f6ed33482db1cf30a7b863b6f25f6584f616fbea12974084dd338fd90e0ce9a1f5473de8c5449e2b790cdfb237bb9e71a5f74caf0eb0bdbcdd50cae761e3dfd9ee4fea24b2098e396f1559eae6dc2498cf5c670cf6379f9e8cc741533d209fab4bf8ab6b0f5f4120fc27bb0877f42735fe63783c2cb)
(pk 9 32 0x7b83378ef55a374d9feb6ff86c777648efcc0b4a8a36b02c3409ee1e7c564daaf0898dbe9ae36505e6f2324bf8961b61f713b6e6122e35d1fb6a193248de2f33571699838447436fcfb74c154ff714f6e55ea0a55756cedbe7bb2a8417bd878dfb2059edb46c6f7f1e5ee4c0f57ea03d64db34ae0725f54a0cb343dff3fba9363a188b0a0c0bdadaa127ff62c8e81eaebe7bbe24af35b3b318889e94f34a49ca1d02dbe7f7b97db47e66769527c37fc92969eb6723ff65d652eb790d2cd6155bccad273d49a1437bdcf7b97db5c6bfe1d39133ab6195c12442996df0b6685178bd19f54849f758a40ed73fbf5c614af448cd6915e60b1c4b6b336e4ca6f1fe9d6cec9f0c9f749b7a232b93749be9709435f4cc7e0a5f4d8e7b3dcf394a3dcbf3da4e655464d1fd1acb154072703b2fa93594e51f914ea15c65b0400f17b96747f4cfc8fd40ee3153ed2ef35d4abfee52b38e45e139105e7ff49bc95d936f417af974aa3b29259fe19c6073b752b9317d0d2ebd5d1166394337db1020ef77501f8cf9147c9395c607a16f9da39d5be66be15eae396f4b3daf15)))))
(br 92
(br 180
(pk 8 23 0x21b6a6899e42f77b6ee70513b34b83a140ad3ff1fc88163509f6e0edeb9cbf309d65321118fe34c8519d859b6640702da8a41cef05b6fd07d630fae8353468d9e91107d040efe32260ff7bf4fd68dbc1f72b492da7624f75d4b4d02c65b503b4a85afbe335b25e96116c3538b57e7b12ba8e77dea8c395af61f5d136d2ecf4a3f96aa57323894a9cede9bfb723856136a7c123b904d389fbf74bd73afce76b8e8ec4f0c763f2fa3a0921ba2ab68891ca19e97f92869e967d475834ab9a451319cf035342a58eb1209c2039919f50375548863661f0684ad3a82a7b926bf52ee89f19db0903e957)
(br 192
(pk 8 26 0x3cf537bfe6350b9d2527b909142ee6b9a779f41dfdf5d902c13f9254685bec3c92ca75236a446912e9ca79f35665417187aa32b8a5420586e38f9924f4a25758de8d739fc9a24d64fd91107c086f6dd3c0b577b3f91b54771de79ee38e90677a531b0af5aa652b89b9c1c725b4def3c96a63548f4469e860711473add3fe9005e986ef2041d24a91203e6c954e6f4712bb24dd0d)
(br 96
(pk 7 16 0x2da191445a72b9bf3cb613f73be7a1b4f7e2bade113ed5253fdd471bda434a7434b9e8f7255a90bab49269d750d6beda446a70ea3a1a7aebdc4f5a9f0378ceeef73afc57bd)
(pk 9 24 0x25d24fa6b69b4351c0dff40b7c8b521073f88c12ee691b121d374e99bdf3ee46737f517f364b25d50d129317e444b34de3b06c924cf12f18fee44606847a5e70991fe1a0e1adbd752c1e379adcf1db4e79a9fee2d0cb7b4b6924fc6f4b0a1d671ac6dc7de4d37bb93c37cf2fda761dceda32c71107f51fc4bd4393bb7a68992952fe0d2f448629b0f75054f2413c66abae998b67412f703ba9bd9b2577fb2b9ec6552f7436d1bfed2c0b07bd3c44ab8e36fb434b8886d1d7bce2b3868b61aba769a9e72696b3ba488a3ab80a92ae06d4a388849d9dc3aeaf77b0f105296daf4b095e987248c98c45d4ee9e1b7bbd9e76455f79da9c7d2d038775a0154888af1c2432cc5097225ea233bcef3dee07bcd9d1ce479dce53ac7e9715c7dd52cf7125b2bb5e3bbbdb536096dce01289393278c8e52bd98d451d7a237b9dc4d06c355c942f2abee273adaf1dc4b7f7e559e5b25f0db688a3ae89a4a54ee12bbd53a5b4f28e15c352e6b3cc903c8956124c13b3df86fa8adefc44e4cd752daf3480c1cd2fe136487fb8a9f70683668fddd7bf3df55bcab379ac95becdb47ec7a8d))))
(br 47
(br 159
(pk 8 25 0x1840e45114ab54b36fc6b15da8ba65f13c77989af4bdba039f4864d83dde1de5caa0e694d90f5f6d841fff97d7a6f23522af52f2a4703912f49cc8862aef0a3bfb09c1bef07a49dd5286f35d7b0e6594715d7f68ae41db3b2f889b265b52aa99a2bc90e8cb71de4a69ef0806c269478321ecaf495b6585f2709ddced37b6c85ebeb0a0894f486b52e66ef1909ccffeb603bb1d90f697e546f4b4b998b56b93f1cf)
(br 180
(pk 9 28 0x865bbfee9b08aa115d73ed2adf508457d4ebd37dd9d60c3943f70905539db78b79717fbc05f76c5b8489dbe0aef4bb69298d756dd3325737c1c3249f6ee7b2fd6cccbeda98c329446772f649c624975d5a2d0a25284cab84c8824bacf6894cc1c97133caf56d75b75e68e6084506c2d2c96ec18b6fc799aaa9e6795d2fb93e4292cc7ecea32553e46452660a9741c117b35be63da1a67bd410739c27dad55557d4b9ca759e5bfdecec8adf412dfd1cdb8e47113b9154e5184f0dae970e81cfe13f180e4a5714e1559684e73d4f3da6f0a43ae3076588b30b55daef24d7b3b1113b5c4877477b23c3f9b65f48e4e29df9e11413a8e48ba6c692e394613b5f55565a4a1f146275709baa5d053c493d99de86b7e9f6cba4bf7ef86612da92a59169ff342dd3cc9d9763a684a5bc93c86c695c90f9bfe12b6ee4b430391f7c2e9)
(br 141
(pk 7 17 0xeb2ce65c72b382b09848b4bbc79cbe725b32397ed2e732bbd8556867df51095ddb5e9a4b6ec5b916b84ba9dc22599612efbcba64b8e167df69937c8eededd3435f08f7fa5d4fee578f224524a616f7ba25765df6335ba557a6ff78f3ae2fe5cd)
(br 153
(pk 8 27 0x7e7928c9f2d5aee354effae686bea5d8414950d9460ac2f64d1286b9db2eb31111b9911df1942f3592b5cb796779dba6ffcf0a377fb92e9a0b6c64af6aba8e55ceab709c27839f858b6881974737d62829fd5504aaa27056bdecb5335b2dd3ca38e27b18af2c5732e9a0c6bdfdff772ea355f556ef193ac6fbacb555b6c27ff5cf24d6b9165c6be5946e66f91fd04fddc6eac25730adcf7324a3b0905b6864316e373d44f49a2fe6e22efbd)
(br 165
(pk 8 26 0xec3d1cbbcb3acf1c9f421cbf79b8ee33e23072477071dcc3883b7fce5f01deec627b7e3f054abfee9b6544ecbeda220bc1caf5b6b0469cee76ba5fcd05cdaddfdccce76b626074d112fd372312fa95e263e87ce40eb6a2f33f9c623063a23446f54a23b9e5a78fa5788c3a073956f54da0f4af03874fe2f8ed7611fa8a7adef9f23af3c37ebc8fe5f6def0fefd96e71ebccd71d513339f1211835b25fe26ce75d4191b3446ef8dbefaa2cb552a8c965df361515b13dafd71dd9848988305999cbe468fa67fa8bed54a3f6592f4caabf4954ec25a93ea2d76d5cde472e9ca92d069edf253cbfea21b74cf496dad91fa892dc9ca4a773b82b7)
(pk 8 30 0x6ca0c0b7b86cd6b639f7a88aa326531946e70574c7e7715c136c31ad4aba51452dfba0235e7ea79a5127939517aa29b9467712ad9e6516cd4b9df7d228fc149ad63bf771ae42d4d5b334b28c1ce7a5d205e5f755e96e729666c295b4db010dbdd453c7e775f89e25d263404c99ba6f74dca31f9dc74262dadd4e779fff15d424425cb5dee5cf8f5379ed528d2ae371aff88f74c0b0d98dee46b9cca6b0aaee22670cdf6d7187575d50ce2a8161b39334b1fa898d0dee771109c91f47))))))
(br 212
(br 120
(pk 7 23 0xf9263576c94528fcb56c0b1657c8faa03cec4e4ed03708b2e4579e73e3ff2421570996a32963dab0fbb82fc702cc6ae26d53935c313d6f79ce2ca7c9119dd05fa90b551ee84c1fae5e86669de1e8622129e55869dc0d5b4d1e88aa4873cc6778103e3e93bc444a27a502693d2d3912cf29ce59606c76b8e9423d12e9114f477f12bbcee46fb)
(br 96
(pk 8 20 0x1aab74f06a6966a4a9126c9196e9c86d62dd49ec8c749e2306801594a3ac95388cace1d333aa4a94bdf8b72c84a559b6d4bd4a32de2512901c927ed8888d4eb53dc730a196df15a25a27e869ee5417ef9c601119fb2c6b666f1ddecb54d4f3d2544afcb984cb9a505fd57b6d844a3a37cbb9f097ab9f095f91e1948b7191198ce53cee8e454d53999ac9fd4fdf63da56f2dba3bd7c1e7706a388aa4c62322a78981e365d9082e9185284cf8bbdb23526c4b0cc28a06eb77d16c99f96cec96e67e965a323c45d925919479cb61e73ae65b74ba9efd14a3a6e4f9d64e078509f06d688f694d73b6dfa274cebaa5af5ced9ef57)
(br 204
(pk 7 22 0xdaf681774302dd32b381c47a0db25f19268487b4b54e74a0fe6a5895644c4bed062c8f8ffae73de1cc9224aa0da34920f48aebe860eb4bb924496ea5ec343bb6cb549944542df5b0f8164a5fea494b03a0c46d206a3bd538c8f3daf9efabbce444f217fbd2cf)
(br 228
(pk 9 25 0x3a9ddeea06d4826b51694a512d55a497735aa9c81293bc29996f8a54c671ce6dbeeab712117ab8b716ab49f5116a24d50ff29eaa0de95f9de0775694f136deac1484b7caeb76933559180d2dddea7dbbf9f24ad2ef119fc4b55756dc49254fa850d54eea06efeb798a5540e5bb49dec2d29026fda8b5243fc8fd4fe8d09c5fdb5133693fbb82d5a81f554a2507739fcf226548d83ede4087f88cd3c64d4711b8c3665db9b7ea9b9d41a2903c93b84c3e8eef2886802660f3786da41bea7e9df01c927bcadf61c666f2d21ac90a44e66ef135748ef1593fdd168944b018b582cdaddfac2ccdd59aa80c48abef0746716a92594dee8b7ea257f8ff278956e5f35b65565fa9fa87cb25fa9d1c452d0402d235e246bcde14221e02a598a5bdf33511dbbc153d34452d0d5241a2a76faf45e778988a3b7f9c5d57515b093b4a82921261a414aba817481a6f66ee29d5c9f3362457d1bab481d216fcdc230392a78aeb4d9ea574b6660a8cedf54adc0557ea25d21bc2fbf0efd4ef4a0dd7)
(br 240
(pk 9 26 0x11e4b92d80cd66332a33ae852b247ab248db6a6af78cb3624a57ea338388eb7038f48c0b01c7471a7d0752e93546483079b8463d6d2dc450df22df36da8941d3726f38346b8e635d810f465a40e6f13397ecd8b52aebf824fd2dd3eee7b25ea0c6b26f08da714874eb131da62de05c6aff324dbde1be3bda540bd9da4ab071260db4ee5f23aa6048e0b1120c1c8fa4345bf4c7f06e6c648e54cd7b0e8c84c1d19da5ac03a39256ee41a5f34b191ddd746594a2117241fb75695d318b52613076c8cf383e6f15e48488dde63193bc75b523e90389f3e41d758cb6e078d47cd556457fadc0eb501f9d1107c44f437543206b49a7377a4fe748107052d757b01e48b73d196a4e9b4fe8761a5ba7bdea8b723034e5ef687d3940a4baa34bd28f07f968256ab2235ecdec695de25eaac068964addeab97a24124c4aa672493fc926395198e8ae9352255a249329d9b6d36868c8740d0711e5f959d5e08be2fa5d2ea07a781435a5bfb213f64d34ac937810e936a5b277117b337d4eb1c932ad64088f02d79da646894731954a55bc574aaa5ec6fbf)
(pk 7 19 0x2fa896055666dba5ef4db612e7068960dbe11b3bd39fd97ab74e0fc375a491b0bf2493b3ca94e955e8e826bd92d9cd7ba8b70f2d6f5ed24ff1b56495cd98c2f7b73a3d480e25320692cf24dd21abb91d0d56e3ba70d897a953a4e72dfde1635b46c2c0b1299393ba389fe83098db3d1c1a1f5709899227d68d7ec5b93fdf511c3d3cee232df4c1))))))
(br 62
(br 159
(pk 8 19 0x9e4354a391e896f24a23a40874c8a31d35def3193b7f05e7583956b29753925021d6d4184f3ded520f27c327de84fde36512f5454ef31e82aba50de523ac9968487f350676f37b6d05b64b998deb709d7338e9ed70bc8fe6a2ab17d8592a85aedac92c8aed79fcc2d56a74b9ffe714990a6d902bf38ff492b4ef743e96c7eed56812078c2a931fd56a3c55c7a9098d92a43819e2b97a33744c7d0faecf3136a81f0b0daa594969e3a0a099c16d89dae073fa5f7e9)
(br 180
(pk 9 25 0x4d3c642f1fa6b9c45ee06eea24132108ad50c2751eab09f76d3e3d4f74ab78cb8cf8915e9d679d77c2927279d6ae098e5e8eb4db7fa433dcfdfe1466bc4a2aad8c5b26aa8c67e4527cf74e28dce0ff1b4e557a75a3dbf4ce937bd217f169ececee5f4f4f14081bed64a84648fb4464f4be61870fca1f95715e187cf9437c469947ee7bafc579704d3826d97a2cedba9c649f48568f6f558aeb6943a07750fc2dd28481fe5d5681d3f197bad81dd44efe3f47f1d6d56635f11312e4e6bbc3a0701ddc3e4a3e6db6ede7bbfb2b9049469704db0e9fc8ae3039e7beab6df5cb65b759ee18eb576169727d3b5d1c9f7adfe452dd997d3bf179d5d65a88cb69f1de79bf33a6dd288ece9c67ae35edb938ccb6427b8a375b5dfc5ba485faa7389daa17ab9fbb4271cecc27f3dba19aafeffaddedd1d49c25ae6663477ab0ebdcfd09badaefe7e91e247556c7736fd4e679777cf32d3fa3536f6daa0711f784e25f30fa584b5c7e4516edc0bd6ad4fdab0ebce9)
(br 141
(pk 8 18 0x16c7a52f36bf39c87ccd6deee9b5140bca4af0ebe2b65fbac6f9e79dae3d191af5a97ab02adf79eedf2dc252ebd16e452c6754e7c203dfd5f6ef51935deace2a55e5674a96eab0f8e495ce8697dfa43219dbb24d7b77124b66ad9ff2dd6472248f2c59cd9c6bb0ca5164743e1b1137ced377915ae4a721f4b4311d277a3f56b052b76c97c8aef251cacb49df34365bba250fed346d2243a14f557)
(br 153
(pk 7 26 0x18fabb515d5e9c9e4ea45c6499643260bcf72a9918c8cf74aac9c681571ca5049464b8db72bcd4f1eed7927a9ee148e7ccf5728fe89b1da7db3f5fc65dcf72c9ca433b9e2705331cc720dddbe5e85e72cb0954744270df1b5d6e536e7ddb72fd9b6d5a3118efa929fdedaa1f955ae1fb6d94b6f9ee65c65e938336d5cbd1b2d85ef)
(pk 9 30 0x23d74b20bcfdcee9928fa8724775baf49ad7b64cabffadfbb8aa2e35d2dc150ce66df437566c0b0d9db593d7cb65b73eb728d4e077b994d79a25793ddd4fd563ca68bc9bce7b965ac15c93cc93f65aa04ee5281daef89acf8bbbdc360598dff6a96465b3b4da3e4d4689a329748ed2cefd6cd3e65ea9c8a80cf26839a5fc8ce3e2dd647fd7718b7a4e522afada276fad4a4d772d850df78b29e451c866b35f699bea1362496db1e23e895da1b2fb338ead6e439eafe0e596e746b6f3e6a8cce8d9cd6c2fb339cadb8d9a51231f239d6b92059d5ccb3de6ada737737dd49cdbecc1cda4b77228e96d56d70d87dd4991c27d6792dce2df8ad88c3ad71ebf5e4ea6d46a507cfd96514fa0d4e2dba666aa50aa02c9f51add46cbbae02d3ce48dcdadc7702cdf5f2d050df7fb)))))
(br 180
(pk 8 23 0x1aed2c6aebda795dbe53b33c89cb56c3f4840e4aa70bfbf07cd7964be62923aaadf5d2518fdad4b64a630a3ca68d3253789cd77f7b4f725b3db583f51ef705861fd393c455c837fdec343b868f96f7c3277652595c44b5de4b34d2576ce7bda329eefe235e12f3433f9465aa9d84f35f956f32909c230df22971f387e291d0a77c834f21e16614a1dbbd01434be9e7939131dc653f686754b711a87ecd2d61e74a7bb18e6ca8ae13916fa5dd49f39c5ec27cdb2dafcea61aabf96c74b6d75196ee655514b7f4653b1dc716854d0bc3e453bfef18cee324605c222ebbfe4b999943eefe18464796ef194d2dd23adedee86d7167358c8aad2b713e8455196b86c1)
(br 174
(pk 7 22 0xf778345bfb1552e5ddabeea6f17c3ad1b8a837fc5f0d74c3efb9e77ad8995ee9a5d2c3e6b6d34bb37a6a7a0cc833de9e5b91935062fcf6ba5baf3a5b79b6a89e6ed7314a0d0dedb5468b7b988dd56ba97fbdd315e58c2d6ef8bb35e5cda7ae7cdaa322cf1651a1f11ba46f651d8782977db9dc9ec1d5963)
(br 192
(pk 8 25 0x468f2be2fbb9ac239b0d8ee5b894f1198fda049eaea11915cb79a6516e57591381359dbd8a4c60dc7792ab38f6a2fe9c930c8d28447deba3ba7906b774da3ea4f74cfa6f996f065bf54ef23542d51f3efaa041c63131d6901d0677e77e7dd243b68096e5b1f27b316eec24262ac91dcd16edeba1a3362259813bf6a515a1f0896e904a5ea8f2e7cfa328e91c1bf7d46b66690d0f)
(pk 9 27 0x10e04f6d22599ef1ded686be3ea8444c61dfba37e28e9e2d5b985eb9a47c5f0707c99edef061dfe94f53b6be40eaee7d1cec1f4749b46ba5bbd86c3463616a16f4f8fad74b7b87d1f41e253637919ef060f97e845fdab4647fa0506f7072057446df1937ec81a1e7bb67e21f5c56ca5b5db512477b1d00e1a5b81aa308dbd5c9e4f3e899e446f777e93d8cf98b72fa1a965ee37f7b59eec7aa1458d0d379abee18a9a379f4f79b04be246b19abb384dcaeb4bf8da86bf6c67b6c95406ae4727d0f9940f33f15d0da84ecde7c5b33da3206396fd4b64d72e98eeda7266b6099ae326af9aa0e37ef9de12f3ecba63439e1afbd5cb6ca7b2dbb9946f769a5f8e234efce778e9567c7da3a5cae9ebd224a99506e2b654eda77154bee9aeadc37cb32bbcb74d5916424515a35ee7ddb47fef0e81cf72cadcbde70b7865722328f3ecafd4599e4192e7969964db96cd1647483865bbb933a6f89acca6de684bfe5d591da70ce98e8ca443ea58ee555b878ae330fa0fbf4b6b9dfb08923ad4575901c74812df315dbcfe1f4be44b715ee86c9))))))))))))
(br 77
(br 227
(br 159
(br 134
(pk 7 28 0x411158e49ed5d376902caf6aa0506228e73b0d4e7fc290d8892b42ec785534fa6566514dbd3f93ccf09b7bca24c7fe7ef90c2a0a9e26315aefb61859854dc2e10b1e296ddfb550c5df6da5ae4555a9c2e3f336f9fc7a765971a5)
(pk 9 30 0x3f40fc27a8120307850f44eaa4b9e10892f72c4c9c3f059a136f05326d97b44c2b4e74550e695bfed917f8c3d864362b6653dbff759ab9db5c7d31e6d620f0a8fcbea73a7b62c7ed937a56657fda30abbcbea7515715ee9752b51171e9deb219ed27368f4525931de8925cc9e7854be174d2cbbdb47a4cb7be437618e4be2816a9bd52a2ef0a8730b9d8ce0cc41e5f961f9678d28434abe9a0a9598816d93daf52ca3d329b7fc7e5f6fb8a9a0a638f18b7d7a5f33650be2ad902fbcda1e63c0b2bd45ec7a0f1fa0dd8caef172e65f6b83d2b511fbfe1dcb66332913f74cabd715bf1c3781f1e0cca255f6cac91deccc2a47176bb8abd6f8fcc5b2ff994aac3614d07ad912d89816ffba6ba07ed27bb2ee3c6f0dc5b1c22db4e6ceb85c815f1f46d6e131bc2705d9edcabffc938d0bdd15cf5eda7638c9c583c17c20aece482c32fc9a176d1ea2c15e6769eb5aeb9bb87e5b83dde572e64b7f276135c2916447ff31ca0b6cef2571ad4c2b4a25b56df1d90d95996c7ec37a77814faf33f9beb4ecccf4e74bacc4d9ce8abcd550786e3e9))
(br 145
(pk 9 27 0x1db19e3b4a796fa0c37dad2a5816ea15da1b32a684b59148aa861b05756bb15f27c58fc2779ab934f49abe5bb58fdbe634acca72833fae81c369e86eb6c620a796fa847a75b6e298db436172fa2cd63fd906c4e3d264d26addd4363d3b2cfb9d5b2170d97dee8b3c8f5e65b965dc9a7261df0f2683c2ad9616f936dde83fcbd08955d8476d9b6722b9e5ac5f4f9a077b936f4b51eaacb61e36e2a271fd2cb27bfe140fdfd20f7aae855aa058c7ee8320dfc7efb9e48bae5926af96d692cae4e2dfcc94c43aaffea564a5bbadb8f5edfe5917d6a589f7ca92d17fddaa5b8be94460d93af4593d4d0ff5c3d962516aff9edf6508ed1bcf5e8fa4f720d933bbcc9598c5cb7ae66d4e4e593cd8828ee58af2bcd0d1db9e177195d4e4f272ca51ada33b555522abfef68b4788fa729a96273bfba5ce4b7f7394557fdb75d2545b8a8330a5e78b79af65922b8cd9271db14b5f46375393f1ef2e40e11fa5bbbf96cffb9df6f)
(br 166
(br 174
(pk 7 16 0xc61fb1c9390ced9a5663e5cc7ec8761e26b2a72e89cd2eef8e4fe613f078499a8a84df2e3557fa047742717a65cf64bb2b19b8b2c3b17a845fe66cedd65b651430cc4cdff74d5296479b2bab231fee684fbf3c2d574ec79b6575384aa7da7b7c9a1ed92ced)
(br 164
(pk 7 29 0x2dcd1464edf4f41b1e456bb9039915bd97ba9d2b05cae39923ea85ee9ebeb5658bf37bb8132594af54bdcb0e13ff8736b9bc4f34bf6aa56df6179a0cbed64fba317611aeca9e71c961463b4dab4b666d94b1add8175c7fe30f)
(br 189
(pk 7 22 0x3f617cae9c85544f32dff0edd36f094b915ff26df2589af8ec4e8e5fb9b484c39ec9be14966976a70bb1e0ac4776c6f5a0f1be54b982eee95b8c0b3df484f743d7bffc921e07c7051177c8e7bbf8f5bebf34db0556cd)
(br 171
(pk 5 17 0x274b7fc2b2b7b4193e4bb1f4ca0a174d337a49a1e4b225f13436d)
(br 199
(pk 8 26 0xa3f7692baeb3606a3d3f9dc7d136b64b0a76663ba592c55af344795e71b2ad5476d049bfed95d240b79b5c8376719f87de28459844f52a7f0541324af3fb5e691ce4bf332d936179936e9fc9bc695bd0c3bccc7b3613cb6af424833d97ecfd4ba68285d2f7cf62a8557925c75eb0b8cbf5f4d93f3affc8eccff93c552299b5ef64c0bf99d9e5dc9ad9d255ca23ead04cfed9ef7dbc1e65fb3cc8b4a68cee815f50f)
(pk 9 30 0x9eace2bcfffb6c8e43d42152d82cffea9ed44b9c77502cee2907844fe3d960560f6611e17ffae829258f1ebdc2ed937b0ad816ec8e2b07f2654aa18dab9fccced50afb3b4c87c6b8dff1fb8a0a954bae8ae77119a17055d849f6ed742f44ca331d9ed9d55399ec76cc9b29b24f1a3f19cf19bb95ee2afa97055e9953638ec2acf110357eaf4242ed2729746ae295d34ca0b6c15f0d26d89c15451cee61762fdfc723f3ca2af5c519b0cb2d96b018efc89fc9bbab8acdfa229392c2d54d93caf47634d9f18927163bb0b847bb995ee3fc38d4716592dd94876e47ee288a353ba3f992e6b784422e5a4ee9a8e1f2b17a837efb116b9dd2e9a0ae3409ee66766e5af8969bf2d92289a5a66c3f2ffbdafa7ad9952bbe2fae8e359baa5fb3b3ba5768514f1cc9aee1ddbe0c724483bd0553ceded42d59663cdea1496a9d8e7ffc5204fa1557a9b6cf7b7e45efb695f3293))))))
(br 173
(br 141
(pk 7 26 0x7a3f516b15b7612498f498335e4b9566726524cac67c515fd33f8ffcf8ec5cace2fdac35a4b33fb6ee9b9f2be690cf6662452bea08f385b7da4bf326ab8ec6b9a57cb90429ef16495d799c92e0d45c56dcecfef657ac8f6ed166bd920e9)
(br 135
(pk 8 27 0xf2c6aa867cd3758b391bffe4b9cc66eab0c8b8f11ef16ba2ce652bd06236ddd42a86beda5ccb227d928907165f0da85ce9f179e98c6e99ac46f8bfe1b2f893ede50659763b0c6721b6b93fb0714324af05426e4be247b4632c67556722b91849277ebdf5073e21532a0d9b6457a4b786701fb98ff39e4086e42f73faad19d52e7d023f4cea6e51a88f5fa5771835b5ecd45ff2bb1e484fe4fc112285af199735089fe48df763d465824e320b3b9a044fab89c12a304bf8d79f967048cfdf5c6b3de0c58cdff31aa4ec1ba09fca197b7925fcd1ac3594d8730353bf7e81ac789f3b5233b8f25c6a3333fc9c1e6973da79925f88cca37f4cf7d979a0d0c5c6172cbe654595dff039cbdc7ae30da1a6e9)
(pk 9 30 0x176b2f95efaf5ce6fc9f30ced23f8ccfd5a5e612edd31da0a7ba7b4ca36cf415d2f9d9f31e0d19d09b963b274d35ba6cde6be8cc4f44e3823d792c4fb5398278358726a7a0d5514cb9372ff20e54294aba69ed79740ecbc68ccef76d71ae997ccaea831c6eaceaaf36905ff801defdfa79467f41056dcaf2fcd5d66ea835a6d19678edd35a2faabf2f23c8f31e2c5a6d3d3f8beae055f25f85325afd4ae09149d9365190fda6755a75ba14fb9fd9834c9b9cc793f51410f480db415b5dfa571ef3a7f07106e2a8461c46f796863b7152aff81d0cd33fb9f2d47890de47ea2f32b97edf84acbea14abbcdee178b9cb125f9fcb57544db0d06787ea20967f8daa0adab14946a953a58296bfddb73f97e71b759cdf673a73b2d64794b724b390550da34aa844641c97fcc61b719d8fded31dfe9e4b53c86e7da5cbe1725bdd74fef3d23b59c2139d8f8bb4f4ba8502f70bb309691e82b8a725945ec81db3dbd552cfe12e672cbddf2727bffc97c23b790af3e2c5779dd2d6f)))
(br 180
(br 61
(pk 8 26 0x3dc9b5d5629090bd2b0c444e41ed85227d415c6e999915a78bafb97ec2cb0e952bb8a62dba2c465bccec9af7ba1db8cb453356c9a457cf6b704b6115fdf1ace5ae967f093b2f9be88be2d58bdd43a42fa2c89d68bccd69a0a6203bcdd9fdc679ef8eeea0c700f6cae0ad96f998c72a39179bc66b71e2960e625739b38ea4eb748b49a109c1cc8a2ce46695aa953a82c3393efec31ca88a5c15756d1665621a6953116c9764b4b9963cf)
(br 96
(pk 8 24 0x31b9d8e2613651185ccc83764b95ba631b58c72ad91ada3b9af6036dd2c8adf51239125cacb4cfd87dc24adee7e09c17688a0d2d7c637b85c7ec27595b790193e89152e17a4901ef88d84cdfc4f26dff25dd13d25cda4f722db92c97bf1cd28fff37e54f98b0505f8cdf9e1105a7721cb789316d1a56d9399ed51ec4932f9d85c4675d227ee83985b645b6a584ebe723b45b7be5ff0bb8d29a45675d4f328f5e6ff713bfe8b6c85cf75a2649e36dc629426445a5f11b6255705e9c141a6533894f111a6634fdd776cd)
(br 82
(pk 9 27 0x15c170a7aaae031f48fee6f613a8a42980e88df88396146d39a2b8dfbddb35f8c26492385e2c90ab901ffc46f75a3c7eda6407e624ab09d2477ba7b8caea76d6bb3156257e1073e035a7545a383a79d85c7e5f22f56d3e2ae973dc1dc629e78515f062d749eca4838eba75272399b6b37b73089c450aba097bb7ae112bb97984e66c272b77bed33a89ced2b1fa04d675f62bc74d173272d254575b34f8916628adba45ed15deedba88028b9636e4eb6a37a75054ba8af44e3b660e62e3396de6915cf76cd6d28e1f5df53de68be4617123b3785f8c8e557dc8e666dc1b88f55cf346de572aad1db180721a3d4b774a12ba7c9fc65b2437bdcf4852e5fa80680c8aba3f2f8ce3aac07bd2db92f55c4c00ed3de5b8d4e6ffbf2425cd85cb2d71bcc46dbbf8272297ed7ea13dd07fee834954b6e6f315ae3610dff9872467936d8b5244efe7b8b63e9df)
(pk 9 28 0x1692b08838e44498e22264ae99bd072c23ee479716f99eed9fc1cf7c8e553e2ca11d936a3b1359ee54771c9f3fa5d6a04ded77eb645282722696ba5f9297c7af6d6dcb66644e3df9a1688a5d2ad95b6179fb8512c5b24ae6511b6e0a837ba55b2399b7f675233c7d3604b6a0a8dd676fa0306e5e83bf47e0b2422e489335190845bc220aa2bea08fcc5be5cc25989e59ee61682cdde245a502952720bc712f627eda889c0bedff8941d5c4b12fe0677351e4f746d0ba85764b5cde0dc976e7e9768447481bbdda497778afc8e3b8e0b34f280dd307516c8fd84e4be22336fc095c26d1cbeff9db49ae0c236c9f1dbf9352894524e4f8b0937ad04ee56c29bb6452e0a508f7b516a11a67265631ce8ca1be9ec1650d48c683ef3cd93196b58d6babe4f76391728748df4ba5a7a888c062f9f44d8d6274b88b308893e2bf2d35ebd06ec33aa81657994d680e56203231640a2dcc7eaeb))))
(br 201
(pk 9 32 0x8b025cadd1bdb6f31ea6a9cd6f78b4acb9b1a0cb6485c9ac4b9c316ba47bcf950988dee954adb779aeb94171184e496a9dee972209b15f09a4e5c27050f6486146f273dc14fc869737a689dc65f4a110f0946b26f79a0aea510f1143663598a7c704c6bb981c136b4abaf79abe9e4be0c7fe4cc65f4b91268788a6f8ef30db96f5b662976a88cae4696fcc8ff14aa9c0e22171e96fdcbe0f86310385178feea226f79bdd3cb41e750a07df2784fea872446db8c26ae493d22c933e89e69f525b7f3a85fe239274a8eb3c293d9b7c09c9b664cd1648ce3d5285d42446af17564178b4d6f9fd88efd657a66eaf7070990dbd167e7b8df3d365609516fa56ea837b888e67a19142e66d1b552ba49a7bb481c2eea8b719379b7c8a95b58272205ae61cc7e0a9adf334a914d686be2f4899a6879250dce89b39573714466b6ff03a2d753d34df0f8f37)
(pk 9 23 0x3b35e590e44ffeded95b6d2902c8abaab4b757c4af2ba889b6c31d5e4ae2263615b799fd2e2abfed95f6f8732ca30c444cfe6f627bca8fe0f9a07a5528941cf89cbfec2bada25abc45f12dea09f709fe8f895d05fbd68b540f1ccb4a2297d465483e67f4d1e5398982b3fa55fa3c8a5d838effa815913de698f4a79b61303a3bdc7a7f256d3a86c94da76c158f3852e19efbfec860f0a4d04a541b3d6f94d8424fb5cae7f2572ba664abbd2c5b44a7f75d94912e6fb845a7544b921705319ca5d3492f8b46cda4f3df74c45ef1cf715dcfed2cb7cace4b09d50566add433f8c2f1ea94b68c39bfe95ba631923f714e5be7f6aa51dba65f6c8792dee4cda66d8be2f7336ece4fe5f73ea218b6a1c59ddb3e5c54b262495c4899f8724caf7bad9104eb77fafb0a53727decb609264d291dcb18c7615d409762c7f5b24b67f863afb5792fcc23aa5b4adea3)))))))
(br 247
(br 159
(br 134
(pk 7 27 0x27a395cee4bfcdf1f769df2e831363d615e9850dfc154b9feaa11b67fc7edad974cb706954dc015774d732565ddc0b2354e590b8ee17760acd257ecb6362241c726de88eedee1851e2a28f9ec4951b2b42a45ffef96d9426d2e17af43a221522a2d551f585d332a186d347ef7c6cc5b334ad09fc7aa7f92ab2176f9d92b65517b71a5)
(br 158
(pk 7 21 0x1dcad0cdac5afa1cdff0be84b59e0f0b6795e9a82ba7f5583ddc4adb3424a57f18efcc05e10aaddd47a9b25d2b613f02a7f2d7fc44bf77e1d2cd09751a5a8d37985d7ca2770577b8aca4fdf1699457ef25c29074ff3473c6985462edbf6c4bc1a56774d41052565b83ef3b6fb8cccf4d19dbcdc541aaa2fef8afe307c7)
(br 166
(pk 7 20 0x1de5912897bee9dfc69ff95977cd44176c878bf0c4c5f833b205b49a1e3677cb06d4fec95b79ae79af92903aae99e7ec5f5789527bd12b65647bdb2477d0b5e0cef9650854a14ade379b342373ca244299669a08faf63b9e2f9033cafe745520c7d40f1a2ebcedfb8d0f74cbbff714861372c1f7a3b6527b7b8c5f5dda2fefc7)
(pk 9 29 0x2597dfc156c2d1fc5f428e66771370c44770f3e41616fbd2d2ac8c498623aca27bf8fe2fe31257cc4b2e3ba66cc4beb5268965bbc4eba6f3bd392e364b0d9dc4534f4f69fb4154b8b8ee265954b0b360e63377959f06ba1b68e8483536c233413de7493d33299b4917869ea92cfc3bcb0f2f4ce884ac979d0b54ca4b5929b1e86c45444eaa74d2e693dde1e9a6de779bc66ee9e220acddb2eb8d4317e5ba61b5eed01a86c4d2b09b9e4faa8d30ab6a555fe5d77b68cf8734adb33da3d9cdbaa19a08a44c2a86b25eb3fc552cdc089e3d34d41ad87307bda5469b548b1520dd30ab65aa34d2a958eb465d7b13a59ec5ec2f35b16acaf88627a1a2a7f96d94593d71a502aa5a0e9e786daaa2b65f058f31ea0bebd52a17fd02536a26f71a77198ceab062cb1924b0f32b8e3867b40b7eaf47e0f4337a582bbc10939df4e4da21dfe52fccef419e8bf163b933bcee66ca13995882a631c5d5c77b8d29deb2da17114b02d1c37be3fbb))))
(br 145
(br 155
(pk 8 37 0xbe23284f24f2ee4e5753105d953fdcfa696a26d1abebdc56d799f5fbe17a0a50ec9e5479d755895efb6b8b7d01a84ec4aa2b89569fffe25c2103aba6b7ef4e746cedd7b2b4789e43afaf154bf6d5cd0659b62c76573f8aae298d1784833aecbb9067731a69ddb0ee8b614bdb6ff30a67452e2a1af7feb99157d4d6c9b21492ff929c98c9c5a922712f55a84bab9dcc6eb422aa3c5c54184eb7a712b116e9576539df5c2dcf3420a57f36fb79ff3cb5552453b43117d5ff7f1d9386dbe5ff7)
(pk 9 36 0xb8eedb096eec36e2b36831557d0f5fc1e635d53a1ad9265c2e570eaf9b56c54b67e0aa9604594b933aec836b6a70b81d2fae09ce7f6a67455f6d71fa1a73148f4ca6fec8996e9740fb857da5f2541c58c5c81eee1f89c6b3d7995d164a62171dd6e832f9ccb22c4ef43b8567b6edb21dcfdab2dfff72dc1b6ee32b96e2c772a87fec631cb6f2cf24e3956cf3c525366e8830f7e49bf5b74589c6c975a16f2fcc26b6b262df6f04e95842a5cf643a72b6142fadaadf176d52d5eef32def96e13d91f8aa6503b8c36570518cf4274b57b8a13c596ef45f6c87e905397ff2fed96b1533a30e59695e877312d49f6e8b6d96194fc55392fb6a0cf49403cbb6428145e5a369e8d7933b4ac1e83250bdaef2124b51e3eede6d4a4add8297c6f951bc962c27b717f066df9d404f7f605d73bdb1b72fd398bd2e6f4a994f282273f96efcd))
(br 166
(br 174
(pk 7 23 0x33631da9665055ea5d2b41b65420e6aff3e5d72c5ff0ee6e7e852497b995e1adb8d812e65bd321ffc46e41cdca5cd6f69abecf64b4bb8d5f545b56dcf142fec88cc52b437fce50a2f91f3cf6d6df25b7d06a6c2649db34767a079da565f1c89cf6d59)
(br 164
(pk 7 27 0x134b4d6be04c5ae1213b9a0c35cde75ca356f999b32b5b612f8c6e84ddc6bff8ae579adce8fa9a6550b55ae62df33515b4197d2b2254bb38c29c6c2b98a654231c5cd8b6fb457ad249ac557157a95b088ad9ca5414b6c5b24aed0f)
(br 189
(pk 7 20 0x7f798284b6ee337ba85eff969068896becc0b6c97be690f3a9dbd9103c6c0f669bca24e12c2e51a961dff0f4886c984997734d25edcbf66cb5d41e66da4de5f5b2d57bb8e3659e5ede6a27f74c96836f05719e7be0f0560c7)
(br 171
(pk 4 7 0x1433cde0f3911436d)
(br 199
(pk 7 18 0xc3d6db7d24bef68e9a09daf30025b746fe3269327b7d2e0f1371a6afd7a2feb8ee8e6f02dae1507b7d7a5f9626fb13079bc1723c9161f64f62a792fcb5556c96e45146b2d7d616d6fad9e4b41f4ff364979e49f6bd5397c797bb95096b6867ee3883244de67d27204fd96336f7529239dc1e17e46f7573abd2f9c8de4eda151af27ff)
(pk 9 27 0x3dc0b151ea69ef2e0dc53b3283cdb74cdaa9b2c540b66e36ce0a8b82a88628ed9f2bc837206a6b91714551ced8e1b35dddd44b2fb9409df361de58efee0f616d0d8aad708f53309f2dd473cd943a47ccb5f6a87ecbb2148449ffc0589bce9cec19b7efcf22227ca4b402d5e83ea41c6a2bffff21223f60e6110893a19d857b9eadf38b2dec2e33e0ad0a3b7dd60c67f57e446de952eb552545d4f70c0d4ae567393bb8a579d48bcc2eb31509148f5d5a42e720a7f41613b91d5ea32d7a02af81ce382c19065ff6795f446e677fc0d4ee471b25f8d0561bcd8444273ca33a0aa5b381aa488b917655dcf1d436bb4e49f71ce6c2e13d094d8e4fc57bb9c6919cec0b54f6ba0a86eb2a4dbd055d99764869e9a5732db047cd84cdaaba8eb61e10d6bb275c2653b85d451c237fe0c83223e9ee9e0a77b64195fe49959ef67732bb039c1a8a354753fcca777fc157aed330a9b254fcb7c51dcaf4aaf444f25cdcb8a3f475bf31d93d6b34c23922e35d52a52df2b))))))
(br 173
(br 180
(pk 8 28 0x2ab1dd86f0efb867068150a026b0e6e298d2e3f3f95d7639ed4613c06f35f5160b2c7be2a0a2ce768df6c3377e5190f0cb4bafa3f3184eaa0a7282f32d5bd238d981d84fe86f35b2d3b18c4d2d01a1bcc158407b6db24e74ceace57407d7379420ab62497a49295f714ee33fd54b4e472c10d326d750c95764ad5fd42c3c1aaa33632bc5550b8b1e784e55884af5d1f83f127f1ffdd2b07f2792e30701eaced1c14af2fae8afb7e467068b9257816567433999ced35d29b0bd2b41b8a8edae997cec14532c35e5789b6334b137eaad6cae82bf15c2992daba810b91872b341bf4be175d1194d85ee99db6ad8ceadb3b5f6e2ff480841dee8e7585da53728d9fedb8a4fe5f92b7598fc156cd)
(pk 9 33 0x25b361b766c9b5565a73514113208e82708eb0cf4124641a9b06c4737d936049e1d3b7fdd341d089f24b4bea73b1e95d8535c812daa0d737b2d5ff714bf24eed8c68b8f64c4db8a7f359947e1b1eb8c7b66332971cd5b1f19ab43a33860e0c66b26f9f69a7c91ea295cb31a46c927c1a040b4aba6761f82669e80d68487ff1ad7e1d27ad2f997dc3d4ff320b6eff816070e88d399686d756cec4cae3f4b8b66bccbfb45877fcef4828ae0a6485c275766be82f1ab08f5e4d9cdfa14d5b5c3957ea5673b4d0c6b39964d1b71ba7162b88b35afaab4e63f12962849aba9d84fe1d6dcb9bd83917b2baffb8a5f6d2d054ac969590ae3d7e9af5cdc57989e590cafda765f8e04831bb67d44c7212e39724967ae99b72abd30baac247aa2ae5f8cffe5a2aaaf16364d30a7b95fcc4f8b05508fdff3196a5ccd5579e11da7db12c4cfd2740fbb8a4912e9bfb791c172c8cceee5924ab0353b4d447ef617415bf4e64b76bbef343a7f26abc8fe619cbc23de15730a8f3e4b84a733bda7ba5e95b0f))
(br 180
(br 96
(pk 8 27 0x1345c3599cb5b2482ed18f7ceb2b3ab28ce0cb4eb77dcebc67b6276231b5ca53dd2d0daa7662232ec92575115f38c74175d75573dc632f48dbedee8336749ca26dbe77844595e9ad50674c56c9684e338c73631188b1ce0cebb2092842895bc213952c4534cda6c92d7755f38cde862f1c8e5cdca8fe8f1f6394922768cdfb45a567f0757d2a6cf25c66f4789a650babb3464aa1df044499b34c525a1d0520ef9a6fdc727687a6783f672f7c52faf3e49cbab5db8b2b408aada17e6b58ace66c63b6f19a6b282857ea7fdb826defc6fb3dc4dc186fe8e0341b1258e9b4edc51545262d1ffc834b863199506a17fe2cdf4d228a415ac50ba0ccc897a09da3fcb995cc7)
(br 89
(pk 7 21 0x661226eabebfee32b9fdb2ba2fe96f97659358bcc5f7601e6b8e54b70cf7113dfab790466ec662e076d19856fd35ef36f9e666224514851ef35fc5ac480c38e393687d127f25935b1cc13ecb6444af5475f5bcf92d135cd1cde7631b67f86754a97db2830e828f71e58898b326efcf)
(br 82
(pk 8 20 0x245f6604fbdaba833f8fe9beebe8cf7c9a6fcbbc64d5a4d6d0a11f3045c9fc7d4a9c58b5d3b0ba0cbf840fe48896b7fddbcf60acd8aa95a685ceb75b4dabe767f2b8ec1da5bf6cf88389dc97c47bd96c8c07a1025cc1943be71bf9ef547613b1147b9d27b169fdcc91dbded3d9070fdc763163393dd42fd127f11b79aa39f89115ca141a4b35f50c93e61203baa4db3f9d6ec5cf121795f315f7cc37e140e656927f5718255c275a04bcbb0c4ca5f4b3e8e367829adb52f9ddf37cdf277f2798d7a5558b30d369e6573063b116dc83075d0fd6b8e6c7)
(br 68
(pk 9 23 0x45bdbac9056bd7345ba88fb9ef7c17b60fbd52c96e5bc3a4ba50cfde18cd0ee9ecc3eedf5a26c939250e9362cbac50ced7d6ddfc2fbded3685c4968289d5c2ffbe6cda6f93839ee3f5d0eb0a1ba9eec2feb6076fde9ee2f9cb8a63edaa652b87416394d7b9d8461a540eb7a401c95c939b4496a09b601dcad067405fb3de6dd49504ed7292dfc9713889ef36a1056620fbf72d81d6366bd6ba59fc922574394734af53a82c2afbc584e4a1383ef84dd493eede4adb5dcf1262cd789d016fb6e2bb674b9fb5feabea0a1d690385211ab5a6fdf5ae5f8b534252caf04df4bdd4325bf82ed185b37ddd4bad3061d346137d648f7f9490eb4ba92ff34c0bc8452bd09bea1d7b4c1ce0839b72ddf2422fe0eb8bf20a8faa91a89d75fd9c7)
(pk 8 18 0x1bdd5c6224d5707f34492598282736da54f8a6b13488bb04dc855b716754b053344c6b97efec693f1382695b4d38d7f7c03c496fe79ce6bd459c97c247f86292b8c428ab1c230574456a2237db72234aa56f705558779ec8e60e6be62760cd241d8c44e4077f4acbef35d4bf6135b8622de6394231addf285a31be488c4bb2d20597c265a05bab49478fe92212d5c9d6543b254339cff6b89af5fa97072588a0c7177f495c73cef93cf)))))
(br 155
(pk 0 0 0x0)
(br 201
(pk 8 29 0x6f3974c9f7fd02596dc3ae346a139cd061cb7f55d3acac94150d165f0cef43c8bb9a5cf745813266b497c9244950c141f6c9a050fdf538ccbac504df0f45bcc44e4af1c22c774da5b723b78f2e4228ec5fa2c9491f8a4aeebcc8f04b9db0504c4925bc07c937fbae8b7491f6e079112838c673bc697d882cd18cbf2a113789c313499cab99fde6ba860f3341d91da8bdd077c5e024883d64ed0d1e2a703c31bb29dc9ac55929a3b5ff769039f1393a93845467f0528f1a197d89362c3ccd3dd995f1c1722c483fcc393b6f15e6a567297d4e0f47ba755d319bd24fe7c7dde6b7bf37)
(pk 9 29 0xc476224d757d4b0e6314d0f26ec907ff2685494ac73ee957984cec63ff35bcdbc5b6f8641fcb681c7d37959d527c7dcd7999113153ef35c51cfb9967f3ab112cbe76e2a0db531f895ec66df33a65f4ab46cdab936e9ee0b17f541ffbff709039b7a8d9eeb23ce5a56ffb1da4bdcd6fd3aad1e4a5040eda4b627bcd19ba95d2ee8f30c8697f325cbfbe0b1c4a390947767f690631dd86d7ae2a5d6cbe95ea691df5ba3b5d4ac8a955b926d332cffc4b8497e60b9134a69312d676493ee7516898e65b641417224b9acd97e81f72bc9aaed52c92b781e8e37ed97c9bc530cea1b68cecbe30cb131db12d9215f2d5c7b918308973dacd965744dee6bed883924d9f2970c34f8a40675b7be24cb2b89adea9be570f2ecd1ca5f6a3))))))))
(br 159
(br 126
(br 186
(pk 9 23 0x10e0c77439e4379cb9e6c444dab63f2528e69357c0394fe98f436d254107a6852399b68a8ffcf5b1f8c3a683c45944a8bba4b938ee07c774e5897b686de194ffbc09c9767b58b5d77863664f81cb575b5fa2a459e845677cc05758b7bf3199e116d104a531645dd31db17c4b84c3901deb30b050cb5dea919d5ae934a5fa6df320de8976d37592e1e4fa2333d2cedbe759c155d59d68c630a9a622d541e4a0a8ba880f349562bd05fe2268fef346be53aa4c61568d56318855514f9c09de45dd3bb7905df955270840b56a255b38ff51e3bd6bcc7a61964b61661369f04677544972eb3272d987016791e5b780e4bdb345b8b20cd554a347f88b08f5e6a22777fb3bc3dcb8f7c4cf98d5497c2a536a15393e330aeddfa6277f9fe4dbd4bae946ef12e84be59271161e3)
(pk 8 31 0x22f68dab57cc699f22b3331f5627f8d34dd1c8b5b4b334a8a9dc0b11e2efc957fa2352a6e631293554b26def172e92aaccdff778574617d444e59319dd1c0b0b99ad4df4815c2db42eef2c89fc4dac7dd33e2aabfd42f892a8a198c736909c982ec4ed33bf3622ff8c6da959889be5429aff8a9b564bf16f3d1c07a5f6e32ebdb8c2a8fa3a931e171e99b4839a341bdbfe5b81d4e5f63c6c5592bdeb42a01c5d98537aa73790e8a5b8c4e6ff2f8a6385f4b3cd9c6ca9c7c090cc5b77fc96ee973ccfc153c63fcd6a38814abe2c8a6aa29cfc4219f7fe7a2d8f2fa3889398f070fd1cbe5977898b82acd84d7de61792fb51cee0734c1393a22c9878dff63c364bf622868e1562c5907313db3ee994ebe650bb31d))
(pk 9 32 0x131fd5607c1052bd4eba5de34a131b27e8cc3242565d75fd893dd8c4773cf3db6c799377194f3631c1f98c6bf9c74112e138c9a6bfad828c7deba2276da2a2190d25682cf2cb79de2e0b85138fdc514bd816e374df234cb4edff17cf98e1727dfa5b754495b69aef1539d5780ad2d7d28971e4abfe5b9edfee99da569a0a5de309ca52dde1707b117bb53c9867f1e2ab8d71542958b399ba6294b46a174d131fa8b79de312fbe4cae31ec963c57bb1359219117d346d6e3beafe210706386c61c1d7731115593cec2f25052d45fab6186ff9762c28f865a34d556125f304f2e5d66ca6118dd0f2592fe6ff9e9420afbc9e271ef182a4fbf4869eef5d5b6c3b51657ebfe773944e54f1bbc98ef7f489e4d771550d7d7e9147b24af0b89b0ed98f58b08fc9f057aaa92b3085ef0f4c38ec2b218f57a9492170ff1f6c4771bbdf5112bf88f56868b3ba7be5554d41a6ea72b3a843a7f5bf64f010bb8a47eb6cd7b254205dad71dd4db493d896c881417671c29a22ab1ffe2a20949307))
(br 180
(br 155
(br 195
(pk 8 24 0x1241c4d858399171494fe1124db1379b28c72cb71687465e74dac922fa8ca979b16f0d5aaae31ca89a3ee8e51465493abbb688c325407f9437571444aa2855cccb53fa78a9cc6f766d0d2b02ed2709af8cda54ad89f29a5cdc84b36f3161e3c4f9d182a565f45c71862ca13bc14d134b87af9666ee9b69cb711139897c11271dc2a2e391fcc83c52915ca139762c96e5a4fe3ac48e56e25c5b6b698bf2b0735a31853372a396d319b638295426ca14bdd24b5fa6d0aa70722cdb2a0a66f09c8afd3137712e54e9851311178b74730d5af41496182f2dcc68aa3c22e879d1a69a7cb296e920543958897cea45df445c925d495a36d2f888ef2cc58c7cf1b1c7bbb954cdca824cd042f73a8a3f8f5edabea597d6d0d1fe2d367505ef)
(br 186
(pk 8 21 0xf6be4b666f7787bfb4cbfee547765390f78b9e98ca0b6c475f392dcc6446350a39c99585b47f2394a97ccae98a4b4a1e32dc95073f91e8a0adbbe680e8f10736cef32d35e86db1cdabbbb044b7d38ceb9d3a7d47d4aae87d7316d797d84cad75d1dcca6f66092211b66d952ec5bbc571d2d432acaf44726d660e2f8bed7c70444adbb28463f72b8756fcde4a14ac871c0abe955b396d45b1)
(pk 8 25 0x10cd31deda6889d97c2aa284f09ed30a17c9938caef7bb670e84dfcbd79856cde61c67011df8a3f8e2a8eddf4ace2545ba62aad9952b238bd888b3b4ad2ae99a673047f15d1f542f6d04e15b28f6ce82f931f63ba54a366708a4d04264e13b7527925998ccaf762f852b3a1ad8b7509144e72815588adcd0caed2a3c47cb9da4d75071288f545f4d03a9e542fb1f141d016e62c577b4ccdaff4c1383ba6965f267c96c1dd58597c3aa73a645b51cb70ceb1650d1793a97d1fdc733d9d386a13ba6b8d1dc8c63a305becc32b50c34d5f09c1257de66c0b4095e76996b8a9a073168e382afb73a44778b3dcc7f2478ebeed184f1d027182bb9ef7fb4b6ef93b250e8eeae2fa6936851d6cec8c773bef2387374e2c6374c3a8b4d73f1)))
(br 163
(pk 8 28 0x17c9774273b7c802e998ad2dc4617ba4b3f492ea4bdbb8bf7acc5bf18c6945cfdcc4944e8b293dfdd06769529b92bd154ca72e997ca171afcc494f75bbfe5ad22441b90931693b932086652bb1d45a48126ae36e4e173d89253fd3813eed244e30a3baebded96d1c9713b7fba6bd1de88fd6c1714bb09c99451480e953b30734a20ca4b7f4e4bacfae470a7be33f83807b62dfddc66226d2770553f7882244c8a2904b13dc2855664dcb3a0c24fb892205d7107dcbacecc59d4ed75b810a41c664dc8ae64e0904805fad72bd463aca35f8a767b73a6ba74c9d2a0ab716e51a51e5ae27ef1b55f3b85dded)
(pk 9 34 0x8a1adae9952a177925dacb728d01413f8e986998df126e52a9597ce51ced96358c6be974aab3828f72c15dc22c2c3bb6b18aabb24964d95c0b7196e135f0b82a5ccacc4bda23c53dc14ae5bf78125b99928cc1de52d04fe05a5c2eec177cc1869bf676d18167281dde9585d2c72de6541b10e70bcc0e0a827f511d48db394554accd2a860951335b056ff3296bcddc96c749ee3b4f696e17697ca566b393dce9ed37b8cb72fcb32a5c723ead96e6251be42e66d26f719d594d607225bef3df1413729577c1de8de731632ad1786d571af928dc6237c4b703b4a19dae43baec77ff5f4dbc12b9fd44770af30635541b379939acab79afa277b4ceb68ce098839c18ede60a832b1ed9a0b338ed37793d8e8c616e69b9d5126fe6590d2ef4667049989c97e6ed072e3b6d0941267689682bff019062cda0a824b3eb8cca8b3b2d513ff145f7fd16e451794b25a0c55727178d20da6c3caf8a7d9f105f06c60a7b6604d5bcdd92d06f34ba8afc8c7)))
(br 145
(pk 8 30 0x390b4724b3eda0ffc4e3aef9bd3525c53181de653682f7611eadbb228c4aa863c8f22ddd964a36f405aeeaab5ea592d89f8e62c1db1c94b2dcb28b02cacef328dc57726db5d2bb7bab8ce50b89c14cf86d4e2a81cb2e2a2cee6331614b6b12879ee76d57c43a07799fcb2ab715ed3750ede65b7c951663ec156d8554a9eab39314b07c18f67e7bb6d545afa31bc8b24ee292d88c7ccebf12541a093124c6d6059ca1875f17ca0c17b62fa9678b31676df2dc4cee5e96e314bec951302ce5ff31a2d06f69a1b273d96e59318765b5dee7b1e9db7c4e0bd768ed3c0e8b4b1eaf44d84eef731e9)
(br 166
(pk 9 25 0x5ecd09cf41476f98f4dba09fd2e76c9a52138255daacdb7cef689bb4dbb73f9dc18d7b8f5c295f84e2612445d66b45a9d89a08a52a9fd42276bd09f69dc22be9566c4e180b24c199f111af548e77231f483017d37239a1285255e4ae1cbf63ab96fb5c14fe9a233b0bbcc6b4b4fd22bdd16ea98f9525c9436d624f3b1a69a4d5d72968e77593dc96bd7282d51dc76fb68e51574e981622e3c872b4b2191af479950356fb8acd9cfb16e5622dac43c3cabc2e3b92231f57a155ad3497452a497239df317fc53a2a5dec9ebf492c95c55358fd442e7747e304dabd692d1c8a18450ed85525b94f0ba196d5daa4dbcbb0cbe6b7fd2ae29fc4dbe272ddd6b974aaa22d549ad44af9becca393f82b7cbf54b8a650f0ab04464d6d592dcacf60ff30aa62de09b78264e128272fb07396dab665368509f7cba2bafcd218feb6e473beec57a878a5d592884a6a4ba60a96e2b7c96e48e7a5)
(br 173
(pk 8 24 0x1267bddc56ff766dc6ba657a3b28579f16e75f12f9161e3b59359ee728e5ae756d8c3e4b2f8bb8ee2ba66b4f834a8978f0c3b13f745b8a83170edf193b4097976e982b0f6ba2c2f9dc9660a7f2fdb72b9c98d3d756cd734923a3de69e7b451ea8f3c5712e29b56d34d6e285b359bf495078937c924b944d57118744f8c66330936ab64b6e6f135b7c446f3767e815f3fd98d7bc8ffe44a6e47f97ed36d724b948fe61d29d74463d474930b34e6fe26f849bb33fc303c0b68df17988ccdd84c61c3a178bf67c63da706d9ceca346e53617b6be2d19cb5de69cc1e9bb797ec1eee7ead981d2934d55394f7ea0fb516dcfe21c92bdb6b8b78d160a970769)
(br 201
(pk 8 30 0x2e6768622a79e4f73a6b41afa231ceae4b29a18cfe305138fc3f11f327a2847dcbb0431b79763839896d861ce56b98c25c69d99b15f50645391985119e43a2315b5f411793cbb1d34b56dee1d0382f23be11694d496f87974bf6ba5605964476c0e63549ccf0e84b7cbed24f8ef718cd1bdee3e81da4b2a9765d7f0749e0e46fee93aaf893d1fccdfe23c9761e1da1b7a2cb2832f81c0f9ad28a476f8df35ae6e3ddbc7fd353c4a8c76fe77ef228c9c627e31a7a6a878c7267065b4f5f088bc69b70c574af8a093)
(pk 8 22 0x35ed4aec23e66f25dd23bce48977669360835abd8b5469be58f6d27cae4d174e5f515b27c4e4d512f88ad6f9bccdaa5f8af0c3eac86d74fe27ec3bd26d31498e091ded394ccda7657aa4a6dbe3fc787d39271db6c315d9ff1a96e88979fee7cbf8e35d8affb239f21f7e2d7407eda488e53963cdef8be4ec9f5249d965163b31cb73aa92b3a04be0ad06daf883683d51307fb802ddb79fdd32c98b4828df2a6b1896769b4981c4aed4337a52db931913c81dee3cd8b5e2db10dc31dbf90cc5c5393fce61118dba211a712856378d65902c0e06aee545f43452e639232c3bb6e51dc13abdc8a2d7966612db18981d47f7d85cff639adff2fcfe07252c9e7a4dfbe2f)))))))))
(br 67
(br 237
(br 159
(br 174
(pk 8 28 0x4af4adafa2773a2c3e0f778ae59d6cfe621571534c66f40887e6c7b8dde772b2b256877476b62477c1f392b0aabc4e646339ccae627591c507db0f8f4fd3f6ba4212275f48ab9d3fcb7be486586498fe92ab066183cc7e6c7b8c4c57bad74b6fedcb60fd8c5559f65b7b0a051e3e95837b714c70a031cabf3a670abe8f7842e3d31631f89c6330eb6974596c55de1556e40b1e171f4af2cdd6bb7f68b6ec764db5de4adfcb67ff6df07015af1631b12c8b4b2ecd1e9206e8c4c80ac8ab9e140994c46574eb69218aaf4244eae37901628319692bd7d2c9ecf)
(br 141
(pk 7 22 0xc7d58cad97b6c823e8e4519baab138f44dedbb2357478917b2502d1d9d19f224996ae3bf895e12e640bf355ada59dccf49e60a3a05c5763d7a6265257504d36c5272f99d96fd9b42a595e678462fe13882275d0d819dce8d55ccce93025b95aac959e829fcaf4bef)
(br 163
(pk 7 22 0x16f1f567a26b6296d0ab5c15dc55798eec7dd36fde4ade87e0773ffcb680af5bfc4dc58953f453feda4e2542a95e92bc2e64da6d92321b2bccae9b1eb718cedd314b5d8f130abfeba32de16ccc4e3696958ef2a76d1ab9fcaf130aaefb)
(pk 9 28 0x1fc6a3645570bcb55e80a838ef259e11d621054ae1b83be62ba7c6775372bc26c9c798e89ccf91a1711e9ba57a4592efcadcaab7924eec2f898c3aef6d2bc57f32ee91be7a03a91241c36578777cf3549305957334b6d77b8e482ec3525b9f1d26df31921b1852af113d3e4af37bcd042a456e34da2e8d4bf13691225d5585b5ce4115056f4610766df09dbc1b2671a257604b48e1518c760e61952556e26ccb24f3322483fc4663a7c417038a86d168f023cd8f95059243a26059d80f8552a132b68375d0dabc4995d18ca4ba08283b2d84ce55ff0d9d81746438b16f740557c708f01e38f8ca1517d27d15c071547c1fda773301cfa1247c1d681bffadc77d9c2ba02bd1f16b3203b395f741f6fa786fd83e7e3b8af7aace45c31847c981f5730e739685516aabe52b2b3b67137b3db34327dfa158ae955d193182eee66c2de2355a6bc61d1659113182b052f41d0caf16e4f1e16e2bae13136c660ce90d96ea97b25e784edbf44e59bd6131e57f1bbc1dd712a7d962dc4905c61b31554b2d73b0707d155b92496f5d7f))))
(br 180
(br 163
(pk 8 20 0x17415b8295db64bbcdab713758af210255eac1957f318db52e7fd164e6508935b02f7fb8e53a3f69dbbd6c4f5c5725eb9186528122e4bc6475b3b2b838eb3b9caadc6b426d7369396a12ff8fc57f67b4d14a3147c046382232dd98637dc96eb0380eedfcb62b88ddc0e4f923bfb82ede41968ef30993d11151c8e4e777fcfff78655c724748f72caff575596956ccf7d19bc5beb9aef76c3294f6c457e33fdd)
(br 119
(pk 8 30 0x758b2350179b7fa0a5d9425dee7714e4e5052dc0cee995dff3e44fd9d489d41c8332bfe294105714e5393b93c1c0cf1cef7b3f20c477bfffc9ecfd0c0e4aebb4863f3be9368e5223e77a2cee3cd9487073dd33a7ec86c66d22fdbfe14ef3f739b47c9e72836907e02336f3293f685d0c64c27ef322d362dc3e22da775d0f3d4945212d7395c52bb0a5e79d63bdbb)
(br 174
(pk 6 13 0x9ee49ec463a4866f8b1d38b571bdd8efbc137263f64f4b851dcacd3ce2eb9da3117)
(br 185
(pk 7 20 0xff91411325c7dc6074f1dc284c9de6319908b13e79dde4bbcf6a2c2a8fc0fecda0ae7138fdff192d33132b8d063825fbf4e5c2f4f3116777a0c4c0e324b77b1bf92c653c5573ef34b9e5a4c51c7fe76d1fdd)
(pk 9 25 0xa3374791af9054973a56e9c674e9fb66d1a87c3386de4f13ed278cc10c8b9b53c3e971ca25132d2465d69764b1bd9b2ff3b9db0969f280c8fed3123b320af20cbac4434dd48a777b92b9633443396e9c1138ee4c8682227697c21a623a4770a7b20e395de7b48e22c30c916d613b3ce5ca2df3ca2ea333f73a0859f092f52aff409ce211172ee534a783bfd5475333dc6c31fa4ae85c9eb74ad1dce19c70909b9eba633f89bb0ce3ffc14a27f312205ef10e57dc0ebdd8679eecc14462c45cf47da6d054adff3319c7136e771444bf5d3bf637b5423a345b36956d714af32816ba3fbb2dc4cc47c4fa23319e92dcecc664772b256e828fc3fef04ed348f90cc6e2bfe958ef6fb0ec9cdef7458287c4e5c2971a182a8988165bcd3cbbb6393c9eed1e0a5fe0df44c92a659e1f31a5d74ec270477ce739bf23a187d2e76ba37ed724f998d02f23f9d1fe67e7384cacd779ed11d8c2c067d)))))
(br 153
(pk 9 23 0xf676af0ffee579d6d8c71c178e611cff25c392478105ec2295d408bbccaa8eedea96d5c96b28b23cd3db54989f6c8a5670f88a89c7be1196591fc99888e2d33ee9e578ba87aa9eb9a5b6e23714ec9847cd34269eae626fb951a4915499a3c5c626367928b3e84fcc26af4d04dc9571c5276c930c269774b6271f99a68a52e373cd3f7c26b6a29ebaff37651249269bb2aaae3b7f09ad3dc4ed93e2c965799771c68b053c969bfd50c2e596527db61134a3b3f929649eb6291fbdd1d3477249ec4f645c8eb1724ab852cc7545d735e193ce447ccf311a23b1b10d1476e78c7ba7b92bca311e39f32ca18e4ee1f11a558f1b0b96d5daa4d6e07c06a7f59d77e4a64ee2de487fec32af6dc61d9ecb27a5a8c8b621e48aedc62945a7af5ff9a26db4ba18f2edff2b9316e5b7ff33def8292cf2df1327ef)
(br 174
(pk 8 27 0x7612b2e7d7d751fb7c27d65460a176bed415d2eadcf4b89c07862c9466596314f5d0b91e0f8eb3dda543a23c0fa4d77b699a4f4b6d8b3d931b51a12ea1740bfea2075b20bdcd03f7d1607e9328ca9a4f9c96273b27a8d2ae2b8c3e3f4d0788d85b4c8c5744e0ae98fd6c7639bbb463452e5d9a39962c96992e9abbe9705412fc4c276cae19873d6e432d8f3d4cce90874aebe88dc6292dc8aab323fb11fa581c95cd0fc9c59da0a8b35446653fbfe86433bb6c20a5b45c1cf7bef)
(br 165
(pk 9 28 0x239b3ed926672aac43ee9b3647d18c5fdbe9a262be39da5a1a2c8fb3ae8a3093788dc9238f9d75c1f63e8d9b15d0db49239579527d3e43c86a699d39baabd46cf25fa8e9b44578b68daf8f0c6ea1ad89bf869952f90ac168d15db5653c924751b6755fb87222e98e7363eb8a9a631c892fcfe8259469dfc45a0a86df55a082b18ddb686c1c463325b68782816a168cd1cd3091936798dae5ceaaf886735042f4f0715e89c80edaba56774d0daf6cfe4f262d5b36dd2fd3d04db1ce7dfdd32b389fbbb91c51fb82b2fcba474d46ab989eefe0f9321ab38165911a7f9862ae1a68b74ce98fbe22a89a5b8a626ce4495bf943a3468160ae36df134b23d64f88395e31c78c58c463ea7ea8230cec9f406e9b695292b52d9490f2ff21987751178c79bccb15ebf249e49fba432ef99d85619ed3ffbe2ffa66db6a20974e788c2fe18faa906dd9108e59b47f5472c43926dbe99312e7c11271ed9d521f11aaa49084769f0f88d9f2a4166ce36ae751f5ee469699d9ce6c9e3b26bd6f9989d2c7e45417f5b9ae11a20a277981cfe4536936fa78fa82723a257b5c6e72c829dc3aab311fe5898ae4ef3ef)
(pk 8 37 0xe76fa565911e969bae819dc6969c71656e2a8fcee6d86f37c54432be2edc9b79f61054a87dc574c72448e3b8d9068cd349758446ae6977393c81b92ec4569a445d8ed28d2ebf8ef54223a3374db7a846c7ba6090dbb3cc8915b5d56eaf0f2496991a0708e974c64ace499b1603c0f5b968ca2da4723e07b3194fa079d8fa4f88a34571269097f348e91faabdeea31036ced5695b9dd5bed76def31a7867751d3c57bb14852262e11e9e440f1945cd3529e29bf984795e12b23aaea344d3d5cd25789b6a045723e68f3653a6af27ab919e63a071d5e672bae9b0889fd1a5992052e8a4afff3336ca9767a5c553cc9c74ffeca5f49974fc2213cf865d191f5b8b71ea595c0b3c77d5ae739315f0f7b1))))))
(br 141
(pk 9 24 0x7bbcf68e7f30d051e9cefe76723ba2c23b7ba483e1a72cb0f73987e6f60ac2293ddd916f8b7168ca57bb31d64a72f3164599273f9fb907d892e4eb8e7b0ca5866ce361de4dd129743748d93defab3cc8fceefb61eead167f0551196fb4eceb62cfd4f61b0baeba66d0485dd63be2ec0ad65163db35bf76f8b75b223b5d2cf3812ed2887ed59c5bb2bbc6433a5e5c68486de6176ca879ce51547e329669222cbb4d6d2086864e4ec471c5da24790d1ce447d867bd88c4d2b69b82a5c447d4b3c816645212da190976698e06ae96648ffbb4b194a87fdc7bb651a2a9d8264a395ec7fb1948cda3201745edd8246d2e2d7dc97452f5efa4952540bdcdb8f8cd6dd0c8fedbec06997663856e34834c89c14c52dbe1ed5f7ea8c2b4456d45a40d6d11310d95e760fa36a479d591e1206b4c73cc12b56e1dc7961ebb8594beca92bd2dec94b704a8bb9197a329bde695b036ea6977689f1b63cf305bbd2cee234781029f13b4de74a825dd161f26b2929e6c25bba273b4d0d2f43ec2c7be4c7a527c46b71648984eb97242e7eedb0a5a2c6574ee6577b4f557)
(br 174
(pk 9 25 0x1851609e2c9bb6e8af766d9586b6df314a87dff2b3a789e556292cb78b7a22cada89bdff03bab48aa8b468b77609ff262319e113ae8497e1f16eedae63ea4eb6fed3fa8947a8ae6dea1fb6d188fd9a46fa2d974d06e77fc876dd44d940d349fb69bc54b6ea6f2ddec4e9088d5659ef12fd964f76cedbed20bfbcef0705e27cee47f4d1fd35c785a0ce75b13c32eb120fcc835901db3b338c659e42e8fc1899ded01affa8b8aed2dcf88f3c8a44cc4ca6d593e80dbade233496e0d151bdc81ae311914f2823f394b87f35a4f3590389cffabaafbc3bd2dbbe58f03ba65a3d334b6dea6429b3199f1eafa8118e1c5b8a231ed5fa615564831cc2f4ad341cddb640d3231916961ae9b646535c56fb287586ca8b13b905e620d74ce535efd0398c8a79095d15c9d84effe41988edfccaf3ef21969068744f2123c9255fd9b34251396525de7de49df12fb24accbfe8d506d6296b8ae9a69d84bf6d92ceca2e4f29adf3d5bcf)
(br 163
(pk 8 22 0x5598882bb5b2ef6fbb412ddd33903532bfe5bef0730d2bc44b46623c65dd93f15ccc992c3f66b6ff9efde9e2651bade0aa4b64971fb64aaffb1ea262ef5b13077382a5df93102b3db4980e6d7fcf79948eba5795dced937c5864345126072eed77ae6660541e3a5954075d35e5516c7834deef2f60ffc9c92558af4493ae4c57578ca572086a5dc6892e9f84d4658291c5ff18281c635709e2ce457ba40d138dd2055a1fa0aac2f4bb677e92c2b5f6e497f1536b8cb5b39c6af3f81d3ddef72a7a6725ba565615d053dc6bdd1ced2e954b11e651fb8b271eee248d9bd2dbe7f2fcccb70299bb9f1a2519e55eb92e08e9adcec16054124b1fb80d4ee96e46fadd44af333f95eefb)
(br 119
(pk 9 28 0x1f86999161924bbfdce4b71f3dddeecf71cdbe7786b78b7123bc374ae63b418e0f9de1a590707e1ae98496506ea6fff80e1fb7b48287ea332964b706914f0a5dfb44c0aed0bf61ea36985eb40ed36f96f8aaa12b96ed5119d8a81b9a6f6914a9378b05ec3b2f3412e77411ead72dc26793c98c3ee06df105bfe76832bfa967bc41910d3a68b4a999bdaa230f8346fd9779465b8522c5bb4ec46c78de146322666d1272df3ac7069ffb26e16fd4a331fb0685da40d1f27b6e237bbcc9b93d707c7af7de973e5def34f20c83974aadc5bad3365943e7cc71375b968b9373f9916e9ea335d3f6ecd8af193a30ff3c44c63f16ec99af47af3c8c96ac251a6fd41fcde2cf968d5e0d9fd1c35bc16f3d161fc2cdb46656b82b390bdf13e3d44617690a30fb4f7783c310daf756d6c96415efe7)
(br 185
(pk 9 24 0x1ff228287d0dd37c8c65adc59170b763a4d26451fc40e28fdc22439ee9be262630fd865b7cbf03a08488fd89f0c6341f6da6690ef496ec79c20de489b24931224c43237adf08f4c14bef3bdc8a3f0fb29ec90e90d81cf7d62cff85c463f436cf7a547ac33c0ee98487cc6410a971fb8a2df6516e72cb485ceddeee0f3ee5846f4da65676facea5cca49e77c63896db83e44fec2ff966489cf59d68ec2fc60b9318d1d7e25fcdd25a7bdd74fecaef0b705e8bd453fced6f2c12df1f1e4987e1f7737c4c9cf7ba474f2efbb29f3df523f9248c307d3bc5d6e13ef946f7e6de24b8a269737b36a6c790b9fd6e02cbf77787c4f17b13de2dff3677c5a97a5ce7ba5d25e67f318de3e8b0e6e34f7b223adf48a3f0e679326fb367f697383829a25f429149e24bdf338df6e35d411398c715)
(br 218
(pk 9 25 0x25423c7d24c68b77babdc87ed449715188541a5bbbd02ab7b9e4b8c70c3e3319c1518c344c7ae73321fb51821399aac52651bf46795704463d28d48cbf10d84fa5e674d17ef1c9b816492bb415d21efc5e6f717173ea9571a173288d52e9a041ac7e6c8622ea6577834873d2a32438b3dc5dbc1f3dcb27cf788cf24196da37c59904d944edf1d8e73c2af4c652cc9036a40977ec1f11af4c342ae2b6b7c158b19b2916c50e3936ba139574d8f2bcc834f31f02c2f378fc460cb7fb8dfde1137cb9aa155b87f52378667e1aec3186152593835beef9e69069d4e59e17b1e177bdd0349562074587def24eaf706fb3a61b2c82b161702f7b9c1a66d6e5583ed0489d0ca35ebcd7415da17e26593cf5043ddf4580ec4f88b792ccf669e2817fe86761cc86c69e69620f8b80f1633321a1dea88caf43393ed9d9b49436d0357c415321db37984b116b16e9f39c57fd16ca2041c4e5b8c72cca8b1bfa6d2e7a31e03)
(br 64
(pk 9 34 0xae966232591f9dba89f0c147e967f7715ee6d2174b87d043cadd2eb9b7e39ae7f22e70ee3b488a3469778b04d89d556e2ba6172de4b7dce668e3f6510658b7766b8b8155c97a46f9f9136f39e72e336b9a673f8ce5dbe828a2a13a0964ec9ec5efbcf66dd6e434de783fc2d76eee3bc58b72209c7e5ac9369b0a377587a2f073ef2189d44ae62c30647df6f8e8257038882b373291a5baa59b33e47172382cea6477661b23918c7aa0071e951998fea75273fa0a2fd8ebecf62d5de581c2e330c76419686f7051e8bc8e755ba0bcc962f3b8c9947cf6b275d24f36bcdbe9e17fbd9288a44566973dc30579b64667a7f1091c3e82f32cb0f38822a1fef12c5475b30d966ac5719f31cb197fc1b8424b4f86d8f19838b7c27f20cffa4f644c7c59051603c3199fbcdfae7c6337f561a11333dc707fa2dbe0a2725bfa19d4caac8b433f855b79e2dfccc2633b05c542f05639dfdc772b86fbdbcd3)
(pk 8 23 0x1cce0cafc34f20cafdbc175a06c59d68b7cb9a2e781f174fda516df6739edb70cad71aeb119f1766f799be97449fee06a5e9034b46c15455e7171dc6cf45994f6eccc0ef888bc21a228b80df6b245968d85b3c9afa2738a3afd9f93dbc9e22e6eeb773097e6467b71aa1aeaa9d213a2ae1dd95b29587cde8e3213663f73b691abac753d16b35e8cbccdf845b89f6f6973bc9ee8c3)))))))))
(br 159
(br 158
(pk 8 24 0x1527f8f072d0654d582bce56272e8642a1713c1a6f8592d74fdc520ffe07e123a086473079f40cc1dd8121aea0f4641b1adb644cb7de41c58254b47815b868dcfe476fea9756e157790384a16123a2b322c9af92b41cf11baa575e62f930da7c1a6bb803c426a4ef1b4dc1b8dd3db771815849575e756473d0f6193d991d6e330f9dc8ac24a9a0f77ad36720dd131ebbd3c36feaf)
(br 134
(pk 7 29 0x21b32bbf4e571a56ec7665b6ac7ec24545bbc62c2147af673937b4c66fe131dd9cf04215df36e76869b88a86cdfaa3ae28fb77de91ab9f6d2d42a3f133bbda0d6956811485e62a10e6958cb5c0b6c97d7aa73e22eef9a33b60b9beb4876ccdb73f8b2328163cc63f4da2e30bf6dc61fef6ba5)
(br 166
(pk 8 23 0x3286966133aa435792a1aa9cb23e19d9c86330225df5b4f4d3bc6f9e33b24095ec40e7aa7d38a155d2cc903e76ba8faa31929e5df60f8aa691c36af0647c62863259fff80b170c976392c7db5ce89987dbbc14e70573eef130a9bed92e782f6d7b1339ed9bc14b73e18deba179983c136dee9cb9a89bc9e0c57855844a333f98542e3e7f5b3ccfc2aa8bfe295cd349cdf4190f54ae27112d4d25f64b4392625ebd935f)
(pk 9 29 0x7896df3138fc5fbbb541249da7733389b7fd9b7648e0f7b7989d6dce9a4b7713767b3ba722f5c8b4183cec6c5a2529dde0dc56ca56d547811916c8fb44c26ee59126632dfff91d44a2ee2ab5c4c64547753b64bf20cedb3056e78824073c36a966d1c489dbe5f8cf1987bd74330c0b0c97d4ed9db22cb6d494e2a31fc5a30cc08da253375f10a97d1c4c9585439965f10dbb17d8c0dc098e2ce292b4bd5d9cefd93b952333afcd172a4c6781e1fb11157c444e9ae33d8da1a5898be1b615d4ac3eee4dd93ff3ce705faa961f6cbe2ec9eaa85ee71f90452459a5f3dde9ce274d62c2d96d5b6392aefd1a6db89dce9af61edbf77ef3491345a9c61cde07b8ef4e737c36f97454b75294ba8b0abbc447ac645cb38e7905dc6bc6d1c0b7f))))
(br 145
(pk 9 37 0x1b4df5bea592bfb0336d8564df0f71ba95db2942dda86072b8f589d499b5525921fb91505c69719bd1889dc84eda0ab60fe70640e05b15398c2e0f30a56abdcfed9432b854be3e3afb81c2a27798c9c95e1f37d2a062c5b8c86c2edfe077bba89c3599b6ec05da156c9cbabdc4eac15770656e812f98c15f2174145bdcfe57961781aa3573ed65b636ff719caa17149a3d062a8737fc94aef30520fd9b316590f9b6d68b32055319dcbb6416db4d87c4d915841f9619df1fddc26c9cc5bc7584abab72bb9edb68f50542e3310d837edae0a73bb83c05da4e0bcba8bbf344a2d1eba82990a9356eab1af26db81fff3c92bdf2f5143e1996a91d5ae837395d2db76b3c915e6ec4e4b6109d2d849bb8bd3aced31364fb3fd1aae69b98cecbf6dcf0f4845cba675b713bfae62a86f27770db69b4d78512bcbfe862dfcc6f16f2f6c5762315b3d3aefcf)
(br 166
(br 174
(pk 7 20 0x4d336fb648a07992ef1ac8649b68649cba7e6d7189af9b47cbb2cdf6d094b549fcb7d8be97d40ed0233e6b2df6ca55d56c3dc8b2ffb784ea23f3373b64652f0c09c9b91cfb5b6f9992effe11ceca6cf)
(br 141
(pk 7 25 0x12d885cfef7056bb656423b39dcf7b686456947336f85334628fec92df4dba7bda2cbb190b3e68e31221976f66d7b12691f238ecccbd50938f40be52c27cce709b6da0a2704ad57)
(pk 9 27 0x79bdc657cee5b7ccc144e5affba881f324d146e836f9699dd4a85b36d97768cdd765845d9571a8eb73c9f0c0a915061b0354ac462abfed97247ea4496b22031539196d1f3b8776cae3f5d6ba543e9ae304aeb6e232d0c961409b6ea41b540b5ea382cb6b2593883220ded436b9afe6295d0f659d5b2d6cdbc9745a71f7fd98f2184b9111a5ccb061caea97c99f5d2bdb32447bdcec8d50b556464866b8325cf6d083967725b27be348d195097dff7726bfe3eadb8a5a86226232cdb542a7f6641adb689dff4f1946e621535f520d3e54988dcf997511d9dd9cf0e65dee9e9561263e86cb5cb96ac2fd14a560a43776c6627c51ff9ea338ef44b8548bb29ee28287c3fcadf2b3a2672518d6af2d452a2ecf3d446eeb06924af64890d6c7f66e2955975e93c9b3661224ad0c133c4e2bfcdc9d59fefcb61325f65ff4ac14bd2979a3b5b3667d4426cc460309b5def3427621ccd6c88ac9f3be23bb21c18e57b9ea21fbb9064c8ed63e97b35c51db331218fcb6f)))
(br 173
(br 141
(pk 6 17 0x1daeb5dae69da6831d8d36d72c7bb5ac9755e35f3e726dc22bb6fb209da0d59c3bf77995cc92cdff3748f79769d9)
(br 158
(pk 5 17 0x2bcd6232f869c7154233597e69d53e5471b2f8a721f3a85157fdcce41c5a3743)
(pk 9 30 0x1551b7634a80f03346bc7937687c55e6901892d5d5a3ff80e537c68b9cdf715c9b4197dee128e6358c39a565786633273419cb6368c64473eaa15f6f2a4f6ddcf019f2140a4d91c7bcd26f30503eb84eeb09b75f0f8f93fcb79a081ce3f1a077392e293e5b79ecd9ae9b1c9abf66c26b936ba26ec0baebdcaf33397dcf349b2b0f82b0ffc5df73df5c2e0775578ae6c3b454a11eed7195d66ea4dda3f0f82f2c6b262a7ff1e40ca8bef25d9e09b8e950f9ae0c26d5e4d1b8f104a8fc95dadbc9191e86c9bebd8f79a5619848af18cee97c12af9a1f753ca0d68e754561c0d5ff154838f18612eb4cd6e703a184e0cc6f71f92eedc50f87e0d6497dc9ee2bcb1ffa9ce893923dcc967a1e8bc7c53d2bd5c5039fd343994683a2820a3f9dbfe5a0b87d8eb5d4f6124b92bdc61b5082bff36c70f8c98c0acf831f97e2c3caae78c854e509617399b8a1f45b69dec84c40b18734acd65f054a87dc56141973964dda394d8b36dd136d92d6dd4f24971d64762bc4d7e63d4257bd965e7b741968f796e5279d9cffc3943fdbf77cec6a139e49b27a5e11df143e134f8b1eeec979fb26173ad90a3deaa7bc1996f)))
(br 180
(pk 9 30 0x3d931bf646ab18aa4bf6441788b107e0c972b2e745ce7ba85aa237cb5c94d6babe76393dcecd72f4839eae74ba042ef7220e2fb30b6dfd444be573114b8c0e76ff92991fe889792d371914fef371ae4f60e14c18be4d829d5e7be824b7c44d81cfeec51963f7ba5c0edf799feaa03db0ae8252d639323b751d8bf5c76b66bd27183fede68226cd6553aa5b120c8a5e8f968aaff9888946ea4dcfc836d9901dd8e093d84adb196cbe33ae4ac2bae7da3d91136d3b692b9895345051629272ac1551d8dec4929eebe32a27225ba5a136f6f925fc5d4bc67b859f68245fae7b55bdd242702d76f839f2da7622ab398b7cbedb89c652af60a8b9639e38941c4e520397d422235c7d22b81d2b5098b8d2ec7239fb5c14bbc65dda038d724985b456cbeda26c7f2a5122dcce297dc69bcc542dfed71551db4246dba8bff1ac5fba4e22ce68c609d8f8d1133511b24e8266ae2b93653d4945d8aeeb7c9bca737b5e45dd3a89b252b9cb7de67f1be8edd6c31e352d16f96cbdc1472d9222491a1f611715ee663297419da54b0e2f199d889d672b626d463cf)
(br 155
(pk 0 0 0x0)
(br 208
(pk 9 26 0x1643ea5858faa73f98dc543053b4b37fa9c88fb1d52fdab92a4bb38941f34f78112a0e91b21e5f14bdd7425d5333848a5645c226acb3fad89dbe4bba0a5a5b862bc5a5ccdb3c93d92dd92fb4dbe66dc2df5d334d2db0a53364425dab243094b04e10fc892b663b1b1382e9626fb0844e6592901b316a5d76d8cc9b1fe6b781eea6f19114187cc6da8605a54ea47960f6fb93add616c899fc346876fbf7e8f53425be59d9634ca30fc90565bd51909adf9b7b68ec3fdc450795e57590aeb61e0fed4a0f7dc79127be136c113786d97eb0db04b5dd8a9592d4a250fd1057225282cff66dae3e3f2970c62bf3e55e7c568c4ed2bf4963e09da111dcb45ea5ebf8f797be53aecdf62f0e417f33ce19db46959a565be0a3b6647121f627f229e676948fb445259a1ce92206da3623beadabac222630f9fc96489944e5d49c95ec8cce7e382b6ad8ca56630f89da7df9c2df61b6121dbf46e827b4d14fefd6fa699a5cb988a0ccc9b9c2716d76907)
(pk 7 26 0x41e3ccce058288d4e66be178734ac8bda03fcc0b2ebe48da40e1364e699f5d3cffcb58f2fa2c4db485679be607756f82906598d33adff1cbbb225b592991a58c32e9396c88830f1ff6b9adf5b71ad222325bd97531fb8f73159691f)))))))))))))))),
(br 156
(br 134
(br 159
(br 180
(pk 9 34 0x94775f92af42e5f47195366389cb2ebeb9c3382c69bbd87ceb69199fb08388ca9afd374c53ad85a524b5ab084f5a798c67013ca649bcb93a9ab9ced275ca74f866e7a729db13ff273e4c0ba35ab4065fbe5cf816e6269751e229216ba569540a993e1090547aac956c6785e50fbdae63f4ddfc76174731ad8e54527dcf8fdf251e829b9eb6a93eab134dd5e5e25d4f7ce74ad3753a0a02dffd3096e79aa7ea76d0529fda5e26532acfeeb0eead25aea7e71af2bd2fd1240d2f1c3a68ca9a0f1154c6957e939bb10b8216b2bb64fbb8990295c23b82b5c48a695af92b49f285ab8bf44fd83b22b9a8162e571f48d2bc2ff7b45ea8ec7c33b7e7585c9d3f94ce7d71df0e4fa5dbe0bdb66e39210fd35714bcedb566c699fd020517a2c3e11fd323528cc570a31afd2f6b8163907a64e90654134e715a990297192fa5623c6994daa46a50af07e4daf942beabb11a768f2453867ad04a60a625f4aa56f2e6e790618adcac7d66404282b17e951fed5107569a8dfc063d6cf7c6651efe29a7a3a0c5fd58844bb88fad5d7158a0a76274ad)
(br 200
(pk 8 25 0x40ece2d70e2e6cf212acf5557e9945ded166674baf44d2a5f6a95ef2968f02a173c8199a54c84c7dc4713e8e2531698b937761338e357aa05aa84ff9a299f44f5cc3424f9ae19c286e7c3ef662763ea851dfc29a5e2eda769a95e8e8707c0ce43a0d7a53434585e33e833fc71c5dcd513631aa3ec73195fec17c27957c83da1eed47741b5e7887a114e04951e9fc7d329da3988cc0edf8aaa9a9ce25599bba5d2a3f5b2573cf2c7f92ea1da9d7a023890eaf3a3dfc17978af031f49531a6a667f71a975b1f82e9eef0240ed13f587f579c5aab6572fa5dc689a0c3e8fe9)
(br 90
(pk 8 23 0x1e523471f96ab8d3c5aee676c530ece197698ee1f41733b6292ffc46a78c905cfa6a90dc59f0a706d78e38b67f60924fbda12a34e20af5a07a471c1c08455a8d57333e2be10e29555531da702e3355dafad72fa391e4849e549863890ba79e7fc67e48b503aa66e0c64922e6cefe73affa1ce1ccffb3e55e40d07a4f69217193e8a6f5d38d1e3b0f4e2a3d062de35015ebda5e921270e5f4921cec7d537396a3f0f853e1d065f20c90fb9cae808ec4bb9259f2782ed205b4249ed42d27d38f44e487c95572fd9b4672fb08c6af7c8a6e70541e94847694663f417387f691c8376579dd0e7fcc9242c52ce43b62a9c014dd022e471931a6a4682b682e95a5b571a04af2f9f4d3)
(pk 8 27 0x17c15f3e0646a84cce4a0a4f4bddc7d1992ed098f927ca2f6494de569834c51dd0fb524869e9763b8e2b990cfb120498bb542d40cebdceff8fd5ccce338085b3d7c9e314af73ed521dfa73f243e2698a3d7110339f9229de99f614c56d7e9da087dabb5f63305fcfb090b4561a6d7ad4dc61534f90afa6130e8dc174be08fdce22b008159e93d884a1598bb0b54cee3640346e4f82e87d50f7d8eee7dc3929af5eb54c5847bb52db0af4ebd2f005375f51bbd653260cc2b3bf34d6b6a2d260a4fe97ead45bae7f))))
(br 103
(br 94
(pk 4 9 0x4d9d79af532d5b44dae2709)
(pk 9 28 0x16fdae1c9dad1d6270544b5cb4bf6dd219b2f057948e2f35f34efd2f66e1cd36399cda49a17c0c79ea4bd0b2731035acd771dc8e3b8bb49af70e81bb02f1dad3a29d062e7235fa52150b54e24a4e7d4c91f7c75337d5325e6bc5acdb624cbdb51f9c9af050a89c257d795beb71624335ae43b6e26c7f2a73404143e9a89cf2b77a156ee06320ab61f13a2c47b7d7d621acf28b32cd16cb8fc4ed5316dd2129af466872614ccda5d97c7e69b0bc4e0ab612bd40c67dc71049249bdd07e53cb548a7294c010138060d5e53cde82fdba5c732113b7c1429b935e8b0e6809ca9a8a6643e76ae70e394e6a61c45d982faa29b5e6b939806257b2f168f97db2204ea996b7fbb8e154d57d18a733f404151672275b8640c53572adda5d0121d6c4ee9b58a86dfc21dd248a9aa02f287c4576202eb669793e27357b71c55af5d3359cd3603c568f834d5014bc3e4a75c842d8e62f76dc9f5b5e92e938b089cf2efa1c13ca397731a38ce6a0645209c9184d8a88b6e4f855b91281a0fb8eeb553956a72d46fc3e75e1210a6e0096850990eacc6006a10c56dcc52fae0fead7d2dc2335393984ae5b212acee8193ac2cd7b5d05d906ded))
(br 173
(br 143
(pk 6 19 0x36e09bddcaad6a9c9bad4332aafcbea16397909ff47e82159ad46ae356d731fa02fd3cbd93e69da5cf64e3305fe49fac40cd3b414bb9f6ddfa2709d702a932ffd682769ea13d)
(br 155
(pk 9 30 0x274d77995333b1d72f5cc61d0135f7f8ab5aaaa7346adbb7fae679f58b6fa8e6172e002e7e549c337ad0cf20a27959b92eb517d5abf284f224531fd034be549581a70ece414b5e5358ace55030351788dd4caffa2b9316db21605402c6456974ab8b0b03509477ca05562e6cd2e858b5c91efaf74323a1eb85acf49b72d760bff442de471270b4e301a0637e4f93a8dd216dd3148adfa12ab7b9efae79758561da9ce654c2dc542da81abf51d16b62642c77eef99214d73f5bcaffa02535acdb705448a7d52f29d1b9c8538a69afa15feb8ce3286fd04bcb5c4e8e15fe51906a761c45477565be7c6326d7477bc902a98dae9d5b534bd7d056514e153d6b44ece06d78f5cacaaebbf5b71d97d73d5cea0cd797404279781a828efe5cf5a989d98ae9792f7f42ce9994e54ab9d21697a3a5c0d50681bcad705791322ccedc12499b02d03813d)
(br 133
(pk 5 12 0x36b4241fb9b592ec2e3382714b87d02728b)
(br 170
(pk 6 20 0x17f2b5dcf99a19c5505a04e21f5cd371fa5c53fd34a4854e50266dc56b8c8e4e20a9fb1905)
(pk 9 34 0x9a3c28f3cb3300c5ad7959fd219792ed2b553cd5f4793f269e49c7a7282fd6dc69198349409ad0329ffe950024ee1ceb216fd16eb9fc05aad95cf956f3eb1c6b2c84d7db8b556651cb067f3f4deba56561ffd6651270f6fc6533179eb0bdae57419e4859d6dba42109d7b879705cdbb8a5424c8b570f2f9a20dda4903e9ce6287a632bb40c555bf4bdc8db9e66a9ce4cd6fcfaf17a06be43a99a47c7adc5b390e92ea7af6a1f1f95605bbf28e8f5aa770e43a5e0a94d1b93e7f7adc3ce69abca5a90b0f9a60db072f0e839a1960469b6721fa6976dc83f28cffe06ab633eada9c8487d730a14dcf9eb6680a3714e492673399aab7957d1f8660c582d69dc59b2bd42f92b8b57e29e6dcc9be51af8d0168716a43db0cc9e6e38eddb38a7d449770431f51efeb8c274d3912330bec7b1792e7afa96a98e2ebfa4d13bf5b74b987199e8a61afdb33295e5f1909e0c77cea353d624f72a977282e3d55c08cc2f16a9eff0f867ed572f25cdb93c5afa35ef2c119a0a5eae28f27dd5b546714eacb5157343e7a61e2699d2f26aba0bc84e7ad2e7a7e2e6e7da5025a90b5adba371e8fd7d46a821f10b8b7e9ed4ed93)))))
(br 180
(br 61
(br 177
(pk 7 28 0x8e5774d7d0bcec235f7b531dcbc32ccd3faf735e0857197bb34926d5a6816654166fd6ab2bc6501a7216f297d7d75104ecae92cf9d5e84fae797e91c48bee678538e6459e8242cf2be98bfe12d77b9ac2f1f9ca3bd8514f34ae923f7bc584ec7861c4bfc56908c8fcfd573b430fbdc88ccf2225aadfafa86a72b9c9dbda0ed)
(br 87
(pk 7 25 0x4f72b680b5cb64dfa048e72e7ac8afad52ade4efc9c7eda6ab326857b8ab73044aec670c9e4a0e6476a396d27f94644c147e6bea32cbce34e366adfa05eb1f85e9ccec76f2da0a3ddc9aed8274c72093d4c822f1fb69ef9b475b3bf115f93d996f5486e24f9791dd8bf3ffcfb)
(br 187
(pk 6 18 0x1ee9dee0e6b4a7abf587c57bad7a55ebafa49b6573926a39ca1ad934fc45fdfa0b96d4de4959b4f73dceb30f93efd8277e2316bfa5)
(br 217
(pk 8 33 0x134ed2ed242df24d8b7b85c557fcca4fe99eb220ab62d6b0f9170dfa7ac773c9cf67e2d423eb720fa6af85526cacc8279eb68701348ff0dff0f8fcbe321739620bc3f664d7d2692fa7790cfd9159e52ed2723242cb0e3f32be5ff3b5b3587c9f16870453312c573d7d05138aa798e5b33310b88a19ac62e4399b249a7ebe8cd2f8087c9b7a7add8c97cf5c71d95c98c65c9ef6f70b9d97d1d2e92410aca7aa061dfd4c4e755a6263f0f82c845313bcf47895345b6d1662132726b3431c91255d90c7c722e399277f1e73)
(pk 8 25 0x22762aad90b300d99e504d7330a5bda11299314d6ccc6519c44f6ec7f621f09e2c75ed08c918ce43e8b318e3fa08ebb676176b8b648affa0b89248c5647d2053fc673d8b7bf5f833ce66bc31d345cf5b4b989db48fa650b9acb6e45326ff814fc63b44d92daf69e6224b69f0c4d9ee34671627317fcca6b391f93e187eedfc978ccedd33339290b9e29932793c9dc935941516490057afd3c8b5fd06d93d88338c6761ce54ae7f5ebe4ec61dc6cd32929ad6c3f7227b3da6d4f863b8229a5e439ef24f74e2c32a99cb12093faf14cf2334bdb42e774ed7317e91256628b1f9e4d627058feb)))))
(br 75
(pk 8 24 0x199564d49f17eb136279273f633b99acc24d5988f0e6796d538b9577d15624fc8b477f19848242b9a4e604cd6a8ba06793fcbc4d172fb3c977c333b471740c133d168ce3b577b53b6a427f451fde565fe8ff7b5b5f5d36fa0327d84c5011dce690a5f04033acc89cb7a0911474bd162d6273e4d4e574d6d5ea42793fc6afd2399b48df0ad252173e974bd17ae0bdb5f48ef25719de8eeacfe5ed392f16c705ee466648fac57eb7d0309bbd3f749fdee68d697b5998b9cad62b877ea2db1439a733b40d7a5f3d76daaf64476eabeb4ad9ae08f5c75f44d8a993d05ae319b9eb12b655c0483ee7aef4908493a66929baad736f8fdee17114508ada98b6691cafec29357b310b4d8be42ef2c718b94f27c12f76c3)
(br 89
(pk 8 30 0x3d6f6f2ad93eeaf740cfe8216e0a6ad9e1f910f8442b16c716df4b9aae9cea12c4efcfe819ca7a9e6e16cf395b73ef91331470f88b54158fe5d7a334bbcaf6620ad7a4ea08ff5cb71a8c642fd6f8c5353d6dee1969d6dc842228c60bf92175b496a970920feb9f5f44c35c14a8be97a7cd395b315f5ec724c6322fd5a555d45fafa5c8a82759e11979352eba9904ab12570f83fccd376f8fde4955e9ac3e7293abeba60bad9119a2b7c3ea3cd269f85028175f689ea66b35d3e39ca6a1f65d023f0f88b6adc3)
(pk 9 30 0x57335b53614a96e034d117f3093a4fa195ee613cb8e21457aa9019fdbe22da90bca0ac286a3c2119d582755d56cd7327dbebf1859a08b9056cbf6f8988ae77d0254d2f07fa5c13734305485beb64fa0bc800a9a6a3fded31bf05484f292be99b4857d558b3a05fd2f6f93ae7c7f1280c81aa9212739f97d713e133ebaac2b0fe23654839b20ece66ddcf3cad54f26234c8ab9e27018bfb62266cee38b7f232d5388fad9c5cd9de52f88bd97e30ebeada3dcc77f0444717f2babc6c3c0902af621c52fcda4b575c4d729e4f91a328ee7c7125ab2bc2e62314207bf80cb9d00c2b5a470f9da6cbd032d4158516da9e013c8011233474f3b5f8fc1277e2f569725c4d7a7701827d816421ac9dfcbd3f9e47f0c9e80cbd97d393e4bc4c7fc2ae1eb66b5ff391fb687d7d3cb5cd635fb16b0c34bca743273b15de55f47e27193b11bf99b123fc06332b932ac478ce795cdb0d4ebeb5d01a42bf1def8f5cbd4e5761054339179512b76172389cedab063b8195c170a4f86a77b6f93cab5ab563373a95dae5fa484280d0173e3f2d0fb7c256c90856a7fd))))
(br 187
(br 75
(pk 8 27 0x79188a6ec799e60182b0c5253c9e88adc98cebecafab7e817aba71573dedc422b5a25531fbe4af5f846e8aeac3f4ebf4983dab115895b6fcc514fbf2db5e4521daa5f314366f621c4a4b7cc2713d5eafa33797e9ecfcf6b515c45663f313c931ca6a9ed4bd1ebf8cc25e7addac105daa7135b6edf097ea5d0543ae0ba5d1622b6d71ef8db7e12a14d61393db8b6a5f20f691ba063d509af045a1679c6bf91d166540c47a84e4fe6443999305814479a3bf5a9b6a7126b925195f47a3f094bb7d6d843244a72b828f4fed59e37cff69852498fe43667182461aaccf4b4c20a61120b085facd985d79d61eb8935bd497520c5cfe0c6d6ce084d05fa176f94f5c46b9f7)
(br 89
(pk 8 22 0x3fb5d9b2bd4f573dbe4d2673b04176a906464a26a61189eb4f3eb7ead4d55085caf2788ead8c82769eaa82c3e3c91cabee339a95ea19e05b5487430fa0bdc4dbe629bb509b7d34fcbd27a2b119e5ee0595e7ac0d4c6eaf7818f4d6176f8fc3ee22b9cebb430fb6994d62313220354174d73110921cd60963313b2793155be73b1ce747c7e9afb1af7ea0a9c7e793598a188af4be1f2d42eda8f6c627b9a22da38cf08d5e26558cf9196a46b99fa847ee09a9c11947ccd97d710ba852b9)
(pk 8 35 0x354294c0171135cdb728f084ebd7a633ca5c9f757b814cd7d756df5e7814898957343559ad7bed14e38a70c871b6ac453993edb915734b93a23d1b8e3dfbe4f2c324d54975357dc495633eec943e3255eab6ec2620c52233f9b399c8f388b89200ad27cc4f2d509b627c5ff5a1081ad27c1714917d0ed515e84f28e32af02a69c3b556ef8b44dc61f2bad849e507f4d9cae8cebd1bf3188f35ad9295ea14d497f10c6417b9b6af4d5f739d0a55c6e97661da1cf2abb4c4470bf40a5bc65bf23b6f0e339e4fc211f553890feefc2f84bd8dc8aa726c9ee3089fdf4d7094b9dbf4c4875396af222b0ef9674edecae3d3fa795efd538fdbe6bbcb92788e689e5adad71fb32737)))
(br 194
(pk 9 27 0x5a819af19cd5cdd4e57d1f9e44ed70f90e6b0bbdc26ad45a7b36dd7d3caf51b937e934f45ac304f3c8615348c0ccbd98b678f5ece5fa8dc9e14fe4f8643f7220520dc9997c7d0b9ac1cfcbd560b3c99acea4bdb59ec9cd7b936061f3dc80cff2f2de94f26c0c819f4530b97d97a56975cc61d011f8b6d9aefe55c340c158f4f2fd1067f18a86ebcb63ee4893c930fa85f9e170f8bee528bc9a02c2f174fdf05356740c9d7b70e3229a2b2bcd0c80b97b31fb08be81cf1994d7d612f8fd7afe4bce5034bafa9bb08f5fa3f4f231afdc5343a6a4f71998fd1b8f5010baf5fb6cab332752e819ac7a1729afaf75eb5c7e14d5df3556c174da74997ad8c8659a98fd3c93be2d7f2ad37318fc64295fe31e16056662c6bf6a35de81709eb265b3d0314d36e5bfecab5394e1585c467f35cd4cdfb8656db53cbdc7ea71efe85fa9d4e0644ab029fe7c322c8b32d55b0ba4a066b2993b050b)
(pk 9 29 0x1fcae6b136fa06624bcf1fa3a6aacd7794308850d72d1e4da75df8d6457d531eae69bb6e2988c0c728510f6cb50f9142554fd6222fefa30e26808a68ed64f118653f58aa4385cc630e42dcf97d7d311311b9a5c75f6c3eb4d52d130940cae3d2d43e45fd17d2afd600489d1e72be4a7ae7a9add39d495d5b4a42f7117f0167a3a197dfa8187e6a2388ebef830e6b46beb7b9fdaa5b9e6bd0314f7d2a1f3c89af65e3ab8cd69a96bb5b434bc3e27049a7e2372d47e871f4953ca3d249f75412d3ada4df16a9c85fa7f53866d7a54a67f2291581400d5c87431037216cf6d337acd369114d1f5b53fbaf219f96fe9c7abd0b396fdd7856406d52eb3a1da458a1096fc029b82c5a2d80ca3c15ad453aa91aa1aaa454d4dd733f88cc5199215383563b1dfadbe33da2d9a7ac89b3fc94f42264acfc5390bf5ec5a97f501657a050d0ebf0c63e4f31c0c557ac3f92438ccedae7dd1a2f61)))))))
(br 146
(br 180
(br 114
(pk 9 27 0x7b0c6b48fae2aa9ce2726235fb4e6e1d4c3bb3f58eccd0b11bee556ac6704d21e29c5939f79de3384327789dd92e51b79dfc56009de46f611c7df199dbda0453623f7ad452e7174d855c476953311dabaf52e8b38c3053e9c170e5f529053ab9899c37f2f21de88ded85e51c96fe8ae234090b0bd424b4e697944269518b4c3fb444bbe29eb92e82c251b9d216aa8b3a9cf288599fa5a4854d162b161a3921cda9d733328c9c31d39c8a66366714584f85be29eb96804fd09e9ca742d1c539794fec9d14d1626f08a6f6b4c66ae6b9918b4ad133cfccc1feaa93e908dfa356bafa10b4b2ff2513a08c3988d6471cdec4e11a0fe9f4dbca6651842a63f63f3e970c39fa1bf974860b5c30ea654a2b794ccfa6dcf8d340edc4fd2830c4b5604b4bbceb28f229399a42fd09f6eb985fef280466c31636e6dd030542aab4b0baf11672a49f08449c497562987bc8253fd11402beabcb)
(br 118
(pk 8 26 0x31543ae1d9313b2f1468a133e94c4e6bf42c2666e74b29da3c1b81cdda0c478fa3297003ef8544008bf3ba140f5c2f9b3f442005d635c99d398df9f4d9fa015397e29c0623678fa51a5e158d307329b5c69a0c4ff1f4fd26740b93f417d78ff33640f6a47d28111a85c389fe0060dcf8d347fa7c0133509cb488d033cc3b4479e501a5e29ced16339b4727315113f2c764c7e4753169e65c5f9670bf7e1310bda75b4a042e8e0a66794bd3cfda2a730bf54c7eae6ce80c18baf24e74bc47f2ed0f)
(br 113
(pk 7 26 0x269e9f4b8b394c9476135307a7ae645fd09cbc57c20dcaff9651e1327099f84f9f6f921be9ceccb44729a2ce29a8ec5e5ae7fd4c514793382f2d4a0dc3d37faaaa7d0d0185615dc495be968588d5088c1e909c555436ce962725d3fdf8e7574f0844e960f6fa4b671e7f66e2b8435641476cecdaad463369bb9c8a92dffd2853149f18a3ea050188cb485aaca3d7)
(br 74
(pk 5 25 0x13db55d9b22b5cdff28f0ea19dc3802e34bef2899d373b4bdae5a26621097efd)
(br 111
(pk 8 31 0x6dfd6300c1febf9e979dc4b851dee7a6cd87d73893c2bdb6e81804175aad0ea33a0405f5d08eb168b9395e0e3b39428e6f538b805033ace9b9b8549d89805b75a1ebf29ac1eb4651613cd7fad689d1ab7e26da962fd4ea32fa516cdcaf408e24a0ac3421f447aa519cd67133a043a57a85d7df9af242d9ab5cbe174dc3143a924f712beacd7473b3788d327d387dab5495e4629c8d98aca3c8a5aa0524a7a129c5db0e267738a76fc4d84d7ab3aeaa0c52526f3c3296e3a407a39de6c7d494095e34cb63fcc23879b84d84737139f7910b74d9cf5feaa9b5a757887ea74a53a74faf69b14c45a6abf41a573a182a5e08316ac55684af3889b412748f047b6aab7154a9d0257c0ccd9a63176ae54b36a755a6e21)
(pk 9 35 0x6bcf2fdd9c98a5cd7df6147fa9864633b7b8aaa73c64bef71380385ae1923d02713f5dc69df408cb10c8aa34d9b31548bad0c9cfcf9093529bbcee72bd61821d996b1d87a2c4073cefd90442d2b1a62739358faa68b28e386353697b2bd022117e179b82f0c47195314f6e90af79cf7416b9f83b1dcf02b320dfcf77c123ef91f9f0c3e12431fea69707a069b8fff5df947a1946f213c797635e90939ad4d17fa81a18a7ce80ddfa5c7e51cb239d39e53434b4b92e42144a0b392a9815fba42b47a0242d2e29de946234d42feb313f638cb9c0739e179bd520f7e97d29e4c463ce1772e7c7e4f31194bb9c9e9c617619530f89cbe8e909e54281a2dec539e3f73a088c2d179ba5cbc4a3f67bfe6b7b4c399b7a72fd0c2f52b3d21a72fd73efc858f32d163a73d17047a6c63cdc720fb1077d43624bdd8f3854d0140c7eae01ce9cb5165f41a9a59c43a9453d7084ae40c8d791c52cfa41b11bcec5caf491c48c7e35c9434cca62e51d4ca3d852f835609c9461cedbe0136eae3f7382b28d73437946fc00d58425fed08a8b084828b2166f6ddaeeebd114efce7ac9cfd277d82e4ab54d0128d85376d4f1f93))))))
(br 170
(br 118
(pk 8 24 0xdaf5fdb4d626760d85610d51b428702b4fb5d9b0a6a31477a1fe0dc439e831a34eeceb62aa4d627fb5e543ffd034f687d35a92354231c59432cdae49f9b29c8726b2fd88a3b538e5087f94539accdbd7ae752e0a1f19b47657c9262d4681bd83c1b50ed4b3e84c8d3b1a6debd036c51f519cca6b13fe6e33646aa4ed25037bc453fde7099fc2f4f8103fc8ccd8d3015c7f294cec2e676d170ee4aa415abfc69879f2e6c9ff229c773e6b1dbe45cc29f0250b87324bbe465444ee75ccb53ca68b7b260f77)
(pk 9 32 0x539e58626ecc4fae37f9b21cd697abfca6741512980ff4339ad1c555155e6dcceb4211e9bc469861ccdbb73a1a42790529a590e559ea8946399bd72af99c59fe490c92430225a1e9c9ba9eaa2e733cf10d9ae466ce8d27cd7004138a6d7e1c15ed4e05e773602c3387395330cb906e1c9cf2f79afbe39a902a5e0abff99c77a2d1d0736e753c1e72ca6ba7d26841fe231ec6e0a98dc99de1f2d7eb2632f29edf3d0d85e7589d4f40d6b5c158d7616f4b0ee4c06a67bc6f469e5f63b8e2f9da2dee489d2a6486fe9e79ecec6cf7be004b45ea62745379e713d4d0377b9d079f2d70435e2745b36d753412d4dc27ce439370572c90a08be88a229f0edf23d900ca670dabfc7734ce1fbc7a9e2debdb399503358e81391e01511bc63723fd0c846c2979e70f2c536325fca29a161086d45aedf1fa096886ef6f17879685848700ece1f5ac272988d04b46fc87f908d98ebd46ab7f))
(br 210
(br 145
(pk 8 35 0x4f2b84e139314e2173f96908027a09dfaf2cfcd857b99c3cf9a92e210fd461787f4eab27850ae7eff899d572f0f568eef61f3b1fbca6339554a3cd3630ee1cc5cf802390fff4f42112ad16cbca315e9d57b4273f5567af24f2876eb957ce315a6f22b9f394ebd2be436aa94782f84af50a427f0bcc6714b05085fa3d3f4febd6dc142f1ecb9faf298a7af5dce7ec169df25e2fab76a582b2baf5b736c127cee4d6187f1b90ead4ed73e4e33c9aa75cebf1f27210a5947b6e80c15899d5573e98abe8024f9fa4e7ebc9e9465aab2573b5c98a170e2d3d9ebd27505061799b1394db6288d048725509304e827a17b59f3ecc3be13963bd3b9d2f53)
(br 173
(pk 8 25 0x25fcae71a6654095ee7505f23877cb9d4ae0decfe3f7369a98d1d5e29b291aecf2f147f92131b4aa06091f09d7b09ff061b28d03e9a0a9dce959fdc8282e578a3f4d19db527c479c47617f941694b9cc341513357fb36f2ab9e5f96bbf486f2afcf95a7e9c48f28748e257951c9b146d698ec9c5f86d022438f0e578188ffa3d50c920ce34dafc96abc4e398125ee2053306a9a81606387e9b8d729a654ec122d7f64cae7892faf14c6dbd0e0bbe52a1e79412de829571519c1be98260d027114d245c1e0ad28ed609f971385d2a3f1274c4e75a5d9bbf10b9591b9997e791e8fdb70f7e5ce0ac2f8457aa827f4fd5aaacfd823ca9342fd55eb8242e570a66ccdf389e5e3ca5e277ea372d50c3d82ab2d053343ed)
(br 103
(pk 7 26 0x394c596ab7fcf291b361889a884da6fcbecf28fbe496e239d20cb3596361384b4bfe1b0fe115c265e29e3a5e636138898b97b24232b98bcad25a0b034bce5d37eb870fbdb9d3e7ca30bf98681c71f93e9a9e566261b6913969b0bb14d28ec13ec3cf67b3b21de512fd13f84772f2d423c9c942e820bb431addf)
(br 89
(pk 8 30 0x2790fca95915ff35bd98a9b9d1fa5c3fe8675335a1a060677272f2a4ba61f63c54d043ee74af033a5c8d8e2887372cd95e25f2be4f2cae781b692bcd61753729066a3f3bf6dd3dcea5cbc53f6ec9646b5c8f049e4fe46a5de51f9693a61c1b0b93dedca6a2363af5a47e79659dfd1b9896a70d98b4cf11b1d052f667949ea6e2394341a881ab9d0e6809988f388aa4ba8d05eca2b4f72f25bca873c982e66655cc23c8d16b8cf0a4b0938957ec3c9ed714dca6a4eae64f660aa2979ff7c12f28299f2d44695a851c2efd416fed)
(pk 9 28 0x15e23235067cfb4a873536d497ae29d088d4aa8ae6a6772c7ebe9bcf21cc0d52e4362e44b14c5e3a561cc4eb7a552ebd451d9891b3516ef8a2de4c72a10e6ff9adb159b02b799e11bc6cc23d73ea74d48a0a8e66abda3c87863f7031ffbebd836150c8a255a5ecd4bdd71e7f678e4cc7f9a93d6a38b5b6adbe61233c723436be89a98efd4dbedba195ca3c95f246bc8530dff4c2d72985759350e679afe535994de728fc9e4d44a6978e55adf098ba167b1b3da0c0c821e1f7114c537f6b84b36979ff9abe41b439356b1ca7a193285c4d74514e25453cab23f64923c963e38c0c8df7c3b9eb42e74ccdbe4a14388d96edcf9d36b3a672c5c38473c9647c73486d037ca188d4217664bca196121e0d876250edfda1da795ea21b38a352c1e8626f94727da4479fd42171183740daf2e2d3686decdb35470b892d54e4779239f88a21e59e9877cf6399ed7250d85cb99364762956127b31353128534b3c0ff1b46ecd9c447a341e116acc2b544fe4fa5cf275e07fc6f0fcaa3)))))
(br 190
(pk 9 25 0x866b05135733c1d387720ecf132ffb387434b05fed351b3d8655e064b29f3b7dc4fd34c57da628e359c875c6b9d1c8bfd2b40cbe0676f9432db469a398c6735c0ae22ea72bcece99563b53316dc4e3eaaafd70f1c7cbb13f38e65e29bf92bdf0a7ae4f97afede3b739ac986f27371bd29c4140df4c9acb2d340c34dd8aff24a3971059eca1425350bbf4bf73914e74f516b92a9935da9aede3f6f9f3b4f937930c9bf0988fefd70e5a862b0b5c7aa72fcaff67c847891316773aac2e23fc805b546e11e949f518858d39b93dedc417a0cec6f9e5a64fe1dbe5f1f8d64cdebd3e6a0bcd70314e48de946b29b3b2d30d9bdce8fc95356218b3da0c50767a4d593ce3859f0ca315f2009fd19ccf85caf4270e259ef665472bc8e667e9a5632dae7ca0ff1bcb36fc85cbe9e237da4e257eedc11507f45d2cffbe4b53a5d3cbedabe94645f287e3a3fa5c06d725d4e45682ff85c17c2f93e4da9f5727f949ef26f11bebefbd8af730a09cf6191b9f2ae1eb892b5c99fa715f8fea709de47f2f101574bf9c315f1ff094f3c732f3879ccbf6b85e4ae18d75f263f8c9bd85faae138219e718fb53ef)
(br 230
(br 60
(pk 8 26 0x82662d5183611e8305e954c97b895e3f27850fa3446a517bda2c1ba0651e51be4cfa043e1d492bd2d424fd10b8ec4812e4eca716a2d98a7ed7d4306f3c1796932f66a093f05e14574d46672b93e9e2fa2c205eb56be51e5124ba6a43a185c4c1e8297b3da09eed2ad0e95e81555f20f7b4b055085e3117df1c476249c9a82ea612daa23b438875182aac43d38e2e4a29f1844938268317410991e81a7bdad017a75327c15036951aa8b982b3090f77)
(br 70
(pk 8 24 0x12d5adef41459bd353be7b68fd5b841ed4d3ab459c0277c048d6fa77b4e47d0fa047a628b36e137a785d1b89098e60a79dbca456ddfa5ae75f52e9ab6eb83c31008b50ef5aaca1178b3a37414f05dc47a1ea527d4612c6e829a9dc534e87b2e7e8dafa21c487bb69cda624afd739dcfc1242ca65ecf459ce768b4f55929307bbd065e142e4e3ed165e9318eb87b04725f7eb5d7d73f78bf1a8f67bb4f72f35c73067cb1c504ec389ef960633624943a711dcb21cae695a4f8241bd0b8fd0c1e15dc60618fdf399b17fcac4f2a0663b45f38cbc0bfc82b4bb4a0459c1750eb9f2d7aa9ee560ba1c177115f043a818e1d4c2678bf16eeccd73799b6a5d3507afa9787d73229e51c401ef3782f2f7b12cf5a3f05d05df2cfde7df)
(pk 8 22 0x734edf40c147a80c710bad11a7d0f74871fd8ff1dd4f240ac5e7eabd02234e233e1d2d45d731759d2d3905d786fc298b8045ab486cbe8d5a57d5801082a6874675385ffb422b1486a3dbea23d13a5caf508b383fd4ea3156e74933ea2943af94095ea17e89d3e33e20a34f44ae275e579473145abf52e9e7a2551e6cebd736dc17852999f15f02922d459c36da9e7733e817ec67691dc5cd673f69daf1b8af7c90e25b89c9992c0d73554cf85c174ea028dceb5709)))
(br 206
(pk 4 10 0x1866e76a70c52bc8d0e69c7abf27c51a569)
(br 240
(br 202
(pk 5 16 0xaa86253e761575fa3fca346e2612ae468bd3753946778b82f1b9dccd7e0dc47a1dbe9e7f)
(pk 9 34 0x12f3e54d5c67c4cf05214670b8debc034e7ee928c7e699b93e4678dc4bdded2634e6c25745a37334d5b47e2682cfa56f8254354198cbed87177e84fe44ff536d05c67f6739133b4bdb00f7c3657ad027fb3ec2e75a7a6ce9b4851b9dc7e82a733b3a13a01334128d3740627fa372bcf4653e8b400f3ace8fa43a3389febe94662a71fa0333e8dc4839534a80c7e518fa4bcf68f0569854ec55519c6715f6a42df27d370954ff44a7a866d3e4fa24a78dd1a0e99ca990e8083db4be63314167d357fc330637d11d7211dfad134bcf23f3bb9d314c5013941a426b395d054462828b91ac0327c7d05adea745939f797c6f45b3ea61d1fb68df45031b154d9b40cbe97a8cf11ad25f40c153d9a53e4957351539e4ac56160a10947968fa9093e8ff3d3f9a40523a1d5fe44cecf9009c8faaf46f56251eb6999fd37430546f2447927e58589fe10b490e0f40501a424e8057d0bc9f0514eacbf11b047ee709e5edf2439b29d984a8d1f85ee741051eadf83740610b491eefca305c87133837406a766c6fd56c037ead4dccd9fbf2af29c43feabfcbf46759d66c2f1b89a893de5f8f42f40dc8b7497d288f6dded372bcfab5))
(pk 9 35 0x66c147856bf4a6ce03a39a9b6a78e2cd01078a705ec57818a706af1119f5c9f18a762fc2fdc4e56754d8582aaa7945cbe832b14d9dd7947b5c72874a26bb3fca2b073abb8aaa46802d2a6519478dfa6e3f908347c91806f6170c035f9c9e5f24fece90a351588286764f9e5b151a1582e3a2370b47fb99d24f44684dc5242131a2234fa0043bd9d210ea982bda060eb3491e567b400cf288722e834b25534d52f0512ed7b4f4927c29cc51158e9e801d71a3caaa359f12b4a093e37eaaad6ac05c024fb3e86a5577af2d1e862b0da498c4e3ed388adfc0e87fc9feae1f40de5578b886d2b4567637e10837185a086d0ebd0598b5618adb707f9478ae1b8fe2138ddebcd671396946d871672ac03f22bb93e7bf079567d53a1aa4abc17811291e07f97e170da052e4f82a4292a711e37eb99d7a6edb9fcae34a0447a2b5799f6bc6e12fd))))))))
(br 126
(br 143
(br 111
(pk 7 17 0x80d57ce46bcada82153cf12c11433db5b7ec22605827dfa0875ce88f0693aa7172fd385c644791a57816d540a5ec226f915155d9cf2a5230777954286d5aaece80cf92343511e120ead2346ce74a89a85e510b628ec287)
(pk 9 32 0x134bc95cfa1c62956c55a0dcdaece7955e2d23c1b0f8cbfef61a258352af94388bff026d75409d5a5174dcab229d785c241b9de07d6f7fd1ebd61194052e14f98dcabbe9e535e7297434f6a9563adb9d78ca372d820732bd061f7ca5ee1c478341fef438e74393125f4a95e80d2b0f88f4bc59c439fa060ddde0d485b74de0225a1f0b1905dce97e6c1343c085f43a5e32c2c1baa27eaa0b129ce8779037508425f89802794ddc693e322a409684a5c1ba7bd8965e1b0ed386297889d9285e775a2de70ccf7b02e94871ebd1fe4e9d795e058344cee750f79ce178100bef0a7393a1f084ebc4bcf8b5dc5a14653e77c057d46e0ba020a3b931946f04e7bd0e72defd295e815545a9f4b8fc64374e06e4bd0150afc74bd0cc10b848a8a7979d7a35117b4f134b8fcbdef79b6062a7d56f9616be86d7ca142a5fa5e08747e19fb6952f04bca6e23c8c0908e6f525f8bf5a1dfd1370360a353d3657b542e450e9ca806e8f11899e5b0b4084cf4eb6beae60dc8d3c821fbe0a9cf2729787c95e5971521a2480a5eee0e90e469ddaa174187c953c79762672b64e899d7bfa12bcab7e8d5735393eef9679ab3d))
(br 139
(br 111
(pk 8 26 0x2160588e785e9a9cd525f7110b006aa8e3b500421023f5bd8be9c267e2fca6118e8c3a191a634d3b21fc8d8441cd0683e517085b8773edfe1d55a0232e210a69daaa170bc7f3714d8417cdc2e4af2358c8fd043a1fd20f84cff9c3f97e454dc8c34ce51d38d9e6340b55a48d7cc7073fe9b67e3845f7d1e8297136d584e26f438a682d29a9d1eabc253cb87c2e765546c1cdedaad2f921e39ee1b9d347e1a3946180a5c4c47357c8c3373219174d0ca7a84014a109af55459c1937e5fc11caf2e72ac5e3fc715)
(br 115
(pk 8 24 0x218acbc622f0b89d824f230bce5e997da48d8e276035f5733e5a5d91c371c5d3323880420a7477f48e250e83b3c8e2e1b6dc5ee3417fe973216e34e0bc179da0b6a4bd371ab9a5e5f438277cb1ca7e997ce57f1af7b3cafa72f788d073359969224bc40d381cd2cf4bda506478ca88abfd1e1a14ee2f29c8db54951ba06ef318460d1e86c22bf8425798fa3cec64e4cfcf21ca739173ac4e8ab4f0e779e4992fc2877a8d4868a38d73030e636e8763394a79791c348ebe47321940fbd167111a4472aafb1d7a5ef235a3e913a81df439bd4bd0b1de65288b97f0e0de1e7)
(pk 9 31 0x367e1a0df38248d4e3290b0b250e81ae2d20ce9151c6a69db49a5eb63057322a182a243f4bd943f0d1fa2369831c42c0d97d387e0d0fdc48d0afb3da5e82b9d5802fe484642a2e1fc4b0b4a06bd0b82b9e6e21d024caad497e8d4332e26454d0698e0a6e11fe9fbbfdeb5cc337a2ce54b9432e42140cbe3fd385d2f0db9fbc795733f17da79d2f436dc4465eb616710e8bc9726a5f65ea71b77f0d2fd1a94e8a8e157caef7adfa274149b0c392e1b7b04975f111325ee672864300d0b190a2c571aae6a7597efd3bc29b85e133c3f06e5e0aef4f792052182f676f2bbdcfa5d1b8020dcfe4fd482150b541617133906383b3c00a5f088a4a3b5fb09850e17208e88a1661405d1e1747134bc6a41434fda82f388751ba4242de4dbdcc36a7e0b0e85d528e9ffa06f4e074b9bff79fbe50bd314bf0ca7a7c2e418e0091de48c5fd591c653c2e236110e85a05f2fd0051b885a7c491b9fd568f373d)))
(br 135
(br 154
(pk 6 14 0x16ad842d6b5e2fde8a704e40d627655adaf7bc4a0d526329a1bbd2a6f5b98a36b350dc8b7907cfc97b3)
(br 106
(pk 8 30 0x36a073f690bfe5f4acbc540123426c2a959a94d93a1351597816f2992af36419e59a935d511e0d2f93bc687966acc1a8cc0b6b1dfc599f234d645632d5bbd292f7219995308d323e0cd17b0c82b534f5b7e94602dee222a6e05a5e4bddc698fd84e438bfe77314d114e666880bd8ab600bf490928a9e5da8b8057b56a9287cd6fd05ee4f2a99e56a99485c4ebc215f86dc7c77150b97e72e245a56ac093c4871660ab549a7190a51b3995305eebc33f91089acd847ee50652a7cf96adb300f6284e9002414d26d105ea6ef1a6fd835c417fe92f1f3af08425025f4e52d492f180756efc3bf97b3275e54d49f6aaa47b9aafcefe8837da9dfa9b4a92f058ccc8ca3e19537169091b)
(pk 8 30 0x55535090a82453393585cc44bbc85a5db75ea433511f02601e1617a44d55263a2f2b0b2fc2a129faa7cb0b2319049e83713f3700daaa2c9f19a2132f1f9bc3e197cb33cab98541b9151ba094c246f190a8f6439b10756a90cb966db5205de322e2313b3d28cda4023bfe84df9e5ee34a66f26accbf0fa04534a06d493729bb9374d618df1bb6a230944a64dea639a202c5c17c34d4c033948a659b98072f26b73ab135dcf237edb8c8fc9082c46da9e8de4173d587d2f5ccbd8dc6c829086e1e61b9c366f3911b6a4a80c1b94c023b8f4de1f0d9c928371f94d065c6f1e97e4a8253fd2199cf139d1390f9286ce537a5cab86d29e9f7104db)))
(br 154
(pk 6 16 0x55b10359a02e3502721f37a6a3d75eb5da5502bd3155834147a7f25ef035ce0aa125093c99a3bd9f8f61b44763b1b255139472998c10caa72f)
(br 133
(pk 8 21 0x17a4fabe1cbe53868a99be35ec712320c1b1cd653a3c0c9e0d973c9951e0c61cbe4f531ff94833870d1b3969d049f2d1e8429a94f2e75e41e6c7ec42d4ea098a5e020759b0d26ae223e7053e8f0d512af0bca23046f9538ee1d989b93a29d5a0c53744827b3dce1b27c7725e9552afe5027170ea679617fc0def3be0223391714e728c390b4741b55854cd63d1f9985dbc0d3bc54e2723e053c9985c884741d54ff56c23fa7c7aa10d9c9bd4e27c656f41512d335bbc4585f24620d59e49d9e3f8fbb)
(br 145
(br 115
(pk 8 29 0x3497d03459ac2e1b41b0df57d6b46e9773e4806829cdff3c9a6dc38c3b0bebc9e9a3d2b394c8a73ca0b9c2e6b41df604362cf612327f4785d05a52e83f59eb4f9a3d7c3b5e4f5398d0617b78950584730b44682e73cb09940a7db278729941ab7385ef5a5de54ac6f1bccdb1bf0902beee0d26fb128322f6dd3dc4dbde935b7e73da77d02b9cdcf92ab9842579acc683485e41b3d268369ccb5b3b364aaada3c5c4e86c2f2fb9dc8eb1af4e768f7f0b6790b2bc2e835cd341af934dba3d032fdb51bf1ea7373e1b9349f034593e5cf217359cadfac5fc32f)
(pk 8 26 0x3fb097ce5731bd685c7e0714a725f4a95e8353b6a0597eb5c73c2f011c9c6991905b6a4a178648c31ad5f8b74a05d78e24b1fe27adc229db53b3bad6f0c9bc5c32773f1d796f18f5cd4a9770516fea3fd39a373af97b61c6d8d92e0a190bc1a7690a9e0a372df3ebeb7f8ecfc3f4cb892b0b4bf8b5bcc47c7f349b51fa84158ca502b6fb6dfe5fb8c36be8842d3f4db94ebf0b8c59c9f459af2fd555cc210bd4e454dab03ae3b77a5b3d075db0ae1d734dd7af270e3ebc6db74b8749a2e39f5db40c72caa730ce13b11aad7d5e93a791ecbc1f26a94f283393b84734b7d1ee1c409d7a6bf51fe1d39517047ebe85d7a9baae73274be8181ac52fe7))
(pk 8 33 0x55b88ee7fd2a64d6a6a10ccd432de0abe89fa77e9e4059f9a44866887105db0887c8dd945c37a3740da4954265c8dfe52fac4e714eacb6383a0d2db891e5efd0b92c112a9d42172af4cd25e5785ccfb670bd350fbca059bd5550bf5aa62224a4fed48ed2ec695327d2f3906999bdfa7125a90dee272fd7c9892918435aa8023a5aa76a8163af676d4eec2954bc1b9f5f52b9b9f5f58544deb4be0d5e85e42d42325ebc9c8cc85a6a453974c1b040585067cb6c3a2a437a71e43297a992f65ab2d9c91b88a2b53e16d5b0816c030055527cf3a44f8916fecf19f5395ea11dc029ba8b09c816fd6d4be5a4ffb)))))))
(br 114
(br 139
(pk 9 32 0x19b76518fcdb9d3fd4677c91a45704698fa67d29ad1c01094346ea76dc3a2774c47be6784b6299f418f41b9bc7d0f9c52a824ffd3598a6e0095f52794f2f7a564ad4686388767be41092a371f52ba9152a767ce3ecaf32a84868e2a12460e97d562338a57022ac4bca8dd0e21f94ab12398dceb539c46c660b25637fac277ea0d16538ef2825d8df88c23660aa161df9654635ea350c674e4ddfa15509d6e270e8ea723cc2230e285d4aae3710b4bd56a73d05423d4261c30ee304950a87ffa97af442387a77e82a7e235d84ff2d72ac8bc307bc46e6b7cf950e47118ed4e454690b11b5606e8703c47f211de8279f11e61ef388f547ee09b826b3b045d82b04469592b51993dcb38a70c26ecc55cce2aa56458e4723a99d8692e76ab35f78caef458ecccf03ace46f73d0728162b3525d04e507454c38e78d08430e7a77f3e6dc02f918c3055ac0d1dcdeac72a613735ee2bcf7158b04a62b1ea400a093c75e0d82271e987055890f870359885f3e4751886a3ab03ad7ab4bcdc09ab3f208abdf01e9)
(br 154
(pk 4 6 0x1ee8e1b09559986f86f7093b53)
(br 141
(pk 6 19 0x55237afd6bb7d1447fb834cd8445271d7b8919f481ffd13a4a9fbc30eef8dc13e97ec103feed26982814bd315df8e876b6e2b3e56aa4552f094a2fa9513566977c3)
(pk 9 30 0xb6d29e4ea0815972737fb79dd02058647c1ff707edf852f6baac4a79542797dfebd35ed16832f871f79512e167bfe9ac6b29dc9d6c235fae11a3386efd321bdfbeeee6badae6f773ebe85e637eb08c3aaf49428dd88d64e8c38ebeae0a99ae763d7eef91c8e407efaebe8348dcfcee46e4e826305733897c46819dd16f73b477780241312fafa76b650a982bee8fae413f2f49c82a23f06947d592e823e5586fd4dee235b666b1155647488e95a9bbf332163f34cf38d828b18c6e6b20855c4623e08e9ab37a05ace2375328f46a454ba042320c74421f3af6dceecc560074e3581fea10f91a716baa7ddb3b87359d0556153b8364c335c0ed49d9062a2335a48efdca9f288c31d7d0a5e812a52953fbf207c154d7bc6989fe11ab3bfbf23b354c066f4bd0d4a94a81497c802f75a0833cb5b14be3e867e528b4643e83df89e94553597df29793894d3318959f2bc9a96c09528ac5aa971598d04d600be5c41d3af13fd35733b4dc8b56059dca112b33fbee87de37fdd3fda3a439b09))))
(br 118
(br 135
(br 154
(pk 7 25 0x4d55273e970fa361a3e61275adfa31951521a4e1673b5fda13fb8c3eeab2f8b39860c39a4c581b7af585f1f5491e02e3e1abd4bcbce706ad8bc0d8dc8b73b325e1785deef206cb25e66276f1ce1aefdcf9bd1bbd6fd28cf2271bedb28f26b5b531a6cf7f287ddf8164eb9d3992aa4ec2f49068d6c5fa1711f44c2289cbd63e9afebd46fd13b9d015efb)
(pk 9 36 0xb847aa42b0abdc0149319ad69efc6610bdca54b4d82edbdfa7853d78dcd2ebcdbcf925982e761d805682b12f00eb9cf7a4bfbf4f198945f689d128be1309ae377b5f9e54a9c8d877b8d9efe5d7690d3f69edaa304f1bfe9e49e611166e27d70d64fb52f04fef1661630bd01afa75e117628e8bbf06e3c89d3e30ebf3e0bc2761772163ea0351459e9375f91b9463eaf5df8376d0fa4e9e3dcd9ae6b9529f7926ea3811ee8b775ea8bbf5313e00d581cfdc2f1f50126a8daa9280d7a234dd026217664f3b4beb054f71169bfb842532d0bcbf4f4e622a31efaada1b0dc176a8a847a8416492326fa4975c5af2a7c5190b7916e0190193ffa3bc6e4925694f13bce5194fbf237601b3970faff94d50afac2bd31118044ba988d02f69b0a5cf2e7c9d14752533abfc0b1479b13b1b93c549f0673f01fd790b168bfba69ef257a18a62496a988caf57d47fa37056a10dd713981ba9fb9ef018dfa0d84eb0bc1aa3fa7cf7e46e5a9a75834314c53e2993ecd9e8b9805aabd0f989e53446814b85d01b304ff95173cbe662d9217194a548c93fdf4db))
(br 139
(pk 9 23 0x27ea53f4837f9406cda9db0e8dc59db1502f2a5ed50c3b3a9c5c4e29fca1561511039bab9ee71d93e1729e929e5c179793d7cda46054fa65282ffad73085d3e6ef60b3bc84e16753a91ac0df96a75c4df5ce7c46d70182f4dc7a80e3fc7e54b31e4cc4e3bd73ae3735c7ebf04e9fefc4fbf79cfd29d39019cf93389d52669bb08d71bb9d4e2e001a9795173a9d371f85d8075629b5c2eab0a89ccd4ee7cd9cce47794ece40280c1547cda9d466bbe4bf5cc7a3f538bf9b999f3ce9e28ddfb2fee0688f06a65188ea3387f939d179d61fb9d3ac8a81b09ad35f2b6aec4eb8718bb73a9782c940697dda16139948a3f1895f5642dce97b914c3f28c39f944ea242d356f1e577b4794f23f4bd45038e6cfb4f2ea9ad2e1ff701680a5e53385e6b28f13a6bd9daa761f40caf11e0df687)
(br 158
(pk 5 13 0xcbef3c1e9b834b4e5842e6ba9942944791a15)
(br 141
(pk 7 24 0xed53b56a837147ebd2abd6b85de53b1535f36326b82cd75fa7354cbcd628c5d162aa9d2a36a29f82af47aa2273c82ef9e71cfb7d89f73d592f255151d1632763d81a371ebf290b3c969bf4da029719513ad9fb92f25eeb5bf50a689c556ba8ada2c1a669427fd)
(br 174
(pk 6 19 0x67dab3dce61177639833374240d7c732f2a48f1c8ef0a5e1f2f8a87d2d320abca47b4ca5485556320f8ba06a2654a9d86956deffa2cab53)
(br 72
(pk 7 35 0x1f89cb415b0e57915e50bf4eaad6fde5e743b5c21dde8497eabded1945998888df2fd0a94d3c43a85aa059dd1af951bb9f5ea0d73085d5f3a9cf222b311402151388c9fda5b6bb9d0197e3342ffe3ba5e6415f6578ad7c9aea7228b36b5de53291aa33c45fd2a54fdcde9a2d0bbfe654ba88cbe5faf676154f0d)
(pk 9 32 0x9122a57dc8cef29e5d5393550b3ca61cd7bd2a6048ff22329c9f1788f09ff679bc7d7cf774d25fce548686bd2451dea39da5fdcf7e71f9689fa70021baf59b6d42150b9d373b5392a9f3670dc0267d2f5213fe8bd9e02a01467f7476bc0086ec25a50a557e0d7eeb9f212f724e02d68fdce27dd61f2d697cd93f87dc13ece1bf7e3dd432a7bad492565e19bb9149dce39e077a61fd06a1c4388e017c90efd73fb835dfc7f87743a851c3605bcad77b0a8c97efd23c05f746ab9a9c95272d7390e28d3ef5fa67018f24382b2abd0682aa3811ae6ce1551bf4f3ee4699b9c7d40a034bcf75a0d0374fa3fc797dd2f43ea87785734bad9e4b9939af5e88f0bdec1a21d9c6e7e9fbae4fa3fd2a618dc8f684f9af3c6befcefddd1b86cfd8ef921e48372fc0b17e8df08c512f43a053722bdbf4460dd1b9e88d620d5b600cf03766dd88fb8e678b00c858f264f77724f39b3d386288f0698bbf53124ed0ed7316aaa447994a6450774bf8c65ce9aa9d24ebb6629ba3fcce3877c3fa9a6bb78870d0a8b8f7f91dc117caef9caf1ea9ce7979479e4141a873674053ee311d9bda0d16a1c7a9a9e621733e76cc0585ce4cf95e8ed5326513ef72309fef95351ab)))))))
(br 154
(br 106
(pk 8 24 0xbc9bb11e9573a18ecf44e0aa2978c7d94d034588626831ef94da3a53393b40d014bcdac273cfee6d0b86885a3b9d04b529fe91d94559993710e5288f40c5531bf568f7ad85f2308bb9c9d13ab4bc4e71404a7de28dde1733e46a54d66ab313a4795e924af2b782e4bf6ada899a2d034302fde6b40d1657b69d363e33e715b11e625791ade37d48154998b78ce397d03458f5525bef7ca5ea6f71b0cc5a852d37152e277e9c3db2355253fdc9d7ed06956a6f66d765b6f77)
(pk 8 30 0x34a64bf287beca938b29ef421e9f9b45e7e885ce773f43d79416d739dfbdf2410a1ecdc76da96a34bc28f3a8c1598611753003779d7a6ef6aabde19fa3d4f8404ceacf5d1e5aa5d857d2af9c47a849f4bd7e5e94ed9041a66da3f7ea6edba5d40340672b623d42278dcfd334a313c82ff7b15b3e9b533b11e2eb9b874dddfb9c3d5197d033af73e975f4f213aa64506e83fa9acb0ef909e9f81a8e7681cbc177ebb92f0f869c85fa819d9ce01da207fa97939edde13cbbdcec72cb413bbf5cfa6e1f404ebc7edb1b8c4b514c5c5f41002f7318fc5c8d96057b43b8bcbcf7712df884ed98de335a9dc925b9dde940d199dbdd04965a02da51e75f5602c8f56ff99a068b14e18948f2ac42775091bf7e6df77b0b4e3da0f9d0c177ebd666a6968dc4e4a9793))
(br 106
(br 158
(pk 9 28 0x1445317d58ebf5d734d46bc0851d79387c86cc4d700cc384202dd80b6bcb8a667b0e38b8c1e643f3bdf0554bba64d354f6f8ed98e3c6410f31a53bf03dae66d871ab3d04c54a6df5b2d7f4e302b871ce1c66d9ca5a91e9a86cd79085e81299216b07cc3842623883754778554694f735b8ad352d42f410f38e391e18b7ae9a92930b694c44c3690c07bf03f013d0d7537704dc4ebd0d2b0f9d6f909eb8bc601933addfe14f719843d1c7f566b816154377e4dd5655c3c036c38643ce36c390700fdc771b35e3b35f8c031913334d5c426b62db30f02fb7de3b531de69c7f9c98a5060193ab078a7de8ff4044ed877128cc4ece34c80316fbcee867226d502d370e8840d1f01595be502e3b149b9e8eb1c457f51c9a83485a683c15be43537181537bd6c0f03eadde5194cee67719914e3eb8b836828ef73d7ae75e9f)
(br 174
(pk 9 37 0x33dfb7c2e456821cafa83521ba424135a981bb09ccbc6b62076d835031a6628232149a9bebf3b412998ed45ba94a9ad02172d42b002efc9c4131f944e0d390815e01bbf32812dc917ed638cb92553b70cea930978bad5dedf0e9c5aa1e1bf6ec25fa2dbee347e825fa5dff716126beb2b39d9887c822e3e905ad2a057acc44cec2e2fef74cccb61e51f28edc566fd5279db874e6e999b54173ecac837948d6aba69e2da8fbf21d4089abcb9b40b55d331a902ff9e83513594d2f4f1738a79e974adc52a3eba63793410fa04c42e8b727ca055297417958c54416abe515f19e54f33035085b5367765aa4aa49a1e958741435a989897a98bdb573e3f54a6a77de3bcc9db920fadc75626a2fc4c9d74cee4266834f326d35b6019bc54edbbca1f755eb1dee2f91540c323adaa498d0272be25498aaa735bd6c25bf9a46b5d033b0d31f4c82f4bdc9351554ec26bd7d2347adf334bd344e321797c47925d3192f86a073c97a783740ce459c5fbaf17f211d9bf47fc10341b87a7d084eeac6fb92f85cecd66ce3b5f9a61ac5cccee1d2a9f34e7c5e62819df851947f86982ad40add7842dca7d5f7ed)
(br 74
(pk 5 16 0x99d215b260f6d4dc4e3dd513fd2f1bf36afd1feefc5f804159b)
(br 34
(pk 7 21 0x25eefdf1dcf116d0843e6f131bcebd0297b61cfa6c6fc004a6329dd7b637ff4a63d514dc99cb71fe1ae9d17866bb319f7e099c7ae6f21637eefc64b517518eb03f5eacb74e37cebcb547fdb7104ea609de4ff)
(pk 9 31 0x1be265b0f11711c5e535afa76957380480c325ea67389d6bd04b528d9842bf6d40a3fc3d6d87daa56653a621359e5867a911cd8c9eb2a847b18556f137ca65f110f8c9f434e483a638ff3e46799c1f05833f3c6016aa045c57fafdd787338b84efca6eac505d9abfcebd8060141512d4e3563e4134ab894f61d806bf19cdc1bb68f499c378b7f552417219443dbc642486a5d33cae4f937e5681ef6d44ce11e0080f171390ba6ab05b201832c2135390b7c0f8eefcd8339b1d361c6cef04c5c23c8946276fbbe43cce4845f8eed1daa47d0975189b7d7eafffaf3ac5b5ff33b9c70ecae735bca26ef191dea8b9cce4ceabe3d70f5fc9eb07ada5eda9bc4335fe55c077af6a9ca3804de71408a9134840b494040238b6af2a6ee7d547fc3528064ce2dafcdf9d78ab18dd6df47391fada5e816a8ba552e1b512fc423d0064be9cb6229bfdfaef63f0bdce228096a6d5bc61b6494b843de81a033c3bf5f7dcf9be01110f14796a17a732fc984ee10bdd7a9c2677a7a75eb4ad036fa99dedf1171a3b683d4e1f3ac9c909ad2e485ebef5396a0f3d03e8944a60f6fc1fd)))))
(pk 9 28 0x19cd609dae6771dc3aa61786c4beb4330a9b2099bc86fca74498bb145fcddee71b9e3952a29f209f89a9166677864ce51194d935909ca3505c28741d4b54a548a8bf74739c86454868bb1c41e4e99219d89b9cc57a23329caaa8fc626aa35280c64bf9e46a5fa19e49d27d182004ee5a6388ccd4f0fb0c536861a1940dd92e38e57ca6bfe819dca98e1d155317d0d7a0d73e3f3877285deb05d07b573b7fa6a9b914efbf5c80c2e09e019ca788c6b96bf208512bb2350f14d4638a8f4727386601804864505b9880cdf83e89866e17ee27e7a508452e0f405f22aa133e46c85c5de4b51e02b71df02cb546e0083a7a7614c9a56808f444ec7673c5839f7cb07bdfbe778f9043fdc82530bd1b8f4ee0d8e0a2315d332f939c5e75a3733e0bd47aa5c43e2a4777d1c0b2d47a2e1d7c15ea79da3934ebc5396629aa3d49ce452ec20dc7e809afbe1f28f0782b5f8a13d635c11f8997dcf86fdc2f1e9c6f388cfa6c5fc19e4a3d84957a4167fbc1bdb016513b801b7ee6b38015a880fdd533c4eb0b97e8dc978c4ea373c92182ef4f846f2c3e4e42c8a5a842a28e217be77bcb9daf37fd))))))))
(br 126
(br 180
(br 155
(br 111
(br 139
(pk 7 32 0x9d1ebd215bf3b6ff6d49d0bde52fd561d4bb4b0a02f704e525fee7d73105fce32a259aeb25483355493af2874fe7acf5a288edc832e8e14fb17884842ab5cd0b00195559fc346110bf5cacdc821daa90482e2d3f238a299577255e4c2cf93ba119069fc9d4ddaf)
(br 134
(pk 9 30 0x1eb5befded04014918d58dffeb65fe70ef5a29dc942f2169a93a27749a5d8ee08eb4df29eb62b4454d6f44ab2ff9a9a8f5e764e85e6282e7d7b68f1c692ab6692b2519d1c3ad6f15a417ae6edd43abd3126c4d3d72ab45aec5be55ecb8468033718ac5aaa89bdfcbd39f21d7b4bbc92f6fc22a2d6e12f4926be2c9d40d97f97a8a5bc2d28e1791157eb2add60c3b19c4aabae092e2f2e6f69a9893a4d40defd6b4f59dfc17b4bf0e17f05210a53a17a687462b17bebb7fc6a5c3adfe90ba88caf6cb8a322f13b4d516e1cb4c69adf85e3d669c16b15dc4929225bf3adebe7c0e7c562d4d95d2208c41a009d1eb59befd164a711338b64217b875595feba73d6b9bc9c38347f6223c2a6216148951cc5565feb9bcad90e9dd6bdba9e585d614d544d4019bb2ff48426d6fac6bd2a0094d214bbe4e5555732d41b4795fe9b9dc6bf2ffa7206f5af6df88d0eb6ba45a40e052e3290875885)
(pk 9 31 0x4ac9dbc59b79a772069afb2d30c565f716c51ffd6f2b697a4d206b44be565fe4ebac5beb36f2a1f24ca61a9ebd8a55336213ddbf1372d35efaf2d32612f93122508eaac4bad1114a841602f4bae62bfe6b948b11f635ff2e2816aaaaf2988e2957a22c126f588f6a24294282a8167ad8ca534f5894dd24669c38a42388954842f2937c9287556a74bbc90497951179414808eaaf08e28b31415e90b715ac56f585ec2f2889e68845229ba4eca61ebd7371a4bd357b22c2a75552b229161d8205973b1aff281cc1cdc7875e99b23d254c2167aeaa46228b5134c832fd85733b148526989d42cd7bca940be6ac45cdc45555848ca8b48e23af2abfc45c25355495d3ca87720bac8abd73ea6388bc858d7cb842ab5cdffa8b45f16a99da84539a8757ae29725c764d6545b3485875e54526c70cbbbf895b5e97a725c3429f1556d8a76dbb6a3bcbf2797d8f69aeae2f28cbf23b919b7c270e6556970a2d27485bcad51187502002b43b2abd6ddd57e4081fef9711bf2fdc688be50844679474c47adfe5ed89740c469abd13392b0a4e837d6453ad012161097ee7ded575529c829a854a510529e6a5ceca6bdb98f97baaaac77db92bcdd)))
(br 113
(pk 8 31 0x315cd39b889ffd02ce7c891a5f119e65e10b4ba93274a1975e826243159dc5e763ccac9093aa67582388a145bac3bd479959dac5605ae64de025b0c7e890ea5ca6765eb8b361a116a141b89b4de55adba044682aa97e90842bd43690ea5ca7f24109c23f905aae246b8d4acecf2813221d5432e27f614d5cc26ac4bcd790b31319306a562693f65f4b8733aa74a3193b4a66c23d6383992bd68e9ba028355b9d3afebddd)
(br 115
(br 146
(pk 8 24 0xca74b9975eb6bc4ebba2c34fbf09df5afa0e5d1787fba3ffadb71ccbdb7eaba7042eb0c3b872d37f1a6b7ecbfdbd78421da70c3edceb45aae480fcfb48bf716129c6bfd60089dba71612fcebfd1b2274e2469d81c7349091c884af6bcdebcef6dceb4efe8bc4be70ec5e4e98d34d57d2fbda622a75ac56c9db0a2cc4bf7ea517ecda8cf58699cba6d792ae5116392f1677e37e2761cd423be805636bd429aa39ca48a7d8644526f6e3d69725dcbc393aee26a9477c38c3a3a2c8f2e3509d46ae531b6ebe98bd63976517de668f0cf0e8f7a70ea33a6d93b3917c1)
(pk 9 28 0x233b88656f7b2b8cbc071080ee43adb3de94f6c43214baff4a302f395d70407f59b7a76d44ea546511472f98838e3858eb32fd0665e3d60f56f6a7792499608e3aa51f478952f1d0b525567f314154ba3d34e5942ac0946c63f9c41aa706bd965e179dfbcfd3633aa06c08765601dfa274a524dbd39fce7d6cbc8a498ff28cc504e65cf5a5d1ce511481f7b29357232178559483b6a9a72fd75946f77a1253ffa908eb8125f6abe9c97e7f28c03c0a3557f95edb92b6a79394657d28e9d0462b1df7d20a2a562f103758a747bbbf4da5c97bd7bb7e55818b56e2daa5c3aaac316e126a18a5abd2538a34d52dd14ffaab2fc3caf41d7d4315fc397ed785e7aed9eb008398ffde94ab38adb8777c118d4640dd612339f11aac4a7140c8d65612ebb05195ca1965ef6772e91bd6c20bd1e0d1e48968f7f08c74be8ed32cbd3f89))
(br 99
(pk 4 9 0xe514a5a5c2f275faf5a5ebd)
(br 83
(pk 6 34 0x1b706e452697714ca8e81875d1f214d2160ff6d77bd6ab36c6aa73694bdc173e05be93a3fbbd7d22e128d2f35e2210ae65fa6efd09)
(br 118
(pk 5 18 0xfaf5a7205b6ac2952d4d4b7b7cbd6be9316c588b89258b488d560afd6d75)
(pk 9 40 0xe84bc5b65377952a9a5f6dd2401234ec4d9d72f0737964b65ec64ee4d711c66a499502c972524f7a0542f5ed463760374540a03aa1d419782a8d7a2b9f4bcbc1c459da7373e9a4d7959b02c6654ef2f7bb47adf9cb4db473bc2ad115d085cbdedeb47052fd1acb0a196952fda16e6ae751aae626d9794bef694257f795b728c4bde5f6d65eda220a2f16b125ef6453b97e8d5014b9cada81db49f491308a2297b6e7c9f415a8fffd0feef46ae9bd6b4f6772f08147f658636cb3b32a1a494681ba3c97851a8897e9bae626b77d1deb47197ae9fc450e9c97969d68d4555f4beef37fa5e80b6874465f4bedd4e8e2251a1a4a740377f1fdd66290bd939c31fefa3b228d4d79860914cab5552fd1c2f53b6a5e975608594f6d2f80a5077c06da5c1b97cc529dded7d4e65fae69088a1ad1349617ea5b9f4dd565212a48ef4a9251853350393ada777b6ddd62d17adfa9c2972bedb4331695d55a588413e46a6fd0b3adde98a0d390edc4f80490ec83753995560665edc86653142d4e4547395fc1bfdbbb11dc503bbd0b3978d25d2c9dfd21a5c992f2f82aa8a5cf9045e9b97e22b9bca51f5)))))))
(br 161
(br 140
(pk 8 25 0xeaab2fc3a921f3b346c79c17c853459cfe0d28c9f5f4316683493abb118c68ff40cef349a677a08d99924b917accf24f875fabe4674354d37046cd56827cc9484cd8ea6e1483c4e748dd465c3a68cdfc1a05876046f1490e905fc1a33aa6d29d997e81a6a6e979fc1a7e7c88d1611a4be50328cb4dd87d029a1d39ff464ff4406f398a68cbf59b5a19a6a840b435c2d2df27cd497e0dd7a629baac010a6b5fc7f0d03e57b34b54a6eaa9e5b70573ec50ee9)
(br 113
(pk 7 27 0x62e48b55528173a11978a79b33118ee6e4fa69a312170e969ad6c1a3214c8c59d7d87c530b9ac2514fe55a2c1a320dcb4eb3c40b690ea0483171dc353ae6d0119fb19bf83aeb7a3f0fc30d6a6e7fd)
(br 158
(pk 7 19 0xbec1537f113ca6ee706e1702e62cd68b42e794dc760f06601994748296860dcf29bde87c335a968701075521414dc12bd07423f94ea4448d11eab0b87537ea7514ea4483a1fb60f)
(br 203
(pk 8 25 0x5081629ca5020e978528a14edc655acc299a6bc42c496538dbd119076fc1c81cbd4c33230a29b93367f962d538fc5292a90fa03fb4ecf9dc50fbca31e1c9d4b6dced2f7e93e7ebf9e466ca7478ed0b5325b9074c7369b0402c173e2286d6294cef6cd2ce43efdda2df8bdb7f04c4a11fbf83169d341ce52d9b7e9925a0448cd850dc4eb697ea7216325f4bcec1b88a6e62518fc809af7e93e45554441b9ca5fce4bcfe24670c3acc4315a2cbef2b6a59db31a6c2a6e6bc1bbf4e4a40e97b425269b43548532de5490cbc80eccbe7ad06c442f362fa1bf8737b6fc7590b763ca8c42e0a9f5)
(pk 8 34 0x16991ea23405c69da6978a634d2b0fa5fc53aa852f02c07751749831699e79d1d617f28a6b43ad9a0251afadaf6c45ce19550580868298cf8781072bd42fd66cc81a4153a6e0d18f0e1f1166fe068a4a6058904eb28b4cd09dd9b4d40b0b83bd1f6c1d662525366406acbdb7ecdb0b548a6fe13347e893fa187896fe0a53ad7bf40b328b2d32fa5b3640e16ab7c84407831705ea3412d08bf82fe50aa3a3e45cff0ce36a4a9624b81a9a024bca617317397e5aab408a4d3681816cdbe449c397d0332be43e3f4bc8b7973a825a72453419a4d195484b0b1698e9364db13a9242cffad8315f50bdfb04f269bdae41543b6c3e96ea548911a19fc373b)))))
(br 159
(br 179
(pk 8 22 0x7c9e509f81978eb9083b360aa4bf093a4d59c0a5169d614c24be052e10bf5fcef40edf8371fc958140e894281ba16c1d8c2d179783727d45a366ce55d7ecdc2d115b327da3555376ddfc2fa4821fc1e1a54010841e4a8bb9dde5f8a41bbf6f44a244a739682839aa4ac49e2d9e297cc2979dcbe4ad24dc528adb5754424f5f562535762b460585c5bfa12957605d98488aa74f7a9797c9d5382a5c39942ee0f3f8144a89349affd98ee5ed0a6aa6199e6a8097c178ac9a94db71fc17be9fe4d4cd430c3952a0535951fc25c53355be4d785c0b1b1685dd0d2aec42c1e17130535e9a450371)
(br 158
(pk 8 23 0x43713fcd4a31fbe48a514326cb4970130890525a9866e7a2bdba2d07db26a53ef3e4744d6ebbd56c2e5218fc452c156ddec6511c655b1445035b3b930fe46ec50eaf426dc5f2175f3bc4bce108b54d7438a5262529d489556537f2d9f8293540c490659452dcecc4f92fd637e12d8a0aa3178cc3e77c04c6819866a33771f83f670d7a4127d2140c9d4d4a7ce2d0aab1307)
(pk 9 29 0x50a6a26db404e203c99aaaadb975c59566f9177e881d131417fded2a66a629eecb831b3517835482db7c6a03de4d5b2748a3f4153a5d39878ce187e14fd7f26b9d39b6ea97fd037e9325e2fb35b4d50d04ff7a2fcb0f848745ee32d0c67749f5394cfee1c672f155561204fb71a90b6e821e4d41f44d183c19c5aab434b848a72fa3ca25871d016711f1fca696122a81c9871fd515f198525c0cba43668192e0e5374787f35fa0f198d32355706e1c4c53121f0592431476ea7f8aac035082b887c1e6129cb1d1ecd010725932ec96d4e3453a356129d19a023fb00e5c2f394290719e128dfa333f050a6d814a704078ff38dab510789faddc9a8622fd683738894cf595599fcc68384f1a1f512887b5407051d77a582f2ad19b7263fb477425e6bba1bbd852d56127fed83cd1d11dc9a0d034a87c14c688b8935bd2db18125e14ee2e3425fa34ece8b9fd9b68d42f923552a21d4a0918448bbd61d6717d62e97937c2ab6624a6e2f6c1729e0374971d25c25dee8f7ad0d560a33295f025dc9ed)))
(br 163
(br 143
(pk 7 19 0x5b33558fcaf71acd8a4f92357fbf4391712d18a9f59eb924f82b62b0b07adf97effb9ddc1af7712553a666be330bbf5577405f8ac6ba4f8aa23134a5389604441e12f2a06643d6cc7e0a8188a4bbd6fc9f8107)
(br 140
(pk 7 24 0x12132ad484affa72557f3677f6cbf77660f3129b29d28ce85022d175e82e2116d125e914f7ae438dea02fd73a8902b4958e638995dc6681946a73caf4a7c684ae27f5f07a5990b59866a2e2174dd554079eac231d1ed633952bca3ed42bef285cf7d329f62a04ee9cced524a9acee8b779464e76c26fef5f142f688c9df154ef5eff14dca067387a591b2f)
(br 134
(pk 8 26 0x2d1d72f65fe216cbfcf253aadbfc5c8a2297291af2d53fad993e81b2ff47f8922f2f2860c932aa625ddc4ccbce4dc2e211cf90b97b90e32f5f12a4bc4ddc1599af715a06452755673015bf0957167a425f39b3033a9d0238f159cbca0a8193ab7e6453194a21619c0ccde9884942e5e33fa0d7a2d98a7f5929958d552912f3894cb49cebe6210a5eb7e973cbf4e4fc05004ec10c966194ea9c97bc93efd0ca9adf988b5c8974b9cd37b6c29ad46a2f1715014dc4c456c5397ae64be5c77d629150635e9425642b4c89d11a4af8d7a859b697262bd7f)
(pk 8 31 0xaa30b2d14bf6846609136d7b3274ec72bf828ee88e54b3f29d0b8a0610a541ba085dc5775e9c5ab113125ebe10397f38a4157a1e29a5eb6bdef3bd2875ad1984a6eab09a50513a818ce0cb7112db1dc7e9789d6352b7f1de044e84c79120a339622b6e297e100c3fa05d68d2d828486e509e512655a61fa587942e283c71964e70ce2929bb2093e95ad9fc80ad110fc3d030929e9206771177aac8c2638cb235c8fe1297a5cf2469984dd8d6a60981bcaab4ae899024e52982338d0b3558ff930794c8d616179782ab8c0c210434482c2f4bbaf41297a06ab32b938b023fb125a90067272f1059819dc4a1108cf62b347bebc9d1059c0cef172d84a9b085cbc3c67eb2886e0907bf9f3560b243bead2f774b8fc467f115b2533a7))))
(br 158
(pk 9 26 0x3726a2e616b0f9af03bcec405fce475ebc1480afaa2b4795189aa852e627fa20a538617c891e07e88e661824d444caf93580272b64fe3286ea12961e3107088e57132a54d61363e4a4183aa4febabe9843cf21fcc81e0de94444e7abe5d335f382998eead521d19ec929fc83135a5e8381b8fa55053a14dc969fc1e83eb128447ed85a6f91fcccb5550791ed5310e915d3b54a5506060cd8c3095d73bfe7168df2456dcb54504140e81ad9f8b1590b091e54c6983d5527c86ff2c663f0a33e70486e3894ceca31fb644d551545d44b56d040eee38b0b084b4cd6e2be40e5f4acb42f1423b93537381753e2b872f8e6ac53c20f32808a6e7969b874d9a9329d88a972d4b07994be72be946fe754b3f06b5a6332d8a9b875527773db1ceec7d03ef)
(pk 9 21 0x184f2fd22aeb9cbd0f4139ccc3bb4e77709f78ccab930c3377961c5dd4ca113dac9078f37322b643ebd31251c5ca2de51c914b12136d09d5026a63fcb19ed6cbb9df6dc3929180e770a2e72f1faf56ccd2a8b794c43e95aac3a73879288d119a06535e8a724a30787efe0529c104d4d2fa233a71254ca34bc667e227ebf9fa22b67048697d10a67f72c453112534c34d4297af8bd5305255d1f98d38c56178660718ac9f66d0ce4bec3b434ce414256fc8a66a76d0bfd2b2f91bce1fcfd74bb25840e07f98d2dc453334e6e1c947e77790e20127c948d518bf0339c3c4be59de0935daec19bbcb1e54d2f25f3a090f697c63bd39d5374d90a61226d623ba5e26da8083cbf5d1fa0697fae5925a6a251629cc774d4d31cf159d8cc19ce73f3f7ca08b44beaab6e4dfc774acc68b30cbd44e2a6319cc0c94791ff7b6463da73878442b4df5))))))
(br 96
(br 140
(br 114
(pk 7 30 0x4c642f4aa6ad906e80e79adaa4ff629f9453795c8ed2af2868cb780de5f064bf58a216534b93a8325e1b8af8154cd034d545b78f8746be39de0d0f8ca3a6afa53622d8fe909b4f66c65de6bd349d229a5d7837470bc21ab5a98abd1d9b373005031d7a7c1a4e9cb4e0685614c9f37ebeb9f963f)
(br 101
(pk 2 1 0x71d1)
(br 113
(pk 7 24 0x13e455bf0f8df6ce41ee24ead25f2e1088d7aead21d2525d2f9a7913cee0d7597eea71d0895a671693f2f17f62b5e9d459c42d223cd627e6894754c23fc2f716f46a46a979781a3e379677ac53a925f0112f0dd14530ad7a2bfa87761c42d86ac0aced3e384ecbc2ebd3af4e60df869d79c93e9cc3a9537475b3123e9034b4bf0374bfe9787426d4c0d8b479a8f28699e7)
(pk 9 29 0x36c21a1780d4a06a9a5d7322a9915cee988d734bcbc0d5f89b2f262d0f24b146f6c75e9a0d8e0b3cbe6e470a25d269251d00d71255ced875e9f5316afc4ad217167108751e042502835689a6e976cf064e94dc6459e137e700a6de806ad0eb8a5ebd3103710a3702a7db471cda062ce8e3e27c0d534d4dd2f961af53255cdce26c1ef5a486bd3f2f5e99b1d4f791879c8a8096b685e4eae69bd58f2771d7c7ea7380d957fdde4ea064aa7c3af26e6a6b312f6fa328cc593ddca1ea6cef98ea677a7cb84fa9a5d6a6ee7e9c0dcaa05859acee170d7fd787c77c2d1a9ac2e4514c8b165bc2e74e5eb3565e4bc6b539a392169be52577d1850b5cc9d0ae227d886bc8a6b2f65e35f7e77532747772bd6e7e9c2d92238e3af96de1ca979a6d42d52d9c474e352f39bc4c979350681a0bd667cbe457953d84dee24bf8d19f1d315a4dab53baa5fb))))
(br 90
(br 114
(pk 7 28 0x13af64d97f837056a6b44ec0562b77e259cc2756dbf1d622d15bf12dfe3113728a64487eb04de84c213af9b83c268d48d48e10c29b935e93a75ee22347250e9cb2f4b0859311a2d35ec9d614bcfc4d695a9e23193af4e69645ef34a7bbee646a3af96dfe809ca29895cdeb0564ed390d3e29f5)
(br 115
(pk 9 23 0x2298b0a2d2f08fd8741a6f494d38c8a6b73bdb88e4e54782037a3f488ae34a0d1eda9bd5281472591b48286c3a439e5dc6f069e534216c9acc406cbd2a38af23447e90e9dcc85c764eb0b9da5a338a06321361a38b7c30caf42f4bcd385732e73c2e8b31378349eca1bf1b21fbc3677390bda485ae64ebca10b0a5ebf158ac2d6713e45a30b4e79c97c85ae64e842c28731a20afe39bfab8ae617756c9d8c9893e966f45888348770e9a0e2e5775cde57a0ddce4c22a1ce272e758ac26c85afc8e4f0d74788b5e0bdbc766f70e9e220ad84f68a4ef502f711231135a7b06801b08375eb9f10b87a317cd7bab488a3a79dd0339b7e3b842d232452fe689f136146a27dd641b7e42d3415baf13dda521834447689759d7320375eef5e89fb7e03c5a306e8dc2e27c2b0df884364bcd185ed79cabd47118bc6586ffbf75a7)
(pk 9 30 0x13268c98fb7e1f4bcd33af444bd0f2dfaf7d9a38fce069885e95bd6f6bd274ef0c2ce4fbd627fd89f9a7ad1486af6937a166ff68d37610bc9d7aceb16726b48f4ebc2f167118d5e45bf5a451670718659d2b0db4b3617adfaf7675789e67873b0e3a4f5bf3cbcae286cc47a431798f8e4372068fa56766f439ecc41e9e1309a4f3a1cdfd689d52b68ee5a9d73719241a3c86d5e72729943e6ffaf289e9ecfc2ed9d241b0d0991711c50e13af101a712623a4d31c22af4468b0b4a5cf0b3d393d2833f2f21ce5282e4d1c441bf645bda9daa17daa78873d1299da0c8030ef6a52bc746a2724be388b4878794e63f0b9c83f9617392ce395bd840b3d4b08d869cf732d77e43b8b6766d1c454e62dac68f7a31358d0bcdacf695492af446e2257953a3f1897784dc42ed21d16297e8e9aa024fa2dd48a3da222c31f85ef58f32f39ef53d399caef6d71a5c113c9b4b539e40de747084d7a6e42db4448ab993a6d178969a8e0d824becbd808fc808c83c485)))
(br 190
(pk 9 31 0x1f27fec3f3d96007ca9cd37d9ceee970bcf28dd2c59c998b8dde861d001ea12979ce77960db139f61c17930023aa63af0bc7efe4373c114d2f274bf4bafac2de17e9b933785e80dc692137fa27b17e1784e8881fb97b08ebde415b554d37269eb8d3e3dc11f851e5132f79d2f389dfc7ec24fe636c264b81990a7ece2c2cf2f594619ef647affb6735b54af493904cd451f6de620ab665221331170bf434f88a6e75123f378a744478278714d1429fb14c8bf90f46171cb46c4963d39416085f94fa353054bc450b12d4ddc83cead8a6cd97e42d4266c3a5ffb0b8fc8182450937f19f33638e7f6ef513ab7ad84995c6945181bdbfe927946e4fbbc3a794eceed9d9b6a9675c95e92d92737958656321d17e72a0a540ce1c3aef963af794d5314cece292226fc1209533d2f54e7977b086d017ad2f229bcfe010a60ac373c97f7328cdc1bb629b11c4fe4c5ed11313f0472013cc32e622c2b61427db0f9b38f1cf)
(br 210
(br 40
(pk 8 23 0xd21617eebe08ebde4c5853c4c430fa1c9f4d4b85e8e0fa23afb9810b6afd2a37137b6c29e0865c288b4e491ddc495a44c870b86d4c17eb9db80a1a09f9013d10ee7239c3cf3961f629f7bd64e93de5a453263f042d8b0bf62ce6b6904d0e76c2a69e4eb47443cf7cb92f031de713ca9a8a02f59ac3e3f40c9ec528bfda0fea299c5a4a74e89a021b610fa6e3f7f028c74fbff9d1b8f5cfb95f4ee0bcd6f2728e74973e1ceb854c0b011303b065c1e9a9b84cfcff2c0fe584f6a1c1e7525515a3005aa4a0d5b6df68e9a3da1e79d6489e2177ef28dc68fca8e09bbb8a7cdc794421f06801bbf614b3951c014b83707bf9e51efca8b4e07b452a93ec2e28a1d88340d42ca36c75f4e4a9a7f71a989)
(br 60
(pk 8 27 0x7b97b8a5d026b40db2621b085de5b924384571084e3933c1f861d2d9c584ee9e15a4a728cdd2eb9b48749ba1ef4f61b4777a05a487435f93d0d85fc0ff4bc2e713bb492519d859ca9cfed9408742174cee62f686d33c875303ae5e8082b4b0cf30bff7988352a0582bd38bd8fd442e27f9dc69413e4a747c1329dcd9dd6d19fd4e6b762fdcac2a63f2750307ae679ea16a52fceb4dd350d83db27740c3e052fcb434e5844bcbdff4dcf33d1c5bec837a1d4375da3aa9887e714db49f0bd2f829bb8e58c5ec7e0d005cea7254d3ded0fd7361738353495f271924f9b937e30370037b38ad07f2dfc8e1e4b73ad9d94db4f734ebb26503c35024f4a4b07c713d6f1cbce36147298b89)
(br 70
(pk 9 28 0x9510b39087e762619e530bd1c1e253481bd83dc43edab5d4eb1c8598a842f26c62534b7ad2f6a9c42f4ba7a5535f4da048d52f4b2c514c4f482f4b8239d0e21087e716ed414a4bcc410f54aa0a5d3e738e9a66e017a735a4cee977108413b5c6ef1c54d0221f9c3a39617b4d310f995ce0f7194ce29443c738f4db03703721fd98b4a6935ef7189a1a09b0e43a6a187f9f822cb29adae6037f6242150a1d100c0dc2b0e899c438049f46e9b9e84fbb9d7b4a3b469e0689006eaa672770da043e75e4fa357acd62df475a16dab993a8092c4812870ffd9caa13acee813af27d3f08265e9a099b8420061d5b7196707c368e3b13e438ffdb61c3e81bda6b7e726c3f39cf849d4bb47d49e868e9793ed21a4f7bb638cd1365e1e1d3aa534a3f183ae30f8341e1b1674768c01d1)
(pk 9 26 0x9f5377b8c8ab996c75374f16727b487c5e29a4d8ee74dc1e0ac9bf193727f1cbce307fbac86a3a3af4b441092ae6809f97a29baf5cd68f00458ae327c3e808429bc6e31f3c1abd4182b27c3e4a0f4d5b614bd7377bf89f419614c3ae775e9ba5e9c0ffda23786b982153415d670045e24f82b404f407fc114e9c8dd0e96da3f4dc29ce13ea3f6912ff677691ea375b3b29e1308f53729b4a389a69fd2f9638d392b8cea1343ed1886daa9bb4b0b8e7895cdedaab159ac550ee3c9f062c5048d9ec27e529cbc26f2b909bcd82636766b6c9ca8874ee77bafe29853989b81814e2717d8359b9a4adec1bc63b8b83af2a685ddec4869f1c06fb208b878ebcd67a710e62d563d037b4727c143a93b40d490e9fc873af51319dcc51c7cf2989b6487cca172786b0b46f60f5138b8d2ad))))
(br 220
(br 30
(pk 8 21 0xe2827ac93aa7ad4f33375386e5f8e2cf0ac6aafc98e67efc6cf67a3aafcb56c3ebd82e238c09dff7937170b7bf17fd52c71122d108efef5fc5f9e82b3bf17f93bc09925ffcb542e699d49fe01ae3dfa6e8b2fd2df2811c7542e714c89f0dfa9ca7df97e31fdfbfb7b688cf3fa8973cde388d88859ef425b46feaf91bdfc1f62b02eeaa6d06657163ece13e6f5f8486fdfc15b8c0dc3fdde17758ec1325d4057f271f6d9c450b9fd8f4dcb48d8e27fb545fc0b58e2d54977e1f329c8ffdeda17751d)
(br 60
(pk 9 31 0x4bc5a5143936d4b3c8fdde10e25d43a0171b9c9e710a4bdc3a98870dd7888734c7538fb47f91fe6853710fbca5f190841ba9df28ee36d31b61310f3f64f60ff4ddeb299c85fe06a809178dd50d19c478b4250e22e557a86eafe4d4fec41412f33ce39a0069c43f78811d74584f2ea0aef53cf29a6a62abc4fe9f09bf54388f3f834156e391ce2c2a163c6fdc6ef134d06fc8fc042b6d99f795374bdd57aa73c93fb40943b0b27c1544e253e70c569fce9b38a85b39ace2c536a59c5a8ad4e8ce21c74266fdf2389fef52b4093e1373cbdb5d46e49eb739152eeabd4bd2e080d71170eafee67a10df8d9ecfe7282906f69286c2d68fd05ce530fdc97c9abb53824891e32dc477d08e20acbe961f1b0d13f340d1c504e5e52df6831140fc96c3f0d394d79562b23502e1c9f714d6ef3206ba87800b8ba8b84f84fcb67da1cc923502173fc738c1737ad092fd3740b0b19d93ab114cd61b41b87394ab643e06cb915731bf17e8705373f8fc146f135ae71c8bf82c27f9641da37a3a784db2789f1bef43d9d)
(pk 9 25 0x39e5e31a1142c5ec47b65e537834653ce29aa62ce3f0a672dab44ff1a6d9d2c00cbd9b2bc2127c59dd65421c5e758f049e32475330edd530cdc21c4b5504a6830fa19bd1c26475086dec458bca81be7a8678c221f44e341514307a3a5b68fc2b288347e5307b8daa7b37a8a029a2276536ccf470845bb4261f6282e7b627c1b7175511670b38569b8027a4f28cbd6ce47423ca33defaa093d4dce14fdbb39e6857fb0f5b716c988351c4dc1ae25a1ea7d1d8581bf2b69a37f2449216e29612b6e76c9883469926ce9cbdf18de9eb67682e711e0f19434cfb64c51cc84fc9da3890c34710f1706f1eeceea9f6d3f98c642fde4720b896b6b64c534de72efcd8af1e859c3f6c92a665391a6171d07e434bcd670b97d351142d1b93e3d4b35a0640f9d7b25e1ee28edbaa13c3486a7240d51d527835aab3ae26cbd91e2070db149b5b0358fda2992e6ada7f1ebaf7a1c37)))
(br 114
(pk 0 0 0x0)
(br 230
(pk 9 25 0xb3b0270e0ff6ce4048f1106e58ee23e0c0df0f032cea1dc55e2c2c0034b9e6b380d9670aecea62a9c26d1a0b65de84770f0d33d083d3e10e37f20688f193d8f3905da0fdb380227a902c79a6299d3edf1639f6768188a0c978986b88250e34df2bd0fa9c3ba7d093e0a1f07fb671a623d7a83b49e6f863ba78d337b9d0dc09ec871dd6fd4f421b4311fe1b02715f3b46f23f1e4dceb5cc7fd4a720626b998b675a9bba88f67e4816db1b0d6c8498973da22eaff9cb8c478b80d4388f2dec83d03d23679ec2c8738b49bc2e6d80a8ba83dc69410e361a23caf6c9dce477f613862d0f18fbc44438e2a25f394ec9ac0db262d22678870852b4f1143778b393ea60485aee9e4c1b8b384e890e86e2ef1694d442b084c5bc3f9677a51288723d3c59c00caf3d3bc1b833904cf035dc59c4fabc3d71113bc3cd19c44568af6f810e32164a0f711c4356b9ce477f63d29bbc7e22972f0c4ed2c94ee87361dca2dde25090d8b38024fbbd0ccfa0296811e97e7a6e97b67003117b2bf6944c2414a4eb6679dd031d64d2f4dc4e890eb25f672f3ae63f078f6253c9768af1eb493d4e59ecc53fbc442290f444da34a87db28d51622b99caef436feabf)
(pk 7 22 0x17d2bd874250dd206d109604c9dc21fd98a2cde86a72d2ef1f9452f509708065879e2d8a00bdabc5ebd5e21f37a5e3f4a83fd375b2d0033aa5469b43af6724bfa9dd1cde3f09514aa6ecf9ec8d3d1448d7b43a7899f4bc8f38c81966f1676d4bdec3baa314d0787d068137ace834edece9b1671e801a5e1d33ed51b))))))))
(br 192
(br 145
(br 115
(pk 8 28 0x1565a9a329aa0c5cefb164d726b13aee8dc923612a6b7a7c5f1ec0cf9d91dc776f2fa6a86f5afa4a4c5a0e31e9474268181d0e0bc933d2e326f27ded346ed9395fa6b4d6202c952f21dcfbf880c5e3badf640c3152b4d0da852ed941e90c568ebcca5c5ade7f4b4bdef0ba88cd91c38f58f7fe488f4d196061ce78983d75f6c6b961cc0ddc2675e1fd89d40c8797bc925ed034590b4d5b19692752fe726a6b7386cc6d90c933ba193d8bdc1)
(pk 9 27 0x5b40455e10a6dcf2874853c69d1f2eb44ad24d1baf406ab67c05ce9436268dd7a61ab0e9889e150e4f5f93f642fd2aaf4c120b64651ba5c7ee78b34b68f80a5871dcfcbe4a1f7158602e7c4d5663ec716155bca1d9612cf7b0eb9c9dea190cec54973af28fcedd503314d0f1d78ebc9a7a6e8dc1e3ffd2db49a66aea04d23e2316fd9249a044663d2a6a2d9782193bbdb4cb2ac1c96f2b1e75e5f390bc67a9ed89a50e63c1cc46276acbe94c69affb652ab9a6e77319e3125be896b64ce32234f63c976e6986fe18fb6231f86c643ada075ea793eadd60bc84a3f7f739e57a0f9793471791b7f72c9bcf31278e9fafe38990a57a9707011c6e81b9d35af42f312ffbfdea14875253768f67129b61de5a02b6321e0d9c43f0c07cb38a07a4f401b949efe899d98a6a849d5d30842e0d01149da37130a66907eed89e1b4d3bb72f5eb89177d558e2141ce58e3a30ed573d290eea236f))
(br 173
(br 165
(pk 9 25 0x6df32cb4e70f199dd84bfef2adeced919cd003b47f40d3531837ff3b616468aa23de52633e321b874acc6b65be78e21c057cf283c285a4da37fc143ac2d1d05037197d4c869af69849e5ce7960ca681a0934fd35477183cde38dba27c83f8d20226760e404a6076c53186c537136a951af713f8f499b586a24d43701ca1f2a543673b0e0c5368dbc40c68f6d5538f0a6dddd21cac16483371f3a83eb06e3f18d0b285cb0943254461742ecc2d90a19f1db30a882ad9ca3f384cfe973423c9a58773a721df926aecc6ffa84398989fa9431b231cfb4dbc3849c3c731bf4de70fb240d01513194cfe5f8fc9828f92fc0b56669bf0e0ddfb3ca10d1f0184ee974fe532fd84a9717e8371fcb256f2bfed974c7ee73198507d64ae7351054f29a6a463ca81d49ac6be1d420dd7446634adb52ae453334c5388a75697984f479265f92e02470dc2744a77f1af739f88ea7047f9e7edd12acc2a167387f5)
(pk 9 39 0xb48b3d333fa5552bada95c974d5fe2c38c7930e636a92d713d67aa706e721b7c92fb638e3c9f4abf4e7a2faf09c08e24fbf60c4fb6a5cb47ea168c52a912388f542fd11bfc96162ac9f18cdb8dd2fcd0f8dbcf1e57d73b2b8d2ae74bf2c660b2ea5a7c72e8ce7f5093ceda14893fcd5b613902c3c8271864bd341e716b1d43d3f48d32dfac2d243edaf29da183f6420cd4a8fc0b3197d0cf2ff9683d2ce60665046ce7a846481995c5852e20c0fa9adb2dfe42d164719d212b61438c94adb553b36c2c3617b347a19d8506295b3add30f57e9788c65ba339e32762a97d4274e3b874335816ea9640f654cfd2d89924654d1b87ced2c268b46e1f74d2d5276cca772e75c4537e919ffd184c48b5fab696e1e3a023d0a6e79c7a91692e74e50111baa3d1259fb79b53d2f1d25d560582b697c64bf0fb9ced0cd6d94707))
(br 187
(br 103
(pk 7 18 0x19a59432447d475970682139a4d0f4590534377414821bb60da683ce4bea5da4918e89136838c8eb5689cfb4ca9a12852f9211e0b346ec4f9c919d69c7636217fa2da7dc704da4196c64add6e8659249b6ea1e4d322341e391daa1d4b21dd43eba3933da4a4bc3db29d)
(br 75
(pk 8 24 0x3f62ffa2c9a4c63740e31ea257fd7aea8dd04151e791c4d169f2c12db12bd6b446eafd4ac1436ffb8e7a5e953b1cc433c75145b6a63274e295b0a7c336ada5e6302cedac22cf3599119297828f5d50c8702d8f1f9892f8e72499a3b8325e3fc23241cb0ee38f4b439a5c5b3dc684a88fd853a219dc6b8ba6629732a8a39348dd5a321c8f3a9127a8a2c9b79ff47110e878e2a84ff3c7e31c72d23a1c11a3d0c91fc9689c6be474f14829cdd279768b8974be22233b491e8a40e6272531f9326879848ef59c89bf5e4a69797ca77f092fc1bae8a7441ebe59f83fafb)
(br 89
(pk 8 25 0xabeac4ed56e77aa8fb6c9bdb51958c5f7141718c48fce83a5cf64c8f6c5f3b7cb6a9738baad8d8732cdea2b682294a3310ee768cc36a26337a562226da9c92919d4a72f3db6a894c4ce2724a975bba3b3f874c8534e9fc22a53acba0cf24e88c0c724d7a40e551cf5b796d2c747fad29c482e44ceb3fa884d696d2ee897a8b42fb1c82881a982b7ad444d052d1aa537df40a8253865ea09bcfe3d510dcbc97d99e3ac76d0f)
(pk 9 23 0x51168911416132316dd2fc61c12275618722cb8b69d7a559e9847a729ebbed30fe583ff71b89e8e0081d1bfb8668ce29a3f7eae81d56439e4a4be8b6d85238c9c3cf6d269334d9152f278f64853064d70e877a4f5195279249db2ad887a7b4f8dd2f7b4d0319c2cc51ab4bad8fd7584463d470fe584af5fafe0992f29f512f26bfec3a294162926338b65032555bda1c6f7b41314af62939db07871a10c72f3907a5637345a62d5fcd8ec1b5bb4720e752240dd4ca2e4fb0719a57a9685339e8f818ea2303da3cb6fe9b01e5cf76ce1f645a75e12a55665f2749b754b392603bf8e2137d4c8ca27ff19b9f757fc157a8dc0af2972744229864e606267fbe942babd274f21d754971d10294d2b3df586196f17366228d48a7be7d2e0ad7d04d7d5b45b2bd2064b83a9815fe8953a7e8377f14e58e2deeb2f9e3b74dc3a688ad9993eda4ea06ba5b97906d9db6490e564b0f1941c1d327b1f37879a13f9143a077ef58eeb))))
(br 103
(br 201
(pk 7 28 0x194d5a49d539cb2c9f4e6235d0f96903a26b09a6a861d63d4e073952c878b3b69716c566dff02d42a763dd4858743e075f4e50e66b404467653220a4db692390f4bc822fa98c5d9d48b8c3a66c0b4acec1da42941ba33af126b1e240e7320a1639978ee4926698fe1c12ba1e31747db35c7)
(pk 9 36 0x1ed0e31d5ad1e31c2a75111f629054c14ceac24eb4dcab1097e5f31f350c560ff407efa93a55b6b0c0c12f5f6819ad0db499c3e44ba61f4105334acbe9a98fa9aceb25008010f2895226e4bed90f8fd0363dabb568c0bd2b3c9a6df2e4d64e87da340f482683a58f34c78b3a957a488d8a63566432d334dafe956da88bab641c75f6d342026031ca44f8cc02fd5b4594c9d1940b5535a6e9c563b0f4e69763c9d06d8c2d3499b0371a1d26c5819c553587c639a82659ec2836a64d4a7250e90629129e1836870cc440ec07873926b2d0c22a7ec97041d4a13ba4e83c3e0bd440e69903b888c38934cd9c4638e63fa643a2fda0fd79ec7da466733d819c988588819d4c82d2d621f643ded9ced9769c1d36e3c368b66c0b2737120cc47cd64bf6423d19857c640fd247073dbaa1cea9cda4d61f4193177da686ceae20718a1ce347db210e4daf8a664f78463a49ad2324ca76be8fe2b03d3a6dc1b26c5f7131826e295cd7e88d620588da306cc84da0924bf2f68cc71cf62347224dd2388387ec214790f0ca9c0c8f))
(br 194
(pk 9 32 0x2239d2296b9b877e89b08b47bca0b33f848e4ffa8e71e26706e0e60b18d29f6a95b1d5ca0a2d840e665a86e1dc62503a5e80a3770e665239a919a5bab7924949852f6276c4ce7b5b754bdc3b08982fa27b66bf0b4f222865f2682039cfb63406a1788f412f9d8982c4b537199b089b7ea08166355226a2ea2ac0c071af268696fd5b133bf8a24d031486f3c7152542cd2e9597ce41bbf4aba23d1fa9d8f38dbc251b8293e59ae69ec25765b518b9ee99ac3e3f1ccd2f8ca064f0add52c178527b33dde83716a9cf3fa395b35bfee760dd1d45e1e134f434b21c6c265a3f4d07aa417cf2069415a0e9185b7dd55b6e05a9e2c8b66332909928927406aecbe852d9983936f48bfd1165901133cada6a073f18d6e372e879353c88456a99e0702c8b32fe20dbd6c440d4f25f039d9fd1b8df254c136f3d1be18949d1beeb5ba8298b3b0da5672ea0dca66b7fcc6aa40b438222e7a1c35930993d9c5ad8e8fd9c284d7c5a0a450c4e64d0d35a2433d0a7f4246326b75d96d2f414188a6a99013679784b9d39299e41b1fb0b4fe8f11e229593c73964b0f1742998fdff13299d97c530dc7923d7d895569ba50b)
(pk 9 28 0x29ccda503135b3a3cc2cdfbafea69868189d58ebe80607536d0787c23c10f801d583c216c38028a262a98df851ec49f87f873737839eb57731fda65cea7503c96922410aad2a3d57e75fd36a006822c51bf1c97897e4f55e9099931ede698e0f00568819e928e52496a9883c9e5fa575155449fa51b92489bc651cfe43d089f192fcfe47536940b549f03378a49ffa0fba74cecb9889bc9abb2d405047e18e068a4b290454dac8324533b86313b49078e47b65dd2978cd2f1ea890b5b6165a4e9fc46ba3207491126694a494d5d34e6311b0c61c71bdd814c8e5ff818444c399bd14b993522768626966fbea5e229d606d214e6b74de39ff9d688e35cfaca19789ba6967855134923f50509b81823626f721221c250e8a69069cd350e84da381e9076e84d62c4ce22fd494d262dbab61d1193e9781dfe6e753b4d0f65))))))
(br 72
(br 228
(br 103
(pk 9 25 0x3bda4da144c8b5306e884d99b619b4da9669b65882965e4d40b35b43c6241da715133078bc0f7714c8294c4c86575d4367277048785e869a8e66922a74d7f6884ad91a9d6fc82771343723954a347723ca1efc3e6b2f9d4e50848d300e4226bd4e24d6734f88f3bd56134e54d54a3fa4d5a4d6846cb66774a909b8f9482b6121b0f1c427d4be23092d4d528711bd536725da38adfad8376a89a1fd90420efae2b17a7311aefe1b9d7b4c96d78cb011f89f0f11ec52f7c8009d53ed9ce48d74b52b23487f71ca20f77a18890ea74bd1d3a4b16d0e3e511f93197e426ef4333763bd907d44cf49a754216e2f2af8efd30221e384f684d711c56b1a64da946a4cca6f6979b5da94124a7284232daa1484715484212816342f43337eaaa2e190cc052f4e29de554a9904cf6eb989b4a88420dcbf0bdd0d)
(br 145
(pk 9 37 0x947626f69b52aa8c98836c2b63f0b9dc262b14ca5d346d215a8ce438dfb8a0495556d4b47afdbc6f8ff29cbf75e98aba05ab2af6ba88d2d39b8d7a135694a14c4eee3461cec6385ec4540434e518d03c4da75eb4dabdff9a4ee4cd365e9d7914fe3af5b6cd29ccd7cb8c6c58657f047f31134f29c3516e35cc7f3f2fe370952e7df42f036185a0dd4a2d3cd76c5a94f4d952bf10bda83c4bb5315757a9cc9d4b5588c2f5f65e252f9e59799471329541b64c64bc5ce7e2c5f83b093eac5fbe89985882f0cd63112f950e4f771c437ec827f38b0905290fd44af6d927b123107d6beba9bd061cc71979062d6cee5f9ac2ec3745f193b9957d37a3735a0d2f317201e5e77199aa65d4597d42179ec67cef754c4eafd2e26da11a9ed8de9f2f1c4a68ddb3b6a6353c330552e759db50103868539ee40d046ff070853714f9d46cea8712fb63234dedfa6d69745cea8dfd)
(br 159
(pk 9 23 0x979643c16d5083c3f8634c4197d24a0876a46753e0bdb4290e88cd6d44a663496a97fc2e31d7b688c84664f8385c1093e00ae6f6418092f8d461c1ebd0b32167084b148d50e8859ca01805eb1f8b1410987450e259ccc5601252bd78d3085c51fac5607db8fe51109734fa5c9780c014103f643e80b698c6bdaa53c3ed9434a9e5e309ed2799473d6320ed2d78daa1db1544be9e242c9f190c6837c69f2f1947f9d7b88652a3b486eb5fa25300c3d7b086700d69a52b884200625612c50edc5b2323f7183882a6869659c8134c5a6d4a1baaa25e5a8dcfc0e82747a9a189a1c4bd4d07f4408e9b4ad20380fd1ee200471073238d15a16a2abd7826b448b38da870037186f6d7e4b40a1887014bf7e719950c954cb99f9420e334e509c3a58a68597d2f5cc33845f0d9f882a7341b83c3ee27ef18a7534f97e4f10cd39c60467a453171feda8dd)
(br 89
(pk 8 26 0x5593a277bf5b389d7b6a791f6e31ba8de9d01078533b9c557d4956c6fc3e9cd741e26fe5fbda984d890bad93dd528247cea45b4aa839765e37e7be3130a70612c4bf663fa28a69e29bfa024571b68983cbffd0269dc63abfb551aa9914bf97279d7a0c4d2f4e65fa020f6defa3347439067f274d6f6dfee748d3bafada220f2fc4c8a43c30c54c8fd487389c84694d630efd6cad8e2457bba1f7beaf286c9f21c2efd1552e1f313932a5e3f47967b8603a749ee3389ac98cf683e08cc872fa429aadbffd8f6ccbf1c533bfadb4e466449f7d5b404253990ed24e90b079142905ec538e0f37d1)
(pk 9 35 0xfd3607093fb3e72175393d280eb4079701f8c829aa9da2ad4e96e942da99f5d2f8cd29bc7e170da6918fe641e4f3f9ecd609331b3996e32993e693ded7d6cf6440e4d17d2e23d2aa91119378379e1b0bad0cae878de8703d43a5c53d34ece40e45632e20061093e90a628370baeaad52611f915b77f11a052eeae3692d9fdd529b79635c30ca9896fa2dfd31264bc4ca69a3f43476a839a1c43c15d1bc8dd4830723b58283cfed2ca39fb61342db52d315551197e29c28f5e173ea6e313433bf39f26b497016621cff1ba3514ff45aa74e84efa184b67986192beb46ab69adbed014bc2ed2810fc113b56053f2da597e1e10edf2e1b7f65a2637e6b55974fc737e853a72e9f968b6ad6dfd7d10fd9c56d1a943351643a5e1740995a43e978238fdc0443a74961ed7bb8de0913a1771928372fd6b49c774830bb2a3baa183d0b0cfe98d1)))))
(br 240
(br 174
(pk 9 33 0x468482fefc00c3152113393eadfa5a6b39f69ed7e21e2cda8787d2a5f4093c1c826433341b93ee8ca32bbaa17719bc3a4f32bf47ecf82da4bad38a871fa893c98a7657e97e8d1d667ccaa763c872a88d7e97ea281b68290e1dea6d5d58f8b1d63e3afbe771887626a878b575bcab2d3254cd268bf940f0e9fdaa76ffbe4b5035488d9a8b4fd201e0db38749fb49e65a97fc33a443969b3edda89f35623f2fc46b8a67dd8dacbc7d44a94f2f862b68f5b15eb21cfe0069099f6dcda1f7fd45b54879c132c17537e9301c3fecdaaac3cd3c60bea655d18109f81e3199f97e0dd6dfa4f7f53803743453885cf1fa8a0a06d55b738cf9931f289a69e54566f6d7181d0246156b4c3a4bee75b0a558e83a0116a1c2da94f8be72d2bf003718c30642ea314d191704d42a7e0919bfc2367d5690d39b50b9c97dd47e5fa9ee92e5a9e298a00617ad83b56fe3085d4e72235d45db2ef3cbcbbfa7ad4e324fba173d60e4fb7e2dc2e327b793dc81ac44edf49fd49e877b53ef)
(br 222
(br 159
(pk 8 26 0x1df554fab235850d58f09132d2ad8f235fc0b7ad6ccdb7058129b8db38aa758cbb14cfb4838c69fc020bcbdec0b87d0253c1d54ebd8f2d02d2a0075201eac07810b874def613aa3af03a88f5525b2101d4e176c5da84cf91d02755f90e8b86e2a6aa075fbf4ef07f2f778284f9d02135325d9a08746dd325faa41f60916ed4da88400dfa810ecf03f0ddc3d95208deb7d61e8ef044f48b4bf02c1d0e0bdd)
(pk 9 28 0x29d2e7cf6dcbf51823628ea99d611f1975fa0a46abfd3d883a10ea87c739890b961f02c7e872d1cf1d4eea75a558f0f9dd853e181d197581b9c237583de7e8b8312363c2ea63221f087c7e0e087e7189192c5c97d440d4ff4b63bbc8e0ec286d627f1db278b53c81b35b43ed39d4504eeba9f1610edac4c64690b77ae8c9ddf2c785dfa23264f77a3a5e908c3a629e97911a6ac36c79890b79423fd9a4d312fd16dac22205fcfa43c19a9a1a88fc248a5a97c777939cf13691127535fca76ce3f8eaa4bf11db386c24bec2d3d0d5534f5fe33f2127885b41fd61c8c3a90a9fa837b53ca5fa89d6e7487f4835a2dfc7439b573ea94eea0e02d3c0e8d1fc36a2c237eea0a90969df8eb6a75fd4c545b548d73e3caa9fcbf6cefdbbec11934bdde9e535d1dfa9de42d5575a73ad45c65a176f))
(br 210
(br 159
(pk 8 24 0x31bb71ed55a1275e0057e00401aac3f0db9d052b36ed53e62858a8ce1f40daa00a2b254878f7739d851a0fe9439a6421a4f618294d4502aff7c9b56669d5aaa9dc64706c9e31cef4e9529c3705fa443ed0fa8b1e3a0fcd5fa2ea5e26f2bbcedf789a51a47aff006aa299dc752a62c21f097e81bad171cfa0aad0e0fa06d533ee9a6aab7958d3136f2a25cc56d1205908f575c6a2d9cfefd53a7ce9cd)
(pk 9 32 0x29bf5c6ba0a3f1eb535d3a70d7d09052e67ec6382f5dda5da2758ef492ddc136d2f02f55d3e659d6456ab4b1ecd2a7275764b3343907692d1a6212b60ed13f90b4374e79d305e8709299300076eef3cc5fab67f23545c6878475ad0ca637ea6a059dce43a7cd3cf3b0fb493cb54eb9bf60d2f10f2b3f8fc4d6cd7de3b14dd4461f3595514e0cb6914dc903125f50b28a2b69b42c73bb09a6e92e5e419318f7adf3be41b93ea680b8a1f752fc248a43bf466127ea23f5dc8d4ef1e0ad83bc602c9968ee27de3375da0e99f6d5b611327db1546e9056c7a667f46ab99142129c750d5c6007f4b4246c3af2dfec10768bbf1de02818c428ee24b4cc1b5d073ebf27543f3877f2eb239d71e27fa34eaf9da974cfb6a86e33adb437abec67ca7f957fb1eda9691b34ab23fe8b8217789ae817b3eae327c2318d7f5d71b6a86b4e5a176f))
(pk 8 23 0x1a1d8f0db62b6a2586e98229a5f380de099f6d43667ec7f3ca0d235b53b27e5cf134aac3a7e2356bf4c258a7581a3f2d73bded239c5db2f075ed85f191c3c5ade07502a60f3ad85b569379d968b84aa5eb50d7a170f9d842d2438f47e7f298692f07f8da4edb1503003485b38d9c35d7b0b21c6731555358feac3f86fb25ffa0e216477cb2a061d03b6b6a462585e043a769ef66f3fdd))))
(br 276
(br 222
(br 103
(pk 8 33 0x5a6c7874ebc8d0fa84bea74107700fd8c90b359ef676a8028b0785c25e242e728c816d5236ad4e00b9d5789158e23a13b52d538719005c48d2ab4ff21a53db6d03488191df9d91c4442e32d9f0b09d77a42e209a707ae915b0b6cadb6a85a48d5566838c376a5f8c98d02cefa171585b89807ec0d1f09c59acb62ed5430786748648b65b568bf202b7f41c417d8c94eadb2ba0f00425fbd411d55d481805741a078b91ad31c34b94740b63c15342109548020dd396b112f26eaef614129869b2642d8769dcebecf61b8e09d27bb687)
(br 145
(pk 8 24 0x284537102caa8b828027c8d8a60e43afac24d54d7fa558dc7a068ff079d7b898f1a3c31a36870c52347106d0f4210e360dd15903d26918fb63e9782d6831aa6e246816456a171b4b6e07555014c5da834794f53d4532dfb317186d7d612310c0ebd6d0d3bb4bd91437f841e9e9a233af14e5eb6be9e86f418c87d6aac7a8dd7d5f81af938b9f1f85deda5b0edac2b7744ea7b689ad8dfa730b81c8722a5d84b7f41b3c0d5c690b4acc5342eff81ac27e6126d269d927c185381bb84c7c4505216db89f53a93e0d2c3e263f43865ac77f60f76e5bb4961e2fc1a57f97fdf8373583d76dc1)
(br 159
(pk 8 29 0xdd05dfc040742db5a43e226b383707ae63f7b2756824b5555cd7a6f3af4f275a471f47c111ab2027a33908b5fc9e80c31b390666b4ffd1f845bb70c683aadb4cbf4712d2abf21d7ed39ed33111334718d4faaa68b6d97c6552fd2de1531fc0753001a374857accbf05e8a43325f10fb5fa0a43c21983b8eda687c1e3f9727bdd125eda833cb6d347a53513b8c87cbec78b65b6340b2df18887c315425fad1e94da465c4d355048eff232e9b8aa14a97c3e62456aa8b867f4712980b7f4c56907263f51fee23f9fb21820dc7eaf173a0f5548ad6d44bf55b4dd)
(pk 8 25 0x1318bda344683191ebce275e0094d3c963dcb66978cb649f2eb67978db495260b04439c7093a274cd0143050053d84a67f6f2ac9ee286d9193177edba2d1c9da71efca8331476d27545682e1d38879047e274cdc4a746c0cf6da0091aea1737a39af7e9ecaaa244d907e955b097db2ba97b3278cf874e6f2ad90ea6be80523754bd0642e7c136e236f259f8a7fa435a39ddbc049f44056f3221f690ca64c3e20c0d4e5a6cb790b6106f2e38878e24f834721e2c2d97614b2168e860fd2ee0d815eee9b5e36d078ee4c4be066b5a109df90ba105b037b77833f506de3b88c1c6b1723481e96c98cd))))
(br 210
(br 159
(pk 8 26 0x5b7174cde9502d3506f1eaa96d0ed2509f8362e63310f8e21bedf78265b4837350fcf41daa94ecc5a3e4d45e022d4bdc66f42ce326a830bbf4b60205f592d4cabd20542d6e38b53d01694ad353a3f0b9c7f0cab404c6836ca55c50f92f8d6920305ff38ada5eee0cdc52d42e352aaff7cc04ef340d85d01fd2b1556e77cb4dd1351b692984bd65b66e726a8784b63e5b21696c27e09171046e68873ddc9094eecb92f0fa1849043b014b862b3bedf9dfcea7617b5d7e85f682e43d21f7e9fc24b4e34443bf4dbbfa422675593e9ae7093b92cee1676d4dbd139c4a5af46dc43bb8a98e23fcbee8fe4129a8b9dc4245e389e903d27385f693)
(pk 9 31 0x3106d77cec48af582b090b29a18216ed8806762e44e5a1c633c48ace275979fcbe77e9fcb4474bfaa99d4733323bb5110b3970e4c13eb550e73fea26e298bf5040b2df2b8c4690e9596c346eb66cfb7d817fb73a3d081b819e58faa751e56f173a8331ae2b8d6ce71bf6da0db153918e30aa4dc585a84e52a626b479a0fc5e8e834d7e96b78e78eb6da3a0bcde63de52d4ac8750816d56d61f61dd9188b8fd1d14dc5b281ba85ee882e2f290e9ae1d84b43a6110b2e7d59ad8cd4c71ba86da26a2e32df650a9f64c6793d350c3a6b06ebba440d05d33b29b9c8dea2ae6a58fdce72b676da8e36952ac83aff5b230e80a53233b5b511fa096b8738b9f8a2691b5906859043a05ad9da1d85a850c821b2acb15cbea333f3ae12d7e9d6847fba7535a375547e4d6c4fed2ecd207c50de35fe0d87678b8a47ec2e614b738165a75972988cd6b6e285f643e4bd2ee0293e5aaa9c57346e4ebf52b4be7a69fa621f38bab6485ae617a1bf870f039e9a0dad36106dc54295ba90b531c534b5bcf93f14f9d6c71261be6b58fe70eee5ebcb6cb774c43bad91af669ce4cb6b4b7b7d8e22e1fc9e9ef))
(pk 8 23 0x7b964f80b696b1ee3038e3c6a19ac451cf6767110b3e59ba73c07b65a603c591d0e747b5b6f941bd91045f2e170be7f23447ca17fca87620d93e7f71a634b4bec7aebca8e1e03992798e91c506de17e097fb442e3b4a1c0dd3efd6c51339a4d3c3b88e1dc5ce3f474c5e314c9f316aa6db6012b52f63f8db58d7eb629fcca8865a43c5a2e3a3d68ed2f7cb485d1c55d9c214c5431e8fcfe4394c1c38d9e9594e7892dc42e1b1ca8ac98adc61f2c38e842dfd1a8b61836f625734049e4f6614bd21626d1d2f33578b0a9904ff5513e71e71c5a442d683aff46ac82a2ab14dfee8680b10b7f23)))
(br 174
(br 140
(pk 7 27 0x3f9cad52ffe89da2e24c56a74f616e2e74d19459315989bd854c5628555b6a617d43aa9a8801b9ff54e4c56629ad2db52216cc4fa43c6512999b6ae775171c535ce69a94567ed788e67578e169af2a060d37e6906b551719c715f8fe32d4fc8cf8af1eaa7536117e5eda0aa23f3337b8db3918cfb4bdb6a0d558c5)
(br 210
(pk 7 23 0x1b1423ea3bd7e34b291a728f4dee243ba8715a1ba6c854e0833f6fb0f8f242c7ed259c54424a6c2da87ee7c793d880300181bc845c0d394bc24b56d2b329d4cf1ed2713929b55c129f0b154eb1c5de1a38933bed8e2b42546781a2e6c88ce5e56218faceb611185ce76ece753ded1f12119569cadb3d8f379053e4f9a006a73ac2e43849fff4620de3)
(pk 9 38 0x3f4ea4ce3f336160777e7b5f84989fc8d341ba9c71327e847ecc4fe0f038c848374dc79d6cf968b768ea463478cfb785d16d21cfd57e17f801a9c9f6168d062a1c18a1a05a8d1bf0c5efc39fab651a18a00695068872cebf06eaffdabe4642e7115585ece651c75502194e27ae0425fa46c7b0b13e5f9a6f0e60f6a9b0efe8b692d06cf117fcce21cb4be6506e7f40abfd159b5e3484298bdce739a487ef6d459c49e8ac73ed360abfc466d4347e3c7c8d1fcce3888db5ec347cf12793d04cf8e64565f0f98b5ebcdeea43a6f94f5b0a5e261f6d378285e339a9d1ef9c3c37e5feeb36c04ea9e27449e7a696d13123969e31d9bca67387a167384a5e269e53a99cf8545c6ef00677853ef21d16d57fe09c54e77bb379ccf34621f21067c68f9e978fc33ce4f6676daa5a023d133fe2544321e6aa07680fec81e30d1b0ecfbabcad54f163c46a77fab)))
(br 222
(br 103
(pk 7 21 0x2a4eee22226ab02d0d5557eb67755d6c8e2c7ba97eba8ea97e8e2a731ad9cb7e5b481b4d94fc646fb1032375651fb1d8f07b13dea80f9a7eb11709d0c519206c6ad85dfa17b89159fa32ffbbcc5edb2f9d9c32dabaf3f465f34e1c65faaba468c6a9eaa1a06ba98a06909686baa9993d23598a380bf60db891fa90306a0b576b09d42b4862a7deb687)
(br 105
(pk 8 27 0x534bdb2d203bbaebf5c7033ad7d405563be3dd52f74e79d499d5a6187c6240db5fbcea5e0a7f35cb02db1de68c487698b2e87902ea6363c64ee1713206687c9ba432d695887da0f366df791ca6699a43a79dd2f42c9a32c788c4cdbcbc81c58a7de53f4dd47a4d96c254e925a1c2f216d50fadb891ca61f7143629f55d613af783cef9a4f4731e8d4bddf2c07da3bf1fb3671561bc7953c62d1f4b13561e5ee20bd8062e0fa348acaff0fd545b4e38a55ab021c52f7fdec1fb387cc5b2456c3b54c6b6aea5d5e2456a969da8b481ab0ba02f6a76dc5a3e2993262e3d2f0712e79dded021547d1d2f4392ca32ffd0d)
(br 140
(pk 6 19 0x5382bf5d48aef458370474e42c6ffd29faa98df9faa71ffa9f97e3353b0b908cf5467a42e4bead7d5b51)
(br 101
(pk 7 25 0xb65cbf0daa5b2175f54e62f7de438f4460694fecc584deef9653edcdbd5413b40e3ffe96f8c1f865b0aa23ba385da52121dd5b40e86cc2d6f085730bd2f6d0341cd6d9317b36a1da5d55511a5bf45bb7034f4dbb37193)
(pk 9 34 0x4b436d039af4e64f124fb9aaacdde438372289a0c703df8022f11c662dbf08c6c1b11f0e3df0f3ddd1ccfaacf4d955006965f1ddc48138b1a11d49b7f90d85c7beba73677c9c4371bf10b12d514fefa90ea64322932587ae9dc41b88d34215586c2e6f096abaa98df90f2f07875e3791d38b15527a6c1b8423d22b683c4c6fc8709b631be956bf00dd8a6b314052b6161f10e4dde819fc640d9783c166903e0e979dc1e8e0b6d4ca1b8100fe507ea8bf0080f82d0e1b9578f539018dfa9cf4d9bc1bb6a008b80dd9c3ed50790e27ecfed34d670edee230990bf07d9310fb549f0de50ba9d033580277a7b79e5f603a1c1e796381503617976b1a18d43d4ad14c6940dc48711fea60e29936d206cc6701817a99ab497a71fc3c7aaab6f2101aa92a40fff778b58d0bc07b61f1bdac1ee20391aaa0388cbfb7e11c710bd51bc5c6f0d85ceed57595667844f5ba4aa81eb6422ad4efa2985e302fa7753d3653ada75cf914eb61fd063552172d995a36b35dd2e531682c1efd5f5c5aa3d4704e911a1aaa17bad1)))))
(br 210
(br 159
(pk 8 30 0x8f17777a9801b9c7e636a849b3e91dc299a684c0bdfc51f22fce9f37438dd09fd0e236ba816ab4d11c47cd2173baedb3f4810fe96346ceeefd7f254e2f94e2ea998aaa26534c0d755540b65cecf05d88fd178e28a38bc304da98422fcf4ebd550bcc5026f0f8498c5a145397b9c747c18e0d9f92c3fa4efd06d9b384b1eb68e714f430064f47664f73a825370e97ad87ce2eefd4385f8d8de173af558f6874bb9d4eab29cb404e74991e045397ad82fde419e0b02f2f548ec68cff3393e54439d796bf49f7accfadbbd371e556891abb5e22bc449d6f593e3d4310e152e66bac20da05698f63462e286d7755215382ffa9bb49ab4ad85e2da70513dc44a0574f7898bf55547e3)
(br 177
(pk 8 25 0x6aecea706e4f88c36bbb38fd0c410b5510e00cdbc72abce73d127892d31e06e8790f3a23f3a9fa443babac779690fce8494ff418cb7b4fe2b49faeb23b581653f78fdc9ed3dc495bca81388e3a78c738db489a7887f29da54769e625adae3dec77a5679dfecd63d711dee2dba05d62d40b1aba29aefe8e20b39da7546563dd5d34ac24cd45b4c436758e3f359193ddea7477be3e1cc7a5e53332d0da4277f1988ef1ceb40b6b4cd)
(pk 9 30 0xabea978487cedb4b42e3f4b778ebd33af95aa3af4b20c709334050e1f2d6d06fbc5a7342ec4e227c244153093f96eefe8f4eacc00d3c42a84f56d4eb77bf41a98aeb0b7149e2367eb3e1c41af33ecea22586ff4ecf29c71ec2df27ef33b6a78ebd783eba0b0fe250d85b8d0faaafd468cfb1a0fad08f542dc780d41646bbc727efd38ad89a1ca7e3f61181b7118f5339616d1333ea0dad61623754d93b02cb53daac2d6d0e019fbc7c1f6344d5de3b8fd887650b8e614d3d557ad2c5e1c5fe5c14cd1b96db76ca050dd44ce9b4b96c733f6a87ec42e4b7ea182a5ca690a1d7d00d7de10fe89e51c5fd69de3f4763e68e285b79016164706d898f2d34ad2e46d94302e0a04236518ea8873bed388c6685c51824f9c10ec5d42eef1ccd828dceceee1ce20bdbdacef27b13ba376a8cb1d34e3a44f75e990e21e3b542e38feb672d37c91dad85b5ce82d29d)))
(pk 8 27 0x74d9fc1e6b22b4051bb09c47e21c2e22a6ba9793a1cc439c556ba473f2d07a02dbec43b482f71818a6e3116c86c65749d6d2eb883c2e81e73ca43b7802fd9db4a1cb420cf43c35b36cbdfad8a26710b41713870da8ad8ca5ea61056b8997e97d8d33ed8a26c213942f63d1c15315eccf8c7f1eb4878b45c0ca79893ac7ad3b0030852e98a4cef686fd4671e94c7e31a873f8385a0e7181dc5a53c143f7f1c7d93e4b3d13dfca63dc219ad057b7394d2f824f1c79e8d592f1c4bf0baadce5396aab8ee87f29c11ce8393eb47ea2e70bc08687f626b7c8375d116c8ff03367f2bf5b523)))))))
(br 60
(br 228
(br 159
(br 140
(pk 8 31 0x101005348aa958ad1a9bd0223d687cbf66c07e02275bd6b9f46e66e36d7a9089793417f1174aaaa71af0baaa628dc9f5e898ce08ee9dc525fdef5a9955333fb59c53fc97eb682944bdb4c5685e6e2aa4b4e562b49885c6fc1ba6e13ae2d2b44f9c38a99fd62b13961147fef3b4d5a1bf174c5255eaaa96a72aa2d19c1f588b7a5553e8dc23e73615316affa3c53b98b56fc3ee3308cb79c69bc92435506e4910b485d014103ef4a796396e6e7970e5036e246a851cbea940862b4a556bfb8cbf554c495ce7e28400c9f1911ecda3b9f2742111c216f17f40a20194231569b3edd7aaa92880a7f9c3b20a9b07b887dc52757a5faaa4b211fd1)
(br 100
(pk 8 22 0x5f93406d8b462b73e10f01660844d2b8dc669610b9dde53a723fcc86687971988718adace405dd054dcf93a3ca37f4e7bbd6638afc535f06d032433a70c56329d893d7a25399047e53e1c1266daf6ef0bd6dbf0e3047e37e17538a702ef1bdaf1d8f92a5f214a8c48a17af442f9e6e21cf7793e024e93d141bf66bdcfa6e950a254c40ecc7b66b4f7b52f12f6737738715a17120da7a5c64a77a0fc2539b241b883a598d3797e11f211f93ca7de40d480edaefff8e24ea432f235b638a02bd37a5e5f969288f43968b3b300368d1b85c2fd3a5e06aa667cc6aa4bf2f4cd0eb63f7ff6a25f64863fc4967370fc9fac747c30cdb21850b163a5e9bb9c17da2378ffef25f04329437)
(br 220
(pk 9 24 0x19b0bbd95355485d0d060707b892bec710b9af1c46d1bbd607484984f488af661874441bcaaabddb055133491f12ece58326f03b875a1b6941842968e1f7f5e8657a8e07235855203802663d784aa521514d3b5549d174b978b50e3799adf8b70a3fc2106e12daaa45b24171b4716e927d2d7aa243a992f0ff0a88022d26f69528d54a29f3670aef1c51d454c4ae1072437a331944835e652ee2836b14a91721c1eda9519838cfd6b57aa36c1b29a0cbec226951916cdeb42506a94307b8b4a5af5fc27d2f5a43b6a18cc7d343f962285198389def5ec046626bd256794e37faf16a4a8aa40dad4387c9f624903b48921b97b88b43fde77cba8944990e48490cd4874dc241eda4be3b0bbd6ef40dd4487f60ba497d4286a5a2160e1f21d8f380e0d3673d8544361702e0eec9f164f38c31c547d80b3dc3a6bfe63690ba8ed4b15c7f8fc863e0f3a3d01da19407bc5ea1df20fbf8fdb40e8dc991a9210383713e709d122dfd365e4ba7cf2b646dd94385e5c1)
(pk 9 26 0x349730e2ecb59baff05ca35ff2f1427143fb3e6490587485b2f8123f18e24717120ded1da50b6e682a736f14bd1b519e4b7b7fc211c5c72f26a364bf68ef2a4b413fa8cf06ce2d21751530ef5fe9f0c174f81b158a67f68ccf9887c15049f2c59d01738fcbd9785c5bb437df5240932e6311b389dccd3d2a1773e2ce6d09b6dcd0c1e4d734ba899924978c1717b4a188d0f08f773d6e542caf5e20db45f9f099eb5b9e764a1751955a8dc05c8f5aa14c527d5582059b9c509a7258cdb65e43a1a78296fd93c488753a5ea62990dd8b81f447612814304fb4f3146e5304ed264b29cb76a51d96e9b159c6e735e96b984e89ec4a37434104cb829f8d2954bd3d04be1742c455cc259b12a858bd2e1f60192b4842f5a183d6a3710b9b80a85a370053773837da001175af69e975ef3e4ba0ad84d39452e534bdc6ff9db337fb507129a5e4f843253733e265f3179584957a2d35e629571a050c934ebd299c7e56c90cef2e4f99f139e6ce9da9fc2e0e19c09299))))
(br 145
(pk 9 26 0xb70482945ac4b66463027b1f06dd85cee404983cbd54aad0d35d2190feadfc6d82dba9e59ec96ffd48286438a5edce5b161fe6cbc62ab3b79464c69a97d06c2250dc468ddd52d7a4b7ad2e808c86d35d4ed1686772adfe088f16a74ca959e12668c8a48582bca4a06e6bcee4b6466d8e2a14a45037c33d6ba90ef60ccd0bd39bca7e235596c9a1b8c3f96bd316f2adce9ef2691c4467246aa5d4e28bd85424df59eb9e7f538f5a0cf0e61745b9d2b354a1b0239e72d9715a56ea634aa0c2feb2d368d161b35c93291672d1994c6710d9af4389e73eb5385d2c6506c4438c5c9ad35614ada619dc963bec98a692adfb2acb44c46e8f4b8e2fe43bd8b708c9ca3fd39ed0b16c596e0c38cbd0d06d19ac874e836ea6553b088c2f192745cd9d4f7a55b16f53)
(br 173
(pk 9 36 0x4337b5e29cd18a5a6821f7959a3d19dc50fddb0ad97d0623275b5d5750d356c944de2d4bb33b432ebf92fb20a534ae7c91bf8709e7f4ddb7555d47f745226d18b60dbc3e82e703a550d370b0d7b7cb0ba71051a6eac2daa8679d3231fb78ffc3a5505ce07436d41a6a5fd7840fd7d3969c6a46f6b069a9ada88fe384d7175275356154aeb67928e234170eda86d917097f3cd050f368e20ae77151dc6cc5874acbc97a699e1641b6a71530844ad3b0b19b8cb03e564dd556ddc65a10a026d78736c108ca5b25a695d0942e308e5b789a5353b8b8cb61e86da1b9c64bc3d0cd9d4c33808391cda839190f6867e54985397a1a0cfed8aba0750f1a4dda36d5c6a103884b629936f923b03a7305028a6789a5e379c86fc76525f42d8469a993e41437f05e216f282db1a8fe1b8fc2fb8d1ebec1ccb35a3a1985d1f2497a32d2485135ebb24b8090c3714eda8fb45b6a1c3368cec143ea94b0bece9)
(br 103
(pk 8 32 0x831b22f4be5c672a856c8a4b651fbfe9aa71cc922f64655f19a58b9060e2503b889a43b123c9a1b978e246314bc96e8363e256d4584d07b2644a5d62d2ec625e83911752f9ae33284dca6a762217a187cbe1b1ccb69a0dcbc3c21b288f35906666b4d535b19d126bc63b958a62435ea72c293f0ec5c3d887c8a3149ba14cbe3823d197d85353cadab3ea13e6eb62b36132f9ca8286a7114d41e29cb09616f2b88368084a4a7cf9721c5ace3889a5fd7989c842aa849b5a1468531b054ad755571a1f09b15847adaaa4f9b3cbce53509da795c646a52850fec2239095081d3994d44cad9479a9d)
(br 89
(pk 9 25 0x52b71c944c5fc6e5da2e7c8ecc454c72f68eba0f5a2d7f1d8883da36d4b190b91d8a04b472952f4e25c27555b2519033a5e955323bdb328cdde41137b5e5f1ca1ca9ee0c152e1f09a1ccd7aa720e58443c2e8232e22537a745a25667135eb1594c4a76436324714382257f1f5e32232fa5451b4d7a51cd2f2ac5371136d5b1c52a5e9638b31c91846ab391b08f3a250388f8ac712e70d7fd8a69d2eb8d452c9d298a65286de747ae7b210fb28e5085bedb28eaaa8b1a006e39223192748f9fd50c4d35346465f239be58c8b496c764ea45f2a128ba8b9eb7116dcc4d4c6e985d2e80b1434a829d8c7a3cfe7107019d1ce648b6de534e885cbc3e08c76b199acf21f274ffa41eca699fdb953512f9fd24d65ae34b8ec1db56db2470f4bc23ba0b9925932f4c4892872950646aa4332dc62d0a7f435112dd12d29332897ebd92f4b4cf97e296f1f5f246cf61392a75d19959e3d8960cf12caaad2c830ce90e8613f9209b5076cf2492ec551bc6c6fe30f8c9ac2e0f1171f2867ede53c85cca329719c73143053f)
(pk 9 38 0x7b924f4a62039f8c6392c952e73045a145ecb6d54c4a8e2e4721dbc492744924afe3dc97cdd0fe94c88710f1d752f6d19243341b93e47a725f6c933c14fe362523c90f2599a8ad888fc079ada6b190d89988cfa8574decd82a3fc1bb8e385c8c1b199fc4b2f4acf18d22b1197dc3aa54e83126533133b53b874d568374b92ad94d8588ce464150613e4ad32dd38c66c562dc2296f1942993d46f963cb0b2237c309adaeb59743c9a26796b156c0eea6b3fa49f86d62c14d63f22b5498d06537d79dc943906937a1c8c83d2abfd2f616a95d754b1f94d0c4786cca439ae0895667f25ea633bd2d43538cc1de52f4883714cce092e68a76c1b099cae7f23f91815ca31b0d4e19a28c5643a92e72c453fd8ac4183ac56533c9e9a267f3caf54e3f3b5125e6fd2eefb134ca4c440e0f177103d166541a189889681cc6e923968f68b612f91a10a9c2fd4b7e795dc766133cd104bf8e66934467f419da39cb09e4c92768a2b71c52c24bea1ed207126b7da734088dd42e326513568b62dbc1e8dc71d297056d315ea39e52eecdc08d94e1f4b9d1948f49260a9791adaa76134dd7bd9))))))
(br 240
(br 174
(pk 9 26 0x2e3281b6aea72950fa6a4b26a37498f8b26dd18f3d6e54d6dce9fd445f39792aee603ad0ecf0793d4ede36f53b36bae3cfe921f4aa07ec7296ea4673917a5158c26633735daa223524997c67eecf2ea0bb7187cfaf6f0a5997e4390b2785bd06e261f3b6d378fc537fea0f11a236d629517cdb3e697503e72e8b98f27fd787c1ee74a85cd633ecce649a98cc52a652f9bded7443e3cfed8acdc5f945a41fc84c3a12633cfe533b7fccaa23b32072fc17ba7c8ca8b99c17baf6ff875158be9f9b05cb749b6548326a4845ee92f67d0320f49bfc98d3073147596c912a9a2ee2874c59ba90cb7865bc54e17dd6cda0e7c08db5227c49fdb50e8dfbd65a090f5385c0ea2338f09f8292a27f37a56bd25d3bfe623f0784265190c509e90f85d1a1a062ca96f4a79a5853c0bb4b7eb00374eb821a6789b6a2d6b936b1254e65e7caf9a44d6cd7a9db711bf8977fea0365ef5865af4a9266aa49e4632a346bcd695c7987a93dcee5163588c8d63d34de32c5ed4ca90cd380f560f7187cc516c2d2ba6f7517ef)
(br 222
(br 134
(pk 8 26 0xeeaff558c71e3281918c4c7a9fd724bf3d6b4f5a1c77cf7cbfee99ac0b331118afada387c65ed9f093ebef8114f9c4854d6cfe43a0a7902b5ce4c7ad248745bbed4da90329ad3275213f99f0043e29b5e924b9db54d2fdec957775829c0e7bda5e66227393c209b11729d8f9e26587113b8c7256d065f812fc5ff9473adb14ca1f248b98f19cdcaa53c84cf924ab67d3702d0e497f20d8f19fd9cc89bc099e90d)
(br 154
(pk 8 30 0x11b9dc4c019536c1405f3ed616a27f5ea094c0d45a3bd99f37cbd37484c6a5be4ab16ed24cbd455fe121b802e54fe6f7b299accae761600d1d9b72881d489e1b00667f6297d5e26b0f90fd93e3a1a800e3fcf4dabfd2df2635211792caff86aa91d03747fb59c67fbc1882f62a345fc088302cd61f4048a1b8eda8fc4c4317cf2df90b7297b2f195cfc38059be5e25cf1791a0d955b1e56295052351c132fda0d92f53ef25545dcd8b858847964a0453ef2062ded521224fb77206383cafc9469bfa8be05a55c3ad8987c17ec535e9)
(pk 9 32 0x467c8bd587d1fe23358b4e06475877b051d02c8d37955928dc0163d372fcc7db0011d109276a558ab3135a540b436dd9d520a36f6daa6e0095511b6a1763500c4196ef03b3c1a229aa9533e63b6facf937c936b6c57f8ea6f74548044233f8fa7249efe70b03a19fc8692b6c02319a0a06c90f89bd821c2c00817b39bc2ff6c56d51feab5a3e76712218ea482e622217a382f1188a570d3c2ffab0032fc93b5719bd8f09084b6880d8bff2b66f3b8c557f868f2fd37110bfc9edae6d169a8e05a1aa8d5604791ed4c360a47cda2eaac23f13001f7f27cc13acf627de7bda3da9913373714d8f40a6eef4940d065e1e5f646c7853f724324c67064bc0d84eb38def14d899b9bcf14d1c9d33614122a5d0337d131ef913d4ef10c0dc8c0df5d3a993d1d341b7444f69798f0d3d7b708b4e81234d6971982b9a6f2c06cb9f81b835b74dddea77cec56129c48b53d740b66c65f28141264dc2436ba2ff0a6c33c3e8b3dbb9c3c77ca3522ae63f21931114fed8f4589a5cb0e46a0658ee27abf890888fdce0065f9569d006aa4860202ccfc065586e40934ac214b0fba8b4d8b00d6ccc25372d14da38cbf90281be51adae9)))
(br 210
(br 159
(pk 8 27 0x53655475753c961d5daaa9f478a61fe33b9b8db72fc299bb0817e8f3f2e8fd3e5c0dd3b6efe19fc99f084bf4dc1ace2ecb02cdb61d030f802c7f38a76c4366d3573009fc59d68ca14171ce2e1e954f5d63cbf084b4ff44246600462da6213b99f2750556120917faaa1fc75554096a6e134e6c38bb6b249e1b63c3e8e77275849bcb4357fb8d9b6f12f335cc3a862e006482f2c178243a24930e6f3e6ac3e7c85248963e024173b1e67c369f0742e81a1aa6ec23f055b09330f8da61b7f0e6f9187d2558a21b5b3c521f1fa5e7606f2c9e73ed2c5279b52f55adef3da79da5e96109f5e1bbb858b0482050f8d98d2f6125f6c5a83b41fa25190a7c1f47d287)
(br 165
(pk 7 24 0xeb8f417743527b3eda8163ebe58e82fbd2032a361fac90f80b624375b8c1e14a7cdc8eeb756c0423a0dfebc38bd7ebc8cc4ea729ab3e71969d37045874331a79bd2f439c59523463443b3f2493b523ba90edaa8ada7e3fca5d9a4dc3a921f312dda3f82a59694fbcea1fcbf29bba8d55cec7874b45a9f311b)
(pk 9 26 0xaab49c5312352f753bc52b6ca6d3f439df0332a56af16d40b439df0275aeade6dd305b3d0ee98b48d753b09db2475b4a043a7632c922b2086e46fc88d18cb77a56f98669e7348f83a33f252ccaea1286291fa8b9dd37712c00a9baa8c0c85a6e92e99fc8c76dad617299cb1002871629148ada46206e0ad27f1fcb8275843b1468c7a9f50e60ed0f9ce81a370e6b99fd450ceea79769b45e4eb876b0fec5d6e83adaba46c94bc5a75821d49616979fc2679d5dc179e500824cca60b0319bb8c54eb9be4edb416aa3afcbac41f950b206d636a1d0e48cdfce7e1cda92eac7a37ebc46db16a08fd4425248d178e1b736466d663962978422f5eaf100363d450d4b5b5485c6aff368bb491a7f5d9a16c5c24c574531dd52d030e828e74bbc3c2aaa7d48acbf0905efe00a490e18a1ca4eb4dc8d77a893ca6b4239a5554e9a2e27f7db2498e16f)))
(br 82
(pk 6 29 0x16a1db5350bd4e6b3d36d875b0c50eaadbd781a4fc0995defbc42e0ba1a88f3802468a4c69b54f77b8d55055d0c58ce6d448217f4d11b0b)
(br 208
(pk 7 17 0x3e6aaa7771dd765e7c9bf2d2f57d858cfc788a7ea629ac2d8c5368dc00ce553c351559eba7698eeedff3afb1674dd8a139d54b401435d9e381e6f8ce2d6c5da084af1634522ceea86b8f0c6f507f96b7af4356c54381a0ff17)
(br 220
(pk 7 19 0x239f31d2f1b27f523a7bf8febe23e5037f2314a79af643b1e411f968688ac1a22b438753d351d8fd8a068b89a9bd7caa687467f8d2bc71e1aea74da370713fa80e4dc81bb67b4f0685200dea0ada5e4bd85bd4c67dfc7e53b1e6f6c55a55a6ba9bc5ceaab4bf6f79b58f205f78903f236c206bdbac22e406e1a2e29bca8ceb6109984a3fd8f06cde7)
(br 140
(pk 6 15 0x16b5b6774d16da9b575a339942ee75e804ca8b408994e1a53bfaaca7da91d3e47ea3317f93e70b)
(pk 9 33 0x36a331b575d5849b5008741b90ff20f37813f2104c72f33095e97c13317e42fb537801438532e1a3bd102e0092eefb55eaad443bcce6d40c4c77e30788bd90e5f0ef9409ab0031338428dd018372d7940137b99d158e638dea21258a794770c551f60f105de2c8ac538e226f3ebd0e1d5e85cc50d7a805ab29f518ceb0d73380217fa69bc9f6505c5383baa7fc80243adf7c1474f4676d1f8290e10a0300373837578b00c2ff0b3ed4015b156ea97a0caab35b3bdbcc52bb383fcda8069cf986a75a373cab54471a0d5a7c0059a8b67e671b06c2e654d22b4357785a6d9c0cf3150dff6f5e654352d519fb14260703fdb3a560a12c2970d7390cfdee2b329c6a56e2b92d51c78770486e6a29b65739076a6837dff2d8a6d4edb47ec282d8ab69ae7073ca448ac778e626f23188a710e210085a26e75ebd8421f33168eadbabac875384ded1c1086b08051b8384ddca41b367394d7b578d3b62a1a81cac50eadfbd643add543b805b0eaa8376a5394e01232ab4400767126ce8e07755b4bc24dabad3e6d400a9a18fcb4142e0dccaa21fecf82413d4ea3617fb62834eb61435467733a04075ac7bf8f603930fa89bdddb39fd1d8f205970b))))))))
(br 174
(br 159
(pk 7 21 0x1b5f6235690404032920e10a58c9a95431481a4862ed4295f3bd89e509267f9e7ba219b888dabdebcc62ab1e38e17c801a9c1b94902fea264651c7bca676f92fbd6a2dabdabfdcced1a481d159de322e0ed942e628d38a04ab9e0fd238a5ef7b6cf310f8c5b3a4da2e7b0f51a92ad5297bda4b1fc6255c544c5056cfe18aaff262b578aa5f2d1a4dd)
(pk 9 32 0x25a0ba8c99a542e625f533c8fcfea2b65a26062f56d7d9159c533bd7a066b4aa2c8b5f548b71e723f0667a99edbc01d9cf4b9aa27f22b0b87c336bf9e8b617d417e9713d878e768e3c6548922d343e29079d92ccbdf38457ad2a6b611f87c24fe772c4dff05fce9d7d9159bd1640f6a1c37bd9315b89fc3155fe67c1bcb385e8b7173a7aa70b73a9205f968ee80e2985e7b4d96e2267beae75ce9262d1b8db48c4d4cfa8a9fa98dce8ceaff3ae8dcced8acd83d2b5b1c57c46322fcd3aed3da68ce3c9aa9170523f39f67f73a0b69685c645e66f8cea170720904ca5bb38cbf5e13439fc9ac91555219f93b493745333e2307f91a7bc547a8eb5f9fe52796c64b7353cb0ae6ff90e3f0a077b3db9ee71371b6ad0787c5abe38f52eadaaf49b7d9c85c32c4419e4503baa55348ada5ed74e45a7e26fe54a7aae5e0bc58b73c5b52723f5d11af5d42ede4f36726b0b53b3e1a3dd584553590e725273dd3ac585d2a276a471bce929dfc6ccd57ab63304f592f9a8ac9ac438cf193794f35237b53ef))
(br 186
(br 220
(pk 9 26 0xcf868988c468cfafb36a76a64d4629c4627cfb727b06890343cea71221c97f6cd12f390907f57f01ca6d9ce2ea2e11e11e4665368681aeb2f1d8788d1705ee639ed1d6db74ba085e4741537385c1a97969d43d35c7448e439c4249f09bfa8b09685dc6ef5b06a6b7827fd67186e3aef435375bf610937a888f7519f719daa7ca37f7866522ff10ef29a32d385341eae467d851a8ab7e828ff40452c2799a8241f28897cec72fb06b316a7c070a03a983709d101ef4fe329da6a2407ea727ae9d0c23c0e7941ef04a33b037117be50bc0d07539cc73d847b8b8a076c97a06726e1c718183917b2bde2216a3040bd979d0b0ee286535e8a41b99f22a05c3849eedf90e8868b9bf81d88de03ad5e9ed998802ea469ce11f2b5032074e5b827931efc7cf)
(br 212
(pk 9 27 0xc2cc4f73c314215583d6bab46fe22a7af1039a39a2ce167debc2e1159c842a2db8027f27c2e43ec3fc95662456c2c44def623c006b42e34780e4fa030054e00643aa6aa68df23283c71dee7d8768c0ef2a9d0227c01919c3a79ddce174d4ad023bfc81d55da855bba2b750bb888debc44f43be4f918a1b404a544fe4fa0a9c3407b68b388d1ce200c2e240722b1628485d5e27b721628789e4d03379db9c1eea7cf0e22123be3cc4121a72810bed48d168f195d6c7899fe4a7757b4688f0b386e4f5a06e456533b31439025af2ed42ce244fdaa9c02130bcee46a9c5bde06f1ed948b5c407ed4e22c5397522b5e98b6a9c1a173fedf670e7671c15b511b5e29aa553c46ea056f0f8edfc9eca6d31ef347e536cb8e2bbe566b7c9889a5ea64f7106dd002da9748f389fc10ab14da89238baa4473712e439eee217b423e736a79fe6e4f724f65234d8ae210f3c3e5f3b1be5ee722b0b8fce4c54fde6d4bcfe0e68c87234ca71739339c88ef43a5e122633daf9038693c2de77953c2eccfeef0fa5ce753389f21aeb74627f0f001f908f46a940a6ea2469941a0bb8cd0ff)
(pk 9 36 0x1f206292f0f0d4d714dde5da9bcc444be7fd033298abc5ce9de790e7ced10dc5159f252317cf7823ff23c18dc6b89fc44de9bbbc3e3149919dc8315f276729fb38de461ec62b883868f1c556f90d37b9d3b7953711e0085ee72069f1c5dd0c7772af112ff911fec19c11dcb384b8af537264bf460fda952fe00354a1c970ed9c14aaac00c3e26bd6c532838a968df27627b55592a2768eca99e2686a2a97ce40ec48aca9291f253b3f3398f733c70776f0390e8b03ffd9c7561f7158629ad19c0d52b0e6d9dbd7b8aa48e1ee74ca236c53111f8587176ff8c79307cd77a1ab676d390d1e62228eaa81c3145c467c788fa9f2f6daa6e1f6166f75ba2afe4556ac6c9f09084c4635254f51bdc95277b8cf3d910f9ab719a07f9c4e9b20c671bf4dc435ebf2003ab733b67c787f0ff4ddcce456d8ac2cea9f68c52347836660d868019574ee34e40ff7cbdb894f3c771f29c2badd029693e729587d6c258fda3bdb5f223ce5ccf52d9cdefaf75616625f31e5afaf378da1cf918dd14d0544de365a86a0064f97c258f73390e31eea1ff525498f62b0b8e0316ac2f07fb8a6eeaa763db4c4451d551746863d0ecd1e9a9597c4c531b22b14a35a327eceff81bb56167ffe4daf185c460781)))
(br 210
(br 171
(pk 7 16 0x278363b058373c6bef14cfeef32b9438db8bf1e11c1687f623f95a306d94de9a8ef6bbd3c8c414f178fd8497ce7fd240487b65d0d9fde523669ff04bb4f0fb1eba1a55a6ea74d2d66cfe1e82550dd188c0103511ee3756d5b1bc3f740d12c2d2ef17)
(br 165
(pk 7 25 0xea25b89da69e56d441b2a2346c3e5a8e4f42d8f710da5ed91543e8e29a58bd356c7ae386c34b60a6e41e711b8583f5b21e0f788f8580331e0dc377a5446819dfe573837341a12b6096169a06715436e796ee394237ab8d57f8168ff2aaa6f7475954dc1a8e1f27d056f69b751057396ada6ec2c3cefe3)
(pk 9 27 0x83e53af79dfa48d07c0c3e11bb05f44249ee25a186596a8af58f71436661f828fc3a6e47e71c57577c0ddc77b9d6107c0d2f3b0350fb8af288d452b68ce6540f6b2160da5b9cb5447e33776d481cbd56128e4bc1f2ad23bc8e0423d99ab627b338b8c9f7439b4676721b0f9dcd6a2291f96a3b79def296a6e2908dacf23f73a69db8a1f2356c27684bc5aa6e73cb8acb1df2c27103e6b65deda822e0936a5a5e0587d99fd450c7679ef1045e775323e925ed627c1155e54dc7e777143ee7d9216b687278969f4be0a02a2b60787ca32f347de962d6655736129b8b93dc5091fa887c52a729b460f957193c650d8aa63fcbc39039794ef2db21bb92f9aa228f943c431b079356520bb9bc25d9047c4d7707a88bb89ce4d609990b4d5b5107e925e06e5e654b9c56f77aac1e4bc7c83cee2bd578a62aaad253cdd2cf98ce5be316886e83e0fbbc5d2a0dcf25429053e5b0fda299052f175b07a19c8744c60be971aec70d0b71dbc217c9fc9f6d4d9ea43b9da70b)))
(br 119
(pk 8 23 0xd25e32994d5adef2935ac6fbd2f9987db57106d0e4bfd8f7de6646228e10e1a1f40ae8026bda124085d881a5ef7a5e1f27ed497a992f7592ff580238a3fb39ce246069888d4efe7b6b070341fefd24b8b4253a7f6ca6e1ebe6973624bceee35de9af90fb1e8146802530c87cc6c78e32ac2d374f615eb6465174d6f0b66b58360dcbc7eda070fa373caf452108498a6fec4609d24c7109d319e00b46b575f2f623e3)
(br 163
(pk 7 37 0x2061df9b2a91b6ae76cbd9d6bac2c3667d44d1e9336c78a5b50399fd8a77b79a46436d186827ca19469b25d622e15437b571a0a8ff53bbd2df281095e83703b366d66e7f06e426568c52c7ba63a79b57f9193d9f08db518b033beacfff142ec2c449ede1329b4ade511b0b1fb8ae30b81d452f63477996b36abe7152c97dd33ecd81ce70dbcabe29379acc688fb71)
(br 207
(pk 8 24 0x753118f410b78ccac7b88e2cfc0c711305b0b205dec4f2995d51a63d0b9e389ce0b750d87c8d68dff77e90737fd2f6d795a36cdd1c5cec7bca44d28188b58c6c7348b8333c1b7f795848f2c44873a85f649ec4267ede33794e2531f9ada37c89b8c63ce462f88ba88d1c23da1c5de78eae2efc782574877ca3b681dd6f47163e6e4a8c6c1f29b5cec47746b8fdad4097dc698d6d4214041405d5ba64101702a2bd29b45bd97db405a1f4653cac6d608388186c4240768e54951f38fca77873204c481da8398d7ca8b4612f78f07c0e68d0e8ac12635a4fe8d025c51c3ec7af52ade68cf9437109170d)
(pk 9 29 0x8186c3e77a07a53df23f91be525cdd448121dac7f55a5fb24fa727888ca891a1b06b629fd4ef96640ddfd402c345c7543b78fe478c091c9d4f66125f10e39a9d8f0345ca76f13d8dea43710e34171e2817fdd5a505dc9e4327b53bcfc3886cbc6f476b42c1fde535bab2a798a16ffa38e22e81dd01a8eba9ee36934703758f134db1e7178788ca460e63ca465f22b616d1816ff819cc7b46e253aaae504ce646fac55e97e2fad4aa6e68cd6873142c71e2b10fb246b8d03f60392c2a5bbbfee98898a180be2b1d7d68d9e2ddad187c9bc59ac6243238e471151004254e97f3897cfef1ce0ac2deb23317796fb3da384decf73df3c5697817a8cddc25cea2858c6813bd8bfe05b463147d20ce20c060beaa73c72aad6a705e45a32d098393fbc22858ccb5a58d8ac9e4f669d0cffb7fcc69ebaa275da8469d1fc164f1b458896b47e50cb8f01c161f74c2aaf91589bdae99f09517943646b62b461a198173c7e1f3f8ffde77f380d05ad0906ddda3517b3dc73d93b2f4398f3fb464385e3f19c71ad3a1171cbd44b5bcba97bbc5f9d)))))))))
(br 48
(br 240
(br 222
(br 153
(pk 6 23 0x5d43540b00c0133ec29b9dc14247ac7b6a1714c9118ff0d9b1dd0efd3f4eecd85d1d0243a89fc7fd443cb)
(br 159
(pk 8 22 0xc799f55999733fe8f21a9940bbcf282c1d4a8f5aa1f2f8ff48019de2e0cb7f9d1efe9b8fd2fab7ac1fefd07258c5625e5302c7a1b84999fc0202c7a12ef3340c049bbbd0100307fbf76a2786f2e6c5362eff3bc5c06d0e21925576a0701e6e18ac6785eb249fa0e1775924b424cc2121c0b26e0e01291314858018020e6ac85faf9435490c86e55c13f875d790d3c43a9b00dfa1724cbe89aa17fb62969a0cbe9540c65029babfd213af6d40b66c0df670bdd)
(pk 8 25 0xe70919bba6837431dc26d991b9191429ceb49a2559cf9ba8904527a0581dcddd145749b5545e4f612d45b9c3a07ef27b082196ba32a626d5ba98d00e32131cebd0d2cb4d37231263a1db506fbd6cf2bbcb7690417a9b1e32172925e1309c3a986d04ffed4b9df0cef7f513ac25d35b3a6da0717837339e1fe4a78cff7b6a5816176d536e87d882340d943e6b0ea5e81496d481f385c88653c37fc0c0ebb57021f0bb57483a63db5e53f333f7e41b9fbce75e4666c75216cfd4c7c3539f54b400cb62121c9e75334bf95b18d119eb6b5429f5c79480de582cda75490a76bb83880d37ea1b07fb1e5ad9f6a3e42b9db5de9a0ecb02eefb161cea7f929ba0431585edfe7777b1e98a75cd9b6acbaebdb52d96c74a4f6440b690f)))
(br 228
(pk 8 25 0x61690aeaf505445ebdf27f174ab079e2250393c4a642128ce2503e6cd5f96f118f50d7aba4d5694677c848db6a493e7afe85c7f7eaae6e4a8438033feabbce9b5d467616770bbab4b369bbe7ef124a42ef24dd756945614804378a9848019fc5ebc9f23003cce6aaac9f3f915ba9fa82462c548585b485dcce49ba9b86e17af34c0bbc0198a7c9c93e43bbc01119df78c97c85c7feaef1b4dd0d5aa0be91bc6eb1a6d5403490ff)
(br 174
(pk 9 31 0x1033cb40e03c975355159bc010e85c1e8b4d06e074beeacf93e8b3b22b6ce80d033145829fd447edbd40b7519c8ac1f24759edbb51693e641de710b278afbfe833fa0915a1c32de721724cd361c2f9bf288727c1253ab3f608b9cf42cdab4ba2e02d5839b14d8b3c4c8eb0ba0d77489e333c5fcba8ac815d06e1ccebdb521d0317e7e6c923a148427f73f100c0bec380434656178f0baa20a1b021d21c7f07fb673ef19e1d484e5d4877bf90ab817be722b004feea1d26739e2019561b9ce25fa5a58a01d9ecf949bc0d1727d348702e5f75b9d44e649d76a4871ed2c2c8af99c811ff4f810ea485eac6ad5874e4259bf2985e3c0114dfc1ff314491bfa9ffcae74081db48c409eb9e834a9ca9821b6fd4101c022c527c10dd399f6a6d7e453ea3b6d748cf9cb0b4acbc92817f24275f8f0a45c6914c0802175b63e628fe534d23ef)
(br 140
(pk 7 24 0x1e50ccf2c75a976106e3f7c828f2be568a585837f725ce9a31d220c95e89e26c54163519ccf8fe4bf801a421a29bb8a62663d44fa7829c9dccdbc5d519caad5af4f98dc8ad85c919f7cbaa33b0b419ace52e3296fe810eece7c8b91d3d0306bca0b04fea1d929a0fff902cb492fe58a06996bfc7f73cdd9b)
(br 198
(pk 9 27 0x4ac28aa2329c0d6d2f4a87d45e505f0c81cdcf940a8a0c3a43f39c51da1d27d92c67d97a63e67a3a4ed1ed039e9529903962205b7f8cac40e5870f9db9c992446630fa6af7b5368cff381d8544ed3763dac8199188d85c8190e9258735a5a386c558173fca178b20876b607a41fc74b27d4585b518f933c36de1dbddb4c555a04fe7b6222dada879a41d1d83e760b692fa1c370d8b45dcf9981c2d0de6a21dbc0fadda83bb1420ad4dceb3782d8f0da62b6a1729b493382e5b25021309c95e81c07531ff080b0a96126ce9f0ea5e4743b68668b3df2299e944578bf991fa5e9e1b6d42e92130ca9b9d5e9ca3d337fd1dd1ef58fd2fd9d85b4e70bbe65924287490ad827387d581d074060dc0740ece9084b6a31cdc5324dbfd36a217010f41ba42db6fc3d5f4ba0b9f39f962993438d9c6fd0b48413fa0dc75f3ef940f0925fa1d1b290d)
(br 100
(pk 8 30 0x7786fa885958aee2622b66507a1ac6ecffe9b14018352f0e8de22111e78c0887ab1018374d4f778343acfbaf4673f4fd2675e0f7b46e75ef10d7f46d341bf26ce4f634cfe3d859551bff4ab43b1e10ed42e33eaf131114d7b7cb9c1a37eaa88710b087475eaa90ffa4f14563285dc83b99c398110e36f923b32aa7e40a5c7e178370689a03eb19cbc07b6172add43b04757ca1ab6281db57941b9dcc6006d9dcf85ef5a1cf4aa918e5b575ec24a8998a5bf31a1b36ae568217c81bbaf1676162331a8dc0233f3719f4f1cc085caf5e554370db628b76a77aafa9f2214dc46fd5041a30e42c2f0b87c7e809bc832ffd09e163d9bddfd43a0d0bfd352a8cec20046db156d2f4dcb58d14cc444cdce9af657af0680184280cb5020f12eb)
(pk 8 32 0x1ce7fea86654d21c4db38270444874d5ebebc0dff4ca8fb7df95f5e22e1d0321ce43665207163af9e75f507f9563a4d10fc9b3b11ac5fe3f9ddb50eb6721f62855d78f94eede0cade3f233f5e29ba338743467f99c37c30e6ac7b29b1e67f94c48c274ff0d8cdbd37ea578ca8831bda0bfe69f23a758ce4dc8cef9052dab7b394f10b1a0377cb7af39467756343c02d5c105e0d37b0a5e9ea655ba9ead96f786667e789f3568dc83314e4012d2aaeb16d00c007cce32ec5074351f2ef1e8496a681eac5c378a62d589f9be3cc789e4c1ff2dae1614d164f623f73ba85d100f672d4d08f61c1e77b78880f658e0da793c76a63510d14c46f92d75634e70ff2ae6e1d81)))))))
(br 140
(pk 9 30 0x278e51724d64fea9ad24dfd8fe3e3f87b889e62da9a8ed8a979bcd7a036a9bf1673398aaa929ce9b9c58d195a38b3e5b9e10aac53ea13084de0d6623c9e635fcc471193137a58424f53d5059d68d9f355047834c4be63794ac514c9af10345c7127e6853314588f0fbcb2639d4e3a4084dfaaaea8dc3667c5275e9ba685e5c27d8d3bd9f7c8513e940dfa7d2ccc017155a031687a3757886fdfcd510b48e27f1670506e0099f6ce9475e9a92842520848f16b10baaa00c01aca65e5714dc715f33ec2c3ee74e4d60f578802d9315544bbfa5558ac5ea33378b9e50b216f13ab67367712308f794d68b22b4356c56d43ee2a3ba83d557b3674a62f9cd883b38ff217c96c0800232a675a909acec2c7e8ce237140610a374e64dfaa055fe34bdb55256a6e10a377ac59c466bd7a9cc9bcb7f11bb8fc8a67e7cd281aa9214a1ba1)
(br 100
(pk 9 28 0x37125a26e10aaa0ddfacfafa634c76cb71b84dc09c8265e094179169287dfabd6ff18706e6f5f52f3c84e126e5a7e2d37e0dadf98d1ba6f56051f5e75e1713cfd46f06b9e422dc948556ea55892233de650f9bd7ac22286960f3ca5e9b85cbebba371198d0dba8fc75f5690b8885ad84fac7b4f083d2e3f4bf9f04cf2bbfb2d5b5bf0b87db28643c20bc5973796583687311df681b9ada230b91e7b223bb28c8ee7caacee18afda425f32b6464ecc678c5eb0d888ca02ea3b6573f1c8ef5a423b7725cf01cc887aaa686c9fb4db2f0d249d555d9c876f662164fef188eeb6c3ed353c773906e658edfe331b8c56800dfa32eade77a51dce442111369ccbd713e46deb73e23d6dfa2f0877b80c3ba1c37240161e73f55680c0ef58028150d54728dd422673ede754a4f62699d572101cf2c73b8ca79efbc336ca19a270438a4cf04db612fa388a5e43324bd29eb070d53)
(br 90
(pk 8 28 0x77cfec444d1b8cb642ed218c6eca32b78c5efca0d85eaa79787248e3859c649fcb471e733ebd418e3cce38ea9b747ecf96aa1ce7758e65690b8b4ca8105e4b11554067f9b93edfb384ce33438c94a51094dda43ce6709f3bc973995a43fa982e2637d9c1e23cb6bc486965147079266f382b093fdb481e75ee28dc1cc78a9bb8e2b4aa91f040f11e9b905ec4c2e42c58a9b9de8c4a0f7108f7b09b17b337c8412cf61824520f3b7f9d85338fb75e1712e918d9a314121db5353e0c6337378c6bf8c687890a9cbc7fde3699ce4979f629a56937846c4747c6e26321b01d89bda49472a7cbd79141b89ce4ad51288785cf28841ddd794c1ba6285cb49f9203dd791e11b2879538dc46ea7df5e213337f0427e22b90803)
(pk 8 22 0x237c30c614ab8893a85f6624a3375e4def27a7c099ef90bb483c97f338429cd1c33b56a189787d111b1a77755e86e26e98a9acd013f915debebf43bfdbfa1b4a89f8f23f77ed56c1a5a4cb606de5f6248743249325eb497bc85e18cdd9a420abe96fbf9c5139daf230687de52437a9792f5a5edb1fe58fece09fa3af23114d34d9de1a7a6d2127a6835a502a13951c1fe961375f046fc328ed2b40df0a6281c2f73e667953)))))
(pk 0 0 0x0)))))))
(br 114
(br 180
(br 146
(br 155
(br 134
(pk 8 27 0x41e354ecd39a5c4c9d396fafaab7785ecd1e81a080217bdfd6c03187476c55f46bc9b1127470ec67163482e5eceb05e4c95df5a16b5e75a3f94dfd7209551af4a77ee7d65f203467758e638e4eb22494095e4acc4ea54445f72778f13bd07870bc4a2563711c3bb92bb1da339c4eb47057aea622bd8bd8297275f427092f3d626d9899cb7daec28ceaaaf50b3871c3da3db20ade53ace42fef1c4a75549d042f3bf72a629de8e6fa7bd589d414514d552775c728588c3)
(br 118
(pk 7 19 0x80d3b1c88d36a6c6b085ea7fafa4565fe26d4e29a56c2e426dc39871b4d0b458a1a25328ce5aefd6133f29e5516b8990b1da2a737eb0bac2714d69c9144dae1378476cc764bf150b085cbc592f13ea628c9ce69fd629d4ccc538b29c2f2172b38fb)
(br 158
(pk 8 23 0x509db7f914eb272f75dbe13d13327351b08562cac5fefd09e33a06300e6ac6336ba5c73ab45ec227197eb8ad62b40ee90cb44792e2a994cd039586fec56ab2585675c10ed989b2574d7d5177a0b0aa4179d626d4c832d551ca4e2dfdf58d8aa6a122a8b0afa518b389d523d36a1fd9090c17a433532a06a7fbf48876e220b88c6c350c0631aaf0bfc27a902bfd18d63db9b72984273a4e634d453ba5489dca5d90b7c53c207fa8ce1d98e749ceee62201)
(br 238
(pk 6 22 0x1bf53234de728b1af9b714ab9bdd24a35498d50a9c4e1af2742f216bd228c39d6dbc8573117954eaafe8d8a11edceb37e23d7345a3a9c8d1154a844e10e164b3f558a4ce13c33f4212ce81)
(br 202
(pk 3 3 0x14e560dc51d1)
(br 185
(pk 5 14 0x10189e852f16537948acfd57dd3b85fec263468d8503435fda9062c9117fa53117143)
(br 174
(pk 7 18 0x3f5ae17d2ff2a6a82715a795fb74fd962b149c5313c84a111be538c592f1ae719abca4537e8b13edc13c114dca178425f797d9de6fdae235311e8b2352f5098c761bf717b458b3a5e3897d9b6368d69fa457159d97dcfbbd2e72cb28c51e4e578d4899fd6a7)
(pk 9 29 0x1b723ae9bfe1989860b7c87de415df699df93390f9f4b801a7002a309d5ea5ddf0db773ea7133c064e222aac2014ba99ce8bc9685984e9c14b1df850b6c89ae6f2888b5d84e46bd36f550bdbe2172ea72991dbe9708e0969ace2f13a6d8585ed8a75aeb6723524d32ea0d10aa6ffa76fae6c211dd3885e5aac5fd3bc828b47534106e8e9dfd7948f0c0048ef49f558fdba8675a9f9f2167eef84f7d3d6838427a2d7147a8c53661362711134b3d7be83c4f6cd7d476151b989093a9e5cd1955a119794cdfa50d39d6211af433121692df298d7fe99b0a4272a5d4fb729d43ee2cef1b9b12e15a09cfdd3acc598acac55bc384143f5a6a8e4636e156a60b9f7b88f4943389da72d47147cb99f0e0cdcffad1c03550e265a9228d36fa39db0c789c3a8c2f1caeb08416fef0eab61330bfd0194613c3a26df5c29ff4228e6acd9dc678740cf2b69b629431e374db942b57adf5f44ce5199a8b5d4ecc568685fde266db7208eb25c1e1c699050b5388ff4830cba22715f44d2ec3247ea9d54a76617f94f01842f76b9bf))))))))
(br 165
(pk 8 28 0x14c1e189d5f3179535763f139cb7dfa18b3637142f95ba3d730fa06bd43154e49d794236b70f1c3b8e24071184ec8ed29fa1e299dfbc35e4eb92169cd0366c460ddbe5a66179d9d6d70aa9a9cb5a1a89c488859c89c7719c7393880f11bf4e6cdb0b536dd0494210a707f410c3963b0fe59cbdcfd82070911c20929a181a64612e7ddc9c21257ea5e7ed11f96932844e13ef8c28b11e71473acfd1a9dd7a4e89e5a199dd)
(br 174
(pk 5 11 0x26dedf323f41ef4b66d524b1977b3617b109f954e07)
(br 161
(pk 8 26 0x61c9c2f5f505b721e97651a04b5ae8f111e0bcb5e508cc6566b5f1da4a9d1e234cd36828171a0e1885e7d124789545f72a655c0d16118a74e5181598ad16edc0af7caab6f7a1d7a4ee4ef709cb65e5182198b04da98907b300eed1613c346a6bc2787097fbb34da0c42dbe2f4acbe2de1d030fa2ff475b6e2719f4782fa729ec563af871f946485d92f42c66637dcb4a7f29807566170d03226b846e1daf715bea213bad0314cdf8fd734b8a6a37b9731f891524f2f18ca6f75ceac2382347076e71a81fecb)
(pk 8 27 0xbd4482c6ba6df3131af47e01e32c972180c1ec3a5fa7e8c69dc51cb85e3bef53fc53827edcc821fa633877973bdd83cc5a32da9072a9bfeab2d0bf48a64ba9154c7bc2ff090a19752978cb340e5611cd9212565a3b89def5313d37422d9334ad769c4bd225a874cac3e725f5140d7a624b18a996d3fcbddbb640eec6e93f348c6a5bba421982922676c87dca13aeea14974d2db21f23c6358af445a28193079b74857d28c4e42d9b539186096777fdb3c84b42f2bcdf0f1192b23ee9fac6b00c4423fef111a2ff14782f9088d60a99690e5681b7c909107c0640617af445fa0f0bfccd876e05eac511d4e953ec5348964b53437fd565ba5040e7a471a1416dcd3d31c7fe4b6b264b2991eeedf26ac4df0f19c0c3954c5e1ac4f48966d2f53fac758984c5bca07)))))
(br 106
(br 186
(pk 5 22 0x147f53ce5ae66951141884fd6f3f685900d561143d3c49ace6286c2d043143a07)
(br 134
(pk 8 26 0x157ebc1542baff6c5634b67cf3b3c40ae6875b388f23c080ad0ced7c46847a6d5e6aca9c928ec7c7d08ad7c3e6b6f5ea13a6c94a676ce7a6d2a8d1c4628af1dd0b10aaa681a5c2f2748587e38c6b90e93dbe270125ee25a3d29350f935efc8db64f3bbb0996e79dfa9e92792f8feb1de53efc0b59d31a46a782ffd540b62a5e9e22134a54d2c43a717a6c35f2e299d6f4d862a557dd72fa13fac99c5b1f1e9b53865b13823d97c33a4637bf40a99c52f11404a3dbe3f0fa6f570189e1c66836557cf72a8bfc517cc3be542862fbb35ce638e2f2c10c51433d8bd64f4a239b)
(pk 9 30 0xde14c4d276fdff5aeab09b325daa25164d0f2d9ac8988c56d2f8e0d285fa122281389bd56f5bbe781a1f82763cac2535b5f279d86ba6d50941313317c99c98d52138b37bd87d2850b78cfb84e6b6e760d0994fda7bb91c3ae9a2c1a37cf19863beda792b4ba0d4dbec229b33dd564480c0def5b610f10e5d060dddf914cdeec29a14f5fbe423141ad9b4c61d04989f73e6fd349d2161368e00c8a1f406a01947eba6e75bbf0ebaff3a6dae6bce7ce7f9d3de064e98d2b21158a74df7ecc28dae2ceb69ce569b933817ab1459c8e621f662674df6293d1dde71b3408f669bb140b4186be422b326abe8e836b14c656b6266a9149d361f8d30bdfe650787d4207db515f75c22b35befc42276ac1166db1986a6a4bc7242a6319e26da65b0dc865377a689c9d4051c3e4fc10c5da38ce1bbc4e2fa7442f09aea66b94793e0dd1aabfe5c9a27f7f5bf6e85386ef7e9af4dc1583c1bbbf5f44ea283b7135df0185ef5999dd33587c1ec2824075666940c700c994d2b0fb0b1af5bdc4e9)))
(br 96
(pk 8 27 0x17cc47e909390c27439eab3b13779bd3464c48c4223a280400b89dc664a769a7277459bdec5f962746a2562ef1311531754c0180a6959dd4066fce2228d5447e2713d5616328ecc1e80d560565e22b1515a339ae5791a887dff08b0d47888da67e29958bde09a587f889393c4743975c949e210bc862262a629c79082ff5e91a437e9599c9dc1ba02c2ef12cbcde29d590c018fc4c979681b98e52561d11794426f7b6125a566f235584f2f2f52da355c725c3c4d74aade5459bded3cc7bd0269719b83e88648d597298b3a84d60ad7a37e008bc48e485aa6f9745ae6f2bd80227baf5b46b6cdaad4fee2487c7fee324b879267834f75b226225e57a47283d34641a2218e5eaad98a4916388f2dd8cd248cf69e94f5a3d389)
(br 226
(pk 8 29 0x8e4072c8ea7a516699e60182b108a644837d7b25d2cfc534b5b458997ce20f117b4f3940a5e4a85897d384d59b89f2f3625ef12e0fe865bcefa74ba989c94825396319e1390b10a9c8ffa0846fdfaeb19a021e179af37053d7410749e3b641ea74f7713a4b76273f0efa42a53f4969cd5a371aff9cb166db24f33849f2f0e2b32c2f5ae8aae34e42f7fc279ec4ee4c07cd4fef409740f9ad529a7a05c44123dd07e96cbbdc69deec3ffd66d4e17a5eff898f8215d258b1aa2127fefb0cb784e35464fe585e407aec2534bcd58ecda9c1e8123210c6bd366f4bddf9ca26a6b7ea194d8e488ce38f4da985e14f5cce91403a910a5f2120c06cda9ca7416b99962aac024369262e62b5d409bdde466ac9)
(br 186
(pk 7 26 0x4cf723cbca17b9309bb896dd0c95ba095d6155a04454c9e46821763cadd37ca5eab40a0c3e62f68b110683daa3a3dd7a26fd3b10a9ce28190902047fbfe9ff7837e7e7acc646b4651e7742267662b1f46bdf2e44aaa8213e63538109f37f0d574ebace167908a6eb0ffdc45c2ef2df90dd6457ac7e622682162b8b0a05de4ed707)
(br 206
(br 66
(pk 8 22 0xdfaf9ca9cef0f4a773da6a7fb87e448201474dc4a3f7c83c8e441a776dd3712d77f44474f75def409993905998a992904c402a2be9478ba3a222672708fe83b37003b736f522393a6e46ae879fbff35fbc3346817f27e9fe90ec9c0ecb693da7dd1331113b0428d64036dda3fd6b84e9754076ea980789f8a7ee0f34f78030264eaaafaef1f87e6fc8e8a229ca353b9d8989db72753e088e8a00c77474ad4daba5f26f53a0618cdb31882b73ea634bd36efc59eaa419af2f4e68ce8d52ea72268c9713e6dcf9ae2780c8301134bd7d14f0a9c667d7cbc734e446659e806614bcecc48589afb372182b416bb09f91c7c27ef07)
(pk 8 23 0x3f40e324a7e22a70903c3f2f08fb08cd21aec701ffe87db0fc8bd635faebd77e2f35e08f58fe0aea3b9f9669be94f3cd297261fef87375a40e229ea75b5f42589cf82b37af5ae2277e24d369f8402b97826fdb92e8e767777873cf9dc2f072ab04d6713e21178bbf08d392f42c15906e8ef0a737e92afaa603ebbda588d551ae479b4f4540929aec4d72172e056e7d478ee3ae5e107432976e7b12cb98ce62288422e9f700e2a9dcd7d542f01e5c3e224bb88420f28f73ef7a714ee6439b897c20ad1dee960f3d73989208492a9cd79fb3))
(pk 7 23 0x13512e5dee1dd553a05ee9a77ba6b34c17fd16cca73f18edc3ffd0340df5619a47c77257bfb3dcc5bc9743f917acc972e62be85e2eeac30ca5c0ff66bea9a9c0683b8722b46a1d4d28f0dfdd54c120edc538e855f79e5d25e9fd26f031c97697b5f53db729a5e27ef1ef2cba1a42cdffae626de6a0a5e06cd4d5f6a70f)))))))
(br 192
(br 140
(br 158
(pk 7 21 0x13d982f4331a4e8d5323eac555865b4c628718faca6c72320f830d62ff0fb7cc5571c31ace6a17d4d354b0d06c227404ccc62339037646535eb09d2b7c633c4aa607c64363894cc9d0805bd6a968d3e848d3911898746264d671779ddb22847d1a94d8bfe58be269681968b4cac463b28e779687f5)
(pk 9 33 0x4b13bbd057ac25f7fcc7a89a685e5187c1eb667ecfd8e1dd1d7a4ea0b097d47d9c48ad19c1eb66651a6f94a938a981f0214cef1d424647921991c30954dec85bbcee77c322942f9d9cefd9131293a3a0639f38a06a62792ab9e9b8c5243e0f0851c4631518e813f626fa83c4e62ef0f94d351d693ce48d328c898c66a39dcc6c580fdbe17fefcaacc56ccca343490ffb130781fe545a6a846c6202e3ea9ec4cc5ff77a5a7aac344f77ada061f3589acb62f61f43400d2a18029b9687e9abfe4527585959c2f459de1cd4db21ccbf63af0d5ea8a5e273aece778f9423629834ebd6ad8b4e77aa5e9723537e1d0317d3523516724e9dbdb5feaac395a80a7b0a486ccd37434b3f49ca3261f92e1f29842c496944e5191d9a06ab12938ce3cb3dec1a1b43472340112b32df903ee674057d5b4bd84a6823f6c98868f25a107e1a8a32723ad1d7c6e1f45e7ea85c6a373589b652c4bd6af82d8593d1baa87))
(br 90
(pk 9 37 0x48228f8f01a69d9a47ad4e03ef20416134f4380eef694e89b0243e6ce227382bea39e92f19dcc7cf5a3ef8d31dece24552b4771d490d8cc3b3bf4cf3b802071f436a69281895dfece213634d28ac26669cce54787cf6ef33f2834d287e89dfbe336b5462211f1d53d4ea4612e6e373bd1b83738a6835aa1b20934746a22e7c0b5cd7d98a11bbe7ba3cd65f40ccd4de50ea350fa2dcfae642c874d068f5be51915aa97a888a380126ebc4bc8728c1ad20fcd569ca321b3bcf4cc0d1e9504d63d0f8993e0099bde6c44ee8cea946e23c279482ccc445cf9caf4e54bceec32c7af48d24d0e4fa5e3bbd929c5841a0e203072292be890dfa5a06770dfc71145a6834870914d98ebc74e24e9478a3c1e9cd29a7703bd865a5de92777ac3597fb088a39d788d1b999a65a9d161d3f1eb475a6ae62b1628b5c42f1c2d19d5237e438efbcebca346e234b490ecdc28d98d2a638fb3cac5aa80ad1110ed34453bd0b7e654dd47a72a037d354fc77371472c25b154a79dd05de17837487db2f64d2446bd40e4fd2ef23036e608d4e9ceb1bc3)
(br 200
(pk 8 27 0x26f421b470e8828e3fd23135435ecd64c51b00377939dbcb2ce23491fea371429a87dde81e9389378ddb28ef62c58611e6cefc2c23a72840d10bbc9e77d0e95391fda1c75eb4969b9c448825ac2cdf9c41c0726e4ce713d1fad2874d4043cd4365a0f48da33b36a73f7bce21232816163d1186e26ba43c09a181a38cd8bd92e3af29ec4e1835de13bde3c0119449018786d680ff20fa3af6d8a86ab66b7ccd41bf1b4dce2c2276b39438591c5fe418cea909a869bf6cbbc8eb5ede513b0b4386fe3710eeca1a7206f281c4e9bbbc25ec8fbf)
(br 220
(pk 9 37 0x94f13915042727ed84cd8d1e17a6a4d5950d431fbef114ac648f0323ea92b6e1ce4ef01e6e519f4434f3111234350bfc7d471b6a83d8f38a6a2c6221c0c8ccad907a33e93550e08427a434b4a92d25a1c7acd85fe7b18ddfaa060d9db123b8777a1a7f94fd8ce794eea33bf0b1d44c09a5c48e81a7b4b6286d34159eddc47b648c8e39f773897e588877114711cb1b1910f03436fb641e8b5b4674d6b538460f467539c40ff9924b4052f196162338ea86e4f7781bf6d32dfa072d079c41ad51d1cf8f88eb5988796814bd8f138488d19d9b539c4774f11e710d88e48ee6295196fa185e9e7b2341234ca11f7846652277987388f6463f2608fdc0c121e0911ac41fa412696287ea7504a9bbd85036cb7d6c44cd93199dc46410cf45835347d7338df865ea870da8c21ce2b5f22328c2b3d91a773b2fa5c4d0c23228121ce25a3281b641e9ba33a2d35ac1bf1b2d7783c74778ca788f5c2c4357ce6c42d04c41331f6c631f0ec253b9ea06ecb480dcda0447b4b0b27f8ef2519c1fbf)
(pk 9 32 0x23bd9dc8e510d2064177d2f6cda4a9e6291a137125e1ec2c7a3b8770fdc86d47d8969410f5fb96e246fbe21d3526619782499ceb098bcc78fa77418e0a3e85dca3235e511ef913319fd450a1ce22786a060f0fe95b01aa3a238c901ba4fd4f0cd22784fec75ea71b9ac4ce817ca06df13ea13a8d2f1ef7893f5eb5fa0975776fa79df355b0343d7a1f21c2534c51f49de7d3e51c1b9b3ad1238bfc2a86d443e8e620f1de3728d0d371e04a1d1fca09778f4772728d365e0ee3ff7fa63859fa438263b62834ea36865183d3569d6047cfb3184b99c7a0f434b9fb040fd21f5b4d06b881f19cfd389dd341a5196a33a1c95386e11c350e468c67ea851e93b8f4b58f1f5fa6a8d8e80abd5dd4585be071114d069589e1fb3dece795cad8ca7b87073ee39f4d1d0835bbfb616d9dc550b874dd6c6764f724123b8a64efd4ba08ef25351927ecf51fa6e228ce4daa40d944f0df523f94453573a270ea6e23c6585893d29266817a848a95ada39f481d4e904dc3929cb7c2f4bc7fd43a323e881d4e94def23)))))
(br 96
(br 174
(pk 7 24 0xc74a5ca949696a91678a3c51e616957b37e9e6bd730ad9afa2d9b1f874661d7b45cb490d7cf196f07d2f9f257caef3d65f4d69aa6ef28f6374273d07ea719270f14cf904e214bd4e0ad42a671a914dbc75e6993c8de55cc2711ec39e58bea79495efc1e0d6aa682b5a21ceaa7564b08cc89)
(br 198
(pk 8 22 0x17638a654c33dbdc96878e92b609dbf1cec5343b64a3ec8edf178de656c45234c67dd1b374ec44f2c0e5e5d2efba5cb6a6271f8c8f43622a926174dfa9a19182643ad0ed595225d56a3750e3f4d52a315592b757ab69ab62cf273760e9e87d0dc5355e3d2f07c98c8688447818c8652a8183fc7a23069b92e8e9ba2c448a3e1b68c32ae96b1116b2ea3a5a6e0df8034dcaf1d878643d58699185b752ca7b22983f0ed92d166b41fbe901a862d63a5e52038b4b218e8b65e06fb113b0f0f9947e92b7ee3791887c7aa57a23cf721d1a764b911ee4c36933c438696cc8ec2b3de38ed44443c2362241d86cabebc4c3640e7888f4d6634a9f6926f4676161d71)
(br 106
(pk 7 29 0x4f47eaf6877acca761f40c1e8fee9a0d4955d4b48901b262493f2a2c441acbfdeb4769127b87899d9b34cde75d9c0370dd4aada44801a4263597fbd68e0f13fd43674a96280c7563d02d19c43e660069a9352b632a17b91e136a40f9537853a962d224158dff7ec2c3aef435d)
(pk 9 27 0x3870858eb106886364d026bb891c81cfea0e878d7cd1dceb0fd90e1321874346543b1e2ce7ffa9a5dce2430f4d09fdd09037b0da698f97a93f6b6df472167b457943e0f4d069a6f400d2f0eb1e96814bdcc50c3258e84e86af1484019e0f08c3710e1df94bdede575e514dcba3b56432061eea9ef2987d9890e9bde1307bffee3bf3cac48d55b47d54211dd40be48ed3033d934d389a46c75f3148e1a7cfbad90ea7003530992f4774cec3c3e696b099f2d6e2534091d2f419c4a6faf651ad03030caf2b9f22c75b438a1d24b8ef6c47b9340d4e76954729cf12ec48ae7c7967937c837a481c718485a9c4d8dcc722c572c3e8e23db38f06e7b933594e364f7131f64b0fea4f63c13a1c987d2f7b34c7539c41e1a1432dcf9e562319e3593056d3d4d236ab6ceb69a46247b4f26c2bd3d7be8e4f7bb288be503fd0b1d7a572e41db099cf77b47378a9c26734dd7b081fe1b8014faac6f1efc36a64331778cdbdf2d190fd9bf14fe5225e84fa87d2e761381b9f3ddbdf5ef90991a338de54cf62178c593cc69cf2c73ca4ba34e2b644f5d58904ec6723d4bc7e469c41b77485df341b0d16d988bbf4673dc6c01c9))))
(br 72
(br 174
(pk 7 26 0x12f3da40d1027fde7eb892fcf862ae6530ebc42717b6946e51eb9914eb0fb3ba0706fc8dfa3f7bcccc5a5ec53cf7b9634ee9741bb61c629d67ee3c87ea5d77939d66289e46a921fbf043dde672ecc56a8981de5a10343a7a336bd58483b18a1dab75485fab412eadba5bf427975b0f19f6b58f1f5341a7103b7af22b2031f1f83c80c4915535696a74b8f44e75ea1485fa8d)
(br 198
(pk 7 25 0x1d80e40d6a84c5fbe5238bd5240ee86542c69bf4fd4bcb1d13a3fb874647e8dcd61b2352b4087cbe9622d71382f9f0c4f47f2c584bc117ec85a75aef94644e12c2761e16bd70d2d0e2798a5a17a486de1bc5690ca6b9abc55559d0036dd2e2780d19c1ba42a914d0ea10fda5f28138dd07ff4246943cb2ac6c98a3a0f0d)
(pk 9 33 0x169f22d2651eaab6e86537788df1e51eaab6e86ef0844786fdf53dc16dd06e7c252fd4ca1f6fb0b3dad5b3b1321c1b05fe9ee6a338ebedd7813d589fa1a1de6a1f389fa2f7be90b15a4018258d047fe9fa368e0dd020d3482e427e847ba86d0fdc1ade043d51c29b7d45a5ed87a9ed1cfff4c69194223868370bd03d2f946ef291a02e62bbf55b1e3f442d2c7b5d56365087797fa27ee0bdc47b796e8e8d236f29c5ee3af9e23af2617bbf121306e715a175a47dd79683535f29fde0746c8c2990370e768ce27ee7128f557f4fd1246e86a8ce8e62e670da1bbf672af48de82badf6dda41ba1c849a9efcad2778f9d9c96988ceec79c417cc5a1ea5ebc135d17a063f46ddde502f2d617946fdc178f83e4d6596a5435347750c73ddb14859dccfc082453394ff48c4b99bbf4706eab35a06d8ab687361c8dee46a425b0cea961f47d234c0c9ede46e8735853773acb6fadfb4d06a048d003efb3a05ebce2621be91c662bcaaf10e9d48c00d56a12d3d0de1bf71fa27a8f637f2094687b3791eef8f3de3382626041b0942cfd21d8877963a3787fbc7a757ea5c3f12271fbd7bd0cfd267eb78f48c659a2d7e8681a068eb642f757791ba4d3)))
(br 60
(br 176
(pk 5 20 0x9e2763577a9c44d2cde218ad9d018748c871df49d634d4a9ce21d0d5094e212d)
(br 134
(pk 6 21 0x77cb939dc7ef2a384a1a2c47a80199b5a1d6cea1484c68249727bda9f53b9c5215582f225d670d50d3b4816f7)
(pk 9 33 0x7723393aac1a559eb97878fd2a2505de8631a3907f8e9b1a811f633800b1acf8de3f2c3d48ce2418ba3231a3eaf9ba3bd8592aef389cfb5f544f64e3f1de3a09859af216974b09770bd8d3d7de77c1085b2699dfbe7784c670790e06233f97dc20ec3d788cce34cf6258d07b0bf912a2767085a7918b98045ed9ceb2358f54d06801d484995315ea9c6fc1a250e7bc8405e9ecae7d854c4e02368df267c3fd16de3d47e75f61f4d2ea58c5ca1f413b136de420fef1d7bd1a0661febea435e22f5e269a562b9f5300341f28715f0d3ad584a51f5e975ba94064388f130c501098dbc6a43149feb5b4a8286bab4ba3e88c64eef71d1d4d3034e0a9874252bdcb74a8451e19a783cd61f4a328e00ba889394c338dc3e9a6f470043fd3723735a687d1c8de84dea7db84e4cdbaa58d7b953a5568600170fedcf861e5aacca7b264509e39dede20b313178a79f2fd535a53779445ee4604fd48c95a57aa110885847a8902f5f2342131a65693ba3aadde3b92a844dcfaf5be666f1bc5e8e655138b4b0f50f8883d731f8c689237865384a6b0a8573f74dcdf87a6ce2bad9c00eacc6bdda4873ca9a86ef5d3bb0b4147006a56d9d)))
(br 98
(pk 0 0 0x0)
(br 228
(br 24
(pk 9 27 0x10e2d6bc716e91750ba11161609a163635d2f74a62f3dc492d01cdc1ebfdc0f3afb713a975ee43fc83d343e8eee810eae3fbde0d84e923ea801198ed99d19dd4ea4fddb7178b4266e03d74cca6da34bdae178d843c7d5409c434690df0b1dc873a9e54389ce5d33ddd73677ec533e906c3686a426965dea14fabb87f3716f79efae779c86d37192735638899b785d6775138fc4aab52ba2c54dc6fe628d20f21ca90e96c271617aa8ddd57a668218a4faaa21c4d59ee6a8e42ca6d90bd2c83fad206e4fb7aac0ff109fa7eaa9d448ef2e75262edd55a14da94dde52f88919567b850f5fd2755bca9a515a35c996aad1c49cf87d4b546b96be41e8b4f10a37ba237d74313de92a873709fd44c9d160f5d5b0fa6bdaac7fde0d0c5616755091bdd3ca250f24ab5083870eef9e4bf3e34cd66f27fb4582f27cd6f67eb790e2ce98a27ba07087abca9a755d1faf975a43c41ea9713191f03e0fba13b36dca66f2ecf09038699b69469deba43bca666f4d4b0f83c8a4faab56190685eef27d6a5)
(pk 7 22 0x2073c87ecb443fe88f194b0911bfb10599a37bad4388ddfe53a9105f019560ed29a6a9748c43bb9270b5ebca1280dbc5b1939753b904b67b7c0ed2222f77a6ec85a96ef114df775359da43c4f819bc8b0f094903a688dd5c59b11613ef6921cde7e86fd41eab2d4a2ae037b8515a27d54aa1ceeef5d9b826941081e949e3a4ba4d374c55086f55fa12070d))
(pk 8 28 0x2ae0f947e0710e5ca64bfe9a43cc37400c860d3f0e90da5fabe90eba5310919c1f545303599faebc824629dd66d73008fd75f2b4a035cd9b1fbac26c22377124fe6e4903cc4a3d029b9fb36438160dc1a75e2426f90390e0f4c55598b7d741a9e7553ef0c5e5d3d3861f130d27d02c7a5efd078fdf7ee809a66e7bbaf1eeecd45bbade21c4bdd1cc5373af37aafca8b4adf78b6293e3eb1e1b0684c92ebd8347475e0d07d57577899d9b5a5d2e8b50efd3af0da37d563c4ce121d03bbc464e691f81c6fc8592196fd1fa47d4622f06e1275f2aac10875684f314439ea5))))))))
(br 96
(br 146
(br 158
(br 210
(pk 6 14 0xc5354f26a9e944bb24d50cefae514f4f826066ba7931ebe44a1e40cec2bdea115e43c7)
(br 222
(pk 6 29 0x853ca6aff6cee73bb7c2a711380c45f20aebb315aacd6715e173b85442b41b8024329c6e3bd68750296862257990a756f20a88d43c710e362590944156737099c53c49373d)
(br 228
(pk 8 34 0x13c29bb9acf195a108978d2e3f7386c013c9c6cc4b2c1512908b575210b9382a9f27a6b443e16cf4b0bf15321f27e19443c510057eee14d0f1605446efd19284ec509eed283d19d215d1180342558e2b5f2441548499844d56ef004248727e6e11a044e537caea6e40625210b8e50f1c815d2fd5643a3b5c4446271b80ba2fbd4c1ee74cc2a1265d9054e27725078463a2cc4ab4f871159b8b7bc151303)
(pk 9 29 0x1be153b15ec42acc9f45c38ca066b55ae87dc695162507b5d442b2c7697223d6bfef3649956ef3b1189c2adfe713d0ea646e4a7a331734aed2e950787d164fef21cb23bbf9d1b87d2bc6b4aa60a9ad74468e109384aa6e33af3103540c1ee713804299acc6567a4f3874a0ac7a968714c9b6985307a540a7c28f8dc95e4ab29856422189c2e46a88aa38013d46ed93121c9f9b84ea213f7cb455de0ff5be4a14a3d08481a1c6e55a7cef40c983ecdca674f173393e67df23d90846a62d3ba3a068727f9eb083eb5f8ee39dd8575ce1789ad15e872d42d439dc4c449f5346e7ad1b938951c9f0a80413a2cd686962227eb470b8b454f5bb9033b168a88cad98942a6421d7e7a406f239d29f4db5d1fe8dc7a274093e0ff90ece328d9ae8ed8a06a959d3662f93583c2e1b21c492cb5de8dd2109ab329a352caf7cb9c5bde0f4a7ac4e9729b9f3c802d8a73990bd2d1b88ef8e750e81c7129e8464f89ccfa0544b78c65120785503774dcd3))))
(br 174
(pk 9 30 0xe21bdd935535a439e506966fa8f3fb538fc964e0f44fec2adf0796b909dbe535f17d171b85c2ddf4b21fbd2e17ea7b246e4b55ba3dae82bae742abd119e5eb728b6f9ecfc6f97078cd479c43f7b103fc37d39b9c03ec8596aa72fad0a810fb7275e4f9bebf7942e8dc7a97da322d20a1ce53a7585e69b3117d0bc2a62b4bfb990514a76f043cfa98bf90af5b5eb0f45abf13cb800b5e5f9ed4c4ce4d65c1545485994ec297ef0025fbbc9d2317de1dde0ae5904232d54c536f1bcc57e330ac53e7daf1b9e4454153994f7e546a4393eef0854788defa2745bdbbdb49d5cca7972d487405eb22baf17d5327c4ee7cf2d75141ba06e8235feb5cc3de2ed052e4f88d7eef2757a3d4b3ccbcbe9b4c00faccdff40cf5b78a72f6ba8a42f6413120c6e4ebabd1e8427973fbe1054c2f143a428a3942df2a1fd8a77320cbd0106773768d7d67b8dc4d50f161cafe9c5f999af963b51e6ff7aed5cf12fd9c85cbe7119e3)
(br 185
(pk 9 37 0x351bc8c9f7b6d135d4bc45ce6b1fa387bb390e08d4c4e81fc897fc8fc46da549ace27387c4e3f6ca9d0eda3df69568c1f5426b438f4ca3f113798d6d446f6c4ee245f827a18de088ff21086d2f1fb1e98a51ed9d373890f561431f47be35ded42f9533887126daa73ba0673fcb5cd7230bbdc1f7600489946b14dce8d6d8e31a5797dec011f55e2d9c8ce69a8588fc493daf21025bd3e6e1c4499485b65033b416ce9747978f6a7be14d0fde29d587a46ea69f9214febcc4ee978876f2d52a80da3408ee12ba61260f6d13d09529f12f095368cec2ff116ceef13ed4d87df55ad68d42814adeb056793e9b35b1e1b22b0798d329bd019ec9fe24a1713ba791725eeba8ce09daa6e2d4f888af234845fd588e245c80d376ce23389673df5e887130ec3ad1fb5db52153875cf6113f8ac7de3497ee476f27b094d2bc51f91dacd19c4f2c773b0b643e77358e3030795f5238a2b36ffd24638b35fd8935c5d560b9115)
(br 190
(pk 8 22 0x4727d5e4bc73a01cda893632960077c13f627f91e8af53077f247cdfb298ca598a7890f9e77dfb9e527c899b7b18c8f1957f9ef5cfa2fca6df3326e247d11e858ef37f3a861b2988e8ce26f98a5a19c648285844aa172af5d76197e6296df26aa62fcfcab5f2184a99d2f0031c698251c9c5fc1049675393fec5d0919d390b516bbcbce84e9f00245055686539e5d3306e12471a744422a66cf946e1eb53abf36f934c8a4da48fa27dc4e75f21bd1867563eeb895abdbe9ed711e92332226f903babd3e92a7ec7a2987f85ce2858a7ef5e22786c655ed18f4ca088ac724fc84e652606ead1c64cc4ea749625d53a4f788f26e9ee2171c5f25788bd8924c6e4f114d5e23dbc8fee0a9bc8f3d5feb3a17192fdef5f87)
(br 214
(pk 6 21 0x7867eb2fdad1db5319250e3c8784d0b10e056edc44b0b41f6d1b5c6b133bf716a9f0ba42ab)
(br 180
(pk 9 29 0x533877a316cb85580dae8b298c815a554ef58373129dd9eb00b79172c8bda5483728f31f6170a67d310bb878e7b57886b372d4c68370053c55fea72bc88d73ac15bbf65fe2ce26c42cb44dae675a03f5cf359ee447d2bc2e00a5fe38878935e42ab27c9e6fd19c467ff5cd3cce543e32b4d1ed0793d8a2c48e37501a9ca93f4849f0c97df35f9ce74f97463a38e005ae35a39da78927d4edf4854c19805de3247df5ac22696dad7826b91558e22ebf1a637d68df336282daf6a746ad8726d4400827fcabb35e391cecaf458fadae8ce75bd2e2470f3d1dbfca9267ad0483bebf5180c5fc6735f6726f216161afa16b92ff23c2989feb54e83511d05f93625be82c2dc556378ef5ca626ef6d388b9ee22f9d172234c61273f6096f4177ebf2d51fe0dd4e8b1c48f6f8885c82178e6bd5a42858d71217516faeb09c483a30f14db0e9fcd8971163a9c1e3f77a59ff27fb6b9f461d4314c9c1b9a313fd685d374588f1d60148445ed755621)
(pk 9 33 0x1420fd054dce82011f45386635bee26ccac53e9985a16005ac1247a88c71d74415f9ac85b0b11edf5bec6579589434e5d10a043a18f5f50a56861fcb10b06e451371fda082765b42647a9139d363f06e375170e0986a9aa09db12869dde9b8a667750e2fc883a6d68a7ed5297e1c4e263d51387633c615f942471311e1ba932a0885b6ad5de876d585837021d10e21d6742b11ebd35875bec2d050dc45a43dd11099bcc52e0089e7843a5fe0de6fb0e388fa314f155b24f9ab1e23c3a1b438d335a0623b38daa6ee99e84ca2a87d85a04be327706e6b6c96ae1c8ac447d18c738a07a30b6889ca92df82b51f68e1096aa69f5581745bddae22714f1a69cd7321a7cddec8582fc6e722b34bc173d2051c877b0ea9a884c973c89d739e5310f1602ee23b43ad50193f5dbc3b663f6d0fa889dce536bfb10b27836c6a573458fcdea2698536f45a0662e76ce5fe1de8cda84d8d1150b4393cd31f9eb22f87da7acecc66fdf8532d4c4af21d03a33d64d99f31ae754d39ae446f2d4a71c48710047b37ab346d740decfa4fc92374bb9d2f2d53a8988e225be46e15b6735bbc9f0f)))))))
(br 118
(br 158
(pk 7 21 0x1c476ed2a9a1cee228b28f4796258194240c3464eed92617087819c41a4ae3027f5eaf5a7617f91c506b64b4385c8f68db509919eb9b82276a1faf54a54143e6297250bad8a82bae0f0671c8ad94b9a39b2d84b43e818c88a789ad8d305f7)
(br 174
(pk 7 28 0x13c9e7a276b8fdce6b5b27cd0b96bd87d24972f11a27275f4d41b88f15fcfec1fe7d6c51cd0bca1f435b3b5ccf96f1e3297268b9ef088d76493133ed763cb5559afb141bcf2858f0b942e4d61f43ed09f4e7135a2cc5ecf54c5f317b2329dbc0de3)
(br 186
(pk 9 27 0x4a88d8519d16d93b772f5a36b9e5e56c9afc3ed2dcf3466df5c0c6b9722dec46220d55be754dbb39ecf7a36bbca4061a771cd1a3a788dd72add65b538b553e8ef4d1ca82a98d0ce73f5e47bd46754cf11a363467da9ed351d4ce762a2ad6e78fa40f54d672229ae25493c342a9af28896e39bc5b3a5d453529b088ce58f0db108d794cd8915aa79738fcd6e7d56870efa327b8b79b45c9b8b9a6d4a3ff46d873addf952b9fb8df8a3e370a3edece40cb165ea7ca276d4f06855ff6ce40e2c44c57377e2cf0183e62ecf69ef72846ddf87dc47168c2ceb57b9ed06810fa06d6762f16ce8b6a86cde62efd687140737f58d87a9396ce533ca8bd6f71c5b659cf4bdab1c415359c5c54f37b67333ad732d5df8f6d9883eb5e8c44d70d0085cdc4213d299d9a3f29ae449ec4970d8ce2d9478b55b3d9ae7138352e28fd73d644b7e43d69d033a5542e1c47a2ca671a6ee8163c7ac8bbf2d47a665311eb9bca5aab6f0680da91b316d1727916275a80db681bd9bcd68a793b29855e716d4a62bd611b3dce656633bd18c7c46b936ae20bb9eacab1b4393)
(br 190
(pk 4 12 0x1d88fca071d9b314d4f539dc47aa42a71)
(br 194
(pk 7 20 0x17e2cbeb67622d0b96727754837ecb626c647c45349a1fee4d0bfc2986db0da2c87173dded03050d84e78884dbc87f581e3dd9ca96ce6b388d38262e478b61a179ad1b88f4ac7e5f50a9d5e10bf7e3)
(br 98
(pk 6 21 0x463d0fb3b3375242d2f0563d06ed3171b1e810f3ed3503378347a62814bf461711e9e5333e1b4b)
(pk 9 33 0x5328455ed11a4db155281d563d8b6426a16d52e2c3eb7a5e407ec4534b6e751e7942a3c3ea7bfed8a3f4585d565a51e6b114bd359443aa51c4ceab4bc45353dec6c40e3fc80df6a0752629506d7c5f5aa3707abf3c5a89e58b752a631d9c5fefcda57d59523ed9d1f985dbd87d8e1743b5d2f0d0af4585ea29613cf1e93299bc451c8fed358f7ca5e478c6f18c83c4f6d19378a1abe5b3b8c370309b288d8e0d3512350fec269f6cf6d70f10f73087f67e1728994b5131950e5f6c86c64edac8ce99573558fccc7ad9c151d01b791c8fb8f7ee06c74f9b827b14710e4d1697bded32b5c1e0bd171eabbf2f9c86c65efa33b869953a329969a780122650f8a1b663f6d9c298eb3b467d7afdaa2ff5cd5108fc34f7af1b48dfafa92f54ce1f94e038e3ebf46de7c9a31f2647171506d8ef6c253bd4f171455110fb6a07dbd6d3189d358e5fa5db3aa4ed84a6f78a79ace578a9686bb468374d6c5511abe653e4885fdcf75a579ace2bf5e1ef682f1cb545b67334b3b61298aa7a37a1068d6de23c7d78f95e22a946eab11e4c15454f64db53cbea195718f5039b)))))))
(br 180
(br 186
(pk 2 1 0x4717)
(br 170
(pk 7 28 0x35d7e26bbd3ca6235610b5557a313fd3c4a673ca1ab55b3a6e1f8e23a375c4e6bcbad899af7553a4f92ce17af1714cf900cf963405ab34cc2f3636abf485022f147f99b17133a5e108b3b56854e017bb356b4683539e57adf47458175593a6366adb7d85ed7a790f4f3784de50bd051c1eef73a4297af4f23eda33962d4dc88d32b0f88a6e8e836d51669ba6f7b4f6d0a01)
(br 165
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(pk 9 35 0xec02ba1d7d9cbe790baf52d0d51a53395e4f92fa5deb59b50995354ee7794f26116f78516a9a5e63391698cf12b69329e795f5d4b6d4a2347cc2c8a38d385a844d2d1db41a86a50ece229a07fe40317895e774670b94cecd8b3a9f62a6e36283c01135a229aaf17c9c52fa56f2994a69a721f4f114777b6a5b7d7e35e4aef6d4052ccc443e57be53755e162f14675e98b37a31189aef390f0529b7c736cc41f08a99478c41ecd35511ae1e29b7c1a9acad0332899d895881e2657b368c5f9118c7c68c7c0dd71333d55a1bf299d36f2299688d6c3ebec52594c9d13a6a69b435155033b0a65bf5e0dc8a275b404cd7a630c2e55dd0fc72542e653bda6cc50173e0a2f14065aa387c3fc5f8d7f79893e8e26bb43a426d743577a5cdc88074e77e6db4fa0f82e1f02066a3f497edad54ad3561623ab27d3c542533b36a7167409a45da3a9065860f299c15898533ec38b0e4e83c2f675ae362c32585d19d81e3e4f9ad5901d080b56c2d3e07a193e965782912ea5d297a9cc6935cdb881465bc255a25f36bd4bd033d1d0d2c4606fc03a4463e4bf28f6ca5c4e83d2b61f4fa9d3d85a5ecda04d331a5338579f357a52f1198d66dc453221a73144fcddae2cedad51d)))))
(br 106
(br 174
(pk 8 28 0xd376b7c6a10d3974d5fa889cd5b61725e1df4ce2a8689c3c76d64d41e67e564181b9f1aa95bb41830761a71e3d262641434fd6a7390376a8b5490e9e1920cf0bca62716bb505e5e73f6c26bc3aae482b412fea4195bd2d60b8012763de318bfbe7799bd65f82e1f34d70a77ec8d664a91f20e06622fd2f849777c12dc588d7616bde873677239f922d5892f7943740cf296abe322fa2b18afc10d5cfda65fe06adf782b6a4387dbc101f7e0d4e6456a91bfb6f58ebce69c2f1e7d562a5177cf5bb2ae352df7851e0127daf29c5c680a8fb)
(br 198
(br 158
(pk 8 20 0x3fe4d748184e8cf1c54db5135e74f830f9a32232ec903271943ed9474f8ca146538ef93d1ed8d9f70f13c761d2b6f9d78bfb618dd660f17d1785ebf1955d105651f5b09ca0f2edb47056feb84ad0f561b8abd768d0414b6871f20ccdc6264acebcce03056fad4474397599a61b0c1a438645d162fc0c954f887af0255ad45f8e18af80af5ccb0b8320fe445afb890d6cb521c174621ccd5e35ee8f8c5ac0b932245fb83240d8eba2cb5116fa0b461e8d)
(pk 9 34 0x623af086ec77ad853c4d6f76160ad2adab640863a55c56c89ed39c4d82b228260d45434b82b6d5cdcebf5f662eb30a37886e5b38d5b41f28289cc2f9c2744ecca623e5d042c5b2c2de17896fd2b336d1094eac0d51c7a1c4cee30ebc26f7f5f744a9322dbcd62168f0373afd8f0c856378c82b4c57ae1ad7e8b0f16ced043db4af4333ebac79ee6df7f5ed91317e44f63613c2c1a33f22ac6dbae7668733e4fa24fa058f6161f4bcde03f750ec7b628fa67e3b8c95795036d7b06fae1b921f5b5d9c869ec2da84f1fa30b632b16b9e5a374f77626d9dbede6b04db3dae325c06ddb6f705235be3e6d8b09cbc1e21d2f8e234c86983474366dd1888b832210067b817439d8caf94d8f0d89d2f40cf71bc6cbe1740d8f4bc6f9e0f8689ca64dbe6bf19b0e159c633049e3a0a0f61622378c971))
(pk 9 37 0x76dabe89d353a6cebd068d0ba8d17866def2fdb532b140d8f1f4e2f906f177884cc5d4e8ec7817ba5ac318c848e0112fff90423afe1d2a826246844036364ec55390f1e497142c0bb4bf1f434ef0ac0d9e877182db7bfe722792762dfad8fa213b5373a7998cf6a1c7789ab7dd4f336d2350f0600626718afce1c9285acea6803f28108adc4ce0649378fec383bf7aea7b68fa46a1d8f40cd2a2df195b11e22da72ba80a201fc899c00cef5f9d782b71a07670c691a75eab3319ed4f1f50e21fe443afd8f194d40937b031bdf8c69308dd87361ece89ff742662cc77e1e48b6de710d8cf6a39dd3dec8f05675e0857e8734d7f80d637e493b3b6a267a107240f8c4f4b0b3b359bd255e622ce00be5b5ef46cd90106c9bbea5ee5b9784c6f16b63dcce5f58ad2b14f65cf829d9d6e355bd622df47d715e83394f31af6cda84e2d754bdc74710f17e9f)))
(br 170
(pk 6 29 0xf5bdcb0fb5ce25ab7c65b28b4f0db8cca3e8643c45b436b343a7889349d566ce32314dbd421768d2e27)
(br 210
(pk 8 29 0x3545fa528f4d5982b4aa78ca238226acd7eef13fc6df198a60b357114de44f66a3c21d4c983c4066a9443929f8147e72df17fce61533beb8006bf47054c50d8bf578846162e717f1ce71f3883c534a51f4451e0f98b8d352575e533ad7493cd5d262710f9dc360f2bc4db4b511b61c00d1b8b3bbc14f421d3dae9a0f77e90e88ceebb370340d9b83ce4ee237c87535de51e0a2ea7ab13f252e27)
(br 82
(pk 6 32 0x1eb66873944d8348a6f3ba7a683dc68dc3a8e1c4876d00755aeefd1bb0b767221cf4d214ab63477be13feebdbbc510b9dead75df248e4697a5d6d9b27c4e5da1)
(br 178
(pk 6 21 0x6906eaeab19e8e18a1df3754f56b60f4bc8fecdac94b89ce59b5092cd2c4961a0f107497d8f53f79ceefda3d14e881fe4eb632a9dca5ef694356eafd8d3e48c2ed7)
(br 190
(pk 4 7 0x1ce6547652f86dae4c2676c42e71)
(br 220
(pk 7 23 0x8b2fd99c9da352ed131eaf05e18bf4f8154783fdde229e84e5a372e899c8fcafb98262ea629cb9b49c739cfaa86960bafc29fb0a46e17e7426e6ac4e2fcf45370e71229db9c7ada9c9479b69c7d5181fc8a74277db4f)
(br 206
(pk 6 19 0x4b9e457b4363cee2fd4f6a6f38a386d1b8214b8a645413c8fdce6f4a1d7937b38964dd73e332d49c796eb1e3f2fd0d4792e7a17)
(br 70
(pk 7 25 0xdb7528f5ab7443cd5059b3b81a387d3aa694ac2a66a9f482729ea2764aba641b472be3730dcc265f95538e71937a388ea8b9cfbe97894f41eda2bfbc53e3ab0cae9dd353c29a2be37b07a5e3d46e226f0d96adab881d8688f0349bbc2f14c53d4f359cec41fa54f565a82f16dd537a7bd85ebebbf46ac253ba6adcca29f2ae37865d9712db)
(br 186
(pk 7 17 0x29f6be428cc96e8ccde45432712fb3b0f34fde13cb88b6c458c59ed5b7b77a3a189f9cab3d39e88eeba66e7cd6f68e6f3885c6f11f0d454c299b575e9436714050c4e3d5128f4f84f10c33b6d404e2af16d4b54c51eea85a8b9cfb5def600a793)
(br 194
(pk 6 22 0x2e990baa1a06cd20ef88f35499ac1fa2220f4a85cba4d62d28f74a9eac0d22d2888b383fe421a6acb528f0785c9515ad8f44c4f1b91bb7b6a6afb)
(pk 9 31 0x13e57b8ca25e223e0415e160a8a1c0aa3cec669ab8c65be815127eeb628f74d5869438faa7ab34db0e21fbf2acb3b5c2e1ce8e16a21bab9ea8a7b17641a8d50f44fa6c442f21a9886a7de5d7736a8d333e7628347904f2174629dcc536326aa7b123c0bbe21cf748534d51c7a23c64360fd2da919cfa2ce8a365aadae900b3614c34c9aea1c5c8171eb8cc8a8b3af5cca63d379c9dc37859759e9ead2e6fc1fe004720054c7e06fcdd36ed5a31e9b5448a51ed8a9e39ee977685279ed58a7dbde13b6e3c16bcf56663d07f89cde45298b86fc0aa6c7a0bd47a2ce43d0dd35d20d2a756870f8fdaeda276fad83db51ec6e052994df18538ce175d234c8cc1437ea6c785c7b2e9423714d5f04e32bc3eaff7cbbc1e8cf0c4b748df61c4baf026943958a3d616a70da666bd1b88ae6267162801947a5edf29baf71a9eac7d008945c59c1fe8ac0fc28efce75e1b0e78bd51ea3a6b7c0b3c4a45cf3b96ef6f5e02bafba0b91d26aab14278914df8cb461b33ed8a77d217131f54c816af180567a5aea3c250a532ce114034f568dc8ac1ff21)))))))))))))))
(br 90
(br 192
(br 118
(pk 8 30 0x2051dc8169aa2cd6d53eaa400a1c0dcdb0b1e37e75e3966d069a8160ad5113b477b19828fc44771c93eceb071e8576902ee0dc7961492351054ee23da83b83fb71379b668f5ed1ddc8f534de1506f4e3b3931f348732854de714a47130d58e0e0ab59b1bf6d539d7a69910e26f5a2c4443bcaa5343e0a3fd213986a049b873bb650662d5396d446f63ea693e4d6d3146eaff6a88dd828889fd2739f814ce9d1c646c3b02c4ce59b38a1c65a43253c753459161444462c51ad1cf658c4e5028b6c99a59bd341ada9f25fbb8eee2a923b5b1e3b32c23b1b08fd23b266906a5e3)
(br 106
(br 210
(pk 0 0 0x0)
(br 140
(pk 6 19 0x3486a0ec388795668b6177bd9bcec3a19b0e9396163eb6a9ac41a6ccd34534e51e788726001b36d5b390ed94f2f8998b8c4ce59c0166db5252f)
(br 134
(pk 9 33 0x4e85e3abb1c5c4c623d2f7fd5029cdc6d573e435aa49250e75c7cf3bf64833ad89024b162073c1b2f3d9109b18ddd2f112f13a9dc993c9e97afc71ea22626332a613aecfcf5ed09d534dc65b43e22263b0d1dcbc85e125fce45995c63140c2a6541c30f8988e93644c73ecc5e514ddcf67edae745a5ed630b3888776f940a02873c2054e7869d65e2990e8589e43a054ee661da06a7931f8efce4f226bcd88320306816e338f48f6045e2629a802c2c0d439d903978c79b357da9a487c43f56d8e496ab8747239d9f4759963dd4e74b7e2f710fb9b1dae6719e279365e273a71438d7a485e86633142c8edebdb5d40d7109b9e31f0e3adacfeb1dbfe62f6925f4bc5e28b0fa54f2ed73e6b134a192063888ef3f4885a1b681591c2cc057eb1d54c6638fdbfcd2d98647da2173c7ae7b6a0c45ed1cc69b93a42dcf82b0c646bc5ecc53129dc1a17a6ed242d0e78a7de6b14c88676b94ea8f3993ce6e641473977f393c859881b9b056c035cc67092b3302ded8f7479b7aa49c501438513c9abac3e3accc1795732f889ac858ebea4ff63b9bb9ce415205eb4bd85a0d8c83a5d59b8e01a26e358229facd784cdeddf)
(br 186
(pk 3 3 0x39da43901bb)
(br 54
(pk 8 28 0x4f76a6626313ddb336a278f27b78719ec798b91d9f4533b77a02732f738e265169a4f0d0fa5111eb0fa2cde95ed34c42f2f81622631e9d67214d675e31282bbce4be1f02a1c44ecc27bb47942ae30f9d58a2cde0d4a9ad18019eb0ddb502c9ee238991280a94bf3cd65fb8c447438a1d350119979b53cf48f2799b40503eada855b2e30688a689acf77b6bb1e9d4c9c7e50cee8e1b)
(pk 9 38 0xda1331b1e05e2f396fb0afc9d133bca8d5033d653ef3bc2869e3c75b18a6fdf53086e755f0f50b139e3b1f0998cfae30c9dcd0469bf9e5f0f90b4bd347a6333795cfb49e22b7615316d5b4be1a136d8b37c159a81b58c21a0e7d4c2e793fbc15bc4f7626e366c640dc35de8b4d154dbb505408744211a5f904dfa06b3acd8de47f543a504200c10c33b86d1c11711c4f42f099f46108d1c32602c30064f1af313bb0a99d77c2217af9ad10bc49581a9e4a0d5736fe018e2158d67f9206c6bd6ef3d0dafc3d198bcb383d86d90f85427ff79286ffa944c384268c01ad468e198d3705e8d05ed6150bc56a257cf5779032690dc9eb62a79acea2a414a006e22ff3bca6250d458161f4199a1c1514c62319ebf07d9b090e8b7c4ad7806414f0ae30dbe4c9a339207d63e9))))))
(pk 9 34 0x1251b98b46a6059daf23856a629c37573bbf0722b9f1f88a0a0d331fc13aa1c1bae8ee03cf7385e2223471f47e53962ae94833bacf3d1c7d111f8dfae93fc5377a0282231122b9c6ca71bf7187c862a0e38b1436399e47d5034590e0da738a3388f1c78ceb534089fe3f615fa6e3ac46ebc4d4cd4e79ac725ff6630f89b6ae8fc5e4b06e73ce3213b4eb478ca2cde3f41738503d782a9cf133a028315613ace218fa83bbc1a21c9fe05fd4b15c694f58a9ac15818a5b23f0fb8dce62c79eb77a732bbd1622320c58e0d13fceb24eb613886c7438c1a9e43b9f6bd2a15071bf0019e72320706a57791f9c29718a7d59837413ace53af4dd84372f08f7c1bd54d6905f769e6b71a5098888a3fef346d64a8ce40e793ea49eef714bea929814fc36221a3be0837645363a4053d82bb9f3a7a915371fa6919f32427da33291be42342c0cde0d6ac70a646921d7c9c475e4daa4a17834a3d372297e877314843efc28edf2536fb134f035c687044723bb87d179296fdc842bf216a622df57314de44320e3dbf2dfc13b937f5904eebf1ddc4861a520e40c4becde9f4e7a0bc5235863d5ed35e546b058452a6699b8e38586d25ce43aed1)))
(br 180
(br 146
(br 106
(pk 8 25 0x4466c1d97fb485e979dc1191dd0b28c39e6b31a08f0ac883cde05e32443140103a5ecd873413ba560f14fbc5dc4c5ee1dcecc74a79beef4bcc668d05c573d287d0b9105c7d078c843ee25cd9be23d3dbc228320cf8b4688dba6ba0c1e826b81cc9cb9d314bc67be19359ce16d180eb56ce0567d1ac45be6340c47bda0c9fe66e8a7c7336223a083eb9eff87dce0a941ef280f4ac50313fc4794ced198d47a9)
(br 100
(pk 8 31 0x1ee1bfc1daec69a678e5e912335c0e224eb61f6a5e7582e8d490e919fdd99c9af44d76f35e4211a7db382354a89af396cf1c6ff463351711b4de2f163db31cf1d89cb6465eeef05e2c8f2db5052f3f078622ea7459144ce4e85e72be9c47e4f94f2f4b6baa50107a8839b7f3e07341988bed4f603e6dee468d3415491e19fb07b689d5368d28926b8e23c7d7bb465305cc91e2c9f2508b79c5b296a90e8506609d8bf1966410a9b85f91c326f2f477b8740742c2123a0d108e4cf)
(pk 9 28 0x67370ec73d71abd83ccdc10753f4aa4395e603076e9052eb893ecee8b6c87911d7619e69966b8b93a13a8fae62d28b4977e690f411166314f6f2170c1d7fcdec2df3c93a077bef129eb9e8e071eb0bb58a326f316bc8caac9107d9bdee5f3b85d1c4ce92490713a475cd7831d9219645114f11fa45f85eaaef8e1e7bdc2e2ff4a0ce44aca8e6f1105e4b7e7309f05a51cbee511418e69dbe4e8521bd9ca2c9f4f418892bd611c74840fcf9eef6555dca78e70f3c698bea74a6fa166bbcb33bceb1cabfc2a60e580d4ee67ad265e2fc149d77929bdbef60507310852f3f0cc6bd4c8abfa23976d93146a908fc8bae9cd37369a02c2818c6883d2dde4bf76fb68a6dff69786bbb3defa5e776d490396a4610bdcdf173ad4481e9242a74e9ee1ecc33d2a374df5129a5b6a5097dc105d39a06718be7)))
(br 226
(pk 5 17 0x27a6a5f39458fbb2832fb7cb56ce8b41389d924f58517d4cee8f34c45d4575ec3ad5)
(br 106
(br 140
(pk 6 25 0x134becc551f4b4c0b31a0dc56ced96aa18ce38cc9a830f0d0347c6615de059e07d9b119994f58c8287b09d97fe74a5e2bfc5c021d49)
(br 133
(pk 8 29 0x7c94c34c506223f394a8a62e0e1ca8d4344507ae4d49d81548642ee7f70cb88a60d1f94a080e633cd20d21784228e3e1ebcc535ef0c834c43c29b08886a7a0907dc4ce1f14d89eed2cc1e80994284bfc341e7242cca2fe7989a488537be98e29c06cd8d798a7e8cdf80d110729a0237ed1b553d4553249e531131256159b1d0cdef1d3c629e0d617ad4c0dda87df280874020381af7669f1601d98293e8fb04d856f)
(br 210
(pk 5 21 0x4bdc019ae99699c5c5329d848b9ca53617b319c9bc3ad53102cf)
(br 141
(pk 6 18 0x3bc1d28e1d66dae00b7d248b3d64857e5a8bc47e8269e79bee4776f606a5ea294dfc27b3bc0635b085288284b10c9ebf77b0e989d91)
(br 113
(pk 0 0 0x0)
(br 178
(pk 1 0 0x69)
(br 175
(pk 7 23 0x31042efb16389b14d8c5c4ce2f12083748df8ebf1994d2fd9c23efffd891c9b260c80c7cd5310b89251df6a1de4928c96766b88c4e292833c4f638417cd8673524c73135b6a1f0fcccc6a734842f7394cbfd245de316afb07)
(pk 9 29 0x1a4179dfd6c2921082ec43e08a2ecc77474131e719eb82f840ce8e2ebeb647e9a87117770940d04e5013291d053a2672531f591dee0bb305610f82f167fe54c467058c6613a48e80fdbbc61673c77e2e9a9e235108a57335e823a3dd647c70ef1f49d1ee7cef6fc456b39ae7230f3993523df52f7b22904bc4445e2690b1f5034d45e26272f724731db265359d3c172206ce7eb615335ce9997fba7ae66758ba082ee510bc29eda82261dc43f4bd1ce43f9a83c5b5277d64739f6389060327485a6fa44180cbe7fd891dca5445f59287c83ec97912748582b63df0702f5f1fbdb0a7866efe391f7dce5f458a77d14c34532f835dc293f08f8219c27afbc822fa9cf08a6bbdc40d4a412f88e923fb071eb5cdceef7b6107416aa4301208f9bd7e1ca380e4ff6ce3eb8a4d71459068ecc9ab13b9945c653df23117fa788141a199a9417126fcd8f72397dc532889c8fc5f4ea5ed79a1f5f5de0e110a11f67ae54676fd041d1ed3eb9afd3695f1a34cd5a9f5f0305f6705fca691217c2f1c44ca179902a53d693ee4d8b24ca8660bda98442eef0fec896e60be117d4be38fdd3178b58a1f69208564181bbd2af64ac3be6f6b))))))))
(pk 8 30 0x19ed3881cde738c5dc70df87f1fd6c2339e264aebbd2d0c0b04214dda4610ae701bc66fa5a386f2a4c85051680c4502979159b9e3ae049964842d25abbd452d4c2fb4aa52c1e81668093a8d48abf0cc4a1a0a9c8c73e5fb369a171fa9c1c1eef06e37eba96a258a7e0766d52636d585b2d54f1929d0194ecd9b54ed77a594d450d744782b410849a2e6f2fda7dc66534a28fdf04ce2e1247231fb7c672f24cf410041286232c566d5203d3bbca3d2c6fc8e1eda29c4a3a1a085cdfee108ca897e4a52471d))))
(br 174
(br 72
(br 240
(pk 8 28 0x29a5eef0eaa57322853ef9e726b0ebde631fad06a1c3f9abd1de152fda068784ef54d0f914ebc00dbc4129ad1fa5ef590e4c3d6b4347ecc537910e9e0da713d4c531efac5e10b9e8b37a685f2cea73c6ba130516cf13fc1e72ba79754b0bca9e3d227353758eb395e85ec20a82daaaae9d79a57e007ce1a435169e6f6161d54bd6b4eb3cbd42f4b5da26d1f94e3d07516936f387e6fc141ee33789)
(pk 9 26 0x18b9cef6b9c5a669d62c5b3c4e84b793ddef6d5118487dc50798bb39c73a5de0ad94b1930b9a7597b68e41c1db8f51d8be78f7ce3e8d09af546a1c17fd41e1f4688c4798cbe176d191629bce23af0709367efe9c11ec54516a72f9bc5b3fca4d35f187b5ff577a69d748bc573051673e5ed35bd7b689fe9e2c7b54df9cf021bfc2ca3c7975e6ce6ce1ad220c3516ff8b80e9ed230e824f0d710420da901e9b449ae96de725ea9ef184a705cef610aa4289a347abc516d2d9dad685ca68d06e75a785e98ac782aaa51e4f9c9d7882b4a3df2268177e6fda51ba1c37e4610ea72c9e26cfa4e2324f81c4ff0f9158ec2e314460f1273843afcde51fd42464474e31e3ce912190f6d0393c5c443b4f3947a421ee16758b15846fdded700603569b5d2a91d8911f1b788750bae43dd))
(br 60
(br 136
(pk 5 13 0x4d63d216d5eb11aa516797b04e934b9055d)
(br 228
(pk 8 28 0x1782f73359e456e752fea0711e631900e8182cf710a57d744c3e77ed0a73c3eef3906ec2badbec827e0f1d5c4141e43a5aaa791fb68c85d75994fce0e2ef31b478e3eb1f8382a083d766925b584edc50bfc873bc4cbf3d2cde1f078c9de03c9295df284feadaf2842075bbe0456f27b8f573a545e1f2d42e9af28c4ca5a2c7eba00744a721c482f0787cbe32006d9c7d48502a93ab8b628be0e98a00e9)
(pk 9 35 0x2999a69d60f37a897e7797a52b990e668bead20ec3d5293344cc4773ce723d1607f947ae6a2f69ce8739c2859d162fcf6d3114c9feb6d9a21c99df79169e32deb43d67aca54cccc675b0a8f50383d35a400e6288727f9443a5e628b38b46f297d2569e4f2af5988c397ad38cf9f9e1d73cb14ea712fb09910e6fc624d4cf2ed1b3cf1bf960f1f8ef75038422c5319e4cd74eb4f3c286f0bfa87c4ff61692e7d2c2127584f23f5d1907d10d7f512f4d53d045eb516a77799b5f0f83c29960abadbec195a0f16cf9a389d89aa9f7e9348cb1e72bd2b1458a96dac2d35315555d367438a79c77e96d4b3485389d64f295d0dfbbcde8d48a0ad277c5f52ee162c5115b360f210e23245690a35a34d46fc9ee52c46812f85c9fa5b5ce40cd1f8efea17c2c3e22b6b48789acf690fbd8393d84ded26b0a6d29ba9ca89bd3e4ae8c50a401b7886918f34e798f310b9cd490769b7df7b9c9a0eb5742fdf27985de2fbd6a630e66e782e8701ffe4bd8c9f526d552ffb6efbd93c7eec0ada1e263b4fa2b4674eba1a21c73999ded19173d9f8ec1d2c1e54afdeb0369c3227fb88289)))
(pk 9 30 0x13c7a3e801a3729e3cde2aa4a6a9798fca1232070b87c43c58ee6b4b681f6d5a5f50e1a6d45b4b58f2d21e3689ad75078752ca7842d76eada23393cbeb3f03ac7a050fde3cbbc2e3f0bc0729510ea5ef9de969a8c85db40e9a3f3d65212f288c28871975e70909e83b0bcae71bf1fbd675e490a038f9ca8a593e14a1c01e33fa83c3334298dc0f77a594f4c11210702ed02cf26879dfd4438167904cbdece2987dd47e2307b885a1737a787d05d4b5df9793c71eb44009c7480f767adc44813b40e9e00c4d45aef48caa45a1e0a23391c6596ff6846edf6168bdeca4234534926e3f629cb056d05e2fa841db3467ca14bca873a85ede331db0b5a82729d54d1626961229b10573f3da5ad7d275e514d6b0ae645494b3a96efb68a5162d9787cc4ecde3105298aa817fc8a97b9f2fa4cf20b6f39a43c9a7e693a94a1c755befbf61ece8a25214f3bbcea0a1d6aa05a3079c535bed31fe0dbaa7)))
(br 178
(pk 1 0 0x87)
(br 60
(pk 9 29 0x1b5d8a68cfa710b9bc0f4f9ce69a789a37778b78c143af9dde9e8dca6528637d5505744706fc253506a9a1b10036159d14d6898baeb68a78dc282e27ce909ce535e9e5210da0bacbc7e870fcb57a1741f716a3b683cf297baaea6e3f27da3718847bc70e1c9a1d34eb173886bfddd8244c527c8794c2f06fac2789f5f1843ad822d07b8da3108b51e1887ba5da70d3ea0c5aab308f18cf09a1c43c74bc6333fd1fc399b6289b4d0d27c0443f57b8872ce001a1dc4055a26b9a8f1d598bfc0d18cd170ea43b34d778fca701fb359c0694902c69c77e318eaa042a6e74847e97b8ca3dc9ce33e5bf23d688adc54e31cbfdeef5bd8262f34a72c5369f9cb8c493c0d05f3c11feb536d4edb44c15eeb459c475ae4d67001d39d6aa4f0be6285226ee4f12e339cb146506bbc1729754bdee06930367a37035dcd67759a62d39d35029e1343827eb6247a37167359cbacf551c5cb8c292c51c89b3a08f177ba5e9e533977a19479e505315ed1b9ace2c5757188aaa67841c299af63433f29b3b6bb9be9d19d37718a7f58938f9c0bde0dc36c268ea48c21d752f63ccd0d7a790788a6a3836522ef703d3e23278c503f46eaaad1)
(br 98
(pk 0 0 0x0)
(br 228
(pk 9 31 0xd5104e29cd349a265f1fa094dbf08b9057ac7d6d58465d707098bfcc6ba8de3cacd883c5c51e8131a9b82e47be77c1687898a5bc498adb3958a006aa93ed19c4a68dc0fee0fa9a10ebba9182e8ddee37eb88e3380060e3af6d2549a1c1e4f85c43a8f4dc4807822420ea6dfef1ee21c5d6a374f3bbbd05b393e7105fab7ee8472160e1737a6e37eb5315d519deeb504d96fe42f5a032d56b319f3e22791f8210ac2aa8b383a3710e240727c8c122ff3690e23ea40907f70fcda9c5eecd0e33853073ca4083936c9dd01057b9945c13feb13c636c6e4f82a185c3c5a43b78658e098b83daa0854deb404e2e771a03f746727c468df5c407edce6f4ddb41fbe2d188bdd06f16f21c01173171b9c18b78a7b7c7d7ceb9181c21ea3137a5e0092140d01a6ef7134354ad3b5d11f7ec3824078c3898ff47413bae94d0ca926e10fb0e771083dbe9a710928f2d45db3b46b48e3894f50491d1)
(pk 8 29 0x4f2064061b1cec0d631193cb7bc7acf539b59cc7ed4290a5478fa2ff21e101775c71221cfd9279dbb80d6b394c980d831311c367b0c59031373b907178aea33916cd37437782974cd89c8109cf47cf5a98a335d2916b0baf24277b69ebc8213319a5e4df385a627707531745c6653442d45abaf0b83801a3388f25e77b1448249e62cca672ef26510977b1e8102eb754df81491ec7a9de9e631ba1c868e9e9bbca8cea2442301c489a7c8e3df700222ba1e33e813aceec7b6a3e8346f834c38482bd60f1727c5ac6731a2f151419a3556a6e7746eea4fbbc14e4453d35be3f29bdc4612de750bb61c5343a4355))))))))
(br 174
(br 78
(pk 9 33 0x59d1b58c3af01e4cf0bb08f43443c7f9480ecf8af6501dd621dc82b10e698b517872a617b6a08373ad6d843e4560f71b7fbc4feb92e09dbfa16a24c80ee2199bf37d47b5c4e4568ce75e3dda815bbf538f585b8c2e90d493c8c1fb3284cc289fe9e2d8747f85d6ee83ffd242e3a49e6b2769c8d2d5be30eefccd737ea5cd62f718f74e1585b0e5d3f1952e093ca417878efd3d0b25cf498efd4ece93f68296617395d7e828f62c0a7d9cb6749fdf80217829e5e507a3fdbee7c7ae21ee78bc65847e621fc5b789e2fd20a6533dec87696f8a705c6eb14c2f3d8571b6eb80709a3d4fda06be8df8c9d65f3deb9b76617358a7730f93c2a5c5ec23f71b482f0f6d3d8f47e0a26de02fba46a996aa91f82a1d161589c82d2059dcfb5fd6279e8ff45b08c9cfdf42e6c3b5821e33c2f4945a84bf0ba9ecefe8bbdfb793d5ea62fb3c8bd76dcd6171971a5b4856762602b5363dfac25094aa5a4ec4d0e29fb02ed1ff7f5)
(br 134
(pk 8 31 0xa676da0574a5cc4f297b5c4eda53ef4670b85aaf8f4ef0bb8bd60abd9d995cce5f8f6848362e309e940e683182b42d8226bd612740d363f6d532a697d99eb453cb5c53975f48b9794f35153b0215377edbae66373e5a9152e2f1d782869af891d4790ac25f3be2b4bc85afae7c83afde14e2a9a8cd0b73e5f9dad3af276d857afcf6789eaf1a667d356d6ded34012294787c253999899acebeb4ad0ea7893a2a267611a5697885e22127c83213ca33b8c267d74c57580b21098a733a1e2b2d99b11165c73e2697ed41aafa1efbf0a4569e28ff4be09b51f05fe34c5c1f760e8de2468ab6e2670577ec7869f33a9e80617cbf0fb329984cd3ed9dbd66d42ed2c44eb69ad436734d6acab4234d375e36abf330527ca62fcd33d0656a3d5095ec78745bb5e30d)
(br 118
(pk 6 19 0x99152f7e89cb52fdae3f3adce1eb49be8a78c8fcecca1a7587c0d97afab4269f424f37e2d153685169b4343c6d5390f8f118df854e275ea1f606a7a99a4b5e3)
(br 106
(br 180
(pk 7 28 0xba0899da5e1f329ac1c65e1ef5adcd29801539da6af9c96d2fef0358cef6f099842afb3ca1a9611d826f2bcbe417677a74e253653999e957fc412757d9ee4832f1f95297d10f8c6c50141899ac2ee707f53aa9ce57d138fd85de1773b641ad53587d6c141e9b1641055387cbe724e8fd45ce330f1bdadde274d06adfb)
(pk 9 25 0x4bc216142c4c9ea1234de72bad8f5b39f683aa13109a989c150e7b10326da11e46cf5b0ba0d04c43e0ff2afce79a106287bf9ec7edda85ced4434035d9c9e99f37ba991bc1aca09afabf07e93a833aa9a874a6978b14010d50a058f0b9d6e7e30ecdf87abf41050f83c1aa763dc6b69a1773b88bf36b6d2fef0266435de77cf09ed4456cc6fd8f33e9e2a77e8af4fda1977a7989b5266d327ed469cfb9ccfa9b505de58a4f5bf7ad84cfa789c598acd67133a9c2f1d2fd19348ba1622b414bc2ee289a788f4715f3315fd5edb77af3ca2bfd8af3251d26f21d3c0f6d5a457f53599f4085c628deef2c50faa16cec7a7a042e1a22bfbc53c468f7180df667c6fd354e5f96def9c610d053129b8dd4d7997ad44e7724bcccbe2c5439c60d6519834cfbd680a05bc10b1089f96784393d233e615b056d4cf9de3c8ad4e8116740cbf278ca6899acec16d1ed283de69ad40e7be7b1e63d43b2818d33596ae7ea512620ed4f620e2de234f61cb5485bc7167a84f46334a10d067f1e9e276b7b3a4201311e89cf2788481b893d6a2fc35347d0ea85946debfa1f30a8a6a6b3938994de75622ee3a9))
(pk 8 35 0xe90433e61d55a76be78a7f62f4e93ded893cdf9ee0d163ca9dff4a914d66253fb728e542ca75f05e6b75e6def4a7320bdee89df844bf7ce7b2653b7afa4f80c6bdecbf5f57a8331085056fc4ce8b6dfbf3d6f7aea67383f4f50ef9ffae706b5d852cca1f25e9136d4d1460b5dde6f4d4f4058cb8f7de0f4042f06a9c870ff3e739f81536e539eda6fea75e9a7106b3014c027280994c679395076eb9cf46a977393e2fa8372d4ebc00c4ce3f4d068518455de2c50342ae6533327071e7d2f7c641336b93e3137f6c25bdb3e57a850223d5246afc469a21e78283c4e713d)))))
(pk 0 0 0x0)))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1.result
