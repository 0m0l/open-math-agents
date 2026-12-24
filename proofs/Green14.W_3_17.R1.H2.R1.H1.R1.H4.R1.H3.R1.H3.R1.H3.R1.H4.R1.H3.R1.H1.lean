import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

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

private def cellTable : Nat := 0x10007680066c00348f7bdc7c1ed800554001d6000907a9e93d6f41ec79e000fb0001d80009c003f0f1bc4791e1800121e077e001da779dd800711dc76cf2bb5000af3b2ec40013e001a0759d58002a1d474cebba4799d180028400318e7b9d0007e39ae64000e600070729c9800739c871e0016e719c5800581c470ce5b85000558007ac000820021f0010e37ade4004120003c6e9b9376dc1be6de001fc6d9b537eda400218d9b650003b362d81c06be001810009835ad61ae6ae000c3000738001540009cd3b4d0002b8007cc00068d1b44691a1800749a067cd2b3c6a19d352ce1aa66ce0b34741998002cc001accbb2d000898002299464e0017a6499132ac84002960006e6398d8005e18c62e000e3000a1312c418a61e000bf000f080085c0000e0021860981306c040041cbfafd001028008017c5ecbeaf5000228000c1785dcbcaec611758004cc00094b9ae45d171800501705bcc2adc6196d31eb640015a0007b000462d2b416a59e0016b000b32cab216658e000a5000238000e16057e001c85795d8006d15c56e0011a569592c2ac40031e00191000c92aaaa15654cabaa4589512d6a819853e0014d0007929aa64000be001ff000e8292a44003eca3a8d000dc28aa214a50e0013c50941800659404fca5a7d0007a80024c0010c9da744f1398005cc0012c9ba6c4e13527a9a400136000bb000ef800799304be0005b0000f80006c0044c95a544b1298000a4000260021b000088000092448c92a44499218008ac000588fa3c4811d24e8e12846e001e44691925a8c12e45c98a2c4c915800494002b489a24451118005d400112001d50003221a8610e42e0017c4290921e8411041c99a0d0007c8002d90440e0016d0003680075c003de001e23f8fd1fe7e1003ec809f5000ac1f27c1023de000cf0006a1ea7a0f63ce0013b0002c8008340005c779dc3c0ed8001f0ec3ac789d5000421d2744002c8739cd000c2800628e438c729c500090800698e037e00198378dd80034c001786d9b4370d91c26c0f235c829ac538d580047c00358699a50008b1a2684002c46799d0004c8006a8cc32e0008100077192640ca31c6698d000bf800428c430e00189000e080072c00066002062f8bd800808bc2ee001fb00010800060b82de000242d8b5800140b42ce000222c8b1172580ba2bc5f95c300ad182560c22ac62955000518006f4003385394c2a0a580061c0035c51944290a180029c0025e001ba2789d13e4e4002ba0019e268991364c0a025c5492d0003f80019c0038c49924250918002b89023e000b10004e11a4608e22e00183000d98007c4003d04390d000e610a4208820c4490500078800318801fc408fc2287d800304001983d8f5000658006540006e0004d000150ea3a40003a0022d0000a0e238400450378dc1c86d8008506c1ac398d41d8698001486819e001d9000310ca3206618c3b8c50004a0c23007817c3c8bc1f05d12a2e40016a000d0168598003840036e001dd0001f0aa2a400384298a4158518001e05013e0006b0004109a2604e12c2b8941604980036c002ec2388d0005c8004204410e000f7000d18007b4003e81f87d0003007a1e4000e81d874100390821c0420dc2286c1203580023c002e019865000a2800548300bc1885d0006f8005a02c0ac16855000628006c40037c1384d0008c04a1202808e000c9001088008282007e002230000703a0e4004240d8350000b80003400016002200581502e0a01804c0c824078118001a01003e000420380d8001700c02e001a8028098005200801c1080c088050520203400c2d80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8000010400300000000000000000000000000000000, 0x88068100c01080000000000000000000000000000) ∧
    ClosedState 279 (0x10c00300000000000000000000000000000000, 0x8088068000c00000000000000000000000000000000) ∧
    ClosedState 279 (0x10480300000000000000000000000000000000, 0x8088068800c00000000000000000000000000000000) :=
⟨(br 105
(br 143
(br 160
(br 122
(pk 6 24 0x3d71814c88ff88c3627bee588baaa14e5f973255017e6c822e6061fc7e112fc4b244d04479151626034138cd786df62b0fc22bbaa11db8d74dc74e53d69)
(br 118
(pk 7 21 0x1af6ab1274948f3674128a259c78d88b856e65f1aabfee3108e5919288e6f6b72326e3d4be5229b38928d2b164374bdcbf899a5ed363d462525f97a6236fca397fe4e2e727bd7f7dfce6cd7b8fe47eaa282dcf5696b2f29d0c57c9ba2ca4e2494691)
(br 123
(pk 6 15 0x6bfd9ebbf427a97912efef6f705936e62b38d0f8bf491a27d9cf727ec41369fb38805145e6211b37f69234b5c5e18d94d9cd04885927d55a5045eab1337)
(br 94
(pk 5 13 0x1560aab4f8d49215b98976ef5c73d27bb9411cfca7a97)
(br 121
(pk 7 23 0x18567c4cd74a9639b3affed921bed5b25552a95a58047f4564896fc07398bc9b779ae476c46e52434f9598589762d556c5e58a28adc9678ce8d2c8fc75c981ae30172d323611afce62b4bb2749a4eb9cc3ede84ed467035a4e7cecd12cbd30143f97faa35c3ea72caa9bb4a51ced4a387ec293c4da517414954561fb0a8e9c4b3c2aa34885659b3f9)
(pk 9 24 0xb57ea0a90e7eec4ef24bd72d698f5e9e49ebf91b7f2441f279d7ee13cf25ebf82d7eb12ad7eaf1aff6790fdeb17beeac0491083afd5317bee584f77080e93e5dee7d8c754b553065aafb189dd2e73525a8dde5ca2a53483ff7ce35d2d8985d09a39471fcef02fc8b3d328a15fae264ef2624816e5e4b3c02262fb529bd718b48097d9c62690b2c23069a397caf7ae3f4a42daa96860fc6a2b248d84397b7136e6e756633a3a314541615bc601279850763e0b9646c9a44f59c362b554e45ea2ca3bec23e43b691794a6c0482ce658072b8574930b040b4b1aff6718e7c44d1d94741b1034f72683646292b2fb98d3f7ef1cda6fc8f693f45e722bbdd7f6a975eb94badde0a4155ac57e8cb7a271e52b5a2fd96bb382c1f2b20b8c360fe4bdc371c7044dbda673ace1b75ac45652d5554168ac97b8fca6b16f515240b3ad3eb5b7a9eb2492710fa2863559608cd7fb5ad15ee37535f3ed56821b4b723d))))))
(br 165
(br 118
(pk 8 26 0x1791b6c571dace374599b6329678f51167f46a88141ab2e722e09034cf08f3456c8e9e9007bb33467d87954c67509957e1875651ca7f0ff9f41028d4ebc40f35ef273d92091304755bc9d25ea9d9317aace40ab3afe155366a5c4d0fb9db6a25ffc9676f33c79a2cfb3564cf1e1b79a23a639ccf6689a5f494ccefa94c6d1945356cf550a39e49ea63d635c5c8d7103595e010df4d8aa652f309b49bb16d8ca5e4c95e27d582ff32c08dde6f4573bca6ced1ab2db4b1be44c44aa71f71c40d29d54a6df3687457457391a0272389953e1f53cbc0102cbd576d26d9f2379e2cca76707d1abfeb2fe12eff4c96795c1daafb8e211a7cf5087562f5f9108cafb17e875e02f7875e5eadab058d52db63fa345719af84411cabf08bacee210afd1fa163313c57b7)
(br 122
(pk 7 19 0x1bcf299412799bdcbe530b208f974479116978df3d209588f2213eac1671318bcab2bd205df9e4ae0fb913d84b4aad7e725f51fb1bcd2447e19a89cb9d6d16acafd922f2fbdc620b3513)
(br 173
(pk 4 10 0x84b482c36632cf1ba34e29753)
(br 175
(pk 4 7 0x96623126f39198aefb)
(br 123
(pk 8 31 0x8f6a91a1233d3a2f1b9c42a3b02bdecf8044fad855a03b94049aa4f3291f7e7100bee2ccfb65aa9f76447978044f7dd1023d794f506323946a23bd7f671bded5232ac8dfbcdd23f597c845e4c6629715bca33ad4cb57927d92c9ef33d09e3de952f569e9c6b39c4b3d9f008bc97fb33232cab39fadbbdf041ae5739c0bbb6dd2e33bca8f89ceab6a8ec670aa32eed9f788bc628265f7bcb252e0613f7a4b88ce5356ce9d555f6ada7ac9598f77453acfd3023240395cfa4fb4798a0996fc982cb2bff7)
(pk 9 33 0x22e30e5b247ce373bcd3758eba9c78177e73812649ddd356cce9e845f7a117d53ca9933945298fdbf6046487d3367032648dc4d789ca2b348dd7190c65c0b6691ee7302d52dde50445f2da9dd863eee99ca3d7eba23c5e30123d41a84e51171183250a977d5e265298f82c4d3e117c0f742b374861afe76559ce6f5b8090ef03cebc4698e10ed0c1b3f906295bf29659e974253a4606ae910668d3b204a127d5528e3fa2a9e84833233756a597f9d27404e2bf278fd5afb94f055229e8ccef5695e72b137a744d2e96bffba25f9c88dce531137ab4bc8f2797f3a014bd8c633126d7ff631b55f67f39ec4027b81a6feedd0acf8f575b495c117ec514eb64ec8442f37a7df6c226153ac04b35b2c93d7e0595cd0ab44f6113e4d1a72fb5f8afe2ab6f5152e3365f5e2cfbbed37b70828fcab2bf1c49f44adcf80dbd0d523a2279bd9f4dfd8ae8af777))))))
(br 152
(pk 9 33 0x30aa784426ff9dd7f1869e1f01fd8feab6daccd9b70928e59651be6f8eac88cd80afba780aaf29205090c76c0d651c7f779aad2e2418a6ace8e71fa1a6fa42ac80e2d5fd8555b6d8c226328e3665a380e63452bdaafbab1fcda18cc330d6d54da2481168df12a26feaa93e111864d5fd564301b6daa35d208ffbbcd29b5789bd2891ea7706d9c75a3f493eaa835c4eca793e893f5aa529d219c5fefadb844fd796dbfd157f28e1a50ceea262db1abc93e4095e713e9475b516ac7f424cc07c9a7794b0a698922113760d6dd3a335acfd4246cf388fe2acf6763545379471fdff1ad70895744fff21eaca24978a06b3d9c53a5251c68e06b1b53a9eaad1d1a9bce38542410c35fe894266c0d77f08be8fe636df6611b0b5abf1371e77516dc7f3f4a55ad545119ef8d96717371d71a02349edb76a94b6e6d054f55bcbfc6e71112b)
(br 180
(pk 0 0 0x0)
(br 166
(pk 7 26 0x532d65bb566cf60127da5d9e7313399ddf3cdbdc021f87b13b1693123b5613b3905243f128a5d2aefe2b018738d782339ed133672bfd88fe8a264f9029d31d93df2c275aca1ae8db11ef547f4515afe975680d2dbd7e53f66a2db)
(br 162
(pk 8 30 0x6be6cd86bd89afeff51593475b4026159dce2ed90f4d1c02a2ff52cd62eafe763ea7cb5b90f617d68a5337234ac5d268567e876665d75fb8161fc6bc9b7b61635ee372b1af6d02efe332aaa5fea27e8c754293f4b76497f8cd566e317bde4a39ae8482b9b28e3129bf9c658a4ab1e8ae4d969cc7266be355bc8d0366cac765fd6e7f930addcbe0f89c57ba889b2e0a2f64cf3a6def4b9c8146aff036c96d9624d585899663dd7a43d92b906e5c865d4d8ed1d1fa5d75a3d59b24ee25a20d26884e4cb0ba010ba60de58057ce24794c374df87eff8ad1e5fdb8fd89)
(pk 9 25 0x3498ca4952cfa0d5ac3d1aededb1d96b1bdfc96b7a643a25a61b828cdfa1b87cdef619b8858bf2fe6e8ed3759ece25352779b052942d7eeb3ba75b338ace618340e1306b0a961188666464dcfda6737bafd14071b2fe235f07e8dd7ecfc5f75ad03aecf56b48a49a23db8e69227658bc4d12efdc453ff33212715f0cc349b7731e5144f3fe6adfce66127d7f37f756d5a45611b92ad6b5028da3faff941fb17dd7f53c6f853cc7974f6d22d49461337b096347f7bcef6f70a9701ba8e4301cd74cb7bdffe378f46f82378bec9e47c2cfaca71d314dd6ad19949bafe9668a232e932d6bf9f4d552134dd4da4365dbf011e5cda4bf96eb30ce4bf8d47a5c8fd52580216f653ca1480b797fb60ddec0730d5ad2a10de16ba290d24a6cac96a794257a2cc7a9dcd709aa4d1c4fe849b491280b2cd1def1bb53d166770d948cdde4b7101cd5015b4c68d31)))))))
(br 139
(br 137
(br 124
(pk 7 23 0x9713784be27efc71d88093764e5192cff543942579852f356b59222371105bdec91b815c36f6fd620296bcb2cbf6338c5a4bc380c6a8c99f57aec26b83a5732a6d554f54e75d1e87450aa5fd716f12fb)
(br 162
(pk 5 13 0x14f2efdcfad5474d705944ae7b85cbe7f82c1715c0e3769)
(br 123
(pk 7 27 0xf5c2d76eb438b627e7ac901d6b19a080ce7ee71a2b7a5393098bca7f7e5016d901f71164a93ae6d9a6522d3ad68f01cb9ee1714e2301a3e5fec138a13eb64bdef77d59b191e8ff622a2d716b734b86e176a8cd364f)
(pk 9 27 0x1c2795ef5c0d25abd76036085f3efa836a115cd57aef7bf01e67b9c33e331482192291b7a411b335e7ceb19e27c784fc21bbd776ec5745988fd1c33c2bfd7cd7f51eea1355062bea7a87157930cf8faed6afb15e0282d99ae27d38eb29cebcfaed5e6b89e2b96d128b2a29c86c0af7bdc06517b9d7265b06c162257dac13ed6e62bc540f910fde51aeb3e8dce32933e2ee9d04a55547a1d134a1758de6c1705bd715def9a00789aca579cd4e377ae2d1980fbb2f8bc6b58559b0e02f4427df8ae15f2bed6b0a9cf48f73dd84073eacd2db335cca45cdbf32c39c124ceb9ebd9c7beaaaafa9423f9ae3759db3a2656695ccae639a88d80b011bab44544a1c299f205cead112bc9e09fd5cf97ca17d4b596bde3af9a1aff75799f6a93e737d5192fcd9459f4395e1b18269e7190c0e2bd4e4f19aeffc75a8fb9ccd24d96c5de7cff52b68bb33b7a5f96807ad4e795f520756b6aab4d79ae01e1f5aa3c064f26d421761b7b7dd65088bffbdfd706c2efb97))))
(br 161
(pk 9 27 0x75dfbdab64b31bdac1a5ab386e03d6a33007fae3de07bdc621294b25ebc4775b9cde317aef7cd59cffeec678f5fa82386bd7118c6b42d039f526759d6f601e26cd60388bace1b7bcd9674a2f592c82f9d62caa45e32fe466f8100740d7aed9b86372ecd8b9cc5e3119173dcd78bc60d362febc7aff5cf5efe6b9ccadc3b83af33fd6e312fe239b05febcbb4d9be69e432c90a40e4b55b0ed9e17b5d62de6686e5d8479bff12d4b8615e76488c9bf7064f50cf59648fe7ba5589bc99ebc3d7fc16631134d88cd8b96f5a035197bc6794cb591eb7e1cffd670f5b5bed30f79a3bd2e993c284e766d3b28c832535d8fe5977867b3e2da32f5c04f939c0e13e280d9272eb1b1766fb894de4c9f2485cf35ac03cfa26eb035eb97684a1d3a77a6ca1ca03a288d195fcb58d8557c13ee77d56def0a86c45dbd19249280e129679c0ae1b280d85190fd33180e721a467fc6327b35bd1c5ac93d8b6ebd220f5acbcad45f2f1995cec2190334d81e067d6e9899ec5e316e32c929b3ea1398c4eb1efd73939fd43d6358a40e535b94efe19e0cf1ba7a46ba58324f06d93e62dca1f708bc57a3d1)
(br 185
(br 95
(pk 8 27 0x1d739803f6169ab9f4759a9f3999f458943a527d0b60394f5cbb456af9912d5278fb4a05e561eb7b01a4f7ae030eb8cedea3e27ec671933ef227b317e05130d1b1f67ae9f17a3db37588eeaaec4deccd7301e6aa242e44fd41689dbf27c2c2dfb1882e6b89e731cecdec4d558cd42d200b4b79ebd37b81b3486aff4c1fd2e6bdc9225cd66a93ca6627d09fd626b2d803f523408501e49169488b9ec4daab0a7d5fd427986750b3e7b53cc353b543fa900afe7d13e748d70d2d7ef71153d98d50d062a1aab665fc9e874cd237b91ac03cb45b88e98f2a1fab485bd6bb004cb4dbffcf3558cce6239bc177d8b4a15f)
(br 109
(pk 3 3 0x5316d29cc1a4f)
(pk 9 35 0x5f9ddd32ea9ce2119880625a3faad77fe8222ded3de347b9d6a6bb08af33465c36a9f51252739ff554645d75d672d5d889c5c3198b6cfb5400f57823aea1d5ea8d64c9868c8b6e1bacb48d6a1b2f80e3d4fa5200c483d4b69fdc532bd1d16c03cb4b71197445851e890d0028975d90c80dff12ad39de966bf8dc23976622682c9fd554147abf37542ed5ed98dc7f55d3c368c89dc28fec2ab5f9f44d16e028f06567a653da945cb0de249e7b86fd92fb78cdcab50644f59ce62d4b4be8caac620c94acf4e238dfcc66abd672f8afa68c867d6e19bd13f525afc27c354e3143a9d329c5e9bdf554599aaa4e2f19337affc3ffd7d37428b65a14c2b76f592e74599488b99b19758323e29b3967f30b46c579315ecdfaa3cf73d513eb85dbe5b09fd7942bd6fe675c791eba8c94bea7d0dbd8f6c266b992a356a72d9bcc66ab335841a022780c36826f2fa9fd827b34f6039cec84feb7daac4c9f4f4be170f5cbb00bded997cde0cacee8511705c3ee70060896c80c3407181702115d75e7c53eefb08932c8be0373e5b362faacd7d8d9fee6128bef5ffc71d9cf80de7ccf5c3e729e82d05c3019bce6b225017bace1b799c0bec4cb4e85b54648cc4c5)))
(br 183
(pk 0 0 0x0)
(br 123
(pk 7 26 0x5fcbb9c02d9a9afd4f4b00b5462525f9729faeb535c9a08bbc97bc26b5b9f28012ee8a9d888be4cf8d4994ad63702b9cd72f559ce4f1dd9319ad6ab73ad44f0172ac416cff59e67335db315b5af980bdec913652ddd6278eb8d42a814d7b66262f7d46ef7b24c137e75aff3ef6657aeb54f45b6f51e3567d6233b273439917f75969)
(br 152
(pk 5 16 0x1a02d51882e25963301a3b2e06d9177f530e9007d1176ff2689699021af97f7)
(br 146
(pk 4 11 0x4687c89bc5a735882e031319bffe6fb)
(br 166
(pk 5 25 0x97971aa59cc6e6c5dd7bf479974ad505ce0313615adb3589ae70de60239af974def753)
(br 89
(pk 7 21 0x4b8d47b7e5fd739134ff28e9f5fcb21729176bfdf9e6d78be2ee8d885ed737a6fa613b592fb312cc4b4d47fcbb5b417415a9cc03ddd80e8b3591ffaaa63d44d59459f98096b75d3abd51943af5eeec1665f67d4e221bff39a8bd72d09fd59a5d)
(br 160
(pk 4 11 0x132f3958bc92cbac8232ed766afc07)
(br 65
(pk 6 20 0x2f2ed62f4773bde29cd0f75b611b189e7b335dd66f22b350405656b135fd41b262b797480e00d3)
(br 83
(pk 6 20 0x17605809ebd30298ca7849725ded76c201410dbaf7e5d06d863a0db5c6e53d98658beb9894ec4b1536f1efea2ecd5012dc00c565ff4e85ec31ba3aa631f36959)
(pk 9 33 0x197bb0045df998caa9edf609bf2d621df911af6b8bbd99b32f972e97eb5fd407386bf52f68b32fa99c36abd73bd2c6675e5dc36aa9c6e96337bf2a8d7cb315b6bc9a1548ad71af4092ebe53312ffd1ca7b34598167af4cb765f135f868bf2fcba59a9b667a8f3976519ca5855acbc071c397223de03ce08cba9a2cc7a87e2d8359f25cbeeb80e335dff995fe7225b0af32fe6c2b1291ebb565da54c065dbf0cd7cd737c380212f9aeec81be9ffafd9ac43bd977e61be9e9978c82f12cbd148b2b3ec2a3baa4b98801fe64b97efdce4d6de35d9ae1ab280b0816c045e879752d9962227b7efc9acd76cccd652035b06d74220753a2004ef31a9cb59797ea65c974092e7be73935db37a38c4b5a9aec975f25e88f68b1905fd6fd753a2a332e1beed641ecef5116fd753a2a332e45b5acf9812cbf9a59bdcea76b1bbd713515901ec4ba5a1889fa22282035ab03d1e1a5c09866bcc687d55dbe5991889f5f978ceba3d81e3618d6c18cb9697ef605b5db323d44bebb25c45bcde3b2009771925c609bfb10be026f4746e966311179febb47a8e7df5eb)))))))))))))
(br 141
(br 119
(br 121
(pk 7 27 0x5a3219fc34dab4e2118081797318d55223bf2b18aaa009aeb1fb1ea02e561a3826fe5b663302e5e67cbfb585592b505a1d762481772db06f25dc5fd9d6aad05e10057e960d19a1db318fbcc92ec892cd6b7bd84af00f2505d7e0d1dfc624ab675dbd37bfd9ae700843bf7de1a667c7abde3535c3f6f56a226f47cdeff205b64f)
(br 103
(pk 9 26 0x9b0365cffe19c675dce012ec871888ca5ef2f8cd8178ab6849c79a75d36776f8cdc6273c390499bef2ad7c18f76230fbdc01ff189e5dadbfe02e7cbb7c6b6ffa323756d0ec0f4bb9ceb91733eab61a5096b117afffdee75d9a3afce66b9eb6738fa50b9ce1b67c99610a80bee4c058fc6160734f8dd7b50c30d7c606062d74a8d11209088197d8c1f59dee8c97ab8ccd1d8aeb7048d26c02de37d5ef4375f97c1702ec37762563c9156165f7f9f1dfab53682034ac2e11e180c62137ec66d99ddbfdeebb4912dc3777fee0ea32c0f02ccc319733ee715b0d29555c32c52e1661bfcd59ccd334a19977bd335c3017cd4a5f82739325c0cad95bcd41c908c7657942a6d9acf9868b315a1233136f52ce554bb4b31338de25f11dfdcfee3869b05c2c2329965d8d8e7ff56ccd7bc101b24053313c827182e0375ede97681017c3386bb64a082e2ec5eab13dc34a15dee375f0af7ff1faf)
(pk 8 25 0x1b3677646771ea96ff018b44f5fd091d82326c2ac4e40427ecc312f09ed9a95f82c5616ac2959025f05896adb302e021f94fff1ea6680ddc772227803b79f1d99f31a720bfc9f168cd62cd1d89eeb159dc6c58d3fb8cfaf95c27817315d8828727f55b364a9c5a285971d8aef712aec0305d2e920b669c9cfc309fbd037c313c33aec1f5ad29ce215bdff1858d539ae3fac58492de967ab08aece452576cc776a41115f1764fe3)))
(br 175
(pk 5 17 0xaa2343ff9ffeba6d5a6b8e2663b558340c4cf6cffcebb24a797aafccae7bc6445f697)
(br 103
(br 161
(pk 8 26 0x16a034161117648de30a86778de1ac9f2d99367ba1d045b35c63e65a9e2585d89e6d4f1d263b25fca6128c9f1b26adbd12aa32052858543f0d62618cf0bde529ded2333872d561608e1c1ad9b865240d164b8485267b8867843862ff26f05da153da564bfbe319febd8525b04b085aad0938f3845e6c8238cb0169eb17999b845a87036fe3bfe370cc7fce75abddc302b25850e4c17ff8fec9610189a3a016521b86509a4347617fc77e08dff5b21367117134645ffffdfd7)
(pk 9 31 0x2ac05efc02d98b4bb0144eaa4dd89631a4db5d84f5d420f93cad8cc4f39ef4de98bdbde5cdea6de44d26cbc7b50a3d9ea3d99e3b016acb598803ddf982dbae0b9cc733d6cbfc5dc3962a40693e8d72ee0e9ef9662616e1c50af5f03a5bb16a2cc973d50e8e6607bb412d6678baa4c1ffe7ae5dd9c2155b2b15b059ebafc5a5791cb8bc4d55405d862d92a80c4de45683366f402f5d57e65d0b6629f0273f76377f94c64c23af232f2f62ff7e5d18aecc3290887c949e18c684d379b35c5dc2433fb1edcce1d6ccb920fc179825ffbf739a39de40aac760526fcec47aef6b16f0f675e6b977c8c5046e6f7af295aab6c90b8165d8aff5dc31b80894ff2db0a0e9177ef9a309289b3592f798640b9caa9db3e3718aedf19ef6ff8f1ecd747b0a57a9e0b13c4d589de26d982e5d9e7c34680fe3096cb098d6251c161ae1bed2deb8dc765d79bdc2161c166508cc7aafd1eaaafed2317c6cdf1))
(br 122
(pk 6 17 0x3793c76962305b862efdc012b2915e577c61b3e3036bb230e13c621b59cba2b3d9c94a9d5beb9e4a719c7816446279737c601fbcb859b3b3e2791118afe22123e778c53601fb)
(pk 9 30 0x18f2a6ce28d53afe6ba5ab584ca4dbad8139a5a9d852b1764317df9f6624da95885625876519d1f6726e127aff189404171d856e4f5cbf43aec567af84d74688785425f18959f0b817524d98abc02e7c6c4dd3cef31a352dd60b93e4f26c6287c91d70bbbf614e66d9eda1585254c5c04f20a1a815d72d6320fb196a9395620ac09fb47873bf4388b203a8f5aa5ac53d790d7bb75b9057970be30ebdea33364f00902a3dd6de87d6af2bf390b93d378d875cd4e7f5971ebc6976792ec36c2a587cd787015e5674f56a966b94287430349e710adbcf3f50b4c5f68482e444902cef7bb6651ce6312936f9760d167496a8070a75fe40693c572ec632c1c9a8bb490528ef5fec7326e9cf2bb3c8ed36f7ae8a18f3cc692cc45dfd85da48dad9a3d36848c51a578ac0936e677c64475e967c64592df677a9ebb3f93a2b6dc46c290d0935dd6d98bca4577c627a358c15868570e51c15f95d80417b13e33d8c42f8f28523c8b069cd4e05767f2a70af2db563ce61b7b9d8af33caaa9c56db3c064fbac368ab5b25627b39cdb7d93c90ef2eb0f8c457234626b2c7f3eac631ed0a79dbac4a3c1)))))
(br 137
(br 99
(pk 5 23 0x97cf9dd6a82c966b66014be579bdc4f58ab41759453973d38ae7369)
(br 123
(pk 9 34 0x3ac795d82e7afd63511e7cbf1fbce7cebcf02fa8cdd6f476f1bdf2e4ceb1f0cfcd6489b2ce41354680966e7c1917b550f952eee00a6c5e9764bacd77bc3af3f949ef43365791b8bd9ac3e4dbbb3548476c8f3ee8b36c8cf93b59e495c665f129cf5c03f6cbce3d73c8d6ce53cf4a70ba0d96566b7aeb19ad7ee04e9c6eb2b5e7dd6f472ddbc66bbde0b9e5968b7ae738dee63b51282eddd069f2a126bab44a177bb240c1368bc5edf0850bb7bdce8d41255a9af4efb7b7de8e0c91beea2522fb38a34ef252e764b7acd17a5c46fa9b3dd45e45e9b372d71e02e9f2b98d52f9dfeec4a24f2fdd61309f39164a5ca45e4f82ecd6f466e530344e7510b4f4cb04a775c22bf31a5c0ac29c4176f56a823b278bfca592f13d2eee04fa2e1ad6cd029cd0ef7b25052e45ae3b818dbef275d173edac7e32ce7905f6e296b33f1e25faad5920335d1a2ff96f44f2ffd7457c675d6297f3)
(br 111
(br 157
(pk 8 25 0x1dfb31785faa8756d02dae4d645985c4c5d5e35fcabd84c71a1f43a36b994741357b0a3fb0b6dcf0e73b665afbaece2ee1d3ce244776517c5fee73522fa840b0bf295c51ca6fc08b9fba0bad59b482ebf7fe693a2f46ac584a15f93e27eb8ef47457f5886d7607b99318ae508da409c4bb3c85c23bf02e6e51cf2c2942834f2785fea911b94203b294bb3cd52f13db37ae2b97c5a366cc2f05b663baf9b317a1cbb6db9ce244e55e6d9777e2be07422f7398b79a284a46c26571cec427c3fa8ee73ad)
(br 187
(pk 6 28 0xafcf8ae50a22c4f0598428b403d03ac2c900bcf88d3b66f6f8afce05db6231126b6164a7c0bdbe01f81e19eeb9b65b3b9c8bc36eb22afaaab3a32d577697)
(pk 9 31 0x8a03e7c17586b875599f5f5d7e8c867abcfa3722e07a5cb3bae3bbc52ff67ae5a32bef3e8a5b5f1349f5542046dd56cce6231095d9cd2c702ef0bc6b708b5c5decc4dfec2d9fbb24d73945c0f4b9d8d72d8be73aed5ead15f7e8c8735de6847bb3dd09319ef1acf122d988b4173b357f5985deabae2edefeb8bff7651d8bbff29e4677b095e82d99ae2ffd70156a7cf766b9ce61d9cc8968500629d735d192d0bb4acae1bd72bc0267e348a5b33f04d76cfee9c9773bacfbf5d5a736cc3726bea5f9dd2edb6123404d7a71e2774bab576736135db375911955e8e807942c22335db3116188cad7542e05cee3c3ed7e011695ec2f5fdc4ce35ad380b5fe7ceeeb038e63b7f8f54ba28b4214ebbd75f417762da3ec4371ff15f63766b16e7cfaaa98650badeb8d7479febb589d9cd19668d803c3a5712c2e7131a9e8d0db235f80eebd506f344d2273204a72d56942655f978cc630b2ce76d9b08941ad71963a5db6ce5ce736682e0261586612bac7487ae3b00f91166b49ebe100d72f7ec28458cf222b520592c263615ebafd2ee3a723eb5d64f)))
(pk 7 27 0x19e5dbed36cd0f83fe62ec9f65eec97319cc91cc56532c0dc35886057eb14d8bd6e8a8d5aa50e607bd12cb9bd72c2d51cd1f94af2cb0af8ccdca799f6799ab98e762f719e976f4027295e66828f5f287f0d39bd653cf36d427ac565ae4b17bdd6a0b43976778ce221709e22d7ec29765088d9a9653e446bf38fcf8b14b1349ff3452966bc82ef5c4f21cacaf2b8cc731ac1))))
(br 101
(pk 6 28 0x2ce49397b7ae0b9423301656362d1359417fa88debdf980ef116b0ee1df3295f19f7bcd2ce4acd589246af20bb99447b1e93cae39fb8cfbbbcdee27cdbec452e89)
(br 99
(pk 8 32 0x1487b8c8a42c7675cacc3b38fb574d1acb57709256171fea55b29c3fae577ae52ff799774d65b63b776fa9ebbba35bef35551ddc381c01d59deb87abfcb61e968507d00ed375c3d4078fb0e01dce0b87def66f7659fd7a3595c2b9d9dc56b37d74387a2da128d6d23b554fa19a578779bb80ef6fbbf9423d88b8bb7701dfed2aaafe731987aaf3ea44770930e50aad768489967db73bfce603b488be7c2ce0ba58cd9ad2848ec35946939f6d64d70b5fbe9fe0bbbb7367c4f2baaa77f11d700fd50e1ad4c37ae57075ece6f2bafc5e3d56af3425bd66a919b83a1ed33988baaa22d53bfb8ee2d2eca10f5e6849cc665557d8880e7d6aaf8870408f5643f79b6e98dbeaf52727b1ed76cfad4c346b692b816663b6a803a22e5f554dcf5eca3311756d9a50ad28cc79969c7af2b98bad2e89)
(br 166
(pk 5 15 0x167977362672e756ded7ed2696f1997d56a2db)
(br 157
(br 119
(br 160
(pk 8 26 0x130887f1a35f56524330a02d9ca3b6ca5561a6ab5c0cfd52b23ad71890cef38d88dcb3c7bbf1bc9e09ea8562f0adc4165b6349a13ac5cab4f9ef2e09959fc6e738f65e77acf088da36796782ce2d51fc6ed704dab2798530a4cec2b1349f293b8da231b82c5e6baadaf0224d34706a5eac762659e9e9ed6a52867246b56fc87134b9c8dabf1d87c4605d666b9de313890c6e4aaabb14a0bc890dae3fa751a0b3794ac459e569433c9edeb257e7b06c9b6c33c8b87b971373bdffe37a608ada2b4abb30a5d9c4712f0d947324987c4f1fc815fb6ce4ae0afce7b78bdd44d1ca3bfd6273ea9769211ef798178a566a5c160259282db2684499c6528d6f5624989)
(br 170
(pk 7 18 0x145047672ff1185672712b06434493b3df1a39231b90ea5ec2b2ec444f0ad494c8dee82c121d84a571dd50bc1975b6de2722b7bb5507078454e24f7770d40c1f5312fbc5e1b1d712446a347493560ac44bee735653133d977bd0e57657)
(br 190
(pk 8 32 0xa6134ec0a52cd8d4e8da94861f539cfc338661a78ddd899ba10bd243fef4e41b2db4cae0ae494a17f0dd6c9386e436d716a0bc352d37596256259f0dcbd88ea1dd9e491fcace1bd9ae446106d3347218d56272e196359cb82d79d04e7c206b6147f8d73273c39c4ad2faa178d7e739f09245753fb86af387dcc92b0a872b389476f4446d089bcbc7bc20be9868e7e1b99219de3b6f4a39c41a22368fe03c6ffe234f68ea56aab3648f14a921fbfc3697235ae433bdc328e3d89a2f219de976330a571fd6788d22f7a27887afff47f388b134c0d33bc44b3ca38feb5319dd4592de9caec301d08e0f2ef86353bc860db93798d859f41db1855af0dfe3738a090d2e6b8fea7b0ecc3891186d52f1ab1566357f9ffee2bb66115d9cd585e59eab5189)
(pk 9 24 0x3935c1b70cbd127baedb353a35440be24b5b32ec570da08dd4f56a60d43ae6462c25ed9a3cd980f7f84f86db386f6a2a72893c0ffb7d4c92c947b6dfea731bac4f5d96b532bfdd0f6a954e1e26ad1d5394957aa3666af0a2189e529eb243ec62525553d1262db14d0f55186ef1b544bfbde5ceecf8ee2649516c2b9e25cc97956a7293bd4f069fc1fd9827ee27aece2512db85b34747f31a5d9af799befc321daa4495e5e73d33189fe24d0af06b864d5398c03dbc0fd30dbd1ca68713baac3069796d4339cc33ae8f7bf0c5793e6d2daef1280f12b18fe7d436c0f66a3cc7d630bc3db0ebf3bde3f98d056b12255178834db054493c13a6032fb6cef4747f31a9e5ce198d6a57b0a3fbd957b3230b5e74a2d69dfe823769727dd605e18c34fcca1cb543986d54e9aea72635d0e4fbfdec4b930187de26f3f8c64a1f4ee14e19ae9ddb099c3db614c6ff7112b86bb1c34b98256a7123b458bd3b8425e1a7559a7a7136873ecce1475924aa0d6eb0298cbb491ae61eccac8823896ccd7367c33786d2e433dd76a73b))))
(br 107
(br 161
(pk 5 17 0x51307b99d716d599664c651e89345616d9585ec16f87e609a96fc7b6f05c4f59)
(pk 9 28 0x3295e3ddf9de1d712f6f89b94b43de7ece5389ebf7b2d01b54b33bd0165aade19ae67c6df57885b56b13d70e394325797e4a4d53ca7d6ac5c300ff3016d535d7f2bcbc9f6185d85a9daafa86c4f0394e5db556282975082e38bb2f9a09aea75f2fdc3730bdbc73b265f7387b6593d72c576ab2564a0ad65d16dbd4bfb80e379bdf7db18836db01f0cc97b2cf4485595ecf8c63ce6bb15744bc70c15ecb5c20195ec617977eb94444d12f398ed9f8d08a8a34bed55accf9db99bf12e4912037ae82732dd4e57aad6791abf5adaa3b66b0b0a17d5a1d2dcbe0b2ea3d4fe2742ab585135c35aa8a9d1acbb1ed66584b76aad72e176f6e191ae6d547b923d04060570d2e36615bf2956bf53d8515e13512b2bf1fe1c8d972768b6c895bad13ab236b42353bd1d1890d5adb4fa92358c46df9774e295595f62111812fe184d6d8d5bd4eb55ae2af2ac9ca8ab4c6b553d4ec3b314ebb4790e868d70d555931af96225bf613af78b7ab5b6e7be646796546ab6d0b0ac25ba9c4698db7c335cb747a9d8558a2cd842ca121d5e031eefde2268bb18f87e60bb54dbab37a08877346d92b))
(br 190
(br 203
(pk 8 27 0x89234864d069e6d42b96cc3164ad6d24ad5130e15fea15e7cc1fbd335ec7b7d824920d35fcad51d4498e992a0b3e72b1e185d95dfe36ab7aed50435895d3a15f9cf6ad0ad621770d1a49a644d598615d56c28d7ae49179ed1ebb1730ce677e7f482f3895d3aad0ad8db35fa3c92a746834e5ef94ab972f8f6f9c3c1e5753a3c6a1f669de97db0efd28947436f72edebb541adb1ff4c571bf0cc1d0ae5b30c3dbe2ba68e9bd6556cfbde35cd9ac35e5637872f85743acd6268340e78f3246eb)
(br 89
(pk 7 27 0xa2bb7323716896d4e45d828bb23412994ce62b53aeec94e5c4ab3c2bb885ee76f7170aea20256ab1398078d795b3e63e190e5b0fe978d165773a73ae857a62de18ac5b4ea3a05399c50e57b3ec2725d59410fb346a77ed94fd74f436d5)
(br 221
(pk 8 28 0x1c436d92b5e18a15e233d2aac4aef129eab3b35b7e559afd56822d92adaf7b08fe77ffd300a63a6db1ae939c7170d0e1f8b672c9a2bfcab12ba3c15fc9766df614155a3ad2f5c86778648715967afc8651c1b2e9e85fffd55568b33901ca46795ecface0cbb3cba8ec696a19a33cafe5599c592356f4c6b5e196adb2dc0b9f654f51e0caadebb54cfb6cc661bd7a7a8f1ae91139bdede1e7c6990c9f18cb4a5ef2cf1fd7eb173249468888ec85773956af4f4a3b78cd7595fa3dabd689)
(pk 9 35 0x11ae1aadce41282632359ebd953b4c671aa7a304ffa8e02e146ab694ad4c6ab3c0f3831e697afcf69421d33d9c4af4f4b63981c19387ef29f85922ad76ef12b86e453c5f44e5ef70c195ad9ac93bc77ffe900a43ae7ff4769afd92635580aef06587bb39cac5faad85a728d82da643064a69f21f495e8e9cee2618dc072966b39b12b82b83436a1a359215f8610dc32bab4323495916204f22aecd574d9adef39b781b5d92b87d6029fe57615a83272cd7673082d15b486cb3ffada038dca6a59f2bad661a3a6339e18887c6a77bad9bb6f5daa89298bc16d300f5b4baab8725f3591b0eb54d9bfd762b65c325225cc312bdf97bd920242f05186a4a6447f31b486cbbc330b871d05f4c813711af6778dde2d5415ab4b925d4ce1f939db29b6dbc70dedb3649ae8f6d98677ad47b5aa3cef31b6cbe24e1a24898d1bb4a3fac17d30681c8d25f8673b79825565d416d958d1f99230a79ba7a72e647f0dafc2bb12cf5d9e21a4305f6aa51a22f5daaeb44d9))))
(br 123
(pk 7 27 0x4ef9ab366b178d5e77e60953bdac5852fd67baec903dd55a12d35e59e41d4ec6b0cf6f9d97ed8b85eef27594992cd7f030b3ded8513362e6093bd5a635d9ce278d5943e13de68659ea72ef665fc6377c3a5550e6232918e97e59e135d9d74f46290a5ff994af94426bbe19e44fdb)
(br 122
(pk 6 20 0x2f2edeb8f7cb91a8b0b35069baca3ee1f043f2464f25c9aac88576f04b9fc6d6148918ae3735c2ed528df8de7635)
(br 103
(pk 9 30 0x14c29ae35e35d71d759e3aee2119d8c4d8b84c931d6ccbb3bccd8f7b5580e5c0aeb6f675db36120476605ce732cfe1894866b9c56ad2171c64d2fa087308d94ef1f334156b6f65d044c59fef0b1232fb04b6627ce3ae6783b7ae2f2edb35ac75e1c627d38cb8cf08d243f1ec4def3bd29b311f0fc82bc891afc236b967976e650ed99497ce2e180f39dc3c1e1dd5ff8c930b78d7e455a5ae92cf3bc7be1bc65cf1f5dceab05c06439313504bef78646e4698c4926d36473e96f189862e604c6deb242365bc5d856bfff176175597ea3b7a256f5a8e78d218dce24f7ae5f4ebcd9beea27399ef7179679c406f78fe2a9de6cd4263559ae0b815e62bc6ee1a9ebb17cecd9d69c305c8131b7894bbb2739c44a5ec97bc9a183dce779c7fd7fbb1aeb156864711dffe37cd1cee31c6acbbd235eb1068befc0bbde6f6143a9ee1b3562f657)
(pk 8 30 0x1775b5fb25b328501dd6add6c351d2ec8d051ecf9ccef2564b9c435f99ed997f9b940a4893abb97475853192e6240b991b919c49e25c4f25f34e48f4857e18bf23b1a875cead67d1ec1e779764612b9db3224f268cfb372889655fe22ed5a1b508101d579ae2f9746bc5166e659f1ba1cbe03919c4e4a5c3fa91dd5324bf7aeb27af6ab119c81392ecbf4a1b67c6a2bd7de275e71b248d83daa77f9ace6682babd76bf00f7aed5f7335e6311fdb37b97daac300bb5db32bafd1a22f5dab565d)))))))
(br 123
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 197
(br 180
(pk 0 0 0x0)
(br 161
(br 119
(pk 6 16 0x43a617b12989cafe3373b3e5fb1a7c35a817c95580ead867dd9560ba53b89b6b2b66d1acb52529f0c66cf95ebf01d365f3973adc8742b66dffdc4f)
(br 173
(pk 5 13 0xb3efff7b9e3eb9aead34b0cab0c9ddbd9ee17387b6776a4eeeb)
(br 111
(pk 8 30 0x3b17c3905ae6fd29adc32ae59aed737935b86b5b692e4294e1d1178721d678049f3bc2c664b6d976f2c91793e1710f6d79f7600836b4bfbb8d7311dd7c5f5795b27c175a8bc68d650aad2bd9a6e6685a066da4fb6c5e31171eb4c1756c642f95eb52857a3c3aeed7e374640e56d499465bfbcdb6ded35abcb9cbff42b3e534b22e134dc22f19198e7a782d81ebe1ba7caf3b99f5202cf3631bc3925fe4fab4171ea43cb1994bdfae19b0e6d9f5b56816a51ade203863adaf95e2f1a33943b317d417eb33e5fe9fb83bf5caf67ce65dbac624f)
(pk 9 31 0x5f7b7cff32e6dfd6b065ce8c9850b38dc31296c3b299b1d1fcb3cde068090d0918efe37d599aff5597696b28490eb46fdb2bf49c1d16fdc3b43b9c5a2af4afe5f4247ab7a1956a3245c16ecbe1d094598f535e2d13ffef78f39abb3379db600d6b7a332bd6b7b0b4be686ff36342bf2d26b424072bd0e9b8becf80d6af2b2ca61a3589a96823327d8516e7b7bc3ada1b37b6ddc4f0b59685ad4666bcaf2f9aeb2774d9ed489feb17c559aebeb2adb592bfc669635f9a7b67c5a8ca3599748ddd6620876f26a59c9de7faec4ae76d30d9ac6ba59de722f188ef9b0d14dbdb61f39a7c8729cb3930c6a5d93e731b21e324b5797ff70c40e2bd7cf75212d34b7b06fac921717f43ac44f1de5aab156dbb6bcac4167b1b89ead1990e585b366db19eebe5695ad3b60085c6e5a14be8cf8d33dda55e02abdafe75c4c815979b03db622f4cf70c8b61b29fd49272cfbacbea7d7))))
(pk 0 0 0x0)))
(br 107
(pk 8 34 0x10e561ee1cdf0eb6de265a25fec80d0466f700c91a22b794362b46c38df0598cdaa2ec574fe7ca267857f57b41018b7f31755a0ba35e45abe79b297c36e42fafcec565dd591a2b55b7822bbe251f77581585d5abaabdbf5c4f0565740e93e0b31995fc063341799d75116aaa22d528afa901c222b98851177294735e0d2bd7ead6f5e2033b1588db2de11db2913de675fd72686855eca5650adeaaaab51411997e3c0c32bd2ca3b24368f79bda7c620d99b7a6bdee278e25a82aa94faedb9b13e33134a37f8499f5a8f4ad8a57ed6212f62782ead78a89865b88bbdc629b2f8a6cee601b368756ded0406fa97de26f55afdb6b2f729a7)
(br 180
(pk 4 10 0x69cd1981ad6d45988b90751e66d929)
(br 97
(pk 1 0 0xcd)
(br 175
(pk 7 26 0x21d40e87a67d6e8c3a75ddda12a51ad672b8b6b206fd73d7a6ad65034ec667af0943864b705a1be27afee7bf58c4665556a9f4074d8ad80baacdeff0f5f76f6d6e7386363b01bfeb7303cb7a34c604c32dc5a31459bd78f57b8f4ae2dc1e96a123b79f8aaa0c4b7d6d5bf8dd4e73)
(br 190
(br 181
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 185
(pk 6 21 0x680e27f49ec9ac761e81a6ba934c0e8fb1d43a06abcbfb49ed0e8dcb4bf8cd42198a17d71177d713e928da666d5456eb)
(br 89
(pk 6 21 0x6e9dbf9672b1430ea1cbb0f516ca1f16685eb72ff45eb95d1b4c159ea73178d1666c5d9ade203b34e4665dafeaf0d83d4adb63378b35976cd39e7c6f5482ecd2dde2ab2edce3d1dbad55)
(pk 9 28 0x5b7f6959797afadbeac9284c2eb1b0f58c95b5b95e43e7c3da2b399f2b0dc6675cb735ed6f121df40dda4d7558ce5989a8d60d2dc77797d7a279acc9e7f51ecb6f13aecfad79a7581c3bc0392cb4bd6a337d2d62b065e6bb0dc568757ad9c81032f63e99e0bf49347b22ef5e00ff5e88ccbde4099af62da2cd674e8b47a8dc3297bee91ed66d62d7e50585a4664565bb276c3381584815a8cc987346c10ccf6db7ae1a8bfce07c59a333ce2ce6fb7cb3b37d785a33c8b8872ff5efe05a5e6ef7855102d98bcd7615847af8cb62eb13df38b6464ac22f7f3d7f35967cffb581b33f6c33ecea4371485cd71345629ad015ffddbd7b34cd3dadc875d8b7ab588f4bf9c4f60390dce874b71bbd7bd73ba6159fe79db569b175aac92aac3d6905c01c876b3e89a8750e1a3486e7c6f3d98d56bfbcdbd655887af6f902b39a467d783d004fb7f5b99a438bcb3c175885e56de3199bd5bbef885626993a4c9cd0d96e7d2d8d39a5287798adb68b3f5cd2774dd6c33484d7d7388bb2ab603ace2b1b8c31f7c467b294d429d2d66b1d8517d5080e579c089a69ca16fc4028d6adace513767cf54f42d1ea361f41b4fbb7af2ce19f6b52e657)))))
(br 79
(pk 7 29 0x7b01aac3e0c83df78ec5b7981a311586bcfbc5b5fa9ef370d97fd6405fced96e7bf494f0857cecd348b74422febccbd63310e89a8489ef357ab45652b3bc4763d5d7eb95cb387ab599ba5b615fd7bcc6e2b75cd8a5ebb863b19a6cbb75a8fbb554e73)
(br 185
(pk 7 26 0xa445ed606934a106dc4e67b0073d7b3c30aa16933d6e34869485bb5a181a732ddb171c4ec0138bdbe6ba0747a948b7268636519cd335a4670e8a1f5c3b1ea50fb866dfd6700f1dbd789afa6e572d63d55acd43a12548c7d71b9f4b452b35500e5fd48f6985ac34c50e8dc075fdee9d55466af6aa9c56eb)
(br 170
(pk 7 25 0x192f30f5f5ca68a08b775c0759cc9732bccbe2b58a4ad5603348fc3dac066b807a47a8fa6e66a19c53b2c0338f0ca2ff79a74e6b5b25489d3b2b3862edc3deb0b49c7b60dd766b9c57fb17af4cd26329eb148d39556eec072bc7d04e6eb78bdef2b2b3a495c4f01fff5958a8925c313d1b4c069ea0b3556ca730dbac3df75554ed5)
(pk 9 32 0x5a8b101f5db319902a69b297f849ebabc593d81a1edfdb3a67fe502e45c5b0e1b62cc7636efeff7d0ef0cfbf8a7d71678f698b6ce4b5fcaf35c923b7679c50e988fa61affa402f9a1e86de250ac5b335c7640d365169b8bf9f4a40bedd365169c9fc29376d87a2d5acf57586e6686c0fa92be9976db29e4a123b2327a9cbc7d746b0b3c7ad3d2f5e2ce9397d32f594cc6889671f5c38d3adad6eb6d80c0d337f8a2174ac28053a0d2ec45b6d84677f35db353c5a63d24b1e84d578d7311f47a81f96a5d633f20694e50a7d775b4b0c9e5fc73a5a687248a4c36b8bc365d81c2f424e70f42e96eb692b348a509a7e6559c57412c37877ae570ee2ce99ae5785c517fb358f516fd77a3b34e5487a1b555d6d553fb85b5a8dcc37af77652514aa51c36f715b9811716fd713407776b58ac02e40f38cc45bde1554b660dd497b6cc0fb5853b67a2cc81332bb7c52d701c7a817d34ccd733e8a4dbf5d0e2db667d39b4b0c06dfcfa038b456ca619c9cc3df12b82b89ed553869ccfa2b5d8a67a98aaa7afd60f5388cd95d61edfcf5d94e263758cdec622d05980e875aaa7554ec1bf3ad))))))))))))))))))))
(br 100
(br 165
(br 111
(br 176
(pk 8 26 0xc61deb5aaa797cc41f8489a59b7416f2bf1b3c028d17494f2c24e0d8992bcb9d6796d4b53cef46bca8bc50b3d772823315f0bf96125938797162daba5fdd07c77b2271244a689d9a6e6e93e5b95e336aafc4e491243e55b0ae911aab53d3900acffa33492c6c58477e8a21e348df1b6cf1998d9f6ea4e16483ee4021d975f1f0c467fdf2257973be3ca53658cbfe96d125fa62da5b64925851ef8c4ccac3d6635693e89973fd3098c9ed5db5baeb3ba5c4ca72dbc262f8be627e899ccb1b94731b86bfdb81f5696b297cae4b265fe8f19c636a5c95c5c457ea7894ee516eb314254c4c914b94c62e5f18f85d3560f8d25d2472f8cbe87424992adba3e31479dc5b47de56a9ec54b88e118c571ba2baf28a7e5951a033f)
(br 203
(pk 9 27 0x29a0314ba16afffd2f8ba4e18c572de729a1622ffb1a9655ada1895511b349c57b246ea7854aed0b86c633109274b4f8572e85cff6342bbfd1ba34be022e8a395d4dbf05ab3f770ed32fc0b0115ddc330fd1702d2cbfbbbad553cef059bc4c45836ff5a58b66a9d58b4197171bde4ef5f8995e4e13f3a8b887b68cc7aa12e7965fb7628ff6fdc3468ba4f9556eeff5ced553b3e84a2b4a8b8b68f198f51fcc6eb90a5f01f31692da99250e5f135fa5919fe89e24087fed58f925c3a691156cb7e28b8fa1d2c9cff40512dd2fb167fadf2e04eef7382c04476e790ae4a3b86fc963850c736d10e3a21ffa4bacc449219e531f8b8772baadbac21a16c5fa6c517cbf5d8d3fd8f2fe5cf255a3c8e7a285758c54588a352f6a11edc51cad2bc2c6e61a738ccb1a4bdfac4040cfa6dd4313e1bbf4f4a7a14754f259110e3ca6cb97f09375423129b280b6e27a44023558983efc310d6f1a51f9f94f21cae73bc94d9659ead5393e010db4f1f25d925dfb086f1a4f)
(br 152
(pk 6 14 0x1b7ec87c11cbeb3adde01236fc6de59b48d8904dc23fd3c5bb9c8833eb4b0c76ebfca53d95144e75efa9ddce238b3358ccae1197)
(br 212
(pk 8 27 0x37617c71a26faa3c624e3fa7e2195e7fb1b56a722cb0e4b5f543aeb4fd2c7f6311bbab131a58b57446be39fa9c4eee1b82c6d5395e3fbacee7785cff427c3f6617fb2e75acf0ef1a9737a9448637d82e8f3bb164f64dd4b5f3ef6e17451faf29289fe189ccb1a25a2c5bf4cca59e3561e2eb2468cc825c36f12af899b71aa3515ba4cb2a90afa6b709b35662425352dec406aaa17ea81e237171342450ee95e37d5637138a65afe87318530e87594eb70ce52c83a60973b754f48511686290113ae8ab7e8beba57a6b386529f10d2f49c331aedfa612cbe86c6a7b0b25ba2743ab46a4f9bce5c31ea5a2f8e69a1ec4335b93f29491bc2e57)
(pk 9 31 0x2aa1bc2cfcaa8b2ef277975648938dc51727961ba93eca6fc239f93f7dbfddd1663a37291fcbeeb5fedc57530da27f566663424a382e450da577c6caa468e85759e175de352e28eaf18351d06d4e866317636fdb70b605cfffd15eb7374977ff623524b1433ee593843492f94f0dc93f309152e2b82d4a139ad7e779cee54cb713808a17fa2e82d5246ff7358462ba8e398497ff615f6e0bae67fba1b9383300e6893fed3ad0dd2f1215c474da0d52c2ad8f9bd3d70d1ab10aee051de7316b3d09309147845dc97ba3f62b6e55839eb71aeda8cd6ffa0ba47177e759d66f965fa9b394c75df947434753e2af16116f6ea3d621f611dfacdd967775a874575b8c3552e8dd3d0f9678b6775f8ae526ed9d2439ca7174dd6dba2808c74905cdbcb299fa5710d15b7198afc30098f62e4c753c926e809a97e55b75be5c31c171b467fe86a02a6bacfa8b8ae2995c461ccfa9424c36078b6a688ca6c553a3d2e46fc6dbcfcb277455389268d21b8549a8f27065d6738b3c2ac69f803e55657424315594cae463349bba27e2bb749a678454c67b74fe6e84de709a03142b930ae15d1e4ddb88febbf4b8baf2c767d561f157bbd6fb42446015f8cf772fe5)))))
(br 123
(pk 8 32 0x11077238fb7a319feacedbbdd14be3143a9a963e10b94ec63409179ccb8b38d62112611659ebf13ace4fb7a4a1519c4d38d4d2058b7389e384d4bec4aca6e08a9b1f2f11a3a435f8046758b1633c1924a344e7637535cf4ca64f17b74068ea34023dfcd9cb3916249b54f9cf7c5bdec969032ee7389eebc6a008abfd29299488bb166823cbfb2c4f796153be9a13b18027f29b8d7f646ddef6515a5fe92e9a116846ff62fef54ce313db09945c927ee537b4db6fb4597)
(br 118
(br 139
(pk 8 25 0x768ac37378a94a121bcd936522dcf928563e15d660d1bc8a1c22af1bc8bfebdc943f94eec9df551dc12b68cc6705b0b2492431a9de056d8feb14b0fafce5db2e05817645e96ab5f88ab7bb02ffd22f429bd22f55309988a466e2b26d5622e96adbea2b1ba919a5ed78a4fe4b724bdb30b6e5c72b3634c2f293fd015f228dd876e0bc732cf5fc300ab6985673fe8015211e1d62ebbf8b653fa82abe57)
(pk 9 25 0x6e8bdb6a782e7b9b5628d5fbb5e5646e6f0f56537617c652437b994069802ab2597002db235f33e978f0bc033f06b567f0dcbec2494bb125d86fc25d39b1a9c69fa3ca763645301654b4f5be9a2dc6aa2e9fa5c9e05e319b0312f1f02efced7a878d56de2dac9849f4d1e5f7591c5591633dda66979cacb6d2e4e6e8a9ee56dba34ef05ac57e971fd3e45b69246a433ca9b846fb2651514fca7788dba1b2d07c3626b262653717e6eb24f0472805b6be722adbcdd5f1bacb0bcbad670a8df7f3ac2b5b23cde360da4bb40110dc12665f2acbc37ed5f889269a47aac2f3f26db62f2b30967e74ba324a3f8dc4bda0fd5bdcf3148d21cfc45b25b2b462de46e50ec462f464e5b6f75fa7fe8f2bf05d2d4580b8b4db2a28cc36afc04015f6d85eab5fa7e01734c96520170d0f62278d49257))
(br 106
(pk 6 19 0x14d1146bcb25bc76f8cbadd6dc5767c00e5438cc174b17b6c459f0acae37fdbbac5feafcbef729)
(br 117
(br 157
(pk 5 14 0x7713c6eb2c27186cde0ba3ce4eddd748105d4d2bcef31888bc2f6f13c6f5649)
(br 143
(pk 8 32 0x212f2c2ab17cdda10090d4f2645f2bd6886d78df6d0069c8fb51bc6e433bc7d6776bdcdeb56c4588ae91e45436b137d34b10034d6f9737a8f056acdec691b2e67dd6e31dfb4b6a35f6a7a3d2ea6e93b52e94d44bbcad58b029decf9dc875a3ba52f58d0abde0bace4df69c899b1a61639f3794f56c26aa6a9c537536331ea2347a1297284952151d592f82e8d4522056ba3745ab4d86e678b6a61deacabd2f7a29fd7f53c3bae8df7a4de3916120f515f237c784fa68872e56af91a5da71bfec1bd68da5f2f12e866a91bf3163375afcc74aa6971780e51dc2b2ff54439b6eaea29163ccb09539157cc25e2d9db2e8e82d5acd6086b2091192e6ad993af30caf6eac50c43ed1bb25f28ae5f4f4a127c1753df62f7bc7d645f19ea653c53703756a6c34d49)
(pk 9 42 0x1184262f902bde2f5658b56c24cab4618c9ccb82e0bc8d251b4c59c5743a8da6e042b93d4e11ea837a41f15067a99b25d5e58ae837c5588146e734c4f5f95a024b85d4e4388c457f53c2408d0ead0939539d955399b469287c921956c1dcb84693d6309d9a8575f92bedccac44cc3a1227a6c455b5fc1746924adee02c8e8b857badb9ba4308b1792e7d0edb759866353c46ad05af9664e48768b8ad5655a8be95ea33cae1171555467cae5f75ccfa90bfdc43ada34d37f2ac4f5fea876622bd4f0818d5e7e2907bbb328c4172939db8de5fa7328cd5b0db6ca7d9ce443960d99e56a8e0b86767cbc2b22559695643dd2acc43d42f75e566b43b8bac4bf1a14e8629dd29c3d58ac46fc655895e6c8d15c04ab0f8bd45c96170be348d9b1d72b0afcc97d4e65016f5d19f3797e8b8ace8e75ef77580798667e3237e2cc6c2a72e0dba6730e529e8d4922b2bf6bb81f37cb8cf8f)))
(br 112
(br 103
(pk 8 25 0x2924bd4f2199244ef4747f2359b44f5f847a6932e2efb0085719a7be0f13c56f7cbe711dfe945afd2405771fc7c1e38d6e2e4126091fd2d7e6339eb33ca658b02c689649c1ef202f3862e5356e4c88e669163f82b8fb18195f3cffa94bf11cc6015f1bdf9a3ea6ab37fa76a646733634e70c9da92c91fd841f776ddea73873e4860113c4eaccc64cb6fb5fe8ae0539d7d8b7bdd78f21fff5c618c7e295af711c6d7d8bcc696c9469c607e5f3b6cf03fce8d00a56f076470dfb5f6c2ff514962b9faff5f66346a9ef2c9e73bb3ba29166fb1)
(pk 8 23 0x225e7db6cc6c2f2378affa45bf1f737da46808d39f2b26c5f45c155d7c67392edc01521595c471bc1f8a0091c6a8d6106d2445815622c5bf163fd1bf24a67c56ff57ea6b6ef22a159bdef76ac43edb719fe85457251a9c88b6dc0af2ed38eb312c5eff6299f0b7b88b6cde4aacde79c2b22912710e36bf615662be97e8232c45b0bc854e311d1a4f451f6fa2e33a1ca4bedb8158496ba351bec40b8a8172b9c9157f1a15c458157ec25f2913fc856ff5f627615f89e8dad17dfe8ae92088db164cbca1be30c25797a3a44c652028b68adb6abb584acdb0bbe7eaf795e22c0aebbec2b29d5e4f62c290149efb96497687d158496af3537457624777))
(pk 9 33 0x5d0db1631668545b59c894ab54e4753dee972af7a1a462474ba6daaa75f83489742add3b5323e2956beeefb739c60125cf5ef8c4a66e2c67a6ddd5b4bd3229df29bbd63b87c36560d89b238eca3c640b08cd624afd1dd5e3d7cb30c68475b4ef4ba2ca694abc58da3f5c611df195e7c79ac65e70d1d3514cafec9653d8cef4d94cbc1ffb19831eaddd4e3e0f979121d48ef14e3db1babaf8d4fdc1f4244ceea1fc8ee18b868d19e40bad6a78dce8f5893e971dc3f85ef29e3b28d5f79f0feb1199de4a8acd08bbd788e3f42eded36e8b462cfa9de4a46ebbaea35ee021dfb3c03df65789a527bcac5d8f77655e7d928c8bbee0c8052ee73f45496bede5f8adcb6e5f80b8ad56537e98dbc6a3beeb25dba46631e506f2bd2cab131a6c66cd27f1c55e967cfd7af6dc54dd52eec5df707dc97cae0aecd6f657d9747aa3dd6fa9b82ce3ebf0435b03d6e7e89c0259f6d21b3ef71bc54363715ce36f49f46ac492352545653973ffa005be9a08afc7d5a3f855ee9773a28ef8402f8d4d38d4c6e4f)))))))
(br 160
(br 126
(br 139
(pk 7 23 0x25eaad6cd425ddbea0b270aa5f34a8969473e44b52b95e6386b140e21fb84e02334d2fa4e27f601ca4469445d23701dee524be7c95e4e65f9b03219c3e8eb0ab1972bdf6c589aeedee732546959148cfaf39b3e11add83ce73c6f2b59a5ebd6a19159f42acd776524af7a6693c8bc899f032281ceb2b39d49e52857acc270129d8d9)
(pk 9 32 0xb6148135e118e938fed2779a7ac43b15662f0bdef4581f1136feab769290695e56694fcd4668bc9df431d3e532c2aad4fae72dd8b0585ba4e3a64f80e7b8a83b1bcb292bd3667b9cdb154a61b42c9c67147c2a180d434aa409a459271f8e86d4a4fcc7511f7bdcecd054038fb36993ff72f881e18a915b5cb59ce71ad7a49928b103deeeecd34c8509cd1d2c8134eda8b151ae96f2de36d8ac4dfeeb7ba7f191338b98b856f712ddd6b9fcf498b8e31f2f07c4e8af74755a5ba7e5f086973ef8ccf82e7a6d978ac7a53476b32b81c0cb771393f01f49025729cdbdd1d19c564123b97acada69227331d563d1a49f96ef6a9a3bec0d2e21886d702c9c1f2f1de585ea43381851e7e62fba2e05ab52ca2d474d855188ae3412cb6916f1443c59ebc6c1edaddd8b655cbd329b98d4a62a00f4b16339bc6eb15f1d1a357705acb4b57ee0371cac1b50cd715bdeacd1aa2ec40a8f4be9b15ea963644be44c4aab4f4868bfefb2381a7d568dc6d5135dee2daaa5f11cc30f54e3bcc4a5f63be5ce36a8864de42d270ae5e8d01))
(br 132
(pk 8 26 0xa602ca3a3b4c0ad277271315dd607bce267765511b55128e89a97527785501c1e95bfc973f3ca045f58b0bf60589d6786e38f0aa2598e89856a4a3b428fd2ffd91d0f564f7d880c8d3f3fd3c627f8522c3777945815678562a9648e0b4b8d017f189d1ae0969451be399b5aa265d1cc739b6f515da074fc89a2e05f594c8e294bcb29bf4b2ff2b3acae13ac949cd44737be7e538913c28fd0f44713bfdfbbf1649f73a2fb86c77ed30a071163529cfdfe13a55047a2c068a9ff969258953fbfa2295359e08e0a0b2b27f9c2a80e33afc16152cf13428ad646a2505015dda497fe4b9fabc651c4a0677c69ee4c7c74e24bc050ba0affa2c06432cf3cbdd45df1bfd21bde272cfb26846d5f07a2ab1d1d17c991)
(br 162
(pk 8 26 0x15627029dd6ac713135eed54b0667543626aac864ee75596d21859d63626b544fe31092f86d6bf18afdc6bbbc2a5fcb258ac977e4b26a5d48f47708ff194c49649427a6fd0af49567ed103d590a9debf9497c6f4def5168d1491cc413c50382b0f8f44ff67d8edee2b0ec9dffb736e5f0f44b562b9f9121f5fc6d614fa96a6a2c1ee84166aa1862768f25ae8818d0db65a44e03a7f364fc7239351b3c81717516d09329fb0a1bc6db53d2f87a052adce7789bfd44c3259a9b5ce7d27eafe3129918e3352f86d0b29a7e5f5b46226c293f458954a19ce2f9afd89b35fee27fd)
(br 102
(br 180
(pk 7 26 0xe72dac7f8c1e9cd4e06bad36ba08f169b7ba9cee860f5d73f2d47a054c5dae2362c060f67e21f39552f15fc65b7ecbf5663d170bd47c836d662facf1320a9b0a930e33f8e64f6e510f43f89fe37fb123ad3f66aee9288767c6c58876d1e97eade545db7ff1ae278bd4589d1ed2031890ebaa6ab962f974569b1fdf45f2ebf4367b9def46bca8b76a3a3f967d9)
(br 86
(pk 7 24 0x29c6904804011a141ad51e89a14d1cdbe90ad2278011efd97d8e368434fb494ab37048df3475b5215ef6556dc4f4f658718f52c4f63e84975625b8ec804ee34ca428ed55c2a3c458980ed31ab2409679ae36aacbca6161efb42cb1b5a5fe80456fb1f29b2af9)
(br 204
(pk 8 25 0x11fc7183daba6c584d1bb54e329cddf8e38d09def127eb6e5f95ca7da55e38d7a20f4817726f483d267b81c6dfb25fd44476915d65ffd61578ea61556512d76dd85516c580548bfc70b0fd9b1de074d7a8b359de52b5758dadbcb354772fe8f5ffaba68e7d43834a54ea6c5a3ca2025f09bee310557fa9bdb97e62c7ae68d2fd446beadeebfcb4b88d71fc73f17f4dee36b4acb6e2b805456a3106da636793e155ee604f7bf6b956ef058579663933b)
(pk 9 36 0x1786b932dbb29059de71b2a82e95db77d89e9faae8b3f5a5120fd11b53e0fd6635c9fed14a099615456b5d6785b55a890aa6095164f86b6e3e955214fb4082b87a3e71b6ed502ac967a8b4482c6d8e92c1fab3f87e89e5177d89ec96cca12db9faacc40f0d71e8b13d1163fda03f454c9a3b0f5fe2f4bd58e8edb9fad29fa62eacd4556e39655c749542f59fa129a8bb99fadbcb1a9dda5453f3ea259a15598ad3176385672d45e4072913cc08acc0768b3af1def1f09f8f87b2eaca2fec4598eab028cf2e154eed021176d27a22ce33f86dc285eb3c9551d68e29d91ae75cb178ac7a179028eb169ea5d8e15556bf0a65857ab5b58b13c2aafdf63d15d16794aa258f4fe02f6877d17fed2470632c29904b248e178fa8bcb258ae7f7faf8c7a55cfc23e925fb40c05011de8eaacb3c4e2bafd8b179048ac9926056475173f5fe913e4140559eed20908fa4f3fe9f92e886e7d88e2f1be7fa9f1eab32fa583df7262cf3f8e6964d93c18bf692db7c824c0a7fb4287f154263a3cb1fdd6a6133989ae30ec97d744278b690dfff0d568e771bb489a64bc97640c5f42157b4537ba7a35b6bde03ab362ddaff59412017dc2c2b5112cc9e3b61564a14162f736df1cddb3fbf8d))))
(br 174
(pk 7 19 0xe34ba27fabe8912e6ec815f184f2380297f67fa4e3f4acf8ffc2b510fff64c735173a297c4cecbf5d288a745ffa4d8ace68bea9dc56f7390125ff8ee47342686fec8f194cfde71ccee3bc4828992fe25640ae32ca5819125fb500574b54b9f964061fddcba5f38d3f15fc7e43d)
(br 180
(pk 8 28 0x3ac87fed14b5551d31f6e7955af9fe818f356b3d365175a8f451f3f192c6d62d8e8e90f9cf23f93f7187a22ffcf70525ed817ddd2f6fc87a59effc1e568b652775b52ef8dda9fa8b0adb1de7c64eba4b9fcbe974c96f8d4ef5147ca5b6dee8afa11e3f15f18556b02b6dda73893e379acc8e863feb6ef8f48bad2f2fd0a6313b31e5c7a7e90c3fea83daab16eb1dc5eba1fcadce5f07bfe63e96dc8e3c82bde35cfe1e89c976d059de368adfe83d718e7b602c74f34515f617ce3f235c872c7f7d8da6f8367b6ea28a3c622dcef78fe68e5d1f21e140573e91fe3686d23cb614677fa793f8d7fb5113db69928b59f646dd6793)
(pk 9 36 0x399f8dd14c08165b29b9b25d6003e7eeeaf5ad5b29d91d89c2d96964159a4fc5545db7738af19c94aad0d59a8b4f59544e3b17b9e88860302b9c9f76a3593fdbe851e13e576dd1fee36def3f595d2991c21a94f56a0501a3d094d89d8b10e9bf49f807649e28cf50489f5589ebbad5d73f479c628b26d10ab2a88e2f5b44f3f5ceacd325f9310ffc26432fc4801e369c60302ad6b395e5f6395cb51ea5d092e8ecd74d89c232b588e5ac8c14b71e89def3bb3e0f62bcadaed3f45b0bc1c7598296afc868b64b59701d32ce9136051e8ed2eed614678c5a5444f1227ca45e2767c5b55b9c9b4347bad6d4ba8ff8a43da2e5fbdc769b139ae8f6967cefb706257398e5ddef1de6c9ba2e5f2fddda6d56735d7ba5cc71ecfca23b0ae3b1ba9cd9373f0ec7a22ca2e5dce738193c7c055308e3d26e254405724b67b8c9768e353f5ce27fb)))))))
(br 170
(br 162
(br 164
(pk 7 20 0x145fe9b7b682e9a3b615365f6ecfc1e931e67e21a513267fca2c735da5f423a60f4ac5f2b9a115cd57d52516a87aba615115dfa26c433b718da05db4e6c86ea71213f4e6abba3cfd5357f2fb16269cb7ad247)
(pk 9 22 0x4b0f5492e1cc36d19e1de5b0b0e9744ae1f58ec4b1e9580a7ed94d856a6e1c69853f98457a4299b1dc48165347a8d0392d45b991b47f34753a9adb82d373f1bb2c5714d31bb0aa9b1d8adf180e3fc24973adc35fdef4b9a9955c30f52e3b9661556991c82d2e7eac855a2c7e82b1ea7e6aff5c38d0e49fa34d68bff3868483d72269eea6cbafed27ea991cd08765d1352cd2f2dc3137d31d662496897f81405b29f9ce2d3e07a516ae3aca9a27039670a578e340f5c8ee9d2c275366d12251d9dce6899708e0f403d1bf1bca8afe01d74978b5b45f13918940770cdc3b4b536c84eee598917c2da6bb51201e7fb7f13b0b374c9b3962dd697d223cf79b1bbb7550e733576e4de97c647d38be3d0ee592d0f4ca753a69371b3f430772e1ab2d0d569f2552914cd82c9fbfd29d2ea68549547a639327fa4fd25e891ac286c9f219d92d4df73e3a663c4b8c6ddb0a46db49f44fbc46fbc5504796e476bad2cc95aa26896adfc09f4472acdd4c7c7689134b376d7))
(br 157
(br 122
(pk 3 5 0x7c3d239754c8973)
(br 104
(pk 5 13 0xa688923d27daa4bcfc5715bdca2ddc27f223bfd4d)
(br 132
(pk 7 29 0x13171138d840a22de5646794ab46ad5478cd612253459acedc76531d959b1204e68f6da6764481ca60f6c8645159cd268464c29cbc254483aecf1345b0667e66e909c472cf648b6ff597694dcde5944c6789bee4bf59a4ae532b)
(pk 9 30 0x212e6d997c768747cfdab2ef76688db713a9a16eadb161b684be718d65e888ede8948f9fa980f285d224c51971de90057325c7db3614365566523515ffc9f88857a289f205bab708efb33e92974897c57a20569018efac71895e48d922425970aa0b17f22b386c4c07d53af089c684999356240b68e8625c0501b9ace268ea25ef6489e2b4a523f868865fca6a5d0ca5294e2564a676350886c381bcc821a8e553762b31a9db305a124e2f98d12d513dcc89cee1b290f88b238f4128f80de49dfe7d684a5126b8d5b6c2594bcb276d365135679aa6e1344e971562f648f56d5688e26ab3650be88ef8b137bc5bf6a50db090fee7bc5ffe0f4ac2075dd2cfccdb215f58874a332ed67c89237fa7e4b9d8ac0b5d11d5a26b0ac86f544ba4a23b97f2bad6436ff0f49f868ebd093c4c1e9ebe7eeb135c64be9328bc3d27185d09592eed6911d12eb13d8b7fac97c4fde6a3b8ef444c3baf1a7eff7597ce315f98d))))
(br 122
(pk 7 21 0x7db6f9f478e62b7ea9a1fa57431dd32d22669ada7185710cba876e855cca3fcadadbcfc3f4ba9f2728bb42edfb0d23f151e5d342dbea717855ef2215c8647299b87e8fa7ea6a693e5a3a0113)
(br 153
(br 123
(pk 6 16 0x10ecd8ecfb4be3a9a0f6289a338227745ee7bd931c946736644ebc4f162518b0f44c8d6e8aa2b3b994d2f2321f5117a9ad394d57d93ca76845e6bbdc075f)
(br 119
(pk 8 23 0x97181f14073f1190494db286fb1589e00f29aff0acb53b0a7759354ec88f8a6a59115a3567897a6f32067cb6a8fc2415b6816d54bb471c69672536125f4789d683e5f2f0e47daa8d2708a9c4f96767c4f6e9761e594e9fb5ec292c2ca2abfb26e3cbe2b9ee4da5e5a1215758bc96875d2fb9843914dcfd8e27ad3dc4f8ff2d5ac717934a3b94dfb25932b36382d28f78a87ce6b43525718f7435af7a23c99584cbc3b4b0aa722f457dd1e1839cfe5839d3a1e7e5f977b81bf60380ab3c945e457df0c9fc24224e47958565749)
(pk 8 23 0x574dcb5b47605a1c962f22e613cd484bb9a18a0b43a9e5b16350aaad0cbe1de6feceb718872b1fae69208d34772ea59a1e5cfc639c6dd6151d610a82cbf3f558fd4a499705d96b6b7495406154750f3f178ac4e0389fbd086ff5f535b35b4876a91ca2510dfad52f8d473ca4c9f92456033bbc89b908b4d1389e2b3badb64a6a51dd24575589a5d9748fd0569d7f136a886966bc4dfebe457193fd2878d70c70cbe8f68558ba7e8d39e51fc9f85a97dd960ff2ef21f70cbf2148e87dae6aa5d941d8da12e189b2c8fa722759c38a8d09aee23535b70384c839f9e1b6697ca8675eab4fc4fb86cd8d2510f426b8aa0ff2ff6342a796fb01c6ed8527822ee9f83275edc96438a12cfe5df653e5b685f96b6889780fe97689942e19cc4f2dcd1)))
(br 161
(pk 9 29 0x3b0d10e8e544b49fa569a20b4fd5a3d55511d3e2e8dccfa64fe6c6a491bb47285fd626298ec9f9fa6cb7c4711beaadb34a15fd4443cfd75de58970a1decfb80e5fd8c9b5689fa598b65c3afe4392d4738d3d3ed1289a9360702f0a0320763175a38ba874902ffd29e51fc9a6697f6e653b5469bf4492b0a6394fa42c3965fa533713014a2fc9c6c9652480c944cbc7ee6b2f85eb3e5a3a0135c2aa6d481b92a6c8671a2aae99ae21aace545167ec92afdc054915cb1e8ba398f56b45218ec2a82faea1e8a1d5fca585134e6b58dcfa07329758b1dad68a5e2eb28dd14c9c5bf4370571d44c245ddd8a3934a3927196711cb764bb4d7978526d4aca7d3296c2f77a622aecd893ee1cc4d49598e11721cb74f4f0c05f0e50b167e8da0d2d555cca1d76a7e3916797a9342be6bcb6cd8510f4582d3e3fb6e01ff)
(pk 9 32 0x36e103a57adc8c1ea5f5ad65f35e7d09ec83e75d18a4db4c3abf84b2f3f05508a58f5653fcaa1f7426a5108e5f293f26d340b25f6e7ebdc4d0eb51a681d0d1a2b237fca3e44afa25c97dbd120919eed4d8be942add15e5366fbd26dc4b2e9b9f89b1ed3386ee6a9b86de6d0ec808eba201d950c4f594fd4c7f6ccd73b194ca4da40476a6f7638beee3713c43b2008f4e19108cb8930a7320766c6d0590d85da370ad394da6eb2f84f2995fa8f235ae2680b4bc9486bcdcb117f91c5922ca3674565bad529017f9b38d007435f17d4e76759b9dcdbcfcfb1b91d2c4fc583e83e472daa3b3182e9a8d26c0e6dd83d8e98ed73b8ac86f72133f793477fb913ea652f226a889c0769029f53f5d0ca86a686dbaad3b82ca5aabfa7e05a9a37452944afb48ee519fe109f6613575641dc68f404d1cad2232a1a24d1c6ed0ab338d6d795386ca4c6d982d2e3f8f9a1729bff45e49))))))
(br 175
(br 166
(pk 8 26 0x224396326e5b08544c1ea53fd3570d9423a24bdbd34db8c5dd2545a1568da6ce1223319de228746a3d6b25bf9477484924898d5ace52d46c4594492ad6bf9df36a26b888da8488e9c4dd354d64dcb2de25d17185af4d533670e3746cfc23092cd6468ae64e46bcd847663334753a1c6eb11fd1a3d6ed58d9d12268bbf49b35c8e511c323977bdee1eb754ca77707bfe8a3a9bb31fe8f5bc45a7f39127ecd86e0a13239ae0cf271a1fcdf1bd44fb846bb90fe63ffac237399fac80851c816fdb)
(br 157
(pk 8 26 0x37d16525249dea7a598156b1335c70e8b862ab8246d1bfb328e4a635ac51e73bc4eddeeb23676495ba6be6b0ae76317954c924a0d75a9adeb9c5759e31b936eca260d28e4b2e15c4744888f497288e1ad69a8a5d8d6b2dd1e3d75b6e893bbc8d42be50ef459332fb9092489bdc4723cdac244bc84b5c571ebfc2f68eeb5acdef26bc6a7d568fecaf76cc6e2517b160b1fde4deb58d55a8f656cdee46dd3bd59b7db0e4bdb63f8d5e4deca97113bb75b31bcfc2b9566362d2e3d1ba9d0937a3dba3b75bdd4f29ffea6899dd65129fb6f620f4453f75bddc38d)
(br 180
(pk 3 2 0x1b68bb33b)
(br 161
(br 187
(pk 8 25 0xb14fc953623b6c08250e1d11d7f16d8db364cb53cb52f25928bcc497fe5fca2bab3cb50be5bf40b6cd620223a74ddcba1e83d6553eb5566b924a2e9435722196c4c1b17774679cc1a2d9dd921e8be88a2869ff32219263a2385bbf9d601f5b06d9f7b9cce4a315679d64bfe28e6ebbcbfff94e6cd9eda126db5c5e720211a28bc0af780d926eb78079b174d88edb7bad60d0abf4cc1e9fa0cd8e96a66df5da2cd6116c772c24b17934dac786555d65d4540e9faa24a58859ae8eb6601255b21d745e07446ff565b6e1ab6b588fb7)
(br 201
(pk 7 28 0x14f19ee737ecd9ac769b3932ff8d4a6fbc326dc6369deb267e7e2bd3672d09024a1a06b6e0a06b6e4d2cc2b7c9942d643d648daf76151cbc79a79be6df6d56219dd643d28e36902579b7a7d89b349185bce6ca119755a736112cffc8154598e4d9559ac51c4cbc3bb7eda6cad27f45c7a53727783dff55ac437677a4945db7ee0fe0ba2fa7b975fa6616a921e82c34ee3be563)
(pk 9 36 0xb72cf2940ade8cd2cc014b43974875a8eb764280a3d18cc484edc77a2e499f99f6525424357ab03d194b3086c2deb5d969cfd8b0de8ce7e8b8e0467dbb9d5633df58740fc52eb9db7249ddcafe2385b517eb27f644ca69fbaffcd9f0c0d2d629b716f2caf0bc5b770f584c733256510eda86f161895fd60dd54179998b1b0c65a9aecfc2fe1aac314bbfd10967619a59aebde57bbb9f9efa6c919e1eb9c7719aaa8cb9d9233c35c35fc471513f11cb71e8cf6dac894b607b3fb507a66caeb136ded61d9e4b6bad61e8b7b590a492aa2a81d7760b3ca59f88ebf8922134c62c90d27f192562c67b9c475fd15d70e9bb45c97564649f8f5c93fb21dedc4dc3b38cb44dea2e493bdb60f4876598b4af5ae7e2616ffd64c69ac2ceaa9f5fead284932156b5171dbae7e10a4ff6e242919894d44eeb7cca0ee5b4b39fcb0ab9d361ec0e85171e9f4d1ca1178ed9422eef3f085065670afcaa66b9f467a9ee73917925b6b1450f477960c86854dbf5c3a07b3f18a6b21de18e18f5fe477303d7af11afe2db6dd6b5135174fcb4cf999dc22fb726b2efb8876e98c86b20153db35fd969a8d6c9b1e76e4956e7c497fe53ddb70b306eaa534a4d672395d130f4e6ad8c57f59ff4a2fd)))
(br 141
(pk 5 16 0xe180d89a3aca9a0cbac4db72d29cb19b28bcc6db)
(br 153
(pk 5 17 0xeddea6a326f7bd13958565b696035dd4d9f92c7ab590c96d729)
(br 122
(pk 4 11 0xa74bbdd094d87c2aeb4544d35b7)
(br 133
(pk 5 12 0x1667f4e661e808bc4c6268e2d06b869600d1)
(pk 9 32 0x5fd574d6e9bafd06b8655a6c8a371b3ca52e90a0528e7d9f8eccd45b7329fe89f91897f1ab94071def227b735d4746d11de0b1f0164be3a8e4a1546f0c31718d5ba0760739d10dccfdb92f3621ffa156ea34a226fd0fe537c260a70f08e1a9b148b2edbd8944b135725ac8fdbd68ff5169ac2ada67fa0ddcef3ff4d29b4c8aa759cecff774f27e8c66c039b3526bb8cff70b1dbc4a522d0ad53539ca59a8e37f1cd0d89ae1f1a95a26a5869a8d1e88636e66d9b35b42ac5c2a8551a6f3f5baff4531ed69de074d8172e46fb9fc8a45a6bfd533fd1561568a76eb596ed79ba2d2881cd7537d2c458968daada68623e6bbde188286bf5a2f97b836b1ff47f3174c2a456dcbcdeb90354d97063d64bb9a530a2b2ab69e8d56b704a3d4e4ad518a8854e60d3ebdef76f12e316f588b47a1ba9ab635361798757767e0225dbcd76517bc89a3cd54517d13cf58cf0070067e779cbdcd74dede9d9212ab5626f70c05ba9b17bad1e6ba3407315fc92ab537705bd89dd147f1de776f27e6a020b264fa68e00869e76628f9dba349364c653cb26c73867a7453f56b3dee7943e134ab109d356479b3ee7b8f4054cc696c789)))))))))
(br 180
(br 157
(br 176
(pk 8 33 0x386273bd45ad64a38c05f476179dd655e68e3a67be7c4b2ed5490dad6251f3b80d844a1a24f0c1f4fc06d55af17309ddaa27238f41f11c6cf70dbc37bbe904f4fc89ee1b255b0afa70d2e9f8df073068f70add35c0637dd6c2e188eff76a4ac93fd5696dfb3c235aa0d6eadc6d7679ded36d3e93212668c37af1b38c4d240f53f49976e83d1f30be9a7ac49cf9e8eee3ee2c7d6f593d1fcb6f445592a8f4aaf0de4fa610ba68ef9426db8eedbd108e9ab21eecc11c7db3db1e8edb479dc7ae1a5da5440646f96dc6dfceccc5b6eed794b936589)
(br 122
(pk 6 21 0x379cc19016e6dbed094bbacbfdebc27cfc16a322786ddd6749db2e53e7174776f59c1935c27d91dfddce13f68eee6975adfe47056ab1e868defa34939de24977bb66276971b244db7)
(pk 9 29 0xd71188670daa6b86f9c7f249f41faba2535bcdb9307bee0f6d6a61cf6d1e958eb938a689e2a864256f77156ee25dbe936f12bfa7e2487c1f13615d653955ba77a34c66ba50dad6e188e3d6528b4f406ad70d1a77ecc1e886d76cc9227ab4fa636520ecfc23357754d11db320eb867f10fba2a8e3098158ec2e2ed986d3f0f8f55aab2b30a6315b86266bedc1f4fc9559b28ad7a88eee06c7ce35ea775311c4d1aca49d204c7aa649caacd6636de265c11d15d366f775a1236b74561eab4c76414736992ac89938ac3af45dc192989243119562b474f78d6eb1c166158d7fe73470accf4a21f172ac8e13eccc7a23d28a98322b595665dad1d6dfa512615847f1329b651277db9b31868a9a247d1a2b3b87a4f4fc8d60f47aa19dc07479567f23d75c5cfaad6cc26734eb8ce7d39975d744d987a4f7688eca3b9ba3d6ce7e75e9099cf6e0ad8ec964263d89c580f63a0f49483a10ab576a8b5c2393d8bab516e1b288c2dc21e2d4c4f63a5511eab4fa51d9bb4279447270ddb688e27b863d6301e868e696ad4d1b5458b44d1ac73188dc36ccfe367fe137380c0ac7616cdc5c3e3d2b27e27771868e912b861fc9fb7386c298c926dcff132e4d)))
(br 118
(pk 6 25 0xf56745229d8544f08dfa9fd17669876ed9a195ed50f4d1c494fa428bd5a366465fc9c0a2f4857783db6acb0b42cd6de9a51721c6a99ae3f66c8dff48d238da6f)
(br 141
(pk 5 21 0x3687a75eacc06793bb1a346fb9da44e77b293cdeab2e8fe84b74562f)
(br 126
(pk 2 1 0x9727)
(br 166
(pk 8 28 0x258a6f3a3492464d2cf42595423270aa8a1289cb3cadc7a6d16cdc34b1e86dd2c2846e1a29303dab77289f4fedd0236ac3a9cfaff6ac628d4b6ecfc3e9cd3fd9edc558635b4d6cca1d2cf1370dfeb994251d6147f3eb2b6ed27746cd831ffb4d43a12dd6146d0fe63dbb662cf13a4a36c9b7690f58b652546bfd13acc4863d11370f669b5ad4efd0c1e7d1fedabfad6268990f3fa696d3e89b2ab8d36b28dc2db)
(pk 8 25 0x112ab56b42b683e6d252acef53b2545b1ffd6dd120fb8c66f253bbb0a2d1634d99512ad3b8ce057fa367a9e1477b0a51638c8ef95ba2b667ddbd9071b421b52b2edd5676a69b6ce7e0df3beb4a771a9ec2a24ca289a276cdfe8f41f59db16ddb569b68ec4bf408cee8b4ab5554fd643d8d08c8967c203b5671ada5b924ee2945fab5854a2e628446ad35c232d7bce65789d192dd4eee4493c53d14a355dcba57897d9afead5b5192502d367e3be16b90c92973f0f91bde273b967ab332ae2cb3f393f8a2562e892c96d71b3d954778e51c21dbe4d12c74b8b1739ad585134362c662f5669eb0967a2407b327ed989ad55660d91b171d13d1a3d06c4ea72df5fd5a57b3e154b8f5614fcefa42759c361789c363e7779474d527a34a6e1b22ad14b7768f92eee0fc4edd17))))))
(br 161
(br 169
(pk 8 27 0xcc7a3bb78b117942f249684ef35c02ca6f75a94a0347a6f5aa428b519135d6ed2bdff6b16d64fd4b6916a2ad6a79ae5364a78d9ffe016121b2aac6615e3d00a9e6bd88b71b00c3eb2de19ecc057255da96737bb85b3be93b467b74c1eb74e45a25248adcfbb8681a763bfa381b3e04f3dda358b3a656e38db170ed9f8a0fdac874335d39611ba2a7c0ad667917fc028cd84cf06c644319876b535c03d6b2873e4976796cb2bd4b726595fead1a92495e8e4d67319fda1993e019665ac93a41e9dd2cc5b30c6e0127d5e503fae7e0b496ef35e990d4f588cc9cdb251993dc3)
(pk 8 24 0x42399aa699dc9255ecdcc8e423a7e954a1b4ab5b3129a42c6cf35d9ac06e65bc9239bff28a443d99cdcc9ae9f1b602d08da3facc74070d0d085aef0c0f7861cbb8597895c36959e693718501559aeff3e9385ab1690b4dd56a2e50b35a1d39b1d9f2195ee1a7e776ecb10d8535cc2cb35fc92ad27d951d178dffd348377a4e35ad34b19f96ca718d4decd6b524b865e0dbdce6eedc31381cd3f57fa26fd007568f45d0d5173904a3d43517529625491bd5aa10d7a1dfcad10d4956decfb9901b2b4a2a3aa783d49dd31ca7862e97997fc24a559e1634e7e7353c4cbe04b76728e9ddb65be1b6b4a17f9affe94c9c6de93706db6f2e1924e5febf4cc4f))
(br 164
(pk 9 30 0x128ad1a4f8f5159a1b537af0c5bc2b6f71cc2dfdd62d81e9375a2b358eed284af6eaaa3b0dea9c94f5d16b6f7af30bb8b6dd3916e9043c2b8ec985ee0a44f913cfb133e76ce7137db08f186dbd7f8df6cdb6d27db16350d871b5da69b7a5092e4c9775c254e35d0935fee135213ff6f12c48deeb05b6d8e278d447065847ff253297dc50fefb72251dedf669a168c5096aa9c5b75a3d2e8ae2e0f4d753669cbdce33791c2b2621c3a610d47aa45312d3621cc75bb5bd7d939745a692b86d08fe8d029751237b1de5df29f6897d4fc731fdd6d502b1ce4ff3b589dc3e06a5e7e11d5e32d34dd843bf9b2d2dbdb9143348fa5d626528f568ac077bb79a52886e663beb0a6ce244369453bd4f3af6d9e3f8b1722b8cdf643c6e738c3ea6ffca591dee60a66ae8ad29a1b7bb48bfe27b672fd)
(br 176
(pk 0 0 0x0)
(br 122
(pk 6 23 0x6bd17d9ad46bb9485297faab28e368d7778cedd1f2553048552051d058fe3325a8b89ad69f8fe7d7fade43)
(br 162
(pk 8 29 0x6e534c4b4471306d11dae26a5c23c251a11ffaa7a900788dba03bfd1d8dd4f3310ed3b22d6ff54f315373284a5c6e6f3efd82398cb70c373e8cc4d13614470c4a6d57ec9c0b19a354f63bec4efe0f48a63aa40ea9a2d899423b5901da153e9c24b55bac2fdb3eb590d2c3121d9454bafea78f29e0b2501ae6473ea5b868abf8ec6ea6567b94cac6614c344d131e8adeed53effa8f01cde27336295eba06a5e1584766f1bb285ba875ccbb4168f2b5fc6fd52eb864318a5c4e3301ddc13d34cdff7484aa2711c056cc8cf5347a3fb1fec5a8490d14ff7dc6ea6e18ee2431db8fa355da19ae8b40716d6b6dffd5aa1867d63ddef6ddf62d9f7fd534a37cb866a41e9588f5d493adf7a46f7753a5a28c4e73f)
(pk 8 33 0x59611dfcbfc8d9f8ef45c3ec71991a7f1cc9947367c329c7a7d1c3fba69ae5170f54d63bc8cdc37fa531c1ed176cd24778ac7f46bfd6f0943777a5c36ed5ad4ec23b37a294b4d35e595b3393e974476144d3f51746d590c535a171735c6aa2ea7b24f6cd94623763f9ca5c13ec92634a2f3f63b87f644a8e7e8ec4cc2b787a0920628f458ddd34e5c353c867746b0aca89517538ec9c6d14c311efdb6ec28cceed55384f2b396934f0d9495e567aacbaff960b)))))))))))
(br 95
(br 165
(br 126
(br 141
(pk 8 31 0x170d8b68d6186b76691a322b7ba3cc74af231bc9090bf28f9579f539a50e3127ac427e3962c701156048479f3db1d197da98af0909618f18d846a0b91961adde801694f8cd0963a9dbd4396e4ddc56dfcad8718a9c9c7743a9f24cd79ad97f25ebd4ebf89a236aa129b0f80c95846718a3acd56d55068bd4c69cab689d9f4641947bc92bdd5b1580bed565f7e85e3f7289f15d60daee7155a582cc62f06c3b2bf49eca17d911ecac67844991fbae706ed477f76487e8a5fdb0224cad0913b6c62dd776b5607942cfb559a5f555d68aad8a8d3374d)
(br 139
(pk 8 20 0x5645e4b7538046a117d9940de108f2c745a7af33cacca5fa42f1b3e5949eeadb54a52e888f6a95bc80c367cb08cdbdca6acf715ad7fd289476c02ab0aa280cc451700d16547406ab4a15b2e4844ce056f1b6d8ee72353213cd8a38083e1fe166e93d7d5b2562f24aeeca51f4c00d30c4ff69e5004ac05e52f1942d32330be599488452dc3469fc51c62a49762115b4a49f516332da1696b1ab38601516935ff)
(pk 9 41 0xa26ea3416f22613c9cd7bdded6ab10d44fb6654fd8e528d0da4f7dac47f5a88a654d3629a7e0b4eb548d9a02515b8529b2be996ec0d64a27bddef19e024d99dc134d134e8b50e848d43694777ac47f6482e8d3888b745e27ff1dc46ac524fb28df43a5b95871dd1ec9e4797a6d56db28b9b3d4582f13a9cbeee1f5359f1293f242f13c1755db427ff07c8a99872cc628c79362b2fb8804a62d0a355ea33d4f867e27e5b80bdec9117329694bfe5212255101a694d09b50fc0c7c697f272ac01a22335e8d653112e7c975b3de4c53011b45bd5a7e4e9b3d458cc0bc20c69c6a3cc9532655b2fbac42fc6cb06df5b95a992365b2d375e468acfe178c55a2b4e888fecf9095f4db554ee25fc5b988b6de8bc601ec5bdc01a6d107cd7fffd2fe4254dc3468c49f0ee9ca5dc75ce32947a9f3e1f853db77c213e9a5393a1cff5289ab6066499f47b24cb4dba33dbc63891ff70c960600afad44d0e52db3dc50044693caf569c40b2f62c60e938eb95d1728bd126e987f1bb963b85cab228a63d229ab6808625eb51589dba7b6915)))
(br 175
(pk 8 22 0x1ba08fbb12b15554eff4b21a7466db3882e636dd3f1de454514478700dfa1b5aa623bf99127084dc41bfe67e3fd3bbbce29d4ffcdb638899ddfe87acfcdb989fe87dd36ec672c1334dce26cb2cb711cf8e24676151c05bfe1c0b77ab659e2d198db4f3cd3f1267a0b6318c47865e29e7151c6fad47f79811bfdcb4c633f14f43b13ced96e29ffaee264994e24476e8088fddfb32bdcaf6e9942d57b6d5a50edca314ad24d301945911790251cef4b56a9d0eb749c48cafd2bd12a7e61159e1511ee1b6e4595dc9e846b6cf80c23fe6dcc4f33528edb755a4955a28554cec65db9e7f1b909a89e6ad7ea59b784b754fec779faec20ea3a31016daf55356a5924f38902d679bb3f5177c67701a9)
(br 98
(br 210
(pk 9 31 0xf319f00f3dc6e5704b75621532edccfd17007d3422efd19586e4f33f4f74c16fc64c8d1c416a75372ac4fd5b8f6b3c7729cffc8a6c7690f9cbf7fcf8f86db14a3689f1a9ec62238d5b49449e9f97f0938916f44cbf369029d3182cb3c71ff467efcec8d2b109dda79468b830e8fc7b708c56fd28b2f0c7f91a9ca4163331a12e19c69a2991db197fd1b53ae19fa3f48c5671b7404015f91d2b115eaff53396ebd83e6ed5bfdf6331b4c7636d19f30f2a9bb4a74a84afedea1ca5c30678d32d17eb8251e29c6805a5c3267fbf653db19635ec4f08c76db82cc6a7fc61d9e66eadba13d7f45c9b4ebfd0e0b55bec4f2931afe9b5a2fd44af1d82d62619c7e37049cb48da2647949fbb736e022be6c7ff9a2ef5eab089feab116da3e6c4d7f11afffd1453ec74389803fd78ed5a7fd1770c168d5894a6c8fdb805a774dd06ffc67c6ee368322d0554691bfd227c7b75684da770d624785a754f1aa26e090aadb01df8dae252619febf4660595e47edc06da1c6f6f8dfeacf36efab1a18b13f4e5eccdcabf56da4619a97e44b738c77e185636318a9294fa691a4f1dc5684a9d36bf7c67e89ecff91fade98c4ff36dd5647)
(br 217
(br 111
(pk 8 22 0xa6df91844bcc67c7a4e233dc1205c74a54e06d58a791988e22f7bbf4ff65188ec6bb711a4628bdfefcff4bc61ede3c1b74afd6249319297f56eeca5b77919dbd0c827c7afddcca27b6ec77ba3a52fb5882c44924355da8875345e27b03d5a4613c87a2e52ad47c6a1d7049fa8e8cf38bd8189197b35a44d56cc08ece2b131b6efb21db73f6fd56b707b2d873f46d92b03dd863e411fc63611be3f715ec33e3b11871e4788ffd3bb13d6798cb1fb27)
(pk 9 36 0xbf319ecc305c695ea70d77aee13f0ce35887e497b89a8b94bad1e297e8f6940230e6c3dbedc3a6f74389e7ebac4d55a1247124ee9b7d89af766929d75171a94faf004923170d092531aac03e9a092fd1dbd8cc022f18a35f188e235de986b561b69a3023764c272bc86b1284eb86dee35254d94faf2c58dc3721100a9e2f4f466604a3bec16636911f6c0f80975b553d538c5f1bba8b9faf158a9ae70daac4ff211cf62a657c7b714cbfd21b6a82db68ff3769e7ceb128581e7ea9aeb7bbc9244ffd0046ec7c7942ce4290b1bef74a27aac7e8fd495177c6dbbf07e9a7af534c12337bb6d569b30c1644154478636c8b86497fae3299bd0b292553de7623f54d15124b72529fbbac3627a35feb2857c9fe97e944f7c68f73edffcff4877bbd89efb01acf02ff8c863338b6c365792698c66195fa4bf27a9c214f78f29915885446523121c1627d34ca3fda6a369e02fb23e6ca6bd9a68bb6f3f))
(br 196
(pk 8 26 0x656300b8b87ca60bffd2b4858ebfdebf09467cb4431bcf2f938c4c470f69adeeff1306cf25f8fe5a2a65b69a51671a9d1e9b13e2e1391c89a4bf4a6a5ffd8048ef3f0abfd3f4cbfe5b61cffa251f10d4ef1f1e7e8894a1c2a4a72cfa9bfdb71ec09f27c67eadc6054586b9fd203077453f618fd7c6d247d10d401ca2b7b01986695b83585fc3fc6f77fa0330d458d5e4fdf37d83f15bfd630c6f626bf6ddf1a3c36fb7bbc48f1a28adc6a23ed9e8e7e9dc4d4d6532d699f37c77f5e633dfe651f27991c6a51df7c30bfa2fd4fccfe908937917f451ff194ca5473fc7c17d1633b68b88e7fd340677034db3ddc2b52f8c763493d36ea6c73e48d63b3b94b76894f1e5fb7a3e79ff08f8e9f8fd1dcd68ba9af67fa43b0cfd7953534eedd15b3e03f149)
(pk 8 32 0x77303d9423f130c462f651893f0cab703cb77586e89dcf7cf9c8b765ff0193f6db8c8f1268ef47fe7ccffe9fe9319fd5f8cf8da6b61af38f8e356236bdc2a333182dfe229f8ae1c87a2e112384f09e86ca238472b08e455a497ba6ca17b1d70e2b6dc9f5888e8f6dbcd81ef8f74252789fc3bfce318b74446663257d4c38d5886c06fffe300b74af198898665f33e327a6b4da3c65f8f9c5be874790decff260fa35a6c4c8e12fffb9ffc33cedd338617ff9476d9ed8e9b4fd5a2cf4244d2447657986762a7386c64dd589f4d))))
(br 196
(br 77
(pk 8 33 0xf246f738805daff536fd7d936f51d6e8ce77638ff44cc34faaa71009b77ec78b61b227248f137ded9ee167c64f1584df6a3a4db69726ea24560b5269a69a49492dd3b94cfcd28931814e43e77639a7e319d4d05a7f9416c98fd89474e487dd19d920311c4f29534575b3e3651db74029b1589e0fe3ce37d94bfd6f53d0aa9a8a0b69cf8c93c8a2d2463e050abb44d1a44e2ff4024cf7eb6816b693e5e780ebde3c2fa78868f278ca6713c044a1f1da6c23967e5fa8ab6872845a57a8bbb40249ea400761d7669136f5dabd42aad248fdca1a144f35548fdad92c7d3f43a3cacca65269f9ca28ecaf13d7aa1f6e69ddff)
(pk 9 35 0x16f4d599e046ae186c190316d9f05c164a7249295176547bb92fcb3ef7be31389e0ceeef3bd668bca117eeba497e08ee5f1e39c74c72f5e2a3b98f968b98fb625798912d2911285c05e52927d1e4a0b917329ce48c9acd8b9ebdb6eff44fbf47bf309b1dbdbb50eee7e97652dbbfd1efcc06a6d3b9c1a895ce35648cedb898f2592e39e42e2572e1863bf493cef4bf31b9d8f9463ed094c6db8f5bd106c79bfd8fa20367d954e286a2de894fdd811eca6cb28ba9a922231afcada698ffe80b9af792e8b92449cf99f534d54f9497b636f2ca6d3f253019f80a7faf3396e9dd45d8bc767d1e9e994091ee984496737e13fcc458bc01394471540549c905b3e9e1131f0cc75fb8c517ca22f32ee7e65f782f23b6117ce09d154ddb568d57ab25ce2f22dfb86dd5338c6ec9206510be906cf21df868532a48926a51dbd70d4f3bcc338d6d2fc0423b6112f32493e46913e11a1d35aaa767cf6873f4a23429dbb27bf6dce238a915986a7adb2cc70b8e34be72897fa4560170dbd63bcce53f67c2aa6bbff))
(pk 9 34 0x21df8165fb4d3a2a5ffa69c95fd4cc67f919361726cc4f17fa5e11d170dbf4d4e0bb997bdecbf517e18ff517bf18a3aab43a51de70e3dacf0b5fea9c5e8a0279bdd14e4029f8a976532b58fe33fd535173d93c533e3ca1fbc48c47d3268079f1a5169428e7d78327c7ee9b4f57fab1169e8095a8cee1b7af7638d5624a6318a1cf6f3e6a713c061545517271f1b9538b6a798c2a22f713a3ca7f3238f373a9ba76c21affe3dd31cac8bb72fd2caf05c62f216d297f0e636e88b6dd65baac27818db23c7887d52b31dcc8050e3119cc60bb7a8f79cf857b3ef69b01a1c5661cfcf5e22ed34cabff4a77c67bf336d3ff16dddca710e596782d4f3db8613c6705c3827b548d171882e6329e11912f1ec16ffdd24e474ff4ce022fd0c4e3151743d58622370d0e430089d86658a1383484c7bbb4fde2f758a2a1c87230557b13fcc8f492d4f665f343bb9764bdd303f6f445b9b6a31e47fb98108f4cab7981842942154589)))))
(br 160
(br 126
(pk 9 39 0x12c5e5f6aa32acd56cf85b67e998badbc56b0afde13c7e4bf74acd4509e2f7bd176f45b8d84fc8f63127099cc362b456aad627c708e11c9e2b13818e26a13d489979451a85528f3f09cf7b607c76272f13db7445308e6222e53f5eb584f8aeb6d8f5aa272fbc84f7b00e7e52a28613cdb774245eab00a6c7b8a2b3dc9a9c7945c56a6338c4a40627f39562788d5b059ae012651d19ef7bec03a2e6043f5ad442bc2b6d9f73a7fa40169bc81a88564ed43bd58989e2b35c6fb0a7b79223dc9bc8c59f696f43ee775ad4062a1588df41b39804f6c711a6784e26452c4d0acbc1a15969ebc04358a0364c89184f0ba4224f84e5a5ff7348ac165f9b2b56d1358e7791b369647489866059f450afd856a411c6e982711963e31c9cd527dbd0fc02524e88e21581f38274d87c46f60b56d9f5ad8e968a03532dd28eba3e40d928ac8a98078e0538bc9de0b297bd5bf45219c9e2bff)
(br 119
(br 141
(pk 8 22 0x1f933ec77b5c5ef4722487ee5fc697f2cf725bdecd38bb58f7e532fbf8d72ed7edbe947353257267d631426537794735d7e25436f5ce17c347e8a72b5011282c7b8d134bb2b046bf826bddc54e21b5fe36a8066219fda5f8ebcb7b4a01c515ad49e12e98f8d92a9b7c03fb4a1f1165f91b7af785fce5f82a29476497e56b10fc36b5490d73b6994cfe605ee58e2d2b1c4cc4846be75e53e712e4b7a8ab50fdac87393ae5f7762a4388dd6aabe353b54be2f5a9ed8535d6b0a91)
(br 104
(pk 3 5 0x4c3eb71594af5)
(br 122
(pk 0 0 0x0)
(br 195
(pk 5 15 0x27cfc224c4e4b2312e494ef617ff86c492b095528fd6b5a99f032b62a43)
(pk 9 34 0xf723fecef13c6b91258c339fc68735f8501215a5e3aac224ca47f4aa6de887f8d9a736a97ca545f6a70faad8e62c8ba2a9f39c08b691ee3135f8afdc7f09d66136bfe3776944f028965896291ff6739ee4cc315a1ce355a289ecdd51cc4e8b7a4b5f1ce9adc7c694c589cb5347b1f2463912fc7f5597d8e17cb4a24c535e13a65227ff808c6b3af45059ae493bdee27a8add560138d8f6d1f8a29362179885ea3e399fe7362c0a398fcbb718e63e5fd4e3c5dbd9444e3b9d1c65d82c6de74a27d4c455e3029de257b479d7c689f53496f41349cef2ed7e8d6f19d7b7a4fe3099ece6115d97d36bff58d7528a96ed4309ac42b1f1b096f653ab4d89a31588ad29c09d7beddade87d16d63ad4e941d78746b43a8f7bcd72b6086b39d31fdd63ae4f10c8c93c4ea76a976eb7185a8f13a21ae5e27a910efd284269a52dce35b51f6239a4fc62fa9d8b8af72ffedbd76ad71258da8532244d7ec93c0b9fc62324a5145d2c784f2df675e18c56f5ceed093f18f9c08ac0c21a5b99f1a3c6763a1d21356bd4c32f94e7c4baa39aec8dfb248e65bd325baf16f4426d89f198b7ab576cfc17afbbb15)))))
(br 175
(pk 8 29 0x1fe9cd4e68e84a58350e5da8b888ec9b9ca22544d3bde7c7e42cf7bcee4c5e443e17f3811278b47e48a7fd3e3b5ac76e6ddc86c3ee8edd9f5adfefb823f18994700a357efb23155777c6e64d650804bb21b03d195adaa7d5ea7188d152803feb7b3f0f8d0d7e51c8cdbc54b3fdbf894bba758ad667e7e4914cd9ca8bff87613ff454bf5fc8762556017917a6d097fa52153928b9b3eb5bf44b17910fa7e138d26ec4928fb53e34fd134c53bf112397e263129dcc9fd17111dbe3119fa5f91dceab390308a9be31f1f9db87e7e898dafbdb)
(br 91
(pk 9 32 0xf6f8c5bbe3f709a44a75571d0e7d3fd3177639a2e1b3fdfb29f6e62cf7a451c456afb135b8b4a5ddd3b1cc749790d9ec9d63f585a56cfe4e935586b8ee75a89963ad735920d48fc9b77799b5a1149f8ca731046451a1ffef49f186ce05e5c873b7792492be9f194e13cd48c87235d3beefc3b2f2359392f4d17a20d497fd2b1c8c4443f24bc8ec4c3f143fce3430fcf02b5116158eab64b21ac2a815dbf1a6d3a96189ef49e628233b6435976e74da5a75149a3a7c6ef4ca74b13d09145d29eefd560697804bb16e568f69533e8eff1a2945e6def189256b3f0febf0fe56060ad2d5b478bd289e8d110fc36b5739c6d2f2471444d5ab161b3816dd09189f537d65b89893a4476680d4c56fd3c83b9635ff44da462f8d14fddb147e37fa2b1cbdbeca73f4d88e7e816c41129d36491a96f9af3a013c9393b1e3136e273b31c8e18a6d3b4cfd7fafb2627bdc23b67b89)
(pk 9 35 0xa2eff5ed3ed544bed2d3eed19dfeb6e15454795b72fd6f4449029fcf847e319fc5ab6875bd381771edf1a92fc465dc38a45dfbb020ee9f316dbe95bd1bef788a1d9f9e8f6165173dffd0a9f7fc22ff1b2897ff1bef1c1b7fa8a48c7223508a52ef2449d27f9762ed24ac5da3dfe33b259f11df1b7a87696387e4f11a96c2b7a5db4925ede67e26c9ab6770a9cb4818d3453f67c004d108ffa7f1e532d31719cef1ff2cb7053ef1ce3559ffe42a47bbb7a4fc76770d8ac2aabcf8e53fa61fcff67e5afd8e8eaaa35d3fe86d5313cc4d2fa47a48e7117b24b1da405ff38dbd55fc6291389e9fb6e154d8adf6e776af52dd1492d345c494b739c622d2470a3152bf56a5f8bb96067c601d35392e3d6b24bb4794b05a1e758e22d5653456b123e793ded9445653abb1)))))
(br 170
(br 153
(br 132
(pk 8 24 0x3915bf47aaaaad9319c943e0d47b5487c75b47289fb7b9b33b228fb4a252b31e282dec23566161dee3d8469dccc7c908ff87e1b0ab7a3d09d121f8d5dac586de4e7e33ece7487b4b8437675fe4ce56d15a2b665bbe30ab48ef28a7158161ae91f43af62653c7aaa2279c2b6909fb3ed8bd530b996ef7773e3377ed7c397b5b5e42a71b7ac0f1cf3e65969665f7c68763a3d15ff3f)
(br 144
(pk 7 21 0x2653bac6943c2acc3e4551db2272c584c398f6b7ec2b63d26b70196d39a50f6268e9faf2c90fa7d8b01b49a91a1b3774823517b138cb3e7ea6f296e7326c2258f0f82de4e515b362df60f65b285406d2561afa76d8ce871182d5b5fdd67b1ef661f0a80cb77bc499471399589bed9f0ae32235144bdcb75ad85dc2d5f)
(br 174
(pk 9 33 0x4487591a5bfe8a1d0187beb375aa2743a5b91a593539ff6b113d7167489b6945d67639b917f39e5d27f8a896893f93c732fe96d50689d0ebe3691fdeddcff35e3dcb3913a3a268ec1ab6854ac7b6a94ed5777c68f450a8e606bd4b7399f93f1d738a7467776d9ef67181495e2154c5dbdca6ba3d0e1b00f137b995d633bc4369fbdd3d6f5da3dbb4d435d213dfa268fa236e867f5ea7c6b7195d6eed780c2501ed22715a3c7f1da6dc5ffc278ac473f8451f8cd790971887ca25e5a7117b36fd6155ac6bd6e13e28bfbd87b2235f8c2a5ba29faf7890d5131e030a2f69f723bb2958ca72dd05996ebfa1c351e156de7e00d0ca2f7e5d3b30993f1cf4e545251a839d1cbb42801e268add5fdaa7eb4d1b686b1e153c0bdecf9c09af5ea5b80c7e23d4e4eeb06afed556603355f1a9c986ca78ab586062cfc7b934323c4dbd0d70d10a9bd13c87fe12c0935cf028ebde948622f67bc48272b0db91e97f3989a9df1a1d5f)
(br 180
(pk 9 32 0x288b7fac3f81fd99e6332d36c2a9daa4b3b05b4674738a33a7a0514d39d1c909be34245e05648ce9f9cd6e51acffc5b9323fe927ed226ffdb1c0bb9e44dc608cef3f130327e4ba69b6f75a1ed47ce11b7ffbd4037f8f4c29f89db451431364ab47e2b68f5b4987d3d4d9c51d13daa3b566a717854f6fb7b87a033bc490ef767d191396e9b231350e87b1262fe34741edb4b7db71eeb45b2296e7b8f23c7b89a70e67189030a9124ebdbb98b9f8b3d362726ba6912c707e8bf4a69deaa7ba77fcffc22b72dd633ab45b535f69b1c63d567b9309adc05f8de27e9450e94d5d8b8f5f18a727bb98415120f5679fa9b734ca51ec36610edee8877a559814b3d144c516f3f196784d96ad5fcd3f7b306c7f8d88a3686732322cfd1d610ab49299aeb36dc0a71a685bbba2c3a7dcd89f43a9e24fd1d715ee33b0a7ef27f9fa94432df167c747b967eb4a2d101fa1d145692cf38cd20b8b2b673ed0f7e42abdd3f7728a8b2f29a8afb9b31ceef28a51a77bc49b7448e7f1becb3daa5bad667f4a9d849cee5)
(pk 8 26 0x7cd55393dda09f4e0ec9ee33a15ee9ba7f5342715afe875a5fa13c13cedbb461c453b6dc390ee72440f67c4d1ecd60343a3f9fa2b2d193556e89fb307d6782d159d7a25b61e9ccfd9d848a787758b6adafea68571fee53afe233b87623dd0f45a59ee09431cc3d9f8e4ee398f56b0efba561cd2b8c71278147359e0f7fdb615ada4e47f923e24723d95bf4065ed7f0a8773f0f5ba8a4fe13445994de933c64b772af9da651f07a6789a9b1eddcdd9f8999567a25b6d28f01fdcb)))))
(br 157
(br 132
(pk 8 29 0xff0eedaf721a3cc12086b3188dba1b1c716f64e7f9308c88441b4456e88ed1d4649a7f9aedd2590a7faedd6d514200f08adf47a9c9de446d576967b3e3b9d09a98882dd7127fa3a89874a2be1306a9274ac1b767d136997f759a3526b53a350ed59f8e65d89c76faa3c3e2b5314d81ecd0d3901b599591d1b11325761ad10ecbbf77b30a8a62e9ea3559814bb2cf67def648d77a2da948e0f9a3bdca6ac739f8a54e2423aa3d04e237bdf5aa8f7e57b648acace746af4725567c0aff2cf1cf164ef5e9)
(br 162
(pk 7 25 0x10c77059c58ef70fedb84e64aebb246e89c03dd7ff10cec9fef194dc6eb293fcd4a61ff0bd8b7266e89bcc6eda11d9aea76a948adf43e9fc2750b54dd9f886bf44c2a691c3bd38910d6b0cf3515a7e56d8e44aae9bfd1e6b9fef66df16e4c8d2b4a35d4ca53d27d6b669d74feda1aab65289a244e48d552a69fb909a34d73953b548e3d)
(br 180
(pk 9 26 0xada344c1a8f6db486c255a39a9f81b23a677329594886fa71708508c9cd1c87d992da230d099e6ee9fea847ebc4393c74236316e772b13235d0776e3d96d3980cc6ac5cb6b8a1c4f3f8bf74f35209cee46b47b694b6ed5bd43dbcb55ddb626ff4fe81e3d97aedd69aa4f8a4ff4d32e7c5693b7544b6c744cc6fb841fddc8e085890215eecd768dd96ee6c73b9e49c7e1de7456b285ba7afc22b06ab4e37b0dbe963c7344ed91e73bd46150ad6d53991c798915b54a584368d7992819ba892975a12fa3bcfc13bd9cc9f8dd32257f2b5ec735b8acf24ec2035353b6c987ba2ad67d1d38b42a739b6e0347af511cfb4d1dd1e8d0eb9cd8e8a989f4ce8ca8d7991bfe6dcfeacd1e6e956ff3d9ae8f4329f27fadc36d6d115ad6cf98e7b39a3e24caf34c8903087b72ff122b378c9cf2a4ee3477b3cd6646c748dc203260ebd165f279f314c68d1c7c56a6031f84cf68ea3281d0f945422b66ad6cf80d4dc66134753db4fc00e1d2ae9d98ff1f224c70c6874c8d7126bb9957fe47dfd40f4a265ec7b6df10dd780a4c1f1b367ef29cfdb61287ef5036488e3d)
(pk 9 33 0x6504f27c21872d162c45815e58e13f35cde2511f374ecf30e8472078dbf1e6bb3e1cc4e5a7d35d9f43b120328b0f99134c13776ac6ed5b2835194f4f5e3fe17979ff8734e93dc6135d17faf8732772969304ddd479ecd731a9cfac0f1aad6a2a691fab3f23c8e90975d126bb9a7c096b9e8e3d61db04875dcdfed088c6ecbb536e88ed5278ebb753aa2701d6a9766bb8c6043ef639a3a7b6df1577a88e9d6687c0c4ce47a13c01f9427ff1d850bb59a05c2a7956b275661b479454fdca24f5ea7135dec0d3f8eea49d13cee56398367e146db840671a9bff49da77d51dc77269efac4749fca65d23f9c456279ae529fecc09ddd3f6ae17fbd1debda5564aac5ab364bea267c80d47cc21c07949b377285ab456b15edc27238a3b75f1288d9208c9e519c16650b69bb8ee9f478caeef611db426a64e25f313e2405f5b66c25127684e32aa5e5f35e031d8ad3f1f886f755bde13353af296ab7aaccd5a2538e86a3625b586bfe15a9b923ce73f12818278519e1b6f54d3f67ef56480b272394ce6a20b6aa9cebdddad7123d8d))))
(br 182
(pk 8 31 0x1b744a9474d1da5c127237de71a0cf4e3697ce28705b21ac8d231d79aaff943ba2c61404d73f8a77456c48fe0d9b32cb011a395e6896db080ce7edf4967b79a8b0a33bfd3f49ac2ab0b75123564a9ceeff791f1ec8e8eb3ea72938cb3c6a02c2477ca59a4882c6d3b9aedba25b6f36480ce3c33191d4e93aa135dba5f5354582c6d615c12ff50c0143a9c868d4d9dda67e7d93c5649)
(br 158
(br 137
(pk 7 20 0x9fbeaeba6815d65f1fa3e17e9b3f21cfdb59bc74e2bff3c81a24f377116897c56a78f07c547e97c064c4e88b1f1cf1ce33b814b3c06261f8d7495a21898468ce97c16db698e8a75f51e18a2e68917a29dd850597c06671457d85b1)
(pk 9 31 0x7f9e6b79b438d406a238dec9fa8abc9eb186d0f49d1e261ff0913cd9e48c2dfb5b4a2df60b47a9c58b93e27a2033ced839f6ed1403ffce7ccdeb5536d080c9e2629c267e392dc84cfc4da4149b4fc5abe4789e51f72133f6489a98f659d7fe56f29fe1dceb99ffa51e46328ab368e93a4e6aa843bad0a9ef4c59e6850daa718551d5b55b0e9ff6b3d80c4c3d13a43232550a80d6d7d9427fea89dfc0aa3ed59f84656b8e9c887f0b71f08de5cc95545854e4cb17fc068f36c17edcee9349a9e4437b7da9db64c3f9aafaa54b28688d215a59d8e895446ac947a7ac2a64655196befd04fa6e758e46c292aad6a2d0ea3a0b538fe275319c23317d68e8449a993715ce248a4768b487c9dff534910ee60b13b0ad57d0ad121f5369513ec8f860fe9f4fde6376bfa3a49449aa865f6e95e7d10e6c576277145a9ad63d0fdef648f64962c5e4313d4cade6bc528894df25389277283d5303478548939c51ced85628675dc223b1cc7a966a6b549c66a56392514c753b97916d1ed56512c48f896132b7d89e63119d63a24061545537e8920540df63513db39d247))
(br 164
(pk 9 30 0xc72dd6b3e94d3d8362ab659f3a7fa8eb1dba764e8ee7e29a9bffcf93a9fedc7b67f085af16f739ceada62dc6cfb1d15fa1ce7ebe13e24eec7bff8f13e9f9ae7d13a256b38dfed333ea62363bb8ddd5138edb71344fd3a9a8a4c3b9fb944d148f3b5bb728eb595e7fea9e6166b9b752276ea28cab448c61ff11b4adab7caa9343f93c4757e7e137f958c24ed57b057fe97dba8488cefd69b3cca7457389535fca73294a7d1d13cdb95afe4ec79fe0b5389ce6f64745532e91ba6bff92a85553adb55309353604e24b57ccbe67fd37e9a44d275cd0935d4cbe767b9ab944f62c36adafe156f54ce30fc6a8aaa9fa44a9932fb4bcc8f1a14e9a29b4f6d5fd14f6891597ca6ea8d70d397da54fd1e523d2887a7b3b8997fb49ece73f19c9feddba9b355f4563dc7ad2a691c15ada7f62d1416d2fd1c71238a6c3b0b7fa7da60f5493f6e94af8fa4cf99aa4485b74a686526db10574efb0af1ed379650474c1ed3456fb7b07bba6de908e89f4addb94d487f892254c4edd0f94ef6520b517e94df6bfc3)
(pk 9 28 0x6a468b551fcb3c1ea9b90fc1ef0ce1e16dcfa1398c7353964729a76d611c0c0f49ecc93b95a5e63ac8c3e2672e1bcd85a6889a3548ccd7091367e6dc3d4d89584470aa3b7f42c287e35135b32d707aa67b1b44cc6338e78579b088e26b5e11daa9b8e82384a7ebedb1cc870d78491b862fa19c592518ea58f3236a8e3f747486765acf7b69383b1bd2389315e967105d30863bf375b8627474e3364fdec4b235b4faa4436aa7ea64fc734b52616993f0b1397c8ca7363da69e6ee891ed4c6147a715389d374d07abe44c785427157f6929be6d53b91c29d2ded14760f4991d0ed2a6f37f958d5343fe773554b3f8421beaf94e6c4c276b1d7aba4c3b7398fa562fc4ffa04ffbe139ff0e661a2cf9fcc12468ea5886be17ffd489924a5a3d9f135661ff1c36f62fc49aa5314264710f1661a62b0ffa5fb624eb427e8fe4f))))))
(br 175
(br 157
(pk 8 26 0x3660f529560ceef1b4c65e1f05d308e8b08471c4bc30bd1e3653f705e4f28f226c251ce25e366465b8d4e2ab1dacfff08c1e88e5ee489db02f3beadc38946bbb09acf0d912b7568ec86f72939bb84453b3dd1565e4ac2ff069ca9addf30367eb1109376af29fe730c7e7478670d462489db2ad447a0f556926cc994540f3bb6c1e6fee1c4932247c2794a2c67ff990e7f5348c84cfc0fa19bb447a39ffdf41ea8a4913fc4d453fb15d846ecc99bc7e5c3512651657728bf7600fdd38c88e6a422d7378e9a6579f70d811f259e3543468f7a3955a21a8bc7ff8bb0510dbabd4e2718568ab4786238d4a31a4ab58ef0886a39944c4728e5e616328bdc37b62913721303227cd63b7)
(br 158
(pk 8 24 0xec6e7efabde313740789a895eadb78d6b5316bdc5347e91431faef0ff5a512665e19fee1ab5af0efa69a8cbfe56d1f33ccc4634929d8919ee3d1444dfe44e6628d462b3c227e925ef16a5bcd4ff6114b6e87bb61194d94b403d1d2cf70cef248c44c6afb6da7f361447f776acca2fcbdc8bcc27b6b1249196fa6c9df7b2ad6158918c62d9a589b6df4ee657bb7aff1a8fef225059e4e8917f9fe73ca16b5f4e1b2891f4eeeb584fac432cf44b298c3f14caf7b5019151e26a68d5efb628fdb9129dccb14c7e6047fe36bdc673be9a2768b9946d40639bb8eee67e4fdfe2672a363b7)
(pk 9 29 0x1aa0bcec879f9abbafb4d93f8485b1e29e87dd4b069ae0f66c8f2d1796f8eeac01ae73ffb5fd4d173e8659fb7513f7b7003cc51e461af45dfa17dad4c52a688c3d51b10a5ff364fe9855149ffd9dcd7651117ffa328b3c7b366bbfd923b7faa688e9c1ce7e2f6dd3443ff3bf99127d8edaa3d793f42a87595baf36cc5e471bd09fd83ff272c72857f56a3c8edb6a948a68a127d539476e23b4447ca293989beca14dad6fd08d6b2bc761e8d51e3291b0b6e9ac43d1aab633284aff4d2b683aa41a7d2d7b753b54b7704ff87d44d8a6c0a2df0a9ad6239176fcc2923589bc7dd5611fdeebf9ff4ee095aa3df6a65bbcffd3cc79eddcd1eb5a9bb837d698f94fa7268e3ea5614ea343e733b87b4c73db9b759e9b1cc35ab3f1fa117fd510a9c8996fa91bedb53ff7d91624e19bd6ef308ec4b5a8bb94c7a1b3a792a42becaf1b562c21ed341b3f32bcc439f8346d7d9f55ae1ab61e9dcf3ff6fe0f48e620e647d6db0a87ec4c558afe5bbcc9ac761e9dd3f1cd3dd01)))
(br 158
(br 137
(pk 8 22 0x28ff9453b2ffc7ca2b3cffac5ca2c126906b3af3fcce7fd167fc53189d025ddb3e0b7c69fbdfb6657bc548f8e9b76a773c4efe678967b49314e7eab73b122dc5b937762df286d8e2dd8cff9b0774efa66b78ce1ff89fc651db2254d8a4491cdb657bf49b7e62556ddc0fd3a9af14d9de7e3f4ff9d1347476239f5f1a7e0d2b730db1f7911f78d6b007f883efd475f651ca1525f98ac7ec511e4e247e89fb8873f13cefb3)
(br 139
(pk 7 24 0x398db9d0b41f9d21cb3df569e9c305ff51639ab43f03386ca961f93194fe6729c749df3114e795ec270269f3c0ea91d13c9598f91ca22b4c853e1cb02a3a0349043a1a2bae08e8627bdd95cd5b05ab34f43ef302cead613a7893fd3a4b44ad58e26b515164c7f55a19e42d5a4b2b1362e1d59a9b75362da9a3678fe0b70de2279edee2b0a91c9b44f9847fb1e7fd2467b3)
(pk 9 29 0xb71db9d179b3eb50169a3c06ad18249a2918b429ab6589919390e3d0865bffbee6c1e83d5bdfc515baac4ef11ea6707b1902dffb250ed5538fad42a276b26c1f7fbed5ab5bcc27c9231cd8c4ca31e03d2457b1443f8aa46ad5fc3d9f87fcb28b1a3a1f9ff1ead651ff2c7d6a7b23047ffa406151327e3deb10d444ca109d680c3d4fc7f55ecc0983fa49f249ec9c06fbd9a6c669fb54c6a72cf17be9441f2dd7f02b6e7499378ffd56bd406264e8e6ca46ee0471344992df2dc956b66b495e4aa50afea77ff0c27612e6ff47d3375b627d696d2f10eee567927212fa559b655a3d0d5a27d14e9b77f2adf4f3ce6d81fff6dd5bcd31cc0c62c7c57b0c06cf9df48ee4ec267e13cee5610fca3d1d3cce93d98f3fe7b79ada36929a13f98d3fa69444c4346b70c731f67c56055b83e31709cf52fec613db3878e159d593c49b65bda8b7e2e4ee484e062bc8ed5b7436251f6a8ad4e9fdea5393c7a0aaa8d5b2528f5e28ebde2379697fa4fc63cadd1e2b557f1b549da73c086d6b2d5ecebc9938c3f64edb9c2a84a28bf98b55b2fc712a702b542a6cdece36926a694e3d668ee9247)))
(br 139
(pk 4 11 0x4edd35ca2fb379b6d56ff13c5ea62b)
(br 157
(br 119
(br 141
(pk 2 2 0xfbdd6b)
(br 51
(pk 8 28 0x19ac5e06466416eeddbb274ead4c7036cc27278e6c675e399fdc329ed84c5546df6ba5776c709fd67bf39eec7031de84c78963b5613236cdb67bbbb5175ab66a784c6e1a186ca76b2d758b8d54b3f158ebd54ab8e939d7895aeeb4e8fe6370c261f958ce279121f28b968193d2f5a84b57fe5313d6a265cf094f6c30a5b8cef7a9c7a9358e95fecfa8bad44db62f7186ca76b2075ab3f13588c6bea87d6a1b4fd4d45e9b6d04e95ec1f615ad4e2b6aa7fc5c39bddef67cc7a6c20b31a3cabdd4aa7118bdaa259d1df1d649ed6aff1586d3f49)
(pk 9 33 0x3f85d61550cc6b5b245e261b44f15527ab464eb8326cc936f193a1d29758e24f0b5074279ac16631fd6b891ae27fb8e6eb62da10598c6d8e827c49180b3a558aa02b664bd28a63fc5c3db089a198d598c5d3f07a9ff741369b0a7a1f9d7bdde8e9fa3c8d7f9ef3d19dce25c584a3e868f7308d8cc2d712dac363ae617bdb4214cd733fc8b1cfacf77ff3ab170dd12afde7f8293fb51c62f5123dcc98e6267786d1d38d3f7ff176482f139ae9acf789e98fe63776b5895b807f6d09b849c46cf985d7566b71ae868eb758b38d920b638fe63e18336adcdcec235db338eacca6b174c0694ebdef308fcc33f319568947da985c92aa252f56677b75926338dec2f64b1ffcb5531b0e3c21c67a963a17cea49120fffee189d166b0aa278bd6b4fd9203d98718993da18b713ffd5989a2593454d6b01ed82673e14fd4c9913cd702bb3dfe13bd8b731c74733f981f8e030fa56cd6b2b)))
(br 182
(pk 9 27 0x61639a69aed70c5e273bc4598ea688b01261a3cce132eed28f116c98d32f38ee73b2b0b8b9ec86e0920ead59ad3a23938fea6aafc877f3acca621d34987fdb80c237c87d567d8727c674795ba6790991c0cebe182cf2e6e713cf71213ddb85ec7a7fe3faac4f6ead456c901b8cd2275667881bdc56ed61532f57b64b6e7d739c626ffdb04e3fa1b089e37c56a62f6480c676ea7ae187ce355bcdb63f2aca2d8f844793b6fe4ef8d693d9deff5342ab1cc2ab09dcd094375ab30bc62180fdbe53cb472127f3ce491a4693855566ab707498275b7686d1e0b0fb24f6c74f559bb845cef5a559d63171ae6e0e938908621d58df35d4f3d9de75e0fd693f98c29c626a3a36f1700f7a385530c7048db45a1b1caae48f712f31ff861e64e529d3d9de13add0c4cd2e3567b60997f43a1dab432910c7fe19a3ee870c8dcedbab319f2a7a1f1df08b1755b6de6dd2f1ee34701e7797f893ddec9c61addd6285130932e91fc5efb4477817ba338c51b3f)
(br 196
(pk 8 22 0xc2633bd85279c4778d6aa1265e19c353b57cc535ab95e63bdea28bbb828e34a8f069a698a7aff456e03017967e30a46e1bca49f5ba5e1ce89328b489fb703e39932f19cc7123ca8b942dd63b2494868ea3ddc4d5a652180f05f45db4b69bec71866dc21f56b258b793e873b6a3ddbb6938ab4867dc2d12893c06015ce2437dde61f327224f20b21ab54ed08fa7ec7474399ed851f67d1d4fdaa63538dad24f15b9c0fbb9cc0db71353db)
(pk 9 33 0x1ae9e9bc7feab1301834a70909f1a7b15ea7b643be9c5c311c3fcbd6a5083698c09e5dcd70da2fff1afebd9ac9c7f01bd1cc3558d5a2d3d2bc1a1f8711a12bf93ed57f93bc90ca78b5ae5b4af35c1a2aab58e10cdf278f2d2ad06bbb63b9d584e4ce210c8cfe7d08c5a432dc924fb54a166b035bb766ba123f84f5a7d195aa1a15dbbaa981ab0ab8504e2beda2dda843429af55186ee1180f569b6884c97cfc4787f71ab7f8144f09aa627a187f26219be0310dedc317ee82f777af1dead8e8f4fcb6b5c6bd69558e9f42fdd11fcc6ed5e7c3f89af758c793c8bc6fa653f7980c7f13aa84e98865a3bdea7d67c3fee98c474776c13c21b5ce2ac5dc5c6bb8d3246e532c74f7274423e7503c275abd44779edc1796ecf671bc928fe51cb55530bffc01f0e98db736e0a239b755f9a3c3de149e034fce34dc23ebfcd7478e71afa9e5dc4c53d2f6d56dca7c366b14dcc993dedbcdd6566589))))
(br 173
(pk 0 0 0x0)
(br 176
(pk 5 18 0xd989b54a55ab5019cc9f3af16cd709cd9e7b690e6968a4639962f45b64b251e83d89)
(br 166
(pk 7 28 0x277b11f4d27517569ae4926b1fcc6466ce2a121eb76889a69a6a74d9852fcc0655bb87b6ee50f4e65340c629b79ad54e7e654ea6e251a29e8ba3c4c32d17d9d144edc9b51709d250911b289fd3708474db73e93712f33d98d2c7f3bb75fea508d850aa13b5dbcd28f3d91c89db)
(pk 9 29 0x3be50f40f48e5ecd1ea76925b5c2a02a506d6b4b2df11b6c3d27156a2d22653b38a09f2967c7427b684e1e9d64784ab13b6d6e691385570eb44527893c81ddb68a354d40f3e90c7d23e11ef240536869c29186cfb6846ef3e8da8d9f8efc709c0cd9c544945c7a3ba51e9de2d8f5478ecaf517796a9294ab50e8daeb53945e7e7707ad575bc854ef23945e28478dab2ad129f8476bcd837fc853689bfc8151b8526c436f099434a5356617dff0b6e1a215531b3cfa2383d6ba281ad2ccd3aa1199834ee8963079ab44854eddcf2de0351776a7ee738c3f11a287aa2ff53db2ac6f8c2adce7ca8f2955827433187f0b1e8a326547c5366a2ef50a8d77701887b6235935b64ca325275e2d87d1d6ccf74d6b19585fe76acd8ea6ab6de90efff31be9b389ff4469deada26335d4e9b1b4fa0c124ae6e2ed99de013968895e6b633946d4a25b67d8e8f219d8af4fdaaa71b536ad37cc22ac95ac7930e5478db45a4673eff945dc471f62a276e4f)))))))))))
(br 90
(br 165
(br 111
(br 123
(pk 8 31 0xf1805aaa77d45daac5eee7122335380498ee6717e28c54d36efd5b4232ed3e11f112b3fce1c57f243b93523ade275f3a2ad45fb76e967bea4a6e1dfad3d3aff7115ee59ef1648c4ee44a5ba3e1d8dc9c457eb74193757d94214273167c02a6be3f305998f3b3f7fd156bec917afdfe89d599c53a8c94773bdc020cbc53d6f46fb66dbad4d468cc9e3bbdb3417bb9d68f176eedd064be31db88f77ff409fd71f5b078fdd023f54ef118be3116ff49c1893def9a47baf248d13c5e0158b74c6c9e70fd064beb38cebff767d92a68b6f8fcc13fac02a4772653edd91fa5549c45d1e331db3e2dbe32fd3)
(br 96
(br 133
(pk 7 22 0xbb13acd9a156aee5222e2adccfc5715334e43270233426c777152f832065677fb59a0f0ae152910a338775d8cc0487e3562d19c96f4771b611760aee6acb3c3fb6fb08525718da96bfe84c88572d317bd7c7d60d9f1e3b24ab207ab6c39f2edf324e55b0251a2ec6c2bc6b1d7e7d85ec78aedf46bfd2dbe359ceb88b949f18db0b3f4c7b67f9c6eab31d8eb96dfebba62e75f39d75b2af3e1b0858f)
(pk 9 28 0x3b370b57ce1a34bb28bdfa5b1ca4627b5aa9a3a01dd22acf037408082d3f2919888f19ffba2ec9a58969f4fcbc508c5679d67edf8176a2fd17db8a3844bb5f3dbb97fe615b2d39531179afd58dbf582dba50bcd5623531dd688ff8c9e6dc9c31cd0673aeb380913ffaac1bfc65f3f54d264bd156af109ca6c55598d5acf99e775339c26156cc29fd363a9a263f4a1eb4b334093b8b68fff4ad4b17de2fd7760b27c4ee74521cadafd302ffccfad67e2758d194fc5fe67bab68a22e8c812386fd291cf9f39f33bd1914938d6019a70e56c3b438855a8cdfebe133f7ac04b353f29c53b96c73cb2d9dee19c94b24662858162e9b080919dbd7bbbb3f45589cfd2d937f817d6b505b7e8ee29defe2ec22e04867e75aa9b1ccdc94b27ee4cd2d804d6cad8b622ec93aff6f8c1e04bb8c6156078bcaf0ddc35dab4332ecfe3894abc77e7bb265a8bc6b617b39c9e57))
(br 186
(br 33
(pk 8 31 0x463f6283b228b34654d55a2c788b976db91fba6a9ef24ff4c428bc7eeaf8205c95d482f229fab6a7189ed4d66948aede31caeba5964e7c07d4f2edb7a78f67c9e39f9d147c67aedf46b7ba356b7f43a11aeb6b5bfac9fa214236f2feeecbc68c9e21939d64a3a1db13fd3159d9f08646f60641bf109fdc8b90fba39d6257521337f1173db3f1e02c8e9a16af8272da3d746d95d9f3956d9ab33fa61116a446d8b638cf1773f6eb7a16e3ceb8ccb222dea78be5ded964a4c44f77298b65d9dc6f113976781259e52235f93)
(br 42
(br 204
(pk 8 25 0x5318e727b3f4b6aa50b3e9ea8ba133f1ea5729da945dddb73dd3f8f378ffc27f4d1ee76dcee412f71f75e16a04a7f51dc98e46390a5340f991e9f9fbd66e88dfe268d3ba75b72cf73a42a914a7ef37fa3ceedba9d1a0b967af84a264fd76574ea342bdf967b9d1e53ff436ba2feaa3b53df5655204c1222ea747b74ba776dc46312703fa7efde677304a1d2911690b64b287534176ddd68acf949dd4e4f)
(pk 9 31 0x1b765e5f9fef32f5b4e75785eef0beaccaa765b4efdb3ccfe3e21d01ed528e812cf58840d38d27e66375c5568d19902a4bf2fdcce9b64f43f3f116e70c5c4c4e1fb566832eb1a9edee412b29d738980953a7ae49fe394ce6fc05e3d593be61e31ca8e9ea1d55bcdbd73a8b8d13f72b24c8f189dce2b372c71e347ac93211d174dd66ecff59e1c99a750e8d6dc62e705d4b470b3ee9ebfc95e63318a7e5e07cbd0e52b119b2a9bb6e8e2a2c5e3b46bcd66fc4ca04c712a66ad3e15b63bdc674d9fa2dbadba2949ddd6a76d93cf302f6d56776ddd65582c6ed3a3f8f88152c6145aac7c7f30493e0c881e22c78dba8a5b5027fa8a5f27e36983e2755b747f6385f1fe615e1d6dceeeb0cf6cdd5238bcc9e59f4f1ddd31a3db5623d4463f96ec1f51c9faeb1c2307e7e17479b762ed3c8113cb3d3a412bb))
(pk 8 23 0x292b9db659217ee89f3b1c075a39cfb325fa097fa270826fe747eb6ebb558d1f6c8d2edfebe29e3c9e59e0bf9d5627f98dd5243685e25d8d08c5ce29f13cbe7f0bc575597627967d3c15dba9ea35fecfcb3d8b5589d4f67dbd73a3d9226ba3882e9f81ad2155631648bdbc0bdfa15272f9471fc5b4fdd659e469d9489e372ec7bbc4474c7ff42e6832cfa7e37beea6b2f653c90cf7f8ecfd5f1e7ce27a7a7eab65b14931fbd63dacf2b91e22b29ea34b3d8b33e4f7fb6d9a314ff6ea68e76495c45bab3aca353f47ae8a71bdfa3bbf97fa682a03c6e0cbb40f9789eff3f57e75e334fdb640acd31c54d1a3719ee94cde22623f4ae4fd7447f5ac88b6396793ff4115d3d84e3c43b23ded8967e298d23c9e2559eee99)))
(br 195
(pk 9 26 0x5e059c440a92bafc4f47964ba8f012ab133f7fd684a78049fdfbc4bf27a3c2bbbaad093ac8c9f977fd09fce53c47b6218ae0b97d1a339d8165fdd02cbd3230c6938b34f5d91ebf6dd8c09c02ded1d3a22c5eab2cf2ec6eda11be1fdc89bbcbf3bf0c70c047108b97b746627ea3b9c06da7fbb631804b42baec84c3a522927afc15cdf16a1d13c2be844ca50cf18d2f9daadc7d30c446147525712c2476ab1ec571db877e3bcbc435d956e1b181f9de5778b9d8b31b86de18a9a715a9764f174f7ba3b9cb576c4089f4f0bc5d6fff47c7649ccd16d3f18d7509174ec62cf9e245c274651acf9fa22e4676a9308ebcfd8e725348d9f08c8b948856ebe3235ddbe15c62e1798ce47f13c1395cef31aec177c6526eccd7b3c57dfef89fabf1fa5e3b337745a78c59a1d21dfe86eaa259f9eca42b8aa9af8cbb1890eff4cd738bc19eecbb19eb222e9fbe381d2fd6c55432334fdba874e46252f8cf7b74cbfbc44a2da32c5bb67f1f83c53f9ce729eda1d7e9f9ed9f5589e573bd1ac9f3)
(pk 9 26 0x27e3170b558bc0d601d085ecaad1cd0ce850b1ab58f1a3a8b6f3dda16e91b5e33080a645a655516017107e58b4738a0928b08bb1778026fc72c4dd976c59fe8f279651e7b138bd0e9d0c5f6c409761fcbb5aa8b29bb602277c6534bc5162fc2154c12b31a13d6a33303564ff1c0489866a4b3e9e59559de55d8f9846ce22eeecedf18771eb2cd650a776ddd68a23f9ce739eca29dcd415a611fce9933ca6e323675bd2cfffb86700276dbbe3c24a71896fcc32153a1dd9184d5649707aae7e7b888aea6f13ba75171ce7611b3fcba7b53453b9c0ad52143375edea77162ca7c275d1fa572f8774d3a1b73930b1f755b1c571bb51677a7d6ae42ae347f0fb86779c447743deed886a468a63521307f634a2c5cd0ffa29db86f939a12d0fe05ffa59edb89f8248dab5970c1dc79a91ae5022644c95db7297faf8c4651c5a27684c67182e715f84e444cd5a42a74efdb18c5d223faac0253a78967e5f36c2c6a53ff3bd3a72bb18d7ea79deb155a3ce4be8d4ea2acf994f29e6f8c445e611b27c694aaa9f42527c7568e8e26e90a2bb9d3a26576a69de4f43)))))
(br 107
(br 123
(pk 7 24 0x15f952be36aa7a0b759d7819816f675676523bdd924eedad4224c8fa729989eef60bc605758448b343b6434756247538a7875d9ef3613bf00d92915b0e4a9ea2b7aa7a35949e3e39d59a2e2cebb13c67a6c94a58b63b7a8aca03dbbfd198cf85e4d14885b651982e3c6290a1f290be9acb6c8abb1b72d015f)
(br 117
(pk 9 30 0xeb91a17b7b2c38993363a2ac430e8bab5bab115ff1bd865f158d363a7a1b7b8d41ba2f7f084b421b67c1756c387dda350129e8cf2ecaf2c07dbd65877c68abb7d1ad7fa76a2bf5407fd7d35205ff1b7aac86968a9e8ae061d72b82c3e435339491bd374e1d92e8b988333ae728cb1e98b6236ea34b3c02f729a9168c4453d2ed1416a76a9bb45d7c8bb72ce2ba2b346ac755a9d3d0abdddbfe863d631cb3a644b83c1a1b46d58451a016f0aebe004c62259f8ecf8151a63a588aadba5993aeaaaef28df8b11af2ffa02aec0abf38804563c68d19dcb169b05d5adb37bdeb10f9280cdbde95a990dd31ba3b0da6dbd01d362c5753809491d737c08abc7729e88b98126403debdc0a59967cd456981caf15175382e8d4d995a38bb2d00ac5b6a2def397c64b6a1435d5a36986c2adb75805363515d9709ba72a63b46b137945dcb59dbd37e7ca785621b7b5d)
(br 143
(pk 6 18 0x14fc7388bd1a0118b7b3e56a597d7eb6d38456aeb53cba5f18998de564253e2643248aeed4565)
(br 175
(pk 4 8 0xbbdb1782fbd5595c318a199a96e4965)
(br 122
(pk 8 30 0xde9bc9ed541a59920f590d9baa2ea7889ee1756bda0743af37d5c38de06067c4ab00dc33890dd69d61594248d9cd57880b75d755a139860da2e112d16e3cdd3308ea7a6c5e5d98d85655ab39886f310c68b8ae524f3c5092ed3830257a7889571e72096cf2bf8d5b342862ebf0ae7f60f111742cc1fda618c576f94a358c0bd840f8a10c2e522275f3a2ea9edeb32c0285d321861ca3dfc8bf88ec1add009e20d0b118c45a43c0e8bcc69b7af43abf46456528f3dd683b2b9998fc3a6058b6f888f0e43968ed7e11cbc53235531844f65d8bc766f5784e6f08aec872f5f8b6b7a74e77421c396bae70daf1c3a677d68995247cf4e19aa9fe3)
(br 112
(pk 9 30 0x35e1b0fa3a472ec23b92ddcc90c02bf4dfd59a158605d7dd5689a011da6caf6130d747b6e857ab1e16d0fda0af2b21fddefbb0bcc42f1ec889ab7e31759aeb6489bb45ddd2b8bb2e9ba3dc3b54ac341d77c7f504e2292ba84ab4630e9b068ebabceb8f1ecb6632d02ec8eaf4b2e91008af552fe4f85d87d624787205f18ed2387cbc5dc789c75efc0b9b2124bad05cae31a6174475318be31d726e475fad488d188bba64f91c9e0930e5ba6d1a4303542bd88b8c487189aa2b2f239492c9e1174dd62491b362f7c626badb71d8925742404d9c22c9e7c3b44cbcba2d48ee419a62c423960c89c8e3ae4d7650a43f59167aa2efe32ce8d220458048f4ce4e045635669428096af76181a62f28575b54444df188b0135994cba0b6180c5d3110e472856abac625b0ed4c9e176ba733d0bb0eeb1de7c058d49f23bad8483c45c5b5f89eed6dcc318942c7f88872f4da988b0591d178292c9ede7b8275d804ec4f4db3545ccf95eba2eb921c4ef64da9a7)
(pk 8 27 0x3753e316488ad5bd6537c096641a62c4e3c9b61b3436ba4db754ede5fb748b374c1d6cc898b633652f183abb0b67627dba60e95c5d0ab3515da159949f4b1da4b7bee3332beb8e3963d8be33eb1a227d5bd4ead8718e959562bb7c45a3aed113074b325d88d6fdd39eec6eb169e8c515da22e01fa9a1b5648cc4dbd6502edea74da922b2ac43ebb7c2a8f6f708a728515d5a8d2cf5f8ad84de0130ea2ef8c3b15cbf28c09169eac43e0af0e2d11624e13ddbd45d4e1f4a32a9d4288976dea3d622b1161f37e48014f8bccc56c78bba73af517c70ae4cd5539f18c5d723185fcb75dcbb514dbe9d37b7a25b937e38fa9e220b80b22e34877691707c040b47e1c1fe189ce2317c60ba35b32399d2f1750263d898f1e47ac58e1fc585e8d7d444926647b29245e6050e31395dd3)))))))
(br 117
(br 157
(pk 0 0 0x0)
(br 137
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 143
(pk 8 32 0x724b176ad1a3ae06ffa6eb19c5d2b9579ab16129b0b7aa6a1a3def26b4f5eed563967baeac1370c5299b917fca6af8ae57a49140bdb2eb78b3b7a2096fa64ba6a3c54537260404bde33b7ab57f82bb913d36025bd19ea69bdfeb519cb6eb29c579bddda538fca66b09c8b6615f76bddaab547bac33d76b61bc5f37cb175c8aeff1beb6cd4511e67bfc572fe54dd3702668b632aeb09bdbd7f80d1e2a6a2d5769c6f02b0a58ae22a764612585b1dfed084fa790c575882e4914702afd2cbaf7e5a69b7bbacdbed6aa9d569914da6152e80dd79f0bce32ccb2ebb456a65bc57e1390de99cd21d2ba2a5)
(pk 8 39 0x15659d09db0353a874bc22f8b05c0cb912dbd4f5f18162d9a5d88be50cd3e33cf11812f95e51c5abf432651d3882e015d0b61513cb76ed17eaa067346787c3601eeb80cb919e6f26495b78e19ea4f325590aa5d97da161381b12c41719bd85a2318a1c66015fac42bc247895d86ad1e0ba3628bb14bb17b7acfbdebf2ddbb4deb227cb5dbe521f5897c3666b81134464cab4ad7b4257f18a351fba19b45b75e6b32d1a5f4786c4f116436d94dcbfe17a480fae90d5b9af5e8d64b18d5bbb6f515daca8f9b00b1153def5df1589bd5a281fe30edb293d9962a3dfe492b56e98d5d6f7)))))
(br 118
(br 137
(pk 5 26 0xc2ca96db7b9323530c678dc5753ffa2db355a2387d3a2b2bd0e52adbe31359)
(br 103
(pk 9 25 0xb737938fe9d2909cde4d9ba9ff729188a3bbc533a6f4fe3e7b93cc22f8a13a29160148e269b0b7163cf7373decb6c4b4266c4f11295fdf18c4666f70e9a2cdf8dec4ad655fbdd6d0117e960b0474fcecdb7a17f38c4d78dc7f56873336bff7637424ed7bfaf67c45ccd531ac23db58bf4238862296b153c7d3e41fee3f68b08e0a137868c89ede89cf626ca8a2299cdc02bb22af833d83eb5360ff5abb0165e4708f62bf07dde145d545ef316c7c715be875362ec5ee77af7e8bb3f945bd97ea5b68b2c3b5f652b8f70bc7c8ea789d7f5dbeb10d8c075d0a41e150589dda1b56c2f412fd1fab7265951ead2b05ede3783e6f2f23ccf75e430685515baa95b4ca596e778ef4782c51e5b79345347f16610cf739d7a2d54aac7b166704e16228d0d8d9e494b23416234d60bafc6e765b4738fb6eec4eec9b8ff702c966364534bfb785b1633469c4b63f562570bc49155e6be035fabf97cfe769cf1af6ffd)
(pk 8 31 0x1924c2ff71be9a00a58bd7db7fe84e6c8b9a22ffa4f22f9976bf17e8f0aa6db7feb3eddc2520121540eb0b7aadb3e5f47ce8de562739c676f188dde65216c88fe9d0865236be11cd29b0f149415c57994a1c462719c9a33cff55e5376c8abb3fded0079266c2bcfbeafd1bc7c11696df646111bde9a15238cd4565a68ac4e8f7b17efd4d89cf745c45ff46fb2fa917cc45ccfaec676e95e7d61c465227bb4157b2bbe3)))
(br 143
(pk 8 35 0x1616e6d1e317b7dd60315cbce396235f39ca510e3a56c62e9e99f18b740aa7badee75d6e4b778fe1793e2b2f8c48e9128481136f06f965e0bbac86991aac4ad21a9bcd9a026d8f1b090ce45405fce31a72c560b8463ab115cc692bf1ce318f532789e9abce9fa689b220b53c023fafd7f064c6273f4e59a26dba723c5b13cef1fcdbe5fdd7827c7ac47f319de0cb273ef6f93db3afdb660406eb0a89b34eb9c71365bd0572b1c66ed45)
(br 151
(pk 6 24 0x14d3ee54eb519b1d9f4792a280c4cbe7bb7b28b2f7e633dd63ddce8b3603116db19eeb59d8b63b297e25564dacf2993de215)
(br 101
(pk 5 14 0xc775c48670fd319a9c2a15fcc1fcd6dbbb78a7ac26f)
(br 71
(pk 8 34 0x15cfd08e1a5bb6c0db385b0d3af2bace5be73939cfeedb22e2b6462db78ebb0c7e97fadfaf2b6bf4c7a8fd8f15b3f5b64fbdc16cae468fa7da0b41a618dcaf6eb6d7e3b9d2f98d0ebad5188bbf8cada9e7c248af4c2b93f2c992dc4f1a857f7cd01a5093e5d6851aeec928f13a4eeec876f569256a8f7e8c4bf4c46e69bfe32589912b64709f2ba3c6a238a89f550635f80562571fa0088e56c757e2f2ba3df1db4446ddb5bcbba60bb7e8195da635e02532f397694caebf67d9ac8fdd2fd5ed51ea56155273f69a3a73e7c7a88da12856e9bc5ebf6abe306a7c2c11d1e57d647bdf6e1779c19178d5b0af3edb0da1de6ed5f9cb34579e9b72bc4f7c6a6dd89b204f13669c66c765)
(pk 9 35 0x8f1e2b5fbad5b302c91333e26f6fd0187c6e6f1dbe315c4e1b616520f3afee870a61c5747852572d0afcca11d89c622a7c61ee2afd33e05a23c48c4179fe75f89de8e262b28559c2b1f6457610dedc7e95fb60a95ee4f755a123b110bbe7008cd8ec2dec79bd957c1a0f32f00d95f6a9edb7ba7599e2ca1d8eeb0dad556e73780db622ca4a897eb6f9a158afda7b84c368d56a3e05baebbbb5dbe3b11c45cba07c5b2ff3bbb16d135b82f304f397caaa7ce752298744f96ad2b8278ffc656c5af8ca44f0afce47b20fd4f949c44c1975c6336133f59b1ac2398b271e438570bc23817ebf9ce475dd7854ad931fb1aecfbab594ac8f1d72b88ecaad19d3ac28d619c7e322b4ae9b15bdd5b7bdf193223a34959585dd924872f02c8eb1188fa42a3a3f40423adc9692ad0ae344f3dc889296ebcacdcb09637e739309b9ddb1ace312ec492190ae45d900a02f3b7beedd219cfdd932ab5696eca81d116f8fcc56a12575f0c972f72b88e8d652ed8493196040283e4583ef7e72f833651ec28cb2b16de059c96635ed84f43976278907d1e5f37a241f2be38e4cc67d3)))))))))
(br 160
(br 143
(br 123
(pk 6 21 0x2973452553b5462bf8cf648a57c2a3387cc92f3d98e76f733eee1ec7cbe4477db1dc2a11a714b9ad6010189d9)
(pk 9 29 0x46a9a2b7a9e8ce8f2eb8b9af1eca277a660456350dd6875e2d670dd1732fb1ce0427218ed4c5fad7394715c3ffe13c6aab17bddde7f8ad5a25a6b71ec1427921a89b6e5b9dd8e73722512a9adca66e8adea3cbe7024c8d67e6f48646932356e27b1cd7b50d435260c5f2a80b4ab7029dd920c5dcbdf6255877fe772ae8910ae0617ddf6c4c89973913bd622188ab47f3bcc0b6e3dfb8ac057715d3f5b9a13513b202353b9b0aa499a25167ba3e88ec9ec905e464c27e7c0611a9cc4378c9effe5f02f235f89e6f4c51278c4be726a1189eee13d6e289ddcc17d9c4f3b8ec9f63d32fe628f2dcb2f74d8ec634e5fdb1c44e6b8c49660b738c44e46ff225fca5ee3fbacd75554e3b93dbd7688aac1f554ae115f6393f6b1b6deb1686a2d92c75b4fd18afd36374689ddae729a5595d3fce6ed250187c4f3bc517f527049bb0a15e989f3113f36270ddae62dcc52432dc8c4134e3b9bd39a6ba2539b24da9c463679c48bd83756dff4ca13b6aa7146a12d517a28ba4fbfdecbfa91769c6bb6f0a219ec06a7425376435d36ba451e5f13e7f2ce72ca52642d9325829740d2b94e28178501a7ede94c4e5d01f680aeeb549))
(br 139
(pk 8 31 0x13b1252cf95e1f11bdc36a6db13c672e8ae6f0dca4460f5a623965f06b54448d1182c36354b58b6dee23b70ae6f28545e2819455d1cd1427db89a2759cc0cd52b668eb907bd79f5362680e5792d48565b14f68cf1d70d1ebe9e6857b57592e3c22f615b02d53df6e2beaa5f26e2487a25fdf44d252ec8166b76b55ddbae110d1b70e0d37ad48d362d16d920325b90355e17c7981554f62ed16dc07270193ed356a35975d6b58467d179c94badaa2b9586ceb8f76a24f6a273edc2227aa8a57eb628c384636ff3d364881152899e53db2888ee711d540616c7a6c9e1b8bb2b2da2d139767780e139765b958c69a6c2d8f669ec22eb892d6221a75d12fb9d9)
(br 123
(pk 8 32 0x4da8bab611cc43b91e1d9f2bde23af3a37d8505aaa2d465bd6aad4a48ea75ad1eeb065dac92f8fa8957ee27b34a700bacbe4dd351756ce76411775356d6b189cd4515ec31db21c9c266e1d8884c9c224f5597e6b94af8dce63bd16dfc6025c5b9d176b3eb5a926c6f97675eedb2138a1313e584f7709e43aec16d3be356c243b26877446ba288e5e9b1391167f8c278bf1129da4f30275e1538dbd3164eb36494e595ff7096bb1b3cd729204a389c5ddf9319d3d0fe3826a4e6b2c703087476d63b7)
(br 107
(br 121
(pk 8 26 0x1593a8afe4e234b1a98127c5e4fe8888812b2901c2dcd858222b7761b2715d373d26c532dcc28544ae52624242b4257f18a58bd36cd66053d554071127ad0a4ae15d3ea79f0816f468bc4cad7277ac5d6fab3e4a5a4f52453966f29a50f9ae2f1818d38a129e816a4564e8091c5dd38c2cb09c894d17848eca11be81d76796fb6cc30aeba15e1d455fcc0a7acfa8b8574dad4967e5fc9c9f81ca2e8d2b27f550bc88562ee2e9c4fcaf44342f295554ebf2e805ee5d8ac2b9bd5)
(br 132
(pk 5 16 0x43a6c4eaa8ec40ae82c9f4f4bedea8ba289f96c472cf5f9320576ad44e26e6a6c925)
(br 117
(pk 7 23 0x11316e6a2207bde57451cf07aacb3d2b7a17cafb62e89ee0433cd4038c8064a8d13cb3c022b569b6bb6a517255537da2faec2b98526eaaad510d9bc5f8739558572353cb5fc5a62568afbf86c6a5ff8cf8f541b4d8b68a21a5af9d78076776a8ad4e5abb7)
(pk 9 30 0xcd26a94e97c76220d6aa322728bd38e7b73e3f731def1e7c63b75d9c9673350ec9e8a114786d2d74a6047a76dccf2ebe319d4c573b290d8ef0bc72e1c561de5f851ccfe0e72c07432554759548b2345f7e5b4866b9ded5408be234df5a846594713d3b0aaa8af3609f2c5e3fa6d1d15afc3e08f0f1aed16c9546ff5851c11c14bca3b7a2c05f78ac78ca37e5fa188b0b04fdb97c4ee2e1f2ea98c5d62b808a48d15e98d1cadcd90730f646715a7ac72f89647224b5d288fa992e48701d270c65b6e2f5f845b7c3e1b0302788f5e3704cb5b5851fcef2554758e9e878dcbe31880e394a59e4f92d0c239a8ac02bb02d6da6350a8bc21ac16e095550ecb75b3e9e9811184f311580e525f2bb54c2ada3fb56c8871e2fc53de898e8f53f68bee0973174be8f81d08034f89ebb0710b55bf8113c2fe2e4ff1855a740673f8cebc1686ad290a8c45eb2969b0691006572993daacfa3d4e5d112fdaed80a51f8db7b1))))
(br 101
(pk 6 28 0x75cf6c90b78e43b993f5ac396abeaaafef720996522db9f6c62269e92ffcc0bb4472bb546aa2edb81aafedcbb0f80c4d3f3d9f4e623c7854a2ba4b4925)
(br 173
(pk 6 15 0xbb24b7a0c9744bceab2ce4ce56235d3a4913ce222c2938ae15c4ede7bbd815fdff1cfceddb)
(br 111
(pk 9 30 0x1d7a6ed4eb256a3af643673236b4e7e33ddec2ab10652c2b69a751ace5ce0d4a5a8ab37d325517012f79f9aead93f50a35aab2c4ae6264fa376686d9212b9a9eb25af8f77f1384e435f902db393bdfe5f0d9ed6aed64977f195c464e64a272b82bd6fc67c6bed53e3139bc0e4b702b388932d53f2ed676aa344f09fdcd47d0d8cc89a96aaaff1e0a6de733f1ff0ea7aa627a55fc6ff8c4e576aa8b88ace7d58a34c4f8e9c968d313980f644ce2d8ed533ffe1b2f862e3ae314fcbe1beb1cdc08bfee3516ceb53c78d72225c929d1e5f3eb9c5b0db24e64608e3f6c39a97210eb69659e9c44464c53fb89eb56d8ceeb3e8ae9f86d9a731939cbf6dbdde8ecd28e1b392ec814356fc64fc07b1db8db9b9b721ab46a7d3be9daa53af9ec272cf66b548f5dab42a7b1889e2f5586c8afea6763994cbf176bf96cab83c2335055473793f9e95c4f54d2c644f9653d204bb9fbe3f11cf3ac51a15c6d927c644028f5d)
(pk 9 34 0x43bdeebfc628475dda5fcddf1ac96f9a143ee5b7c65b9afcd06a1d3e3508fe2ee7564f71ac6f870dff1d68549b1b0ec51dbfc4f8deeb14b1fe32285ee9d33ffc56d93dd6c43ab71ac6eed7af05988dc1d638429eca14b7302dcdff6180cb22dac5c8b77b9c864a44cbe27c6f04713a1ca45b2dd6b2f9a38cfa2dce2f35c472c0b0b65a746e03b9c811797cd7051b3cb3c7780ff86c5d8640607ced07fdc8ead119ae5ba6e589c02a6e8b6f16ebe73a6d7e22cef648cfb583237a553426bc744a0237fc764e71af2c02bf13464671d707eb6716f08fda599b6f58ec580cbb27d0c873da1d11cbe21f6aacbfadd1935c9f01b1dc95c75c4310dd72dcd713cde030fc94aebb7d8e8cda96277a352d1d118dc7786f9678796137b2b92d7cde6200a6bfc6d09c42d7e3f9c9765913cdf2c9f18b7aab16718bb5bd0195d365f37b98e78e117bdb0ae1026ba3a5a729b1b976ebbb40b49588051abf3d8c496e6874071125a7d8eba0c1eed275ccdf9a4ca50d97dfedb391cc75d3e6b9d1d646785a5085964df39183e1c67b3ef780d093894a1d9663d88dda737bc5b1b1748b99b5a39af98b39b7af79287f1c5dff89f2caf3f))))))))
(br 175
(br 117
(br 143
(pk 7 25 0x6d8bd4f4dd346bad5b474ad5d1f63c00975de1b47416b5724930d8d898cfa81d56967b66ca38ae9aef317a3d1abfa9c6f2d64ad17805280dd30117a59d34ad534037e1dc04e515b69b17a9baa67d4ddb962eb396cc5edb2537a9cc6ada3d1abf6aa9a6711)
(br 151
(pk 7 25 0xecb744bb78b35bbb01ab6b58bbb118a5ab5d6496501df19d996b6579ff4dcc22edc5ead3b2497636618c886115d925aa4aeb569ae8f3eab657918a602f8caf51753ab6b580c3201d91254d6494e23700fbca2cb9f12828014b8bb62c69b0acab6b5badc83d76fee15)
(pk 9 37 0x12cad4b4e9475d9dcc7332d4ce9b4653d7bce36f5b6c2ba510d70747722e24d9c8e8d86606f3177656b450bb77018cdfedb6125569f423b5847d681d4b6eac85470283d2cdcc56a8a8b868cd6b610db75d6966b215aa9360d787f13af62d5ad0873875dc99654641b56fbc1643b92d68909524645b8a6539c71ccdcb0f10d35ed53a7156d3dfe229d9b60fed8bc64e584bbe24561736e90e367750d69b26b25d89620acb4dab50c96a4cc59eb13c40b5562bde5be9b1cd16ad2cf9645ff776775d8eea1ad9f5acd7854e33ea32c5a6c2fc296995c443b94e2a59b7af3c701a57871764663cd94ffc15c57a4ab5ba2d35c466c5c5b45742bbb03d6b5890785f4d1a59eeb38c2a966e653c0444c477d556ccaa2510ec5e22cbb7fb096795d0e37167f5b9857514d8898a3439d1611cd28086a5b9af4b63ad59f25b10e6cff5881ede34f81464eb832f1ad96a771b30d96d945cbcf6e1020b009a3b085e218e36a03008d40bb61dcdad6664b314f403c72139495ef14d294ccd369e8db33338c5dcae7bffd655b3988b55bd1e00caedb85584b739113ea2bcdfe8f23eb7ee2ecee8d116d9bdb3035678bc922ef2bdfe3)))
(br 124
(pk 8 27 0x2c8a223bea15347738bcc605395abf56446578ec2fffe18474d6dd319b3b52185e0a2dd6b64f7065297fb396211cbed6068bf2a9fe2f588aa19e4b7f87f1567db2594591dcd32b91404a3aa15c03b71147f95dfa725bb6e8eab566fcef55888c68b85e6558d1115adce6bb6651016db3e1559a694cfd4b15d649902ad5aadb70ca6959f00563ee7bb90666c5117afcc69eb1c36cf95ce5654ea6a3db7f8c73a2fbb6e7bd178905bdb96407fd)
(br 180
(pk 8 30 0xff8a4af79ff2c5aada9c195691486d086c98fdb509a3dd79f22badfea6814fd731462ab52f7489bf88bff6b3160639b181bdba9c4ec87fc538c5e055ab3ead75eddef3eafeb59b7b203db5d8bb5d0a8c74c8b5609aece6dd6142406a6bfbacbaab37b6ddc896b88e1e3224284ffc30faecca6f912940a6cf9c892f0bcbbb20ffb3f7b0846c66f37446c3fe44a9cee2f3780d85fe1b3e88fb643946ca9d8ec22d814941901b6cbab59bc477ffb8362d0d1cdee4306a127bed80c46ff6386ceecd6e76b95a5143a6826bb4b306a9b4c8951478d9ee65844d1a3138b9d2ccde7306a9b57f1bfd)
(br 187
(pk 9 37 0x10d9436156117bdd02538a2e916aa88c63772bd12898b9d9f1bad63ae8b980d29e23336aa24e7445eab31a128d248aa1f62b785f7e31c6792a34d716aea126f67deedbad745c4701b358e626dd1cddd4d9ad7e6dcbcdef7f8c330eff18cd191de29148ca7842a00ae92e5995cfa896a88edbed8281eba0d16d7f6d95d9fa2f70a8c57e0b73ad60344bf426dbff426a6a2f4d075c4afc5715499dd86c47fa23a75ce39f58bc1603653f5ef12db8aea2f3628be345dba8ba59742abf1465b6e055a9dd3d568d5d613ad8c4942a259cb31f862605054cd67739169bdd74a37f3862f59d7e3f8cd2c46e64b5feaab595c3ec5b11d65ac5a2dbbdcfab15fc6eb5bf4274d4dbfd2488e03722b41a575175fc466eaeb6e259b74fb47e32c7549ed345ae9ffa7b9ee031364f8c2d60dbf9c1d8b4dc35a3596b8c97f0561115ce96e20d009373211e1d38662b22b68105ac402bf2bdf53ea6d1ad6b24a521dcfbaca64629ecdef24a9eb10aa778157ff1bd1cae00d35aa17994ae372b602f70df3e7d11d7e97b7057a222a0e9f59405fa007dd4d569249902b3eb24a45b1ff465d9b6c668d2cf189cd168b94d146ce9fb9fad50af45cbf808dd4d15ff)
(br 201
(br 96
(pk 8 36 0x19c4aecf8e8b9f19c0bba9ee70dbc47bdcdce0b56d15fe02c23e344edce700abc0ce3afe4269c890648c2f8a4799916d4f8ceb3391ebb7729c018afd0ad40edf54f8eb66e85fb7a2e3f7087c7d677dbb9867c063d92dd23b1a10a0ca9e2dbace66355afd5b3ba25177c623313ad5b63b92d473157444c79de6c5178a2a742d33663fb1e8ad540f649f78605388679990c2dbb8320d7b8bcfd2dca251779c4ba153f486774dc53adc833a29b26db944bb6dda121834b3c197bc0ae739f8cd99770aaca77e6315744a2cc61b4f018f8d84a383688cc0adba8ba6cb73f42ae6573fd2453e1b785db268d34eb7fa29dd4ffd)
(pk 9 35 0x3fcaeb2fa5d8dcba9b46aac7da68cdf1f0c6ec16778bc9419394d8cd4d7fa035ac6ea76a975b63e8ab3fee06ac5c3284de8d5346ee616fc3198c51a8f0654d392eb6eb4ff567aca69a9c315bc32bbfd6aac41aee3bd172aa7d7e823f86729ebfc97dc6a33008ed64e63153b54fd432e9f1d6ad54da2176ff6d8be98bafd6abfd5a928c545cef140ddf186c193953a18d433dbd759cb9c6a9d2671d116cfd3bdfebfcdb8a033ad6eb58bf6e490738d63e8fb801dbd936f9d798138dbd75afd5b7fa0355a9aa2eb5188990ff19ce245d212de0d6ab251545c9b267eb6e1a8deb77c7fe7c653dfa6f31a526dde0ad89e2268a035a86d1e153f5b6a719e0c8c4baeb6ddf4a7d59d615cbb6cd4f260d56c2a5d4f436f1015c1eba896dc02f16aab6a7ad1aac4778f53094982cc69d7170ab6677ac46ae1fb84c6745ca2ef753db005bc8937e49b72e8ae6f8a02d76db479cd67538c42ecaff1be9ee44c515dfa15d1476a6a76da3d92f73f7fe88dbff8968d3415e2a4815ff5355a2bb6ffd1d67d56d14ea325d3bc9d4aab56d4d7ba6d1406a6ff4b724b9c7))
(pk 9 36 0xa12ea2804473e3a605593992915fef8c509ca2afe8755509132659f964a3ed6c9ae8bbb25ed8816859f7bc95ddad7c33e345ff3fd0eaa88c1aacdd0a16dcb3e264cad472365dbe302acf9405c511be31bee857af554958eff28d6d6708ed65130d64c987191c3ff23d30e5194570d8e70c8b2ffcf8e8d3386472cae9473e350dfbbd1c63c57f9ff4cff23b6c54064b4242a15556035ad45c654b66b1aab623ecffc0ab51168edb79feb59450f65b63508f2d8e00b6c215a13bc3eb50188d5643398a492d62ae618e2bf4ae1ff6495564970caea2f360a394e44db633c0545e29fa7337acbe30ad340b0affe7d1b95ead9cc9277a9e1ccaef77fcb3e325b993018bb1e238143ba6a6fac75a32dd6cc33d3a2d115ec9f8c1dd17329d154245c27c745c26e53656d9f51711c0672732bedc536d68cbac2bc537b6d4e53016dc97fd289ba1766f47ad1545dce05179d75311d6b5356233deeff42adb2559890262ef2bae27e306a6db7394500bfd0038e626cd7427629e9ccdedb5977))))))
(br 162
(br 185
(pk 6 24 0xff239c626274579a58dc5d95ca6b8b5473a729a077594ec8577714bce248957a3c2bae9e7b714c8e564b9f8f60d5fd09475b7139c6536b9c4b34d1594a27fd)
(br 75
(pk 7 24 0xb0ed654dc32ecb2a6737b3ba89aeed2488e317578dcbaf62d927114cd54f96fada259d78dae3176840c5ec9a19fbff2ab86392b21d4afe71960afa11be0162e42967de15ca51a4338be31746ee589c477fa59ed1d7a68bb51730ecbbff177ef265970f093f7fef4399f975aa268f578c4337756578c760170db711c9f9bbf3288bf9dbeb359ac05ff56b0ab0925b73f44730af6e3)
(br 65
(pk 8 23 0x3f958957f531bb72af1bc59f2bc95bd13e195c57809849cbfd35fe86ecec26b8cbffc651db8e52c9637434f5761da358b75fbc7bd96dc4d79c493f1fa895344edbd161005c857b2534edf19f1bb8aca6ffa5352ce65d130692be33b84ec9328d24a26994d53513bbfd38c9512f63d84f64eedba9a736f4944c96e32bc6ef7aecb41ccba22639008e659c6f62b132d0899c6f3b21bb3b1dd243b8928d34f8e34a6eddfe89783c56b289eb33267d1247)
(pk 9 24 0x15ebb1dbe311c3ba6948a6249fb8c26e40b52ec8864d762effc4ba676db877fe857597c6039dce6c7268ee7b5253592adde7e3fdcd669a16659febba7e8ca34472d05b64471b934f556e453a9afe2ee7e0b29134b4e29ea3ce3a21769f535568a26a6c70aa73898d60c5ca37f1bb3164d6dcf7e63925823bf4adf18e696a4b47efbd4d3b86e2bcfceb3d893bdc227e4d5d288e0975e4aed13728fb23daca9ac2cf9ccba8f46a5969476a85aee8f11d4d6dfac594f855158087e934e637ff3acefef29abfb6f3fedd9fe7fbfd1b959fe9742ab5bb4922b11d9f52c239d34a6d99662fe16376a8fec28f6a6b8bb6e739ff679c3596844dda01a64b062e27e5834af554f79542d274fc0d43974475e309fb93b96b544e2686f7a3a371fdbd5d8e4ff564a6e5fe9f2494f1c732b2910e8b7aab10c9f5fd4edba9a5d2513479c4a5fe9ecb29a7bbd91c522efafde6643d937184d891c8e6588e4bff47a258567cdd7))))
(br 153
(br 151
(pk 7 22 0x9545f18ede23fb3e734fc730f88d117a6c4dd61173963526daf1ce507c556d618abfab422b24265b7a4b2f22ed9649899a2769a81568e561db886968ab5a6c079a6dbcf86613af342af61cd953715eef389)
(br 139
(pk 7 19 0x39fbbc7fdda8754ecd7d57f22898a85f64bab58e31e5798b4a22468aa44ce89e11c79cfac737188f2d8c916ce067358edeb62ccf53976889deb2b06beecab5815c31592406e4eb1c9589d15ec4323c27b2517b4d94456b5ac87ffe5ab4b708d4e15892e89e0361db)
(pk 9 28 0x164db25b542bdb3917bea5fc9f7125cf46aa7c893f36d4260e80eedaa84e4a76cb9d7b1ed9f6dd39c3f129e24cadd12bdb6db7f8ddc771776c5e2bb2b0bade6b2722a7bc3bfc62cdb7717b2afe6dface4bff69b70d25f8c7796e188f891aada0d7aecaaaecf2fe0779a3a9fb86965fced4faa0eb26c3b7591fdb7f1aff0e44ecdc30689daa3b4f44a3eb2db55585dde64b9fa1d4ef6109bfb86338344e9fbdb0acbcd0eb3ab6f76dc3228586293f2b89627221b769c8aee1aed12cbac5e72cd0d817aa263dd54ba9fbe356d8eff43a494444edc4eebbfc06ca26ed0a91e3675d556b6698513141936e1ce41b7b1593f2b93f5d3e315dfe598f8cba2bb6eb5a28ee8926bfccc85e2b98b5d5ad1659bcc569f8cf28b9288a9469dccf1596f4868f70c7c7b3ca276dc5737aba3ba7ea773387856b0a9c6f301af6d553a7fb63d97912b24ce50effad2253f652269de6ff9b)))
(br 157
(pk 9 28 0x4f77eb0064d1789e62e251eff3d89f2728f9a7f1a569ed3f3ae273e1377426889dbc68fe7b4ff420d7dc4a7b2349dddc9bad5449d94584e43487139ecac2b21a755b1a0338b16ff6f556a2f30edf49c7f09f743b1545e2384dd0a269944d9bb834a59f1efadb704ddbff84ee36a93a06399379a7e3b95e56d89fb8c4d767fb6e72eba68bb1cffcf61b36d3a17aec8ded1302928bbb2ee3df5b54776acfc5db3434c2272ec36f71784a9913d96cca75968995844c06f33d9a3ac94677662ec177971675db6fa8be8edc6380f660579929ecbb178988d02bbb029eab66dd384fc24063f88de6ada9d4ec9cc1a1773a62f662ec3221ed9092f13835e7b78923cc24e23b16ca26b59944ffef33d80d129f9c69a441ca75c5c3623b096ada71b7a53ca4a90afaa3c9c562639b2cfb55d69fa4855a535c9f3d8fe52ff17a8e9d2ddb8b88e530d6dc36ca57)
(br 161
(br 118
(pk 6 18 0x5d95e375d9540aa2cf1db43a6bd367dd6f4717f21e2bae50ab51ac4fa8e3766d9472f7e84fc3aec761c4edb65d9aef64e84d875fdcc8bce26555287567cb0a73a4fcb9b)
(br 144
(pk 8 30 0x5f7f46b66db45a5fc219ae03d10b2da11bbc3bea8759a9ec52888d9a57a35a329f2ff6756d9f1311dd605ae81fa6239ccbaa453ee76a9a595a6ca76b17514562a4a568585bb8f567d5b38bae90eab79a37132574def77653715accffb928f76b8bc998b3b9756b75b3e2f7329974bb5ac5e2a0d83635a6c2f4d9cce7285d7729ab46aca26e536cfa90ad9f377eacd7e8377ba96651d091fd554d834945ed98ee95486c282a9b7bb244633b16c281a769f08f3477731b8120f9d731dcc2a024197bbde71776fab6c94b415174ccabcca8c8a5768bd94c5e3678194cdb17c5f3)
(pk 9 30 0xe4a2fd5d1d95e84b7acfb25b6b5814a3e61b91a2b6d562096b93f83ce0499568af5b8e5e76b1488c14472b5e2ba177b61d4dd30edccffa375cc725ac7e9a6ddc14c26c974ac527e819bd59e6d85d4a76edd315899178efcc06e21cd112a09264e24c9227576424d74e9cc6e39255215976b597514a386d0e8ddbd6da6e99c4e2e4c4ab3cb592f997f1b976880bff4ff5dd9f511175335c025765d4d96e5bd80e3750902bcc062120aab76932db35c712ecb36e8ee994ddc920e2a43fb430f556e83484ce8dc775a1c7fd01734e6155111743a02bbaca59b6c197b2aabb969b6de7e43936ba017b97f0690487e6378d34f49b1db8cd1c7ece945762ec98fb83c43cfc4d3756239214a2239d2aa1611d3aaa95ed989a0d11955874fc234ee844396eacc582968e4fd9b289449699ec0678ed8b773639ab1c13b72140a5ddfca651c76376e93feb7102cfd39896981676ed1bffa1c9ecedd0a7ddc53035a7aadb66e42af36844fbf4ab7187479ce9b77f134770913e0d0ee1d6bcb298329b4b334779a740e59db9250c9f8775d8e67ba2ff519276990f3f021699ec16580c7205264762ff325f6b6e03e5)))
(pk 9 29 0x98953a03855d530d382bfe7739158ede6db4fcdb238dde1a25a153a8bd945e637d8eff55416371db0a156556db3bf8760bff426ff758dd3f0aa8bfd3fd28bf7547fedd3f3bbaf16479ccec770adfaf65165bf944162a9b3239d67ece8ff755653a0b731a3f5b63fd0b62db6f74ce20d7d9b0a0b8d0fada7fa6e75d92528ce86ae4fadb52225151ef34fd2145bff9a38fe94e3103c6f9d789b66686da4c88ede8d4a794ad75a2a253f3894bcc36db1ab288ee6c34d195cc8b459f6dca707e2c79b77580eb5a2bdd3670cacdca73b1cc8e06737a34c0610d145e2753bc46e03967ce8ed4c03516aedd4d264d94c9d39967cb36f8fbadb70fe6df4a118a0adfa7b6aa9d8501cdc3765e53de9eea2a72553af5346ea62b2622d372ff815bf59a4744b28880e15f5a48aab9b543e59e27732a743a8bb8e60e7b705a1d34e57f47a98ecf6499f9365adfa3721c157ec491e071d84f23391cd4d1b80e537c49ced39d34fc13d3bac6e3b53a24908ee94c9896399d2489a3ac2bf4acf777b2bb14d2576e18ee955b39817d6b698ce2a76a99afd0640261c23b555e41e70f3ef63b9fa447b8af123dbaa67580d922d11effd2901d3f5d))))))))
(br 160
(br 80
(br 132
(pk 7 23 0x1f0abfd4a8a155334dab9d2c73770fe14c2bbc89030592c091fa43bb9024aa8e974168925bdbe35d9679ee570a659c7924b15e7e4fc89d38e28e4ab3fe07a0f49c1a5dce8f6d1ccdff3ec7c1fb684bf63b962cfc70ac9dffc91faa44b127fb3f23a1fc5df9ce36a429db853bd8eb530ae73764f902c9b1)
(br 126
(pk 8 28 0x775916c6ad1dfc0ab362c4f6df464c0bdd6d0c5c7b1f05262ef2cf5da46af73028f9fbfc1e89ac52cf7ff61496f67bad6b17f9766c9b2ee6acb480a9622e3d8b4a63f393fb53e351725c785bad1ec9deb8d4ba704d907a4712da80bb647f3b48ef9a9915a94f723a7edb1f82b87eda0f658311e91c8750a55e2cf47e75a965743f8a15694ae276aad4158f48e3513365fc08947d8b36e5b9c542b43d0f836dbf1a2956ff5a8991caf2f9f1e7c1591c543b96e735c23cd91162ab776d88e26119652eb34ae9ed3f7fb9cbe7186d6a150fdccfa1a423f52b7df589a96158afb652f734abc67855f880fa79c439592e28aedb297b96856276b92c15eee3ceb7b15e1a2bc0427361cece7cbefd)
(br 122
(pk 0 0 0x0)
(br 102
(br 180
(pk 7 22 0x9d1309b0a559d773db40ab7f8c16f1f15dae7ff4890c84d13ad23e6cad7b3ecc47a1de27d704fab38ddae7133de90ed7ceb2fedc09a3d35edb3f3e37d274bb0fbf44559e8913dfe9764787c16c945caba2d0e7e9760f7f8139cc43fedcab7109afcb0b7ab7688d36b2052acc71e8dfad455d)
(pk 9 28 0x539b022e99d8dda7efb30a4e9be35cddcd948fb054f8f86dd8f83ed77fa37df64f8dd96d4aa032cf2b375a7e9b8e889ab1f83b7eac5523a13dc5f67f1ae8eacad4463fa253d1b4b3dc616787eebab448fefbc707e7101a5acbadf64c051301779564b1163763e6dd904aec973f25e93f4baa6559fcf633acbfde03a8e93e3e90a0125fd881e71b1c4f164797e1e881eeb1b5fe717b35d3f2f8ef56f11c49ac80a6ed320358bb011b4eb3f433e980a7d8f80dfe9faec238f4533b710ec63fecb3fc76be29cb3f5f476cb4e976caa7189b0a0b474b3d2cce201b68373d8bb890f476532d6d225fe87a52eb3f8ce4aa59e31474376020642c7ecb3176bf9ac15eadaaa7293e88c6d155a38c29dbe8101ed91fe73ac413851d638933b36ed3f13e5d1bcd8d1e3a0b19d64bf7e38acf1a3904ce868e76f89f4c8080abf09b2e4282691cf65d13da53f448aa00fd84c59f850993a7446139b4fc4f4083f0554b1ea7e33975651d1d9029d7da2904e2c11d1d37c6a7e82c0d6d2960fec89fcf1a3fdff2e9562b235029b7b94fb46b98a289dfe8f5a4acecb16468fc0f4fb563e038d7fb1f67e1bb27c4f9388cd77dcb0edf3ea7a1f8458f9c5b7e7b1))
(pk 9 29 0x15a0a2fc0bb22cd7e7769b3c6eec85583ce3b2222713df6a2edb837d76eeb5b24b3fe945889d867bd91e4582815c16ca3227a28f471b88fa7b2c3f133fd3b5ec137db474ea9d9111cc7a0f53aff2dc1dbe4cd40d7ce13c92ccb8d0398fcbff9f89766d413c7c317960a22cebc023f8ce26bf5ac9f01ca4dbea671a34824995aa287f121d8fb44844bb13c2ba4739fa9965fa5b44595c4fe62f459e03a1b3fec8e13cec22c7a44b89a79c7e5b7a46935a8140c3fc9f89e71cb047fc62eeda6eb0a87a692ee29dc5da997e3d8909e6a4559e7ff398126c3d0525e49fa3e4cad44ead8e16dff298d3cef5c73bf029df649f1f0fd1bfe94fe3016567135d9ad2ab0f5aac76dd6a350cf75a3da4991c0b4b5323b1afd07366e919dd68aedb36b2d52d646a2a7fab21a8fbb9a5f1be84e253fb1)))))
(br 126
(pk 9 28 0xdb69059d787e028166ecfe929455ac5b3bedd330207bb6e62d47b8e3518bf10f4be1fb3e739e8b5db66bf4a6990b7ee3bc78b753a2464990aa3f7a21f6c961e88deba91dbecf8c88f8dce983d9b16b2b9dc151ee383dad8fd2dc6af8caca2db013162b2656a9b67f488e4c4da2b544fee131e80b2b8f18b64f9d767d5b4788e7745a6f616d3b1b4fd15be339854f10ff16acf1eb0ee6f48b6b52fb3e0247c2995d9f5177c6b503454782c022b265d6f139854db1ea8cfc539600cf5ec5b3e8ba69edbdc965b0af44b734c68d49958f3845ab1335e98ac0227badeed52993a883f45c6a15ff32a82bcb3b97dd60af75ac2a604770255b20403d895b17814a444997aed50abac6ae31fc4c15cd766d31a8bdd6f76f1a3cee6042a27b60be586bb60246767c4ceb819ce2380805033a48d8a4cd36a97d6235135ad45dd6f7302aa80e6ccdff00545dcc2202fb8d3ce5701845d7035559b29e694c04538afaad6e651eb02d4d4ab6fd08e770eec5ce15c47c28b7db07c0601b695d9)
(br 122
(pk 0 0 0x0)
(br 132
(pk 8 26 0xe74476ff51e156aa2b4a9ac59a050aeee2b19cba5f2ed361f1dc7a014bfa6457ec390eeeeb2b65711b855f95bfd21c8726e8e0f815cec091406e319ac9d14472edcc0359153513b1ebd694a553b4812ecdf07e6cbf0b14d1bcebf76d8985110180b2d36bf53d364967fa4f1c2f116871be15481158cec2967afd8f3f289814b1cffd534d8ac0a5d9dd5b0f53d058d42b921ec5515eb9fe9cc3d45a647a9f69760f87bf1a7e13bd766bdd15190f4bb2fd169517ff)
(br 162
(pk 7 20 0x3dcdc7f1d8a23537264be05ff4ee4b132fd4bec7a5b4acba2ace64cbdc7a2ac7a2a8a7e8b64728e91faff4be9b15977d707c1f5bb5c865f469debf1d9abb48d4ca6c2bf5cb552397d03e0a526bcb39cd74dfd90e8e91ec9657eed55b49767e1af446bb70774c31273d8feaab54ed03a7e352f94c3d16d3f71735eebf8c5f7c631db9fea90d793959f4188f48e13e9ff)
(pk 9 25 0x115dc4e5d31c27dc8f59545f4dee8f59176037304f77352c9d822e2bb54f4862f61e048b7fa116e45b0aa8b9c472d2f6dbf3915ce1122cf1d25f2927df6a6c77e9aafc45b1c9f67ce639d2698a1a9172092d7b45d93ccf911ce8ae698bb8f299a5ca8b9dd11fe914fca46247edcbb11cc1f4da58ffe7f9489e7328f380d8f932c463d158edaa11271a9dec915ceda2518f3026aa642b9ce7e53d2695d00ddc1efc653b53f6ac3f658bb3578b4ad54d92299a5ccb0c5db42a3c7f648056a9f916ab0f472861abbf0a5173f5b71f46ef5ca50f4dd6a2ffefb3fd0247bb5696dcfd3bbdc4f30216eeb1e9676495db75fbec2bbb9cffe845ec2f29f3a90dc861b3f9c9f6658e415fbc7044223d768dca407ff2e832eb6915bdcee7e8d6ac147cff44e3fb0ae73f4015fb85b2a2de944e75aad673ff545df194c8ed24c2792739452c0a5aefc5f641373ff53d6f4bf1310ffd28a2b48c5dc8f0238e2b9cf6a226ff5bdd08e7265905b50f6acd04e49a833dfcfcb22fcd5fe278ec45967e848606b27c0215405409470ecfeff43d536f5ce6a83fe77596e8f7aeadad696c913fee56dec7b7738dfed24d320f41ed6a7edbb484dfa5b9dd2c47038d))))))
(br 107
(br 122
(pk 6 25 0x44de7111b74ff4478f08938ac16bf15c23da5f7d46f1b06f7a539307e8b9e312379a91fc329d7670ed40d1c7c89b46f3f9325dab4c0bcd3d639474b3bc162756a633)
(br 158
(pk 6 26 0x449024fadad2354eab44ebf53d2df68ab2debacab5394f657ec7239e65717ec423a498e0256cfc53e5591113afdbd5d2ac9845edc3)
(br 185
(pk 7 17 0x15e492900a58c3848a63462ad53d696bda256a03478470d34cfc015d1ecac89db9c3f31bec95a57212afcf8ba138c52d25645779d332a5a354c62189d9758eb100dbc162b89aca27fd)
(br 203
(pk 8 32 0xb564457e13891997f3f125ecbedb945cb225653f58d327e9623a271cb12c67e330093f8d376b4c29247ffadead49f8188e112611d6226ff6c8b345fea69966533be308af84d95eec74250e5ffc713d71a9fac416e1805b72dc6a157bbbb0fad592238994e0105b74ddf6f83427a857b15c2d6a95bea53619bb2c4e28bb797556eec92a6af20f078f4ffa55a9a3624d2f5e22b1248d54e5d302c5bea96654a1b2dc476f44d4d121f64ad7c4be67847e130eacf6fab1dbd32f0c9d2ba1cbe61010af6264daac80d17cc2240a7422de278f6f32fa9c684566242b264692d7e451227a53fd3307c0335236b49924ad4f63179cfc8b)
(pk 8 30 0x21cbaf8c4f3af7d5ee22c068e8aeed188ce5f5a948b11a3dfc497457eb53145d7f8eb19f8ba5695c9ac90b1bf8d08126df6415524204ae53b222cf4ac8b6aa986522743888c5bd7f2c84b74574fc148d0deebbe35af5a3c27e7c6f2b8df0e98bbb44766b7a2052403268ba03d14a48db25f53c2009a5bd652cb37f4e5362cc20a8947847490cf22df530dab246f965315d9f26870b55eb2a77b0036f58bdc4f7d8cd7e522a8dd5d297fa319fa595e2b97d6a275615cbe8a8933e2078ce3c6053bc4e2be54b59115faac3e03f3)))))
(br 103
(pk 9 29 0x55aed8eb521eacbedea328ac92dd856233cd2b2c5f995c9fd34cd23b862e89c5692450af5af625a4aaf9cf355afd191fc761501a7467929753f0288b2f83262f34f71af8c654687ca6a498b8aed2ebec574d98b19d5cfca6d92ac93cffe8928d5ffb84b1f008cef7127089362408bb05b2c96380d9467bf42fe3545806c97d8e336119e788fdfe8aedeaad95c32613731762dda250507eafdcedff4f65f07dc61b4fdbd05733e3f564e8dc57bfca47bdd57142ed7c57c7145a2881e4132d5a4913d3a0138b864cbfd4686ce3639edfede70147fbcf56719ceab8acadbe005588f91cf619e571b9c49924bfd46d9c71ca207b1dbd45c90cf457d499fe8ae9f9164fd1e19e9f88c0a716ebfd7c6ed47e6ac9db14ede709a5600f0c1f2b867b9d7c29e7870ed36277fabf009c56db1c3fe0642af715ed9a5b6dd89)
(br 117
(pk 7 25 0x658f6532aea508519d8475dd79db6718bd3e24db2a04cb7a92ca151ede7f978c38f4f58778bbd756f347ad454b1b211655f6f43765904e7dd653e6bb4a146abfc505556494b5f88bb69a67d4d610a9fec28fd22b89574d26a0af8524ff1f057cdbd33c8a491bff4ab0d8576cbb)
(br 109
(pk 8 34 0xb6439ec6ec24e22a2e33205ce9b588c4e2a746804bb66c4bfd651e2389c5b33402d57ec509c55e611959f526e9af3738cf1586945f749b1248cbb6e88f9f33ebf354e20101afdba2d62c1dcb02eac7ce7718143fceacc4876311982d1af1739c4555887fc739cace7fb2c8d7cc49593f50211925d68f3f708679376967341ea6dda3f29c6652d85be713453299efa9255533f65da7e8d7fcfb559c46ebf1fc6671b254d53c3f5a89b0edffa02c8d231bb555a714b138f52b6dbec678041a15c7a2a6c8fa6b7878b78cf065b6560d7fa9b5d0de15768352ce2db8763bfd199edfef313d9a570039b0593e71204b3c02f362c45debdcecaeb0ad345767c39c8ac466fb668cf5f805fa5db6c4e3d4768f06b75e7e2362bfe3)
(pk 9 30 0x9963d0e6f7c7d6657fa5a7eaae3d7c899b0cf1b6d94becff2b139942bee7fb840144afe9a4c4a5262c3113d1fd6379d788b6132bf4a46e36f72346d1347ac43f5346f97ce37b0cd97e471365b1d9a977fe3ae0611158a3fd8901b86c2db37925f19ff9ffa87e97c654bd714bb73ab48aab58b799c8adbed1bc23c5316fd2ed939a251137da8bf9b1343b6c4f2ec762b13b75120f5738ed1f9f33bd80adc3cf9252d3d1aad628555b76a1db6fabfd01bf4ae62d4d1f0a7157eae9fe9765ff3227c43787e350db35edba5f75bfd6480dceb12588a24be2713c22b1ff489f729dedf678bfd6f36e37ffa3637e68964f4757e0124d342715b75b73aebf7da9c4d9abb08bfdff8f38b888465836e7cef53c1a8ebc4b4674397c4dcba69027fa763fd22924d903923553fba0ad2b3483dee0d67d765891e299a491fa409262a35cedded037fe8defd14e46250e7b38c3f61db078c957efd00bec56a5ff4ff5de4b00b78f398bd897e75c1a225f1d89cfa95c6827c58af45c31a68ad9)))))))))),
(br 165
(br 123
(br 112
(pk 9 36 0x59c97ee27a8cf7820f805e5ef9a778fe51b18d436f35f9e6b119c78c4401831153c465fc9c0259dd758c7a9a33a1d77dba178da1cc0f9189ee1923c9e13c5f041af3e2c118227e69074892e30888f3a1257a9d0796a2ce34e8da3f9e6fcbf630893805621fb5b29bcff7668eb8773b493c279893a673c85d0682968906f28489cfd534627529bce0cb16377ba7a875387e71a0ed8e7a547805074e89edb319cf461b012f35f9de0a39d298c7f376c43fd343e1b28baace26f9cc63f87ce702cb8f07e237e28c7bcc40e9a30acec79c4e3fafc460905cfdbfb08bcbdd2c8102a0e9d1c695b63f9debff78279d7e45ecf9cfcf16f4d2482e95df3ed4dcd20cce3de9a3119d62833f41777c144a6a79b559c4ce2c23ef3ceda8c37e22c4d23f45e20b93283083e7a28233932bd5b60556cea73e9239210efb56a087e7da4e938c969af30d9f71e83790300ca1139d54edb39e95ce3779302f7b24982df919c4c6a492f8b7fb1d60bde27b3ef369770889e75f917bec42834105d1eb115)
(br 105
(br 89
(pk 3 3 0x186668295)
(br 101
(pk 3 2 0x6bfcf41)
(br 71
(pk 7 23 0x26137d1113c3d4eecbcfbab13d0e20904c0630cbeacabfb13c77675688c95ddf580decf4627a0ebf1d9424d6ad4b325eb5bb21d074777cf4487c904687377af135163117bed62d7e9194468d2a83899c4afeb2566b24abbf06509d2269ddd1009f61d09b812af9e1b)
(pk 9 38 0xfd0c729dc75c233acb40677855b6825992df4846d58f33e198eb888cf0a8bd6ad558746ba57feb6dd04b3297669dccd8f79ca67c5eb9f11e55f08b2a3c9e69316195990f94ee9ea0e89b045948c4f554b7c6687592024eb0319eac21462de994982ce22f416db0c7a9f7b756dcf3e97cee9addd91ee788bac0af2a2d2adb162e765198120ca74ef1347637796d9332df96ef789e0b1f63717bc9f64f8daf381e3ef5489a52a4feb2dc6a89a54190fc6af25780ceec327f3e1ba541721f5ac44c3f3bde42abfbedb60c96e634246d2df4795e77555861667d1dd7c161c08b43f13349a4887e5ec3792f9f4b78721efd5b73eac22f2eec8105a7af78d5bd73cd79c68227c1c7780d9c77438d82061c9ab41f8975b39ed467134e844bfad196f592bf09f33fc9d6ee116487c3219c9f9725cc41f8d9ce71c166e51f5a323c7d9a839ddce3be08947e23a2f0aa972bc8d073fa31108fe9659e44eb4bdf857a0d1a3a9ed8b6fecab0f8d2447659919eb31f6b49ec7ac592f282db7d4ad6da08db03c62cde782255f9caefbbb0643e0b2ddcf6d8c506ce1da9e259d274980822d7e57a556b6de4e327d1))))
(br 111
(br 106
(pk 4 10 0x8d36f86cfd05ccb3afb32b25de55f9012b1)
(br 140
(pk 8 26 0xf22727aadf90bc89a61e592e9c207bbc779e33cb8c3f0ef37cee718dcd4713cea90d4f1be61690cda29d4f27fccaf388dc661f1b5a40431889393e51c033a29fcd0eadee83f72afe75eaa9d719a1fc9fc539fbe444ce73d1e22370fda11b4e34e8cda6fdf67929d5bf3652b61eb4e118d2befc5fd3fb91a4e5f9cecd0674b750ec38f3e602113305c8d53c7f26b199684ef9d11f7e8dfb4a29d1a2f13bef2afe09ee3fa6ec68d7eec4790fc6ee73bd4f648fb4ed858fdc1110124c87ecaf369a3)
(pk 9 35 0x694a7184fbf6f4a3c71299dba1b30d0e2afc88de74d46afc67519953a237e84f8a16cb104c39cfc9228d98633fad9af73c94d4a61a1c6aa33a38cf2488cbc537cf0786df79ab69e8cede86d6a61a1c04bdfac67baf0b5ee270d9867efd5ba6a9b7fbe12dfbe62f51f763a92d394d658275edcdca713c2e534c4ee6502e963cab5f89e0151bbede9c6c9976d9cf0bc29a14891f7f3a4cbcb34f322c02956731c2e255f99c47b42718065ccf12e2cf7b523df633dbab51893c08f3e756a4cb34ef19f2b9cca3663f7cbf13e0844d395e69747d181b9ddb2fc2ffca194f9279a78ce318dd90c7fd0f992dde490df2a8ddf6d8bfcb04968777d0594ef2788fd556c979e9e5d1c9f2745ea74a4b916311296a9a8713d875bb0c6dbfc5cdd8740b79e707fa43127862a68d9e516ce5fa9dbaab5188c4f693ba18c7e7e539fbe653bb1d2f04894d650103fa516d931e278c4a39c61b00a8c92173b1f)))
(br 109
(br 140
(pk 8 20 0x155f8dd8e3e3f9fd1a94bf334d89d59ad4883ec677932a791a0a7be5d3e3c14ee7783f14377198c024f7d66063be0a03603a1116d36010882f38940a633bc7e10de72cfb03150457f4e1507e5e3e508bcc0a27236fc7f25e3995280f246df7dc11d7a9e1a15e690a1b9be71915ded0881fb328a846d4233a1123e2cb28b2fa300a2de2b343eb5439dd8e1f9979e9e544a7389c3f38feec403db)
(pk 9 31 0x1160c9248e380c9956a359ab50fd930e3f82af787f1136f84facf0e3f90daa03ab00afcdbb453747f15371c63fca12ad654b71e3669d4e3478fe98bb24078b1d78335f9b774d2cf2578b9d1ad529aab8b979e262e59def87ab5a9efc92dc3f66a3c9e5585ca682b3870192db7c78eac0a01cabf51809372dd6738df53a97e3f588cb578e31aadb77df055955a579de014d9957e948a4f2d838f2b9e55ca82ea69b87e51abc8defac4d455e52f2576c9577c509ce04afc7505ca759a8747ca4f005c61b916685325371c150c82e75f3c8713ae7f791fdf0305cc5f3ce313c279a8078f144cb9f9218f289ee74a51854b632d1b163f89eb9c0c2a8a773dec5a2c792b4f5a845e397e849dc15cf223500c2e7bc8bcee79c6051ace8f7e5c922b2b35ce4cb424353c173183294224e1fd943ba79ceebd6ac726b36ec5b73d551a8f79ddf9929b5189d142b3a0b05c9f5629b674d94e47d1e56697e4f05e08e703059de16cf1fd368f3aea7915ad5b9e4c832772bc627131afd9282c738f6c3721d1489286f05b66bc92aa978f8bf11b46acd2a6df25168819d3895ebf37cab12fcbc17265fa3cf78fa35f51fc6a0525f302e73c8a358328d1387ef3229341db6bffb))
(br 189
(pk 5 20 0xcb4d156dddf3f4cb557429049d72fc8b8428f53aa0a9df5118c5921b)
(br 122
(pk 5 15 0x1526f1188bdee8f7da0a9ae70fe8c4f7911)
(br 102
(pk 6 23 0x930735dc1755ac43f790abea67c325ba3c778a55b55e445efd645e79fa4bb8cebe708a08429fae7a3d8e2138dcef33b3eb4d09cabc44f)
(br 101
(pk 7 30 0x209042d1d71781c791ff696b1210eeaaeb4e89bbb9e2720892824c2af2ca60441fb110a87e5b0988bc998fb26f30e17859ba2173c4e1d79365a373e3997257cfb0dd35e5a13a805cec97ba9eca33519c4fa0b469d73bd063dcf13a1d627187ea6a7c4f32f98eac77586dfa95)
(pk 9 35 0x7e9308830e3c88b48128e9d8b31804798f009c55b5197e56f462b16488f5341faaccda13174e2f139e61f29971cc7b13ac14f36a3cbbba947043ac7fd5924c75e5e7877cb4bd64ac49cb84cad804b174b3326eecc7950717bdd3d05ac7ad6a9764a9d04444e2a51b8c77d2f622157c276d329d74f4e364b1d3e3de5ada156a351b53abf63a5adaada8cf7910a9082a97538052c6a8de71257ee74b343a9a3b9079dcf1dfa3970d88cefd340bbbe2a138382a774e87e155071ff74e7b8c1f9784c27839401e0579fba2317b9c1923d86755aa5facb1f75f234842123f655a3de5047c1957fde4cb34ea4f96e49a705ccb2eeb0dad422420b44090d39810ff9084c440aafec10e5c908fd562670981317dd424a14824fd4ea9c62e71577c61cbd18ee460b9308519ca3824b93bdd7c44421f953293c31c425f97916840b956a538a83f2efa815ca77bebf7e6f1)))))))))
(br 107
(br 111
(br 139
(pk 8 21 0x1f62f396d82c9f63afd4e255d325bcca0259f098e1ac1a3e8cab0d4bfcc4a359d197cc3237804ce92edbec20bb1cf74a4cad792b8f3ef646f4698c3e7995de4264b7e62cfbed0fa7c0127d74f39ea3c47cb53bca9e5793e2b999e6a371593cc8945b6d6585e6ca5e4263ac4b7218da3327daa2331eacab2f24bc8c597e57678a356675c75164422940ae527cde023ee9cae5385c1)
(br 124
(pk 3 4 0x11e76216525)
(br 102
(pk 7 26 0x3edbaaaad594eb836125c9f569927ac51a0bb556d9ad54f742632b74e962dbbb62cde9d08a752daa207a3585bad3ae38824f5b90728c64be52f3085f2d62423a8afbf4b4e8daca338459790c3213d8e961731d3d5a96e572d60c2117a5fecc726baf7)
(br 133
(br 146
(pk 7 22 0x672f59d59a25c9f6a5b86c45844ce9fac5f6830c3832f3198f7e41d6ccae45723d074641cad979305c63c851e3611abcac4635782e2d2c6fc7793dba3f8578fca851327f4b8f187f338ccbfb131dbdc5c886f90a069146978de2fa0791a9f9b429aa489c1)
(pk 9 29 0x185bc4f38924eab11326f58912cf0a82e09e7697e46f970b09e2296b575967cd660d608ceadf7609e2b8bcea9782b712cd2c768b3279866e812338bc967471e0596c27b098d622115c237e2fc91ba3b826351a9d2e338bcad6f7769d4b16e7e013bd16f8b06cebf21998c45ddb165bb7857b16f52f1c0f803e4825ddcfc82929d594196ee4dd59fb0a36f82c1ebf20a4a35620251e4693d9237cb1bfc843825730da95bfb0aefb63acb9a2c639e70911d71b19d5a350896c9f3cb6f861c759d9a1605f94115c5e3542e8b62cc7eedbca2c826a02634a3b11d7638352b5bc2ce2de91a04e13cacc98f1662da5ac67e7931e5b92d496e7eceb592c6086c6071ce22d9cadc0587e7e02562fb62d2cc6c941a4962e2dde4f38e839451cb9330898c341418cf94c64129eb1c8d41067b53bd2e0c8b73f0cd5eb275c7817c70d94f071898c9e95fc89f9a9e60b1fea1aadc2bbeec431e7f04fbb22d89b25bcc29e9967e9281))
(pk 9 30 0x1bc1fc731924e51a43652cdf86afe8df62965b6eb6d84ab767afcb68d2c58d40f71753c9259cbe0a9dba432093d2cabcb0ed993bbaa966443668d5f6ed4564a59259555c0f2aaeb957e4b2813c81283309d9e3f6a325e5bc2263a128a8c8b6f2df052d8b7b9845a024677d96ea35aed9850d3a7b8cf64c70b92c6a5e908423ae8f1c363796c171872e1a9db16618d06f6cdbb5087c9e65843ee4f674c74b8cf62d3a215fb08d724eb56c671a8460b16fb05c03644c8366a1179db6143d52d5e4231b830765bd384fdbb24674eb16b22141942a12230dbaca7bfd68edd516d8b3decbed244656a2deab1d3a5b878c87282dc8bec8182c962cab2788adefb388db6d6a11b20b8df061c4d6343b08a0ead8b31acd89da865189fba6e837569ea9db711a2b162f63f92ab2cb2834920f298c791e63b798b9d5915c00b7afc5ec921791e63f293)))))
(br 124
(pk 9 30 0x11a613551ff6479be4be7c5b53695aa7a74702b1db61b3bd923910a51851eabfb1e3638bdb5649f6fd469079d48f691a762d2183e065580ece35ed239f1e331aaa3f5efde814eb3f6ce778b656a533f6a53b7bba0300c862f3dea7319de5995ebaa1f59eb63bdc8c49f94e442f156e80d673b355ef39c7275a45f2c6176cbd318cfb110a95f855a3508d3ca7a51d8a3fb312348c8d5669f809f77e4391ac300f56ab330db459dab869e51caf1b192978029f1922dfde1f25c253d3cc28646cc5c8dbf16cebd59904e90554dc94f2c0691c73bc8463fbc0a3b08635c795b0869bac0a10c7b1c6ca76f47bf09d8c37699cebb3a8cc28656c6c78cfb356398d59886ef4b01d5e5033f4e43a34aa01f94e20176ec56c598d071788d550ef4fcc672ad218152f94218f5311aaac333e11abc7328d995af4f4164abeb229e58732d954861b56e55595c7ebac069e8a171cef4780c96e33e516c6175c5b99d294ec659dd53d02afdc729c07bd3bc150b50250d2cb1d5daded325b2c78952d4d3d46b4a3d921f17832b28248447e12516f1ac1e3c6257ea7ede9161d78d1b104b0d5c5)
(br 122
(br 126
(pk 9 28 0x1f6f5ef6128b475478e8201ab6d0a08ad6eeb0daebb4a79eb420b1fc566a22fb51b078bc36538f96d8259cd54113d86fe82f355f0d436b397f08bd0fb81186a71fd0ccac5e63f24b41e0125a1b309aa64f784457e45efb5186c3f663cf782203f2c75d0da55da82ade68991c52d6e1b4fd2aa356d0e974160f5eaeda607cbac762e8c6a954fde441d8e9fb745f4ee238bfa412b0d88ff21ba62ebecae51f682b99bdb4c811be3d43e2d285538097be1c018da5c2a30e3cc6be4fcbe2b30f56b42120c8096189afb5186d0ef77bd5b15ece976699b7ac182f7bdf61ac72bc2a162e99767a5989e41f5ba9c5e4c855da76a9dba2f19d3d0a86e3d46ad83f7a81f16e381b5b8540c458f19da31f266b021e37f53d8256c0601cbf78b71c08fa7e15265daad86d4d7a93c0551e0f0bc2bf26a7bd0e8201d6d9a2335ebd436278af065187cfecad580121b414cb07c7a991e06714a8049a8bc98278e2dc0d8b19c37c5ad575b1d1d0187e08b7f70ae996d0b2b42a0361330bdc40347b18acd7a1501910440e582b5ed90ac46541f350892cadda51d1e76c14f4532b2ea080c1acd33169676aacbb4d54e23f2fd)
(pk 8 29 0x255da56318952b0da7e9dde856618ccea9ff68dd1b0688d0e9d2bda3856175f158ccea36a755b695941acc2b4c8173f8beef4195c4fc82b74d95c663141c3a3b5573f436117d1e23fc855319593f8236a6d653b4f0acba2595d59a9e4bf4e0adfaab2f3757a8d4863fa75a46226a9c172e9693f55bb4ab9518b163e5f930c4c69b534fddabf3bcd1dba331fd4f302c28f0d8be8c539da0e369fd51adad09de0ba08fe31159e69e9d2785f965bb8badaa3219aa7543ab706234e87c89ef11fb))
(br 120
(pk 9 30 0x2f8ca491a97aad56d7c5fde9471a2f919076bd5505eac2b7ebb4ca63b568c562d6e9babe46e69ab5a4b88b62e9ca7b38d5bc51c4653bf45b02ac66ccfc515796fc1ba6227481a35f2527d37945ffaadb1ac728cac3786fa3ca4338c68ad07118606365b1c6d28e7556fd0c453a373ebe6629d7c2ebf2608b135b52ce27b998ce0bbf4c69f95c28ece2b119eef2ca4c22fd5f4d8fd2ba7eedb51093309b434eb6a75625f95cb16f31a353f1145213293cf2570289aa34d884e77aadb3ecd5a899252e3898cef4697f296279b3cb32a64558aecd3f56a9bb17509a54e84c27678d62dd95623e0599a579f8b39d9117c673ae4690a7416a38a416392996ad9f16fd0a0d2092ee994ae55c51309817ba1dd5a280a572f4c65ff26697c3e2fab79457ad3de5dbc20adde486724bacf56ad8c49924b2a2898fd216059a0bf6d33b445dd89e98ba358b6aaa7ea61563a9c134b39211e3028c71557943acfc167132e388b451aad456653331e9ac46fb34172b914cb4e0b3880a4405ed5888b05d6acd1e32d594ae211f0866305ab5ab0ea428c4ef5b54f51ac45a0ba2898cc562227a360e9334f70627ed1c1ab5f8ae4f95b2b2ae589e8a9d83)
(br 106
(pk 5 19 0xfb56fbc421fbefb13df7e2f2585c7db7a04f29364f26fa6974163a35dacaab25)
(br 105
(pk 5 19 0x1af23c5f362b6a97c166ad911fa0227d9c36137ec8f310d628fdcd2f5ad15dbc3e49)
(br 117
(br 133
(pk 9 27 0x630889e0129e9e4658ddd8172afc49b11c5f481404c6946779478ebf58b022369d464929ccc457eb175e17d2563d9e0173528279272ac4366d29ef345815c074e53b8bb3c94c31b456dd53cad0a8b31afeb4c580d0902a6d2e3195e7411cb2c6691bba2b8428ed391a44c73380c93943633fec8266e52f00c2e0ae33bacc08152ead8bda4dbf94924ae416474381972bc1665a1433a85ca6046597c2a62487c8b32eec68cd85058e2b302a6cf82d075fb759a22fde6133d620b8a14cb0403a7f215b752983c4598d4f05b341706a74ae4694f2b91a48dc2929d05a9c82eb3506a2d81a8566b1d4c679aa5788f920bcbbceba7a59e5ab620b8dd36ff97d82ee6ce530939f31b421d1c0e34ef824ee1392505cbcad1bab18f5602483c0a0316d9f1e307cce63a0f97b983f3455b0c1ad5d3cb97ac69e6997ab1d83c3ecd4a2279142fbc41267cbd2e9b28531f7a3c66058b2afcc13de0ac24bd331f34f204e537403a6b388b8cf56c1996611b6f)
(pk 9 25 0x7bd07413931837aff93dc265bfc892f395f532f58931608058236410b9bd02e2a8b63b28f845812411bccf0121f147605b6789e8dab1bcbef5f2e1e69d62dd40a5d7e65c721003cb4e948a2481404e5b525d5b559d49596773e20f4f55cadb3d620b410648622e4c82ead2b4422f264ad5f4d9c82e574b91aea8d617f76320da49ef67c174a1f3c967ca49058363e758a4bfaf20bde750faaa4905d67add30f51250c15cbcb13ce13784cc138d9c36555269837dbe5c430b867619d0afef0ad6fa65b0df06b70eeb18c846fd5013da3906c8bebc37d6d6cea22e61a5c1906ccaeb6722e07d30934cb656a852769dab7f1852461493df4e024f78f90498c8d21639339405a2c409788172033865c1615bef410f8af9528924b9a3af0b3ea6ad9d53acd1c88b3aa759bda318f83f462f0b72f56410be9))
(pk 7 24 0x598b411f31b0a983551bf4996854e053ad37e55a45633ccb6f08978fd26c3fa5f93df46c58bcc6de1521d9c79ad1b00def05b22c36468b13deedb3d8b1b4023382ab326546fb5fac5856a4375e1782d4e96a622926934fbdd4e41acb0121710d9))))))))
(br 99
(br 120
(br 161
(pk 8 24 0xe6fd0e4bf79f504ef53c87ab2dac58426643b192c0dab7177231828f1f2f78f19ced81a7d56ced30ccbfad205ce720b12b1bad74e4958e834f5feeb73a0b9eed131dbf46e5df70844aa2efd0e809393bc811f42cb6e2d5641cfbc5d3d3743428f2cddce9f12cc651e1c1a06a1d7d1bb9ec45fa7d5e12d358af8ab7bbde4a7153c1661a7c824a39de40b6cd2c74e537685c0d29b4bf4ea1ea6361b74af2f96f9bacaba6953711fa5f3321cba33dda5bee646e6197da4af849a1031a1bf4ea9f5a4253d3f5b71ba74c72c73ed8985cacab3894d873929a7bd75077a534dc2dabc5d2b2c58621ace72be2adcd3956942fd8ab5bc0cf73bd37967ab00e9d8c37a9a10b4dbdf13ad9affd266956e5fe75e94101e529c2e2098b3f)
(br 126
(pk 8 23 0x4b92c979a2ceb7d94b79a27942b39c4564a2d89c76f17d0fb46968d13bb4762b6e835cfad2cedb22e4103a6669ead505b02c691a78cf7e3a992809259598ee8e4693946e2519994606b3b6c99da0302884563b6e8cf2516d9f2f806626dfbbdee71eaa7eec40c6a75c5de2ed250124d8e468182d626efba9a226313d56cdeb02dd1b744fce0b19b78ce34f4f024af787d6a0315c5316eb3df6ca3971d1eb40a6e97734a15e220fa69958f670b78b92ecd037bc51cebab1db8bada974a25797f93c36c9e2ba683a8c970329ffb54a74d53cb459f8f5e037388bd1899ebcac318a82db83)
(br 140
(pk 6 25 0x3de46b2eb6d0e7d388bee5d9fba3ea845aa6a3ab6d2033950d6a2d83c1a431b5a1bf7764a22a8fee4b272ab3a43a5d43b8b835a4fd2b12caf9d3f1131a353d)
(pk 9 31 0x519ef0dbee5024b7ed19de838da3342fbefd74a30defe74ddecf0dbf46ecf21fd4dd2f5bf2d2368b1bbe529460498ef7271cebb620ba35eeefbac7d4dd2ce59c677b42ff5167bf1c048c4e2b153a329cda7d42e3eceaf9303313aecb10a2fc522997ac8832f3e901b1c177b974be51ffb6de69c16a63e456941530fcfc0128b4e5d2793f6d881a30b6e71b7e0b95a9d7a47e80e747bccf285a4cb14b518b6a73ea7ca3a66d9e32bf7ad4df56ddf83e199b93e9a2593a5fb4c6aeac45d33536dc1a0b930f90f9f25afa3a561f4dbe4cd256a61f6ddb627c18172f963ba275f98c62a68adc698dff94ff8a279ce448d415ea5ea0e2dab57ef791b94c6262bd20d20a9b3f04d7df54e1d913a8772c61e5089886355569466ecd08ed89acef4b3029fb1b9e4bb104f3b0be97bbc9f46398a9ae422fd06f46278cf73cc3273482e561f97d147c13c233a419fbdc565f0ac2fd6941d8fda8d227913acac2b5f1328dfed226b553d2d317068af2967e79677d10f67838fd438aefc26fb84fc5160c7af7216ecedd6576bc4acfd1c2143bf20c8f198b30fbe41e69289907ef20471edd3ab))))
(br 118
(br 105
(pk 8 26 0x88cfc397db63f9f504ea11e7d597e45cff67831cb5b015193eab52ccbecf9cb3507776bf0dc78cb2d42186442cb10111ec32b14f25519f5842b3e973ad585699203ab29eb34887e15d89c50700a3749d60ff2b6ccb8515ce1b260f53a959fad2570e24d3eab337ade33c8fca3f89942dba673c55d1afc4d604570ae0a4fbbe33c56187566fa67516675426ab22e1f69a0f4bfb833ab1b57e2b05de4169d6aab51a4f)
(br 125
(pk 8 23 0x440526774662d82d67014e346b18e1d20bd58c20b6189ff531ccfe1266eaac3e2f5f05f963422259f5bd67d1e5f5f8fd5ce84cf7ab1a91ac7d2ecfa3fb45fa8c5e9d22968d438176dd9f46a27bdcbf4e32d9c991376a351d1fc1f374ba3d4eb12684fc84e0861a68fab9f994fd537267c5b3bb7ec50a397144d6ea9dddb284435555688b9677d1399f310163c2782cd7585b4b66cfc50aac16e71177af069f51e41e56bf40c989ee67d36f)
(br 100
(pk 8 26 0x58da3b159ee9fa98ac4fab0e31bd5a7edb5f957672238c944e9c23e44fc897856278889e9e7589f693f12f563f943e3b1ea2f7960f0bcf1b75557074dbe4fd2ab5cea60d139b9d71e9753b26885e79cd1a963672ce561785d94ae28ec55a757b9ca9edb02bcd90be3455fb8f77d71a5c94f72675e7dda159ab3f3512efae8e16d9fe72af24abad2b4df39c369751a3c6aacc9734a375a3d3fca008cc45d62f035f96f)
(br 95
(pk 8 28 0x1145b6d9f48b7a33ce46a8277476a91045e885cbe761fb4786b27b5546436268cf53433dcb347e5a9a05639c5146ade8cc99475e5075555b5889d7e2792a372406a7a719d86d1a26a0e27a2a9a7f08844112fa2e76f4023e6a8d4162f2555af543b7afa8462a344e41f7e27e2d9e6796da767c23435a0e27f4e1739d957e743b4f4214b7c7a9075f546b9cfa1b5347ec5538344f13988cabd189317a8ff682344e787f4b9dda8d6f4e4ab21d8956ea63931d7ce106d1fc9e5f468d56296009d888984594bccb56569be2b70b2d189c7ea29599f09e2b65228b3f6f)
(br 104
(pk 6 15 0xa616be75c68172d5f83e5707d3e9fbcc2f55a9cef15cbf94a69fc1c05c276a528ecf3d4d)
(br 90
(pk 8 23 0x51738fd2b13a9c4451dbce758889be379d5de37e2d946df26a3986b113685955ba3f4575a37d556d219d46a33e3415e9b7e41c44bf379628e26a73f54d091584dbf2cf3f9e60b4688ab46782ad34b4fd7d4dbc7d1f47b5462a72f8578a26fab099542bac8f468ef01f330899dd05b9c4e446f08f3829167e1893cec75ea9d1c3f534170359b7d9ac59e03a605ab7e67f08fa0a2653d7183f2675081f1528de61a364f300a7ea7881e3faa637379c403ceb205b0782856b3c59e4c053e87e0ba50a3b7c691b84963b223f496d0e5547ab55546df979ce4b23d4d36f935a42df8ae60f2f613bc6a27d1db)
(pk 8 28 0x15aa60abda1302d946fce1f2287e8f95e012fead0713dbb441719b9c4cb79564c57eb3ad7e6aee89d4f1a0c68d0715d3f09eebcd7c085e7a6302694cbb70847cb37baf160b0289ec364ab2ac9e9f804573789a502c9eb787c1f0b94c95e6ed61bf3a8df3f3af297f3c0fd1328ed1d4e87e3f8dd8b07d2d9d85b8f1326f5082cdbbd69f9d7743ee64fd189ceaf0857d59a849d4cb141a2776a9f48142fc23deff4c1bd0789cea8f1990c2df5e50fc170f9329faf8514cf5b354eed0aa558f9bd283e051d63edf643e8169cca6210a433a87e4a538fb0876b3d6539fc9bcf07ea14885a14570c5bceaeb2fe3e66dea2d883d7c170b7da47d9dabcf30d4d07e899e1c6ab139fa5f36fa9d7a87e0559c571fdb)))))))
(br 117
(br 195
(pk 9 27 0x6129adeb35cff2d567cba79820336d05c643dea46fda3c46a0bcdb62b9d1c17264ef53ead6ba4ddb23939e1f80ca3b1d2d4f0f9cd58065ea6fb6699a66c680daa017d903ef4794c2e19e82cf97e5c42945d175cf18e0afc76fb17881e22ef13cdc8bb2e94f2cd8d0bc85b653d1b856a2fd04d91cfd3ba7921862e2669e438d9e5de10dea71b1d04176dd3348e5b67474e98e9a9ae7a365a3e894c43df334c7234a121a602433eada4c3e619f2e1d1e9b93ef54d34e10bde3e13ca3a353a0c980eb54af1a80973c3ef37bda54f2c21ef842c5a88bde5df398f30a9d34fb6aa590d7c3bd8ebfa6d272571de067bd2ed5019ef5d5fbcc1289d1c8d033ec5e015f98d7f4391b1d10e889e55d342fd582ef8a3a34bec3e6511f8bae59bd794c5f5b74e7d912fbd7419650d9ef8267cbc78c42db616f52e179172f5d5789e4a300b760acd3417a09a201b6e3c6ee7fbe33cbfa88c5d10c8b4572e9479e56dcfbd54d4177e999adb3357f213ee0a5c9747b0f7c67fbfaab2e8e0060bc4834d6442975f6f)
(br 235
(pk 9 24 0x431db9415d109e57ddf05cdb10e09c95c535334f14dab752adbaef25fd9e23f07ce3351cc6b5446ef5ef6177de34e29eac035d66a356af179a7442c244e7a0932db71753d2c3f5a8849657d238ec88106443076fbba55cb21cae5f1f674ef7da3400eb35ef356a82eb5719c8852822a695b30c77e4d3aae1adbdeb788cf5a92c67a9a35ac51afa867f586cadd34b383dc8e7d39650eadd37dc7923b653c2535eec2190d44c867f94aa33ca05bd6112d3383de6db7b83256c6c21fccba678c7909562ef947ad46d07e9afb1bea7639d7ab04434b0085ddfa27591f2c6a75d901a8cdddb3548426734066dbc4022bf263e146d328b6d5636ef94e37afa46b8dc5c812d15bacc301942a88ae5be37e0b7b1dcf5d79a9e5333c44f34cbdc195aa8d9f479aa3e19fef0188fa34e87c86d57da89022be91749916cfa57b54569d67c192fb49a4aef7b1d1e4267fbe6ebc4576f0cf0f8df8b10a88af04a68ae55d1285e6d509ea27daae34b322ba77487e535c91abecd77faf29aa67ecc5)
(br 227
(pk 9 25 0xfbf65f3ed40f1bb1ba0f4628e572da1637b89b7e43fb08a3f90129efc170ae7d43095f47d432f9cd884139442f2108f90d0713d7e8a2b82eb1751679e7910f1aa751afd86897f6574c325ac4deded34f3ab12819e5663cf38a3de357ec753c02f25f7d8bf1e55d34ab722fa9abf15db701acf4edb82bd60907401d085776fa8ac03de8ea261942db8e632b3bc48b8831a8f78b6d9ba430282bf5d143a41ac76d8144a4fb9479bd148441503eade4dea6a2a5884bea72ccf44f4788be7c6537d191b5667efca6d884d9621456dfbc6ac78dee8a73b0be587df766d11b9e728cb8bcf8fbf51be5cab873a945043bcba417e5eb0bfeca275c23563ca39484696ed586de564d24226a19bacaa35f04adf8b21deb4b97c5f4d29d4d33f662913288704e48f211cfd5e46f45b500fcdd6c2a3df)
(br 219
(pk 8 22 0x1093c9096fd55359ca7852e62ec9076558b9084f9b3b3e5736c0cca223f0ddf2ba47e55fd64af43e694c974d1115cbc2688fa7945fdf06ce42bcb25534b88bbe87e29735ee755ea25bf85b4d59c5d1b4e904dcdb2bb283e2ea592bcfcb93de839f61175054d1eeec83eeaaf3c2b0eccac322f19730b1fbf560cfcac22f21b421bf3d2eb3887484bd3442aceb54259a215977e282bab08ba90cbe17)
(br 203
(pk 9 25 0xfbba36c3b03c5b0645e1b53a75eebd469a77986a5f2e16dd7cf1f5cfa7445373dcbac452ed52f8469db63953bac6a5f4bb57cd9f25f494f8d046897bdf2c068a61ef8f7210f942a0c78577523486699707c0db696ef86de6f2727d30787c1f729d4692d33df844bc1e82a74f46a1bbf98483d67e7873d0d2e9d0ffacc7727539f2c0fc1db610d46e96c241fa4220fc10320ac77a73e99446c4be13967fc4221fbc7deba3977def6f63eac51117d39e829e9d1c67916cf4edd0faba8aa10b634ddc1e2cf3e592d8611cf8fabe1f6ac1682dda61f69f7c213dfc4dbeb3a080c4d77def2858f2acbe8d53a3a6337dbc8d186369956e461b1bbe46af85fcf21257142dd0d1bf546f1bfdeb501afd9f15de8ef10fa5b0d38090bce54fe602bde4c9cc78dea79d2fcc5a9d5bacdec24f105ef187dea141906d595e2bb548d7bd8b4167e9de219f2e8f10a774863e12273fac824d3baa719e72395ad37b9ab1eefd13ae2e5)
(pk 9 34 0x474e2a76eb089e09e8233dd05c19ab759020b6f5e5b67105d07de34aebae5ca3368bbf61b5ba568a1bd3438f92f1968eaa7bc5f3a28cd7eaef844f3a22f21b6ac946be2040520912f0bc7ee09475090acda27f172088253aac995961a3536dadb223532fd97c5588e52f3bfc5cb68591ea2425595bc82e3e3a9756514b34d2f816c5073c8c62138bdefbcadb179ca74172b8e3704b0a50ba05d5ac45d3feeaaa579c4a78398c6679e113c51d5cb9042e51864834d77ccabe79b29d16356ca25720b95ca6c51a4882e826367cbe428628c562fcab56f4997048bbba8d6692aca8885df375463cca679057ca079034dbcdd0cfc907224f49eeb2f8acca50bef32819efb28a51d34ab5153749ba6d0dda16946978bea6b928e9c2217229ab462f395365c030159b4c1657beaeb7ba89cb546a398fefcb))))))
(br 112
(br 126
(pk 8 25 0x20cb1eb10493064e3319ef047e8f94db53de28fdc93de354b41a7b9a3c6e7904ebb1012c1e26b56489e88f7c7d39ef0554e9de634f40d6fd1b4a3e78148278c27cbc587d8f60f0f92a62e1546aa738c87a31308bd118e08f1979046a259598c44bd4c4f7bfc9ef96747205673340e9c57518acad8266906b4bc66c1d0a991ecd41ad95a361e30f1a0bc45f1f83c050b39e6a56a0920b1803d0b54be41231438ae83067bcbd7e9055b4b13d3d73c5ab69c63f98c05a6ad0d8d1d4f539af9335ef0bfc94e2f7eb02790f8164f7dd1db)
(pk 8 24 0x1cd6cb10b9fa3f48b8bc3f61c62968a953a4de6cd4f43e3f4170b13c44f782ef36ee92ce00898090298c5e4ce2ce5e5e6dba70969d622f6d884e4364ca0d4d5a25adfda09e2179c6a626f92058b1abdbe4a22e29cbece05bf2fd66f58e3bd49ef3c22b392e9089ef4b147ec13cd892dc94e4e9a5884bef79759e4bca70b9efa32622830d92e7ae782d043f1e668e31ab16a353cbf259658d660b06b2f6c22279e3e78a305d89c6630fc446c35c906c9608956796a4b840486a108d8f1b6cb18383cb10d7dc99ee0bc8ba3a7a1f73c5b06478d9b2d321b3745eb1c1e2f4ace5d329ace1b7184e4ce4847092de75a27b2c9e5f8048f4c8e327f592dc90ea7a7a6a5313e090e4fcd1))
(br 104
(pk 7 23 0x264b8844f94db638f9b6c758834869edf94d8386a3f2c42e1086394e7d38d0985deb8d058ae4b7eb0ac4e790a9b6f7a98e35f30ba0bb5462a6a9c168de7857f310ac58528422de0f29bcfac3c6575373cb4f54e65314685b534bab69e8095aae96b841e3a63e3ea5183c034ec42679c6b0ac4d7c9845bef962c5bed4de60d13aa0c568f)
(br 102
(pk 8 25 0x9a99bc71e73f3dda0ff89a45734b1fcd1fd605f86b307c50dcd4d27b9e7cc7cbd1abef54081e26c7f29939fece8ea633d83d7479a0e6afb53119d316117deab78142bbcf4c8aef762d6a1f064b5a6db8d734eb13c5b7b9a79de6a77ab24a78473fd862fadf6ba4f1775427b785ba713bdcbfa69fadb80405fec993dc32e318de13faf3476267545d37378fec7dd6b74765e95c9718b91aab588885c1748e2d0cfb35827b9cee313530fd62c2533a3b9d317302f3f23ad32174e96a261f589d1d84954c5d6c170fd0745fb07e7d05d5b0c9d6e79ce5b537769d066f5309a9e72e7958c121a20315bde75)
(br 111
(br 96
(pk 8 27 0x7d156c72ff754e76961deab347c8d2662d84fe40905cea14be09c5aa8c8044f09d3431dd4beb5a8354c4ec26e75a5c4e7473f48126956d1404a9cb42832f7178772e1f901d1af980fd5f5afc4ec5a359b83c5fb9d3bcf53f470a6f59b8bdba0244eb53e8b6a7479cf4d2fc9054d5b697a3b9e1fbcf39e83cdd747eb6494c7e7902584ae793ac993a3bc45ab39e7358b3ac9d59815389d4c35d21a9177074f10249763b4e1648ddab8f25dd6f28cf384ce3f760f1ee8af6e9885ea37d73a3daa2ba9c6673b19cf2731c465e0ae81aeed9a75ea8d4049e6f11ab3436c5b7b675a9d64de581e7d4153b6fdf0adb25cf6ef9f33cc1102c95d1749c8fa620b1f381b84f35ab0ab6bfd25330e93cd6d1e6319a8c88fd4bb0a5a3deee0ea99321)
(br 78
(pk 7 24 0x265d51fdb759b62a75351ec760f478bc4c36aba36f4b77c7dc153a7bce5395d140db7e12c53ae7a58dc57d2789b7fbb533584d5fb05d6a0258b4b1f06f8f46d1a7a1f87fdcc593de41be3e8c4d7e77bcb343f05c5a9eb4ed985ba8730da56aa6a5a9c571e30fdeef2db4325b6d561795da58e8e8fe1f13df6a34ebbe97f317585b62141c9)
(br 60
(pk 8 25 0x17a5c2faaa81e7138db6eb6dd8e0ff7f0a58b68f73c176f4e775c11a5df05dce452d2e83924bf320acf15ca783c62f10af0e89e0d53478adba38f9c62256d0e83484adb1c3ea68c5df9eb7a3a3a3dd7ce97f323d4f1b87d9b6a13c226f0431109ef4e34ab0bdab22ba08c1c914ecf87c9cf5330d19c6c74b7b92c8457266db1de427d651912d47dce10e13ce4832139709aebbe1128ecefb826aa5b246c2638f25046f4cdb2794e41c730d36d9359879a66a98f511716db6a31cfcd5be267ea3eb43f7bb55b9ce2f77913c454d598faa13c0a3d2c9eed8f750ab3318ae2f38da9d631f3bcace714b2d91e5593c5ed5c923c0930bac04932d6f)
(pk 9 29 0x825d38ab30fd4f07f84ddb1535f6213095cc29e979b73a4159e1196012fb519323d8e0c9e6d402a356c4cfb8228484b3f3d14adcb98edb5373d5b138044d0793dc2de078dd7054d85bdee431cf4f36f90c85c6e74c5c6e2b90c4c423c6712cf3c080978bed153d7ba090c706b33ae582e09d37762da5bac6f83e45abbe0bc6bcbdc7e79411f14f824f1c404bb53d7dbac4d4671b4b9c3fb783cc1ec93163c6d7079d7bd36e7a3ea58f8571f94f24c1f1f020fbbc964f1f4043f48488c09ba5fca342dbb4e311747b4b1c19e7307f0d69df31f4c3a53d16cf7b51c7043741e78574ba9e4be1c70c7f75a0facf2b725e661db1b6e705c7c62a69faadb7a5d2cf46b9e272c0f1c14bb55f4bd4b13c45de2f7317ce1fa0b2e8326df13dee96cda311eb10967db0324660b55ba1f4513dd792c22098f7dbef5))))
(br 90
(pk 6 20 0x2b9c6cd2855aeb0afe2f78bdbc063105cef566313182a59fd53c990fc861f23c0c2307187ee5d13eac8f50a15f9ebf)
(br 72
(pk 6 23 0x178ffdff341abfedce630589c2f1382cc7551d794ec266e613189d46b11d8dc898ff50369c7afc3144690d4fef8f7f7c447f3190d4fca422d9754d0f8aedb36f9e1b)
(br 160
(pk 5 15 0x7dd887c8622822f139df5626fad3a0f4a9b7a8aad30c57)
(br 76
(pk 0 0 0x0)
(br 106
(pk 7 32 0x63700a34e246cee50853af080906b1c5b3eec5075f92cacc7fa90e6528fed863b068057f062f23c5b1b90c9fbe8aa68ae77e9ceba436f714ff63f7de2756c20ff789de8eb6a0c6a038f012711b7c067810dad58b336f03f9bb75cf0de091bef5389c5b3aa3f48578b4e974be2ba0e46dfb1c36f7ab53)
(br 98
(pk 7 29 0x3d7878c27b1bf646d59976cfef809eb25fc46ef9ad50c1ad586bdf73c3463bad9fefb9e71ba17b47afefb3f14f787a8345fdf13c7cca33f96acf02b51592e1aa665115376ad4bd14e7bbe65ab2ab4e7bc35ef8691a867de561809454241ab563bb478c4e715390d1b67f3a795635b13bbcd15db7a4db032e97c4c5f2aceb1a691ab117aacbaa6adb3e0373d4d15c36f715bcdfa6f)
(pk 9 36 0xc30de07563be09c6a6f70d847c4839a13d674f5efcf53cf1739c7f61995c033503b21a0de29d4b1f4517aafdef411f769dec1e0679c6907f7df2e9e6422adebfbe3506fdf1de279cea3c3afed525d680456579c4224f8ad7ecaaaa90250a2ab6e798eacdce2d58d1df876a9c44f31b1cfe1dbf7ac8741ab6756e868b641c79df9d3de15fef9d451e31b4666315aadcf41115f89fec43f7c20983eb4e8b63502979df0158e82e7ace2d8fe633bc06c5903f601139dfa62f56c84bb9409dba313f4ec66d5ca3513c1a8d31cdd5afaa3d065d4e9e682c7fb1780966d3c11058147c6e0cbde870851a9df750896cf3fa86b05cf7da369cab2b8ed4139c4f004c18d40d3d4b9de6363907f6c5b9f56f31f568aea7ed92e79f580e9ba4047f3908fe8b9406419af7c215f52e8f11fdb53457d2db9f45b34e48e7f3742b1d9af764b6e7d16def47d3b504f5637b1))))))))))))))
(br 139
(br 111
(br 124
(br 112
(pk 5 18 0x455ae51f2ce30bf9c8feb15ce74a75b0d4d12d39ce1964836c0f912ce97f1402a3)
(pk 9 32 0x7d650b678f9327556dbd06bb58b41c6e8aa7fe1f8f1bea22d4662dc673f9c11676ad3eefdda270237e1fbb5f63f2e15e62e73903ce771857c73bceb014a257faac6f1ac1e3ace7ffbd1cc330394a63eebc1f12dfa293aedeb41c46017da8ce30df9cbfc715cce4b98c4cb0c6fb67b83f2e4a6a1965d83c459811f20402a338dda6341dce351ba98ae362abcf1a8cedb0da1cc0b1ed44bf5b9c1afa88b04587e77a0ea338f3c6adb1189d0dc9da18c8dee373956841317ac6aca2df5550cfa0d307d387e5705f147c2f8f0ae8ffa8eb96628d6483fc699d2e0dddb2d1ee71895e754691d71a51d631967d3fa8f3a9298e0e32a9e8397bbc53c7c37964e2564a29d594676da5c8807c9997697a0d534746ec8d7147b7a409863177e8f5338e756a8388c2bb18f188763e76842bfd9f66a4e8084eef12d1fe56afa8346e658d38d1445d4e9776978c0e48438d10e74ef0099c8d25df9599cd38aec97da743f3d17e2fad986a627e288b7f4e9e8e31e53c9274ce635a915185e2fca75b47f996c938c3f7d8ae9d51ed9e52c5736c78d1ac622c3f329aa3c77ea9c444024fa749695474f21))
(br 166
(pk 8 21 0x56a8c81a731ac4b46ec943e319195a4e53bea585a44c251b79be539fc8e8bae4464b5395ceb8d1768c5bea32dd3d75b78a75be1f8f82b8887d29bcdf14ed44f6f9e17946c22b9cd3aaca3272b5f446084e5d58888ae170967546caa57b6c4d073b658df61bf29d8edb6143866df6728c58d19aa7477e50fd1496572c58c99328f9466d234bcc3076d8eb3eda8eb930f98b822d986284e638f6f08b30d88da26a70fc5a94636d9108df9094f30d3a2bd56739d60a7a03c6f53cd27d4f7d1cbc6198946663ec1c4a4441d81bf09ada4a6f110fcb0c0cb136176ec95403c5a0d5f8bcae3bc44de37d1afc5758b18e7b53ac583)
(br 180
(br 170
(pk 7 29 0x59f550e4aa1f8feed0f1fba2bc906363318a9c8337ff25de63c3ba61dbfc0d4bcef3cc5ae83327717a45ea6424b4ed34213cc192b17643b0bcdd2f04254b9d10a3c6e838c4c95d59412725dc43b0681a5e715355e1bb552c361bff9c5054dc732b1e8c216959db)
(pk 9 25 0x3c904ab832af9c6f8ab3bf23fead965c7d4e07c6d2717ce99574960b1b5bc0b516c607d2e5d05e47a8dc758c7cef27697655235aac93a6fa9d0c8262e5d928375a9af72adbc95566c41d9e4bc8c61c854bbfcd0904bc6fb789cba259d0ed8d4f1a830f86c5a336973c3bff4b974864b2d0946a75fd0bc2ff29d19c66a731992de420ffc5d588b1fc712e21189bc9cc70725dc40ec9c423e71694855391ed29d1ba99bcbc0f9798c675abfd4e0bb2108be0e0f8ff6cca7f06f9861d8589daaa79ff3a77bdeacab36b160f886769d248b5aa8331cb94d969a2749c928375ef18fe7116e11d590d676cab419f6124e909b70753c746f12b1c31e7a122af263492430efabca759fc55b7cf4174b9183fb611c1cba21593fa71538aa28b05d916ceab3aad8b76a358ed2270e3b28355b1c6762cba75a642645bcedf04e72ea0c86753e8bd5696b546a743f19e3c41490b8c5b786fe398ee7acc5a0b90d2cea494ea0c3f46cbbc40bfb88f831fe77565dca6a9f58b53db0b1721a3))
(br 194
(pk 9 27 0xaf6a8b6adbd7f9179d6a35b14798d4f179563726a685f846c26991d7638b20d57ee439095633884bb4ca6ff62e74a69b421a729c5b7fb4a3d8e8b2db67686ea7139c4c6f17b87f8e09f1f6d14f7e70846a0fed46c78a0f5d23ece10bde99da3080e3b9d8b22c53c17ba751a1b1168a1ff3c206d4c082ceb8247d35667818320f2cc282a673d59871ce71fa5ff84e312bce20136fa9daa833ebac27a6b126de39cbcfaa68fe9d31b095ebf05c86778362196a718fdec86aadb4a0b164bb2c7531b5c9ce468bc62a7852c815a9848153a69cf8b02d6a1737a6345396959d8b5aa5a99cf64763730c9c7191bcee7afd1e26b15a903047d46dcf410c4bcc3768dcd473e11373f1c7da7490378d5661b9feac377670358242aa9d3abf099084e3f25f086e2f3e9de0131afce29d8329c4eeb73a08dc811989b1c6d0ceacaf319c4b17102ab6aafe9a1ba0d242118afe5e5)
(br 208
(pk 9 30 0x97e7e2c996e4681206c9f5862eb4a8f4749d1baac8de7ff92c7c1f8842ff3ce47c51de5fc6e484c3ef3842173a9e962f39f9ef162c5e89c984cb3e4b9e01477ac579f4cf3fc99257538243f971ce4f6e084de4b3d27b8b59dcf6513086cc78f26f3ae0c86d4edb99ee7ac87f5bf70fe0b38ac5928388cba370d86f95d2c5aab30df86f071ceb30e38c090f684c21270bb9ce2a690cde33373bc7f136386762012dc94262eb34597858678bf6cf0ef0b38ac4864e1785cb16489b1de23f87f9e19f7e20c68c495b67b2a1c6683d583e05ead7f3a24ac51a6f8a5976ab65b9cfe32cadbb4271fb1c27e7fb9e44cb79753a64c1d7e0b993043bf759c58fa1f95bcab3aca743ee72c42e05c1610bd25c84ec2a6aac2aa28ae236d9f4f0cd068716e5e59c9c863af3a250b90d3)
(br 215
(pk 8 26 0x5f2d1d24855411bb1be312bc58b9b7c3f424863f8da7b86e704cb4a579c45e38fcdf92c629d6a8626ea103f5fa5630bc8c4a0d638c46d1795e7179012585750bbc8d318da2fa780252b086dbd1a94fe51eaa87f26179be73c10071c2f968108fa79795e849fd3921896fc6d3ccb1fc96ba694395eac09706f2576da81e8a01231a48fa14ab00e3942c6e0e962ea0baaaad259a4498741409c61f87c82ff6f18eacc263a7978e2e7804c487db8eed935a3b43b6e1b31df8c6c76153d2d8b3bb53c6f5b4a009c55b1e3dbfddfbd3)
(pk 9 27 0xb6d90249378fe369de9d0fc624758d0753c66712b30dc34b76d991b5071d892ed5b8df3a05b18cc311bef18aab0c6206addc4b2c2ed069c53a7da68c3066f134b55b6eb406b42271a311f8a78598dda3369653bc92812f12d4dcaa2f721f4bcc684942874755a7118adf29e0b4318637d8e828e90c1a874e9c51a17329bc6fad5cf417f928da0b8cd4d38d8b638812b48c6de73bd628a19b8bdc337d5f8c404408cc6f2f02dca3a1dadf1f50cb1210ce9e53c053a7973cde1b9627706db3cb7db73e9869e6dfc41f96c62190f06dbb882e572b32347e826f0c8c7cf0086f624c8c4e20b2c44db6170bcce61a09cf0dd5821eed6e37c5233bc97da32d5a5f93bb5590c22e3f4e899c42617465b6728a4c836921a73c636702e20ecb4eb098c9de79c48633ba81f750874bfd0462875be559de41ec4028d612b73a437d097658e4a756105fcb244ce236b2ac487b7077cf39c1722e8ac2218f27)))))))
(br 166
(pk 7 36 0x10ba9d7e2b50879c5af59fc4c238f94ca6a3ac19969fdf085e284afead13bd8baaa679df2db35f52e91b841a1ad88afa42125cea9d5a77a9a2ba9ec23ee788d56d2ee7bdfa56778834672e8aeed0fd309e0e1b248b5ed47b78ea836f54d132f8ae490f9bc37043af7dcf411ab34368383492e4edf70862b3e4af3)
(br 118
(br 103
(pk 8 23 0x309b87cbc871b87e4300a35e54643e145388cf28ea1f619d588f24a4e0d1d0563ea782c2f834b09ddb6258998c3419145ab26cc3588ccfaf2559338a346e7f26af535e2f116a31373d9d565096eeed36c20d834120f132c3946bfc8c311c652e2de29146c168ac9a9459d7a17c38ac3f7bf69cec91f6741633d0e0c86cd788b8d7f6d6b79061f396dbdc7f53d8505e53622f79d4924abfb212cec5e6627ce42f1f28e168e8adb6b88e2029d12e1efc965a5fd0e230cd7e2f4b16bcd6a74ac379fce22f2b659de0b9b1e65f995c792f19d4600e90c3728dbc888bb6dee18be8fe06ce83eea08c7f094fad02cdebeb0a8efc0b17a595cacc0aa3390151d655394b26f356257219992d46bf37d929e034d)
(br 95
(pk 8 26 0x10eaccb9de6f7742b3f4efa9d7bcac4e36f4563e41e22d146bca7f22f55b243582acc51ec4ab3af3ba155a15b90fbeabe30c564cf2b1268b1abc2066e8f945f8a10ae76f4a3b120baf04d714457fc89d4bf53ce122b93dc9d3479263519c567bf29cf19c4e4d6c71a88b4aab14d4be655aaa6f9d6442b828bda65451dee59f73a0b4e681a8733f147474579ca22e0b723144e22df5134e054d2d856ab82c21160d1693003a41f5a535ccbebee1580556057b9a91504b7228372a9a7584fd7b9fb4f7e10b75a0ba312beb78ea0d457983)
(br 109
(pk 6 25 0x3e648cd7fd7945e6dd88b02bb5cefa87fb2c5a346a2677c571fcadb6ea1d9efca8d6877d529cf7215e38326515c56272a8361)
(pk 9 27 0x3340267e8c9b2655df97e330fcfa0d2b91bce15f9f220fdc8c097e53a85ea35fa12b6a3457911685568e5bbb111ebaabf96e3abe8af3abbb6dcfa0b2dd96e764d95ce0ec397fdc7ba6c62aa83446c33925594156dbd73ddd82cd9a2bfd4a31b1ef75b9c444ebf832839433fb7ca0ca0ac492f5e65eb556f53be6a08edd3d464ebaabccb86b328f533fb7f72cfd7958b732cd17c02235887fce702356f19ca329ebddc3589f9e3353df788b394a1c6f725cf8428328c9d770d6f5e619b7b3a1e0c41ca1a7bf429ef3b72e385b59cb3a0f7324a5658afd5626e854b329b966ce353dd2437c24a7bf6992214e42b468bc1976f59879e769db871c4f8acae1183753b4f7bab9e7bb3e3f25f33162dac4444c7f6388b0bd97ad2cebc970620f6f13e5716ecafc9ce7102dc161de33ad81357ddcf2c8ebef8b0b7cb3a2dc8b2c52c6e35e76ddda1eadb9ce479f1948b8996fe8ca6cf4277ac6e47cc1bcb8d0de16a789c2a808230e30b8c921f89b2d194602372dbd9e7b9698446e7e7c233d28d96ac2ff961f302d5696e645aed4e959784eab39ebe9d00a08bdc8dc5))))
(br 120
(br 103
(pk 9 27 0x1f4666343e682ead058f7bacb1d5c5d0a4dfb86febccd7bac5f4f27d31b6cf4db1d0467b63a89f40b9274975be23e9c4995c18cb787dea0929e7293ef7a42b995682c1719918c430caebf05dcc9c5367d43958424e28f462ec689b1673356fd7a1c232741e685eb2a5f691726eb44bd0a08e6d469709c9af20d59d6a6bd0e83df3bb13fb84e0b43a97732ad06a7536fa3e9370e5616e06ad8b55b99bb41626822d3faaaedb78117bd58605f69f5ee448d31bd789f08cefc478d199c0b2b186625bb059ace05ba8fa1a5ebda08d29cce93a8313bf20c2e0369e73c2cea3b0366c9f25d692fde2b1f4eb620b95c4eb0cde7d06bb48d58ab0d5556225a6c62def793ebf82c45ce3464111ada571d7a8dd44d9d98ce37e51ac50eb8b8ae31cdbe81a15c3e6f43ac73a4b83e33e69c416f15fbde9d234d)
(pk 9 26 0x29c50df82e4cc70ae8d615c75a7ed5667896f294ff54be91d57e1f02e570ae5b0fc75fa9db3a5fab09a9f7a09af5752ae9cb467084abe73a975f56d9134883c573a8144f2b7a338b74d177c842263725d74bef2338af6a6df5af58987ea707e5c2642657532f764b968eb677d4265613f202e4d7c265b19fbe55e681176bd794eed75cae850fdf528ceb4d6da5f49a73418f4d34573ea562705f1de5bd3c559a9a2bb9e2dbea0d3bc3f7905c9818452e2b53c168d6f475ed0df9e83a8c4c5b56633b34ca2b115d2ad8132afbcc1006ca571d9db2e15c842beec7796c9de7ab31892f4e226911a681bf88afa43fab25c572d34e697c674a0af6a33b7ae7a5afddd9753a603ad203742ac43f7d44ceb061862763a091b4e5797c5a2f959315d9a223ae5f72ac265f569d5eeacde55bcac715a75e2a776a9b9f19f13415550e4aa6b16edeb06b34a3eecfa28ca152f06fa91b1c4e2b9da561396c8df16f))
(br 105
(pk 7 27 0x2c61cc69640a0e0b8045e71ab49277a6cbebf2ba9e5190f2c88d4a6e756c44191abdec92d7ac7dcd33f14a1451a1daf16bdc455a9b1b1862ff20be9ab4065f0095dbc57a6c46cd31fd463455f88a8c995ab4ba97e29dfbae2f05c625f2764b3d5b7aca97)
(br 95
(pk 6 25 0x1941a6abaa6c8bea2b1f4687e6526b108b2a8d62fad34924e9a94dc21d729269c22bba5ee1b792576bcc276f)
(pk 9 44 0x8806ea01f5afc1a1f884fe77901dca0fe9ec9084cf1d63421052379ce858746b39e084303cd29cb62748ab4ef0bc34cb4d31dd475b3a9e558283e97ce0f8fc971b4c2283b620e55332e3a648a08a2b9debc5bef96a3f63a35832f78f9ef0ffacefe48caa716fbf05c6490eb06c42f1588995d5d6ab64ac50edb518eb045b53ed08df13af7cd4eb1b7563ff52e9df65c215797c49e915c677b86cdecfbc92bcc438777f4d29808c32714effc4ef958636f2f3be1af69ef8f85eea40a0e435f9c6b1392505c432cb16da1cc653a69340b4100a0e9d5fa6cbe431798cef53cde570ae9239dbc6f8346379301b2b7b80c3ec3e221394167d9a2d3a924572538d8b13350afe63ad38e7b1319ca9cf785e7bc8cb19c01751f21858f38f85c372129b0439ec51ecf9c8d80c166301243695354f460b64b1f3920901bdd3d18882409103cc07583f9d245ab79fc0fc8df90e4cb5c2103c5f9c7ef22412310698c16942ba5a1c869d1d834ef0049c270b92efcbfa68c4a32f3dd254e4a6a07e5896fd87ce286f4fb9c165bb35e26ada59cacb3208f8d6c01accea2623bce37a1cbc2f2d008377e60f37b185e171f48a3c62a6d329be6a7f364d3cf)))))))
(br 179
(br 111
(br 133
(pk 8 22 0x945b85bcd1310a1226d319a5bed186e045316f344ece793e99a43e2537916c3675c6ea7ca0b7e4a146a4a3751b1d95c90708195dbeb5208362675c2150966c3be8192d8b716d059bad9e61cb8822227bec0cd193589a40bb417cd0b67d211d85b976f813dbe43bea5942a8d2ccc34242f51e69672daf513576f85b703d0a110690e4f7b7cb32a718adaaaa8df660e9c09d74b376d6c75c51f692445ba13434a14f6fd6ce7578f52ab1982f4710f9a362df76bd20ebc55b18ad58592ca0b96fb757a85b58d311007c11baaa16fb4f6f99fa45ea5e1f735c85b5eb1910907164b3ad81a620b6e5555ea56f2f8bd1c733d1f45b56d3d1ea84884bebbb06659afe0de71f7edf554e5ba465f47d8481a9aceec32a1003a8c83282a6aabae1dcb9dd8df3c6ef8884e72db2842977d41090d61b73ccac38f)
(br 169
(pk 8 25 0x7d88683a9e631250525550d29a1a3c49b573d4fa32becbb4dd77a5cb3e449a729f941bc73093de627c880d9106a9e8d946fb08934f2194257ac4ec05b0d986467d220d3faaa98d7e519be0da483f06aaabf318df28e353faf24a492f3b27d0766b76ac47d54a64fd1a9d3d7dbccef1196111d9e4608ec16eae8db6f10dff2c216e5cc7135e8ea67d8f147674f9fe1b4b8fc1dd593c970d4a18226ff33c1ffd946fba716e06fc14f5f65b53aaa978bdf6f)
(br 109
(pk 8 22 0xea72c945825b21eaa59e851d7d1de24135e27e6846f1fabb4776cdb2aaf3c77d86e7a1f745bb30de8ee79b875b22d8341912e6a12ed46d38e046196e5cb2ca970f2e1183596fe06b2567777f57687e05f9e4b3525d3aaa0f9b91d77d244c2da546ce81a639110f28d555768c337127351aebca6589cff6229eb2ab4ef25ce96c3d69c618ddcf66d54b153c9f111dba14348d10c4436fc2501eea64eda8cca4c845e882aadeaeff763508c8bbb4c3c20a1755390bbb30b0d097d4cf194c33a90bc5656764b0bb3d154e2f1aaadd8f)
(pk 9 32 0x3a9144535eca7a8861a5be2616f9dbeecebb7d1fcf2dbdde6e852fef133cf722dfd864b3cd3df0a1e9cb385c42efbd1d1a6f64b1d943e41e75d6a3ed9c948bbdbe4656eed16721f16da2bdd9af259c5eb79c358857682e61a12268cc8fa1ae0ebc41ff22dc84b13e91821651d865b75b16f9f445d5b656387de37a96c11aaa1fac8dac56a5e907929f5e284bb5ee83845bbb5e5e2cd134cd77df5ba59554174b793eb75da9d37817217a391f765ea779645fe5dab14751a46ce877e8edddb95a16eac67b3555219256227ca2dbcc72c7b7e59251ea331d9208b70b61863f24396cc351b34de493b7c569daad55369845bb790d631d23bba47499555c4aa9bfec1b06de416e5d889f64679463f25859c55a0d5590c2e16fc39d727dddaedf3a907504b76f4759cb77baaa0d186679085e456f6e88b2cf641bfb0ec2ef70ec36b723c84db99e6704244ef5938cde7d24bfc16c70fb6f3b7f2d499668841af473af3e981a3182c13a6278887c6aa30b94eb6b3942ba1423dd8c35926fe2337))))
(br 109
(pk 9 25 0x50bfcf290fcea2d7e4a6522c712fdf4173c94868fc247bbe3e089082e031acb5883af7db764d6c28d60cab6e78d57f3707c531f1aa5d1e0cbb50fdf7dc529c3f9a4bb37ea15b94624905d0406fab354eb1fb452d8ea3549228f97f0bb0ab7edcf06bf7ad9e454d64522cb2b3eb4e454a617d93c751122a5eec7dd18fbf7ba8ac99067c4b1acc23e61d629424c96ead24b092d3b215a987d2e652fff194cb2f4ea72a7daeb6c1f30dea753af25d42a3597a96c16607e2a0e4fbedaf6ea9c22eb310fb40f9d7dee857a3832bd436fa2baf7ece1d9d41a064aa0b9e6e142b0f6c3bc76b1111f7bc6eb3b6c07e2088ad5573c4f22f9bed847d7f3a38618face599f105d2cc62872576fd46789d961f4b3bdda37286757aa09d462455a614c86f624fa34924a3530fdb1f341f5dab2c43f6dbb5151efb77dfeb3b093)
(br 124
(pk 6 18 0x22ff8dc457f2f9665bc50e2dbc8dffc1b61ab3aab5e24ef693a87389023110eea34be4b4c6346b9129160ef53eace5e497fc7e032abf6db)
(br 118
(pk 9 24 0x22ac9bcca45a3a70f9d5ee370bcde974b3748645b6beede7a5aac22dbc8b6d36269d78cf6692f4e1d93c23da1a9bd8eed18b0aae8ccd4bf383e6fca55a359483eee4c251b7938f32915bd64ea1f1bd9c1b66b087d671b916c94eca4fbe53b753aef8eba7c4f1bacd6c36afedb519c5074abc8dd3aad2495ade96bd4ad0e2f86246afdea2f5abc25ebce59907e3597ad8834977f18755790c33ece89a75554c3626bd1a497941ece613bc86493af46a5bcc517f2f3717aafbc9321ceee74362600e98622e7516fb4b1b220f0fc451a4c98620f10785b5bd9d2e8ac7ca20f0fe545bd89287c65b38d7adf86b1afa0787037f5e85bc51b06dc3589a23554c318cb06cfbcc85b5f21d6758a09359287cc31177baedf7a38cf0dacc92e0cb9e39f9fdd8b6374530c365f117bd4ddad15662f259cb69747f6b7d3)
(pk 9 29 0x530b7bfdeaf2bb5ab39874dbc4fb929fb9241716fdf39cc48f1b02c22b1826f4241f2ff7c9628baad15b4d9546261a122d9280deede45c2fd6bc9244f11424bfefaf52296c967a39e2882446e2b4ea5af817e7bcab5d422dd28cdf4e93ead2ed6c534af2426c4430b9863124bbe4c0be9a74be96ef9de03fb13c8a4584494a06e9aaade17f91beb4e737fb9e515ee4aad7d5e24c0bbbb5d871b6c2373a9165e6afc1721a9e5d56c42264977de69ecb7a56f68372eab651468ea0bb48d6f56c5f93213810fa2cbbbb55b74ea18af9da5618f7c4f1117a89a41236d8992b290d5af3562fee8761a5eaeefb4877d6684e28ba6e438f1c7ad3e95a0df28243af518f7c5d77d7f2743463ba115eacacd0fd5a43b1846741beaac3c6d58b6d5ab4bd3ebbe8d0dadd4b335f5741faf85b78dedea26ea78863df3956d7e8d7690d395)))))
(br 83
(br 219
(br 133
(pk 8 32 0x46120d4ef68776b5677b96eed4190d6237b0c4fc66de6e98eb4421b51cb2ca7e6190dce1a25bf4382e495313584c3059021f9face50af776b16dea7a61c71b666630fb78940d92b527f1ee751d59b6b2ea639094dd35aa35b9e76ed942a3c1abfb55ce313ecba096725f688323b638e5d07493f17f1960f4f41a9d31a6d46fb05d6a8f2b79e974173d5b7a77928c5a564e2e418ef53eac445e2b3a35bea359fbddebe549f80810ccc59f8e95da755aa7a7125443a46f75e73ece2adcf89cfdecfd6436c9412b93f2544592f7bc9de4fe9cda74fb4b55beb86b085d46e4fdbc4138b38821259b56d8c73eee71bd5b4388aae8c3619b9c36712049e53769f65d05060118e5)
(br 169
(pk 7 18 0x47e9ef9c88b6447ed8ef255ffb7a61ca652ae998df69b56d1ed2bf830456277fda9bcb7a836555f8956af0086e22fdd9dd29f68a756dd6dcfac729c74432a10646ac8695279a52a35db)
(br 85
(pk 6 17 0xcab2ded56ea094eceff4b88d7aaf2370d5bd07152a73e930d5bea5969578dd8f4ff3e45bd457)
(br 161
(pk 5 18 0x92779c5e29539457f9d4c60b8845eb2c941afe82e7)
(br 120
(pk 6 19 0x228967da3ff5598c668490ec30fb0f556f1beb57f4c73f510ef1a70627fa73e578832223d534b295e3329dfa0c4d6a9f66d5b34ab6d5dd13f6f21)
(pk 9 25 0x559554dcfc4d108ab9fdea65f13eb9cb77b83f650676aaa214b3b75fcf1ef8dc109fbd55598442e5d9efacfd05df41b9d663c558aacfe6d7f8706a35ab6f73ebc4428ca124ffbef5e2c93ff17fea8852eed8f3bb4796f062b7c4f37f414db749ac6a57af567c9ade6eaca8504d876a8f577c4fe1c6aca372fede3479c8dffc8cfa0de9a59bbe877074a7e8eecf0d212ab6398cb3d2d46efbea87fb0fb0e5a1d7d577ca13567e22e0e85ec31bee985ef77c42b284834ea1f6347973f59d58f27cd5012fe6e4b2792efcfb5567d07147d2f22f97bd4679bf873c86f872f13c023e0ba1243968fb0e86e497af6186eea43d88fb3624f6917740373ad59272825b86c870d3d7be9d6acf2725be51aadd3960e90404aadf5768b3196ebeb14e5861b05e3c09b0ede72fb3ab03dab5b0c39fe7ece02a3c47bdede377d4ea87b2de9c61fa5c1720fc88f6f9fbb5fe73b613a7562d551bd5ac844bc3fef8d5ab491a92894858e10a09047d855aed55fd9562b6af0bc58e6101a53a8436a2f59399f8413148a437f229373f0fce5932e0967fab2275ee7179c4af1987e494b8d7fc3ed8756b3063ec3759615fd40f42488d486834b8fede9))))))
(br 195
(br 117
(br 133
(pk 8 28 0x3ecc588528a38067f29e5857f2973894e8cf24f31881f94ca5e3ee9b0b6dc663a59a8577da489461fbf485700a43977a769858e36a5dcf4e89ea331e58e8572533c33dd5969b7a4c9a38d4921f05a7a50a65f253c76d9e5c98ec35394c0c4bb0253f20254e9eab673da254be900c6eac61493b43e94abe79cf779d78d58e8f3389b63a9d5a8cebd3d32818576572493b74b7a1b6da091cb2b4a3494c6a3955933589ad7a8bd414fea3529e72a7bcf37707895de657961c0f2853cf692a06536183f4e768bd1ac83b280d8b0f932954e7d973c8d9e6c9098f12f1bef3cad52eacd3d01b079868d0fb2bdea768e356f3cad45ea35ea4cb298663d33a82e7b7c84dd8c959bc8647384a63e24cf48ccb843da251099e2644997d263a98dd1)
(pk 9 35 0x37542207cbde214e83237f3c4d1bbbb4ad30322f33ca7ebefe9f024da855ea4791ac192b3e7ac9c9476eb502dfd3df10f1a62147bd7942b259f7f46fdbb3dd61cacc95c8f1cf4a7fd1394dd3807bb3dd65b046de95650187d64422d8cf7f832e0ebd783747b7ad457a7c0f183a2346ea3616fa7767badd704a074eeb3fb565125f8b9eb20d256746e0117881742a0744d7da8def55addd329daa7a511b277fcaf7af01a3ce79bd64069ebd7ab781e425b775dd77f00df4710095cffbd4ff33eaa73c78b7884c1d39ec09679246e05e880efeecf758afbd77c65adaaca28cf89bc573c8cec5a6d2eb56115d64061928be857379c082ccd787cfa03b0d70e1bd8457790fd36d95e966dd1a8b601ea3da064fe87d7f789ef8f6187fa340a3538a8dbdf6032af6cf6e833dbd8efb6ec6b5abbf4ef5e7af1f4799484a775ef1464caa719e235ab751f5b75b7b9f0bccfb9e3759a75fddaa3aa018072a7531b6d46ff2adca34422524aac027131e167d7f0194b444a5e3af54c31acf946fe95e794f1e51970d6ce9))
(br 103
(br 151
(pk 8 23 0xdd036531a35d18b4339b6f0dc7da45726d4623964a925c8177e26d3f3a007b6e72049f4d98153ce298b87d3ade4f094dec60215c691f372f0dcfa43248557938b6de2034ea6cc61f4b9cafcfe0cc702c745e57e7d7af3b5d5b784ab1ba5a62e1f5fb9c4d6d82c33279c8b486a300ff8834603396d927ec71717a9e4338de21fa59d58d3af5e2d9d1cc08ddfef7afde6c866ca9d8f)
(pk 9 28 0x1ce00f3ebbb6dcea23a2db4a857178b4c313d2d37e5bd1f728576f1074481d0c8fa5770d66f11bdbe01e757afaa8f2fa16f0e5b6079bdedf776f5e7511ad0a0fa5e27ab66f3a8068c3a288be1cdc65db885561f3796eeec7d6bdd0a007f885989a6dcaef6f88d6640cc6b34e7dbae78c2debf10bec6e75250fb29cbfcd08bc41d585b2f05fedf6f0d155967ce8747765f3a27b740d21df88246b7c5bf0936dcf4e8045eca41f95f925f46e41bcb9e3719c4241d4246bdbcb7d6ec6df1342fe2eea0f8dd116e17afc415bd1bc8b7e5aaa370d9d688fa4f00742fdd042b0ec8fa331bafd072a4b65db86eff4aa7466c5afc4aceb90cca7979085ebfd24bfb2fec85e3637b4f395efe6dffd03af1597db4b9d5613403b0e28f8f76496da540fc655b1f9bddf2dc7d10af6f86e46757af73ef53bb6d9bc5e4f96f834215f6a26934d161f6995e31e37bca0d9adbd653abb4e45579e2095df4c0f75085007f68fb9ac0b848fa2f0c9c5f1da51acf25ba216c57790f85b2798cedbf952aac2ab01bde33815bd4d9cfbd45b28ba85b0cba14aaa543e5769f6f82f69a2c33ed97d78836f6eb49862d9d5f7b6598f5d))
(pk 8 35 0xca6f791bc9e6078ca4f0be1d30e08dc5ba3168b733dbd376d4c71786473f2b95d17f4ec0f43974ae13e74849045a2daea59c51a2f6f04f5dc20cf3937c752cce34eb0b746ca684f5db26165c92094d56c3f97fcc920eada8d765c820f8d99cdd1746fb4a7518bc2e2052cc62f25990768d1add1f542619052ce1c1720d3fd82ffb186bbaa7da8c8688a6b7e7ca3b6030a3147ba634257f0dfdb24fadf658b639d492acdda8d6f483963c3abee8b286d2c06418f7f965251bdf28cc314236ca3356d0e75d9f6d9b64d77dfe2b97ff18329b2a11a635942546bf614bd11a8721fac95f45ef0280d252c83da24e3fda3a37649f7df7f8efdb4ae9)))
(br 109
(pk 9 28 0x75d88c2c7566ff6db9e89d63e9b0348c3f2522b1e54ff01b6def41249324dd91b8f5739ef212bc1b8b221df6da5a768def254aa5cc7212277c425e07e8c662f4f51a5d39c842f46aad3f8b22d54b33601750eb4d0b7fe3af0fc979ddadb510bc0a425d14442e1a628c348a2df7d3aff20cad1b6d072eb092a5ca2422df84a6c2dd3222df4e835628d425469f007d5402862fec7752ca567d59bb4badb8f29ec26a5ea3c0d1833be826e81422e33df624aa731a0e73cda9d9136450939318cd1a46252f4baac3fa752e210687ef788ba143ea64ab384b2ba7585e952c04834e302a6d85651f067bd59edfd86355caaca9c92570e79651c7f01b0aac7ce20119a9efb05bfac6b1c8d414a25acceff69df1f91bfe20d047f6c4a03410697f7541d368e8d4af35e84aaa8d19a9c83065d9527851d1c26112f3b563771ad4e442514a41251a6539547bc4570072ab146becf7a4a5f68232e5eb33f)
(br 133
(pk 7 22 0x18d47058e27b0885f696abb3ee823d6a7973ad97c9bb4c0c96e8a6debdee4db2b09e774ab6389f4cc7302bfb93ed8e6d2ac220bc753d1936219e9d621b225e997cfca6353aa7a7159f78deb3b6234e69e54a6f7c78ea55c1833285f054e72f7bd7aaaf747a0c04036392b94e2f78041717a093efb5fdba57)
(br 151
(pk 8 27 0x1d4b7b3a992bc9d74bb2519113d8eca030ea2bd395298aa1b95f09288889efb53ab2ce3ac501a5447df0b6a33a0889e016f58e38d343d13aecf88c06ca4b84b27d9aa6d940655655bc53a3ee2cf2a2b817e4af7d43eeb1fdf635613aef74f4ebebc4ab78d5d61f17bedeeb3b66e8df04963c118aa64a0138a12db55b28cfde4da75b62f2bd0eb3e311ea7547b0cb837234d86e23367750d758f53087eaa75c3916c967d502c792f3711d1194bc0431198f522f5cb146cfee1d66e5caa89e0d4a96ef7b3eefbdce4955e6a96c2573d98f3284644af0cd472c6ade1110e5c4f035b282c23466bc0251def6da5ce94cf25e57ff)
(pk 9 28 0x22ffb2b0884af39555b625d94744fd5ede25c51d58ecb06fe2106314b3073e4ff080dd573bfd0421ca940362a0eaf68659fead5842b2e473b71e22ffbbf0e1bca8ae25e7c8a458f33f65bddac92ce12c99cb2865b965d4436535e0d3a90805b2cb048a21212017fa506b6e837f6f16c171b95e4ca08cf068ce750cfbf964859259c2edb393f2b843e46f47b7ae777d7f3d7c510b25daaacb8b242e4434b55b2aaa6227eb39f0c89725a59f87d6a0d554ea2b9cca9f66fdba708bfeb553c166341d36d517a58847fcfbc53ab2fb378aebfb6def0613e88b7042963b72dd96890caa86a5455a8cc6f1ca222f5897aa4a587e7e6dd3fcf9150783e32a06ceecf2c48c924a837bbc421483d565ba341ad78d7ace5b2ce7af0d3a92bdeab183a03c0d26b6c19034aefb7b8c1d5b92d471c2f822d8f5f61ad648cf18309e798a2142308e885f3f7af6bc8315d2f6f7f374b395c069030e5e51ef942f796e6f0930e0c96e833fb564fe6c438d874229710a0e3c6de88b6fb0b6f785f06c9d76395784abdb4794774b24255ca98d3))))))
(br 75
(br 203
(br 111
(br 137
(pk 5 15 0x8133319f5465ba5809132162217c789f8d2585c9755088c4b7b29d)
(br 151
(pk 8 22 0xb398e083501f218e7e5748520969852424d1ea91fee790ccdc3fca0df46c6876abddd6b3df11f472e10d8d676aa0e8f962b52d94ea6e9747a75aa0b26b4f82c1a339678b692ad438046222d675a8dc2df907c9394f2caef13e059df469fcb9783ef27f58e1f8fe43f30cc9e7992e7e4b4f82d054d94669d610fc4f068c4c77e05528eaf54b29216e13086f5f96def0eb7c5196af437c14eb0bbe9767093df1f9fe82ea53617ba29b8ebe4eb25b9cb3db47cf3846794e7a5dce7187e497941d6a279fef227d919a191)
(br 133
(pk 7 23 0xc56647b7c0796cab37a8c5eb20b892b13545e77a9ef244dead8296e7a3cc92d8990f97ac2fd2ec98709f8e9d02f65e52c5be528c9b9e8f16fad074828347cb31b80b3dbf852eca9f80fc0f0de985e5e0b62d2e49568dd16650a9c156dbd21d4e746d39ec98f2de4ea6496c8394373aeb32059233c9864137d02c5f5aca57)
(br 85
(pk 7 22 0x5e8aaccc5e44c1b567bfc7f588b7a3b293d8a75568996d4cebaa8842ded85b3563ed5ce657253f11042f312dbc48b551251a4698ab42acb3116662bfa3ba10092dc027bb79ed9e5086e4f0c5fe6ac1653941a98fbe4b3ce74307f03c318d788984cdead3a20eac6e9f9f53aaaa582d8123303fdc57)
(pk 9 32 0x18e5587e9eb11b421c5b19bed590cfe9121d021077f7891a29fd46a7ede8fa6a7a3d8487efbfc66adb1d6ab39fd2ac9e448141de60b7d6a68a31f7c6f0fb02332af1c2fa7bce8cabf26255916985c2f47a3466831085b6f087cc81779d622eeecb7c7aa7e839de757b86381f0e847a0c8c17133fa83a42a36ac0237d423ccbd1a37dad547d28d8eb479be95c658729989b82b8851a33378c0c1a3c99a626b2799bab5fe4385d3d39eb72caa8832585e998111bfa348761ad94f83a56c3a4394e0c17568ae87402355096a6e16d0c87b3836d31824bd3216412298afe0d3abddd621dd024f39df1f610b6debfc38353f3aa3c17a69ebfd0eb755b3a590f9d617aad3d2db1c67b6d15e69f9ff4637808a1783a20fd62da64dbf10bd9384b5f78f1ee5e01eeed1d77d56c5b9eb617ab52c9237653691fba07cb66f871bd8102f3baa0d4df1b4bf9470496a108e3a75843122e27a7e142bc8ff9981fef1e2861d143550c6b6ad1465b53c5f0e6079397)))))
(br 133
(pk 5 18 0x3dec5849fb7a745e1f2dc934d928f73a0c170982f652e8d1165)
(br 118
(pk 9 32 0x77dafb3b6e6dd0e5b924994b4ebdbe230645b1305c174d5529dfcbe1bde49aca8529ace7c39b3cfc4ff75d49ffb8a7bb7aa5c2d871779d1cb6849671ab7d03a0b28d25cc90cbe042196d42bf027d63a01554b75f188b32004d4b76f05df52590ceaa6f30fd95e42f4928c99471d5f0cb468eb07b7b5e1162fb2115091a631e05edeb25b6b67aceeb18c3822332dcfebcc020bd184b55d0d633a3a37d3a0105c925bd1afaaa5085b87468c56ec96225bbb3d07064a179a1f83a2596efdba17a585fe562bf6e9e66226ab4fd5559d811ba7d3750d7f6e559bcdc5beab3789a3f0c527e30cfe8dcec920b25cec216dd466248fc3523607aaab3b2bcc522cbab4226265f317eac964f9328c16ab4b02bcc3f56bbe73d9132f086a3b13792142c66b693ef30113cc2b1bf08afc5eab5682c933a25e0a590488f81621a1f75df13c022f18842ab44c466e27e6cad17a75657bc01f201ebeef85e6e11675fba3fb36659d0ce5afc82622ccdb6ec2f5f96722bf846be01411f07d052c663f90c82165f33cb3b74c334102e5dcd34ab67cd79429d51ea6dba5c3eadbdc4f83)
(pk 9 33 0x573424404a74810587c412848105bcd358cfa9b5fa4802a48454c0e9a5bea78923eb53bcbc22eb964bb9ede14c0e9a025abdf0afe61f698d6ce77c93e24b37b56341b9fd21d3db419bd452855abc48b4e9a41f79f893ba874bd2b6aa7d4d849a68bd7e7d62c66eb56a6cb3250baab385f1a9d27f7f4b77c3377cfa59928528f1d5a8d6ebc40de71e0bb2458924978b3f2995c8a8fefab67780319e2f91f4930482a65e418d3cf9b9738c4410d4bd6f27e3ce34e9f46396870b6c0a0c87a641afb9c31cf429a5e8fc260f38e8ca17bc9902ac4fb048be2834dafd24d5248593f27b1462f35341804ef721cd354c4982571bc47c1a68e405e696279f57f5a479efdfad883142f642b88baa1621f82ea35569253aa7b3e234b788454f4b8a61a60fbbf1e536fa691ea7ba21ece53874ae067d89b9244f3bca697a9e9d4b5dbecfafc44f1a67d4df3ca6ab5cf38de2ad9c9cfc2458f264de799a8ddbb7f9f916356a312fd5859a75b47a5d151a82c7199365))))
(br 151
(pk 8 23 0xf247d1f24fdc9358d4c3fe459e754991fee6c85ae3356084593145d1f28661a7930916d527ebe6537ca6e32649f9abb53ab2653700e84d4ca394be7d19bbcff655941e28e51f93f5903db5927f46eb73bde9713c022d6a93ec929a5d4f058051e41ed58251ff8fecdb2822ccc9a1c01cfdc455b1d16f32a7564c6bf1ba19465f1068d0f65e52dba71474fb3fa745727e51af8aeef99816812c934db28a333ff49)
(pk 9 30 0x3fc6e5b45bcb2f93e41e0b89e2d01bafc87e3504fcc7964a6b250a0330746feeedef1e2a37f13cdb2b16d371e06537feeb6f2ca8f98a7ff9f099e2190f97d56bd4574977cf1971e2379bf4c57299334f67c97bd5045a1785cdea1ac945caaca2ab491c9acfcb23ed15589ab6cfbef54ab7889a8c68dea227da29e0b5b4c6711b89e45ddaf315b6dfe430d793cbb4990bd25f73f27eef3b4f1a31a15bb46e1f2f55556ef50325a37cd8fa5b2ca7ef17d82e5f5f90cfa8c95c7bde6039f93fab0590782e5ba0e5d375b561c0be082e6120d1979f8858b0bf9c49a33ae3c719b2fc9e4685782565113e744937a5e0c490520fbc2f30a0d26c94567ecab4b81945db2ca220d16f47bb5362b79c928d066f7964a5d8e0302a6def159300d4ceb261fb9c86752dc171aaca0cab73f9db5d06e1fd141a5bde5f1681483d2ecf80daa46b8f16eba6f76e5)))
(br 67
(br 203
(br 111
(br 140
(pk 7 18 0x56c45cc0a7a5d5a94e4cdaa741ce4ef15caf6496f044bca26db27f48dbd3e64e8034ec32fd2e982e2980967721fa34cd152f2c661f82e435fa35aaa72bcb75a8d4fb0e0969de4667f4afbf0fad5ce8741d4c4644a2de6db13a3)
(br 125
(pk 6 17 0x25dcec59257e9ea346a7227bcb24c90f9d41fe7a673b1fcca3a70889e62e8de672b125df8469c826b649739788ccfa8d4ea9cea8b3f2993)
(br 100
(pk 7 25 0x1cf4c1aca5730c66a72bdaa315181aeafa8a7ce3e4ff9e5992ac5ed553ad5cf4fd6763a0ebf227939c5967240d0d72cb83e9fa8fac8a5fd59252ec958a9a459fc786aeb9ea34a696eb3a7a8a50d69e9885e9fc791a01e715c7da611c96f12b9d7eb222de46aad2ac2d0700a9e3362d1ac91be4f)
(br 90
(pk 7 26 0x759763dc0a7a79cba9c8f8d6590c87d5dad3cf7a316fbcf59c979f92fb62367ee48fa6ad5144ce7017975ba623cf6fd3ad89878d313960bb02a7454f707983c6661a1d144f534c1ede60f2bff831b2279bc57133511eba33a9dcf3cf9dbd59cc094fb6ff3aec9e6573c69831278ae2fc9134c83e2bb244aba18b91f7cc4f1ce711325cf65aa8aa6ea10793cc1ee72be5)
(pk 9 30 0x32f5d1913af2cf62eb336f8ba6731c7df51cd354e5fc63a41fff147178c4e42e3254d538d58b19e779cc9391f92c3e723c6a792546c5d91cbaad479e3d9c73b6798473b14a7a7445a0e231982d4d2ff2c173bcae39b1045758b59d46ff6f1d633a50f8cc83d6762d4e15f2bfd4d1175acfccac926799d64a35427fcebca5d188cd4d53a7f1e39c889e8f1d1d2b1c4d6207d0d1e7f86ef49a4c4b3d1e114374731d7417988681fbf56dcedb137f47477788673a1dfee8f563509e218f8fc06dfa497f628d2d10e235351eb11aab4af2d08bfa9ac5d276fc8b0b51e236dad44daade21b2b543f328fac4de020bc6295fe4946b6c4d62010b843222d0e47c2e657d7cc5d4d658859bc3f117460fb289ef128edb393e8354e33dbd3aac51ae78d4de218ceba111f81f8f8d5b71e2563baf8256b3f9753)))))
(br 103
(pk 8 26 0x4597e6fe0b1189a74cb2a455f73b7892215e6653cdaf7390ab6316d85fa4e7b25d41e438b705bdf46db12d9258bfb760132e95f9425d188be4eca8df1ad29f976ac5d1bcc49e17aac9dea451865e210089e8d0faacbaadb4ba82f2cebac34b308cc51eb33637a9e5d13e5e269669d05a6cfa1a13f26833e28f6921a35365dad1f47f586bf8045eb5673cb4d957a45b0e1f40175ff42556be4d85c7d4b4d8cd3fad26c34ae1ceef83201e23427fd7c28d7c67ff03a0595d5b146be2fc1e17f9a541a51ce867b65693c67e3c893fb392efc0d1983e0dbf9b28d5a8f630221b2a9b3117d055a26db42486b3834e44f27d36bf1798de48fef8b731b34d)
(br 95
(pk 8 27 0x4d6ab22232d7887e2fd2168c62bc80d6a458f10741f2df31074c5969cf7ccfac51e673ad4e0bb25e46756ddf6f5cf135e28f019e65ee04f331dcd3451e3b2c119654840fe52bd1afaa5bc49e519cae8f130f4ed831caefb2498be312ea3c0627b6c3f6f32bde0b79a9bee26b1fe27b79690c231e0b97c3f01867537ccca3e53b553e212e9c08c4a6b978b9d288f79030463dd1dbd0bd5a015f00fbe22e4799e469be088f4adea6ca6b8c7c1f805d69b17b923c47ba3c52100d1e6f5d05ffe3fe9aa7d506a0a6d6a5dca019cf3ceb7f8deab8241cf8e3e7bc433dabcc723f792ac5e9611eb4a379172099e378bd2d748b2ad7abeadb41103c06f11a96ece46787e6bd1e21d33f)
(pk 9 28 0xab3ae5749fee7a3e292b8e2762916acceb501917cc1f1d7a6cfdf1165484ba457990795ead2489f64687ccaef24532d19953e1fbea5780c42ef87de55a594b27a55bc8f23d2a5a4c8212c5ff2bcb3d6378fd2a65b3a8c4f22f988b8dfdf264bbee10395ef32f3c215f50fab51e22d670cf7932fbd294db22f29bd632d34de44a6f7c8f493551f562bddf963510498bbd4922f08ac9bd8e4594e670be7a8f1093d351af97144aab5d124e7d585782faac8845e718f18d51fa67e55bcc07cafd569d0bc7ffe3539e944af2e4f22149f2cd9d8eca75f144f2c8f914a3ab1783fe7a4d242261f57d04944f5faac3f2a007d588bb244d67d7f179297d4d79af56f5e5cf19c1978bdc4d65c0994ae15d74d22bed8e42bff8bfd34f25fa722eab6e09feca0485f82e3329c6deb1ed4ff96536b67bce47c8fe78e7c42ba3444670fa3c0c7f4062259e8d78d58022ff32080af7e546a3c06bf88749e233def47bdd74ff229abc075e4e3b33f75))))
(br 111
(pk 8 25 0x1bd9427e4a5c924e8fdfc4a6f468fc410fd6ac937dfec8b7338e4dbc6b4fcfbe42dd51b7bfa5da63ca7df357b49fb552edb64b2a35e5da339bf9e7795d64de279325b832f14fd5b76bcb6c26cb8cf19c42658f77ce7e4d3822ec7237cb6da6996e9d3785bd3c977cf2213ea7e2d0f97a194b92f4ed5870f2fbd54b5fc7a7eed11a8d562b89e6feb11982f2f313d6437b18bf9ceb9616c792f248f1f192576ccbbc87008fc2f7d8cd057f94f3b616b92c9022f493b42d19fd637ddf6dafcfe5f8cc2bf3a19645faa25478bce2877fce85bc1739cbcc6f4a4ff287e435a89925e51f2f4d1c0b28bddda3a711690cad8cd4edeb1c67b4a3e7e1796a6763a0e50cb97ec74793c21cb365a309f92a613c0bd1b0cb551a3d644d4d92e7215d)
(br 103
(pk 8 22 0x79b28fbf11fb7adb4a8f11fd590e4d46b0ca1ff8e956cea5b8ce5f47a5b5e1359f23ec842143e962d2180c17599f88d21ed186ca951306405867b574a078161664aa5c9fed93f4acab2e7f100d9f26b2495652631d86baff20f768214b5bc1f81be405e1e7e2767fda792b07ce7fc71618bc1f9caf92a4acb2653fcd642f4d9e5d43fdb3cace49da4ac65bc1790cde017d9cd908bffb4f395cf79997e5c864850125dc49763390dec640e99caafc5e3fe3257147f30e24f15ce6fe15c340bc90bf9d364d9f4c640bec5e719d17c952b930de33ca8fe9b17a3d04955f0c6dfe5ffb67941b34d)
(pk 8 25 0x2b942b9f3fef2f5a1ca4fdc8ce0aee7d3cf3481b7ab55340079f9fe534bde92e7398217cba8f9f89fe47476f1bc6f9f8858b4d8aebf15bcc9272e769b22afcd654d37e49e76cd26f4aef7b9d9f13cba6f9575bfcc0b16b250a0bbc8326505638ade21d1f2bfd6749d73ec934ca86fcf90997ccd2e4f3ce94ef9bc6f15ffdb64cc70e68dde650d37becd3e6f2279071ff4d9d2182e032ea3c425f0fdf6940669c5f6512b7d3433f3d6af332ae8063f17595c8de3ea58f0ce6ff10bc3f2117d4d478853bdf32a3ba4a71785e7e06861aead67eef97dbd33f05e5b66f56d1e26ff2b971aaa73272909b6f7a59b25ceeec9ad5b798995cf7d350e339bcbaebed))))
(br 79
(pk 8 23 0x209dea2c4f05a9a371072b482fef29f941479e05bc3f6abd794f2b4cb93f2b97c37957da78197697af0fdf6ba1bca7de9c65d7689f3f7880962c7ca72769ed2336a8eabffe4ada8dedb3da49883ad3ce37e49cf014b3c811e30125d64e973bc91e4cef8844d2ae73787d6af25dacc8fc729a4f2ff58bfa685710b9d2fa56ac9f323da708a715d4d532e9aa2097bf9e1f1765cf7d3298feac5ded1be3e7e7523d2fe64927e2f78a34be8f7685c4be529adebd46e2bb4bb592eb3a97ffc8f26946f83)
(br 175
(pk 5 14 0x51b9ef109cabc86fee8ae5544d4f3973e9a5d3794d4d77de31eeb28b7d1f7ec2ff3)
(br 111
(pk 9 32 0x419df065ba3f1b8b509478a65dbea15d451979c4dec75fa5add5b792b73f2b6d31e19afe5ca61732abefe2561ed23d190652e61d3905069f9664671abc8ea5730d6d1e69a777dcfdd8211aa3a969d64b7ac70a174ba91fda33b0c3ef26f56fd8b91e837d1d51e7d1694283aff543ae9eb23ca75bdb803c946ea32f05a5b1de6ed20a3d8e379f9d9f56a761ab61f795f9f54c4d28e12419d8c3838195089e2b83e8f065d67b7db775a9eb657981eb32690bdfceb6faa97f13f6eb0d1ef3535fddf15c83ba4a63e5ffc92e1fa71cd6cde21455586419f8aea60c9e34ec70f8431e6ad6c1719c0ccb9bc1363fc89edb9aaeb7d29a7e5b9d419187d6532bcfa75e734c7b544a1710765cd34f7f75c181de9031abf82e6dd9de3353cc704b3cde962fe0a53081266badcfc4fc7e3dce25c5ad44c825fd182f8e3add763b9d46fa6e904aea1649058e8f6493c8f4fe989feeafd4d2c409694f8e4fcaed505cc7e43bdd44f4792eb71bab706ba0ebb0a32acd0e9beb562dcec71d7ca279cc10fd923ce7e21475e9ef819a607ed1c6ab5065a5c35d6cada0f3addf4fcb402c7e0e07861ad7f5b83f41d10df4874a716842cfc83a1fad4b76956e5c7d21c78eb2d309ccfde7ab4d)
(br 103
(pk 8 26 0x27f7f3fa9d3a87d1f95fe6fa586f95ceffb173ff6c9fa0e9cf2dd75b73e90c1f92e6fa34c6d32a739bd5b20eb6ef1bd4bf8ec431f9f4ba2edea2ebab9ddf3ced83f6f0bc87fe0fd076ac53db6571f5cf25654bb9ca15a986de961f36dd51efb2352cdedb9577e0c9d4796886254a8ae5fcdfab0aeabca714b34968dce7bcbbedb2f32f38e7cfdbc37a57c60cbfffd54127c52e864fddf414bb9ebd4ea4937c1fe52ffcc431be97ff73845e93d7845f3d2e5a73d07419cfd1ac43f164b48329b2765df64b979a7cc2bedb9cadffd54e78f0e8e5e330bffc0a720138bcdb6bfc20de5433ff46b41e1692a86e77d06e6302cfc2d013ebfce2df4d1c9b7de494a6ff9f4569d3feac370117a35df7d930575d25a56fe17)
(pk 8 29 0x1dea6a3d051ed5a707ccb069a6537c170fc75f2f79cf719950528a6cba3d57e73f0e70fdb9c418fef91e1bf4df1042bcfaccaf7bc40a8d613727fb65390904ae835a9f61aa43df3c4eb3f41e512ec35668f6ebedda9261ff1fd3727f4d14fcac92b8577786abae553658429441d4177d7f12f9f5b6f48d28d02a5def9f8097394d6572f2279d78e0ae862787e2ddead40df177c6ae93eb9c174689f3a4a33885072a094717750fafe77bc92c16d9cd5a9e3ae285572edded12bdb2cc5f3f64b9d6a0492c5de60cfdf655b6dcad52ac91664c34a5593eaa55c193f8f5d0992e9f48b285768345bba390787ec947b6de2b56f348ebdd54ec725c8584ed2bb6cde4bfdb16795d26534fb5b)))))))))))))
(br 162
(br 151
(br 125
(br 169
(pk 9 28 0x5f93b9e0d1b9fad55ac4c6ec21eb98459a87de5ce9b5fcc33f56bc731f3e51976698ee78a3559b46aa8b4c6373f5e59f4aad6978231a58d57d1e2641b3986b14278f06c7e8d92f2cd6141ff1cc6e8abfad65797d67668ce83121d8984e077174b73afe89d20e64f55069fa2308ced7fb2317651d2ce10296dff125646d369747893e4d29906d84dc82c5b1e24b32d6b22ca92e82c716b3e9b60f2656b4787aff2cb9d0d2ade2cc15f22077fe3e416f3fc460ff7662e3ec92c96b72d877922dd2da5c8737faf5431baf81b84b213ff9cb0a0803a41ecd30c7a0fa5de49b5bb08fcf24cdac3afb2c75fdfe5f5f967c9328c4e3b5fc6f5b9cbcafc71c344732f87a6f132649ad04772a1d85b39869af30cb7c3b370f55f25799612cb0faf3d7b9910c9d9b5530e947a4d305b2766a2899fa59732e7638ce3762683b988f41b2e72dd8e1b0fdcca2a58dd8cf12972d74c75b359f35d25189e88de1edb44963b491102b6e1fb)
(br 175
(pk 9 28 0x22489c75666bc076487a4a88e98729216e8e24272a97c58e57a02ba86edba5e29bde53d0047c27ce0f7247e1359afa683cbd5cca250c419512b4d8ee5ef758e7ce416f20cb92b14fd648d5cf44916412543dc7d516eb5e135587dc1afa301cde2779271e11911151e875d4444637cb7c072bc4c723ae3af540f14f1716ab35ea6f0e6867563946d78a62a3cd4c71116ab313266543e067cdba8b6db804e4e6231d78f9372a20f5bd31bc86038887a733a3a551e2f81a6531f97fe3ea7526b1aa8caf35e279b47b56ce01fabdba83c483f47b5e8489d1d199301d2cbd37a2a5d3d2dcea73f62abf6523af0384abfc096ec9b432729fce0aa0201efc7659d840f484addb9d568c51a5522531f603cdafdd78ec23a31696ed1f2cc39fd8c0f0393afc5ae7111d9be3bb8973284afe53273f514fb115196cfbd51d7ddebc73eb5b87f5f6899b110dfde5897ee8f0fcde303dd69af529a647471f2f4a6b716e4447ff64417bd643d0fbcad6e7a2a993582caf0e6f55ea96dc6f3f)
(br 117
(pk 3 2 0x83aa6ad9)
(br 179
(br 189
(pk 8 20 0x591bb1cfa304c2e924d3285a58e8b36dce7f71be9eb542ca337b4ca92a4c7505b6ef739abc6d3fe5196ed4f578c6d4b28947136924abc6666ac599aa6169f1713e165be9e94c1c522902e9a18df14eab9c35e78f44320ea48113546460f4a7a9038c2d356619e399b7f09b8b7f9476427ee60e8df2df20b1cd8929643148871db2d55593dff25c1c8b2a6b9ced5a329cd9ce0fcde91cf6e08eb6e7866991e91)
(pk 9 24 0x16ea4d7b9e5b8cc84cd5ee3d29ba9de3b1071fb9ea3954b2bc0f6ce72072cff61daaa6f8078f30e69843fa4d997930c83abfa2ccaf4789a4451fd86de2e8ea8b669de3b1bb30a0729a18865ea92aa4333201d8caf209cd7fee01f24c2b48bd41da78ea3b4759a57911eeebff64b2827f9de0b4fa9e57836debc95e597572039bcc21e8b6f24d7f146df2e01e543ac116f657fa22aa36a2e74bafe2dced6f9554ba6d844d27c072f57f2ab7ea4039cf64209b2c282dbc6fff4a95e5e91d508ac8176d19c9f356fe83965ab5528f0967bb06d4f350881c614ed5526895584335bea4b22240a8fd83659a2c2fb66bb45bf916ffe39cac7413a3595b49f31dc9374cb7c530714d101cb6a5fd80726904fba6d57f911e886b2ff2bc6a4094e8c07479470f5f6f7a592f071071b47933ea0f46e6c27fec9b03a8b5e13952da96350b6f2300e00f470afc959b1c47d7f6aa3c1f6101ffca3ee51fb03fc24327b7))
(pk 8 35 0x7f13d30b1ee71bbfb3075d9e466b80e711ba0e41223b05b6e01113aa717537e1d88b1affca4942a35842a32f5e5b9d4c0d314d669e8ddaa4ab8b1dda0f431bca1a582d1d759c5cc874dc6aed722554911c5860dea50d7f1be1fdac232e63c7887a453fe089d9855fdab64b71aa59af555a5fd16435b325be8ea1d64b1ce2355acfea5d1e96ff6901ac6446e6bf3422af1fd293a87e371be8490cd7a583d72663997aa93fa712bcb2c31aaffdc0f9ca94b738b4af59a328c0f54b1dc1226a429996b61bdcd78dd2ce203b546f8b4af262091102af2f4e52cce6962633fb0e66a15f4650afed5c596fb66436435f84c351d425ef0cd4b1c76deb9d9241222d31967c98f2a7128cdc67899b)))))
(br 120
(br 117
(pk 7 21 0x1f546231b8cd7e4baf82bccbb4ae9767c66632fa8b2480ea4ab4bab6c59ae7684833de8fb56e450adebbb2b7e29737a334c836a0573bf3ef3acbf73149ea525d190af3d4391d6f1b8e68c8747c9e9127a7633c37790f9bcd71b19ff8b729a4a58f43e95caf7b107e9)
(br 103
(pk 8 22 0x1afebccd2e7146b4d98c5b9117a7f4101c7e9172fcb6259b87a6f459939377a8aa81d46be1b9850398dcf06439374fb34e2669119a4f468a5f750632c37aaa6cc3732bd4b426435babd4bfd54ea973d43fa1d32a8dd7aa49b1377f26d7a4b22625ff74a45e8b70f4b6aa8dc9c96a3330ccfe115f2303e399372f78ebdef0fe3bfc1f98f7abfe5c1f99c55947f2154815abc467b38c65227cd07f23411ea497d7c6c0aaa8347384b21acb5ace6e19d079179ee41bf787383f34739700f4359664a38c8bfa8e0ac65bc1f87f5f9aebfb9e2e1fc4e11adf1bcd8ab7260515bd5fc6f97154371ce69fa3922c52070f51503623725a4d8e4b65986e5f1fbde577d)
(br 68
(pk 8 27 0xb59306b1e0ee653460396e1bc98aef67fba83653120ae6811627467f4b783a7b14736f180e0c5f1fde149309855ff2d37e43986caf4c5c760513a59d78ae4dde25a3233c1d1d01c577174d834dd9fe3e45e707eacc83ed4bf4a292ae24628a5bab301c9f3a87d2e9e130c68c072dc96e433a484cdda3a134f8f413a794645523715c0a339bd4f2de0e4a1ea26085f09cbfaa73116cd59e8d3d40872a58cab5187c676f57f5ad1478cdbe756a86c52d52f937117f463faffa4e71d6ad9aac5cfa051c71d23ade51cb0f4bf89015243fb896b7ebc91)
(br 187
(pk 7 19 0xf5cd6b73b7a96e42f8d96b9728cdc1b6f15c20d5f3c7a4c4a458e6bf76d9c638f734392bb54def663b54e504571164acd7521f9cf60b413ab9790c5c73de34f57ef787d9f38c678a399123302977922cf48bebc1966bb4de2b8dc4559ab61f3d8e76725ff)
(br 54
(pk 6 18 0x37d67e89d044d1b88def065362482a378546c66fa934d89e8c03e906ced9a5b8884c7a1047b8e1b89)
(br 47
(pk 6 17 0x639693891cf8fa4b71cdfade373ce225cd3487b04823e15dede4b581fe95fcbe2d27d9b8e7d3ab90ae1fff0e67b0f44d7f06cb68d12d24a2bc5)
(br 40
(pk 5 13 0x2d62f83d2603afe3889fefa2708b78ae2a3944bd87b739a28d7e5c2be9)
(br 33
(pk 8 24 0xeb1b0ab905754d52fcb89a07e4f9e138abf83d5be6391660e9675ad04df7925111bdece74d936e45be3bca7a1f25ff17f7289cd06e0b393aa5f9c4e1fd2e2e59daa1339e3b9e751107a94f66a87b1263a2734bfd30e98e1e89b9ecd31f9cfeb78d2e8a3ea5c1e938ecaf37d1db47d1cf1c31c57ac571d88d364c1ec482bef062374d93e78363e0de6bc946f637a6e5c7314449e81528e58cb420f464c6623669ed5e331f49471cefcff8a63938ce0dc4f463e988ccaf727fb782a57099c9247ae2e9f)
(br 208
(pk 6 18 0x9c07a4ebf8d8b4267fa322d9cc73b07d5e6f1be5c44229423a45fc26de238e23450568de59ad9a23371b3565c4e639d8ce8922567d2638fafc4a839247a6230257)
(br 215
(pk 7 22 0x150626ee62306c8a5cff1f5f8ec039fe5549a598ec443b8b46237175f3ad2ede391363b95eacfb3467057fd7eb508c12668cde40f0fd1bd186e457a3f5ec4b7231dcaf8f41eaf54a01e6c55892e6849fabebf66bcc48e4ae3963)
(br 222
(pk 6 16 0x31ce4ec23fecd38b54d2225fe8cdc3b09cde3a455ad6769aa92fe4c72625e8df44572670995cde0317738e223d)
(br 229
(pk 8 18 0xdcd731e6d1512b5af9133746116326f6e0f4ae28d138e22cd311578ed24669396687a8a237589ff02e2e2f9478e229b26f4862570f4c76349088bf46cd2544a6df45f07a62188688dc5c1fc48452b6e09af92be8ae15f4b048446aaf9bc491ed1929ec2be990a17ce746229b448e6e7d20a95c766f251247ae03a136a9468acd729b31f48923d09c499552983a256937eedf00ed22fd1a6c27123382a573787a07a0a947640f)
(br 236
(pk 6 15 0x1245754bf4651d9c4d0bf477f30746f9aa4426975be75a507ef63d7e387f49145bee71225cd)
(br 243
(pk 7 16 0x3fd9e8ffc4ca3c700e94974c8071e8275ee912b0747dcd71706e44cda334d9c6715ca372318f524a313893fd8e2669130f4e503b46394ba2a8c777f1c624eb4a60eddbe59ce5466df4b347f3495dbd3789b04844379311417fd18df66a247344a5f492983a40f)
(br 257
(pk 7 18 0x1b0763f9d71c622bb342307487aa30c62403be8d75198cea7d614e23305b357e8ae405519317a730e6dd85504625fa311669f4b3c50559a1b3f472be115bb4243d448a7d193371347d395be01d28e49b13e90d8ae6f2f87a0dc522f2a83ec1d)
(pk 9 26 0xd25ac898e9b731373c3937a318ea315823951af8871bd5378e4ec0fdc8e74661b556a3901c559f73c7a02ae756293659dce68d5272e0db91f79d2cde82b3b368cde322f2119ea6c832e39d21fff1020dd8dc8ea5f5fa09ab7f2488d1967268e65c262be9717d34298e39d23de3714227f349dad53669b59a5ec1b7f99c152ba5de4de1cf475e34d937171da278e3d87c086d8ab38cc9ff7fa35ab9e03b1cb3e939ed613cdb8b9ec119b8f4732e13603e5530746f9c4b7c6c99379bad9e099bcd5ffa3115acc71f9eca3973074226f857cd31c96e7a5c0744b37055ca28fe332619bb34f746bd4b7229189a63dac453651a6c4fa48b2e391e967390d86fce9b17e5cc71ea4b8bff02133487e267151e39f4c7d50de38a1539a3a37de4071b4f4e58e1f69ff08c4e2d96e111cdc9bee2e11be8e407d534a5c4fb3ff813074d39b76f82a22b98ce7b4166bfcd5b3d1888b3cde91cc2a57378e8503a5aceb57af1e903cd51b760735c4d4130746f96f88b3431d2b39671c8d8f4de033a4ae59d5e137d6090eba42a946551b4589))))))))))))))))
(br 170
(pk 9 27 0x27e3024375c567c3b7327f1e47d5956f6558a877bd3fd3f593989e9ad62914bda8a993129d6eb8eb931d9340129aae7e27e5ebc54c076a89f2ab095ecd5fcb77b27f5e318ad6e48a599f9edc61347d271214d93acec271273361d9bd3552a61f0d5c71494a6a313abc68c95f444857d9e80e2688b44888aa5470462c78445445fff71f43b8a3e95cafc717a8a0d22a926290322b94af47a5fe6c8b1225617947b1d4c9bab76b7a72276b0ae1991d21f46c5b5fd467faf81cc1cd75196bea96dc53aa29222ac555e8f0f67f047fc8530d58da968f138c4d53b0b45bedea9d0845911be4fd0c5fa60d8fad61fb4a6c5e889a68d4dee9eb9801d3987ed24caabd9d69b13b168f465156bcd971ee5739a6d46b5a3c446709a526d147d9ea091e6bd3e31185d09126cda9618afe7613fee571d741d5089bf64722615e0a6f1c1a92ac8da5be26965ea935e316aa5d462744bd8e63b455189a08d4952e1f63e1354bfd1a5ce57c1de3e91859b4b199c4160698936a5b70bd39b2fa97a626c34b7dd626daa6aa444278f0366b14ab8966a8bdc7a219f4bd0aa12975fdaaa3591caf95e8f6dda67fcf)
(br 72
(pk 6 31 0x3ad4735d56c5f959d6b1bb7a3563ad559b084415ef00b9e89648989aa2c1661a2a339693d9bc3d)
(br 175
(pk 9 29 0xb277d959df659c7c45b1714a114c24814dab3116244e1f0288b0dac95ee62dc80e2cdac3e7284b9ec928e2b9def1e24e39143f4cc71503b8a3622c5b0a9cbee7e4fcfd0ab7aac1b0ceac5edea2f56e8f17aab152acdc2f79984a7e5ac1b2194918cc6e152df02d7a02910a146e7e920546a924b123d02a391b22a4cfcfd398cec22773a6cdeabde8e71a8c6280e2d2df3911ab33792148a4575733464522ad8dcd786e077b8d8b73937c64c5617b8f4a694a63e1bc8e3c757586f462a111cd16991616c604de362b88c370133428a9cb09d787d1f3fff30bde4962ce6c963a0a4288bdc016ef58ebff527f939148a0224d928e6338a5f38b5d333c41ff591523c2aa5076e78afd13f3b8492d071fcebab6c7199c4160dc57239e52c975bdec94f9dbd9b559d68a964ceb451189f24551823a629a39f9241ac527229891454a3ab1473f73d6b7b9cc4e15c220e33aac4ef7350f9cde5c95655cf528a74637cb7d07732db95e4d6313e8da08ba382ab222908e8c99d736fb97)
(br 95
(pk 7 27 0x1d6de3b1695ec731bec1f04e3b219f6fa460dc64717beaa08dbfdf64d64af7639c08faea5bbbf949cf1f7595ef210c8cfe1178688af9b1cc3ebd30e95ac7b8a07dbc7f3e8b4a4f74c7d299f91)
(pk 9 26 0x5186ea30d98b3756c5b63b09cdcfe7272ad2689cfee06d2737a6136d651c78ea7d8a2acdf743d4fd6ead64afb35d154cc31b4509998cfe6e9cf454851b7aadfefab5a2b9db715faa2a8fae2e374788b7919c0a8ac235ec9d6a4473f1ae51d98918f49b32371e8368466643324d30c070b7e289a3697aa77f2cfa49cc6896e8b4ec0d9d88d15f6c72562c11924ed83d8b02d593247e7d9ab585423a63706656e2347bb5dbb5ac26cb3307968559b463ad2a9b35143ba23d07686491396e1df3ef50550ddaefa47ace91ae1b893144a1249fb09e9bcbfd9273fdcb37f638d77f9118b7bc4c3a1d7c49fc755fce7893b2ce115c37c87b26e44b9eb59020b43912367d1ab1c89fb2d3c91ffee4375fc16871181cbf8dfcf424e7c48cdaaa44486273cfcf1c948d6d611374258b7bb1c83d596718d6efb6173d31cccccd6f0c7fc36789eb99c76b4a3d1f63d61169f40779769d5ee6f7fad64c598f76bddf6cd5acea7d29eb044b5f9fedd6d0bb44d56c724e99b)))))))
(br 161
(br 140
(br 111
(pk 8 26 0x2efd9ccfd5fd4f0594f633740e431344b7e370fa089daab341b24964b9fb91b8d1e3a7793e0db5c6ba553c398398cea7efd86eaf25df93f4b26a939e4a43bf4e663f717e1a021ae97f7a416dc83f6a1f805064b4afb2de98dd1d80e68e3763686ca390c81616582c6e233bd4f41d6ae77f452a61ca91f8986d964113615afd83f18b92c974e9e5337ccd259f998ba065cf135346b521bed)
(br 139
(pk 8 20 0x5f4b148ae752269dd06257d10c5b188ace70db90b73d0c6b31f68b38e58051b254c92c0ac625a92d58cfa1a15a5e9b2295fd31b3d45a7ab6b9c4a0715cb14c1897dc15292d8e6209157d0fac6521f3fa3107e5da82a03afca86643652352186fcfed13e21e9b9253ea0ce337bdcb537a920ddcbec9614145331f515ee750698605a92d60c33c90aed619e12d466eed2f625b9da46d615070d5ae833a9bdecd24c0730ca5da5f4125fb)
(pk 9 30 0x797d9fd05a7ec71aab30fb244d2a029091364a7e951584fdf97dfd63f99682174bfee07fcf4c161f39eb36396e9f9e5ddf69466cfcefda3188662bf30bdada01d23db78838c72c170964899bd0403bd1bdbd793d9063127caf0df0656bf20df4ea972a4a9f498fb5fe699aaf335f456f218cb1356765ae4a9bdef1aada4fa080b3f0e6fe9289a0d0587c87e015166619836de8171dcd83d59bdc053c6024735ea2bca332a339f486b541418f21b5abdc6d73b2c259351cd285b2578b1cfbd2cd17c554d056bce255cc953f77142b560f2999967055663569264fd06f2a6776f44f0a0a53f5ad2a5b78b9959cbd6980b9a7be0f19a6e597abb80ab7419140a6a1a82cfa53398f83ff65b8ced4b506a16a5078469fa2a12791ae6bc63219b0c733be91cc36a6431f80597857b0a79e21cdf6b9)))
(br 120
(br 173
(pk 8 23 0x4fc3d59e7a376bfa9e6b814e718b497deea7061428153ca782e2c8e9fd22c40adf0925a830ddaec596f866bf599d60df3b6e3e35c16368fc55f597cd70fafe7f15e874180e0dbf05483772e9cc665093f5e4833f4b452b7c1a1e9021fc1eacfd732332376dd189486c8496945b183466490cf6b8d722c9e9fcb7c5be1f867c1a130720c7c5bf8b1aed08da1b0f41b7e2a80a0d8345af71fc0bdba0e0a8850c47ae68a41e4ba629bf6324b24f685a82f7438cde4eacaae72f8efb726059299ac94b5197b20f4b9)
(pk 9 27 0x2fefd0e27d2bdee7473a937fb480b5fda71dcbd1cd2191287a0f5757f6dc46be071ccfd7b17db73ebb46f1483ceb22c0386cf63aed6be26807875a46318db514462ce07578cddc739a2fafe5fe1c6e57c197ab1f420dbdb744ceeb3bdc6ed4f964c92dc5dd47f6da02a48fae23ea5da8731d830cf63abc1258e0e6708a9ee2e5a9e6ba0a0c3b1b7398816e29dafe5d25e6b5f06c713b0da3119dc998944cee7559fb548715f8ccbe1fa9438c43ef3e1d1491894b4527be6476772f52c1eae90fa46f363ab49458678cd6ed23773cfe9664ecf315fecd17c378b7680a948a3a99f192ac7a05a0e825d0aa6b88d1d0f4fa22d159a635fd0e1a35c6b9c548a7fc66d2779b0fa665f1696bb68b71d97ca5671685b6b7fa6c3d0ddda7b4d97e332c3b8a411d4174866671f49b3a390797ce283902ed60f964dcd3148cd7e57b991dbde877b87c3eb9943a57c394cfaa555464a76be4265effddadb8379b1da50e46666a552392d8dfe787b9b15eebb0c33150e7cbfcde495f0ec2a24e6ae8ba1bd7cbb673e8b5b7253a3c11579a0c8e355cd8ede215d33f))
(br 170
(pk 9 26 0x299ec5d3dac967dc71bfe58f64d15bb3d6640ccfc0349a94a3a2a98ce32758eccc93f27f195f0cf078ff21e2e7a591b28ace5b92e9a1d578d6b63a287718bcfd7f004ab4b2d9b7cebcee3566abc6bf96ef69eb9032721b4ffb4a2539f94ace13734a29f96894777f125febe686cc17fc12bcd7614e4bd5ad2157f1b80e2d13473960d01aa52dec964c3da513b229ed9b09241872576948b4be973f593c8adcc82e44c143dfad92f79d52b08e62ddbdb905d525b0aa3de89d4be67147e930dc5b1b12d930b6b09a991c828fd153fc9698432d9b0e69f6852369b0ba66765797ddb3f26c663fe2a5a93164d5ac2a53bf91d1ba6dec379e3973c33768b6b69745656cf2df66b0aa2d52f7929dc7a38a08ef3fd2149cffc4c1a310a9fecd0cf274c960a159cbd8a4663b1b2c92b7ac2b5a297d360d4101ddc39a553a2158f43bd3065128f5a7fb7)
(pk 9 34 0x6654b991bec77ba42b34bd30eacee73137fbece54f35ccd7f01c5ab21ae86c6372bc73d6b1337ab34a8cb1ce436b3925d65b9884cbaa6313b8ecfb6a1d5cf9ff68633fb3fd23f4527329bd8b71e9f7dd9dce7d9c0d1b29af452773684884859b964b216071dea7bfa41578c6e2290127cc24a5b9bd5615410f54cac19e0d13188f50dd4bd93e3b3314c93647b0bd20a8cd19069c4769bff0cc0d19d3a2132e7a926e98143d7dfb90e2ccd8f6e4acdbdbd2494e8944560138a08dc6c824c9b3312ffa9299d895fa157d8328834fbb707bb983a1d4486ff3258d4d494f35a42a5bb2adfa3302d0218c2cfd5b49f2bcece2311cfee58af119a62bff75ad64920dcb993f44a39d91529e964c15c199883fee7e2c4b8e7fb1d8b3794f9e29064928e36102564172e7a58f449597703b390aaeb203b0719ec925cef7bddcf251260b16c71c999bdbd20eaed4d098cab83a9ede9fa6f13fb3cbfdd6e7bc48cc50fac86d6a19b920a59f88b06a69f906462b758cf7dad6e79dc37b75f))))
(br 169
(br 166
(br 140
(pk 9 33 0x98d1d0735c76fb421f668ae592cc6e47306b586a13cb67ce71e2bddc264a3547c504e589cee8d41db4731339ee7b40d11bbee79ddda8b12518d4d747b1dcdceb56140df7ccfc7d16b5a1e5a256d41b34ee9e87d1a9911e8d9b35c889683a55d33e831380d2652e2e75e326bd6d41a63d2dcbd0fc566eef9c56dd0fc0759c4acd0fdcdbc6a6a300a83935b506b52f45473eb4b9dc15f78898d51c12262a7aed0f9ce93e83e41dcd8b38c0fe5d6b5367d8b669338e6053d1cc7a8a28ce78e87351fade63bb8732f06139cf48d0b9110fcdf6a897b097773374b1c35721f31889aa278f7b77c37841a9df05116e60ac393e775323e0c73b52dc83cd0fc71bd86ae559ad6014d67a617082baa41ad42ac096a4128c8dadd6149555527d06c3142dc11df41b54bd56d0ebfad56b4c5cd42aaccef1241a2748ce696153d28ef79b7d459fd4127dba369a3f380f59af025bb998138d6b5a8ce8240758b0e60bbc6f7b0a62eacc8e9c82e82c5a3cfef38daa2d1528d7612658c09c156be74f5ef07ed7016d4673bf85148d9)
(br 160
(pk 9 33 0x399af5f255fd6a40bc4e7cba2932cfaa41e588ab64bb5c4ecd7695513a25133955eb53390f80d09f9e1cb72ceeb5adcc0504ee755ef81943846d688e7cf3421fc1ccd5316c83e70aa8b8cad99c350d5cce62815139668ef13bbac44970719d321ca973261ab30a8cead89def4a28cd4efa495e68ed085bb6a0e4dc19de9545f73ea835d07352f436e6f79dd59b16722ff3a288c11cc0d931041436adb557f356f1ab30646778a8ad7df89b21af44df0955ed54f9467a3be2a8277d1306235100583ce9245ed2c8f805efb9e8a6722a52ca0dac0d25769cc4eb25620c7dc8f40ac02a27bb831693ea6ed735aa5e3a96ecf131cc7af64499a1ea0573451cd32410c823cf44275153ef80a2a833bea28789b2eb3b89a5f488a449d78f43f2633a887d6d1aa3a9e83d724a771101cb72f5a71cb296419cdedaa774db1c36f787aa3695d)
(pk 9 28 0x1ae82c255f389d287a2739126d6526aadc61895cdaacf9af0dc1894cfafee7d9891489dcc966254ce467204edf2276643988d1aeb526f8e88973c1911cf7483ab20d670b7a44912a6e6f644e38c2f6eeed9b102a3615d20e884ca0c89566ba0e894ed5ef44a09af395565c1a8f475e0d2e7b59261ce3ceec2598a252b1e32044edd20c7a224ef82c5bc5d677394752cc763492299def20bf4272e4497a8add6de342683de9aa83d58eede22be4d8979d146ac77587cbaf7b0841d144932f79162d8ec3131ea77732276e8aac4ad6faa0def530a9dd2e4946bac0741d144ddaa304e7485be838220e0a412fc48f473338b57f66a5b6e9707b44a282de02a248b2dadb97d0784a2723f25d32091a830ae139d217c98b7d3ef20913a441c5a3d6a8aac4b559f73d7c4db9c19463f1d7cb83f4aa37a7da489bf80b84aadac984d074c839ea64822722045c1bad8b6f1a7a5bb9dcd8504aa9a17335ce51d0aa4aa6a41ed6a241d45aae7028e707a40fc6bf0ae7899c660415bc61b56d5986b3d4741920e5bed51e93ed2b58cf78afe1af38cea3123dec31d2fb491b3df)))
(br 146
(br 103
(pk 8 22 0x5fb9ce515df1fd06bbe1d9381ad7b0974ef975214f66bc877e336ebe9dc6f66b519cafe59febd66c723376899296b2c332ba4a86bdee78f472ff40eb25e52ea22e83e719294b9e3d797fa5d0c2e4b92b2c4ee764b089bfc947d873b8df5f1be7697735be1db5eb390689c9df0bafc6f9b07e3d2c6f772543b7d13a3d7d9a37929c815e4ee8626e5f0974f6b704d9ddea865d16d9272b590529febd3bab34aa5e92592896e67135d47ce83992661b034560386cfa678d73ecb8371e08d2815fe8f4bbf43d7b0dce6e0cb520ca83fe4e41ef6b2506d261a25177f9c2726797749)
(br 173
(pk 7 20 0x10625152f89cb74b0452b7823fe5f4b5fa343f14967b2fb9259cddde497830d3b9c81b1d7f92ebe29d51cd6ab77689c834a7f8bd5f13c59fe5f1337e3ca8be7af831b8cd045bef8ffb3e10540d3935e0d2e8b311b7467b551e2d89cee9b61d219e521b4b2f8a73e2da3d844e920af220389902ee0b96e497bd465f415d)
(br 180
(pk 9 25 0x3be37a5e7a5ce61fffad5ef17a1739eed5a82e6e5b7484bd14a8d4dada5eae8957cef8f44a69c70f654157fe0f25cb595771f46e5ff24be134bfca3a28d0f608517fcf5ef77d6ac9c7415b4efb7a34be1ef173482a98e97fcbe1fad600a957a8d5b5463d77cfaf29912bb5cf264bacd1187d6b1774904dc5ea3d77e6ca37e1f8974a0a37bd944956b02eccbca1985469b0fcbeb5ab3793ba552506077fe82739bed60d8e7776904cc4ef24be16498e21b7bbe1e8dd2cbfff877061fbc9ce97c25aa4bb68a6c6ce7cfa4dec72dd9a522d9f482ef2a37d17695e3330950577399bd45da3d10677269cc2a97545db7e35e583e4e07b47163bbd9dfc923ce783450f436e79f54504d2274cbb7fc7b0ef487a27c25119a5b25ce273db0f93492ad2e73767)
(pk 9 26 0x4e2bfc3d2f4710b92c6e9f1bb1984d9b17c3d4b9a9feb5b750c33397b3cae895bc8a1ea552d93df0e64d24bf0d79e8a415d0f4df449c772c0a464ac50ccf69072e4199c1ed6c953720dec4a8f5ba9f479baee5d09c875f56cee8fbf8f02e32589d104f44f6dd41d2cd40d42e4fbe416f09c97d65f0aa83907a32e788c3f7687a37ff1047b3607bda05ed5e41e93a5c737b07a374501ce65483975f5ba391bcb37944de1ef7c73457687bfea4821537bca5d14eebf917fd457e9637ccc6da4efbfd2a5a9c57d84de5d3d9147a3b9df1d8ae9255fed20bfbc372552f855204ef7f02e7823428b2c7d6b9bcbac213af93e4b7fa64eedd1ca4a08ccff125555b60e7fcb0f44cefee9fe0707e084b45043eba0f4dd9853e4ba54da198ab7e0dae79bb0a3a270aa1eb74de2373bda91ae36905df361326cdce6ff7bc41971ba6c2ee728da8ed1eb489db328e8ec675fd6b454b87d7a05dc8271f5b96abe39960cffefa0ccd15d25bb945bcf617a37963bda89ceb7d77daa7b7f81b2ecf86e1db9e91dd6e6f95a3c7))))
(br 126
(br 140
(pk 8 28 0x8309cb9dd4dbd1be1fad68ac91fa668700f1a1f7384ed4837331c556762dce6bc78d32351bad6c912bba29476a0465c78dbc5c276d2960f5ea3bc186c7a23e9b167e86d0c26fa6aa5b8b835366f41b7ea62e0dcbc187a4b8d7974c41b5ddca3dd299e32cefa1f459508da72ae713a3d856e20e3e09043998e6aa76756c3582f5e0af598f14358f1ae667d4bad6c92560c988b9c3ec3df)
(br 125
(pk 8 25 0x32a91530da7a0a532dd963a0ad615147047ac24b5fd6b26219665bfc77072cf581ec11bec213ffd50aa23c4daaf1b2028f49a4f436c735e9714151323d3ea5afe660f5d6e72dd2c73c1b200e4e354b41c2ae49072da2148d4449d9f7596e4b37d85bad525e3a08cd195ae6c147072fa29ae1ea6e589c9ca9367d1340726ecbac363b1a96755ef13db31ec282ff51830b5d30db5cb737afaf109fbc4d259a92f1c35c90f8352744a38413431aa9c197)
(pk 9 25 0xcddcacd64a3063320c7a96412b3d90483f7bb98b4a0da16a5468af172e41c244824ca2974d854eb8cc5b139dca305cf130f69866519471e2328cba6c4ee7916f421e3a452ea226716baab070aced20a519b2488b5ef4b011b0c2aa541a89f48a28458ba30896cbb9ffe2c876b70560cb32d3644b396c4cf7bb8ee7ebddfc01cee0807c94db54bd22b259052ca0d32ed2cfbcb2ee117b1a846588dc9971312c8ff8d8272275ff84da241c509eda11e78d46e2b3ea5a90aca7744bff9fefd0089c8f13931f61c8f3f54704b3cd8e66d73c63dd107fc7ade9aaff8d12bbaf8a2c31bef7a5bfdba038d43d131fae7af87f8e0a9d716f4c3d05baf45695dc4daf51a4c16d86d79428b70eddd048b73c627235f4276d2dbba51cb3ad7f1387e8a529b2dd0651d31111606b115cc4e150db9e207c1099e325f387ffc0fef49f01c4e3d4a5075b4451494da3fe5d7c4b8687cb74f494bee2e39897fcbe563ea94688d2b2225cb8d9d70625cbb9e6bdbab387e835fcfb4cff398ad8fcefd95)))
(br 121
(br 206
(pk 8 24 0x7737bce13931cdfaa28f20c055a8da5c4c66e40b8f43995c72587d7f9225d7aae94e0d451e1ea510e4b0633693ba3d2e993351ea2c969395b8953747b24332712265061e89ce789454bad5923325e88e5292a6fb4f3c89017734797f3d5660a02864b53389b492d9149074dcfc235dcf8e1f5ac31759d6ac2e416dc9811e31f8e50c5b99cc38512dca091ce49853239acc83718eb8fdc7198df21b49300726dd11258fc7907647e84f1f1635d6624a61721)
(pk 9 25 0x52428a4a5bbb3d4ca64653bf8eb94f1b2b1b84afb2a21b4a5457364789c49aa2dcfabf8712b9832e64520dbb908e6fd03672a3738389475e276aa38e112990dfc23c6fb3cd792b0a29ccba0c87aa24e41bcff8210dcb3199ed1cc1b7fa54944c1abf93a7a837581aee108dd485c4a86507a40e0b475c39ce0ca44e3bdfc0e2eadd8e419a82b2175d368961a5c1bb9664fb3545124a26afe9eb4a1c83f23327d4a249453e5cc906c314c388d36dd089660e5676bfda53d44b7536e64979e59c2836d70ad025fa8e6e29158d51e2643a889b251f7e40a6cc33b928f49520e6ba6dcee444a28f739cffda1c70d7b75448cfa41f9928a9478b627204ef4d2e09a97bf0f4bff20d1af2ac286f0773985138346fa8e6c9508a7c2e2933205744b9cc7c072918f1c1fa8fa34cb0aa6520b9c9c64c73141b15c184ed473e47205c7f241ab78de5cec98e439e94f48c63982acecd62d3d38d1427e703456fd5a94fc80e27ca1138dda9ea487691bf850ad4745ca9e506a3516597e985a68f64932acc7e8fb1c88e4dd6b949990cb))
(br 186
(br 111
(pk 7 20 0x1bb9934f47729b28f01f1ba3b50d7249f0ee4d24e2e51d95a88b0fb4b8c1b0c81f130b95552dde720e691b986521734df96e8fa607b47fe0fa9c19fe832273a53358e3bf2fc8f920dcf13115d1749e91399720c6e81)
(br 106
(br 173
(pk 7 18 0x9f7242a2de44fbfa2537c66ff0d761cdafe136fc2939a6c7a83614fd4bbc8dcd4830ae93b83d056cec97bdd626a6cefb99256b253ba5de4b631639b5c369fb27f8b39a9bebe12afd4fab32f9dc6f8cde5a43d5d)
(pk 9 27 0x7170b86b650e3bf472a39a26fc4bfe2eaf9472e05c5fa37fbcf381a9087a5eb9a1d5b2fffc2723085746e43a2dac385c7a8f02f1241ed54ba0dba45b38e4436b2f8e6ba2ed6ce7dfc3679f4e23b7cebb2ab6641a234d82ebf807942d535fbe590f41773ab63ebae02c3966fe5d4f8b289733721d6aee2f90797ffa31b17f07bdf35dfe894dbb3c6e36660f46b86dbf9544a6cbe139b3ce20a8be0a8de0f2279d6a0ac526415bf73ceb75e8f2265cbf353b86bfe1af6753f664054a9ca5c6a8f3ba1c840a908328ad997fa5cee89ed26c5a4a85ed74603d153f47e9bb665b7a34491ebe41c14db96929da4a0552b5bcba3807a99391507a216a89d955ce0bcad19256b79251240e10d16714f81ed18d49559a6ceef2975dc71ae16e8d459d7a1d6b2abda7d3bf06599b24bc89f43bfa2fae9df408df199dd2e721c80e0aa2caa96787a309c875f290685c3c783c737d1cba386b82c180abb2a17d75c41e8a57cd73938a0fff4c77dce9743a568c94ba353bf83cee8938e9))
(pk 7 21 0x5376a32e5ce03bde490f9faf2be738f44212bcee5e4fd38cb63fe5e0cba29cada842ee2939bbeb5a0d4ce5550f93eff4f6c84a95f3e9147fe213ba3d656a5d087c9139e5f3998cfd531087c15d2b52e9df1c72372f9f58e8310aca52fdba6bb3590ce2f2830dacea32052ec989)))
(pk 9 28 0x93cf264a46b03bc8cef78e311e2bd263ff930f7be77da162c842b9b1257cefd9054377331d7e5413b5e773f5b7ca2954f9df135ad3005332695530f98fdadbbaf34e397def09c7ac935fbe1990a1c738277dfa4a7bfc8b3b9d927cc34d2a63bba64953bf477a0288473265b7bf4d97d0c3cf7c9946efcab8259a5139bb3d1943a350e88d043b5fa6fa77cd736946a6b703d4d902f126f79dd15a10999e22c42cd892898b5113b087d9bdf1fa89768b59ac2cfbfe28398fd7eed2695251e9cf2656b647e909dc95266984ddf2307a56a4448bf8e37c98acb37f668b49f5b46b9090c77d334cb724f3944e61cc1c6fb542acd73c330f400ed944a8930f80a5bdf0de094c8cee415f31fc84fb4f3ce77c840389dd6216abb43d3baff2a09efd452a5f493beb707a211d9cc4eefac8b57f2f96edbc51477f9b288b5aa309a8da6bb9c5a72bf0fa550e49648f5fe82cd53464eff5ad5da77226297d4821b21e9dde466370fdda952b1b))))))
(br 173
(br 146
(pk 9 25 0x30c9422a34bab4645824be2ebe9f89698993dc23a38f9043f6727a3f14cd8d55fbf2089a566814d9bff8d58f3f4a5c5c4d06ada17054fdd2f26a86c2a0bad5ce2d069fa272fa2b244d77ee9dfd2e8d53cfa2343a6d2c6e6f1695e5f455a92975ab0617d4c1f9f51e3e47c52cf2c099fe8cfa96a7b0a2d9717d0f06690f8cd93bc630d2ffb0a340a5d4f5e5cc7302e3a055a92a352cd0a04672093471993e490fc4de4ffd2e4536f770de4b06ed19c221ad251ea91b7a8b603467a8ddc9919c5b20c8bb5a4fe43bf5cc9aabf7328e9f483378e77e2d73b991fd7d4fd7f870896cbf21daa7226ee2d998a322fd20c7f2e05afc4c46bf80e96d52fdfa365f9b8e3dd0dc9df612b98ddfed50d9fa270b8bf734182e7d9b1c8dd857f2ea5a6d4f37a97b2fe0d6e8c31341b0e3941bdbb4d2834a3485c9b873e924dc02e0c4d8ef6d2ee1b817d2fd349387b7f8fb2e7767cfd1c74c4bda1f3f9df2724a914cb09c757eea8d58302c9c77492f5366aa042722bf2d4e5aaff96be414396e74751bb50625d4a28552bac0d3fbfe1f0fc7e9344a5be4e5ad9c4a83d53fd067e3ad2a5ddc7be76f95)
(br 126
(br 125
(pk 7 19 0x11a64f64a5ae2d4b6842ab74992f8da13b2a87fff1107e660285854b697a3d5fe3dfeed0f55b2f94a81e3308cbd51f5aa5fc34606fffafafe0d17f542f68d7f8f16a04a73f0bf676aad6ed4fcc941e22c3f73a096e753e908ed0157dce6c7303455ff061fac9618e64c0a1f3fe9907ab636bec3f97148fa3f5fc5a275acb74b90788b29c1b555b29c13a9067ee74595)
(pk 9 25 0xc32522adad4e6156f46d08b7746bec2fa8ffd6eeb63bb43e45940f9b1d754b3a906627ff6ab5e16ef48f2fcfc5f2deb64fddcd543c68eaba47917fcd420f37fefb04822f47a5d6f54d6d3ea59ec98be13c7a8ec87e3984b778f61935a99ceeb152d6730d9426650a3997d6e3d415ff1872e18697ff41d4837523d52d1e30ffcefbd8317a1141c5a4a36a3ca5f6ea7179720d33d92eee41354b133eace1fbf4537f92b9a357f1368eef44cbb52ffe5be372fab67d28e5a90bd619f61c7fb981c3e97dcd6e0456fb0d2cbeb387ddc8d25a9d51cc8da62a07c97a69f9dd077a6d0a659a5c664457f28d7c6d4b27033d1b06a6969f97f7a41add1574136ba34f18827b77130f8bf466ac687e5fe9a5ceb0a87cb71b375f5cefd950d713a92589d31edaa13157e8eba520cd427ef316958a455b9063d0f82b9209c2aad9cc9a0e3c959f84e5be127e73820b63ce6b387ec9503cd7b7ac2955f21))
(br 121
(pk 9 27 0x5f9487a776150e4b277e61b906f7a03e36e4da790c9ce6712efe5cf2566e4b7ceaa679bf1ca93e8de6c834b614155fd22439e30acc36eee71325835f8ee671e292d6e7f60dbecf37ed2730f4fa37298d21ca4c34bff92f9911f7efd1598a7ed67833f40b1b0d436737256c98c3ff690b96536723f9df740d2e82c6d11204231e89a61b74fa96c25f82fe46e4e69534535499146c5d3f47f521ffc9361b5fa0eed2bc7f29722f634d28301a17527ec74530e2e8a57e83cb1ccfe977d129cee5a5aabfee8ba4e1fce5de540dc78d57e82e4c358a9f805c9c6dc8bd52e2e07e3c270fb94aad6578e61a5275135853f457d09d864b3ed1c8999b483d59697176a898a46e6c0b97ae2e6bd3f3eb5514e5a4fdbf8fd39bd52e0586a3706c66fd5187c2d4deaafe1fa83cc72ee41b1e8373f0172b4c6394bf4feab64c7f4a6ce0d4d737c9c37daba658e661c1852e46fb0b0acfa3cead527c4c93ac87a9fa9b49cc2729390b9da13cba9b482e3f04dfae3259fa2738c3f4b8dda7e0bb498c7c731a3983fb21)
(br 117
(pk 5 14 0xefa3c17169c65794287295fd5b05b19b0c53eab6875fc2b4de25d69)
(br 166
(pk 8 31 0x186d5611fc75210d8b42a854bad721dcc735f23c85c5d0e9ae0d3e843a5ccdbf070322fb993349fc8f43b4b0a647573a7ca31f229cd284e6702a6bd1a0e0ba3a35c7c874909ae9075ff7a9f652e132c3391cda4e7a76437061fe344b261fdc8d5fa1670d6a89cea172f8e695427efb3ea797492a41b11a1fe7213997c6683b1d84947f138243a61a59c905d5abda05d4647c1bb9b7638c31a7be0b98ca135c61c3a9e1b12a934f3282e764297325f73849a5248325a0e269aea79d7a0c4eca0a5d8e81d068cd4d7f6a9de3c8fed469766c2105a0ba9753bed79b332cb7248934ca6498714c18af20e330fcb1cd188314e3592bde2774943b09160c153ba0744e870d9328c2ebe3982e272fada493bac9489ae8f5bd)
(pk 9 25 0x17c16216f5dac707535ef855c8d55215138f473d1bb46c725a112fa0e0b108b585516c764affde3324ad4b294ba25974f4694a39ffca9dc732ec1845a99dfc9d6dbac8840a1b068211530ca754212cafb551abf415fc9d6d015247eda9abda598a77f4842663ea1dd68a15138ccbebf91aa60513ba843a45f439f4dcefea9aa932a255240d19af5daadada8f1ab0b4bb85a0cd4928fe839675f468fec7af46fb54d56bc7a2b62fd9d7f95478b39ca935ca127c7a0aafb0aecf3ae3321b391ebc9ef2a374dea8be4935d0747a5d7f7712eeb1bea9cceefd1df068dd7edd36ef546a83a6cb3b9e92fe4dc1ecc8a3494ba9b2585694d9dce6acd1ef2ba177556723dcec873b2777953d459abfed2c29be13efe94ac86ae473e4ee97106d57679af2ea7e54e7ff2d03d5f27960b93))))))
(br 109
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 177
(br 146
(br 120
(pk 8 29 0x39d0a9265eec74173ad44553529444460b5aca666dfd15673a83174f60ad6de1cf973847fee7afee24380e72ebc3973eb29cfc77cde19e288e98773f43ae780745bf8f97f378967f5b1bf5512388a8e66e148a4e47e44d9dee271b9c4d7b9932ff0639a289dba25ff790b7ce257235faa374183687891bc0e259f9d64dec51c3907d6b595e4393b541f269ae43d9dba13f3ca7df28cdc87bf0dca6dea4827b1bbfca54c2dfa3981ba3973f42a4b9dace039064dd396168fecbbf25ee96a3f118a54d36231bb4a41b9c944687489cf4b9fbaa06c458fa15fbc928e6a48ddd895f)
(br 118
(pk 8 21 0x9deee637265486fba9b0de7e1508bf50e7b185bb7e731db169b0650e94efaf85f4db8bb1c3f5fada713313b5e2516cef9db0d312a9d69bbfd09cf4fce4b4290596cbe64c539555071b92894ce59df3bf4ca53f758fe3aa55117ef509c6cfd61264837e7b0381b7e8453306129dfc5a9b7801d5fc7c0fb9df8ada3c897fa70629f7ce6bf6bc8f0acfcc75335e9fada1fc251b1c36d52f58b115f149ecbe01e839b97)
(pk 9 29 0x19826a8d2ee731676e6337d51ebfb57be4b8a52a3d8b218a2c9ac973b0a5a24c710e0a512c744ac72267ac2f70dcb87f5fd667122262d60d30766f16c9a6bd2dbaf7448dc076111906ffdf0957f73c66c29177ce60b3fa4f42eb9e2c4a3f0586c3bc71ce3a417eab35241b53897e4d4e0edeef86dce11bf8b4fe8bb850f92aaaa1dc38674ce277c2c8382d480d227f209a87f1fa25ef4744114480f44fd1be8d7ef72bc2aefc18c70da0dcc6f361cdbaa57c005d0b9c4901d63a8b1cccd59907853bc39a66351d7bc9a087cba22c3f6342e6237da8d4dc86ed31352daaa5e225a2f7450377e9b9728c6e966bb74af6392e5a2a2909aa2a657c1ef80be7906996c4bd3cd12e9b91df0cc6cbbaa0b555bb1f3f1074b52dd4488d4620d288d3f35c5336dd51910f56bc9be64bf2714a0c717529b838e698bb3faa8e466834d9b896a5cc89d92895ab9c7f51888584ea3296f7b)))
(br 166
(pk 9 44 0x733ac77afa5b6668dcca3aecf51657a353d614167df6f5e28ae706936461ff1d7f20eeb5404c49a12f61cd0d6c5f7e9748f6f5304db2947320fd666f78efc59f9df1fb072e19a5c3f3f4e64a26830fe120e33479fa2682e4dd4f8839cd37644d6cc9af0f9fa87199752e4e5923a8925521f479752e5f3f48841dc8e52a125788c6ed1ac2263356d4c9f837b28ce476fb6641a6bc44ad40725527f27d5b767a3dce874467e9ed0e28e9a3efe832ed128ccd82c2f7b1c717351dbee41fa0c1b9ca3288fed4269920f3d185298398c7309051168ee8e7df109a2725a13a5c7c274a474731386e8c15dd1cfbe2309e3ec9df5f1df83b0b3628decba4da91ca8b9cbee68f2c817be00f072fbf452948323d08839768a3ae7452577d366ec61545d93f43e832214d1afe4a9b77cbeb38551e239f86f1d1d15660d7bed5478bfcef13dd9890e4fed51688c2d89257398dba278d21)
(br 186
(br 121
(pk 8 22 0xfd1151ad4dd2e966272fd750725dfedee642251a939a5ca337628407319697fd9e3f5af6144b0e579cfba28dbe0e3793883d1aeca8667330ebf13614bb36016aa22874fc51fcb9d8531a6ec98e224bcdafe248494239834bb0a6f11b7536e7110be79ae50ad63b1720eac92e437b9cca5fa7525fc8e7746bc51ce692f4403a8e3c1381f824525ecfc2729c291e44721fc91d68aecf118d9ccdee7790cdae57a12c2a6e0cf2358921)
(br 126
(pk 7 19 0xaf75ac8f39cf1e83ef84629cf5ac8b2ca28558fef19ad45f9b3fe7e2f5399341cb805639374c4ecd2dd1444876397d1536e7b5a3298f94e7f2a41c4689642ca2f7213be2135f24a251d0710dae834aa5)
(pk 9 33 0x259b9e436e8cc16be8735e4bd547322c7f9cb9d9ca792cd2fe6e6cca50fad4ff77c95cf64b2e7afc960ca31fe92f2a754a35977e3cb2bf252139f0a596b897f24aba890954fa3c6edfe8398256dbf13f5981ad8e1a1781bf722cdf90b9d459c473efa0744d1ba125bebfb7a0da4a8b7bd8ea4fd3be860dea915d6ba595fd7c2f60daa5f5fc734580ef7b7add8711525df2df3303473831c57d07ff17c6ef9c2dc7d18425d592328c3b2d9b3be1bb4393e26a3d2ec29c53603a1938fe8834f8cc8f6aa8407a316fcd9092d13f4589c837928efdce8660f7190a3989a0d854d5eb2579d368f0141b5f3f51ed5516b573a4a5c8b0746f31223f546ed074d89ce6891cd75ae4c7f97e5b253b615d6b2152ca99f8667309a987c33bff3d06d50edfa069bb7388b111b7bf5941d4dcec29c7fc8344d556a5f907feb5971c5aad79067eaaa0389c46a373a5d3f8704d838f097277e59c95d0ec3913f74fd4c1fc58cefc5fb9a3e5dced994a4b97ee445ce5d0b1fa62d653f1cdfa90549488e7240b19b263c47fb974a3a0e236153fa2c8f39d493046372e8dbbe51d7f27d8b7b88d190d1)))
(br 95
(pk 0 0 0x0)
(br 191
(pk 9 26 0x7314a3efd2cc19d1af947ce04aa68bb3c2a7e8cefdce4d3ccd82c26525e9080e0a8dc88fd5b8448ca3046b99d79eb5269552c298c89d51124f421b0584c8445641b878a1b727cf5909c50588b9c0b82230b37e4dc8b3cf43cd96f4c28e2af80e234da982d1e1f612551484e7bd1ca883ad2e86cbfd1e737e10ef42159266f4ce73f9c44932539c59cf0849a2a88d8448c27259518cdc23a6f6531ccad735ec2a8f1da5515b72fcfca20ad33f51ecd0997e242ce5a01eb09a1c4a7a1f7bb241fbccab098b8a72a51eff6dcfd116cd6f5ccb235c9f396fdf209289936eca7077b9ae8e87ec927c944a33b09ae9eb1d928e87c8ffb9c6bda9ec25ff342a71a6bbbe7eb7a35c984a4f1c3ee79528d3ff78fd13439edd6d57bd85cec947828953f73816c91453df133d92a1c9c20c64f6d5e7d105473ed6892a54fd216f)
(pk 7 24 0x5d25454765152ff10746c762c165be017e88f4a4d21c4b2a0a3de0c84213f7548d6b25b0a6088d2a8a4e2cbf44e191e52e6b39b9c1a216a8d57b7ed495745dc0f2324d2f4c0f8a57a92fe02a32d50e0b13495ee136fe84bcbf45210ea9c4464e0696bd8d57eb1c42ff5f3fc16ffe9852865bb2aa3d65cc16632ff7cf22d63d3705bd531bc2af2de8321b8aa2efcfdb7))))))
(br 146
(pk 9 37 0x1ff154c6c2aa07925df09c2ee753c2a1b5f9d56a97198ddaa824f1c3e11b964bcb09bdc5cbd2501fcdc497af244a0e1707e92bfb09c861c497a6e7fea8bd82456f53521af880baf536eb0a8dd9f038ea1f0aa1c994b910366a43cbcb28ece0e49dbabf19a8c0bcb22f7c9b97717fff71effe376aafde22203c19dcba6a8e49b330f817a16e9de8d20609abdf4b2585ce2e4937354884cdea5792477199ab5417231cf04e46e2337bfe8c153bc1955638b60fc8daa331be4a8f73ad56b0a9dd0e837b88c48f453295ebbebf96ea329a4837fe4dc1854bf8a0d7c1d1924a5bae2e5ea6cdc9b51a9a3268e6e9bbdd060ba3a409365b38a2b939e4d9aaa7beadbb3d7f78cb852e6b3a29466e7ba5790ac4906619cd2c7f438b69720ffdba447ebb8bd1108c1c39918905daa1ce241701dfe722dd183689832395224bd3b89304a3d51107a4ebfb7403f05eaab3a3b127f4238378b9d15ee46cb8477f13a1244eaab6f7a09301cea15ef8674c27c25dfb)
(br 126
(pk 8 29 0xa4ce36092a123d5cc85b619321502cfc4e7db981e866f70fd6e37265cf8da62f4c5a188498ea2bc8f2483bd08d3601d032a1397a9fb5e46a565c9f854d43aed5958309e581584d92c8ea599b09e3cb71187ec70509e12cc16a801b25b5ac2714973f0812da3c679cc3f1bbea57a5b24d799883c8641d5455fc67b2476e7152f5598328d065b80e23113a8ea4ee7450fa7f2a11883959b97ef95b4aa7e9759c6d21d03afe5d2353f4b92eaa0eb25fe5bb8873988d85044e262dd194683df22a925ee8070122a519b1d2e2ceabbbedfa1ce088c077bc15951cc8cd306cb68f7b8ea0dc7ea94e552c9c7323ddf276a8b4a5ef367b8b73f059caa9f9c52f75328a3f8df6845be79364dd362d158e2296c294e7984ce0c1f30c832397ff)
(br 166
(pk 9 42 0x4ceb3ac428b61567dcf47b77be3320fdbabd02e4e13ad8efaa13bf9076708e2a7af723c3505c5a5ba1dcf0db99251fa120c36e7d3c672f4ef12b3b9ce4c6848c33bd67250f9c86cee90a03cb5fc0d4e73bf43121b0f80e877594afee7a99dd866c0d6b39ca126382273470832f66dcca1d730598d7c7946071cf4489b08b5cc6fa1cc09c698bab32913acefe8e6e7b992901d042b095fe0ef1451cf0417d51a14395e68e33d1d734b6abc5cf3d04fab5b0e46ac2b5257373a2a1daa849277484bbe517aa46c9df4538c3f0abad5b7bad4674f4e683de8a36ea0ee64bd4b53c75b9b766c98df439faf7738849553dc73be1fa0dee7e9cccce64833684854d5722049c994387c6639b523ddd4c0875659361254699f3321990b8e6334bb591303a186efcda35092dd82cde2965bfc5c333d9e11199a1892326e0c3be96fc09dd03aecf11b9a0c5b73d092dd82cc0778b54455e3d1df19e8f758cd061b5ac9a28cca1d5b5fce7ea88b8ce232e478df5d08c4aa67e07330d04eb46bfa0d6b262325438d7bf4444e8d738cc95f121de26d43ea68480ec273b7)
(pk 9 24 0x51bfc6d4b31a85416770f45b5faca1c0e52b50f7c5ff9feefd19471e29b3ad4b2ee5d37654ff23aa5f9ff4621790fad4ba77c736f4d126e929af2f5b70aaaaa6619dd7f9f8a3db9b7c1f071e7fd2af7b9eb57325e925094ba24a5649cff17f7aa9139070bbbe38edc159f8e6523677d6afd25624dc9b732770a8a65d63a0ea782a3c81566639750e3d26c95c7727bb9ffce2071fe9b03edc21199754803dfea8ef8efb9b1c152f555a8b61b455fcee455fccc267667fc4d99ae94e1c95dbd184120a4de843172e9c4939245399497c08df6497a10e8cdc66878906e3d735e8f5e4cc732328e287559d0928f579e4e1b968fe46a56d4e7a531ca44973791992f5090335ea9416aa33361fc8c6fc491ad5254ab3e9bf74383715bf967518df5fddc0dca92a2aff7e86e84afe23ad83d7f9f813a8857f4dc786f88c6e87b20b573466e1ebfd1e5e949e45bdf11894fe11c3d339e1af7cfe9c8cce2968d53cee957bc46431cfdc95e76e450d7dd5b4da35a32152575949372c4abd0d9aa0a6dece390d7be8b64057720e9222bf492727921b504fdf118dc83fe3d03ee93)))))))))))
(br 174
(br 186
(pk 8 37 0x5e834e8fef71188711989b89f26a12a4421793e8f2e96e1bb9d546e45525f1cdfa2f04cc62437f11cf691f44ee5d1b05e6207568a48da68cf74a7683d4c43643a9373f45f15109471cd74ee21d156a12db92a46d34ca68917d5544b555a2fa927effc8ba29a6217b2aadb9d8a41b968541a33297872eaaa27f552a8488c7f568847673d183d5d9e2d11a8cba953103831f2dbb4ebdf6651cfc6ccbea4e68f691da127b2e88deeaf0dd149c1b933dc0e7ba8e774493f2119ec91a3ecc0398851935fb388cf74e2f8994711927ec4f17c3db9a59d344bdda54e5782663f6ad1d80e27a7e279b0bb29bc1e959f4660b)
(br 160
(br 179
(pk 7 21 0x45033fef2ecf02a9b0a1b569f6ff05a9d2e4c83d7501aba5ead6756cc426a0f62b4bd819dafa35b54c0a210f46ec2f7c2ed3a49febe2fb4d18df27cea497356b9efb0afc8dd4586d4d853d90c980751c2712a22f)
(br 196
(pk 8 29 0x83ff30c953f4a9fd134ba3f88cf62f8572aa36902bb92afd2576ecd36e7628b2f53a7e873882cba7f47f7388b6f5a27fa70a09d386bcc32ba3146567f10b0a1e9ec216dfdc36e63bebf51958f51086d9a697eb0a6e28cafec26a5c677d52b9c061b109ccd50d537d958ecd5d98eb6d1180d7d8dc664ae0cd5a3219245172e06b4fcbc0dc294fb701d487d84d2f4a3de928d74427f47bbde140f49d39587a949bb555ea289)
(br 123
(pk 7 25 0x1c61f71536927dcb81b921a81def26338841b370a86e94ee125de0d035885a10a8df28f4e26dce9f42035aab68ca4bdfb28e848ed7e4338b66375f098a726623d31618c539f45a11fdd683f2028851748a3e40aa722137b0bfa752232a3d93cbff7)
(pk 9 29 0x17e79255570a6cffca3814065e0e6976856b4528e0397a9267230a960cee1c6ff3bd3391353b55ec52a7b70ef7e263d748bfa726585278a727a6d0c730bdb76aff9ca09dcf62780e8ca2835324f7ca317bcb4261a3c2a03a8b04f9717d13d9ca0d6ad53fad2c28df35039d1677262272719a381406ed6dc1ad1ffa99456e76a4979fd1b3b420a53953c281a75e61a09c64d7a0fc8ca58308bfa3ddf90c4f1e94413268f5da0f5cd4e3dae9cbbe511fb48948447ec457902b0a4f1100f9d4ca3261b95095cea3ad1ea485152b57e15412c5c0840e16dc6f6dea1d047a854df1ef427e9363da3d2ea6a30d1358500fa46eeb266a8d84fa55208c949f05a8d6a01d7b4e29cbd0d6854cfdd2695b8c383730bd6cd46e7b7107a498fc44e2408e71fad766c905946e406827fa49fe7b973fa3da0fc849a306b1ed28ce13c28841c92d165b82dda3f36644dc2924730d96e8314d9b473fa3d01546ba35e26ee3dcfcbc4f83d108960da505df390347e0f4ff851063fa330a82973b87e269207b473ffb2b1f7463738b6668e7f915f86ca54cc336f3f5f))))
(br 179
(pk 7 30 0x37502c2ad5ab2a9aa2069dba96cf5fa9dbabe6b93eb6ab7dec28bfdfff17c2c0b00ebee4bf1bc7b3a6ef3cbfd21bcbfff2e69f3107bff67f93463614812f54f532f90c6a0b5fbc909aa230fcad0b7b1552127d04deef8ffdd26fa2f011ba0ad38ce210179516c298d46ab1782cf7121eefca5554382c6f447dafa8da4f6ab5382ccc453695)
(br 164
(br 173
(pk 8 25 0x1aad25fd193733182d0748bca30f7541e9cdc9a698160a523397ffe0f47f4583034dfbe134a09549b8e7a5ef6e935a599fd3f5daf6175efc9da17f9773fc3dcb9c61fdfb9db3261fb178dfcc61bf1b82ca17d87b3f0dee12ea98fe1e98c7b7776a085898353f6f0de20fcb048384a7720b73905740df3419862ec5355ec82362e8a82a6f9fa3db98c22bdda2bf62f194272269d7826b0dccba652da0995295bce4fcc22a3753c167507e0ca551affcc738a07ef63de1417ee921)
(br 109
(pk 0 0 0x0)
(br 177
(pk 9 21 0x3fd4627a980e3fbeca73f452dc1b7328c4c9fcba8b1bcfe0a80eeb8932e13fd4915ff3a518d984e63549c1254e9bfecfb09eed31123fbdd4c9b2a8550fcb3de46e3b83055635f1febfe622afa0b90cc970d2901daaf316cb753a27b1cc7b056895a6f3a30cbcfde4d981ca3df28c13c9e628feca797b518e7a5449b8a2e704523756a8d3a5bed5264ed666151151ee7e399ec6e27b3a70d49d7b8335574a72979b6e9f9944f557c4b92b0b0796fd39754ca315baaa815063fbf0ccf63d9bbdd88fad16cfd5b94e072d4b6883b970ac51ef9c6abd8287b29e5c070aeadf97c8247d16f23d5a7ef7c47f763bdb7e24f2513f5e60a75e233554be728a1fdbd29ce2dd2e6351b096f93f7244bdd38545b1b3a73938d4663b52ff98a4aac4946664a56d75df7bc19cf6ee6bde888d852e8d6eb5ac89efa29c9742a6f02946665f7321)
(pk 8 21 0x329df0afdbcad65d28cf3fe335684cff4d615198cc975f64a73969c1a92814e36dfeddea6129331851d3a2bdc07419fd265d2f4554c7a65f30fc41152ebc4462cf3d49acd53b255322a929dbb5a459d3ff6e617f4373f0dc4ad606b73a75aa1e97a236dde6729fa2994f55694a9a0cdc4a7fd38b4a4c3f651934e842073fdcea3650527f4c9783398a5862999bb8663ad18f482975d27ec6198fe51c6f86ce6d0a745ae701c3321376f))))
(pk 9 30 0x30b256a034b36a8cc5a3725cc28a1a33b45a71760c95458a338dbd066f985f26cdaa1369e561da9d851bb4ada435166563233cb5cd57fa8bc863834a51d21fd830ca9c0e47a0d4d4598c0728f48df47be651bd84999701b9ef268e5129ca9a3b4a532a56598df6a3db4ea92e35d152b560c951e80621f7ca383790deda7133ab0322583891cd4747082bfede99628ce650530b8c3b1cf4aaf2443cbf91eddcf3e6659528f543d2ae99e5a60c056977ce677e8a9de40e22e90301af651cd790eaf0ed0c3bdd651ba504d1beec4dfbecc481149df4a8ee35587467f56a41e1034ec36de0ee9db73fb851969cefb792ee8d34eefb19dbb12bddf9a441bd8ce1ccee552b0bc80c53ca9bf292e5a86a3c9adfa578fd5e90e365356fb313efcc958901cfa9fcd8cabf4aaaa6bcc4959b4fdfe5f8f4cbb361793ecd42fe888cc52aa3611ab669b7fa7eefb569c956cdaa6ba9e8afb0c69f74d2a21e99815ab0d8631e736497eeef21d791a2c286af36aff451994c19d4bf7d3ee2609366fad26cef958ccfe0b)))))
(br 180
(br 160
(br 169
(br 146
(pk 9 30 0x5b4a2e33bd4d1e51338f1b07814ee6983186769716bbc6d186073ee1c5606d38773613c6d2bdf6d70ec9ca71af1d13adf1ea522eea8a7063d20ceed383c0f4b751635d0cda5d4c88359ed243c287eb343d3694887058ed57bcdcbe94434194bad458fdf1cd8b1cc359a69a30d9065ec10fca5da272987c7a5f09f6612bbfde73c954d152f8e6879c5169913e4876d9ea84bd188d14ec1f1e9a383e6e13f3bdec927cd76a83f05b32251f91d034eca5df6dff07c7739c189c9f7db66742addda0612c180fc907b60dcd7ff2e9cf534a2ebba5cffef876fed9fe4abe2513e903d871b5b7b396366cfbae0caf1fbaa522734805a6b734c184feb06f54ec1f960aaf8ad9e837fb6683145a8ed6bd21b6aa2a094bb4dc4bb672f1c97e445a63d03d96436976a2bb886531ea5cb71386ecf835e43d5ab9cece78e8ad8e4b5f566b6a595)
(br 122
(pk 5 16 0x614eded120a1bd101807b362ce21544f4758ea7518dafb)
(pk 9 32 0xbc718d36d7336fbbb2da4eb560f0d81b415ec2a77950bc0ca222db6c9dc4bb9c181409449fe5bd6673a1d4e92562e951da9db32f8df2b678dd421ccbc45068f9ecbe6d6aa2544af24bbdefa36480aff43b66ed4501a55ef24b24a68b0e64af3a2ad5df7be8d92450324a9c0e69c728bfc7d4e890a83365367b09b9273c18f60a0f8da5def016d58e17f91b3cebc1e814860628cde54953669667b538f407792d836b239b4caae9157c08b028f856ce22e90f40c993b8b54497bae0c27f672a9700c0a9544a0ceeb57fa5d3636c776a88a3b31ea771cd7d2e1bcd89c8252152be4b3a6d756d1190d4f0e4382d979ddef6486e06f27b4ba9cf500d75b33fc3da29b06c8d599478ed79636f460528ca2928303f460a0f5e624bc3bc728e542f5160503c10c30e38a2f3b34c1ab617c39063d1a4be9912bf46c90f627a36aa2b27fca338d6a5aa4a5d9344ba27f6651c71f88739ececfec1cec978dc0596d990778c834403d187be73693e27da45ef78fc7f724673890567bef0a10dc60512a0a838b45538bac2fd8e7ae81235d7c7b17b16a745f24bc7015e4ac175cc9f6973d06a28a98b88cbcec82b3c10a2aa3a27a5)))
(br 111
(pk 0 0 0x0)
(br 132
(pk 5 19 0x3c81e5b49cc4d638574eed5b4d99fd8506b99568a78a6e05292bdf69b)
(br 202
(pk 6 15 0x5830f4ab2f0168c96ad6d3ba296e1ecab662cf4a9a60d4633ce84af60496bb673b880b646b967f9)
(br 176
(pk 8 29 0x1cd7d459dd6a9fbfc6e5d0187acb1fa01e9a282d459dc769ff96d89ad234bfd3f0f4eee2e5d1f6d8692e3ae927c1677b6eac4baf8bf57aaed3fd464f9de975a51b6decab8928c6e7e87a5d6ddb45fe5ab5124e11b54d70aa9d6cd492d653f13bb41ab68da0b69449ec27529421cba5f3f55a564a3e9fafe51d59de896ab6c4eaf36d57360ffd873b69de89795596782ca41a37a7)
(pk 9 34 0x4e36b547395116d982cff024974c8a36a8093fa8bff459476a4b9fd924a56d3bd87aaf946db80e373b90ef23ec9592529964ff1c16c6ba54fe5bac3f367e5a58e3fa5d122788d6d291341b9ace751637c94550d9ffa9e5aca25052e4d61f90cd725119b73d4bd3b0f7a0ffd1eb520ec9dd4f46d50aa4a0a3fe8c0682f25bf68d2075389e4ad54ecdb6c5eb8b85d0d254da755e97cba4e14c9c4d5ed03cd3c5cd3598979530eb49543c18b52689deef793e56947fe37dc124fab3e77b1b3ff4c92aee34a0ffcfcd99b30ddb02ab67a4c32e97c1a9d68e7f887ff277bdb6824c9742c9d6cc1b92693f9fe77def5ab6d2e5d06d31f9df399d4be1b5ea774181958eb4b9740703596f97ceb1bc39590f954d766b0fe372cf0d118edce9b4a7783f2ca4ad2f89a7b34bf59a5b5dcd9f692a3f2db14ef256596d4a6cc4d668ecdca4bd28db32f49d37aa5b4ad41ea8df01c46050ad28ec6e9b29139de47cbf24185695363b7171ab07b30f53f569de0b13abc08da389b0e0b3bc1fa33a81ae256ea87a371d8d796534e431de26ac5383dab1ffb))))))
(br 166
(pk 8 22 0x3eeb5be6ce8fed985522c7936fde795a670da7e38d24311f98688e7b660302f5b0a7f94b282d25af0a3999cb23623439ec62419f9794492a67b66bdc0ab57bc95671647557ce3370cfcbd7ad2234398cfd274550fb7ed99fcc36b4469a314f39b055311b3a3045ba7f4ca28239a54907cfa49039718e63615593646151245b318fe0d0ad3828a5fd12998d7ec2b0b664c53f4b1e9044fe5f098c0ade5689356c72f46696c2ca6f79a7ebe5926dbd8e1becc14544a5cc7d201f68df45360317f5937bae64dedb89c628f4153296aa2e51fdc2367a47f73f98e7b2be657997d847e6de7fdf)
(br 146
(pk 9 29 0x379ff2a1bcf3b307f9cd9adf73dd72a76ae8ee066ce2a8946d46fc93d8de3b515363a3d93fe79c2b71ff2a3f20b6d85ef5ade4a3633ff0a37bd87e990b7820364b092ed08da83bdb0ae2effbf1326e4a8e7a1a9b79756a21cf4c5e0f25d6d7725ca2863e3be117bef39fa44c9b947c97ec603414a0150c4303415aa3d47be5fa89c56d119ae873fcdc83b1b9c1fa31df4d1740e7fed947be31afdaa90a038dcef9528ecd4efa1a3b9e55d60246e719df05cf2bd2cc7d972906ada27199ce886d3c6c2959a62ffe4b9d78bda2e23fe999cd980919d0c1f7710d29fe13a2ab64c87e5cff4a1b16d6b39bde75eacd6a8f3bb78e60fca8dd9a4319c14bf51c275b256a3c6cf90c675661f6102bde9b5d28b43e41503ca2550c7a1347a8546ed24b99ad5e5840611e4a59a0928ba7b1366c3d355dc15399df6c651752a5c9a399c5fe508cf0d0370a39e887a4b6a9664aa8bf46b9cc66d99deee254151a59bff427fdfc2eb99ed071b09baa7fad40e5aa54ef4b37584d6df6aafea203e93b1ccdbd21547bc8ef68e4aff4b846764788c9a135e9208af589476977e99baa256a855dca311b546ef11eadb33619070ec7aa50da66d56cca226da8eebaaf83)
(br 151
(pk 8 27 0x32d198d6d6a97a433b530287eff19c1460ba5a10aa246738f2b9a28cb466f9b3c2912d98df65f2517fb42acc458ce65057973ada5e9f40589d9907dec0fdb5677bd4eac5d40f5ad9a154573cfa4bbde1328f1913df5b592839fd6cc86c29dfff07f09ecdc8925f1cda7f94708e3e594fae7ad6153dbdede2dc0c23a3ed2b75f97efa5f8a8de9928cddfe415fd11a1bff264bcb542a75f1237ecc6fc2bde1b4a34677bfc6e6f615a57a3ee1b22fc7d64efa18f482b2779d73fa9b39e25fe7b0f5b32977bd846f9bd28a6d71a40d6befa9c02b7f917b0473e739cdd9a658900ae61b6697a83fe1518d29a7ea253397af59fea741cd78a75df9f43d95)
(pk 8 24 0x7ea55ef28dd068f35cda1f8146f857fc07254cbfe1fa8fbf830fd7b7f9bee74a0329cef848aca4b916544e83ff0df351e5dd23bbfe080edcf2a08cf32baf16d9afae9ef907b6f38ef2476fc4a86e7209b9c4fea8b06d21cbd186ca3039cf831068ffc43c299436a5615cfd679db0cabadb739288671519dd386d0784651fefd1094a3e721b6cf74e12b9c1b0b6427251e86d00f8fb32d4a77f8df3300bfe203a1bc2956480d8e267c8a33b5329b6d45864abbadc36e5970550faa53f7606d02cbe1565aa0491e9539ad43d591ce0fde1ae87976487d6a2d887a3030f544a7b24b81251e56ab1fbe41906b36a0708a5d977919c194dbde1eacb0d4c9c9725e8a9a0df42dcd777a56f1cc6be9515973c6f8cd8e5141dfbde63cb9cfb389)))))
(br 81
(pk 0 0 0x0)
(br 177
(br 161
(br 140
(pk 9 36 0xbe86ca953980db6f35939133470f37ea19ae5d2fa0e94430527416f763a0e5fcfcd779b6cf7a11bdc4ca53b9f28d6fa8470e9f82d0c9f32e39e6caf7050c6d70aa7e3e595e967743181613925921dfb6b27e7b39f32795fad6353a9c61559518a212e5656d45d08f3a29907d0e056ea0ff617fe745e54590d94fd2f95b175cd961d8e374bf7f3f4da56d9bc7b59539b82a3192cfcb7cfd5397ad09bc6e8b2a1bac9aec28f6c6730a9bdb6a306394fdc4bf1ed0c6e4c1ba18c6cab851cc1c63dd3471bdc41643e84d0af5936b2c4fc1506ad0aa89bd047f018f64d1d28e2513b2155b695058dce26bbbcc2915c506c20341259335db6ad016ca1d1fa6e2538a7e350aac21fab4bb075387196839de4aa2c4d0406de5e145140aa7f2352f5bae65b69537857064b2c6e8e9c58e82274f0a426d3a50359a38bc3ebf37bece2632e9de5f3d808ea3d948d8a628ef732572a84dbd0439e5a25137fd8a3945b395a8ceb597e6a299539b165fb0fd8f78f9a3900a517c54e7ab56b255a8551504d71d97e7e14becfe7977ad52a3f20945bd8483caa9f8b7ed76c52830333)
(br 120
(br 170
(pk 9 25 0x413d60587ebc869a11b35c8aa6063c0eecb43a4501ce98dc85a9fa74dc491fe0872bd8309a644348539997367590e849fd028a5fad0b99134eab4c6e5bb0722bfca3e84f62e669b419ec5d3f2c3f7323721cb4954452fa6c4d064cbb76331bcb5b50cc6018567455c394b7509732534f92a9327f60e4fc0e7625a9dcb994d866bac5a0e26866fd8ca3a1b8fd2b2900da114773a60d2f578e68a66f945d0acfc0d31dd54decc5c520cfd0a9ef14ba16bdb94a15b3f3f41b520a93eb530dd595ead01b8b95a863fa5394664f836166b8a42bbd06c98372c434fca6753d720aa8bef0942ae4e6ffcd0159f80d6c6ad5fc06218f5c1e1eb148ae64745a0343a0e99548678100e065b9e372f7868848aab59a41d6550d9d4e6b5a1d14cd60b75b750c7e3c90cbd6eab69a752d0f374d37a5694dd42a357bc06a70fa094c9bae9a79b59ef4cbdd0637db1cd06a6b421b66bfcbe52259f8d78bb7)
(pk 9 22 0xe6830d68559adabf81bb71cd960cd0a9a1b779e65909372d5bc96eaa48307e360716b038a836399ae8e86c550406dbe381a3983854fd2b2b4f715bf4ba8a43bdaaaa7d99b74f9b7ff0d74250e3de6b2904558c66f3e59a6c7a9c4765352bfc3983a0aeab67e378f6cdb0a79f4d4d9093b2320d4e94736fb1e590e88d14ef26b08cec570e3f47662c9a94522b4e88c365361d2543cfc9665be395d43a2b4759aa689a2a534a4dd8c424edef0b6e473269d756c9673a8c9323d43b297ea074d9d54fe93e0b717f8175b4c3b27ebead05a0eca2b34709ba615453c6eb09eda0d94fe41eda4365506c2a26a9a12cd7f9167e0d63bc9b3726b43a5f0a9e5373f2fec6b684d8ecaacd0a9fd0298d3f75c1c9616a38732615cb4fd95c9b61cd321854679076d9a833f98240a604dbde8a53683b749f51c21b78599536c67937982404b7add0287fdb7f45533))
(br 170
(br 117
(pk 7 31 0x4b53b1c0a71ae9d5b6f75ad67798cc4af655e143a1b0ce1ca7ff01b7a8adb95a39962f3ad34968abe4eb7549e23906d497c734d7f9d76f7ca287ead61a612ad699c59e7a48ba5304a6caa0353584943f66a75ccab4ba4be7fbc4314a09697cf68753a9b24e5)
(pk 9 29 0x14c29b9a2e84207f99ece3b273cf6a74556c588a9ac6a050fc1a4ceb3ccdc07ca21a0c14c1bd899cf7ed6651e852f974e614c1b6f94629cf20eb363bccbe3e3f4e69a6c063986e837d5baa49bf31580e298716cfdff3fc3b83f790641beb44326686e83738d629b201a9fe794e2696afe5f16d16af4ec731fd0d520bc34983171dee85b36d980cf35fd4e5d3f5fe37cd1ce0c7eb163db92eb9e06472fd8c97cc1e761da42cd872fd6be985a2df66bfa871bb99654d89a0db3c90a394d128bf44c1a3f66db366b995accff253451a6f3c5f8320ccd6b29bfe351faf63b13db3ebcf39b66cd46b5359cb75acc08ac2196ce62b6ea99ae5f30314ba758acd72ed91c8e5fb193b7683ac82857b6029b94de64a3b7f2f780cdb8301be40adb2df35c98d98edb2cf028d4ba26c901a1c75d16cde6533746b59d156b419934e535d018afc97c29be7cce7b62e2b304a0cba33c73c58bec9147ef3d4eeb6d80e2bff1969c6e73dccfeb993f49a62c83dbf78acb32c105b2cca7ea541c317fe96268779e5be8d61f945cd672f8e7a54ea5ab69def795ad486e25fbb21cfec1b520a5112e856b61134d8ed0e4326b02bde03bcae84d2b49))
(pk 9 33 0x10eb2a7b7ac2ab24b1d8b657598b4a31652de9b325d436496159463ab82a727fb3669fa379b60a99afb292b259b5a1954cd7cde27e3b3f5cf295fdb66fbc5f731099fc50ccd9b6c7652bffe5922b1f994f3fd2ca46ab52524b2af9ff179c3c76dd73f7127e9bfb27e15537998c4b64049fbfdf64d07ebfa87a6335a978685252d3acd6f5573f5fc63fb5682de64ac2b6c5ee4f6259998e6ad2b12d48a7a935c6bbfa5eab30a337321d30bc54f2337e9b6ab41ce496fd199ed8c337103766028554c6c19a9568ec071fae656afe4bb21fd48a4ed6ba6591b3cedcd96a3dbeccd04cd2bd2e51e47ed9e98a767731faf72bf9e7b9a9c5b30dedc330cdff7f654511bed7cff2ca919bed260cb2a6751fc866f53c5b534be7135c83336386f5f03ada412fa903bff77b9c7f379c808ac7bfb6d9301ba6849bad4c1290a2d2f57f036660db1f3ce67b2dce2d98a53e03a2d1))))
(br 190
(pk 0 0 0x0)
(br 132
(pk 5 17 0x8b46e7449a19b82268719c6edef5127c4e2f0fc669d)
(br 173
(pk 6 17 0x59efa9f060177c9e3780d2aab637e394f260989dbd15df39ac909ba6e9ffc8a564bb04c7f31be1ce46ed3ffc83b695)
(br 164
(br 121
(pk 8 31 0x9f3cb7a9e4e424cc9b35853d39a9c9acc36d3c9bce603c18dec662fea53f1ca720cccdcf70cd44673022d92ae54f58ea71f94fe7328f8b79f84e2947cc4e89c15c94e3b6ea88df426ad90e72d1bb519c7e6b21b87f06bf1fc3e974589213fab52514e7344b16264fa5227ca9b66a32240e7f54f007ad118fe98ced7f7fa8c4f6eb43aa521b5a97e4e331be0c659d4f564c6ef43)
(pk 9 28 0xc2885647675e7f4be27f4e7f01ca7e751653e5c42331fd458dca54ff718ba2dd2784eb4f7e7566a6c779a0944a7f3e7e517f44bd3b18866e935f4a614a295de832b4261477396e95b3225c2609347198144ea2c6b4f6cc840d67f46ed465e027b0346fcbe89638424b4f4197f64ddef94fe7519c6de8f82ff263a8ce66301d854944a79093f8f1d98e9c9fdf97ef2c2b54173b1dfa39842a4e796a3db33de9c0af7b08435a4abf26253bcc4a34fc2a9d617394bcd7c275de3f90c6237a2efc182f16a75ba736380e055a98cbe423763fae945e65bbde972563ad50506271897ddf8a515fd3b4c9d1fc42832fafdc97f09d3919dd1bb39255fa289d06a3ff941ebc990d1085cd4e39ecc2172a65d6146b07fefa0afbea612e97db32cf29c59f947ccaa93ea7a9c7c21b2bffb15a10d128f3cad0a975458befe415f63945845f4c04842e677ce64ca32fff84c14cdef0b7c2538360bc877fbc98bc53448273e89081ae67f8132e7d9dd9098def39e74be058301cff2093fa202fd9098d284210a0bbcd753d5add271464baad9917d96f))
(pk 8 27 0x356ac5dbf53b0957b335d45bcd12db5354f595104b12337b23eca29c8550a89a7ea24244f0e7d3688ad113d4c076ea53f40632a7c984f9f9b38717ccca30613c8918e853f398cc078f057de6850f4f7e12af851ddeb380cfd614e585b341b6e6e083bdee6d2d3f83fd895832fffdb353d12b2a26e1452877066acba8d4c077e778ff9501ecdce90adb5935d4f4309a57a9a956cd12f301dfe836db9d4f53acf93ed7e7fafe9a29560728d397e6edd56a6c7f4ea5a7eb233ef89b96973ee98cd853ef6dcec96123e097c9fb192e27b354ebf89d6454137ed292b14155ac98ad27bd92ad712ff92e89b3f2de2ff45c45e21))))))
(pk 9 33 0xad94fc1a1cefc15dfcb639669c7f39f073fdcf04e2637b82a7170680ead0aa1d052d125ae8949f9b2fc96d641772b32b373efd06c58f439e7ac80def67e7e59d98fb5f65539c46e9fda8e6f790f36c70c5365d5389bdff69d09b0c269f27f0715e902b3fa6810ae625b91525932f4d3b35aa0cbff793f1eb34bf18a0e5f77aaa1cbe773fa61a0e1ea9d3a96ad53cd7790aa573997dc7329cc4eaad73d4d73a0d497e52976d14a9c6e715694d313393e5f97fa4ae54ae2f75426ace252e1d46a71ad6e7b202e517ce64cb2d2060fdca7e4ff67df31c01f1cae62e881ac2abac817393e9729c1cc9d3e3bdec2d18e2464b9d4db665189a592eca9d7e1ce8c460a5102b46e67eab4efa473894e8419dc06ecf01def9689b21eaf8e7d1b4a75ef1be39d3a6cbfc28fe84ada2315c7e2e97ca41aa72043d5100e0a5b3ca30297d2cfe8b1706b118cec2bbc77cb86297ecc2ada68eacd2ed541d676ccef539f746711bbca59780d9517bec3d252b063f5932ddef8939944ae63ca8af7a1cdf65d2b89a544a2653cf2d68a0ddf4dafe8f519fa9744b57dc0ad19f85c1a385c0b8ac979d125d09a3d179ca5d365977fd8dd2a4e44b66660b))))))),
(br 153
(br 161
(br 175
(br 124
(pk 8 37 0x2d43acf9177af755dfe2f22dac0ae75a97eb5a9dcbde7722f3c3a3c53471bb36ed555adcf3be543c9d2b9659bd496b71df2a856810b594ee9d038abf96380e064b43c4e4082eb5a17d819e5f2d6487eb872a25e6a55549c36b8c1e5bb2df88467294da3a40b426b80cee03bd74a00c458ce5ec233c976710e858daa77ded8fe6ba3add2f58e4a43a78863f16b2c96cb157b3af49686bf1ef62d57391505b24947f655611af93fce5cf2568486bd629156e21c17a11f89686e37dd8877b10f363215cf2901c6d96211ab9d362df2f43dfead71)
(br 166
(pk 7 28 0x12c17af444a990985d1d5ea264ce0c87e588d96eb5ab47f44a4d24c770ddcabc51a957ca588f90427c325569cf496519dc905bc1bc2415f8181f8bb61d1e0ab4ee5bed99040c173a8d43ee1bd737fbc4aaab803efcee73ed8ee9900d6e63afc4e6cbf3516f0795184cc03c243377ab43382875b7213eba742b4754afe00f8723ae7536d70f)
(br 173
(pk 8 25 0x9ec917d7388bc664adebc41573651e5d659c62bac9d10aadafe4edac67589178b8e19c5ccb421f8cf167a45039e6b483641f720aa77d7ff1fd56640ab4d74eb9c96e45edb019c4661f6537908de17197aca5bb2a6cc0b27b076ceecbcf7567649d7136d6a664ad892c6d58fae01c2ecaee10948370e9e79cca944b3a0b87a94ca8174b77132499e93d03d5c8e8fe5ac716fc9685b719d2abf0a5d5cf629643a77443585467aae3aab65b5fd7b0f)
(pk 8 26 0x43af25d4a8997a2882b8eb117f9ff5a86dc1d8a09c1b05e477f710b9eeec36bab389555b58ba8b64ffca0aca9ef0f1bc2c5f656a0bb1c1aca59c9a1ce682957f996896710a3fc1aebcf2d88bd1399cbb3c367707eca358328c9d5c1d56a550f08539f67db81cb2b703403af4166e8540ebd7842ace5b8f53bd5cab9ce9d06a0f3c7987dacab8d8ee2a656ed159cdbc3ac8075d36637d0ef5eb39ae772de1dbf84132d7e432f56701a54efeb20a77d7016f5d0c950d5bf669d23b4f1c337a18de9525368d4e36f4e2ff6853a67366926eb5c6db79c5e3aab98524cc147c592a9e714e82e3b5a70cbc4776c4c4ef5c2e069c5cdee1ba8375ac7366926d9bcbc7ae9217c910ce32c1b50c069555d3a715ad7f3bd2c33c9caa443a7))))
(br 170
(br 124
(pk 8 28 0x38d0c7775edea89c45683bed3a2f4db29eba6487117534b536f79efdb01aae8256b73c5ec3c15fa9379f29b9a05788bd21c5ecefae054d9d8b2bdad0b4cfaf56b029af624db3e6790e53d5d36a3da3cbb555aba89323b4f5b702a6f74dd772294f45bab587cf6b2770d0578fcc3a746ec6d6d9cdf6ded143aa715ab4ee9b19e0d26c2bba0356d21f07b1d0ef943c1b5b4869b11bedfe5b53ba169a1bdeab1726e8f2e58b0fb359be6e96b29d7329a3909320fb5ce29b08b7729b9a034b2c431f845f32d4e6b8bc569b66ab4e7a2856e61516d9fab95745068ce1f35db7ef3cbdad6bd478b350f5ad7abea1573eaedb67c360656e49156e178290f8494efc3)
(br 166
(pk 7 23 0x73e6c566bbab4b6e6e26ab8eaed11d6c3ce6cf847ba007c3e78693784e786e1a536b5295af13a8ded63c50715cb70d4edd3a8a8e7140d771cf3765bd73ba1dc82ef78e4eb9585ec3773d9f19a6cad6ed34eef5cebd66ccd765118fe5e8b46bee8edf12f42bdd53b6e0d3706f0f3620f5b4d950340d53585e1bd72f0190d535050e0b817ab855a24b7bd144d45572dd6ddb)
(pk 9 23 0x2ae4a369c74f62336cdfe3f94edd965e8d74be2e4b9d28f0c96362f25cd904ea0ba6ddcf2777fb8b87ed087d446d4e88c5e27b64d8bd970f3b4f5eda2dec4762d9529c39d0e91aa1e7b4326c67bfa2f6b421dd964b25d5d0f43d9c5366e8b34c74d0db40b1fd519669d19cbceb4569db875c672f62d1d3fa871b4dd06a190f9be19e2e1a1e2f19cddd20621eb6a1e14a27b73d294e60fb6a1f2a28fae21ee81a60f43132f585b69291d2f52a87999eb94fa5fe67cccb0a87d9d3a4b1a1443a16ff0d0a3b4759295614465a0db0a26774aa1f364dbd76141a3301e5393653db50eb4e19e32c01eb6c3c0cb397a7c4d9cd0f4256d60f430a8cc5e9d68492f5dfe3fca4b0935a76865d5cc95adbc3887ad58bae13e190ffaa54839142d2db72df119c53a2df5c96ee19ed23a9efbb0aa55e8e2d1189235fab994555cb7db71b1c4757171b44cdec53adbc3817a121e360365366b17ae5a5699e39e182e6de5446b95790aafe8ab138bfae77eb1c4d74e9090fcf9db2c87abf887996360b3ba7495addd2b)))
(br 165
(pk 9 36 0x162589afa24e5ea12235fc2fe1be6a168396e271d57a0b8da492b516690c070e02e13a0ea99614f53625a05b9d9a26953d9dd8b64d38a4e2e2997da0b21c2e9668eb2496a11fc870595a7c250fd0fc5c2a8acefe620f1753e9a14f752b21881f30aa61a9d4d11add8a4076e72ab0a0b495b3c679af1fcc1d2df2b05d4f51669dc2c0bf321924a25287284372e1d10d625229a727964aa01e61b42e657f1b8fec95b4bd2dc52922f4a5af12fcfc4a10db4d2c60e7b8588d472894f2d0742446f33b98687b9902d439f258a49c462f69eef03f2e755a2920fa4e49d3743ca129fb656a1f2ca7cf9de77537ec27e1c7f3bc5ec1cb7d7f4246e230aa21cfe1766b3ead535c4979413bacd84ea79854f475626f7bdb695733f653c6c3b85f980d794174e869e653ce2f711a6d5a2d96653694498f3cb92130d387844125361e06b7fd9e66729a3bcb648da779d76c96565e73c8e91d21f3cdea4672890917de8237c0643a9aa233e1e076b7ffdcf411be03c721e6dba95872f79a0ae1fc4732a32ac3e9259fe8e9ca914a5adf148692c1ad9ac22bca1dfa40a53f0804b91bd2837e220658bc95db67c1fd1fb289480d9afb7733)
(br 140
(pk 8 36 0x1fd0b53c66ad2f5394985d4fe9af4b159cdee5e350aa0b6d65572cf9056f181a068e8fe723ab49caaecaa10a115a9dd7ea53d971cf2456f871d41a0379538f95a55e1d2896a7cc06b7b5c2f09f52272f53a72a796778fe872535dee1fd13c65486dd3dc838e7b735c7a96f88ca4d796edc5c2f5d69e5643e2c87433489e9c0b77856a773ddabfa59cb21ef1767a59b9e4395998eaab9dda4862773c5b8e2dd84f0e2d2181ca380714ba868975e3292180e0d73d9aa728e77dd1e24e15c3f995725d909c3d4ec75161f377cc1973c867706e7c96f37b9e74e41e1fafe233dde66a7b8cc0e4b1983ff75ff16dd39eeb46c4b387de6951592b74a17126ca4bd35c2b0b1fd3a712841a43639de17)
(br 160
(pk 8 34 0x1a5b72b5ade7b73fc4a1092ea6f8792b573bfda0ef77324afd59fd981487db90e466ba889cc3791d82c2f6dc4ce42f4257f6dfb51d30a4ec94aa9146593c871e29dd249d98144637b5cdbfd5a12542de4c31d9480b293666eb6b7a74d74a938bcd998501df56f83b3e562fea48a7766b9c165674406de5fe1c97658e3f9244f4a86843e5b4283b6ceeab9cce52bf7367da74ad0b5106b9e9b4b4a4a97a3aa489d2ca3a6c4f56b89de43)
(br 120
(pk 8 25 0xab80733148a843872785881c9dbaa7d20c9e35aca5885bbb1dd2b0ac6feccd229c07b6233d8ac7f5ace64b5a5272b1248d597ecf17d53a5271058323315bb82bf27178b666bcbd2189ef756b29ddf70f3ecf1a79ae778df219489ce24c778fbd2ca0b3bc4d4f4d32a93b9f5dd13e6c7f9d7bb2949024aa619a3adad09ae6ccb695d3cdd9b36c9e05791ae2bb13ee0e06bbc1643534e37f1e256ece1c769665e834a46ccdcd9d3902838340713d95ee52cddd219de0b13893629b2d)
(pk 9 34 0x3895b3fb16849fba70cfdccf978a3e5ab9d4cd8a758076cdd4941677a9c5ef5e232f59f2194bdd95bc55df61aee29a5e4e654394ff94db21993c7d4ca27cd8acef1be035fe1c5d159da745e0be58c297a92497a431fd0e29b12d19b0fa4d70eb0e2b711861fec96c2e64ef53cbd21b6e178df4b33d98c2968e52c86abc3f88b387561a5997a77a5fdbc8cf9b7b8f52856d7322d46b02db7733cf1476144c7f6cdc49bf35ad634d39ca58558942f36bc29792fa215ba8cca1226b34b7cd797a7790de6aaad6e786f4d39f44a2bad216e51746ea39dc2b0d9994d9b0b02e7419a7dc4071de964f3cecc9c198adb737fd52d85a5ee9b2f452331cfb72df685eebf9863f8cca58b2c4ed4f3ba5a74e22f2b07656070bbeed785f36ea1d4ac679f0dd8b1d8bdcf69a2f305b2c9e1bd34c2725efd944c29b97a4935ce27dcd89c87c3838751bfda74162f0d93a5617a0e833a3aea5a7762d78a6c8c2faa866a409a192dcf9a76e16b5e39f9fab9c34bf30b466030aa74d73b0565a4f05b3d5b733c2b7706e26d34ee5eb66284acba1593c9c493955cd7793bc1627b86965eaaadb84f334d82673b34b272ec384f7109e875b0f0dcdedbdd)))))))
(br 160
(br 126
(pk 8 29 0x1854105a294548f73faefb6733d897ef64f7f5d360318e5b5f5abdeed8a5b84f6089d1e78a7ea293bdac7bedc79cf579eee6454643f26477db02bde034f9ee598a942bdde54524ed13b96e95972886410f6fdcee953ae73f125dec52a2f13ddcf2de5e1e594b95f9aad2717d59b669e86d452e9b27dda3897ac40af5c3e8d2d70f21e6b8183e8d3880eeb454a7aef64209fde90fed681497db3d7f28a3bd90d7e931c14628ebbb265abc7078fb3f898c58501d1dfa985569392f0736c4c5e82b2d1c1fb11326ba525da50f138a1774780eb709db687ac57d1a4e8dad22309f5bdd64238701d0f30d7a39acab6b396eeb73a6cbeb5a1c3616e2bc52e7bc3cb31e036390f3d933b6d41171991b568b46795e3aeee459b1d84e1e3dcbe9752b)
(br 121
(pk 8 35 0x149783e255d1c908dc1b751d6c9381b27ad1347356c5e761886d2bb31662c6944eedb25d9278ed3a235fd5ab2941943d9aeb02ada956ab66373af518cede8fed08da436db24a3131b79bf3247275c5a8db6950aaca1e2610e901eb30d25a2166b2ebd1dd66bdcf8a9543d5b397d544a6ce29849444d7e7569fb0ee5ebf291082d6757875d695fa44ede8ce1f3996fa3db63d78b64d35b2b79f43c4a9fd15c98b2484db645628d09f76b2ee7589d481fcd40795469245fc5b259cf9ddb62f0b2b)
(br 166
(pk 8 28 0x95571b387979d42f971fc26eb7b4477e55cce4aae857d689d1fcd7ad3bd1a96222f97732aef143ced978914836297fb61498b662257bd7a244bdc734b4dd5d6a87b9d457c22119b26e5a0fdaaa93ea31b507614d7b99169a38ce87bf1de34464da91ef37278bc22891aecc46c3a235b826cd88af56d03fb323654fe17b0c53ebac76e10e5ac7029868f456d9c9b9dc9557a8c37f795b2e7543ca35f5886ead7bc3e879d52e5f6b8bc6957c688beba90bd249becd072b)
(br 120
(pk 0 0 0x0)
(br 152
(pk 6 27 0x17e79275acb2184f046e5251c83850d9065c8d3fa8c27518df1e89d6979b25a6f49d6b2bf18d5c966d6480c57eda1e778887e2b)
(br 176
(pk 7 26 0x20816531b042a6bbad2ef13b9de51e89046f9c7eebf028ecfd9a089d3a212fac9c498b244a513673ac1b8346468fc1fa28181f23a4a21bbcaf9dd2e7b9a8afd26bc270d731ccac1fa89a504be4ce62b569c441f359b427977947dc960abf51d5c8a29b2cd0a8ed2ef11185f83573ba1e2b1d4e7a42b6bc89f72cabd24f73dfcb93c9ee234565a5a113db)
(pk 9 29 0x37c445385271b55709e25b6236848651c7f41c35a35f8420e7660743c957d075b49f17b46711158af57eae4c9c6ed2500e428d2aea46a36e6f0f3664644934ba1f229cdda2166a6c4d2d6465db259721358eee20d955df54ba1ead97447ee4e12e364e46bae921eaf047d910b1c9f3694751a5d07273c61ed3eb96557119572d1359f2bcc4031cc2668eae5f113465a76ef4e2f780d1a3526f2772bce4f7879287d66fc13aca8cba29215fc5db1da4ffb8c41d8d4e34eb0a3152d99b3293881c52be27c6cf8d271a38665eb93b1c6296646589b4724338c1c27db07c886dda15ec69c4af1897d8e722241346188372762725f55db61f7959bf114ee4e3bfae2f9dc6ddba5dcf11459afecfa5a32c39e370990b6c06b2f71cbdd7422953a4ed9b541aad04e457c5f5788c1fbf4dcb0fca5ae2b)))))))
(br 162
(br 166
(pk 6 24 0x9523e1cb73ba8c92e71fe54e50f6121ceb07410dd074b5be2dc6fba43cdf0f90f4b37afbcc4941c4eae4ab4b995b35cf11)
(br 140
(br 126
(pk 7 25 0x1464e4d92eb62c1ba22996139340cc14251413d3bade2bf8dcaf4697d17746f9448b1d47e136e81d9a3b59c26412ed19c3ee701d928bee3aa505b8c49af65425d0d9a4fa47b9197ca5a61e3ddd4f63ae912cb91fd64b41e3a899a984948b4112c52b)
(br 121
(pk 8 28 0xa39796a4c309babc5d9e01eb389a28cbf36a9399bc125937cf1374508ccdd614938352ab38df79986cfac9884f1a7afa128e12394b25f8959462b2589c8d5e1384e6b82c2a7366b25d70e57947cd2a441320f3b93bcc46747593909c7d6718e4f9a61e7198a5132a1398eee7279e1bf2ffad14da0990d0e8d7992a36b29960f6487ecd11e4d87c92e52b2cd1515ea746855dc702e41b5ba284ea715b247f2bd9a0b25c5564277703416caa6bacdf94f4bc692f14d512539de8ee856276a8cdcf439e314d557896562306b54a4d790e1e5ea12a207)
(br 115
(pk 5 19 0xb5b493a8bb5bd09dfb352e2b56c169e9dd1e7b8ae087c6672f3)
(br 111
(pk 8 30 0x1ee11bf14f7e44a4663c7e50545b9ca3902a792cb1d40e478877e4d17c4ae37682caf19cee256f4e327f314e8796a7b54660b116192daa4364a09c80e6df3af53dbd19dce3e12d3f7e1554f7389e0f3cc7e29c23df9c4ef53b452799161f88e9c071bb9edbbad1436615fa3dd63386ece6a59c1697a10f3893cce5ce2396958407368a4460e53834a4e711274686dae44a3c4e1fb7a79c91b43e11b53ba5d04604550d8f1827f33384f6d3cf3ac9c88d5383c7020709ef5136109a5afc366a57ee97e13dd08b82c2b24eac26e90e9c1b1f8ce89a3)
(pk 8 35 0x158414371b2498ce053b71de653e12ae2bfa9e71e5780b2e79bb80d9ef4e864c2ff9ee948ad3d46986356102f922964d6f53cd66611f308fcd59510d64e2fe4edb38acabc3a33e9739cbb58562a3b9a8e71e993c9598aa90f75056ba3265787e3519d86da06b74a389c568d29d1ecd09c572eca548aee942fc9f90fc3e951ab90be0dd5c992f6e953bbb4af53bcc0e15936ea35466b8ec6741dee2d8556a330287e724b575ea270f97af68269725965bb9b25851e952bc6be24b29ed65b88b37754babd467478d5e4a7f9ad592cd0fc3ec27273de8274e55cadeb95eb3a47ae2b4780eed02d90ab4a5dbd41d4627752ae1e7cc443757dd4151bdc6b126e8e4acb31a235eb9c8350efa95f648cddcd0287d59bc5b74b89c232ac7e7)))))
(br 170
(pk 9 25 0xc44e4115e10262b9702a0f46955f0f8dca3647328d7d049f5923fc87c759babf4744235d961b836e62b687486eafa5c7f1db35ef46d233bc92acc48370f25914372746f728e3a2fe849f0af0782b267f374b42bb233d5c2710feb88cec59fd7b259bf8df0aaab9c51d1fcf5cdc5651332bd851891076ddeb25888fee6394aaf83eba1387896cb3467613684d572f87d84676f53d410893e1fff12e4688a31a22e627eb327a4fe394564bec236e0f2ca8e2891e7897732fc48d79db5744a8b1c6ef5cc7c25da317d46722750d6e2e13ae8de541b4e4b128abb987e2f947a8cf2e4e7ef4ebc726d19c79abfbc1fe88da4abf9cf6827f364ee8781587ccb3a5cfe453736fa1caf38d2aacd0eb07a368c3e51d3bc93ef343c731b28d2e44878c24f46ba28d742b26cb057d633c676854e8b65ec73e283bc5aafee79c3a47c748b55116f12ae3bcd758f759caf13bcd0fb244f73fd2c88f9e687b9e1f72398e7e78e55d6435b712b1f2e2579bcbfd04e5bd3392c6c9713d182a8f20749946e4bd0fbfc95643643be52a975f3cce25f538b5ba2759717c34d)
(br 179
(br 165
(pk 8 22 0x7f9e68398a8e5b8246729fdc6f8db45da7bcdc377b4aa1ed2254bf463730c3f17cda4c16a930d0e5ebb49f7b9ede65d691b1486ca3eea7b21ee9de6f729e8e125bfda51a2330c9f475077d4af43b084ec9586bcaca435a328cda0365d7a22bde5a8a5c45986362951a5c6e0d4a97b6d107aceb729e51d071f9e2f7cd6f04cc376bc9dc27e0f650f7fbcc8b3373dcb19c3e8e91)
(pk 9 25 0x4a8f7f14aa08572e7bbb94fc58af038af4b9ed7aa59692f8e136c92b786f36f0f4ba33987c9423f755d64a69a7bd145130d78305575ab6659551ee7904ed8e4b4d23499cf468e8763e515d1cd2fc9466d0ba89972e5192bd92e7b952200ede4bbdc37d6ebd4555c4d45652c92351343e4339475e58774733d8ae9c0fe13bf986ec8206d3b8ba248b2e37a228d19cad492971b1054e41f78bfe51a5ed62081c5b6ed5c7fee90759ac7681d55d48a4411b4bc5717068dd1ebd25d74a708b960b55cde5bbdeb59497aee41d4e4b932b29c56267bc5b21c5bc274637e547709caa2aae43398df01ce8eb3ac9b45d1bcae1e0dd9a3ace7f5c5cb7cef2d1ec90f92acbc8df4749712951b4a35d09c3c88ff8a2636a12ef812ddbb3cdbb1a80ea37ba89069c1262d54bd2846d7bd0901d6778b9e6e2dfe2e8f288dec9bcf7878bd95a68e6ab8156b61518da7243d2e9a77f35f))
(pk 7 23 0xaf2ae1170f78ace6f41c6e23519ccb15e4de6592d7ffae30c5ec3e1c96ff9706f83cb0392dcc1b9b4072bd652dec2f899aea39644205ce7b97e43c44d2f0f6f249af39a2bc97c447e1ccb130fd6769799a42cf7ba3d9057ca3974e379ae03fd2771316bd743dbd1d1b8770b5f20f5e86749952b)))))
(br 165
(br 170
(br 151
(pk 7 31 0xd24462112f08d4467a3e5afead07e9c4f8695e0b03f17ccec976153b344d0f48543aad4a95ed7a0e7119adafb5184a231466874b43ab6a0ead51bec3657a547faa8d58a01e839c82d2bfe9b236dbc45eada24ea56e3c2a79f3d9a033da1ed27125f9953835855b3a229295ee645acd62f5556d43c8d9)
(br 166
(pk 6 17 0xdbb6cde7507116de547f539a6283437339cf7b555844b449df7274445ea706cb92ddc9b5d)
(br 173
(pk 5 8 0x164e91cecbc3bdace2d59369ea1dded5e031eccc3f)
(br 121
(pk 8 22 0x1c339e4b6110bb95f9445bc426b86f2e7f981ac74b3df142aa1437509e30e2da2dcb9a5909a3da1179167466ea5791037ea65a20969c5ecdca232e5180f6597179299674b773d9f1de28341605e108a0f1ca5f986f8b6b4aa8ed5e43d85dde68e4dcf3b2466508baa76ce22908d8272c8da24a33a0e43aeb499ae26392c8bca0e33ab6d2757759d64318a51e1058dcca0b2f1288668e964f92a42199228f44e532919944377a225f12aa45806cbe54d641eb3ce92e1f519751ee79d73abc50f1ba2b4916c8d984862134a365c8da32eac88b20f78d38ee21f327)
(br 111
(pk 9 31 0x16086f3aabb592edd82cd12bfb5545c68ca4c377e494d9989516db3471a3a0eea4410791915e91a173a08d123536ec62c741cec17a10864e3b372289eda424fe13f555b46a82c705edccac7253692fc31ea10d423f8f55b46ed508edd84e5c466236282db672e2ec770c3683ada97425b7593868d4f8da3f868878d274840d371b4bae1d189f612eaaa848da839c53a3706b8b93a10a768f29c3f30f84e263153afeff225e29f6e77115793a32a7aad9087c6ade9ca1e826deca5982644b7da50f0d9d48bc38230f4e336a9aa6e77638066ab3ad09a3a0b1c23cad9959c6f9b76479ea43a7cc124ed38ccc7b69d8760fd16db6dc4e22d6773c6ecb61ac438d8657f539078bc884266b69c4e46a8247713a9c3e678b30e9d1358fda3109c2cb2af0c70c93bac55628cf27cc12bf9169c7a9db550f2bcefe631ddd7459c472d1cb)
(pk 8 31 0xb2eb61109dc3eb687f4e3b1388c9f0192bace30fadab23bcb70fcc3a9d9139698a11f89162489ad0f3b24ac76f4ffd20d39425b701a08eb1314470e3abfcd5cfa840191f22eae1ed9a654c30f7d453ffb0974068f69119dce3788476d0f44cb94e276dd5e4b29d1bee13d1a3d3a451b225b6b2a121d128a268dc86ecf2866c9dca138465cbc8759231e2479f13e8f4dabc96712188d65d69d06cbeb495768693))))))
(br 176
(br 90
(pk 8 26 0xcef32d27c0d6ef029c54580cebff3943ccabeb213930f8ef6f0df860df9d53a9a024be4c9108caf069dd6e1be138f8dd3613a9a97732460d3793e16117cc076d0f96db2acdc33937ed93a3738a12db89c1a878ce210f97ce5646f2668edb73257b5e16d68d795827220584f095fd365b569864f8d7f69ec8baa10b885b0af288aaab2ee36e774682de637a271acc713fd04930b69a0359992cce2110b230886f94be632ca0794f2d37e117d3a8a89593d9476149)
(pk 9 24 0x70ccae3390df4203188ba73f591176080268909d712ad1e6057f8ef86be70c8971adaef28ada5f2e88b70e9e6505b486dfea2de43cbe896905a48923fe88157cb7ff54e60a1e1b4f8ad677980dcf3890747ccaa2ba38e0e019161bf693627162ea2c567179909454d1c70445886c996347759414b8be56de13a5cc659cf1e794ed05d115855412de346d068ac0657b2db4d1d4f46abc6e2ea07b794ffb04395471bc4690afbad2b45627711bc7cfb7049dc27ed18bcd47861685653c16824671a328f0ca3c5ce4e35690f39a2d64ce510ce21ca0b228a172bfc7e51a2c7b35591d7b8635f3386e21f21ff6ea413b8dab29384fb26cb2466a88ff88b01a9c427de90dfaa815ba122d0c497226f0447f942fe57732edd675913fee51d3a34e24e7f97cac11a708e9089089bd5ed133670850f030991548b3288a0929cc5fe049336e199592fdcadfb0f8de2b35e777baca9ea216568d5de4bf30163e9682ff15f7a9169e231307d3271ada1f96eb24422b226a389db))
(br 151
(pk 0 0 0x0)
(br 173
(pk 8 25 0x1d72c429b518cc67475075687d84af1b45795a57cb2915e96c36845a4b9d0fdbc205da533aad41d463695e6e29bfa1cdcea1f88dee37d143682878f6f1c2771687c055a7a8c46af453db790fe6378576c76a93dcb82bc1ac5a8a5bb11a59b7cbfb12a219d7d496de4e4b0eba5e6951ee1e29619de34b39b4caa96af0f92ec92d83a16468f6cab677108c4521590f85b2e57995ddec438ecda7a8cdd6447d89a29dfc5e6ff5909915f)
(pk 9 28 0x448a593289bbb9ecd8d4aa8d0edb693bc6d44a5df74e468eaf72e9b770f2c215092c2d5a36c84cc43d3bb7578dbd3fd4336f12d9e3ba8c840d6f137179d28e1d97dfe822309f5ea91493e167994a4293f0e0860d1cb09da353d15cf25690b7bc5a2128e773d89d6f38bd1cab226f341c205bee5f26430b7cada37c517cdca792b46670ef4574b5211dc148227845f28a909a422f68d6d4b3960314c4840fbd93c517484351d2d464f8dcba211becd44bd8a3ca7b0853ab2ed4527c8637dddfee7f9d390e174994558b947c9084d2487db19dff3ac721c2c7b372cc502cf61ac0745ce97a8b31bfb69b48510b28f84d7fb486cbcab6f37f861ae1ef169669dc8af63b83ef68b2e374106d744aff24bcd05e67a59118587a88d9563c36eda6ccaf36559d3c9ed9a77690292504068b0712555a39628cb25cdf14af986cd2bcc4893809a5484a2943e8eb259514ba9b270aa132da428b325af82f2a95ed091668dca38fea76137b54a78d71)))))
(br 166
(br 120
(pk 9 33 0x3b92cd5e41f751d43974d77b8af22cd43c57e94e8dc5388926a1eb42549dd4265c49cd124dc97de84fdc5aca1bb2abcbe13cf87afad974ed366cdd3117ce6375cd125b88cd3d6062480dc846214033c675a53b76c4f988b53b570eba8cdd1a41d13a4d8b3d23341d1ad059f2dfeb386469b6d81beb72395fc7f46907536b595e6781beb2fe6bf515fee6d99c26190dca35fa6d07dd26d6fb3edb2deae878eb376dad46783273417b96fa1e231f11e9d9b119aea7970265adb768ce739d4bbb84d4815eb2aea7cb95e63b967c9b522d6146bc98062692e76decca78d7bfa3fb46718fe2bd864bed8d74aa569b8cc2d698786bb862adb4776dc1c06b4ade5aaaedb3929ea335ed9a9d1e4dce490cf294af9599a15bc7ad9f4b9374e314686ea4af7b93aee8798fb3278e61309cdb0ac75549b39371afbfca2fb5c5f3f87fd99364507088a7faaff36aaa74d79b33bc453b2e4dafc34d9dea6e96936c30d5499f01e50cce74d5e877adf6c7197ce6ca29daebf17faca50f2619fc5ee4b9cc543f125f8346661a9a779ae1babd4f6d94a3446dbb7)
(br 115
(pk 8 22 0x13ad9cd81d9a235d73a24cd4ed34c2ca667176f41c5d2fdd6b44de54693d4473eb41b2e4bb0a744f2f4d7a0eb59bd5b0e11f894d78af9c308afd5c5fa3d6b3bd1a966f2eab5074249af1119b96b439846e9666a423ad86e20aae033707d6ee7cd8cc1ffaa8ce44d8f889fc4c53f2e156ce7a926e3465335156d7d07db9362f51d5f366caf378e145f2667f08fe2f8677529fb7371beda2fa5b6eb768d21d49e23babc5a8d67c56b7cb6dd86439db2e5f8384ce5ec7b692dda080dda87134675b50761bf2b)
(pk 9 28 0x4570c2a4a69eb1a9d51e131cc952eae33b664cb1712391f098dd5aa223566e19d787da72947dcabe68be387a624e57a8abafe51a87cea064d83d66c474d424eaf7569129c5f0d5376e65250f97fccaf09bdb0957512f86b914edf844be24ee17ecce1d12617da84634a26a14ea343a870859b1be2d0ac4d6912a33385f8fd7d572dd6b5abde8a77ca17efcc4a23e5fb928e908ae8d98474e538df5551e1b691feb6fd9a1fa35ceb54ea12caf644a8a6c465e974f6874ea9d491b865c972297c0d6bb64b95e4f12c7f72ab97cbf26036141c965f4a528d2b0adbc450565a17b16eea6b2cd92b78d776b29deae1fda63a17eafef1d4de17dd6de050abb929c818754b0f95ada3f9251aca4bee70c6df696f8388ce1b6c899495c3088fedcabb29bf3455d7dc346ab4943f126d93cab8ac55e8cbce44f0f8d494de26e62b4d7ada83b79d7084d2d858e4a8d37894d5944fa21cc98946e3394d2feeb289b965a1b91ab9122fb9a3ceb5a1cd25c8e79a70ddc2bd262d4d56888cec751267665135366ebc4a3e39abcf7edb0dfc1)))
(br 170
(br 151
(pk 9 30 0x1385f1b14e7159cfe82273906d7e5426c2fbb268de4959d2592e9b25938465a87ceb9927512d5118b6b44343a0b4eb8251d732d0b24bd4d9c55abe27ccc43c282d274df0c9b17a8c5a73e29ec3443b2a2d036598e50e69f4a4b312c4e5aedcac90ef748786b0a6967eb443699510e3a4b1b25b99971c76ee76aa4b3f92d7c623e43d444eaf289e6aeff397bd3aad03e46050a8be399f55f1bb38d5caaa7c9b3d4725e2f9d8735f8748a3fe48aff4a7b43e5f984c798ebc1f94ec4eaef72bd2e4bc786eda7b8ca868f518be89ed0f7fa74ce29c7915253da8f99e6ddb69efef29cd462c59ab05a5165d912f5b844387aa3f765ecc1df92316c5a4dedd6b0ec9c2fcb570d995b353ff84fba06b0aad5d5a7564b98ff3a8f3fd28e7a426ebc06b9536e2ad52bc694b334ce9c567459a1dfe81d4ba3c432f5fc0bcc96fe2f9b2af0445ffd53765555eb2746ec5e8f0aa25eef22315e155381ad1e95b3798f84ef6178e62df232755caaecc1fd55fc275786dd7440307e5d1e95656abdd6b11bc9b35ac370483573d8544e1e366465be3d41f2d7595e27057fc952a8e9899a75a6f6ea73cd5c5bafeb5aaea227f76935628051fc58c6c91)
(br 121
(br 173
(pk 8 23 0x223e15699d479dc4d1a955192d5a02e7437724ec56979a0f2f5261feb7d4259725ffdcc41f849619d07c3c26b6d8b39b2791079c92f2a2da2a1c747d25a33212752c467625273a8f4b1393aee3308d38eee63b99c9d398cc4c76e49d0f9c92ad6b6e909f856495694519908761db892e755a56d38a7ddcaa2765c9c66c1d72e65c997f86cf314e33c9a89885a4a34961593ca2a1c3b4ad26e331cf0cdf3c52b0f22c3fdccdf616569136846e33a1eb2215783e3ae7488dc4caf0cf0f4b7d56584e66d1252cf5e8fdd06475578da878cece1cd66e19fef2b21b70d0f11cb259254225f6cd770c6644421265e5497cd64256f833ad3f8447f70e1c231a70cad538164e4ec392daf970d6540b538cdc3cf92f0f12f0ff55e85a6e4a984cd5fb3)
(pk 9 27 0x224cca4231e5dc9bb448a3693c11cba322eeeafe3306a54215ba2bb876718e8ef9a13f66b26389e8d8c9cca1446cd449128dfa87a88c5dd1dca3236bcdd7762aabd6296b3592e460cbea7634cbba92e10e549e45210ee0e65234484fcd0461f973ba7c23fa9feea09f179eb21a128954ead98b6365c7f39e45c3767d1a711a65226e9dab52ac885b36696e0cbd8bc38ad53977744aa460c8bcdd9683ac8ceaf19749d5c325064dc874cba612084c51ae192a9fcc2221592e8cd0e0b6ccbd4b00ce5772356e5e8963271b6e9c230b5de742df288d2a739ab5b9e374eb4e23449c836294e6ef3427c9961e19b9f6712e46d98d8e426421f5992d636f2e1b9e9ea324e9128e3c2309d6bb766bd070faea345d87994ced9cb845288d974b1b88cea33b6d1e8793ccaaf3bb3aa3c950f13f0ac842651974db5db2ef24aa41ed9a0e232e823972269579dd832b71a48f8ac9a5852a5d6dac93c2297751761eee3cd9392f5c325f31cd8423b32e92e3e25262572775979c51d89b2d928d21b545ea3136d9c8e79475d225c8eccf38564ca0d5939614699c97615188fc4caa721088d9961e57bcd671bd127))
(br 111
(br 186
(pk 8 21 0x32afea7f24f69454b8af5d55c27f3c6e93f66653732a5cba37d502d46e5a7212aebf88c6e83461b0069d9df281b572d3282cbbba7319b66be12a5db327d64bae7ee989cf2284f1f47b7aca207933e4e5b6b21dfbbfc5f1ea26ac87cb66ebafb4af08b77f325d0edb94f570b79e8f0da1250b748a1e695f2ea7aabb4b78f1c3eff1d445a531f9edb1a98e83c2ecba8db6ab93c650c85f15b672ab89e9121591992f8479fe48a5f22f3d7ad9c71b2bfceab24a773922f3fccab83e5d4e88c6e44826a725fd98191086c4d4ba3c466cf9ebd4a777f73dd2f0f27)
(pk 9 29 0x269d71f9516db09dd47f2752ada22eeadd8cb3bc5ca7de30ccdb75d0fbd443939d84f5793b126e8a1a2d5b76ec7a929325ec244a84b2e849d653684ef33d478e665691bce93baab691ebd27c4caeb0abf8cda137638e074db4baaed98a9b7eb09e621d8f3c5c9c37310c4cea328c9ab1716ed5e5e44b3823dd448ce8ebb4dd5ef3c4d3b802c857e744d598a45c273c9947a139f7f1af4b9895e1a9dc4c9f5d3292e91850214965c9e13d5e39d197af311dd5ea75516d289eb0afd50d52b6ed22a81d07e1bb4e5799744625f2bacee6a8938afe1a98917dcbc6f65c8bcf1ee65e7b3eb6bb4f2ea4cacb2462e61da14c221519a9789f4a0bc94160ca29745a3381ad65bd6109d18872aef199608c32e824f316e78a8944c5ad9b0b2442f11bb3ed5116dda515644a27827b84e5e25c612a6473ca2357084eae78951314efe74f1a1b91e1db9911fcbaa36cdb665976129fdc46d3b08c742035ba6e367bc3cdb9dc95e4bd4b94686be1172c108cbb9ee2ef74f51f8e6f4672b65e75e3adefe729eee6458f3ca53bf986e05ee9e74ed52bcdbc3))
(br 106
(br 181
(pk 8 29 0x3ba29ebe23690c872773cbd6148d3b67c4690e7447ba1d93f551fcf1b38dc35d271c15cd67975234973abee67d63239abcaa96843f6edaf697324aa4345767b9ecfb1d192fa6c92ad1ba25ba2dd992d03a55d7d196aa5da45e579d484ad110aad6872f95e375d25f08e344a321555c233bb6196da06b4da7442c76eab52cea9f45448dcbea385fab9c87eb58d5aa734544b16050ad9136e6dbbfc5e210d)
(pk 9 27 0x139fe57dad287b82446b68ec5a13f0ebd259dfc7310b89d7aa4b3579eeba0ad7abe1092f946baf9dcebdb344974af316d93a2f61d5545248c4bf64276522a1d2e82cd6d554f1449197b0ead2aae26defee19144eab9c4466e569c4acd99888b37aa56e7c885a3b13a92d5438ee8c9d2709f298b428ad29d4d928547f6a9c484d713796342df73dd1eba4bd98d5951d8dc6eda135ce2af07f845d4e8843f4b61db2fe6cd13f573d140d639a757a5d7895b55118dc9bab89b95db23eda6ae7c9b210a91eaf3ae3489a12346e8f3b9752abfd197aaba25b35f06f3a4bdb462728c9d7a2875c689cd1cca4674d26e8a7a82bf5275dc9d5f17e093a425b4eb8dab8bd5b76c37231d69d950a9c46ecbe494b8f127089336560aa251e210d89caf189dcbec5d9dd23437168850f6109fff2a6caf0efdca35d5917442b273226537489c9c50ea8dcc995af56ce844cba32bcc90d7174b35f2f))
(br 101
(pk 8 25 0x1af21b1ce6bd4876e91ab957276132b0ff87c8d65351d720cbb66278937ad9bada5d40fd3ed83f8cf57e194255c36d2c713c7f70db6d987c34519e34e5bb4db1f7453ffba94278c38acdc25a705f2e4bfe1f2873e55ca729c886d3d6cc562dff49386e4f317bb895361b0f926c9468d3bac89597cdb31986dc315af8b21b82f2f11660e93884f8d70c925f51bdeca4a0b6f2c74f5947695b62747b7af7b867180c37e6e79054e9b89106cb90620b4c7c537ba79af81b10baf0487e189c75c3478f0cbee63ae734912e7d66ae01b487e5c3c91733af5ea18b5e16fcc2bed212de33529c55677ba8c79747ca79650d3ad83d28d9f5a0b90d6cffcb)
(pk 8 27 0x11a9b11b0a0b388c7741a5797d1e727bbfc0746356116cbea8296eeb863528c0d8497a4ea8f0ce961396c3c9d9b042f32d3e43c8905a4be3321fb7578d32e789e5ccf137412fd5caf3a8569c81d6dd6b4b8543f2a55c6e5797d85cf3aa54e672d29478b752e59fbbab9cf8215479d4ebc3eeb698920e7c1bb98dd75c0cabc1036550ecf9d4af47957878422a17b900fac9586db95b62bcbf6408a58350e46afd5d0f2bceacfe56d87d85651e3f81b97d5d87864be61e72a5cf13490c3c210fac8d5db05845b72bad2c0aa7f32f256d96d9563bb8e64bd5d36c24f084abb99dcaf2487d9f0874bcceac279ff2b))))))
(br 152
(pk 5 17 0x1466683b5512ff3b1392e464a44a38dd8565e55745)
(br 140
(pk 8 26 0xf2261cdd77896b9f2bdb3638b5cf9125af9bbdab2ee0bf75dbd63aecb0b289c7b22562c95828f32cf2443f0f80d3d56ce6c28d452de5c01c2193265ceb564e38ee062bd994f955b399aec21b38a35bc8ac7650f9bd2e479382793d8bdb3331663528d780e6a911dd48cd1a3be53af342a2b259544c10292f4ea301d5a8385f4f597d4becf84e8d7325c88da4681967db328b444991ad712b893dc729d0c01fc88a248d2f1b76628c351a6695ab8a4af41c6fb09471b55a5f0aecb74d738adaa329e55e6d0b9)
(pk 8 33 0x1122298e37e28ddaf56658a4bd675ade25be41d06557270ba4f949717a4e7a85d2701e3685be070bdb307568da70cdfb656513572948daf79d876412bd085629276b8f25e27712fe3ba6957f325e557c462489c467f89a3aad970a87e4117a4e970a9d65f0ac5f2614ecabfbc6d316270309e8ccd13a2e52521d25eaeee13b5c777fa28f8bd2aebe28919792a1d66c49572f9b957f3228bf476cdb5192944bd740fa28dd908f1b17affb31b51d1ccec974b2513e576986565ae54af1cc63cbae92ea203ecd9a8a37592bdeca69572d1bea3474d72bd2c6f4e449528979bca32e5f8d016f9412f00f1da0ed0ab51d2ae9ebb85ea4860acbe9e6cf08a3f98da15b5def366e2955f1771c1a4ac6ee8562688c6ed98eea128ec2cd789aeaba2a59af511be9a2f33)))))))))
(br 151
(br 165
(br 161
(br 124
(pk 8 30 0x8d625979164b43a865bf922d158ef7613919c3e4a23ff28e51eece7fcd89bbf4b2dae5861e1da59b88796c24aa6fa21cee9e520de1ff6516145253e9c81a869b10dc4a79e3c54c2abf9495b4ae78de5b423506b86fb53cb4e19fefa3f1c325a27d610ab42f153e9c43effde1c4a4faf7205b637a2152fe9bbef78d56ac2ff05a9e7f0182f4e04b73ea6c5f7fe46646a1f8346e52d0a9ea7642f7fac929c57c147f21b9679250b7885584bd3cd32fdedfeefbde11afe1e7fb2a8dd855134bf8b1b85f5ed3df639135c4515f40d8846515f14d38734f62b2bf01)
(br 166
(pk 8 29 0x73ad4c7a53d0fbc41fca87636857e7d41d2c6a508ce52e473b66d9c8acaa598e6d5b4245b67de21520445b6dd633a0ede378d8dea7e1003f4b35edee39259496bde89ddbde5b87d5ddbdf9aad6d9d7e32a534dbdede73dd7497e951518c6c3333942f7032b536cf86c46876101854f6bd0faa7e3b49328af8e59a525f69536dc51b7c37cb7c8b0a80d36d2cd3352aadbb5d6f5e2d86d9f16855bc6e26e5544cca64d7ba292a5f45db0b4990770efe090437e1979a46e96ad67debc5b284a4523756d32f44cbfdf1a4eb8403debcc2a176a32e716d2ae787ad6dcc97c3d6b4732cd201e77a5bbb652fb9ead77cbd03142cb4450fb9ee2a3ae4c7d00f2f9425ea8855daf72b4cf8259d5ba70f)
(br 187
(pk 8 29 0xa239f73bd0cdeb2cfc740ac219acaffd651db3dec4fab2e49e433bce0787edb3d9cc5018b1f2a7249caac5a4bfe3aacfbc8aa37e967653cef2186cc6353c8e5f5ed92714b37e68bf90263cded007c641d83b22e09edef44d8b9bdfef7b6d670fd85924d60366d6d2a1356476e6b256ab296e5b68ae7bdea22a007ffbe26069d92b7ea07bde838fe1b1197f45fd08f166f1fd778fed3c516a39bab44a859dea7a0e9d8e97e77bbe021665d583c41bf26b0ab2a8ca888cb7c362db136d02e71bcef1fda7cd8169563335c4f73977c1a9d4db355ae74319a4acda75fd3bd620321a59c4c6fa63932fd06cd3)
(pk 9 34 0xad259daaca130cfe86dce40bad4f1b97f013bc460fac2f773b6c2c5f6d29e7f02c672d40f5fc0226f780b4eb4902e7b2a08da5e9516d977e460ce5b8643168064287f4b7558dabf8057e976d876997e0de59b05bf5a2d134aa6e982da77ea7732e25f8bdada9c811ba9e77c384b0bb68ea6eb2a7d88678ded2ff13789cac9f69867075fd4e5fce9243e9cdfca866ef0347f3e85a1ced0cc5b4e5b9ca719e7243cb0592cec23532046d0097bcee641b6233658fb4cbc2df362eea2f0fbc4464353c6d73afe0b4e8b4dca7a8e90a06b47446ac5c2a9021556ce2a7424bd3b61dcc87fad10c7e660d0cddea1ad9541f979a45e161fd2df477968a7019d06ca73601e4dbe801e86b6b86961608f427622d1a717df816e1a5486ab63f3e54f87779436e851be1a28d366b3ef10da074bd2305986535be53f273e2a6d4e157af12a47b62d9d428f2afa16a57be16fb9461ee64f679875963146b6ff5f))))
(br 125
(br 146
(pk 8 31 0x20cb739dea7a1e32cd80c9ac88b7c2ad21d33a90f634ba9c225e254447f0193e87d3bf18c445f3a4e8fea3a9eafc5e9d219d46b0f8f76bac9b530ffb8441fca93271bdc5236ed5890d4e2f3a8d68c77a5a9e0d10e6c16c93aa08fe669d592a68f0590e8f64f599a1b4d65170488820666303da26dbd3e3ad38adca4f86ddaa32f1a8c7843361b1d2fb12e9dd2058b76fa6c916c7f1a86c8385eefbfa8441ad9f9446ad059bd2a633beb168d4ca3e4d651c3c4d636668ed43a4d3f6c2526e518df0f0f8dcce6958bc88a9ca54d7e4cc77909e53787c5a5251caaf9a41fa6755197de44c6b14654bff97c2f5fe101f98f177633cdce366b3e5b9d4a4871fcef4a8fac51ac3f7d4bef28a878cef789)
(pk 9 29 0x1940b0fc074c6a3397c5ba9d90823e7147a2416cb2e2845b928b1ae92cce82df24fa8e4081f22ff7d5bd5aa3cdbb7bbc97c990fc6a154674eb8679b902443c0dcec62ffd8ffe1bb43f018dd4f516f328b024468c119c74636a3df6d20cdffc347d321ee4e2e04995027971592da17843afcac22dfc9304fffcb3ce0ede8dad087c7f059c4c78486964bb227e7496b1ed87b1cb20b4ea92ca763c0d7dc06a7641bc2872853af2e1bce2964a62401f0d2f486bf61874907b35aa0b01f0d1eeb41452194bfd13944eb7aaad366b166f7fc6a0344a3da5daa308fecf3965421f2ce8b3819c6c94ab28fbed8efabdde6f2ff0c565958efb01d32c88efb65821c0e944949d595fec78a440136295388893bf3780bf0ac69e36b4d542f694eada0b18a3a61a729e190f63349310f33588d54ed531bc898b5e67f0ebeea7ad43e52263ae7d1ebe43d15a50c3aa1ebe3fbbc53127906c99c7647931e116d9f18f1def4132fb8992d28ffc62d5131aac84d7cff52a76f01))
(br 185
(br 146
(pk 7 28 0x220b6fc7df61b7963b9eb54101a3c6e8914da43633ff44b9d8eb573c068f413fe2bce6bcdb6454bbed6a4fbcca5e51ea37b13b2a6596e4a6fb2963bccef53d6ac901a0a25e63200d1e3e7fe55379bc9ecf1844d26f0f3afde55050ea81ee2e2d796493e5201ecaeb05b3ea2cfe946a2d92ebff6d98c830f209a9ecbd5695b2ede1f60a1f01bce9e2fc27593)
(pk 9 29 0x75a04b7308dfec0db555b8078b4890f53199c5aa7b4e98db63b697dd164b0b14fca5fcc9613f2c6d4553b0d925f990fb63328e84a982dc37d98c31c3c332e56674aaac9338fb8e48781bf34df6f31f2ce94f39451c3cd27fc229caa74952de6893321da1e1a14cea9f689628cbc37ba59d48f4ad28aa37b1307aab41aa3ed3dfc94d914d0c5eeb38b6d4687b0becce3ad93890caf4a66a5f492fd6f71e37d80d1233e3e971b0ef9e598f38cfff370c890fca87f6295ef773c06894aa3fc92ae18cef2caf7879a71cff47a25c34ab29961e9751c132bfd45beac719c94e3465e633c23fbbb4197da29c5474c4c8df9bc6f1be578c3a153e8d5a2d309fcc618bbc779e332fb90c4ad23e0f98d46d26de15372698908cb768e90d3b0f0c7e6c96595465287b0df93ab2bf39f301))
(br 101
(pk 9 35 0xbe9a745b47ace03255962cbe7787e12b86ca1fa8df913186e5fffa3d6a032ff925f885ee40d6117bd9ef592630d1c70f79119f7ecaa7a45f0ff3cbfdb30947ac6e5f5973fcc29bf36c7cf6a31353973fcbe524a2ff99e7ac3e75f3c5f2d83f2ef1037de3817263e69874899e76cf658d917ea4c74c04bf7f8c40618f9a9a9c3f21f4b2a9e779c97c6e26f130bd93b46dbab3ddcf47b4a0bc56243fbd4d46263c4bcddb60fbdc4822f31f697fb246a5087e00f67f56fc40f1e34163bedee2dd166bc4f334ffbc46c6bdec4c1b2fe0d928aca0f0ec1a8f89b6dc365794bdff32515973cdc4ee51aac4b3068c4e8f96304f63363bfc7f4744c6f1931c6e51b34ca24ac779bed946ea7a983b2f1b97bc31c0b1b9f847b8ee8de6637daf9aaf32920f0fc7f7324a335f9c4c61f3c994473397a2fc6453854cb728ce26344a7ed9fe4cf67bca6c8085f73c3f0dd10ed7a377ba3273e745b7bc3b654eb4842b03ffd9af13ce99e76cd2f673f09849d58825e792ffccab2d96ef70d902e739e5e79823d689968c0aa47de2f86c8151bede2cd7bbdee753b107c2d5f013ac983ef6db8923)
(pk 8 24 0x732313fa52ad3b519c8be9221c8b1807b3e3e61ada5f5184526754f13275ff4c963fc893a19391f518c55a6bd0c2f352885b911f4b53134a397f8d40682264aa37d88bb1c40f18ca80f8598c4df6a307792be5e5090cbd29e19e5c317b7e7197c9493840b41c8622961bb10897cc923bbc4316d22631f14e1588d4e65f44b4ceb967f474de1bc670fbd97c5f8251b528f4b3431b7d313142d52fb361e059dea7a8cb770d6cd531990d6dff29a7c658e9453a673938b3eb6986a7e62f9c4c431f0cef2f01)))))
(br 162
(br 125
(br 161
(pk 8 30 0x4c995adceed73dd6ff3978d5c3f66e386cde1f25d94564b09074873c5776e79fe76a5d4e7af4b59cda559b365477adc75399874acd9d0f00b0299baaae0cd077521ac89b9cdc8237964bdd03b75524314c26fc0bbf80403afe37319c5b7310ef3a147f3bdd5b8a47194f5229bf9deea41c0e43d074315752b7c01d492d473d4525a3a977dd9ce73b727a61cb9c4c36eb3fced49c50f69351c6d20ce4ee4c6b5b0898c61383ca92a66393f8ea2a89a39312916b35f2eaff616b879aa9afcb32d1496eb38adc7286fb13357f3)
(br 179
(pk 9 29 0x12e3b3b7340a1b6f0ff48b43774c47e913e75ac6a20e3fc20ddd30b79648fb9501d4de5bc6262d11c76355fcebdc9de8a61416394dc8f9a446fdee37a9209c99c5b8e5cd7de67d8bfc1a35306dc63afce531f17f1b73e4986fc1b0fe9209069910dc3582be614bf9309c7e60f97dde464de4c35eebb98784bb1dbc3ec2039025d8d82c7be12929b7a12bd46a419670dcc36fd37b8b47c0707da54ea33aec2735e3e708c5bb83b5e61bf0e79c87a2fbaf88aea97533cdccbf1b0dfb4e1b907ea77aab31ce544ac1616f30e951c8a1b5ac23265becd23ff84d6957bafaaab6af57af1cfcd5ca33925b171584b59314d9c8b4f3dd8587aae51b9b494f616994f45f34f45f01318e4aad37bbcc992ddae3fc46360dcb28e3221cf4afbf28d852fc790f5329a913de7410fc555de423263aebb0ee3da48d9)
(br 166
(pk 6 30 0x44d18151d5fd3d0dbb50901d6d35c446652a675ab0df08bf2a9779a2b4aae962398cde7231)
(br 169
(pk 7 21 0x14de4eefc6eabbcc5d9180d7bae186e892698ee4f304b2d71cb9d2e8a431f31cd4795f11dc5c9f16a3ab6a3d12024b16d1d00f53c667135c45ba011b0d447c21cc88dcabafd592ede08afcec6e8f392f85b2e546ba54be3500b08bf7fb7)
(pk 9 31 0x2ae44d7d91cf9a5efc67613089a087d2ad2bfe391d610f56e9fca3b9d7fa33344d482cef168726a86da713b260f4f70966321e30d10e91ee86f84756fe51edefdceaf3081c1cb0a8ca6c9c67b934b97fff4eeb0f96624d5879c5a438cfebfbac3ed38e55dfe16a6024a8bb57b18c34e71aae26d79474245b112254a5472d23e53dfd4c6edd68f09bace31c54ed51b68cc3e6a637652461cc991efc073ceddce8380763254e6b2a7a0ebfb55ce8f01dd67798f74ece76a9869c3ed2a301eac63111b5ce26b25231aecdc2625cf5b5914c726973512ffe5a1a81dce594bb92ae7b81fc91f67157fff30f8f7bf007cdce038df75309c672f11359d1ee7878dc8786f85ce8f1301f6e2222a59cdad65cf35e39751c9335756687ace1f2cf99e6726a598f0dc46257608d4ca8a3c71fce37b8d5fe03bc52e967fc53a84e1ec21f22f9acf56be4b9657d852ca938b4a598c6e838cd4c452ade1b)))))
(br 120
(pk 9 29 0x13062c9ead1a9c0ae70fc4173e68df130592d191b53833a4965ade1b99c1b5bcbe3b1f0dfc47de94a2fa8c76e40708cde03a12338321f1d8dd4ea429e0afd5c5f09a911bf1f4f1ab9cfac1b1bd2e28e7631cd2bce5570fd30226e409cafefa9cd2e73d6b3106f554e399693aae4b91badae638e6a62684aae4c8da37cb72916b565cea579fc5192ef1c747a1e723ea95f6920f9a3712f8b6f0ce2fcb8d8bed50d9f4e24f9ae5be57b346e6feb3aefc8917df4eacdfb0452e7153d7e5f1680e521f938f8763ecbd306d4cff563eafc764aa6d5b3844697575a1223134993ac964e5fa33712f1cec5eee8370fd7f169386c6bea957f62eac5ce7d03cd786f6d19c0e39dea11b38be59dcd6e6935df4a73e9fcc739dfedced0a98e63dfc63be8aa09c45a071c96ba4eb83237c6646ec7f2566b18c4967dbf0546e237b149343c152907767cd690dce502204c4d37e3ef896ab708ed641cc1e77ef3debd036ae0d8164e59d49f6ff4ced3d8b7ac52bedd7d2918a58da275365538c671f58e631b6ae1f5a89b421cc1c2ab5c961f3760e46f8f073f92cb4de35d292d575f66b1fd778bf4f0fec1c922d2f4626b9345f0aa67f657)
(br 115
(pk 9 25 0xf76ddf54f1998c071d69b9c765fcfa1784bf1b2ec5aab946dd3ceae1b73c73e8f6e37c666ebeace6e81d7c5f132215eebddb26f17d2ed35635de6266e55fec6fdb4c6abf7d52eb58ef343e05f98e49a5eb48a79a3b73d45a4bd2226058dc71d353c5a5eaff081b8238c8c6a28efa5e84754f626b799a232bd1eada98faea8d6f30afaa86ed68cb9e15e46762df71ee82236f5fc4d1a87fecbf9856b2303850ad675f72f5f696491b9af5f0eb84be33219c0e6bd674b06f857abf0ec7cfa7befe2ff3c0bd3b73eaa757270fa2a9764090c76a79f64e6b9c4e649a1385816e766a096fd319afb53838ec8c4913969f605aec7626b9cdc4f9c57f1ba99fc27012ae1b02d025d9c8a3fba7a3926b4999577b8476b29f7f5f0bff62f659ae3f8ec5ed31347dbf827fb53c925d8ecdc9eb89f6c64316add883f6e7a7a2d7fc3a7328766b2ec6626b49c4762d2f9babdbf02abe6b815977e4be2ec22fb899b6b1f58547009cf272fe98ddf7e657)
(br 170
(br 85
(pk 7 22 0x1156b0abdb90fd6d2655675edeb16254bf3e6f783f2651c931e8c9715e09e6271212fe6a38cbdc7673ab8fadd291395e8946699463c579ca9b75b747876a7f7411f227488a3993d13eb6edd3da2557226979e1)
(pk 9 25 0x7f957b223fb9caadbd0ae4cabc259718444edb9c631638d97c55cae2fff87d85bd0aef62fb8c72abd952118f22847abb98b3577bc487f53bfc668f2bd84e3398f78e5f6f4160255c5bffac8543fdad1223d3114ae1fc992d3995dbd3889c0b325a1afb0a2215c06ae15f2418b97caf36f804553ac7c0c87e981571d91c6c5a56113d4f854028eb0a43251fd87fcb2f61b7d95462ee4729637e68affa626b6e152291d6b149ceaeeb47898e6ab910ee8c4aab9f44e579d51e1ff70eacd521f4f4444775c3a395c6c83ca3aa0b42753456b47e10447f48a4bffba981b358a1a87c7f41d8b90ae0913ef23538cdf3dc3b1f219b40579254f43e3b51452364abc492cc710c54891b3ab2559b0bdc31d53959229ab6f46225575396e84d0d598e6637c51a5abc6f7e39165190c3e3341c45ffafc11ccfff329c4bf3239f516883655c4e5eafe8ac96a91e8c2add06f49e63e1da7a8f0dbcc6ec2a4aff2261a65fd47d60ee88d4bd6e8552c36a6ab9f4c4eb5ac36a41b2188a8696a338aafcc1b8221af44a43ab846d55237c06e8c03a5be711be5ea9c987308f2146a2da2523f30c7af8d5dd7b97))
(br 113
(pk 9 28 0x10eae0b9ca4628e9762720a59f5b71be00a19049c04b76ddd6ab116f1b742a721a7d6abd79cab6eb2dc443c619f215f9c471cc9c6dd9f7c4f237fdf8e792959392088e36913cc5eec722dbde525b88932cf8fb459e04e689f704f9dfe4a51cfa15970e7056b5a932874a38348bef3e9caca2482ab15117460b495127d6dce60fd84d8e1519cf294e546f7acbec7e392d54d9cf21691bde96431b44ba24ea3265b72ec8a5759029cf9af831e0a5d6ebeb3b4845cd6d75800f97b8b6eb2951af91c63ffbcd4da5d6bf85af535e1111d2e730069cd76dc5fab59dd66bd6d5eb44233c8093e8398d466b8c624ec3ac03c1c759c75c1c58cef716cfa00bacb7a27991c45f600d188a2bef3765c0d115d8bbdb89d7c151480976eb8976c640b704f273cba271df613733ebdc8c8347eb3af841e4be5c35ea0b64c7422fb2969418384b07accf92a8e33857f3232e5dbcf)
(pk 9 38 0x4a0fc8e5c5182117a59a41e784c8e3a9da3a714f4971f0ebfea2274d1e051febf94db4d1caf01cbd11dcf5af24f7f792e95bcc73778bc939a52fb71fc1523c2aed790fdaa4a52db8ff2fba7398bd364ab208ddeeb5a99cdb32738dc215da529e8cec90fde7fd8e4a264be973d1d271fd4f14ab1df58eb3bf33fdd62623aec1397601d00b088b6388b3a9d7b0b07a5b6e364935786b1c6e8ee641a41e8487e3b1ce4fe497232bdc592d7651fb84e06aec8c53cf987c8a2743a51c3ebd585e23af91311d280225977301cb3a3c47464018213d1bad81eab2928c29013b114b08eacbb8a75b03f9e0ef6ff53ad421c603e616a9c6ad1aaa311be2d503d2cd792fcd093569c23c5273c8ed14047bd1edcd58c8b7e6584a5567d9700eafa20d8351b8afa87f740d7d1cb93b74076f096e72f41fd58a22e0a1247ee87e37c27735669e84703a9cb59159c5193d178976f3b2612cf9150b7c97e6eb1680e76bf9ee875421b56c974e6f0a97af78a1b2b5ace5709723271b84595d14affb5f088e64df6579f5a46ef35fd0753592ecd778b36241300eb34a4fa13d17b))))))
(br 144
(br 161
(br 125
(pk 9 26 0x53ad2f1bb1d0edd4da9c7f0fe1be516dd69ea6ccce25f34ecc0d5540e0c5c6d7a3b162f1b14f3f947951d4ebad5b4ef65179425ea6d156b01c62272fbd78b7f67fb082871d30bfeefdd785923adb55529d3c75b587de2ed59c17d31b2d6373537ae440e93ec6f0e9d6b5969855f97cad3fa1d16e50feef29a180e2dc3c07fa799ab5b34eb9ce2fb17d32f8d57e1b525321e5e38fad17cc5f8a795e20a60f9543c5b265b3ad2dd9acfa090c0bdd7945a82535ad9bea5bb259f1489d7e2fa6f129faf0340fe403d217f380aef5aeae59c79ff38c6d0280dce7777e9da6398273b8909d99a4f194d8e72d2b596887b359f45751ba6fec72fb73a6da54e5f13f7f2a0eddde381c39fd96c28748c45ef25ea0a57ac51c8117a0efb75a9cbebf52532906f99945a555d6cffd9e7ccf34cf2eed6e7daf541ce56777687bc59f5341e7affa8a6d67760714f32019496c39eebcd7f67d6b7d5b30dabcb)
(br 120
(pk 8 21 0x96059b8671bfb83a75c97e76029481cd2733635ca3affde09e997e9bfb604521b99ed9f6bff5e4be71f4d2eab59cc63b91520e5a0de0a7cc74a317af02b6dffd60fa06a77fd6235ac78c04981413efbb307f3ad4660596276dd5c0b28e01eb5ce9d295fce318b0c839f4a4071392dde5f17e9e4090cd71d8634c996d0e069aae4a4360f1a8ecb775a6efcbe26e74e89fca9ce72fca54cfbabcb2fe6c2a907369f71d1397cef2521a9c814ea9f8b14b6dd69ea6dceaba740771)
(br 115
(pk 8 20 0x1b00472e797836663f80e1604efa432f5baada603c1ce78bc76adbf1f749ebda57f83cd30e9067a56bb5ebc76b386df53acd9bae650e273a8dc0b03aaad22da6e32eb2fdbaa6408ec7f326b4862b7cd5c061f4bf29866c15a782d979380e1c4065e6e75d1f3287ac3601eab9571556d9a237ba8a980bcf2b7850666acd0a9d5ee1bd9d7f20d308c0ea78eabd0dd878417f3f289985134b09cdc7f19b2dacc2b357e961e3ab8988c83daf4fd8a2bd611d86c5aaa89b25e5ee03a1d7f82c1af591b2827d76b5f)
(pk 9 33 0x14befade2f739ace6f539f71403beeb63172c5f95b367d143f05598ceb3bdc364a7267d4b1ceac2c29be6db651f319b577d0ab92a9c03055a7d29615866d8e6f79b6fde45b5a99ecca8c81a51c67d5b83cc5c64b5b07b9bdeaec9393af91ab1d8494ab93233f6464adabb07d3232c1efb7ba1d01935b356b1cfa2731daceb5a2a1da61905b44b7338702ab9571556f99e8ad4578b358496a7cc8b4d6b3a96e355993078190d1f6bd8ca7a33bd8eb96522b7ac1a525b8685ab89ab59469ca316082f0d7587373de757ad39e9adf5639d5b6f7299b232cd5ac9ac03d4c6c3cdcc4d9a2d8429cf91a87d6b2fafe52c24a0cbc58e750d8fb7b9d79ef62f56b05a1c67569480d05e6756397c190d80f39f4df429532d7435b2899c4739ebc583eae6cc05144bc1ec901233b6c0a9b06b2f986c22decabb5fdf7e25b9ddaca71ab7ecea3b1305a9c5e7d9cfaba6cad7b30d36d8275766a9be9f6a27b83df80ea7e917d4f1fd0edd13a9cfa37c86336cca5eeff6498f9a4f82c27572ae0702a9bbcfb37))))
(br 164
(pk 8 38 0x36dfe4aa61bbed25199ada4af29d6a9b626ef1b58529efe7927f6612e9fb3ecbc82a4237dd13bf573c93957366399bfecabc3de51253366ccb7c76be55cabcda192fe227d5743cb7c5a4e1432e366cc0e6532ce81f9b6f139a70a3cc2cb0f2af1267d4912be7f80eb57939a3d949ad7f11a24a46fbe13aafab5a1db1c449ddf94f5f311cf77db36eb4d69d53a3f9488f4c37c87b79cc8b4e9b3fc6fa2afb0adb21f461b5d77e161cc813bc7f0688e6c9df10581a075fc9f53bd7986657531e0f7dceffd23b7bb3e5f790bf2356b5407ca3b2b59bbaeb519df7535e7943879e36b0a8efc3dfe751d82c634c87a6c0700ec6c7271961f124a7b9339fb643de44decfba252af)
(pk 9 35 0xc3ec3c7d355b70948c594c2be43dc8dc0490e9bf30a905df892b6980af626618a4bd10679dab84cbea72c5e40b0780ea33e815ce8e9d46f072bd9a1c8097bc4d6151e4fb079c72b3a3e9cab48117a7a872bd3b7f08cdea60395fe228dc99c37ca86f9a759b2547d95b3617b95b30a5b7b045ea61f2b7949b3330af86682e41bc1338672a319bc0c824cd9bbe0397b0e1cc3cec3c2fd6a508c23d6cb7c5ab3a980ebfbea578de890fe6518a39d5c9cc2899bc37f668e985154d9ee98c6e447f0e447ef97ad08343e22413ac0d570230e7f47b42a309e39d585028d4948ae5cc8be655d04e5124fc3c43f663e43f0cd8a17b08c1ac2a43daf36622a327347043d5cfe6342546d994b1688c3e7b43e6c4e6ecad2f41cd988b9951a429a38dd8bda12f55ab6dfc8390fc2056390f726bdbd6525134a9edf457a91ed570e76707310af3ed1a598c9707510a8064c964e77dba9b2befe2f79803f789452506af9071177da113aaea2d6d3667f11d471dbf)))
(br 141
(br 177
(pk 6 19 0x1fca9ce844e0d9d0477e43939108e08a63993caab44c5ea26e11d9855866d2eb5b3589aa378942579ed855ad9b792d7fede5bab20b)
(br 158
(pk 7 25 0x233a29d3ac9390ab98ff223e35dba23e7b7d80dfe57957ef9e7aca72226a30acb1cc3e57a9c7e1117a75a52e6bd090a9fe3e7bca3ac3eff2bd122f47911abdee7bbedb3d9c99efca333098ce9e55c04f79de8a973106b2f6619c6672226e53b249)
(pk 9 38 0xaa98cb7c7aa3dd61544bcdb67b38ab5457e0de98b50ead02afdcd12e739455a92437645e67b9b78937d627f60e7caa09473738afd3ab5a5d1e96f3448d5d64f15a27ca9ffbed515ea4377feea9c2365eec26f0589b96be0e697d22d96f948df1e0392e03220c92eb5df15e756911474a4b7cf6db41169309af84fdc67457992f449dbf61fb7f8ed649c31bdeb541ca5052c2af344b6cf6a2272788936764de953b0bddd66f135905b74e25f19d3c6f03f7f2c92377fac854efd9847d938d6ab5fbc458cec773b092a08bfb6150fbcc16a613d13db34893bd67494629cafc041cd3b363d44d3af4388d7f01d2e2f9385403f61388c109c7e5f99cbf332921b55baa71d807ee69d7bc041ac2a9c4f01394d731bb5f50a94a588a569eb2d9d5c3bc4466bf16ca4ea2313ad6eb47b09c53a3f9ee949e156da282d2ed99ed44e4beaba5f90bf22848c4c67b5300e5696d8ede5b32bc6ec272efbfd652c97492f)))
(br 164
(pk 0 0 0x0)
(br 180
(br 158
(br 112
(pk 7 20 0xa76ef912afbade67930236b9c471d0feaf26d1ee77f45fcb103c974ee717a9828df10ea7f2c6d23fa632bdcca1d4eff0bf4f7cdb9b87f8a276fcc0814efb9a6c6fbb5146ea275ee7318fc1199977d4caf69452f4071b938bff24c92a3)
(pk 9 27 0x28a2bae5d6b1fd1e179c605d251e780c3fc485ecd8b633a8b55ef0f1a61ea2af0a9ec0d277e2bc7b1a47e1e33b1c660d5abcd55139bfb01c79db9b9f7b312e8789a2918b4f26e43ecef14649739f9b756b5fc24b291afe4f423494a75c53c9bff914ff26b3ad6731b9d7bed6a8f79fbc3b43dee8cb66f32bd6b06b75b75ff9e0380d12155f3c9fe8af34eafc932e63668bd6b0ab744ba4065189112be4cbf9b1bd3994f70193b94f3baa31b57c3dc0c67e58cbf659b329ccbc5f27536907e40e9e44ebfaf8bf2a980edb8179e06b07a7af7a6c0b6ae732e48bfe66394729315a277d41acabe945f39fd8cbe4c6ed530ab4bec669b878be23d9d5c4d600d5f3f91b6e875f83fbbe6caf08c98bf6a2f9793a4f951e6dc7fa629dfbc835ce9e8b65f7bbcd3a7615e73d2cd798bcdc81d2f8fffe13d9826e714135f8794e22c9add63af1173657b6fa51e38f2dfb1c0af37b932f7bcb9c076ab663716d6a3e131fdce3753ad5e6fb47b48cfebdf))
(br 194
(pk 5 19 0x7355cddb9c0a618df53a24ebad72a3db30b67ab33bc2a7b5945)
(br 112
(pk 5 15 0x22e15e504fa83881e6df19903585742d993af3db66d5bf)
(pk 9 32 0x1b8d7018de540f929ba5fec3be6f36e67745e4dbbf3a5202ac748d077327f46ebe4ac3cde0fee99d13799edfe87806cade7d9be4e8f8bf8e08c83a2cdb2afdcb15e5e43c6fef92a5bccf6b6bc4be52a26e4dd5c1f3b2706ebe4941d2a2764bfcde3b319992efb0c73b2a3f8bc8e930febe2fcb1990f6e09c055be9b41c2aab173048fefa9ae33a7a37d9a03fb1295b3d1b9f6990c6da029786e667505d585fab17bbe8901a1ed23e6f01ad717dfd55c7f11b74a46636aac5f2cad3b21c10ed4507c889fb568ddba9b1780c339047e1eef9ec663b55c86c9799bdffb30df54651578e855655319c4f2af3513670f5a80d8e9617932ae08e689799ed57135fd6b73dcc9fd43c1fd99fcd98bd44c6ab37366be4db7fd86fe5f42ae2f62503a0d43db3186bfb56bf8112bd90f2f27be625c741649949bfe6c9d957321579d34b744606e610a75e1f47cab997b9a5f55ad7f0fcb8cef3569ec97a24b82846cb0f25f666ce092a4fec032f7d087736140a1f568bde67b43e6c62bfabde4efa0aaed99d92ad9a92b4ca9b5680f25577d2d148683adaf25797a3b276adf8e7cbad57f2f817bc9ac6e829501b3536b5855df45a7))))
(br 125
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 158
(pk 3 3 0x1a467f65f)
(br 177
(br 169
(pk 3 3 0x275f4bbf59)
(br 193
(pk 0 0 0x0)
(br 161
(br 120
(pk 9 25 0x33ce407a187d6b4b66b4378b769a0f7ea784d2f5365be8711b481c55c0e0b30318db7c26957bf8cf53d2c4e0ad3b75484fd5cdd158d6318c74dae5322c0394f8489ca6fe82c9facca6de01dde297110ca42a63690c652bff90a9b7e9a9e0ab5c527343e35936ef379c734abad64d64aeb378b6752f59a737f9ed0f27c671bac63185948460af7b1629ab96ea79bd3627a60fbbc4c7e5b4dc55e997f2cf2c1f94dbacc21a7d0e4d6a7cd8e47e3717d36ad5241de2155bc0ab957e8397c3f01a1e41233f59999504a61f8f83f9a0fef1957e70d2b7e3a9b4b419e93dcaa55a0e8e8c67f06907cd1e30aa73dfd1bb27dcedb131a9241bc1e5907337224ada66c1ca55a2f6584139a2a4b3d5e26d939551ff745ea599957a79d6b59379a0feaeef1a504907ab8556b53e358bd5343c1920fef5adbcf791daba1e6703fb0dc7f76c97361500c14abd592a87c03f2878367e95363299fd3f8a5baa73ee6c0acaa31a0e6e31d3cbfbfb1d2592bfcb6f3b6d5741335fd0b39d6d3bc7f05bfd04954fea1eabb5c9b20e06660de592d9ad36351354f0ff941d0c431de3753c9f1fc166b90f6d575a4f)
(pk 9 34 0x5b6ae1517b1683b298d92c2db3287ef37201cf74f86d5d7acab682d9a871388da1388ccc6e71780e27f75859651a79489e2f57f6ed329f5a55c25bff35abaca40753e6c55d7ea6cd73b6d0c5e27654d7e43fb577792f492c1a26bdd4eb59c8d42a3352a0f7e03297f9de4b2792cef1339fb13e965e4db3748bf432981ed8be5ae5aff67044a4d8f3e6c293ea66bbec4f6ceae7173cb1a87d844da426eccb82794d67bf7964dc7599a77bac7f5fd075692bdfec16cab5bfd460b78d9afa49cf136a7cf59517ba084f79f5936468d6532f96668fce7a5baeae41d007cf13154ad268f32ce65e65eadb5871c2ff7bce7d5d6b3bc066f60957eb593d98689b3019326cd4f16526c7f369e793ca6db318e8b06ea397d3ce79338ca79a8c63ebf4d629ebd135edf46b55de2375ac54ca4d677bad9a8e89ec9d2669f76b05f5b95f50cd7c33d7a923355bd6039efcf2b73d1d7f76b335074bd24db8996da143f573d3d35d4e1d26d8c154c7cedf0f))
(pk 8 29 0x12db7b7057dc73ab8bd3bd7c338fcbf97342151bab5574f2096dbfcd41c06a3c36c28d484cd89ad6dbdf89e5e8733ad0492f4c0d0f27c6ae700d297e031dbee71aada96dd06b93431d1d7a101a99cdbb9b3a035a75de2f415ab9debe1cdb72f54ce43f366e04f25cd3bc78def0aa51dceeb6166cbef104f9dab99ca34b983acaa33a3a15531378a1239d5cbf5619b365339339baaeaaab57e4f2a26e1e2fc21df4cbd83ad63519907b6b0a8f0fe543e4f8a72d8587b2bc494d20aa2c2bf4fbcf6c2ad13517bb78de9d3475697d0753d844d570ff664d9f52749))))
(pk 4 7 0x4a9b8be6c0718a88fe5f)))))))))))
(br 161
(br 144
(br 165
(br 103
(pk 9 28 0x32a8a39de5ed22b218fe5dbfc02db19afcdb0b21df408e777e31dde6625710aaa79cb9cbf2f3ec98265e52712705e4e745fc0e8097e51c7f17aec6f71d3a2f4a8582ac226e72dd9203dbdb3c51d7e7f8de165ed23684f8e3895949c9f5f60da5ea2ca4faf27384ef1767f1a11ddfb172a3e21e339c6058773b480cef2ff1c76059be38e11c4fefb254dc61878052a4e3890f27179309cbff29543a33db2da6ddc50e96f84666fb2dc4f4423178eda4565be25f8bb158d96faaa771d9e45a330d3fc46473cf39c6179cf0b41a1e95652579ce823f2025fa7cdb51c374a930cf095a4bf6438ef2f7d8058476fa41da11f5c8da2b7fb6c3699866865f9fc33779b74f7dbcc51d0236cae7401e752568fe9d7396ecbb717f4275f9c4eee7e1250aa40976ed451daa53eb6b9cee71750dfec5271738ec984ebd118764709d6eef932684667159df6efb9c4e0c27f321d7d1c749a4ac8384e6fb16accbb1fda128e3e91bcc5a739b816a4c09c6263ebbd0690a7119ff856332f4fafb058554644086d0b727195b1)
(br 175
(pk 7 30 0x1860a1ef7738b5156701a0ddf40fdb359de3b6539047b1ff1990cfa7da0e233faf2ff3bc86b110266005de76e76489a93fe742b7104feca39788665715d8c3f6269d67d15e5df7f8ee9c41c57623314787856761546f9767117858027105ed805d160c9f46a53d637a16bb73b29bd059c6ad739d90ff683a74f25edbf3)
(br 111
(pk 8 24 0x865e93a0db6368f77e2909f2baf9e71691be161382dde1485a9d7f042ec9e1e034177e5fd8c3994db5fa91b2b45a4631d5a1b5c89c4cdee7539de40a92f60e09c2c6f8fe719d07793a92f509362e23a1d459afe0d11ab50e71a797e14dfe389db640a74e25d9b8a47690a3686d19388a433fdd14b7de22f190787ea162c52ba5e9c5c814f69db637ccc5e20439377679de5b95a812f60e3be9c461b4cc5dd3c40e07a7401e5e73c5a73c9d77ec2feb41a2753d62a720e1eb6db7bb24f2bd0da2b03c8ca2a8421efc5b7f9285949a1b173b6d6a3fb1cbb3b1925ec5976b113c3ceefbf3)
(br 89
(pk 6 24 0x1ed861e8a43dc975670b4e252567face4c2d3afffde58afe5495fb30818a45b06adba9358754189a846cde45db3ed92833bcbd388a84e5e855d709c952df179bea77)
(pk 9 27 0x7997949422933389f57e2b0dbed068a2f5dc4dce9d00e50d9c4eb8bd8b20cbd669d719fecfbfa84fc1a8477f33e82a56f672db4ab4a1e270987695f897a774d9c654b183129fc676499a3617a6c6ecd059c466c71be51dbcf1c23dc5037c55957c584b756d0406ed45f22b4aded3b4d5cfa5148683ef904f63386cde0300e0d48de963da7b13fb7586fe2ad854cdf27d46fe2d5a5d1d97a438797e3889e1e0bca291764c5ed237c862d45db7f96a8782b8b1b82c67419da83c911c37ca1b79539e2f641ffa6dcedb2545f3870874ab4dfb6c2c9b77a0748109b3fe50581584ca0d36bc5b637ccc1b83a74527b2753c3b286c47b53afcb43b8cd49dea7a75b6d38b149215b6ad3358ab6e2169961e955d0b57a5f84e16bb1ce1dd8a5436df858b4bf71130df772fd486f8b49cd2fa05d69ff4f36e74bf139dd6f8168a270101890b0e665610fb656ef9784a95a6e1c6e43d38e536373b8da8a1a3d899398e664aa850f09a0c14879dda54e5e9764f92af69b143df3edf85a3f89e74872f61fb75)))))
(br 125
(br 120
(pk 9 26 0xd83b56c0eeed21dfeb36c5badce29ff34819f58275d6b669ceeb8e392d1dc84855ccc5a845a4edad6a6e819ce2a87362e73b08b73b67a43387366e2563b80da4a5d69bbf10e59ddd3a525629712c40e15ecc525a0dab96b061cf079985a1c72620ab7f09c8b0dcfe60fad335f451d83cc1ee77e054b77bce6f3bd0fdcfab96b3abcafe3214c1c05bf19cef5ae2c335fd0d64b199ebeaebf7188c9487fbd3b80ead3e95873c728e71bde408dacd01b16bf1b1dd195abfdc41f71dcaafb3066a3a1cad7700f0ea33e29d0678e15f91cd19668dae0ebbb2defce2797af3bd6a4cbbb38bfeae79f79ebfc4f2522b15be266acd9aa7a0bb866bf718a7163397e72f21da8e0a470ee660d1382c5a83bc57f38b750e1f019c6313e9e50e9d9476fa62ae7372e72aebd28ecd1cccdc71500d8f04aba84735f39ca11e375b35ef38d5741fa8e6d67af391cc9f66b6623e3d32098ee5de63d3c1f74c1d4ec441e5c1906e7b520c0266dbc41f1cc751c7f55d7e729d7731cce1d7e845a5f0aa68eb57380e8e8dd9dea7a74e335fb)
(br 118
(br 124
(pk 6 16 0x194bdc615366a7e4fa302f79c76273d68f03f5768d5d6179cd94f30e75d4cbb8329bcb9c7ccaed8782f75f92ec62dd11628f623fd5c0a7d45f2f73bb54e27398acfa6ccf1a9e1)
(pk 9 38 0x8acf9d59b8e8267eae41e735ac2d0b59aea5245cf8c49bdd1f57c7dc259c07298e735ad048b3c4df1cef103ecc45c1f2c6661942714eba8997319db7276b4071ba9e7d4388a19c26f1fbccab71cf62d98ce6aad87c87ed22ee8b1750565b774987bb05b3b0ae7c407548e6d638d942ac30475de3571760a2c4239b396be61942878a823a9bab3652cf84075adb7293eab5bacff92b1763f8cc6d0bf0a960240273439de7d0a9d7831cb08e457ea0fc726ba90a4ea5ec1f1c459dea78551bb1b4bb03456de30a8eb8add5ba039de51ca42cdbd68e7b10c547711c60a159b331c20597603b74d74b2f4e27f1e2165bb28172c567181584cd523b25e2d5afa6dc4e38df70a3e90e9fdba27388358528ec59de6ba9e970e1fc6ecd738b741a77948158674085960ddb7b7a3b1b4e33f92d95471d54281b4f233b707e7287445942b6cf01de383c03f767d58996ae28ef02c59980bf23135dba7180e779f58e7253f0a3ed8aae0206eebe4fa8237d5a77ab31c7bd4b0fb9ce41fe13099cc2bc097994e36d0ac58dab15fc5a312af043e05392ed5a9d2fe0255ce7660c43628fa2065f38961f1be5a55dc67d2f1cea55a71a9eadb745d8cc158ecd0aeecb755d14afd7d3))
(br 115
(pk 9 28 0x82758773d9f00d9fdd3b87cbfc58ebe473673ecbcfb038556b649d6597af10fcadb49bb7403a690a4d969c4270cd4a1ada3ae9f34b8c9bc2867a997f08ce0169b08ceed67d5b73cbdad3c54d5b73c5a711397d6b038bb7d8ce75d85691fc073a78b3e6a6e95a02998fb7f05afe9840d350ad69b06705abb48d8060299c2a8feef0bd36179ba74be4b5e85a7f17c0e33b09de0121c3b94531dcbd5529aec67a6dbacf93f94be9ef980a6ee6bc9e4b4ca671be413f853950e9761b0305aebab637eceb1149f708c0bc58b0386f8672cf2c90b1c6c4671fcb39760687400eae8750592e7a8e0535e0b38ab6c37e3c979c4065abfd31f401c397d9f960b33360b08215943f396047d61e1d383b5a39b173c35615ad3b5bfb14fcb35dab59dd922652fea29d6f0b3e5f308af985fc2750de1d57019de833dde8a65e8c92c6da4f2ca1616cd942dd25afbac51f164f9d61b333c82c0482ef38cca7f12fc828666f8fa2d4b27c0a50b770a76a1cace0b9ed275d6d6b0ab2a9845e2c26708092ffb6f)
(br 113
(br 94
(pk 8 32 0x195e2835ac5b73ddaebbf3ae038ad3da6ca87403c66456f5e839ae5e87e03bb46fba273bcfad261a9e76ec1aad01cbf20c8ba666659b1d778dfc790aab6986f5b53d9acd78669f554a616653b394fccd9b0c04b9e77a6d7f6e9fc67f75062dd3883a0def96155ac3f516f26ef880ea79de0a29dfb66a79869b5fde230d677a81e2dad60254e5e15ce8e6778febfa7ad29b15a9d76136ed75b359d7cb1ff74051fa0c4eb5987f66cc0ad29ea9cbd11cc31b486bfa6d3a370fc3d4ad6b6525a99fcbb1d92c3483a789ccf9796873f239a7ade904c6b336b338c3f2ce1aaa9baa459fc9174648d75b3cb07adc7db5b24c1e5b2fd6b33995e42af34d814a7ac962df695b8387)
(pk 9 28 0xa667c54e6a6f5edef9016ceacca59f773c5e04f5e36718b6eb20fdbde02bc89d5b16f3411fcad4e3c929f3cc91c9f6e6d99a386d6a4356b9fbaf1ed1d767d6e1d782badda3f14baceb8b6de94df58215b999c21a0c3dac793919ce677307b9ee32dcd73c8dd35ac34162310539d329f39d73bbae0af5299694ed4049d7ace1b8329e906f60f3ebd4a68516d9a1b5ac2c2a29b7a3c6eb5f859ce2a2d9e61dddad6c09d78c0b8d76f99f9e86f6fc621aeec6edba4b71b3478c5b75d6dcf056d4ebf102be5d6f7a5bc45b5ad6ae65fbbbb4ebf984b5fe687ebf80ead59c83d6a434e9c5cf19de4bff3dd691fcc2a752cc2a5b9d3bebc5e712180e3f8169d01d6ac1e5f96aa39981402199ea5faec8382f1f273afcce781307ab5dc3305bbe997e6e828b5a40905ebf035763776b7a8271f219e49d70b414ef4b3c8b40bd6159fc75a1bbc3e5))
(pk 8 27 0x2b1daf983d6ba641d9cbf9aa6cadcf983ec41897c56cd6ecb588ebe3a6d9f5a8f193f14160158e035d8877ec21e3a1af290efb6e90ebe0b9d107a7fd422d7e0529f8eb5307accac7c4ad9e9bbda1dafc767a6b5167340ea6cfa97f61b81c758c8eac33c515f61573bace2bf20e067de553ee9d7168eb0e84afea735e1d4f4c3776dd5692ddd3a0b5d79c9d7396c2d81c6ecb56d3cfa39d887f568df0958ea639d8690ebf21cdc7f4b58e697e754118b38d95ccb777665f7b342a8c8a3f3e381f7203569f5598bce378bdecd5ab9d3a3f0ac8a06caee1f79ec463999ae7173805b317b7b0a41d14e241f9cca7638efc5eeef0d3d23097a28d447464e4369b2c77a339bdd658f39cf0605c979)))))
(br 120
(br 166
(pk 9 39 0xad3f9f41a15cb9cbf835a4284271d571353e73c703302207ecd6b41685bd6d0a98b8f7ee879ddd66ceae01e0f7bc72abf394741c1cda16da20cdb78270d9f462d98a3ee8a3bae2b7889a31dcd33c5be0e0d0a75b78f18342b93af0fad4e390a1cf1f164581b3e6cd9a7dc5cdccc3933359673a1e77199c651c77739ce6d7ca6718eb067769562ed9927d8b1ab673a1397c660492d3614c4d9645a8eef06856cd31719c940492cf1d3c5b65d161dee4fb1d29e7d538aa3689b5d2856b7d54ea78ac7f0febe1d4fee441d41d9ad9542a8358723c6779422d4180d682483eb26cd9e26c1c26dacb59426e4dc851c95a9ecd72cc739d326004e388ee475393c6419d66c724aabe1cc1cfa0252a98726e1fbde01e838da39030d1a7adc61c8cf3ec1c9896c0e6b0f5e07ba1b475a106bd1d4c03d36256cdf4c08f16eb34940c66961b769bd5c0dc9a832cd41dde0529c6257f536a2d2d04a3b7acd6ab87c6dc58662adf839e1dd5ba5ba5b07947839de5ff35a9e2ab073fa508c4664c31bb168fe368aa0ab4c20cbe71b94b42b5538da83531fcef53eae33b1)
(br 162
(pk 8 24 0x6f9ba1be4e6dd872075f962690a3f85216f1035a4294727f420993b88ea6d3dc5502d0237abe0b55ddabf93e8769e2901dae3a97c357d6b5fc1a368b48130d6d3ae6bbfce2d23727ceb6714a9e6b9c5067516c38a4be667bd38ee5241ecd419884bfa9daeaa476f1692f899ccbdbf0e42a395f3dcb2feee4b22dc5d0e59d6e4a2d61b2d7569054ea5b8fc058fd677d02dae567b906ae307d5d6e60fc5957c86b0ecdc2e9d4ee5e9d9d7736934b95adcf2fe56032e6de8d8ea2605ffd0d655fb4de9d44cb5ab8ace23fa0e320dae62b258acea4ccd8c88b28e831fce23340d3)
(br 172
(pk 8 23 0x727cf105bb76533701d6b2c90a1af4e590cbf3b204ef01c6eeda36a9e15452753702bdceeb51189ce308c6ea69a428dd9de6f01c6d0de9e664bf37aed37a93049c6f148527c073bc6d53d4e7f00e0365afcdea9259b4f5ee31d9bcd3b60fd7e23219dc470aa6f1b5069fa6ebad3dcdd03cd8ee01f7a6f7048cf19c1b87af8addd59c463763b01d4f064664ee01d318616a2ca67f0db0e21ca6df5a4feccab8fc775f2b)
(br 170
(pk 9 26 0x2b0576d873ea8e9a17f5ddcb7bce24a11dc64b26c1f4c23bb53e3abda908e62a74d8755223b9953fb8a46e1fb161f6382c03c58b8d5c1268e8e9c5e46fecc158ecdfc42696d71a127da46f9b76730563662f70b42c1ba67324729999299b83623b884743b5c3b6cd47969bdd00bdd6ccd74857328711cb168ad36315e8839cc825bd1b5214dbb562e15509149325b88fa1347a68e86ed73eaf6a74d8681b6cc6fa1eeb3b9efca0c4ca704f5e2a0336c4731538370e3d94ba875e2f3d0074ca7ef253d89bad4720e3b6e8554f5b61b39c72120b017cf527b538ec35375a149da1e8305496a5ca6c1abe06ca4a3e840b2925690fcacd1c834f97f297b3750eebc83b8c8e962e13496e721451cecd08ad7fe090ddcd0fc2c8e41c83d3267bcd8abc1eb408f4d4b8244c51dcd1d3d8680690ae094b1bb75ae05af88269db37d09f3b7c62aa88d0e86e7f474ebc7d0b3d8fad706b661b89fdd43aaa233ecb75a9d365f43)
(pk 7 24 0x567217cdf53f29b1b5ce7d5f39419ec1aff76a1ee7691355727c6e01ae66203119c61891d3add55c7fa66ef88a6b4f79b31df54e2fc3cb0faad4e8b46fd36e8c5363bafed92c2b6f00f3af3d9c6d26192cdcdb393692f9c2ba71dd4fdd3687a0cef2982d072f9825f46fba8072f8dead38a7698deee523716a0d47)))))
(br 115
(br 166
(pk 8 25 0x1d63abb43e039de33134ddbf9071992c0cfa2f0f9b855961ca2dd5fd575320e1bbe80e77c38cd485a824e5fd7c6042f21df5b367cbe33814c0c1c4cf687c5f138df092ccd94f76b29e3f8fb0701ae9852f9e2fbde9637c644ef30f92f28ce61350124e9feb655cc29736caa203937bba5d7eb82970632ad96659f5160f6928ee804269c99823dd41d3e20fba6ebeb0abd1a4dc97576e93e01614b430a1b377330e4f97a533641d7cedd93f45807e65b46e5e2db0e6d06bdbb31a4d24e0e01e68e376bf97a4f8da0119d8519b6639c21bcdab65f3fdf8be0dfc266031cbae3ae3ef7bcc5dca26772b6a387a89d4cee9b5fde30e46406c0f538275b08ff3a6e8b50e73f08df48ba03057b59f73eaf5a15b72825ad02287ac2a89b070f84e9e6151c6ad233b1)
(br 124
(pk 7 23 0x73d6b0d8d5369d3b97f94d726f0a9e5329438eea76b2d6be6b8ecbc872fc6b33ef6177cfdd0bfc47b67dbaff78855ccb0c64c2ad55d2dfe5d99f3dbeac3061b1a9dfac5acbc6e4e66b27665f97d8471c90d9bd27b1374cb4fb406f7a8cc3b2ab5369d67c0c758ed8bf203ac51ad1976b24f2671e32fcdc19789ef4ce313b2d1)
(br 103
(pk 8 26 0x50d6b359470d976b13ef3cb7ce7dfcc31da1d83c4b3d79e8756d070598270e5f1908bb5e7d5fc05b9f9b6709f74e7a6b09cec8381cdc2f4397a5d93ed985ee2b7635e50acc96719aeb79f3a56b089ac4b7cfa3b1fc04ad09bea5bd795a56be8abbe85a8e0d9fcf5e13c93a9c55e38cb74755bb0be7402ba1b88cef2180e466b57f2f47613ae8265eab88def01d7f2f61c9f1fc9d0b20e28f5ae2578f74779bf667f82d7f1d85e9d43938baf7afe4c2fb3b66036eaec6bc04b4370bb0ed9a323762d0bffc2fbfab6433bd497a6b876465d8fedd009bdb18745d84c6fc92f20eeecb6b02c59e1c0ced2b66e832f4fa22f04734473c6f287da2f09da75c984606df4d782d74bd4f8176bbf)
(pk 8 22 0x1180711b75756d09beafcf6ed175d708d9feb2af7f30c5d27175d56b2d60eece43ab6edad6973d6b750765be267c0e3c79e5d4d9b7d3ba05939ba438cd2cba779c53eb5be85b3a2e96b5e88c36874fabe139756b17b3e2d3bc072873ba2764ac50ed2ad1b9d73a27c6d0437c3470fbcb3e8982cc5dfcef1359f5ac36b663fafe3a0997aff0a62f2426ddb11d4ebbebda7bbd8be137de885e17cde5162661adfb25856cd3a9b17b2918066148edf93e0b514ebb4678cd7451c5918a1cf8bf7f55eb4a28c942b13e89c6ed7f1fd6b3165ab3a74166e758ebfb85b17e33dd85f5b3ad4540f35eb3a6b3adcb6e73cdc3701e511b99e3a938ba75bf9ef9f12d021785dac2f1855d6c919c4683233444f0e1d77aeb3d995773473e8f688365009376d5c11756d9fe7ee8da9))))
(br 170
(br 105
(pk 8 27 0x876f7cb268b356b2b6474539a9fcc73a6e7996094c994cb496c3193246c5fb39e6a7147ce5fb9444d131bfd8e6e45f9b3e8def94b19c87533bbac9f188cc0cbfc11928753ace33ef59aa4deb6f86c8739930994c0d6b4f4778729be8ce3bf5b37ec1b7220934a2908f4fdd1423a62e1b60f19c06649302aedfca32f95329935886cebcfa59c92fdce677a3570a68bde8c8556b199efb393e65ad1a9dd7f4525a8fd99aeb99f2665872b7243679fa8a6c4a2e4cd7d7b28bac369b7bd2cfacd018d749d6610ab447b53aed36723b3bb35ee0375)
(br 85
(pk 9 27 0xda88ce4acd01b8bd5ca6539f7f527c04d5cd72aecd6330a80d4b1c340dd5c86cff32f710c51cb57f320929cd854e292664f9b1def6206e9bae1d298cc72aba9db114340d72cd7b054967a6d992f60bd253697db2bccf6fa25914a1759bd1239f59b788ba5eb6d9201ecfb0a0a99364bf35736cdcaba51054c96aef7b13668c97a37588a43689f73d2ae27f6c2333759ed4e53bea6db7430fbb6abe902dab9ba5948078374c2acf8431ba394b1657bbc4facd2388aa2cb570aa5da6dda1f7bcf10302854f645c72561f3dd3cbafcd12aee319c33e487c0d82f78146a1994a79d99b3150d7490d8406510589a9ce6d3b6690a92bd8a4f73d28b6f1c752af9f9b07dabd3f33c47308c6eae7567db710c325e855d6f79579b2ae0621bdb0e50459d6fac5b2ec5eaad112c64539f1a815ef6113019f41aa633db647ad12fcce5ee87594a2a562034dad67d5f)
(br 90
(br 113
(pk 9 29 0x3742dca05a189846e27a39d9e75502d3e2b1728fba22ea2c025e8ece2625ffeac28ccf5fb31d7a712c47ba5615bb833206dfe5847a2a4dd3cf37dc292d19304e6360af99dde23bcf8372d25bdefe81d7173741a5d438d96e3ba612dfd012874efba524bcfcd9e279fd4ca73a65d25412df1301b3476d9949f59b53be82388de34c5e52293b96eba7d1b9e30e56c354e4113eb012298d61991173bbad81e41e965b48d7f7680cb743a9f2b7438e5535e8a56d012074a6ba311353afe0b3008ef0e566579cdd69baa766a88564ce2dd2380959c6702bb4ee4cab687249f42aa60166a97bcf789a512d4bb51567539c5e233e2c43f6bc51544a3e8426e6307a939a9c525a1a219cc620105ef4411b51c90024d055e37238d4dc1275cb18590aa7cc8d6313e8cd4eadb3e52733bb1)
(pk 8 33 0x1a872fbba7a3b91cea3ba929d6a329b669b62ac91cdc94716b0a086d949562370e8e0c92a9bb7cc29dfc2d45942b1252f62a358965a90aaa93edd8c983ce8f04ad0ea6e83cbe2b7a75285849404a7ab116cbd7d51ad9f5686f1929d6dd682458418a86660dcbc7e75832377324292cb57c50b42cac74b0fd4ddaa4eb2609869cc9ae9c7153a7a63cb3986d7429ba391c993ab28988bbad4fee25d3799e75bb3a26ddac264dd69297a7364ad68ab10a50ecb72464eaa75897b449653b309ab6cfb1d44dc1a159c981e4d455bcacd0e56dca8675f9bd9ba263da97d))
(pk 8 25 0xa48382c36a641c8b2d65f756e848e6efeb753d6543a0d1488bb13742b1ac0291616511bab9954f4907036af4e4b14916be4b04752a6f70a92b2b0aedab9a137cc70b0aa61638d5c8074e9f114b404875699994a6f7aba1886fa15957fb4539d983392cb4370575cfa1bcd1b3a24fa280d959a4369772ae3bd31ebc0dfd615a43429f4ea0d1ea1f2fb08988b2f00cedfab6643168ec5e520d02b3e81d9b))))
(br 109
(pk 5 15 0xcd8255c98079f5c2039423b1d71cf6ff6dcdbc4563ed3)
(br 175
(br 177
(pk 3 2 0xeb2098315)
(br 198
(pk 6 22 0xb3b1bf8e33a27181ad2ce61b6cc1d48bfb0a90cde35649cd02cd69b17ad603367ee3ffdc36b3c19060a28e05cadb)
(br 122
(pk 6 22 0x3de5b9bad8e0cad6155fde20d11833c572c4b03e2d6773d6a0d8a63a192d4807a24c8662b238575a7bd661b115b397e63be112e8b9)
(pk 9 29 0x6cd9846a7baf1c16db98b8c8e6e8e2dcc7eb05a7aee63c512c8b3b22b8ca7bef09f63673df65a0dc18be0b24735105f98e6a779bdee7b165d56fdc02cec03c3b7153a7483a7932d9897e6bd31eb66cd74c73331c042ed8b66eb2f45e5a53ce4eee762dee5daccc75d8074b1b3ad1f238156cbac759c66fb1abde050ec980ce78394a76117bc440c573dce0b25648edbc53ca7bee08e42c3b3757658be89bd48232f452ee39f5b2f7ed4edbbc452965d1df5846fb78a9cbb5671920fce8d68ebdac31de2738a7bc15d9f9bac992d63f41f201c7c155275029e70ab67979a52c499c876a79a11da9ed98bfcc7190a3c97be72c4bf339b3e5a33ef7badedff3b596203d5b833ceb479b9e5e9c7d637cbb13789440eb59cd66003af43f58935f98a453b39beacfbac0af78d43e58a556ceaad3907ed9a9c5856a8e16aee0d156b61cbfe2c42f7fffdd79cba82a7a74672cc74925b7b0ad44c4701c47e4f779dac3f1419ffedd19d194e9766f5a899fd92ca7f8cdf6e72ec670fcde947572ad1fe2d963f80958815856ac96559c3f29569fe5da5063fe23ad4a47f64ab4324126726cdbc997bc54061b2b))))
(pk 9 39 0x652da5ed9b24e41bb2f1d9bbac5a7b4d8c49f455af93bc17d30526e9c61729aed98fe02a7bdc7fe14a62f73b2547259fc2f22ca7b339cf2a3d129bace4458fea2d9b6f92e9d36b518a9185a61bf449f1fc17d680dfc73ffd89ee147e756bdf4d62fa149f69b66010127b27c7f2999a6d4eb118d9ccffd95b84fb29264da8b3e370667f7441a2ee73bb496738947322f36d98366219a596dd79f3b8a6170e3b04e082c6739ee6b3a28ffddc186bd04945382664f85a35809538c44fe473fdb8ccfe2ca71328e9643058ccfbba73c4708e664b9b7d985718667f01394ff396cc943653f3d10faffa7622e82d4e2d20d4d4e7d2f3c8543666b11de889fdc535685ea56d27df62d9dd6a0313834e805ba0d989c44ea70adfeae2b3fc67f28cd2d83fd6de30fd368be42ce2f79dc7b6f4d72ec6b92b525019e4093cd3b094ff63f8c48ed8f9b1cab9f70e7f8fa3be59a14bb1a67b389ee765d9571d80e5336031fea4767128495639f0bceaff2643d3b09dc7798c187a974fa3b01d0effad10fe54f4417b2515fede9dc3f4dbde16fb538df1fd84bb56928c7cc521bdd2ae4ec715c1de2db))))))))
(br 141
(br 162
(br 125
(pk 8 24 0x1cbca08de59577d35c737e7113e622d6abd9271f4271aad76483c3f02fd7452b09f1c39a65f4187e6655ce5ce618b476753889f242bc231d7c98631989c37b415d95d80d2d84fe666faeb2fa8cc3e7aee4755da0c5f9d80ebfb0a6b8c45d868bb33a63af6ff9e4338ac935d091b976ed5ac7da7e25306aa4b46c7213f04f2e48137a2b09995721d2bed29fcf3b499dbe655fac4e3bdd07233aba930c760b1338b098cde1f7ae35399d4626e93bb8be33fb)
(br 165
(pk 8 36 0x353b33ce7c519d8b0af9f31b44a4e01e77739e6e4f32d00867a7d073bc4a72e7418b699d6ba25c91ce121cbe4c0fd33900b248626f3bf18de64f89e9e134b5726641a9c1a2f78acde2f8e71d9597c1a162fa19ce4e062fe46d727964bbc567d74f1a14b2b732b68b54f67d441a77aec1f219c87f8b0acbe0200a9b18beadc19e47671a5f9d913e77169e64ee71329be84eb7c2d43af986b3b35ef37b890673fd5844d6776976c5b1d04e4059d876be2a38a59425acf8078a162def4b2ece50633d6753d8f1914c509d7ebd0ecfa2711acea79587623cd1f406859db16a7976292325c39c4674ffc3be8b3590251a789b34fa2b149389af79bfece792df4e2a7e9)
(br 109
(pk 5 14 0x27d068240b9d8b37ac986872fcccc62755c07)
(br 107
(pk 5 18 0x14a561131be334b31883273bf1580efb31a1c4e6f59)
(pk 9 30 0x3ccff3cc3f4d48a6c93e2d009c43125816960d570348c672cfbcfa596320bbc8e8cf83b24737131f746655c9c393111b74766312ae2ce255d066659f7905bc67bcd928ea92592dca1c22c9d8e7d3188d1d0f957a7b0974def3fb10796a7b7514e20c8e7ef59379320cf31daae958ffe0a96bab95867d4f5b16b3bbb3a8cf28fbbcde245730322ab59bf9e55d044c22cb486b3819daa97241f70cd3273d91c82a0c0131dc683137fbde433a98d65285344c4155cc6e99a5ac98ca47f132b02c367907562d10d479625154e7cfcafbb4eb16dee33804865d0fc71f471b9ae2b5167da65f5ac22c5a0121c16f4dd103c3f21814be4c83cf0206b9d5cebe795b411319b1f244162d2e8832f1648cc1aed419344b84433ccb6d9ea24af76846d36fb7a75e41e78f6898a60dc86f8702a6965aae1f8ce1b64932f7b0bb7cc7694dd7511da91161f81673c82e7baea52946358a432792b16faf8a15335c9f37c8a1dd14259ac2a97abfb0a72d08a57c16dd0a7cafe2319cbea2c1673572986968e2724f998b3a983095e4edef6142a9caafe7ff7e033e7a2ee8dca76d258ceae064aefd4f30c074398c4eb2bb)))))
(br 165
(br 120
(pk 8 23 0xfb9b142a6a4db7f47596bfa129d03f631ea31a6ddc070e13466e73927c63836bc23293b20c4b5287a6d24f858b4771dcb41c508597a2362c86848cc1b4c9bd26329fddf8a5d69b29df8b5cedb13711c89ac8ce3e2156e5ef1c5dd6d7dd343d682f6989b9978a9f954dbfb335cb388ea5a4250ec6037595829bf19bc698ea4dd6e76da59c4a67643b6dd6e706bcb9943a2b630669d218ee98a52efce277c660b6db9dd6c6262da85f439e1bf62b27349c94a1ceaeb73bbe3b15beaa2c6fa59a1774185cfb5f)
(br 126
(pk 7 21 0x21d0ffe8ea6ca4ee0307d8c17009c698a706eb058f56689c77f53dc6c8b8e02f2dfe5a31af80195a0907bb565dc8abfb6264b7897fec7743b1cfa179d8cf3aeb6a0d5a2d2b7c4e23e88d0ec60c94c6c4ef7e910666d2f13be5)
(br 132
(pk 6 25 0x8c935ff97a75df6adfb9cb29e434ba7bbcc159c738b07efae3985046c0603689308f345d7778bb4536479772b2fcc69b38aca5e9)
(br 102
(pk 8 41 0x29b9cc69b67cbe272e89fb886a45f33c01d11605614f4ef28e49cad49767f2790d01906515f98fdc5a269b138fc52a61714fc97cf163b22fe8a9bfe092f343ca1fbb259af159c67414d834ef3f83fa7866634d89cbb389d44de2bfca75958e43f0ab9fec20ca68f90ed8d0e9b1589cbe8d6010687eb233bed4ff30e097790c3f1de5a4f88b3cf9881e79f8877920ff9d4e89767dbccbb3ab08ab3467a6cf30d13f3ce7bdfb4a2233e7cf01acb3e8366c50cd067fd3135f97fde789de33d9ba4795d77)
(pk 9 35 0x2d05b449f55bbf2877a5ffd329fbc0a53b25951e73ff258406073d17fd30da289c1997e4f023516504fecb55b1c99474029f3fd94c6c73f9650d6ac96101a9fee14753ca40d653ffcc7947e5f57459a8a3338a6c5a27068fedead4be02496a5049706338157e030c0f91fc04bdd8bc70fdfec2efb909f96a6efb358406ee7f8f796bb415905c1a1f97c0200d3c994c5aa789df551687450fca2c99359dcac13d11786d0ebf31a0bdfa477c46c75a82a562da8832e7bacea33282cd01cb02e1e8f4e5c38acc6cdf725c529c19864b5f1392d65fea496f2ee4b29596156adaefa19358348ab3a443cb7d7b43f1f02bb2a3e4efb653cc626270fcacdde529b76bbff603e8316d167ca37e16ccc942c0f3de562ce1fb34c2983fa876b26afb9600e5f686868b0a9c47aada2d2913ab4e68aaa4fa19358343ff3)))))
(br 186
(br 120
(pk 9 28 0x17ca55a3b068dc5a77ca50456c77b89c31762dd4838d606feb5709f90ec9b75379078ebdd9c44626ad3aebf2915bb906ab8ecee33e59a955ce2635fa3275c36ad9756b0fb9c062633dcf568afb475ff1056b079a418acc45f1bb3529e4d9fd42b263b02b9c94c62d1b9755b7f97dcf0197f1680d36370dbbe508edcfcddd0ddd0bbb9cba6f01bfdcf0df88bf817746e2d0d97dfee7856e62902ba9da872f9c49cab80d29f706e4f1318eedbbda01e59877f8bbb1b1dc39e2679d57e7d96e90360a4af7ad58b388987c158ccc6310d9d414678ebbc6604e238d28ebdbd431c7166cc067105cc76a02a6c7fc85a33cbfab827c14393efb5f9b92bddfec7d087f583c15321e3035d7498b02b74520602bfa1bb887dcfed23260f30786907af57b8ebc6cf18dbeed750cf772fc7c1bc731f7a389d7c59bd838c7ed6f58b05eda1be91da07f6e419e1a5fa1243dd776712aea4ea4c9360a29310cf19b4bb9090cf7502292b00d8cddb52d40d055f9dfd43700d8db312bbbec664d8dab45620414d998b7d3)
(br 132
(pk 7 28 0x2fa55fb1d6b0d957260cfa2e5e27518e1d9a27fb41c316ea1d4896ce7de2cf102f47dc0bf69eee7b25fbb8bebf62d8e3b01c3e7773fde1482e6edfd5fc85b13254f9f60ba0cbf364d906a40c41a2ce2e78e25a1f515b50641a7ffcbf28b8279ff5a907ac9ffb33fc99e7de033b958abfde9)
(br 126
(pk 7 30 0x8359835ad37890db301b164add0557c19669efef73cf13110765cf8a73c45a0e929f7cb2f727388f7f26622e9c70175341bbe437bcbd285bb646282337589ce2c71b095ef06c763129dfb2a6567b9dfa6f78ace2c72519bb8362b2f930f15f3b8158b7bec89b4b1f6cd23bd3fb)
(br 90
(br 125
(pk 8 29 0x33e0bd45d5cbb0f9658c62bf39efb4c77532b38da8ad7e2f62c4ede94b3e3f8d5cf6680dd6ed56c5bf305f042dc1f325341c71dfea10c0666f3169d1c5ee72ed061f16cc08aa286042b0516835e6add5dd65ae321f291dc56ddb28376b90fab5a6ad1c9fd6b73ce62766bac05157d4bb77635018b6ed451b2aebf2631c54cfa916de6e795783455f3c40a3fa4c2dc18fed3298f976b3fe789c4fe80c565f390da2b16c775)
(pk 9 35 0xe1cf967e6311be873a876fa3d55517af3d99b37222cd023d4acd9ffafb0a13ee86f4ca600f07fedb29d5e6c2b825a936f3139d5cca886c565e5eb7483c290f5a17a0e2b314e92968a20d19eff5f2d60ccc2ddb49b2099a7cff2ebcd6b158ed644e2d1fd7f41d5a5acbd0ecd3a96699458c33b516d8552007a2be2f59dba2b5b49f20ffc5aad66b885fda14d17f933dcd9d95d99a83517726c9b633e93c0a8e3fe051ba2ee942393753e37485516b6e69d545b30a66e317ba6d28e3ba0c5dc8e24da108d761b2d09f29abb74e5a1078e9fbeb4dd157ada6153a8bb8a564527ca3b1c78c048691453576df02a0d36fbc51462d09cd3695b3316ad4f8ac4ae4363c6f5e2d8f81a3b3ea186643377dc560666bdcf7ab8b7060b60501a96681b4c86833abb9ba437f80d19054b41a2dbc5476cab8cc43db5f3c45b11910af72fb358bc6ec995fe8b6ca462a67bc148bda4506d5c53ed1bf3bf0de9a0bbb5101a359290e825d9e4fa2cc78dfdd7732cd1db0afa55ccc95771055d44c150c94d42e78a4b417fd66c39a37e1cd13fa7101928997ef5f577589f5a22ccbf3e3e8685f1401ecc18a53651b27f509389422790ddca251a6626394aaebe17))
(pk 8 32 0x29c77fad44f7ba997fa5efe797e165126a79b7c069b176bfab9dc68f6472ef7983fffb9d0e8a7751758d5bc65f219deb52981a7a725331e9337ccf305ec86652a64f20fef0601743eb01806b5bdc5b0a82b45ce3678fe1fc5627ad6037bbfa27abb3413d17729e92ae2bb30421dfbac67b0a7139789d5e65fff82fdbf65f6cc4e3b179498d640ab3b162f42ceb45285e2831bdfbdecd5acc2a0fdcb24f09fdf176062513db7cef958ef80b82a1cbc0b6318b662bb2de9df82b55f80dcf63d300a5e7d7589cc65f7bcd80a0bf69442ae72b3efbb58fe6178ace9bc49f46b5ade62ddf94ecbdc4bda17c1139da77e99590744155f5b7fc825172cd77de66301fd4597680ceb4dfe27bec4e63669166cfb83d206acbb5df7719f82b2ff51db1f)))))
(br 192
(pk 9 29 0x9c2bd99322f21c949f0dbb7bec76ebeacf8df3bc835f319988b5913a0e1ce0dda270bab84e7da513cc7337d4ea2f824135610cbdf1ab16eb1797ccdb34113ff1b331afbb5856e80d8565246e8545b76acad60b78beacfa0f573a8d494deee20d91f0cf6cef97d856106b6c0ade32180c5a1f13db324805f6635af3c4aef89fcc8320cbdb33186c4e7d78a1dbba46cceb6363b6c0a3330e69dd374a4342b2d1b7f75a06cd80da662135f3480aca03638309c13ecfa016ac6cf218db7f2f8b55a262b2aefea6c6294db6968e34b19a5dc9c650532d5c5a5f4db6d042cd21358dc4ed1fd36290d00cacb69befb1471f8eede31b5c6e8399ca8837ba5638d5e61f0c652334ac2b6ce2d99f42c1920c6cacd25f531c544ed344ff2502b995b4ee1fa8b1c0b6330d851687c762677cc45ed98d5a564922b6d89dbabb)
(br 189
(pk 9 34 0x20c05e99f52bac830dab9d44ef7b9e3ef7c7796898d43e068ffa50633168bc62710358c67a656f29a61de21b13bac5652ad67c05ef9dbe4e7153664dbdf5014e227b42d2ed17816943e825dffbccfbdb07d21a1dc595e62d2906976fb138ccc69689df3bedfba5155c5096df85e1cefc66d20313fb66862767d81de49f7f8ac7fa8df85633824fa92af07007a3e26185f0e15ee906759b1385765240d2d60c36ab823f1133a9a76652830cd07df2fec65e8ee1cf1273c5284f34a846777c62f2e7b29cd57cd15b276cc165240ab4e23b43aae2318968cd1f7c74ee99494ac0199897c99afaed2323694b91cf89f78b3b4ac0b9d86f828c45269723320ce26b8aced377e259afe9b3bc0ab52919e6b18a5ba877765fd9dc1d3b61d2076325f85984281b7f1f749a4a3da8e337cfbd997e0a0d80a1ac75709f33c9d395)
(pk 9 33 0xef284ed09118ac9f4b343945aef17d925283419029ee41523339ff678dacf7055f12d979b6cb2deff1cb3557594b343e91498c5edd198d8f3579b0e7a294c9d266c13920d5ce78286dbaf37f8ce98ab9ffde411bc2e1600de6ff02afa9b4e5034a75a497bc7f43a1b0297c5655d49efe651fa899d4c7ff6ddf89c530abbd072da77999325aec97df51de3fb9eea55dcda1391a8b61f79f7c6379653bcde1e56af5f5713ad4d8f5f57736387cf47cd37ad626eacc6bf0fcd08287c4d5af3cf39eb55fc67ee6e9e46605ab87c0626c5bde36693423f79734c1f87f42ed9c39b3dd21c95cf632fea48497f7f4e50edd6db9c1916c346e9ceaf1ac66d36f75ca6537ba32eb66942879b0cfb594c6dcf065d4dd00a665a9c73483c0560433f101716f78ee99cafdfe5a87ce6054c8b627df15bf60b38b667dd589938c63be0e0d3a89b42526f5f95))))))
(br 162
(br 207
(br 124
(pk 9 27 0x43867a2ab16d19033e9e4385a86b3fe896b521b4660c4af3658b1c8819677abaf83ed70c44b830ddb17e50d1d20d4895ae35eae2ecce648d8a7de1b405da21edefca25ad5c53fec272ed2edf783c4c9380ba75fc0b0173c9f17e5b35851b9ae2762c626a30b2def64ad6c2fa92b6e277d148c4c6a2b576862bb139cd31bd2ec2a6bd7d5671a9b0a6b8d7bf1b86d52fb1dd8ca7b520dec7dabbb4bfb69fd02a7a29473ca9e76b693e2d5fc6e8711816a4a236a66f5e58c31e175e0eeafde1a93816fa3afc58877e11b8cf7fdfae73c96e557dd33e39932cd4b771cee99ff2617920698558b016ae55fb4778a395d9fee31e46b2cbe8a5faed7f7af67be79536135c733522a52afda25fb3af3cb8c772d70a1c6d0285bc54aa675f64c2f5d6abf319ae97bd0d475f75c8a439d9a755c071b8c50f0655cb296befa614f5ef64aac3e156f5cf41a9ad4e52cfa75e1f9c60579fa9f6872edeb8d45ed39f56b1889decbf3432d4f1a915ddda509aefb13876c67d39efaa2b94648b4cb5abd121)
(br 166
(pk 8 28 0xd70dd6bdfc5567c627d16a88373eb7545cc1c8735f3589f77b0a73cb3792c634aa58d504837218e0e3a319bb20eb30cf6682b5c5389dae1fa545a3fa7ade3bdf4d1cd24e509ba1ce68a7735cc647548a19637d66a6cf8c6e79dd14ba5ba5d1838faa283e8483a598a8b0c5fd210eaf65d1df49a79e4ac38e7355989815ef1ce1411dda5bc9a39c4aa6f07438da43a92487d459fd61483cb20e6ed4477d3e2d4f374a2d727ce31b5ef378dda0a8b3facd6778666589aa78de83a7b2a08688da49c59994f10a58c4c6dd24a0410998bd83a0c2a9bc8153d7c6df0f19ae1f93209668cec7085ca9e67c260aad9d1cb71f71d9a8aed017de339071d4a39951fd4be7017078ef1b58531b4b1d244aa496e833fa41a553cff57)
(br 103
(br 170
(pk 6 16 0x10898dc6d5fcfaa44fcb10b48dc14d730a0b0109901b684af5d48f83e6f8272d0c76a5858470e311bec290c96ab293af1b4cc97a5c9571dace26b202baf615144b45eb968966ebb)
(br 200
(pk 8 22 0x19b5dba61afe051f54884532c199b9ae98bc3a77c8637e0a9e294852f446bf8df7ffae10e142f18d77ae4e73a1ccdf5d2c94e66f7d3c9bd2c9407a202ae852e4e7042c0555cbd6551db0a5d902b6a1d3202adc6b8ce3a20bfe5968a2214aa937ac9cc967d03b743316c75a4bd2dd8c31896544d45fea45ab6c184ec2a8b1c859a38667d477d70ce1c02939ae5e96fa1d41cb4f92cbd27db73ba89cada5d7fa3a6331)
(pk 9 25 0x87727f54f20d486b93a9e368baa50405e725658b6caa8998dcb6a040536789f19d165d8584d6823faca885968ed72965db9c7c521ce9f2753c2c0bab0da5aa2c3b7f4cd6a3b2a85505a16811c9fc276e8dcfaab02dbce362ccc969918dffb725aefbe0290e532b1d073df27cbb0b1311a1c66863bea56d62d2cc6ec5a6dd97545ce3b1fc4619ee9955f4041b4167640a1219c3b1651419dc4c73650c46290da408587f72c67faf4778cce5f4ff05b424f877091fc4c7d232045504e67adc5991d49c465e9034f13ebb0e4812f49d2a5beb92c77c111a8881a798cc403902430d74f9dc0befb8b9937fa2c7791d80e778dd7f43976da1b54938524ea25a5ac875d77c992c8c968e9c90f740135c9f5e9e4264a72e04635bd5cb22673390f804bfd3cc45296630596b6d015ca12a1ac1face543121814e70643a9e05684bd55402825b9de4f89f43a0a9f5cd241439aef5c9542a82cefa90550d67720e88d9e29012f401b68963a4b55aae0fe8b9333be1e34a83ff255c146772c226476c904c40fdb49f19bd75b9a5446706475bcb2434ce0f21)))
(pk 9 22 0x56d6d35c6bbe9ddd446311f57c33dd3ff3e793518cb4b7d44513e917043b67d4453eae5a41f2c72954909809caaf043156d7d6b25ae8ba992593233d3d7afcf3d7e71cbd8266ae2a426ebe84982f5f34824a7226ea00fbc5f20faede1c757335dd0f2a0deae1989d750eb35ba2ef692efc5db58bb9ac1897e5a8c18be1399b35b759b6a5f97efe55c5fb53dafc5504efe18ae9ee547d43266bdb9e6f452899e5d28f689fae3619f16d0cde7dc70f98ee5673ab25846a8a832d6abbb59fb2287d773fbe77c1f751d6559af79324aa245f3fe209b443ab48511df5ddef7afd8531b9ced21b7659ebb78e775134736b0a899673e7d17eaeddef84d5f9f572f63bb9e454f4df2c66b577d8e051319b2d6d76acad6ae251f96ae773cea9922bd87d92425f83f4f953fd57016aa725565b0a0aa494752a9f10e1c8e9094f55ce52a866c707c5a9))))
(br 218
(br 124
(pk 8 28 0x1d8b32ff5f087eaed78a9902a1aceb8c9ebbdb7415443440fc1f7d65571eb8c70f449a0160c95767f86fbfe8f3cff375ff86da2712a0d6a33bbe5d8dca4e263139f5eb83fa13af6f5cf4300f90c18b590842e626902eb96415da94f6ab8323aec5ffb7a7ff7e584fa7a3f0f0ff8c8ffbcff2af0bec67c1e2ec05c91b0762101c6e53067aee27d398c585319bd050ec42a6b36aed6ea1d6e8b56a7633d192dc62ed028dda0cf7a65ead6cd28bd8bffe0afbddf0cf16e1f2c2f8ceef8846660d6d615daa701cbd398c5ba2a9d633c733188d7d8b10afc863153b0bb710f2cbe4e20ced2ceba32cd641a843bcf8769aca3ccb097ab5b34bf99e6189ddf2dc9a3dc844e8326b20df43653878fe26855dfabf9)
(br 166
(pk 7 18 0x87743da518c6bf390c76561c5acfa997c4b455728b1f86e2596753bc36053e959f390798bb0afe92b0f0150f1fd6fc24aa4810c1a9c67379072b0e3196a08d7dd1892a4e66b5f0955ae2a8426ed8b1f20815cfdf)
(br 103
(pk 8 24 0x2190f1f0ab0ee72ec813bcd7188685bb7ec25a409bddf3be62e24a999ba77dc46e7541843eb87e9f3d73d7717d37487373e8286edba7d41c23311fc0e16febb74fac31ce37d7e6f1b4dc9f555a47ab9db78711ada31bead47d7f52165b0a03b74ef258da6353d6d451b3c86ab51331886e425f462e2764b13e83a9e714855a94f849d876070da3238a59af6d0864b4fadbebe6b0ee7d83a88b4956b573d707e592aec9ca780843f5c2a8dcfa4b1bd4401ff181c9613a99a95ef13e8398cc1237668e8e80447ce77f5c87d9389d87d8c805df0dafe8ae739c16ae73da98eab9c4ab817c96adeff0ed2ca95721bd7ed25aad0633b0b1d1d20ef4311f5b5140263378c7cec1e18a190a9)
(br 187
(pk 8 27 0x607bd7872fa2815b32b580e485332573c19062d7d78ebaf6144eed087a0cdf0eed7520feb67288beebadf21f9a24affba109257e7143d6d41d5775b9cb7cb41350f752f9fd53ad4662724b755733273885eccd6e8b659849f61545a19445a08eafbab5065148a8776a552fd72087eeb5f12aae8655a5909ec21d12db5764bb8f31d76a556b0a9ec42ea3a85b2bdfc71ce49188b60182b53a862be6ed663fb64b5591fa0c211f085bc6fc932507d70cd07df2cbd9da96efca985052a4e3617deba42a573815bd639ed6d0d84dff73cc96f5ac5be018220c5ef9c5c7127d458dda0eef8165d5c0aa3bfe82efad654cd2df772ac7e797fa8a42a48214a3177ca28acd5ac0279ab8ccee84afe7783275614b3df82b69ec92878b)
(pk 8 25 0x41dd0eebeb5424bd02d3cef1b9ae4aa69ef8be4a78b24857f35c6e2731bfd59d5c630f814fa33952ae9209e9e0367218bed7a08bf0f6684ea7fae01efe2f918beef64b0a20f0e23bf10cd75399896bec6135fae83a5476e230af99f829510b9e3fafe6baf4e7493d761883eba844aacb25cc986bfa0e3f96f87ec280e9f35d9f1098c776d29d2ccaa870389c3f3bcd713eb7df41fbc93e75c3d4fba0bb4396118852a879fd759774f22b89243b55c9ccffae5bee30b4e1dcb2f97a6191442f5cc33888e9e29e015f77807509ae2556383)))))
(br 229
(br 175
(pk 9 26 0x4abd2eeaa35ea79196f886ee3a924144a7bbbd9cab90d64ea87a8be80a5dbdc6c4577555643f3ddf6d4a07c1876252899a544d74b22a8796a364660c338a2ecb5fc5bfdf174d7b62e0ba2957fac8549473a13ddc67fe3822e3b5619e486d6f1373a5bbfeb894669655f1d6b67522fffef5ddf41aca1e21204bd056ae37aaf6a795da0f39e4b219daceef807edc960871ce7da92fca9ec25ab7bbe6de1e39b252010392fd716b1a9cd0a9f0f39884c1f4f4500afc8ac61b5fd7a52e643f92bebb5e4ada907dd1fe16bb5390f7ba576e2318d2472773306683af4368b31196e535716f8ea7616a91ea3922c95330ee9e0b6123e206fe7bedc39599e87d4f3faef2cac8e854c6dd439022069ea74b5fc835e8adef02846eb23b4ea79195241be87f5728ae9cca08d59fef9462840eea9e418aa561e43dbc83a9e053fb84accabb902a1e4c43e0a28558eb54b3538cce6c592a892ae55777fb06a4a056f5e4d0fae16b52047759962588c0729159dd8743561cb0bce8497fc968c88cb27687a729c36259ee2c0b0125fd87743bf10c563b11bfce68a771b4969e15a0c950e8c8ec9ad4f00f0da2edc29e76bfa12e64fbeb8052cbb21e0ff3)
(br 199
(br 140
(pk 9 24 0x27a4182ba80b4c0db7a0f49a4d2b57b43251d47c7d09edc1f5d94c3c39bda1e43dd41fd23acf5064ae475235b9264fa878e54f4a0c2b264b2a1f5d637573079146fcc130dadd572e94eee528a0dc6b06f745bcc9a40734ba9763bf99957eca45a3a8292e986387a576e516664a43da4e67b5388d5779c18367bddeeceb78b6e4ad25d1de79bdfae535e8ebf634bd7caafa4f4d4f5ccc752b73d831c5cddeb8b4c6d0a81edd2cefa526ba9e3eb5e5e958a85630e9b4baa0d2c83c370f21aca2b75577992c6a83503c8cd0d54755229038eb4e55ccce65ec83b74a5e6dea12237d8c94c684bd752dc0b37cd7b991a95bd74b1f40e4f83ac1cdd4587d0901da12044697f64b02df487ba6ea0ed730a6bd3f3887b9029d56a79f31df098748fb92824a3910fb39be4c7afe687a1836e62194bddce95136492b7877c3c46525b8dfeb9dc674c265ceae3cc81ef74aaae399170d957c920c3c375d92aabd31ef3437d307f51f7b710e0e7a3a54553976d2284fbeb886ab9d94583f726619ae8c67aeea79a925a61d5068adbb1aacef3817325d1a96d1)
(br 165
(pk 9 27 0x1b71bdfcf58c16ed39eb37325d1fd8e4f4eca2deee7c92ff161daf5d4831dd114bbd4e4f91d029eccc630a506c7a12f46a4fa9d7e513319578b9aff10cd25c852c6c71696d2b4b37697605f8924bd1bb62c76371f1d68c93e96684828ec2b1f539774f0674472c637c4d2ccbb204bd78afd0ccd2f4ba3b78976966fb960ee9cc62b2f507e614c1c6ed555fd4509798fec597a4f9dea74b21be80fd8d487c6ede2849023b53ca782fccf34327cfb374b3cd7641bcdbdbf2ce4fbeda5071641df43bc700b72f364d9c6d4137899586f2b5390cdb9dfcc264ff382afdaaa6f90f692096f4bb6390f7b1be43cd016fa3361ea2a481554bb27de637f516ae5b72c96883508ff1d0f8e50c054f886559ddf9764256d7713e63f30ecbba787f186bd27d4f62c0bb68dcbb78958ea36199cd5484a0ef793ef31fcef1341bed3)
(pk 8 30 0x16863039026b8cd3d258cc765d455b5da4b72a4d3ba16caad2b2c277530dbb42dcc949ae5d8dd8157f53cac29f06162b823ea7d8b63904fbf61b5066b8f8563a9566e7719911b342cef7d80edd20f2d066b82b8386f7f19a902ae84655fb1594a1e36797aeee0ebf9de376057d29856163f2a3ea58afcc75b4856bb41c3def63a092a552d5527c53d8c8df6124acb741c1cdf18cfa41d4975a57f18d764911898fe042e0b758b6393e8620e8da408ec6605958551be79d3c83a1ea487aecfea71ccb2aa093f070af423f8ccbcc87be90743d0c6ecb21dfc5e9146f2dae5379c188cc1a599d4574e218874c566641c9f53975551597aeb2d0985b2da123294d73ea9bf)))
(br 191
(pk 9 27 0xed315973cdec2418a29ff5b4efb993e7b17a96d76dc35f33bedbb0c40e60f31b352cdbb770d7158eec699290dbf7d14bf4369159dc45c13fdae35fccc72c235bd30b41677318aca4d75b65473cf6950aaff7fee4b49259904cc95eddb9db75a98663614a5f44f8566dd9034d4f6151d5fcbb2fd0c0237732d30f21e964a83f64b062f32efcef99a9cc61b772d4f1b9e495075a99ca8dbb8784f99a1277ab601ed2c298ca176ed9a430b51b950a98684b0b4cdbc3cd20753be883a3ae4817bcd1c0a2d53c99255fd7324aa1f7996ff635c5be1fb346e1f00be802993af1d9b7635c2b7f12f98fa6a59c55259f6fc726bcb435fcd0c4aef16e5fcba64231a0e1bdf90d0f49f13cc26396bf7ca4fa0ac3cf3fb3bedec95a928f7e4ff3dfb816efbec624aa721f38a57f27d2446b6dd897ef7e4bfb35cb71263a7b932172a29e8795a9c946652f77d9a92d573e8b7ded0f0d4df1cb5c94972a6553e943a475e974c7379aaf9a35ee74f56e695fa9d0c84fe04fe845c649554e7d0da9902c04ab94a1842956a3bb374c1fa896c682431f646fa2d5fc92a718d1)
(br 187
(pk 8 26 0x598dfe6bb1c72b2837fdf90c16a7a54ef3d763cd133da1e43d425d1fdab9694ff635e2596251fe5bebba896ae8a772b1aefa412fd29890f41fd42bed1f57eed1f60c3e779ae012190f4a86d06684abc1c865fc64fb2c2c1d958c0b18777eadbbe26475dde6c716fae55ddf310043f9f5c92a2ffd32aea6b36a4b533e9193135eaa1c8508ffbdabbfe994d2a2a7a7b3b998952cb53341530648368492eb1992196652c9edfd553efae1ea63a9cef9c0b1eaa07f6ec3079dfae776152c337b9ded54d5773a84508d9dbb0cc2c41c9a96a78540243f5d4f1903767650afe2683f33f5d17359e5043f1aa1231cb53f689695550643668ee64fea0bec63f5cb47aec70f18d1)
(pk 8 30 0x3a9a4752b4b32197626b190c6f86e16e094b485134dbb1bb7bb1bfd2bb736e07176967f505097fa599437f0df0abf0b4377541935a890c074f83aa09359585a12e64fe8fe435101e0e26b0129bbc6f1a63a83424072197616014ba78567a80f9d5151ad7f6bc2ddd552994f0b2dda55553fa010aac293ebfb99232fed736e7aedb89f960658da688c7cc92dd443e71c0c122dfa55df25959e6bd1b9ae77d38a7455727d5575b358acee9500e21e0f4abddfe77555d54f0ff4e6619a8afd4f538ac212d31)))))
(br 86
(br 240
(pk 9 26 0x107962042c0fedae5df1fd210de3a4b0509f0a26582472d70fe92a9cb6ef7ada1fb4283a6952f46e512580a99684b7c8615a65ba55067b0b11b3e9f1050e9c219afee02059a3a3a31945a183b83cb0da638ea5501d25db451663475c92ab993eacec124c5c1558c6d4102e844aa19953721b5ed6d4f4fea5442abacc6ed9ace46bdfd7f032d443f24945beb99684954f5d0c833d0aa9f0faef80b4d574a98e5e2c7aec6020da4e7d6bbfc4fa3aff3de5506abb258577c174e21a992abfc9f76b9977d6a8268ec29fd424d7168870710e7d485321966202d2d0d7c5f39732311bb0abf814727ae5fa2c18a0a7c6ec4759a9cb4a67d558fc41c7e9551d083070359fd96376a71b93e6f90f0d1eb33921e6e8b955e4be3760541872fe1bb0b394f4e322c5f010ea7d878eb640b37c0b734c5cb7343a446015392b2c1da04a4732eba111a9c75372f402e58c522f4df256859f4aa5b5cac830954acaa2d87205854567d4d571343e3a98ba88ea257d342c640837756b8d492e4727353a7ad295ef97c5b656589f2068b132acce5052a3697d45bde40a62e3763b7dfdfb)
(br 251
(br 140
(pk 8 20 0x4386fdfc27332836e85e9583f4aba80a991f4bd6859a5b8161c53062943838073b1d4b435312fa8b13d725172a0d929387d436689e08a5bc2def92a4321ee6ce2f886a6c8a2878b3ec830f2b0af4856525fc70ac87b42e46cf14a1a0e98dd52fb7f45f67d4cc659a69c2040737b2699aef706ed7207ec62cf8e57c5eee98efb7d2dc552dd85645aa2d9f1dbe1f1be6ddada376372f9d4ac40d390752c62901)
(pk 8 25 0xfba75e544398e0ea463e78e3ef4b3377be15443fea41dd5f4dda76558713a1268e8e87c6e7f49f5386fb5c0b35be5615907752d3de881c7fc730e84ad57a9398d8f0739b4d3254c4014872c957237e0e7f42ac13be095d6545a4972f78e6b31334c7f608e6887d4e0fcbfb14853053fb2cbb271d8076ba3a3abe8c63e4b315137614a5486efbea12408b54cd72ed4f061898df64a83593da8e7c96633ec8b4388d1d3e8bb8300eff7120ae92aa241e4571c721df7671fd1f8df0947305ef790f9fd964aa8711855474ac01ca131cb3765552d8e37d0d4ebe2589a2d15c1c9643304b4adac65337d9ac5383aed56439bb14b1d7c3ea91d88c551b8a5fd1fd34c752ccd1d4c6ec2a98c3e5eb35fd813d3b6b4aaa9ea08b4be8153fae2f94b75a46ed049f614d701))
(br 273
(br 166
(pk 7 17 0x391e06584f0741055051c97fd710fa1524b7d2da6e029bb1ae3730dba5f1392cdd8f9a1a2c376851d0fbfa3ae1eef89b09c8d494921fc2a04d71bb6e82d09f544461543f1fd41390add4d74b839074248147447eb813d172cb506618474e9f)
(br 173
(pk 7 20 0x1ba424feaff7f614c2f327f52ccb4811af314a8df10f3c0b96857f1ea050feecb04d0bbabd054a5ba4fd387d6dc95d24a8a839557f16c38bd2db0e7d24bbedd254c4dc212d78365e8df87259db3e1637f5c021ea752494b742a9af6dcb2aba54babfb74e6549d42ac1c3f4388c97eb92a8057c1ecb4a59549561d0917ab6afefa3100b0a3ef32275380fbab9966e9bb18391fee804a4ead7)
(pk 9 30 0xcaa8ea7d7f871b89a60973c21631d4b43b40a08047b21f6b452ff45571d775218eb6d7bc7d4c9b75be3896b48ea03ebad475211c7857afa63e9b87d3d7754faae879a4dd6a49823896faae592543631ebd34d64e41ca63bf5d6a213048cf1359ac1dfaec6cf8060c871c4b6c74ebce35aaacbae7b0a371c60e0f8fa86c74d9f00b994123084d2e7a7cf6abe38fa7136ec9ad0638db7be21e27a6eb77f742d55df541ca8270b6b97c3dbf7f0599358ec954a17af30d575ac03c9dba8488c6189ad0b899ad450e77c772ca131c85bafa10aadec28421c1fd71a9392ed64aae796d712e88c4d248c3285cf64b74ba8488c4d34724bfad0a0ccc84d2ff32284a65a7f44d2553888d9f30d0e6e25418b46ec713dfaeed3af199732439bad4931d0a6bfbea8cb3da3aed1bad4874a6ef322d199c28160219e30ced7f11a12dd2549dcc8dc0b6ebe9074aa21b891d376c286ec84d0db402c609eda332d092b5d4842a6bf97cc40b514ba7)))
(br 140
(pk 8 26 0x1f02859ae13eebd71192cfa6bc38a742139b42b5d0cefc18a486c618c9cfa2abb5072511a925db44f8a8c66656a21d93df424a98fd718f49076b8fa00f52f6e46ba5d38c6be13adc9683e2c527bc720d6736f87d92c27bca9aeb2c7699e8a4c40fd64942ca705a1e546842cd4b734a09bb07da2d2c458dd89707d085d660aa96c62f8c50e1f9be391b93efe8839bed72b06dd8fcbed096e0541c1c4ac1c0d72c7f03076321e8bfb016a49f18b758b63b496e2b7327d01)
(br 165
(pk 8 22 0x1af5a8edf4bb66b1b4a121cb69804ad9e1dd3a286bc83cba60588621cb4fa84bd56f8174e0292d3f5627cda27d358eac653012702d060da1630e0f4c7972e2531540236319b8479f2f98e0f0713d125c18fa2a9a1ab3d8412c71d009e5c482de5141a53dd7c82738e4bff342839ef243ed3ef8924c7b0aca8c74ea4232994c1c2df3d4ad9e8eb358dd8144e3b4b17d83a16059b9074f8df009582b139865f2dc6fb497b074b1dbe49347411bb0fb35a8b7bc9ffb)
(pk 9 30 0x2dae221df5feb6a95a8e23e8dd4a1deeb527255ec6eb18df41168a42da2e595856b71ba4e4395b0a2b9ea2923194c18157d118da82cd31a542b30cb46e684bd871f4560721d0d4496150daea230561dcf6483f0495e487b18e42a874c2bc709f2b3b1df75e120d8ae1d6b53879f4a7df6eb25851443ab92b1dcf09cd59f09b454895277121e5dbcbd8ef95d3836b70ebbe9493e5d9ec83cb53c18580a0fc3e37d6d01c9c872b14e7cd0bfa590ac350fc1879ecefe91302e556b599a6889707831f50cdd84e520277dbaa66213886a5a1a2cc123b17562e07c0a1296cf1b3c76fb82483b6ed0e759be15e84f29ea1d59e55101d06b3fa1f9601f3592c5756411548320e16f790c3ebb1a1134a829bb0872f164ba70072d85500f15850639a5710ccb99684fa2b010e2cd6e3dbaf83f0dd83c6ed4f2a6b8d4928320f05ef5161f4bfb))))))
(br 75
(br 240
(pk 9 23 0x3a8ac0236aaa7241c2137a6964329dfc109b96872376d7cd616899ee9e13e6feb85613fe46a77b7ab6b976eca2a13d8590f51134553c5bee7da8f98f2fa262dd5c213eb3e73650f45768551fcfb0483998677e2999aafdf2294dcfae3afd676f982d755976a2bae7a27cde72edad8f26f61a61655c4c2795fa84226f65abaca6338bf23139a89fae1396c33ab8864961eda2a43e85856f35fa909d7e6bbb5a4926321ff67d4a9ee530613f95ab91034f1021bb9512192b071627cfa277da0deb9aec28d658864b2d25c1c517076320e632b1b4ef204bd0ae9e5fb5c1ad17bc4de4e69543c03d6b2aabd233a452baf13eb249c8453527d5ab4842c64bf3058ac6751ab905923fa428a2b5302b49ed2af2deb1696aba3a670e3a8eb4d763adf70f455a89aca8aae1abcad4e636affe6e640b43259cb12abbcfa327d720d074c98213988ac2b1990b4b5251db84ebb5f)
(br 262
(br 140
(pk 8 22 0x1073edf57e4f8662b7d98d56f3373bc155a179d3d9a1b9b5550ac8248e82da383fd09f65a4ba78043e53fcc3305df96437f5f4cf34325d57747d2fe5fb90e79df90cc6aa9f5ae64faf6dcf616eec2d838b67d17b0e137780ba6b7d44a66642d0587fee2885957eff986d0dd3e2d1af8707f5530cfbf630fba98dfd707372eaa2dd798b65bb1939cca0e630fc3e13a1a9e3763326eb0cbd4aa0cc443f9bdc3f4a80466db89c2743513a9f4dbc1c23fb3ccda1377af9577d4279f2fb24ba649392e092fb58419913cb466996b44967b8a5316a1d7e6e5ab260c4f8fe53eacfa477ec7f6587fab8da6630d14153418f792154579a5bb5ef77c7d27eba9)
(br 158
(pk 7 26 0x1baaa8c446439baae5549cbe5fb9b3e390fdefb59e4cede9c6591f5aa8b1c1503b4897640a59bf19c0738cb7a655ace490f25f926397ae5ea0e5f31c0fcf09c626345531b43f38d7fe611afc667153d07131bbde0cb3df)
(pk 9 30 0x9ee1419fd73d04e6268a7b20ec9ebda9bba5e6db9ee19f75e2465d54d85045eaf86a20794dd78b6837bd11e053d6df1b4e629d1b50cf7a2fa0ff643fb4a21be14b1b76e61d25f9ecf3ebe39066e8b5ec144b83bd726684f5e5a0e3122afa0c0702ad4342b49ae6dfb211b6e334186eacc04bb768335ec5e902ca851f5cf5c0af601f221bdd4dbd76c3ca27b2d31ed443249f58e7518ad4663515c13776e73f48e67b6f5dadbca84e956ddba071ed0f060ce88ad2ab2dbaf8bf964394273839ae0118ad5a49a0e9eb97f2cc2b576baf6dc75e2abec6df3b2f471d8b8d9ee642a12fcfaf7e01e5b5f4bd18bec0721cacc307fba632afcc458430b291fcc3138a5eea633c3ff5c5a7d4b605ede1eb5a29f7a44fc1843b2335f09cbf4fca886d7cd6e439ac83fdd6972352dd064abbb695978b3506c97512a26e507479a68ad267b3fdf255045a2d89c334abe886f2be5fa08055f953880486e631df4ce4adea415b97fe62f8b76433c917c024c05133b59ad9545b38d7a926584c7ec902c9c673eb7b0f2580b0f0653465da26b5b25062df7c71318cd062d6397cfe0ada90f4a9244e0bd357)))
(br 175
(pk 6 22 0xfae1554a70bdc524603d120749a598df3d72d39f8e873d701ea7955f31776b592cc521e5615b988121b79e44e5411a8b2ec13c999c1d13a2d546f8078720ee65d92fcc965757)
(br 191
(pk 8 22 0x2dc932a7f50ed2db85545099a39fd1959199a4b6b99edee4d4cabdab6ed24075d73dfbb1577240bac5426781264677bcf32a3a3fbb4c3cf76f3b5a4de73b28b070df0f2dde46a49c27bbae88c6bb2d4ab934561718331aa8c3f242d4ac1148ad9ac53335e8a5f4f676d11fd8514e5aec7d15423433acfaaaafe4338e9177e675edefc525f91b6eb53d866bbcf9df4569798ed2b879dd9e7acfb5733ea482a116a72f2eb15378fb85928a3f2ae8a55cb688fa528603957133da1ec2a2d21be267d509b703a090e8653f5254a5e79a31a5a0847f6cd4390c43168cca925bbc235bd321)
(pk 9 30 0x3d716fd54cd19eeecea8eafcccfa393fb071bb1ebf6a790ced3ea91076fea625a9bf259bb4ef20e8e6997beb94f5fc746f84383b19ebf980f0e1198833d439f298e52d49076321e9e7afee41dfd67c9f7d957464c4076dcb45f8ccc6e649f189180e01e8e9dea7e6b0cc3143c1ddf614877d19ebf8631d66b2f54f7d8a58c872d798fa07732d2db8aa118b4c6bb21d4f68462508b4527d83b3ec30cc04fa97a7d73203afe1beea1bf072b678cf30759f30d2cb7c8741d9f55c9f2ece60397adb969582b18c1cfacd62930746f998cf6ddae5323aa1087d717b4f614a60728f6ec732a7aecaa530e43c991ccaac8de459ed1401f5700d6e6890efa3886f81adcace55298fa50b9ab34f7643ceab24938a8e183866f5d7673da452f5e9976a794e3aeedf53afdf20e877db0a5be039de52ef8dd57bf8fa1f975ebb6eabbbe2eeff9ac9ca23a86f0e27fd7a0c2b4c27f7085b777d0607732139cfd8b449232998b3e81)))))
(br 64
(br 251
(br 175
(pk 7 20 0x11744ee874187e7601e37c7f2056bff20e54f7acddf1ff471d6728906ef31a5a2bbff6517300f0f10dba01119ba8110d4f98a2a4e64b7ed64d6dd1d9686637d0efb4aae9e74e4125c1c4ebfa1ea711a1c02334747f2b)
(pk 9 28 0x20d2a827b39bfcfb7d8720e3335d86d27101c6b9587aef70e79c189a963376a55497f64207d727cfa2b009de79b5c66718790f27325058b257fad487e7d658e75df67b2dc09e1f0741f71d78a3ae1fa42d7312ae487f5902210afd1c2aee0a82aeb9dc9252eecfa4373c0797f0ae6887b9ecd153b96eb2d2c77b9cd14ef74398e4ad0f2916b3486f3dd5afbe55c3a5f99eda46641973d2aefa0ec58ccfae38c495fb0afd7389f5f71ebfd506a4c313bb7673c63efbcdfeb23da1e1ebff322d50853fecf884ba292ec3c19a0ec26bc3dda772b5ad6a733cc512ad5eb9489c67b16f618ce4eef2830f7f9cc5ac7255098be788677259af0e0729e0c6f6121ddfec2b35c666f3ae82fb539858338b9fa4ed59d8b41bdcde15faf642b0b40efb53f7dd42d8cdb716ff575b49eef3e78c4e79383ff60fe5550c6ef3424e3eb84306c5b4b75ccc6446549bbcf01e4190e087aee43ec2bfa0a85a4ebfac3c73feb8e2931969f6433ef1d748a108645abf97462c703d1))
(pk 9 27 0x19545090dd48e98b156a52efcd787142c30088641879998c2141455927f721d02084f1798797ffe0fe54c67d467a290217ee28b1fa588bb6e6b14e7c14a0d85509de60e96f8df455fd4e29109c804ed2ced41b0a8ea1fb80797483c4322e892c9620ec64287aaa82ff4abbe4f8c463013427b616fd492fc4812d0b59ae7a8b4bdedead44b0682718842a8f1894d58410bd9dc159f77fec37d38b52efcef3e9ae63198856a3abd8f7f573d48a60da43331935b9eb597a6040adb9030f188b3ee4e617c47ae836f56acd109bc0ac30ee7fd8a7be3a85d9cf7685b32e64e442bf16b6e271bebf8da05805de632dc814b39a1c77d397abe19aec0518e8b20ebfcaa0dcdf199af1d0dfc58c643d48a65a9df6232d21e476ce7cff691cc38151d25614121dddf50b52c8b257ed422960e91d5be41259a09772c5fdd4fe492f57c3a9d88c5a02564397e0b1b4bf9744c29921fde25f1614a2c28cea71bb25848431fae0a02947d715c3c877afda4387ed71ef9663b53ea63256186bc3a2945c9293887a0c5a4fb0abf3eb8254eb5bed2c95161cfabbbb76eef92145a1688d02730b61d4e68e25368aafaebd1fc87fb7fafc0b015f17c8785902bbf3))
(br 175
(pk 6 16 0x75f5c83f321d4ae1c84e84e656f8a4fea7009eb95552a7779ccbd7f33d7430df6321cbd4850b0ef5251fb7d1d44cadd117bf65daae4e05beba9d5b2ed123)
(pk 9 29 0x37baa84dc1bd305b2cac2bfb73cf6ab8432d31419ae107ff7510aae6bb3ecd77e630dd4ccc37a842d4803c7561edc1cd352337daaed28b3614ef35c635514caca7eb89c661b98afd6f8a6a61229614532e9c43c4dcf9184efa3af88660b45554d74b53d5766b7b9071b842f70079e4e109982d0f29c18f5c9fcc2de642dfb02d8c832abebbea902721abd3d10eb4e5429cb4638d6424fbde837d8fb834b7d0b6ce7dc11dae654bf3ed31f42cdb8432e1e7d80b4cccecf1994efaa60bf71efccd03c4e25d310cd1c26b1a9343f631db4a7a7ca7c24726e318aa1ba04953d9992c16fa7dacd385b4869ae8212ed13ee1e648af5fae3c4d77241cb43a9bd66a62ce6ea735d021be5bbd721254f5dcfd405a78e5f5e6570e10a91ab0a63393705a2807a5998631143551d7359ebe7c4d1d79929be916ce37b0a0d15a7ecf5fcc878a9eb9329c25da7af4ef1ef843dd46ef329f072718a9de8e3fafd16620c0583f7637c8610dd49dcf335f7d7eb76539662858252143dc3cac7553c6eeb0ab0c7776d27cfa3753b9e5b9ecdeeb0b1077559ccf299ea0eb03a26abafe1ca7d39ec625a43f9911b3ebd))))))))
(br 177
(br 126
(br 166
(pk 8 22 0xa7a0fd6270e52178ce1e96272500d8699192685ef64f654a64beb509ef4a868a663956111975ebc731b0a580e0562c7780f7bc83beaf780e41d359de961a77f99036b4ba66f5e9257dcd21ebeba0ee78cf19c3c268393cd8959b26e1ef151dd20d7c6120e6fa4a4467bd1284be00ee8cd83ca983e1e3334b1837056552f98d07519619aeba4676f46af7b1d6a5bb9e7b6ebdd952a265e97e6c84260129817b503411981a420fc4feba9e0abc46787e530e9ec956cc3303509e33d2547dba7bd1087092ad336515fdb)
(br 173
(pk 7 22 0x10655dfa6962fe2e87804e2536329d78c209a63338bbe04ed07299cfdf31b5ed99b6527f1482eb766939e9fd46142e7f5b634216c64f907271c4c67f1990f036ce1c87b9f74efd3c5b5b3198fe636d9ebd38719e7aed7b744d18c66f5c94026ba594bdc861d2593)
(br 187
(pk 8 27 0x510be1d06ca0fc0b0521e067794773b0bfe335a92a88fef5d2a77b6dbd9601b1d328acf3d32928ff60ed31f0cd736bfb9e994cbcb767b6b82fa6337114c0ad78cd3d4da3209b67cd65bb3dab6b58b6b7c030be8f58e7d329e696f89d8b6152c87d0a84eb3d74dff8980ceb5187834a667fd46d998670f5135ce2c2b9d0c3302badcec2f788504067b254c695471c332ebd74b5f10f5fc8efaf456b66ace15b1ff5c6e1b9799ae243c0e6b867dae994ca79adb7aef7868b2ea9513ef8ef87e8b01945e14ef4771677d7c2e558958d2d4fba26fd73fe897c0721835df6e9fe4e6ea7def73b6d4e336101)
(br 208
(pk 8 21 0x961a3b4b32f5927b6159a1543c2ff0ff76ce1d5a34ecf743bf8eeadd53a1e020fec2679443bac19b3b277ccb85059785e17cb28406dd30e963806055161739d2804966634999c4160ba1d78bdd2de433ff3f9fe27264d8ec3f99ca9a58b43c5e0538b744c024aa39eb80a43276953c94d700d9a605cf253330fbde7173cab0add7d442eb64b08050bb74e2a764bde824c9653d22a7b59db0e20bd329a50fe02d98b673e902db3c70990bed876f5fac41fae6663eed1)
(pk 9 30 0x13fae20e16171c6d427fe7882f2c95c72d5cf0e35ec09cedb21a1d3266b4a438aa335c3e2c51c5e41e1cec7101095872552844d6146ea38fe0160f219c46ecd705877cec6dd36d1d3fa6b85541c4d43c5e838748c9988c855062f3bbc589c679079efe226ab79e2fdfd0e7bdac2f6d65f73dd426a38e6db2ae90ec773c33dd506a3a4c7195d74a1e2f5941f7cc71772cd80be2de402331fcc625138f5c234e6b2f39d2ec850f7dce762ff2daf0cd6b927f9326c150587a8937ee6925c3fc4e2e611ff35899c42a286898e324dee9a44b2f87615a135d4f1fcd216a283b747669630beaa26ff43c9402a381683b621f660b19a0e63389af951fd065075fe1da60703fe7d2d9b0b163b64b6c6983059d6c4d8e05e896daabfd048362cccdb19ca8a130d7f9b0bc0b61afed9939064331e14ef83241f76a2956dc382f0bf5e98b67382e539b6da558e41e120f34c72121c6181c7f6145e02d900b6601d8d05854fdf751df01d374d4774b5af867bea3b6eaca0fde1aeb)))))
(br 132
(pk 9 26 0x39dfb49ec056f5ce4cc3cab8dd9b1992fdbc84d57c59cfd241aae03130643443d5dcc87ff0a6ffdc29bf27dce73c721ee739eaeb595fd4337da9e7790dfe4f8fee72dc4e4a7341ca66aae73069d7f67790db37393f2a15a9e7da7eb44afb0ac9d6a03690b887f94aad4e6d21f8dc2b2ffa56a4ac9152598dd864b0b90e0b9383204f0e6ce0e332bad16b2b05d7f508d2370e8ddfe4a271d94251e59b9d9a737bab57fc720eef31643dba4ab93721dded098cc3fb0dd7fcff1083f579872973c1b78fb9f52bf5c697f40bcb134667b938fed09863b73cc68381c7be1e05cc6fb20f2c75dbaa497f5ab9c12196486696fbf10cfad84cac252269495f5ce7ff5f0872b7afe2529b068dd7bbf2fa09cd07641543c4ead4117f2835f55f9192ae172e832275241cc6b2c5b9c36eb17fae464176ebc4e627371282e155ce4b721b869de7af5f7bb163be1e6925157ae5fb1fdd1)
(br 120
(br 103
(pk 9 27 0xd4ae6251a1ab9683bd753c5bec6f780b7e258299890a66147f102afcef0b907b1defdeb2a8e3b3f2419c662e797bcf39a3e4d8cc297def4dd435b6cf0ded5a58ef5c940c636f415e275ec5ad5dd92f078e7ebd955b33af923200fbd5af97aed20618c16acf5f1d061b8f92b01d0140356f919e1f07cfe9c6c755ab47f55c064f017a15f67971ca2537b6a38e53aaad3170fbd7432afdcff3d74b06eac4e8cb67e5c8e5b37b81498c1ee4ab9cef463fd999c6ff37adb7b9c9d7c873e5fe0dab2647319828ad6f1d580d29a4deedaac9c3902b980b6a4a528cbdc66dedac0501fbcf79c815fed9931f97e7153cfb8397f3a7182e26f2b196ad700c0ade88b393882e1b35f423ca1fd75ac7f53cd705cbf037ed2ad44ac63bdc44f561dfeb8e6ac0a3369db2d7663902bdc9d661db48f7ab0dc565d0bb9e8c9a6b5ba0b5f9325a89fafb606c1c0bf7c9402da80c4369964b572b5df38998060569ca19afdeb9c47021f38942a32e7d5e68330ac16aead90796726832f7bdce655faee787d6bde866318cd2d217d71fcf5d0ce2fb1ae17650149aaed9b915)
(br 175
(pk 7 21 0xabad4ca66db82a1377a92aebf4a00eef90ae70c6a595e2db8aba94affd08ef295fb66d09dbe01c34abb987641d2da162c83dd60dab943df107bc6d60ec36a477607f7831c8736eb9151cc2a06c1e7271b662a354db6cd1dcedbbd71f86cea01c3c87856082115260a8687c035661583fb)
(br 87
(pk 8 22 0x329a41a6e18ba08c334967cd1573fbe6dddff5e23237efe2cdc076cdd6db5ac36f5c07e22322abd0acdb857df156972285178c3befbbbcd66dc155e9323a45cef939063f99e18ccf21b9e52ff0a80d0e43f7c4c7e3d9c857df19fe41575bd72f427c189ca4eb7b0372bc5ee2b035e48ba518cef89b49ece720d2bfdb36d93cbfca13c563f18eda77d4819c73709f9509b71de2a3f9d63b5e9e49c759594b6efb3736e1909f9b0f1cdf6c5bdd0f15b28e60682c76d9e2f667)
(pk 9 36 0x4cdc6facb7d1aca3e976ec165eb1d4e7b2e96ead92bb3d9477efece33c1eb075fd69f60d81c3cabf3c63afcdcba6b82cc696d0e68732bf20afb9075b4d1c4ea7b29fd66b4b0aa6b82dde6dd0cabad76634741cef6d8a3a59fd3760b21ab4cce7279f6ab904bd75689a1ef701c2a348a8d5bd1fcba1f5aa1e032afe44ce42e5fd66d9995eb82e6705734f28643d3e18e3a2728e210a90db63b779a5959ad090286e4ceb3b397906cac070996cfb7795e30562a562e9f01da12dc6ba44cd2e4efc72ced9fff7c0b8170b01a9ed98077794fc5a1e4a437b98c7e34ce93a332da8492abfc66ca7b77dfd35d4f4b2ae9f6cc863b3701c4e8cc2a8ed097fa5a9e6b90d47059cb6663778559098ca16cc4c37bf1b6d8550cc2e1d0e7ec4cba4e95c3c87fb96d06b6d347373f020b4be71c803d24fb9ef37e31cb2556e8774085653be1ca116d1d02974676f4e65ac7deee7803c39dfab942e78ce060579e1e019995727057cab433a57f93fc45e807f6db97ecab9a633dbbe6927869cf1df0f5283))))
(br 102
(br 198
(pk 8 33 0x235d2c0344954164f9cb0aa6fb28e3acfcf0e3ab2927fc9f6e60359339eab155d9e051a4e60b615e49f0aa05e7bed8b13393aef6699b30c821a55e1c2e51c1d9ec1ac63ab02855653accef12f4e7a7d4d36d20366fae41b255f740ffd7ff00b525e83fabd1648145d72b5bc415b39cd9ace7fd80cf3645bffeca9b5f14e8bd713c169b0181413e8ff93eb205d4c984d579427e92af3433cb336e655b93d705fec291dd17939bd7657b8300bb17453a7353d59470aa0328930a6880957a40a51ca9b3c50f9a65514f92ecb24053321)
(br 204
(pk 8 24 0x2ff0e7305b6857385519d05a4231d8550fc2a838779ac026bd1348690f3679b21719aacde9bdc2e263fab41613fca359851fb094753c0d016526cce0ccd66b13476c620eb682d0913ab53a8753601f218e8ada01d08e434634bb25164da4a397d728b009c46e4d60d6521087740b4b10ec7458cc1726b06af8739cc83d8d7f1cfe773447f1bab58519d36216e8c62aa7e609a7d6d27a5dd0a1d4d83463ab28bcc1ac59b7c9ac4d0ea6dcda41da6c67f756835baf66850eaad2cdc4fe52893e26c76926b6841a4265825fbf)
(pk 9 31 0x14fae4b25c182fcf64b16bfa2b38ae994dd5bab5906be517255d361a53ca2dde7e91cfa25f6ea35bc4eb94a27115ad666e9210a3a163815459cb4a6c71e6cb29f67650fd6b5d25b9ecaad3caf8840c4b5bab5a4baeb730175f56bc4d0d15373c27b9957d22a41996fc5615fae01ff2ae0b857de5109f48e7a8cba65ae502ea6f163bc8cef7b9e6b9fcb546b509570286afc96a6067317f97fedd1f7f5732759b15ab4dc289049aea7ba3bfc05ca211a9cc371f6f19467a5303964b5669ea3a01516ca7f82086ae9ac0597c40f6ee857e2125d16fb38d942ac2c58159273dcad69b59d4d9a4d60d7380fcc51063e751e2f060b81768e41e0b740b4f905aef5d4f96794c8e71ac5ff11ce4293592c5417536a7ce51e592d8dba795f37635bc55a73fae8e8c6d70a8551e7deff424bc29e5ee421fb0804677bec80da67351410abc92aa3a7120c04aba6b3ef486e3f7f93073d061af5da163b28ade267b0bab24e51ac67465e5eeeb3ae15073674de55872df09e5e9428c974675fa1c4e1506d15687edd7b)))
(br 96
(br 198
(pk 8 27 0x47060284b2433b6802420317b49e6586616009fc529b7151db428a38bcf181a9f015c60083586702fd8be274b6906b75b428ff3a2afe47f397d9071c2f324fe3f3d9e688e343418d80552339cd557896e355394c2c210681afedfe713d85f2d0e00d114a1e1463bc808be4f908bc34d5c840c1fcf18fcf2e22fa1959c113e2f964c3486d5c878781a1b333d71983557831d5ecf3440596c61fda5fe7b0088c4edd3fc059736a213a6eb49e77cf3452ce226ffab)
(pk 9 24 0xad2ae84bcdfe2317b420bcd637157035582ce29d2aff66552f0cd0c2f8387174c6d2198bc2c0af5faec590feeabd103fd0cd821f23b5f0ecc60b2783fe90095a4333dd21eabb1c7603134110a6d8513c02dd2703405413a8a7a6fc0c6ac73c43716c0eae6041d61e07ebc879c9c58c1bd366b7ae2113357732b7c039489e860696d0cd366eb503739f6d09fc424313c163963dd08401a841b7e7121f4c994debfcc50a1dec5be15ff2fc4344209533729edc36cd62d8560c1cf45954062a687758d7ca6caa3ac540cea7117f574300e096cea4379b1c0d6270da4298dce2155b6ee487932fd957fc55d7dfebf76ec6e2317a6dddb9983014270319e1b21bcc196dc5b3a868e728e86dd139c46614e87d7a2533aa893c7f45659c097bf32c9626e58dc6d1adddaec5dfebd46ae6585ee7326b0aad60cf740de3aec5c87bbfebd04b3dea60f153cc84f3d6b5cb07fdd1f8b757087ffbac42631b8cf5ae5ba8dd87855ebb903bf5e4134cea5098cba215ac3455e5bfe0cdd7bcd))
(br 90
(br 192
(pk 8 20 0x6f4f31345463b22f6cc2b735ad8e5ad5c10ef40c5287c11ceac2f55cf64fc188387179315787279c61cc6731cc14276a33caddd2b73592e09df3f9bd0b2582e6c5172cccdddb3c44c864f94a0de636c661b1e378bfb9ad9ab3eb845a1e8362c7c4bab8995733aba63cc556b38948ccebc39d5e0c038782a026f7fcdec17880726bef3f5c021b6ea0edb3fa0dedc4e823320cbcf5e9877edf88c1253b6e109b74429f6cca6f341b1c33f7038c2b5eb27d1)
(br 216
(pk 7 27 0x15978dddf41d0f1cec94251c1f27b1e986f445b1fd7241c469b435394d8c2b1fd537e01a0b4e1d017e64f8add6f7108162da9013090bdc4836152cf9914c17c42f219c43b4dbfae67d720e0b17a1710afd5717a6c9f77ca4ea77c177ba6ce44ff39c40bf331a0e6d93d9aab63d326c462f18c170b0e559cd04ab85c429b159eed47f5e663dd17f2f436879461d0366d9558c175f)
(br 234
(pk 9 24 0x2e89eea2486b38a8eb2632af567993d076ce99b32b0140b9795666210befc05f11584c5e4e15fae28fe659279bd55c51ec9ede2f5c4dff3a05f663474180c57073d7714123880e347f5db3a209f0e7af0bdb341ce22b01d6d13db682699ebd1334cc3cd04c394f594fbb29b678ec08f7294120a93c56f30ea52ef8cf30489e8260c0bd12d8d981507f3638cc75522096093ce428a7d75f05b87bc57e41d127aea7b09ebfb2292fe1c4ec2b9ffcc610af9fe662cb470b93d55d6b13a0b6605c15e623db3cdc47f49a642e52efa1ea616ec9ec4cc671798a54f9d5613ce24e73b04883c3ecc272118c16336cdc846617cca61d05b51e4283353eb907bf04f0e2d82e9f4314c1a737325fb215776713af63beaeb6f415a26cffc4279e2cebab28bd80cc2ed983db35faceb5bbedb66814e7879e2f68315b91f)
(pk 8 24 0x66a200e76db94b75049e7eb94e9f1498ffeabf7c412eff885f52ea0eefd9a290b87756636145e039c43b430cf75b3a643c3fd32784fecc869b304a429dbb33276da48527cbc436341c430bdfd0b94d060b93c531ac433bea77479f7d36a25d109460c0e3194b66caa0b8cd7c394351137bdfea60380f1c0cf1e3052d40a9d27d8b01b9edef7e98bb45f51c96cbec73d8f868fe9362707d3e3769d6e81ace34c4213a941d56c71cb18a4c686596d93cb5d9bbcef8f503b7f61c7abbeb227f31ea430b21eda9d39e1e3b319c405efad4389785c0b93a6cefa7c0becd07a60f5f38d61989c0918de7ba0129d27c0633029c4164d8fb6d1adba824f09bbee7a1ecd0edcbaca76b09e066dddf1350f15615cc94f74efe39d57e21f137148edf057be215fdebb3589db32b))))
(pk 8 25 0xff7b96d357bc4263da8d76302e0a39e72fcfb22cbea20b90f425afaf1deff8780b82dcb6f8755117ad5ba9b2fbd775bc5ee27d67642b3d3df0300fcc73b61a435d6f7aaca59afbaccf6a2f779bfe0c6dddf38d6b66869ce09ce0da0fd5cf5abbec5aaca2e639bd9dfb59bb64bf17ff8754fc1965a49e53f30876cb287a0dbd5aaac0e9bc59a0529c3dd6522780cf1ef94cadcf1460ef4e74c9471ce7b5ad556f32fd07fc83b6397bacc39fa8ecdd43fc6359b8bfb6a9a8b9ccd05419d7a487b747b1bb201f98fe6943dcea2716cc5b7aedd1fd6dff21e26a647341acfbcf35f2dbb659b536d8c78bda1e42399c6a2c755b7a5f7bc115)))))))
(br 103
(br 84
(pk 9 28 0xa3aee9e9b3bdb71ba0c6d2f4ea7184f941701651cbc5549e1c2fdb9c5c174f0dc5e9f13eee0590fe65bc3a3b958aa93cecb325fee24b2abe5940ad0bcce27708dbd292c173f84edb53636a0938bc7ffb2ca9e1a792b3b2f3654e9de7141bfd36a7a904f1592ca032aa5277f7cef8e5b4e2f788476369c637d83de49456e74e9c94aac7fc2379de9b4e816e26136b42728316e5e7743d647f0112805950f59799de8615a5bed214461554f10a6ce2f7ca9bdcebd5e28af72ed9610187ec93cadcb0d6eee79ce79c2c092c8bb484d4a6f561ae0c87ba833b361f94751dec35ca8ee2652b45e385dcb558843038eca290576cab0b9258ab96e445d166c9069325b9d5ddbc5ee833c5ee4da2019cb2a0c1fca807ebdb71bddca295e621dbecbc0b18ab5b49f950a55b2ad229aaa324fada212ece5674238d145254c1e2b945e1b27401db49455e56483a28a59c4580cbd1b884e7b4cd2180ddc232336d0dfd4fb2b3c85556a28a77337b5f54180d48ee3b9b9627c86b6a8949c98cfe27742cd1dd0dda232edef3474579a88bc7f590dbf)
(br 214
(br 126
(pk 7 27 0xad11a0c2d59b1671b280aad0743db40637130be594725cd9065a8748356a5fd8fe0589e9e1e5ee162f4b7d91a32f5e272b2aa2f7109df6ad524392c36ad523b08f4956d22f0d30d103654a3b62f55aee4a86caccd7133)
(pk 9 31 0x1de0b38ce47623438dda11fca4a3f938c996511982544362148536ee5955875a4bfb68ef4b9b06d274b38a18264e3f102caab64b09c684add82c6f45fe4b722073487cd9364dc39025e9359de2341d091ba1d4fbc4cd75a10f51e59d995e486721a0689fefe921e9b773310cbf4b64519619e2762ffc1ad24087e28dfbfc816553c3f4d8dc9ad29c8a3bbddf2d097ef7e87887654f3b9d7f9836ca4a4b43e74ee564e8ed0ed087e432650ea6ca39de1be4e4b513306edb9c019b64e7951cc316a1d0fc1a9b5909c9d3cf2991da0ce35d8259671273901815b6d08fe7785c06e5693bd4487d59c90f53c980bce22d844dcb1b50715b0835e6e771b6fecbf2093a5bcafe408da3b1c96d274f95a0a27d36b69de4e8dcef4b8713a90dc9ad2155998668e2720c6ead52a386ed78ef17e6f2cb452235b52144ead25a7d0c969d16935a125eafe61b427793f0e806b7788c6ed086686f78143479974f21c4e3edd6741bdfa1d578d4f7fb6d49af3b958a4bf559d1dc90cbfdb3c05db474956d138592cadbf4eb888edb42f2a27c51dcf94d1d0e9358ac5a0b9cf6d7da7477b8906c3717068bb79b0ada0b158cdf74f1de3f2f))
(br 71
(pk 8 29 0x25128f937939de13978191194e87e3f9334567c851dc654dbfb684ef379e79e1c51ccc966f10cdeb6f3d167d1660b3065d0af62e50935b9e9545371359fce85a799ab728ce9d0ac339f424e9af5991474a8a3f9ad3bccd6bd59a2d2ca54530cb78c918e72f6921ec6fb388cc1668cadf3d8b9bd4f1fcd1cef26b19c3a147291779135943c6c27eaa50bece2c709c472a3302ccdddf798f7f30f1d795b0f43ae77de52b4afd79e49d4a2cccb3cf28ebdaf264de1dec09bd673ca655b69717455ea4acd1df6a032f5cb83ddccaad16bdeb56113649947e79772882e7131a513a4325f21b6849acef2892b815eb6456f9256192c4fb618e8e3887ca67b7)
(pk 9 24 0x2d258ce54caed0a87ee45546606de3990a1986e1a5d82eaaa6e1d12a0694ca5e1bc9c1738c5a36b428747f1bd8c0418c34046684a546e96fb43866d2066572ad2302e25fb2ab2c876f43a849842cc26e234f8025d92aad4d93eaa976965a334318c1743bec6e2f4b6d8cce559edc432521ec7e626d0c65257faca2897ce1d5a6691cb2547e1bb1df95a756dce4368a56378eb94174a90dddf6de5e7703294e84e55563f92ae76505e5bfc050b09aec65952540cdea2d8c9668ee72ec174c9944ee70100c639512ae51b80487a55ddfea2179332a64bba786f05830146301ca89bfd06a294b3867c3db6b2ff0d8b5cf38d07e66d877ed81a54059601330072ca29565b60b8468765403334339e4ae69a3adae857b90db6b2a2263fbea33b7a219c8fd8402c9bf2189e1d06ad255c48121c4f362326b32a6cdc950b936ef008c1f2a4351559dea1ac9f333fd2a51273bcc319ab6324b2f32a6c022f3895a969e19707c3a561fd2c4e778d8caed9615e702c9637fb2b4cc3170bd32ca198bd2a936ad7105f83ddcb68ac954064b771fc2e13af428f942af72f5ce0217aadebc4e0dbe0776cf79))))
(br 175
(br 124
(pk 7 21 0x526d8b7074514a5550dd3c5a0329f1929f4e39c7f2085cf9618e8f901a51bd15771e688687f17a432964b1b6cfe9c97650bec7e058c60163bde3fbc4eb947f27f4e2fb01e0bc2dc5d07069c6ab304a8b3476847f38a4294b9c5bfe12fc8a9dd8e56159dd2cce058ea2aa80c770d0fc94eba9c97fee70de5)
(pk 9 28 0xeb63aaa4a1fa0b42e793a1a56ffca27f8097671778baffe71d1e28e07be0aca876a3a0d153ac228e7f0da4271a7876ef73ac89b6cadbcf7cc623a02ffd09cecb2a3885caa82f2cab65c9524741a19bbd3a3bffc2ab3b7a26efb6c0bca878672a5ec85175ce6582b2c901995c9949ab36d9ddbc4546d8088d64bb179a9960ca7fd514bd1b066637fa9176630d1996394432f175a2aca48a2c9388da77018e3063885d2cc6a5c129662f2f5bc963de090e80cb77e417771bc6cf38e61f13cf7d9f2cb7ac777d9f64bc4e346436ea31a502f2ae712aeeb2e495263c8097633569bd2bfe1c8d4547e19a09ceded1cf296637fbbe721b3f8025d98f28c61fbfd2479198ef946fb0d9d9226ff41258ea5ea1ca7c88cef5b2131915b5efbab4960653e54170df1fcc63f2590eaf43652ad6f0fe5d98c6d414987958eb068fe2f67c46a7842ee493192f9db62526c34425a2cf87e49475f575288987fee5173de27b935a81595bc77f789ebb8bae4eaa7ca8c6963bfd40ac251261537bbb832ff3a25ed8184140af45e2318cce179989c33cdf2932c74cabb34282930f0bda314268aada093ae507dffb))
(br 111
(br 124
(pk 7 21 0x13a119067688bf9a7a9c67b197679711775a01220d811fce34a1a1458baad3a7156a912939e405f64655a5e179a9dc43e1c5ea846d7a8aaac3f93b877a10b6b56a4518ced7633df641d38bded054d45688dce15f25e3b8b64e2df532d922fd0c4ef59e79c214a4ec194f5277ad9c0894343650e5)
(pk 9 25 0xa7adaad7e2f18ce2ad03595bab7678bb1cae93afcb7297ef7c0f2cca7ae709c7590e275d2d1de0f2b03c6eed961d7946e2762ceef10abb419ebdf253bbeb643b8e942d6f1ed5bfa80dcaa10bd4e5585a5e2df63135d38c70ee5329969efc4f8c74fc729e1a9e94e024b0b9bc5172d85563fafc5e4d60d378590e665fd0e4f9189f0ce9f5a18f9d1d5f85aa7433bc666e76085e5551eacfb9ee2e6f5e88c6719066263f98c5ebf4bca651f0cc3f5d1754273e3213fa9bc6c18e0dce7173d2eb6509cf8e70273d744ec586d1976bea8782e926508b0b53ab44d0612f963bcb9d060250fca79753434f8eab3328a907f52b6deed631c9de6583485379988eb1b883576a9d0c336f0fb35804462d3fa33d3a779149c7e388dec79241a3ac913a0a48e2172aa5d19cb19241fd54265adbdcba651f855daf2ab05dfa91ce8b2c1fb53abdc2a4d601e41e830fd844c7f496b5723f9320b8bd9d2754e3e0adf92ccc8720df9de520dd084e5203c9eb7a512d3c633912cf53a3307e9ee75fb6e3a615a89e0784abf834576822f1e0a1e2926069382e178fd24ad94ee46e7f403c4e2f4b73949439409e5b96119a9e8e98c3352a75dfb))
(br 87
(br 215
(pk 8 31 0x456156c6784d9475c98153d19d15ed87dd9a33d8bf2791b73d8e65451c40a453d4940213bbfcff9e4bde8501a0965c8f63e1865682cd78ace9033f493e41d1a9b9756a0363bdc7b26e85412f65415f94aed85ea77fc18f6d2ad8afec77e482b795feb2c2f26e698adbec7ef8c2f6c92ec19f952ba43ff7ca7d955b6ccbfe41df8fce73fcb227ee64e973c193bd9af6fb4129df706650d2920d958e03417d99c2b4b329da9ca12f59a33ad51967c06c94159296f7bedbacc9615a1d9576db0090d2a0b9de6963057a5192e8bce4c32b657ec5d97434711597548e5a7bec915)
(br 223
(pk 8 21 0x389de5d4105d6a03566430aec97eca0305c0233878e24c01cf486277fb164a77904ce54338327ab20b1b114ac367ffb8172f5ed0e90f06532c6ebfab44c04bc43ee787e36a7584ef8792b0627defec3b5e21f73dca0d861e657b45630fe2b29756a4a873905df6434a98c06c282f17be3b6c607a933728ad17be0cf00cdc1f9d199653472b05d06433b575cf0ac7e6078686d9a77e9)
(pk 9 23 0x3366d925d89a9c337f8c72a012576c3e26b2476fc1741a9178ca632ededa565242743a7a98f192c995dc5eba19a830187c677bd199501edba2b0898baeedbfb1a728d8dbdb8baf68a3b77d657a2b377f2a42992035172d3e33904997bfe429ca3e31b347e654bed0d449523602cec548e9a382f494f87c723f7d5b6155d0bc3403334abcae2e408fe9f3187d0637c177780fe6b184e9f34b0855144d0682ff32999d8670717d3cf7613d8dd95a4174a1ef2b6f1c774757eef8a7b43bf7899c41fae89c8390a290bca89224a8b19cab289c5e8a7b61fb10f4afd90c174b1f6ef7e207c82ce27d8d9e4079427657ece297072e9ff8e452ca7c7c76bd18c0ecdd8d249f124ccbd5689c7a8375581bfc665bbde3b7c49a2c3e9513d3c249b8ccfeb2aadd9e3f93e3d4365eab6fccaa1ba8b492f17e3fd9cc6163480cdce449b2693da2b812f55a271fdfe0b6dd85285ebf2c92b4b189cdf21ea7855c4f2b28a4537558fe172b87)))
(br 96
(pk 8 25 0x5f97bfe2362c0ac976a6dcf451fc57b62c0ac96ddd6c777c0d1a9d7f9ad40641c13b7b8c0f41ab337bbe9667605f4ff362c675b41773dc994243a5641f380ad81f2a4e8afbfa61c4e4ec5381057cdeee7f892a774173d15e64320f41bfc03ca41a7b29d7a9b75c34caf8ab4a5cf4125395d114acc0a1f7fb0a0aad7e1a068efbf9f20d29ca550e27cd1954acf7cf8d846d2adbb4ef218dc2aaa95bdb8eebf0d85807e70f)
(br 79
(pk 6 15 0x325ec5bc573d9a0ffe706778ef53c37ee418ad258e20cef2def97e45f37706a96710da92f4c6de6120d2948ad2ca177d07ec2d158dea4ee4d0f)
(br 199
(br 71
(pk 8 30 0xd277fb2b6f626b287bbe9acf750a2bc9cede5b86d1956b798c6a2f139c58ea7b0ad5e46f79b243e75ee72691ea4a2d9373816f776cabbe7908fdc36f653c5487893e5df0582e63ca892e26f77348ed8b30feee6a1b98d24f61b732157bc3a2569eb3b72b232adcb2283e0ac3ddb2c94e7cc253ca9e58ce1b1a9c5da27467cd0c01ca9bc494b26592f30f3d823fb5ea5a4b15348d92eaa4328476b25aedf3418c37d60d5bc2c2a952b13a9dcc9de434b5d)
(pk 8 32 0x4a89cc64aad9dc4d84949924a0ad593d687bb84cdf4101b164ac237ed2852576e01a542e37f382bdd94f8cb1cac190997bee1ee569b116c219d487c197714e6bd87b43c0bc744c2aa4bd431c9bd7ead9de260bbdc563602c662f5f9a90ce4efdb0c9412b2082e87cabb8de951bd04b2456f505e6bdf1244977378932a76f764f5320ce93492bb6b53bc867b738fe9377d556dc1ab71bc03f7831497b2c878a4c66dcb53a6c676f334ee82ada484fdc41cd0abddb62b3b9eee4a726669dc9c7f42b6a2f4ee72a7a59520d2dce053913ef8cd41bbe6387a8415a55dc957266a486d0f0fbdfd8bb2f5dad283ff10f3938884bb7d8bc6aa75acb3db6c56ed6480c4ec27725f3))
(pk 0 0 0x0))))))))))))
(br 165
(br 179
(br 111
(br 137
(br 140
(pk 8 32 0xbf26467116026c98d4f30d4e779dd8b0d9d4e33ddce4c1bdb519ee0fe9e118176e494fde93a6d390e69e50f8a2c8a8ed4233d29f0459f2de33c08b6750d9c478c278b39c7ce306dc9e77a3551b29ce4b04ee29f976c691b3d53cb39db6c2c97b98ca15fcc308cf63cad93ee2e3553a8cee8d06a7a823386c443f64b0ad6c483895c87c4404b078949b29c611bf258d84e74b18ea7aa34698db6468b7d03841ae15f98cef4b6516c4db66182778ffb)
(pk 9 27 0x762f7f8e42bc7d23e4bd4f3bb17642f75e318bd021de3814f38bc9916d90da3c723f05ca38d7cfba3a25b1d1d219105d7c966d29f4e1787c4d7f94bf0bd929e97c6a53e4ce25b3590307ec4682c6e5277a3a0128fe58e4305d62a7655f902fb4f8a60121b86a70bc887d927e04fa73e76c590fd6832bf48520f110c5cf18964bfce7f7a628be74fa29dce4c1e4c8f56af8beebe433e57dce81bfd9d7a9ca3c14e87e8da306fc6ac50731afc6d7db284598d3a8de1a9ee1ad46267128529ed91adb518de11e5fe4423466485feec5a9e63b258b90cea479258ff39027519ca3b2403d94b2e5febf51ac6980ff9c6b646727ae59290ae1b28c6a546b1618f7f235391db7a2db24b765413a9339ce54fc219c8dc22296fa89fd83e59f0907ac82e6d2fd2c437788bed62fb0f))
(br 107
(pk 9 29 0x1477022623e3a7594eba9d3d7d8ce63bec448d794c71a934f575b65e928fa864e7ccea63da9f5f723d6eed094fa93c59d5daf713ebd5a82de68f8c85a1be5d6a76fa9da6d8fc7ab4ea4e82c03cd7ab46f8bd4ebe59f29944cc723a353ab5316ca6adea3c1759d77c8ba6f5781f4f594c7fb41de65cca4d92b53abb5192bd6745c21d9f645974861f31cb722b50d58b0581761ac235f8f790bb8b7da907f2883995814f5922263e2d6afb972f4af2d0ecaf750ee2c131c922ea51112b862f6f5da498225c585b95ee9d79ace1fad8bb11468b6828f20f5a88b3dc2e8a5bbc5467025d56de6c364f76532ef45a1afdbcde2b51159cf7ed08c7cea41de4c34b37a5c03cf60ca74ba822d8f6b711bc47bf78c8862d63282eaed578ef05d45a0ec2b11291ad827eef34164906356aad843b55f8024cc98294991df942644607098b79c1db613ebd416f30b1f1711bee2bfcbc4ed22f3614156ec93d6db0bc8ce825d658f21)
(br 95
(br 133
(pk 9 24 0x6c6ec425ba3c4ebae441bd24cc599c131f9a8a47c23dd9c81906a4de27d7b0588eb556d1fe437910d9260b09daada51ec4d42840f2619134c62670883cd422de7d08a9e6356637d19c87eac223bc07ba384382267263968f0207d8d588a0e36a5a8510d87c447915d899012588e26df84d30cde5da3c471fe38568655b2b65b0d4b0f5ecf18f07bb08c658450a94263f47803c7aa7c6a269be4e91f2c702fb0905a2927d4f4e8fcef31601d0d111040c9120f1358481e71a75810196198dddf0de2f4701ac2223f36f81605b1f0d3a5ffc40fdcf30ce43483cb7dc31ebe8e03c0fc8be80d61d1cb6acc321f9cf90fb5b088b48e1f0074c361003bcf5561394224908cb79316942e0fc376379c9df070326d2fec616c26b4639d1108b556593a0d41d2c68caae5515a3f8f2121101ea74b5aa0f13a5aa4fa20eaad6217fb)
(br 123
(pk 8 24 0x62e3e8b223100976633aea72af9e3038e52fb4a6392e4b7a3a3e53cc3cf36a117b66f1c124946aa845e320ff9881ea7453cc32168329d467ec226f845ca4bfc786d5b32433f56536c94f02a739f97dcf7639e6c77b864ea848b54e01d27a1dfee46ca75fd1c2d0ec897671469e8e472df36cbc82e8e03c0ca3dedf31c03c1922cea2157c47a0e387e339f57eeedb61b4eb2bdc9f79baf10d5ab69f4164fbec52a34693e0b4e8f522171ce0ff2afcbb2fc8a8c41f63e6719e049eb9f921f23d2d921f19d4e3547c096e77b9eb11b4e355a529c03a65648dafb0fef56a64c16d9b61721)
(br 53
(pk 8 25 0x5c23ab42ff6ed7f8176f3fc8b0b73a41871bc2d6a878472646a0b9f6def6e7a3c41aaaf9769d3c0a1eb53d98105c9f22fb43a3c431121c580bfda74f662dfedead505b6211f9e8de4a26ff47fba843ddf758b96fac4fa0d21a84d1c6afabb7084346192a542db381059d79d50e216151bd1d078793bddab14320f1d57c991aa855b1423ea5ce9162ff0fccf73cb246be675e2f51bec9d7273d287b0b10aaaad842ef3ae67131075f785e8e08e161b62cc098621fa887e179a7cf76f1fa9ca311c6d538de1b5237c8dfb2582d1d6d90c923b7d5a7155a8c2e02e4376ed498c4753bec8b235079f646d194c38f673c0791fe8e5a132f76f21f0c8736eb67b64a7aff410582e22c83c47223bd0753d5a28401e5a61ad1e36a9d7c109f659867b234d5f6793d8fc7ba7116e188fe6bd)
(br 63
(pk 8 33 0x11c68e925ba120ff0bb5ee5f08511641f1eadb4976c93f02f6f87de788fd0a870074f322ea43590e7d521ad0f813197f5b3c627ba0e8fbdbb35ea71af848e04343105cb63ef679ee5548bccfa0b83556a7eec5ff359af4241a7d2dcc309fba85259f5488d79f76e79c094bdc173dc988e33da43276259192df4a40bfb8c331a18a16addbb0ec343b3691ee7dfc96fb5f3ed5784fb3ea0f15b7fbcb4aaaab7d22cf7849ef4e11723851d55dae788e84a3c765be4f986b35ef376edee3d41a6faf49d1aa3df679a7c96423b3782e116963785d1d30c862de74eed76692383e76bf07e4241d2489dda3c258f9ebffdcf7c246b73c4322e5e9f5847d6f08b898fc1fa850c7b41fc3c5b52a1)
(pk 8 28 0x6f10f1c223e11bf2dc4be2f4712b17ee31ed4b779db1bdb6ebcc741e20f35003d7c6fc5d1873ee42379be639079e5d1da46b948f7be103eab3907fca196a420bf306d0b071de6193af08f850f7a3845fc42141f8f2dc8b003c45f2a0e1b7691fe441d7a3551a35ac41b8efb9074efde1264ef1d1eb176d9c0a074365bb4a3ce326b2f408dd7f25bb4a3e35cf275ca0822ab1fa756a755f83ff778a0b9f945a14d4c59edf1fbb46a725bb9e8294f21fac5cec2b52dce4f024a8f4133909f62f403dc31163153a185bf13ed35bb7608445e696db63ba3ac4b42165268ce10a0f17aa144283f1a86a4282e188baf17a25f2170b49adee879494288df61fa125e98d6a6385b6394bc9167b7dcf4e82cebc7ef720ba382e03c751df04851e17b56fb518848641c8e96db0cfe48afd6ca1)))))
(br 89
(br 160
(pk 7 28 0x1e5ceb24be2ed293af117d562a3559c74caabea4d14f0272b502d5b1b1bd4cce17e48a4447c5247915f06fec6f6d8957c4d462de7826df8e3922b7cf4f22adcf4adea34f85397628d1632d0c4abb259b4b56f0d68c4b1e13db64bb53d21)
(br 72
(pk 8 32 0x27dbc8e997b28ce2d799e54986c4ad99e75e43f1658b9181faa9c528d5f1e4becb1db64ea368cb35980bf26193ec736c8e2f5394f62acc5a0216e5e5f302015abeab12ad2b29cb16adb1c4753f3cf32c9cb0918bd6f12e3985471ea729eb33c0b1912f150a492ca8c43235d8e5b6c3f608cbcbb1daad46db2229f868d73d637e0fac5ab73ac275e72c73df953bec77aad4fcf3bb3c09cb091cbe065bdda33cbfbd433adc92751f3289fc2727b23364de362359222f1ca4ab210fe4996d9bd8139a665e799512f644acb6ddaea285535ae1328d8869d232e67a2858f21)
(br 61
(pk 8 22 0x593e84dbc6194d32cd394d358078b7eb62d0a5245c527a97a968c33ca98c93ab28d249af588d54e3d515962456c2cf23e6353c5a6bc6751bed8f1e36d48894d3eea23447f28f19ce2a75fd5609f1f2efcb86ed3acea8d0c79a68919d8eca1f0c8adba94af86f1a89aa605b0d5b8f2852ecdf0cf396de115bc2611f73cbe35768e63226ff1f5bd1e3037f05fe4e7d389878b5a73787ddae797ffa8bc678b9e9f2dd8ea1f1179b2a99290fddd6c3b1335e1f1abb5626f8a6323aa257c9d3ae43cf56a658d73df4e7ab71e42479d5f53074424ebae767add88e4e8e42d0eed6f56afb9e91e5a3ee3867ff02f9eaf)
(pk 8 39 0x78d6c474e96459f2474fc4c1f7f3d899a72b6c09f604b6ce48515fe29a193132b70e8f4fb44c89b8ca674775e492b7944af0253de8439239257696e8d68d38c929d7f9333d21ed58e4e8f16dba3a7a42781338b2757fba389af8e8fc33c8ce7775bfa81edd7269ea27cad55b4564b28d8a7210854f3c13e56ecf9081fb65b925c33cc6dbd6574764ad44dcf63c785f728d135628d62236bfd56719ce92e1c3c7263929e6c711dd1cbe73ffc26ed93a23d9467c9d4e7c78efca3cf8acc3c798f456f55671bb58eff6d97c679e88636439091f927811f1a8adaf46717b7a1f2bd92ed70d62ff1332698a4477d249e729630f7de10f3ddcb6f))))
(pk 8 23 0xed85943f05ddafb1bac86ca116e961f3c658e17578a3c8f55586554da78b0d5875c29dfb0dbf6403a387048cc21f70d1ef6fbc46711adfa6414657c8c8c2eab34d672552614656437d0a107bb590da3c67a623c86b2987619d8ed20b8f1a75bc6aba6ea5f7e041dc1690ec61752f4ed31d46c3b5e9e4bd5f0dc6a49654e97fec3b4ed911c8cbec17e8501e2f53b02d052dfea1274755f5d8a1fb107e55fc1f7fd325a754ee3cf02c73e3cea3e11bae7952fb31d3ea31d6986787f283f0e3cf9eebc22172ff4e29f9db11fcf00da94d9419d214cb655f8bddd8dd924fa9bec17af96ea3249183120d79e1fbc4bd0d63c365ea01d25b5e1daffd0a325f7048f227774675ce73396fad5670fd7f5bb78be1b593ec42a1cffb3bcd4e5b)))))
(br 103
(br 146
(pk 9 30 0x2d654b14ed9debd6a8203ef9c9199506a3d86ed30a530a5445c5dceb147fb8327fcb97ac5255dcc2950da3d67ca8d7904373e5f67788f89fe58e14ea34e5e7cc26997c61e655692eed1db2f2ab399bdf29872c7fc4ac3dea05c45628f059a5d1af2fa76877bd4bd73655fe4d3b58546c90db9e2b01a5da4ed773be03298d43e08e7b9d07117bd4c3019dd2ef143d67f710eff0f82f0450907bb46be1ac83c4d29503d1ef78ade3b4d7986605e30f555cf065ee702556f556a3cfa0dcbae92a25f95ab9cfa71a57c44d19ca07c5257b486c9390fdfe75db1dcfaff3abdc952aefa2930ec37cea6d5b06bb749490ce4ea78b1c7563f69553a9af87107ab71905b5b22e3bb87134bd6b61f3eb1e47e520f3b5d41ac26cd8adcea3d369f162d7bb58eeb9dd869e2b5d234deac74da3c452e0d61ca9b767046dfce6959d92c71347bdc3f0fbcf7c6f77e0997cc84ca9508debfc50f134589)
(br 126
(br 101
(pk 7 17 0x768fbcb6d203acb050ee7e92f5b26138cc61b35eb17125f6cb6d03de4caed5919ec9503db671797bbc5dc10aca1b73d079b6828cad4cbcf4b93b7f20f065e5feeee59da1b2606ffd643e0d528f)
(br 81
(pk 7 23 0x6bc8b8ac78c19007aabddca80422f0f61738b7ff25fd7b07aced2b20df953476dacab326460498b7c261d2ee09bb8ef1f7a9650f3ae82ff2efb877968cb9dfe1b1aff70fd4856f7031c56559a42a5483ca5fe4d60d6947e69e478c420fc986d8b7398d83c1947b1d8504f3fe0378b4e5)
(pk 9 28 0x16d3dd86b28f64b08ce7187e0c89b6da41332c03c6bcc78f38c3fbd654620c91f6475e1ed3e21e32b9a9acefa0f3c7ea07c95950f2dfea4ca87bd789ac8df7d50e7ffbb6c196978d9c4d64699af796d78ad070eec445465b443a34ef01a7dffe5b6a3112f7793e8d474a3a2cca135e22b394afe83bca3df515a1c2cc26beab3a6c9ad85e4b15782cdceb29451b6d36c257dea2ffb3be83df43159d5508217fb8fbfed2db1177a9ebcc483daf618fa19464cd7dda3d36bf99ab3c38a15a146da5b35190587e55942bd287f896d2aaf17d4dafe8cbbb067eab70c76f43e26ca98e07eeff1882cda4ff43d1f673fcb7f201ecae7afe1b5e806db6f5924a8f7911b2e540b878c44d97001e4645c0b1582cda5f45bf76bd4031b597fbbf5a0156e1b645d19135667817afde895f38e0cac932e1ad9abd595a7c4f14db48f9e235f5ab324afb8d23ecabd3c9b7bd5ea037bb4ab3b38c33365592054bbdde52bb87d078c03bfe1f5d7f5f9a66c644c61864b3ddb6ceef481922e5e99aee598f0d)))
(pk 9 39 0x17ea3468bfbbe82892dc1946b2a5de6779de2cb2c9f52f848ac2b156c45a5fb4770573de58e4adebea129bc678b9f364f7814ec3f218f79c912bd79c976ac275452487f64f79b4b26e791b3cbbbae8f189c49d0ba5dcf63930607dfc8ad7416e793a979f5d70dbc5943f4b9d4167db0e43dfc75c4281a3bbaef7a5d92e19f7ea73bde17f6bdf66475eaa1be2f22cbfb0745dac56f9da5d5216e1b75d0cb39d92dc4176f5cf265f8f80cb26e18d742c05ad8f3670fcea4c88d2e373293c2830f0dd852cd5573cba2d4ba087e8a6729fb61d45b4eb87288c01d3bd2c446e22edb97abe9789892e28e88a0fd14eafeab5b6265e4b3a524bb259b17d7fc8f76ca87792a6dc466f5de1dcf113ab1d1e37961b21f2964acad97257be4de6db0fab6d282892112ebd4d212497eec1af1d5b73ccd376543f6936723eb5413c59a82f7339070c7da8381ad5077a337c56ec0398b946ca22c6ee1ac505b6c332a0a665567335f40a0f878c6741ca5d878778890f7c0fe1f84962361f85057ab1c95552eb6cb390f3816cae3a1c1701bbee759d84374ac3c99a4aace89c49b714aa80d3bc44675b52eedcac30e83ac494e5143f738dd12dbf3fb)))
(br 95
(br 140
(pk 9 34 0xee263505cea1f86446f700f284bd15b35ec720a53f694fdf018434c96fce0d5ed59bdc176487ce59a1f8ce0ff9eef9f60719519c55a3b3a84c0b2a7d649c8e7287e0b8a73400f7e04c74f3b7be1a9600f380f1c7b13eeb975f61fb9eb50d71c06cbe2083e338e5d3a3b34ef19c3e1f82e36275e5da053abda9e22efb9c075b066bdb9219c5e46f87cc622b59501cf4589dcd4c779ca224c87e1f73a9e03f31f6bf35793dc68f2cd137b7d5da1fb9c3603c273afc443ef2c3b632a0f6d86be61f0fddf66ab65e1b6170ec0c9b290e3b41e519587ecd6f01a71568cede9de0572f24abb87c1b4af68e6d592ef80dce9d178f6de264f1771a8ad9a77ed84f0ab61af9c78951f80d46b2e9de8496840f37b1dcefb77cc35f8fc053786475f1cab10c63fc21f2c52dc994981f4ab9c7fb621cc327dc09d44c5ae77d94237a9f03de21b00e92a53adc0c7b3a9f74f9a58836de17d21620d272a8d611d1eadce6f07f1e94d2750b72b16352529398289)
(br 133
(pk 9 30 0x89863e789589b0b274847f23b9354e6dd19286ab66f0855193593a63f938c32c91dcacc76f5c09e76c26b27d0a067081a3ef10adaf66b9e35e1f92c79f5ec25790f9429bceb9f4352c06cd56df5615231d4beaad01a3fb462dec06dbeec2d7c82dce0148eab4b53b9f1dbd19c3e1930cd7842b9e4aadbb486f16696f94618d456528392bb44e087dbbc92a339e376c67100843ca1616df883d5be40d79037287f34ed46b3816bc632b05decad51bbb3eb294cb7d5a5c883a73ddafaaf41ef1ca595a5ca3df51b3ca7958566f5894beda39171c36bd6afaafeaa942525f58bcb9cde678f623bb4c4f1019117fa4d31f04430fdf60313e5a5992853e94a58450789afc4d7ab44d08ebd4130c2d292b5391e116a407da2dc83dd0aad7d5da624c05d47695f98f46db018f6a5ef01a471f38cf7e573ac4de658223ddca93d3b81ac35b1121c9a096e2961b4bc4f1fa9e256159deb61e05b509af26bfafb826498f6c0862e8f05cbede301e3845a4ef7a396e0179db14bb61d85e20b099edf5ee76c14f55b776631b)
(br 123
(pk 5 25 0x63c51d48edb11775e237a3847fa9c0bbb3ea3653e5285085297bbcd7d1d19c4d30de27b25)
(br 126
(pk 9 24 0x15856876bcbd20904e731e395b9f5a6d8f78e363db03c34872f5d701a317a39be11d7d1d4ec64ed0edee9c0191c03ed087771591c215cf22c6a21fb4ed5a14463b0b98fe22f69c9543b24a47e7dfa8a14b569664fa6bcc30a1ed3e9af5eb280ff1d0e3b267d65169d77baa8a45a5195bd88bc4567656e1303d35876d796ef7233cf0a47ff50eeeecf027187ef21f63ca85c011b1e32a1f86e3c311d81a7cf27b417bb29ef2a165383f1123b28efdaf705c067def98b16d4e13c7291d889c0bea73c1652aa87412d3ebee3398f1e034a009ee28443616cace7ab71ce7649a8a5156f85781ef70b72856762f7ea7dff3bb16ca74b9a0d806cd1d91cc5adc4faf546a706daf77c1b3506c7e1f4ef28365a0678ff297a50d6823af54ecd05d6d4e90f2c3e669123cb5df6556fd84c8dbea0fd8605eac6d06d6e96789f55a06ca3d968036bd1f14af4853f5439daad2b2f9af3d7b817fa3dcf612b3d2eedef0f)
(pk 9 34 0x14e5a91ce5cf251c9593e875385b0e8f9432e5e6f7325d443c0f3ccb1d489da3dda06f3dec6f1a1ff8f6ad11e327f8d83b43649cbffea0573a9ebd85c31bd8fcffcd258184716eed77ef876ca5efb1427bb2b35f53b87b9c493ff29e6c777516f11d95b7ff97d5df7389bdcf13b8987e0fd42c3c72c743f8643c7bb0de4c74f623ffcb86516b187959e6ed7b89ac5df238c6e1fd86f083e56611f77727654e3788bd463df9b9cf7261b1dfedffb61eeca3eee2f19dfe4a839c6e7768986df6c5a1f04287c47606442ab650a632554f5df05a09e69c11e5455c7462c9f10db2b919d84a4a7f321c37cae1e113ba57faf9fe2f19d4e5fced6a03253962c193817dbcd1eefb34f71422cd4553b1c01ba98663538b55a65acc8a17469243f669d8d55b0768afab29255ac23e5606b5e12a3f9bf653d180b9da2d8e9)))))
(br 175
(pk 9 36 0x1b7cdf81f1447209890e1908f927222e64d9c2b4b1bbae4b0b0fc238172e74d7bcb0d908e6dc14e9af5188b915cc79ef5b3ca1e5e45f33df290ff66141db85687ad406c9610ecbcbd7dde5bd37b2f7c27592f30dc7d9893c6ac1d6246aefa0c5159bd95ee87a59b6c98849c6c9652dc37120db7e38b2a38b4e539d505e60c914215ef79b2a12b38edf4740a9d56d92f710a9c163387db7124573cf0571e8953a0b6e72f363b2aadf6e7a5057e27e05cf4ea1c163a92ccac03db71897a52876bd05df44a9e54fa8c4b739111d496d787d057f2b00f179c32496ff62497a8f26ad3cc03d8e2153b6cdfe24a0b63e54950ae2e50ae1e791e6fc0b1db65e92b2bbe83152af72dd1e5d8ba9f5b3d0f569d86bead4f5b28d095fcbd568b41a0b30f929488bed0f65479b7e2baee0df0df1d7cb8c8ec5dce8ce19eaca36f8adb917be2f35ea77d55bff)
(br 183
(br 71
(pk 9 30 0x3cc45dd92b13ed911aaac5b6d2a79c74b0196295fb6f42261d2de38ba54472ebbc6458bdb6de4bb5634e6add8b22edddecb767d11aacde94f3ca056eb3a4c66e91199b2a26fab29746779f38162ebb8f799ef5e6364e92cebb558bcfbdb2ce2cf5e15ca8bcbb18b2729566e7bdf784b3e60ad2ac2eea37d9428998e4f88b9f555f782e639198e95ec9559019d546fb6561257bcce7bda7363ccd3a92aeecaf30cf1ee409f94f4c0bcce37b0fd9a0ba3583233ad48f9570dda1f18138170df53abb58e5d72177658e36aadf6954a03084e7084dbd94228fdbf73cd676e1f4c08def79ed91bc99644cbd2a031b86f26eb98b1f056f6e48f5887fcc15b7d587775fec7bbaf94ba3c9e4cf9555aca4301b87842b3b63f4c3c27ae72ed1ef6cbee7bc3cde6d93337086fa5b73af3c87884e7b2ab1389)
(br 87
(pk 8 23 0x1e475c2f70f0bb61e3b91c94879b898f78e0fedb9e1dc1208dc1f87caa243ae449e93ef6973a4b23bb3c4a7689479ce167388ba84c60bfb84b431160bbdaf562eaa3af190ee47346e35fdf41b2251343d2a7282faa58f63ee7bbeab274dffcef85e5a238f656eedf576898cfd239f2955268cb9e9e9a654060cb6db779b08f6ed696d93d957d46a1ef2f93eec4f35a0bbb84d29b704223b93615ab24e305c0672efb9da50496c967658921)
(br 123
(pk 2 1 0x167bb)
(br 85
(pk 5 17 0x3bc85ed0f739a75c3e6f110644769256dde626ed)
(pk 9 33 0xf7ed26ab05a7a1f3d8fb949b8237e11daebc645b16e460d64a3ced41ed2115540b9ef65ec22de2b610f623a59daada585db6704355fb36d6574a31f75559fb4ed2b22c0163def252585d92f76f1bccec211433dd744337909da2764ed879e4224716e4da58473f6436f556c725b3fd4ab2aa21edf33b55510fdcbb94b231feb1eaab86b1341256579b497a9340c4e9d822fef5518bb3c166ad691748e5a175b626e85f2f5e798d64ecaad5050f79ab302f641fbd4ef589649d0bb794293767177b3c70cdef650a23afeb3b0caa819671bc8e5dfa8064317b6710a122ef1758b5eeb835116dbcc6f6d8df0fed1da08df2bf52eb29eceba0f7707d2b0becec587dbc1a233ee1d2dc34aad5e444619d93ab77708a19f7e61ffd4a10cc98b293beeaa967212dd89a0c8aac7bea310196ed3dd8dfbe3eddd8444777975cc7ca797d7af2dcc30f21e338f9848e372cc9078e63c7761fa8e45a224f81ad4f2ed1bc104423b78b46aeea31bb1c77c3b6412563dce0c9f56ac91d8ddeec3df1cff8ee94112748eaa9cb9c8f3bf68970847eec47f67d4ecfa88f8e776f637d21d722a337a0bea4aefa3ce373b4907d9cd)))))
(br 87
(br 223
(pk 8 27 0x7b1b9d1d3a22970f0f63c5ecac2cc60305c5a7194a320cb36c83f148a3dcb64b2b7aab117178c16c566a546562dbbbe1f0cfcf7d4e50fff0564b8b1e4345f7b2c96f56a4582632ced80c7bc2ab05dcf7d447bddee1e43dc9ceed555fe8ae1f7e7a6177d04ebdf54b0fe38e50f95257ecff7b931df953da753d6682e632979a1c7bb2421a3e68bc65e88a6f9584278889bd59e3941fef93a67857f50fdcf334b44c47d24132c51aa3562f24af300b8f69e731b6ce30659ac941b2953be4252fb1389)
(br 199
(pk 8 26 0x7d7be0cb6ef153bdc673bc1fdb01a8d624a7bfcc70f0a5c3c9d692b7d8c5edb286c674a9f507257dbcd0f5e90f26452295ab6c58ca77a7fc095489de3ee19dab6957b1b6f6a717aafc8760fbdbbe309dc3c220d588cec741ddaf2eefabef34db36e2a0a5519064a5e6dbbdc3f8916715f90edd780d4ec5b343f7985694363cdec5784e417411efb411e5af44ae311be5daa719c5e9b0643f06bea8c80ce5050fe7334238b0fcbd464555d9f03a360cbcc57142f5d7262ce7bf7890ac443fefd93cb2ac4e4d32a32b0c0e97af63df38ef64d304b2940d3dacb4931ddbd3da0acb6e1fb2bbef35b15b08cf54f35e5da75b72513773be6bc23974a9cf3b1348fcecca7b4d89af28c832f78921)
(pk 9 29 0x56b3bc74889c895371f648d4ef7b89a53c12548e11ce364a9c3f6f5cfb64a99ccaf6335ed1fe495b1334ee943bd92372577c84190db6dcf7bc3f7947f98ef844b4f85d927c8ce381f78dc5ecd16e74c611cef4e0bb486d042befd917a566f31141250fc2146f571932b4ff904301d8c87e77919ef8ceb508a53cf098ec9ee7bd625b1a85704e3fedb2c5b6ee19fcc5022fee5d8bd92d28fb2aa8ddbd78aac423afca25fb1e0565df297bb28ceb179cd3bf2a29db065b78905714ee0311df682729573d1fc30174f91f848f44af5551d843054ed24c22842f622e1bbb6ccbe5cf397389a55fe45617389bcd97d48a4729f6e763dc3c36fb46453fd477aa88bb6e95690db9ecaff43c22f6338f764fa91caadfcfabd22a9dda61a75f6953943d196937105dd66b65fe3c8786ce515047ba705db619fc92bea29e29146ec8fbc2471de54356d8ef2a2da0ac9f5ce4a4210acc7850a03dd9ec959453d84fd5911db1cfbacc477d54fa7345e8ecfad399748c39530ff8764708f646fdf0d)))
(pk 9 36 0x7779ba41a52f31377c5b3b76e43cde82c25ddb4e592b5798bc61f135336cf68ec6bd0c0b32676a4886bd2c9bc342b5d7734e512aee6f10a1f5a43c77f141e66bbb34f8add815e91171335e697df11b162eeed7fa325eb6eef8bd77e1eeb806e943fb4d79c0948ad5a7d55aff5977eb61b50a1da84a1ef1795a92bfdbd193bf65e6529b181fdaf12b1d96bbd2cd6dcff51dda5e24cfbdbb2d9c7d4fbed20f3aee7558ec1979b29f6ce1b2751a5f02ab08be958b5b76185b2b456fcd4666b798666e2fea9d65772ebc94b9c772629b2db7fd383bddeb64d059f3670fc0643290df6a9ceb9f4194eafe5a15e8e10a2f19c0b03cb72e9423b56c8e613b61e5ebef0ac8c3f7428986cc3a4ada54ab9ccd7d797b334d3e3121bc4f6c35ebd446cd5da34e05cf6409aec6aee0cb246773ad5811af2f0f86bda3b35c90ce2e9b73a344485b70fc5a0b85acd5a82eeec065d9512ad7c10ee427bde5921fdb2cc100dc088b8efdd823bb96cf2e52a2d1787e7d6dfb765ebec5cbd708d7f0d639018887ef3e689650f2f65be2d776036682edbb0bebe2774a175ec6cc226730f7fbbfee107d95ea668d9e76c5970241e2643397b3ce144c587)))))))
(br 137
(br 166
(pk 9 31 0x1dcc0e556d4ca53afa8ce3bafb1c218aed6686dce0a7f7833290932feb6604661b63a7b44c71d72260c424fac8f53d1222ce35358bb40a1b639465dceb5178f88a83255f86d8f45e6cd3705f442e2bf9e4bf79c31146ac5da521adff7ca2d8e26a5d06a305c060566b9c2f5bbdddf204bef7c12889b925ca34637c2534f49f73d1e3363b9d0457beae183482a76686dc37d4ea0d50a8ac2b3c18dce66c4ec3958be2f8575b58983efc26e1871762b3f95b5235eaf30b0ceb9b1879dd7018f7c38c3bf9306f9562262f612fc1316724087e8d58889af78bacef32d1a0e2b2f8bccca626827bd7f9a02547b4960f95b3b987961d444c2b8d03f8dc33b0f23d06639353a24eb9079a41e7d2e43fbc97f128c509b5066be1e13412559d1fee31f289bb81a5782cc776bc8c8309baa5caf4151650bb4ed8784ddca70d328f8ef8f7e1373afca82a1f09cea0a249938c3f3bd4f1145512ed4d84be2fdb)
(br 176
(pk 9 33 0x3ac87e7ddf7bbad5a872f99b2f06adbc728b7c59146c5fe7b256a76c79062a4b43dc90f2b20818be81102ee7b962ea2c7728cee8f1e33aa28dc425f0f80d459dafca3845e514423701cb15e8780f76bc477ada32fa8ee56657265e7f3336c83e650fa5ff9cf062c5d45902777d442b34c0fc3c2fe583891dd8c5b82b5b9a82b9646a0cbe828aa7222ee9fe42dc89ffefc3236248925e0f28b256a740a9933fc44224f6c8d4b0cb07ee0bbbb7d445ab653888fca395bbf0f9954a3f96d8027dde2eece5e5dabf518c51b2fb3c135bb9db6f263388dd19569e55fc31e7dc5bb2bca09189147d9e36fb3efdb7c72bf2b625ee631bafe61bea36a7a98449f468b2024626197d14895ba6deb3e05e3c22db6dff2b5386b708e48e4cce78270cda3ae4c5da8cd68b1458dd805c353d0ebadee872f91ae191f251c671a9957e89a33cb1844f3c31aed9b6567fe6d0b3297d6a3383bb2ad5a89c6b860589917702caf0ee58dd4f19cc6db1160b97dc340d1)
(br 181
(pk 9 35 0x50a5f1ef065f64a099a678b6f31466c1f7ccfbbab50e20ffcebdcf5a8efbd38c066582bf7520f9ce42fc1933ae7bd7ef22dab4eae78cf949505e6c25fff395a80c4a4c66ffbbe7281d5f9c08871c83e77bcb81a2ed7eee2ef9c5b4f59aaf329dceba6c5e34bb9d157a33f1483cd8cbc4ca578a967fa8775dd6c8a418090623ef5f96e9b78b1e243babcd79d778a5d9aadbea37ed386f2bfdb0779f41318349d46595df56d9a8e82dfe03bf15e6e10a6dbd62d8e75ceafac492e2a2bfb5e241e72fc7c23073919cbf2a07c4c8855046af28909c19e3ee1157ab33dcb7012f86a15412be8c3bf3b2329b46af22d474f2bd18d952897164edf906bf5bbbb128123b3e32445bff97e3b0b28eb65abfd7ea356cbe2d119732c4907070951bee1f3973b163b41d599036451d9c7b9339458320dfe773b08f9303df51ba329f7767b8596a3e5199cfacb96b5b03feea362c0257d908b93ea34746756db6b28109ff741b7a8a97895d9e4c3fe22bfc7386bf53c36cb199deb141c460d1)
(br 186
(pk 9 28 0x3328d1a5c37ca9d4db99bf17f4ca242827d5882ef7266198c449d1fd3684bdc512246370889b5517b5b3c61da28aaa88b9de669156c50f897fd65f9bbbe632d2fe9a0814e4ee952177c239d2fcccfa6351cbf17a44c6730717f94e52b46136197e37ed3ca887dda9b66a0edb1a9c80c4fd195e0b98ec8c623ce510fe5151d074d5b2fd5e5fce94f9c9b83945d187af6d9c1121c78708ab76441753ca3a0e4082c664fa34a143a579d86e651e6748b9d599ce0a43c7ca2ec93b46139b3ccf5bd08d6c210fe39c80e1ca3ad164794b444c070e5083f8eff05c6be0c81a6511d858b272e2e369027767c36c7479c46fd16318c16af146998aec5dafca765b6892cb18c7ccb395e5629850f962ca2c8d17d4a26e57b345644883f34c622b2ce68cf21fbe57934f2236890e6b22a8a853165351212bddf1141c1767298a153a3b61dc994297ed15ea6077e72408a345bcd968dce3b52088f50b477551df1dfe0b0d8dc62ada26dbf020b377cf7b5e51abc3bf378995422b295f)
(pk 8 25 0x8754ada231b564531a8f131fc8da329e3fa8ca38da2d4f94f37c8925d471a16e11f51200f2284f58a512870b0a3c3a1a98a62352a118b521bad6ddf9e5b66e51abc25efffc230f739c902db519dea7b86e228c2c953d53d8c26172985a44d1ca15b49f22cf94226986ad2943424a3845f4e2632046d65479de27e9e5f2bc76a32127b0728ce19e394895b7ea6255082ca36f564e4fe2563328fb6ca62ffb3c8ada5fa7fc84495de70d0212b1ab5bd130fd969ebb)))))
(br 125
(br 146
(br 120
(br 105
(pk 8 19 0x3dd95ce0d1973e4d0f9d4a3ff2cea74f9472ed28f09d304346aa97d45a3a7f403feca729868afaaa746f3633e8fca05d358a0e53934221f47bea83ac4eb049bf72085ca7a8457a3d4fec1dba9f43ea682cd3bb282efb870b50f2ec31dd671dd7d7eeec3eff4790ec353302821667d9f47d8d2f962fba71ba1c1abf29ed4170fb5e00b4c3fbd4bd63c5b75beab57ba1c1a5f23088afa37d9f7369d7f9f74e7da9d9c4bd30b25d8128fdccfa5c46be5a88c465822a747070476ac67b8146b7e47)
(pk 9 29 0x4691260a9b88dee2bdda0b56d6af2238f410edd4ee2d068ad4c25a8b2b79a76975680b7f4c0591e082cd4e21b5e1da5c9a41b176badee8f3162a33e66d32b48cd785a4d539d8ceb176bb8d46079c234e9deaa8ce699b05bdc6a1732834dc7cb52360bc5f538c3f76b553d0f8554e438c36a910fa0ab41aed35e46d3e9299472e2db191a821f95ea71aa7cb3fba747472991bac2ab3bde2dbb54e9ef925dd60d34d1a0bdc6b1e11b492eee1716b47070b7f11abb46ea75683446c70572f383ea653d3627af65285045a69cd1a95e4be7d3af7b9dee2687eeb479428dddaa79b07ca797ff6fa77787293af28d5e7d16d07669da618a84fedf57b96e132b25e3cea1f98ee319c7d933517e4cc0a7a63469342b1f3366de4bf0598eac334dea63cd8ad1e0d34b5f4c07f0eb5a6eb7ba6caf4e8d44d3d479428348c7888f4a6d9aed0689af2a77b9495e1541f9c843eb2fe2a71f559d3a0d554442ccd58f2f4af05a0a9ddcad3b5eaf7293ac46edda0e47448562aff5f))
(br 118
(pk 9 36 0x208bb05649321f8b6a73af67c83d2e151346a76eb0549bdd0fcdcd1f8cef7906b6accb71abac57bae0ad9dee8729e50d8b64b43ba9949a2660e05847239f06cdc3aabd62cfa8521c2ccf7d532a8cccf5f2e28e87a729834470fd0ed78ebcf959cb855a54d7aacede8b66044dee9653d89d4458142f35a7c19a7b417c188d627541ca45687af83f0ce6af47474fe842b07a7a22f365538a08afbcd4c3e8794f483f4f07ece64f6fd42b2fc7d4f198da71a6c5f8475537bd2eed0ff9217bbdee51cd797d4f518ce87a289b0ce80b7f5dad28a357bd8e82e71151619d04a79477e2d4f262e3f75a0e2bd320bf2a321f8b706117bd7bc1521f8b2262c45c5b7185b768465d5a7d0fd072642b8e11964be934a5c5b0ff9e8c8ecf4e7418294f17e10ac9b758bc955042a4462738fcaf135aa5f53bb5ee971f6f)
(br 115
(pk 8 26 0x11b6705e66fb3ac87750688d5a97195866347476a163459d876218795af1d6aa5f859e13ccb3bc57912cc8adbacecdc156915ac4adf33ba9b2f89e51ab14167c1acbda338158b738f1e501b253678e96103455070df4dd68af5e907ea56b8c875b87e7b85f97c85b350d8af3b96f90747aa9e1b7762d82cced30c2f2dbdd861cac960ce0a2203318bd40fca82ad1fca1a670d6579665e55a302e7a6fa8348dbc018d7b7a3dd6fb7982cb7626f7f15f)
(br 90
(pk 4 7 0x20e354d1486032645a7)
(br 109
(pk 9 33 0x73a5b99781220b877140da75694e108681963a9ceca78d6fb0ff17281f2304a76bdda779f63af39b906bd55aa7019d4d7bb46e9d052b73a6305d14174c67b345b2f5820fadc5b86942a0e459b056cea710698b54ecd4ed18b778a0f29a9fbb29bae4ba9a296e6bdc6531b2cf06ed6f2b4d7f598e35e42533fbb45b4ea0e482b656f419d7768dcea6a38cdff50de3e891b9045435757586df6b3bc5da83b13343615457d9d77d461d9c6eed6aa9f090635f9585da374e932983e7020fbe9af56638175e2dd3e2d14c8c481a8d1a3775b0792f062ceb690c2aa7b2586bf069de054553ba83e997d9d6aa8ec6e75854eee64fa1bbc0834b761ab601ba8ea7706bbb0853ed9c4599f5bd078de1bcdc0c7f3c0a59f475d521b5e3a8ee83cf034e46b379b7c7c372f55b3b9bcf12b16a12a75a78855121b1b9d775864c983ca235f8930174615aed7e8d3afecd4454be5c246898ac44a76ffa994ee651f61ed87)
(pk 8 36 0x271b2e2fd8a7a33b7a752340ac2370fdd61b738cf940b651f195dc3f1bac5ce1bf10bd97b426750f98116d3d0dbb5de01a9e2f193e150a38d9716c0a8ca74d5ef0fbea59ec4fb22604993ac98be3f4f4679f1dab387dbd5f98ddc44e8ec587e3be5610ab9c36334f40792018ef3576cb1dc2a085dc3e5bb9c36973a8acacc46b79592377695bc2028fc7760403969e8ced4cab5c1e51d369ea320cab65b86dd0a06f690eeaf7814849606b1738ef9210a13aa9dbf519c23c22dc037521ac42aeb46b7d435c276370ff1d9a09e3bea0b1863e266c43f1fd3a37610dbb445c1a9ea0cea338f7b821770b7770321f0a746e3bc1a35ce971ac50caef0eb156c660b73b0b1e99c66f41))))))
(br 141
(br 120
(pk 7 25 0x25c03c75a94213a2d2c3e523babc6ff23cb2b7f88ef1d0cf3bb1867ffb3e7573bfc163eca0d51a5dda9e8b6cf9c6c7012353553b1e82030174c50e5012034bc193aca75de22dbb59f3aa252e3501a0bed46b73ac9df95a3b0094363a0e053bc284ee590746330ed5e2615b8a1c8105dc83ba6a33392d1a5a135f)
(br 118
(pk 8 21 0x6a8df8a23115f4e9bc3e267205a58b46f8da9b4e8ce994c5a75870b5c55a028df46d516b9e34af1bde6eb28e0ce2a78a7e71a518da77a8e1f1e7e659c379024e4f28c8588abe5b28d06c20bb245ed2fcd6b1516447c5b29828c0fb8f50ab9908a843b96c5962e5da262330715d641876455e4badbf03b2233ab5c3a653b11d57ce2333789bb4aff783fac88f90fd7ec751b28f519c4c873a9473c88d30fcd786cf3c332d1c18eae4b2cb4f106a677628abb)
(pk 8 27 0x17c9a0876fa8ee1bf4c37e4cd7cc9af4ebb4a6de36b3e0ee5d694d5e115f3cbbc7922e3068773511a320d1e721f739bcf2163f25a1d8c234f145f9c201699677535629479f167a682b516dda6367fc83d6ce8759f08526b0d9170beb42f4b578af2085c78b17547ab5ee57cf456d37b8525a760b43bb6b608bf240a35ef73a8c4c36d51a80d1e9e91f145b22f694e0b790514aceb675cde1ffc58b43bdd7cac7715f1e8ad530d6a2fd690cf3e6a789b08dfda75199068be36d894c6c050e0a2f7693e3c633834c6031fc4c9626b10d90e569d6af91d47e4ba79626375ca79f0acd453975a1331abcb14e90ec73d0465bbc621ad183e7527ceeed519034ebbb2bf)))
(br 126
(br 164
(pk 8 24 0x31d64f7653dcac7da6cfbc8ef644dc3d499437065bb0c27cbd5b5862d639486a3d9fb396e3ed91a9422d3de0d8b0a8e382c726859fdd8e9f41a3de505a499671034c2cc692b67ccaa42bb25bf681f3bd321f9fad329eeaf50a691b53a2d855ef76b07bca3c5a26311aa0d9ad5298a02c6632ae5d22d1189a8ca7aaf0f836f36517c430f498c1a6552269969bcb0b345a8a83972089dca2fa35f149db969c27e346d0cd1a452d970a4b7ac8a56a650bea579de1f54e22d1a71b0a0ac7df46198ad364d8b61aa6b2eb0b099782dc576985d68766d8efabdc56b70aca40da35fff)
(br 181
(pk 4 12 0x5f3e8b6771ea0d67caf117d94bde95)
(br 140
(pk 7 24 0xf79b47a5c3e6053d56d8e5b82cdce1501a878a61ab71c7a8b68f3ebacc366b83a97f10ed3aa12cff529a5d360d9518640abf48a163935923362c1348b7f11345e4c59c6bfc4ad1bd20d7906e2a3dee2697c83cf8127886c3e970e1575b34ebbeaadd28f5ea830689acf97c6d41f784bb5fa4a504f187454d97c36cfa8522bde19bca052e5f78a8b767bb8f177ed)
(br 176
(pk 8 28 0x966506a280ca3a2a5e1ddaad8345b5bbbb7d59ba51ef7098a81dcb5b89d325e7c2de9af556b3f06738097ba7a1f8cecfa2cd920d0b0b7a6edc208812af12e99c64d21d7c0fd4e8ce3112f8bf2c25d19a3ecf5687efaa997dc1d28e5a34e24caf16ff86ab21f4b058b722ca8364bb945a1ca2f082c1a1322ca3a984ec89a13f74087702c8b961542d51d9584e2409cf45f920e1f59134b299012f728c2de59296cac61f46061d4f1ad9daafaada3711a5c870a8b7fa907f894de21666ad6936360d8176bef525fb4ad65fb28c1664451acf0e77259d958030124c40cb115198d5e3c68c5622bf0f)
(pk 9 26 0x5186b1e47a1267b0ddd94616605f9c6ed51eec32316c6c5d421b9ea51be8d561bb467a3d2f3583630d9adccb56ce3d41667743a93c4af2d08b7bb9c33d2bf71e873e88cb7678e6b388da3362deeaf3c4b457bb5d739c815208bf4716ff8b67af478b46daf12d4c161b291eac315eeb96e508b5ddcd82853be9776c92916c2af77fc38a7b4157d436ff30c2cc6be5b09db045bb2d308cfa2dc3c5a8f9732b49f65b3ba3e297a9166af2dca416875aa2dab69720f1a6351e2365caac45b7d457935905daf3b7696578f84ba3d86adf8996287c194d60ff3235e347bd49ac2283cf1579c60ffd417318325e9b40cbea8f53058a8579f53ac302e59a9d8b725c8f0b329beac8fb468725cb677f120f25fb5363b1a52e5c1ba61f73bcb258504d24d645aff6bc62e9f7623e8ddda0e0b738ed5e19a6caf134b4e9b6b4ad56d952a2df1d0416f71d82bfe5e95b25de7c5af5f)))))
(br 166
(pk 8 29 0x14f3485fb3e7fe1a3aa70ffef55729ca9e3b9214bce301a0b343f29284e7b7081ae576c3cce759e22f3c72c3cdcc2c3a47a9f4469b53bc43650b34e50f0af0d4c3ffa90f142b10fc31a4c8d8920bbd2ca65785f671341b97c4a294a5c18cb7e57a9d1a3730c8986c42dfaccfc19d72ea62d2fd06a163907ddbdee7951840ac73deef94c3ce268344aaa82a75f0c6c77bc0ade9dd4f86f317a3c7493272c73aafd5e5f28456cd532fe250fcafa90f33aece71ef4b876687ec2828a15419dcf7abc23da77e51a9c9420125b942f7b34671ab7af7418464c50c795b9f11e4ddc96bf9718ea11de4e9ca906268ab54152135f05dc3e9054ad073197ca5f5408ef117d7cc8fb121)
(br 120
(pk 6 16 0x292b0812da77882c3eb7536395e024562c5d5a520d29d2e8f069d54f2bbb07c2d45df8ce5f)
(br 176
(pk 9 28 0x7c7763e2bb2b505b2504e4677f946bf0fc87f73553cffc2408ffc3c32caf85b47ddd67cc4b1f0131243c1fdfbb49d7f9320be1ad406828f28c8d0b1695e8f77671bc4dc4be12bf497e3e69799d782dce8791017a506878b4af76cb0ced2bfeb009612121e82be1470ba78a327c2c0633bac5aa6f361723b5362302f87e64c884af5669670c88cd0435d205d3ddc10b343f67d2e04a2a9bad4f2fc49846e8319cbe81159d1bbf297ebf51ada2d2fa28ce0dca9d0aa83b2504efff4c5ccaee22d6a3cf2e1017843f51b86a2e9e43c0d12e7de8ea3b8c383c78e9e603a71b42ac5f2995de33b9ced10cb44acb1845ffa6e7503d5a7d3bd2c44f37bb24ea822279ef54dcf06ed004f98dd9c6ed15b86a2cc6e733bea79f5ad4068f390e8f84765f878843e27de7e28959f221c6ead1da5cd4b256822277902579fe3b3ced0f5b8ddc1d15a3cee2670a27290643f2e6850461caf5167201018c4e2c5b3e593badc5677a2a9d04816510f916e22cb4f007e4ffcabe1e6cadd96993)
(br 181
(pk 9 29 0x66a32c2bf1b8843eb50181f751683f9b5f8ea6b64bf10976617731cd4f3e1e7c617fbab81607875591abdd074d9078b4f520e948849acbd204c0f8b33bc39e7e279cb85fba91168046ac3a4d22a677553d0976aec214bf75ef7454b899cf9e76a0120581ea32fcf78374949f43f8d46e873ecb1034f3bcd31a690125b97b9084546be0f5cf90c4d5ab1ca4bee7168ede43f70c016929168a9ce11760a82a5de5cef701c1a08f7e956d2e39c25f25e0c19c1804ea57e7ffccfb03dda2f5d5a66cd2211d6b6b3832f170203306adb080737285dafffc3e5fd182ae4013fe6ac93ffb40ac7004adbbe1005840a9b29638cd628385593ef32a040b8253c856ae701ef4195d576399cb0ecd16d05f53ee90097ca53683890eecfa5f2ac4fff2658d566838819b7d58e652ee24b37e767afde2ca5dfb93)
(pk 8 25 0x1d885760b9af535695e7d46a0cb3899f110df9e54d462364bfb12932959e2be01a1c6e766bd63a59ac815182bc72130cd25a5f07fcd062658a9947ff41c0300d1e2d83e367520935ea315e91aa0c0369b226b138ccbfebb03b2dde91f3ba8d2e2611f37f8d66c7890a9a0cbf1a26e1dde41bcfc81f07e1cd7898d749c69746ada2d7ba8d62f25283898a0193bf89d61cafed))))))))
(br 173
(br 175
(pk 9 36 0xf7a0896156f61759161ca7d89c64a5888903d84df685b6a33acda967815680beb0c8190339d8c6725c50df450b91c2b66a1f6bd15dc0a844dff27761452f06b622f1106c4747b787de495ee0cab4718ac1b2ca7bfec82f3ab01bc582f365c37db2b907775e1c37c3c51db24678eff578b3e8f26798ded789e3914843be523dbd64e44d6259494b878c2493a9c97a56f2859b3e0cb1d6a82f73cc543a4a23998ee18c736281d25501bef1d0f21c88de67e2378588e08f1e2287fba0ca8ca3cc3d3d77302c77d94292dc85986c72d7b9d84956a439309ed8d785837140591c370477f3971075475aac6a016137c66369c4a46e11d0996742d1b658e4bc7bdd59245875fab2e04291c47e44b1b256853a232925eac96eb7f0b71d1e5c6ae0e9079c53d19e5b607842b79845423823fbdd584661b37b422f1fc511708bc3a75d6d0fff)
(br 183
(br 71
(pk 9 30 0x4789aec6e4b2f19e2162d8eab1992f97387e13bf2ce102fa46d165a5ecb5946f790323c164cf99e48afd62961f76ab3b23ac3929810fc35591d5ef4b08039401e2367c474435ac9686f9ec4d5fac442c2c9790fc1711d2cbbc70cf3d8f7da0bfd9f622063b8171fe659a653d624b5633f78b105ecbcdf621611180c5ac7651999c4f63c5e75c8f262d1efccf028d60c8cec2ed1f69b28cc07ee5660fdec5ac7651ba9b4a3cf3e6e42edef7b3ebcc3f638cc96e46f2101b28b43b976c9886b1bb9d845eedd2a62a60f3b9a49a5aac30f49f57e065991811b79c773af193c90edf3d00c8c6f3b859673eddc46f602dbc3f17aacb3d623615fbee3c490884676da961ffec6f7dd88ebd3c694b9d2337c619b8dee2591873a56b79f47d47a77dc6e3d80f0b8b6b7a5b4bb4f6ca4bcaa5d391b99c3ced01ac49d6551b913b71ce27b855a4ba171a48cba153a9683ef7a64380cce05d569d0b02ebf5885a446733f46b539771561753d2d9e371b446b12ac7e9601df8b4ec1f8b4fb03213ec17739caad7e39eb2e89807885a5f44b6f3395)
(br 107
(pk 9 24 0xedf4f49545ebaf205bab3e8f7b3cb908f581605a75ec03649d952c50efbecf79d9c3e9679545fc2c019d5f899493aeeceac9532e9699fed067a6f2a9fc059473b67b25f8f8f7842df32c4440b3eb3ae7af34d8be1d3e2938e38ebbea4abab1db622d92b50fb0ac8bc467bd225332f58206d438f77eb116e5517bcc266fb24a99b0b1ece82763dac8831ef2de37e13df95e62ee1e17a0222973a11de48c611368405c34b275d9e457e3302cdc3135ec5cfe29f0f33cb2bb18b6fb12c7cece3db0a1e5d8bd6adb3dfc379fd87ca78f7625db0afc5e6d987dff65929ede9d87957e6233862392ab256a2f118baf6c266458b287d9c87262edec83c5ebf2cebf238de23b4acc121e6d1ec8cec3dfbd7f6930c9db38ec01f25a6f8477bd562dbdcd22a3390789a264aca75c23ba9e594b3bae2eba87dd9ec30f776cf84727c6f221f5fa0d91d7f30336c7f36c0bb24aad01a9b169b6f13186e25d9b76a31cbeec45923c1c6f2f12a743e6f2227da50e4617)
(pk 8 25 0x2f8f73a7584eaca0b84b06b2697fb8de2f369d8de535eaff26f767fa1ef30db2a8f22cd87562cbb7bb01e7fa1e750b314ce7bb8c83bab1bb0bcdb6ff059acdf8a7ddfd829d9e5405e55c99549a09428df6dfb97fe63aff8a51fda678fa7dbae904adef22d9caaceacbee2f41611be19e22c3f4126f37f803f482ed789d5f8de78d4fa63f94ec94cda2ec645b2ff3e7fe13ffcc03db6472cafcb1251f81fbac3cbf7247930985c03c68e6d7b177b1ddd31f64d52849ee03c966d44358eee9fb172f533c1663abb5074f76194c3b61beb48ea470c811d4efe0e9b3dc034f569763711558bc53f60ba21acff9d2d19f7b776eb23)))
(br 199
(br 71
(br 121
(br 226
(pk 6 17 0x614ba292863977762d4f0fe4b92a1e8ac6498e91a40fbc3ffd9760287cde87bc9109364bc36177ef37ac4f7c6becc61b17e9089084499841b5d47a8bcbe06c8ea4c5aad37)
(br 248
(pk 7 15 0x1c9464549b253e1e39973c90894b30f6f0bce48e469af43fcc2572373ab4ca8e5e52e952501923b79645ebb771249b557467694e9bc3e728b3249074458b6faf684afaf33b89924473791)
(pk 9 27 0x2e8bdf4ea6bc7356ad1f63236ea877d5085064e65c777bf763e9af2d84df5ef0daade8e8d6ad1b519d53565d0f81d1d47e1a17dd54eb8b88e495887fd9ebf89a37047d51bdf47713b692a85e423e8bec94f8787577742bea87916133970cde3625575e6326116bec7f568fc879b9ea1ddd565192c9ac52b62b7aa3f9079bcfa7bec9ea1b617d51a9d459bbe043fd21c89bdbe36b4eaba1445907a1e0b33b8328ca2a749210a377d48c7d02cd79aa6d3d4c61791ab442059766a978da3e9131ab6ac4d7d8bb3a14f3b11918b308eb2215f5a078ea77ed2f8120e8ea3aa1ed5768b62a971160abeb08c3aa21354552a73b90eb67879852e4586a5a0a9c91eb6324e4552e0c8b38a9d51aee22d2ac211f1c36ed5d1caac193abcfca1ea7bde95154b8dafb62c59cd43e59f2957731c428ea6abbf68fa3645ce185d0254f56beaab08708abde87bb52af38c8e47e613eaee6bc8c3b07dddce7216cb9676f7d8df2af34a56845f4ea6bc92e0e92931d4e2eee0d9ac53b562879bc228d7d45b389253ac24d1495e62d11cba7518c3f1fce54621379249562bf1b6cfbadf)))
(br 120
(pk 7 25 0x31a094ba4559416109d9c9dcd7ac43fab7bbcb7a339a6d4fbed3b40c723b10d311a44993a4d1e6748e3ee744eb02fa4c92f94f2d1c9d0b94f8d0fc8d2d18f8b91baa3ebde7a503cfb5a530b0ccd4690b33477919c166bdee1ff38efda3b934f71de5c8ede6a88e22c5a2105929c82ebf137128c4d62bf30d742ae2cdccb57489a75fd832a61537)
(pk 9 34 0x75836fbb91cfa235f96e03f2d20fc5b2c708cb847ed3dcce17bdc471b85699a79c3b977e404e48b34f08060bd589ebbba82a77f304749a674ba1b53130075670fc063711c67ca15794d23627d4271b1c8afc096eeda739f55740f7170f91237b562338d55ade3b91ce73bafc2cacfc8de774ba2e48ab8dc21b49a62dd4b3e61bcd492752ede66e3eaae9fbc8a6923af2ab68499137d11a28b7776564bdc4719d4dbc6a26976f34ba529e3b9fc3633898dca6fa0bfd96492e4f23741cc6e6477619b336d32fdab49d495f994da618e82fcab688cfa493b06f567f1d48ed3c662d8f511815cef33e8ce442dfc23b02d76c4d53a9d6f79d56d4c6717728b677ed0a1cac93882d3d79111f088db645eaee970edad77eb29fee56f76474f51dd07b86b0bc605fac54618c38e8167f6fa0599184d92a6220b76fd4d2f7111317b28cea6ed1b6f878ca1f1479488b43f64929fd2ec175fac451afe7585931a713acdc9d26652f3292fd9d637bed6e9797b8d4ea72f321)))
(br 95
(pk 9 31 0x3fc388a8a8d8d7de634d94b6e28322688bab4faa6de2f3956ceb8c9ff85ee24c3cfff321ebabf3ba5450a32bbb02a63024c923b979d49d2eedbdcdb256751ad79073fa28a7fc265bf08363f1dc5efbf304d5d1de76ffb438b6e290808bed5bbb17a28dbaa2d1af465dc6bc83c8c770c8baa472526f10a3b857ea4f4ec5b1dc772348df7951d1ce2a767daf410aa49224ae877690fa2afe75cca3633b86b1199507a6cb674178f8c6f28a04984f57dba9a117be88a1b76bab54468c9197d2f586faba381196ce8ba76faa35621a9f5bc0c97686b768de558db0276ea8bad097bcc8ea77095a53f6459a5191ce17b7cc35595b8792a359a488bd141930f04b246f26752edda7d42bee5d1fbd92a255dc36e76522deb2494bd4745d1f39257dcde883e9efb35e1b009f75a8efaafa8b64a7d1f47ef60efb6ba3dbea4cfa2316e32329af1dbea22c945b0dbd87e0b99c3bf6bea3387ef73edcb55d64a5b86f087595177b4672f51d062e3e3fb164a722f61824119bece52a633ae4ac586d61ac0c11917a611b556af7d6de68a47)
(br 63
(pk 9 32 0xb38a447a623758b7ee762f19ee11d7d7b9f81238bc217bb21ddf96529ef2a38676e4bfd31507d1b587671de92b650ad2f33da98641ea5364e41920e9f4461b01b482cfbb3d1d4fb4b26f2ce10f854d1ca4bc6233887c83ac2a69b5aaadda3c646ac936f483d7f53fc8abb3b6cda02c3da357e17e592747059981b388b4f55b12d30643f3a59286b726df536f4eab520f56cb3e48da4ac21f3386a3024753255585c617bd27b8c09eede4d5b690f8d1dec2a05dcad6546f518ebc72d1c2c4c16652a7a6c22f0c10f6de9b2ed4d6ad3f62ac233791dc32492912919afd1afb56c23a4b2c60605aadccb8622adb4823b6de37bd94f5d07c479d1bf8b97957e6ee1df254cb6f94161178d1905dce5eb358543f018de37bb95678c5e4926fec753b9ea7b1184286d863f02a14fb7d7770f)
(br 75
(pk 5 13 0x75eeffdeec234bd89d93bb75cd7bd1ca6471870f37bb44615)
(br 140
(pk 5 12 0xcaf717492bece4261eba655854de634a98f58d5889d975186def47)
(br 67
(pk 3 3 0xf6216289d9)
(br 197
(pk 2 1 0x11447)
(br 215
(pk 7 21 0x451a635ea3bab591b9de9e84a2cd36cd6711b94842ce8bd047abec15eb379ee167089ef97b767a75dc4dfe952b74dd4adfa381538b99416da549ad166ad56ca575d72388b375558feb10a8f5178ecde9d1b96f842bed09619362ebddd9e472f49ad5aad854750b34abafbb165d74853c22fff69396d94ddc1729c117eeb643bf737c5)
(br 239
(pk 8 23 0xf78afb9864ab5ebf135da8b3316114a91cf787a2afe43cbdb6475157f43dce2764ebbf277ecbf45d2096ce87814ebb57dd6ad2bf70ddaf6ea1148efb0c3ff37dd41701b6ce475260adfb03c26a77a9bc7b957a39d7690c94c2aeec8e9d1170a76ad2a26d26115bf7b2f630c5bfeeba457689abfacb48bc781e75fdba8ea7bbac54c343cfbdbb2cc84dbf055d70bdaf37bd1d6ec9acedad)
(br 107
(pk 8 22 0xbd48222fb4edd26f5db14eddc0e928b7f318623ef195af69f6f84591c2cf42d9c97dcbd432ad9955a16d89b4359a1c250d6c29e9be59e748e2ecf3b7563cbdac5edf702616d9b5a4abf32acab6187ddb0f0bbe5657a819dab3044ef5fd9e446743653a5d79a1e225e6dbc914f247b282f31ee1eab01beddbdd82f0b6380d9545b555633845c3db7177db4bcc3eb32ea129a3bc9cb1cb32150d686bb3ad45e8f9677027b6abbb950bd6208fbc8e4a957d895bdb617)
(pk 8 30 0xbc74ab1af55afe9df7391af2390f3382e5fd84daed1161375ca91da6fb751d566483ca7141d88eb2eaed825922bdcecf62f19d6671b4750bb03d7aa551926b56865a42623a98770f693ddec43c44ecbdf66f593c67fa54eb36b09f546a7a6ead651a30e7436f0cd3edf0abb4598a194643bf72c8fc7b1b51d452386d250bba86ff66ff78026deb0f3e9afeb76d59cb6c7770ffb1d6764c152384d06c8774c559d66eb3efd221feec756c78d1d1b8da1359f7bb52ad2f6eab76652c51af70598ff562602a7647a675ce8b2ea191d7ddfd9af0bc63b7b3afb4a6238540715488bdd88796ede6631fc4c44166a6ea6bd15a6ac3b7dceac9150f4abd8f6fa81dbf0473e9d907ab7d1c8aa65d75bed2a26879bcfa7b35e61bd1dd7)))))))))))
(br 187
(pk 9 29 0x185ed03aab5a80de6961f22d91ec848b052afb02be4f258d97b3905c4259827fd59e76c7b952f53dc3c2399867f6168ed165ba8ff4b3fdede5b7142172ab4abecde33a1e83c10a953d89a1e83a08b91c4d8efb55985ecba3b1719d92f337b6ddc55ff8a7d8d910a55b69626fb37bae2e8cf59ed25bb4473dfd43fc9b5e35eab22c83cbf251f80c8785de6db098b7ffd7f2a31b08f8c26d55b1cb4b155b91bc5a5d6acb3fd2e28f69642175e71a7f80b6cfa27c671161fbd8950f0b005c816929643c0c6f712342f3a1af63ab633b54def6829b018cddc2137975e6773d87e9d16fdcb8de768153eebb3e408dd043f2085c1fb786c59d074fb3ebf10314170098d3a5b6445c239af390d884e36f5db5b653dcc6b167ceab55f87ce478c634089bde211bb2ca85a0b31367d5af7ad594ea7d6d87c763fa325d61ab0473787d6aca2641f2a3767df55686ccf08e631b82e7100ac71c6bcb25be606df711bde376595333b4b13cb7b9c1fab452549b090ec1f71bff956c20b7f9db643219895bfec776eb0f0473b13383a174516b3e1b768dc1665910aa132a580c5a76a4cbd3)
(br 203
(br 103
(pk 7 27 0xea61ff6f4de87a552cc16ad855b633249d5bd8f738bde6f7a1e78139417ffb914327fd59e32e3180b8de3f2af7bc8df6237c536cbde6b2d78cd36ee3eb3ae74519922c7986462ceff6943cfacb90f19e824176f7d2ce4c7bc7bfc45ddd93afa41d2cc531c2e05c102e5ce64c3231331cc0bb9fe5a47)
(br 115
(pk 5 15 0x7b7b757d42d044626ca7be7ceb5bb2affc633e87f48cc22b73ac4d6f1eccf)
(pk 9 26 0x1d631d59ef9d1ee3a3de11023fc446662ce9169e25a05055aa7bb92efe4ab1ac4465a136a78df75132d13e1763a082fdcabfa9bc8a2863cc2a78a9c899ff04eea33191c0f7651e37509174883b7f4a956e40b962f3b9166c6ea2d8f6fafa88fbb05082da5140bf7d919d952aab754244fbe88c2d2c91c7521651ee285b7f02fcd5b0cf1688e5c599c3770a1b2d284afe3d4467d11ceed7899a41617179bfc7cd568e8cecaad6382edb3ddec8241e5a45f216ca8a172d233c966fa3482c4af6a161450b6c967cc674e88d5b27fc4ab7727565a4e51e775696ecfbdd85bf649f05c5bf05dd8cf4a9ecee7d239e4bcde4121d52accc392d4108ca10b87b2dd51ec2c6f5fc231691bf53a9f53e90a1d0fdec61459c749236a8d2cbd26b3b98c46c308cbf492a66168bcde16ea9f467fe4e8dff3033dbfc4e0937bdbc97633b246f030b49b086ff13d898ce5d8b4737e4a85cd34f197485b2a1fbcb1e387b8f56d3d759c66f53d851ae7654a132684fdd047314e19bd1467fe1ef49ced9e25e27c7b0b58a346fa2a9e6330c8e53fcc7b0f7aa1ed8dbda5c3ad655588dff53ad866aba9a4b4ca83cf170fcc630305cf12f35655ddaf97)))
(br 189
(pk 6 15 0x8116a9a75a4f6f30eaf6820bb2285bc47a85167dd94cccd20b13466233d42ddb7f85a61ad0f)
(pk 9 29 0x7705ade269b390b485cf2a3bbd8f505b2ad27719d4dd431bbe13b4ebb609f2d9511d1e8e8feab37f58efe61d677fcf2756da557410a37bb52d3aab059a84ba771ea7b878d2df2d2a4aa0b8bcc6378eef7a46f8e935a0968f116b7a6c17c3136d2f6967d059fc2745e5a9f29e941058f8ce1bfd605ef6965ababf826f65b9d5e4e52a330587e83b618cb49a50a08584d45a0b9d5e5dc215ebdec31b782cf62d6a82fa46f50a1f993b605c988d6df4c2de3c6acab787c362db6debdd6c913238777b339c35d8636f6d884669d1be5dfd847789781ba65dcb6bc961ef4b18a92a37a751a9ebb8eeb7c677b1a3ca9817af75a09744c060b8163f07f4c772f6bcc79b0990f68cb8592c719d2ce44580c3f79255366b7388efbf30f5e6f96fb5e368b65990f9f4462dff23e1e2ebec8d7d9fc5d964754f652ed6d6d8fe4aa6ff169244d7e96fb9d1da0ba2da1368baff7df0c23b2a5b86d9f16d4d74f64af88cef309e12388cd2267d75a75366bc4d1b4cac78e82b9233a091d63f69aa473496802944af888e98c3ff6f50cb92c3791c6f0bd33a92496f12982ebb1f58d7fa10eedfda3da6b0b49d9)))))))
(br 185
(br 95
(br 146
(pk 8 24 0x2584cf64d480d1ef344a0a5467f73de0dda20e1ffcedad107f61a08ffb786d87b48ec651bc6f48d3940706338452847ea695d34e38228f7bfb3ffcca483f70fde5da007aebfd2aed2646c3fde0ec07bdd1920d0f694ea128717b0ddaf47eb3de3791dee83a62943c31c6fdb2a98c7e6d384f33cc6a59d7b3453f51a80d04e4e353652094725137b89afb29794eca907120c4899c521b058bd3ad09d789bcd4c4d4b6f7fc13f314951f9e61e7fb4a1e9556bcf58f78487edbf)
(br 158
(pk 7 25 0x21d16677228d592fb44bcb9d6acf8128c914d512028fc87fa919b53cc6dce6570ffc0df2f64f63c067f9ec987f61f4bde0c8bb641bcca16b50f14ffe87bca25b669fb451f0448e8f4192b9c226386de46a261aa7b6c77ca0b1254f16d185ae643f74286d1e50fb8275541beefded5abaa653cf387ed)
(pk 9 26 0x1ec5d7744b6de4779d11b0e464188a59f5bcdb3da24fb36d692d4cc67611cf6db7fe10342cc94553324068753837f9cf99da6f18fc93ea653fcc66d2ff4113e1676cb4488e528b133941a9c58bb090243f98cf3182d12a6fb76fb8d34ef24aa17bb806350851350e5282f32a71b6d1287819525b952c863ef721e743b220ffa3bb42d4aa10a12e18cb3483d12f665eb1ec6c1f7f9ee28876117a9c1a11c71f5306d4a24e36f546ebfa984474163a9a9c5e4c9622894a89917ac7d23b860d53fda2898146a1f742b7a4bf3fe5089a037dbeae1a3ceed2069d8b50ee04add520f303dd59a8f3546c067292fb7c60748463238f3e2489b3e4b121167e58a11ce6b0a589627ecfbfabdbdcfb79a8c33c64447024ceed525573267de65a1fbea1b457b80c8e659553830c6875182c2d4d63b3a8ebeecfb0bda08f7b61f8acdee0da467d465a472b5428f6367d69a1ebb7e613b8ff05afe9c3436f74e867db188a3d2473ffccd25e18647a61e6eeff0ded2289f23a7462635fbcd42890dec3879196a8ba5e9c0935a25f53b0ecc74e1694ec60b5f8c4ef522e987463197847ed7b01)))
(br 107
(br 183
(pk 8 22 0x1a134283fb3bd2c86838d3f68105de6b234a0fed7634fdd3c43db677807846cd54a7ce965a4c642439d7f320add955378686d3b2f0592a1d979989f18746f3012c918d52119df887bf4aa458ef32fc1683bcd8e9f2aa33f268417966192ed459aaaecbfa353c51aefd85ea7bee7584ca023ecbdbc3b953288cbaede953bd3d13eaa913cbde8760584c7f308b2c6b2aac7ed12b47f52aa962205cec8c234f1f5ed3ae92b177d889990bd83c77e313186cf2233c7b2d05ccf9780d6a8279db2ffec6fecf0be7426cfaec87413bd2c6a6f691893ec201b23c97d32ab2a47)
(br 199
(pk 8 23 0xb3907aa9d41f9a0b4a5564a45a878332ef25928ce52333e4e2faa497b3b05be77a0bdef86598c8c7224ca74b0824c30689bd91468bc4aef0bf8665deb03c2f87b48476d745d0ef225a4723b84a379f6bec7785ead619245bacb6e290cf2ea02930352efc4e8cdfb7997d57b41f10acaec0d3b4bc8f4c2483e474d6462d442034e842db2f7679ee9488eb462ef5967b4b34c4f986224c0ccd9fef4e10a96f584c3f617a0df6dff5)
(pk 9 27 0x18116a7a0b410f8ceeb11cde767bd1c149086ba14c34b3b23fea4a08fc34f52d2a2dce8e9e90bea8f8300b830d5dbd8c73a28d1a1f6486b869677bea33d7e6f5d1daa7bea5d4f4161a0d494371f086d87994bf4f8cdc305a0a597877ee46d914e2f594679c0b862d4197465ecf5d8fef637d91757eb2470d18c7d86dfa740682ed13378852a8b085069d37bb5f541e2f4b2232b1c95c306a096a1eed0120c7d068a8c9c80c4ca2e0b4bac95db204b408ed969082d0de8518c8119eef2fd16c8b2c72d087dd3a6df56b16967bf2b7a8a11f6c2d95f2fa821797b4f53a8a0b417587ccfc18a6ca55c08f796afc6682d28d3decbea4199e02ed3ee1e6d93eed4e90287842b76505978b38687d046a9d4570db6b253fef0ba8acd8eb2c21f2f5192189a8f450d254b149063f869132ef5c33df3a87bb5f675fcc3097a5816c85e8476c34470b4ec2fb2c96f08fbca42f879651e4c76c3cba82963b1bef511d145a21ca4a3b48421bd47630cb53a23a082e540b56f9d3)))
(br 195
(pk 0 0 0x0)
(br 83
(br 183
(pk 8 26 0x558eafb87bdd2c7619909bc5b758c26f655387aab1e41d0c301e3b10be8de464bb255acafcb738c6ae7bcb9d845e87bfe0cab3ac49da30d06debf11e9115fbedbd19c3ee75abea8f4f5198343ccaeb995f5bc63c665c2756934e2c21f73dcf386c984438ef60085de508d30588caa836fda45e9dff39ee4eed06f63de0cb651be883ca4a83f67931b4a0e9d67cdf2a4ab0edbad1247)
(pk 9 28 0x36c92845eecf61f0d594b7afff0b4bb177bffd0f833da1e5fff8ce5d37b9dbc61ab5464063c6c2c94b41e45f7758762983bd437c75aa0d0f62dcedea0bb5922f7fc390ede41d3993672ac0c7bc261c72573c47fab6cfaacc48eb8720c3c87e121c0c7d3dad5cf75c825a8925638e7dd15b7f64aa0c78deed59cf6a7d21ec21598a29b3832451973b08b3d9f76f54672830d9072907f634a85878f7da4aa25fe8eb0acb9c5386ec8bcff836907e25f715947324d8785da5917d98d4e4fb0c830c8ebbfda506fb43d2acaf630cd37efb0e41b49ed1247084ba3b6d8b54e2385e2d0891ddba5141908ef63d8bec836fb63e1185ec7bff297964aca1f061aea30c16e5e16b7aac34214767bde5d42f37ff108d2def2ca9f025991343e7d43c19c984876fb22511a47bf0f9049de619c804214ba8310a93bbfb4781bb608c6d53c435603edf56d2446e9d059c4c76325fd83f94966646bff1743f2538d0efb4ea35a5bc884835eb951e37bf0dfb6545d43b3e6f7762cec352233eaedf20f1da3ca187d3))
(br 89
(pk 9 31 0x26833c232dbf1fdd65bb61378b6470b485e60ff6c7a942b5426abb3bb54e33e5b1482bf89590c25e32cc8b64a8d68cb2a25fe5aeed14e5f57b3990ebf3596ee9a9c5bf472745da70b6996625da33df53bc0408bd9bd5febd5426319a1d1b444fc0a5a9eb547976213fcbc52b767ff98b5b60fc5a65eaf6a72f52d895239ee24e71e69d8498025e65ae1a7a3383390d581ffefa8357b8f20bfd1496994d954e8ae188bccbc7b89753b155ff758b6fab54baa72988f65f6eb876e64bb0ba50aa4027b50c3c7511cf66f3ffd1dda360ee1eb2fb11cde4d62c9d48e19d9cc309a467da659c8b887d9cf50b4ba22e3d5d721d50a66b59d7e3d7b423c48b676ea825528ef3837fba8ccbb4ef475f6cac26f3af4e3dedea0e3509d902bcc670f84385fe5087e87878f55f68976babd1ce5ec776ea397b1b1e6ea1ebaaaa965ec4d1ac75ed379359646de8e236da262c3875b2539565798cd062d955892dd9f5fe41d1d62cc36a8543c7d43ae7b55551680f21efc9d5548caaf68b20b7527aaa9f51f0f638ccb760fb0ff89542e67f9e25895a894dff6950ea4c84e5eca6825d59dcf4a80d9433c99294dca7506a794fa312a96907f659b56d8a766248eaf)
(pk 8 24 0x95640d0eecf76c91e34f45b2844ab381e825fa8c5e6f31a5c644d8e2dc3df97541fc1a32e787781fdd8d573b25cf0d292da58dffcff2dd2d65867bc4b663dd61efbf1798c1919c3682a31ad9209312b165ff9a0ef196709871d94d5562e43842c3978c67b0807b03cc3298319dd610f81fef63b09d8766a77985657a06b08bc6d5f80dd501e37703fe30ff9e37dba9ef07c1bb3aae7e9087e659f1bf7639e61edeedef1b86996f539e3e34f3fd784642610fdefb23d7868d99f7af618465fd2f55986ea2dc678b5cf517f67230ffbec067200f9f30777e618da2179bed56a4f7ac9347d330885a44d64223ee1876dfb608a1dd4d23f29f42bad1adb67b3aef2528389))))))
(br 107
(br 209
(br 146
(pk 9 25 0x87ca449f2182cde79c1a7441d115f0d69cc779a9d06c60532fbc2206019be5a988b383b65a90d5a050581a44be02c188e9d08498d45797d3bf647d3950f3446bc4779acf28eba38e32916f10daaad9458fdc61637927d928113ee411c8ed8fba22bd7ec42386b1e164ecb3de21f3181f0e5f31bee2842dba6116191992119728cd46fb1397bde5842294b1fb0d40d4ccc950861c457d4770e4b87e9a9dbf48be8356a0efb0b99f4b8dfdafaace5f1a9670d27ceda6c2069dbcde61e7912e5f4b76f9884662682f287e5001d87bb76649de37d150710a7547cc46bd4995b44db6447791c4b4b92fd7a2ada3311c0682f395b6ed35015e5853a0b1da7c769de97940a9ad16dd183fa4c90172a0c5a08f28545b461f3283f4f4805cb599ee6a7bd1616f1deaab664d7885f539135376b0b4b6d3bf65e1083e44163317a9c6a5396c909d8886f798fcc267f418441453957bc11948818461e0f8fe35513384c4294221f7dae887844e9110e9bf)
(pk 9 28 0x265787d8ebfa8b6dbcd063305a5c7b908af8f23fc8bd51c8f7119a09aabb44ed9d962bf99318443487f7b2cb884955bd41d8562518a5d08498d421b282195075e305d101f92cfbca2927be5495d2db15f474e439a1289105b35cca8e591896ed79a35a7be98cb2caf2291513494485296ddb5390e96ad2bfcc834922f0c57e128aefd9d9e0b65d5b3a01306339b60b67d74e1e10ecba941d85d3238fb40a5867a33890e454e08a7d46add5004aff54a3afe0b8cd3ae641aa435a9e5bb2f8079bcc6ad533bd4e76117bbced8a6de9728f6c0fd3b2a74e97c871da1e43d32f9136c01f675f8d4baad61a269533bc453e167da58f1b0b240254ec66df1b57e2d103b6419151abcfb14f06879d700d2f5b1e31a8672153307e1ca1ad1f32f164a7b62f578df5a9708e1a8a21af8dee1e39c1d63e929c9b16538b5a283e0ee51c313f942f34294f17b6d6416dbe59378126d9689f0f74fd1a7534a34b797fde12d103728bccb3be62bca65ea2c7f07d8d7e26025ef0bfdcbe3bfcc870f01))
(br 197
(br 146
(pk 9 27 0x1451d0148845bc06267b28ed8623e36ded486357986527b6d968a47024f55e51e1c9f15f9f19beaad99f82034790843e256eb446f956672266f01b34348d610f9566deab60528f8899bc067656f481f4b5287f28f64a0986268acf976446f331ecd4621ad192a949ee908842a3cf9af568d434226f1897633ca478528623835459dab34f4816493ef75197626ca73471c0b65c2649cbc898af75d9f01a0e747b06c3c222f31907bde75edea7acf96beeca054eb1d14c74e9347916080cf1d210ed81670f03f6387ecd278b6dbd2d0a59913546cfbdc824756c21728f236d4b54b2a792667d9a8fca2f1be285f0f1ce1a67d8e8f95143dd2b6ed58592f2724199a7a52c73a390e4c167d9cc12d58f4641d695a17a21a81a1ebe10ec48d7bf24e4ad819e39472ca605073188d13ea2fd8862e8398d471c034890b2a0e295b397b95ec92fa7adb4563bbc6186af70ff3)
(br 158
(pk 8 25 0x2294c5aa33897caf5eaa2b25fc9b5674fb0345ead75d3e275d7e2e7da8e5143d65e6a317bed45844ec27f5589dead7179631162834bd11a81406a687944bc1a7ddeb5b06b463c22cfd1eb3195ec92f8bc4a3e1a8590eadc18141323e406a6f792ca3e6c851c851ef7dea3c72c3cf3b645cf39e945f6dbc736d67489405972d7eadb5158b16f7136384c4484bf350891f06b3e4969d7118906ca9626f25ef62ca892ac44c7f75947ee1d5a3da89da3c117b5922ebf31897257b0b12cf422f2e1ed9e6983fa58e47)
(pk 9 26 0x67a24698ba2f14b366b78678b314a09147314518cb5464f9da8b789cacb8b87dcc90db63fb4ce89955d0a9e27c66e232b7868a331b1c2c8e1b55e6543db74c4ed141af91be632a7cf132a7c5a67c8e2145a6009ca83591a8b17a302ca346824caa2c048982d0fd25185aa356696212bcdbee1bd8b87f2beaf6591060a3553d6a8203615962e8cce5131299bc58b944c7ec82a37ded90e13966f70d94338168ca2c3eaf28b0325e916fb644311135eeb7888b3247c78cbea2a6030d484670ce7bdb4527d87ccbc0f9788841f9bcb4918a6d86846c916c487fa88ff1579eef24ee51d95ec919d062f4f43ead82d84f219e0c1a49b241a5f999446090f8e136110fd92d95f663442231d5b0592688fa3441e9f653cc1ab4cf82c21c5ada1a2579418355e652f20c6a49a313bee83568da0db24b64a3597cc521b60de7c30c696cd11831318fd9f784578fef32959b17b15e3b66b1de43e20af54b16454fb6c65834e911307c0ca39251b2e10cd0406c75fdb6e652cc6761fb31e9984976345d247bf)))
(br 158
(pk 8 31 0x7bd3cb5aa29474790d3a1f2bd562f01924f2f64a7bf0cef53d5a0d29c7befc172dc33bca25f94c73121e7a4b17c3c51a300b862f454f56562be2528e9e7296faa1ee1ac53d0580d658cc7d23ac97d57b9474e9d05d7515f52bc144325ba2e57b5dbe7f5ee3dd6d630667d8ebe1749c796a8f1f1ed4e421eb3d693297c3f0f17e632cf2d44be1ff2c589a8c928b6411ececa064458d908f5a2101928c58ed28b4c311325d386beacd5b2b63ea6d2030f5a707e28991db1647c1f0325a5cf677b1c6706a518fef4b8353a2f7b82c671a928143079187acc9736fbbf2862a74b31ac9324b6225116f473633d328674b14056d80f8665142bd97d64070ff3)
(br 164
(pk 8 26 0x1f56bcef452f8350f5970db6b153c4a795893b7ea49f3cf82478cf3b6c253968cd0688cb4e77bcd638b34346814e93e332bc86e19dea798de40adb6943cf72cc13f4e2dcadb79ac49d579dea7946be6f9e48dcaf32f25dd9eeb068a7bf6dbcd117c0794e5a41ebd1ee679ed645edb43da49994b1a73117eaf318ccbe82c25165ea758ac9b4a27b41792fb4a8d4f70db78e65a62933f4ea7b548a62a07bea3346994d7cb8af0d32979e2b70d40cc110d153016a3b39dea787d3a350d72a0a5d7a47b3e0d13f660c87b2af8d395075ade329ee976fa700f3bdd65135f1ad528e9e8a51b86b53bd4f16979941ac651d91d698dfb647)
(br 170
(br 101
(pk 6 20 0x32e7d29246af735e7be1c7b7520f4780cf3e1bc883f363b0d113086c8538eca5122f7823aace93280da50495ee75cd531d5c3db)
(br 65
(pk 7 20 0x1c32ac0658e3d38d52caf32c17931c8e0fed92eba11f4857ca9356f2bb3dee2bc8814ca5a4bbc8f8a42c831110e492eba468899c70fced821ecf261308e3d5997cc1579c2f63cac7dc921310b355b2dd80d06d2b14122c5d910631f9ca65c714b86badb593c9e40927b8e445b9d9e424c1a90f1d96acc9f3a25589d3)
(pk 9 25 0xcc06b5f6d1bed0847a308a55438460e51b1a1eb22bfcc219d2ca9d0f2cb3a352d2adb0190a0e2a46e13cec44aba1f02aa467c6b592cf8b15eca4c79a8d88c36759417bde2264aa22a490fa5c03a7982cc7b15b82a4714847caf3e181fcab179898175651c1d653b1e4b18e2767ca8788b62d2e8f003ab711db6b3e49a7995e96a762c4c97c123124978a34bc718ba233ca05d9cc665ab07f6d3a4b03695943cb10af98f3caab2f3c99cb223aac0a1f4e9b7cf39506037bda52adb43de647acea94af47b7a3df96a9b76751b247b26cf84c845390e501a081121f796e23a3c4c94172a4bf5a0c6047b0f9812d0595f6475878117b2c90d160b2f31d2e21f3274a52e594ef928e2565f32c5e60caf03f2e4725f1cca97133192562338f20f8747dc2de5443f713108cd5b19d85e6132f696dacd3)))
(pk 8 24 0x992e878854415331346bca8a7b08822579a394a9d2e54a7b1213bc6a0b944cd171cca0663d308ed8228fca8aa73d98fa4058d1a7de0641db23d972433b0211a23520a0ec5bc030d69c62056db1d0719d15d65798c0522654cf992c4674cab38c6deb14aa2afa08841931ab65b61f4c4d4eeb45418546ae19ed440a86735a2cbea23353ab4926df05aae8c0311ade1616f9258d1e8d3e0b7cc113108274447065154e822dab16d0be1e529d44c4659743f4806ab65131bf48320d2891c274e8a326ad95ec0bb243a8e9e22d19e5ed4557459100682f90192eb51f13223551b87b618f86a71e3455101253eadb6032da458c9acc62035370e3428f9584ce65558f9a19e816db9661839070d72c3c0553a8db69e91f32f))))))
(br 101
(br 203
(br 146
(pk 9 29 0x607845bc2aa231cbfbc68d218191f8273d2b9cf39465f12161a241ff07fde4678b90c4c6e701b09c8b7ca379cb299debdef30a8909d52e8fa628d63ff9a0f80dd65f0fde4f2e7a54bc494ca3e36732a5e0c1cf2fe3a7a7890a9a37c8c4b741bfc8d2ea77bd87cc3508b08fc999f51a0d84173aace52698d7b30e50fc2acd2fb25e2de3519c669ea8c06f2b398144bfc78d1f34b9c9ed0679265e3ffde43395179b0a24960e416912862d54b178326860d122cd08ff9a53e3ff173a0318f124c22a3063cc14b89bfd3b4c26d38422837fb0bd9e4e78c683e3a0e8b3ea6c20fffc07e77e1a85e0b8cc1f798cd0722a34bb9e8a983ee5fe27b625197df125f1aa9de4e4224c11233913538dbb673f99ec7b831ee7a32e07a992bcffca3313ca7a5ebb)
(br 158
(pk 8 21 0x1fe51efe5e57b88c96be7b9318a9e6310f46f607f1e3cca1a2db3a4fd33fe7a3191cf2a25edb27aa727a3f3bc1a311797ec94c3ff78547583ff0f80d2e3c601e2309a9c494e3acf43f38d958e977911fc4f789a8c34a7e19feb2a35abace791c5b70de28f6906d12c9e49979fe23834a7cfdb2c9c38310bd8f2f64a9eb1c064ecb1b93a4f4dd2c95406a3a700cbc2fa6698f25d1645994247bf226390637b7f81ffef78967ab51e33938178a3d6406e76d965c37b3fe9837c789f3)
(br 164
(pk 8 20 0x23a3c91de71def44f683135970270d4f81e3da9d7a1aba7297d658c28bddc0a9f476d2089b4ac624a307e16b25e9444b4f3a11e9e53bd85a33cbca313e63cf03d4e620bf29282db66f44bc5a564a2ccf9a6a93a169663688e2f37b1d463111a9e9f1d0ba595fe692741745ebfbb79b6def5914f2faaa251e2675a65128c19cad5647b5e93aef41589071c5e936d8a10d68b2b79462462ffd12cb2e5393b7eb1f30e7ffceafa9a9)
(br 170
(pk 9 31 0x15527908cf716f7103cc0b4b429584ffca3508a49c8468c523dc1bc5cf4488d83d1eb2119e9a567161fc68f6173a113108bc4dd058e033866631c8b86114ac61d675c3266cca0c062616ecb86d23fdd4c0b4d9cd5f707f1ce1c380683cc2b3e2418865c29594ea5a2db0eba53aa3126510c2dceb1deef1438c48adc6554f8da1621e352e3d416525bb63d1d394e538ccb9935eb68461b81e37288fca7702257b1cfa25b3824fe06f0c9df16d9c896c80d30f0d643f4e5e90cdf18f462437ec7cce7d331665799cbfcc5b9e82675622f5d6db417fcf4f3cf9ef2f506c9658b8d23444dc3e108999e3c74ac8181fc5acd307c42b16091d423459f8320b1c9f2f54c1662f4c796d259a74cf116908fbc224a03833fc6ea489115e912db7facd3c1e27c9674652a6672c4f4b7448cc49605a507b3de2468585b2c5bf0dee2cc68664de9816d2e1a080cb73cf8947259968cd4e1ca6db0d6c9074d161128f0d9f653901a9db6b250aa63afff9995fe381f36d8980c66a72e5e36fcc7b93df3834b4b98d8b3bb11948fbaceb892fe2f1a0bde3e880c4c29a2317fd339e6d91d247)
(pk 8 19 0x51059ec2de8cbe89f71968eda0d4bb8249e9689f694091bc8b463a344b6d2c6e11bbbf13a985256489268fa66120bfe9b78cc479ca0ba9e2c5d4588b059970a5cf7338c4093cb282dc33c62c81237b8c5bffb9c03c1e44b164cf72dd45d9c96167ff93c87dc3db3343471b6de4f184bfff701e5220eb81ecfa5ffc3ffadcf38dceb52f1d10433d8928bc5854e3e6db8125e99ec33b959f3)))))
(br 175
(pk 8 21 0x5afb7988564a4471ffe602a317c659feba356e194404838c80d1e1a929025ba0dbcff1785e367eac625b3fc03e6c0f17a9d1bcbde7647fbcdef4e92d5836a30624d918910375641e5bb1b5457651289798e5cca9d2f4864208ff8ef2f63884bb20f26514bafe5d97af73ae2f1edea90e3af5636a74a42f2660466820b25d3a024baedb6eee24ca5ea474eb3eb28cbec4c8649f1)
(br 199
(pk 8 22 0x51a6977fd86b1e8fdd9679910adb29a928a6b17746f72c96c27126f25b0885b626728316d646e5e0bfbb6dbc86ca5f68344e6897eec9d52b2210a1832d8429d77b1ed1206ffe994f074139d5ab082c6e6f41b9ddda09cbfd67aceb58a9b25cec2ff3d8b6cd06d4ec8326f019a62d8b6885bd38217afe5f497ef6e72cc9079d71b776d2897f986bd585648cd17b9a7ac4737af42108b7b6c6e3c69f4291236f2f722499e2214b172521096cb0d7e6ff383a10b193bb7b1edff9a2f60eac3983590b683697fb6d66593e0d611b4f16f1764718e3a7335623a36d79079e312a2eb3d1cca5546d2ccb267475c1d742a3269893df886f21c728fb88ee916d07ddb36f5d5)
(pk 9 25 0x349466313612f1e30e1e7c94e5e5ec3ec23769bf17ef67f8df287d762dd461b9a87d0672cd3af191efff0be0d93ced84a3de7c02733be64b8891c83654147d586e00b7e385e6367c67f60a12dd9873aab8c8bcde73b2b78c418d911e33ae7fc648f4badc5983413075bd69767f7618bbbc591e1fc2fcc832d63ea8bdfb16ecde886e767d17428315bff98524375d89946c9dda19a6ace0ea5c8e6dc7d3355b643318da4d6d866f625ead125d8805a11b5f637bf0b40d61fb6647f1bb42fb3d41620db636c2b2372fd2c6d18bec47a2779bd420d7dfbd98df61eb4535801d537d18287fcd8b89b6cf6b1591bdf80f087ab9ac5fff836337dbdb6c47cd1ec2641a37e2db1c4766c48a267e74a32f7e778dd1d189195bb25b62e4d6618dac0f00f66bed9add718e5aff2fecb3588e6fa611005edc1d5361593fcc4c6330677e42bf98619b7907ed9ac478b30b6410c47c4f91b0466422090e10d9dd9d716c78d6bd627c6712449bd17a39124cf6cdab52f1))))
(br 175
(pk 7 21 0x1358ecbc5e636d924fa8244112fa311c6df0118d282f0b39f3ab10bfffcc4917c1ca3c70cc8456d2b6d47f631e120c31fb6fa24692ac42f014141814062ec98858e2efecf3b6f7c48c6895295)
(br 158
(pk 8 30 0x7997a59deaa8fee7475f7edf11de675de59f5aa251e75efb3bd193ef9c4c892c9676d784ef9bdbed2cb72850b301bdcf1059842b555b63b9eb5479cbcfac32bdc3afdf63563b1601e6bde261e95309ed9e61e23de6fb837bb9d8e03532578986db43d8c5fadf02de45f066093bd8b53c268305ab64aff43c16637c6d19cf62f11d1e0d73ad483f32236c8b0c4660db6c673a5fdb1c0129562719ede51ee727499d75a877fec7f7a269119ff6d92819f35aa3c16438db1c3bf72d48e11e8b1ad1395312b9d62a62f38a7ca3f647b4bfcebc18f92ce2aa98912533b7f8c7e60b5193e71474c3ad2fcbfa2f31ab9e1d7224c75d8643a7d1e033cd2d28c6e4278e9e99463a3a43d91519de8969715312ab69eb1d4c06d27f4e46aa33bfed5a3121)
(br 164
(pk 7 20 0x39418bd1b8322e19cb4c30f0ef4bd8345f98deea43bd48a58cce2f434a319d5a8963a0968a53f446133f99e74f3886dbd1aa790dccab51660d1d8b90744d449995a716db162d638a2766728c671bec64719f8d26474f327e74677d178a4336f1bdfee282db3e8bde6aa98863189f5b6bf199d8da2f7b8ce37d189f8836f16f44d2d0a59917ad504d395b64a89137f94d3)
(br 176
(pk 8 19 0x64f0c83cad0bc4c6c2779c317ed0f9e49de7665493ce9e9664a890945044c76ff16b4a1e40b786fa279867f3060306f9cde3c58a33b62c07e27770f1be0b298b09afae8b9906942a0cf11b32bd933c44d1243cb3cf6c624279834e362d1edb43c2df255f35b4312c5d12c5d12dc4c061d91dcca0df9136d062675ff82c871f3ae1e6f288db99018423b37b994ea257f07c2d0f61a3d0447f7399189de63557ecc2696f615b8b7c44d478ce835d8bbbb6488504e5b626ff79d3)
(pk 9 29 0x85f62842230d6715557ad50598e05f98941c8636441652962d133aeb7d0e7f9d71a72978b1289c1db605b18c98d3e98c16967f832ad8849f226564ab7e3e6743b21d7a0b6c5ceb268768725544adac92905b42216aac4c6db63b866d081f5a13a45d7fb034a58240a3c3f9bfe741a3b32adcffe79b1741b420fabc67d1dbc512b7cc61342859fe6d47b1cc12ad41338426744ad1d989e696b11b4830ef4a2cd1e8d225a14232a79c6405af49d223b38b1626b421a4ae3845fdcf3a325d687d5e6b7d8b9d1b49d22b0d65a149d7170d468d523965333cb7aad137d52fdbe07e1c73e6ff1b40b1b3dbe4d277dc36d558e38e2cce06b86339558766fd8adcebde139563b487ce423f61d7f32c236239339a5627392421947dc319bbb7ba188b03507f3ca21b53e62f65193e52f11271c4de6fb5880dc3c27dab58699065fc3f3a820b277664668d4b388ce06e0eaa1fce2d79554e96987adb6890893a161f142c6763881a44660b55436338dbaa47))))))))))))
(br 169
(br 162
(br 140
(br 121
(pk 7 28 0x11e0526486ed3ae4786ae4ebcb8567a92fcf25fea6ecf4dd330f5955acdd73448e62a11397d06cb61d7b557466737d4d5dd448546e1a6e8af3e083cb45d4311a282f2e7d19925c4f4e4b99a254821ae86864961578e4e5dcf06e2ad67326b2dd7af588a3633832ebb253b3e6ef8e681aaf0264eba8aeb2dd7a935bc4bf8b55e6ab34a12bf99229990b7275ebb8bf299783)
(br 126
(pk 6 19 0x354fe98f4620f7359c6bbbada4c9739f3c277a8ef83d1e8e8bd3bd312c68944e0c277d4f43ee7)
(br 146
(pk 7 26 0xa341b8bb74f25e82bb47f6da02bccb474f28679638cc56cf88e4a994731697114302bc71cfeb2506e7ad482b5a63efd8ad2856e405391f906f15321a5c3f07ee7cc62c9aa33faf319c6d5dce2fb24d4c7578e49c6be10f84c972ceeebd2cf4d2d550fd9a016d6ae4b46f909daa3737c274e9e92c7c26fa02f384d3eb933e57bed4c39d33b8395)
(pk 9 34 0x4afb22dd159c0901d2ce2d59957ed22e3a5c0ac1e9e86d1edea9bbe450898e25d0d2bc9fd9757037ecb3c1965cc2a59bd4f2ed0aa0dba368f262f7245bbc84d2a3c0716854255acc1fda6b89eaf2c15ef8bf96dd77d1e155f09b9a0caf538225e709e104d83eaee416ea63c686acd3d3996a760f19d46bd5f6c2ee31dc9d1ca305405dd35cc78f28c8c22a3db89c51a7ca46fad4b77708b022fba3b78e5aaa4c7722cefa5e9b35570148d5bb34e5292e9cfb83799516add39acbeac96f4af4bd38b79561738fc2526b598622a3116b3b7ac9539674a92b9807d50fc971566b0895dd2fb93363c2364af3ee0df4e71f20ca792c34797478e22038cf8b6bfa5eaf4e63d161482f17375fd39919b253958c79755d6b4190d6a3663bdede3251e3fb1bbef79534c5df71e6e809312e687c0541f38c7269eab63319de77a02d054b9dc6cf554171beacdce4ad16aba0e5a9c990c670fc3c6e75667f7c87d9f53e40a9e6baaa4c9546fb34eead8cd3d468043f5390d57dd09f884f7a1fef8fa2da0e83c9614c8822641eed7d4195acac3b6ef7caf66ab3139dcd4dd788892aa6f139fdc48c796256efd8148b6d1ccd4fa8938d92b283f3))))
(br 160
(pk 9 33 0x293adbde2efbed6a2bded574b873b9e8cb352f0658156b39cbe951d2bc76ed7e54a23e0da11a226e552935d0708a3c4d6a94aceb5e6b2bc978c80d970c8bd2b01c97f17bd15bc83f91f41b5bca39c72d072bc6a8a43ef8952e8f51b9d144ded921ab925c48362af160915bc824d3dab7649c8e83e8e916cc902154a3b0a68ed089aa2ce4377f41a83aae893bce28d519d86d6f2e8b5cca89af5b4d1da127d85759190ce44d0aa37a8e40a0e536b84eaf448ed068d1b9de6f946455184f93ef98eee13cba0c235d96238a4be7613f2f42294aa5176b9e51d06b273ab92ece454b93e1d91e992cdf0da577e1192c1908c075eaed515fc5a4c9f6ae3995258f947124b61826d16f22d96693844935f78a0d17be57944eca2516f3941a2476b2236b88f5508246264a26d5cbabf35cc37689d1e2fcb894275f2919e370d25c7cc5a5dbc115feb6698eabbace4deee7770609f1c3f208f945dd67265ef02847c8452e6b9bce6839de775fa53928a5c4cbe5e88ea46fa0cec4127df20d5e139f69f7b3c94757a64b97cac831cc9c83773955c97d53bf2c5ba0e9bb47d73a0a0dbcbf418acde56ac5f1aabe7311cb4749f5330c77b7)
(br 170
(br 141
(pk 7 21 0x1142ee39aa446f9d92e4b9aaba8b8edd2766bbec275bbe228a363bd9c3ba628e5c51a5993795f255378b36244ea51e737888b8ef78168d6755436cf9abba8cad6cd09f0a9969fe3fe8d6d0d9487d87be44d1758b494dd4676c29ae524fa9dfeaa8766eb5a994712f7815859aeff986e41d7d4d1e5d1b52e563bbadfe720d6ebd9fe1b5383)
(pk 9 28 0x43639465fa2ed118ac1593371470d317ddc159bca916c8a47c2d0fa713729d929abc37b3892761d958fa898f26515f732f55b4e33ebcf9a28edf38aaab69ae8393792af83c5ffa8ff5f5278ae8ab8dd8daa3370aa552ebfa3caf29a6219d1d29e29f1466fda13b20e74d05e559a328f265789b066dcbaf1768ac83a63993911752aee0341b38a0ebe4c9f13f6624abacf987c59cbe1f25478df6a832bfa0cdc1a55cbebfb160d799ae1f285aa5a2ea7c5d41d308c895e4b9f5149c8b642313bb9076f46583e1df9ad6ef9c9072e774a94609449c955d20c998f84c5a8976efd91e71a5994f4a389f79b420d66b85ad789dcc53da25f9f88a276d0a54ee822633297615fc5ab3ba0ecb52e5662ca55e615939975061ea444ef3a3a70d7badf5788cc8dd9f5d159c86eaf28f7471d925f9834f3837b077a2f114c575a508829c8834bfeed1573b63cb8972d1b25cef2a06a294f7c432e9383b52af6e819b8c0d4a3765276eda63be9753846bd9f2bc1a72dd1bbd86e2753390fbfd2cba564b3892d6f9cd671bed541af9444eff418dc159ba5c9f964b5ff3ab))
(br 175
(pk 9 29 0x6641b466f53e09056f8a5dc8b64ddefa7a6ed6c8a23ff1429644966f97a1bc6cee26ff1ab44de3b3197af7bff1c0e37a5e54377e24b3ea3687e2d6ea2b78df6b56ca38909d5c6fa2e6374df2f423224a97ab7d8441e4c6bfbe41d463ffb07ece4b103f7e64b28bbe260714752223bf228c955baf20394d156c8f9663d497c26f18b8365e259f32525dc947fc8e2ae41e57ecf336b55ba16aaed501d1e6f4b907bc46fb22cc14bc50dbe6bf85bfeb38df9655d2a41fb4923a9579bffc83b416ea075aaff23ed6b5b2521b2c8da2a267fc54b91cac09ff8df4b87e5a888de608cee4e686ae95fb113eedc972249668623116880eef29ee3bab3bccfae2e5e88a27a2b24712ede5603bc7a7aae0737c1be4763013be2b09d19671ac52553be6fb2431f94bb931ddcc789591b48be6bb3be5dc190478ee94cb9e6ee12b1c7d41c12373c76f13cd76976ed5c8211d071bed537a29af2f65c6a4e4b2b04e5c739637cbb0f89cdec3df25cabcb25b98e6ee39af41b8317a6f876ef93acf2a2507715ba2b970fc6fa0cbbffab)
(br 180
(pk 8 28 0x2bc5b465cecbd59d6b768ac0712ad592a236944edcf4c6712e2d248078f180ea3a2baf309d5d12cd145be2bc92a0d3987d1d15b35ce8a03bcbd897a239eb5ae8f1bb49815cef7bca251456cd77de6ff23876a3e25786d1fd8e87fec9c7beb4181a7b511de0a542a86fa320d57232dad7538ce3a289384ffef3130abc59a15557aa84ea45657bacbf84fdf25e29448e399bddd06a708d9a7777caf53998ac2d20c36ae5153bffccec831460eae521f6af2ef7bc4236f258edaa8a4d62301d464e4b83546f6578ad76ac6f4b78aae0d20c57922d13da9caf41b3f641048c23830d79bfd2a06a575d5a32f79aad77894bb51257a99b8af11a3a97459b358344fb7)
(pk 8 27 0x5d2dd4e8935e4e3b7597f2e9afa61501c08dbd7a6bc193ad6e492b739491eaf0f87637adc2d75db3241e5bb9cb35062ed5c2719913519474d7bad673e8bfcb6cca3a8d7392958565aa73924b3512abeeb3edb8ab30792c99587f754e7b1bb30ca44957a254cde83069b8e729ca8dd95ec902b79de1579167a70615d384e470967d0aaae55cede8a159bb24294babab92bb7055575d8bb13119af0707107fe3b53a55c82ac9e3c1cde354b88e8329eb1ae132741fdbcc833788e8a723e3789a58d486aba0ddc272ee240aa3370d6dff35e5bb3e0ad329be83f7222cff1f19de505f6351bb41e1ef83ed315c1d3d20fbc66bdd6825201177fea779a2d951))))))
(br 152
(br 141
(pk 9 31 0x35f50db9e52dd9b065e203ab56d1c5dffe8f2342e017ffbe46f99f483a781af62720f2e29c54ef768358e03534177de4af7718e25b6237758564070689caf5fcf3071b84f94360c9de46c1a9f441dd150c4efb614c66bb660c86d0745ef15a0b6d65df1f146c33ccbcb939fda2761b7bdaa3d536328f8151e157b66b9e510bb9c2db8ca3143ba2e51dbed99767b358f53473faaa95e8380e0c6ed99ab649765139c6370da0e8a687c95907b4f266518d288fd4c22f99b6515ff8af0cfffbe14d989220cc0501b9a8ee7d4f0f80c36d59b26cba4d86cb9d70dfea0695e4a4d11b2eaabacee0de5da896e9ebfd7a0c661fb66037bde4c320ea2cdda5be3d4a66c94efc69af23774068ce6d5e3192a8d126e3be446e5a227be7766e4d28cad92877ebd6b977da60fa0e3c419b73864972b1046a8d3dcbb74af19b664aed7707c06ad64aed77732795)
(br 174
(pk 9 29 0x19dc955b4125cef7ef2c2ad5e6aa8695ea315b6f4e2fde44d684fb9b97abbb4831db361a6344bbe778af13ecf6ad15a2867df370dccae7ba77d2b4caba0faca756a2b7476a77f3be0739d7e77dc7b31dca787785036fde473ff555f519a8c6f4ef10354257b666ba9911b7a7b255c79972e8dcee5ea8b59bf0fedf9c49f3bd4f2046e83118675735c074a6cf6e4bef4a7e729d86fba2145f928bfae7a0b66374551816fca7db8adef195eddd4dce4da5e0d6a335930df6d501de7843b1cf3b73ad57f976cc00e450434feb9e0693475d2f7e4bf7cf3b300de5cdd63fbf51cfc437110eed68937db57129a81425833cbbaaeeb7681bb32ae83d59526c1b8186894880ea221934664d78146a57b74cc771dd756b5a88c9b8ae7bc545922b1bb66f639ea295aab519a9b2a0bce128b54efe75620fd9f72a17)
(br 121
(pk 7 21 0x2fc3b832ee7c1773c46e72ee511b9d06dbea722688777f0854b2e41b9f344e039476c886f80b064fb358ae9e03e9456a79df88ba03b1c562778c504707fe41afdaf01b366e51dd61257664dd9)
(br 160
(pk 6 22 0xd4a9577788b6e94ab9528efa1103946ee7da5508cda4abc8dac9d9956222b4d9b9aaa2af29a0fbe4a8194629e40d696668eef8151d37c9f448b6beb7a4378ad46d4551db59)
(pk 9 36 0xdd2eb34af6a8dc46779ae63518ef53d5db37d89de6894173b6c56c1aad95e5ceeb6dc6e25e0cba30f2bac6f572fc8663dd0defe57957fe21999ae29b76af672a176b476d99476179a7ac85d4a231bb660dac9655a9866bd128c125dccd0f96cc7a8e736419af9f25fc6ae118de5437ed0c32d4d8cf5406a35d35d2e5e8cc0acd478f5465ced520d6eb595e955fdfeb3bb5e2eb6ccdf2ae55d75e2a6c1ebd4b739b6651f2778a19a5cac77b66bf2bc0a0319d8573a6ca27630e549c6cc9c27118add6f13b6a80c7c2eafd8541d05460302bdee7b9c9ad6b67d9a5206ca9ae46151b9dc2e86853dc434090c75d81d7fb9ef25a8128601206a31f4f535eae257fa5c0d034048ee5d047aa8eae7177735e6c2df1032af1580d73db83b7678dcd761688fd3806e54c30d35d074780c33ff0efc4a46f56579fd6dd14ffd532da907d7df07c55eac57b9ad6ed535d738da377f86da3b68936e258b6488419e44a36c19498e8d5c2dc34c715856cc3e3d4feb552a57814a77faafdf15e56ed2893a256483b645ba45f153df607)))))
(br 158
(pk 9 34 0xeed9a980efb1249624a8c49ca4fdfffbc44c4e4b2b01cffa7b663d7cbefab4efa9f1225a27da8bbb6c8e5fbbe7775bc456ad01c4f1d1df23bbca7cb936d989ac76ddaaa2f2a66bc11c1a9a6d7f27cdc566180e3fd4c6ed596fb44996afdf3bfe2270a7f32f4786cc31b89f53d113f9f0efdf5fc9f41d376867e728e38ee1dd323876372653bfcaca60720c77cdcb59ac7a89c57f60ec572e8f769dcc39b2aeff3ae8c76b47b1cf29a1aaa5d124fbede677dd17f5a16869289b3e24bf81dd12eaf4e9e8f5bf3dbfd8ef5e22e8f3be465fbcde5fee2e838a9b27cdc0d03b6e274bf3c19fbe77e0eef29aae7725bbeacd670d98c463d57f5b49f7f8ede60e9e36e6e4b31afdd68f0abcdf7df0ae6d5fc305bab45f570d95741cba89448e047a3f67b1593823d6af437c925c0c777e25bd8695b9427db1c3dd559ed0c49a32b5de51d3c075d0ee4715bbec712e47896dab61714d55968375a28ec4e63249ed45ba9ea9de6a7afd476444b74fe80d7f4daaad9bde41b1fcc9acf32f36656419bbc92ffe4b0dcade6fb55446431d9de5a1122317c556b6fc9fe5607258779683ad5cec7f33bd1263ef84d455fc31b556be21)
(br 160
(br 141
(pk 8 29 0x14ddf131b95e05952df5689a34a497df76b56fca6de2f94b346de24ab552cbaee1ab2b36a34b4f5920379224dc1ca64a579edaacf92a6e0cbc4be7227e0eef9580d0eeacef25dd74fad497efecc9715a5baeb62f1dc95476579cc94976af1b21defd6a03889d71da0e2f78d5415e2e2822ef443ef7daa1576bc89a8ebc4ba7737897363b3eb242a0337ecc960756805ef9b86e5649146ac6d7da8d2c0644bf8b8e77c76a64d8ee54d764917de79430fc67258f929ecef1178b3566247701)
(br 174
(pk 7 17 0x149599adfd197e9f28e5d1b711a9d99edf6222b12b0c77593d80c8476235fd81cc289b788b64a6975728f596735193eddc567696b47542d39a5f881a67cd7be2ae4cfa9b15a9a327777df72e1311a488365556f099cdecf23577cefa9892f)
(br 226
(pk 7 25 0x12b3601a51ad27971b83b17276cc77c19de6dd64bab827ab5f30b123660d97b705ac286b662a84e7bc90de0341addd14f6c955c9f6c1bc86a2cda964ed992e276ceac984e77579049cefd99ae9b0aa98dd5b64b425d55d061f8da8aa2418deae8c7187d46db77c5f272f0de4e7b2b22723b)
(br 180
(br 217
(pk 7 21 0x26ed418b514eee65b730d9aced463776edda50aae1392aebac8a96a36cc9287506ee0da76ad25aebb762d3bc6eeb96613b470ed46e64a1568ddd6fe92e24892df6e3fb16744ad9b04abb2e1b65afe8913177eaa341a6cdbca8ef656b1bb35df0d0bc7a9b7d99bc0736d577923a07569398e76379184e3bcbe8c16d5c5e8d7964efb41d5af80dab3bff6d9bad6512af)
(pk 9 25 0x26c4c26716dbec6d0fcfeb25cc92a30f8e62fcb95354950d4a6decc0db255f7c732b0df3f6c979555c5e526d1ce8de4979613ef9190da883574a20fb9a6caf288d835d71df7355e7a3ba8d6c6192bcaaea21f7dd336d2ec9469668f1eafeb664e39c4896e7b7614de868ebedaad09fd1b9de4b5f4d8557967c2fcb62cbc5d17d1947b31bcacaf1da4ce7a21b6cdf6cd0956894c54dbbe8325d5ead851cdd639835b744bc8e72d7ceba2ed03693142f55a2fd8762b972ac5eba6f18f88f4da32b5cb9462a55b37bddf15b7807514a44abc1b8300a4996db1b4de5792ab3b303a0ec34fea59746ee75955c0fd92f159a556f2074acb21f4bc5378e89162497b7a704cd3b8ac95f6837b12ac2ecc5ea20525521a8b251347451967bd447395db04fb6ee43615bc4a9577cdcdb795176a8b0b65ae8d981407db2b0360c275795a77ada96431ba7a8ac92e92eacd068bc91dab85357030ef675626d28e78b0d9b326036ae0c275784e56f69f))
(pk 7 27 0x7366e6def12ac0e1509b941a2437ab92fe4ab4aa257beef25d11e32eaba51a14ba6138074ab56461bd46997897ab9572aad2f8d9b3591d97f6e00cb33d846ab20e68e11ae93804232f09eb4af1df11cb6dc2a37d9fd8ad27497d17ff736139692c4f462b)))))
(pk 8 32 0xbe2fafeeb3b885bd851b44bf7c7d5f2bcee1b3dbb5468c7b37c1853e8dbe6c2fbebbff64d958fa226b4be44fd8df1f70a55c87be11cdfef3fcf1a88da636106dec6f578de4e3be6c9b77ca1bd94c6fa8a7283198de1a891bb67caf1996d9eceea36d1bcb45f1e72e4726dbc862d1f55e9423bb6fcbf0fc5ad573dd652632befc6661b74d79aec22f554df5a56fd86d4ca7b65f2095944e7573ed12b685527d4cf6abbbc61a9c6dff1dc0e3cecd4c4c6d56b0a4f8bea4abfdd3cab9ecaf25c3babeeb9cc325c8ec229db179bdfedb80efa7f9b3c732e1456fb31afcd9d5fbfc3)))))
(br 83
(pk 0 0 0x0)
(br 173
(br 158
(br 144
(pk 9 31 0x3fc39bfc4ebf2cf65fbfd6d1555c19922ba4a43d33fcbb5aa7896beab9f6ba1f9b73ad985bfea783655dd739a9c9ce9febe236cc73b536c0c2ae717fea39f9a3c2714267375e32bb87ed980d74a74a443a84c8b20f47ad61b0aa9e638fd1426941bff226bdb37b0e62e914e86debdb36deaeff47bed6b6dd39706cd55d2faae55c8db37232ce9d5b32e82a068f73ad635d2366f711c3f3af38ceaa70abb5cf2e17c511b29323bfbc3617e9533953c7c5d2fcc6a35353c76db457387db3799d45e7b225f4799c739cafb555753cf65faed8820f11c50fff81c871ef75b66180e9d7f8bceadb93e8f3708eff5787a9b3231cc751f0e61cc73df78c57ba9d7a6473c97ac7fc7f97edc736dc3e0388c5ebe349ca2bdeea2a3afd8e6fb650308aeaadff07dc9d70eb177a39cbbb44767c672d9f675c5eee0fc7ad48a1eaca6351ad4215b377329194eebc6758f982af2caf5e11c9d62cfa9cebc6e3fcdc8eae39befebdf)
(br 141
(pk 8 29 0x7fa9ce32d3ac95695e1f8ceca0f6eef767d6a75e1f8ee5c7127d0e2ed1937385aaea9f90328ec43280eae0172ce90f4dd68f1dcbb990fb31b9effe657fc52bc887d644ec8b675dee271da2a9bb42a750dde7fcf32e0fb8df56ccd7a1c3f2c8ea7f7baaeca53231367d5a01cb94eb2af1cd5ab28aebcb58f1dc3e5b225333964b27763df1df77516d987e3745589a92e2c8bbbbe43e75965787e4bff43b2b90dd574b9ddceb57bd4627546451e57bff287db301aca49467387c88985681b0abff3571be24858078ec93938c6aef836f61725c0396732eb478ec4c5d1505cea737f8ce0a8fa1c072bd6be5654f4a3b8753432e224c876192ae364b9fcddcfcbbf35e8715722ed0a904932398ffbc1fd98e6af38c3f01c6eb564bfd4f5913db)
(br 166
(pk 2 1 0x878ae5)
(br 160
(pk 6 21 0x2b49f03ab1b58eefb9c6f8fe5e87e2539ace75e368df73af5ab8f6b693693cd917b144ae32ac7c92a32235)
(br 162
(pk 8 37 0x381258e65fa34c92f0787e011df8769c9a7ae2eb547ab316fe4aba517d4ee43e4bf99ba5f649280ea739bccd40fcb01ba3264543e5ab6d20b350d52d4ec1e36db43afd62d88d327943ddc973d07dbb1e4be2f6421e43ba0d69fbf7a89477e2d3bfde4fff33b8b4a636458f43c266d750d7d917e231398deebd39996d257908437a887212205c74a729c85d479dd1ab54160c95e753708ac9b443e1d74192371e57b4f888c197b81dec723a9cc3c1fff39bbe062e17e4974a2f933cbbf6d2e9cf8bdc5b5adbd7a3bd798121f2ec58f18cecf9cdef1324d8e39e72ce01d5a896231fcdbb1bb20466a79aea9ef14e8e22c331f96e43d5ce3530f8e7cbbed24a43560e5ed0f646a3fb7ac75ab254e5d01def1d87cbe45ff49)
(br 78
(pk 2 2 0x2fc170f)
(br 84
(pk 7 25 0x730f53ad58ea8ca7aee27a3c2b2e05b3ffc67019e3e74e69e701c97ed18f2f14381973fcbcb7603a3d92b51b22df95e1dd965d2ddbb31b9c36be7af3b759d3188cafd28d639df96fb6e1196d1e5abba58bcbe6392c0c5b17b9fcdefdf22a9f91d7fe55e556ce6f7ace1f97406b547b9d4de5a529df45b2443beffab22112f37099230f39)
(br 180
(br 115
(pk 7 21 0x23c662f05b2467768baea232bcee8f2ae12c36ea745d2f0eabbda2120a8e8ed1e5f10a74cf948719f5956214ef98870b37688cbd6ea5bdc4f5b5d7ce4b4925d92da27c5d0519dcf951eeb56c97653d0af7741e2cf9479c6e75ad92374bbad25e6337b27a263356da41637cfea8cf6f359d9956ebff)
(pk 9 30 0x28b7b5165f45977bd1d1bb9cb7108463d4e611cb268f27ae74795e754b89ea7dab661d7afbeaed398844ee716e4d7a8198e4e89a5ad2284d2d3157571ec9e48abcb91e4c4796ee29e90ab4954fea8eda1fd2655de6ac7e4ba485bd5c6c712581f7c27a4137af06f0f46e2e9d24af919e76e27aba3c75eeacf9ceaf054f773dd0daddeb3fa25d3b57710067f9610a5cbe15acc73afa75157a86cce4ba503fd5ead6b2be99ccab5c5c6d01c83af7a9c239d4dae983ddf13d364947a28eddcf79cceebf2bde41321e647f638ee2a0286d74071ba293a5d4569717391e671c52bde5228e68ac5b42ed771eefd5a3fb663aaae06a63da55264feed84c871fd2d7351625ab4b22ed91d3f9bb675191d6537c7151b5467b68f6923d80b2cdccbdf0fdb3ff096be494eb6757697f9ed6d1de7a5d2f1d6e60a90a74951e258b303592e4aee2f2744233afdba57bea157bd4ddae3046a7ab8fc21753db6db3f33078927f7cb66db53cc63fada96acde679c551d9))
(pk 5 8 0x1594954da43f6cfc8dc063317b669d2fb9)))))))))
(br 162
(br 160
(br 141
(pk 6 18 0x2ea1c44d747a096d9518998617ac2e7daaa5da0b61ca69914eeea438645d3e9af2e119026f2cbfa52be76a5fbe7b)
(pk 9 39 0x42578994257983aecf717478d56b67d1a10c11cd19056e1397878af7b28f664a346b8bc7483be81b7b6bd8eb51ddf5ca92a97ec1fa67755cab99c250bb20af373dfd8df135a11eae644ac30d9422d11058dacf807b2774baae872ddcc55cdcf652d52559793f8fb2de55aac943aaeb2ba3cbdc51d821e4f05866bc3741d26b9a49a531ceeaf797a604450ec5ad7481c6bb4be882166bea907ec4fad4452151d8d41cf73edf4ea941bbac5348da52f6058768ff7a296ed0a0e1b35c8d0286fac41cef82ba8447c25475d5ae1d542039d75bf3d91c5cf7c6a32ea8f773480b05b2977d9a811368d9ea2c81051025201cdcb71fdaa367c68d0be888db850160e029aada4dbc6adf8875cfa4fa3680e7b0b00b95d2f7a0bed7e7b1b44cee5bb6bcd561b3e8f34d31694ad494d56b8bd45254f546a643b55f4f65bb478b4c3221aea375291932ebfc796ec5a691b108a3977b0eaf2bd87895741de943cdc3b26772719273a44d7d86f7e618b4a4956aa2c44cd602cb9df3b43c425d3b93f1709d05df299dce654eb267d57d58e4e64a8aa07afd5741d64b287af57cab87c16971fdd65d1da0ed534d949))
(br 72
(br 141
(pk 7 22 0x3faabbfd3d0f98c4d1a0112f9b0a4f8b25b2640a1b285f5132ce16e854662fd5c5f5947e7cabf6f7c1f198777e22ed5aa1e984c057f93e6f4cda17d89f7ddae479737d65d7d2ec7738d43eed1998dee6ba9ecf82cb2944d789d51ec2ba73acb09df2684a9bad6a4ade7b)
(br 146
(pk 7 25 0x23d5b397f54ec739899c9bc76feb1c4d851aa8ce6f31ba7cd7bfc3997950de33884ba5f2dd470f2da4c9cd509d2f0f7f87d46d709c888f723aa8bc26bd8e737fb0785ec3c6cb71143a6613c50ea668f35e974ad325cbf6a4b96f57234f69e87ce48daba5255a11c9d957210cded7f2aebac26f7985bff7d)
(br 166
(pk 7 25 0x19542a90f28cfa4e0e7b5b514694b9fdc9bab69fd2939e720e5a519394a2a5c67839bc83e15395ed991beea3ab5ca3b50f8fa2d35c7f60f7f0551d60eba46946e66a1fd1cc4ee60e7be8c6a41dae35d5e29d087c83dfc6f9b73fa39939690e7363a3ca52b4c35e5507b528c3e5b9bb45212fe7246cb8b44c6a94a7f325433f38b4bb571ca1eab9ceabaf5e68a1557c5f49)
(pk 9 25 0x77cefbf2ad5292565c9a3c8f5f0469f9cefb7a75df55aa55d4d2e4737d19c2fcaf58e74c29cbebd5b4d75f80ed5297592930dd5de653878e6a67d4785494c288a9e839c86fcad5a4eb643e1a86c83be9b8be6ecaa2bde0da354dda61b4cb8ce1f5949254eab213f2ba1a9d484065cc479a45437cd7720ad9dd09772b215dd76ad497d3a125d492f9f064dd5790fee69bd435a73dd85d4758a4249374de807e72120f9541951899b92ac2f70652eeb255d7b11fa4365aba95e18fbae850d9d495efa1fa5db2e30e91f30ff86661d2f701654c32f4c4c84f4ce1eea9762dda732df24f7693528d856a970aa35cfe735164a828df135a109fbfc69df038b4bfd3c024c6effa9c5254dd974a73a1ebe0e3a62d478ec4cb5ea9157fbe41fac4d5a92d93be8a2d8eb2e21a76f))))
(br 61
(br 140
(pk 9 27 0x360078f7af1b77c4a2be26f4521d7c5f52a76dcdd0a9c8d455df56b7bd591f84c92de9bccdd13964a43d7c87a9bdcddabbbf64b31487a9a292b78f787bda9d6f8bea61914e26bed567b455beb56125459bbb1a8b6db935e7c43c543f92eebb45f6bc67aaeb5b3e43edd1419692f54cdcfa86bba67daf2ca5533f40f16ff1727da4bd332579d4950ece42ba54d4f39d32f27d948fecb6aa1cea5f26114b1f17d0ede8a46e485b9353d9374d495e7cede325547402c946ab6e2e9e97a0b47aade67bc0b2a062e16e45af9df40b5f3247c4f4be57bb5bb92fb3339ecc3c2bfdc878e89c278f69457bcaa05774a6fe4651e754f51a1f64895c92e9d5655c3df625e947b790ff30e4351519e5ea2bb5a5ddeeaf53ae45757b832f61eb5700796e2ecf8ec22664b61aaafb737c1fd050f816e5e72c3d89f88ea3330f2bc9c63bdda85f268f6f1d51ef356e99c5cb32cd7b1fbe73255384d2d4e728f951284e5a9c51ce96578df53b756af325fbdb8364ca29c64b572d)
(br 125
(pk 7 22 0x30a9d577884f3e3991c8eed1301cfa8f39bc54e3b16c965b64a6239384729ec99d2a11cb32c7c266c9feb296d276ed750fedbabc57a5b4bb546338cd57ab0b7e8fec3aa04e77dabcfa52738aa224b3faa782d0729c14ec0ba30ecfe111ffb48f2d80ab7c64d199877aade11c6bdddf637d15ce40a1eab8540572739d72911c9984cd2a4af0c27b75f)
(br 120
(pk 8 23 0x1baf16f2f9cd57398767c9221efbf62fcb1be990e163997cbaa77e43dd4d55325693aa1eac5f1317fecdec1d25864af0dcbfb7395fe1a58cda4af532576977ec762f910f82c73c397d6a1b3e92b78bd34ba9f52cbe4b560dc6d0f5335e55af976ff2a9b7130bee6d28d1fdde9cdd3ac5df787b49dc95ed7f12c991c9bfd8e6877919d4ce42aee90f5d7f82c15a755ca76dcec2fa56aadb56558f86e4af61d7cb6aa35243d8ebbdef1265dc768f46b4a5f43c3e4669b9d6d6f2d)
(pk 8 21 0x1815f45d08e5fef3356c90222c2cb2fc95c611fb48bbd22d325dfc9637d0e5fd921e35fe409850153c8d0652c8932287ad5e9c2591ecf398655c4de640b0b6e150387a84cbea4b73e8b68f3ab0d58f6ab97c167530c074b2af5655f172cc7a2a7a6e91ddcf12bc2bdedabba75198ec6d3a8a87def5acc97721c9faceaada3cc1d46467aff848d26de309364e93ac4e590e37fb1d44c2a73a0e2237967719edd0ddc92fadf65a591b974779f02ade0af3bc47730233c6f935fd32b651b7af81bf6b57752cbaff058cc5b691d8b4beb5bc42b57258e4cc648a8ce2d7bdbc724ea626795d1338426c21ab9051c5cccaf2fb74fe0597a977f2593e5bb0b424b5dbf04c8afebf302e64076ab7584dfa6ac377d92d7f6f0f))))
(br 193
(br 175
(pk 8 25 0x35592cbaaaf15e62c9aad6371b4076e87fbe4b154784dc5ddf0fbce5c26ee4b53c0ab579a1d79479e529deac6a41ffe41c75a97482944d843e20fb278122b92cba8cf2afe2411cd5d842764548b1ef3229d403998d7d92c82a3c4fbe5ae5c8e25c22eb158427265952a07a12ad92fe2f70aa3c0ab5047bf2c94eede342a79020386db74ba3cde3596423aaac45ba3b764d2e8f3b9cafe6dc0ee1bc98e5b8bca8b2f272e77b807272c67704bcd92e2f0f)
(br 191
(pk 8 23 0x75c351376a2a1defa35bcef95b87e1309995fcf5e73916151be34ebc6774288a287c6665c5eafa75fac26ff61478df2a224adaaae87afeeb5b86f257d1bcd4e5e6aba0f0de69ef9fc452aab9ec6cf12fe223fa9f6f9677c1bc2471eddf30c3f3e4b78cacb8d805924bf9412aeaec21f25378dfdf7d25e7c26739e5ccaa3592c2823ea567c60f46b475ad5c7bc98a8abcb8a0d89cd7169fd0fbb51ac2bf8559f457b6bde64abccc926ab7696f0f25861ada399921cfe89c815fd46c21f67d1a5661587b164a3df99a9da2dde979a34d30f1eab56dd5745039091a922291ce35f9148423d397e160f911d7ecf08e493ef428422a1fc43e48a00e7f9c790a909ddec77fc4ecefb783505379247f87d9)
(pk 9 24 0x8e08e15ef9dde44c6f87baafc6f268ea52ab379af961df7d3b038a7b477dd4771413c3dec1f1a9084e537f03e8e7beeaa13b453d86c470febf9bd576bc43e20dfa384e9c31e2a1e465926491b46e153bea44701e3581544d205d6c29752dd445e23fbae51821a353eacbfc6b0a08b3eb79387f3b7c7d11ecf11ad7adc927f946432dd6558fe6188956428f24a0f09c7c771854fa9115d09dce6d04ebff1451af1f1b44492e2e261507d2aff43d8585116f3e88daf2e8cd4f2487dc5dc12c2268ce8398d8511e644d68a36cf4968a5a760febf1ea33319ae332d7b9910adaa7a58887d19a7105748f2e1f6ac350d4465d57611bac8d86e7d878d787d1bab4513751af8391b7e085af30d6ec66b6bd0f3bc3a5f889f681e1f60e224f8d4d72078b8218d1b934ab2d1d4da0fb0ff121e428aab8b4eedb81c97490677e717234e2e92eee4787)))
(br 50
(br 237
(pk 9 28 0x16b951afabb09ec4d7fe24c387f3db0a2cb8f6ba4b864ab395f3c92d91db8b53108ee95bc2fff929ed4c8e33283c775adcad6adda238efe64abda32372e8bf847739fbc3dbbb7897ff3dc525e08232f573176411ddcf37fc54b9bd5b3dbae7384786ba655c352dec9ecfa42db81f7720cabfc23d6c29e85971aac8215bc3772cdb7eff3233f2ceb96e35789e7c3597cfaa66e9dc7f2e8cdd6b5b0a54f7f676b7866071ed261e0b45bbc70edaf47a58df2e4beebcc6646bfbe239ba4aad7e2dbaf90719c3d4c3fa0fda83c3fdbb2d65f298f8d494f47ed21e9ac966f6bca6ff7329b6e73cf8deeb957e63bae92e9c471bddf8a399296e21ab85af77a86f63bbbde7192e9695e477a7566ab8e6fa491279c470329737a3cbeba55885cf6a3508f92c212fd88fe617584de2187297b3cca704e584fbe7249ee1e11cb55f2d6c5b7b0847a6a725b3f51ebdeddf4529d5cf30f759c3ff2ae5c7bc911c1affb791f9f25574955f11f0fc21cbd9df23a2ad6c92bb71b)
(br 215
(pk 8 28 0x951dd28dc42e70d9ec8444be3b55876eeeb7bc73df3fae725442965b2584a7fe25109cf986f4cd91c08996f3db6f0f13287b6e4ba6e32cc506d1487c13ce9b0acbff078e1b91deca1cbe82deb0987cd4dceef8feca8e62bffc9feab5abade6c28f7da59bcf3773d872f642db97e94c5c106c7b5789db75eb0f352c8969d5672a6774784f0f0e4b6979641fb10495dce51e87807a72a53b53ecbfc325d2a3710b9d1e4affac9146decefbaf6eea3fa60f8afb26b5ea8d25ab89672f68287bed2a92759fe73392ae948ca487a645753d7938d7b277e3c4d017072aebec2cb3750e97257714f2ef641b521cbe7b7f86d2d2ea72247)
(pk 8 28 0x4e5f4b82acd4eae467fcb95746a329ea515797f3209ab6e75babb4795fe71fd136ac236ddda751a925ca3c4391ddaf3770f8af17b2ef67fe90460b16f35fd920fd85f72ed3ab9d92eb7bda445b74787d646cff3fa08cba51ba98cd2c97d2b226b7806b82ff7d86d652ce57e1df99261e064f2a6a729f0da7fc66c96dd1e967720a99d72dc3671ad7571bc7cabf986ee1e4746eda1798054f2bcbec59fd23a76156c8e6b2e471b4fdf7ca64af329b90d9d49764b26a395f1ece5570f21e1b78a29cc6a7b256f21)))
(br 39
(br 215
(pk 9 29 0x1cbce28ecab939fd1995fa3d7d65b322242484bb2d0e61964da3fd7c16bf6f5843be72eac8ea42db88d3915fe52b261885bd439b8cfa3d6bce43f89c633974932a45773c61e1bb2cbd210decb3e5fff9ba9926b17b0ebd497752fd65285fc39fddcb2c29210911dc6f0f7b0daa71abca5bde8222efb6e3b1ec84beaf0ebfe231357f56c368f3919c6e5d17eaeb212c52143c9687a35ec71edc0e00b2d8572ef8ddb428d35d4f11264e63c708432e1e3cceddc77b53fd292c0b7f6ae2520c3cce55d0f4746ea64a3aad7e2268fe8d610c657a8ec1914f7d6a339de5487aed580a112049c275f0aa2691b2e4aeb3d92e422589ddc6e71bfdbd7bd6d0da1ee7955ab787372c7612cf9855204450ecfa98c3df8af11d42aee2f89eae55efcaba55a8bb2e5fbd8a49a47)
(pk 8 24 0x5ff5a59eb578241fb106feaceb5fdd56a759184ede578df0f17f6e2fc78e74c41abae915dab5255fd92cbb86f87e979816a755bec365ea58af53ff1380271af915d7bea0a86cb769776c3c820a349db74ebd1d6f44eee76d5caba9d2c6a156c92fe6398d5cf7cff39ce1cb319cafa3cee87905750759f2593765c6e25b9879bc817b1ccbeb2d24af213d5a1e36ebeea11d74cab6d20e923701658deaf3d9112ec8f1dd7261a9cbfc3b6eab06eae1399906f3e3b1ec326eacf7c96050d49d1a3b19977dce82719296dabcb9e699f68abe38c6a5f1daca9c3c5b9d54d3171ab1d6a5f029ec07256f21))
(pk 8 26 0x3a90747932fb22ffa1ef1137955b74757b29efc9c205d7863bedefe875bf268f6592500f0f75759fd0aaf54521087baaca289af527387feebb681ffb1cff6ebb709b909b875721e27044521495f6fe9ba4b56ff06c7cd741c87dfa9dbc6722af57e4b33d2ad0ff30b6f314ab89bef86797f9cbd8abbfa7b394f5e6b28a22c6529bdb721963d84f0f132360957e1bed24f22caf8980b04372284cb06ceaab902bd5149c73197f8e5573bf84fff3251b44cba8fe18e66aea72901babf9e0ebccea8f4644f7e5ac9a4388bb9ec8e3edc9b7469306436098af0c390649af606e3c9c4a0aedd3d4690806bdb8dd94bde7d8abc98155ad67b8781b72e1f7c277daac434c926e8eae4deab465dd5795)))))))
(br 172
(pk 6 24 0x1c31fd5bdf1bfa4764a5f791df6d5729cbb7e0df6f77cbe55f8647175ec3f908a7b7807319fdfe72bf878080c6e11e582381ca88b6649)
(br 160
(br 174
(br 141
(pk 7 20 0xab8537f6751e605ce949d1103256d4e31cc9a8c3f8472e773267754bf2fd9f255178dfabeccad132eb9d5b5a8ddedaa0b6f51e7b59c957f5ddeeb5099be68ef79aa06e74138d15bc951bf57be06d05df5a99fad94a77546a897c70a9d111fdb3064eef7f2267bb9d9)
(pk 9 23 0x29b7fba33d85e1351e00fdbf5986039f6db8fee617ea930d9979cd3ba4df21c95db8dca11d98606b45347296a8a17b2bf0abf3549f2f1e37d498df738140d6bf1fd3d56c1695f21efcbfa3489c39423b292555e61afd16084e93732740d0e0b1be1bc1175247b8a22bf79272ae7b19c426180eef8f714fe8febf7913e491e578df5ace30a8988ae3d2134813faad2bdee56969f4bd9f1f699460b53411361887d2923f9477f64739811fda4d2e37dbd8ce732b3bf413adf6c589d363b01ce64d0ea6aba5c42947911dd2d9903670a970168b450d229a72ab5597bdb428870a010aa94fb07dd3df19c95e55bb2975164fa1ee309c17ae3273dfbeeb7d8bcfaad25c2a54ee97821826cb5e031b3d24a7f21e37c8b0e33ba570a6bcaf024ad3164eb5e4e9b1d65c5efd8eac323afa01d3a023472f1f742139165162a95a579fc3769a140562ca4e27d6859a14d9e2078fe1f8042aacad5e50529314589c0d6770f5e2e8a238738b96a74f6594e9ec0d6adb5e6142c4b93a3ad093bdf0996a298b7711e9d56f))
(br 180
(br 137
(pk 4 8 0x777b8da9751b4b6ddf73)
(br 132
(pk 5 12 0x5fce47035b423b8be5c23e14262382b1c6d4eb4928df)
(pk 9 25 0x7f0de970a2f456da8c6155a97035ba9f44a059d81675b5655f686be15b6f637abc1f8a43aae7f274de4cad07dcf56c29c45a7b3fa347ed45684afb69b67175b5fd136495e1fa8b2f51e90679fd23315d601d5fa46d34d682d757b26da7b4d30f25d1586a321eaebd2ae275b56039ccebbeac5aca28efb697871a3b887f5c5c961cbd16ab46f89ea2c4d57855192edb7b0fe81d5fa4abb0ed4ab91c618967b6af18fed0ba92f03a569788ed6a7cab11cab738e24ed5046fd29b2b76c03d03c3b9bd86c2cb823bfa032f0d0b7e1545f1734230ed6da55a536d6d8b0e43d1ea95a1ea50a8c7f4e9289a0752cf54f2db137b2b5074466dc5996e5797b9f095ce87ac88bc28b259f1769dc06dedb1f81ab1d443b7b478a1f92e912b6fc87f23a8c4e9811f66a3d528eb4e69665eaf83326f8da2bc61be8c33daf46f89e140daf78513c068eab17304d69a71c9716eee7d3c80f6637934522b889e1fed92a262da2c030287c6646ed8538a3aa2cfa070dd2a692565d93e2f2ed30d097b876cd6bd2542c0b69251bf0afa1d5be286f25d2f60cc9dab5dc4aa9505ada418bb600f358073b1b82cf65d87d595673b9a74063397e8d5727)))
(pk 9 30 0x2528fec2a8382a5f877566bb1d427a385b664bfd8ea1bf8876711fdd0ab34d87eb519db3ab0df561cd527d4818bba81c4e693662aaf2aef7133ee5dbd13d31ee9401e2693a77a43f9343db6267f1ba7a8e814e20b614998389549a130afe9c61c619dbe27254951fcfe8cfb61bd336f0a69e700f8e6d8592ed20f85d59b6ab7b0fe1370b0fb69856ccc73f9860530a4cab8f25d2b6f54c282c95ab00c0ac2b5c02d9f170fe13edd96f39cd0bda4be81af856de9342fb2637adbc5cd5377d6dcd1cbc26a605b4237a513ab002df0f1bf6683b6e37ed92f57099783fe86c84c4e93e4fb3320de4c7f3dbece64aab04c0adb9d0df660b5f8e35682c917e9127caae72fb45bb51419c686b50ed9afc194d86c9ac6e5693957d3a9572d0aa28f7f3646f35d3d3880c6b935fa8e0e67c95971d7c754aded35449a68af7520144dbc2bdf2992e4a8f7bbbed99aefae49716bd9dc132546f2d7700e98dcb59b2e87c9d3392a9283a57bc16b7ad4ea734d9dec96a190ffdf5791c4a9b9aa2f4ba49cb6e276d9dd0f5f)))
(br 180
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 182
(pk 3 2 0x3033ecb)
(br 164
(br 144
(pk 7 24 0x1576101d9f2bce46ed6a5336517fea6238bd3b8b6fa30f8bc61cd814a7e5b328eb54e43cabcdf6a87e5bf3a469383f6ebd7b16cf815e4ee35d3a5b5a5b58cc2fa61522befcffabf7c06f4b78df59c3f4e9317e7dabae8d751ace1b7bdaa8a0b2bd1ad226f61495e77b6568ad73771469da7b755a73fe63255f)
(br 175
(pk 2 1 0x65976f)
(br 174
(pk 9 27 0x1843b8f22bfeacdf53b768fe39d5c332ba13a655fcefce2e9bb26f3c907bd92ada79a7135ba33222da1414553bf3cd5c13bf5d3794e5f9314b78bffe5d6adb873bf3782a9dad3a392b2a89d6735fa46ea5cbbe4ead2c22d1f8fb82af1bdda1bf54c75a05ab7744ffda995e2b7743fabcc29698c31e541b6e91d713b5a7dd56e8df132bdec7b5689938164ed68bc6a7db228b7b692befdb78785ea73ea0282c4e73519bb7e759d356d4d1c973f9992bcc2333b713a8a271fa5d04b38748dd3ba1e7fd08e74c3f84e47a2c6df0947a4ee82ab8a85b43c4cc3a437c5525cfeb22058cc25e6aab68c2f6acdb7f7c8795a63533da9e527d6f6ab3e82acc6a61a75f83f4162ceaefb8d6a05987489ad8119dd65217da9a58c4b8abb5ecd2605598ce356dd5a5257d18664c2deb5733c4de1f58785ee8f67c0900bdf71afc4bb79d5e34e21ec33bfebc2d57ada52f75fb3fa117e83e0e51bb862997cc3321aeab6e27b21fdf6af1a35a6d03ab529538ce829753d7ec2bcd28a606b29c298c7f5a82c5eb6b3ef332c159455fd5c6854f1995fdaf7d4369668f28585045a750a9fd253795e1697f921)
(pk 7 21 0xdfa484766ba8cc65227d6fad47e2729e95fe82239baff17a9c6d01d9f3aea8c6274127c36a318dbbaad78d5c2ddd55943caf59ca4eeff6f19976ad423f914b4732edc4fdf12ede1677cdf3be5abf))))
(pk 7 24 0xdd2bcd3a7b65023d376949d51e5ff2ae9072ee927a7f34d661b66fa52e5deb36d8ebf6eafe97f541d6d13a58fe8f2556afe39d329cbbe8cc94e8b16ce8e70446e957803a6dbb1cf68f3391d46bbca99401aecac3c7b11ccba5149422ddc6f8b57f1f0068d731a40c5aa2d59bea97469de55e687f7c34c3db78d0189d077688edb1be1)))))))))
(br 162
(br 146
(pk 8 28 0x104665d4bbde730fc336f612520df97ab59452ee629465123eb2085c03a5fc4224d599452e826ff725c97271168241e75ea97a3b37ee8272d94667df59c46945876e627a3119de3f9df8382e8a4a4c6ac919c36266d4e31cce3e41552f75fc48af1919bb2e00f449cd0a5854dd9e502a786b46057bd85dff33bea300f30759546788bac6f88b068cc670d9c61f7bdcf1ea4a725393bcc17fb3fde6fb3dfbf0613099232096a0c825bc678139907dc966bb463b1487f0707ef7acce71329638ec2a9729e243f474e244963303817b56e822f777e0de8e33a5d8b1db758e198a88b5171846336aa5d2d8e71f2649e60c5b0a8f1a9ea377d2d2e36f9bc47b99ff9954263f72391ca94a41c946683449cd2f7e44ad45ea51ebf757)
(br 164
(pk 7 25 0x4bd1eeafeb2e76122c143a05a281c6fa0c679163b44a3c12cd61e7cdcebf53bde892cdbb4676539325c411bba20d7bd4f1b56b03939eebd288b61b6e8ddc733357c4f37f5ee79b765c19fba514e7105b547af94b93d5c332ae79d1738995783aa37faca26e82ce2728c9cd6b4bc537be620d127130ee9cbd2d28dbc1ce3bcde4f327abb87df3cd4e36aaee728ec8df1389)
(pk 9 30 0x4328ce62316b9e37c9907c9e52fcc82a3ef1221ffb0905cf793ce0de2734a685bbc312b90e6264b572e9d5cf613941a3de2f305288a3ab919990708f4203c96a31986f91b358949897745a25724b4cb8645f3029ea25a9cef8ef42f30d7768d0722547dc27061f1bb2fc82aa56120b9972268a5daa3397a1de488b28ee81608c5c1cd66ea041bf79179e0669c83ee41c8a2389398cf297b8dddf31e9d64980b23e43af641a963738d44df1cc6a0d0da8a8ca314a58e40b9e0709a0a5f091eef9d5bc1b507a370dce261f79295a8156b47bbee426b29470491e8a232d668b24675adef028e7be71b08219dd12059ace297cc08d4f4517cd4f3dc0e79223739ad6f79bfc4e71dab645b594a32d520f082265b39a1ab6d50ecdf1ba9dd48b840399886d51be81229cd7ee45af17984d324a20d1d1ff04682a7a26f1b97aefbde03fd8461170896cb5e3c108f900e5fc8868824564b5d1916116eac9c80e3f10489c80f598e683a3c83489c0faf2d639c7ef8d51182a7892d71660ffed6700e8a972d25d05166737dace2df70ce9444bea22e0bfd92ef9287e45a20b56d494eff5a9c9c6f7bbfe75727)))
(br 118
(pk 0 0 0x0)
(br 180
(pk 6 15 0x77fbf2c462fab08c5e1546d68e1686ca8bcea11f7d1a837b9d9053212af7dc67f405490147cde453c4145b11a2405a3b24b35d1ad9d1)
(pk 9 32 0x1496ae4b973e83697439d49754536b14bc8aa3c2492d5c99376a7d868abdfc48a444d5efcec52071f4af46a0e8f06918578dd1a839508c0e68446718dd8da6bad4ef2040ae734741fec39bdc996906a42a29721fef9bc16b9dee971190ce75724957a35a80e7977d1157bf05bbf52871190cef51bdc260737bbf149555c46524946a5cbffb37eccab924bc6f39ab46e37c92a3b27bcf7d5d1ef132d173dd603bdfed9546f739ad616cf7bc049b7c2a3beaf14ade722a25284ccb571f98ec61049c49a89751e189efc17073aba0d3e0c45a78f83683c20140ae5417d6241622e9e7190c673abdd7e76ef1d1e6345610fa0fbe1392efae47d55fc9e44be541d3fcc01df6c99411e51472fe75cecbe601ed48ae300ec6a33ce129c984e8b068bde9b39c4d468b64d50b8a361a3f6416ab754eb2750a82c3f70d85e66527ef8167353a08cf1eab2caefc18072fc1feaa2565ebd0497c89913f629d5b5aa9e3f592541273bf47572ae831fcf7f2671a4ba2ed815b20cbc4d1c1ad5639f5463356beddf4bb784c779a18d0687d84dee18cd8ef13941bcfbeaf01)))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1.result
