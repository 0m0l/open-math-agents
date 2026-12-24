import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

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

private def cellTable : Nat := 0x1000bf800261ec7ae00035001003d2f44003a6000d0799e53cef24002f4f1bc47a9e1800614002fa0010a779dd3beee1e076e0018b000e4800751d875cecbad000bc800391d474ceaba50005e8005d9d073ce8b9c769cd8006e4000b8e5b950000480083c0042600022719c538ee2400430e1b84721c1800739c06fe0006a6f9bd800631bc6ece4b75000af372dc40017e0010e6d9b536eda4001f6000f26c9b18004bc0027cd7b5c6c1ad366d61cc6ae001230008b352d44000c60003f0000834ad21a668e00060689a1800891a067e000906799d8002319c66e0009f000ac800164003d60004f0010332aca19664e0003c6499132ec819863cccb1c6698d34ec640019a000a700049312c418a61e000750004430ac24001c0c1b0461981316c04003b2000250002d8008b17c5ecbeaf5000392f2bc17e5de001965d975800691745ce00081000562e2b840029cb7adc5c96d8002cc003760007f000222d2b416a59e001b7000e22cab216658cb5ac50008f8007440038e001e3000ff8008515c56caeab4579592beac40035e0015c559552aeaa16054cb0aa45b1512fea81aa53e000af0007129aa64001820016252949296a440013a0021d000fb28aa214650e001e4509418002d1404fe0016e4f93d80052c0033e001a04e9392769c13c4dca3a6d000b5800601344ce001a7000762629840032497a5c4c92d8002540016095a55000988002d92849c94a4c4b12526a924000720003248921800814000a48fa3c4811d8008411c46e0020d000372328c11a45e0016c459158003191444e0013b000ca2228811243e0019b000df8000b10c42e0001d000f980007c0003483a0d0000980087c0028881a044110120a8040005c7f9fc420fd800060fc3ec849f5000141f27c10a3dc869ed000ad1ea7a400190799e4438f180037c0013600077000891da760ee3ae00143000e01d2740ea39c779cd000428006ac000f6001dc388e11c6700e437e00139000ba8006a0dc36c6e9b4378d91ca6c0f035c919ac538d580060c000f200132348d11a6684003120005f0002380085c0041465994330c98008a0c831c6698d000e518a624003606198500052182600ce2fc6797d0006d80022c003be00221000211725c0ba2de000142d8b5800820b42cc5d965000cc162584000da001b22b8ad15e560bc2ac5e9550006a80046c001f85394c2a0a5800558a428e000a1000b81425040017200165000fa8002389c26c4e9342789913e4c0a225c5492d000778002a09424e00097000438000c4000804791d000de11a4609022c489142488980032c002c20018e2188510e4208820e00167000b4102404001ee001cd0007f0fa3e4001883d8f41f8790fe3c0821dc4a8ed000518000dc00404398e5000108000ac0002e0000e1b86d8000186c1ac378d50010d0d23407019c388cd000fd8000e86418e001ee188610ca304000cc2f8bd000f60ba2e4000c82d8b41d0598006b4000e200057000fc0aa2a05614e0007c148510ae2805813e00137000348001504c12c268950006e0922404e11e00187000678007a4003b6001c210841086200440fc2287d0006107a1e4001a6000ea0e8390761c0460de000bb0005506a1a4003381986500041800688300be001f10002580003400456002220a8298000982809c1584c0b02580001400000118440902180079c000900f83c0801d05a0e02e06e00190068198005481805c1882d000a0800144003f809825000da0220840009a001d60380d8007800c02c078140500980051c002e40380c0200502a0203600c3a80435001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x400000030005100000000000000000000000000000000, 0xc44d400e04000000000000000000000000000000) ∧
    ClosedState 279 (0x30005100000000000000000000000000000000, 0x40000444d400e04000000000000000000000000000000) ∧
    ClosedState 279 (0x30001140000000000000000000000000000000, 0x444d404e04000000000000000000000000000000) :=
⟨(br 157
(br 171
(br 113
(pk 6 22 0x3ec2d2ddb243cba96a5fcf7d727ea205d535f34fb4f3eee8b4c92649537cba400f147f49638ed6a643e91954da46e242e41abb6bb7864a3)
(br 135
(pk 9 31 0x1445105aea3765a7da725479120576807af8a251cd79f9551a417bad75a9fe053b0ecedaf97cba51c2876174ab46afa37ce4498dcedb0a9f2ae256e02a48231e2e3b24adc25d3749bd3f8d105fce417ed28c0b60ec2945ae7f8773f9a2f4de28c5fdaeed0b47cd42bb48493ac2a3c66d1a07029d516531db9cb4e9a649485d374bdcb49fd7a76cb528d3ecd28e38a6552fb8e1f66af545573a96e2f9b4ef8ece728bdc8f369ac958d11445c5ded3ad63706d8fed00e0285d5e76bbb4a332046d4adee7517f0f8c9fe62ed2749e8a346e0b7c829c7dd2daa399ebdc518bfb2c3ee751bb5ceaab82cb2166d2af69c03a2c99f21cf1a2655709727b55e2dc67ec8be7405ddd70cbec9864b73f83374da0f5b72f4456c36aaba974487e2833da57c36e8d352285a34b0c76dac76f73781445ffba5efc91f55239d58eaf1ce9512b5bb)
(pk 8 32 0x68e04c99faae5df9289d5161f2ec4f69553d1fb74e2977dc097bcfdd277909dbbc93b4c1313cfd55f61ea46228bca7df680b21a5e7ad1c0ea722b7c8ef26a01e487afb75e52ae7f091deed5d6baf416e7fca4d358ef7de39c15aec2aee0e6197b96bfeeef84e288da58ee94f13e05b1df2aae70489ce70503bda7b9fed26ef48dd9d65b69c6e18fb8adf6d1c25547f19377a2d2a493688bbe91af5dac72d2bd515b0bf84b5dda3f8144ffe7b806ddb7802bde077fd1a53cf7125b4693fd1c4fe99a38f4a2cb2d3ae279462c3e6f3de7c767bd576b1c4f26e919af04fa4a30da3b73aaac727be63c077dcead768eca918dae9bb4be4917)))
(br 174
(pk 8 29 0xeb0dbdafb54738b5eeb0a2c2cd3f884e5b29f71d8fe5daaabad4fd1f57aed25942b4f0acc2c4af67a6e5b338ff2f01eb13c5e4e4bb1a2a8e37c015b2f4b79401ed313a6be93ed42a8e014f01a24276cbc32edbf36abe3b6eb653ab2d1a4b38a4327abd763fa2cebb4fc8bb3245f6ad49087d1a9f9c55ed717f5a49e28b6ca0d2c2bdc0a174fc4f1b82e45196b9357aba2fabec7ed17bdbf2ab8b7946f834ad5e2fb139466b93d85ab36eaaaf758fe0d23b7b07ffb09c517c8a6476f1179214285e8db1596d7326b57d854fc0060b2698c532052755ed1c5fd255f268dc976394c0d2857bb086d2f9485fb4c380236c5194383acf0bbdc5e42a37126f)
(br 177
(pk 8 26 0x46f1e0b8a3851ec726a5f17f5ebe4855cae889596cce5139c2eaf29bf4de5d52750fbac85e92aad35707ed51b9791f231ce42c3885f105d51035572f37b56eb46e91c919134faa9b5ae0342b6754717ad51642a49ce009b44d1615dd877e7804a3f2a8e1942864fe6b3b47d0f230c9d5238fe81d9e2fe92bbeb0ccea8d25a474383aed67de8663757ad2afafc2896d6aabaa380d6ace8abe73f48a25eb4918a37bd88791ae8f191c57babc5eb489)
(pk 9 30 0x11e27a168d157779a147e0dc4f6d22617085721f552f39c2ea491bf33d377a070fa2d6936e113bcd1ef62bac4f4fe35d14ad1ece9f88d13397abda398af52405bdee28c26e145121ce8b75164532e9a1d55acb487dee6b4f2293f1702a498ba6129527bdcdde031b86737ad654c29e8b3135ba57abb47a1418c79bbdef1b93d3a497b8349a11936ef143a28bc2b40e32f70f9bbe545df355f856fdd389ebb8d10cf242451bff6a7693049db7668476e79946897afd2f130f99e8b9ba3276cd0bec4d7aca13ee22bf279b47ec56ac3e00dcebf69faceb8b272e86d33c6d77eeb571e0517f6b93a6dd03aa885871fdda1e8b39593a4f4ba1b6d4eb9eefaf4bb1599e8cf9e0411e2c6775b35a33f856db90a2ff140b678b99e3f8f83e9e22990642ca28d168e4f42885cf1245547229b425ac1f36e121de288942b782b09c24288ace642e4f65132733cbb4dd6a2fa3496ab89d51d1a24b93c2516c7ba0cf32778493e289ca42e33eb8fe8d113638bea8e165d6f657dbae487f0917ca58ef133bb525aebbef23))))
(br 161
(br 165
(br 139
(pk 9 28 0xbc8b7189c242926d2d011fcac234acd6efbbfb9a2fd1f3e6bdbdd8a2dc291aa24f8b47a238c776852ae66e3f924d0cc692b713cbf9763734e922e0b93c7c1e9490a5f1f775df339c4ba9ac615fe8be42aa383d3f93f08c71baed51d7d4f8aef155d1ecd769f7c5ef9bc6d1bceccf440fdf4d19c9a4f74bb4ddda27634f093df62b927a2e3e78dcfe207dffd0e29e99b769f0b87a2fb589eaa851253c7d29749089a4eaa6f275f64f53750c4d4f80a6afd1fcd6aa9ba5631552a3a850da8f78be76ad94ff2dc2a3fb194d47148da3e10a958c21359fea8ef9d2b1b96a5d36b4e17635a6413a7be40682aef9ce8d1be062fdd2afb4dfa2bfddf1638a6aa072ebb61c056399ecdc52b5fb1497f0bfa1436991f29617fb5e21e94b1d51c64de9b80d2153e7faef27c27ba154abf47f26a3727ba7f7)
(br 145
(pk 6 31 0x295ab2c96bc8bfb292df794dc90bd8f64c7bd74f8151a29126b94d568c13a750d0a5d949921fe49ab9c73bfcb536b1de235dd04aaefb5a0a3892d7dc91acb59e8beed)
(br 143
(pk 8 23 0x17474c06ec32ab1e942a7eddaae51618ff16a31144bfc61976249e8fe7517f8b1a69fe4b710b6a215bc6d0da2e2fbb48a8dc6fa062f80a7df626b54ddd3251fd546d0bc91bdab52003037714ef93550bdd74c2a369bcbaa412b75a8fef91ab8b25da2fb9c5d3f54a51d83a123f8adda921774c4e1555f1864c652949a023faa3215c46b284a2ef8d7ab0919ead8a1818a19a85c7f2ef5aad)
(br 127
(pk 7 18 0x46b1bbef945034a1dc688acbb6dc27b7557272aef7142735e52a38c93d6ad18a8bb6dc7f55d588f13995d9591fded8d3529f91f79aaa172d53cf62f96e0345626fcb3d8c1d1248eaacade710bf8a453f7bda7cbb3200e1d564204a917f67015869f81850895ad7f12eb954274e37969c5c5f1f)
(pk 9 32 0x16b3c77f1a496efb713d0efc7aedceca9ef91b5e36a6d35ded3994ac4f91dab319933d9ad769c7c738133d2c4b3e668fe4f5546b8d7d985bb1fe3dfa94ea2a9313f691ac6b7129778ec04ea3fad5f79e06fa5bad7379f112f4c76e7eac46b1a5555a5d1280d3fdf68d26cb91b8f5847f2df1c4a3b528f4bf8c733de997796c05b4c763fc92493dca00db4dae963efb5e2923e74cbb1fa72e9df35aae9bb19287cda8dcc67f5472d65322e944d6fd1fcb78f12e78c9d35a193bc9db3768e921f9f0b53b77c0436dd9869e974ca6efd3b46313a5bad1f899a36b08996efdc78f099fd5525d3356b4323eca5714ca5f3c58c0fa54f65171da3e368fec72ef11e96ae5bb883e13e3c4fab8470f7ef69db4d8ebb551cebc957fd74dab2ae65a35d4940ea481db4c4fc6d5b3c563b1fd94b5153887dec73b57636f0d3dd016ad24d6753daa81735f22f8a1325d195a5b97454de17678bb8dabb531c6e4b0f9489)))))
(br 171
(pk 9 36 0xc9df74e4c5506effaa3a3701aaafb05b0d1a4da65f0b9cc176f0747695ab3d88dcfbba46e6b926f40c663b4a7dc5975df1fc568dcbe37bd917fe0bbabb825328d02b4774ddd6e45a59248a81b5d296c1d46e87ed157ba7b1ee370753f6a1a77743bef2db0eea6e0b7c9ed6a2f85c1d3a71b938f6771f1a3b57744e24b5152345377da782374ed185ee9441d73afb3987cde94167b2785e58c6e43ae995aa067526057a39acb6756bbe5daabad61c131ba6ac71b42a7b07c5f46973ad1bec4d6e8acdaf90daff87cc86d27017a38bed63da4c6e6d39f770be327b0a82d3e135440c3eee8dc7f39c2a5b4f13c9fb82a79881c9daca2260aa68f616819039fd2383a27b9dff2de5249163ba2974f985c8d51137ba90c92dd6a6b9b4f0dda4f2dc0a1645130bfc9747a21fa62e7a484566b7fc3d6d311767637228ef1b81555a3be44cc925bd28177e6b46fb264b8ef5569d7a76c90b474a45910b8ad8e1d0a84b2e3)
(br 183
(br 151
(pk 9 32 0x4286628c7ba9a90b14efc393a1def313475ab54710ae619e295a547664a51a21510a2e15e5020cf147f326dd6e12a2e2bb50e52cad5bf7936ea8e73b53d12e8100ca4da29214be25cb57686935e30472f99770accd13b6953cc7796ad5520ef9dbbcbadfb143fb3933942b0dda9f8b2a8b8024b761c4399de8a8392a2d96e89b8dfa2fbac2a1777d9e9143bbaeff8916a7088b6a3e2e8c817ce9509769f7cdfce700d3e011b4cca573a171d87fc685183777ccc385f1f3e622e12ea50ba1c198690cf1485027bd4310a769563321325f122ad4e6c2a2d0377c1631e2e317f17c2e42929588522da8f833321701a819feed1b58d493e322fe19c300f685c19c65f47503319de5a8f9b71b4f9a882ede099960522fb42dab01a138a7f8bfa060b9b597c4177573a1312c5fecab9f6947f6573a5f23444aa6d41ec745da9428788c92e7f97dd6d5a9655a9f64ea39e2322a1969f367551c2e2fe32334682d2bf6b517ca6e8a23bd16215da01dd976a39164cf31fc4a6d10a79becc8a3941e8be3cf33df601b2af450f1da805cdda2fe069aa01dde41fc308e154f)
(br 143
(pk 8 23 0x40e292375ab0cb788a6498c45c8bda15c28671805e6950080c63550cf5bc444de94b9271be48c71c7601fce3fc850cc51b58c4ac544d5889586ffd12734df74dfc3256173173a0195715120be851f0ceed638b6a1b4252c15094aeeaae0d212b539c12de92d5bac3e61aaa170a062e449441e96ecefd0f85496c70caaa145fc2fbc75c732605bc7b4136a31eec926a6df7)
(br 127
(pk 8 32 0x34e266f2f5282f192e2fe819b73a96ec34fb5d21b9d1912a9258ba64a4168359503aa3ecc87b962e6e8cda996c78e19658f98cec4aaac62e5d096af385e78912af9b0d030857a2f47ac62865f631aa4e88a16c2256a152a958c528ec08e61eaae154dc9a8d0c89290ccf954a728bf8981a2c369f5d6bee098696785ffdcb51f654f1ae73321eaa84e2864a5f68a2b5a8e605ab27a192fe799b7ba6792a79163e2e9cc9fcf0f8062a3a640a5e43d40c4914256e4b0ce51cc259eb525a064ff7bb)
(pk 8 28 0x309dacf619b70b6768ec708ec60f83e666beb09b19ad9ad1aeb3fec1fd58bbfa04ed22492ef0168da3af58ec6bac308e9e2888c6917633d9f5e80bec3bff528accd1f12b6ec3128f6cda2436a3ff7c2b4580b0d55e267a36b69b1ad58e6dced559a36a3a3bcc5299c27f6c600d074f4f9fa36b58d7d62775633bcc768d2131f9a8678b5d758ed8c9f862bdce6cf4a11c658456e75f6da62202eefea6a65dcaae0d2b57892c9089503a6af44324a8bc2678f834ad45ddd9224dd22134f8a4587daebd39fdc49f7ca4e2a3bdde202c731192555ddfba5f09c5cfd13e32c44c924f98125a349ac22fe4f121d1ee976761f8a81b3c2a1712207cf33d2a496ebe89aa85d6a32d76f29))))
(br 179
(pk 0 0 0x0)
(br 180
(br 123
(br 125
(pk 6 22 0x3593bfebd2a311398ae56924f74c5039ff4f88aef5857a3091adff78a3731288ae3368e0efd85072b8f027442711e991e4d7b7f415ffd03bae6e0134fff0c93d0c0b2b9e958f84cfe3b)
(br 160
(pk 7 19 0x6636ece4db5013b64689dff5e7b49e8f6877d80a372c67c67696fbce63a363a47b47759de41b9a3bd733499c661093aacad127a65e9d1af9d06b375c8d02d3d13496387b3e3adffba3b0ef270f97ded3da49b424cb82c368f5da134f4854f99)
(pk 9 31 0xf1139ddd6bd758acff369c9e8da4efd2edd64f57a739d903c864fa1436aec7aed2eddc73cdc2693a4d5c925fee85fc570b2ea37ecfb5dff815ad4068f99bbc9ee8bfbc51be8cb53c523c79dea802ff8cc9ab22bbed23af5541677c71df277fdeccd2a3277d989d15e8fee9bfe2fed1bf5d63363c5fd1a6dda35ebfe5bddb1cee7feae332d546d3109d9765a6f246b1e9d6665d97f18c6e135ba4309da8fe3b87249ec0b9bb1c5fc3d1d9dd3e428f8493efb098ccf79bcb4ed1a1c2525f633da8bb771987d41bbacefcb65c3bc7f3a2ba3d1f3f68ea48cb3bd1f76abda7683e057a774f97a270fa3719b1b343d3bda7f117797a85097db467453e9222bab57888537dedccb2e814fb3419dd73a8769c853390b3d9de6589556365d1d03707c4dc4fef142ceefe28ec642dd9443d6b0435d8c43475cef87afb1fdfad7669dd0384e778e77592148e048f1f16fa7369761e9457269df7b39769e98c981a3aee983dfb3e63a3695e74fa3a2ffdbff320fbed9a5e5376326eee09943df1de4e3ad1b93b581681d1bad58dbc91e7f0bfffda34f)))
(br 139
(pk 7 23 0x7363b93ff1e2700e69daf6e873c78598ff4f139ca5d3a187c0b146ebf5bc81ccd31c25b8b81628dd7b2ed53be7f0de2bb97db4e6281c45d30177c3ea18ff246f2ea430305c642b62637b24da87b1b9ae6b8837672fbda32dccaf51a9f31dd8c63740d0a1d8ca2c041a5ff242fd4786547ac27214de36bfe33ddf728692f74f)
(pk 9 27 0x5d096d3ffaecde4d1facec73d0d0a9b827eceb0b18bae370ec26060946ffa3f40575f2da671242eb42d07041bb4fff2efe9888a21ed7ae6b56d355ee98ba6fb0977c16fd318e69ae7c0d96de5ea371ce91c9a2a9374e8b6bbb718ecabda8089bd33a267bff112b1bc3ddd76b5c9fdc8dfc48dd033f891c2f958bf8ed0a39eb8da5552f137a6aed1f04d71ffc3e856135cfecb5d4f0effea15d6077fe0250d2155d350aed491fb4cf759391613c36bafb74287fbb02857da67c8ebd50c27b51f3c6029f4d5ce2477363aa50cec7eaaee6cf5db0d51d031b55fdda61b9c7cab9cc5f39ccf63fb17f551b5da17521c7187d3c40e7f1380a6e9aaaeffad543f110388b9de2486e9be3c2b319d84c90c98bbe028d39dae39feaeca28dd6a2fe818984d5705e30c97c44c632a4fd120913b5fdd24bb09788cc45d63e602ef9c4abfbb1845ef251bdd103c68f9a9036f2371f87)))
(pk 8 29 0x819beebb59d4317cbad5a7e2c577885c277b63aae214c916a267a19123193fc8de9637816b8247c6f870d7242b5329a496de4287ddc02778dc77d0a6b78b5d75f383499ea07339ec96ed2f20ad0a4c06b4692c6271de2e284f4de4dfc3d76af55fc6d2f2d1bc42a4b2298581c7cd166dc77aa397bff0add21d49bc08851710a5f21dc4d691c242045f0b9487d353aa3778bbaaec71e13f598627af9c3d13dffa0d2689ba38feee22ddca5d66f4b40e214df9e3b8f9746d7c89c3e24017740eeb2effc3e131419ba0c9fe6d76a2d8c7f3aa362bac8522d2c13db502aae732b557a23fbbe159f1d7dab71dd4863772b710c8bcb9b467129557caae91d8c7f0abbe4c4f46d29339dc7c55ee80d0f885736356554be158c8bc7e1))))))
(br 186
(br 196
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 165
(br 126
(pk 8 26 0xe2ed2eb36ed3f8f289752b1aac52345df1f5e2f98f6e3eae252f8a23db00ecd550a8f8944f4e0f8a22a02f925c5f116792c907decafca6687da71117d8d6c055302f8fe7b194d49bdee3d83f3f1e2efaabdfba2954985f151ef4ecd4f9df7baf99bce896d41cf7ca0201c0eb3d32b56aaaf028bef9525075a77d28ce4f4a2a6253bba116b25a2fdd63b567b912ef3cbbf245714dcbb5e316ac454bc557d198e115b8cbc2fa7ca4966f57890a554d67f8bfee2b0abf55ed58a66e258f113b5c4b594c65e8b0e0a25f55c94cec7789247ca7dc769f9d4ff1c49e3bed0a8bc9fc527e3b5540e01e312e9d3e1da7e25cd6b92c0af71212b69c51fbcefad9a77de9f80cf725f90a3436b014be47a9dd77)
(br 175
(pk 7 19 0xba5a8f4fdd81f7bed1465debb465e52ca9528b56cf468497d5e7505f68e81ce2cd6aca6a51f0e7b92aabb8eed5c919f2a853b4e21f28abd0e8f493b94d779a33dc4b393fccf44d274e57cf6cf0f80e36e3f8a6246b2f0a2e74a0901c739de3)
(pk 9 34 0x21473a7eb8a4beaf25672f70f92c253f97f30f3d9610a2fba890ff3eba0ec81fbe4f678062fa7d9dd21fc7cc6b629c385f4aca17fdcaa1f291100a78904ad098bc764a28c0465c69a8ef3df617a59758cbe5aa3dc4b61f168931e1ceffba7c5352e7048555e9f146ca25cf135523490a47146c739d4ce2f71fe1242a6a20dbaabad7b92ce2529f2f31fd87c5dc64f2fe1146c38cdc6af15ce24b17fd715490bf3388348fe952d7b848a6965f1f7e355250f899c7c43a0a128278e9ebb04c9535298f78e7ba451b28269ea60a5b2ebb9761d55ee2f87ca3da33cfe514fc95744c2ffae0ae7f9f76c507deef6cd789d5f38c95a729128a8feab98ebc0452cf4564b15c5b373398cbe25c7553888bdc3f8a15da527a74814aaa977ab3df2803b52d7718dce87638beb62517c2ad3968fa7cf728cba259e7b3562d4f3396c28a78f8ac25bb659d46f92cb5dc713b9fc4a5ddd9f1113c967565c5fc4406aa91b86262c9)))
(pk 0 0 0x0))))
(br 160
(br 165
(br 151
(pk 9 21 0x5de6d1f5146898c9c2e2ef533c4b277da70d2ce1b5a77514548428f9fc293fb5cc80d24d13a1d2b2daf2950fe2ea917bf21dd20431fa4ac2f8f8cafed473ad471579ce2f00f1cf1321955f3c4f1f12b9e7f0ceba1c01174297ec37505c66a8ea8e93c8512d3e6deec518e520a1913368fe9513f0ea98a6ce19295a99d54d5a99d85f1a7a1e897df85e3ede6300a3ded5d4a8ecfd368e7020daeea6639a8eebf2717f8c7f2989d239be1c7389fa41e94c7f5542974a636944c701a789f76bec8527a357e56263faa83b14cf158093d14ea428f8a44daeed288be76fc84cda29774f8a201dd2eb7992ae9a87cabe7865493c8510a211737ddb8ed3a6e1e9b75a9211b45e1509fc4abdd7c9df05befdd36a347f0fbb8ef54bacf19cda5f439545f429f790ec5dada65a87456d1d724f57cccf4bbc4e77d429a94f18739b62a5)
(pk 8 22 0x13d02a4bb44f7193944c46dc7c765b77d9c02a0b7e429954f18ca477b87cc7da1d0ee9eb196ea8a60a89ddcc70e428693b62827c6ba5e55e91d150e923182a787c5f123b5dd1595a7292f1558c51b1c9f2a12e97b83a5312a1d3174bef00eef93af7ca1f3f9940d20fa7a52eee70f685139262b196d2812cebf2fcfede788564a97bbec6e914f293f7efb8075780dd0565e3e5b1894dbc276312653787cb632530974a91bf4714c172fd5894a6c70f989f3953c4a84e56af17ee85dab1ab67a2b324fc505dee3e310f8ad3c4acfdfa3b3b6d587c2394989454c62014841f2b7cd50a12b77c526718a2bc8c44e76ca14aee6d))
(br 177
(br 126
(pk 9 29 0xbcd38f8a25ea13a2b44031ed842484ed9e7d61796419dba948ab63ff745179abc3eeb3afb8073fe4aa40516eed5cba4a922b9e6fd15abf4714514b6338c05df29848e778b3cf61201affaa39362856e6af2eaef22f584b17470acae4e3deac7a26692aafae39de279a59b73a5cc5fba7bf69bbc0a01aa67bbe747097345ccd521f2e8acc9ff2993b5618656ac9b77a27f93d17ee9fbda15829d4e6528ad58ce3321af0c774adf24fdbcb4e76c9fe8e4a2757bde491746ee2bcc974493a4b0f85ea2de30d3ec7ed03d3230ccc507b3e0125c9551c675c06867e49f6dc8b8ee9156e7512bfe55cc809c4e88fea8e756bbb5f24cd74b19b7414052f864a117067a3d31ffeed2b3aaae0f71bbe1def317cbc5d77af2a31ffba95498c5e276acc62aa61903d273c7ff758dd09d14d45f0ad442eaf2977ca7038cd731f8f)
(pk 9 26 0xeee9e9619bc4f8d573cdeecf2ae25d63cce951144a6b50abdffe52546ee63ab849782e7ee33ccedeb495a958a23bffc7c5228d6929934ed5a56a538dcc38a48bbf4659e7b37ad6bce07f3e7ced0039e6e276ddeb8a4561a14e912be70ca2124b8ef00cf3b92d274824c377139750a0189b3fff8d24428efda93143f9ff8b5e705e7cff8fe8e14c55d67ca15726f075fa1af8c5eebff90aa5962b26eac513cc7997bd12b83db6749614a1085838071be73294fc675901feb1be7b564bd573cc518a53097b803a149a03545d1fcce5b2dde28d134f4eeb4bbeed30aea10b0394201bbe77c651098be4a1f6f179768fea8ca33b55e0283e03318f70d8e01aa37fef82aa621574c951964a8c9948b829986563bca71a2fb4575a485798941979e8c96c75471e64df387f756bc55648aaf557ce9fb4e1e9ef135a94ad25d7fcfc789f510b94ad1c5692d589a7e525319a3c6f87f4e86fa8b39c7f38ff1217cd))
(br 183
(pk 8 29 0xeb74b39db015f85ce719f6917ef24a7a7fa0d5472684e34701dd3ff3ff171827d1c033477e8ef3b7ff36819eaf98064b136acadfff9ce74936dc89a4ee53a5e6514787ee3148a62cbc539e5d7444847ce6b4c799e05244b0e1521425bd03dd047018674d331ddb5a23f8da3319d791394d233d04e305b4d36ac4e3dbf9c67484d1c031b534041510bf481c05f70908405fa2fdcb28cf141de9bda07b69abe64ba0d12110b380b565e426b3dcba594ac923dc2ee8cf172c9a6fc0b19c242e0285fefa426054d02c03c302e1c671b67c01bddfe0926d57685f96bf0c8ef3fa7a0bafe3c0becea28f139193cd7e47948bbf534a28fca9fa4901d7212c322da4ba8504279b5673bec3e67a4d74a6a527755d1c5de1200f9a8a5fa6ae4a56b8c7db384a880393dca018f4f)
(br 176
(pk 0 0 0x0)
(br 200
(pk 0 0 0x0)
(br 198
(pk 7 24 0x1628dbd7e31e95c863d28a33bb58fdf8f0930a569583b47496ac3b53b7e6747bef1b7acff199968d0691968ea1849bfa28be3680cd1c4722ba4097e7f12c58ed01cff50c247f08e9e7993d)
(br 174
(pk 9 30 0x18d0eb490a0d3d6f977c1f0971b47fac23ad2c72f3addb1692f1b5f20d354afe666f3384836e33b4eb22cfe31bf1fcc2f8c8b6fe37c631a27b9b4c6ffcd728628bd637d1a2ffa420bfffa2f1e507fc7daeceb798dc47598946ce2fcc61610ce9c68942237afb46fe537f339d6e702f5611c6d328f9c4ac45eb020db1490e388a51e58480cca173fe07c3a18f59ff29d13b5bc020e1ded0bdf81d4e848df018ee0487ce4bc8dac29d62399543509159c67838de3180ddc3eb481fcb143f95803871be13a38b4aef5a98eb2f636399c2404335337fe9d6b51962da4ca851be6336997a5fa1b54c253c6f75dfa34a83a47342cf0f848be171fcbc6fb1d851302e73f5ad2272ce4eb47214fd36a1d14ed020dbff5303a9e9f8c4cd28efbb98cbd0e02fd1dcac9d1bc24da5090ae9454d)
(pk 8 22 0x61bb4bd9e15214f64597d7ed1c05389cde8a470c4a3e91fcff83aa44bd0cfd7b18c1b8c63748ff1e8d2ff9b4673112921785ffa5e6d0ebfe19d07278087f52318285d41d0a50728c7727f6b160699ac7828c3ade87490968e147d2a629313a2921fbf3e328d1a6e51492278b80b27e184fc60a5cc94fa7a27d78c651f685ede075da124f40a9089eab8553ef15a8cfee733787cee685689b47fee90a1f5a5ae1b7b49e1426d2cafc7cd06b471440e51ba6fca6ef9353f668db8d0e1f3b8dde8515c50a784295a35cc1b5ce730fbfece0daed5a28d2b8a6f8f270bf2b2ec51b415c58f27e212709e2c8b627cf7c4ee8e39feba47feb))))))))
(br 165
(br 151
(br 126
(br 123
(pk 8 23 0x6ac0f49b34971b5d768d22b8080f6fc9b4e7f9344e8d24a64272380d3c74678bb9572ed214dca155efcde47a1e4c8674e6dcb5cbb0c00d9c6f9acf46be275a80d0aeae23ae3d155cb25b633d155d37f11f34aac8c3abb5fb40b2e880ddb1aafa31d10100f7d1a4a8c06e3740747a67aa3ed0dfc38d03d48474e6b4e277e50e435d99a44d3a52dcbb77cb715d86af977bf7913a6a9bb9d3a89bc73d1b3e1332f8e3e6bbb4e210aae6b2ee796e5ac6aeda70fa58bfba2d71b34991a5c4038e1f4f)
(br 125
(pk 7 19 0x5792e5e4212f9a30bf5757a92515a6e17dd957171f2a734520e45c98c3aba7e9b94a796a546b5578b2051eab23e6139fb1c2ce692977b4e17c63594cf8c70e94889bcb6028d23ce5a9a32bef96b03b58ac04b6671927a22e933719df6f2a8d41c81c6f80dce02948c8f397ce917dd873d6445e8abd41d289093dd)
(pk 9 27 0x3cf423a34697edcf93ce91cd1e38ae2528703a957da97e6f1581a5a8d6f9d194dbc822b6a35071d9519d101b52b9c4a673bc58e77d21103f7e34951f46138ade2c703541c6f5782a5e761befca629b596bdf2d4c92b1ce75277d1a476b6ee5aabd3c67a6b8a9797ef27445f074272d2b1ddce29f974d5ee8e713ce7efaa31de44ea0ee74eaf94fbc5d2779ba6a30c445714abd3ca76a1793f5c2bb5ca53ec35d9e75070bd57f973a2aeee2bf88039a95fa31c55e2f3b2fa5f15f749fb50e769299ace3bb3d1de072eb5a6a35eac4cbf3bf6a515d7397f571c4ac76a896e9f89aae031df5f4ff00cb7131f34fdab46902a84596699a2b5faa3b533d3354a78efa55a03d4f6392e2fdfbc4b574d1d2874254f0947a4c9c27da9dad702bba984c1d77c52a23b80d572525cb4c9e8bcf42bd1afc76af2ef12a93cf54cc7f13c5c4ea5a94a7e64ed9a877571ce5a4cbf189f0dff1769d496c74dcb7771e3a7292d61bb719c41eaef578c808b8af2bb353f131f)))
(br 112
(pk 8 23 0x3e41e9781d5a871117cce73c6722f3177cb77529c4cfaf12cd4ee6bcd179293d34e5fcea2d26717485f57679a71ee31770cb49d28872757da6a647569c7c1563ed03ae96bb9d60dcdb9bbce71fce2c7297c8107ced28623fd9d58c4a1d27a66dd1330eae5a9e1799cb0c77927ac1dfaa0e22ee6b1da6a1f15e9ba5114f13fb4b6a800d78a9bddd9e1e8c8945e27a93baa39b738b1c7d7795733cc98ddc775327ca8564a01788f8fe91d7cca685)
(br 175
(pk 7 24 0x635d1eae9fa5e2768d20eafe29745da1f2ef2ee7114bed35cf33d3f3e62ae4afd483b47770f9d8ba5e44c6bbc17d483e5e228dd39752c6373ba4983a37476af89a6abb0f97abc212ef2b84569d33e87)
(pk 9 24 0x16a2fe2bc2ce329a7afda73fb2ccb1d4ce7f3213f18ca141927e21459c9f54af4b0b67719fdd2cb0fb3d54657ea40f4bfc33fcf8a10b29e7178ba4ee52530f9f60420dcc9763317b51aaf668b28dc852955da725d6ea8e63264b5aa7d547a27f3206e19290662b1b1c96e9132aea4b452ee7fd18a4537687c42a93f826e7010fa7eb9790edab8851f3f865dd352d555a97d749f808a5a31dbba471dc4d2bef82fbba9837ddefc4f8dc539a881cb6267f2eeeb589e86551d039393d1d36e6b5ff48a49e8567f1f0649e3e945deb4cd04a01daf7d51a6a4f4c30f5af198c9cc6ee5aa998eece2632f8509db6bdf27a9f749df6b132fea33a8bfa6a77cbe5a93bef3c2c94bb43daa5d4d4085f1f16b9e63e335d4991dd9f1bb9c299ce2713eaeaa3b4d48574e30f80beca8e74e3af31cbbcc95739c5fc9675191374a7dda3f8eb8e639abec3e634f2efcf07fe90fad4ba6404dbb5fc4ba359fe5e5f07ac717dae67250bf9e63d188532278fa915427748d52fdc63f90b0e1d05))))
(br 126
(br 139
(pk 9 28 0x49c652f10f94f5c8d5e88ae0fd783f54c6926414c9174d2b55b9bccd6dcac8298cbe0f94ba865fe29c6aec4d77d590f9abceca6bb1ef27290ff683d1f329317134e6dcff77d9a75468ac4e3b35b1dae4bfb85f0840403934e2af293127acd29aed8ed387a9678b1d9a54694d63e632aa1f15d3f8a29925eec729ed9f02bdaf912c7680e73b5d9a10aa39f2bbdd3ee4b99e8095f6a8d2d8a11592753b47a49711cef6e38a1159294f1941c3f541e94c9ea074aab2aa714dc1ed7a94f039dac9cac23aa394c277cd7c212d95f1596c5da87be7fb1d9496cd29ad2889a033882ba70062429aaf9280e68ddf7b94d5f7e8afa42750700ce24d7497679d3568d1a4b66b6715e286565bb5274d5d29e8e7020be6456f90afdcafea617c83713dbf2edac1ee9cbcca8a232485f3a549e9ab01bdca64aa4f44f459cafc8e6ef27a7a3f25e54374b1334a23a5e7a564d5da878ef72568c647cd51d350aeae52022529bbe01944e768c04555e6f2d9ddd)
(br 143
(pk 7 26 0x1351977c76fd1cfee024a90df2a51a57a492ba67c5296a8c175a8a82eb58c49d24ddaca1bd485ff7138eddf4d4bc4ab517d377baecc66b5d8ec57250ba6e64898dc46b2da476ba34963b38a7ccf6282bc578855a300c7627657eba557092b)
(br 135
(pk 8 21 0x1d54325a6a5b9ef8e259baa32a97cf7f97883ef7af008a5bdfa15cf32be4880e10929ceef89ceaaf68d3f3583a6f02ad0a5fa6f314d53732224c1376911d83a0ff9aa5fa53c62aef10f8983a90d8fb45f016785cacab87c1f2b02bd1114d44dc4533e4dcaaabf6c518866284fe882a77dce02512b48e6ad3d00cd5cd4ac89d6cf4403a6a5174c2a6394f917fabb54d4bc8565f13d4847f33790ae29c4df05cf58dce242bf1bfaba0dc074542b13fbd462070e8de10a07efb4635cd5ee5b00e4a4428495df6b139ee4a5de3977371ac47afa0d2d54cefabec44a9a018efe394c0301c4dd38035b5a0a9ce760ae294b2ab27de4972d49ddf00ad399299c70ccb5196cadd)
(pk 8 29 0x2ec9c98ecb6d399a04d7922d99a4f6a1ede87d32afcd116d8c2ab5011de383d12287ab3289c54c8cd5a9628bef90298c7b9a25158a94c1efc957357f26b8f49c55c1448247cea094b12d64abdd8547bb92b53ab56572edda1fc73d1aa358062b92e035da1f55d8e275525be51b37014f13cc75af666b562b39c5f7c9ec8a9ffa16b566b96c4e4f4ef9335724b4bf4ac731f1c52ab189207955d1682a7b475e31d3d5e2e0542746a78ff7e4a1232c778b69a2876024ab65dfd328b8ae1fcf05c95b4fdf4d503e331a51e768cc62541cd5ad8ec884524cf32535a8edbc356068df11084a15501bad1d94034ac94c551c571284b34b73fcbbd6abc3e9bcf88bdaba2b713286494e7cd52f7))))
(br 121
(pk 9 29 0x3e5256b3ce213cdc5aa8e62eced5dee63da62ae1ee309638743795a2a951d2d5d467166a6a01c12ed3fd2187b159c5a27cd16fc9bc99c9eabe62a1a55e8b1d9e0a92cf4530925a6a068e75b0126ea72951a51b8060eba46f93d4a80d4dcdde71258f399c264da8106e2a27927b63b565b5f968f949df248757e7b294fc521a45aabba857f25d02a9bdc3f94bf142bf298d3380b3c9551c3e5b3f94327f157efd15c7df1a7f207377d7f12afb7273792d84ec30f574ff2f2afe0522adb3d7844ed93549fa487cc15fa8aa8e39c7f67ba8ea3e153398c9c929e91bda96c3f814a94fd8ca7f09aa9283dba5357450f803bd95eaa125fd6a8507c038dbe500712ed49023e6ad5563801d95896d575fb5667ac77689cb6bca45c5d2b0fbed03bbee74b673855dce4e6ef4508eba5de67a3e68dc2aa8e0252255b18fdc9059f70d20ada85646e0b8c33648fd79f2315b8c64ba42a7f0adf242bdc2aea339f977d03b1cc76dd6a1f27bab14c2ab43f807253a921d5639778bf94bbf93d7684a1099e9bbd8e52c4bbebc445c2c98dd2bbd54a56abf119577)
(pk 9 29 0x17630b767140e53159956e55d9cbc6f9fe2dd3d0fe1d68caa2fe520a02d78ea05f92eddc77292d97c7b135d27148b829bd9bebab53be018ac2ace8dc1d68fb417924905eec3852f7ab97917c2e22ba2477cfe1251490b8be7f8df2ec3f4829e90bdddbccf44df22b0acfe1fca32ee9c9e865ab338ac061fe487f5d8735602dd271b71fc5663951b89e8480b9eed149fce26788c91c49c3a69ca65226578914cd555945f18bf2eb388c90697e8bc24858a3783b14b69f0a8decf48a4efb347eeababcbcb4e7fad45f74ba0a55f90f9d42f2f9dc9f3f8bec92dd577d8ae739286444961ebec3eaf8ac717817b4ba5d67a1f19260acee67a4b9ae64bcab2424445c5db7aaa6efb46e3a8bbe44e92f609489468745638acbb132ecc38a03aaef9578bc6b1e8562a43df6e6be9df64bad4df7426ba6f4de431bdd4baee112bc7ac731c07170abf7d2a5b829d554646b6f57891ac261d4957dd275531ff1ad))))
(br 189
(pk 0 0 0x0)
(br 176
(pk 1 0 0x17)
(br 206
(pk 0 0 0x0)
(br 172
(pk 4 6 0xc6c33b542734535a5)
(br 173
(pk 6 27 0xe70da0a8b5ead2710a3d19d4f3358950a6436bb45c8f4f00e7b274974ca21f31f498dbc5a2405ee2f007fd65)
(br 152
(pk 9 29 0x2bddae33a397a76858561f256b91df262a78562cad2c6e9051ed25214fb0c15c5789cf5d29775622e324dd3b17b8dbc4563b92f0bcde3bc27f4ba76bdffe12b667877fa1f0593fac3a629d81905c527a263982917b53ec36b9f3d23b4a0597c17ef5acf15b9dcac9e45757e9be3c4fd6f28940f5865bc52ebbbb6f4968d6babc498a1d4f92498be7b0e776d868d4f22f498c14eb31a864d57c573ddd450aa3cb75a49e260bca74de89cd5e1f47ba7472d2ea16e39bee4bb45f5dca7702cc89edde075212ecbda309f75a0b5dc9eb5d518544e5b0b294f8a30a3c6cd7387ac355389dc5149bd290cbc57eafa9ca34a55575af1e152489938e75ba7d291586ea492f894eef155491589f46151ddfa41474f6a6e5b00e83496bd17cee099df1a502e492ed5a7c7fdd389b76f0a34574cf6bb3797649d5ab01651debff69128073b9bd240803969a3ae64854239fe25c312de9254554ea9e2d3dbcc27e4ad121456cede925ae5fa3b1752c50bede298e9ff01ceb92634f3cc273c37bb976b5146eb7b095c93f74562767fb91)
(pk 9 31 0x38b06e8a0b39c3b3696a1a477876bd214e26781d9e645fbfeefb4ebf9bef3cc21274c99c77bf6be7eed0ba8667a0da1750ee8beed4dd9e55d0afb7e9cc33d389cc7784f4e9ba86cf324b82c2ebb8c3b38a29d44ce71b4176a1dd797a3bc88a357fa49e1f35827aefc6635dd5cb9cd4dc90834bb45768c0a8d281c3b3e6af4f85d0e6d261db88ed8a165ab1e9c81ef43b7717a2e671de5a9339dda519da369dcbe5785ed205fa45f77c3e7382c56c68ab5429692145a4462ba43ca155fcb451de89e97c3bcec5eafd7f33b6b919d139342109bfe18bbb469e296ebb22f69fbc93619e30e9babc9be3368c7f263428dde0e9d89aedda3682990889e8441a5cea0e05c64fd7c22a168e2fb0de88aeeb77cb96b46940effbec9d33a867c88d3342d76e70b9d60af150cbbf18f398dbca7df61fe7e2068da5f28d16d3f4473b38ae1f26d0588bff751d2e95c739def117f5a45d0b1de1dfa363ed8a56451f2ec0a9f9e9455f1aec6d069135a50ea19dc77736f)))))))))))),
(br 174
(br 114
(br 143
(pk 9 33 0x5a89fdd323f8664acc7cae992cf1cbace8185c6d74e8bbe6b57dff75a07074778a76ab333abc7681da4e9632730a58e75ebac883bed39fad26c525ac919bac977736839e11fe4ba4778da5a62275992fda115d19bac93665d75bff8408a4b46d7e92cab75bb50359ad2de24bbbf4e741aeb65ba4d66f7fc646d2d1398a5169c23e15e94971fdfa2b190a4cda4b4aadda81aee30c9b4de1f15e088d88929744568fe9a80d617fdfb36eb09e0acfdc6f61258e657b7dd7fd695aba4944b8225fb926065a20956bce7368ad84b5766c49faf730e519550f096f465ee4a8fb2966cb69011d98c3a633f98d4c1e05aaaef68bb7a44cb363f7adbcbaeb7b9bdda326b7326c48edb305c91954c0cc64e4d83e73111382fdd666d169c2965e8887cab5a5e7495e2432e6f11d6d4a6024af740d053685)
(br 157
(pk 9 32 0x3ac31177aadd61be5d2e993f538664330cf24bd1c19eb2d28c5d32224b74df253ba53555d85fd1ad565aaef69695b92b9e0f92b3f08e0eb3dfa55b2c96f95d55d357496f1b77e7ec1d6fbf47783c2e6f06ac849d5a26b2841b01618a1afafcc6372f3d99f04e92be5a6372983d751b5a0f99650deb5d32587c4e3ce92d75d2974bb4db8fe2d32f17b14f059fee234bc162555ec308e62b52f76afa9ad53fc95bafd7cba40fcf3f5ce17b79eced827693b39df2d2171dfae4b2bef42ffd03f3cde4add2ed65d2cb8424b3b093a0d9afad3f61465e3b20fd95baaf0146aa8584308d247f39c909bc1e4b2bf1bb64331b1201428c71f27f3212f1678bfaea1524a5da1fca302d680c188d2927ec27b9ef7d5f85bcf5a327ea4cb8b27e05bfda76725c0592fbba5b92402daa55d68bbb1b3f47c2faffbafb32298b9f755b27ed5cbcf676ad78a0b28485e1e6d)
(br 171
(pk 8 28 0x5bcd822b70589d1baf5dc6fba2de085cc2da49baa7316e838cc2c18f732bdadc3c8346d12617640e90453da6b2533df65365648dde8b833f9c3e37f50aacd96b20dec3baddd357e307cf6ba92127f82c6bb4a557a5f3f3472211ecba6aa2bbec3e8b7b9bcee2715f6f8214ea96e9250b6444d6823be39b0bc1594ed3664b188946179bc45ce12769db37753f03eb7093bfce19a0b0a277ce3bc0b2a3b9365ec7115d09029b4773b4a34917dea5137f6eb19bdd1627638bfb4e755796e820f6cb1af48dcc7b4d8ef911364bd75af690f99)
(pk 9 29 0x6d2ddec92c217d275b736b0f6b1c64e7547bb48ea4b0bafca69fa4b0a6c48ed4d936ca1ec5253f9503687b18b3fe8251b3c850c4673a6f4cfd9f656ed6acde9f9366d491465ee14584292b2e7769d3f059961579862c1fff1ef2f67e32349fb2b075a4ab61ba41d6ae549fd57fc36a849bbf2fc7c960b19af5ac9b0b9c4a72ac857fd8d6906cdebd02c3c9c4a10a7e1703eac6e2b263520fe5419b1987f5592cbe8bfb4e642a375a5160b5ec0c771df1b0ba44e82ed40c88e9ffd841b5070cc6e9f904dbb217eb4b19569aa8394c3d1ba2d0349295d2d9ce7765aa23d616e8539a062bfb5a448ecab76ae89d8df2227b38a4ba46251ba15f53f6116a50cc99ce354e6ee312bb3e0c3f6a849bc908c8796983650cbae3740ca64194617c59c42f2214622ee0bd941e221fab363ef28171ba069519cae15e6cafaa76946eb29a2c8dcbe481d4d9cd8e8b016a9bbce70bbdc5b60e6717b1dd60b41a2cda223bb7ad228c26e87b87ba5ab05d7a7e81bf51ba6d74e6239e4281))))
(br 106
(br 143
(br 103
(pk 5 16 0xc78729ef7b9bdf6d187cc32432ee2de08889d03615664b)
(br 123
(pk 8 31 0x1ce0bfad5767617d83f2d1b5468ebf6e3b1ccdac6d77da06e23e7beafa550350dff651596df6f466eb546e5a059130bb9371f25e16c2fb57d1babeccf11b4f340ca725de8040b61f181cc26101327f1c4977e3e4da7346e5a7986dfd270da1b4c96f4984c264336a22277489a07247cacc7f4906d7a64b5373b8889eeceb7e9dc6d1dbe47f2d46e27d19fa225b3646a6d256a6729c5fea9249376d1dd)
(pk 9 35 0x53158e720c74ca355778aa3369dcb456d19ff3f84efc711f3c714def16c6e3bc95d9b2f49c2f83107e4a768c47acb7c90c9a49ef6b827fb74e24d912f56acb0462bd5dff8f368faceb06dce389fc7f814ce12bd3693760fe65b26adf6536f84642f187dee026f26c9b634115d9476770596e520a398136e0c8292e3f82cbda312ede05da836f0681dd80b1c664d46f2475995a96e4dc905a0958a6c6f3d25c830b57cdb94e8d68ce37d19efc3e4d90373f70c91073f7bad18cb1ad43ec731c23a9d1abdc230a0afd3715ce2c4a746b2ce602c77b87c44c66f9bc8d77139355832dd926f39dd65b898fe3b5aa3755d98679b5792dae2bae86d5095f6100ce777c765a6f8e906d9b57c6fc1c67315ed4ffc6e29c0c02e365d7b7e616397985ff2d0b31dd98c9d06021f7baccdf8530a6c4c6d78bedae1c94e4b59d520877fe718ef1b4e6e913fe9d10758ed1b2c96d71c6bde28da372379b1d8ae9bacc3ef7010f)))
(br 157
(br 135
(pk 9 29 0x53ca8bb2e4b0a329bb1c28ce7f9378a75a0b859f385c218dc53de8b4bf91bc19fe8d132ae170fe78b4e14b05199fac6fb0a5a3341b6e06a69e38cc90b78bdca675bc55f36e53e95e8ae5b74ba7392cb737ad28ded42d71c051b7c935cb36e258f3b1d591bcad053e5498e1646ceb67be3751aab9b4950eb53b2c5f0adf57d5925b0a4d46e3ca344d8e33d72362ec6cdad7fb3a4e9cf13abe5596d2af17daae3f87ff41f2db5c76af83ca690dab05f9a28b639ce5a3236f6a2d7b714d4eb48cd1b8bf9fe268daa22c7129f0aabaab2e4a433acfe61368163e2d3fc168308d6946e2feaabf3202cca4dd15736a49339d015d5be8374d5f1da37b51244dfac17df4b8564ed913b9c8fe46da44d7eb7c36bfd5f6702c575ade85b993fc961f759aecf591d3cb0f8cca75a44d7a7fca88d6760dc218b21186dfdbb392dd5f39d7a5a0e817d6e9a371d87c5)
(pk 9 29 0xcb950636e9a6aabad43ce73dcfe923b32b5c7f0bad16f1b95e05d22d6f388bb29bbd03b0935d202832ed3d1b89c3e6f2da4ad569cf0144f3f931694f36ee7535085d28dc055635d1b5ec9084498dd7aabb1d76535aca26017494cde5bc26b958ec7fd90b7135aaedecc9241e2b7cba404cec25b2adaed90b33ff5e2578c9f695b4809690b615e2c27b5516c128cfb0cec9b44ab3c2cf9eb6502c0ff9025e80c7427e9924eb0be93099f06b708d0f74b3bae344031b91b8246c99243e579c9bec1e829e2791b91b616fd84b73a4df5ec978a3441a2fb25c676475c957d21ba675e568cb6277d93d16bb4146e260b367a44f027f077ebe2b2dda70abd09d21af53574d6973afb32268b0787cf6aa820b5a0fa55247580d6c2b9a402238075622fd0cc58ae2dc184e6e014d2757a0340344be592d377db396512c99ff84aa13c3d33ec3a5a271c6095fd573de3ceca8d9d107456223b410c932ae5773a7b09fe5849608fd301389d61f9e15c06bec6626c2b541d936c5002d6f2c4efb2d68d7ebd5517f324b468cf0cad92ce26d1defb57c6f9ab02ca034b6ec7f8ff324c02c226bf57df2ca278b8a1970c54f146f7029b737dd))
(br 171
(br 100
(pk 8 27 0x2082333136377fe6cf36ac66e913cf7ee3f808bc4d313c0bb2e99b3d617b78955f74879d7df00b041e3e634939a6c82efa324d513653a789fee0b078bd15b3f6c4626f3cc163375c58232240cf346d36453fcebe279568acb0791bfb1fe37319049eefa329802f357c6d950bc46a86716229ce3646ddc5bc125458f9be0f8d93f9ce9af737b0a798561e1bfd29a516108214a2688d7cc44e7a27)
(br 110
(pk 8 25 0x285362739b1af43e0f02cc49516c7eb2bc441d39cb7638fe9b8274e546e6f15e73ebd9c76c9bcee8b15c4ef94d87d048bf6af5d28c115d8a8b079dccc651dd42838c573ef2c142dfbb77142eb115f5f282abe315ce6ab1ff54aac7b489251fb9a3851e3651fd1baae6f05b2cb71983cbec932f648ded263ce4cb05c5016a95fd69fb2f02c0bce4c305a363bd7a337cd79d8c0bc730c83cb92b483faed96a14dadcbe97daf1ff8e5f42c837641738b207c5a4b126ac6c763532d42ce56928e415d1137bdc5e7de3ad257557b1b3245eb48b811d6fdd8ae276720f46e4ae9b1db22f19a6cdef725d542e5fc33d8a1f74c575a477888bdee14679bbe944e74e0c4d60c08c62cc73f83f3607e5229bf64df)
(pk 9 24 0x2f2688846d1d8fb28d8a33bba5d34daec913cacc73687cb4d7936f66f4107903ba5d30f8da9b41a831446e17917b988cc424da79ecc2a6d8e28fb05a37f7198e7bb5a5158e09eeaf011787c9a6741f2720d4c278b1953c084df61badf2f655a2b1878458c9a5b3798ecadc0f842c51b9977a7e6228b086347e9346b499bbeca73a489c1f9b1883c086622c28840f1588c13d8d0d95b4c21aeca60d4e7749bf64f71bd8cf6aaca2f28ef4df26837ef4442313a361f1bf8ce37759352a779364db139d058d6a11b2d7c9d09f1b87d1636b4723745a37d66ce53ee6c630528cbebcc3689ef38211364bc2c9b773aca70745fd549357469d61e15e6df607bcc79c11e6921714ff8c7cb5d8bf94ef67ff6477abfee3477e63bc669a428c42afb28889c5d42411e7d2029b77d5f22c6e2f31b78ef5ebaeea5)))
(br 185
(pk 9 36 0x4d89ba6330f8ed6a3694e5f217377b4611c3de27daa8ada31fc76ca4d2ef7305b5607ffc7ed52f1763efdcf35ed27481ee62f679cfd602c0c5b8eb0f15d69788ec17860c15a0d95765b99dff6ad591d82c5eee0f315a59e81ad81e35c3ebc56cab5131dbc4a4b75a59ef76ad032d82c7f17c58b495d3677788fe520b7da07b22e9b29e9b78ad3850375984ae53923bb6489b24f7d8579b28c0f6f0bc733b9f78516d96536986d2cf36428e6cae0ba6c3cc805c187a6aafb3c4c9e758fb0c1faf93cafc687ad20fabf065794707c9f1675cd436e72279f32ef2bb56553b0db94b4c95d3bba4c2b63cc36ad910761eaa67e188ba4b653ca816b5459355e15ff40f4f57d257476e96acefa301e575a764baeb6cffc0f5a4b6caaf25ba41d5467394e775d4924ec934bd030f9974bc1e9a94ed1cd8b4e10f9a78ae7f26d692db67ee288a4f4a8d8476adff4182f852dbec8a832202993cc8b9e3f89f3645aa68eea06266f8dc20ccc6e537bbf41eca5d94677459266c4d978eea6228d45dd11a1f85547326ab)
(br 156
(pk 3 2 0xef143a53)
(br 167
(pk 0 0 0x0)
(br 123
(pk 8 28 0xcb2ddfa9b68c5ffed1a957668d5474bfc975d8fe2f2d9dc5736996bb15c5fc970b6ac3fcd9930da46316105edff20a7969a0e3bfecde45ecf40d165b5fa6c7c615a43e3fabeefbfe61369856e2b5f8ef5ab2928bfeef43f8dbb232e548295892ce740dff655fad22f16f857a2fe2625ad969d945a37ef1a8ec7ff58c4fd0b1b43c2fa9b209917f5dfb624b25d6905a2c1eeb678beb21fe370da448d135ac9)
(br 125
(pk 0 0 0x0)
(br 227
(pk 8 35 0xba6b8f69bf93fda30a79536f6775d39cbc36c6d5e0530b789b47f6179461fecb25cdbaae5e7f0db031ec2d761fcdeb51308da34860b15c11778156a3bdff55cf671c63d89b77c66fe905e3fe21b7aae603e5ee9536ad5e7706d6a4b8ef366f1305a0724fb7fce682c6af40ed25b03ef6c6735a4b60b8b06d2f5546dab7ca09cdd368cde1e40d1b1b4a626f13996c570fbdc1e9b17ec8c6c755d375a9ce175a4f6cb77789cd25f25b7fd367d978f6cb68d355abc5f2e99cd8d043c2f1b4e692570db1629d93fe5192e64820f638dd88884556eb)
(br 169
(pk 1 0 0x4f)
(br 172
(pk 5 12 0x13c12bcd77fec682799ce7b87a6fed6ac2ad29e92c4c7b2eb)
(br 52
(pk 7 33 0x5eb196eff82dd68b7714c9657c1e5fe5f726ba6533dd5f37f64df4a6a016bc365de4b5d3295d765f6d477abba1758af050baae2b92d6ae68b625f71a78c60565a2ddcc895ae819c516af3bda41f9220bbb7852c7659cdeeefb2083363bc66735dfb3cce71fc3eeb0b8ae8b6ca79463e66cbcab)
(pk 9 32 0x55d695dad416fd37b64646d46915ce6170fbdc95f94da07269ef1b5a89a946d68d3cf9521f0ff1a47be59229de98cc8466f2bf64b5190b13dcc4f1bcda0b195ddd5a503770a37b2d8bb638da81cb67337bdc2314e95dcd9b4bfe11d053ffdd5fd5731cce5baf0f9f480b362be364c2617c65795f1b2355b8b6c7a32366f2d1aed8eaf236945bcaee4dda9a3b4a787f475694d92be4e6cb7fcc8f74ac2f936e3dd7aeb64de0b1928e086f22ef23e6f97b39c178dad384f9ff8f623058cb644d032f0de5e3be33bc770daa71623509e6f2beb1c90a6a7bd393996ebcda57928289eca5739cc38c02a79ff7e61eb8c9ef6932c2c7b4b1fe5bb5d37058c9335c1faf17f259214dce74a836f174c4ce60b2f6c98f4657b789f361e097ee0d9499cbdd6d19b705be4ff1332bac4e499686b506dcbdff536ad434dd5efd15d5705baee8eb2f3f82f36ec5cc765a2c30bad8177355cff096c414161e1460bcdb78626d8b014de8b5abeed20a7f7f17d94336897ae262fa5f240f1c8970c0fb49fe3b7b1870c6d325d55d5)))))))))))))
(br 98
(br 118
(br 143
(pk 8 26 0x1306ec4e020f2dd3f17b09784976e61f29469c56a3fd6e1dda60cc32a31ee9adee32cdde720d6724f78f9c3547f9d5d20f7b96e6dd9a5ab55da48ef296920ee8896df4c2a713106ebb8dec285049d483f949cb2cd759a5390a9b89c45043fe0e7f1b8bbbaaf46bfe525d1929f90917cd9042693a0dcded305ad2bd1bfc1ae97a5ec1c444ded300d94d653afd553f5aaedf46d39b5f6df0c926e8642d218240653ad40ecd9746594a115afd1a53c6c4175af20efa06d7446d384bd271f385360b0f00bbb84b7115a466f7883da71be3208451b9ce3fb1d370d35f4b5773703)
(pk 9 29 0xe74aa2c9511298ed1b9bd6914f1c6cb60b614189ec730abed21e49d9051a377e9850a2203c2cca5442cdae81256ae6cc0c0fc624badb91b93d85d6bd630f9fcc20f24c1aecee674dd7abae626c3e4dcdd8e856693cf102b526e2c16730ed943958f08f9cabbb49f2818926d038dc65c2819c5ee023b788482c3e5b28c33064d9d683c72477ba6323549b0a3ffa549c6502ba81a6e522246cdaf584bd042361d279ad55d34a8479f9bc5326cd0493e093f759bd25695d554dfdc8dccc9b8b2361e04cdc0c4d378489d9fec97b68dc8857e7eeb5be33da6086372744e01a0935165182140c66835d11413e4cee0e0ed9bea186a90c4eb7c037fc9d19bb25317a489d744281de827cdbaddd056917a2c1e3ed90b3ba6cf34d4c42405898227079cc570137bdc5eb49f375240f75188aeac9d4d6237695237831fe17a44a3c611ba735a41354bd2f0788dde88c188e178c6371f05e0f79b29ad21a2db23cc88087c6f9b2df9f9be6569846588a357d27584be0cbadef729dd627c121490d76ecbaf72145f6913c991b27ad5509ff2f1ca0df5f1b2927f9586497675389fe26e994ad4648513f2ec85e4f28c4f1175a0e37b3))
(br 121
(br 157
(pk 8 33 0x73b5e4b28b73e6537596c3e8d16389846498dca4ff9f8fe0b07da5545fc2e82075920376197bf2cd6bad41b49f62e1f30a265b0997f0f03e9acfc4fb8af83d217f0b811695a27ef78d8ac9fc6e23252187ca4a6c716b9cdb986164fc5cafe917b1b1236ec80b94a6e2dc95a6bd54ff138db3815ebfdcbd6d319b5c3cb60d236aaa4355ce729a2d8e3fad3843fb9d28c66925f33f618988da4cee90161ba7d9eecf3108e3333878ad1baaed9579d516c75dad27b8b7d91209ba85)
(br 171
(pk 8 28 0x35b4b076bba4a60905c11937182e7eca15a6b6919bd360e62c2c6e05d6eb4e394c19dea5d90f9d63308e44cbdd06695962c2366f95e23883730a448dc6f8c962b87e6c25c957ca6c1d8e1f19abd17030afcdb188c94194ddceb047615d7b2ca5b87846d2b0acd10cc59740c96be67fc967e3ef26611d7a6ef60e23057bb2a726dc51df6ca705e372852196e7705d3f8d93fe9a6e61b643f95cbf823878ac97fc2935aa4fd2bae75c901dd9366f51bbed83e511b96fb28d87c138525652730a559f92848bfa6f364fd7b0327e4dc6da34863e6274deea2fdc623a73f37c66920b31da423823c6eaa639140c823e5797f24a593774921366f1c593)
(br 185
(pk 7 22 0xaf122ffb2525b39d947f73a77048585363bff85cc4c535d9284dd04b0da42be37d929c19ee1283aa2162c32c86aa6617f675fb0c259a1ce6a2fe67136c82d2188e15e6ccb690f07d2a660d847c24d4fc719b26ddc5b264a94ed71464bcd31218dc63868b1b57681a0d1ab4fd96904aef34b65365557dc91291)
(pk 9 36 0x14604c14dd558b2ff6175f87c852d89e1742711c5dd8ebb1051d1cc490a28d036baab56c7dcca21a37758f73345d1bd565be4791f3748996e5671abc19abd8e5086710f03f3c1db83608ee99472687d57ed1bb16ad0365cf798f5e6c9b3ba06bb659f8c47f655dbaca65b928b1970a370fa7e9277831113b6457bed9ec736735fa4acda7e7da9811ebd943f1b8b808f1bbf45c4c2d035d82709dcf353795460b6cbad941366cded360e799b24aa8ea190a5375a377b8c12656ce360ee905af58eeb2143498d375ebac3efb368853f82e27f9ac28a78d03d9215cc2146d9b8b09b1fd9268f99962d1ba06955e8cdd72426f9a4d74af4a497257d1326d6e6ca985d8e3346eee4dd51378dd28b0f99aee45ac2df2aeceac30f8a37b851b0a9681b5c8dc95852dc251b11133cc7f40d16d6af1b25ba363fba6d72428d1b888866ca3746c7f9f9371383caeab6912892ee74f1cd988cd83b0af5d68311412ddd17f))))
(br 117
(br 127
(pk 5 17 0xf7bb5a655363365c2e8b0794b651b82ccf3e767187c87c24b)
(pk 9 28 0xd71bda7fe2f5eabca6022b87c96fd1b5662376f11bc3ad80c6e2f07d1ba5d991b40ea385ec21d23717bde53148bd842ffd2b90322730214fda3b088da764af4d50f8c022cd89785c1a2c924e0eecc043c52e7734eab49fe8dd860baf3de4b1e7639cc5fc571115a070483ee0bfc3a488844bc166b14d99ef7b89c1f2a7ea08c76401a2cd52c4178ebc04572becc962e554fd218892b64b763bb00b0e9ef3f02fe481a6a35867549237623c94c9fdd92423ef1b05d2863f38c4b46f56d22f195a1f30c9ff873789c1ffa228dc51dee4b2d3de5b9cc21aed0349cb1b306c20355ebb3fcb4d5ce6e90f92c1666b591b93a2dfaf74113ff7250861f7a22f1396e335a51881841b83b04de57e74fb8aefb12b7ba61b5896e438dae9ca89587c24d4bd4b643e025a17915dcd8ffcfcdf0619817db539748afd7fbb2e227ba545ad33844c8b4ada8c3de4ab70cf7ab89d36c227f06926f339484654e70112fdd76e93f60b0d984e57c1617316acdac8b11baf826d0da1127efb66f5acdb1d21ad294150c9b4aaf090f366f0ccec38caf19179871be525eeb34a9f2a4e77497b04d619635f3014d92ddc3dd))
(br 137
(pk 6 26 0x1696929ffa0e3775af5555ee9179fe530f90bfbc27e997082e7e1f39b27f166cbef0c19ffd7ec75eb08b9b237bec2d16b7186fc22d83ba27e225b8c9c3304572feccb481)
(br 111
(br 143
(pk 8 34 0x27e7cead4bed96ec315988ffa9530da7cc7f9b23b2a81a49ef46eeb5786d4adf93774338e0b5d9ff6557988ad2433b4d1ba508aea3740cceb51fccc9b26d28cad5a4537a241cc9695abb06749cd6a0b08eacbc83838738cd3f520e84cc81b7fbc476efd6f87ca9a939bbafa2b49134a15f8477583a458e379d4adf4913b484ca396931dfe57c86c31431dba14e4c6dc4d1a9f2ff63e5c11c66cbeb95e75937bcf97e94ae9692f08ecb9ef2fbaeb50bc25e9387646f690f)
(pk 9 30 0x4abf4e77fcab6b7eeea5f6ca75da372149fcab0c7ccabfff64a4fc5dae6dd6758789d068214bba0df3845d175ac5303aac37d85c6b4292956551bcda0ccb844e0f4137c3a72abf6b3de4fe0608f20ebe65ae12d826d0b5687ff10a50d859ae939e6e2c81c6e4dec83dd62741a0d073640fe9e781e50d357592b2d5bd33492fbc25567cda557a5b2ac199e1e82c49f8a1cfeab3c4ec1c7dffdbc520f8ddd682c261831aef4431fa1cf442af4a7e4942362bb14d78c63741fdbac5eb720877f93e50a2567fe985499a77946baf20eb8a6a1dd33e3740c778330c9339967e2d7097874e0a0d857a4146f955ec749fbd94599877178356b46e9515b64ff05936942e5361b1d6919d2a992dc665b13a2d06c282449b7589b7731d6e3bcdcbb7a9079fb073ac8a368dd04de4a5644764536c8b906d90b1be2c8b2707ad))
(br 143
(pk 2 2 0x10ac22f)
(br 105
(pk 6 26 0x5e16bdf3497664abb1ce2c576522ebd86b555eeb0a069b1ad7e1f639c537468cc4506ee5d2d130fb3d6671026d7d96eb4b64a755)
(pk 9 38 0xb30785c225e03de285114da0b64eff24b13297fcb3236ca3b0faf43d3f4d817d735e558ebd35c9d9a81ff21787576c28dbc860ce5264affc3fba7368b42985bc31f74b0bd4803d62f4ddd0caf195177705e375a88d50ec5ed97fc1e9b39e7814df2c57ae7139aeb625b2f561bf73d2b8f70bac997c3ba6bfe8c37fa36711325cd4d5f8a34eb66ab87d362cc9a2d570fb9d78b0cead6ca2cd2d86319b46d50aee65e155ac051b361f2996d4339a6e22277733ebc1e82d936835ad4c3540232cf2edaaae1f5f92ecdce9b73a8f7f88ebb310ce65e9f839dd0262f135a6e1f5d8889ddd5e0f416c9b40f598b96f9a30936199b82eaa156a2619cf295789d04cf36816b725a37fb1fb71782c4e82d93b9c4a7dd9a5ba3acf57a9c0c3ab96545d9e755da37b482e2d446ff929fe1b66ebd36e330102c8bad1af9ba55fb67502fec1e13e52ada4b4a9d5e2585ca7058cc45dd1b2d6096e55f64bd7346eb45de796e5a5fc82731dbc586953390aaa02483bfe2d22ab90a8336b498a37818b33e4659a15cb4a76a7335dc4c584daca3b55c2bbb99edefb6af2cfc521a8775f61f3772eb3114865354cb8faec1ed95a4b717f83))))))))
(br 70
(pk 8 29 0x4107a2d85889e28dfa8d00c5b37894883f66cd99b4025d9b4ee64171901ff89e024c42816f68a924f3bb6451b0a342fd61dcda0b07b084346c380b95558f61e2f4120ad209468dc96222e3a9316ec90a8a0b0da264b6130a7c908c582f92495599df6bd1b6cc62ff0da4b599fe4a0b17a4a3745128702459dcd526555ad40b77169468dd1485133205898a737c45989c58d3312a27298850f68e92d91b4878acd61679dc518cd9d1a2429eca8de0f2d6917f63)
(br 210
(br 190
(pk 4 8 0x69e6f5d593fd7ad941be7)
(br 118
(pk 7 26 0x83753fd75d3cb29121aabb4da0657cdf01103abff2ed03b48461933059e5aa85caaf45c4d1a75e6875133dad252bd4de360b04946fd7db2beeaec3cbe66ce68d4f32d034d89c51a0ae95506ee40ed207de88552199b9ce861769efb632eb3be1956063c898ef418bce68d28e20c0fb313ca3cb5da6cb22ff0c2f8c8d378c87c855a4c7769261d54d97f2a331387)
(pk 9 37 0x5d8bb67b5c656984fb3484cf90c7fc6ab218890d9be4cabed3a360c59a78ef46836bd0593709f3baffe23a06410536690d462f41a6c75bb133db80bfe4b2a7ce8340c0927d99fe2683955e99e5801295e88ecf0584326e336eb3c2197af43e7f9bc4e4f4107b66cd1a00995993db259d086246bc5579cc1652cd7b00bbe59d4b3bb0a3808b969899b419eb9c4a5dfd9ed1cb3afb6752d30b90aaf3e4d72143374ce5428f863abfeccf919a2de92974a6344c6688f761fcf90ba796d762d933e40864da6f62004da0f13eec4d8ffd032e83e1e6f7fce70b8431bdeca6733b967b24ac16146f59841f02270865705e3994a146692ba7727a34470c9b5860f2e41c024f5d3ba0af51acd7ea0c2e4ad937c0b8f9835d4d96dae4d40c4c5259dd40d3626937614a426d3d846d89bd037c90a0bfbffb3c47036fcf75d64a3f87c95127b29a2d05b20f7fdf6771340c2e679602d03146775a57a8d17f5d0b99966838147820f13c8b2a0ba141efdb3051eceecde6177026549c36aec51ec9a7ffa6c11c0a061a301328d11c1eb527b3d25b2d3c1e5d0c5d4183d3714240f415f49736e75086bb469b61c9b61e301d61cdd52ed0e17bf)))
(br 186
(pk 9 30 0x11c759f84aeb2dd0a08169736e7f80dcd78d668abbd4380855aa9fefb1fd967b5d6bcda9cb904cc9f9ec51cea8dc66d967279af57b6b484a59ae4fee8feaf0fa490b1614f5c3e12b4afdbce82bd222fe3ddd82dba13d77a61f1792e428fe879b0116eceb85d9bd741c1cff334d3f4b5e8d635af45fc9b957ce8b9fa9c2425e6e58d71b92a666baec89e411be68dc51cc46655c182856f80736cd1b51b9974ac10a1d7058db8535cab67a376cfce5d8b5d8b6f67ec1c4596832cb0d83f7d94a68dc9a79a555f06abf06ce28d209e7ee2f19808b229c185f546be69b59e9b17f0d97cf97c2956bd26c36499541cfcc2aef2c36c586d61b183465f1904e71787cf74f3dad01551689bad7717f2acf6cf016583f1474dce1fd9579eecf6f214319b43ed62fefb65809565e3dba6527f24b19b1ef977985e08eb506aac593)
(br 104
(pk 0 0 0x0)
(br 218
(pk 8 29 0x1662398ae9e66b13111fdb28287062a709a533618eb0212be8ef1fcd623a7986eb2ad7b633a3f9ad0e2527ff0c52bec3eb45591fd6985fe12b099fce61109ffc285fb5938d18d86a1acd1dbf6351be6b49310b9d4c813079d57d53b1d702cdedff458483d8ad15672d84cd1a55b0a32591d7f3cfcdfc4fd7d27aee5c28f8610c675069e6c1c44216146fb0b4e5a6dcc4a725a34ab832f6eed95eed93bfd9d17424a6cad493fe445ad60ec5d4e112f45a0c254f0f194a75eccd78700a5afcb4cedc4a21a3576c289a7e6d)
(br 226
(br 126
(pk 8 38 0x1845ccc7707889bc4ed93f61cb4d54c9966cebaf4972f67b18d9d73fd9e7bd8e6e0b97f9ae20ba782e320bbda1d8ce6aa1ca3acb96994fc8d70b495fb65d31478a3ecd702737be5ab21730c1474392d33decb8a70566026b20ad6f3a3a1cb0732ca399208bb2e3be39af0623d219e79975eafb1869ccb0a0cd68ee69fe1c92e5e6f13dd1045dd4d75386982e0cd93961266aacf6332ff2de7328ace4c220afff4b49a6b0b9932e28e4d3fd212f49a6b2d9bc4e10e8e6bef3b1b34c34d9cdd2355ed81b33a8e8725a619bde19a5d5f27f420c1d9ae98fe5346c041eac9945e59984222fd08ce24f3a8ef57ca7be9852c07a5c1a9b46aed854fc4c79)
(br 50
(pk 7 20 0x98ab190ce194ed93f80df8277e53245f9935de861328dc4e6bbf4979955bc3fe33cdf69b93c0574ff5657a125f99cbb0ffe29d68a74b13666ec2932775d3a9bc9ecd2595706d7)
(br 34
(pk 7 30 0x42e5ca4c30f4de8cc6de55f131a555f692cd2e4d8ba49901a7bcc34f2df539869625241a47f3b8ef3cce75a9ed69637db78817c3aa4dc39ccba6514c37f8ff83c23cc04ee9574a6c44deff93dd08feeb3df777e33a66cfd1ad70cd492ac65757dbf1397fccf359a263ce72e7f96758d4c5764cb421)
(br 96
(pk 3 5 0x554a8899559ef)
(pk 9 36 0x18a54ef54677e8eadf3ed946038495834674391435983eab0ce24298dfe8dc56eb0143e5cde75c925d1d78abceb7e2f6d6fdf92a1e59a57f44e8b3ee0a3730f35b25f5878c390b18ee6d39484abde2c6a4ba49d5dfdb2c68eb79c2e1cad35a4c88356637c9561a19699f6def159edcb3eb25cea1378dd3870e66b58d94d9cf1a55fe021df1df4878e987dfefd7b633aab2f44205f1abe8dd16276c82e7e3de8633256cd5f315a4d6cb309379af15a4e662af0a35be95c335aad1b8ce8424a9af0acf455381e960aaa76b50c057cd2a4ad99366f917087f66bfcbfc6a4bcb98932f5ee3f8bdb202921725844ceba6b455eb2d474eab4b1aa4b0e342933ae185bf18c99ccab539fe01abe37cbfbea54f32877a3fe5cc446f6786efed72e8eb29b645c7f6bc6cd9b35a4aac33105ad27b4295ebd39c7f059cc4d5650d979b1cca3634124c5c2078c7099d0085c423391733516c6a4d2b3f04efcff5ec68c28b8cd25ab3175a54e637c24778fe1c95610b2cf36bbbfaf53f6b09ad4f11ba2b0cf6e3cee9f6fa132fff32375dac9979265d2e5a600e5efa65e6e43b0eccc45dcbb79c047f5659e924bb88a63a5be76c231fd1bb79d5ebd3159a15693a9925bbf969bd1ad783)))))
(br 126
(pk 9 41 0x62025e8aaf3596a1c091f37cc101785d30a396ace09aeeb3d16291472f323c62912ea2c1851da74f07b651abf08af9dbcf873421678ae6bba7b2d398b60aaa1c249e0f6ca358cccb3a194b9fe5936e19751ed4e6105f662babce66504b41e12875f93c97469b7174bdfe179aca60f092d43afd1aca1a5b26f4d897610cad43acd160f6cafc393b70860e79622fd553599a0b650e28e10cb26119befb9d4c2a776cd39ae6f3a7fdb3925c8d4bc9dbaf9afe652028746aaaf6cc7be9a3b6421bf51abf43bb66fe4d21d7f7aaf81e779accd4e83611a51480afd0e65c49ed8c34cc30dc8d4212535efa1358a7997ce51a8e872efe17dd73359d1db4b864a41a2bf7f99737cdb8a57e826f07b658d0e37d36e2168c567ae4f07b651a66c6aa65c39674db9fe593a8f6a7834183dd2905ba163e1623b6cbad97d730964cd0e8d1135968d7ba5b0432926b2d4a0970141d72d3346b650f06aa8bf325d029ba1cd65b14db9854ec6274d9d4ff77042965a665bde1668b1fb6f39bddfc5933568bd8cb3a416129dd083676e51cb4c77cb8899a1e1857f3cb3308cde108ef5eabe0d8883d7ccdf5535862c20f334a274d843598bb0abb131e53f)
(br 156
(pk 6 26 0x665d34f9a53244d16699b77db67211af4f33fd7735e6875e805fe73991fc533f6c90f84938621df314b4a5dc77c63fd3f4293f2e755a51a6f3de5392d7655843)
(br 234
(pk 8 34 0x1371701299cec745ae9796f383cc3bf3cd3c058fe9f14793fc3f8b6cdf6799acde92f6b48f7891cf41072fef4135edfd52fe34cbb2ef98943e648761e33b70febd6f38f21d70c04659c92e6dd5f742efebebe741a87359fe8dca72f4f28d13bf5ed8ce80442ab0abbd10c4f9f85eddf9929c9e29c989d36822d0cef58529317eb09e62d5f8efe58c836a906d990488089d362e3f9db9844305e7f2a6fe19bb)
(br 242
(pk 8 27 0x3aaf588a7bf2a819e1cb92a6c4cbc8434f75bfe6fe2e0cd06df82faf2a32f7ed66bad4fc3e7cba877e64bf8d2adde307b1c4d325c34d3f2d01ba549f967854ee84ff2fe340bdfdf4b329c9af6c674922113a9f9e63bd7d66988466f4db1af5d42259a877e649bbb27ed6ab22cca552a80faa01a2e1bd2f23319a1987d62df55b1bf156d630efe54b39f82eb4a38836fdd65a7fbe76b8277f2a8d0ccc97f8d761325195ea6ddf3784361576d613558a79f96413ecc755ea9d2a4b5d8ab6bbf65b5cb4dfcf21ff8ca74a9bc855998ad2c3022ebc681d5e8dc0b0f5a5ff7bdf9dcc285139feb337aac33746fbb2fc492d051ad72d87)
(br 250
(pk 8 31 0x3344f2e12326dc7789ec453851c5d684679b0c32ff075bf0b96b0eccdde7998fc81762b4848cb0cff4a9bf9e6044f9f8f26f05cc9e67b08d1b9cef9cde921253899669e4aa1b097a96228b0ae6d3f31bfaa5fe30b32fd3a8210869ba160e3bc1b46eaf9bf899474fd41cb45d8c434682374f6137e1df91aadf1bdfe798677a6fe4fe54c3c6ab2fd863ce3737f312fcacbfba6f092d25a361c10be7d712aabbb)
(br 258
(pk 7 20 0x13e48b45d8e5a347913ea9fe1187fad32c6661988609bbe797bf952df61bccaa5fa7861637e2e5a953fcbdb4a9acb42130b146e7f249e4bf79aaccb9ffc6c1d6f8b23c92d8525086de7ce50d573f37f0e988c1aa5bb)
(pk 9 33 0x5f2e5583adf3cc595ef2d72611834421258bcea68aab18352f230708c21920d42ea72fef4ff330ce34c6aacbb2cf346af48d4ff4a899ac77969a146e33a6febdb16556000df392f2f8583bbf80adf3fd7930cadf9ac67596625a3bd7b6684216bbde5e97a66edc046019c4bc83506df66b17439b75be4f7ce7f94e4b46df8860bdaa5e49710f08929e4d8d976bafa76e312d358ef5eb1af6cedc1b08d29fe61bcc271a6f2aca39d6d94aaf6ec25bf5eb5d84dfd76792f70a1efe72ae7e46e333423bcea026225597bf6323737a49d4aac7e72fef57b668477aac332cbbf8be6bdbbf3c98ca3a7e13797bf1146e4d1cf477a7f7d01665d36c355257a61dbe65cb20275bf0cdacc5dfd7937f6b81add969905af9d2a251745849579613aac6665ee1af6c262ad8efd2a2ac5c014f788eb5eff9cd0e5fcab2cbfc65fdd37a3477b5def09a557ab7cf31de27b16b9bdd65912b7e219fe5f82adef258cefd2a3bc5ca397e79c25edd997635bea19acd08350cd972abd3a9888dd0f8c2e79a86755be55952ab9956f4592a9e45e5f81559bfb5c87bb1de5a65853e72ae7e107))))))))))))))))
(br 182
(br 98
(br 121
(br 171
(pk 7 27 0x1af5ecabd4dce66da503cfbf5c56265b81e2ebaedf74fc271e256b05193a7de951eefc1015be0ac0d94d6aab661bde2cf746e826bba9ac2b230d64fd326a27925bc146dab7fd165b76bef3a2738feefbac56535a48f76936524939add34dd23c600c15d87c25d312c59127e7d13fbb6583)
(br 169
(pk 4 8 0x19e26955516c25a408fa77)
(br 101
(pk 5 18 0x2549c79b64b35aae0b5a5940f8dd0323fb4537741ae91b8935e2cc27d49)
(pk 9 33 0x3f3c3694d28476b24890fb5763842a50b03c9ad207e34a9dc5367942330f9c4db6bbb52a0f8f2945863bd4a5382416381927dce9a7e335b0247d3396d068cc850543d3f73a2b6bbb5ee94ee7374d252ac446d289d2374e370bf2d39f9a8f39ba49d230787ceec729c181ae7d4ac64b4dc55951bba6774948cc4e79b436109562b671669b6fbd3f299d40de374d1b826335a43e955e95e1d76c120fde3feed82fbdd39a9044bf45182fae5c95e5a72ba611b17fdfa956b907dd7e6736e8676c6e2b3097631128ec18da51284f1c0c5d84c129a36753e86382d7058fa9fb138a06269ba357ab7cce2b3a9b6a10983dee8dcdb918c6ca8f46a6e8dd29b62b13270df5a5ae5348ca16b318bdc61ec20b5a4e681e78a11394ddb0646e7763926131ccb2182c2569389b6cf65c7d18d88ba576a37495276bde2fec1f478af2db5c665e46d2e5daba6fe57c7b14b046efbf3088ed5bfe57c0c8f918b79e026bd2394d9f043f1b81e4cc51e9fa359a125596e6d9ff046d5d2f28b146818476ad2346dd226b7d9cc256eb35c25692dcdbba62b214ff9503daccd7db5dd453668482d230fa37833ba481))))
(br 117
(pk 9 27 0x11b83294116a0fb91644b4938db0f20c77841be469682274281f9e4f97f01ff725ba64683296796e22c3fa214c8fd3b251139ad4b4deb4e3085f9112f1eeaa230374a7e5b8bd06c23e89c82645587858c60f48fe491ad1f45c176dc667cd63b13a7e2f5a9cd245fd0e7c8eed25a636fb0ed692b8c9643873ac72addfc7f3a9ff071a3a3eb1522eff4b49d9ccb60cf72ac3e734917f1d8fb0302d3e85af1b6df6ab4aae9f92c563f8a8e4a1d6957ec879f0cb1d78de162593969736785c9491d0a4184767879ff40fdcb4b18353198ebd2b3def0446370612783152d8c98bf4de224a81a2c04572d355d28dd04b4c22e3ebdca307682a4e6c28b1f5060f112078c16be9b47fbe4734b1d8fa3fe0c4b0b00bd192f34da55b1c9a2ddda55f6cbc816ce4f947004daff382871d90f075e41a0da42748c4b87924fc166b41a90053f748fa5b74cc9fe4b29428a5178c1520ce64b0e09e1f19d2a612c9cda0c59c6fbf4ab29be67d696326ba6089faf3e8e648f0e5727cec1b4df418121c2a4d1f4a69515d5ee942e13096b8c8906520ae139d035d8897dd)
(br 111
(br 143
(pk 8 28 0x95d2b4aec1b655f94c56674a98e3a3fb77cb5d5ea58673639b74685d29d3df5d8f3c11698315a46b941768cf5293906e93b8964676413f54a47a340c4fe0d6c91929dfc45a4cb5ea84dfaf965c7cee863fea9979066546eedb4948362b29a064a27248f09a560a4913291e64e755d2182d5e15da9744c1a5aeaf0756a8da493bfe63c8c95773a7ac8d98ae9fbc93820e7bd4ab5225d6382d6a5e413f91d61a0a862c99dae7313469d4ff758fec749b4e13f44b0555ae8dc8ded2e90f)
(pk 9 31 0x85918a3085155d8da11c9c27cab48feeb2062d56939cc2518a9be335071b4ec1a9e8b0df8d6c447e7b2e0d9568d16bbac7f23c555e1e48e370ec3251bf4c52337a3707c190642a99256941abd035fbb9e24282daeaf4919147162154891c7afc56d71431b8544a4e67be43d6a5a71cc2a524c7af14a3737a9837ca119b2e5b7ea866b46e957a5184d1bf68a62d030a32fcff06237831fca69548ddfec3e648632de6b1fcf9e99dc8f45a6e9533be43ca146e2c984eea44296e7e818e76a61830c7094648e4d50545ad5338dd57ea86509ff94ce66eac155b08eed1fe6d41e1056471bd1e653b9a9756ae6553f876a473953e525e2af74dfb77a2bf7de52fd6398a0d2aee0b20fa43de6fafc64ce5b956d603565768cca14757f07d647576b4c0c53272f0542f4a45c791666527706a30946368ad77545b9189476ab4333e06446ba537ba586e75a306ac7075fa0b0b99e94c6d12c0c1ebb769b757822b66f4594dfb707b1c56089218eab1e5e5f6486a66dd23dd11b7ed05e67a432cf467bae7cd79da768da371dd3f46eaabb28c666f8348c564a8b2464d0306b7c9344ccc5abe33284035be0d456e9a06b4a4914107ad))
(br 118
(pk 8 30 0x755dc9092ef8664cab72371f32a9c18a3132d273c26139b6c27225d3e89f3e8a615aae9a9c58efd05b2bef579ceec478e6ff15d3f0137a7ee992dcdb8306c3e8f96b84a5756a3c6b9f274b6b501578b47d1b1fcce0dafced20fe4ff5da9995bca451888ed9b692f0bd5e36ed241dd46e8f1465b031cc92737740d7627233b44eeb0e6b60d11bef96573a6d948f3bf47f3ac8fdc222d946738b0c974a38202f1d948f532d5687dfbc9c4de8d0f03c5534ea8547f01c20b5d86fcfc8fe974ce2f703ed4325e30c7c5923fd0cad4b6d1939854866bc91b7a0895af3e97db49ef0346e85)
(br 137
(pk 4 5 0x8e734a023ee12ec11b7ed)
(br 109
(pk 9 31 0x1b49c9ad58559686952751d75835310103bc26d1bc92762f320d43327c649ab55be760b7de626f55f77704748d3f5557b58d77e0deaaeb32cf41a8ac36939f40b8bced2a0d4d6278f0ee2d765a8df3793ae96acc52aed308fa6f139f388ca2dd66b14d519cb527d6d068eb1c79c153bc239997de638135883369397a6e8d530da06a7d823bc0c4fa2dee8e89d86ed469b74ae14a35da51b87d4130b5c3ef594dd29ba374113a349695734f8eb32823bca8771ee945a37f92464de2af17a06850a67d30cf97d275dbb52a2bb5602444f8ffafa90d2ad64ee61d3cd0116e087d15919f33ec774afd1ba146b92eb1cfb49563ad4bcfb6c245693e4ff7696d86a1864bcc576c746f0617c7e788f0d40466ff88fb52b4ddd0a3a90d571f49626af16b06cf4de91a086f4f9957b9904e627158ec79d3757fba34f7f920da516bb25115a04e78e15b54717b1c5dd65af95da0ba4ff76a4a068387)
(br 186
(pk 0 0 0x0)
(br 105
(pk 5 12 0xd717b0c4e9f29a54b576aaaf46e1b5ee9fed)
(br 88
(pk 4 13 0x1d9ccd687058a67f5a4dbb5cee9fbb4b47d)
(br 156
(pk 4 12 0x5f7ec5e46e1e67b9aecea872d6babd3e77)
(br 139
(pk 3 2 0x5e3b10a7d)
(br 171
(pk 3 3 0xbd0f638eb178f)
(pk 9 35 0xb6a4cd3ab375d169f130032a79d3f0698faa39a377f92a4fe3eec637a03c959aa18ad7daac37ea375303c7502e71bce7ff4125473a5f93ffd2246e7947bcb76a46e46e1ee947e78e64e05d79f248e55ac8dd04ff5230cfd2746e4615298d75e7d428bea5619cfc43fee652cb1e918faa19ac73cf7eb5c4ef123ebcdef7113b0040f91a2cdeca8dce7416142949767d57f591e957e8fa47eb96c76559f74cb77fcab16f778abcde52225e6785f1ec2537ba083daeaf399b44f8bc771eacbedee27579ccffed073c7af5371da361e5b1f4c55765284aa61bc44ab3bc40a3acafbce85ac4e3cde47bc49c55c3d712c6e48cfa4791bc8c11d6d8a14ca8fed0ec4e2f15ce69f759ac273e9bd1bbdebc2f2531758092182cfb139accca816de769d9da7d0b71e47878ef08166199fb602e47ee47c7495c7cf2545ed746e531f58ea4447ca15aec305c11704ac7e12549cff5aba595f26f5d84b2378b5d2a9f9ce6f299dbad0a5f6e1e21549960bb46d46e230e139e20b749ce52c7114118e5cf2fe1d51b96dff62fbd430abdca4a63b7cb0abd95ae6b32d53e5ae61c792a8f2dd8ed65b3989d1bb3c5cc32fe215db0e8b23e085e457769)))))))))))))
(br 106
(br 143
(pk 8 30 0x495b46cc87cb736e0c1fb4898a6eeab24735247fa2246be7091b9fc1b75596c9672262394833b24984bc4d766f1da3736f5e4b3dc968dd691fc76c354738f329692c44768f48ed5f6d778815918bc5c6392b6aca323fe15a4924e36e4427af20cffc69fe5e41ad1692968e0c177646930cc8cbf8dc91a0cef18a6c6bf06c83baf7156b57a228f1e46d818f92f0e24f84b946c2f696ba37017b92c3c75c8d25755757b2855fa7113a352a1f248c8b63e3fb280e140d1b984881f190b492d06c7f40c76225e2557a1b139133fca2758177d37193f6376548cb4761e5aa46bd68c4526ac50a23e56adf7e99e9339dcdb0fba6f70140cde52b4c1)
(br 171
(br 135
(pk 7 23 0x47aded2273dcda139aab7ca25db78ab47e723de39690b14616e1f152574b6c62befba58d59474ff31fa29f7d924ae491f29ad4c7369f29253147579dae368114ca322d52ecbd1b54c1774b49ddaebb5aaebd865be0d0311)
(br 145
(pk 7 23 0x3bc136a34db11bf69e0f7c86daf1af5f761b54c536bd516aee1605da4b7120e272d1c761546b4602aaf90f2b13a5a4ac9c9b89c9e2b074a6bb579ce484e64fb5e9af249e534f8b9057556289d9d1dd5936ec56fbef4696e6d95f769e92271905aa94d16b67d89f5e558caaa49eca3156b491)
(pk 9 30 0x5b84a1f8aeb3191325db78975c968d5512a3c79cab6d8e9a50fb5cdb5537b1b9abca6c7137c636a06d70f95e7dbd8ae9f14625f5d1a4dec30ba55be6d8de1f132dbe6473994d8f04f9b485d9105a50a8faaf2ad8e535a5f6b7d23bacdf242eaec79d069ccde65e8afa5163a496e5d147d67b74c28f19566d94c3e33e983057142636adbe4ab48e831db1c2e056a193d8c9b777d7a8d8ed16ca949a8d0cfde314619aa68c66288a640811fa60c3291cb68333d06adb02e94f6324d5796e481563e9252d86534ac48e29bd5eac8a30b8f832de022b2da0913a50451be574043e8188aac6f458f128064da436a991e4eee5e98d2878d187826411747d78da2746ebd09c6976db0177ca663cba530c57a8a0dc65e4a11646661b6d16ca28d144eb735cfa105db4ab61be56459296f9c894884d8fa6259208e139267a0f36cab0a385fa646834f)))
(br 101
(pk 8 32 0x2289404fa8f5d0bbece6b48bc22655e621741f8a6d0885916bdb76ba346dd3c3e93258085eb64528c8b6922b98171e7f81dc7c545e8c2fc723cc95613d28b98e389b62f135322910fade8b5a40b7b1be487d32638c8b822569a459fc327fb1055946d8377c2db131587d7ae9a48dbfb2901a0771ebd036aeb4ddff45934e2ca6f1ddec3efde3dd0c45c5378ac4a64887636bec3e9b9c56affb29bdcc2e195592a33a54f175dc54953be3c8c1d979cc955b1124c8cabf70bc158b1b9d60049fb555f0af4ff1936df2a18992c54dd693db5e55fa458ddf6ca1b5bc36efa36ab24b7cb463b6bfb89f4797abc05691723c36d7a292d3c2f478092d35329b54cab0f)
(br 169
(pk 7 27 0x3ea3d05756fb0dae5174e28ed24b6a191646d19dcde22adb5ce252d1bfec70fa062b90392267737810ca29b5ee0542d5750c4d9c8ede292c754652b49d784bc81946411f45c5b5582a9e7b63)
(br 185
(pk 9 32 0x3c41b7f7063c4f068806f16bd79495e7d2bd84a541baa3136b95f2a163c746e64d52e2eaee097f1b6ce52a81aefda51def91b4e63ce2b788fa0bc727ed207b098416ba81c53fe7d15e9eb703e478603ce63fb39820b5a456f1f713c827dad9cc9717f1593f8e8b1f52a3d697711e5b7fcce81afd76d5ad3149a3317f6389b3cec27b0d282d3e2b78ae9460ec1f860c48e3c1eaf3b87d25475fb71d9fe3bcf10365b7df9e8bfbff235f4b4d464a9b43b3ff390acf9788ad7d4adb3460b478cdfa4a918787fcfade2bdc5b933203dff3980667a28d9c3ed77ba6963898ac6741e793c67d60ec6fe116c3e11dd66740e7df6264f924aad28f417b96928c9e2e4aaac0bc8c326d27f3c1ede75819158b1e4f0b95628d258e82f734241455b2464cdf1b80f7dc5237559cc6d0b94aea7d24b6263b37a35163e97830c7867739cd6d3ca42e8dcdff628c5fd3e3b40c7d418cbc4ab03cbd254c7348d5e1f63a3416a18fe52b4af5ab458a32553d23bac2e738fa478549ec35bf04ab22a371dc191ea692f737864ab46abc6d2f09f5e3a250779e8175f2a265bc516e5e4ab3c5c4aa794d302ea339c838e377c697ab4a999f2323556453b2d2de1e57)
(br 94
(pk 9 30 0x91bba556abb298ee15f86e9d87c1692957de6f184bc9cda5d730db1603edd77059b77fc3ecaababf099ede517596e3f96d8a068dc1ceead894fabb6b96e3fc136c77179906f1ddd39e10ba3713a06831e3882b1e730f1ff6907d2a4b9e7d5a43ee8ddf28ba47f03eca9c49fa6d59dc95fd07d8868c3c94da4a8b5674afd31618595fae3fc102c0b4ab70ac3fcac789567a087f58953ec93083f28bf92b61f40ea581831674a5b7899e8adf79fa749f49d243e0f30f59072c8c310aa540cb691abe370fa6720a546e5b40ebe2374ab53a2bae92da4a3d1a818fa3697868ed22a479c4968d75a4bfe36e1143d281a4677143e85fd1a4b846fbd766dc8a5eaf7593abe613b25544c21ec730da45b46c5681abe677487c7f7a2c71f4a2eb2dc76ee5f83c5eeb40f29b691a37399494cdf0611709fe641b288bc831f30e53783e93ad2c7a1866ed04155b114fac4a51ba3d16f72987d7340d74a3)
(pk 8 31 0x23df24ec66128d04f93696d28946dc712853c26d3e87d29977160c4b693a4c6af78b5c566dd85294d697b09c95779219146ffb78826d7c8cfb8db8b836c1c8c2dd2ace42e8f0f9b6533464cb63f8cd7e94778ad25d31f50691a7827a5823ebc52569478ac519ed1507032293c8b034aa4a0e371ecc341a2a49b4bcb74f1b7173fc4d85971d35f518728d7eafa8315ad27ede3c96ce45fd1b969d19ce9aa4632ab94c951b57a837e94d1e5e6f058788b8606c7dc22096e55fe81a3737907dd242b2f0b82f4a5fcf7614b23ac325a065b36ea60cb5eb492e163a794c5fd1baec163236f7d17896c6de1e610ba28bd0dc975c369052c1ec60b49252630b9d5a58e950fa9adda79eea69182d1b9bc657d1769e51a492a8dcbcee094cc11f6291d17135bb1)))))))
(br 90
(br 117
(pk 9 30 0xce6ec9e9754b495244a4e57c6b0888af4f827bbd8bcbb015c9a73ad513caec3692bc4db4fc8b648da3251f44e82bb2fe2b96e4f46b0a4fd85fc57adb4b2e919ccf642cdcab9ec2c5b518f645aa9b93c16ff0a3e68aac21bee6ff66bef02f4e55834dcc95e1942a0653399ede2754911468b76952106defd4abdd6f80a2dda2c7d40c8b231120c05219288a7a345352d61be0d25692d4107b0a561c9257993d9b441c6e0f0e88a0a5515f2af611bd36d29192b3c2f429cd8e03c8de46853a9929c99b6919a2259876929bb01d324bd18855a54cafe93465fc6717f6392d232946eb714b0a2888fa8b5548e484e2d215a3adf57e0617f8228c5e3b6112c3c3f9c6eaf20a6fb9575788b0a09489ca66d9f2465a4de831b8b527ddd2217e4fd3b11458fa46e1ec23a80f9f0b5d9eca4e6aad18a6484e76cd03d69263730a781fee8b1ed76d19cc5c859946f048303af00b324f3dc128c9243c6e277b9bdff3d8ec9f2983d690784835228d9a225eab)
(br 113
(pk 8 27 0x1795e4b0f3fc1617abdee28cdb87d5635a9492dc4cd71502cfa77195035ad505be4ab2acf91842c8ce2fb0a8c82e286bc8dbe2c6f254fa4491a555e8a5333e0c453fbb10691dd6bd111579a1166ddb5bec919392bdbc833e9fe4efb05b3596ed236b95626a1bd124754ff3ba2bbe9fa0648cfa831129a78fbeabadf29b92c4cb70593dd36788bdc11dbc4e81a464b1b883aa5542943265debe9f32310a11e284d3c9620eaebe10b74f3aa4655c106f4b5f5ddaef91cca357bec4e2ad69832bd6941a789e5a4bfa0c3c33146b9bd56d28b2f0a3956b7c450337a0a4691d06f94919252065e8b762d3549e7f82c519cd7637c11f48279c4e650f4503cbc0e53f5c9ad1ac9657d6afaf93fc2a8a6d)
(br 125
(pk 5 16 0x12a48c8f3788978fe4a831b8ec09cd940b41b1de22a656b324ad789a491f1503)
(br 126
(pk 5 27 0x22a2898fa4df4e5a3b41afc3e2728be5dca68b638be4a06820f4792d768d579fe9f)
(br 118
(pk 8 25 0x1069e76239905a5576528b378663713309bc052ae953946e1e29b5179551bfc877df0cd79f24e82852abb968a3308eaa6f71113b348f5dbdebd047b87a789f547cc793d544eb4c2af02c3e1caf41771feaf618ca7cb6cd5faa93e371c5bc3b6128ed204f5eca28cc9f437da4765a3ec0c41a075ed19bd7ebb206a63b14cfa26c7669e894d691d968fa4e41ad2c777552ec88164f7caee4646fdc11e2c51c9)
(pk 9 34 0x107fb81e553982d1d77cde3b7353658f61bfeb54fbf4166f50dfe0eeaeb8761dd5f923e3703e09f2ab5e293e91e4e650a6723e932f6484dee9248f05d29fbbe3ebec92e68f3fd691e91c3904a303b7cb0c5fd0aaf0580f12a070abdd342a2d6b545f6552954fa05938664491cdc9f5a65c1d28c3ec9788d6f1078ab3eeae26449550788ec70bfa79c4eaefecdd701e04b4392857e6b616bbec239325c503c9f8f78a3737bdcb692525a225e0ed57cf457164ce71c392affccfdbf8954a3a3af45f6e84e22ae142955bc9528ccba72792dae4749a4da40fff93e549fe62abfe6a673593f9f14f49bcabaebe97d05a37af32d3a1477925a49024933147065a9d4238add2fb2dabc27ee7fb34d6831f6065a514f72fe26efebd3fe341fea47fad6282cb44524cba1146af378254a66f7fabd577db0e59c92a14ca7f55037b89ad22ff764924ad41ef74744eed066b613fdf6b7))))))
(br 70
(pk 0 0 0x0)
(br 66
(br 186
(pk 8 24 0x169d71e57d3fd0e950946a7d9ecfb492d5f27928fed716bdba45fc85bb759c5142792c93e87bd6f18b63716e3c677dee9944b5d27727d72cf43a52587c2b559744896cf12ebaefdc4f45789ae3c7b5d632ad0b2300a376b9bd765366c185af6c627c94fc598c7bc0423968faf1ba4a96b1890b44cfa28b5ec760931eb9ee373ef927b96aab18ed1e8dd575e09214bb55b5d72ff82d7d4567a352a75912f)
(pk 9 32 0x7eaf4cb3e0ca1a0d7abea0d47ca9d2a213da4837b20c4e7d17bc46d4914687289dcc9d42453b49ec54154f3a4ecbb4b33e358c2e630b8da2f5a5254343a50d67d4aaec76124f5a58c2e8721d2911064285c96a7541f65476125b6ad0eeb6f7b906b4810fa6f558539f668656c2e299bea93e198f1f98b9424f88d282a139cdc663457fcce4f8bfde43a7fa432173f99a177fc44de2391e043ff592a174575b1b6e419d22e0237c8312ea04b3e0c27eeb1e0d9a750fb28feaa022315d6c6ff229f45d838d234247d4b12a7829ada366750d5e0eba44e1a8b72aff9b70fb3e3f93c046faaf0827eead2af65498a37df793a3f91b429e39f0655a54967b27b19790b88c6e5d956eb1f4854f9153c9611127b8b1564a2f47aa94d851b8afbb7db9528951e7dee2bc48fbf4e5ecf3edfb92cf6eb2f53cd650808b803770619b5e4873e9b8ae7b7db478bb1be467b7a5a293ca66d187e52a7b47bedbf4defb2d39ec65a61cab5d8de24bb3d15ed55a54337943ca33c5014282ad6551dfb93736992d217843bb8d0f))
(br 58
(br 194
(pk 8 26 0x33e5506c73792e098dd173e7f94c4b8c261ef701677466f95b45167bd9a4f08161324958eb393d8d18e357344289c2a8ddfe2ea9e3803f6d7a37dd26b2d9285b4e47933ad2abd41a6e1e1f5bc3e9103eca275e9be023e54ce6fbc060c44de7db4a55251463e80befd3e10ff8768c042a9702d7a52c2f73788a3a4188f247c84c19bd851b9a79504910bc257a1e6688e273e645e86a30e3214f9276509146ba8dceb2253f6c5c3fc5506aa9e30b3d7d7b8bb1c5188a2df2273edb9898fa8ace524f67f84a0dd44299e2ef7279ecff134b027baca6f07889289bad9f3ec71a616724ad53de7f93f6f8b6de1be04b7c2f0d48895fb6eb459d81adfcc0f03e55ac754ea375592a8dcab7bb3cff27b1a3d1703)
(pk 8 33 0x3abdb34d7055d35a029bb9d1fca2f93a53ceb04766bf715af47b1f29bb8a309469235d87246851251b235a91b54162642aac873d855f78a3156de82ba8d1d849121e0c3352cf9b73899a9e7f92d1a48d2e49e90941c505694b4ea6f29c7866c15ea3736e971819a33e02877d9cc3eaa8dcf9127fa3cb4ab46b1978f735ad4563178ed72532757abe6331f4249441133f161284cfb193d1e825fccd06d7321514562ea591cf9fe5d8d3a8bf93cf6c683cf))
(pk 8 26 0x8375dc9f1de0a537b3c67847198acde91dd8f57a1c850e98f919dd0eca6f2d29a375789ecf826dd6c8b3b17a7c950696f4ca290778aa92ca57a026f33d0a41a5e1f1985ea6af3e9042f27e8cd6f16727517fb48918daa1bc525f242aa948ec4514d7ae2fe2f7b14e0c20cffba2c7d419175e8a227b27906d22f1989098894a1d545fd24932317a0d7acf3ff184c82fbd064babcff17f28f1d)))))))
(br 186
(br 156
(br 165
(pk 8 23 0x1fa9f8a63e9f7514897696c76ba7d8ce6db35dced3fbfe5ac381b2f6c97794e70f8e7125b23c5ea60a3b4248fc647c39dd74163727e1ce971f7cb1c259e7b3398f0e4ff181dba32a7c529c931aa8be5584a2912d44285f757624aa5e6f242abcd62267a17eac4a91ed4e531cf8c36d4c9f97e5096850939e070fbd217f10b5471d7110be7d1a052acfb2fa48f98fb42f8f0498a07cf2558d5f1b7ba5117c5eeede1fc216ef19b67b17cca9e638dc2150f9a924f60e2429556d93d9aed491f2378a31a15db9f23)
(br 161
(pk 6 34 0x339762ad73f39570a28e6728af994a0d0bf968d4d4ab4fa1595d24ba495576eed76d927b42f8af9e49bade0d45dbb996850d8ce564f1dc9e1204e9e3888edcf8a67e3)
(br 169
(pk 8 31 0x65cbd8ca60db2afc3e76e1ca2803c329c9eb941a773d8cf340aaf4473a28d94dff1997a48bf9ec5f76fde00afdda95157fceb7d15706ba64845ab1dfaec16b4a0dca35c5fddb26287c492f7700734c2b587fa43a0a9db7a7b17d1e03b2556c66b5100a5eff9dd7d41ae2337ef055458cabd91564916917f2f12094f02e904e780ebfe24a28f3be6bb5ae2f9edb6335f28dd8ecb377a6a521b76902eca369b96c4bfe3c857ba2fe1743b25b314516c9b794b4eb97b1e36ddc8d5ef6cf8ca5e05dd024475d28836d61797f6b8abed0052fb4bb67d57141cbcd62a3b17c5165f18db1dc783e9f01776f1ecab096347d5)
(pk 9 31 0x364b453ff9d550e2699f99ad8393ae848fcf013663b851591d50afc1b7eb9c3596f86a5091a52ee71addb23ac4c2e68dfcb7f3a54cebad06bef05e04fe0e76dbfe7bc284afcf726ff3f02811f0ad6cd21d3a3592ec463068f60ead2d34d5fc1a51a5d65b1fda3a361533dd115d2568fde017b22f5512048f3a283436de149b369122ff3521521bf5d68dca33e37fd8accd4b29cff7c9c51eca37e374b5c6d8a742b199c42ecbe4be1cd25b6b52d8dbcd1f4dfd1eca7117d8ea8530f7403bab7e89025ded18e05b49d775433143a372d23e5a735fa5d84badbdae2fe3ac56736ead58e74d392ac17183e7f26e4f8fab2cd7115721855829a31e586c7bb1e39fecba967d85fc4a1402e35a6a9258c3efdbbec07b4bc1f6328c2ee48ab11cbc7f7497774c46652c6ed7b049cc05c61f4790a0e8fefb554f5303e24853b8fe17f659e2f0b7b2041a805cd0db1dd6efafebc6f14f646baf47aa98c54c7da28d757a4902366497cea4fd0a4fc1a6ca88def607629b2cecf3b))))
(br 152
(br 161
(pk 8 29 0x4c2609b7bb425173c56f16bb2b1cee4f027b1bd9e2a31b7e19159e76011df586f26128b544b1a2c74d5fa0ebbec1df2e9a36ffb5dda4f749dc08fecaeb16eabc42bee05836e989bac9a1f1bd2bdc259ee901a5b639210a12de17dedd328ba49e8f637bb59f25d09669f21fb927ba6d62c92e74be5889d77dd2cacbc1a50d17f46f214b9ca2a22a4d5ed2e5549e2c92e3b3362a3cc41f4af798c4722819b12bdd1425d6cf331160bdc96c1d7a639203bee48ef7ed3dc7d7a05777fcb6639b0efee9b6d9ee827311c755e96c08779ec54164975d7b659af977fc0a36a6d1a26de7b8ef04db0742a768f96d365f20895a091febb01ae74a7619d4560505bad050ae90f99f1eed78a866da4826ab5d94765a779f)
(br 94
(pk 6 27 0x2a381416bd398facaeb6b94cb49f97b566f2d38b072dbf5059e7368eaf8971c8f0b7ddd7595e7617968fabd0fbb5558ef12938a99b4ea09b4a4899dcdb)
(br 165
(pk 9 32 0xe84f19a9f95e22a0aba8eda32d9c7195e5f3b5ecc73709a0b78b5ac514b0055a4d4fcb6b5359bf1bc4db3dbec5f1217c7c12a40a3c7da2c9acea9fb11071836d39b6f735bc496122f9eceb862d27c92e95c39e0e78b45faa2889a7ecbb0d1a926d92507b45ad612d1bf4b66b8b64dd346e25d3b1b67ffb59c3ffdc51db5e02b3ee8be52fb49021be4f7a2b5269acc4b6532d468984f028ab1cd6f129ae9896c778cbabfaf2582dfb165fb74f3ed4cb63bed36cbb9e27a91b7545f31b7c78a37b1dbbe0e836fd0fa7eb9468bed75795eaa6d1bea3b1da37cb3473c7bc437d0ccb8cc47f7692b46a4137b6341ae266e78ed7bfb0daaaf967955ad9a26a8e8f075a302a580a28b415f90986dcdd5823a88abab7c9ce7b6798cfc6f2c8b46dcdbda4b8de73ab262ed672eddb14d59bd146f5b0688a6d2546a6a5a04bb76fd957f6e8b49aa9125e12aa8ff8cdb67a2849ecc363096f1bd897408958cbe85)
(pk 8 27 0x19c6d39ee93cf6cf7c90ab4a3d158cc600b8f343e529e2ec0b5cda04e8fedee6d84decc6de631362339dc855a5aec65faf059ce2ca47295a4e6659b4fbf7146ce574027d36c5f3795ef645b5633182857cfed3ec85630982c3e7b50d3c0ac3091b4ad28f739d5f19a505f776dadf1ec5f511ed5f9a058da335e87d1e9ba340a0228dd45d9d5f2624d28a6eb7ed22fae8915f6f28bb4baeeffbbec75b3b4757b379312c52bcde368feef9ce138d69746f7b13f1988da428fe712da7ecf15f58f6368be27ae814519c6d28f214db3ef19bd3f0953))))
(br 176
(br 161
(pk 9 30 0x13c046d18dd76818a2d8a9d52402b4d64cab3193314a3bd6f9d5e2152acd6ee0aa3c7f748064d35b3927e7095ddfa3bc766b0a96d1e2ad0acf45f09bd8053ebb2ac5f1d9ac2a7b215c44f338be42a7d547c35ddbf45f486152d8ef6f1dce9256f08929d5866b6b811287d5fc66a193423a3717df65b2992db1ec138da3cea5b4f00a4c77bf718be153583edf7d1287cde06de2ee972e86a00aa96c3f14d61518bb889598cb44ade671d9c485870772a3bb2690a3d0e13f92141ab0a749da56db3e643056db4b9da45673c8bb4f4390a2790adba18f77d17c966c3d9b6459242930a8ee6db7a1c36dd632d4be1ecb25fc87acb0c0d80b1aeb076390a5a628e90db716bfcf79da36cf98eea4d08e5581b0a9be6d444143a376d8ecb42ac1d518cc6f028af91163115b73624020f889bc5d9f8215a147694ed264fc900bb4be456b0a9f69e7dbdb198c5f41139e2955ce6369b65d92ca77057ed8e7529ce226ed2ae39c14f058de9bbb5ec7b27eb8157b42824127b42a860276b98f6afe3350cb6f95d09015a2dc155885cff7)
(br 101
(pk 8 32 0xd63b90a7b2798d28bec6bb35aebe5dd5e7b4fc85178df1f7cc6f29e43319fc5adf3c748e3b50f6b1411ba9f27bb4da074948bda5ac78100afd726d94ec70be7fd3890b2bb445068352ef29f2dbfef946fd313cbb8cab9b8151bc043a018a34dc776ae9b397e06d436f2860332d7c0eb3889ee76d197eb6fd2ae77c73fe04cbb597eea63bb1dd94fea411b529c2a116b3dfa674f4e9f8963d1b8feb455b196dff17c566d8df1b8de5ed59ec9e42a48ee7f1da98ab0db5e9f215249e228a266ccf51b)
(br 163
(pk 8 23 0x4f1f40891c08ac7d5074fc3e0d58d2976cf19e1d4fcbfbb413f6262d13c636ccfee61aac15cddd05136f700c3ece8d944b61c9b090f9cd8d697ba29ec3ee7ba83e4242d3f292e9f73c13eea8ece2b3a8f29b6b899690a55cf829bb659d3ba2452f605e0e2df717ce9c6e2d9b2edc4771ddccb4bdf69da4c4a5a12ffad215c602c494e153d8bec1d8d1ba379edf3e9fa6c943e8d9f61d4dc4f2b9eea4db11baf7b29cea13d68faba5b05a7f5c2d4fb4e53a53779d4b62b5d8a00fba86de4f81448be1da6dc59f17f3cd1aea7c98539b73892ff78c4b0e6d)
(pk 9 32 0xd6757c9c53e2b377b5c5f78b1d74246d50d9e2f13d2490d5626ba5a96a930e4f3f7dcbec6fda43a4b2d0c7b633b956d590f1ba3dbc37da913180a67157bbf5241aa374fc15d4e44052b096b1f78cf612225593d274e76bdca75d27b4e6d3b47db557b1e2be4db3fc4d51c5fdfaf77d8147f478a3214de559d4243db094389becff618b23f9d4db5790a2fe5594fa79f09e6553b1bb9f65e8a7b8066d9b5a713c49ef3f479d313d9fa53a6ed3fad319564f4565215a369d41c1b00c25fa2b06a3ba1ddad1b19b4966e358125ec6255ade0d4131b8b7b46f3bfb93c5a6d15644763b855d2559d46d6acb43a13cdff6852eca77da6e2228d9e5daae7cc64a5b1ecf66c2f2ec94256724ddc397e6d19f561b4db2555c519ed9e4f5d9d71cbbee2ad0eba4f17c0ac76b15647e7cf86d3a71aec48ee9f74b2956d5bbe7f9b05a909f86c6b8ac549f83a260186eec9481d17f44a36a90daea6ef2ec94fe0a8903a77279104c6f36f75a4166f02479bc5f27849ecfb0beef8ce9923113fd34d5a0096bb8daed2f10edf37110fad27353))))
(br 84
(pk 0 0 0x0)
(br 180
(br 161
(pk 9 27 0x25043ba37fb7583aef87c63779b1cc489f9e11bc7f626be9cdae677b8b24fa6e8da09489dd429249e572d53e428eee90743e2bb36e63c8f097bc9f0ced1c177dd6d763494df6b36285da159b72cb45749cd2505ec37dc97d8888ecca266645336377de2fe4e6ca2136271199f724271b2d5ec6d2ea3c899c45278c0b2f9cc90d0a09dca4dd88dcf736920b02dcd1e9f6f27dda760f8919c4d350963aebffef559e81ce29f46946ec315c17891eee523e80d8aca102bf63ca291e6c8dc8dd8528c5ff8665f3fe248af167c6cfff491f94333b20debdcd72292048dced26d702b1cd74955c3bd23a86cd7db79dbff0da27372eddb8ddc5dc66f110287c2c0fbbcd816baf72f9da333b492db8dc9b7fc7c451b5ec52491bbb3e1203e9eed1b75c0a2fe2fa49aedebd0963735a31c1405c62b11bc9d747aecf78ee5fcc6bb414791b229b35f34df7466891b6430a71cd42fb6c522fa14b54d413362ff3e05a6cae090fba504b4a702b5c167717f2166e32cef24a77e9b690c761f7590ab5098a5d7187)
(br 155
(pk 8 28 0x5a229b2f4b4da925ce474dad0fa7a348ade215ca3169795eedc3008597aee524291b94897db3c76968b4a373a6c24a485112f9dace214fe278da520b17c7f46c3ecf13c4c1176cb29a3ca4e683404a2d7315ca7e6893da8dcb5368f209fd51c16052994899dc8517f0fcf8b425bc19eb9fad3f7de48417f593ef43691090ca6704b46d65dda28d257bf63aed276fd3351bb799c46d690aa63ba0bf4457236cde3)
(br 163
(pk 9 27 0xf717c4d6aba5acf13c4829ed143b58bf4144473ad16fedccb7a5138e30167c2ee2f6ae9ec5f2784b340a45634dc3f5e39c73f6ad0a323bb58ce75dbed96f41503ab5bc0f899f1767c2594507b509039e1602b3c271402e66d8be7b3dbb0c7d3b58dbc240537adce4c6ba122b814f6eb17c269ec339d3ebd2b2e80a3fe38733915a86157e88ba6b5290e9bd9e3ed3c0bdc257414c6e70df8c1d3daee6975dc4f1f4fa298e1c12519466c6df696b353c5f378a31f4e652ba4284a28a6ce31a1857ee7696a8a7c9fcf3b45f09295d9b31c384c24db1fd3f1b88db3a1d8ef45ec535d3c267f214569b0903a311a729956af731bba2fd9f99dab43bfda99da8347c15671695c8b3e7b83362f746936f29dd9e121591cd722cf9aeb4248dc667af9ee31677fca44f7a4a11fc5f0cc4a47020abdd153f0f8be125084d89ed3e565785473ad4faecd91ac70e6d)
(pk 9 31 0xeede055ce0742bbdfb4638dc99b7768d289b6f7179db54d753a33b6bc31c6f5594b4ef51c3bd5d9c7b42852ed7b1f2e954bc3f1e247aa7647e793767222e9bb5a3074ee8f2cb7a1c04ed8a459f1239cfeeba525080be4493c2f0b24c448f1117bf549c4b5baf7214bb9e1ce9e04c67f0ed9cba074a37b8ec856f0efc7a7c8e2d21449da3e315d07b71e221546e7bcb53548755ee63bdd4e01712f82467c70e214245b0f3e0a14607b7d348396d6477565341b0941a1d4fcefcdc5a031b80e8afb8ed153f8eea4ab0e3a6eece2916bbaa9ed3e12de633b0a3148dddca4f6124f01439111a6a94267389bdf652c2a7c8aa22b3db3c247cbb438a367bdc252380a7c3e0b24f1089256bf5953737bfe5f315ba0a8f8bbbb5465bbbfe8f7c92e2dd3a796a24367b757e51cd3beed7b089ed1e1f3db1ec775aa72341b63a7ecf78814db47b4e5f2e8902a4d1af90917c05baed25f18de7b73af155c9fbba3d245f27be58d48e71763e28be5a76d7836ff848109a7c3fe06cf9bce2af55d549f8fba55c63da9c04ec18f4e55c49da98736cd9142c6645bd))))
(pk 9 29 0x12e9ad7692396974dcefd16ebe874fbbfee7bcfc1b0fa3c7f456799f8ca62b08ff93ba1dae5fe15ce31fdedb8be4287c6797db63b5b6aaf72d9239d051e1f214f6494f531790e2f45788bf9b642abd9e2fa7cffd51231c120892d493ef1f00df8e7415314e1dee7f1d314edfd42c2c75d0f7c9754768d06ae4f9df982b0554768c971658b06e4e99e8353a2aa1b6ee428bd047f5314fdc6d9f987ffe075367e31a15753eed1460d89b5c319317efdda87258bfa7daefb7e9787d245f59a5589b566db5c1b2f21505e7a2fabd25ec533f9f7a1d3e26673da428ffee249dd3feebab4c62fe5479f4121575cd12d68d244b3dbe6c2f106adbe70aa3f345fc5f2d22f13fb16e28ae23c149e8a1f6166c769f13ced7ba48349d14dc5f37a839da768f24f7c06d28ab41cfd312d3c79b4a498df78f2a5963a23e2997f17d3e276412c5fc045f770976ad438ee1f77ce73a2330a84a79c4f737c947817db6de85451bc367bf4de22b6304f1c5647c54390a6f3fe3e7fdeeb433d057b9ce8a6d8be7b17f21e4b18905f1273a2ba3360913dda27379f2306de6cdb0ea487cb4a60b5a47b5a7dcb62f6c91))))))
(br 194
(br 160
(br 165
(pk 9 33 0x8d85ce77e87f0182e55f1b791b7505c891b43a507954de3e6693a2842fd8c5bc7e94d55d6793d5a9290a7e8a94e36e97fcb62df7d239f794176adfa22f7389489ae9561789679ec51b2a4777cae0a879d24e7e86a8a1758eaf68c1a874ce71c60a99d8e2ba6e712ac4f6e85c464927e4f97fc4302f8d29b6652f31ba925f27f2368524892d629df6f87950cee9c63f5480a85678a30ea4708cc6e72ec90f92629de8650ca1e50e7fb14e1eb531ddc3e1cff612ba9f8bbf4c6fd7fd34c3751dc1efb6cd21499562cb102f54eeed39c05c6b54953112d89cab153ced3b83c5ecf459f0adff2bc2f942a228702635d48628ca70fa296bda468f49707a7f29b61d14b17e91746ff8eece712d84618a93f82b9e3b811971a997449ec8775319dd3c85830ae5201a4345b1d5182b257f4e703d174a1502e3d66fc91b5b14351ce201bb9e8d5f189c25774add05e4710f2bd212a925bb403b505ff33e748bd34738bdd2ea3b8ed52c50e63d5ba53ede1f1fae72ae2e3f8be5b2687c1f272eb7e792ae92daacabb35ff0694d4b6744a64a1f428955551c9ad587dd22f3a34ea2b2d8069faead4db2ad3c530bad4b63fba59e4d0276c58f)
(br 167
(pk 9 30 0x2542ae541d2694e86c6ba28dd63fa3c950ae05a7d9a8b72ed092424d748a8054f8983a538beed0bba4e73bad2560595ce66f1fe3c8f28c0feb4a2d97994c6b936dff0787dd23bc242339c55d65b3391a9d47f5edc18c6954a46ef5d605fb4ff146559d4a79f22c912891fd1e2f0ff064e9dab6ed8c7f68f45768beeb0a3830995cfd0f3b649d4956fbe82f84c1934de263f96d2c9e7fc9d1461f453ab28ef1fc49af1463287a781716544f49eb1143ceb923f8a35ded13fe4455bf1156cf11258a3074ed8a4ac92f12b1b2b12aedb8851b654c5b65e947833f585ad51a2fb7fd3f653d93f928d9d4db0293c7f23c7d51c45d2495314c48a65f2d2b60fe650b066fb32a3ca8df5a8bd3e6d9d477917583d14e897bfa4b29c93f263d59d664772f924fe7ea991b2b31874851d3bd1fd3e73ad40d22f1e2df4839f192ae3fa5b7891e566d9d11fc5f0e6c76b240b428e6eab4c180b38ad4e70bba60e94cfd5bc642a3d56252d8987)
(br 169
(pk 7 25 0x1455956d1b39dab0761c526f97686cf096c81d8a3bc51e315d669f0110f8d159e13ff31f49da7d1dce9150f9bcea2f59ca9258d75fa81dff6531c6c93d2bd39c155b298c79a125e654aa36ff9b67b17da33a816ce0c3e8eeb612d90295617634f)
(br 173
(pk 9 30 0x236151fc96552b36d3f876693ac1ba7c42813a31ef731cbc24f702e66053c4f632afdee72d5b27bb9ecc65c724c62371e4f59a482bda1265ba43bbdeaf26ef3785e42b1a1c2524ee73670568de34393e2b2f234998bd2f76fc8ed86a3f81a42e0afe96c563b664aaf7954be7daac6c573b5e204bb3e291999c851fd961c3317da63c24f604c5e3d74278c25b2b54f11e1d6f18f2855ee6f39c94a7e80be496516ac2fd9eb1d3673b5bbc7f48e6f3ba7c6f854429dc3ad5ace5419a565378ac04a227d99dbd6279fd3fd20e29eb5aa55020bf6a7c27c6d518fec7199c6d227ca855e22acbcf14a97c008ba7875d62ababd80557f4aa648f27857191ede46e1c4b121e3b9bc1ed9192ad1b4f80849553c853e9d68f12fb4172f65091bee97e8f88f389b692327b399ef094a3d978353a85c3eb34f8d1e37728c0f0f96b8c3feca49690ae5125fb8c4b2fa356a13743347fc6d95987cdb15828bf1e43aecf8c6121507ba5b273bb43e0a92644f5a4a30a303abd4969c97469c58e0d45759bed864b4fdd2f1563ccebad5ba4e727b2a14aab37b83)
(br 143
(pk 8 27 0x1562897d8e33377ca9cc4d019263663b5255292aee1392b39e47789dd1b6acdb39b353f00c6456739d163c791e1275377c5125bd7274517a56c0ec1be41e16e541e8f74a29d694e73b9fc129262835a49a4295fd63276c5274778f8bace8a5efc8fe74413ee4e92ffc044977c34e336dd31fc854508637c5e6f9515df22afdc045647f489effc1eeb418528abb2a1d274e7ca4b)
(br 176
(pk 9 25 0x6f158fef7fb1de0f32c787d8bf4b68d82e328bbbfe1f4783c7bfde3bf48515c54ed7b2ea7c487f28c058790a7b7eae8ef47ba52492b714c68a630f3b91b8f146fd05ccfe462299f638ac3e730798c1ff23bfb8a28502cbe7695cab0fe51995ed4e01f8f2a791e1fd897867fde5279ed74fb922f96e0cbd46c2aff8c61f430b87f32a0d7fc641d02e338a497b6a9442a0c1e563bc8daf5064af715a497aab41a3bd6c5b03e86ce236ca943edf543fd88de3fd5eb0b652ce5a6f4578f3a2f7154bf6a26892f1464f3d8247672f0b7ea3775f2278e8eacf6ba91d0a5e9584fbd1fc5e62a8e7b138a478860e84f56f287f0591b478f816678a47c8e48e77923a9cbd5e48ba319c7b70622a89580b679a90794279fd6c288171e8a8db3da80eb390a12ca8320d3ca715828786156d14bca73dbec4d757af9086ca0ec900b52120f0f90ab657bdb7d98a18faebac637a0568cde18bd8c9d572265117c24aaab0f214b67d)
(pk 7 24 0x11e03a1fd8b3b29d139dd631734932af2120f74873876362f59fbe94c37e6258d201dfb4a4fffd247f7587c0391c8da4848363bc576acea49eb748a800ea8effbd72ac9292c9351c3e4d77d3e8dba56d9c83cab5e9798bfe4b074655efb3d8f69d6574ae8df496c90a13662d8105f3dfdecf0a80bed863990bd67d)))))))
(br 156
(br 172
(pk 8 31 0x3be326d1bcf0be4f67cfcfb63b730df0f88c9b67810bedb27e4d874449e0b1227a1c3c1432a23bc521eb1b1dda4b4fcbc9b17cfabc28cd655428165e8721fb42fd999e0442892aa799ef62167ca67f024fbc64a76b39d1e274dd5efb0a83df6de29b3bbe51b36e7dbaf182945da39e7c854519e1d2fec974eec6b4ab23bcd147638a3196794b2a1cee9b8ad8c14dbb4e4b29cb7fb5d332e53555f47961ad22b3deed25978d63b9f0bcdb0171364e71397c738ee3f365bf3f024ac76ed450549c779b04c380b8c6d94bb53f69cf6c65392cbced22992939cf87476ecb28bc64ef1dd362f6383f0e9f299fc02e18551405d90f864be9f178ef4fd8c9)
(br 176
(pk 8 22 0x3a33c9479767ee95a59e0b214233e19c9e05cf8cf2454b96b3ed4e6ef271db261c15759780bb53596d944492a70f946cc2f196d20a337593c3c23a792755538b3cf632ff8bc9e42a3c9232c4dde6b112d87d66a46717a989b17ce6133f36cf6ed75ad2b34f80552641e138f8a42c2792533f83e6345398bc9d3e76cd94e52236ee9267a12330facea989ac1dfb4266e1cf93eeea985eea3ba788d97ba45f2ef4dbada729d3e1e6d)
(pk 9 40 0x24d7cb63b139579bbc7f1b49fb3949d3d308e1c5307cc96c23155a2510548f03a2a71468a327a289c85635d9ec5f05648c6ca6d0a89d37388bd148503b25ff5d8714b2ba82ab627b9c2f8fcfca6118483a9095d9fbec9fd0c232149eb44a2ce3fcd89b0ae550c271f17ccff793fba6dabc6551c5192dff2d9ec3e1336ed08cce713aad24f27f15a31d90a7de7f1ce9ffe8a71e0baa0d595eeebb0acfc9e428354dc96b9cafd9b377ba168c164fdce7127e0dad28a2f92cd614ceb442361b107f17ae9eca64e468991b56884667288ed16cc66651da0d0f05f279ec9c65dae98272f8707846b44a4a2151df585b9f99c9f97629d93f87198ce1e735a5d64fc66755a41e5e123facc16044f5a41e33f69ce3b0a75f2f90a2727f3e4dc505807ac27fbc4294d3e0f09624ff1ec82a3293f73d7c249f8a9bbc9d68944230795f671fcc4a4664d9de780ad7dfa745d66ef1f5249ccf3fb0a4fcac9d042a2b4636a499679dd756ce9cea0e4b76939d8348a7d307b649fd0d54fd0262fbc235a251bd364ac8df17df389caf53f8506c889d2db280bac660d953be9ce9b138db5e4cebf9e146d1e57b6bb1474f87aeb0862300c1b6b)))
(br 172
(br 159
(pk 8 26 0x5e1f47829f3deee77686b4a1557cbbc3eb346cdb554f31f5a1c62246b11c14ffaf24dbde548f02b8f2f214642c4dff2acb37b028493c6bcf633ad1e940f82cd9fc48fda150371ee9b6495db2a8e8be731659a9f35a6e5ded3b564af58771e76e79780fc7fd9ef667376aa817f6c5bff3b29e6c9ff2f4ddf6cc327fd99654e67b767a3c3e7b62ae27b9e3cf6d94acd81d78c382f61c782d366c8caa95853bec9ca9cc5f4284f90c3e24f9c238a7ff8f6c56953eeaeaf24790dda877582ce6d9c62e2141f27bbe39e3c2c7695b51d65e4a8ffee9b1ecbe12cf47b191e76fd6f)
(br 176
(pk 7 29 0x3b8ec1aa6e6b771584ba6221317c6ff9b691d439b7cbb595143e272a34f3993677139cd943ea1a7e7f6782793111d9c583757835557c8fe6dad2eecf50d143eda6ca7359c7876b7be42182ba305e3d8c1aa1cab9fd15439b3b49c4524bc3f9de0b)
(br 165
(pk 9 32 0x13dd0150a6304a52eec4238dff55dab0917045ddce0b8f84b77ba5787c9c2b3fa79ec12b1ffcee2f5464554e8fe39d86d63b6f3edabf1095cf0e2adb6214be9f015aad58b8b26db390131138df5d0747f6343f6a2b460fb3c2faa55ebd863b14c08ac61fd8b2c75787f34678ff8862941535bb8a7afb3d5708ed5e30afcf2f2948efb6779f07fef35dc7615c6c314cee1f90da338b1d6af119319b3f626c77894ad73c62ab17c53022b99b3e06925aa0a7f8e707fed5e679785fabda2a95f3b8087c5e0f4df08ff617f88b855f9c5c64ff3108ed59355f29c69f89eab4fd4736c7713abe7453ecf3fc90fe73f84d5e4af91fd6a573d739c465db0e55c55d8a5178042af9c17afa7e4d1dbb98fb4af25438bdff546d5bb6470761d7fdd01b4b94d3f2ad8cdb4f9791905eaa6a5211d74ff5aa14331417dce1b3a531fddd576ef28d17a2c3578ae9f679b6afe557450edf1e3125ca6123f8ee3eed0af1a2c9)
(pk 8 30 0xbdd60d43e6da36b54385f9eaa37c9d1ded1956bbda77214de214255e403da6dc5f275f6c1a8555eb7ca5665eba3bce739c789cf68a1227c76d5b2a070aaaf6899ec9d06a52e98887cee6f13c90938656ed4f0c456da652e9bf4766f75888e71528a4aaa57ff18c68f2b0693a228deeb445a31e9eeb369810154b112e5f00894513e491b6f3348824ae5a58cde764b7de6d99a641ecfec8c62327556b33ddad594b19ac045e4f3f847))))
(br 176
(br 159
(br 207
(pk 7 24 0x21589ac2ab30fabcb312090b8da090ee7c7f8a31733590a3a31f9eab130545ce68ad19550afb198eb03928eb432f5881b6ef3587f1f4760a055663e6d114afa60fe532b79796a1ff3cea9e279bc8547b2f483eb387195bdd2fb43a479b)
(pk 9 29 0x8f2d40eed4bcd5c8f1e47a575b38db02fb91eb56f1ac66e64ff49ab4393c1b5523c141591e6cc605a3c7cfe7b9bdf29b5131ad5d6512cfb554661fcae980b1f5665e55bb4ded1ba58e4fe78acb37b1bdf77d33f181625174f12c395ef13995657bd9bd354f90a37d5f71be6caf32c79942ce6288f8de17f713d8c144b36098bdcdf33ed1eed59b0a2f83e6fbeb199e85057a4172f2bedde7dcd99f3e873db329ee7f0aa6d23a6ab574fca9c47896d43ec64f6775ba653b3d371437e5389cc2ed1c1727a9c6f5175994df66121edc54da7cda1fe0aa896cf6a18fd9aecabaf2158c9e1575fab40e288d3399db147f9be17c7fd55df422ac0dc8a17d7bb4ff6d967d31dabbafcf0fe17c562338ece68a154ecbdf6857896c1a93d8cab0763c7c991de515ea2128a2f814ab638713ccac487b902c545b51454a67a29b63e8ac6d2880dc5ed33c4aab2a1cab9f1abaf5be484e691c948f1f656fbd))
(br 165
(br 143
(pk 7 18 0x1947f25c95746d1be035357dad437e3cb54fd1eaa5f11b074571d8bbc4db7c95e5f428dbbb2e955bce2fd48ebb2ad51a6a223f978ca4c77c7a9aaec8ab21125d8eb533a90a4ceef3f26b2182e524d11377aec963c0eaae7525fd1f290ddaee2973b1e3bfed78779f8ee4d573f87f76aaee2655d2fc63b48a6efd4790a3fae94f140287a6d1497c52b54deaa2aeb189)
(pk 9 28 0x3789e2a788be4b94be4922e3149547128ba78efe390dddff1dd6cc67ea7938eeff93d9ef936da302dd9da0aa7b9d91c520a949918bd98ee8be0d4322e37d0a7687d3d94b797924857fc6fb3e7ce9eac40f8c5e37e5318abfeab8356ac9e279b88957749ab4fc55ceb193c153ec3a4d113e45f5d9f9b6ee4fcae14fdb78be3c171dc32c7951e5cb38859f6f23c538c24561d32a79953e44428bfa60777b795c850aa3f56d67d93e857b8a3279ec938dfa222f27eca2f4323c1193db14928a126f13a86e759e6d898225e921291c9e118a525741a499f977b4459f17d78d597a2cdd8cda657691b171fce2485fa03aca0aa573bda2f35bba7eff8538493dae431bd218483a71c665d391b36d0a1787ff93593f4f2d6e8a742c78fb7747b290affc8e1ae36af9211fdff57f7e94cc5abe98ee3699ca63f92b29ac4d0eba6d3ae523bfe1a994c6de128f220572889d890d0a2fa18237cc7f8a630cad58c6d039bc7d2536cce7e9fca63bc9fab6ee4fc4706dd30da9a22ff8d60e88bf756237fa6d99d3f1b6ed86a136d6861af56ca4d7e9fe8f513290ae983550c0dbbbff238ed4d5))
(pk 8 31 0x7dcf0aba69fb188527b3c163ea514e1f6ae48166d27076ce22176b09f3343759fc9f5102242938470ab58fe5ef70429f4225ef71fcab146125129c5f0bad27b05b5b1b785f662f7dc5e91c564f272144f8a8dbac2a8d122a36beeac274848a3ed1d9c36fe8a73f91b28d951e17a89bbc1f6f1f5d24ab605e7d47912da91bc1dd465f544289ad4ce9f4fd760b5a554ab7683ac72915bdd245e22ba3dd158e36aa90a8f1dd99bdfa2b296563255b0974dd2518724aeb1)))
(br 157
(pk 4 9 0x4e3b214c53f3d9ff672add64f)
(br 180
(br 165
(br 151
(pk 8 23 0x50cc6e77d8be279fa5eaf76fd89e6d17974ae9f13b9c3bbd0a2b1d8a8739ddec4278af4caf7e949cea7c8e0bc5d23d50c82367829f993d2ec8e6ca14db5517e7e2142f8a813f4461c3235dd4f80bef5ca349fed8a5d65dcea7ec1b90aaf7d94b0d55dac69a6cba691c278a7f0c45eff834b9d8dbc1721c53e5ce26bc68d36c647f6198d8aed3e0bb1f697662f9c37d3d39dd3ba4d3462f93d9f863749afd117ce9fa1c9a574053e9fe69b66d2ec5f2682b8c7f43becac334da8d5dbece20bfc8ae2a9f9bc447f31a936c06a398cc5f60be19b6bb1fc9a9fbb53c5d4dc573290c9736e9f36c0693d1a4f4a72eddbed5436f6c577)
(pk 8 27 0x1da005c7d3155523a2bed5472927fff3b409fffd359ed3d3e18b653cedf7013664318bb93f0e9fffd1dd48554f4b67387a9f4fc218be2a7e651ca2e3a73f8340ae490a128a27633dbfe9e874fa6815e9bb4b9caab94273b6520eaac62b66874554df45372d84bf6c6de7aef84b12897239d14eec4a141a9070544fde79ea87fa178b717470ee5626a7ad6269722a04173187135da1ea90a4bd8c157edd6c80a2ffcda0a852eeab96c04f789ee944db27a74ca6e40aed6cbf7463b86d8a3bb2b671b461782a1c0ea69127e4fcb96321921290176bfe7f1db8cca3be6873dc99c73fde512f1debd9e0f439fff9c24abb2e8e7de39c3acf491d8489cee8728c8e6d116f))
(br 143
(pk 6 27 0x63171b499cefb193e62aee3cc7a34f9e2160b97cf17700a0bc6bdb4a6e1595dd3229ce7768d03ba62fad2445e95ba59a71618aeafba15b6ce89bc5e12f74927)
(br 167
(pk 8 23 0x23c9a10b1ecf45490976de8579448e3b7d9de3c3d8f58d3e0f6d165d24bcc5179ca27e3ca7634f4ffa3fb4e98fa51856f9c4d970864f5247d76a7e6c5e5cf68a32efeed4936db23e9b28b1f465267cc65f0936982c3ca18ac7d57fa40523fb53774219ac83d26eee447e354d2f49fba10b8ce73bbb49f118a0595c369d93e8a663cf9dff4f23cedff9349e93ebc5185678b363f28bef78a87d93dc63db15d5e538ee3cf6e7df8877ff1f41e1b66d8b2f9a6df43dc5229d8f7dd22a470bcf91aafaaf26a2d2451f5876c8d6688dbce46a6d28436aed4e4d37cd9465479b7ef14602645bbcbdcdaff8a3e69c4d9926717c7fb93fe8f6f23c368afd84f2e0a8573691f974f436a4b0d8d3417618fe39e8e68a6d0949199f6b)
(pk 8 22 0x1fa6d45d90afbe114f55578a35d3ac2b16fb48e672ae3055bc656f636219f9aaa4404642e014fec8fe01a1becc4ce03f199cc6e71b5431fcb62b379dd7451a99e3df056478f23c9fff054de5e52399dff32a980857b2761575fc83a8d935760f62abc51aebed59550db16e99489e986446d338221b7642eebcd159f7937db2e4f55e67c62f8ff1e19f1f8ca647ecb791ec4ebffb5815134f768153e3b7d99c7f013137bfe7d))))
(pk 6 18 0x7d6af56c6ff82cee739cdbca20a9ce92d5e57484e8f9f1de5522652b0ac086d359daf415eb)))))))
(br 66
(pk 0 0 0x0)
(br 190
(br 114
(br 156
(br 171
(pk 8 29 0x7d7a4b8bfb394d554246406b1d660eaee0e8bfb5d1bc90b469fe1e87fdeafaababd1a1edd2eb2a58baee6d145ce0fa3708e76c1f771761dd23e8ae968db79750f36190990c25d3612369ce19ca3b829bc5fe49fe4b59b1d6e1d3758ff24de3bdeda7196908dd56b346dd301bda448caa3ba5218de96c76d8498ddd3770aca9c9d55d8efb4d496f99232ce4321769655d1b536f6103b7a41ed3b20740476d936c3ec78f1dca3)
(pk 8 32 0x7f29c1d67b5cb61fe375eb4636814a43f666b1f6a2dee910ae61596dff650758885ba0fe1ffb7723ca30df098721d1b9ad66123680d9206f8dfecc8378c5b3786fb1748face4eaf91b4ce3fec877d6153bad4d60b6501a8d9ff691dd6c7d578ec3bba25b9966f61d8f5d27dc7975bcaf20dfb1d8c892ee32cd0a3b91b4938ba6cf0924755e892d28547b09fec6ab2d28d96e2ec912e915826d4af428dfd609214ec12db16992c38e1c77d90c885b3cf270febd1b4331eafb1c24e72dbfe02ecbac12de55acc3fc3b3cce042372977321f5a477c67b75b1d663b092d251d512daeca048c9fdac5fda31381412096f87237738243e7fb29cec7191533f64879243810a61ea8a3042fd8f8cbb80a8749ba438ba64ff7736843bfc5fc2abe9d4ce39b))
(br 160
(pk 8 26 0x47b286daa952a8ad06cd89c1523dccec0abba3ce64ada504850592c4e571dc6d410da0b3ea6c09a736e4f4b71947a502e94671fc4b1e0ba7b0ed598e36744d5a364f46681c778ff54a112b9c7751128f8ee6d6c91e043fa57288d87bd0ac77956c90a4a7d254bd759738a6a920273aa172acf942aaecf2af8da32d2eee913b64ecdf0b4b646d0b9becf495d3b32a15e2fb7b89c241687749eecca717b0e2f52ad2508fe8d8a9047cf9d91de5106636a98ef5b77c3f94c6d9b32ad2733b05e6d1d90a298ee3c7d410592f560a954778c538741058ef1f5fe4d8858f11c2f71c38da4e6b8961d54b49db295c9b199423bc7611c08d92d2771e0b65b3ac81f3b1b575d2ef8fe273982c576314e94acc12880a55947deb)
(br 153
(pk 5 16 0x12a92d0587ce72a058a817597de55baca62d272590ad9)
(br 172
(pk 7 19 0x4878dbe5504e72166dd3652dab2024b0f9545be3156164b5a569365a4e378b719487c25ad250fd79c2a7b81d91bcec4ada56a6f298c9ede21228c7617d567ae90a53660de5f692cd68b6ee3fee8d7364d95ce629599ac0503a75662fe713a21578b7f08e2b05b1e79665af79365db3428539b0f96f2a14ed6146b49c0304d3aa3d58f)
(pk 9 31 0x14ce998864c436eef9d0e29f484229b3d0df0d443c7e398e53572a8671b59d394775a31c865a5637899b0de5f6616d98f9d22f3b85e875c8bbece6ca74d689c3e6d05936320b169b4e2b30fb3e083305d20d8ef5cbc47f5be670a32f0c8bd4cd61d93b3ef4fb1dd6a1d437de62aa6c9bd8e1f4d7fe5ecf469b67b090f42a0285eebdc170f43e73bb91e47c38c87c5fc2a7bcdb7b8ae7b5b955c4172b3ec0fc782a35355d3785c5738a14770e78762d637bdca136d1a8f1467b3dc496a0ab4aa2dd6b67461eeeeba50ad389bfa41d72a8db22b94c91dcc62ec76c9c43e7bd5e4bad57d3a774d65a328d47814db36cd98cd95b6933d69bd1f65a873a27b652729554a8586d17a1719c63fc3aa315cde438590e8538b64db3d91b5a236bd5bee1f0d39b6ebe4a6d94d89678a30fe36b193c14a4b)))))
(br 98
(br 210
(br 160
(pk 8 28 0x850e6761f3bd506d5bb3419564b64d7eb0eca32cf3c0fd98465b270da63aa9447e37e92b0616f395321455d7b5e1caa672ab2b853c6c463baf91fcdb3aaa3749fed71b4ee28c85678af043bd5679f42b7fd545e9506d5e94e71384ea6cd2dbf46d3fc7677ddc36e3e32560d25161b7dc5187c1de3554282a82f7146428bcae7cb6d9f3659be463753c07ad9ce4ea81ca6920da2c9e2ded236757a23f3936e28c0ddfaaf6b8db8c5e3ea0d67f60da29bb8ee7690c17743bcf6387c9a4a66f586d0f65477833ae3477679e43c9316483875a45196e759f2f4bd4da51fc762be1e54ff4915c28ea9b64d9b4d913cf98d3c27b30ac769b0587c51bf5b24f831226c51b35a3c6eb12b9c93d66af779c7d598cdaa762d8ed2a5926d669ed717)
(br 155
(pk 6 21 0x335fb8cd6c5242a2fe7713c5e6c176382af9bc4a6d1dbac2857ad66fe369d706af939567f8c67d665781)
(br 156
(pk 7 22 0x12139786e54ca86aaee13a856926cfe4ae7bf4bb19eb19eaf41b296f14a3fe700395627388f379ce279bff89b8763a54de74c4df4274f11ad7c6fb323d1b1f1dd1efd0a93c561f7d8126ca3)
(pk 9 33 0x1d82737a7ca4abba63cf9635d871485c6bc64f46c484c91b0dbbca8b5479ae55f6bb2553cff287bf360b12b9b348f2789c272b5a4e642b9c3b247bd50c56ab16478859b1f16a528d8063bba26b2866c233139c3593c5a6873b18dfab2872ae946c3b74bef08ca139e1cc48f1f9b5a7fe32266b13a2e6ce7749dce6d7388a6e82d6917f490b9563bbfe8d45e377c2b92a99ff13854a655a698ca61d7a9f2f12a536b7fd4339df78553e736687c2736d55fad74a94ce74a3b3e93e5308ee90f89dab3fc03378ac76b618d8a541f8f1b45e9f139ddd3364da684ea63b45af6be1fcabeb1d3438da9f479ceaf9ff36737e93a535e87c4ecd75813bfe95875d80dcc4154f21459dcfc608526f77e87cac51bac462b8b3a2795fc7f663874acd88703727b99b6439648f15816267c2561c7bae313ea518a7d6c31fb2943a3df7af5721f1394dd6cd2df48e894d9e01bbe623e9fe088f4114bb85c9efb13cd5c7b69a359aff8ed3eaa8543cd9cc16739bdd30faf5d65b022142e5bb3))))
(br 234
(br 156
(pk 9 29 0x6f28fa439daaa8413e5b32932e1035f9cca3e0f997083506c27870ce37295999f1f2a075859e87254dae884e5e46fb246c7d6c8ac0d9dad59a9f0961574122b0fb0b1bf7c1f07f0e8da3e9ae558e7942b7cd0848fa2f632751b09d9e8fe4f41a0b2ba4f0e0d5f7bed543eb350cc6f4498dd2ab3678768de3d0e2f022e897de1e9db7ce35b121eccb4dd8cb5c6d09ca51f9e7706c5ede679bebe1bc7f1f4564ee711ef9179b65bb3d2a7f9919c99522fefb1f794de2f13b3d2ac7c6199f1464b076a585d3016ca54486f123e24bba54ac122b4f1bc92ab0aeeb1c6f3646e5a44aedf23f9db7ceafa36e9a6eca8f0eaee648f5a44e2fe925ee568e6da6e1f0863f9bd54bc8de5412f91f5942c8f73974de73a3df62ff361917b9d3a9b77d9b68d0fa4849b4ba8d9b673a6c6d4b0dbb49bf6436c039b69335252a1f46c256e9b7d9dcbd09af2d27f4f2e8b4c94f179bc925ff5c17da5552416076e975dcce63d2b0e04a79461fd251b1464f23c5f763b33d1943bd303557ef4558923ee8eede1d9b71ad)
(br 160
(pk 8 23 0x630c72aef55047d5306dee1f095521734e64a859551b65638a6ee9eb48c6ee50b3d1b8f17a2b74a554d36fb36c25042b1f3394f77f4a0a33b87d692ac54cb37162563c9e5584a49cc16b4af408ab27b1ec98d2abd0598e3c3e3fb656967a495612e92aa52f1362b2f578fe736f3a3c95b2b48c85cab9f5997a023994bc574db429564f43eb4a4804a335c6d4ad52efb85d9e1255319b4bc36b1ec9951e95146b53ab3db2325585d696f3cf9d8c6e953650768fba6d4a82cc7f6b3178a62393c9c29de97a73b2949feb346d2a1f8f178085cf51eca1d87)
(br 157
(pk 4 13 0x9f2b696c8cbc59e428da871697ba5168f)
(br 90
(pk 6 18 0xa72af647d1de5416cf5d8bcab1e824d76734937bdd5e28cee2f6789e852597f438ec951fe9b9c524eb36cf358fabb7da1db2cd3265cda8b)
(br 172
(pk 8 20 0x2d4f0fe8539a1d6905ae885aa14cde307dbc1fc3d772d5aa075d6787d696cc7823b280bdcef8562d7e75f1fc5a050e7448f537bcd89b11938a68d87d9e737ba4ad21263e98c76412a5bf874871bfbf8c1557f4f623bf436fe0fc0efd23d4d742411ba231ca3f91e4eaa94236565b3623d4e5b8cda6de27eb842b58214f184ae50575435a59e33950465aba6f1993a37b17f82a953b)
(pk 9 32 0x9c63158f0f415bebbf9f633d9b1e717babc3ed917ad22a922fe32ba67874519c5eeba642a5043f362fe4dda8bd6939a487be6c5d898cf79ac57bd02ff68d63a1391ebd6b2c8cd3593827c692b97eb294d3d4331bb11f9a636b13c5fc28e0b10b88d4f17f4f75c5e999f0e79b3e51f061c329b6cabe8b49090bbe76b9d82a9b416f3ef159bcb2d526c18cda789e2667bb226e3c76bb5ecd5b4c66a7977cdf18ae5797f26e491f54732c8c71f6903a16b528664de4797a1c9bf74f859124785ee96a3e0fc15a07a5ddd414f2dc42fdab2522d2feb578a48a30b4b2245e9f19553e98c3794d506aef89c2198c65add2f74fa1c5fcc62413242c8b87f554f23f3c8eade6c3e0da7dbd09e2efc6cf13ae5542524870d4159bcd8dbf60b9bc7d19bdc9eb447a6e8650c7ce2f726fe48eadc322e4a27149983e4b9f0463e3551b4c70ebb287ee012fe7bc926c5c9b74854a53c4f12bd0f98d297446e6d3c257ab4661d1052da654ab))))))
(br 218
(pk 9 35 0x4780f75d3e6c9ea533c9e7f26e1dab05e39dd3255a1a9b24f193aa3497ae5fcd893d20c9e7f1563ed2a7cd873dffe536495f39bfaa865260d5f8dc494a46eb47c0763a3d1fd0eaa268d7ce8dc4e94658e92e0c9e9d4db834cb76795626a7672218646b4393f5c53c6eaaaf9640e9069253eb811acb49b73821af808fe7d35c4e4f6792bfe2d7381ad5035af8098f596f91baedac9ea6883d701679561276318ae73ec8b93605fd3e6cf9dd61aa9c461ce322587d7188842a118943501827f8128d46b56424d94ab5542a2d4b5be3fa861f57d06f49b41bad51af5544b556b36556f743825f6527720e3743aabdc51c904978250a5a51f9e2ad7d3282c6a7fb6cba02ca87678bc8547bac2e20d6bfe121f016cabee94f6b934c41085cdfcfcc9abf9836bd0fa9cff41b304f4f52847758ed7a83165fcc957b843188d9569c416523b63513a1e3d7a6b2fb1a6da53a9b73186d9ebb7b895d31217d9825df13a35343e13922fa4c25ee715caf43e9b9dca5d0a3a6b5d9d4c8962c657426ddd64f09638427c187dee8741292cd36fb55c2967f8b5064a49c68767d64da6575b3c766b17f1fd5f2acb51b85c6494b79f)
(br 152
(pk 5 17 0xda66cad77de0d409c7049e199f5d6270dad635b7a7c0d6cc4edeabe3b)
(br 226
(pk 8 27 0x1ac4f0856b2d4dcef2b364b00ec8e9ca81ac1a2d4e8ac8dffe9075ce310ff3a54b96b08cdee900d03c787dbd2ec3fcd978b4caa3ecc018dc235eba47f0355b0459cad7c8f23c629d469febb7bcda08e7aac83563559ba45e3e9776fa6bac5fcd4f08119af5d3c53e341098dc8ddf98565b9cafe635e3735884530d47dff39ad85178471e23dad3429b5be73f9b2de27bfc0375af55f5dad833537596d666d0a67f614033fcd0b6473d2daf46d08d5f26a0a7a57c6201811b67f35e55d66bb7803d337b3d0b4b6c4a910f2a4ab5b35d61a95f46ef40ac977425251ab49b4f368f927ad6791b83557c48dabdb317d0d46d0747f2f5bc3e7038df6a8dccf35ca87ff915abe4e75a570c18ea830db9a8dcff9f)
(pk 8 24 0x20df3a1d555f8dd662f748fe074ec32ff188b836118b69aeb27a13b3696bc18990774a6f73584dfe62118c88f830103ada65bc97b94d3c108b91b9fc0e93d315aa511bb14d0fad1f6870aa5035ffbad7f3269ff04833e80d63706c037493d251f6542aa9b108dff1d80614dff0ba0df34f45b7f896544f4e8fa27c1e11f78db2154f5656af718736e8ca50120e78a4ae29875518f0b65d6af87c2106aee192f00555e2cfba2f06afbdd6d92d093e9b324f76367849480a1cecd604add98765ac613066d))))))
(br 90
(br 210
(pk 9 28 0x6aad1b7d9fe369edf7b3c5706bb085d58df5720ddce71bc7e6c9b7da790ffa4dc51be3c43a7c5fc9e6f498357d17acb61b52a8f2782c4acd9ced6bd4a2863ecfc13e70fe92b49ad5655ff5e92a3e7b17a089e96a9bf9cd674529ce1ff368f53099053d24cf446419066c230589aa94cf6de509067d2d8a9048a76bd299bca108dd65b20cfa045a53e94bd00dac0764870db3e29aa4f813d9b4d4dfa554f74dd604642998f5f36c96cd69a2545e6f1b41d7ba47748add68d9ec51bf5144c9ca63b26d9966559510b0e7a2242aefa7c1d65555567393dd650c19065b27baca64ace6f48a925b21505d6127d7d9d64f7f8ff8d27cdb844da0a78bd5f1907b2a77308589e8510b1e1e4bf92a4f47abe5b11cbe69e896d24d068839269fd733c8559a34eeafb0898a3455d84a4b5c2f7b8b)
(br 226
(pk 9 28 0xd59dd049099e8f61aa2ca97624564f46cd84613e6e49ce2ac5d995a4df1e6b093b651614033d9ff9ab34783a37e54cf51b5a96c23014139d9ad93394b255bd685b1e4b610b27cea4ab7ffc953be029f2858f6f93ca2cd1cf5a3b65724bbd30f58a637cda0931cc96a4aa84673bfe5b758546d158e7a7d13c92f627814a99ede8f16ade9546d0a5213cf8651e9257a559cfcbf5563b9b4cf3d90a4b4793d1aaa3fcd936b33580896b4565b2ac4b274dc4bbd1be0702cb4b794a6c85bb1b449d695c30606f8f5e935273a30384f5a562f74767b0615291308d047b46e4f1ad484ebd5b75bfe826fe11e725e9f4a6538da16c83cdfde3789ebd33d146b4334eb3cb37b06ae9635169f5042b06b36f7758dea60763720d6c958afbc92231b6be4aa3c96eb3db0aec6d6724f4d1bd1e9b8b)
(pk 8 31 0xea7b27011f40b5a9b320d120d4eaf93d147de647b53a51ec98834294e4fb30da9a2582258b0ce1064da5b8d41698de0e4929344b851e493ba1c5e8a3b3688fc2644b04cc3d90aeb3337f2dca7418da4f7f89467b077a2d264331ba4a28ed9a824fcf0cc4826d694b3567241f834f8d3ac137a36cf90641891de6d1e8b12e26e84db9fe3e9b413b2b512c14f8cdd89e2d02d0a1219a787f9b490fc18462d27a94b332a3d156a0de8b7bb1438d4133e4d2fe7ce05abc16adca6373fae5d66c93a6e284171e9f8323d3d0ac066c037601bd20c7c49178b6f51ed1dd23f898b765360d5ee1f4fa8728a273967f3ad91b96d7b5f26c46249487e0d7aaa8f6354fb34234d9d89ea68209cdfc24d9690a2766a7d04a67d26a2d564127898bf9568dd1f2a6f)))
(br 218
(br 160
(pk 7 27 0xbd0b95849df67084ed92caa67750df3b993d9b56a379ef49a0d9456b590db8c32c6674fbfc3bedf29c4b3ac19dbecaa2b5ea539c758731c11bce957ae90bb11ff1599c2462957d414789c573686d0211ca7194db8d064b3dbed0e8d2ae6c2b25310b)
(br 172
(pk 7 29 0x29d69198f833d84ae93c0b524b02f3d5ef741137642315736e9a7c539377f0f84dfe19e593f9bf956b70bf89956ce63a2dff87f4a6c9ad8906764106f88c215383ed63fa1d3e0849cd7b3259bf8471deaa3b17)
(br 157
(pk 6 28 0x1685bed95d33aabc5a7f6394e8d4f84eab2595ee2aa3b2927b3c243e02afbddb2261741)
(pk 9 40 0xb473c8e289be75b5817f38350860d9d1830abec761199d83706ca774a1dff4692ce210ddf339cf06e9bacb73db1af56a0b3ac765e4f67b65eebb3684f5a123b06cfe3ac76bd833e89875b3d1fc6d5a1febd2d3236c3adf0ae969b22e79348347b3db27382c5487e989bec9c144ee4f5b0648fd63e835339c5ee27540dab4bd9ddfa28c04856c93c9706522d01358be3cfbcf1fc733b8bd547f3e91e1b0b4fe762ac19d4973626f7ca1f136873b759b2b42313afa7c4f18e3c6bcf9ed1a0bfbb776b49cbd0ffdeaf86cad273da9c32c4bda18d936f7f27c4e2cd7871686d637d11e4e3f988ae7b50d0f9405ad3e89e11bbaaf2e97bdea327fa6134f0f949c4a71fd76cf14bda1c5a1fcd6c6b1ef1c68d0936806d51bbf8cf65ddd0f9b55935e7f79c53fdcd85ebac68a197731a9da3a432149e8f2daa0caecdbc4e68b1f45bb237cd63b5a4179ca51ac108fa11ad1708edf4cece4c6a317df7d8703fb145279ec9745ba13a24d36eb97defe43b651a7444ea1b284d3dd6570da11ad06a3137c36de811bb7765d85a649736bbf8b4bf85fef5a3673590da174577f1387c64a79f4a6fe5125adf0a80c1))))
(br 54
(pk 0 0 0x0)
(br 210
(br 160
(pk 8 26 0xb84c43d9a22eb3251f57a2c87d0b951d58ea382eb705d562ae3da33467367949d4247d15d667b3463ed526d563a704b65df745bf76f4170bce47ce6636f3774a62f058ef1fd8e544e1f7593e944fdd633b2e8571a827ec2716e2bbe0b6c8ff662d8a78d8d403be876e646d6fa546f92ac41239bba6d4313beacc5cf66d07b736a567d7a753d8b78cc653aaeb7f974db8da2f1fc2476dd4f6bec19bcf1a5505811bb91e2b3129846f96ad2aaf7b916a8982c547bb32e9a73ad5637d978c55939abc7d637da5c2f455ab4eaa135557ad7bfa54eaac8a3cf9b40ba587d7)
(br 155
(pk 5 13 0x1b5285c17c6252712a7bac7647846d58475e8063b6b02d3e9a41b79fe02b3)
(br 156
(pk 6 20 0x42d64b71dca9371e46fad6aaf9ce9b82c2dc9cbc4a86c8dc0ef9dbc43dbea1a91ac5fca4df9e0ae558873c7a355f37d992a37f6f1f229bcedfd6f8ac1bbd01)
(pk 9 32 0x4587b21dd6fdc663124fdd86d4f0ac2c8791c13cfc58246eecefc7934236d377f0923e54e7167424ed899b49d7d0b9891e3e877e8a9df09dced1ce8afa874a989fc6236bfe0d9ce8750d6cbb1b52a764a84e2dacbb21c9cd66228deea646c824e876f4a2f13c4e4f89c7f2936bef0a8bd165b0658a7d3476eb3fd9a533e8080442d0c36d793ede4d29aed8d41c77a3c2a871fdee2fb7d548f031de72ee3d0e7f5b8c64f5f75c5615137aa907167456e9a7870a7ef1aeea364c7cc8a249736994c691b35aab4e6426ab068b7411ac7d218b81198dd134dda387c2f3e6d2bd3e6b0db1e6ba957c37fe77da1c52ffb69aef190e6bbed471766d06d54ba569074686d9f379f3c5fc8509188b90f047dd1a5137478ee6bc7a923c7d2b780756317f8a4473aadf0da6f1d3779f319570e1d1017748f5437ca44724331cdd0f7d0542b876fe43aa8a5bc0577068ab7629fe0bba69e27df7d35f31be176793cc5219bc04fe3ee1d6e55358549e2991c04b713bec91e1c74eea09fe024f8b20e37b1b3c4f4a0d63e566c172dadf41b3))))
(pk 9 29 0xdf049568232260dbacfe6ba557c156164f4173b2ec95f12fce1a9ae23169f4095d2ac3fa7c6e9b94a0d237af87dd683662374106baeaacab32756f820e7f8ef4d2373b237530ff1618b392dd9e3bc968d08e833fe109ec71b8942382277fe6d32993ae91fc37c96087d0e3efcec23b75aa8ef1701080a884c19893dd6f9c233fc64a68b4165130bba98c772a3ecf9ab742e7b6c8482528ad97ec4a5706c9a7e601adf18ad84704d7af98373f315c5646e08be5477bac1395551de9a55f0b806b7c23289356954a25a6f907ef0ac47a9ada54778bcb4082bc632cb0e2da5808c0a87742e7b096cb1ba45e011098d529a39fcd73b9d4a72909ac96a1cec26d6184c9d4d6d9439d9ed0424b6cc5a3b4393db3061e8a789ad0f80948eca637cd6119456f8ae4b3fc7d59936345d456333166d)))))))
(br 202
(br 172
(br 161
(pk 8 24 0x3d8a3b06a65da2f8ef3f5d61e559daf67bbb832047724322f8ef74c1e77deed47743a28ec857b71acb4e7238ed7b3f9350f5aa4b35372594bfee691c1b55c3fa142a8f3ba2a78050e243bc563b1ce7f599216ac168a821501cf02ecf450f5d3b90f1fe274df78cef8bca88ef07ad6aa768780853933dfd8145f0903d0a01ea75e4c456125bee7698b88d62b028be12f16d8ed8a42b19c59a128dbf47f828f05c258d1e05870d78c621efd1de3f8ed073cb44da6e9bef5c834406efb339fb6cb00c783d0d45f7683ddf623135bb600f68efc291456b4c843f7d8b290ffa511fd1f238c7e74a1cf9e8a8783)
(br 189
(pk 7 20 0x1ed691ed6f75c8f7553bad45d71585ddf05ffe5e28d1fda17c8e1dab72f029142c24ff6afc4a465553c42c854509b35b2cc566d2b53cf743baca4f75192289d8cbf3a514f8cf73dfb608fb8f41cf0db145565e0d9a17db1ded7298bee98160cb7d06157065e5af774d723b299281)
(br 112
(pk 8 23 0xaf9da6d35a5a655f66efcab9255ac238b6beeb77fdc4dcbd54c87b19d6ed4a256257f06e29d0ec6c1b989692c5e31ed5b31a08ee3c250f3bfee57d4d9a07e53dffeeb12829888629c886ef8f7686f88c23a54082f2d68f3894c3dfa17ffcc445d65b73a48136b7398e0e78ce4a75b636ac5eeb044629e3d5a5ee1231cb5a7b97c7badfb3340a03d6ba5cd16fedb105193d2bed69195a16cd6a72d2f8f267e5c2f3353c85cb188ca95ac217fd5f615f3841c6b1788e3cfb63ef1928ad759790849d7bc321a2158b4bd4e2385196992f77ebac9e7d8167f685bae2539a6e9ef12b8d6c296dfaef9bbc2323c09d84a27ad17a9ddafb0fd9)
(br 176
(pk 4 11 0x20d03da4652394c1ab18ae496941f71de8f)
(br 105
(pk 9 37 0x8b448ef3d92e2f8ec1a896c41d5be6b389b765b345fca4044c0211b35e8aac12765e65dd0bca33d92f662db50bc3657d3457c04572883626cd5d02da4f64bf5804c85a5fee05a440abf694f16dcc20e28366b17c0a26b519b366bec9f9e532502c2dda5d65383a022d2232b04bae0ced0da369e088ae9e8da98ab7697805139635d51898ae8d836d5b2e122fecd41a79acabb53b71c27adbbe5b94c9a4dee447dc0556abd3d20e035f2da622278589fee6b17a50bcec5a519062b8edd62ff9e0a7b492c9739bac2bcdcb636c4691c1bed3589b1d9b14ed32258887792ad41b36e0ef6b3c13065f7dec85a5238a3117dbdc3ae9ae8beb53dad679156c762fca016c8362dc725197d9ec9eee190be5f54015a8aaa32f72511873ad06e9a363bc5e2f83e6b369288a38b2fdb8432ac23d957bec0a1536e2fecb8f9b353514e16775d1312daa6ee98cad5543e3)
(pk 9 32 0x1563e7c6820f26bf4a69fb22f9dc6574259e0ad6abeffbf427a3612cf4ab925ba655aebfe2f8cbf4eed6252d82c47ce949a2a317f91eda6e99359afd29bdc47095056bb4ee450eaa3b568b6d6ccd902f11fbf39d86d9681367a70606de7956b490b1ed59ddd64f43aaa07253a2f75b399749ef75a2d8a126b83a5b65214ab097eb648f6b26e9e7f879b247834a473a27fb56cd095a4f626ba4f5a1567a1f196f84aa9ec5f76b29dd0e8f35bdd9e0d20daea47452d9133c59e397848b65f7e81af59c41ecd1df06638376d350ddf26abef9398aed77e94c5b0f6502eccee875520c640bacc6760941ad1061a9b755ae80c75daf642acb8c5fc05f6cdb5995636c4b1ce29e2d3b2559f6cc98cab2d879b6ba3b266b8cae8be5b842223b5a89f57dc04fce836d99e65758c025f7f8d9de77bb3fb4140f0595f017fc0aefad82e7))))))
(br 176
(br 161
(br 145
(pk 6 17 0x2b39993a45c6d2adda82b643956b428ad771de4885b512fc9745aeef63bf8b3c732d9f6874dd6615358bfdd120135cf691cb6f11f1ae3ed63ddebe4fbcf2d50c2a12870f)
(br 125
(pk 7 29 0x2f5fa956cceeb0745b023bcd690d03c79d242da854b33b61b242d58b63e214acfbbaf94909418fa3b15c47b1a79c424f6f17c879f20f0fb983d5d39b182d24241f1441d98ec941fda59c1)
(br 160
(pk 8 28 0x2b81fed7ae9ad46dc5d0af163389345b6706ab33da4bf491e1c9e5559bc5249e871f13d2cef98df16c7dfac706fbe5da649e9204ed5a3f65a30f143b49ac96687450b83afd1be24c4aeef3b4662a3600b98ba565b8a8701649322e8e6710a7621514ce2ba1955ec0512c67df7c873880fea50323d011b75ddad58544aee5393cdb3d8050a121717cef1dc63389b6948dc5870df4f17c871bf6a25ca27bd8629e7b1f229909112685477d22788b97da3b7c83aba0fbb8558c245f214a710ae2052dcdb7ec1915d2caf1029b671293eced2b776ac428f9f65f22d4619ac8043e517eb294bc50691cce3bc76aa571f656d1dd2671d8ef5ec6c8a8d94b2d0c2e0fc9286069f69e19557b236772799d063bddf2143f372e8910ab67d)
(pk 9 27 0x137133a75fdad254376bbebd7e95d04edc65b1a3ed5d7e9accefb607eb85cf6bdfb1deaa3c26415b56521aeaf444a473172dc2a2efd85ddd1e048fb31d78d14bb243e5ded558735d1ebaaa49877104f1e8cec64f5c80ddf6949ab2d72fe55d0e2c896aacd0a495581ee30b2853382c3ec738b2dae559ccee8f5a829da1deee5f3a49a12933a43d669ecb358d63ebedec37e1c4a8517d1e55b6cb51e73a9acaa2dfedf2484767eb88ff1cea9772d6af3d2dc7f95d1e552d9dd6a76329dfc9543e1e04650f07cafa6850db592ead0aee99d61efb1acf9be40f2e7a6da3c0b4287633f682ceaca2b35d550a3e8258f288f5975cda26bba60eb1c3eac8783d6b2ead2e56c05a158eed0dff11fcc9acb3fdb67693110207a6d3a91e164dcb225ed12ad85b4afb5109878263d3fdf2856314775d2dc91aced3d8945f2365a261ef6dd22a7a71296b85d27edf2458f1d83fa4554a74fd90a2ba08963c773e8ec5a1e9267ab8ed7e9ad7ab93894fda3d54ab6b9550a25053ecbe253b07e31681e85150ff478ad04ea1f7c9b716ccc91439ae994541be49ff6216cc2a0358d519f35405870789))))
(br 126
(br 159
(pk 7 23 0x7315e04b5abda453dd985ecec7024a5b2d39ba5f63dd50b05fdbeefb67529c7b2afb8b8570be787b07628caa394c265ecb57a1d8d4b3adb2a828b3aa5f16e32bd8cea24fb5504d965b8868d96d89b6455a0086c2e2a0bb0858145a15c63de79ee24edb34f05faf55191de8d9294eb93dbb4e0536d14cbedbd)
(br 160
(pk 8 29 0x2eb2d9e4f6babce6a0ea1968c5093ec0c1b57299e9d148e566e5df3e71f32f0a507557700dea5086ff8eeaa7d0559cbd7c86a1dc09de553b9be0a912bc5f2af693d9e7b6311098312a98b6768f9d8baed8a453b093995c253894c16b55e87cb457cc0ab683aa223e978ee2d856015b7768ff6010e8889eab43091454ccae937cc6762b9247c8ae6056a97d4603f1b016cf09fb027d130bc14570faa691d7a15631dce9c557996349790758ddf5e8152b1002944a377812b228a848c636bd0add412e927adfd99e08cb8aba450f85eb6c717d24ac5b323bc1ed64a4a0fee19ca53074c4f64f09b3)
(pk 8 34 0xbc8e9769dd6a5b2dc4c8af646d3c04ed864df5ac64f4ce711dabe95eee94ea3e9da1eb14ad3b2ea8e4d2985dd23e8c93055db02d681732f627b8b5c236648d572d768c32970cbe72c27974a193e8df0cad642d384c5fb149faaf938732119439ddb70524778eca2118317dd720c5101bdd673dabd3396e713a94b1a1c5f0b89928c9781d41abc2a5b17c9e124a87636b2488d5098b6e92eb578a0c40eb4adf2eb7fd0e2f85ffa0d96c2f53339484b29ec9e83662796bfe150943bf4775e99c25fec4dae63725d6ef29ad8df7cbc55477a4944d63b17568ef55cdb5cbf5da5e23ee15cedb3cf)))
(br 217
(pk 9 28 0x104f6baffc5278490a7722c7b698ad9e52c26b57c9aeb74aab1a1cf72899c562fb1a36143c65397f33b47672942f808ef76e78b7a42d33961db37d9632db29a1d540b07e13099d9ef743aa93d75daff347225d636155679d8ca1eab32daef4626b2d3e9057a3b2a8131f49dc7d13d68891b1215e7a1c4f0df42d99accf2145fc4f67abf1b2c2ffae47ad347f732aac2ad0a0b2f972250e1e1f507f41413c243f084d6bdc5641c6f10f75b5e2b136378bf4eec22d15055fab451e0d45685105280bf58ae81e27ed0e013b21c2488b445745190a71613e85af628c252190ad7478ecc8fb05811f73c0aaf4643c852d3b99f1e53438a36b23c76eb29a475a4e26b43969ddef545c026b878eca6eb2d118310eaf99cd6ef88bad1bb30116c1ba44b8d9e093ec9)
(br 196
(pk 9 33 0x47acc04bcbf5ff2aadb2a472a959dd2423806e94e4f2e42df6d3bb4aa67172ccef74817fb6ed084a73fe1f08886fad1148537cce7d2b2320c81fb0acdde8dabe76d6b1a1d860882b588b476f76347ba11dde6774b58648f33cbe5ac8e65993d8493c42958a31402e9d19be7b721f1b4e65ba8656cf710a214cf54423baca62172c51f702c48a3d2558a39e0eff74f020fe8e193db3deeaf347da3ada5a7b32e5213471b114be1c75658bfef38ed7423bbdbceefe28f722c8f27b0b9d5f6c03968a8d42f7fd6637ddb671d4ce5532b9456b0f05fd69b63a8be4f36c3c0a2b3de08b648621f9e3bc447d69c75c246a6b1390d4123c1084bfc393c65daa8c10d53d85f7733953955b60df87c2cb309390139af625f36c674e4116b08591ada25ab09f4af197b716e7bb09968f87175abac5a3d2867d035620ac5cc43d2bb4eb46b213909ca9da715f0457f38b917c246a0be582ea2313e9b60bfa8ad18da3f643c932c5b0f36c6fa0968b3944b4086569478ef38b3d2585e217bde1dd6026d9135a5)
(br 105
(pk 6 23 0xf8b6135a1687b5ef96056327aa9975929ad90fd23bcbe7060a9db385fca1da29dd94779be3e895880e100912d)
(br 156
(pk 5 14 0xf63e452b07e363bdd2af9ace9eb0ad56d1808ec2f5317f)
(br 210
(pk 9 24 0x5abb3ad778b1aabbe2e7a5357d1e2f07c17eeaa8f46c1a42e6b2a4141fbe646cacc78a23ecd3c0b7500abe70ea1b3d0ac17f715c2744042bc0892428db3c852cd3d1e5984c5638228d6cb30b9de02e59c7d5c27b67a470b3c20a85438a3749dca28a76209ddff01a9b9edab27bad5e2bb3c8517859f4d67680f814f13c90ba46b1f73610aad247e7aae822eb31ae73170173cbe6b8553c4d845eab8c8dbb089d5173fc2bb6c5fd6917d668502e26c2b4a78c986a8a21e9fe2b215665f7510aaaed09a7a0ba5562bea893ed5776bd96acf74e323602cb2aeb9871c3a29d16d32ef40e152d811ed807ed23b567d84c1617b9213b60063caf430bc40e157cc54102615217fcb91276c2f2b6389bdc9e7bb311e05ac5101e92099e91f5747167161c5a5e25e76cf612ab0b0f)
(pk 8 24 0xaa127b250f0b0bfe22b7d9d9dd72d8fafd005d9d412d87f68b4a35d3b83e95d0a2d2d855dbd20978c3b1802b496e732f192d90a487e2c77e94bbe28d96775d74bee3cf71f4884a0fd7093a894bec65e42f294df236e27674ac10d0fd21beb445677c3c350c6a8090a7d11a4b69e8df234b897948e7765ba4ec0f179dc450eff96c9e929df84aa221c4c6ae1398fa5acb2a96859323c04027dcf))))))))
(br 156
(pk 8 30 0x10a3d9b2ab1b4bd758cb4a4b18fe9e28dab0bc6b0235c7913656d0eaf35c0a28c5ea3698a53630f82c511eb4d3438a33e451b1cbfb4512fe495a4481ce3cdf05b2d5e0f0fb4d335848a34f6d98d8eee169d90fa88ae87632f8eb517b0bc51f90f9ec51bd398a2935e2dc1556036c7946fabd2f0f6e8a2508fe753bae8da28556d39b613a389ec6131b5a0f8f6b45b758d724f457eabd1e2d0f0b4bfac44ab17c3daa22ba60212050494c3e8a457a36facbc1e3f99d0eaf1464f0f4853d8bf66013656baceeba67079ec8557aaaccecb309158ef1de7d7df7b3523)
(br 160
(br 163
(pk 8 40 0x731f20a532ef1e5975a276ca14683517f183c16c2842c7a290e4d69146048717c34402aa301a90c972687da75ab1d5e428facb7bb129146b49ec1ecd45d711e2b8717c51b35eecb36c2fda98ddd9e7b1f54e078a877635dcd368a71b79a9e24717b487674a39a2be75e9b61276d8d6dff1940e89aeba476c9b424baf6e1b4a717cf63e6fd09015ac8ff7921cf394d1a408da8d23fa476546cdb0294e2fbdca55e28cd77b21425695a83c2b8f02e1c8fd935d4d7781fc1523ba55eba0d58917b516c281aa85fb8c3a41a647fde5ce1231f2b0783de935dce7e68b6cbf4a66dcdc5ab1fef29e29e34173bbb48509748fe4f56c052e408570e4f2f291ccdb536dda8dbd33a5006294df27b763848158c233383d1aef9ce28d691f523157ffec5ec6c6d0aadf74b56ff848fa44ea51)
(br 191
(pk 4 9 0x73b28acda5b275233e844261c05dae9)
(br 177
(pk 8 27 0x18c646d1de1f0a959d39175dee7731da4970dabc90a4e93d04f4da3bdf6cff5a6e84a581e958c9365d1a13d32db2f46d0fb65ee28ca45e08d0acf0daf6b497aa248c4e4253848147f29bdde2d1ad25e6f58cf63fcdbd3a492cce26cbb2d7f36b854a72466db445e812a80bbe5676d693be0db14093d68e77f281b5087fb4949547f30a2a2fb2142c7a52f51e6f91e17d8a94be65ef7aaef944b6c6b3ed)
(pk 9 38 0x3a653dea64d7db06a4b3aadf28853093693d46d1a242d98a3ab48e2d99686d5a3cac50d6df7b38df23c6d2b9590ad4ff5b27e8898ca2fd2163ca100ce885bbd91c382b27a5146bd3db3d03ad2d90917944a68f1f2a8fbd0e946d1be745b21fbd6ac2359a74cbdf02fb35b1befbdf7d217b19d29e77146638f07457159d10983a7392e9a2f28faac43e78f09f1a442b1b663dd2c5b4dee63fd4a2c9952e31a1a1dab08ca27f07ce939c7f338ca6d771465b496cad24287c254d0e9191e236ad665177c5487214fccce06ea85c4d6948e5b3a2fd0a8782dde93d7363bb44c2a52b4b5cc4e710a7f74b644f0f78a48491e51a982c17962f109535e8aea8bcfeae4dde8728514875777c8d29af94eab7ca204657739ca23fb3c1612e92796c955ed948c1e42bbefd013e8ee738ae7f93d23a075a5a3b6423ba566ef8fa118064f5ab178961cef))))
(br 180
(br 163
(br 143
(pk 6 26 0x5f57817f264e26557ebc1e97cb5a31fc5690cf448da9770786d4b87fb485c5797f1c6374269e89e9e7195f9615890be3ce36fb86419c62fa91308b8bded42f4cb984a1412db)
(br 210
(pk 7 23 0x2f991e3f9b57a4793db44175123c5767f69775c518102735725ea46a266ba25339d23a363f8fa9e30a511be6847e77210c1b242dde53a1915db57c23c1f8b8514642a690229eb851d7c9e9db2b1757a26173693d1be7b2838562abe5212d948c518375fcbd53335d15a24851b39da16b91e5676fef68e47a2fce2f4afd647e3)
(br 171
(pk 7 23 0x7776cddf6f991b34b713f462896c2ce987f475a41ee32280ba6b4a4763874037bd05c9e51851b1b9c0f5749b473da34da3b4da0210dd314601515e86d5baf0a31ddecbe2782914fb7b1465ed78dadb18ebd142fe9e45369b624771de465d4f35ca30db5e1b56a0f7cde8b625691ae9e0a5d0b8be7b0b00958561fd1fdc57ca21d1b5d317cdde7382c56638a538f)
(br 181
(pk 2 1 0x1796ef2b)
(pk 9 35 0x6b8da171f51a29137c86d4f188b8a38f2cba340ac09cf1e0a51cd05c0d1742ec7e7007342c15c79e723d688c8c41b60dcda6cfce8b28ad9141ee6a9cd71f7470145647f4e316c730910b148b1e51625e64601735b6042aeef1dde272fbc6fb6736f4cb13c153d0ac24be46903dd1ed328a75f0c64d726d5787c1e8ac7a5e51a729ce0f6bea8e5101bb47aec846f82ced0f8fa8a2b5d0925ed463215175cf612bace4e2c84b71cdaec66d06b2317f03d6b83d7259d63501b9b41a2647b70db7d672d38bfb35a32dcdb92e03728e4dc6f87ca45185ca7078497dbfb93f2c659b7edb101aadc6f8a3bedbef48d3d0bfbedde8672e3c89ef76b8c9c5fa1228c6242d7828fdc65f09b235e8faed1f307abe1518b29fdd267ae98a37e944510aba62fa07af5b0e7469234be5d39183a6e7a7f1df2c9717d8bdc2b533e6f43faf6bcca5b7bbf43e863f5953c175117f014c82e5f05ae8a35a4d78b1e47b6c2938abf1b2abf8998fb4ee7c9b416735a43e5b17a36bb58a9a865e897e8faf7147b2279ae6badf6be40a0b1dd1574ba64ba2e2dfe9b45d5bbd3b43cc78f1dc7d525db48be02a14518ba8a2fee99b64293d146b4ad93c4914f38a569d93b51457d3d6ebc3f31716fb4a15abdb81fb)))))
(br 169
(pk 9 25 0x2898ca30a31529bf5742dd97be509fb212bb243e04d69b628198a6d15ae93d29a37d616859f446ca229cc79a2b9467b7b89edd5a3e87d06d6a91e287dce631916baf643ef71f6f45a4f0a85ca77b9ce36d5c68a6ef39c1b77d740a3698e36638d255150fa471e73183517d6936e2c4f55b578f682d0c9b6e8b44c5994add21506dd6f76793ca6175b2a832c98b0e9245d6b349ed92f5ce36bb8b60e85de2d71b42a0405926d2bd4dc5b9a71249b5e25a4ae52fd6797a2453809c62ec9785a074dde5fb21797f36cb4990afda359b4ee8a6ca28105c54d94f008a32793d17dda6b632dba45aa0dc7a1c5b1e9f29e83b1433541643de94e2fe5213771dc5c7bd20e4f19c66696b0e0a35dddc492db0a30e63325f09b1bd8db12059dfdc2d2652453287248b8f61622dd5b092783dc609aa3bfbcdc546024da35777b470f949b6f16382cee7b77c645b5916ea9c5ee05ed117373cbaefb28ad43749accf5215bb94e6dbb49f1f23)
(pk 9 27 0x247be58246d1deb77a1e70bc9268b7d6652b05fd3e28cb5c5f0b681db4d1b4f228abe56a3e8577a28c0a1b74f1f5d62efb058c8bfda31ed2ca0ac541a32368f3ad4d6da6125e39c4d0751b35dea4a692f4a6b4a29779ac0a9bb37acedb52f74e5a4befbc654639c5b546bd28cc7b4e336d9a36863029b5f6c2cdeaf9a695a45fc7ef351f5c7af936d3c66a7b9969fb0bf8da570bf8daed8a45158f00bac16b48b7cd15dee4c27fe995978f788bed710ac72f405ccbcdb3d87f263ed3cda5e892beefad21eddf3683ab48145fc5f0a874511755dce9cd6968c7d058bfda57c5f8fd77c88f176b3dc5ee723c17b4990bef4eb13c650d8cf65a4bf29e89e8bbf8c3e3ec52f44ad16814248b1ec6cf3650af13399464fe0f93389d8786d16f5ba4e21de30abf61d8c9eb5e2023b5df5cb66b68eb93b62bed8eda38ef5a05996517c7c27f21706c1e712903b32eec70e43c782dc6b92947b4e9a2b8ee05f7a36cd38a1cb774245113d26851449ecaba0ff702f0ec6124f2ef68b47a650b2d9ee1e66c529389b61f478f78145f17f428b58c3b7a0a61c1f8cefc547f5b3dfb23)))
(pk 7 21 0x2d912481afb99c9941a7fb21246b623ee9b45a81ed0c9deb4b7c0bdc7d76995fccd67129d2497592cd88b48f1382a674f88d6d3e306b368ef323fe284979d374a46f11f4fe16edf7698a884f3c2f67))))))
(br 114
(br 152
(pk 6 23 0x74c2ef49d25fa1f112efd9b6d729ca412f749aa551dc0e109d2309d7aeff383c0b5e87a6b25ed205b14a42acc9611cab)
(br 160
(pk 7 23 0xf13bbe2b9724a97a6fc3a0d086538f794e231b5da19e546fd50a7872213a85285e8a9be7f037e54e2835ee5e1f093b2548da3cae7610b1e1e511b5da8739db21f08cdf284448f1bf592ac8f11c0f6f0217a3d073d76f2148ef14a5584308fd65644abbe4f5da73e421f876144463ca8100c76e92ac23ad9fa2e5cedeeffde0eeae712ad695d2da47b3)
(br 172
(pk 8 21 0x7b8c4ca55ad0a5587885ff81fd67d978e6ff03fb475a461eb4a54a51e28ea92a248f57e30ae177b9d865556c77927d93924dfb21d913b5a36b9edf21747969a0dc3cd7aa7b7092f2db1aea48f45f25ed19cdd314613b209492addae9b1c8c48cdb2cb64635110d75fe03d8993645e446f955a2df15fde36dac2b3f9edc5abaafebbc4790fbcbd690ba367841b5ffbcff5b052dec4c8db10ced1794e2e0cb2f48e5b358437cee84ab36c657451ad09fbe4865da834ed23b3)
(pk 9 24 0x2cd26e85e059ee9313990f23632f572ee388fbd32cc76718f36c3b438db5b59a144296d1e7757a48572f2478e5a68752179680f69661b07f8f0113da4378e71ecaeb6421bf72e99adf6bd02db6c72f092cd1e59f69b659b7d7a1c2b7b631f6e68506f978fe08ed6020bdc91f94c84f6a21bc06fafb624283a615da873dabef58c26d202c8537c7990f065b21b61cdf1eed7de3e988addc5e2bb1cf612fbda349378fa18e3ca28dae9ec575ef5f6bdd21ba61f16d8c8ad0881553b435ca968df1e1f42c1d2f4dfeec72ae8c6d17d36bd978f64e5a44bc4af5b23f3d8c05cab1a14f702ed30e1e5d1dfc4b65db536e2fe954694e0f636b877d735ee9ed7b247db07fbe50ef25f6e27d8ec0f2ba1465fe890b5dd57b442b1e7873870ca963553b9c5aeed8f10a217e59e9212cb6dc8d29721bc3d7af9c1b1e59ca2ab))))
(br 106
(br 176
(br 234
(pk 8 25 0x17ab914633874e9478a9df6248ea9840a51dcad1b2f5fa03951b9233faccaf8fecf01b49ef0e13accbc8f1b4453ee90b96723653b966b4c22d4acf17bdc9c2f872ee33b09ccf59503a466f1beecb5256929d6a27210d5f338450e2f479681830540a69074ed83506c9629667f39a3c2515633b2f56ba40a8174abfae06e361da896795df056465ea36029a9cdae2501652f47b1b78e933deeac3fb0b1b878566115b2bb89c021e195a2d227d)
(br 242
(pk 8 31 0x1fc3d1b25cff4785e5dd9a467763eb12ad0bd8d24df0e614d1bf2bf487135855ab61bd6e370972d0dd6946e2fe4b9256862b4d75ab6c45066387168db87511ec9e7b76ac3d45c2252d07af45fc5ce7a0dbb53db9cf42e93542d87a296d9985ff908c42b8b9e678cb4a01bb6e36f845936c67c8c723f88834d4e615141891a546cbfaf62b1cde49174397587dc92f6e457f82e51cfffc95947f28934deeb291582da3497ea37389cd235d31ddc67559670e28cab149244773b03e3caf139f4af37e317a0b0f2cd1b172d974ec8a4e928dc44627d633fcbc03d8db397afb0759)
(pk 9 31 0x7f9a35981f7a5bb37dbe59e7fdd889672303cae3dfbce0797f2dfc6a922de5bc5543d24648c3dedccb086fc2a1aecfa2d8b81ea732c4be1d735cb6793fe7063781ecf6b94e7157a48bc0f3db7864fac5ee5135c77622e0b6f148df2e962ff99938abd25ee4ba0dae4f4a38d42103f0df4452d33cfa8332179f12e32db0778dc8d435cb564d57c45625072f62810f03cfe553b0c43fa4622f873ac021d55cee92c68d24d03676fb7481e7f1462a01bfe43b08a37fc0367ad82f00c8e5b3fcde81dee67aababe17492681e7f62918eecc0f7b929398464ff749164607b3e3ccb47a533d86d225923e80ae18a8f5996ccf36939edc91bb89761d730b7bdc8b0e28c922f3e4f93e1e2750c0faf917fe48f3c39e9fca60c3fe66294ad205c7b4607ad9561774ae8a303a9e0aaf5285eb32957c7f4795628c9f06759f58cee4d1965e9f1465ad7b785587a2c382fb30a92a7c518963cde3e939665ea53796c90ad283935967)))
(br 172
(pk 9 29 0x1bef75dbecd28759b1642aca7cff1b2c53e15190da3611c5fc7936d83891929397ebad423f84b9792b0a418f81ec6eb312f232cf7fd2341e0e5b2fa238107b6746fede0dfde020e6fa4b0736cb62ff5f28a537a9d14bc83aa59d475232789fee39bc4ae7b76789a2591a3a839206f1a95948d24dec6b66084a25ac567836db81e97bdde2cf4196adb80dd24325fc97ef22a49e4d905eb864b5a348dee4a2fedb16929b71c9232d7f85131631fcbf9ff90846963f7842ac841e0f661083664952e31a48f27f979b6f78702b1098cf64a91a2b3d4491e3df4310f6fa2f1fcae2fe17f0d92e7fa1c7936cdf0db92adf269bc39cf19499f2c8af8797d0ff9b62383c3edfc06ecae737bac22c78f0896bdc06efdd1fde2842a925a64af9e47b456374e463dc7bb36fe1548d9e7f1dab2c84946f16e3278ac27b7f7e87d1ef136d1567b2cf37c16ec8bc3ecf74c32b66f60ec4444e3b1e47f36d90a685f0f9c8b5f22d0a2a14dd965abf9a0d2f25378b28f3b69f23cdf0f2d89c2da8cf6ea194ad23f99c5958f24b3222496cdb9eecca36348c6b878ad8ce28f494f02be262315bcf17)
(br 226
(pk 5 19 0x106df6b203efade922fe6dd7c37ef53ebb06dee32ce42e91b1abef31)
(br 220
(pk 7 27 0x1cece1749279ff7bdab0a53a369217279f017584e02a11a383b43468b1c9e7b5d9187daa57f19896a638f615fa28dbc3debea3f185cde0f03e471f4d1e46b41b37d495a3eba13edc3edc5c11b79bf836c21f6f7623c46ce9f25f5d295f12ad3784348c9d12deb0727a0d8ce9a131ca30b7ad8065143acc7f)
(pk 9 25 0x5141ab46fcfafbfe1bec28abacb361670c1cdf5a045a1180b215641b7b911d0d7ef42e9196c513b0571a8c9db0b6eb06a28dd2274d0106c2a3f9233ebdcdeca0f2d0b8df9f05c4d8abaaa0db3e0f6cad4ecd9221db223b2bddc518bdb26f2d8de1f1e0464eaff5844270b7fca41e6f3bb1c761ebde464508c7b08476409592b3237b6148f1ee95076557ad23eb641e15492464e496f2877a28cf66f9553d8c4fe11bec64f13c3c0a93c7926be45d92d86dca515522c8c07ec158f93fd6c628d64b615145bf9bc5d9b2c84bfbb60f48ee96541a6ff7a08c51b2ba51e33a51c6a4e8d9c63b72377c3eafb4747ad506944de6f82348c2e4b94e6fee99bc9d615965087c6fe6fa7f5c3cdda34539be5d9edf5c46c28ceb3925cdb8edcd22726ba743dbe90473e6172c8da885651108edc1a218d18a374cbd2746d6aca5136542ed9bd7f31b46f8f09cc1a4ea6ad4a2d1462ab250b2b1bdc642e223b3b70e2461efaf236f5e99e9ac237b3e3cebaf854ebd1c8f022f53c1b059dc5e37c494f37a3d85a38360b7b8bc3a670fb3f648f0a87f28de92cb5d1917f339ec2eaaca519b2d1d7451a467d4a01a1c7f59b1)))))
(br 46
(pk 0 0 0x0)
(br 90
(br 80
(pk 6 23 0x5d99f9c6f8f08c4584c224b5068065104776c32bb37cb4c594e36a34ea3deb9864867af9cdfc1073b6cb13bbefd2db0a2731bc19853cab)
(br 226
(pk 8 31 0x7a19325a3ea2844495ea4b648c352d21e46fee3d149ef5c6b4f2d31474930a2d37fcdd4ce92ab17f9569c9639e83fb3e54b490d1ba6e2fe247f8abaaa5ae1ce24ab33d9d1ebbb48559135d2f249501258bdb2225a73a4c59f0fea108c8ad732cab9f2920dae3e9108958cfff3ed3cd1868bad1b91ad76b12f3929c4b5cdd86fb4c7d7c35b0a926f25b5d1eaf944a71478dd3e02bb2ac53a7fde3688d8ab6b7432a0f5db14769c10a1eaacf5a654b4ed9ae7c9ffd254a3229105fc649e8473e28e8d742ce4ff35dc92c73d7df7a8b0b48fa032a8f9f0fb1639e8b59f2ad151eb5ae46ef636b649e9a1fc1e878ace777c4ebd459db28423468da39ebfeeb2de1)
(pk 9 37 0x2ddd85fd5523658a39f09d2c4a44a410e3d371783450ee917f599696f6587d0dc9748647dd84eee47a9497b92347bbeb357bf45187d21858fa13a85b209223fe2e7c86ed6052a33ee85a712fbced75f654d6506fa316fcf8596fe7250928dafbc7a649f27d2ad12a56be05fce7b2a225a9e1546d9f48c490a8d27b5f08196b17f6b8da5f7ef3fc7ab93ef83495afb4e4b617b13e9a16928c8f429665e772891f233dcaa2c9ecefbcb595562f5284ae5945aefb6b917f36e4bbde7c15256f451945ae3d491143eccbbe982b372903d954f7e9763e4a8cb5fa12f53f5f1bcda47ec8032a7d0dabb74c3eafaf51ed625c28b6712529135d692cab37c42a49ce36b3cafbd81ea23fbf42790dae2ae3c274f2932e4623d9c092c275c8f95fbd207225b0cea0dca5afbe0c33c7a7f9fc0464c18feb52f635579c9eaaab41af74fa463b0ab28e7fa9c9637)))
(br 82
(br 210
(br 167
(pk 8 26 0x8750c9a46d0e7c12c70e4a9921f464f27c5c1531acf9b48721f2f395f5293fb26f10e952ad92f16fa467879fcbac237893a9567b630b91e9527ef4da78e72762f52a357d27e3c3e8708e3f96cd731c50f7eb58b55e95610a364f50795672e843efd5f42a11cfa5d84a2aa1ad2c233f67546957161d6d66fe45a18557d14697ef028cbe55147f39c3e4ae78166ba6a35f385d2d9479beccbeba12ccc87cbb851a8f637f83f8aa3d9e37d7d35c195e11df7ba506af4cf6fed943bdc9a37d9a2ebe0fbc553f7ad743717b771628ce9be78d9f7b5a357d4ab308e019fe83cd)
(pk 9 31 0x517f9bd6975a1d8cab311bcc31b1be5b2681d758df06e3c6ffd185ff63f79232471ed6147d328674d8fce19871bc547d4a4f418942a28c1d246c42199ff3986df74b073080c6f9ac61eb830cfc2626b5b1be83fb26832eb429f436978b62e29419fc4fe138bddae523f8bd7d0b8c82e331e6bb309fbac655ad9d5ee2106dc2451b6cc2e6177748fa6b439d816c6324dd0a17c6c2f8a1fed24fe10759b577b3d0df8d8b2ce45cab3add24a2145cdecf27b1c787ca87df230ef082f1e28d147d27a51f159055671e124f5d15617e93a6de75a93bcab35ee45af2542a6f4d146fd128f810ecd6027f8da484035beb302a76b7d67ff15e4f8da46ce4ea1ecf059bca56903f181eb674c8cd60be5aea1c9f1e3b65fc5a5740f2c99059f6ecd8d4b3a164699db1b49e6b166646d278bd6e2885013e82e76fa105c5fcd6940182d9e2f7b91f67772a0eb144787859164605f0dd2e8dfd2b9943e97bca984fa1f0ff0f06d23ba43ef9df7a1defd7a38765b748bdd0aedd6024a1f37bdc655e6b46d838da9a01fd33928d077a5792b9e3b41946be6347a293d6655ec984b34d8b))
(pk 8 34 0x28df4da0597d2464f47eb934633494b64a20f2eb5e7cda6dd1a3187bf4445bb2b49b7672a7364bfa505fd4e3245369f46b2888e2d73c4d7b3dea85ee2059f5a307ad22fe742255ed902f19d6d717f3d8adff65297eb183ddbbb065b29a9a43e522237cec659173e1b4cb657b653b392691b8cba325276dad2956632fe566df37f25de827114b5f144c4fe4fbfc2ad231fc5fd4ef9cff67a7c2dd90787c2cc794895ef2312f8b5c7f1dbe7331b8cfeb2374792c4e594fe8352308dd202bd1b60c222768c06a466ddd7741072159c9797d849db43a53fc7d0da6deaad259bd83d8ca74695611c9637cc507843fba819ce7a64b3887d1ec2abc44217ce3b610dace57ac29f0df76ca21b75cfbe0d46e46ebd1f58a517))
(pk 9 39 0x18f7657091f9f3ecd0f895ba2aeb4794ad49a91b3c6fbef31c2b31fd0e26978fa1f02f847f438fab30fb7abe11cda7b2289184b8654055fba7708e6d0f8f6850beb843ca8b8784ab7b4eb57887cf66b291f56687269b52448d7173da4acd3c4fce48f7f9d491a3cd6beba157d9a7f87cfd0f55b644faae0cbb1a22dd47a0c5ed93feec5d8788f4287714deaf5d49146777fc1f295e8a63d2cf894a4da37e68770e1701e8529b33ef6b01f1e92ba28ceeab1143e0db2641b4132b3e1706f959f0b93c367fedf4d25ee0e4f45a93d293d08e7f9d51a7b7be109447a6f2a642f3ece43e091e359f1b5ee953727b396fe4fe0e0abfc4a6bcf8bdee2b83675ac977d093df9c3e92a693ebab4c7ecfa3c2e8d3aaac32f705f0d99235ca6906d764fcd27fef13d6b03d859afbdfa6f0f80cb53792d7c6c9a757dbcf6c9ecd67b0c190ef740e73bbe01a6e6f1783cab1befbd063eba5ff2d93cd635d7dfa7f8df664ae105536361ae5464ff5db344207df8686d7194a6b57dd73ea1271aebb2d8aabe6b018b))))))))))))),
(br 162
(br 165
(br 143
(br 139
(pk 9 34 0x1370a9c585bf69cc4ce3f94403abd04bb4d156b702b76969fa364924965f0bfe28692309faaaa7efd15ce2e68abd2a432bdf38e5792d045615172bcc8ec5f8742e4d4fc1b557db469fe5574d564926f12ffb486e39eae290c3b32fdaba6a41247a728a069aabe3b4345738bed9d51e4b7c8be8d0b865289bb5fa90d8eaaa4558f4068291e8ec14ea3db8b9e25f469d0f69256cca9682288abcd22651fd3f5a8ec2e92aaaf93d312606d1b81cc7328ed3540efc7f57ddf26be29fa432b1353f5b8a55e26b43b40cb72adc4bf1580e0f61a07b1af14797e29b55569caa0389c930b92e90c6205ea9a6a6bc1e83d1139da700e3fb699371209ce1ec0c1d8b94e3a53be3b0b2d3b56a4bbc89a3fbc555237107ad3a088c4a5f0880e869e23fbf50d41ed1feaf9229c7356ea4b99c6769da9a1d84c8a46e9a4990ca9cedd1a1a9fbf4bb4d71c9f97f8e5fa5177a8859afbf50d68ddacb1717e4a4b28abf2572af3fd6a01c9a715d88cedaa76c68924fd628f93296ba4d580e4b0b93f81929fae91f79e9c12da914f68a7c4af1902a3554b6ed2592a078e7694c34c71503a560a9de33b464ab7153)
(br 151
(pk 9 33 0x679d4ac7546afbfe5b4863fb56634d48e77fa404980d578f38ae2f9689464b45f3a71d0613868f385d4a6e6325ab8c75aab0966a4e4342e5b251138a4717d6a53e2b685a2e517fd2325c573fc953717ea4c934068559632ceaa47a0ba5bd4d3c6b462b27ebf57d032687a4b7c8551b8e0a891dcabf0d14ad15f28c35d4c7ea27b7e6ae09312cb4be5af896af127206ab12049a72dc30b89ddf110102f23077c5ce9c5ea7ee32611b2da38a137262494235c97e323e60253c56e7a6f282abad55e7173a81815977663f688681b4b6a53aedea263f9df57fa486d3921ade409c78a4d5fa2e22c375605c949bd51b15ca6ae5cbf44403748feafc13b4460620d4a081dab8ad3f7a8114496bc7ef48feefad520ea0e2faec241a523921453b43a4f9e31936e7afdb8ca43468a838655f3526a2e2b935715d80d3790a1269f92c9a8d08da37edce3149aaadceb2c4ff19b715c068f388a35034342e4ae75e25f09abfb56d3b)
(br 163
(pk 8 32 0x12c9ac867511546b529c2e4ccf03426659663f524360e4b45bd5d30f426aebb0104c4d7a0612d35579936e4b749d44c249fe6ae7578d96bb67826ae5ef36a4a3fe4d241d29974dd2744447f302b2b460356d9b9373113f524b56ff88b2c0c12044d13af99a2681b3d2405575aaed5f257ac68055a79c4fc254da777c05944ad088824df01a2ea4262d53712b940c4ccff9529aba622535b406abcae12b100e22b926a2cc7ff196580ada9bb88a61745ae497486fb6750f444c6cf09017fd577db0f42afd3de3f92e94d5c68941745ae41d0abf4f792ed58feefe327e26bc125301c56035dcf4c97c293393718eb5e26b6a6ebb14df78969c094d39d959a9f80e26c0cc6e24597d5619ed)
(pk 9 35 0xf5031925527bc9ae9d9f8d967fd8cbe46b2fb42be21e5769ab1580bbe1df118d4e39db41cca3323833351709ad5d84c7bcc87a172515a067563d532cdcc778b1b2a1a4acb73a3e6b50146a06ef997db148ac724495202f978a068bea03dc6b52da06bb17d8f35e9ab8dcd10f5766dda36eef20db5012ef659ab2f9ffcf15713239abe742d74f8cbbd9eabb2dce8bff2ed5204b1f48beed1589dff33e4755fdb957af18c0a48e0573aa72d19352cb4dd9e2f9ef3fcabda55ebce955dcea6fab5d9f305f526efb68ab9f6d573fcda701506e3b63b69b565f2d977b2d37529a8ac0f7973e331a5abcbd41c17eae431d2ab8894d4fa9555729928b9356f24d62fe839c4d718a7544a46a473f3acb486bb21b3717c739792ffa5a8bc6729556bb55eb6a482f17a62fc39c2f7f966a028692a062fbd524546aff5da6acbec7550e701c01eae4ae9a838ede28a2b2989cb4bd5e6ac48fb79fd255d2c2a57076f529a96399e8a39d35904adce9da6a0e74ead5e2f9d22e74c8e094d76a9ca49bca436524ad04d5ccd2b844bc23d30aaac262939db554701a9baed156d658445ddac717b9d24de48b51847a64d228a98fa55771))))
(br 101
(br 139
(br 171
(pk 7 19 0x18c5691a6eed14d5f869231f2785f9240c88ea278e295d57a4bb44452a264afddcfc4e869428347f25dab192992dda81dd3110ac0657d880e00eafc50b6a1931444e65144bc6af0ae332450dd833d315cfc5587c1b76a07574d)
(br 220
(pk 7 22 0xbf3e996063e3cec1c69d2f4da32910357d7e4f58f28fe1b03f7f348956c1e8be5f88c8817c7ca51b631117b3729be0ac3e237ecd02dc81502b9d486af96d8e5e17d1a05928af50bf8f1a8e9df93863237e272893c23bb4ab1beaf17ff42b49388aefd00ce89ce0569f0817caea02996fc41b89ca574b60f83f94bf3f01e97cad721f8685374caabbb)
(pk 9 28 0xf836f917cb6485744cca3eb0815ab40c1f7286c56af87c5b5305d3c1ff59f8e711cb901c131f0be3ded23617c7ff44d34f941f0afa65af68569af3dbf1351aea57ce9a6e8c5fcfee45f1fc1f54d6cc64fee43e2bbd47f2dbf636134ace714f462fbf4a128a363fa071447cb60de10bc2bf96387cb6fd457a81b9222dd4f26a51da95724d4fcb6c303150cb294929e8897f544919fcba0a2581896be9f98d5ef51fd5f3e54941ff49e275324653179af9e394acafe3f0d2484f0fb75f395fa4a7ce35315c8ab01cea5d1773b5e2b156177ca35a702e69ce5d91c4f5b156cd1325bb42e1f48c9c3ebe4a50387ce74dcb6f10344f6107290d9aab01a9b92c7d48ca7d4fde457c9b52dbd4cb21872035231597c29af13a46054dcc8b686abc4ef58a4d0fa83e539d5fce8ba6fd158541f2653434521d357a3121a95b2ed465d4b4514ae9ce8aa8fb479ea9546d19d139d5f7e96e362687c1d7e9391b07514f98577ccdc8694fa97d0c2e7347c3d389483e9e00f1b1244d41d4e43d299be517c6406a2b191)))
(br 135
(pk 8 31 0x286af2f8740551cc7d38f99eddff24286928ae0354b4d3483abf8ad868d89df27455e636399c563b132eee49a057696b430ac2bc786b3413ba3f231ffeaee85b16eaeea583adaa92d6373a0f9d3a72e77b01ee5015471f357ee94c645c2ffa87b72d00ed1d0d74d49d157dea297b158b52b3a24ec6d1975bc82bca4babe2e8d9baa30a1cdc335e7b74d0d17f2969f3a376a47153b43d97c9a5b638f3948561db51dbd58c2ee21f31376abca746a1b80769d6ac71978b9d8aab8be9163d2fb9d4fc27a77c9ef5d33a8389d3707ded8dea14816d5f6ca73a85f624baec3e7b192fd7251138ccdc1effd1a46812d49541c4e3b0f4e21f69d8ff2e70bea523407b555dff07d4d5e4356c7627ed25957171c5ff016ade2aba4350dceb4ec719138ae8d8a15fd)
(pk 8 28 0x1ee3a7b35fa2736ef13d9c45da6b4e5d93434038b601ed44b2736f744f9231d3e3469d3cf997718b79d04fcef6c53aa6e5585ca55e2fada168ea1e9145cd26b4e111589d232ec529932ec838ab8d7edd23845fffd26b245d5afd4b579145b22e2114f26a240513dfa4c232546a4956c2120122710e8bf5b5269d1a8b27e0af17c91630dc535050ac727db86efbda709e46f15584f45aaebcfdbe68ab2fd0d00ee2cd78a4bd8f6054b2d5d49a8904aa389a9451f01be2a3e22e25ff55ddd81b754e47cdcebe5e253815da4851a8d87c4b929a8073dabcea2f956175b53729ca175219316c4ffac336eacbb5e25392d77158d524038647dce9ed5ef93a8beb684a6e5357)))
(br 171
(br 80
(pk 9 33 0x32e01e7e478bb0fbbbd4ffaa3133f2be4414f6419927f0d1d464237fd88753c8071650dd8637d5e23b1c3b995381b4fc8af7f424d415ff0173a155b43e8f63a1b8df453d8ccfd0d3b6628b1141bfc32b714a88c6ea511e43929cc72f3bbd43e8b5da48ead0aac1df1a3c44d0bed9d59741bef17bd50d53a708b775fcb0b708d48ab01d250d61814d0872cb8d13f6555db4d86c1ca6af69dd3293429add5f4f6efe1c94e7728b1cab4346483963d10d77f110abef0fbe3ad580dd47b9d4dc3eb6cfdd087a8b65a0c1515f6da74b0360284701ca72f229e7e4fcc86f80762145fe65e61a00e04435461b8485a1fbc3b80e4bd39302718c312a1d7a28ac64c769cc73b603b2d8ca72473aa63c0aa28aebb5e22869444ef6b6974bc049bea24c5c028984719ec97750f5168abb25806921bf9703)
(br 59
(pk 9 29 0x15b0c96c6fbee8f994d3726d39561f2dca746b9d18cc93d1e1f31fa808f99b7520a6349aed5712044989752af96634788cba5f1dc8f278e55eda0493004590e4a7547278f14f613a08556a2b31dd298c814f655ada1f290a69eba7b65b9d01ad1bcf55714e5dcbb2c0b764b91abb8b207a726ebb55fa81ff52f914471c9f9e7a64a725a06268d289375d98a064b475a70172c5f76a6a324d5564b8f974b78e19c6ef249f8cabe494f15f2f9d13a808a29a26932932998d91b6aceeca3fa7e038f58d8c9398e52338cf58f4513c4c49951b034345d6396fd2018f23d44b6ca6d37b157ff26e2a41ed20c6c8f86904829e3e273b62b7905f5b82fd7fb411bdb1ae814527f16e79650433276c0c0dc1a57e1a6540d5f434248de373a7b45510364d68e3290748e0d2020e8657544531546c033113dd455bd975f6d2c3cc6cff211d40fcfcbe79e8940e3a8bef657eec4ee74bbca018b07c272fefaf0278e1582857769abfe73856e8be7529d6d3da3415af55c68c155eed133de31efcf44e1f2f)
(br 52
(pk 8 25 0x2da12a4575dbcf49ee7425fa8bbea4bcfcbb9ba6ab69562ac0abaeeabc914e927add88bd95e47fde2e7fd762927b40f7b5a77a8f6ea57ca62e3d9354eb7041bb46a49e9250bef268ac45178c1e806bcf6bb2dd5714c5dda5dcb69c5301d142bc657e060fa07162900dda6979947f529a01d372a3a9ceabb15856570126f242b8a98c887c2f7b03716578927e2e26f698e0c031e5d8a8699)
(pk 9 30 0x2283eef25a301a9b9b77db3a87a7b715ef6e8b74c700daf172863b8accc780193d8e1f19afed02eed198aba828d87a0536eb6bed9d56a8f346f6e9097488d3a7b1c0687a22fb6754dcff38d053af0f55763bb88a34ea175595e47abca775484b15f935eee5f1166e118be752ad8e5286aa39444eba22f63d82abb4fc4d119a898f39bcdd55c74eea92ea3c08f75fda72f2489a3449771c3d29d1af531c48671aae7b236bc284ceac3205f6c01abe159219284460d319e406c98acf655aae8d57ca75ba69db7ce8b084c4508c95610c23adf19d26bb574120a24e396fa9c251a00def042964c1950ce7434056f92d430680e0880244ee53ba4d6f9768676d57036c4b727a0cf68b46ba8ff88f6e595e8f0f94e4f25a355f311189aed1349a4b1c322325c4d479ec963c9a12ac2e9b8cae98e8d0122e9846239e8cd276c04a2b181bba4d249074b08e134929d569a0f46446cb5084c9a5e61a7fd8a8e18c7522be86a7f8f749e82f54531f1a485fd396b960af5e31ed7a89f0d634b90d21b5ef517d032912768bf1665dd8618950d3f37c395d98a69468064fef))))
(br 185
(br 117
(pk 6 17 0x57b0b1c2e63aa327ff4914fca461f3d5f30d2ac5795eff93c32aceaf9295d8153f4f2291644c8ac25eea0d231d807112adab190b93e4317c57)
(pk 9 33 0x51f2ec79d4412b5fb1d03a2c82a655e436ac3e0280beae743e7ac94f13d565d2227bcf4463403e185bf55257f288ac83574fde2e92ad8e37cea47ae53fbf1da2ca614b57050d1db1da7131fccb691c910dba7522ced20e712edda437fca6fd1137967db4531a01f340f929ce824f5b63c5c67a692a4739c2bedb576ef0ee3681cafff84d86daa7e437f4e255efcfb63e5b298070a88a49907d5e67abd1b0a87c9e91d2afcaf3b40e8d4900e5585ca6225703e9f94520a8ac154a5ab7912f423b29aec038e8a3e7e437b41937d7ffa29aacd5a699a4455ffee85aeace77c8ac153ebf4a774a73a9744cb7258f3f8a34ab1f315f0c151721a01c9acb577a87cbc8691fe23c63c79ce2afafa3e6a8e6dc96fb6197f8ec463a28eac98bbefd26a7e01c96b5bb08a7e7f30892b79651364619132dc36e98e3e15d4ee74b95f80740e5387da373acb2588aa38b82bc7f68f3d0c9e7ba8b37973aefaa3b462b92d571f336e539e22e91a0731c7f0cb5821f3650fc69753c8688864543f2430f2de7a9f5e027e201d85255725e6dd3794352357a070ffac533c17806a49091f75053f33f56e925afde215298ec1dddb695601ce2572aeb622177fdeaca5f))
(br 178
(br 59
(pk 8 21 0xafd5cb6faa472995eeaca4e8a322f0ac2a44e917b9c4a9189d6c57246e27dec855e1251193176854de47c45bac67546864887ba70d397dd2f923315d5794c656d6acf54f52048293f2893768fe4b18a5136ec5b0a98c48ac6f9c5eb230f28a0555ebe5c8f8392ee7814c84caf9ce5da9148f8ae256d17a35572bf9925dd4f1634fc24a5ea050064e5f0e726e93ab1ca74f1e4fc9fa889b5f318f45f12a8453a72ecae294fcc95fcb69f9ce195148d5f00740d4c2fe9ee8a0e9451325369c52ea01d889e151f77)
(br 73
(pk 8 23 0x5dfd1daaef11f1fdd29baec9fb340332afbc63dd30a8a57403d784799bb1445ba2f711147dec47bc6287d5e4e453d91229ed3c7384f9e1f63935a717d038540292b1eaef18f2b0c8a47c5c3324baa613ee4443d3d8c8073a8be05295d0b89c49752406aaeaf07a5f468141eabc0ac74dc7f40e64151f07d1ea44f0064e8d40e52a62ed78ad1e73b1d764d40e1f29112f77)
(pk 9 32 0x11d00caf85f6a2f201c52993727c32e7d431a7e18bc45a300ca4070ce555c4a6295720188a2995ddd212d580e00f838039a49e805129a29a5ced0e701cbd1e74dc96c25171c4ac35f4db92eca09fdfbc01ca384b8604a6a861b8038b803dd8c301ccdd19b5f26e422686406cd299793b6c1c955f1511aba09c67125c780765134ca494c3e192f1724fd5909dc26322e269105eb253a70320396c2a039f8c22b33a0d2fa6568a6b2108e10ae5f39ef299db60e81bef04b342a28ec84ba64a4ee5315fba0380d3f37ccd30cbb956ad5aae4c12a15643e27a2e69d484c54129a7b468baa13b67b7ce7bd839919eecfbe063de76e7eea0a1269a46b399406af3793bab20e7b42160e4af9df7b4e3c85d3f31295da06051e9e2c6712ef2594bd5255e8d08e3fccf237937c5918eff3252987c64edab9d24d151ee29daee7686535bc85c13c65db6bd42a8d753b6bf0c3a974c92e1bc51a4b55c2e525d771f329e8c37798e8f25e46f9376fde3a8f50fabc5e5aabe3dab7ce01e1aae8a4cde4687b47931085f785ca47a76b372104dea710f43e4b37cc62e0ecfd445f)))
(pk 9 27 0x9423724da3249d847148faf3a94c33949adb4f5271784c1b3af5263f99157a461392c708c1322ea9fe324bd9371be2249cb040291091fc2e7b578447d3f1d66aab8ec4e3df956d559140301bfbc968b6500efc9a88d6d17a343d09993a957a723d072c82122694c49741944ab0560b0dc2e7b5b6e4d0ba45b47944abafb5637cea0ad04496d06d5a36a63b12e51288e88cb6c84d0bf46f9d589780a06ac84bd05572ac4beb0307beed975a88d0378899dfc2f731423a5906c27ca86ec1d24d5adb3d5785e8a4b92dab63289149de2c74372dc59768b221dbd8e9e5b68245eab0ab2f5b5d4315ce548e9f89d578d881d7c8eaed2fa8c1c7b65e5afaa9df8bf0bae5358a2f00d2ff1888369b9a155c9bd4790e43d65d964fdd5032af4f74b52ac921f31e3bc45c931a5a829249cbf533e5d4134bea566ed964fce9b2d8f7e4a510ba482f0dcbf265ce10fab61db288c9fba80ac2a614e3a5ff9e872f77846172d72d2cc75d94d57748d134787dea685972ad0365b09d74e3c56abb48ee9577179e87cd592933a72411adc7bc3e5b97b19977))))))
(br 135
(br 109
(br 157
(pk 9 26 0x518f6aca6042b050afedaeddf2906a8dafde22e4a5abf457e01dfab639eb2830076ac3600ad910a8b66ae1bff3fe434ad3496d4119069f91d01d0d1d8290d26434be7bc035441e8b8762bf3d31d8d2e31d473c53fb00dbb31cc8832d807bf5d9d19b8449a4a9b97256831461aeb0ad88977894c07283fecd4b9298177fa4a276aa2dfeb56b541bbe6ac9d3399ebbe9f8116d34ed50e3cc4e98681b91c63dfb9cc84c84be0ed77dfb46c6fb7c83d39e9c877fa753463baa2d4155692d39590deb0c2b6fdc71dbac5aaddf80e5f87ad3f88fdbf3106da375b34e769de29fa1a01ceaaa9712c3d171db1361a529b9fa5ded3a4913edd3908e69d45aad8a1e953948ed584408b71a276dd69f9ce231d589fa86f7c5108cc5d7e214d3788cc073b6df325f93497436ecbf00e02c3494a8f4377dd21e1623c4c2a6ef68efd6af340b01cf550f6fac4bdf3be9a75c344eb10ec3c2dc35ce67cfc02dce64fdbf2580d111d8043c078a34f0d3a8be3db08c2a3b06d6f96fffc1e4fc32a25589a6bac4dbb2df530039f80e77e2ad)
(br 171
(br 152
(pk 6 23 0x1d72ba664794dc3b15a8bfe68c5433924b54619fdb1a6a06292f91f5f08405cd0caa306c2aaf93457d63ffd328bcc3c9e77640c231fe9a4eaed6ce857d601fb4af866d7ef)
(br 159
(pk 7 20 0x434d1a6815f6151e777c2b68d45d228e1a694d5f43426f344dbbae39f6e9a28139a2909767b77b759370af1ddf758eaf63a810af534c868d08cebf2382bb35d456d3bad54531e757ddfb52be04f61593f7f0acaf027668e512f8f60203876106fd357cf300e8a03ff)
(br 173
(pk 7 20 0x5725a4f4e7e869d100c0da42435e609e38193f5b21bff3fe11c193faf8e9cfd44e99458e04eb13ed00a68f544d764855f2d54503659f93fe9369bd96c04fbeb19bf6779138fc1f9d9a331fecf65b3a23b15)
(br 186
(pk 4 11 0x6fa7e2fa8370f4f31375b4e4e8e7c63b)
(br 110
(pk 8 29 0x28d0cb623e98df15842509d10b623623cd3afbdd24fc089bdbe1eabdf6e9bfee947a29ed93515beca22a27142763a96c9d15888ec4ee94694688094394cae91d8ac2743b3f0133134720ab0c11d67be34f3f011553486f2bbe273be0279c672389d83669a39940acb66bb4661b1101c2b046da73f284a40dc18be224840df4df78549a5b1381607ac1e8d1ba97969c3a0d2295b491e644e88a29222747ef1d7ac4ebef1c96b41b93fef83ae52db4e9b8657a6fd23a847065f31edba4397deeb2f9e52b66823621a8b6b7c1b4d210d064e8073fe01d94ad9a4ffa477f38030a2a14ebbe2a34844e41f7c45688cdff0d4038569a8b0d16c4d00e7ec28a5a32df4ce893a652b32f48ed9a007cbdf00393aeff4ffe77c5401e0c9fbbe4d7fe1a08c5f3281fbc2b1d93b3d)
(pk 8 23 0x11d028aec705753eea32d4f39f79d93f8361b1875bb5b046018f2b574da31e93fff98d07d209bab34cc11a88eb3482bbfea8f1df6ac86989b0c75efe3c942c69a65eb1540bef09a1e8dfb7d073f31ebe33d869f79890688f284c11a6cd21d6bea12df3cd76287ef4e84ecfc9ba381ec353f77d5f3ccf611807b59aa25da1bea00cfcf6cd57c44ed9428692e7992127f1fd6560cd7d3435f0287b960ae63513db9d4b78e4340dc792f89a334353f614ea52f505aa9a125d9676c230b8bfa732bbe028acd4344407))))))
(br 178
(br 159
(pk 8 28 0x755568c9af9638ae3b16bfbfbc9a7da666aef1d32b9b8567b63fe90c690103a15eaf0c0d9d673cec36f21dc688677301fb145aba0e01151d7a4a0ef45ff1ffcd3b7ca6ec36ac1a42ac739c1d8f1ce157da3e470ed8e1dd7d86077ec054d0149da70b0a20256eb275fa7df49775f2be57ff49a4e6f394671e726abeeb653f49e28b9e90eebe0239c1d13fe8034d01ce931dab7a3947eeacaeaf977a6e15bfeaf8552101dfd67abeced186667d789a88a799a231c7eda627579d590abac578d2ae7a316adff2ef3b6d34d5fdb4ce64842a2bae6838cd730aa83b1cec6730cee2856cafd573d1db34e28a13fb059cd77f335)
(br 173
(pk 6 15 0xe92f807fa275e665af99c57f29d2eefbc86efaf806e9271943a01a0c8370f39f99d792568c0ebfe2b33d7aa88ee7619e97ceecd5d898ede273c0c275e7a7)
(pk 9 32 0x69c46a51671441aba9fa029a13a1ae509ace05199ef7fdf99e244053a9d804f37de4f5d6cd315b0b6eaa8d1e5f0ced398e5f2913b3d0d33cc0a653cc442a51014ec8e1d54262018ff8ec189d4fc04b60d276c7e794073a40199d0196cbc8073ab46e93134e9d3bfd6c1c7674939f3ffc219d021880a74039d5a7cd5d8675db32b1cc226c576b92a35b111d83d270109aef37ef34e4ebcc019e4638064d34fbc038bf5f31c756fece66a5c1de3abf3f0aeaa1a66ddf60e7089d55264d70caa9708a6b3427729f96af31d5db26b24aa1601acdf11e590a890dc33a277efc74d25e40b639cd85df7d97c27f389dc8462ce37d5f00603972f3187214d13a06ebb3b7da312f998a88b828d7f1d855ff77c16fb75b4e10cc5d29f97cef9dfafe77f2bf47f82a74eb01bb0d3d1feaacdd18ff6187a4c28e5f4be9ba4ad58637dda2605fbc00f1d9ac369e3a68cffbb1447995d86559bb4e0b7d93750ba9a34838f6dfaca9a653b6038036426664ac15a3dfa8a684cef102314e8985a2063d4491c8897a7015db13bdf3feb9270271d57aab0d2d7daf8c4631d57dffcd2e4c56c7396c6314072d4b776338bca8a6a5)))
(br 185
(br 179
(pk 8 27 0xbf12c0a4a1f9d47f376aa8a8073ef288aa47bf0782a94b51f95eea8300f865a3069482bd3007055d25e403a07f6af94f596f80735706de4d596a2ab60fcb6feb9866bbcc32d8d58a8acc543bf3c6f9a0d5be19c0cc3e98e70ffac157583b5f07eafbad1a5bc9d6bbcf10fdcceb838f1bbd06b691e9ebaccdd5abe81910322a564f5728f2dfd5929abf11bbd779ccedd340aa5c9a322f88814fb73135dc92bca23ef051e439cd144ace6ab3cf455b57cbacc3f125c2ff64a8d2619e72d64700e3a1cd1955734920d833f56cfb31efde8aec95240aa452ab1d9f33e5f6aa45d64cd4b0ce39283e28233178a0d035b51ef9742a8dd6925583b3f)
(pk 8 27 0x3a49aff8afe762a62b903af37e8c3c755a7eeb79edf8a0fe23ce4f4ddeb698a06ffb0d2865fa4d57d3f46c957203913cfe28e92e92e68855d2d1924ed21bcf457007265351c1d456fdf3ba6d5a7efd75d78161e8ed3f40eeceb2dc59ab22c5b733b0078b544a79edd948ae90d54cf7d4559291b8f128a94abc15a8ccbbb23dcc9a9f99e8fa8b15d56d49fabe5140c5774d76ef85495d323833ff7efd89401e2cb6e70551eff817d2f3d257c8faf174c8d95dea91df6b539dd6b7cac7fdd64d55158f6c1a4032ac07486513fe2a8f0f11beb33b1d41ccf456513e45a3f6225b48675c9da6e67c8a8ec736f29f88dd465713f73da822eb1d87e0eabf51adf7ee18e6c3759d125d553))
(br 101
(br 220
(pk 7 23 0x27e9769ceaeb2471193f20dd06835d3ca2b29cd7c73bf4eddac26532cfdd368c1e2b57c540f53abb02b0abeeda8c5ae9ee49f9dba2c95726856c69f2c0cb569e283d01a3b63a2d5f669ef69d7611814c302e4245f68f3a1877851e6957207a3f5dbac968b57c06e4ab93cc0ac84f7cfce9be4ed3b15bf0fdb527eeafb74cb5ed5cb0be40b94e897c325f97d033157dda050b)
(pk 9 24 0x334fa7f6fde42424f568b087ed1d03b7d23a903b8611a54da9ce6e3ac6c1eb289bff3dada26a7a3ccad8523abe4e46c2b275b3ec4e3bc94a28f9a7e0b46c1e672da50fba302ca8ec3d5a362d9f316e2b73d650aea33a2760f53f63b0a282c67063a73f41a06a61fb75b159ee2d8df2014fa7b13fbf0fa67ecf6e1945bab18235b3eff6e7c9de50aeec3f79b5ca057ebe479c6c746be5b48e831da98f63d8ed5f94168a5b4a2b81605adbb5d3255be91c56833bb2aa330fed8d6a1f8de66f8e05b564d0f1500ea6fde48b9fabe2beb553c368ceb91c1a8ee2a5140c5fbfe774fdcc73dac6c73a06ff94529d100395bf56ceb8a2dcdcebd596a7d5c9483f29288fa0ebad841abb49d007fd00386ebe19a365627ea703036f35caec5b54339dd346e7e4fc377e0cc2b1b0aefcde4b601d2e50fd8d80ebf48ed5abe1e9f7d350745289d6942a1e2d85b1))
(br 167
(pk 0 0 0x0)
(br 91
(pk 5 20 0xbf65abceb9a3f9b46af96ca15abd4548b0f0ef4e2f80701465a31d921d7f59353f29)
(br 199
(pk 9 30 0x7d92d762b2db19d4a8fc40a9badaece8236d0e5a79a9e2534d179a0894d5fa8d164b92d3908ffdab0657e2b5f4ab3a94c940a46d4cd7b0b6e6b1f4d7951b7932dda45e10edf161fb16ffd8cd7bd8f1fb3f9b565391f9358d25af3443ded4196d8cdbb4e2cb568d275336ec3fc726aab3fe668ce3b1f7c109a7f1635b4899a9afc9e278e6aee4976ed632d88b1d252cb52f8f92d7c7cf41d0e43d1f47f33aa3df626fa70f5da1fb568b8e66d793126bc140bd462dcd514ef2941ca68aed02abe470562325c2e8324347b0bef7e8ec9a987ecfa33d5b759e2931bcd19b35531e27de3e53f98a6b51e6eacb494185c7f325c3d2ac5f76815e3f219478be4b7cb2ea123c96f17d8bfa7771d335106a64f4762b40c9a9f846beb53db77dff0eceda99d5f759eda6e0f2d843ab3a6bc8db1285168ba31765f7a48bbe79becab4545fa9e7ad183f33fda492bfe91d8c1e5b45309db9ce907de99aabc11f5a7e4d6066f2739f6eed18a6d3a6e73bd4fe68a0f459347657)
(pk 7 26 0x1b77c07086af32530ad14f3f5f689bc56afb66dceaa18cdfffd22a587a19c1b087d65319ced33d35c92d853a7efbf0e6a6ca8a0ed7d031142b53eb4a3f47cddf3ceee3cd444a5f0f38672cfc17f1e3c61a99fa79d1e9b8fcb532fc6eccb0619aa6caff9e6aff594a432be7d3e7f572199f8cd11d72331f43d1fa3c5c41e54960ef132f08072bce96818965f638a63f5c851eed1e97)))))))))
(br 118
(pk 8 25 0x1da4dcd57c9c700e2249f97e91e22eb0bdf97f590554c92e21271c2c45a3658712e5731f88e2f63347d1efd5fa909abf506e7bd3500e5375e3b32cc4487516196dd6f147b355e270b87c5707baf39c790d87c2e2b5a5de3d2cc7543acf36ec16bbbc44566afc75da43299d43d5abf51e53431252e135305acc3dbe98cb45b24f98759fa827c68194d955ee62916ffe9159a3d94084e7b0f)
(br 112
(br 159
(pk 7 18 0x2bce66526e86856a9680f5aae398ab292a1bf229d2d5e284072d77c7e07ff78550d77d0e025a4c2d4bb31ef2caf9a8fd91c7d0f3fd85a3caf00e79a6e7324786acc4eca5b14af21b1e271d87ecb5f94eb7c03a1c6456b3cf)
(br 110
(pk 8 26 0x669a7aa87004cd306ac314f5e9b9f6fd1aa3f1ee3a1fcfda72896ea72e7586ab809f4f957f6801ceb57ecf11edce6b941fe590d055edf6da3439694e440fd979a877d95caa3e898ebf6c2a1f7ed9a9a9d1111d96b462bb2ddc68e1b1e4dfbe1f3f67bdd34ff289c76224dcabfc9ec5711475a7868570e4dfb57d65e7956cc3b4dd3f15d0d7d9d5df0a99fa389d352d315be01c2340e8739abc2c7378acc4416118f54773a66c34b5f629ea90d07f0e5b3521af67dd7a90a4a75796e5ff6e515cce510595eb62d22f13366ab33cccb0d4fe49243d003e596d908b27bc1a27b725c79ce6d383d67fc8e69b8fb9a7d930b68cb73e445354868f1470f4b774d95a35390ef9af00700701bf33a1b85751310a9d69d3cd3f01a29d8689c15ca01fbf13ec11d3f889cb7ed9f68696bdc5)
(br 82
(pk 8 26 0x578f92cb6474ada34dceef90f3eac06dcc893ff451e28a1d94090f2387623df1dcae328af58f68f114fe0c11871db57d1275df4515c9c0b1daad98557750c043f951ff77e1374c233a70646c7cdfc2107ea2ed6147b1155a3737cb1beddaaf789c4eea19ec0d9fb3f41b0945a30162b35332a2ad0c4ca5082e472da899e5677fde72aa595f8cca8f7eb98a22b8e8a3f6289be8a274f2d3c34c67110f8dcc73ab98fbefb6ed7a239fd851ea82caa3c94e0b67b1e9c73cb45197377b32d159e2b3d846ed7db2fc2d8626d3aab39559efb67169cc5e8b2d6c08efda74359a6cd3dfe20fcf97d80d52bf3c572fa5)
(pk 9 25 0x31c79dc0101d2cfb6a4e6513edb465f147335871d14adcaacf2d8ae9b899cebc5205d78f9be496f153886e312eab3cb7ed0087e67fce58e6f6758889d95068ec738f8a61bb4b717c87cb6355cdb95ea77db550dbbcdef32d1d57a4714718a8c315d67daaa6704621a0d06d3f1e47bf35f6ca7bf1977bcb77500897540dc93e6139f47b652d48ecf12dcdfa8a8f29c2bd799df6cebf63e6affcc4a755f83650b2d574e7c96ccb6780d14d366b4e4b1f73a7eddd4cffb63ebec56d1925cc7525d534f8c2d2d54a13ccdb8ae86a6e515f9ef6366bf47947be55e86e67bc92fb5f6cea7db73f14b99721a3f10d7536e1d5cc2b9a971d70c73cb0e6af1394b921cc7e04b473773f42fb98ea5769d97ec77f134e3aa5abd0f5401cd55fb66357a6aa707c8da1c7e02225a771ceabedf688680befe4e64c398ead3bbd52bfe56d32bd898eecb69dd67b68d1ba8c879a8894e0f9ed351346d0e02d3befc4737107eb64307c75511365bf51db353))))
(br 133
(br 114
(pk 9 31 0x69d8e1cc6642a91dd605768c442ac8561ea9c28c3da9f2f631d2d683ef6e0a864887c4f1b0c4970e0521b253f75c6916a916a7cc343e56e913bac2a5a26a179e5292572d4083994e068d83c4e02b587b7c1e75ac394e58afc39ceeb614fc042a14e3014b434e2b6491ceb553fb3ad3f3101c18c7a3f9a1a91c0383ae6078589ddac70faaefb872d90e04e243a911b22769d87d8e2729317d9c73c52f6ebfd1f3fa3b27ea68696d9839eced4942b3b078f98540fa9bbb56ab807291383debaa059492dd6a8c57017db1d96cf14a89ecb5d41e89ab1065cf5673471c33443ba722b07af798e6dc03b19ef2dcea0519cf4691bda3e719f327f245107a1b2269c7e1c52b41902e3151db0d3a94bd829a1daa498cc303f91f4ed2b00e2d53814ea63545a63abd624dfa1aaa5b9ab324a2b0a977bac080d910f9881bc72d409d4ff2581584f6eb0ae5e518c5759a472dbace716f296ecf77d90ab252d39b73ac3432b57efb8f)
(br 111
(pk 9 27 0xb55ab56cbf29b96c97e551a6e512d8a81ec3fedc79c985724a4d592ea84b87272430f517d6057ac4e527343ad403d790e26cabbca8d6a5138acdb4c8db98ef2739dd4c158312996fc9d1126b2e5deacbaca7033468183a46c7a1cbf6eefaccb63ce52c4f940da32847bc7a1cc341dfcacd0d21aa4e6fdbbd125d171e40c3d41b56bf5468f13bad86af9a8950357ddf5463b06dd25b759355312cacca6ce9ab8b7424359a3e6d1abd167fbac870b733ba6e12efc1e935c916f780726a1a535445fc883f9873e52de2aa9bbf7949150ed0d8f23c8755fd01aa8c9aabd9828ca81a3cb627a8d1a11ae49a73b8613bf25acc2a8bed23c4b5349295a0f4760a9593d13faad1a3aef814a762c32dd3727f66eb1a71ec34959a79807268a2ff0f9aa87d58e645519fac4d3a996cf9eb151fc8a937b30e4afd19310d2725158eca768ed19d366151fccb66292b7c2c736529d66774dc870b5de3bff26ae1cb6b35228ad1d55199a765b08c269a7a2b5da66a921a956659dfc799)
(br 125
(pk 7 25 0xca56cb4d5cc161590b2b672e77f40b5b816ff167f3370102c27658759ab2769472c2607563e49c6d24260b4968da3a37d67b10e67d5bc4b63b0132fad48ae653fd76cd08df6ceabf61b2e3cc852223b4349d13996bf27529932810cf5a0cf1c321ad3afdf6e3c8f2b845db66bb1e9c5031d6bdf68d)
(pk 9 31 0x434624695d565becb58631fe4539576af3acaeabda53976af710a56bed5576754b10deb01c86c1879e8f3fcc3aa36687c76d18d5fc9d40394211c1ebe5893d02c34f9eb3e4272faaf27eeb940ec34274a13d46ab8f41e9d80ba33e4727c9d5d6f13ce099e7c732d64162895cf90290d2b8ad372680723573aa10d1eb16add61fcff66a21a1e9e3f6c3e5b3578e25eabacaf025abde15e6ae6775d90de7587da2bf2955cc3977c57474ff268072dd76c729d3566bd90e0aee6028f51bf91efada382c05778763153b3356cd15cc55e1f2dcff00e4d21c2d3761bac2ab3cb2a879c988bbee74bbd769aad3e5e205d7b3479ca74fda72ecae9bc90faa1bef086ed0f4b773a87d5a1a7368e4a4f576f931ca67329d9d6bbc879a8b6b5130f476e75f6c9ab45bf896b5e7595d66557b52640ada93572cb5faa8b66f03002ff268af0d475fa11cf321bd60f67e4752ab29bb0a2f99430d0ede648ec499483643414cdbf8f))))
(br 139
(pk 9 34 0x10d32655390e4b63ec1c9864bffd2698f430af689c1ec355f36e53a06036a9552ced05111d83fd172f6b2de29fb4e6dca740d5e578592e48af00fdaa63b62dd89356342243426992df6906a29fc936e91d6a7546866eced2b1d94d1e4b57d035a0fded8b55ccb507b5e7516a597c39a4807110b098a9266a8e9d45b979a31d24c92f461f4b684cbefdb435a76685b1eb4efb2f96adbd53a977bc72a6abb16e5a3ce64b523c5d62f8b701c4e223bed4dda74fc1653029489b1d9bf20fa5f1d97788b1d9a520571249489c06abe055d87cea1e9c51a4b2a931f47622532b8c4b5556a530176a0a27ea02d9a26adf28c7993b42ad1a98330d294a29df9cc00fda920e80ab57e3a86c0baf4fce6d394e39f252547da931a1e70d30fb597c4c357b88fdb5291178a493003a58a465d65b32a593434b6ae3)
(br 106
(br 123
(pk 8 34 0x3a3405160f50c64b33b00fedccb1e9881fce8164dff79e89d950d04ff286a4d5c02ca01d0d133fccb1be21147b29fe0f45d46635654b32d57bb2ce3a15195c0aaee64359e223b46d16737106ca8c162a23c76d598a1b66aba4836730343ce1f3985df0d1db28551beb5475e03c2df7945d25b39bc401e483f5fc1a41d09dcb022da69671d7fc3d74c2a0f9d9249d036502d0301d5fe5a8ba6152259a0ea3873aceb55c0a3c4e0355e3eb2fd95e4df0c92e2bb7b22c0b32bb7dad00a2d1a26cab575a365a01c51c5b66e985551d5)
(br 113
(pk 7 15 0x2bd95860ffd96bc41f0f66ebb259ef08e46d0378b0c7db13ed2d0319e1a8d26cdc29ca4b5a29c7d61f32d26aaebb78a868d2f9cb15f3765e1937f139d23f5b1aae5a2b90d2f8a88d92f129220f9fd881ad2215c7)
(pk 9 35 0x8073e5ab0c80e02832bd6cf378c3adb28bf7daa269bb9d5d97790e9bfc99c949b96e86f1357350edcc01e0d4954767982c5627fbc32e7b397db0f44de27faec7d2552799cca6c5847cd565eb17d01baaef9fe5f659cc045795351394fa600e5102cbe8eae61a7c937afa8c00df80726b39fd46d95d35aa3aab9ff8600eeb2aea51b920580e94e5788f44ccb0292f975995f3867c95ccb4322288be29eb5a0e6a4973d350ac97b555d5e62112d80e5299693529921186957ad8606439fb5416b5638a85761b2cc39ba35ceabe3c01d2cb5435571125a3ca55e3ff3dc45117d1b5462b61ad5e2c70a92dcea06fd20d767fbc403977a6b3738a3fec2f93721a2680e1623fa11517d97d17d0d4dd558ebb1373aa4a6f132e49692ecc47df89bf42f81459b3d5cd465def113868b39bf5b9d0bf3518e270d108fd62bf01c8f268beb3137580729ad09b8f161d937e98d916a0ebf29bc51b11819fa5af949af2cd5e2f8c96d640b732cd48647ce38368b2dd034d4648d2f859480dfed7c3e3)))
(br 123
(pk 7 21 0x734f0d123c789caebb3fea71450f218979d26b57088461d0d34eeff9a69fef08a1ae667f587c2c0da3ac45143a363eb34579b8872286b2bac541faf02d1ff65a436aa4995fb071beb7c1b486fd25bef6127a5126a3c2d99225a3b276cd7271)
(br 96
(pk 5 20 0x3c5edd51d55d51a6e713999cf7a062b2db2d6613cf7a8f1f592434063c9216af)
(br 105
(pk 7 30 0xeb01c7d1d99cb6f11166b4ec675ad288aeab89a9469f6961e7b940c5bea5309d9b1ccac7151696c561f68de7a4aababd51b0d0e2bae51b550aacd037ab1c973721a22e9855555759b1d962fb8801d4859ec97)
(br 100
(pk 9 35 0x2a373a7ea3c8f23e27323c539a7652ce3cc995cd3732bcd5f2208c380e6ac164e59b1089e721d778edbe4f7a74d3e8d661e6f7a68eda7a6402fca5474a22c9ff486bbd730d3359e1573ad599f21957ca5b39ccaa0eb339d730e778c90dc47d21c4d5ab39dd27587539c68f3358867acc76fa86b3335353a85ae557522894acc7cab8fad18f394df48689cae2905812d17d528f54602aba3a7532b98fbf673a68cc8fa2bbec043e712d0cbad7887f954773aa8c8fb338aae9b8a5ce655b2ef21c9c8faf2db50bedaaae7ce9d49ef0a9cef59f6b37532ad32d460b794cc867105d506321aaeaf61451ca70a38f40ad1a6e94ea712ccb3b5059a757f7de94231e9bbada31e73100e27bf07be255ea96a59d643721b1dcd552d8195e254bf50ca7cbacd44ea0ea727355c67cb8a06af1ccf3bf6e3e8ece77d809687c577aa9966d1abd1e0b0f23c0457298075aaae7c85995496854bbd5eb3c7)
(pk 9 32 0x25fb6ebbeabd941d3aba681944e725994156b1c45f2f15fbf43286cc8470f503a065a912d45abe1c32e61fffd874a75a3d722dd3a7569e1b8c07ad3b474347605bee51f1d4965f51b9af62bf1b35a73f6357d4d5e243fc9f2e6750f85955f2f13a92ce60540cae02331eadf55705a6a5de57ad39bc4ca3c96f9fb3e408956a6386bac513b00e059ed91f1a274a428d89601c76bea1bab0cad0faae7380d98eb963ed2396cb5b327e03065f61a0f7e4736734fe23b189ab41a1a05fd4fc070ec447cfe88a437db01074779422fb7670e4348722c72b9940d5e75cf169cd55f602aba6a86807f5076579faaf55dab1ee5aae84b73fda700fd977be496cb4d444fb2dffd2d8b5ca8d211c89573b0885e78765718a1b1e0fa06acaaad0ae7b16e2fac3bf0d8f4695be5a4bb321a5bea0096c8abe53b09fe9f8ecc41ec34bbdf24b4787dd67b7db9865c17fb558eaf3f50dcf27ef6012b9fa44aacb4d5eb665a038ca44e6325b977abce71dabe1dffc2382c03b090f3f317490e43e55b7593f5a8f17fab2db312c0a330dc65f)))))))))))
(br 125
(br 143
(br 133
(pk 9 30 0x1cefca2d6a5b3983df65b81eff3e49d41b8ff9a84dd40f5de73a79de222478084ca721ea8ba453da81df441e8103ff2161e79bba69fe5144ec9b938edcd66b577d1b55de88fe59eac3e022709c798d6cb5fdba6ec7fd320ecf9ca56b32d89dfb71145c68cbe273bb23d8dc419ee380e51d8511d99f923b0d31cf98ae2757fb40512fdb0332d76513983a9f94e3ce6ddf68d02ae53774a362b89c9248ecb60f7f6f5e26b1ef91da91e31e0afc4a58f953513b18ec45960f1703e0421a565b017346c0b7a2c7f116d487f2acc028db29487c64ec0f4b6a21f1db1c7cd8da722291d828a21e1cc451a5665b0793d0fbbefb638ca3c36054d265f16726211c32974a638b83b721564ffb5788f38fed594816672a1a3b25c2e9fc923cae7ca3c9cbe4fc4dd2193e5cda363a6e5b38bedda2fb2c04a55ffd04cad2abccb8315c07)
(br 112
(pk 8 23 0x7d99786839290df6d6d3a8985b923b15bf6ae57def4d53fca497df3a0fadb5e5b609f6c7a43557120f1fb5f8c3793212c715ce3e24912191320595ce2e9b1becc7fab30cf69fb062707d283f5e3d1013cc2d8c531c66074c98de6788f96d6674514f1634546d039a74a44b6810f3c13c548335b74c79d8d14cee908c04561f0cfc567f612132957d9a190b5c92ec6af2e5421474a3a8f41e97ddb0d8f)
(br 119
(pk 5 11 0x13417387d6a81ada45760b15be422e659c9)
(br 106
(pk 9 26 0x47a2f1c06e01c3b2de1809fe7313d056421f7db2d37de74e3b940bbb1fe92520b0ac0ad15d89de29a2880bcc8ec34039907a6339abc2d8f54aae0f6344ea25f8ec098ef116d8de2271ed7c630d2fa15afc88a27311631fff4bf2718c3463daa1a3b7887a3e28b6e436b21dc5858a28d8845aa4df4a4db9feb724d997e0397c0d81e82d97d0864c4f37f83d455e01c471cc1ef100e4bcdce9a6e81c11485ff141419c58d033cc330d068b2e2b3f40759f480389c81910cabfc5660f2b85b00c65fe86947a3610c3b414347a3e6fa28ecb1d8079a91f9c9901babcdba359c73638c773bf0e4c7afe29050cfde638d80d46b460f4957932d43bb302c070c93a6ae974cffbed9115c4bb468d5dcdc819960247c4cb1e7e31e2d6fc3e1dffd218f9988463d3501a7fb460fbe83b0b00e833174ba68f00d66a0dc571473cd7686b8a3ac60cd390f503730a25b1d89c2ebc5109e3d675189b80e4dd7780a36a8c9c5)
(br 105
(pk 5 14 0x396c76f111654dc164132c333a0c5646c563)
(br 92
(pk 7 28 0x7c848fe5b57bc404445755c16418948b569a934f300e25d381e97e1aa594456d338077db3ab2152cd73a9fb4ef159bed6af94d58f1c1e243654690174c663fa54d5e2be98c7a0f15d8e567cb2bde69c255e052db0cce3f83de29a8adf63e07b891e75659c416b74dc74403bfeca023b0588b1d1b8abb)
(pk 9 35 0xca7483d124bfa1e7223f98e71b01a72db4e9f13e551beda1a0e8ae9aa090df146c44263cd39079551cec091f7ead551d951e0ce5f103a2fd8eb795f3f623e7ee9847075a7b6804ae658200eb37e8ecb686a510de9944890d117881a16cd5911e94e8201c5b4a86a6a419fbedb997c2de6e73566ec41f928b2a36ab8659548656de207cb6256d01347f6abafc0e94e573b1e0cc79391ec700f1412763295a288ffd2becb054e4127527547f259fedc1e59807744869d9cf18c62b731e69bf8b46821f5da070115ca406912622649728a7eaf934ce8680722ffcde406aa3012daae9b87c79c7f7daec1eb502b2c11265bf122b983e761ddb48f833e6bd037100a1e97c32c73b40e17d294e673e423e2515469b9d49b9d3790eca2f13ab98ce419de58764b0307ca51682fd5a92e8302fb1f6cba18ec26048d53f09f899cf79e20aaf3ad867198c3afa29bb9d8f7d8ae01d7e4d24845706d5f77c664d7fd3f65f90eecc043ed19584d1f767cb1ada1f2db9d39a6ecb94e05057e2fd5b4a27368d76397d9fc1173a9f8df59b1a98a1a6486b98b78e1647c5e6edf7b2efb8a77c7f2da2aedfa1faf0b)))))))
(br 157
(br 151
(pk 8 29 0xfb7c942ef92beda37571f2edaba6836bf4dd3f27802b751b9d4d4a74680fc3c0f5b5a92ed1b1ce8a7bf4512b067a49791a378c3e5d276298c5bed028adff0b21a2d83efce8a4602328d8ac3e138a2e04ee99c561f55fece2ed05a2dd8c6ed0115ebce453ce8d8d9d68c3cee23bf76ec9e469c702f9d15912ec2317d4288ca7ef57fd1abb86b184c2c5f5fad4480b0fc236ace701a36756cde5235a8f38aea8e745575f8093dea16fa4a24486dd024ba79d37059d5ab5b3ed5746d473dba0cfbb565bd40b229a8690a245238d205fcbb51b5203d2329014fce7ca5b45eb)
(pk 9 30 0x21a1e0eee80a12ad417e4edc77d80a4f63dd0156c4b23ca172e9572fd573b2a31fa6f956fabf96c164cab958b6d5a1a7b2848847d44f838c0fbe99453e3ba64f46bb50381664044d7d50c5673a0c904a028fd232ef4925d6a827b0371a4dcaf5c63d9053c9a717d88a87ff0139c26f55b0072b5f41f1b1a69e30bbb4450d2573a2d9d975dab5ffa0746ce71fff982a18aff43382eedd848241f961f23b96d1b0a3b48efb600eaf38ed042fb4ff4d5f23e6c663cd4fc244100e7e8f445a348c760581a36756d8c322e9f8b7844a4d6386be6e8cf58c5701af95dd5c65896fe6e2bc6996a3976e2059971f3a0645c05a301aa8e16cb8729a8ae8e96e8db9d36eb5093fdf6c3d38e9c86fa89aabaeb561e00ff65381ec2739ea3e9f8fdc60bca655b3d4a725925fa88b6445080944069d8b3a9a0c94e229b2313a2747cb64d27a91a692f27de6fc349c52ea9))
(br 185
(pk 9 32 0x3ec2ec365ae45f28bd4b681803a2c957eeb736557c2efb62fbec01dd878fa15ad8eac3b503eae4371c8682a49d7ea90c0faf16f56ed3b6a3ba6d31f32efab2b9d2207be4ebba2b09faa06d595cba7fd757e221f088908c6ab257f6a072ec92efa8fb15519ea570b35622eb520bb2a06fd6ac4416aba4a787e275946274f0dd6e97eabe333299d3a956f896066537c5f0485c1eea9f9346257820ca424a5e572be6af83dd327b77900a1f751abb132fff4f1eb0f84c96da19252bee97cbf819342dada65ab578be8d283074e74693d03cfc711e29d0b54613fb579fe5b40d72ba09dd0f3c5755e9ab5177eeecab82b9d2ae788b97d1a2d82e75f15273a15e54f868ff61b0a0526afd5930f9d20cae43498cb2c86dded09a651d1fc3e0f20f1da74696e28455b57b2935ce8be94a609a373a0b9e75aaeaa381706052940e4f3a8be68eda440ae1b747f5b49e8d61fac79ff2bc3d0690c5681aa396ca43f3b)
(br 163
(pk 0 0 0x0)
(br 73
(pk 7 21 0x3f1bf6560b40e275169d7650976e59c1f4d768ed1fb5419d42863fc40f2f80b2767a7580e7da91d75e0b297ea4681db40793f50cc922bd4a4488f320a1267987af58f02ad45f1217dc43f0b9ed2575d3230d)
(br 119
(pk 7 23 0x2675c789c991d0f5d52196c0793fb3e6bc4b6a4b96b7616c1f76c714d392e8a16f1099143e361a521f0fb919ced182d431f40b272da34afaaf07afc9807122e8161a5ba29b769cba4cb58d1165c91f64d1486c97329c0147e1a5f)
(br 179
(pk 9 24 0x174c29efd65ad4ba5f3da6e92058be9bb2d2ef1192900a3d18fe5235d292796c9b2de2149476374d72af2dda7118537e819297c1eafc6584334a2e17e2f5e978f3adccaf0593dbbcb69bf56a8d8073991f6d1f4f6923e19bb017fab9250f9ed5e28ebb2edfa0f498fb74ba238a2a30ac9d6d46b0da717c7a8a15a289ea2a6a31e907ea1c6455b0ad34c6a245159d24eb576ae96c5f5b7ef1e639a848987ff320980e053d8be926348cf692bbc975b56ac84de5a746fd85600e7581c5c0afbe8d4ff189917ed7681d7d3987e9ae3851639371a79ff05f35f64f0fc7ca463a34eb0519ef88feb6aec27a72b294fd3ba7f15b43d0ac065b03576eb53f334205768df269f7a88be78a9134b6934fcde49717fec91dd324fc31c27f1f8f07cb58b5e639ccc72304df91f83fa196c4e507eb2b01d48f1aece681cde40aebfb03fc7af0f863d463f09aef4f07ebb7b31ae93c212758eed1656a509db1aa2398155eba5f09803aa3eb13a3d17da763bb4645c5b8a1f0d)
(br 87
(pk 8 26 0x3f7d105826463af5c79d30300f0d21a79d8eaf1f52499ec5f39813f97db3aad5df3d8c8f7d6bb0f0ae4bf51b1f6e85f095277c645f63318fcba565d8197646eb74c4e2ec35cd2403ad848da726eb291df525f0591e4f0d00e7b14b9a48f800e4e0f2603461b9afb6538e743d8ebc0fab91e270596cdde3e8bee75fa48bb2c01c1369e1a324d6394ecb5fc79ec261648df28d95e77b06d6ac706945afee84605c68fa4bc503d230b92326478fb2c86d788f869fd7e8da0648e2948fa6f85b3a4b6bb1e1f57f74c6ce8f3abc3f0747f2e87b1cbaf6049391a49745bfbd4c368607c3d0368d8d5705bed948e71a53b2c2705494f)
(pk 9 27 0x7505c7930c8b80d23e6e6f2c75a84fff279ecc7da27415255e5a8781e49b519ba2d43dfa3f88bac0704e167441d46b1d232783c7c3fe44e2198f3a61e1f75935a9bced38f628767fe461f8487d242e4fab81607dd450980e0d174c01ed56c01929140fba1e87c642e4ba757c1f19138143d5d8bbc5c169d379c4c3448d3a9cd44c6ab964270ad732341b560b3a9be73a73af04f4ee75e28d1387e055d9d7f6e22d7c13dd2daec9d1ffa60b1262f587c451afd188b80e1ce93d387a8d5daf984219e9305dd1beaf0295e2e274344598f0398fb691e5d273fe1e05a50f88abe5146dae69d35d818cd1957dd68d6a5d9b85c909d5e22dc52edc83c711f0ace913bac7fc63f03c27af4f40c4522ed5d3897782bf13fd740aa8e16e74272f84ff2bb22c8d431fcd1ad8d3ddb5123a0f571d741d8e1e788f8c778914fc7f079149d230fbe40b90d76fdb8beb5120c8bdb4ab88aec3e9e0f3f593cb75f1f5181e8902bb4a8cc93d755e2fa9)))))))))
(br 160
(br 157
(pk 9 27 0xc84d3c86bf43f57f3953f32ad929244c8687a788994ed0628958a29a2efeb248a85327ff02c1b2dc9a154fcab788ad8eff94526e419924fd3e364913ba497bc6657387c02808bf0d2509a987c9aab89658ea5d12295d05bbed1bac98021ee71cf1b1fc538ca72ea79ec5d059229aacbb962ffa8314e80b40e041b2568ef54901c9816316502c6319b9db6145b1199c23b4727bda0080fd209b112310340f4f06407170a84e7e32ba4ce1193a4f199c49603c193f2d87a8693a4a01fd1fd96508541beb004e23306c2a9fa1a269bb1284232ae9eaaf51f21aa274a6c502695f61363c74f7887c512f2057a224e226c522b34eccaa72eb468aed55ca7172ac5f02d740a1776aae62738c40bec4dc6efb2991fa3b511d30a277d2ababce74da83a4fc6f47289e3f959dffb09aaea72f44e8bbe2ec739c047e29eb8f)
(br 101
(br 139
(pk 8 23 0x10d3b62f8460f8292636fbd031bea0ef91e681a0726be5ff22491557988752b150c7d1fd03b214912a78ea1b2e828945ca180e0ab7913c7cbaed632687e283f0d03eebf784b758f4e0f49294be7d94abc9f934d3ba8be81cfa7ef88fe1f98f8c3e7db1bf66a0fe6e25224d6499ca1fb6a564b974c90daf1e6eda07452727e2b279435b1fc5b1fb5617fd5e2b68942a050c70c074fcb62fe353)
(pk 9 29 0x13d94139495be4a6a0e0d2a7248403bf63622730ae6a3f07e76650aad83f3e4761ee517d8e22fbc5b1da90b9560fd2f560fe3f15956f671c6ff82c236d0f97686021fc69e1a3345a0713b97f42b7da869a435880aba2a137ac56f626a585c8b29b280e268ac6662514349d5d2bd2c01c5caf0b43731c9b4e435d40a9e16d3c4f0b3da53a646ff6da1302ebdd350739bd119637c890f07c4eeb3dad41f558256c9e3fee72ddd21b9d5452426131f25d79cc052ffa895259a02d5abd164b82d8eff87c2d9112b693cab76c0c4d00e2da78ae3e83df6c2276eb08d1607b13ed888c935590074b3d8583386737c8555940df67b25b1e525c223d13a6382c970e4072683540c0f114a3103496618c3b526832de50078bba03d8cb775ab27a06121f868e9ffc9c90c46a4cefe3d1945bfe62586889bf6c5bcd30080786e26bdb851d2e3106c3dbef681edbc5))
(br 178
(br 59
(br 206
(pk 7 18 0xac263cff84da34f0fe3f0f1ec2c8f521f13fd4526748fd607a98a665eb297aada121581ba40c3395ff3cd8ca66776e14c2795da4b36e8af502a766914c5692afe9a4e8906a5a32f267770c9fec6530904fa83fcc4a41da3261e7aa589d0504c0cf5777501e9ee93ff947f003caee1f01d96e91a9d4ff5b4c31f9484fd1642de7164e63bf990f8adf24b1cbed033b87ba7)
(br 106
(pk 6 16 0x271e6274145b51771443c53484f60e62a9019583c4c041d0f9446f29e00facf6fbf2a062f856054900e1f7fcf627b69db)
(pk 9 28 0xcab5328939d780bac1e87ada01a0f1f9dceda842b6380c91dedea920fd5e7b637a9dc0691ab4e5ba497c8ee68049073d1c7940bc8e710f84c49ed370594b46775132c91d49c9918eb77adc8647fd9a73b2be4e22fadb1e7b91c9e3909e2794516533f63b83926b4eeb66994069bbec9c53182f9d64723c48ad4276e060cb293d72c3452676cb928e6680e00dea7705949294c3dd383d4b994beac81ea84b6ff80717c5cdbdd05cb699c84655165c9a0a39aaf26996ae1ca4aed7f1dbd395fccbfe652768dea8aeb261087517fbc5100dc9421ca69084034b925b7798afafe81c04b66313527501afb6383b262fbec1eb540d575787ca602252419cd2723c938c4e9e0f575ec0fb68338efb5793c123d8a3ec5f52c71382cea81be5143e4f777f85ba8450c915c069c5e2737dae87a2fad403136694c8a4f5d09e3bcc3909faa582b12530f8ca7e1082b277fc9e4b40dd6f5010f867298c3d422e93db479977287aee76c46a2f9ef31f2e00e1e3d4993c3917c8d4a63a3fd3506afa3423d31c9e0f294b18f283d4c73bb60305)))
(br 73
(pk 8 21 0x1fa4e4d0ad038a71d447f3f7ac3b24ae9389bd4033a2eb39ceda84271f0c8a61e927edd75ae4fdd39cec463140fbf572c4eb1cd8dd78a0c56d581e9e523358f4915fb0387e04093f4fe5202f529bac01934564e7de3e7dfa7afe8a02ae58bccf90ac2405d7743fdf0ae065d04e56ef8be77c352e8c934eda53c71edad58f317c486d44826b5123e7acd43b13c0e09273cdf2524ceab69cef445f759c4055e161900dd40eb57d83dd6ef9ce27291f8ba053b771a3269e0be732b73acb948df01a0b3b605ed09dd60201ba774193cabf6c58f)
(br 87
(pk 8 25 0x2e9919afac3ba2e819db05bb4b7f7be73ccbc8eaba2a018bc8069a00c0723b722840b052f8ea01e7e267893d74ee25ef816240524bae639c3f3be389f03977d403174618f6b1c5f13e07290fd0331c83031e5def81f944ab6290f89c515b77207ea5b4edbc52396c21317de510bbcdbc994322f6cca357a814c84944a0a5ba3d2d3a18a5ffc8b7d3becb0320c03bbeed40c7f2dbfeed8b765753d4be79f58f37a22df1c3e1f82d0394a4b29dd9087ba7)
(br 114
(pk 0 0 0x0)
(br 80
(pk 8 32 0x564f7e8e3b5ec729789cd15d686e083ad1492637d7d40c4e84c0776cd09dfc722cb2e3c8ff00ddf139ff7bca4ee3dea676c4b0dd030f8ee64140789dd19300c768ebbe5b4789d03121319758f405fbc50d3aea7de32f31d475ba5281bbef139a493a04bd46632a1a4adaff3389cebf90dc7a3aae7460f5bc90dd15ddf7a88271fbd8ea47bd13b99773456318c494dff29baa22c87af9c128a1533d1cd8c263d6d7589c1e65da121b9e46663dca7494038b8030ee02890192bef47a29441580d4328bcc927325173d82eb78e8c5db0f4394b3bfa0d30fe71dde684fcc4e5031574e82ca4c84ed124e42cb8f2fbcf33a87ba7)
(pk 9 29 0xf44c89e8fd8e4b085f38b20201ad51525da4aca2777c7f389f2ee334780babb4ed8a92f9cdb915dfc394b0c779d6ac63d0c80cf78057cd453a28a280394275ba3fc7e9a78e9c4b7223cac0b0f1fc4e275282e96034a6eb7e87d736d0034d36e7687250ad53ab93add4169e07a7500e2e0f63ad48f7f87225ea2dc4b8e995147f9877fb90faf5073ab13cc9abc8f9bba71e475c55aa6ab68499120ec4e2ce4793b675789ce925b63d19d6b687e123915f949cba91c06fa8b64f3a7469205faf7c2e848789c763ce4a4b7cbc43bc6e76bc9ab8879e6e7387c39492d51df5afe4c09b5048fcec37259363ab26dc0685aae1f9ce1f09e502efa9b9c52493da637703c4d8c944a9a25c74ea50c79de39524e21589d0bb6827d42b4977ba1dc251ec6ed5651a934f300c4c959c9905))))))
(br 185
(pk 9 29 0x5b3cddf3109701c2b171fc3c9a05772942b3cedf60e4d1fdab827ea0bd7ac3f85dab8d9eaa28191b007fbca4175a06baca2b639056e480512d5a062b63bb5e292eb651516c7da6e53a82d06558be32cd78a7e79bae3c325dca5cb2ad83d5ec506ae5a36ac66b11fdd2d5890c8f9ff9f8324c17d67bdeacb84d6e4b9752c0f84ccd8bed3f1fdd2d595d9607d3feb011fff343ccd5b31f56124f15c5c6509e1b16ac17da0393f2d9e615199460c8300e5b137ac90bbffeb0946d25f2af7a8ae8ff18a0a8e62681b561344c3fe29f9cc968340e3d2479a07da41e58a75158145f2aca4ec8f0f3a3df61528dd1ffba151fca2253f0be15f540d26da669ab37794219cae6b7d0665c330ed4731740c325f73a4f75bec7e10385d77370a516194c81bcddf22c5a3600e8d8f8f5129a40c559412949e08eda1f91)
(br 87
(pk 9 30 0x2f3944b3f26a061f68da71fd6d7fc3fada4e788cbb4573e49e298dec834787d162b5b23cf7d66553023ba9281a2d8e05125b417821ef503d434587af963b2ceaf1291f4034c346d4d8e8fed047250f05a7e9e5de02e68ef24531e9fc2789e57fd163ebac1f370a6ee0f7fcea8fb6805e8516c77309a6e3340d3f25b2155d961e846cd129dedb74319fd371191a9db65badfa0f7c9903ce69b9969ef67fc2a9f93fba1e8fa1fe3ca61f40c49fa8da063ce4f5df509d3ac9a51be333a9daf30d40ff8e88de6659fae425eaa2007cb06003fce57a92ca29fa060d2f15ab1928b519ed7b27a2c24278e3eb4f145313c036e82dda01aee65c58229c863b8f483df639ff8f5c8fa2bd3c4f771305ae98f723312bd87b9453a88eb3f1762834cd77d8e330f49fe52532c2ebe9e65149086b92e7353f1447ac47757a3ce6d3a9dea32ebd3c65a4bad296c23789d4a2de765ce60b4fce21eb352d034b81ea9854a29f949a757bbbc47d26bef029f24e925b3d8bea1a063f)
(pk 9 34 0xa12c7e9a8ae1f4dd047d31c938adb3f2d56d46ca708e81c1a98806924a1f25bba2944f626f24f68f3a9e37429fbfa36b683d875e2e298b705560289c8ea5f513fba8f4d57d25ada0bd78883f1c4a170b0ffc37314a5596c441fe504a8dc8a2ca4a39d1b0a71b77d891b51091df4ba31d817ff4e87508e6f8ad8533a272c1c7f986d68812ff30196dd6224c4eb423187e0a7ac7bd44e829a98bfeeb05a0c1405a7271ba10ddef06c145738fdb1d55f6d638b6aac5c174911d141f770e475539ec1183f05321720b742e9211ca768445dd3c8120a77cb85c98d7fb7da3342321abb51131afe5e4d0836538ca8a3601bfe4aeb2625965e60c88c4d04b7dfaca9d00c9572684a74525889996d31911f4ea5b6398f148b3b09bbbac2bca7b81809ffe53312de156f932f21e8066509a52f2b7ca61378dd0f496832dcfcab5a218a7568bef3b601b42198b08b292956b6bef7988a3b91fe37504ff3894e641e2299c63cb2ede75f572f50f4962331ddfd86bebae9c3ba57a89d1fb1d24ea019ed14a217cb))))))
(br 110
(br 195
(br 123
(br 112
(pk 7 23 0x16c22ca4afb6538d3e6947c58f7e4e9cc5757c7bd159b2d06e9a6e2bbb55e92737ea470e61bfff63c72cfc87673b5e6118243938f35a3cd7e020163f7c0de550d7d0b24c0294234fc0dd980e669f7a893d5f5da5b00f0d)
(pk 9 38 0x239a53a08070878f3cc03bfed5bf451d3f3b7dea198ba6ca27539410590e2700e3e51111c58ef159848a96601d950e3e8af3704df48f7308d74eeb86931d64ebc635de3ad65812f113646c75f8fa4c23fb16c0396e86a070af7d651fd518a3a0acc437c63c12f7813347be1b24577b7f974287268559cbf6ea0dccba8d6a5b0af24fb7716f377de5a869e6616fc673e2799471cdc6ed908b286e79eb465a366fb2d643f6c3d618ca2be5b21199f23d4372d3cd0d07386f789b59196c49e8541b08d7e773cd5e732d1f52e654959b1899cdfe3eeecb44ec6f10a9ef3cd0d7b26e77651115cf665d996a1aa21c6bca0dd5f25f65dbd95f5732b9c7401c01c0359a4836510a969372d1d3b8577318e8cb691a1efbda08c9d0eb3db46dab377b47cd77c331d8456c0df89d91805df33a69dc758ae500d47151f6fd8b6cb43369cfc1579802b33b08f7d3f3bbedc423ff0d1ccdff7eed36266886f7e2a6383994b7d30f6dff2749b04224e34f1e7bc66271beca4d868050425a76ac391d935d36563966fb7fcf6d3f434944e0395191b01d6dd))
(br 133
(br 185
(pk 6 22 0x2fdccf33388689ef290f88563e9534c5e534b4ba23867f10ec7acca62243fe8071871f1b19c17d62ae762a91d247d)
(pk 9 37 0x26ecb8e7bccbf2cb48c45a3bd1388957e5e49a01a8b0c73a8e3e8b58f67337c43b77d96472ea3ce2f97892afcef25d63f674ca6586c0e2d6ef0e6b4447d2d72bb80f736582c032b8ebb4c0f2a373af1e7fa18c3595ec518d8b586a2c7f48cb55a225340eca21a2291ddf3d4dd5e1f153472e9ef280e28886e6dd5b16de201d1b3da91ab3b3d9bbda393d00e3e96d23270b6af0ac34e25387c5746cb5577cc93adda73088281634f9a4d8639f6807869f3a38e6f676b890d92fd249cda3168290d3bc899dbdf623a87acdf123e362d26886d460da8b4ea48f3d995dafd7889b3450a8c36bce0ec1426d3ba178bb45f4dfe4f6922a3b8ca9d25eb1d63ebf18512462977e3cf79452b719a70f76afacb63aeccb26cc2b78a6af440a7bcbbd377685da399549b9eeace239c8c52b457148349c4e88acce1f09aae3fdcd860517cec0d27bc56b60be9c31d7f289350d284a70b9483d6fe153ccec57e23b7e45aa6d4d39e893270ea4cff4fd357edca71cdc42e8d43b26c8cb5be9232b9f3378f5d994a5ab1387ce25b06883de2744c67601a6e2bd783d1315d230b8fef9c70073cf4cf2c5116e515c987))
(br 113
(pk 4 9 0x46d681f0d29653f7ec44e2b363)
(br 117
(pk 8 19 0x16b347386a47748685975076996e7e8f975495eba82048694aefc8a366598521f82b348c566f3fa598a91a9ef21a2ee9c388841f97dbaa1d8e732dc61121d0d5b08b7f379f1bc5074e9b88ad4167315d04d3815df3a8f6c3d4fe1ad189be315d4e4050b4143454f45f2c71dd7931cc4ec356652ac82c3d23517fec28ace1ac4868ecc61e9344ee663af15df61349b185ad292d5de31f107a865b39c5bfb413be63ff08df8b486f7c9c57188ec0a2bbd12db348ee8a5660b2d31cb076e60b34e7eddd61a622fc2ecc27fb08c12d178f)
(br 185
(pk 5 15 0xeff1f0d1eda4662437fe0bc95c7e53cf7ace61d9ccaed5968077e889e7b1b)
(br 157
(pk 4 9 0x657bf4ed5c7bedd31454a4bb45f)
(pk 9 31 0xf18f08c341d00e9aa361d616b521bda0eb4e6d35a3b369d47ca5b3891e3b78a9c9d1564fb92a8f2473e396de21f31dd46fb299d1868c79ab4715a3ce8b47d315f0d19ead90dc73a2d1ba60efa276c8d047dba0075a28fd930b6bd76712ec8c4dff60e8f1f4e88ec3edac6c8f16a4d795c5a3e2205bb504e22b8b72e6eee02e1a1e47abc9cd396abfb34957e0da7e6291b280746dd341ab8270792bfe2ba6a01e1bf21e615938364abf28997fe01a094ccb5e5b337ed23ba0f4ddcc3a20d61a16e0d1e18e53eeea0c46434b71a401d24b69beacff965dc2dbb965afca9106175a2bc381461ceb86a7e78bde5b21a2a737ccd477e9aaf95a3639c504294925ddd519450d3b454a8e163be38be753efadf35e227d843a6bfd451d48d594d40af90511ea6a97893a7c97c874b90f3f75a08a3eef1dc5f75a351fe46aeb199293abf7bbde24be727569c291f2ea76bf1fde2918ac1d69c4ee9c3a6efb68c987c937345044ee9bf6f0e0b2d7bc5a463f198ef92682d594d23074eec729875d1cc9d371c6ae630b1d4c6ef5e4350ff78ed8f296229ac8e671579dd761705bde66f88bea1afa3e83c47c3a46be854f350cc4977c9cc4e0ffb21a5703edacbfd)))))))
(br 185
(br 101
(pk 6 24 0x6500ebb4fd16cd63b4e00f838ba1e07e540f0d3a6b5ab09d4721a0af4d6c5bbf0e27ccffd4715dda4d2269c7e283cf76da45d795e2e90d24a43f)
(br 123
(pk 9 26 0x25f13991e86934fdd309f593f4d09d4723fed90d8334f6a668590b01c01d0fce9ce8efb4868ec3ea8d5e5168cf34748fc75aba6edc323cf10bfb3cf43b2d854a24d253b63cff0b66e583ec378a0cf93d1fbed0075b1ff284d68efa3c91d6cf3879fb5ceb29e7b1b09f3441e8f91b1522388470765b9671ed3de22b53b56eec138688a1d51d5757ab2e688f98a3a3aa8d96bb0f4fb735bee98905ced113b5a778aecff398f85c91237596fb2e3c17a720bad8763fe27de11cb743726a0d60e9f89a3dce91e44d3c342c110b5d89b3248496c23869f85cb608837342396f99bf4393148d9422cb66eb74c2bc583c15efc9d33988edff4a11a8e25ac9d7f619c13a73f066f14ea0db4cb6157fd0dd51b2c34675be9183d66eb7fc94efc3534b476f589bf4c1e1a4d45b1c3db224a03dd)
(pk 9 34 0x2b8f15b1fcde7ab69ceffb560fd683d9679cea69fd8f9aae91dd0bbcabe1dd6ac3e5b2d1fd078e789747efb3a236747f346c3f6a0fc76af382cb6831f307ad5e273b0df691e8c3f3f08e48523268348feefba6da60f46dd61540ef3d7fd8673b89e7a1bcbeedab55de502c15ff07a0cb7fb71d65b3c50d2560dd6a4d48dab39dd683ca2b074cd7346c1e39ad68eebefd11cc3a8065650d6bc56f8fe6f23f2a355cf38e8858e7da0f54739c55eeda855f6c379ea0caf1e05aa2170adbe91c5f54673250ed0df133a0c5bab1f4e896dff00e8d94ee87ebc0b22b30777494bbce893f5b46d5e658685c7f75acd495e240ed95da1677eae91c24abc8647f4d51b56ffb46437ec039d129dd46cb7115987ca55ff21761b6d57a8691d03977fe09b3188aa465deb5be4356d41c01c7d06d5a3639a9b2888faf129fd0b7e3d20e91c0b2d63d1b0b99d06e9a979e827f4fd0523fc4cafdc77a2e607ac72ef2973a177a25b7348e11dfa0bab9c5f646ebdf27cd99f23e22155b61cba4b042be1c2a176385b46ab8bfd59fc7d1d87c870a95a363f982b1fad0938be5f68348dd6b6c9)))
(br 190
(br 133
(pk 8 30 0xaf07568987afb611c9e988fe9ac3be4ea5b0693a265fd15cb546927a673a25b0697ea997db321fc4d59f259a6aa4f9fdca4f429132dcab65796a36f7e314eb35f977a2dfb73ef2ef87d437e8557d388ae4f50d43be4ecf916e508ed1c9e9df9217270074b7d4e33abf72cd4e8b1c3e67069788ae3f96d7d1dabfac139d84eb5fa4f4b5398762a4f56c77eb57be537ba0f9582f94e2b02c3b35ab4dcc5d673aaeb50ef29a35a2d733371c8703a0d2b476bb5f54951b29d160dde22b2ddd081ca568ed7ee65716b74545ae51dd983d63be7a62d90e76e20ee733b7cc387d6b5e7c8fe5d3b2d278f14abdec3b3e8a6271dbacee5a0516b25351cd6d8d1b48e7efc85b8701bd3aa3e35da9135c6f62bfd13bca21f56f9c295e9b9f473ba0f95d5)
(br 139
(pk 9 25 0x4d43ee72c71d89c1d0abaf282b868a3e30dcd398a3ad44dfb7a3a1a4363445b1ef15abedafeb21cf4707b357fd896a928f3ab37eccd7db395ebb3dbbc4cda72fb6750f521a3c543e6928e9c5a72d4ff49cdc71f6e876921da98d95e8f24da9778fe8d91ee24344e823f9cee669f1d0396e9b88fbaa47d2b91e7dbaf41337ef14efb723dd63b410b7892e750a811d7fda6e291e91ee88acafc70edc7198df69b96ce88acea16ea37d8ee3cb71f4625700ebf1f71e5a2a4c13bff0d4dc4b1e267d8afe8535e5b1fde8877ce9ef1371dd797d832d9370b3de7192f1668513885abcf78f9cd40dba9958d43b8f33d74df63f9c47cc99ccafc715c560ee3ff49297873ec5665fd6687dff9771ce89069300b749d0e9b8cd7e96f2a471fcea4bbace88ad258e7bce38ea9f6868ac7d1da4afdf6c16f11300e2c94e4350ea4b74dc5cb5146bc7c92bb5782cc74870ef12bf87aef898161dcad19c427ba43feaa331fec13fed509dd11695c5b1e69c03c340d27665553ec5)
(pk 9 31 0x15598a1a761a0a9d8fa5b14a459be79d57a940e0ebc718be9b87625d334e1275789ceb65aa9914ae451f3e71c122a1db98162e1da2b8966565b0e04a2bacb4e6ca164e63438be63292bc496da3d5917febb0a8ae730ff89522ffd87dd65a3e8ae090d18857870064d525b0690ac4e0586abc5a5f125f7f6e8ae98874344a50a9143f66974f1bec0a4d2717fe482157d82d17a30b54e8df292526757edc9a2ff898c5ab6ef8ad7eff92bf71c5114c36ccf1eb3d177dfaf9ca43515c4b31e8bfe1d9a4d69c4cfbc9d42a1f55d5e738a29dc794e4241f74c577c83e24ea450b38aa322e393336b2455a0989af1390f370b9cea8744771e00f0429288547f26ba63b8f5a578bdb402dd38a3ead51bcd7dabc7914717d6d02aecff2cf1c91156944762755434e21559b1bd81dc343b5deeb8f3ed681afc82bd0a86627dc11f5fa39ba22d60c90571e0ee3c961a9b834bbe92fb45bfe1520d78e8fc8fa57bef1dfa24825af6aa4915d23996a91f06eb253391f048f27788ecac80e69c03c36290d106dab4869d8fa01ca616c7e523fad25fa09e99ed1b55520be0986c7d9dd)))
(br 143
(pk 9 28 0x1a78f264baae73090ece89891e48c7c9a0f00eff98938a621f7d934e24d862f9cc9766c3413d3319df8afb29807b31f28a0b3b935f807007233718ddf7887c4d598966b477de4c5f69c7a23ce63329d5705889ddce937c8be01efa69e0812637104e3bedf79e609bf4dc63f973003c52c9dc9ada2f92ffa73a734531bbbfe7ec8cf12bba61f07adb1b090c798bfe82157e8f99ff11479374d375b7284e8078a1310c8a23ab213869150d1e8b38ae2730917d37aa2d71807051fa4c3e8b5e3363ddf7fd66415790d8f6689059a77716f291ecaaf69d7d3b146daa43285bbc911e3b6180746907be55eb30f85bf4574109310aa46b68af2c398ee3c869df91a865b111ffc439fcbc4acf90502efa0f44d6e436ec8d95d37638f451b2dc7a93294588f98f1511a47f1e74dcac767115cc72c7331af0f856f45a382cf962afaa15c91f882f45cd1b48eefbecfd52538249aa8e7941692117eb282efc931d1f7df836fd48c9d037ff4759692ca6211d0d57c517)
(br 157
(pk 7 28 0x18e53e43c039d13d8544718ed23093293544e2172fe8398fb45fbf47f54cb1b03c7d24a0f75d62d8a29abb77d1ebf0462a3f9da3e710799c5fc79dbad0d177da31260380381ee6dfb2a462f14059372bbe86b1d24a41ff6092b2990dff8b6c67440a522b29c1)
(pk 9 26 0x411c594b622629bba61d833bf8a68534934991f6d153ef9d0cb53938b465b8f4dd8f75f79a81c772b8a85974147745ed1971ebc0e80e1f6265b3cc5557055dc76ed1fd03bd18f289583e82e762b0c1e53b34a2451563fda434dcb7158488bd9e21ec07416196dfa2b22bb95ea62748c1ff62e2e85888a7fb1dfb40b248da29451ecae61dbd148cf9fd49639cc0aaf113de305f82ca4177525f4138907cc30b5d55ce609631e26b4f1499dc8a2e927b25cbad3e68c7b428f760514453631d05cf9622b1380e2e9dd8c7afb25cbf0d30c869ce9a87cef9a01ca48687d883f1b11e2a4d0fd46cb5799af663ca4356c3dc357eca1f2718a1b247e3d9e6fd1fdf60f2db289d62710ba6e522f8ca1e3f0b6c42c079dfaca24d0289efc7ef580e3b82c8b0d139ec8a7f1d85d3729ff886dd1dbe4f656158a24e6501df2221f2978db43de057ce545923109fca29c718536d32b12da6e651fbad0daf2283c4d5))))))
(br 105
(br 185
(pk 9 27 0x57c944f007b30aba682ed27f7e2dbcf48803a5c12b516eb3ad06be28acaf2be08fa2b1f10d3a416e8ae2db795faa93c4f01dd65bf74b611a345f00e4d2dc494568b52e55be42b1444494ce8201d435d8153c7c26095b418bea0fe63e626aa155b45aeceff6b9d39abdd62b32cb682b5158bed3915cd6951cb7030b1232500ebf22ba2948f56afbbe75c0e19b12d4acb3aba065daf13d68b7171b104cdba81cb7435da8b0f98665a7d785e2916b4565394ba01d0482b554ff29d1a8b2bce68b4f5fa36eb7682c970bb2fd916125a1f0babcec75ae975065b5aaecb75a86e5591baf23a4ba7a068286fa8ab4fd07e4bbd16a65d16d5e2f8e2d5742b6f8ade267b687e023da928544df63f1cc8a462af971d1516bb2462426ff0fe6ca91a9148b48c0d6d14fc8b6bc0771c3e52c35b44d764b85816b69bcba61fa06f9711344403a1a819e6bf159572fb460502f1d6d1329f6a090566ab87)
(br 190
(br 123
(pk 7 24 0x14ec75bb1ddcf305efd6677fac99b3743554c739a58b7c28fa41124684a79a7b53fd0331cc76343a9c6224638d4672b83f545b8693458f5264fbb10d4f7bcb50901af143aaafd9a9b951dd85d59459e574538b601dd82f852e5e665b516d3d16e0600fd64a3cd9c4b8d0797)
(br 109
(pk 8 29 0x5d8a50d4dc942a4b31ae4122a15ddbac2341ada7779e6aaec73d7194a6e9a995076b9a04ea7eab427b69769e5a92c49c4cd4d4ae09ab9eb7e6d300f7d046e6097fa2d8e5fbb8241b4d319dce704142df53fd563b61647406fd58d8e8b65250ff34c76dd724742ba58a9eb7e4d31bfc46d6c1015dc51c97af04e29c655c7977cb820e3be145757afcc45c4b0150d732f851f577c5382bf65b30960b398fca5941b4127adab50f98917cff3145abdeabffb)
(pk 9 32 0x31f5356871fa98987d1a42a4f5c93497250939aec4d2b104162c1ff896c13968fc4bbb07ee625cdcff0b7d44e872617cec01dc44f8243c5896bf7a8ed4adb1b0be162d7b3e5560f899ecf35b42427ea7ca7a1bb211e41fb6e2ddeac7cd09bfc3cc6853c6f53fcc6a5169bb1ce20b15d554e43be57f6643aad445a6339a6e3f5b4f64a2d894d59a6c6a86ed38982d04038b8a69aa9bc555f6ab897a70aca58fd16276a0fc5c2f85df6cd4b83f4845bb4c4beb0145f15036b73fcb50b412ac53ad5169e139be314e31adc39794690bbc51a01d544e8b4a5be3e0beb682cd7316a01d1a2655c3e389f061697dec836d20dde509d81ae4a2b684b289ee63b3390454f643718a68b39fdaa8128db287cb74de0c3b1c47719eca47e07ca7f50fce71a73a5b8b8a24a3b5b4db94ec68d92e150ff03653db1dd65597c5dadc2fa9c2ebc29cbe7340d1d638b228e7bc7969cf9714dca48d4f2d7d42fbfd76439e6afafc56c70be8ea8aac17cb8a24c29af63a34e2262b0501755315f71f345adf43f2dc942e8ea9cff1fe0a8d3ed6a5f02d6d525a89a78ab66dd8b6bb46a0d8c5f564b7295a86e577)))
(br 143
(pk 7 31 0x18d058696b52906d0365c2b0ff2d7d02fe43b859451d293be50ae34b622271e700e7307e16d1bed0d5782a2eb3291dd5f829625a9903c72f84758c5d968195b1f3438c0cc50d4dc1b0505e46b68442a0dacd07d4ca651dc577ca460b2dcc4a7138a186a6e976a677885d8e31a9e8eb69302c3f8b14973044844b5773100e124b966918ae7133a1a222f148a2b48c2503bb)
(pk 9 28 0x63cd6382c7f633b64844fe9ae5dcf612ba6768e91a0641eb7a903530fca25b56a4756beaf10150309d04c5d34d256cacb91d1778dd7582c63177aa5c5f0ac2e8d39dd6818fc135d0badacb2dd5ef17de51dbac4e1f2796bea2fbb82e7de3c709f8cee0b3dbad6d78f68a82b4f11297682c3f05523773995c53b2d6a5b31138a4578dd8685444d77ca253ba76d9098bacb60b95b621f26a8b211e5d6ee19f2e152d80731f5c50ad8c0acd81c34d39a7b512f14a68b4dce67b09fa96a793b4a7cbabd8e3374e28eeb578f2c329898b914487bcbdd8ca0b770bb1bd4be65051352b6381d50ba9eb6278a8febeb2df20b50d0d3d99c76bb0f84bac2677c9be3ca7680e3f996fced1511d74f2888ba1a3b0071f10d5b6716cc448bfbbeb8a1fcbb8e09954c8256c7b3))))
(br 100
(br 180
(br 117
(br 123
(pk 6 18 0x5fe9c590780acd233427b72de6af9bef3ed84bd38a3944a1cbdc90357b12fd7963530ac6a9a1dfc51dfe6bc88d5bb34ce0f7cb2fa763533734c593de268f4515b1e55f8682c85a0acc4407)
(pk 9 28 0x77f07cc3de8ba6af20702efba7f422a2fbc5b8689e836d0529ba5accb6aabf63fe8b351e957c39ff77d5f5b4f5afe51578f82f2524f7f9b461cdcbef59b4ebf29a1d89fad3b34835ee61ce1a7e8f9fa46464dd04964e7a99ae62b113f4afe637304f52b8cdb5578e6e969ddf8693acee85600df198ed41ff1937ee0afd0d818e9513b6f9d3f57d7cc50891a68ecb70ea1a0becf3b440f6202dca4718fdecd13504efe7cc3b1dea4d77c55f3942868591475b98cf20e4efadd8e9c4e934b5f565d8e3b02abc7c62c7029a766c342f342ace54e50551836f45f68d0e59a6799ef1f3f64d285377a82c3bc7246c7ba63c0ef46e487af1e40a11af3673723c8174619ac768cc406e9ee53705bbe057a8f277e0714719bd2a72f5209f305934794ebd157e3519a751ad416157da8abf862699aefe9d8e3b7d9861e052b91a40e74e28e591f3078c61aafb1a87a51730352d109d34f5016e42b872e769923d79ccce39aea069b0d4150854c6a1cbbe1f5c96f0a437ec68ef99e443746be75f0f205cd0835fc2396c1aa6920c399776d23b97983d4690518d30d14769d030e4577dbb916fed8891da71fdff5d26abe6702c35043e1b8bcabf98d99b4c560b1ce7ee9ad5663f96cfbc8989ce0fbf8f))
(br 109
(br 184
(pk 7 21 0x2cc010aacf0d0306c9d399a1ca670070e46822f30d30cf24745e5a786abce6021de1ada59fa9dd054201ca8e1afb2da871e0839b4f4740dd6aa39e463395cdfcfbc2972055a2c295acccb16bf863cac750cb33b5b576a100e2bbe62cf1aece6ef98f28071591a92c0b8d53f)
(br 174
(pk 5 11 0x3f4c463d61e07e51106c2861a4e5577413d5d3667584327c5)
(br 24
(pk 7 20 0x3e554e2d1a3d3733921c107e59b2ecaabf69b87906daab9dcfbc731dedcafbea2915f2775b40f291da6efb0fd3531e532f5734f14157701f878e9dcd32ee666dd8cd3e414e9fbc67db39892d7673618f4fb22e6814a4eebb5b)
(pk 9 28 0x21bbedd57aaae7de8d232a873f79951a93f2b95e2b8286386441c6ef31afeb68c6460abb625d52f221346fcc6fff38fcf2e0ab46a23cc379a3b8768ab6b4601239a710283f1ccdbb20d19d9b283c4e55e2b1be73f332a8a067bd1d0186ebb25866c7d38c33f48e8ac3745ca2b89c457772af9688865559828d3da28d4b39f8f2650a8357ebac15c37332d12725a2ed8ca66c55f4ff341105407283e3a0f4ae27336d9d07bf6a688fb701734d549e8cddfc51d7d3b6057340576fb4fee415620f4f279bb7efbf0548fb33ed996cda302e31678f0d5e20d983fd48aaf394727e59c11647cd5ef529b119b8d55dcfbd66276769a608b2a36af7ddab0c9f433d555671a455c665b33b2ccc7d27cfda4363aec79c51cc75543164ace67d8560ac1777a9ceda139dce6bf14718c520dfbf1328a6a8ec1eeb2a9150c4e1db1e3ce63f0e69eb68ec83143f029d3d15a9fa021e2b24722111515f8eb4e27b15b4b58a5e5e3d257dd6efb3514b5d3a7e4eff8c51a56c4b69c3d61cd30d))))
(br 184
(pk 8 26 0x1dce252af00e5b39a790dc1e1f92cb77c9cccbe9c5ff3a50ba4eeb377cf449e1fabf34ce7643412a3a0e28567ead392f0c7d84706d048f1ce1acca380726e1e5f6508f4fbed0fc3c87987a72596e43bbef457e818f3f7f3a10539e3503f55cb3a9bd99dc539e8c794efcce8ad9d2752327a7355d68a8456051c70b0e5a2b975945230f0154c77197f767daae388b7e736381686412b8870f542f531c8ce91f89c93d40d6d278f2aac1b8ae1a6181)
(br 111
(br 174
(pk 6 16 0xc51b39d733557a7eafc17ea839f98889de888aa95a07789c47cca55f0e8aff8dfc3c57fff0d1883f86967a74fc0ffd11108a1eb)
(br 204
(pk 8 22 0x59e52fe2bace7748cdaf9e7044fb52cf0cf19b9cc11b3f53e4ecaf272cd4c55d953d882a7d9f6c7a91fc88bb91d20d9c690b5b331cad189d035791ff61dbb9cc7e5290c89573b68c3f788a4776647e5748fe8d227029d12981fc7503ba690de2567e855a306d0572da6e9ffc2b7ea477fdd233599c6470e0e409dd30efbabe9dda62eb53459a6af1e41ca063d68c3c94721d4c87058683f2d48abce2ffa8398bad6648dd6ffa91fd0d39d3b0a5dc4e81a1aa754919ff27f3a656251434fd47fa8a269c7e2a0febc8229fe4c551a464f8a48dd75427659b886b1730f)
(pk 9 22 0x5118856a1074aa5152314f14c6929f28c70a4798a099c944631d08f6a819f3ff30c36f31cec75a340c83f62df4f8d482870f2bd41c909d174a29dce77fd033b088461e4643ad555377abc43f48c9d1f0e2bf7c3e526ff63e6d49cc3c6a74d79727f21cec3e7f7ef1ea283c87ffbacf98193f59b13ac336281a9873b2e18f2529fabcc5d68194e28e8a40c7b542b00b96cc10e3c2b834872215d5043ff9ceabcfda59f587c8aacd2d0ef44a5d686e53fd8f784376c65fb81da224787074a70a8cf6e58540c66a37e3ef59bde0f606298e994353efb6741e8f3b619a8bfe673ad88cbf7cfc15a1c79d41e477cefbccb87ff669df6c1fe896e1c94e0ab1a829fb2340c330ab109c86c1d8fcf440ae747cce2af874dc8f524148d2c8fa0e5affcc5032d7d4271e78b1d229f7955eaba067729deaa0e6356e734517fca451da690c4e0505a7f0d)))
(pk 8 29 0xfb7da28572a099c4e7746968c3f1dd06eb6b9d3ed720229c0dd7cdce8bbe457274d3acc5b57c513a6e2dbbb1c023f5b4f38e6d3abc4e53e203f28ed6d1e3cec55dd51e3161c2db1284054ebc555a7868e65b3c4e6cb94e3c8b21e9ef2880de2adb9a769dc3d4355ec73b40accc7aa9b89e168778e1873a51e2a1af9578ef8e078fcc72b0aeda2da94dc16435cc3902da97d3374e7b713f0d1d29d6d684aa3292d5e820574a7b115c4e450f5074fcab6627958ef6d2f98581c884a102c3453e68bfed734380ef5)))))
(br 117
(pk 8 23 0x10d28a58786185aa878fa1faf2916c1f5187db52d49ea63d49ae9a8ad07c4f4695be670f0afde0fd9852b703151d7d86fb1fca1058067993f7e87f2d81a74b64d5cc10ea1f28fa972b601cbbc89fa0f7de4d3cd035c8b644ab4fefc5a7612c03fe944b5061c675a90f519f70476aa22ba81fc825adf625162332899c9edc8799b7428e03ecddf5ac35ce9fb56e90a803c384f5f78548eb42fb6c2dcabeb6143234d0f9b56765d226aefc3b8189fa7a310180708a685401c7c229d3cd0e3bff8b669c7d3f40ca2fbd692399df69fbd1579360c5)
(pk 9 27 0xe5b733a8ad66c31d55e6383ce9037fb2fe295f860f6ae9e47b34e6fb57b0da30b31d1fe2aa2e0189ea44fd3e09356abb2aec7114ea06af9fe68db0a81dd62aff77f1e3980e824781ff61e8f3a343f1d8f3835e47f88e6c752478e75eab10d8f73a83a32a30f41407a7d5235540aabb4652f3d4862b0faa36385f68ed4f532d417ea05e1a0bd794c7676ad7592c17731178b36da75ad455d5e76b37dbad0d68c0b1e50c0a79bad3cabfc95739a1b6d00e27ad157b57dada00eb6bf1f4a5cd145f53287a666500ea196bec3fc721bff2d4b54c2b2dae60866056da2b48d21afb750ce71f321a435ede3ed4570b879a8ad3cf5a3435cc7daefab96df923ecc4f8243476bf2ce3c9effbadf6dea7989aeb01d04b5db14019e8bedc5268ad2375ba64f63814a6ca3bcada90df65aafaa1e16fbbf155fbf0f3bf5b02a470fd6d39d94b5048dd0e6c78a2b415aada52530fbd4ab87)))
(br 143
(pk 7 32 0x3bbf5d2e751b74d8e3f9d168d04bef441b0a9c59a058363cb343d3de9fa3629825477445c8f410379aab9cd373de7442a25ce9450d028ec25fa539d13778360b3cf1bc42a1f1fd3738b2ce6cd81be404170552c7e30cee9a0d209e3ee47bcbe744253765807018d0bf545705e2adabb)
(br 101
(pk 6 15 0x1ffed7373a2f85f12521f9fff522bb8efe23f5df19f6c28f76ecf16317c8dbb96c01c7d17ac733bbc6da48ec703)
(pk 9 31 0x3dae96c03c41cab5ed288553f03eea7b140d1e270ceb500f968f6d33bb9dc3172f63375904551f6d1dfc4b518bd9cc7cc9766a0606a2ef113c51953ccb0583739803cfd9a2778ad8530f1f801c6795cea7ecd0fcf6a48f2da2ab57db30d6a7300e96244532bba6a90c4e0f29478ba9fec07a3d83720c8ecd31e740d6d33bafec4f2b828c40bea0923d053c822360dd6d2392e3cff681bac160580e53b34a63b3b6ec0f65b69f7e2007058bb2a0ad5038a769ccae0af1521a06b6aec0a8f65e745ac1522f23f2be8f15ca41651f5021f3dfe3a2e58b34ba96523c8960afd3294df977b4f7f602c3726e30a23fb13a24bbf5cead58e7b0aa3ce2c6f9398ec1e27657885d6d05bb45deee5f0aef101a3dc5b34162deecb6f50f46153c0a6e522f9ef0939c691d006472d80fba1f01d3f1a380e7747f594c4ec0d88ba0a77f5bb79c9740c5bdda84ed02858b955d152d7673290fceeed91dcd319b1d7bcf55d807c84c63d1a3a061fae94b19dd1ec4a3896172dae94267059db513be50bfeb94789ca33499b0dc57c078d00727e0b122eff518bb95182a34be274a25b5d9e473a7b19eed429b0d))))))))))
(br 174
(br 114
(br 109
(br 135
(pk 9 29 0x50cfc1b013fce2526849fdf8052e6cbbd9e13f366b2d68dd2fb642920b551a78e1cb2cbe6435596d34a87ea60096cffdcc7108a634c4e2f37e6b052d43dda62314fc04d6b30b83f057ce5fa5becb59f00b67ee5a32196634c69ecd36cf8505755546af38b39258294201bda31c303fec637a30c15949d3c89cb57d0b9afa109c0acb166a55eaa0b31752d3214b759ad3f165aa06af89c8816c70159ccdba126bf259ca93a43406a8e2fa5ace57eb7cacd98280a55961e0e74efb18e0aa405922f61ae64dd78d7164b9921a036d1d2180defa2d6c447bd9f4a6c1e6f1cfd6730af2ada8181dff8b72b85ee2b4b3dbe45765d350b84b9b3dd3945948f21c897967303feda749552bc4e6b2bc53c369e6c799f1ddb4c08d1a9d980a7b57b1d3f0fd7afb4f9353c83d72aa1a686896970e4432fc8682a6afb290e5a70bb0d244bb355ce43ce3bd794a6a0b13b0ab31e4392bc4f965afb3daaf6936e9223a541ecf08ca5)
(br 139
(pk 8 26 0x14cff9e2b6af435f657cfa36436690c80b885f08eade37b59d35f3127e08ff8307fa9434c8ac3336b482f91fe7e229b98b72cde2effb13f5a73af30d52bddf379658f3be5a301b367d9ffd0801c353e967dabde282054d99f7c2d1815573476281bac766b46cefc176a7ce74d8ade7a951bebedcf58cf7af922d29a1a1905a7d0d6b4192c9c0f33fee9700696b967cb44e92ce58d5f57afa2bf293686d7c06b087e961c8ca516b3f7ebacb6034de4dfb8c89d0d359282c4a96fbbf)
(pk 9 33 0xaf03e1a2b0f797f612d18e60a0296f903dc5356387e94db8f26778aa84b13808f35e82fbed00fcb9eb6bbe3b13b46c729969c5854d8498673da6018acdbcf9fe2beaf827fafafb923dba8272b20aff1fe3f69cf6efa6c73cac767990df0d00386aaabeca00c9d97eea8d3e4b0f74b7687a7da75565a55070270df6f7389cecaaa04d677d05a35ebac3f5a80a06b5259e16012d759481f9e9f35c580af767a1a027f9c464889710d0b7fa4b3c1fba92d3f06286035a37c8aebea6ce2323fe24944e717dabf1a246e49379e678216c1347a182df6bd338ed0741d8e7b5f87eaa0286cfc7bb300180d74a0bed2acaeb5e87afa32cbaf04b9927698267ea8cf6aa07abcce40b1d518ed176d1cd04ae434e62badf29b2cff258fc7bb3c2096cc639521a0c1e13e143969c069cd5e8b74cdb966cf9e01ade25cd8f27501e73bfe6df3d8e8b29a0e130dc4c2b3fb2d5fe05766c77da557b0a2cb2106ca68b65c391e4ff3ab5aa96e3)))
(br 165
(br 139
(pk 8 30 0x9dee6fc6ef9be09ac3e7578a1aab814ab27e7efdb50b8965ba7d2e2a3f746d0479c2e3fb56d1ca71db1a90116a8d92ed3a94d529a431254e4b8ceab1b7ed14829d45bb58098e1a7ba596a4b3396f3e7cb69aae3f5e4fec8a40d1ef255743709577111abed7c390bb1bbe14e7c2e069ee3b7ed7b2d3527dc40a5b9fe525de7392cab2f1c52181b187e406a4bd143cfc467cb57f96e25d2a085ea45329c677d2fd4521e67ca725dd0a7e25ca3b39388723debece41b413ddbc973be73a7f0174d7b471d856becd42b225abcf47cb5cb87fa1b6a4b8a7ac85c7671259fc924e12b8762efc6f13899)
(pk 9 34 0x68a7e7cba8929a864b9c5ce89f3fa1a251637aad487f7443fc9f3f8df0d520a437f4560f8120a2dc4f7abf921e192fea0b55f5fbe5fa679fa8662035ecb8ade2869c6d58e18a2d575445fadb42bd4ad557b16aa4ae4ff695455bb6bc3c0d956449394645b8cf727121b7bf4ff80b5e2d16fbbfe068aafab2be354924ac5ba340d6389014c9eeff1120904c92e30a403cf7b98f2f68135e33547ba955cc75e5bafab688aac1f353eb0e7eb189f96ed300c4889c45cfd3565a06c7d8594ed25ca7be93ef78a74fb79ef51b4f549f578294cf9769ceaf2aa9029896e5381a5aa585395e6a65cb16e8c3ceab8e327f85714abd6aaa6ab7cd632d3a7ef97b075035fac3ee2e32dec881d155cffa622d227bd5eed29e318bb53ec29f92c2ed3a1a22c6e20aec53e710752183c640ac72d579d51b0c69ddaa43346a857af0aef78945d8eae1bcaeab22d350f9eff52f15f046b71d9))
(br 179
(pk 9 29 0x3f410799ebf435d2832ccedf6532d9f85a9fd7bd85c5b6d550b7cf0a6aa90cde0fb31fe30d7eee603bee82f17e8ed218ac043f5f94ddc736796e7f85df62b7894cf63cabd8cee0f76ec93f2f458fb627bcf94e6b12d245cf7733658c7e637bad24815b492419f8716625878fde28d635b4140f2d2f13e170f9b2966f9241ed5b45eefa437ebd101789694ddc7b8795e5f5417fbc595743acd3eb68143fe780aa87e2f2d63a2d4a507dfa46c7e73486c6533dbac67a57587ddb666f1ed543c7bf73dc1f0d3478200c01fb97a2f0873491f989ad0d365840566ff24fcb1aa089366826f877dadacf458d3d9ba5fee9a071ff849fe392becdf8dee617730e5aae41b998e0ada2d9cd8e019ad850d5abef3d167b17a915761a9ea9662745f890620a901435555777af1e23f7525cc83ebf3d96a2c1e02d917adaab)
(br 110
(pk 6 21 0x2cc1f9fe2f616352712d552d31474fd0d2cf4e53a965a36dcf58d5163f88a0d85044ed9f97bb0caf77082f74588a967c39ed865a86bec57789c5a75b92e75)
(br 193
(pk 9 34 0x6974fcadf5f83a713177c7e03765ada7b010f01a6a9e5e2cf03c4bd5ce96ec6526ac3df853a528f385c9731e3978fe2ff199e3f5b07d6ac64beaf13d8a4499fee1ce5eeb4d4ab74cf602c75406eabd58cf61f66317bb7867ed552f556174f92c9fcf4a9acde78adc9c33e1ce64393b19bd9e0c17ad44a976663e3789ec2faa1739bd4ab2d9c5ff37cfc5997bedab0b88a0cf7732dde252127bc5b1a99dc9f2ada35a99ee6ab9c49456b327d6df6b6bb4f6173b8f61ec65382417b8bcee0286b1aac0c07fbf667b052e707d9be7d4a6e902ffe07e31d65eb6819bd04aae639dff86996f974849ce549f81143f50177c238894973a89d0d38b3897b42e25be8750b17aef177addb4c3177c3cd652f6c70bf1813ef0605cc44afc3e527b63afa3b7596dea2f01434830f9e0144a839c416b68ae4a17759edea3fa5543637fc765b138bd8ebf55014367e21d2bb82f0f5f40aa0e12f535a1cab298b2ae68e0807d4417cb1d2a3b39becdf43cf76b18bd167b15c3b86e1af)
(br 186
(pk 8 35 0x165b41a81d83774ba76f9ce1fcfa363f8ecdf430270bb4ee1f8edf63fca8cc9d5e9ac6b4ab083673b18bcee1fbacb66f2f41b7ce871f1fce8bff3f1ad2a4eb192cf6972df4abe6a956fa0ad550f4335910b5af379df08113f677b87e7b17aa80a980daf404d679af8067db14346b06cd99500dda1c827be62cb17af4455f5a0fc2af65ef857a7175889498a1a2baaa1f1d16bf)
(br 210
(pk 6 20 0xbf9d8700c959f9c495b24fa5cc62e273bafa0bd521d56298d4590f062525c1e8b36e5bbfed97d85d56e40071b1f293ba7e05850d)
(br 207
(br 202
(pk 5 13 0x280d20ec83d8453b30088c59e1cf5503e1dff094d69a52aa15f39f80f4a237e258b)
(br 88
(pk 9 25 0x1907e73dfb8d602a44b8fc7e76faf49d0372ce9ee34c239677e07f4e15ecc31d92d633d80d678160a2c0ac496abf3e65bd96ebd03f5e2e492f07e1c57e0a907cb47e6cbbfb9050e20fb8283c5e8b0177ffe0b67d42e92757ccd73f4a13e06efccf6c617158475fc18d6659addab449d6acc5425b94c77af59093fbf2d10f5bec1d1683e845cd99dda3b565aed26911dd092ebe65bb212fed160eb7d168300efa18ecc0f6f2cd682f7a54657294a76c59dc24762874acf29af57d77e0b56838342dc5ca622d381f59896783fb5012d43a7e054a32fa15e99e57c4b673d0e0253731395e731720f68b47e41770ac89677a945fee16af53f4af78ffc14fcc46b6f74d8394c742c696f49fa740311c770fca6af8a1c10f94c04778ecc43f2e6bfeec1d6f968a74033be8727d427bc3f5bfce1bdff4aaf8dec43f7e255980659dfdf47ba84030687d7e11c03d589d315f806bd5f60c15fb98abf178514d5e739dce62ef5a82056ac7f3b62c440341f580b47f7111de4e9bc570fca67107af40355de2ed293664acc5e2996627d44a1f773bf8c4ec5e1)
(pk 7 31 0x12b7356790757d0f9d12525c1e738227e4a4fffe7313a0d12be9059e622729c3e93e7a53f700dd63b0115d54f67116f68f69fc1b1bd4f72f3fef70f89ce23b0117a43771260bd4eec7846ac3d3fbf3dcdf164104e13bafcf64baac3de0a7ea0e6f35cf8088df7f901a5aed389dd8c5e2d7bd9)))
(pk 8 23 0x5cee2503c5cd977539981afe4a6b43453b7914f3f7da59bc4929fde083e5abbf48ee8680b88afe4bf7051435efb9dcc20554acc39efc2896078be59842f7d0afed7058e8b41a7c76a4f71ef3e17538143b7765af20b9dc9fcfe8c30a97053e15f52d9631796c163343a5a55f405550d4585d06c48327e083d55b202d1814c5564157d2a29e7e6dcc3be96c76aa4aec83c050d41c698533d28bd8d5404eff0ded)))))))))
(br 106
(br 160
(br 157
(pk 8 29 0x8b5aa78edab011ff296ed731b3c99c4a4d9d18c9ecc6cf68c651beb7bbf4575539d96f100fe926a1a73be4447f1d80d7b630b459db471374d356ad51bc5371100c335b1161e9a6703cef01a653f9f37a65eb32bf47f5ea4be5e2fb09adb3e5465fd9feabb47ce8cbf6d70ee36d1f48b7253fce22b4592e7bc626e5bf746d86f91295c1d67b1806c9132df0b92e7b491debd33b314fb33e6eaa6787b1c0a5b9f1a3ad5354dc562bfb9c2ca0f2b75e2eb3a719ef1b32eae12f7c1f9e678b9f3542bd59fa7e95a363faaaaed5c591bd92aeaa55e2e29787b8ada681c64dbbbe7fa3a9b867c5551b294902aa3638a65e65d922932ac9e3e5d07865971b5cf6d96f)
(br 185
(pk 8 27 0x3071cc555c7f4daaa344e884d6c8682914b60b5522fde19f6570148aab9319abc3c4fef9162ccd3619f2ff2dd218bbcc82ce65b1fcf29962e579f68b2ef6532f0cc3ab15df3ec14ba57fbabf9f6de45bd19f7ce80b518de5a33281b565affd36ee2ebbb6e52192dabd57c46dddf258be724d983c5929f3fe6596f283c5702aaa2cec3edcee82c1f774da4a063bb6883657db46fd117fd037bdd0b7a357f73aaba5456b6b568190d9b1fd553c573f45ccbd652f11d69eaae78e0796cf1cb579c44dba48719f02bf4444dcca49e2d83ee95e72b9378f9e1336eab1cde2aafb496f09f5e65927ff46ef815f6771137b1c170bd9)
(br 152
(pk 6 18 0x8a55737da5dd4fa29796e7db6ecf68d86325593eab5c974753e1bf869b1e714b76595632cf0f623daeb0c6515fe45c6555b65)
(br 110
(pk 7 25 0x11a9944cb7177d7b17882da340e5b8a3bc92dfe843bbfc797420b2dde292cbd0ddf2bdec938ff65bf542e026cb142e92ef94cde0f6c995dc773362133fcdf3e5bcfda6c46b0d86e115373bfd9bd355d3db996c35de61e8cc37115ddfcc693df1df1d36c43921a3ff2d1a916ae725db68af86a5c0acf)
(br 178
(pk 7 24 0x5e818ef1fda3bf55e73767583ba4eb8a9b3887f7487d4cb6656f3aca78c8ea68a63308ec1cde9b2d8ef5e43ed3a2759f862ba7ce8874663bc3c532de8c0f3fec528a67617abf96c9a75e3579bc1cf36c529ec5bd18afdf)
(br 111
(pk 4 11 0x3be8c4b4f55cdba496e4d36a7b4dc0ac7)
(br 118
(pk 1 0 0x73)
(br 173
(pk 7 31 0x3c3499d7a91c9551bc4069d11cf1b3fcdd37fdd2a196ee8ec443e4fa9491c5ecffe8c11fad041e71ed96f90ba37ee17d5137fd43158fec4aa1e17b9b46528205fb5b40f03c3faab99dd6d49fb2da789a9cd5eb68f751ad4a5ab627dc103d3cae24979dce64fd9)
(br 206
(pk 9 27 0x228bebda29f6167b941c3ea9df9b339529ab790bc1eff33dc3ed58feefb2c6cf70503f4635d9575037ca6af67d92e8ea7d9714b768c0bd67fcf7040f32c5cf00b74988aff83df3ee4bbbe8d80d55cf7733df3c0bb282e29b8f3997cf4164fe8d547443de8ba5fa10df2f2a082c5725dec3ff7cf1bacd31767fbf814b5cfaf32c034f79f653dbc62aabf48b8577c3bbf3c5c4b83dbc3acbdec0acfb687f2e9562e539ce6ef9543f36d9029bddc7b672beb292e0729755365b99c7b554db28cd3e554beb87bfb5f5743dfd847d1c17452bbe761a6c97cb2e9d6b45df5d32a59e616f7d1caab0fed364b896ab3ea10cc1433e58173c8ac3552967934a749ed03254d8ac3e3fb56d9197d6f66cbfd572f2054ffdbe58652d5a6d57dc975b44db7977130bc2da3679cc2f8e33c9526fee4a4b01a7fc57dcfada7bbaee96d0589aebb82f570bdf69b2b028ee05aa5d6f05ff6829b453792ef602ddc5f8f245b9948292eeffa29b725a6e22fde8fee41b5347d60fcd4aa32ebcd1dfee9f736ec357f6acab37450f1eff6b506da32bc3d5fc83d64c1f2d5de6c07eb9ed36571cdf78ed94f)
(pk 7 17 0x3e7dde79e23156d03dbddf27c1426cb0b6381fb52efbbbe73bb8f78a6f9207925353cf7d92ebdddf0f83d6de90e754ee6f0fbdd8eb6fd9555e3ce298ff6678783e0f25e93424f0e45c0f7b))))))))))
(br 110
(br 101
(pk 5 21 0x3ef9dca9b278652d1aae714d4ca16af11453d9dd5949419cd1617)
(br 74
(pk 9 27 0x8a5d2be50bd9389cdfa63fc916e94c0507f6451ed07dd5e756551bbfd78147fc594bc48a440fcf228bdb3360141c901809cd9535418ed160563b65e2526f29abd36cf4911a182e0f3878111b687e5d0178aec3f4dbb89c1c809bd86e756a457b17a0d5e07e3814c757a1b81649162cbd273472ee2abc040a9222b541c6c45f7d918f7a1f34df672995162711b680b39878fc8257c55d139372f6ccdad0ceaf3ab29aaf41e9500e6ef73daae5ffdb2890cadd890a574c078595725ba0429a7f2e7629bd8e1f21640ff6a8eface51b55d353e5fe5e711f22ef4b8bd947714de7b63f8976caf94583c9c32ddcdc4e7596c5602efa4fdae4e2c7378bf645f4bc140f859273cf6e74b551a09bc4e450f6c8df94e28d8b9f6a45efe8fecc1f657bb5797beeeb07a9c877f2ac9fe5eb89361b8ac73797a57fb88acc7e4da95b4bd77229c55705b2ad5f2115ab0c34a6aa720da6d59cf01f14f9805dd94e7c11fe5641b4d6294e0c3ceb33991b82f12ce49fb369787)
(br 96
(pk 8 24 0x6f7c80a1c44cbb2b6915dc55e1e6c0f8681f8e3badcbdb3167158e6f4341ef6398e70e0f6ce7966822cee96878e2de25e1d8ed93e49765c6fb395641cdae51cebc82ee495d9b3e4f6b70398ace44e05459743ca6873babfecba3c80dd973ba6d14b755df286bfef6d1d25eea4814b35b937228b22be445ab57817fcf774c38879bb3d2abd7fca66cde05abc0a5bbdd0e6f2ab9387e67aeabf1dce8651caa30f21c885728ee602e6e0f4394abce7040e5f27f80abe2fd97482ff3b688dfdb9d1155c4e0b63bd8930e82ef723d904b53714c7d916bb81e3f26f241f8066f41870e887c590f9e4506fc57fd990e8afbce6df)
(br 112
(pk 0 0 0x0)
(br 100
(pk 7 23 0x5a79d51fddd2ed5c9b221e7b6b46e741630e0fcb649bf12eb99056e522dc6788e78e1cf95d1f9041ec6414de1e78bedf9364d31103f46eb868b5149bc39cc9c22951f5bfde374e24ad92dc16c6d19979d294387ecf30c4da8d8ed5aaff22696f2a5d46b660179e63f143b1f0ce2ab935ba0595cc75e776c97409756bec1fa905)
(pk 9 33 0xbc3f49117fa0ada41bbb3c86bd9054906ae24bfc1fb99eca59e1d3894e5978a61a1af6e295b9bce977887b63149c60c878a7dec9141e0446b0d7f9f23f4589ebc118a82b6abca4f66f0fde2cf4dcb72b8a4774582c778cd829cc38068b2ef4159c5169dd1602b3ca1c814a4271f8418abe8368b2989dcff4c70ae529bbf6bd15edfe1de6e3b4aabce0f15c5e8b36b967bc7dc873baa34d56afb67b285853638bde7ee08e663fd879949c0f8b1126e2f9b7f8c3fbf911d26c063b29afa02938ae22f90aee68aff1fec61a0bc815151b1da6abf759780ca41e0375390b5fea6ca6f13a09c55705d9bc5eef635ba1ce4d5d6d1474d9c575e8b468b2356f388b3dbcb9778bbce3860b5bcdd4d5860a452eef177df5fe06d2ef779355d25d66d9579e9c877baa62af74a69a814fbb7deef6353dbafa9b618e42ae1ed9af5f47ecf1cdf78c7ff3a4375bbc4175919406e9b862cab57e0286accaf878eb2e1c88ec5b289d028688b643973028b5665dfb438896a0fca2edacd90f8f1cfb02d65fe4a9578b0f39))))))
(br 100
(br 109
(pk 7 26 0x4fb32d6fd3557fb33571b75b3d94bd5717e5f3659d0c532263ad30fec5ba31665e0f7db798e04c310dc37d9687aae7bc0af15475e55dcc57fbacd37378aeb6b3e09f65ad981445577cd53eeec68d36a8dd6bb6234696735ac701770964b66c300d2a4d57cbbc5ecf114dbc57683144df8abc2b5b5ff57a5aaefb2bfdc22a1d526d66b4b3bb4127)
(pk 9 34 0xd9737d91ad930d5768dff7da780bc45aad9273773ecb43c07b5ce704835eff96ca6bf75a87f68d4d80a7b64de22f10594fb98c9c4d80bf5d2ef87d5e5b00d571161a7c34e74ae39d0107a79ceda03ce653788efdcb635ebc3946fdada07eac4401afd91e71fc16538e632d2f06286a51daaf8d8e3f00b1fa0a53796c7f0fbf5d20246cbc2f55bdecc2edeeaf3b2c915c96af39bec1eb50d59cdc26aa39b7e8bd7e0f378087d76c75b5d686acc3f87195fb6639dca1e8198ebca56d491787deef1015d9cc5743e78953f5864b1d96efc9d3391f0e4949acf2343ecd0eeb00d7a6c02444e30ecc3940c6fc13f5049aeb1387ddc55e4ad1ce96eb50f89d36873feaf2193716d7dd8021e272d00d5dcc3157caf4ebfccafdf97e031118a6c3629f60b2d8bdd61f3894deeb6abde2f94922bb956870fcde9bd5))
(br 180
(br 157
(pk 9 27 0xe92582de2d1b299d05570283483ca6f978dd0bff4b4bd82651796e39c7180a57295526e0f7b2dccbb26517a6e6f6ca36f154686bdca554578d175572f02d2d96ca0d2e775cd95f5ae5317fd954173e058fcd924dd5563976aecb15dee9e3ef66ed96a72fd3a202ca0352a639ece51a23396f46f155c06e15d357b0bea8574f05793ce977ec45c9c60a69cfabce539ba62e92d3e74773aca0f2ee37db4616236549a5b749d325a333c9e0976ba468f8b5d253e68e165d8167b6b665aed241e9e78a49791a1785aa37892d969cb9df732806de806998bc5bf608fe277df7d622411175e79051b8f662850c503911a59d7fac76512eb24586af4869dff5df2ca7bd866bc75f62121a62b733c5396c70fe7cbeca87c85e5beca555e2c6c727f5c978512d95f6c32751b7eaf47e68b96c66fbf17)
(br 171
(pk 8 25 0xf83e335d7d9df93140a45117475d19fba6a9245c60575c12bd34d9bd2eb7a2c8b22b5418aaba7c0a735529159ef5f279bc3f04bbd629557ca102ec80fd1c3fba6c9122b67195eafbb9158e2e361efacdebd0faa94adae756a6bc9112f364161f15d1a2af83fa3939a384fee2f869b268ef3454a81daf9ceef9b27787c4e8b5eb7f01daf8c534de1f63411be3639c2bf7c049a1b00e9f3c77a11d99b65)
(br 185
(pk 6 23 0x1ee2bd782e2a7c3c0b3e6458b1fde263d55b59e3ecae5e07e5293ed868b3a24da42d76383482d96e874a7a4733879cea67fd6c26dd77490fc0f95f642f222b)
(br 169
(pk 4 7 0x8b73434d94362b3d8c5eeb)
(br 152
(pk 5 15 0x1f61f7b621e0eb3c62a692f7058c628acbb368d63)
(pk 9 31 0x67907f629bd6d639497aee2b32aac92bc7e1be7fdcffaf76474d7b2a0b3db38623b0408e931bbabe90634883759dce88314ae19e0aede6523a3df27c65afbb36ce401be58bb12088d98cfc56381762ced901f14bc9f1fb39028f904cb17b1cceef9b376be85d8956da2b1df11ca126bf5066c0f87e513ea1958340f37cc50e4165255eec15b4cb86ec51a0563bbeaa1f8bfec2f5b58e673b87e5bb65251acf1b3f62e66039f767adaf93ec2de2922f33b1ddfd0dcb73fe0b6539dd27bf7c79dd375be456b6bc45e3fe584ddfffb748cd57f7158bd247fd73dd76bace629962e25a5d8a35fa0fcdbd8cf824d5e9bd36f7028833f74d91f9ec9cbafd3f4dfee2b8deee02978170fd927de65ed0719c9c626655ebbf1885b46dcebe55774dff5fb462b74bac7f45f7cb02986f363f6774967a6d1aef89db29e0fe922b2dadac5545e9b3b97b95fa275307eba6f290596b258f8c0eb1dd6afef9ccfb68ef1f9d7c4f7bbf4ee563ad42e974c563bc9d1435fc7cfd3312ef407872af8ac74a593bc4b6334d4a57dba0a39d5f1fd143ea0e4d749bfbacee5b19b105f7e6215c7c62de0563ef9d662a70d))))))
(br 210
(br 40
(pk 8 34 0xbaa6c6638745758ed433e41f31f56739358aec665ba34f7869967fc54d41f31a8c2f731965e0d8b954142f5590d7d89c0a435cd553c546f6732ac2f021727f495fd5686c62bd1aeceb474e4bf4ba1abd4dfdc06ecbb39558a3dbdd89b518158e9abecdbadae90fd8e1c3cba028d50d14f706e1e2c4343c0fa1b2c050ede0bebc27f79207816ccc3eeb2eddcaba4eb5469d46c37efc2b8bf739d55cec52687ec62fe344ac5cb13346eab2ce4bd7fb1cba9722f5976a85cbc92c626dd272eb7d9a0650caf39cd1d53bf1524095e4e872bdbcfd4517adf4a9899efb8777a551722bdb197a4f86cd97e2f406b194c3ef946d7f672a0b0298abe7b808781e1b13a6d03d903dfbb13b977b2ff65b398cd4325c0ab6b1a6cc70e8d75b645b1fc4e50ba49a0f2762c1)
(br 30
(pk 8 26 0x5e79ba7b50da305976bd030145f542e638d31c16c97d39dc30bb2e90d562802b3c57be8797cd6883cde53b317a2f2c9b14c0bb9863fe0d57d895fdd67fafb0d21a33e2d9dd91aaf5d02bc4b34341e1f81527ed97559f13c3915c5e52f121af60b6359b0d3e55904cb9f37f486b96378a36ed9e4e9344e90d3e7bc59ee5ec766832af360f0fbcbf705a6d06a720db2e2b9ff6a45873ce85c0ddf4fb77565867cf0d8ab702de24d93f671aeb32fec5e78c5abc0b0f55632ae1cf3d43aaa1ab573)
(br 50
(pk 8 34 0x39ed5eed1aae82a184d3079fe837e80bade24115ce7139345fe7dd7e808bde28db324b3e6c7c813adef667113a6d031f1e256a1b474689c1b40dff57a6e2e2846fb814e7b350c1e9283f657a92866dea906da1f8029bb3d06af81406b9d29bfe9b55f7139eecf0f4f2cd436f19f25f66f5e87e2f22f5bc764cb459bd6d13a080d4dd66abaac1f0120ee8151b759561fb649e3de6dae8dbad153e90eabbbbe4e9edc7cd5f4864d5aafd16aa8332eface6281576bd7dbc524a67e9e23eeb02bed355f59ebdb34da066f0df36ee826dc3f298733db26f4d8df5e2f77d16f6415d37b65f6af40d3677c6007363ddd83cba7e6bbafafa151a7c8376f3dfc6301a5c01d9bac9b0d)
(br 178
(pk 5 14 0x178e50e8a0f26a0d7ac34f89a6afbe716eb9efe05)
(br 194
(pk 5 10 0x1aaa698a5980ec9bd034d987faaf8eb438782d366f40cf61b)
(pk 9 28 0x3464519ef3daf2986ce645fb30c2cdb8c39b777fcb66f02c6274133ecc0f63b655e5361bddf69b7e7975e168d95ee6ce5f6e902b1cab4d9dcc753554913a0acc3f379b78714c1eff1b2b3cb15f9665bf33ce280dc69ec0689d3505949e605413bfbf3a19f6e6459b9dc8daa2861e9b679f99eddfd678e1ae2b59bed8557e2e58158e1cc39666172cfccf6af7f934c5f326acd9f967fa8611b10b301e7ada1f816f66dc95876332dcc87799ae0faa1476c9bd04ab3dacca18d0a3b0d0dcc446971eccb07263e327ebaeeccfb7eacc08068660eac9bc9a11bf506bd46d5f57dcb0cf920ebcf85e77632ac9ef79b18fdfe1c04f6697014daf50e0357c9a7fbeceec285baca17fd5f014daa338becb3f10793c4d7b46abc232ce1cef76618470680b59872a8c0659a754e41e4f10e9d61afa9b834233bfa69dd5f620035db3d4e49fdfb326b0d5f7da1e6e673cec522a1d242339d2a45a1872eb2fa16f15db1c3f299495e9e27aacf6c601fb27e0b0c36b727d66874d81e045477626b8d5596f3a3796d1b65cea3586fb3fe293602ab63f9c0b0b3cb4e87dff19a36a8c9aafa341b5644ee758714ab8b))))))
(br 230
(pk 9 24 0x225ef6b35b4050e772ff1b3c9e46c501bc6a875fbec16273e6112363e6ce38574b579bd8d60c057bcd98265d6431fecd89db21f598570753cb37b40c27cdbee0a98ee59801d9e384f7e832ac865e2daf3999714de8374af2a81b455a63bfd5939814bc6fa19679e0fc38f6fb26e5e38c5059bc9e37e308c37d975f62010ff643c5a4183d7601d9bf9a692ced4edc5e98d7c46d693d9e770b94c3cc18f9f69a27af02bb6417964745c34d0dd1ad1efe6c63ceb8cf3cfe8bf9da27717abcd737c03fdc5e274963a071f6788ad17ea0c4ed985f2d426c9149eb4de17630de4ae8d979de6cf71ee3ff6fd59942a197f3834decf46c1002fdd9e3e1ee9314da2d5189d662314ee76e1f3c737a0c3865bfeb2c705a2f79d6e46cdc57fcb645277d91b066f2ccdfb27bbfc7fc100dc3d6d235dc8d2f3c6ae536381b474ff0594ebca43f459b79f)
(pk 9 26 0x37c23537f464531e8cb51d06cab416f39172c2dc7bf99a3834f7eb0661f94d1da9663ec457cdbb15e437c467b8e52fd7dfd83846cf469d706fb4f9140677f5a63d187b67878069fcb0578e444e939d201a4c100736474f7efef9ebe2f23ee29161cd77d93c3c5f96659be76e4d9143e7d861b0761ed1c8b04447c8777f36e7fbec3e9f619a38b6a03cb462df5573dbab21736ef131f3d8d1a1777a5c72a11a3378781fd69b3c8003687bfe59be22d7c7ed7e0c8b05e252fb01e053c872d9b20c3eeb29493b25d4245579ed46f9a93f664daac9b5a2f63bf93c2e9aa85d70d05c7e379fdd5f61ad466869143c5aab2bcf662d1f93d89378cfb3fc974376346b3c72de45a39c5726f5e77588bcf47ed7dd2e9aa37588817073df6b313a6b15ce8ed8e1f804a5056692fb63a79e2ee6f1dc793d9bd577630d36a111599f69b599bc03629f8b)))))))
(br 98
(br 109
(br 139
(pk 9 28 0x31f72d57e7ecad5bf476ef9884206c5ecfdfaf137cd6579d8bd4c5479b03cd9ee46ed4ac4d846021fe68ed5559bb0ffe857dc7356a18f98f7af119bc0554b6644dd0c65721f92dd65e5424d9570b033be50d4201c345abc4b751933dcbb20786bdc666c7ccf79f26c330d28e261589a596a3b41530fc052114ad4cd1da54f3c68da4bac0576437d7e43a61a6f9b37908c1d3ccb6aa4fe364d937dfca73e21b5ff1dd6ce2bd4cc476026586bbe8d9951b434b69516c0af7dc5661a6708a18098a9a369a4028694d5feeeb35b5640d69993e869ee434ef2177cf18d9ee8d9ccbca0cd4f7e843b4344dd0b19cd4355d19bcaa6432de4d1ad35b56bb75ffcbd346abc344cdefd2d67c3354af3b17bc4bb92f92d8f95daae4b9b3f340eb696de2474bd544dd081a23bf34e4e646c64e6922f40e6f50dadff271eef149a19ea56fd06ffb9c4562f39bf6360865a2375804ec5a86a84c7f227eb7fe2d1db4740eb50ee3679bac5666671693c18bd2997a4e73d0d94e22f26d88c8e7138c8bdd2c1db4c3f25d46434096dd66b3789bfe33bf)
(br 135
(br 157
(pk 8 22 0xb7c5bf7458ea645bd58e729a6c64a2dbdc1e4a7fb34565392ef3ce1605fc84b669fe6dc2ebf81dfc85b1fe82d6cefb9d0d35a7e33546f90adfa86938b6debf1108adb50e7fd3e49c73fa951c94a9778ec8bc61163ad3674efafc765be0f73a2c8beb25a8e0789a4a4e6ef5531356de13cabac76034b4ae7bad4ebe95ca2cff3fcfc4ef9562c16bf0792b351df73fc8e72b927dc0bfd18e167fbe53513e326b5ff472d40da2c56e778929b9ef481751bd445b4cde19b3c3c09d2022b7e89cb509e6a03f213f344de448641ca8f6984bb7d355a2d4a223186a99e8a6aa8ce25222e935755aed1d24946ac9cc4bd534a80fcbd5d674b56f560ed1d16924ade45ab9c1e74fb81a4d4ece9c71b)
(pk 9 28 0x16a86ba5bc9fe686bbeb6abe955ea36afe9fa07941f3b118ec362bdab94f345e167bbe9f9be0b14cec65ab27e7cfeb590d40dbc86ad96afc0afe4b5ce74c2bf953148b6b3ff46c73d7f27cd7e24346b5a947fc1193da90d532548ef1fd1689d5e3b7895cefa2ca6afe90733d075596d31db296b793fecade19654fb1c95ffcf1fff715ea39b14b2968121bd6359ff57ddf5a3b2996c16e913913fe66be54ceb50846334a99a29c35896f8c815f93e33798242b43a799bf0a61488b7be5076708c6c8681dff96cded582ca5df4fff43fe0386bbebd06d2a7982c44b606cdf37e113c18d19a32b7580999ce3472b75866ca04e71befd5f3ce19b4754eb4d7fe21a1d68dae9b01579d54ff36f8e15c0bcd3aad7f4618af41cb5abf2652d0cc2cdebd4dc3f1f6e28efff7c1e7fd2a3a57a22b8ad16c73469aa2c1673f99f1ffb54d53736e4d67d1a2afeeb3e5ccdf9e5ea6ac233259ce9b937ab1b057eefd272f5ff6ad36d1d1b653b0f))
(br 119
(pk 8 26 0x2d6308c4e0896cc6ac73da939bc4d2b5725b37cba6299f1ad4dd6598967eb45ab3298b75645032e4ce2738ace089504b5886781f4c91a3afca7261a097f5d22b7cc340b7ccf8781f54b37cbc4a416e92d11490257f748cd83df7fd6a8b5fa360e8908b7a6a1939043c829b8e727fd1ce0f5ad52adf4040183cff2af78a864e9baa32d868b5557ebb20a5224d557417121a5acf9bca36521290c0687cf18270c6b82114fad078d64e337f6aafadf3601d9f888924b7c182475d7079d90daba4031d40c03069b990c341351afaebcd1ce4b66252a87ba50d75bc4a5f202af0b02d7d24703218267e2dbf53f1e71de41d2ad9848e786a99430f3d7f253798259c5e10ad21a6aeb5466b4d8882b90c45fab327378960a490d59dd8565b0bcf)
(br 111
(pk 8 24 0x356244568b44f0d356c54304d4666fcb2c344e55c48ec44a5e2fd5a9be430d6262c8b9bb1e6cb62bc314b9aeb15bfec72d65869ff274dd6a1e3799a4ad60f4de0895f2523bb321b06257c8fc25d9afd0399dd34d94bc5574dcff2ccb62cb66f41b1e496607a58eb06c29b774cceaca4330e6c55c3c98158793e1a830fc4c1b7eb2e334fdd65b1dba121b679a599103dbc7ed983e0e789e398579e0b0063f3cddf1d8781f219678e8b3a6240f03c06eb40c45853cd16de83841583c4f0d5)
(br 178
(pk 7 25 0x9afd5e99c04c576da62b6267139421d12d7cc2030ffb69903f4bae5b683816739fec7193ab0a6a2b892db5707ff23089013b3f495bcabad73c0187e614f26abff75c941c39025ce8d5f1a3a5271853c3fff86cefc82584ec0201b784ee68062733aae7a3857e325f7461ce7b98b6da985d498e9a18779f36278070d987a06f1)
(pk 9 33 0x59ce05d0cf75abeaa38ac954cd53f5afd199eecf4163f98b7d1138ace78215dd8ec7b8581546710cf6bc76029fb1eae61eb827e49f66b59ab4fe485633d143fd3a2a8d166b4fcb54a933e5abe94e71ebdf23b334081e4f6d0536d5b371102c0b12ab8c8a39c5378303c336b1d8095c32c3661d4cf419a5614db9d608a3d79ce3caae49be89bafcfccee995193418b37c85e14dc453c121fbcf808eb064f93804ed3f05d7aa34dc574915be5679e36eb6d57895e095efbb46bf758ce8cc35c17b96a345284b8273446b5fa520b7a9cbaf35f3d32bc9e2bc8625be9a39be7e712099129112cdc50ee595ff7583ce88adfa0e89fd7cfafadcf4e2a0e62236d1d8ff671ff125ab6810c81e75a599cea90d3f358889e7ceb02be8739e0476f6adff2693c64046b158095c4b9f9fb3719a06eb5f40f5a717b99e2c0115a690f01a4f00db5ff4df099aafafdd2a0e3273977b3dfaabbfef91dabc7e19e05ab759bc9e1e5b060cceaffa435474dc16abb464a5312ae589564b139ee9e1e5b46f1fc583f9f18c1a7e02711135d573))))))
(br 111
(br 118
(pk 7 24 0x13f9b0f789cda98eddf82c13662f346b66d0ebeba149399dc162f3f8259cb3399e70a73754b3b9049693f4f8b26a90d04de0b5e9389b2d8b9ba0c9b2211c726c3c4f03f298e5e9babd3681e10a612c74fd9)
(br 121
(pk 8 24 0x2987cd687396b46a64c28eff1ae48eb0d41bacce48785372f4270d1387886c879e1103e1aac9fe0da0d8533df8ca1e39dca4ca4d96bbd54cd79ba4d98539a4e3faa392b5d1af9096b73479c662982c265b368caf735326c51e4b3d379f81e90c73f3a251ea964382e84b43fbba6e7cc9fb26eca332688bd41ec2af39bedff40dd65b1626f9a1619c94833f13a2d0690f34a5fa66cd83c0f8682df639e139db3126ac4b291f38688b645bb3c7)
(br 97
(pk 8 31 0x26c74c347f39d95ff5527e86e1532d4187e5fb7a6e07efdcd4a5f71c539474682daf43bfe8d4dd8f36bebe585fe251f32f12c91966c5ec2c74b30984d67ce2cc3d64594d21b1c95c2eb7a84b3423b5ecc4dbbbec79c267e5de11d72c2e85375a9674669ab2f9af157be59ca2c3f599ce9ffd64dffe66441b567faaacdae1b287846488d1b5ecc9be6969860661af22d4e7ec68593f2e49b6ac534b3faf334cd9732bd64826d433c2669917d320b29d1a4b7d823af610fff2926f7732d9a6f044a097ccd8d5cdc3827ec0bc24dc345e1f937518a7661cecdeac7f4868182efc357854c95366f17ba1ca4daabb98473b35cd3220f3a5476679c66999b93)
(pk 8 26 0x4fd84166dccee841b2cc4eaa8696aa37a29405e10f3b81eea3f59a96233730b78a7241da49d45bb59f9bde88f983c441b75c5816675abfcf93e5ccc8ee751b3a6b66bedfb749af1f9860625c14d8485ff3a874b076936794cafd9b96bd088dd9cd427cf2d7d50316a45eb367d8473f655e39db56c968ed030b0a6cff968d0382612d7f537413a9bd356c9973dd0bd5361e55417db096bb85de73c761c80fcff4479cde7e979066c41598f3cd489f23f07eee0febcc84e7ca5b09ce0f6cbc50337a6cb33b2d1e755206161125fa8eb5ef4551892605b0e38aca5a1dff379249c7686ab25b3f29bade88fd0605878369b6cabc644bc727eea25c17fcc538dd7))))
(br 117
(pk 9 30 0x835989621e490ff2b554655f73fceac79b6795f21d9e0926cd4857224173125cd049c2de6879033f50d2da0d0503f74f2a380d37a6f640de549fe33342af389ecf9b058e2de749fd91be1a26b9a9ffa93f8b1cc9c27e6b9d1da6af7a0ebc7cc10127a1aaab37fc96fd3dc3db384522bcd0abe6dd37064b1d06b300ecbf5218893f846192e60f3aaac7f992aa061626bf6547207eec2f9835e5313afccd8ebed979f3de6c4865ffbd792d4e5d49ff1490761604d95a13f4bfb6ac79da313aa34daa395c4fdf676c51ce715df3baa79f64fd6a955151a7ebc56b5188f9ce9ab47346b54fc7f953bf6d3effe023b2d936a63de0ad5507c96f1555b4b49c756f5fc38a61a3791096d94d7ed54dea8ed5a4bc55182d3f662bf6524a49e220b034a8e9b57e3882964864f85d7809f3d21c9357520f4c8dec99ae74afd92cc2f08a72ea6cfc8f9fb7a8c4f0affb8e43a36069ee032a2beeac79b1ceb45b543c29d98aff90c1434bc928523fa5fe89c1e3a8ff36297f9925377e237f7b24d56676ea9ef7883acfced8a38345cea9af32e291e746febc43973acf33f0c2cafe4d66c2becbf4fb0f12ea91bb373fa93)
(br 110
(pk 8 29 0x1977b8b7942faa299b5b49b6f33c899fe21dc1a2d841f9350588a7e5eb69385eb42f771de4817ae06f3af247cf349bbc5873c16270e6b2bb10e3f7103fcbb5d3f434b43978b397d9dd373889ffcc3426792bb7cc11865e0b2ef7fcd96bb6b87924a384c2f7cd541659ddaeea1788da4e7b5de25aaa49132fb31126e4e82c22faa5dc71bb1266b37d08e241df5fe05bc76465557ca366f15c0bd7013ba6e6b1f9848a7e07ec94c9fad5b4cb9e8313a0a4b98ff0fc5e260baf)
(br 125
(pk 4 8 0x176ebf5378bd0e9f1341)
(br 100
(pk 7 33 0x9afa9b21c5ef07e6a4d5dc1f5a872994f364da5bec06b56d9b529207d625c126c9fd48197be46cbbfb8ef9466fa9ea963e6225b13ae5f2caab9dd3c07f3b5f578aae3c80d414f956f917c6ecc9ae3c9135f55b7f4bec860f3aabc3f)
(br 118
(pk 9 26 0x2d483767119eba2d3e45e5be4044506d9920f57f15948f9689de2ab9bdab415b4a1b7d5d374f14729c28f7df56add307fe48b5233c1923b1c764466d8ef709bd568c768ecd9033d50ebb27eaf8ff66b3a3b373e4edd08a383f7d9b19c9299e321b1db2228377249550ebd4dd3ecee6066b5cd5d282ab80a7fd56a558778888ed8f37fa0b0675b7fc40eadb47f31748c66cb308ea631711c4095643399d4d78e92767d456c77b9f239bd4769baaec75b75c3d0709ea0f6cb0a065261f74dafc6df1cbcf74fb0c6dceac39b9feb6a08ef0e3dc9d7ce01abe025ac33f6ca2c1e90d1b9ac75982ca7289b2d0141079ea37f08cc76bf40f35ff314730a9cff13d06118ede2f926e2b846ffa6a7137cd9249cd1e08ff6b3d54afd1666e117cfc3b334ea7f812dc33dd2516ce4755968cce034a773acacb61bdc5ec79f1fe714dcd653a7ceae63350653f901a6f2d294187af)
(pk 8 32 0x90ebc118b928d9af668326a90c7cd17849b45b3a914dc449528beb158a6fc90ea9cdb2bb0f7d792cd94dcbb60f6716cb33a1a4ddd60a3c595ca4b75cb302f940c45060ae0286a9aaaaeb940f08b43cef7a6a50ba66b559b2bcf99365b07d44df6728cbcdf71ee5da1bf25e5df21a4e4fd213de868d299b2d9f38506eb1141772350d2daaeaab3034b375a065b1de080a1a5a4356625c596d4c839507f620dd9eb51d16abf3b24522b96daf90c09d2d035c87cbb3efdc6b9fc112913399b840649eb0d09fb56d6f7278b48609cb445ff1f38db2a067bcb690ea99bfa4760dcd3c92118b8715e86aabef35d69a8a3bfe6cba6c3c52162ce2d36713994cbd8e4f8e33681cb5f65b138acbfd941bf57653b5))))))))
(br 118
(br 190
(pk 7 28 0x4ac0c50e130fce554f9640694c50ad1de9a42108ebd27d349d286d650cb49d5eb1c11370363876693ec203001c1a19ad0eaa024e9341b4da34b74d210979086c237f210ed806cd0f93a4d06f2ec28d1be5bb38a73308d5f4589d06b3)
(br 157
(pk 8 31 0xcb09ebafd35378924b83d1ac73885f2d9c49676519bdbdc492df1de290d9ca57d546172f22201b9d5fe5ad4db9fe8d3a94ec6265e65a4b1d16f74393c2329d842ec6aa5f4a7613ae1a7d7637ca1efe1ebae8b2783d8e49875d85c4d558d9ca39352c850c37108cd0be49ec9e2253e5b19e424c70974d570842ef107aa9878c9e17e1413dfc82933553d93c1e9fcd0d301bba15f4de28e2c8f250b2e31f0934efb7a2cf64f0108c66ceab84bdcb5944e8219e332c5d7610dd)
(br 186
(pk 7 20 0x339365cdb28b237ddfcaaa73d70996de2f1dd5fd927c3e0d94ce64f3d848cd7d3ab10369583466cdb58b66f291794d0e046353b647be5b673569b2030f550cf8a72629ebeaa8722614fa1c56f506c5e02aaf300adb3e5211c9d00c7f7b93c24c4d79a87399eca77428dbf)
(br 218
(pk 6 19 0xff6b9e4d75b98afabace095f9377f7ebbeb682c5e9b49671303c49370e19c19ef75940897c2132c97ed6135a2dfbf33d5)
(br 226
(pk 7 23 0x11bfd3b96db2ffa866f4589d055401999acb44c09f2c937f9a5a6b9317a0c5b7d9b8af65a0e696a0ef47bc152132222d9cd0a084643a69db0d35f444b555068994e6b9b22ee45961)
(br 234
(pk 8 30 0x13aa01ece33627ec18bca400d9cf257fd4629a61e545810f2debd138268133418669b7ab64b7189abfd26a2c0b1b396d6fa186645040f7aa09357a5fd52fc8b2a2c4ec62f41c39ac6b084f35a168dfde9ecb73f33aa35aee8516010da1f2c6679b394eefe2a9f2c6bbbf0f4594e7994e0d2f568673dbdd5d94ec32bfae7b633cc23552d3c88a08ce8010fcb65d72ca5a82032fc99af344d00f0886f8659)
(br 242
(pk 7 28 0x186c29b19d1369b37dfddcd5c89a228e417582cdf842e36e17c3006afeb893852e65a902dcc6ca864ba555739e58932fdc34d760375519b39aeb49b6b0b4217eb2e674599adcbfbe8d69b57db26f612632d7e24e748e5b9c416d71aecede5f8ccb576537ebbbacbf225fa9652497996e64de387)
(pk 9 38 0x2fc822f37b649ab96386525b8889d3628e3c9326c957ced97e9bf5d7d06c9d57c03cb3ccba79135f84c49af24a4097e9baa65c1a2ccb8243939b709bfd7ace135fa9c4f43c6aec2fcf226cf3df74d5f01ac767553ccbcae594a73101bcf866d61bd9c56262784daed5b2e4329c2e7b46aed8cc3aa0b9ed6e5fd64ab37379973e659e43c264e33a6cdeb694e799a1315c80611979086ffb075513af8248ef2e6c1e7b630b9a146ae586ceaa3365475777a4f8ce2c9b29e081b5c94ebd6355564a52517dfc3341225fb5e6863751b3cca765d9568a708479658cb7b8bd75d61e7ec19bd7e3c88a6c082fd732e4b1b2a0e1cbf6b19e2cc32566c9d2d5e9ac0575068b25cdbaed1a6f6bd52089e127b6ad3718ad16de879ef545aeec63dc3d261c6cae5375ee188ccb6f174cc62f626bd78a4b194a350e5e5f9e444f78b2fc9c276bcd8349207dd63bdc2e0de1155b253e1a0dbcecba2d1aba59))))))))
(br 178
(br 58
(br 218
(pk 8 24 0xa1eaca41ef7252f2d3fcec1c6bd1806d38fcf29ce02655e4acd599c95366c19ebf929792b6af4719d3a2540e8765ff98e63cb849bbec762f4380bff0312b1b0f584c5ec1c4ebad74fcd6078f928b8bb1abf9c7f7e7366b74ad160e2429a4e8cdff0bad0d6b4883c8064edd33b09dffd05f2bdcff0394ab9199ad7d6adf3a4b07654ff5c2b7b87c2ef509267a9ed8dc49b665db5d7d2977f0e4962dc799f2ee3acd32f2075285ebe0b82e5f060b7d7b31af2bfe132732ad389f22eaa730ffc31453063fddc7fdd0bc9506774b994950e5bb3c9aaa651fb1c3c02639794b46c60f25c4f3612f74d6efa6e22527f89dd99)
(pk 9 30 0x129db12cd86fe39672d26f070991072674d69f8c85ee614f9743f29038731426e2edae5034feed0383d843e8af9cf6c60e53d572938cd8084f3cf7092e93e6d7cc27660f12e2394b393fc6f9b727e770e6ecf2be81b709bb25c09a19cd143a2b40e610f2df2176d7f308ede71a3aeb4eb5159853625db3d8a78c76c3cc26fa1cf2335cafb9a4f99d177368a81b383f977df57dd3358ccb42387267266febd5f4bbeb40c675a13082b76c9fcaffaf985aedfb9843c0f331db684049b90a069b4b669976bab3efe26ddb61174741742ecc3e7f96ec2d7017ff75a7e6b1fddf39c3eb31f37d9689c9c5378eb7fc3ced9bcb5a389dcc1fe7a78a12afe9f9acdeab0e69daf8c871f94cc2bb0ed8cdf9879bf985371730b99eeb49faf49c6fc64fdac0f53ca6bb2bb877c2a452876307c3ce2024bbe5773664065d0ceff87ce2010f0193d7ac1ca43a45f902e677c83cff01f6740bc525ca708f26dc7ff0cf9d40e70a5ab25301ce119b150ec67732035a26dc793fcea9f5e979cafd74a0d83))
(br 42
(br 218
(pk 8 28 0x16e29c20a64935156efd4dc4e4f8d551e22e39399fe0b79b5462566ca7feea4839c668c8d4f263aa0e70c2dc5d758efabf2646878d3bbfa353fc9a34ec28ea4dd3168cff4b099e452f58d03dcc25ba27542f0bc3c5e7c9b55278b7261c8b77bbb3283dee7b19d36ef44ed8bcff5a2c1c9d6141a8ebf555760cfd5aab89d0e77552794cdb284e2897a12cfdccd392aca7c97137eab7236ec265df75d92e7924df48a9b7b0bb18c4f69b73a01b1bd49e25170f2eda725d0ec73f27ef783d7025ae7b49553b94be79b26e7cdbbbf92ebb0073f7593b03)
(br 160
(pk 8 27 0x379ae1281c1e653fe5ef5533b8964d335fdde1c853f39dcde6dc9751cb63bddb3fd1d669bb3aefe9f268d77ac57887e52925314fe8bb147f03ff4f69676d51c06b473f4bc4f774dc9b36e67a2b7b84f7c4d293be3347277a47ef7c774ade3f401dd3db1a839fec1c3f26879dc664b94ddf37ffceb8198cb71dc81e3cf79cdbaf4524f6026f2787d1d106e66f598e023ffc80c76ecd592dc4bd3475cbabc914ee0684edd1c839ab85f3f9588107042c708ec1d36c4c1ff4b66f250902407141e2e22bb69f4dc9ece4f652ece9fe6dddfc9abe92e79)
(br 190
(pk 6 16 0x9f9b043f38b726271eeecca8b6624d9c0faf03bb3e7b304c19febea349736e81cf245bf76c068e89a47940df99ad5f34fae238df)
(br 100
(pk 8 26 0x234729b5d8e595242ec62f07f10fce75a6c3947628080c1caf25d9bee923a9a0e60600c1f9a62fa2399d7428344ea535cf537cd8e69e7af7c4fca0b2ed985c048863b8cb357fa131e8c5e378053bfa33a3d66cab8cfd5e48edd4d166fd0ba758381f8cf75a9b8341ee1e2126acc9b1f2d9667f2d00f7c062699d55d06abe5e5d3140f77c7f03c7c3db279db29d9a50062f26c0d880183c9583b1307d1dd2fd40c9d359987f80d1d253dfe72ae9d5991aafa79006eb079953a12fd3e74aaf81e37d4c654ebfe4e00ed9d5d93f3611c1f9a755f5de6aa386991ab395b3af793e791f9c74c583df95f3b64e92967f391)
(pk 8 35 0x63f9c7ea9bbf8382e5d82d26e1eb32f27fdcbd9b3df9a7f974f9d3f95d9d547454b1493dd71a4ddd99b9eed9eef10c7fc74062dccc3b603be847742cd31954d145d2f4ddeabd74a1c23cd93a0b023cd81758bd2f65b3378c6ba979e5d05dff7a872962400f3400eecfa1fdc05d2fd19acc3e11c3f565d6bd3782f345df7d393a7b13e0319af5ccdbbd49ebe92ec627f42cf0f1db7f8962df5d76ed88842ecfa345dbfe8d01bac9774211d5974808efd75f44279034f775c218d7623bcdb8433fd2e03108df08e337ce4d33a2f52d83a3abb276fc0e85a6f27af43a0f3ba1e6ddf67207535661f81e11c8b66ba4d7cfa3967fa5f886457e61a3cfdf91358fcc3f041ce8a342126b5cafb5939a383cb5f39ef4684311139de3bec53a7ce669503)))))
(br 186
(pk 6 19 0x14c078d42f757a2933bad9d291af46f9c7e7a726b0cda0d3a4deeb2996dff0fb38248af49d)
(br 66
(br 165
(pk 8 24 0x27d9e4f456383cae7bd1a12457b43bd58c4541b8f89c2ecacf078aeaa2f43bc417af4509d79638c74f123238e9cafb2126912bfa30aefc999a314d13fdf2d142239db5c8083ca615bbe27afbf5284a23942d62845b3e0f29b2ba52e3b1af566692e8a5a4d28377a2af2603309af9a76ddfc7900dab749d7e718f68df833b14b7a7885c1e50aa92e638bc98c5d4e2ab8eb5e5f6fccdd0ac9bf4bbe5d57f284c7c2f6f0bea974249d84ba942b31771ddc4629e0f8ac452bba1e078bdec5799bdf7)
(br 188
(pk 6 20 0x5789d7594ed87167879d84ea6135a5ca5174eacf0f4f12e3026213387a7c060fdeddf074f9e34d792474945d7e226b)
(br 169
(pk 5 11 0x97f49cdfd6884ed635c50137bdd7a2fdacdfd68be73b93abd324d)
(br 157
(pk 8 28 0x75895562c768c649b79c6748d4dfd7d2dcce27447418ede1328476b11ade9a383d145c6f88342168c792d6f3a746f8471993c3f235339bf9872fceb918cf89e7b491bd25871864bcbb3ef519080b3374f6c641b849bcb46650c8163d3973dfc131d83f358c962e13e984b271d09cf89c64264c4e37e136168d5726a7c502c7380c5670199401be7271a4513a1e0fb29340ba65a6f16fee7b703fe4f587198bf5c0796c5608f0e7badd1cd633338437ce026bdc8bc4e1f46a502e9d22f5b56832d1384e4519e938b59d38c1fc20f80fa9543ce9bf584909db012f09d72711fcc43e0f2e6e9fa0528fcc6ad2dd24efc629aa1)
(br 192
(pk 0 0 0x0)
(br 194
(pk 5 13 0x2cd378472849437c23da20187ce4c95f9ab271325d62259f7487b47)
(br 180
(pk 6 24 0x7fced897ff0f9307f3ef15b524ffd0713f1935d2870bb11fc56eb2d9bddf03cff8ffe9dc4e5abd)
(pk 9 28 0x17bfe0962690ffc91c81cac91c762d8ecadd64f0213afe40f4304e28ce7827d3012f0adbf9d3d1c02ee5ab74c90ffcdde738691752380bb3a5a2c7fe739bf9a3a6b380c2b39d0393972758f87e17008f71fb901864349d108681c509983ee733b474e850ffe1fb184301817023e630693f98060d006b6ace532b7833876bc3e0ce5d766a35ff419bd3fd21e17f7c773adea8ac5688bc1e28594ccb63f817278499c5e77623e1dd3a764d2d1ffe074c602d5f744d33fc3dd66f0f81e25a39ff4b89717624d77f016277412cbd30f2dc526dd39ee4ff37f099fdab3d11f83fc6131f1fe8d4de6433df0df3c865ab492687c249e2f630b89a1ea113c0fbbea030bac7fe7ff2b561f8bcdeef96c7f0f89717131d23b1e6ea6bd4eed79fc27588b840f3139dea8aa1bbee9864ac7f27987acc2efba6d5e8e3ac90b565cf56c173d8177456efb18bcefc193f29ee1ff674fb74df9ffc0f6f05e7f995a0313bb60ef94c6ba170f3d7be2dd074e867fe9f01e9b68804cc7640e4e8dfd0baf7490f93d8f280c0b87e7445626f9c646f93a9212f5019ce653f84733e13bba4610f4d0113a9815e6665d4dfd1a8ecdbb359e314b4977c4e7bc633e8dbd))))))))
(br 194
(pk 5 15 0x8a9facd95a3bbf92ec1c3edfebbc85376791a99388b3a2394223496cd767793a831ff1d)
(br 160
(pk 6 20 0x3beefe37c0efebb683476ca110c322650cfd7d35d2e6dc32508e4264eba5fb839d4d74d072d711c6332f117abc23a7e77d3a4be7864ef1146f9424d158ef01cf97d4a67)
(pk 9 26 0x720afae4a37df3a7ce9b5841cf713c4f561f09ddabc573bf9785fee6ae1e6ebf865dc27cdb790fca419261f93f4609ae841f4e4d89be72de7c8bd677c5e029f3be1ff14cdd29d989e9f8316e492e9be4c26a5370431a10c779742666ec273f942dc5bcd85bc529aae4b9deec65db36e36e8d44dbfefa8d2bfeb9eeb34743e5bc199cacecfc062ec50ed841c980a7e3375e0c7be54febed18b5287f99484453a08e37bb64a2215cd9ad3e9f8df5efe80339ce8ba64deadfacf09fb99c57fefbdce74d10f36940852e9c67a1273811dcec9d07aa7d7f57cee3a75eeb4e7eb9c1d9b274ac7fa7cdb9c456870781f5fd76da679ef0eafa349fff3473b627ad7e83c9b662ef7dee4f07b1a6a772d7ffac4dba4ca077fc568d27aed5f4f867dc1e4ee518d0eb4ee8ad3badff7b93a449f6ad749709bd4f6ff2eabd8de20f495532135693a76c9bafba88975dc0f1f9b709c684d3bb04b9d6e97975dd5e33bda1deac61feb84d368deefd4507a782698ca35e2af559b3d8487c44db95fdfe76d3f7fe2ddee22fd553b87effb18cb4ede49c37f324f5f4cec1cdbabed389f1b06a1)))))))
(br 186
(br 50
(br 111
(pk 5 16 0x50e6cb448d70498ac4f8b1ad4e4da2e1c1153d933bec9704d55eafc3f61)
(br 152
(pk 5 10 0x3d66dbd84b5d645619fdd3edecce5393c3f)
(pk 9 31 0x7b9a3cd8ecf5d93882634a73be01a119b15eea3441116c93bdf125d57a2b3917a4d7c92a7136247229daebaafbdc833f073f7519309e504e7c45b22f5abeca75ea492e7127d49b765a373c4e09c4ee535e87d94cbfa9bcd7af679e6d95f94e4fe344908dd2edecd8d66749bd73d54cf55227efcc01e15f3bbf92e0dc19f2281a4826b13f7075d774e88889b0193abd11f5236afeded93dde6b416fb592e33b766cbc527cdd17b3c97fbcd049ce366f515839ee9d0f3bac1c3ed9d73dc3627f773e097b3635e516fce40f2a26deeca4ebec249dfc1a4fd06b64f5277d3feaf179ebb2eb7ba7e09e9811850ff05d35e9368abd2de8cff369df634f157a1c9bdae77f70077e41531eb04a6f120948ec9a6f5d94df35e77feebfabed9a1b39ae6ba946bd87e2d0d727eb25ee0353726f1407e6db2bf0fdefaf2bc49eb74d7ac9eff6674f14306c50ae8362412a67c9abd274f5452b81b4b8ef949e1c87c3b81d729cf78457c099f67921fc3984d6921f9c53eeb2d96899bd7e0f94f3f01098aca66b225df72073d66d5eab96bdc4abe09b5936f690d2404bc529a8ae2f3594e8a716bc3d5)))
(br 102
(pk 8 23 0x1ee00e6c9b55bee5d8387e2760d254a3aec7e8143b3abc15e6c987c32f0e6203253eaf13f51adf69f0ff649b7b0539fb6437c997f31fcbb0727e292623897ff9977b81086139f1ec7e6c899e66606c2679abe62021f9ecce94713a6b06cc60d46ad0f526b574a66b1477ba7d8d0e4baa9ec13c2c1aefe441f04e7e834c66cbe87fb23d72e5731f42f73d976f7ba9f552c883eefb57f7a8bd14e24da7a6ec77587c4423b27bcd0d65ecb2d4fabd24cba7b362c036c4f72de3e9d16acbfe6e84eb14238d3e39474dee9ed975789e3e6f27cbdb250ea8f345ae89fab1e1)
(br 86
(pk 6 19 0x9b1becde7705bdc3e9f3118df69f9213f54398c109b3476c77b9bd5ec73601c24db1d514bd80dcaa02c7beafd168d)
(br 92
(pk 5 14 0x7b9bdea12d98287015f93f360daef3516494167)
(pk 9 29 0xefef772e128a6709fa93fcf633143abccacf63af6ea1d5e933e834593424f63036397ceaf98b0b3633c82c7dd41cc70d98576ce63b46c3ebd3cc24124cc7aa1cb1e11e7d0806e0211d8e490926c2a1c0143a0e5d9d9e55c4e7c455e1a776bf14d9643bbebafd25ca62b4567130e5f62eef3af4218cd9e11dacf75e83610c66bb5a0992fdd3c90ca404c853e7b9fa6f2fffe5b75726f2d3e5e146782614bc29f73bc3867c86a97ebd4b3e727364de309be76167e2edf3b074399c66c60db3f2f0681379dbebd60e4eb2872c6bb8400d7e5d0d9859d06cf8cc9e4eb10ce177eb5f9b43ad10f3bb3e3cf0e5d8cc2fce9f8cc339ad6fb4ec29f8cc9dcbbb6bf3175cd20d33e7e25e14c5ec5d9b7cec73a2037eec4ed9357af50f9e6ab3f842606ee849b525d4f1364d2cc8597923acfc1334276cb72e9fa7c06e5a62279b461a662afbb3de0cde65920e330c757e7b28e2ae141be88acb17dd7887d5e923ac97ba1f2db280aa84e17421c9ecb466beb1c58b41caec27068b29f28451d3f198391f5e8961015f4ce71669bbfafceef1315789f67012d2ee7ec2b3c6622c2be8bb76c9b1c90fccd7bd9)))))
(br 190
(pk 0 0 0x0)
(br 218
(br 110
(br 22
(pk 0 0 0x0)
(br 202
(br 42
(pk 7 22 0x2fac6bab7cd91f2ef8ba646aaba492f86cb0bbd0f05dcc35daa2ea0e19edced87d9c94ec1d7ed643aeaceb213c28b3a61e2a9cd959e3bf4808581bfd3f48a36c207dd09b584f3903f65163f10fae82a45a6ceb83f3be19376b23644cbff615517)
(br 86
(pk 6 17 0x3161fbcb5de5ac71731c99879e3ef088adafd7fd9e04ff3883fe38720b2a95f845859efd63438fccb5450ea82eb58d0e43b99558a0b3c3c49ca8afd553d83ccbe3b3)
(br 76
(pk 7 20 0x11534d98bb73056689e60f2e89e1b30f9e6c6aca0834847a5841ed9afe07dacef14adcb9659fcca9722987041e61e159a2d92de6e65bec24f6b34477a2cb749292ccbc1e4587f71772c45bb86b696ee25796ab2ca5230d77b73d17c52281b996b722c58bbc3cc70e1626b668d83c0fba712dca55e3f)
(pk 9 31 0x17495aef165b1ce692c66b836ee2f35ce987f965b87c2e267488c8303a362772ad254c3cad65d02aa61bed5e9bb2c978a734963ca0f1deb345d08cb86b71d4ae013b0eed132e5c62cb6365fbe5bfdfcb696ec61f8eface10d64f3c6b01226b9f9836c1c9a03740e6b1177f5a2ac809de1ca4ab7e789f7ae54772c7010fc16e1e1febe59f6578ec57399ec243f13631deea53843bb183786a9942704b45e0f59a23bc0dcc73ff84e252ace5cca5beaa1f8ef636ba0baf7f5f80f039e5cb580489a78759d061c5821f7b83d8888ea3f22e5ddfc5acb25c23b58ef3ec178bf587c1f87b1898b48eb875c2eb11058bd24e6491f81248070ddd7fb2ba9baae0b53949789c4edb5c8d5978674c063103760e13c259d26f721f2914a1ed159a23bc0d3c35b8224d8ca57ed66ba5c87efe5dac87ce196b3c057e012f438594b651b099f315c7f665d8b))))
(pk 6 26 0x15943a1eb24eadcbbcf179d7e3bd9d728b4182ec56fb298f2ac3cb6116554b44cd7069db847)))
(br 180
(br 112
(pk 7 18 0x62d7fb6130815517bfe67cf5fa08421192cd662afb2cf97e440933c62cf2c23ae55eaa6b2730964b413b67966211d726b30abc8db69fbbac2b9117a436384b1bc4cb6bb99996ec80466cab968e5fffc1f5a6bd98784585048d51d6389d66674f93)
(br 113
(pk 5 20 0x3312df796277ca6d8ce2af4f3ecb6e9b2d64b9671aabae61858ce8d5225dfb1aaec79)
(br 117
(pk 6 14 0x1149fbafd2d3d10f67b649ec2672bf2632e87679ced93596e5cdabc9efd828a907115983ce652bb72135fd502696565aff9892e9b3394bbf8723ce3)
(pk 9 33 0x243f53b8c34b97acc4434df2d79f32ebcb5375c85ecbf43744d9c921b5d160f55de2c75fe303f5fb5ee80b0a1cb572c757b397a89b985aa1b937ab3ddfd689cda73365df405e1fcf9adeaaf673772d48c611c2afa1d16f565c3e274d99f0ea80fe7daecb672c232e4f34eeb0a79a3a19fa8729612c2277cb631de66ab99d1d0e5dfc69f2c5e628d9e68b35b285f6622825a1a73ef5176e5af5459e1afcfe5f96474c474e4b439acb5544d8c9d6742cdea669b3de7c972d4105b5eeb1872527333ad300699f114157989acb72eedd8659979eafa2e7d96ea1cb57d35aa89b19e4615f9acc4b4cb4c733673755eaa26c71429cb635b863d73353827eacf451e4a53ebf8d2e8af38b2ecbae6b997265be3014563b0a2deeaa66133caed3cb332fd58d7673610fa0a1d72d91ef053e26b3bad85dc5b87d8729747e30dee669f33a3abb2cf1c79263d594979f5f5728dcf30b3973aaf0f96e53a34964fdfc50b7b3196f75f8feeb5db32d58934c34b116167a2cccbfaa550233dda3a133ca7c9))))
(br 60
(pk 7 34 0xce082d72b687effb3d0622525a2c84765cce4989c5e01598b2cb82c3ce6aac68b4d9fe2cccefc33ebbd97e174b04ccd1653ea12b7e4ee85e409887c5e71de6dd66c71644cb4dd0a2d1d0e4b706cff29f097ecb8716a665bbdcf639e8df298d61479)
(br 40
(pk 6 27 0x19acc218bdea37d74b3a20da28bcba6f5d1aaf9eb0e17b581f72c3cb24ad1e64d540f4b5f96989bc33cc472ff0a33c098e111b9679)
(br 30
(pk 8 29 0x26e106c9e1f24890069577f1727dfeaf85b89873a988cce60bbd97929c96b90b729c3f924b969a6d975d3a9852d553f868ea2c46b7e25c2137f7cec1d6fabe4d4d9fe3c99eb209a175bacdd73eb7d72fd65d94ea0fefd74ba174db2a2c270968c52cb32d7b27ea9cc8dc603f0a6c9a7fd64c2a78341367f87efd1ff74dba43677acfb0969ccf6b9cb47506a2cea4b5670a0520b2787ecbc9675a2616ee5dd986c2592cd16d616a137eaf41164f3612d54e170977e6253470b3ee8367ceb7330e51d1e4ce9b5d93)
(br 112
(pk 7 23 0x41ab700d06273b70860f57d5477b39698475c82344087b6406b19dcc5070d7e77f5b8c71cbf6b1796998cb17b643936e0d1135bafc364c1b73a0f65aa8474f842b31344b4c3909dcb35999688a366b598bca70e41a21b13615b8bce31e7c23274c4d6ce4b554a713452e6cdf802ca26b92d359873857f7497ee35b089969acd3eaa59475850d3)
(pk 9 25 0x66b727d25a39b33f96b9614a77e8bd6e27ea31c9df95e3f0bf652d41b34de18f215fcb59baddfcc58e1fb3cfae6e89a25daecf9b70593ceacec729cf52665df92c2ceedf8f2528b4faed960f01fcfa1f2d16c7279dbb3a0ef6cbf4f9b7291ebaf966ba9cbf13a59771aaecbabf35d9d0e0e6ecba04bfc73ce838345d5f9eab741b3e15674198bfb36351be625a274fa099d777498d30b7676387eba2fd0e27670fc34c4deecad907cfe788719abd068b07ae5ae9fc3aa26d767c1633186664c015ba7831f0ed536f75d934b1270dea23974698ba4ee4bfab14e62ecda0c9b825a0f6c9963368d5757c520d5f92eabb0abb0b743e5acd576c80b383fdc330b22abcb74f2fceda6d852965aecceea2e56f932ff2c1ebb8d0fdb7efc2396e6feabab24b9b7085976157676c698106a0e72109370ccc987252bb4fb0acb4b3dc969faa73120cdb22554b49745b1c1e9b615ae3badf18b70ce0f0fc444e73f75796992e1a65a92cb92db3ae9b555d61576bf7b2df1209cd37ab2aafce798366dcea527377f0773ea18099a7721275258472d3ba41c643717b1bd4b27b2dc974743924a9c7945e1)))))))
(br 226
(br 34
(br 110
(pk 8 26 0x63c508df8a47ebd5791b6f0b3d386c4d062745fd32e792cd7ecb45a0d87ac0edc8277f363ef64bf2f459ccb40341b083f0f22d789c2f9b32cf25717d2652af07f96179bc1e29733589ff5727fd566e6e6177c9b866b112351e4ceb38acb3daaafa9b4932d4ae4017ea369a9ad5524f62f43acca73a9994eb92ebbf72be088a4ca5057e67419689ccb139b0e5dccb0f69396bbd7ed3acc971872dd42effb097889abd0dc975cd4678e7a6ccb5aaa1c8b96a0277418462a6d519acbd5a34e75332941afcc24d9735986cc1faf444a5065e13af5de011c99cb4f162d524332f3be39054ab28b3597f6673474397f8eb9e2d70ea8bbd9e9717e8a5acfcb45dd96fb5cde273b977a096a6aaca4aa9cca57669f2d161c964bf3cdd)
(br 180
(pk 8 27 0xd7014689d043929ca4f32350462f3758c43c17258ae52a706ccc8db35518ad18666bff9d0e1197f1661a099ff453924c7579adfa2ef17ae5a1c258d97555f92eba03f5cd697a3b0ebab2277fc04b52188b39164f7872bd25c8d4b474f329d0eab1401e66c51ae9ad49a6f3be1bf42357cbf228e89c3945339302e8dbf63094537f6d33da0872cb96b5cfd033661834e6d160f599e6e92d39a2b2e5f8ba0b5e7c2d1e86feec69efcf2b9)
(pk 9 41 0x5dd39d47a8cd3f9c4566fdce4dfc9a4c4d31dc2e1b3de7cf593e746a5bf06a1b8ce6fd79c33398e8c7d943bf40493337e9bd77e70bab2f747506a0d052cff046fe348b3e5daf8613326f3046ef8b2c1c034bb1999aceaaac77a9ec24a4cb35dd6785cb7e0d2fff467446b064d5e9960319c932c98442afa1b8ef3cc130bab26646a1b3fd3eb3a0992f5ca4d67b097eae85c97cba2c1375c7f7b9feeb6202fd4f92ece311c86859d1a791345721cd173a4c5e4f556d300ca58cf61725d057a4d0165ef6daec28b19d41a1096cd87b1decf761d77e4b41a4d2fff58d566b93cd8499ef19d4fb5d1d08559339ec390ba2c975d8f234c5992d3683ce50ddfac1d7a4d06d8d59a633a10ad17ce7b7565a73383e7620db38896a1cd6ace5ebb2e7f99776afae4eda9a27fc728e9e63c92e8de840048bb319eb81bafb3e59db3cd7eaa5f93036973fc4ba0d4b09bdc9745a6eb44f61c94c6a3a1ea059cf25b7d)))
(br 123
(br 121
(pk 7 24 0xd719a4f09db459d57ee9e19a7cb334687593bf2265d657a35cbf269b7b9ec8d5d0b2f0d854b04ccd4e138e84c277e676b867964aafc90e4b357c4e0f5501612d45842cb0577e95855f4397bcfb2d33c8b3cb00df894d62708504b52c4d845cbf22e4dd98501b9)
(br 139
(pk 6 17 0x17e82ba2c92c4d54c204779255fbbeb682f53375873df92cd9364e5fb59370e2345a3c15a2da0b2f8c82bac25a679)
(br 109
(pk 8 40 0x334c992d7e834212533a7cd7013b6ef89d7a2290cd67fabebf3a92c6710f2ccb4fa5c00efcf26b9acc44c03c299fa7115ef2cbe689a2c2ff9a9a23edd165a68eb1abe2cab237d9a6be8cc963397f9a04cb7bb1fedd09d46746a31265f9397e792fdacc34b97f569c8f77fef6d06a437424d57d8525474cec39c9f6494b19997044d21a6e31c2273592586cd33ab1bc44cc6cc5c19d0858ad0c21e05f62f74a096a0d614ce274592a3a3ca7cd6f32f47265c5f6ee9074ff858f981ec408bd7a9b969a3fb6adfaeb48677e09ac9b8070b5ecc8b1961a29a9acc58d7347382799afdf67803ae4cb36735f1e9c8c722bd74d2180396bd15d3774f09675725d04b2668e8723c969990433592dd2ff80af793fcd55665fcdcb55913bb)
(pk 8 32 0xf7358610943757d88bfdb34d690c968d5dc1cb4183c4e224fabec292dfb2e16f88bbefb158f9a34e6539216599a7c97ee926702aa13873dd6ae4c700d7e67635546aec46f411269a5f93e2e8b41af505ea7b637d89c44d6abfa5fb2c5a64358cdefad258c529961b01419999c5c324587acd97b85d068bf77cce4a4ccb17e986b26cb9feab9c808e770c880473992f28eb0a1c969b2e8b1de4a4d75e15caf559539b317e1ec1d85254599d0682cb1977e74b3ccccba525d8e2d90cbd0f0cd3e4b97809d0a5898b8cbbd2711044649a82ebc3c24fdc8581fcc992abd7624f6c632c1c9a82acb0b2e79))))
(br 109
(br 110
(pk 7 25 0x26aa5370fdd35ebfe9bcb3bb0c45855e626b2d411656fad315b9676c31cbfb03d6c6265e6c100e5c235f8073c0faa639880934bc1fc587382eb12d79070bfe137745b3f470bc045bdf32eb6cf4594d04b27daa9dc1bfd33dac6d377cbca602abb084a0d985e8d91332cc9d1d0e4792d3)
(br 100
(pk 6 25 0x26a713ab1df915798fd3078469c8236a9690c3f3ccee25006df0842324276c34ddf26b4706d8e165d738659ad2cf5c3ede7cceab9cc8d439)
(br 112
(pk 7 23 0x17ec504241ec6aac765cce2cb3c0f2f41969accd723cd7eb32d67bde4dc746be5f0a3f39f0d30c4cd064dfe937ff16d57d9733810f2ae3006fa2f31742834753ef30ce07acc2a1b799704536657c9cd646d96b73439)
(pk 9 30 0x65c771dd9c4e0087e161e19b9a6c332f67abd7f968ea7cb4d613b1d773e02714dc975655e5a6bcb3cc6665cb268f8402b325d86e459e5df51d2cc722fddd3757b1afa1caa96cda512e7261ad31977ec2ba14dc068ce87210b5d85ef12e0661f8677179bc45366b2d4113a567a2d5f475d0b0abb27f2d9c872967f985d4af80bfe9a5ee9bb0cde58cd06eb3ad6d163a6bf9f5caf53761619960466015caf58734c961e1ce7c8b197e4e173a7cb8200497be0ed7f00c66cb889978433f717b9682cba597af792e25cdcbf00c9c02bf83b44531ee7bf2c3d3665b388bfe7508dd93f9700b9cfd270072d4325deecd37da6e0b6165d2d0641c3ff96058c9d4583d7a82c27518fdae4b4d9768c8267eb12a59971d0839f5392d34758d9c8077e59a0e19c3dab4d8889d057a109be458cccff55d89ced8b217aedd2c755c1efb4defd8ecc25e1d5125673ed646d68ee5a2f3788a2c4e8269fedeef20f79ceaacaf4b4cff57cd68e99d3ef335d9e39cd176b355d0543178aec35672c94d6d3859abd9c95574100bb9db2febe59b588a2f2cf39f0059dd417785139dd37964ab7cdfced934d6c39f4584679a0b5e0d30710afac6aa5a5a6c279))))
(br 193
(pk 8 30 0x17cba7f2d0eb3178e63f1167aecd68d2fdec34c3597bd4ee1282bf45a1d9e660babe8b13acd0e773de1cbd42467d75da7cde22c2a6ea97f8c9b7b809bdaebb74842af82357d89ac4e1cb0a4d339300bbf4da7c17cb27bd6473b9437b299cdd250e08de44d69459b385f0b96028b0e4f675474a76bb0de2626b5563578b2262203dce07d5cf1e91fcb35b07fee07b983faf0b99673826602d9c9d06770a59e6cb4cc864f6c6aa4f1332e7cd679)
(br 207
(pk 9 29 0x17e82c2273398ecc0554c30f0e4332c98cf29e12afc055e274f07aed2cbf871378efc9a4319d41ac2c28f2f125cea732933aec33cb0e408d2c53ccdd6277fd2bbecba3a3ca43295debbb85fda932f1672465a7e17ba0c1e12f5decc3b9e80d0e5163ca1c7e12f24ce7b315980e7a7c331ac4fb343cd4f7857d92d14afdccc36bd532e7d9c9d78ccb9b12d7e9b3796935d6b30e4793394aec9fa8d9013119e0bd50e5ab392ce4f6c674c4456ff9ccb5853ccce4d26c21c8920cd68267012d2861e1a631be89bac4b6619e100c199bebf98bcc675f88c5fb780cd95e2f33808043cbf2cacf3c391710e3166bb83d5e2fd75d923b9aa84b195e4d8500d7e9b5c8f233f7c3945b3cb4cc936824d75acc6665ebb19ec4fdebacce19b5987541e55c249b31713e2e5932c6b331afd47faff19aee665c69997d099776be8b29e35accf26bafd669f165df67a6c7933930a74a4d4175b08a1e1bcd16d741abb4f872c2a58a5ee0b87acd9e3b9785e6444af1261a597e790235c7e12cf4697f8c9625775d937ea139f87f9)
(br 228
(pk 6 24 0x266c80dd2c2616277c36f9ccd1d30f2e12bb41a108f3670e4e85ad67a3a2d725fbde359e401a2cf30867c6f65af4b64d75becb404ed87279842b94b)
(br 235
(pk 7 22 0x1f6b92d59a1c5ece824f2d0159af4e20b11617594e4b5519fa97e33610ff3cd773019e5b1d71de6c1ede719c9d975f459013aea96acc5c1786725550e7f9d51af157a0d5c99f0f1827ae5efa389ccf864cb918c3f553316ecc790e747096796999)
(br 81
(pk 7 28 0x134cfb388bacf35f8833e273cc7f75ae5d08c89b088896cd1d2d33dfd3075f4f2d7e79b2effe8eb918d7c176ef67ace936cb2c89f3edea67ae2f3d6e4b3c6632cfedc45b39e4cb8e4d74dda8c39b15c977be69ccf6bb190fca59745a7c89d7664d5eb4d35789d0572d6759abbf19812fea82504044e0f0fc4566eb5513198cf8e1c2d1bdbf4b)
(pk 9 30 0x13c3318ae4d6f7967bc96bf1644f31a345939e8e65a6ded721c84f3353a50ccaa9b5980926e53c5e1f8cfd65ffb866a4179a199e619a7926e777797f9e1669f72dfc31a7894b416af25bd87e75469fe6f67a0d08585d1d72ed89bb9126b9e40b5fcf84de3093cc053e45765b2983d724d617596accdfc4e6726292b8960bfecf25c537d3a9af1a27b99c49b120b1161cb635529c592d33de4b1df4f3309bb52d1399f0c1ed9266199fac9b13f2d72edfa8b9414da3a53d0c392d33de4b3cced869afaaa66b58cc4c63d665e117b3683612c90569bf808c6cc5cb34dafc07e2d4161175565c6bc729599ef0e67ae9b5f9af763dba936ff0cc9e8e4d9e4dfcb4cc8255e33bdb3ced94e4b2d33baab18f331253304abc57279dc5e798fe5b7daa988094cb41e4d7589d72c26759932bd7f3e1bc9accf668e9e3c99c0554e268f975c94867522cb0c4ced92d567d77ea14b381ec2266633e78a4f25a664099b6b94c962caabac665a4dc1613580acc5f4d3)))))))))
(br 234
(br 34
(br 110
(pk 8 25 0x14ae43f6716e7cc53045bc381b1705dd58cd65aaa538b276e260f84e084efcb3be9861b1049d784c7e09cdcff63e51ff5909a2889ede29252b74d4265908acc5e927b2d636ad05555929d7095996a1b96fce91aafa92c7165a339ab29a94b2cf9826cf092df9d1bcabd571c3f3ee6a0fc5397731c42b265aab370ff1fd648abe967dc67933ef1ada127b17aaa6aac9cd16d77509becd6872d41295fbb9969730c03843f294dc1b209f336569149afcd9c73ef3c445e006b5fabd0f551716d5de7bb59dd5e3ef0c86d58a60fc720ad137c35444c3663fd9622f12f04f5d354956554ee73294125cb23ae785f1774cc79)
(br 60
(pk 8 30 0x59841cd09db3ccc51ace87632d55164f79db9fe4b130269dafd93258ceb34cf61a646a10b39c33ef2c2e52efe6181bcb25aaa1dc425e10fca445061f39969dcb7279ed5ec6d943e38bb8e877a98c96bf2ded4fb65e8cf635f0ea84c97372ef7f3084d8b3d0eaae265b9879b73fc06f0db261832d4131ecccbb525ba862cb0d906e11664d689645b21ab0db125c135e0c67495684cbe0e494d36e7f9dbe84264d419eca6343cc2383584ed9fe8346806d959b38ab852e8b3347479)
(br 40
(pk 7 29 0x2549886cbab27fb3925ae56a4d2d2919d5a25bd99db1160ef765df39e6951ae097fb2835e84d6f97946ca5688b2acb2ebf77f1141b64b70da2cccc863a6dc972bebf8d09eb71880fb9e68e9c59e2c89dd9973c862962b96ec1c9a0da2cff4ae1)
(br 250
(pk 8 42 0x136c2226f017e9357a3bd68be73ccc504b7046cc594ff6b487660f0fcee5de175d5788bf4241d8be7267f9370842bd4a91ae1b2ccb0d96e25c184b65e196e799cca5df65ca75be5ab343c109b3999bf84d1a8e8377226afcf329e7c837613498368d5650e7535b1c08c1b3ae1ba19add1d5da0f5ca1827aed1abdcea4365d5e75aadfc33a9cca5ff3c85dfd24590689879c986ff4689a259d24a9c262109b3a1b999b7564974753e5b92b967b16f76572a89a353ebf256ec27ae135f94e5925847ee8b002953db1ada2b0da0d55f3a86fd45b0934674d0a084679b396e2679)
(br 145
(pk 7 34 0x120f7e622b2d4da4a34fb7235ef4d2c1c9a2cacd12354f935c9e68b564db92e8eb2c92b72eeb94ebb166b7317b0eb8661cb2fd4e736ba3a2e61b5c6982ce7d8423459e7751ad7279ecedd544d9cf24b)
(br 109
(pk 6 25 0xd986fd06dd3164ee6b3311235411e498030eba5884889bd0534a541b36e7f92e798962e3bd7a10c79c28ea2d76006fd9d2a82af98b2e5e4231145aab29acf30d39f2d)
(pk 9 36 0x1b37e2cb294c9510da3dde51d57cdfd83935765babc792610a353e18dfb2c364133a7331eb83363bf445724f2d1e4987e9a9cf779bdb77f564dba2c9747467576d74f842825b8d3021dfb5ca51d25d16bb65c790af53240d93398675433c6ce291999d033bf26961e57e9fea7ce3210d87e4b474e676ef9d3eb96bded92e8b19d5d8f2f78cb82f6041c84761f015b5a38ad2a86e4c1b6599e196e6dcea2f3bbfa3a4ba2c218f29fc25fa6cdba7ca74d42177f6b92d96b919d639052e2688c70a3a1a62e0677b610934795d9318b3a0d165fb5cbf670db0cd205386d5f26ae70cf315809681b624ca5dfc972fcf28b5d84c4b85d8c4d9e0905cc59889bc795db093aa32db2c6cfae19a7a420cef6daebb4d4a4796589396439e497459cd8cf3555f916cd9c63dfbbfa3a4ba2d769aa7ca59696131f8ce5f934f3e718666730fc9676eb97ce8ea7daf7b64ba2d763cbde19c9b725b2f0d8e7577f25d16669fc219afc0d8792ec276eb91651d0d317184de1a63cc10fdec3a3397e19efcc4045943aa368cbf22251d0796a0aecb7578424ccbd71e41b32e7c12a492bfaa1f9cc5b98bd9768d6ef2674096af2676c8d5e27143777f242cbc33a87e4ba2d04ccf69fc257)))))))
(br 110
(br 202
(br 42
(pk 7 19 0x26bf5b57a0f4a9663f61438fcf62f3984f65d35e81e2ef44c78516138394c2ee3ba0a921c24c3c62f113991aa085ccdd93b8b54a2d87472cc1e65c165c4cc3f145c6c82d926e2f26f16335a471361d54cd330d4eab96f66778a1789700c4d7a1e228b413bdd)
(pk 9 32 0x1744d70c4d170bc5272bbe7c9072fdcb6c3709816384f3fec02e6653b04d8a98ee32e36820b06c1f81d8b1d9eefb6994f642efcb539172eaa30aaa1b935df6c9d16ad9e3b278c14d070f0b35976c9dbefe1b2bb860da54d906f2b3d884608f2ed60ff05a391b1f2f5e6c64d0163b2ad1970809fecb87cd63f178b5b211911d24d9f0e1367b3afc316101115fa572d490f1602cfbaa5a823e16f4c6102567b25ccb047774c387006e9c4168729cb7130e9964d5d2ede84bfdcdd9a453de130ea97f0e6789a0a1dc4ba0fa54234dd7a678aaa2de1cf617ee2fe8665b15b7f45ff485fd333bf58d9ed9611f879aef13daaa2d24a44a9329bf638c70f3f894aae53934aaf559ca63822900cc32662b7c9a539b909cd4e2f930b2e7b5395ec370bdfe2907aabdeb2618a163d94f7f2ab3c1612c6a72efe7ed65ee7b6bba996d74b831d72f70d9476bbc8a8b65dcf453dfd8e827b0967ddb3))
(pk 7 27 0x1347e2f57bf4ff3d89b87128a26dd07eb35eb673cba035fb3895ef87ec24d5ed64efacca766a0b0af45cb3e9967162cd9d75858342cd9d2ac2bf9b0d741b8358e5b2aa969ac593b713))
(br 80
(br 50
(pk 6 28 0x33cf88817bb3d7abe610c9f8a5bb64ba272d867535bec27c3c46edda08127f9ef113587e71cb873d634cba7b094e7b6313552d)
(br 26
(pk 8 40 0x3e701e5abe7e6be66ff3e8d1377e6f3f308376fe8d4160f433dafad7458460939706057a7b37f342beb5c2315a2d043601b967259db8b222a4df8887d0ddb263abd245e7d9727849a13aaed1abf9b0f2d044e8b37f259ed7d6bae4238349f33a31c2c604dfc39ad54b4f329c61c11107a0cedae9eef3047973deab3c3117c2bf33974836ad7e77312d11177a9ac099a6a732e350e8b33235ef)
(br 10
(pk 8 46 0x5be71783a276ca2a49fecba0bdc1b4751612f527eec9f90dd0ab210ca72f782eb7009127976bdbe621bdfaed9745c1a41b7f361e5b09d4cbfb3d844cc335dabe8ea2cf7867cb0d847aec604e5c3987549b6ca0b5dac334b2fde66106d7286e6b1168e834cebe610cf7aed36afadac2b214f96e8e930173ccd686e8b5f99af996f8659209e68b6cad0664deef36ece57d45abe6b3fd596425baed3ea7)
(pk 9 41 0x435ca1c017b8ce02decaf50f0fa48fd0daf48906938261cd600c6aefd7a2b08437365dd714c1287845dd9a2b745cf8f567e8401c6a6359397cb475867b669b1aa969e605d74344f6ecb4377420da3402cb7ce76d05ef5fab27fb2e61bd1ea04b2416b43996b43cdd0ebb2cbf158ba0b56bd4396878edb0adcc2ce8b330c482b900e14377439a66b439aeb4b733113cccebb4da3a7bd6d57d854f9304ddf9f9ba125f0741a69139bf8c6be824d3ae8b08d9dee0f61a4a6c1a2f77ada2b399d59d1abb1657a41b1113db1b5d043607bde1d886cafb552d13f7f0e15b5afa4b0ba1e27bf7a8497f8d67cf6165cd879652fb554396889d51a10c966b3426febb45afa11b5d05978349fc2799db8fd01007f3b2eebdc2eb7d7e0da1d7a6b5ef2f7797e0f5ebdd8486ef37cfd09ccc37532e3461d77cebf15de8bdc1b2c846b25225c1b35bb73fc79b3b2e8b2dccc31c24f339bfbdde53564e6528eb0a10d76d74fd34431008060de118d34462d08fe3b413b7439acb73de227999ada5a9b5f3086675da3aafb0a9f2602e37dd6ba2f2d34b0becf3677baa969ac4cedc01846bd0b9acf325d7e8b3376f2104f34d7ea7))))
(br 60
(pk 9 41 0x46878afe07e3ebd9b4725c4b80d162f3b0d7f962dda1419b73a8b7834ed9e63db9e4d762ce87633b7164b554ff29c967bc4c684929bba105b658b1806711d8fe1f6724d68a54fccd95dbf19d338c8708087c4e534adf4aafde7862d8d20dac81b7bc18afd249b659cad5062729a56f806e870d2ccb109b7186e9c5b2cf5fa5c26b3a135b896c6ef87cb76c98ecd04c65e5a87679ef5ff7f036e85dfd590621ee96cabd24ee81c1bc334276d05f626f7c25d4b97ef797e3e635bc52fdfe4681b5fbbf99c97112d41a0dd750f326bf3ed3c2dba5e9261aa130213cf24c392e32f09680bb94fa9258d0652ac9fe4b65d4e29cc4b5ec8d35f2ce6524b92d558ef704d97aebfba5fb5d593fc964d53985ecb20d7fbc226138357ec4cb544426b461021e612c804c52c02ce2e8b33)
(br 40
(pk 8 28 0x24acddf5ba0d31564e606c5d7486e5d9dc5ef9f1d5fcb96606afd1796c316f0eaace10cf7899db9e62c96f89c9335c1ab4583be706d7a83565dfd840d92ace9746afc0364d6fb075ea0cb40568ded8ceb3925cf37bc656598ca94b0741bbf85d7a0da358442317f9961a2659640be5adcdba2ccc672eb5fd4edc2192e7f8421f849ed8d544cf241a26d94d26b2dc217bbcfcd7ecd31dec1d067fbe757d6fa2cedd768d6152d1d)
(br 112
(pk 8 31 0x66c224b7efdae6191b5f9689c49ef77f4db5d729f0c79fcb67378f81f4bb5cafc73cc224c4d12ce996c21f5fc1a1d32c65a5e089a2ef89abe6f63afcb3a9a42104f7ff3d308ccbf26309995c8619dd0662436020f961302afafd665a1e1353806ca02c3cb7e89a22f39e659d551300bf35be4ac1a6110846af97e1b36e19b2baaf48ac2fd65b30369f25ddfd96d63cd6996bf5392fdcbf658044d6eafacd3e591595be151d0d3)
(br 109
(pk 8 30 0xc24d079fe6859ef5c204ed8ef5f377f5eabe8b4757e3c8cb6725d867cdb8f9c9b17b879bd16229b13a0a0d7cdab1deafaf51d4fa597e4ba2ddfd7af77af9b39474db8f234c8370a07f97bb026f5c2053f72617a82ce69f0f45a6c44de059cb476acb3aac92e6dd5f5e9db615763c96414c261e96acb569506dee7ba5cce75164db99a0d7aafa2cde22274daec79aa6110c3163813b64d33b0abb5e9bc793d5849b9682410117b1dfb2a4a93897725fe512e670b076bf3fc34d7a6f1e70f1d997ed606d68fd5f9dd05d3748b21080999e68b4759c9b725ddfc674572d5cb0abb4fb2def)
(pk 9 36 0x10f06bcd653012d3b8bdb222b3334d9673e098e8665932e9eca5b8f24d961f948cb26e359c337b96ecbb1cce9f092625ee6497f850135ec7551e53646a710587f86cacb4fba8af3353997760b7efcf3c326b92dd1d4129c6758508467cb564c3ce45f937ba6ca7474e2b545b0acb7525c4fbb09bbc5027b199aaa35df378bce59d2697ef7af996eb90cde619a9d5f0849e1a3a52efebb4fb0acb4b398b714c278cf3079d4973339aa94a7f5c03c7989412bfdc5e638a7165e19cc2724ee39d12822ca6e0f3b9cc278d3ddfc0b4ba2cd099948f29fc21b2662b967e26785842ac9fe5f8129d9722cfbe5ae5be1b2d8555379865e65cd9cc2fd372937894d9338abc9ed721b93f7ebb77f1e5976a27c14749745c907daae42224d2679bbf8092e8b6599e1208c50e8266058ae06904f28e81b4bbbfa8d730b65243fb357ca7619ef259af2d7e1a6aa6157e792d7b))))))))
(br 242
(br 143
(pk 7 27 0x3deb666273a557ab69cc451652cb3194caa1e8d652f03fd4cc221d2d13a0c2633047ee1904cb19a540e019931c6abf3c52bf3c85ebf8a46a54b596ee04d3a733fcd653459699b2c45048b9ec2996a47965f709dae22b7cf7aab292c4dbc933e0ce672e6c2bc67dcff483b075e9bd76929b8233a95f94c7e930f398a62c824e5a83599669630cce289)
(br 157
(br 123
(pk 8 23 0x25de8cd1a2a72fb78bf52baf2c5ec30179664bf224682594941d26aa45ebf4cbf3a64f12eb25789c58532d9c2e7b630ccc82397afb267d73fc4d5955df2e75f6fd3a9722e712b37af10b64c765a0f3d9d448b7bb3a6b9326152fdc329362223b254aa0dd6bd2545f08ef91ab0a9cc95eaabd67c19def9724f66b7e88b0bd5e271135563193c85acae125d9ebf0945aa8bdcaef9ac4ebf65cc8674ac2cac6f1170cdd4ff26f7619a589856fd78b0a4ad4b525615b3a26b1d9689d165e6b865e6e957a81cb67578b073f4ec212422567335d92d3fee4fb2e792fc8dd)
(pk 9 30 0x364e27b497baae799e313a09bd72bd553d85e185d7605e59eece9f7894994494ad933378fc92aa240b19785ee1ee9a094b3ff45ee512af5d68de13ef64f61202c3ff4e709ecf60eb95e99cf6d733298205fb8ca164ff23dcc784e2cf0f1341ba235af8c4fd97eaa8c3261fe798ed9129f2932c6774c6f73504f184c457b7e6392715d98774a4ca3f4f9b39e7b0343398c9e66bd0b0b52b29afb21d3786438d2c484e089fee529f31899bf968c9bdef76d407859aea8e71468ce37e9698624cb8213c2d3fee1327af42e7b74cde3f9b97e8d3799d76d72ff2cd7f74f949af744eae5d3c893aec2fd67b1aa898d702d77e1b2cf6715512f246b94f641601e6a2cfdcf33379973e3341e533e29e12d4a389cff5f4cd333aaec3382579d2c3312c661932dba0ce957e9d72d85af75d6825ad9133cfa81967cb7a92496668d136397f54190bcf0cf1803758b72a739ac94efad29832664bfa61de87399e12d52c955f8b873e193ba27ee8c96a344db2c6792f))
(br 213
(br 145
(pk 8 21 0x20d32efc65c3df61e5bae5d228b299a3bf5df82671d8163f20a96c8fb8283257e95709841682776adb4dfa7f2a878fdd71129ca8b5d45c5507afd2a123b6787ed94511c36ac98fb3fa55ac412d8d96dfac20f77cb2661141097822d0f13fbe2283177e11887e6b3ed3c2574ea7fa34ce068c6070ef87559e8b3328e6f1e40bb0ad5ae5f3a0c7610b0730b1eea368b57c035be339e59a6bcb119f)
(br 109
(pk 7 25 0x3f5957ff6ef820eafbfe6762efe10cde0cd84a6ff89d07f6af843378c24bf2cf668794c0f3b57cc306bf9f199d4659f2c0f7bc393372e252c9fabf3b94d94590e4563bdff57c4f54bf2219afe2cefad13e5fb09de46749ff472d9737a0a6e32aac6222736114bd82d5abece5acb3e25f5d37632fcde1fb0b5c97772fe0d3a9ef1355193c86253336b)
(pk 9 32 0x4d27ca0d25c1ec1c214abbe30cfb3987bfb3c77cbc108c9d419049cfdaaafa2c44237e034c10fd7a670cea867fa226f2fc9d1694336c964132785ca43f7eb2ff66f6ca7dacc277e083fae52864fe744a6096ddfdfad587e2caa83d8b2e251379afc0fcf1dbde88a2d06660cf09ad16837f801c13d8cae5bf34261fa7af7ca6c4cd3f04124e4d37e30d041e7b1d99c6c824133079de297f54ae5f9e41045c1e27e529a2d0652bf0fd54cccec481f3c83768d003668bb094aec83ea53110fd567c03f63f666fd2755f13889bd764c62591e52109cd90568621fb64a4cc8396cf13b560bcf8c5dd368303f5507999072c4e9b6acbf9f41c688f6aa1df2e7cff7adb4bf224fb78fd6599afd9720d7b1cfd650f57c9fff93f0661cf1d82e4eaa552230cf8cf7f27dbc2c82fd0fcced583f3d41ec5ab46d1796cb866f357ce7099394c7622aa27cd93ede570432dc2161615df3fd965932d5e2b3db193dab13191174db24b6193f1572caaa1f9dd06c5960f679e67e68b4d210adf27477906f456676cb563b7e888ae6677cb27edb4de419bcd27c93967932c7f5a1d)))
(br 227
(br 50
(pk 5 21 0x4a951108c9d5e87efd07504e2be6c21c94ec6d7192dc4d54cbc3)
(br 34
(pk 9 24 0x2dd72330235a65f7c83f6b7ccc4b3e9b5cb116e5cfbbf73b075be1199d3e22bf0cee4f7fa25fb78b8ce7be1191f866a48dd38625a66674f95e94174b066cb97ae33dd87374610fca4b72744bf3999bfae496bb60e67261adfaeb4587e7b41afd971123569994996f59f0acf624ae2fdfa6f4f949b713a0f296a2d8f547bcefaea6ec77894b5cccb23085d9516933e4b0d3742bea34644cedcb4950b5f7860f12d2ec4235f9847e8345949059ec2614a07e3a0d1774ce660b767cb35865ae3dccad6792cd74a7f99ccca51a35afc5727068572d65c5a658cb220efead39188ccb47599afc4e83110cad6bba71b16eac1d2f5d6334844133613397f3e5ba38c6e462d7aa61fd2fe6c63943484fb3b1f2d8c4e3b3cdfa76e1193aaa6cb59858ed92d98e367b1acb4a43fcaaa5525192f112e85c4d7e1e35d8c19987219c5a999e75dfaec3933a2c43)
(br 26
(pk 9 25 0x16d7e4ace91e7cdfc45fa2cb7778464ea693b755358cb10823359e664e2528b41b081e11d501e64e6aac2d72965dd57e0bb0a59df8d33998cb19d2b5e7d953622fd5be11aa9acc335b65f3b0745afcc52a0ba533a34ccfdc30680f63720bd675bec33f964e41197a64e652c1d2a33a17acef9d2a128bcb19d08e7c674a8d3bed661aed52ab4e4851abb2dc1d414fdcc83894bd6292b7d9e67b38464ea2cbdc3117eae422d627418f53305d699f64679b12e11870ead392fc457d5c8caa9691a5e87afd54a42e01bc1b3c6b8267334d810a2c0d375df079999c234a2f4cb045bb2fd08d068b33889989d7e1999c673cbf9b55a726cafdf3ae53e677e620bf52a6db2eb1efdc44671f948ceee61d5026bd6e65f189ca98c60b33c3e88d64a10b5d84f6c64eaa8c9e6b92d6f2fdef)
(pk 9 30 0x418bd3e3b6519e6cfbc2a4cb4b19e2867720cd49647efd842ca4eb3c62d6eb4903e28bc4e9b113799c99ef0bf2e5a32a294d5e83331aff57a45c2d7468b22f4d99cdf8cc6bfaa31fd8ac217ea557ac1cfb8a2f39907d5896891d6964fbaa08f2e4952835f9999c679f1113a6ddc61365ad065acb33999ef25aed3e3f2fd1b655bec56e4b9677ef4ef9645bc70d6fd613b7639adddeaa6190712a5cfcd34ad1275970bc4608c3cc310cc383afc6cad220860cce669b0958842b7d852dc594d24b7e8989d94f308d54d73e31b9171aec211a2cfb3079515bacb608417cbbd32d2b3c32d68b6203f4e4d7e6b83d8e831149679fe268b612c99ccd7603b96950cec52a0dfa823b13a2c457211869aa899e65b3e1cdd22d7e120ff392388574fbcb60e069b7cf74bb16393abd35d686295e61311b2ebf168b8f782d9222d0bc199d166611bf9cdfd16c1cb75ce585d54b67c45df9284211b0a7bd844d54b23399de7))))
(br 50
(pk 5 22 0xb7e0d6b65d85cb0fce2fd07505849e1caf994ec6d713192dd54cbc3)
(br 241
(pk 9 38 0x3e700d168312f7515e2920bfb96e52837090575b29482249ef55c9ed16e857d03ce9c17a94d7474294cc95d59f7fa27fbede8320dd90064b368b5cabfae497f81e9fbb05dd72c4ad74b35b118df8d6590867bd972d1ae342ee16c96f96ae583bbf93a79994464a2e2c9b3975f9ac65ad1fb4e2d227f8d716526667320afcfb3ba6fd195f4f7e5b568b13a0c4584593b7086b92dc280799a0d252755f35b56eb0e51a9b3789c470d76672620d02f3eba4fdd9743cc3839260d9c593cd16326b62cb85d62929a4de6ac3a2c8ee7d23b2b65a7411937f619b133b7086b91388969ae5235f2d5fcb6eb4192c83497172d29d97fb18bcd839b22335afc32f0fd949ddab15ddfd972f56a980beb250794ef1293fd84c4b223787f400c95d67fb1268b01a5ad06444b1a6733094cdefcd02362b650f29a54d6c427a34d21229874bdf7c32d8ec0feb48e32e16396c5d168d1133614ce274dd5)
(br 248
(br 34
(pk 7 34 0xb76137f0858393a970689fe7bd593d8436be5872d39b75be1a6e84ea5392d7d191651a119dbaa84b7f86b92d097c20f3fd975f85a1e39c12b25bb20986e528b03f3cc23f32614b22ea9063403f5d8af503bf57eda6d1d974a6733)
(br 26
(pk 7 27 0xfdc21760e01a2d6f8ce4a0189ce6cf93b96aa8d19112d32cd945eb41a9a84a36baffe59aca41fb2d1a837ab5faaa79a557ecf0d7b281dfabaaa2f2235c59152b099ccc556372042b5ef06717179bb967529c96bb274f6c68d193deb9552d6f)
(br 18
(pk 7 33 0x190b5d29cd0601a54970bbd2f84f796e857d2dc232749e338f79f45e15f59ac7f6173ab292cf30e4edca746ae4d625c82959ed93a9ac46e1e69fe52be8975bb2e2d175f99a4a4516673308b10e192bde3134f841d1d846c1d067bc4e229b3799c336b615721cd51fe174969c96834a93a1180679a2c970844d10e4f794e1a68d2dc8b5ad75f58554b23399)
(pk 9 34 0x57a2b09d5e2734929d9497f6d711468435ce59ac29a083c9e5b15987f59ec5162c81f551abf65cd62208bae64ee2ec20f164c23f4693f646577d7a81cd6c554e8afdfada6d1d974a67330248a2ecad720feae72c34d858622aa1fcf8f59f5fb18c4c872cf6388a0c1e8b08d94219ef16554d60b4c43f46c1e645d1a772794a2d5494ce67d60885efd845beb93cf6bd3de538cb2e8d33443555c9683f0421ff08b9d51a7f821615fa2ddf4f20b64441e731d92aa9489105ae272c4d95a2f6787e22aa2d0f3fd165264ce660e6efdc336bbf5df35ab28319627f96b94bcb0acf0ce2c9fbf1672c6bc15a2688cf908698625bafd08d72d0fd7f977d018cddf9289d850445f2d7635cb9f0fbc3d716516c2673312842c2b0776e35b4e9f113cd062cdf3cd3ddb71a7359975334d7722d10c25ccd9696189ffd70f1da2d062711379ad3667aa35bde5f88de10861f8893a95cb359bd855c89cce83079ef1727ccf761cdd))))
(br 34
(br 73
(pk 7 22 0x19e0b5c5eaf6c93c960796fadc31143701acf468d7168307e4fc2673319eec67883825f092f2cb67c0426b3bae5844a7db8488a1ba370ccd3e2737a6d10757cce4c2d41998889cde6735d5)
(br 109
(pk 7 26 0x5e584de9b36e2f3ae4836720ad250d3006c266754abf5e888abe8b65cd7969fd730f7f30a59977635932fd8572d735c41cbf7bccb10c325903d84db8b23b37abe222745a6c219ef5db5d3e88399cb6a82155418698889c1e8b36eefe2c9ef6b8465a6f5da7ccef31859e1a66b9f20bddae2b2dbad542f0f56493965a610796f4c44d78367a2cce667bc6b10cde9bc8439)
(pk 9 32 0x1f6cb82b75dfac725a4327a0c1e2e2d8d0c913fcccde0cd19f5d8664f67afb71145a6deaa45918df93e2535c10796a2d06d9fb678bcfbcb9ccce4dcc9fe6622bb3fe77e7da9c84195a093ad3de209190bd4a7f2cdec4ff33aeeb21149eb4d666674db0a7cefb89fe33b7d79c091778b70d169e48e44c7324152cf5f99a7c5e9b27d9cff34ebf6fa8c63e1a2c4f3660a2d060f7eb10cdad36416732f093eff3ed7e6b6fe6884a9ef78c31d6945d85973382e64cd769f4d8c6fc27998bc7617ad20a94d9f77e0be12fc67fa29239ef22d3ee099c669c9f6bf35b79f327c4fc22cb2e5a02f04cdb2af846bb4f976ce940cd8fd888bcde834d8b25267c606704b7ed8665dc83612d1f831f2e7d060f670fca71659725a3464f7ae4d710707ab65373b94eb563a48ca2b3c5eeb0fd8a7fef0d5e71cf459441d366f1399c4498677b679d4651a2945ad259149864b24f8c7337eb07139cb4d9b76165c8359cea315f933ecbf9f8838833cfeccf4e4fb12adddde7d84b3f96cb9d7be4b27dbc59170945cbf267b292589f70b539fec444e40ead4f9df0d107419bc4e674dd5)))
(br 26
(pk 9 32 0x1059fe7cd3e77ee13bf766b45b1110938504e6d762be610a59f279d4a73d895856f9f9ba12745dbbbc961d633c6cd6c424f9c214a228b9f5f33a94e66a5b7779ec9d5bed78372d1a31aa76e325a0463bd83bdcd902fb3e8ae87ecbb07bd295ac261fd010c1ab51b066b92914589ae5c135956fcce66095841e5ba0afd2ac4d601a35166667031f9dae01e35468426df2c962cabef5555be8b35cfa3506737f19e690855f60ebe601a2d6f8a6bf25679cdbbbc4e42f5064ac6e85c3d16be79b96252c8ce267cf6c692e84edc64c1c41a95cbbd491135e094906c18672e66c5999df8d358b5851a274d99cd7569c8c6b844e9b114129d1abb6eef441c4e5974fdc8217bc00c217cebe632afadf27583889ef5ce59ac5c888eca5d36b00c2316952e4220fcb4687eef93a945b06676133257f647136822283079f9869a2c967ca7616ba343583e7d0445851bea7b5563195c9ef2d6f)
(br 18
(pk 8 40 0xcb8c73425772fec45ab74d4d1642c3653cc395e9db9fe5392d1a26b955358c416f930fe970f087fe994e421faf4d62f60eacb125cff3a921a9d1ac7fb2292ad026d6efbf56f84d8d7080d38406bd628d2d18e0e7529cfcc97cd03ef0af7e749c8497469f9e1b1cf794e5a9635e784618a5798d64a2e2535e5d7e3dd691129eec45a9e18d8fd9309913df0ec8d75a127fafd7d65c2f0635c599ccc62fd37f5e9db9fe5392d1a26b95535c41c12ad3b3cbd5bec757d9f9abf67259ad8a2cba0f7eb2b6504cd1222275ca2d2e589a21a6265b85d54b67c16a2ccf2cc58dae9b614f7b089aa9645b99)
(br 2
(pk 8 31 0x32b37eff989a6173f345aed86cbe58b279b219f0cb628b08d72d79f4a0c359079b7cb655db5c168b13a0cf36433ff61a653ba15f4ea8d193b755132d3de1049a55eab25b5f5d6c1cdb92ec7ec45060f3aa342dc1fe188568d79745afcaf1345889ef4535a36a98516830792fe80859705895eb5f3b1de26431a735f9488a2d54630665a9cf9d6fbfefd25dd0af583a2f0d390c49bfc35e3525cff65afee99c26f041f9a73578c498cbcdbd16ba8b47e31aa52133fd2392e103f5a52c241c1d4e07c5985b244c954cbb282fd365ac9e52833fc4d84b2663aefc94b443)
(br 80
(pk 8 39 0x3562e8ef57ca777e76c9044a0c8de175afd9c2e2c9ad8a2c7cf8d55f75a1bbf444e6ac8344fcd2cfbec82eb6131addd71173ed7d3806fd09d72cd77b30a96118d30af7872c67994e3226b95565cb417a95896e01884fbf9c9760e7e66b3fd1acb846bf09417d730edf4d2c1d7bc806c4d6cb92e25c46bf3fcc35fc68958548956f908c5d408588c72c2365c971aefc62f34b0fb43740e1fc06bfc843f74d7283467534a47139627fb562b75ba11ac427e64eb073de22119e64cc2bd25d7e7b708cd6cba9c6b8b3383ffec0bfdb3c5ee987e0fc3136b986aa6962b344031fe82fcc62c294839730c953a35e0b581e235f83fb1c1c0f8b1ad7244c85a643f27ae89e1e2252830cbcd7cd559e4a12f65066b5560ec408d6c694ebf31bfc824c2316c25933)
(br 73
(pk 8 22 0xf6b70bfdbc4e6f5494d9fe5392d1a10f2c4a4b29b163a0c4e0f45aec44272c4d11667d725a2661128c5845c10ad09cb3fcea1fa2ec4176b099501e96346162d7638488a350dc98d6234588372b7c23798b7daf2ebf3399877d293fd6c57e31798ed5f20b597e5af79b71fac6fa7f8b5d4bfbb2fc9873742fd8a0f0c444e6f61439339ef2daa338fb5e8bd778eab46b22e11787e5a25bb965afce3b042f31688c5b975f888462c0f6135d5679999)
(br 110
(pk 6 27 0x1a383fad05df564e22652aab92f7e73cd83bf495856f9fe2f0ff2c4c957d7bbda73a92e5383fb3446b5b8d659552a987ec3d8d413fb0186b5df83b15f889762c8b9e6667)
(br 101
(pk 5 25 0x5c241d5fb5c9588435c8eeeb77789ca4746b2f86afa2d1073de4aad0e585378889d3667)
(br 59
(pk 7 26 0x3dd896e3346b3d149e126be33aafa799ef0e4a730a58b25a0c75f2cd631bf5ea349d08d28cb5ffd9d5ae2deb3ded5ae4ca5918cceea7cde60e2b3cceae859cc224444e830421ec7171aed96741678489da383d6fa2e7f2c59654d8884329c967bd728d2d8839978518a7d722c9aeec22e157cdfd06ae4d61ca20ed59bf0c4e229b3393)
(br 100
(pk 6 32 0x1f3e420d10d34370fd068acb6bf63575a6974203f0abecffd3bfd35c8c29456eb2dbfe33a272f3fb579cdfcd6c4de8838889d367bc595d87267)
(br 255
(pk 6 30 0xd945afc1e1f849cd2574c6da3b0fcc25ecf3470f1df825b57c76838a7330eb801e1c1d944bb2b7c2516274d88cfe592c593b70867994e8d3deb92d)
(pk 9 35 0xc26b81e8337dd0bfda0d4aabed92fb7bb9f3de6d16e84ba1743717adf33090cefa086e45bba92f2c17539e65d8e4b589ef46b2e6b5f8cb0cc175d41cb2dd166f758179f06a69cfe5c6dd09e68b67fb2d0e588b53a03edd894ff64b0fda39f9a2cce66afdf46fe8b359efbb186b634234a04b7dbb11767daff6539d4968d5f5068435c9ef35e5e146be10179f5d0beb101a480dd7acf330b767138fc25b2b97423e59e57ec678b30a9cff16e962deec493dc1ececf6c8c7a1fb16958494e33c59fe2dd2c5bdd93e019f3ae5b9fee84632a5392d162deec46fb70860fee47bc93f5fcb5f872cb9ef469ac5a09f07e9f2c9729c10a5fd9acb4de8b5fa6d88c35b1a6bdd896234a2f4450584d797852eef168425905c27edf4a92e9b6c8acf9d7d4a61b92d7425eadd89b4f0a4b12dad5fcb07e5af301b872659649fbf16bdecba2c333ab0892fdaf8d7759095685d07cf94cd6f52ea6c06e1f9ad2b129cbadb93c17be925feafa2c63d0866f61203ccdd4629610c2ec163724fdd97cf0cd75a4fdfe58b5ef65c5fcfb5d06ae45935e145b1b5e7)))))))))))))))))))
(br 250
(br 34
(br 110
(pk 8 26 0x5229d70fc5e73b9fe5396677ab2c35bebb96b92f222aa5a798466b1644c2245b35f87e9a84da7d722ad32a2b5c360fe2c27848b5e1338c12df5f4e209af5a2acb4e2c977a6a63eb84dd4a457a9cb9b92e30e296a4ab2b9551738624f6578fc533509e9c9709936fa1369f5cf129cb3ee00c535b2a1df65a82ee5e82404ee92c7399c70a6e0d9ac5e0f2d1130ea8b8af591375aa35559b3c83376422093e84e629df42ef304e6b5975f8074e4b9df227fa2cb330c9b5ca65ad3b2abcbcfd30ef5f6716784d8a2c638475aa65eb986cc3c4567933ba0a2d54e6be94b2cb374cc79)
(br 180
(pk 8 33 0x2a92dd669f2c45cb4d6e87ed1ca57e12ce5364baec27e6939aee5a089ca8387d7d37f61676265cab2e4d210a743369c3613b7e2189a4b9108c609999c5c338d05c726ba3466eb2d4fc58bb36e94ddb4c3f4583db222eb118310f1094cde822ca1d7a3bc6749d37f45ad12f2220d99cd65a2708d769f79829c96217ea695b5a396a54ce6fac6a21259cd0eaf5b4b5ea128db474ae422e58b5a299ae91aa35768e9056e4e934dfcca1b758433387211a7c999679)
(br 60
(pk 7 26 0xc56ef505e54e6acb3b1aeb2e872d55164f308cff258998c0211e13428721e0b072dcc23086c9bf62caa94a1cb4ff20e1492dbdb5fcc7778ce89c9794d2f75c82386e1726c43ae1c1afc31c992e232f271c27565e196e1fadf5f8ceb07295a2cbd98219518e4e341346aab19ec3d25058566ce8b330e479)
(br 40
(pk 7 27 0x2fedf03c36b926be700ca9689d05364c92643ae82d9093d93c2ef141a6d891ae1bddeefecb1052c9d60e2b836eb0868ebe765d2ad3e1099136e4b81725ebadd166bc69ae3918afd97bb1179679)
(br 30
(pk 7 34 0x17e0dbd15780d085a3486755d65e19ad1d36e4bad1564ff3da7d9712eb732d9ccb950cc4826cba5a7cb229dee1719d5a849a11cf51d1deb94a9b73fd3e10ad1339ed5965edf17e124d8ce67b298d18b7f13f97762de2c20935d25b1a8428d33ab2b44cd1d1392e83459bfaede61c8bb7e79)
(pk 9 40 0x16fea127fa1ce6ce0464ef5b47b34d9bc44dfd84434d2f9d05064d5e836f7318fcb40411bb842b44132a4dd50e51662d7c324a924dc9e66be5c15eb91112539c499aeaf46969ae471a0c9745b1c09bff1096fb57891a6010fea8f5539b73fda32db1ac775a0c9745a6aaf92455b9858d8eef86cb30fdc6b84a0d8b2e90d354dda36723e6d39ff90adf18e05df65637588a0de6b4421a695c987e730c10988463c2f548682a709fbbbf8215b97e53c6e1b2cc7cf45a7806c9a0af506d9c3342c6950fcff7ceb45665ba2d9ca4cc92ca4b77f29cf308434ce6aad7619f0954162ce8d552d7b0c86fdfa822b75a0d859c9a4ea54f308cd6aac6267b3c8f33ac5fbd55ee988c213cd85a306d6f88a1fd69533321772cd689d36318219b3b2e5fbfc8d49a2d72efe6dc970074f963caecbf9f09afc887374d70c44b119a12770a096b0735c3661c1968add7e5eca97ed601673335eccbf9f0d317))))))
(br 18
(br 110
(pk 5 18 0x1ae772e47eb7c5397414a92b7585cb0b8f25aaa6b29c59132d3)
(br 112
(pk 7 29 0xcb017b9c466c186d949d78a492d97865f936781b4a1ab7981255e93a673422784bf2208f6504d66629ecc67951de2fcd6d71308ccccf838caf3254d2d9135ea0c2306c4e9b599aee4b4c26b70f3e140cc5604d652a0dc4e82b3cd29d8de2d719d2d554ab089928421196439)
(br 42
(pk 6 32 0xbf9f259ac9d5e9cd6f97e1e6f3b9693e02b7dd33792c9d67c189d9cdd2789f1a5fbda094f9a1a659d2d314adc2335c425fdf53659e1635513)
(pk 9 37 0xf62cd17ae6fec1d06c20d8ed9e8abdcd5f4974a9fe13e2d7d8d3ab21188e56f846733ccb4d558d9ccdb9003f2126f1c346e329cee5b9cd2596c745bdc5de6cb196e02acebabd54e6751ae34d77b65c627bfd4a98e2d3c7d89b658e3b5784f3d24c6a72432f5facc263f3aa0d16cbc331e5cd74b9ecff4b33d8495ae7bafd9611b092e48b77b13de64ba2e29aea4316b98c73a7ae52a1f86799dcd74b94e7b399af9692528bf533234f26bcf8fd262b5ea0c44b5ead94149456332d3d843640f0b13b149adf659982382efebd378ef3cd1d7ba5872cb996b737f1e77225cd97ea4bf2789b99ec48270a1107ba6674d26f5beeb60e27bf5e899ad373efb4108cc3b3555f301e4d69b0b5cd0ae4b4c846b254b37f5ca6d5e59d679fe670ef0cc6399fcfae4e9358380dd7e2cf370a25ff99a7e84d630cfa5d365fbfc4a9625b9cb35cf9d7296b4d9c80d99823c6a4ccb7562cb8cb5cb396b0acac7952fd84ce4b2692ae59cdf44b1d18380fcb59a29cec28886d7a4d359d44c232d416165e7cf26431631ae132fee03767275378bce6af679febea3a6b1e5e61cdd))))
(br 258
(br 143
(pk 7 20 0x194d9352ab74525096529cb4c59553fd8d1a4b130b3f730f3d8cc866d55594961945652f2546a09057fea57afca5668b127741998137eca4d9f0f5bf92aa6febe94e8d656bb18cb2e79)
(br 157
(pk 7 20 0x972d94cb4f5a2822f2965f5ccb7e046c6bd1fafcc9289fee047864ccc20f0c9ab44a7335e9fe8d5da7c2f725fb2ccf160c99ca832ce5cb2e0f047ae4d25332d3474bf9f0acb0c9e5377cb41f6bab418d81e5b7d9689c66ae19e50cf187374bf653c8cd8de146598d49b2e4b2512e35167f99aed1d614cd068b0dce93423551365e7c4f5b8c4720c99a9c4a2e133cc5)
(br 185
(pk 7 24 0x3388b861f13326ef0cec92ca49e1aeee52af32272445fb3779ceeada8330e57098e445e61faafc231a66118b32e0cfd615b2d6d0770a43ba1f2ffd4e9aa92ce6bf1265c18263432a73314eb7378ebbf9f099e43c2b9b)
(br 50
(pk 2 1 0x3e67)
(br 227
(pk 7 19 0x50d9516b4534842c3973e4d60e1196906283d216ba2d9ec222536c882a18ac7c1eba8dca0f99c9ab626c6c7799954235fdbe37cd86343b919d943695614cec5974586644dfc2324265c13293f97845b6f8463619dc8234d30b37df)
(br 241
(pk 7 22 0x87eccc1ebb4fafd2b96c4cb5acbb5c9a4e86ef25a21336eef74cdfda69834a36670d895f9cb25e4bf10c65c368b33989e62dc422d4ee8e61b7c4aafc3c449a5bf84778433789cc367aa6518e5aa81676cba2ce8889bc4e823bee46385062674b7e4d9b)
(br 230
(pk 1 0 0x25)
(br 248
(pk 6 16 0x859c2df2d83cf9342324ad316554f35c995e62e5bc2f35acf1d992a987edae2d4ee68d7d92cafa61adc45166cb106d83ad94d6fb2bac5967c13ed34ce4a8d33)
(br 26
(pk 8 23 0x6628666df0ce5986fa2dcb877b38aab7c5c826584bf672feb219a5e68bff9d83968c97e2301a56dbfa699bf84fdf846839a258c72d69341199d29bf8b6fa191df852177d6b64bcb0a7cc49f4a1099d1d27cef2f4c6f9e8e1eeb5b28267331de61df9293467c28b8a5fdd97eb4c678d067f3aed6e7b83d95df13b649ac26f458ef4feb934afc96b7d164e9358387253b5c64f35508e20e2fe7cb66c33af70ee41795)
(br 80
(pk 6 24 0x3479f4183610b2b1275838432d319d5f5aeb7ca745b2e32119e6aab92d01b623135c36670863e832ae11de65de8d763f3b0735cb5b2be6bd1181f0d99785838ef1896de9932e2cf78d33)
(br 52
(pk 6 24 0xce2363f857ac5d6cb96e9532d681e595f9345b062dfa62212daef9d8c1177a50f36be19352a5a603774d7ecb97e940d32e2ccecf330433ebb)
(pk 9 31 0x32c619b73fc5a977a264d46b5cccbf9b60e16972945ee9b6445433337996ce2daa1c8c7297f371b2864e199d8b90477a66c1cbf3b1113a0d85aeb68b2fcafe3ec4c427d88dd32d03694fb5b93589872e247419358a98f32c9ae33f384c2f2a61df9173c32ff45a34cc73d4f8cf3665b78f80fc30be694592ecf4541fdadf16b2f64d981cc3af399c35d8a2d5ffec9b43251870d060f2dd72951746999ae8d5a68da6c9fbf27ce7a8e87218667649abea2c4e8db3dee6f4d92a08e7ac259ef97e8b26a54b4d5459655c9e611c41cbf3bc25bf2f4c20db2c9d5e9284360e3bdf3e8e955fb3d160baa96985b2ce4c9292d1794cc5a0985ccd8bbe8b22f2e26b394327067f6b78d82d65b1309799c5eb14a8ef50f6494cd3e8e823cb8c6fccbc3727f3cbf2ca2e28b66c1329d96326f13fdaf4ff36e5ba3acb8e7a3bd769fb90e45f8428b4aadf675db5c394db292d838435c8462c94eaa798c89c41d674f9d7e4d06c64dfd1a26be9795525b29e62c846b904c1b7cec554f9c17ebafa2332951debd5f972951a67330861ce35))))))))))))
(br 26
(br 50
(pk 1 0 0x55)
(br 112
(pk 7 28 0x1bbf6dd0dcb7dac973536269b5c06e4bb0d046752b965bcf8c70b2e10aa969699e6118c21f9cc162f0f813118de85f974d266ad169103ed1d974d3dfd9184210fcd0b2db29a57f87ee1876f8c9a15a2d7cd312f2109e6521b046b71e7045bfb2bf6b08e0e2d4a1e6059d2a663cd7e62edc0211b64c53e953588a0cde274d836b3b9)
(pk 9 34 0xb19b3f7e10bd45222d4adda714e5d1b0ccd926541fb98728d0c8908cf319b249a0dbf5867d7e1967b8a2b383faa256196432d7092976e39d138f9e1e30cb01927aeb9e611b39687e7355630d3aaa1cc968892bd42c9661c694a0d7e66ee65afdec0b7b3546a72d39dd36aace65f0d1d925f964e619c089d36825dd9fa9d4a732dec5f9298aab2ec266966be3196cb99b58235a9e75b080b126a55972fd292e07a98ecbf835ccf889a1742be872119e63212f09590f6ad7ed39984b0ce69b73aa0ccc9444ce6f0e6a8b94ad79b2fe2c6727410239a0bf2d16dba29bf86991aae58639f09d67c668e92caceb872c7663aa0da75a6696797bb13a27c5ee9a0dea773789c9fcf7424b25cd414d8ce9349d2d6bb0e58c1da75a28b275eef23508efd8d0536c51d0e464215f4b20477eb4cc85728b257bbcdfd1d0e49736e4b5db5ddbdd)))
(br 10
(br 112
(pk 8 41 0x31ac55075541b477eaf54357aee691a8b58543ca15aef32b585a216162085e7b7d2581bcb16f81bfc31076fe782d0f6c8cedbe5f86cd6be9b725b2fd08f34a012540e6b31121e6059d8e95332fe7d838c3bf08cce218c4ef0ea6dc94c53610d677e956165d54d61089b5ca7193cc23c84bf085dba3a1c8d729f0c9676e735f51d63b210e477989644ab4c08c1e2212c75e9299a55838435b99b85)
(pk 9 37 0x1ae6ba95fe58d78b65d908f2cf4da553da70e4acba846ce799db94ec3639cc5955136319007969fe538bde6752ae1c630bbfb89f8e7bec9a722ad444d6fb3ef5d5e8700bba0be734f8c990ddd52a46a1122bbd533649fe646bc9cb0cdfe1886e65aebfb3458756396ee901257b9fe1992d90ce7afacbc30ef869e731f8f38319bae7756590b2e8b2dca7f5008bd9ef70fd24b75eb658506f9d2a8b59b21672933029d557e77639ad661faaece71abceacbc34197fea7fa2cccb76421cb0abb4b15f9617e8ddbe10c970cedc77b213399b0996792dcdfc628706d06bd7ce5b9ad68a559759a2d8536e8e8729fb92909f97765fcd890d7b34aa6d16118432d33cdd0b4ece6195e3f295fb0a0ccd97550ccb24b1e5ec30b38ce6143c5e83a7cb2d59b2eaa10b2a560f3e7536e6b08c7dbab2e857d0d367279ae45913190084b5044c5ba70fc04cafa4af36356584110b1635d70f30f9a4cbf9c21802fd275d6d58bc3f325ae98b6f5057d2588c65999535904884ecc3aad3bfc32fc0f4132b316597cf09b39860ccd1d0dbdfa54233cc34cedc4d3475d0afa4b1319167211ae2ccbdd8cd33e59e4951cdd))
(br 110
(br 22
(pk 0 0 0x0)
(br 50
(pk 1 0 0xb7)
(br 97
(pk 2 2 0x19b9767)
(br 133
(pk 6 21 0x6ba4b1e165e54ad999c8f9845ecf7bad966a67146dd65a175d156eb181784ab7e7b6787975dcbf732e51b68ef739b3d0e4465c38b19e16736b8bf64aa6543879acb7af33)
(pk 9 37 0x952dcb9313cda377d2af92785d35e96eb6a49ed9e733fca738c2862d818aaf2dc3f86165795c775304acc62b34d4e6d5aaba714f6cf5e879677e3ab09100377db35bf864d26ca5e61b58b759c38b32f5a1d6cfac0fe11131f5c1f11773396ec8b6adf26cf65d0eca2ca498f5cf322b2a1cf35b5dc1384e7040b75ddc577ebe41e8a15cb49aaaccf665a2890be1c15ecd0eb7d979f87370bca541b2bc42755bed72df65a544a49ad5492b4aa5e417b35d7208657670c084999d6ec1c4ae5b5fe7098f3c2d74dce66b2d6cbe729f2e452233d99fe0b89df847ee0c5dfc374d7ad9558a05e307faca65b9ac7dc53d83d8d6d679cd5e76f046b2209c18703efcc3b371008c26c70af535299feebfb2beae19ac68f86ccb5d3166c3862baa84969ce733ce6e2d9100b2cbc3b95ada6ef53917af521b56eb35ba6af2d11c730acd5939e7984c5db8b5679719df3ae597619509df82300e53fd83adf74c9d30a69cd15a3ade8eacbac95ecb5de59b39879722b082cb261cf0fba8b33)))))
(br 112
(pk 9 44 0xcb853cb5a29a583ab27525903e357bbc4d37fcc1a2af2508cce26892e46a1a77e011b166bcddf1e6b42d79c11e6441df34ea11bce0f0cd6d94a8b208cd6751360f7e3bccc04e6fe7f2c4d688465a6b10c256292b727d9757bbe11b0a2cbc4b5544c9736189292e82d9164cd96025ab34a8bce10cb74f8efca0e6c2df9d584b7cb35e397e270a8ab7dfb76561e5b194a0bedd09293ac25a6b7bbc973439a953a8c5bf91a842be92d54f308c4d973281e230477efd68ebd32b11e6b408d8c12fdac3cf34b7efd97639ce0c26952a07e0e01ef302ce135b998ce5bb184211b0a2c9acb5544c97362292d755eaa46a26889c1e9b0d31341df8879085f8788a0a0d9c9989a610989b757ab2c2bfe61a64b9291a92b85eef37f258b29b6396e9f53a3a2fcccceedc3cd049568bf444c4f7836c8c709969732cb26b331dec1c21a3ac7614b7d70cb4ae13cc2309023021e665b9ac4e9b59b1d1d616e462392d3)
(br 109
(br 62
(pk 0 0 0x0)
(br 38
(pk 8 38 0x3080d937b896f35a88a0dff300de174d896a0bdc449a2f25f4fae7fa54b7efdeef67ab22febf9ceefa076567865f9c042162c28792ea8c9a5a82959f3589c1b7094107e6a567d864ba2b395ef21a6ff99fe5a606c9b1d98799677e6dd595a92e833311750c38682b325c96f9cbbf5cd6ce5593fd7ec1cdba57a14d93f168e8012786b35e9ad83be74ab0a9fcb86562d1c6ce96d1416e856fe12d5987eb44d0ba655676598f9a4b07e4b5998b0a6e192e831e7973360ebf19e540db2deef2ca3a3bd16c2df45bf7e6b11412d31615eb0713a6d16c2bb732f760037f9a8a824eb09352aca8b35a6e755f4b72dae7908b9ab7d941072749a953592d8796d39d5aec29a108dd0aa9699ee4cb443)
(pk 8 40 0x7e7e62d915a211c1c7626991abfe62733c96f4cf7e06c7606d9d6f81f955e7389cdfc213bc9a33ca98399c099ad633cdb1cb7e2d057cd9761b5d7396aa2688cc34c33e84d77509acecd599b73a96d0602eb5e9fe3bd2a2caa8466858525e104d33cb166fa34e669219c1ba11788d6fac29aece6f114157b3d16276726b01baec79799437598a55664d1133709bfafad73b99d8d5974113a6d852352602f33114daae2741e9d05666b6352fd66f706cd098ab2269a4375042119352a1a773866febe92e3ca2daebb5a65be4126b44b1d)))
(br 113
(pk 5 12 0x9ec56e334d968f7c3d7614b31faa8c6e58479)
(pk 9 33 0x32e2ed66eb388437db0c9763aff2dee0b65d72870fc63af24393984679b39db969aa89b1869cb5c211f5319780b643e31bce486bc77e6bb1dbe6af3c11c7724ca763a2c9741b2f0ccf5784bd58c38ebe435a809c557554931a9d069b84dd4939600bcf2e3cd9cd7c732dcc93169e16b8d969e8d38bc521ada8701179af259e73a53b2c7e3d75df39d72e59e39cc26ce835525d16166bfb9aeab8d1b2dabfa0777f080dd972dc5911439ac045e08c0764ea34f8d4e1f00d416588fa9ae67f7236b40dca996f7558d0c53e0d7eee1a7c68d06cb3bf5beaa024b84fd4213df2ceb862f4c57279e1b5ddb8c32690c975381eb72521c0566ce8b8a41526609b9545679377efd67cb3c8277e09b83d2d049e18f3673989797317b99a3a7987acd7a83114aa077bb65968b06b4b01277e13675659778a3ae84273ec2929ce28aaf36cb1da377d6d414ae101888f1aa5adad93083cb5b3ab5fa544e4c2199cdfc8d596aa3b39a49bd1d0cd965aaa1a6f77b1a8345ff3564b4c766fe46a4b39a3bef5e1c97e26c2bd37f4165cf2455b813af496693ab45f3846bd15b09cc447d8787c46a9dbb2e8b41b64d6b32dccd3f725ca909ececbdd8cb95cd89))))))))))
(br 258
(br 143
(pk 7 24 0xaf6b97e0fe1c52557af51665c7e59e53313a0a0cc84c4335fd40cc9e1a5865dc679b01eb341a2d956899bdca6348b76193ca7c6ba0e58651f99c95ef66f53b969671a6582af41998cf36138a5fcf97e4e2927efd5eca26c67992134dafd572d39b197264ea8a4fc184c67662cf2e34414a965fdd89)
(br 157
(br 123
(pk 8 28 0x945c65aecf9605c0392aa32335ddf809d77e95bdb00665764ab12544222be62fca733029f00b396e4d2561439267b8bf124c64f5f10cf5d54d9c7ce99772a721981ef5028bc22fd722fdfc468724c65ae10c334b5e8ef614f64a1765d557659099e594cb6b99a4dd88ecd7ef9979e8b2f729ae966bad0866619912fc5d765e8b5cb676189cf97e79ba2eddf6c9880849f6b98d5d32ca39d4d7176725842c226c6ca53aa9b2bf6355616599ccb4a8b334f)
(pk 9 29 0x336312ccad9614a42f5c7eeb417ba3424bf2618666b95db0a678dfa9252c4ceb86cba6e46d5cf50b2362ccbee3387b1cf77b293d6a99776129e17b5c5c46efdea5a82aa0b5ccf8ceb9249878cf6cf35cbcd7f5335d9864d3e133509fae524acf5563196535c165ce341679999624d9f716f767acf80bcb173d42e0ba596978fb3327a699b2dfc259329a2d8e0b5caa8c333256c99d968b2d63a7a09ea261e38b1990ce7833265e65dd89fee6599d489504b58449eb3e0ce5e4bb1c3f2d07e5a0b3c258c5d21172325aeb5f3315ea34f7e5b28d762cb00d1614e5899933998cf3f6f810d6e4aca2635fd4258c1f99293332b79ead79f1576725ad85eb44e65c130c665b090589ece32ca5f8b97f3fb235ccee7471178c277e1cb0abb33b2c6cb29febd1f990789ef6529f0cfb2820f279294ecf7894aa89b192d3e2e5f89f908b3db38869f0963133c85e0cc3396c28cf855197f35252f2784ad92c65f2dbc0584e5cf817f6bb13126099616c23313f53beb402d059f2cde4d2596899393ebf3c8008cd9cb52b6a4f0860194ddfd5b083c949aeb68e3b7da0c6ccf13491d96d5cf7ca6185f1dd))
(br 185
(pk 8 30 0xb7cf7fb5d30f56ffbbad9880bca5baf35d4976da530f88b969e0ee655f25176434fae654e13cf16c7fee9912132da58279beb845e5abf20fac9a638bd9e4408e5998b3319cf20f875b9a296dd27f4c9aaac226679c506aaaf27b645e0fab2da6ab9cd9624059c4f7babf04a7ab3862eebe5934bfeb8a45539afea098d35d5576433307784a71e494de1f46a7f2879afdaeca66be61c94ef7379cd76cb4fa58326ef77c4e5838460d935d68d3892d94cd3ef55b879729f09258a4caa92111139b)
(br 50
(pk 5 18 0x7adfbedae1f9eb968ac2bd3cc4504b67ee84499ec65558c9f4365)
(br 227
(br 80
(pk 7 26 0xb906db28dcfafdd6aacf549520e0d9feefb56eb6530aa92c245ed5bac96eb2c593ddb2b57e32e092d8e4bafcb6e25fb2cba643ea614c21623f2a928ef5f969f63eeb3fc3c4b618335d0548941f5ac2ff9730641a0aea36cfeb1687863861b8b53a2e2d8b05ef38d33139435fcd84b3ebf6f)
(br 73
(pk 7 21 0x46ccd8572c4b745b1c39469ec211933e185619866d1d3f841ec72c593a68dad0cea97e1996f7c833bcbf10c33aab9ba079681ec266b91d88984e9ad252dd971067d9cf711d920a7c1e2f164445d778bf639e05f2e1b867544e1ca2e28bfcb2aebf2b9b)
(br 52
(pk 6 25 0x1358cfae42e95cb3a8468b0e594a7258b2aa10c61c26dedf5c84668fa681d2a7ce94ba7f87a1b9d45926b12ed503f2ebf113bf0607e7894234b03e2cce66bb)
(br 24
(pk 7 20 0x5a20d8062728b09cb9f2d13258b25e4234d2aaca61b2c0dbef09688d7e5e568973967517a2d9e640d2047aecf7e71864dc296134a61c6968b39981b5fcd99e0cedde7546b5c3925ae70a083848ccd09ef2c43)
(br 10
(pk 7 26 0x19c26c77ca4e19939ad15525bbf94bd5f392afc7bfdc6c6394aa5a3f4583fcf3324cf867b1ca4449896b4cc5bcf891686665ec30b969444f327434cf7ae59c9fe755f5544c96321eff6aa52d1ddf075d35a3ff26bac45068b6799ccc5a32592fcef0e6e9ae7b0fd7f761f64c329553afa4b4192b15f8219f3de65836b71de6fe06f0ac1cbf10c5a592fea866d117)
(br 34
(pk 8 32 0x17e29c4c965200c3edc369525175fb473089fcecba34130da34eabe96ecb93a01b474d3ae551913389488bdcf788c25c35fc6c3fb39980be1b3c5a9d418cf29d88883acb837857d4599ccc1ff65d340e109bd9e597b8cae9d4ff3db136e4e8064b4757d2f2b675161096a54ceedc339a4c2f7dbe19afa26aa5a0c9847cb682eb45b65888a0cb52a38a74f78b72e6f3e74a6be5e19165ab7339213bbc8b33a6997366fec1c29d697f3e8b0e4430c516c1efce7a006cb45aec4ff64a956ac9d28755971cf41b1df7219974caaafed1)
(pk 9 28 0x5c9ff3cb3783dd61f9c4ff6ba7c335b82d17f6bb26b1550672ad5f954f9f5c9865b11363a2cf7afcccb51d0e5972dd76b45854fa59df5fb189cd93e6c89a0c44cd83842824d61584b219e7f658464d5f8b266eb2df6765c44b43945ad106e362fcc72c9a196cbe72da0725d06eb05929861292ef8bd060b41255acf65d16bf3327ed127cca66bf2d13b1bb8c7269f0bb0acb96405e1d530c89962697145fe146130ffcb619f5fd93506b937a6ccec568866b4d97474f78c30f41ad2fd51b2e2f114d9bc4e836158594b261d50c59c0b659342ebf65dd666238e313bd161cdd00daa315a0a0739e58466279a2cb67c3925b2aa9ef172d76592ebf627f9ef29d973cd68906345a2e6745998c8b3bce5f3252d3164961a676ebe8caa8af5a2d176130a59c51a52bf330cee4f7f7f)))))))
(br 241
(br 80
(pk 7 29 0x267c215be26535d62c1cbc761f8490dc5cf6c68d19278987a2c75cfc19172e61443672d35f496ca7bcedcc2dc8b2aa5a066e9b225c5da729b79ccbd7fb65cb78476268d2f568b4b26b9df83eb5f96f9887c637a35c018fe1b071de5b7ff099c3cc3166665a0b5cde2c8bdee108c89b2bed86aa4e2edf9a10e4a7468497ac4f6c6d719612d35cb2e4f13559b)
(br 73
(pk 7 23 0xd767cb1898ec83c779375ce892c5bdf18bccd1f2eafe2283247b931ea81f9ebf459998496b7d544cb5eb3e1dfeb1d87a86af93f049fcfba31758b43c9a611f3b8efcfc13ae0d165e934f78435c92d7c76225f93986ac505c2576b53fcea53afa268d6b8175bb2ed738ad55725a34a71392b91649e7b19559b)
(br 34
(pk 8 20 0x670061ff583a1e6ce13ed56280ffb7118bba2ca4d9220760cd73109e167a2c0fca521b61e10fc32b4ca1b5659e8b419b2e213d8968f9b244a79a23cdef332fe6c17092d9f18b5dd630b16ad9c624cbd317996abe65c589c33221c8b4ab859e8313992e66ee8b44a7759e68b06d83935725b3e76e4b655512eba1f9b2b51a61aabf0c8bd5a2e50c96e9c4ea8d450f11459980ddf887ee05d8c1)
(br 26
(pk 7 25 0x1b2328dae9899a2cce251995442b7caa6433d70f19c9c4b0400df3cfa5496799d51d29d973425e4b4c64b760f8419c31b2661652ba5a682bb614f964bd611da341b5fe5cf806c1df3adf37f3421c9d49653afa76e325e5566cf78f44cc6374034188a555f77cde274db641b41b9)
(br 18
(pk 7 37 0xd1a5293bb1c5fa739806f525c1b041d7eafb3b296cf8256ece497964f32cccea53a34c2677b1ae6634c67996947db869a1b9e68d2d9f1d9ef3fcb77a9cc9e7529c667b03723718bf57d945ecf01ba1b869adf389e653cf8b91b7d185e8d0c4bd77588b0a2737a6c5e714fd5031d9c32fea99a3aafb0a1c9319cc86659)
(br 10
(pk 8 28 0x19ceab7d84ff6529c9632c35ce58aacb0b8bbc98b2bf62beb6426b5d312c5de4d68a50622e0b2d06c9463b2635019fe539568996773dc7f5abbd839f7722dcb264440dc198619e94f8661ad38949918df9f3a5afa30ccadc0f4a6c8b889542f078e0785f3cc38b2bfb39999e5b9c5b29286e2f25abe8b08421e5836b94a3eddead716434c4ca7553ccb5967c315fbd5aeca8b0d32d9f29c645913559b)
(br 52
(pk 6 19 0x9f253aa2cf30e464a7258b2ca5a67bd540fc3d74db9fe7529afa4b01b863eff9357aa68bbe3261aef30c7e86ec709873c5a591103e2cce66bb)
(br 24
(pk 6 21 0x5d7e61bace1279bf6e4b2d5f316434d7d195cb29793deaa26187841a497f397975af49a5fb2d28039a4caa655228b4199ccccb30efc43)
(br 46
(pk 2 2 0x4abfc3)
(br 165
(pk 4 14 0xbabf0b81bb5dea8d0d329d544c59119f2d)
(br 42
(pk 5 18 0x253132bcc631b5be07dfad1495f453ec96e22cf45999bd058561)
(pk 9 28 0x2e59ceb34eaac4cc4febaaa35972d5db0abf1f9990e4b4cb96f30d6e1635cfb308bb13aa359745afccca189f7066e49877308cb14599d1a6661cf88969724c10ccfd683a698ce0cb5cd7d39845d8afc9a5aeb33b0733484a195fc13fb626be5c79ad114199ccc395da3a3aad30ce2d2a10d855fdbe0aabd26abf8ac97c28b625aeb33615973389b044e231b08daa26bf6ca0c45972dd16665a277ba0b0a96311a7c2cb339fe66ce4444ebf0d35d8999f972d1881f963bdab5f8ecb5062227413265d69a3a1cdd034ff60f626870bbe1fe6569dfcbb3cb729d1683115f929984961311f6eff9a9ca6ef963b5d76c39fcb0e59c09d7e3b63b2abf3f96538871430d2cfa3a7994e1c8c89b2aa968ba7cf849bacce3132cb2fa32b516228346998620f1141a35f3b2e669f5b805b3cf9cf49fd7a688cb84c7fe1e9530dd5c96cc27f57f5f99b2ef9c8b4303d359eaf867166f0cd8543378ecdfd9757df3ec866470c4e8239e9867cbf10c20e1758b07279ec2e5e43089d5ece06e5b9ec2e539d51a06f5f0b96b7d7d3b75c8698c92cb4d955465e10ba54f32d8c41f55d606d6afc94ce8b26a3444ced1))))))))))))
(br 248
(pk 8 30 0x97c33ebd06d7d45aff2c51ceabb30cda359d94f7ae4edd541d75f2dd3059fcff25fd8483d89347681cb66bffd7b8445973396a357e8b67998b23d59704d62eb1174ddfcbba0da2cf39f2d3debe92d1aca333d97f54ca2329c21634a3398e3ddfffb3ddf61e2cb134f557e2f6078d99cf9d28882e32c976286e7146cfffbd92ec5b3ccd3664063742e5b758ec4f7a9a5838373e7bcb196bb29699ef3b7557dae43231820d9570a86cf1d862f9fed038b585a3b073deacbbf9f9ffc979620b12d6525ad81762a70c265896bfef33ff975f8c265d31d8c5041e4f8af93deaf6525de9971a314a07c599ccc65926f99d5842e3b60e0d9bfaface7b633b73de32caaa5ab96fcd)
(br 80
(pk 8 38 0x2ecaf8c506e83182ce31c35ed765e7d160bba76cbd686f9d1b6bb072dc9e8d3d8cb387e5969afa06def3b730b720796496caaa5a19130fa36baaf259e64a0cece59a7c20b27ae9487eb934e032598607367a7f60d27992e2724a5e4b608faddfd348425bef9dd62b2da690844e40ffdb5c36ba616d37ba2a6919d74dd9d085eacfef865ae81d9fff3dfbfb5704337ac479bde5d3d1d70bd532c96340bb13cccf066192be76794ddf65179afb2bd17a1f8994ad32c1c5a235f3612c98495b3975fa2c1f85cfb3ccb47d03896f41f6b8b7acc8c60826c4b57a8d1f99960e11fbb3c1357e1823d70bbbfb2ec1c59c2670f332fd0595aec3378ce8bc217b8c89bed549c616ebdd04dfcf796bbfa3a5e42467625a65bae51073a92c3929d1a2cb5c9e7b631955139b)
(br 52
(pk 7 27 0x34f3f74259f1736e4f093fd17961c86980dc575f464f7b2e75653b729c595508607ec42409bf686e81dd37cec75cea5a654b86252c9872ebf3fc317cf852a2f5e9a74a0788410dc8c2fb622360e22640fcf14c599ccc10c314abf6bb3d166696bb)
(br 24
(pk 9 29 0xb89abd5fcf93a8b628d195f57226ce4a998335f4ce81d04f792d1a1ca6c970c465a19ca69b40ebd669a367452b4336446fdbb29e662e9872bf0d861cb26a350608383611b28cea2d5f096bae4b4f39fefe196157d164b9b7469ef5db5cce2737f3789ca6c396153e5b543112eb45b964b41616d36536ed3a0725fddca2d7e8d335da366f286ce9b37f32e7d85019aecb615f92aed852c9f6670364c4506bd1de8b469e6bf2592b0b425f3188b7258035c92c9a7e64f0d168d5f9299cccbe78505e4d20daf5218b92e0d16ba3516bb2589c84e5aa8996cf86125cb9f5dae9d51a4f3d8727bc96be898cae554239b2b986bf26abecbaf495366f08cb5855e41efaf9677c9b2ed1d7ecf16ec92af4ce6619c69bf9ef5db0a612fd8bf6e4b5f365552d139f4dfce0b97e1f9e59bf806f9d2517a38b7611de928b041fbf9e6133e5abe8cae536ca7bc96684232f22caa89c41c19c035eb7783449785655c872332fc20eaa68443)
(br 10
(pk 9 32 0x4d628b0d367579c49ef53db1a9a2cd31332dfe6b999aeb461388427fe9cb77aafa4f3db1b34c34c4e20e2e58e725f8cd87bf82531672dc9e7b635f74ea68925fe8b474f7b34c34d9c89e140f5fd530de65f964390c786669f614f6a72eb6e7cebf65ba85a4c959757d9e8b1cf51070473e1cb0a961edd1d6721c94eaa5a9492b7bb0cc11df92d841099d2984a1cfbf30234a5927e3a2e32cff133dbb4e2cb2e2f2d099f7843f2dc2e119c4167e61e65a5169dd243f05b2cfcf6417136bc3709e79877e2d8b22c8b07334d8e7abb441cc9961ec9e6b8bb3d3ff60f1ae67ea6f27d9d8833ae8b5a5f89892fc9fd788384b04760bd687b566f1384ebe19c593f9e1cdd032b6545de5bb2cf4f8669575e161439459f6f357d975f8ec5a444e27f2c66945d928ce5b0d731078a0c59f2e6c1a75a2282f543757d9e6f13b0a6c39278659009c7c333aa57)
(br 73
(pk 8 20 0x27b0eba345a657e6639e99d3e309ef0d9e5a66badfedd66f77f6235e7d9c592d17095ea7fafa4f3aaecf6ce324b1316620e25afd85139bea9965b891844d82efe2cb12098b396b560797a2d062d22b916938ec9f5fb78665b56e8cb620f9316ae8b764c867975f86696c1c63725f93a2c5b0612cfe788aa974bc4aaa99888b28bc23a6bf9f19131116586b955883c5185315fb5ca7441d544e7d7cc9e7b192d9b)
(br 34
(br 214
(pk 6 33 0x4a4d6f979622724e9987dbde8c75cff46a7c334b81faa96c1c3ecfb70f991788c678337889344e2e990183357bfa6c5e70ce2c33cba3aafaec1b1cf5107)
(br 238
(pk 4 7 0x11df97e4d84ceafa2c39)
(br 46
(pk 2 1 0xbf25)
(pk 9 28 0x4a265b3e3fca42e3edcc9d5433b87e825b948849661658ceb91797469f39318df825b10cdf51629e0735d6ecf7b88d432f209e1b6669d1c4b188ba352935673360e0ccf32d17b670c83beb3c12f4e17c23e75f84266cf2619994c9d127ec8ebd95a0ce19f7852a019bf92d1d5d837d36281cde45b3dbe0992a2dc9787ec9508fa608f2e6725331de20a0c1ec5e64acd222af93f7e18995d99c1bbd37f0cd351630878ec44ce5a2725aac1e28c1d9c4cbccd8262e9304294a56afa5ba2c450506669b12cfb071dec2590dba2c5965cbcaa92c4d94b5167c1307c36c4db896973fccb1abf35d6ecba2cc3324d339997ed72d555d934dfdee4a81ccea188d8381332c3f86f0b145a34cc5930e5cd95a45b3a0737dbe2de6ea319d9673d128941b4689a361685f0c62f35f5349930e2c9a4eb2e673312efcc2672d418980cbf0628b40ee9e199c6d7a4d2533a862337f27c19625a4ad93399af457f7ce3bc1b45a07557b99ccc46109bfe8ec1cc21864fc3f6eb2fc7e19d56aca588b26cad1e7971af841d13a088a2c212d26bb70cf3c16b1295fb07334a937a681c5e6f2f59edf16f36659cf47bc8bf08595364b165972f211aa869adf60e5b3e27107))))
(br 46
(pk 4 13 0x4f99bcd8477ae51d65daebeaeddfc39614b7)
(br 26
(pk 7 20 0x2f2d0c80611b08b9b733e1916ea258d34ed75b99afc5d60e4b964b5be7994e2cb286996aacf996956f96cfb5cf3638727529d9496be8caa8258be199d7ccea55d75d5f99d461f392a2cbcb072d9f5beca4b5f4672e20e2f6fe6c3133b9)
(br 18
(pk 7 23 0x2f61d39fe4b1d85f2d6f9cc4d129c4c34cf32d9f5cb29dbaa8f9c86e4d9cafaaa8325d8b28f3173fd9714e176b92ecab409627b6325cff659e6171141e38b6345bec6fcce73c92176baf9b2eb74599ccc6459)
(br 276
(pk 5 18 0x134adeed2a2e7d8396e597f3650cb2ca4b5be268afa3276eb95513)
(br 59
(pk 8 25 0x35c3125d7e276767cfb2f96beae4b4c96ca26aa2c9963dd8e8325a1be1b13f325c86ecb1746803703adc32c85f9719794bbc59179eeb4c9ef7e8b03f3c0f673313eb76f0653e2e4feb92d1abb32c6632ee4f19a08bd3705b1cee1fbd58cdeeb496baf98722757fecb4997a1f4165d768e9bde8b0ac259d917464631587962debc3930c6c4d7d2d35c92d95545a6598838257f362fd867cb4391929c4c96aaca0983c2ec4445965cb516662877f360c59e7c595525a2e20e188841b164ce11b0abb441cb5e65f93a5)
(br 42
(pk 5 18 0x62059929b287d571c9bbebf5bed967998787fbe896089d1683379439b2dd8561)
(br 255
(pk 6 22 0x3ab5c67494a73fc21295bec28d5d5c80b620d113a0d9cc3a3a2f2c4b72b7cf329c34cb67c6496ca9b2d35513)
(br 266
(pk 6 25 0x31d388cc85c9aca1e5ca55f3afd1a945a83b27bb3b3d16be88a0c4d06f0865fe6631751eddaeb95b84a655f339bf93514df0df0d36619f30c4c430e51d)
(br 45
(pk 7 24 0xdcc4c70b1bd4ce4a2728d130c70c3cff77d1682cf6c999977e095fcda3a1c8a75b81725b4ecabf4dd7d0e51d65f2cb51a26aad7fb154cc768b287847f13a0b3db24a3bd72c2984b71358872ce3dd8afd04f6f946a6e2747597fb18afcb57794bf9b8a30d0c9ec6173aa34219e68e872538c89aa9682f6cad553a85ccccb5b8f1cb9b32f293faf4d1)
(br 31
(pk 9 33 0xd90bbdc973edafb28da070784d2bc4b73cf42d7792d88d7fb0345abb8e45cf0c984d7320b7883c5f2889860f0d16138d16b4eeb2f28d130471b16d0d9e8b11455be8379afcccce2ee5cf8286ce522ff7491d888699e6125b3eaf198662d17539d5768d16b2e4c62dfc621f655c9cd844e8b2946afc46fa5fad3188cd6e02ecbfda3494cd9e7db3996b743757d161699e5118a0996b145a7d975db0a965fcd81ba3a46c7201b83f31336727b70cbaa349fbb21bb2eb9264f89fc8cf36d747439a68832662fc65d61f298234f63a2c1e6cc187e197b0cadc33cffbc3179bc4fc6d9c4e30d2ad1b261c129a0d27ed9ed707b0a2f3789c9f5cb392568ce6133ba19b0abe0db07614ce5a52278dadf0e97f3605c4d9e1f96849cd06130f45b146afc4e2f29338b9679f1af956e30998c59c0f5b14cbcdfb8b489967608cbf9f10c0cccfd8430373e19df969a3acb996ea8d27eeccbae4984d3ff265cdb5c39a688f7955)
(br 17
(br 2
(pk 6 16 0x66658b82eb419b12d5b8efb1d72cf01a752dd1a664c6219cbf92facbd533fecb4ea4dc37bbc34cdbaecbf9f47439ba2dc662197f36d7)
(br 269
(pk 8 30 0x611db3dd6b93cf6c68a10cf30e4a70d325afa26325a676ecaaa5ab904c0f3267256c995728d93dea4b0dc2517cb16bdd728a5bfd36d33392bc503937be13bf209112e0d178661e79985a0ac9bfe1f41b0aa9fe4bafd895e32119c58e26c22e40e11e5c132d63df45b3ccd779a607c07e3d51141a098606bbe8b5f99b3c5ec29bc315fb47a1b38a75b973d0c6e57e8d866ced1c33949633e14539e78576b65d19997ae5a5cadcc29633c18ecbd5330a0cb72dca8a61aa6191082c4ccb45e6f61576678d89d1724afafe6c5a33bcc3961536bf298d)
(pk 9 34 0x638c16eb294117b64d75a8bca6dcea7118d7969986b73fd1a67335da7cd5cdafc3ed9c272cd7333fcea8d27eec5a674d82cc89be55fd5bdb3acbfa194a0b0a4d5dabd7261b3eeef0fbca0f62c29499c8b5ba34444ed9415da6d97172f5679f2dd34c15ec6e49a9fc32d2612ae58aa89a6d972dc396baed1d6153e966fe0cb3333932268b41b4d3fb55626f11139bf99d36cb96969a3a1cdd066c396f9ce2beb5dbbbda69b07086b6745cf51a4d5d9bfb34d854d936ce5a31aa19934743918ad38a6131010ec94ee98fb659feaff8784b4cf6e6dc968362034b177d95d35a069cb996337d1b2b5f9a2c637e67334d8728edbe27f08ef928bd9423c3186b764c3cf45a0cefa2911f6d940e26c5ffc255bf16c699ccc62bf3ef08725baf99febb474de10b0ad74fa5894679f13555db2e5a32d8ae57eaa8332615a6318b4743913dd4de8e098a7aabf74c1a4bbc62b481d28137bb16587ff6ca4f06f645b1a13cf16e5d166661670cc889d371b)))
(br 2
(pk 8 29 0x27d6ebeaecf796255ca2df3adf33afd9733116affb320d95a82c3148d4cc9813621332cf291130f0a2d1a66c2b2e670e636198ca3a1ca2d851399c47e44526cbd504d05849b86f7788a0c4e8b36e619f5da3a1cdd248cc4316fe596cd839b2f4319671d4cb2d17334693f762e45b15251a46a664c334fb0cf6ebde4b4c34d1a26cbfc95f54c49aaf8bcdecfc32d6157e4abde59730c7ea7252228313a2cdb9867d768e87374923310cbf9b1ef2d7)
(br 269
(pk 8 28 0xa1b383226b57222836136e7509d535ccb5c92ff675092e6ae9d16197f86516b72bd698e225cb9705f3c5b1abf3306626d3bac1e5ba7dab556158afc1b65c4e22255b1b0aa7de162228b2dc11ad33378728eb0a96616596b1d89febf65ccc976ad069f28682123bf7679bcbf316719cbc65e1250baf426b585339ccde2f67aecc33e1998990f30c432fd69866444e318b47439ba4127d88b4c2cb29c234a9358a4a0cfb5bbbe2d41d93672ecf33a2c94cc4ebf0cb6292665a8e872c2a588b33222d8d8a5bebf9b)
(pk 8 30 0x6231c2771db1e5659857affe8e6bc3709df406bbe8d1134783459a3c16786764c229d89975acf578a710a2cc37f82e968d2e9ae1b27f632d8a2d6e61df99ccc50c48ebabd159344b88c1a70b130e071167865e106940e9a4b61f1395fb14a837b28b331de6f00cf9d9d83c6c30c4cc96e539072eef92c19ba7765cbc44cbc184587643203432bbd9717793638b9973d168d18df998ef4f88b62cf143cc32c5c4c261e8bfb26b141889f996999cb7330e59757d1d06d766fb94d819700c9aafafe7f2e86ce434cf345aface1ca3a5392c9fbb191355c282df2d56862d26bf10c036c4a6afeda68261fced1d744d9733451debb338be7973e1367c1bc28b556fa119a3af9968864fb7f0bd6227267725fcda5)))))))))))))))))))))))))))
(br 266
(br 34
(br 110
(pk 8 33 0x6ce5d9aa9885cea2682ce0f8a4884c3cb5948b66298213456427b769ca74588bddeac96eea4b88b661fdf43fd4cd426591f6e259a9d719f1504bbd3509d783fc28b2907f964597917666f72beb69bf5ae3e6cb94cb6872d0784c4aaa49ec265e8b2befc0f1f90e4453047fcd4cbb99044dae07c509bacdc26d72cfb855267349c282ee09b2905ec257d16f8ff62f5507906860d889b2b4d9cf17196aa9a8ae9ba0e11e396eab316626aa2be141d3b2ebf20ad5f49704e2bfc82ca5ae6639784d9750dfa71599378a15812ffec62e61e07ace2c2f2230a09359e7dd332ecd92adfc79)
(br 180
(pk 8 26 0xf9d9f2c1af73f796d1d975f9349966844e654212d2764722da25cfe8b9c2f334e69d04971705e54219795a2cbafc638c48e2150d68968ade794411762f575e1b4709af22cad17eb2e10d157ea732e34b459cc3f3821042c3170860d94afccef9d1acf438ca96ee0b8fc10b2126bacb5666b4a84333be74527e884b626b98e5bf4626be5ada2f2dca13cf2548986f30d330a5c735f98b3c4c3ee9162cccd1c4633cdaec79)
(br 60
(pk 7 32 0x9b5d0ec6aac84f3679a57444bcad17eae56f8b2527b0bab2c1cdb8ce9d49a1096ecba0d85ae5d0f85cbb66712960eb446744506c22dc2f960bec997591aef359846ce6dc34cc38d4586cccaf8e45e702e11a496e1f99afd2e8e97eff2fd2c79)
(br 40
(pk 7 34 0xd72ec5abeaa5a7f9a135b213cc21312ebe72dcee532ad95780d67a4bd50e125a86e7b735ab2ce4db87e4be5afc967fa2ccd1d0ebc84c5ff4d89ca1ba08b2d71381b955344d0dbe10b34c0f5fa55e6f9c674cec1c9aafa35724c3cd7f86c2edc951caec79)
(pk 9 35 0xde3267f9e6efe4b5fb3cc3257386cb036b713f1c27ef14c4a65a82684f326a5583806b92dc217cecb6112319333a096361671855e6774d078c5763bdc7e4ba2ccd365245dd82dd15857325ae79aab3cf8ce629b0e4a7617b05786f0c177e1a4367b1cdbab24b86d85724b41fdafcce6606d674bf6b2feaa6d666f30cfa3a2e13c1b290b92d7e4ba2ccd1d37a6c77aecb22df46e1b0a3a1c9bfa6d769f1e7aeedcc2031d2dad1a334392b677e6fe4d9786b909eb8ce96ded92ebb459a10844d132d6e1c8861eacf967901bb7d84675f39bf967596af8ef1e5971d2fdcb7fc055f65c4d7eceb9475160ca047780d313db88e9ddfdff57d974fab28b3ae5eb83edc9a092e4b33afde630f211e42119d37f25b0737a6cb3acb5cd0cbf6b04b37b5d3f7b633a108f366218c1f2d142139abd54f7ad15653725889db9a13ccc573765a1cdd0ba31c2cf450850dc984a349eb444506cde1f80603efeead14aabe37cdded96b5c2110cb7f2e5bf1d19d4f99c9a7b37f36eefeb94592f865b8d3)))))
(br 18
(br 110
(pk 6 26 0x3676be683452a8b7fccf6e66d657d25cb34d872ff00ba97e5ba6cff6bc38a566736ba2836bac58796ca6b2d55164a7132d33b7)
(br 42
(pk 6 25 0xb64a09ade2498d29cc401ebb08b7ca725e587f667fa1ccc0b9484bd5fa044e82afe5e694e6b3168e877363550e4f33de9b6144c79)
(br 112
(pk 7 24 0x377d7ee4675fb7cb256508d3484227036bf2bfd7c9fb7c2360e1088d0d04ea1c9e64b29c4d8554c2671329cc3798035aa1934a530ca80f6103b275a573c4433dd342d1d72c1d2a33ac3062540ecb06d7e22d96516cad3917e0446138266492fee94bc5549626d903f1cc71c94ec611b2d99ad1d)
(pk 9 34 0x25cb35a2c5296e86e7b7579acb50ef55672c233cc31c2f9ee88acdb21f89589edd0dd5977f297ce2108c97cd16f1bae27df4fd7f9aeeabf334f9375fad3474458855f00cf6b7df38465bbde6535e5c391e58535c67996f7a19e61194c2efc2c55f3f71ee869cf8029bba8d4941b90053e8bf55b8fbd7750bb9652820d9367df6c361278ccea24f634e7cdd46b3c035f98e5ab24b87e753fcb4cedcc33e6b9984d98ee095783445ecf3987f3f0e61b0a6ea8678d9c0975d85668b4f25d83be708c3f7aafcccff4db0a3cb2ea700f9eefcc4669036a71f9c56cb5cd08357d27e790a070d93a5388f0c049a61b58a75ba557cc3edd84a77fd1a86e6b274234a8846757214e58aebd4257f86d1dfa8d269f993a0da560e61fce669b47439614ce3c93026d9c303eeb2ae4beb126a0a0c4d36bb081089ce19a1269f9ad1759693a7bd2ba10c22108cea9a5d0aff0ce6af67afa9760e3f3f9c61bdbd58deef538a75ba2d967f99a6d854b))))
(br 2
(br 109
(pk 8 33 0x4ae129b1cb3a7545b28ce979552d33b7252d3589a21a6e85971326afa79822825ac2635620ff395a210f0dd09db8ce9b71b4c443621257ce61a5ccdefe0860deef338bce5a2ccc742f325d97269bccd22efeaca0c4e9b4135acc4d33fd3e8b379b916f93250849a52c1deef1de10d96593e725c28cb92e5dd93f1d3347230cff1335aabbf96b2120dbebe8bdeef3a83494cc3bf30d79cc1257b366e4bbbfaab2e1fbe4cb730f3ed96eb359499d7d5fbb856734f0d963bc972c9671666379bb37f2d3324feb89b6b83d14dfc6744585eef3deb7d173e75084f3412d365c39655f49554b4d676e322679)
(br 123
(pk 7 26 0xd5acc03ee5667d86494d35f089eff00bb98a1d559c219db8b27bc10c98eb0f376396967843354c61e2c93c9b461906c4bd4e764ba13ed7d41a4bb9ecf7e1a3596ac8822613c23b008788e1b2e3ab2d8476162c867c4958e07df821836339a499c5c1d4caaed1bd58de28d25d167bc365bfcccbf133c93f1d)
(br 193
(pk 8 26 0x1945bc506c39e4faec49d4ff46b5deaaa4f3db1899dbb3b1adaffbd5dc3e7b65c24e62f2d80593af17bd4f6aa3fe045ce61e16fe1d7c109b581f160860c44cbb3286cb59b39971a660070ccc4c3977f65cd68e9bc77b0a5baed3ed77bc30ccf2d1d378ef614b22dc6198e4d970b37939bd4ee06d239e69525820c70cc9e6f53da551a830b9bcdc99917ae66e142093208bbc4a4cc4516275505e0c17b30cdb76b99b8530d4e65c6d3947421b9335888468b332ff34391debb6ba3a5bb0af78bfcb5db5d1d1dec296465d9d1611a54d64d0d39ff904f8be5b3cd97e79)
(br 50
(pk 4 7 0x1ae7bc994e7b5db0719bf)
(br 221
(pk 7 24 0x7d8992c174dd23decad1ca8b07f74d792935dfd83e14188a34ccaace7aeb81b2c97d5fb2cf7bad725b268ef338aecc5be66d66be1421f5d9dbcd75fcf85fcfbd41b67193db19db93d54d6273617e3abdf7b65b8ce872cb085851ad7c310cc35a251960f1d)
(pk 9 34 0xb86385968750c3edde59735a6959a0c44f3d27b19ce2bb3dea92b4583b2e7b599cca608a78d0b45856ef77fcd5f37eba0b0d970c9367b9642eb1ec2f36bf4747ce668d3aaec64a5eef37f0bad312a627357c072c4c0f81bc2cb50cb4a51661d999e532e6c5bb7a3a130cb9333ca3bcdfd5f60ec2bd536a732e36fa19b94cc3326cbb09bd1d0e477b0a5baedaef781343a0ef6cde527b4ddf94e8d5d9bfae5ae76e21830cc80d2a4a524f13c9864365a2cbbf30f1a0bdde3fdef7ce666fe3bd76d70c3fb3ba1d8c9a52824f1c49bd50629e3566661cf67af7213129b3370a65b7a3a17e17caac889bdea128d2dd85378621a425f833f2ff03f6621982eb6c96d79d4db9f6a70d35ef2ce47fd65966421b04c6395857d642b449a71c37ce0df42655a67bc1183797458e9b2ccdfa0d1a6733378f7dda3ad7b7c1707517550de515ce28d03f8759aa87279b2e17674d9ef5f88db95d96aa9d59094e76ea51defe33c24ff2e7d4afa6dbd050eb33126bad9ce68e9ef0d3136426b556529cf33b79f0a73865672cf79996e3bd8537a3a8d5db5d3e59))))))
(br 26
(pk 8 30 0x3084a0d665388a160bdd9266c8666a5cc39602d75ce8aec664e2cb1f9253c742bf08f35ff319335debc59d32ccd64175b8bc842db906b3f1097ba4f192dc0313f3400f2c1e01ba5a034b71721be5f5c22dbfb282b3acb1a6a2b9c57d32957892ebf7cecb96eea6c967e89f990567744ab77cebf4b32b2e2c25a72f46370ccca5766f4f8d90b4100a2c8b0787e274161ba0ef1c62ecd759aff967d6ac89da3a0eb81f5e69d5fd1bfaafe583f0bd501e05e645abc713ba370d14261c69ff5890e272e6cdbd7e65a1d1a6f269c49eba62e9b0a09dbaacd800d145bbac566fd01175368d39a2a4e6b086f2d9716f0e4da0d7c2301b5da1f2cc6df3077cf720b701a554e5fb96249aaa1a679cfb39ef1e51d)
(br 109
(pk 9 35 0x3792b6650ce67aa9269677797671e586e987e2210f2c677535b08b25a64b3699312d5312d3b70081a4043fa11e1fb7fd2a01b69ae4963ef0a5cb60f10846b7d066ef2d84e433392e755c8762e4b0fdab35ffef517812d254c7ad433214d30913dc0de13ed2c112ed62dfc2b925843084ea0192e098bc764d2d9d497872132eb26711b319c039ac2fcf0c6566abf9d168eb694ce673a6e035eaff8bf09d504b7e7075836021e53259365e1ab2311f9e6c1ca445077e78868fecd75bc23e65357afa486c713a764ab5741ee5432436b32d99f6b34839210696174df22bbad54966e59e79048844bc8ac7115a1fe1966ce74c025ab3059d5d6a738e4b98612fb30cbce79a551f985fe0981097d9698b22f39a865a9baef00e784f2e4dd9c3cca2ccc136030ec36eb4a9769aff9983c185f67964b89b8434c4d9d95165a6b3cc599f)
(br 123
(br 54
(pk 4 10 0xeb4fa0d36fb1647911bdb10c1b)
(br 121
(pk 6 25 0xb959ade4bed372cded21b0f2c443dd9e13992ca72d3633de5a6b1642189aa80f33b084b1bff8629f64fbbf254599806d7e66f33129dd09864c392dc21b0a9b255dbb732eaa0279)
(br 139
(pk 6 25 0xbf4155359db8b210d8c2eab945937957f68d239c476827fdaca71f679e19cd543ea0e01b180d50f2e874692afccc82ff3ed699477065fa597eff9e6c2a6cff43abe9f225f9399679)
(br 50
(pk 5 17 0x1ef3e24f6bb6bb0755113b75f3269c505858c6597)
(br 91
(pk 7 25 0x59813624b6112ecd7e2f5543e18656b1e0732c4b729d5ecb43b19cdaea196b4679878b78d076ff7e87b4612aaeb46acdf7864b497a96b070261220860d1666bb2ce7d852527d7ec20669c9341613367)
(br 42
(pk 6 31 0x78a1c1e3e6c6be94ef4499fe7bdeaac9a790da35515d5731c68f3c6b86cb41332fd2cb7026f1c359b0999fe7346b2e4b9baed3e3bc9585)
(br 10
(pk 6 25 0x4d8ec3ae750d9ef33bd133f2c276fe18d727973fdd0b072525a2ccd7618ad36592df8ce77b0a0b4efd9786c221866226b41257420dacd764bb9)
(br 88
(pk 5 27 0x19b1935f5d09342357cd0ae4c55763a2c9729d543946b5cf65bb2cff0be1a09b221)
(pk 9 31 0xf97d8664ad3a34243af3355de2224ccb731862e9fd71874e6484d5e921c94e7365dfe33d6457becfcd20eb501a92a724d3f845af605ccd6e1accc95972dcce228d3e6bbf727c3ef358ef7c35f5596109e5d060f2dcff4592999eec36730ea8661de8cd4128292d1b35ae53a35767357866fd544e7b30c19b3afd4320c0e834d88f4cc22283fb70e482bf6b7a2272d171860f1570dd516af43bdde66edcc3f52b8bf175d8c3088963616b99ccc997e323bd853394eb93daed977fa9cd98fbb34978a2d9683037b386af6124229e081fee74fce8d3365d8382e68f6662ce06df6dfc3fe272c262afc3336596a35767dcfdbe7cebf10c0d832d75649b86cb4fd99212d4d81b825f919071699c45d6f746a1d3e11bf59d3919a87337ab1afa7b3987253a35765b9bfb2dfe3355eac9370c67421252dcf67346b5d76cb7bc26876106d66cba7ee4b3c2819b361084f33de59c392966ce8308ad330e4cab70868d5da7ddbcdc30897af63e1acd14183cb739a4acd168d334f833869fbf65c392fdef03eaa1dea197f835f65056fafaaa7bccc1e674d92930e4b743e371)))))))))
(br 193
(pk 8 24 0xffb47159cc3f0f01b07e36235c3fd4639e6b3d4960863866b7ab2ef1399496e24bf67c68a6e9017b9cc5e521fc39858e440362f870635d8aab2ef529617b45806c4b125411794ecb3ed8e2fc68b469eca6cccc77b0a03c5e2e8361411da2c4ebb05ecc4feba869b09ddc9404e6cff52e4a576f512018d14c39e6aa26c63cd432545acccd9c19d97cf617583c530433c389c4a55879677635535969898b276e613dc3c130b632ceb26738b2e17f3d2ccbcc3a32507ed62cf0e54438bf0d977fdd6b69ec24e6af0bbee8386385e6558b30c88bbd2ad7579ece60b825fa93b999905264f6aac626ce79)
(br 221
(pk 8 26 0x1ae7d8f806bf14f0ba64fb1007d643a6b39feaa5a6b133de76e2c840e1ff086c27f398efc17920be7bcae58e0ba5f0c4d2c528d6f603f1bfc2624ce007d37492ae43e772cf0a08aa1387cabe96ed93596b1ebcce1ef0d858c3f55439c4d6b313d72fd4991941b1fc59aecb8d330f79217193db193c4d859c4554b66d1d08bd72f9b10974cbf0bcdb38cef6b363552d35899db8b2ca7bdbc27f5d85d67b631355673c98afc6294cb79ea9c4b976384a2ccc5af79bf934d78d18df32dd83aec59474ff37842c2a7d36960256f7bc677b6b375b0745a0c46fc392dc67584edc2161443)
(br 228
(pk 8 32 0x117970c204b9ff94c2704d6d9113656996cc7fb8a0d963b99e83d9e7b809fe924ce27b7a848b45d06c426610da7e1882640f02b350cb5d683310b869984366dc0604613b3327b5b4a6fd1665c6999bc39474bf7bc2feccd6873de54db5cb5168d5d87276e218c2c73edd37564f79fe7b0593c466b36e34e160dba7d08231a67ceb4d688c84c817c84366b01a54aa4f799d376e8bc337a3a8d5d8ef1099acbe14bf3c81b4abac45668b419346758421614e6aa798ef35b5d733e017ae06c5d8d97399664c0f43ba6c75539d3902e09b732c4d9745b0a9cc6ff331de8d5db0a523ca7cb261a2d769f6151d4b)
(br 235
(pk 8 29 0x27661e89272806afc62f30e7bacc23f13da12682ebcfdbd44e516c51a83364cb8ecf0ccc3f8ef32e2dd24d7fc2357cf3674d89bf56787ef77d8bc16b392732ef5dd64d0d337f136729cf325aab2cf8650f085f39fe3f8ede2b36c877c392b6a2d06665219e79cdeac1d8537812cd7d6b809e4413333a7c568309e86b31e44905725987d5965b2ef72694ce282f531bba3516526bb3a0cccd79f3d4f21bee566830f8927c8c3867e185cee2f630f82f84c6ff45a099aed3652329ff86963bd1d1e426dec2a7cb207ad)
(br 249
(pk 9 29 0x1ea9e27c959a1c04cbee3b63b3d16126786527514cd812f52910efcb932dfb5d85294b0cbb3c905bece210cedc9626cb765a0a72ccb12ce6b3b71d9e65392e7c9b5cd52fc7e6bb2d7ef66bafd5e4d41759725ed93baf996e5cb384337b0a538caf876ca8350ca666bf631398644bfeb4126c216b614c2d9972bf6f0cd262192cc4038e968b85aa410c9b2afad741759bf9358c77b09e41f84dc3614d28b38b194dd60d9ac4443e5637b8add67117beeccb42704ccacb2efcb95232a09ad2b86ff934deeb0f94c4c762f5f4b4444ed94194bb8cf366fe3c969992fcbf2cd9c3f45b3d1d6396c94397ef62f0664ce25b9eca576cb8b343ebb210e4ea627b6755f51e6bf5ce30678679b5c257cd8e3bcc4b733b0a2e04f0a0ae4ff38968883fb33ab468b331dec29bf949917e3eb3116126b4e823bcedcf22ec16f759934b912ce90d84f78988aa92c3f9f00fc30b99a0b0f5ace80f3da0ba6c6414f179045de24b4599a6d1d3fd84a47937a35764d6153e59)
(br 42
(pk 6 27 0x248bc7ecf7fd3483c5e649be313decc754b3f133ca0cc9af235f2c4305c16cb7bc174b0cdff86523bd1d1e4de8d5db0a9f)
(br 10
(pk 9 28 0x1f39337acc1b4daeee4bb52bf1049e57b97ecb9e34f947e5fbd827868359b89aedfcb37b8aecbeb9fe5cfce528b33399d57e499b0cc4335dacb4d7aa2cc99696ec2aed36f79b2bf7b0937f4f0bf314aaf0857b67b4584999fe6f6421cb0a5b9bfaed969600f109699872cf4aabe130197e2312df3c30960e3bd856396e6fe671717e3badc13726fed382dee7359b387e7bc967994e1a6aa273e0924f2d9b52f7cb5f5843f69c7794e7bd558cdfc124cf22e44dae109045c61c37735dc4c36b805dd219d4edc57389fecb96acfed6899b0761477bdde526fe3c990cb5cff93cea7fa09ae4ca496173588afccc83365fdb4ff9e44ddfcf986ca9b27b0934acbfb335dbf90e2cc11dc92f0c033cd16173361477866fc876fe19736cec33e291317bd58c64f3ab19e0c5b5bbbbc2d18836658f87843336d32925a2d0682c29feb)
(br 263
(pk 8 29 0x17f2a2f7494c966f1589d0584e65394bf76e633c97fff46aecce132915af9b2f3630ca0e233329c391dec29e68b57cde3ca6f5cbfb695ec34db3ce610869aa89a093584d73e0bb5e0ccf65dd30fcee2f61eb24afd2a4d59b0898afe950f65599f3df88999967917ecfea833efac093edfc653aecc04452a8d57a09cdea1fddd066610cde18c9e1df972a53609e54de797e24bf3c8761f842aa273e016ff0e1907ad)
(br 270
(pk 8 34 0x1f83f65c0b0af788fc3f6caa34d20f4bebada2f0b29d54cb4ecf09120ec264b566bf0ee778c1a4452499eeea5cb0846757bc77cbc331c699aec49112dd84ea53e36b8869b04ee7d4d7657b184c534a86220da09ad7e669b41bad83abec2acd1d0b3ca9b085f653b2dae832dd870c4337968b97e6ad038067fbed68a0dff4aa357e8b334db0a19adc1d77ecbcd00cb7c36bb0a10b5806d8f0cf61217419fe8b3326b0761576c48b5a9e136c2b367cb5226903ee4c583bdc3f03457e249ab339aa869b389bac2129e7c4a8366993adfc264d295f3b073fc21872cb96a0dd68e9bc21614b74f9bfa592a012c64d3e71115dbde21df9ec649a6fe79)
(br 88
(pk 6 26 0x1f6ee1f9ac9e2794272ece8841a55fc26bc9358a57cebfc335de885c23579f989a610df3afd96a70070e5c91fad16665ba3a7fa35769f614dfd366f)
(br 81
(pk 7 24 0x2cd0e334717715728d7045ca8db7b9af82d3885e64d111f79b3261330a08ba9c1332ff3a84e370c95f779990f36bf32c1d24eccc31f3b9ec1f173329ca9b0e51b7d474058e933266755c32684aec64a42eb4c06c970c432fc449a820d9d585ae5b872bb615ef32e9a5eec36fe21d9cf22cccb9b673999adfc9a108cfee22c21a67bd544e7c07ba6661f834b6994b0a7c79eb)
(br 60
(pk 7 25 0xcb5997cd34b359f976ad6d4186d54c4edc4d9c658deaac86366ac85b2ce28d308b9dc9a4af8630ecefcb516831160e4d3330afdef0b70db7f32e7b57887ca021ef2aef1deff934cb5e06de607c5966edce95a83113305e6cb4cb97bca57e32ee6343a00359e19ecd088b2e07cd25e49a663bd5f60e9b5f847ee6183f0f39db4ca477a0d87ac79)
(br 181
(pk 5 15 0xd70b9acb516cba490404b4edcf7b2fb28359b699bfb0a7ca479)
(br 67
(pk 7 22 0xd765c258cedc21aa85c4cc72c132e11de7bffd17f65bb2e8d1970d16c70e0fc1889944ecc877bc337e6665cd86682b907d6676e11a51feb7268889dff37b0a7bdacca6b3c9bf8269afc1b269699e61a63ca1cdfce626b355679f09ad)
(br 53
(pk 8 31 0x4a9ea879b615982e6198b2a08c6f1c311774dc4ce652f5196474fd73fd83998f7eef086bf0cd792d8bf0cde0f468def62735ecd0ecf5d949cdea3d9bd36ce4dc113d72b4c0bdccf849af8e41c33077c333d72cd3c3310cb74ffce27586c1d9a9a5849232fd9ac9e3bf5d0e220f4599604cd367f8434fafcbff77996de8eb7797eb926d9d3e87b6825ea7b35dac9ebf01ff89f9b7ab1899e4d75fbde39dc273bae73ab713f1dea10d0e754699c4e9b4fd78cf066bad37f)
(br 39
(pk 6 23 0x26d6eb36565d54b44c219acedc0f4dcb65309c115c165a8306ebda71dc9729c87e4fc67b7aeb81e7dc117459597535e34f4595ef18ebdff8659df999967912b7f)
(pk 9 36 0x7b097ca753fccc4d7e2b27711923f7dbc5556d17b46c71366b4e733d9d5eef293314dfb3cb4cc89b87d1d5dd7b2e2409d7bd6e576b3710b9275e1084f2aab2ec2bddebb2a99736ce5ab34f35c43172c21c9bcb73de1aedef2e5858eaf8725bb2e5a2684214d2a1a0b2e10cd66baddeef30def4189d37951d3789b025a6ce225ab31719c04d6aac626b36141193b73c88218d7bd5af36026b879438304a6869b09cd66aa26cf3e27cf53db1929fe4f0ae066df6aab36769c16268b2b08699699db843107283f30a08bb469767205f2d8f4e5b9c4db949fecb93cea59dfa34cc7b5f848cb0b4e5a6aac61f9e4d74dbde5cbed767f9d51d0e4b769d9096accc7947927bdde9f27a7bc83de6c2e4fcb1bc0a0da705b39ef11611970a2ca52394c9a831146b2ebf332e6099ad632a1d7e0de189c451d4f8f24c46d7b5ca53e27111e4df54b566ff301b189249f94cf0b4aaa87ff67f98055e82cf26fa28b3a9fe8d65ca50622669b5f9b3660658f5dea667f984b3c395533abef77932fdef0866b82391ca67bd838cea2d66cbb0a4d378889daccabf09416365cde22f529871877e790b74d9064afc1679b39cd970d31e50e6b59aa899ef9f2dccd100b7f)))))))))))))))))))))))
(br 34
(br 110
(pk 9 31 0xbb669b0b9fe4152c84c554ea7713670872ad9b3d7d0fd5e63823a8904e8c9b2f0d3509a2df94997b44d3d641f95f15356bad1492faa56e1d44a2d7d635fb29cd6d0fcfb7b4917a6aff25c2cc981f5f86825f7ec825965c82a48bae132f14c5917666e7ea2acc8d314c5ab159a11fcd218129889ad0e45b32d68ca43f399341550c54bda49a33fd3745aaa6a248a5e136b967dc557da6ea1836f769c9777f0ab2b44e69252bf35a1cb45305dc177bdadacb9ada350cee924a6782261245021f9143d7e07d507e5e22c700ffb0148fd6b90fb08f9b4e0d889260917462ef711f7aee61f95e24c3e24527b200e1416ce78b8754d5070acd97491f35f9973700acc76bebacd682b687e4ca47dbbd792e09c57f9372b984ef5457c15a20e57331c89a726f867f9ce5e639cd073c3fe2c59944c762bbbf849c51494cbd73ad7b8e8b67b099559023aad13fdcc26c354aa3f2ccb21f74cc79)
(br 180
(pk 9 42 0x18eb89b3b18318bae92776cb3d0eaf557a84b1b390fc00d7b5d7534e18b26854d12741b3391a843453de4c62b7635459999cb5976b24b9744d1abf274f7bac9a6febd179c778462e9dd853622f70fd8cd0e1ad1293d8ef2d2ceab276e8b6b8865ba3aafb2e96658d1c9b1ca4f68d5f9975e31128afd33a2ccc23c84ba3921ba3520ec20852d6d13968f72cbe19ef11342ff8ac67477abe4eaf4dfd6897906c26ce6b2d45a3a1c8b22725ca42379826665a2caa836b6b1d357dbc4c3d769ce6cf564a5973dbdd368aa70430a613ca2cbbed1cbca2b131b584314f164e99ccd5f08c59931de9b3133dfb2e2eb10facd36d94a9af15eecb99c256d7fdd66fe4d08c08214693ab4007283d143e8222d95983a5a8b564f78b26857a95f9cce1099bb72e5349bfa5456bd11138b26b2d2f211bcd3c1debfbaaad7468698b24688cb3a7996ecb94e76e10836b9139f3649f6706c34cb7389e6aa261084676eb9bb2fcc436442533428de1410865cca88821aa06c3c9d339986fecf3e5fbb70e41098969794f99de6af8462e27cb7084f79679)
(br 60
(pk 7 29 0x1af96001e73864b3d9b73fd04eae8583ad165a0ef6d845d4b4a89a0dd0adf2d1719d26b5c31cb098baaa493110fd8cb73a85d9760eb44f631658872136e61bfc9731ac6948ce86ccbacae46b9ec569541e1a0b640359b38a62ccd1d0e479)
(br 40
(pk 7 37 0xced72dd5f0850e0be1bbf8b2aa027f9acf3313b701b43aff2d972d5546b3936eac9ac97164ff459e6662fcd1b3fa50389d0520e6f4dded99d218ce6fdae0351ba62f3bfe1f9edc44c85db9a1b7f0d0dc67463f38f39560e4d4755f23546872b926086bfbb16e79)
(br 30
(pk 7 35 0x14eafbdc4edbf7e95043019a13136e7fded89a6bd26b2f0cdfcf7ae58d46758568ab20b86c26cecb8a74b996179d2ecade73b7578b25396ecb9ef5c92c34d567cbf2592eb9798f9d54ee834119d14e1b3339a7d689499c973dc691b1629e3a27f2c21dd8722fd5e872d4d25e763519d5ed842f77a343927aa9ed8cf334276e7bcd62679)
(br 20
(pk 6 31 0x3210191a1b4a9a1416b9308402c2f31ee4ddc6743f29cd94f21d9d68825d9859eb5b5ff13deda6cde59dbf2bd4e4d4a9bfb0b5c9abe33a108869f3d9b75cbbfa3a8b25f0cb7)
(br 112
(pk 5 17 0x5f84786bf08eeb658a089a25b88a0c26cab40db58f367564cc53d997f3e14e21979d1d)
(br 109
(pk 8 46 0x1b003ee0f0fc1d39d5fd5423c2309315c3f068bc4e2af0da548d5d35e98f078626884d6745e66cf626b134c5e7564f78f210d3e26e0f335a283564f7df85e74babe61f7f0bdb717e59d179df3ded8ce8426757d6a685dfc976b8f2ea74a284af6cee53306eedd5e92c1c23275065b4167b56bdf9cde9b625a6b6353fcdbab226889a659d77f3de9f342afbdc5e725d2d165ac75970318a77c768d5f3de0da3ad726cb25d3e5909bb087eff999d7ed71659c99931e572f30e4012f3b29ed8eaa5a8b41388721097934279989cd5e76eb9bb)
(pk 8 37 0x5fda92e8b63c9342efe1c8ef3ccc4674e610b2ed704c45c38de225c95f88727373d4bfc6e2089301aa31bd70a0bbbbf892a75be189f8e6be584d9d164b99803f5d558e07e335fecff46a2fe765cf3564d66733179d1d06c97b93e72372d7fee15e3193d73369dee8ea2c974d5e386c7659d47e12cc852a0d96b0a0a34c840379a1b9837c2af672670861fc308cd0a1b96a083601a55a388a37e730dc998e7a2fc2377c76b6bfeafa54b44e226845e700cdf7b6109e6fd6b2dc9a3a9aa6ce61cb2c48cea43313ecc596378abd24a4b55586f621bdfcf8456850eb77eb2abddfcbc96747a9dc3f456724f3dae59d8eaf25c394694e79ded8ce9c4962689cd54edc59bb065b3b5e7d94ede49e6539ad558c4d84f679)))))))))
(br 26
(br 50
(pk 0 0 0x0)
(br 46
(pk 1 0 0xbf)
(br 180
(pk 8 35 0x236c7672d1a50f3e33ad70e4641e270fa2cbe766d1d551acf34bbe6b5e85e979d768d50c6404b74d2aacff3abe0d9a13cca7258b276e1099abc93483cfcc056679b089c9357a2d1942e0f010fb4d33a19ab1d896976570cb93248f68bbeeb18c532e9a25caf276e214592b975f93a4d2ce1552ddf6794e9a5d0b1468aef769d7e526735cba9746b2e824bcb30e2c8d959cb69dfa5e5a38c967e719622c2528d1086ccc23)
(br 42
(pk 6 29 0x21190bafc6741b62be604b421258bc5701a4f46d0fa736e32f37c433540b5b8210066583be74a8ce9b74591a96ebc99aaca9cc3df32e9a273331a733799497ce345bef38ef4daec5e7)
(br 246
(pk 6 29 0x5c1b19731c25a6e85f3acc4505b23ce49b7b7c9ecb25a2e6b1935d6be9f996976cd0ed92dd5e0d92e6dd9682032e654b3f145956370d7e668e9bd769f)
(br 202
(pk 9 27 0x3d479dd2280115d90e1ba8796e00ebec99ad68705be18fe2d6f9783d6ad9635ef2877fcd596b9a7cbb316c10c39aaa2b8bce6057d6335a096a1ddc62aaf16c9ad0ec6953e71f9cd5e2ba2fa132631c6e9ef79c67195206bcdde76cb13b73ccce9e6dcb30272c431a565ea4f36ecd46832c2efa7295399a3ccb7c4e504fcca731c2f087cb746ba10965a2f0d2c0220ceaf35ea570ca73100f02bdc32752a01bdcc52389cb073438504d62d5b83f0ecd083cce798069560e058e2d65afac72939af7340244d60d987040dd5322e659963e5750e2f457fdfa799907e68b74b859b722a9cbad735b882fbce43b993cb352752580596aa820d9a1c265c5e5c0c81598ae566ab2cb9bb865a6b0ca9c77ee53c321d5759ac84035cbfe6e853496e65db9ac322127b79d894a369a2bf)
(pk 8 39 0xeabe825e763529dd1fc2f7aeb13a0dae7a8c1fe70bb647f75979f0a692683607de6f4bce52fd75dd6b9352a129a6cdd39f279ed7d35cc80a7d67da7cd274bce4d0203631c2af89d4326ba69a6e9de45f4260e9f871ced08874e86fbe69ac2237e8d9a2ddf06c8d8372aaf9669b4fbbe037ceb70bb068ab2833282bdb45ea127157d869f24bd7340f41d39ec95176c93d86e72c598b71f9cc9e52bb06d755fcb5be11be718cd2c2d3865a174dd42987179e34f32d33b75567)))))))
(br 10
(br 112
(br 18
(pk 6 25 0x5999f74e61292af57f0acd4379f358425b965a6267bc1d44286e666765d844d97865fbb7006e10b39bdb255380db1d9d83969ac0308c7789b19dbadc394746459)
(pk 9 37 0xaa2503b292c2300c77b2159b1d5f30efc0fd72ff0a615ac12b4b72fd886dcd91f9484b0f2c4d30688c7cb46a6391259857bc12b708406e1a63dbe155133ce7c009989639ac277ec2997665a5a65b97ec409bf32d3695845e2679cf9b3a1c94e03cc4cc33bf2d3016eb3106d2b2e5212037269c24b0d343741133ce7c0999e1a9c390369f5bf9e807d7f77db295086cb07d8afc01c1b3c0d99d339992c0794acc8d434c977f3e5fe3867849b286b3058bcf357d5559130d367202ceca3cc42730ce28677d2d325986f7846943906b86d9cabf2ceacef1135bfb8cb6b4fc741986d6f9899d8590abe1c8ef60ec28432dd8e138ebb70954e62be6736423bd1d638725bb0a5907fd2b85d6bd0f9b2c45a3f328bea97b66249aa5335f2c957e9506ddc5b349144c94bd7705b64cb1293045bfe39f8635d5e26cf4ac16b0424583999904575555dc32d437326193bdb36ecd35bdde7364210cc3cb2fdef638f3e84cba53399a6c39179cb4c19252965c4d8e66b7474778d7851b74978bece6bde467434dff33a83444d30848d44d1d253de76ec33e256fe6689afd665a61c8bce3bd1d616fa61965af4d1))
(br 109
(br 171
(pk 4 9 0x7ce7e6e9e1b5ccb79c27662210d068b)
(br 157
(pk 7 25 0x1ab1867d9732ef59d9cafa7bc677f8e7bb3aab227416530cccc2ac8ce28cb9f5f35cb2e44c26167d2d8c66a3abe69fc34d4de2f3b07112ff1da36ba0b2155d8533949335c721fe6cae96ad357424aa73145ebde433ac96994e72e3bd85296f38f26f13a09931affe74d2109bdd6cbaf70dbce6729179d163bd1d6427bd850e421aed3e3cbb7)
(br 185
(pk 7 31 0x3df4eb64e2bd56dc267c304e298bd48a1fff0ffc3ac9487e1e74b30d4dd665ef3b2165c6306666f5f8eabf6ba0d850cd9cdfd83934dbb2137abe1cd50321e26b1134c5e6613b330fdd6af94d063bd83b0a676428e8726f76ed58fcd7ef7a2c792fe7cbfbb19e6cc35f91)
(pk 9 40 0x62fd074de319b75812c54c620f450877e612f115849af767018cec2762f43c9c63063e72561629553957c4f0445972d173eacb34c5bf856b1879a66ce434c66cd43f41806c84f6e07e0e486dbbac9a7f9f3bf34a90666cddfe5b2e1379acf7625269817e7e5b2eabd79cbf3b335ae7c66ca8b4740dc33751369585974183df682cd35f35c842d74b379d8667e84614cd679355f5eb3cf9b73ab0af99e433be807b0a430d36bb562386664c12a695f341b0b127e8796cace559742be8425a67513007e1a69fb75a0846d5b2141b073aafd8998952d167bd1d65c26ba6bd6ad0625bf0d39f35ba14757d4589e144f87a0b29eda363b5c2174a6d5925889c5eeb932d2abc4cd77617f4361935950445173ebde58d9cb4e338fd4e421615645e736e755f35f5ae2679a0e3d1339bf19d05a0d5933b79cf788b214599d5185faa0e673788a557bf3abe10d163bc5e7474f7b79d76c2b211e5db833624d5e8889d06828b4745e71dec2bb642c28f26b2c8554abfc34d222823bd7cd853389d909d51d458f26b798721f23b8eec6a87e2f3fd96cf1d5af0c595fb21331137a2d368313b0a3bcb4dbce3c99))))
(br 113
(pk 6 20 0x2799e2b65e2927129ecc53bcf966b259e619ecc7e3227964f7afc521f8bd8d25e2af29cedcf261ad55)
(br 117
(pk 7 26 0x9252f57d8a6bc16f139a9ca43113a92c06c17a74159991127a55bcef53de672592a2c8dfceb444b8c4b3ce4b2ccc21a6d3f8604b34e658a55978667336f3b075a27bd9745abe3bd851e4e652bb4ffe8228fbe7bdb37a6c03314fa433cc982c90c36fd115a276ec1c4bc2af576672919bf)
(pk 9 30 0xaf086b92917bc4e6c3439acea4bcb33719eeb4c5bef394e66bb72cf2e5aaa2c9a385535a096a0caff763a55de4a1c5e10c228263e107831d74fb31dea890c9ba8aba717abd8f0f8f0ce613ceab5ca837bbc4967357e7a2c25e3191139a2cee83bf1d478ba83d8eeb1651b30d78ae632613d732634f31ef39cc7e0364d9c5578b19dfc73086de8becf330bba54c83386a8238ceea7134cea4dd0e18619929ce283779209e1a7843258b30793bf09b392a2e29499867b343969ade2539d4edd544d8cf29f0982babd9d256a2f6cbad867bc4f5c679b2fe2866e25a8e448785368ead4e226bf750c4cddb80864f0d2c27e1b098846b45855f36f3a3a8b398f252f309eab843c32c896bfaa6ba4b2eb458384308ca57e9b475853fc792dd4e0c321a6cf357a0d554b3cf93e6bbac1690c9e022bb39dbaab192182ccc66999b2d2cc2aa5a274d8f24d1d77f5)))))
(br 18
(br 42
(pk 6 28 0x61330a6737a9ee1ec773a8a63d39c28073e8d476fd84f633a39ebe6e58425a5fc3b1aa9ef19133b7)
(br 112
(pk 8 31 0xab95df0f63a07114167bf442c2d960e9508cd3e5e69edd36fdba1bb39134cea1a6beba13b706892e685559c9fbf2aafd3e96261842163a077499d05b26611d0c4d5f59eb85ed5a19856bb21670373e11abe76e3bc4ef980856a0ef6d8ebd37f13960e39e9a15a2b34f8466f57c34c77b0ac2a74743914992d30b32286d5f3bb3b292f2d1d25d4d10e5d6018c8462676e53adc65dc9b2330d94eeb19de62633a532e542357c1cbf6eafbc555944ca49679df32cdbc338320ddcd9229b32c235be27845f31161cd73106f376e5a63be1fe17bc839f5f812557e9f6b)
(br 46
(pk 5 13 0x10a508d9ef36cacc1f0f9a5ff4a92a1b8eef017ce4d84b733)
(br 109
(br 110
(pk 4 13 0x1272e733b9dbb213a8998aab0d360f67)
(br 62
(pk 0 0 0x0)
(br 22
(pk 6 24 0x3093f9d9ebeb1c3f35ba64abf5cb103f39c301b8ce8624e4d0a6974c96955cad160e7e633a108092deda0c8d516673cc9733)
(br 54
(pk 0 0 0x0)
(br 274
(pk 6 25 0x2f6cfb7261bb7cc84eef4d26b26b11de184cce986d14a99a9730dd47ce4da13cd838428333bdde8b33)
(br 182
(pk 4 12 0x25a62ce5721c70a5abd9ebeaf99fe75c3)
(pk 9 30 0x27c36773d86afb2a2d8ee844a3edeff3a2dff33dbae41b742cb858ec72c34c18e1b1395fb133264fb46c6cb9aff2035e29b9c58e7fd4618a6f879c820ef989d36b901ac7679f4b8c20ffb1341a2d36b7d9cb0a3cafcff6841a762acfd9987a98531cf33c08e6a612af6745cf8cc33e8594c3c7cb12aff3932effa0e3fd96bf1dec2a58e265b1cbd144bfab3932eff3d17b1e51665b08cf3cc794c282c1d7ab91dec2a5d9826bf08c451666cb25d3ed6077781b56497f9d7f860371d9ccce22834599d508386b362520b57a0d167f9cd975a1a11393fc05d3629b1392eafa2c77b0a3cafc33b08f9e987889f2679b3e75f9de25b9412fc0627cb25d173ebe64165afd5934e3cec85f2cb9edcc7319a463ee3ba29e4dfd83ae4bf028b25e7c0b45becd09de33df36ef0b92673eb9487ff3b1d7aeb6ad8afd069b1392e8b1deac8f29fca0889d0584259f6730b145e59bf8ef27ee534b2af797dba15f320b09330da165e8397e7cf86a9ae27f2e2996792ffd4278c7eb2d7a52cb9988df355b30e7d75bec1c23672e85593f325c9d65cb3bf3fd06bd45abec2873633e3bd2c9b6b0975d6e6810ba62729a5897f66ce4b49496671e5737d01b6684e6fc974599d973375)))))))
(pk 9 38 0x21af06d2a6857d3f32633ab440492edf19d274d095e949b474ab1dee67f9c0325f0d16713cd959701b2529dab18d7aa897d6771dbd44498a7684e292c725d178ccd85398c80784b099ccf0deee84974759745928ef0e4f361464e7153617b65e89ce8729ccbf539a292e05c92dd1d45b1dee33ae3c8d75ba34ff39b2e9b3a94eca4b35968f9b4ea4326b59bd8250968b7b766d91d3bdbca685f393c360e8b419eca6fc679d4edd1b7592ecaf1557bb1d25a73cf0d97398b3cb7b5f866a702d2c2fc999ad31f8cb610f6e66028e91a869a343965d6e0b4d8e7acebafcff1355258452682d92dc0fb93ccccce8e8729b2965c48677b7326d9704e29cecf39b2cb44565949c5375b1e71b7db3fcf404a6566bc26968b7a99a3b246388321b65284c3cc75384a351613bf0e4d77986724ce9bc3c65be121f74dd2bea6ef767b2ad112e489ca29ed06bd35b13427e69a4bf7ce0363a352a798426788db167a9bbdd34bacb515a3afa9506cf34a00d6ec1c6ba9cfcd066bb945906ce66edc16f66ce794f03bf74575a09ce095338b6452e6b68bd9e4b9dc1e90d8516c729c3fcb9f)))))
(br 2
(br 50
(pk 7 35 0x25ba5986d0dd8d7347cd2aeb00c975e806ea0df6450f490fdd0bdd3736e8385179c2ecfe15f3afd16f90fd16cc5d9f12098761b3833dd6189a61fa434394cfb89ead78d3ae593d7d2d3066cda0d66acaf6eb391dde6dcea4f46e15ef2fdec3929cf3556319133b7)
(br 110
(br 22
(pk 0 0 0x0)
(br 42
(pk 6 20 0x6692e5b8585d5596bf921979b151b564972dd0e24278c265bf899746a6673294daedae3bd85)
(pk 9 37 0x2dd059d5ea4a73740881486a1abcd6875f43e5b145ec6eb39d1ff150ec6b9b32bce61e63ec84d6e3ef9d6ad574965c13352e579a31e7267b33bc4e65bba966cb1343d16c20d8ae458255af18d43d85e2af358b6a92eac9d44516827333dd20c3cdc669ae5045709fb084c3e24d6f9fe86e418708aef24b84dd48d59786ab876bac725d7d17a6e6715d168755af5647d9353955c572ef29be5c3aedfc35eabd8387ca6f111bf2be49eccb7329f70e849c55f9ccf6e458730f64c3ac976bccd4b9d47796ee25f9758ecf09e14973ac65d2f31e1cc297309124d648d4caea68f2f0cbf525d8b09abd5965cce8765613994c13ef642c0d119a7860371105b075c869df4572355a26b669edd7bc8c7fe65b92e7fab271539990f363daeeb83ec99d55965c9760e3b4929f09cc5e2dc61d70f657e52673313a0ddcac9961e7ca59f89ed255584c35e05c8e17dca4d4a9688a2db2c1ef6cd7590371b01e65e1bc7f5c4aba3330e40bd70661f7465b3a91f830cf926f162c1d5e7fb1242739acb57b56b6a1b84e160e1fb3c0996cab42ee185e5cc32f2963afd54cacf60e5e4b725d688bb879a137563b2c3c65816733598e9b30fabcdfae7317)))
(br 112
(pk 7 41 0x17ac1deece597e98ce97937f0d37bbc06ee840ddce691a92ec203785d72fcbce32e9561e5cd22fc3606f5cc49712f85bbc6355fb39164f6ec374f2cbc84662941a2ca57b596993ef105869bde65efa06c42aa7513669872c84a73b73ccb41e61b5e9ac944c4261dbe06cc6d132e5583843097cd01875c20d88c437c308d8e524badc08c9b6583ad100d872e6596406c0b3896fccd1d)
(br 109
(pk 8 52 0x99971afceaad1d7a6b2744e49a11ad160e2d3b7c167b99d09d9abeff996af793fd069b625fba8365bef30d337f7bbc8d421179c7784365d16c29b725d760bcec4b3c29edd9a6ce4ea1a6aa5a62625efcf36719acf398f9a4aaabcde551df6abbe5a33fd6fa2d7bc89a64abb25c34d86c6b3e46a79bdde5a675672268b34c06f5932ecbe8420d66aca6e6b4daf70b96750d3553ccb4674215cb0b34def474052bdc2a29cefc3f639b7059edd8d53775ba1cd672ff99fe27d4e43f75b29dc9dcd7fcdd0ab2734107806afa2c432d19d085872c4d9725cb207ce7e610af21a690dd60d88a54b4ccf33de8e8434f9374386edcbfbe80f36109c3bdb013b71659af77a549d3591a843333de61bfc79934c77797f34934dfd838f3108bce7e6e8463f399d76c2a3a4d3f90966e875c39)
(pk 8 26 0x279e631e744537059dd16c7c6243277e66736bb2e9b61410c0d99afd59316719a66c2cb96e6747497750c64ccd4e1683c45b2c7331f8939675551363526bae5f61f8cf5efd650e4e62c9e6c85593889aa9db98dd85bebcf86619a7b0b0a4a675db2e65dd4e613f54f9275e2841263e762aa79ba156494ce5bc5330e4e6bb290cf2e2e49e0b642e981b79aa84dd4765eddf8662196e6f565270d1daf006e5be5cf8903b672965d909fec6f1496529eccc4edd54d6337b)))))
(br 110
(br 22
(pk 0 0 0x0)
(br 50
(pk 2 1 0x564b7)
(br 112
(pk 8 27 0x334d9c24535c00edf26924a4df658c117e182322668781797330d782d978abc3386e5b89c1ff676e53fb75c8cd294a989aebbecce6f157834423135fb39679e5996e3a6ccbd501b277ddd295253f319d4d2b687ecf789372fc3078b6aae4aa75c2047864e4cc77acf297472157d73285bf536bac386bd5f37cbc5558394b1ce63bd852cb287ed59e64a951659775b1c245ecf29989cd7ed9113306ccbd98b78319e6cb40788d9fff650fbbed9758898756c7331dec2989bfb07254a8369b32c0ef596df6d9672d41997b38a0482bf03ecb2d68e2f0ff0d20eb362ef9bd2a3bc441b3cc0360ec289d36b96b)
(br 133
(pk 7 22 0xcb90e7a3541b0132b65357c83d8f081f160faaa0e0d9ccf6cf4596eef9fee901fd359ae445a079365df292f1399ac451774aace662729125964965eb84efc267ccacd531dfe63495396cb3d7337332fdec6b99b897ea4262f8d8f6cbe9ccb2bd9800efacd06c27f2cb18af9a5cc38d9975e4accd45703d540525e2731145dd3356e526659)
(br 139
(pk 7 29 0xb7104059dadbc45757a9c9e2a6e987c5ec65b8575a5d6b1118b1e17fccb549a53bbf14571dbacc2a60122952d5f45e6b266122939b8fb92022fd9c330e1c03295f9989d065d9b)
(br 91
(pk 8 32 0x2e8083d0f97456cabd9f2caa2bf0cc3aa1ec645613a27b4957c1679870e22fea548d596d7c3862b492a895b4e62f4396ab290c9760e3fb56eb027fd04896fb585ecf74a54059ca45d659e325547f2f6b9cea9cc50063e5dca7b09077743ccab46782c65d556be1b32bd976453160c7cf57d5eb46eb414d23b3edad9715e252735f9870e07a9c8a5730e7a49ec5e0bc1e623bbaefa1bb1cf62b94e6193678a61eccc3aa5e83d690489762ccfd9f733)
(br 85
(pk 7 34 0xcb9aeba7de1415be0f599edc5755da33372c8d70cc3ff984f2ee84c6ea61e392e31ceb852187d4e6a987591d5fe8b43c503f877e7321d8ebc5b920ab159f9a6c7c301ba9cbb6d2903decb733)
(br 145
(pk 8 29 0x5d2e966b957f75935f559fb31c3c7ccb3873584d6c529ca4c729bf45853e195cc33aa1d1653bfcc24461dd8235a2915694e9aa1dae2bafd16ac94d790f548324ccfb7b1741e5dd729c44c3af15d57243aa45c93d99978c730bc628ae63c3ab24b96e6f23e6ab99aa94e523bd855d964b32dcc73ec59e19799ee9496724cd2d12d91f714d6539e6191458c3bb04262f4587339b99773)
(pk 9 37 0x31c3c7cda31daae92f175e1b2f155e662f441d34af516d5a0d365d525d4392f057ed91387526bad629ce1a43aa5a184cee9496e4482de02f415396ce669d4cbd3bc4f692b916a5e0f7daae8374bfac92e61a9cb733184cd0ee775d8ecc438345af9708a099cc3243cb08dd29eccc330ecea975692e5b998bacb92e0da2ca4cdae6a14e5c61987743cff65da725a7b07d999ae6298b3304f0e089d0663e122ec976bcbb365732e638bc8ac374ce92b6976bcc21e872dc97330cdec7d9d70f194ebb2eb9bfc0becd75849affcd9a8e135a6bc3a2cba1eac96e66c66f4155ce6523bd855d9643be8b00cc4f6831383db396ceaf63134530d8db26133fc4ea5399d7d49564ff63977969cd5e878a6cb0976cce6aa7bd74597ea4128acf3a2539c67b39aa87b2e665d2ccf18acbabd949096ae51632fd20f5a9ccbd5a8b3f7297ed6afba665f37)))))))))
(br 112
(br 94
(pk 7 41 0x22acd7a0f3d17711398431de276c98d59c86e6dedf2697bd066350180dcdff34f6e74d6ed761e5b2eb919d2cd7e83437012f2b4583adf08c037e61664e4944456831f6ea0e9500c675aecb9ef164ac95f2ed99bbdfa6f1061ece774daf734970ac3cb16e8d504efffccb36275068b29ac361b7af8844d1134cc766a544e708c24b960d8ef6184210c06b29ef259795c8466b66a5d5434c4ca73b72d474f3)
(pk 9 39 0x1360478625798063de0b118694b25fc3716e5c01ab489041f9eb447533a5ed5419f64a269ba15ea542307dd44d6f979c212b5dd0b0b15b99b1d853380bcf7857e8d5e16292ebf67679ac036198e5b1b2bc5544c97663ee084a36fd17af59e414ac714e0c674bca1baab10784613cbb07086be6225fb5897c2669b57cb71deb9614ce2292f2c4c3929dae63665a79a3acb7e09f6bbc5e0f2fe1b88822d79e83047842d13c3679640dd512e5ccd856399ccbd998e3912810906c70ca7552565c1e66be66f4db0b1c7799cbfc28cf7261adccb8e84d69e6d0716fa0ae41eb447988506c2c1cce668eb1c3957d8576e0b4d9616231f74d2bd4a97914e21977ad118b2b589786e3f30181f7f8625cd79e830eac56e25cbb1ccd8518b38c7d9165faca6f3ab3cedde2525389b1d9825f0928365f87bbe2ca283eb4445b0583905accc236153665b389d5a66f32e3a65add5fcda18be65799749d705949ccea57bb83fb26bc298b0f2c676f7581b8326c425a224b29c4d84edc798f336709dc3f4b9154e2f4183ccce2108f0c3633b0e7825f0e1e5cc35b8c4b25a08c98c529b2cb22c75f9981))
(br 109
(br 62
(pk 2 1 0x1eb3)
(br 94
(pk 8 31 0x97664aaf97a4b3659929100c18ef432cc9c777883cd74e692cc431ab0dbf34ae140303f539cf57bff43af95ee65375eacb5773568dc1269018e3144d80ddf07a37d303c08060c771fe69f3a5ceb7fd2aafa0cbb0f2cef46f7741453c9d30fdfaaf8bce81ca1dea9c93905df7e8f25b74dd6b3269f39bcb67faf49a6dd5fc4d359a0f0a4186c8ab6abdd2f53b92f2b859c22ff89dac3f5f3e162bf086b35e9fe22e99b72f26b25abf86ca8bcb134434cf3552d3b713)
(pk 9 43 0xf2ecacdcd997ad084361b39b70d3552d359e662109dbb09fe2606317a6ff6ce5eacf57f45599c5e24c22fda0762d1a9ef292afeaa7115d21aae3e6041e0b578bc2766c78ee84fcf09677e759f9f4d7a3c5af847f861322315a3bc197ed63093820ef96d1d8afafd63545553cc024d7eaf434c456646b726b4a55eb2137bc61ac977a5cef80b38ce7fe5d166dcccc842748331d716c1599ad7a2235d68bbe33a7986d06b93f3139c22f6d3b7e06f2f0c1dc0fb74531dcf85e7b6fb3d7e4d962725b4109a5c35a26b8841df4f87d09377f9d2b506c4f7b0709809ef342d596a0c7e52bd11f9c0179b3ab207e5c974599996c28879a0fc2119d2d114113a0d166f4db0a672ef2ec24b867aeea0197080deaaf67e421187e752daf7e7624b805e102014bbed5ec1d9ebd26e699accd32cefc212f2d1109c1194424d3f326f84f9ed1114125d14f78434a19a7af943f46da393a7e66b086c1c233b75b49abd1141b0b421f602c5ff6ac9d26bac44d0adf4d226af095fe1a0d04b5e68b3361576cb4b30b1d185cb3baaefb7bbda75f58d5596b808428eb0abcf3552d164edcb4d8679)))
(br 113
(pk 7 23 0xb91b3aecbabccd854d9497e166196433aac27bd983d437e89d9ecba35b2b6ae58ca541d36ce538b2b726def0b757abe3b17949cf2cf7b2aa9aca716496cbafc7e4698ad05eadd9f2cd679)
(br 117
(pk 8 33 0x749e63e1b3f36cb16ca0af6d3559a55df3e755598ed9eeffc9f9e12574c67a798464d3f335be6e4907f9c211394d2e84d6c49a7e666980ddf08d1a964122316849b2f0c08c9adc450de5ccc21872c2a6d3e0b4c4a0e806ffa3b749994d4e44b27112f6e7c04de4c8d49f9b6584ebf0d1d614cf7e659e5765232e0accbf7aa59689d575d996b30fa08b78d3b7131996a0e1c821620d7a7827efc96f9c06f6ecc9745a0c4e8233a59e14cb4fb3b2e0cf3f962283368e997d08679f4a1365cc734c9f61dc833625a9b4125615db8b7bb09bcccb2dcf2c316484b7eaf73)
(br 50
(pk 6 18 0x1677ce2a6e03594a5f6af2d27ca49f9b1f3248167cb12bafd66bc51070bfa65b89eff53cca73b7135563)
(br 123
(pk 6 26 0x6367bc49b1c9eaa07df9292e8b337b9cd7632e0366cba1eece2aca3a5ac3cb2ed88cf164bb1cbff70844d84b4cf329cedd8cc21ef864d8494ce9ee858c9745b1cce484bc99f)
(br 179
(pk 6 28 0x319313712f5690cff05a1f344fc70fd571ce93afc659ba14b897c4632754d38116d37f73aa2c53a2c1f1a2cf1df91b9786612f04b8c9e7999cca5769f)
(br 125
(pk 5 13 0xf5f575e5a08b22f4392ec70587e486bf6133b563f96e538b2664f19cccb9f)
(br 207
(pk 7 27 0x2631a5b5db2f540e5a81a834dd547cd5e2be1a7a2cccdeeb3994b0a491969f6662a0ece3d41f870e07f2dc34f13a6e4b83ce6530419d7fb8c2669b6b9aecef72f02f3789d16ebc3c63f18606cf35fbdf3506662510cb765ca482ce19c389569cc3df099d547412a599a5ddc13bf9f2bc1a2f739857bfbb)
(pk 9 35 0x26e486c26ac3c98a7d9758aec6bae7ec69d7d4d74baa8ec3f45b1c79bf4636a3b29db225610f0bfa10c5287e971faeeafc745e33d72cd0896fdef86669f3994aecdfd850c466a99f12f256a3e7ea59ec90ee26b979eab32917b1d9a870b69dd6f70fce612dcb0a2ceab3335f816396730a4f342623e6bb0af36d3bddd61f8943b93cf79d5d65beb84d4eaac1d9738fa87e4bb1c5ce127a0e345bdcd09499afc03b8d7e4ba697580a492528972e8b5799a7d0576c294bdd2c17998c7fa5bb0761f51dec294aec21a7cb3a698356ab8c3dd6834146afc5ecb20bb9680b6425c62b8ec04b74b98d7e590f94cfdc709e5c82b3928b7b89aa4a0dabdd668b638c3728b6ce3164b53ccd853994aed3e2494abc7cdd627b120cd9ccd09e6c6bff50cea87e199367484001ebb106c4113c22f00dd3c631cb5fe1bdd166652c2a7c35e7f2c66ce27f2eeedf057a4e5bc59d0e22d76cea4a735dcce3ea6b258bff59b0fd8c924cb554edc09878c505665ad91da35f394f8cd7035249714f0e4865e29bb9f392b426735f2c57eb898bf1d178625bf35fdccf47))))))))))))))))))))))))))))))
(br 178
(br 159
(br 109
(br 157
(pk 8 27 0x2280e62ca814ddfafb633d96a9ebd00fab29cebf1eb845f4a93abd5f9ec76a64a2426181c56ffaae4ed58fd26ab80f489eb4f56f09093a2abf9c56aaaab8f6dd26228ad2f4a6989081145bca8ff639d15ec7128ece44849827f4bb1462af5555757f5f9d9f397dc5a9f17ddaf5555d9fa161598da84e0a74d7778272b7edc8b63ceb13bf629d2d08b4a71a27596a3cf6c76ca7f23794c09ff26aa67639c175fcbc9b9772a16cac4ed5c57dbad94de8f63229d85fd39e10a8b4e01942053b64a05ad7fe05fe850a8ae7ddd6bf0af2aafe5b0bcf6c3b02d5a9c92b3702d3d94b5c6ab9db9e7bc7)
(br 167
(br 125
(pk 8 26 0x1947cf34961e8b2f950d1a2e91599a5b50d2a907d59abca28ba8b6bbdcd238f63ceafe5de3b075d6e997867268ed7741ca0fa39956d1a268f56034e77c8351cee523ed33a4543b3da427d92c59029edc2e7516a0a4b8698f232f76e7ad1ddbb47baf7ccdcaf9b3dc9e7575bd148c563b579c79dd9d1939caf9f69c4d370efe4affbc32d55e9b2b89a0e8f37599c4c2b99bb2077b176da79aacb996b87144a9a9d4e69bbb5a725c06935f64d49a2abf181d48de89340a7393df64d49aed36aff5)
(pk 9 25 0x9b067562be9fd3f72856c36d2f5ff3fd7e4d65cb5f61eaa9edddad75da07134f2fc73260b2d55ca15a8cb0a6d28b5ab33d5ea6ceccd2d01a28a527a6e4b7daae66db55f15a6caff57cbfed739bd8b5b4c763bc561568eeb7eb56f917d96461d9ec5b257cb99f29e157fc75279cebeaf1d226470f6a2b415669dbab85fb526f231fa16165ce6a27e502c0b7edea54055a66fdabfba691817942a3ff73f42a4b4f89b093456243232b24daf891cd92c165df762557f9a248ffecaf98a2743bd5bdba55d2b6b387b781cac9f3ce2bf437ebb657dfa2b1dfae3ddede470ec3a40ef67bbad289543b91edcf6ccdafe4dc0e95898f6d5aa3bdc7653aaaf9b356fd15bdf29fa26dfa3cbde875f2515f344179fd65efed7758282b73957f57665bd07aa25dcd92a9aa8e2f5cd4cd5f596a57e6ec37b1e885ae5a701a733b3b3b17e451652471f8ed5fdfa00d7a9f25a541455515c8f6d6ace28a9abe75a52b3365f128f6d5f09b5f67399ed7a511de5a8bff2f))
(br 217
(br 66
(pk 9 28 0x9ae57ea3cadab2798f8c05ee27f1dab0b02fa4c69d14fd402960589b145f015faf5ab3b1ee4d684d6b232d427f6716f31ba4de5b4c6f0b2d4a1d6293f2abd17c8b236adf6ca6f74e780533da851d1af6293ee25a80e5631c7a4c7124b17c966cf647ad4a722f7fca609a8e36745705347f67b22b895fc7a64f74f9bd361f8be7167ad4b5f53dfec961b3b8cb58a7bab98d145e4b9ec1617bed5736e45cf17d7d6305e8c5c05ba46fa0cf35c99cbd1d67b0aae3c93a4d190caae918f271fb26b3e4b9b768c9f8a63e31f65e8f4501a4ccf09e8c17b42568c64f6e9a51042513a528ed16e4312f459f22d5c4a79a3ffe4517a6cb405d2fbc6fc18ffc5316ad8d572502bed9cfb27bdd6d37a74fb68c2b28ba4b5c78efd7fc959f2502d0c3b13496fa324a92b2dc9d4d34e9576f0b09ab2f45364b82d3e4b02a47ebae6698e613b0b6ad6a28ad1789d0bc9f35ca33e8c55f3cb7ec6fc62d4a37b56a618f35b5017eba42557259baf)
(br 53
(pk 8 23 0x13465571e9b75a9c42bf525b1d7631a1b3c5a0a7b2b8b6bc16ffb28cf74a74e9c24af9c3bdfa33623ade9eddff346275e7721331d3819817ea74061939a31d37c4acfbfcd0240a5757b297caf3917dc048b6a3e6f44e2af30db402de058904e2e5ce922e8cf25a9970d5c3bdeeb6afcc5232d3897c7eb7fa82b731de37c3cb39bd762f8155e7fed523b2ba51ef5cf01463aebf091db2e67285285f7b87799ce2e95eaff35eb073e028e24c96cbb3c77af416170f3d7b1ca196451c53bf268bf8c753d99fd2ca67b29e77a82ca65a37ad528cf330665f18f526b6eb8abadf7fb)
(br 27
(pk 8 24 0x4d2d2fc99f7fd9d2212747799c953d9e4cbd6fd3cca60205a29cd1fb479a79b015c99142287842acf1deb96279afc057932a6cb4be33badd22b3b6cabf2d5104c3d00dae213f3613dbb3cfd9f5f945739a26d4d299ef75b5eb23379faeb0f3a539d14cdc6255a0233c18b7a594e91e7cf3f42f532d05aec0a9f2b0b64715db40f4940a669fd719dd28f2a3e79b76b8ad8c25166ed10e74797a4737ba4fdb682c515a8a15ca9060402242b74fd83fca334bcc2a266f480e384d5ae907f94defd39fdcfd75809d6b56d094a0115b2e788a5791984b718f46d56d5659e8f093d1f50100c574cda420560ca2288559c67eb14f5673a47578ea8f399e6d1dd6bb05de8a2b47328503a46bb2b09e33b)
(pk 8 25 0xa238a6c4c64045948c95b6e3afc484f236e4b3fc1432c35909a2fa466ffb1c8f79196a47091e702b1a6c9bbf4a26a7df627ac700cbc2bc215a89bd360394737db09d4a2398a2273ec776ca8155e6f41b1e78a20f2a33e4b5c93fae5c99251640a011dec4041e7c0a3d0f6c04eac1c6fba4563bd065328dfe687eaf5a7b7758bd1e0ca869574adc717d83afc2aff92da3bf481d4c0402ce19cf053eceb3a88ce94afc622e7b1c8beabb17d5e4ae90be5ae7d5cc7cac7377a151f1ce314418b2bdcd33b6afed72ef27b15cbdcf01ae65ed799b8c5eabd6b085827dcc96d71927abd269425b9a6c736e035211317c57d3937573b))))
(br 177
(pk 8 24 0xcca2b55e675c978510b1257e355da717df2247afa57fc28855faecec8f846fcf33c3b7fa155d935ab5e921508b60768eafeafb9c73bf6fc4aa6058118eaf2330810e6aec9a510b25738abe0504b3d4846167ab6af2fd739e0be3c2f15c0a7b57da3f5b69a86fd5f87b6a6122db7aef177812465337b9c02509bfdc1f9bd236ade89c4612b7fdab2f6357abe03546f255a7b928ac047b6672896cc79f7ae63d98dcf364f8564e8cd68ef6799c323bd9fd6b923e4628a69856c15c8dff05abe04799db150bf56fd33dfa28d0c940576159b0569096aec2a91a6cc3faafb9c2f67bfe4d57ef4cd4793fa7130167dfc5)
(br 182
(pk 8 28 0x2d5157cdf4838421becbeeafed1cb61be484cc691f632b60c486b9e8e7fbc33eb1de3ef5bff01aade79434e99c7367bff237e8566d3e939dff47bed4305a477e812f42bf9a343343f65b0696b8c9c58d99a2ae7a0291b792acf65f93e5954cca57f679341a9cecb1a4f9533a6e4835b1de2ce11ef2374a54162f5fae4de028f05228a2ca3f5cb6985f1efbc4d1deffe114e41c8fafe2d8a9b4dec5bab05479d3c63caa2f59353db795fca604347ef164623d8c02a7f2af5a9bcb7ec38bed3537bef7a27b7a815a3c8d576d30a935d592391c2bca73af543758f679d85d39f41c193780d0c15918dffa136ad1e2b8ef25bf4ccb4f547c8e02c18054c5a50dbdee73af23ccdf7f96302aa68a76c778c5bf089)
(br 202
(pk 9 24 0xe9017debeb3d9a511a9a64cf791abd7a74e33360cce3ecbeaf0acbc517538b3c06a9a4d2a3af7f33b340b0352f39f4944b6cf26fd99f1403668092367b385ef70ab56cf74b34b74617a53245678be3c31286464a0d506e9b93212541bb6190269abd332afbd5f669be194ec6917ba38f3b5dd36317928cf728f01052545e8aefb953251669cefbc0496fc03568cb69a6846fbb43d17c2b1a4dde0265537eb340f40a53019527273e10646faf728ef35c4d322f80b7a76d732a19d18656c4d513a77d39c0574d9c19c065ea668fac5375a50a1732502bfeb6bd5ab0aa3dd72331cce47c8c0a530202b1906e79e69f3427b2abd1d395d3289be8309a757d66badeab97decf012539efc10c41b86fae441b8ef7fcd09db010a9887a2fca9bbd9a73e1a0e6691551dfaf5da6ffa3dd2135314ebd7e247ee0300987ee1eca8332a1637780bf7089)
(pk 9 29 0x31a3c2f5a41bde46670593e1aabeafe7b48e4f51e50f29796cffe168e4567758a2045b9b0b4df919bcfb5a815e8a0f3c6f50efddfc5119029c5365f1683f2dca2bbad7e5b2be6cde28405bdf71359e9f352fd3648c0dc99a5157f33b2169dae32c21575afd3b1a4c60195f93bf8df0df7b725746207d1a893e7b7830af4700dc93a65012f8645e83fb1cd144dcac9dca73a3cc7093fd622bffef231a32b450a9238d20d2e9b2bbfbfe48e0d7aeb6150c91e8f9e287a315ad4155c81655dcd8c6f5274e73ced1cf47467fe0d149b9b8ef18de9abebf9169434d347ff8ef5c93a673ff85b4c2a7aad9236f32a0c573618e1eb9a8c5e88ad430f38128ae4e6fb68e4ebadff1df7f41c478bc2bcb41cb5ab39d36f5530142fa46ce9f1e44d9ad580628c7a601953a6cdff92a5126a0d7e8fa19ffc248f1923f9185cd4c48fe53a55c9bc59b3dd689)))))))
(br 133
(br 151
(pk 7 28 0x349ccdb5e9213a22f2fcae9f0b9bd370faae12b98af230b2e64d1af44db7caedae69c9d1e81d5080d4d4719a53eed48e7616a5773af1a3507734f945da91c3e91f58a11cf6bf6178df0f5a3a0c7790fbef1c735a3788e95cc96e6dcea054fbd14697c5a2a6357b09d4e69e61630b0ad8e1555c1a55f7edc2e91df64a2f38bd1613a2af7e93fa4136f75ba43e6da7d76c2afcf)
(br 102
(pk 8 25 0x1d577d5cb5d59aabb89438d1aeb17bdc575d9cc7b6d8f78e13af029ce85aafb16395f23aaefb5d8f27bc8cfd7e6f6870e6652aafb46af2d288df1355f18147a55d76af0fb4e6db1c399bd57635dba586b37b5647a05ca0acfbfd1de336c2c0b5a8323d0fb78548d4cd056383d05cdc1cf4e3dc629f59e89bd6a05f72ed8cf77db85eaffb0cb18a3bdc6f8157634ea8a114dd62be14f0bf998f438e82d54e76a5ab3d635ed0239957bad570aaa9d455fb399bd575797921bec993c6f55f19a71a60069dc22e0bd898fb42e39e11bc983df440a0b27964aa50b219f)
(pk 8 28 0xc6c22f7fdd61375b53b6d1d55766da7c908bc2773a998ee541c2f3b318b87c62f613fbb1c0fa59183e5100a76a6e63981eb9c8f3c3262715dbdc0a16679cc953ccf951c4f68d5d8c8f6bb751cc998f3c73bda71b909c2c274f4dd8e7db1b0e54c65de63bda6e3234c0f5d4e633553e1792396c9c3ec295378aeb917af09a4afb95a87ff5fabe1f5da7c5f0b9ed7ac7cf1389d0b7de13fa2512ac8e3cdfaa667c38121537348e567b67a861f1397805f93fcfe48e3daa9593a1727b1ad3084efd4a9789f3528bdebc2b1396723944ef1f2e69f1357bf52393d9e14cafcf42e7b3e52a8d2f727e91ed237bb798473f71ce4639a7ade5)))
(br 121
(br 84
(pk 7 25 0x4d95362ef55ed780951b5ce29b87c0414c3a325c17c7551172eaa24172b88eaa8b848a968b42c0513731445119f093557ab5c0a831debf0cebebdcd334c3eb6a0b9cdaedb2470f9c5f6eb63247af05afcff0abd87b9bbb03b1a468e64dab01288e7ea150f9b6579bc8ba3d6a4ddd8af9e31c4ddad79cd66f60b16baff66693a7336ca24bbd07b7e7f8144c9181f7)
(pk 9 26 0x6198e6da55556d68c4e7b74f685c7bcf12b1ebc8f05058508b9b602c3147315ae12468f4744e247de4f188ee391daf556313cd873452daf7f6977aa8a3b09fe1217631f305cdc25fd288e75ebd01dc7956a7e92a984ebd419e63331e7a6eb5e933ca71e48c5439a99ce1f74e39da02c8c2523947dcf75a89b0c51ec2c2b6b923a882c2e57e3478a3d2055a3cc3e835a8f9aa85523814a6af6105b3c0a742bc9a740a7f92d767167b184eebd7bad908f25b1be034033cd9e0515a5499c4f6276ecc38d2340c7416d3a831bebd0f80be576eb8eb4213aa0c52b3e1bcd29bf50b6d7cd9d24e83515f67dfee5b506e60b5526eec0a4d9309ce613c6b6a5049cd4c39d9f8ce99b6ac570f82d5577ea0f96c16fb037e3b70920e7da570afc0a4cb522a57e88e28587a4ed1c96a8f1e9eaa213bb09c680a8fcf308956d5f8149945378e984166148c996aedfe57b0b6c57e31503e95ed1591ea68a0b025783f3763cd8e6d7aa00af4a15db384e6d1d4dc9b052f71891cfdcf447fb98553635e41d6b1d26ed7fb2342d8cf7e7490739e795fea6be17b4d))
(br 112
(pk 8 22 0x33dc4717b1c43ac62731d998ecf639a914ae67acc091e247b38ba4244d0e65c6021463d7a50808ae71259ef3c8f3dd7fd83f365c8f76d19a15d72f03b3666e9c4d356559a3cd70b12d1e240742ce28f81c5b918fd3ce6591e36f2839bcc2765a7cdb44e0a8e315a77583a3e11ac59aa4645ca57bdb352337af5ce9b6abb89ced38cb2b1f3cb6b5d8fd233c7e1c8a6f05e303ae94d5f6876369cb713678ca2ba6f94d891bd4c6b97a29544be58e1c71e79eecc1f1d9bc5de16ca5312ad5f6efb31c8c59284e2eb1cecdc5768df6d22eb8be3e47)
(br 106
(pk 8 33 0x573e4af7daaeb3539379fe5f26a6ecd329ce5275069a92d8d51d2f2db5cfb26d5e151f7c8dfae6b88eca2daf7eda95fca1cb9d5f6e476ae86e7f95536bedea34dc7f3469c4716dba4595db5fdc9b89072f2d5dfbbedf38e3def4e3d63285e1d6f13db4f76383f5e5b50795f23b0b2bcf66f62cd065a53546c6a8e9c53525b5cbd370e067289c595ab4667f7578a66f339782daee67cc783ce3e46d18cc4e3b74d8ebd759ecb455f3ccfca6f5c815af66fd7d82f18f7cf47acdf60b36f3e11d0fb9afb773a9b8cc4f20e2cb4668d9ec29f27abd13a6d72717fad47f91b37c63173aacbd95767ba68d5a8541d579ed374d1d6bdc76639d9073885aa97e7bcdb1bd14747fe13b3a4e7bbd93a91aed1f23c5)
(br 113
(pk 0 0 0x0)
(br 123
(pk 8 20 0x23d9efb9cd37637a23d176d8c91d8e9c3d27c8fc72c8950b026369ecc79b88714ef5806fc022ba3fd4f9b534fae13a4679bdc6291aef4d92891f5a891d951ff4d80d232d5452acf33f19cf2134e7598e38bff4ef470c792469d1be4afbe41caf3e4f239e782ce2cf47fbd11e851cb80669cd08df957587a9b02474f31dbef48380bd125276fcc8e25f89081f445961ad58d375475556d93)
(br 135
(pk 6 17 0x3e91e7ce6d5b2aae2cc14c9bd370a3fdd53fc969abd4593980d66aeddfcdb3fc0a3b7bb1df24c2d9e8f)
(br 179
(pk 5 17 0xc6b33787d36f72857a02af7eb1cdb1ccbebb6bada0b)
(pk 9 36 0xaf09ae7a6f8c1f1e46ffd0f46cebd13ed8e65d8dcceb23934e63f9e60d27f9b1855ff578595e0cfea576f3ce283921739187f29a62bda73ccdb46afdbc7cc79e2bc3442b8e7a4c715d6853085d2918759e6f5999ec691cc91b3d1dba56e3c5a73a9b9d42fdc05d7b1ba51e9194df69afc90e73b5e2b8a2fd1d9eeded5afb70e53536cb597319642cb6b6bd7f6e579bd67d31263b511f8cac5782c4d505702eb4d46f8353d439c2b325438ca6e79bdd8fae4c096304bd58df2fdbba7351ee25bc99bcad56d439ef54579b1ea6f39afc0a4d36aa9bb1cdb57848e1f7489c9a515c16042fd1edafc9ada13af5ebd45717e4c15bcde48f635a246f74757e8715c3d0841ab4e9b9cda326cbbe58eea28817fa043cf7668db6ab8af1d472cbbe58e4d1a1e9a73cecd6336c5be88157653aa833d5ef3624c7d63d5373aa3af449bedf20541aed0ec755d8dfabd012856ab96bd9803ea1bc02fd62c768cf9fb7b9eb664c6f39829b6aa31398fa0d366f2ab892870891c783a3b0115ae5ee13b323e6cdb758aef55aaef3d2cf53d5a367b9bec795f51a6f2a8c65d878d0e50af66ac731d79ea161f12eb9eb36bb31d536c0ab6b893520cc6bd365f))))))))))
(br 161
(br 145
(br 113
(pk 6 23 0xf9dd3be29b641f6aaaecbbc9ade2b549091fd0325c8a4e888be92123fa54d8b2710a87e526f)
(br 97
(pk 7 23 0x2496a8ee7479de24fc90f96e6d96cd3931351226f14ddf6920a092ef38aa3bc5a363bfe1f0b592ee0e9c58e965b2f977b44a9b7dbb3ada66ef74dd6035da9bfc8eee6325dd72ee53e47ea18fecf)
(br 139
(pk 8 23 0x2fa5176bed068bb5472ae50a549a8f3e2f8958cdbecabbec956bff74d1aeb9a8621c2ce8fb51a7fea3c507676d66df7749f5b54751d6d4594f0966f35bbe513fcb456ff92aeee9b68d4d0bebae2450209e597fd7d39f69fc369dd5a78c536c0a8d63a864d16a78fe13c9e6d370fee26f5de40cffc57e8b52faa3a6e1f639d66ce613b9a565d71268272f9693a2ba6e4b63bec9a756bbc6aa35431fcdbd3850a2a6efb769c1e9de9b975c47cc7f5d8099)
(pk 9 30 0x2344d5dadbe4495b9f09ab67cc5bd3afb70b7744dd3afb7469ed83a5da8e10975a71de6b4d5ae7ea79385f6e9bacc9bcd551c7cc9f751a055b2d09c4da83bcf328bc56f698c728628f88ab6fd1592157d3502a069b419153f285931d9ed72dcdb04daa83bc47794de7d1af92787ffe27d50b60e8b61666fa38a8d02aab1fb4c3266768eebb541b934db5d974f98aef9346e64f46abec76b9ceca1f025d1f7ed37a2eb1a7da7a319ad7bb372ae9e369dd266da346dd393c4ef223498ef2abad4db4dc484f1c5b6bad66a68c62b6e62d8e7da3f140aaa93f62e84d422556f4e1087df23bdff16d970269c4ce63d36cd1aecdbed8a642a4ff68df7a27fc546b349a76f887ad3897557d4d43fc976a0a4ffd8093a7512bb5cc7a336f145475df7d9a366c92281a020a14d8a9b15da316d57675358d27c15572611a62bfe1f2d26644dcfa6ef1457d9d41306ab9cc67e4ed3c49eb8071e1c26c57ea8b7353cc73939f875d977808c895d6f00562f912c71976759574be7120cb63f))))
(br 180
(br 218
(br 114
(pk 6 18 0x9dff07b8df65b81464db07439958fc3e47892ae47e3cf14fa91fd655eccf609eeb1bfeb4759987)
(pk 9 21 0x3b1fc0ee3139cc3f811acf99b4d83759d072e87d672389e7b23dce570e8b988e0ec263cf69084798e3e25ae320f82aaa4aec9c385776c8e6b3a29b8ad258daefbc86fd9d19260fb13b6eaee284efd7580bbeda6319589db4dce35dccec1f3f857575b43987c0aabaaada4d035d8478721e489c050384b46ed48e5dcf1900ebc79a71f0091012331e624d66d1aab5d24578735eee2a7413c7c1f8e886e9d8f2613a4d4bac27ba5dfffd40fa88dbefb19db4569d035a176931d61ba1e897a7248f2325baec7790c91d724f5a35dca1a3c05b4c3e103267bc6d1d6bf56d1fcc6909258ccfea319387175ce1f2d5c83ad65070fe123b1ff116a3d0e0ecd8d60e88e12023c9ccbbae39d779475249aec73323996881ed16e33d9a33e647fc8db1b7dabbf681c50ca6d86730fd1583727937da5b89edb7a823c689785dd35e3e3756aeb6ba4b1c73918a712955468af89b0c977a2d7ba46c929388ffea0bb2f6d2e8fceb3d6e8fe1e85d1e6261b538bb8b5497c9363a361c5d7167957260ea29b6927a9de5fa9b9687c71d1d0f3612eeb1c14ba3bfc7935907486f502aea6e3c9cda3260754873bb243ec994a887d668b79d85031e899f))
(br 188
(pk 7 20 0x3d6d5da739e8e375957c7398284c5c31f2176db6016a3c938973767b16d68c3a68d3aeb06a3362631eae24edd453db1a9b6392d4638c4ec74397c8f1cf0dc0536922736cde6841f9f3ec149ff555cb44ec56317c484fe6c53b3a68c4c39dd6a8d3d93f1d02b19e402930f9bc77f6867cbc8c4bcfde6b36c133c98bb63317c6da3a02fbcc5363906a3d)
(br 206
(pk 8 30 0xb309a75eb1eed2787eda65b3da484c7ab6a6c7c0fa74b6de11c1fff8e77435c3b72e707c3534709ef9ea2747c062877c9fa92e1fb69ad22f5812ef969cdae929b35d365aa0fea4d143d870737c9c5edd596f3b0fbf8a8c9acc77aabacb6590473f84c7d035c89673050b6590f816481a5037587a9b8716bea676396e7149d730c3d1705fb4731fcf81d16d0324277e3c24a1b78b516cc5b0e3fa7440e3dcf182b87bdf2d67cf45c4efc6930c353d19b56477975bb9a713330b79e77cc8b7660e91569c416828c9cc06e9be483d870fcff9bc330d5dc5b360740efa8f83ffa9ea9d2d7a2ba7ab9bb4733226d6e3347738b746146cc3d19c398e32332596e1ec50062f7c9a69df33dea1d11ec63d39d770fcc881dd927abdaccbbd65f)
(pk 9 30 0x4cb69cf461f45769dc3f3d84c5c9746a6b1a3441bae43e1f9dcf6ed7cabfb5dfe6095b89a7f9b784d261e87c2e776bcd9a31dbafe77710ad1a1ebcf4eecb87ea8e4d3426fe13b32ddae7b26dc497b535d1b9a6f2635479ed15b609c52bffa87ecf439dc2e7b36cae4783a5f07ce73b9b62f80f591e6d866cd3072d1930100dca695fd1e9d1761bb7930dc48f4b8978e84c5c138f47f993cd2296fac65d6e5f47a4b9470cf63d0ec65b9497c77b69916a9b89ae6b6a3aaa5a33342d77687e4d8cf61df589d09d12b35519b19346c50725f279df2121b85c08384710326ef84d6d2384c7c9703b9a5a9d469bc5f0fc26db4d9dc72338340f514c68ad1d0e9d26139b5a84e34328adb0a3fce48eed8b4485c329717ce1ba7acd13a1332f522f5c74f21a13cb35da71669bbf8be4d678ef2f2b933cf93e25c65c4685344d0d24f1309e422fc9))))
(br 117
(br 109
(pk 7 29 0x11e647992167ab605190effe2d9f3598b58f9b917ec8a4e9a9bd8c27abbf5df0a98e11be0c3126bbefd40eafea2deac5b3d5be49ce2e5065da753e818471bf15842a0e934084d5bb691ed66d35a57cc76aea33177d24ea5a4f0749fbb1cffa0252151fa9082b57f52ae0a6f2a3c64b0b8158f5d937e48a645f9b)
(pk 9 24 0x4dde65b1717d571396bd55404d3c57c82e968d2ae0abb23f3cc68f0a6ab18f40abb1589c3ef5459b008a82e6d986aaec0a8b3e0f53d24f78e681cc40af527bf4f5fd5b5f4db61acc8f46c3aabedbcfd2716f184b01b9cc26400cedada54c5038a3163378547f2a302c7b46239e37a076d0156984df2416e2a067cc9e048ff921c3e77c1fafa8396c81b1b527e0d23c9c0ead5d86f5a9a486560fc8e14d7ea32a3eacf1189f3546afb9a27f9a6b1413346d406c54f9b26258deeac673806da62b3d6cd2c4e2dc52d14cd8de53fa4c2d8eecc5c0e9691098a9ef1487cdf02e3d28456f44e735b3d368af55ab1a35031bccd27a8196afbd3ab6669be10a34a126a8194b180d6687e6cfbcc9375fc9bd1bd42dbab1e7938f1bc8ebec9b8ac60e8ef1d87c279e6f7ac7ada22b3b911f3613c67301008f5253c21cca97aa497c262b39ce6c6a193a295b1496c7de66d9e8d7a8acdec71e7dfc937df1cd2c5bb6968c24d36f5074f6aa9246a911378ce063bf8ce392d8db6f2640d49ed24c4f31cd0e026dada5a8a64f98a4ef4d51))
(br 110
(pk 9 38 0x8a4f457199e62fbe5f6d5854e75567a0fd422ef37c3bc420d43b1f2aeffa071de91d54ffbcc1e8f9ce479cdf23339d5498518ab6157d811dc05cebe4577da9003163d51d76710a949cc1ada8f30fc934e92455b270661a8ef2dcceb917e544ac53cf28baa2fd1de2f9bcaa3bc576b6ca1eaef6ace70f80ad4cb2a5d71493ed48275101732ecd5f22b9439e00c5275df0fc3eca520d42ac6eb627fdedd3318ae3bc1d490a8beaa47adb3dcebc5377dad5353d98e07314ab2b7867015b3f87feec52747f1d972b67117c2aed22d4729379171c1914a21fb2a0ca4eed62e94584c49a9a8350fbf5da3f94bbdb4332975855fa2f804a60773a0d58e1f07eeeaa9b8e656fb4916cfe9abe4d6e98758b06b6b1c383ab1e2b2ed725d9abb02aae6da86131ec789e8bb466b7ca556d3b5dce2522faa8772bc93d80d63c24295672d93b28eede79ec193d3582fc7a6a56a8ef94deecd8a5245f7fc1d13b2893369a7b7d95fc4f197628cdf7ad)
(br 187
(pk 8 31 0x3efb59b6ef24ec92dd846602134f7fd9e49c84d7522597df3ea6f26d99f1eeb0b84ef59422b1d969b6b692117d3e9726dd6aafb13418ed256d2ded16a6dec9bc714aaba6833d8acb4047e2783d8f486f95d8cd1aaacf269361eaaf6ad4f64fd999abb555a8aeea2ee4fac507a0f73c3f3d92e8ba730b3c7b9b0b8a82fcdb093ed747bef17d54a2b97e9ad030296fa949cc761fa29bddc35dbda3bf40a8f15be58e3f8ed543f26770a9c5d61787)
(pk 9 35 0xc5966cdb27b342735e792a217fc778fe34205f793a4dad004999dd32e66cf44de459b479f797fcb6e88b361d24c38df01915f79c4db6793aa113775f673121772b936f601599bd0e525d8f0fcec9b7a8ec5433dc73569b010e47909bce3d377aa6afb19987fe4db1490ed379e2716ff62adae993794f51541969378ee88f0a9b7767b63ed388bb8c06a6afb0123e7d1a0c73506a868d26cd92eed3711f84055fd17b4922e5b91e73bedd328bfec2c6e26d8beee13f364ebee3cb4a22f9ecdb6539b3ce2f50e8051331bb3b6509ac5f0bb1a0dd32d28b0d98ff33ef4fb470e51a47fa932ee699aee45ed16c3bc29d3ef5b8be26c76eee20be63858c39469db2df4e6680498b99a1c93abb7685c9ba309b1c38ffdd2e93db4ed26b6cc2f623c9dff18b1ad8bb5bb30b9b62effb69c5b023d140dff7cbeeea3fd4ba5f789ec5b730095c8f715b5079e3d07a445d48eed39d374d59eabbe63d6acae99ad54f6832d6343aec7e5667bd4a1eb))))))
(br 157
(br 171
(pk 9 31 0xa1922512b7dd0e7d5d30b9ec3f18f4a6a0e415dd6315dd111286769a93eff48f03aae50d575211ef8a6bf957b4bc2ffb154bd351f0d753f51be8d0fbb42f24cd1f98dec25c69e18faabf89c2e7555ced89512e84c5f8c27ea7a895d8598cf60e4c6eaed24259a640f5441e4bcc5765dc900d9581cbb1c924d68d3a2224f3dba5f7af58d2a50b4e5125ef826430ed76ea1334237c9a662800cc4ac65b4d572d9daa64fef5ceabf8a1194975a371876a43e1f85cf6a2138e2ed8c6f226e8289e924532db17c07ceea5269373a5300cef8acbd357db18fb2b77d570b88ba4178e3b27e5b12e335ba4a13aa7c9aa4f56f1a3ef8fc629e274c55fc669f888aca11be76ddf1de13c73d424160878d7a6f4a098a6332191f89d4f09d2f13c7e8bda40f1aa23b6328adb8f1d38d15f6ed5d22c96393c9d4fe5328c8592652ed32cf903ba209c51c8f6e76693a13b039d11be285db5ea472dad59544bade40ea648fff30713270c9db2d89b435ebb525cee3abf8be05f7)
(br 206
(pk 5 14 0x12a7a3dea632f0926a9824ef07cfe419587f950bee514a25b)
(br 189
(pk 3 5 0x578d95ea4a4a81)
(br 156
(pk 7 23 0x3f4bf8ad1cdb6b94c3e6f0cfe9c66f43e50bfdd3f3d58c1d39d724e94c56e965c25c863990ba0d5f5da5e6dbec3f27bd6fc1580c4a2badae9fc79143f637bb5d0e76e97e978472424eb47064ae3c2204e7496555df6c6f50975a7e677ba1c76a1)
(br 173
(pk 3 3 0x51874a47dd65)
(br 177
(pk 7 24 0x3795ff351ae95fc797a2b00c1481f1df2cf0b1237ead25576b98c7e7b7b974c3ff3082c519a9779fd25fc92f5856c5b3db08d7f08bfeed97411cd516f550baa3d25b37eac03283d5cbcf70ad45ae177385ec70e0584abb7675b4ca1225690748e5ec3b56c6eb478061915c0f1457f8f19ec51f2281)
(br 167
(pk 9 28 0x1d2a1a48bc5fdd04c4c79bbcac13e3d749edfba6744ddff2749ea5174ce89bf19219aaec9d09cfae4ad83775a49ec3f313b68df9ac4e7bee99d12fe0737797f0f143f33881c9b1934720874723c8ae95174da10a2938c3f7bb4733de83f76aea3a2f97a9a648f1731f8c1481d51dea4d4feb8f93daebd73dee2897bc4c60bff0ad0382bb902816c71fd250d1fae50cf6c4ebb647d7f35fd4e90ae3e1c2b47bff573fee89d3d303f28b4e2f9dbc627e8e923db6d3468f7c17f7d210afacba9f77ce8b4709bb612321c91f0e23d77976aab5d3a15dc99e9a5581ceb3e715425c93a9f77c28b5ce8aa9ec9ff22f50a2a070285f6847c8a454f02abf89376b5ba5d93e034fc73df944ac4f28eb867287a2c2cf09a0e161317a65362b1b561ffd1ab5117546f4e73b6caece911df514fd038f6c0acafd495e80bffe90d1b3b3496c1bba4bd7a5d511355df6caaa124ff75b)
(pk 8 34 0x17e8a8d28d13778f6e3c5f242da650d14a2fd33a4f7d572eba2e980badff0f88a5dbd2fd14bd23b1b56d722018bb038d0c5952e47be29ce46a036ec6f7e928099d573ff2a1f051ee2375ab0f8caef1c2b19ef9af0e0bd258cde4a8a44512b5ebbe01a592a8abf5daf4053f35e522a4708eada30299fff6399c63917380a6f02289593c036555ddf0fc7ad8228a675ef7dfa8d102b69ba67440557115ab495539dead73d6ed95039107e56454f32829abbd77d6d3f7b87dd601a7433e3c51145f28af9c9ea84a59c97dd2789cbb3a3db2421fa51725181cb691cd6ecee313a516f7e99e8ae737788b83719d40fab3a22d810a24d17d2de82b2fff8c78f0efc7df221f6555df687e9))))))))
(br 156
(br 160
(pk 9 28 0x3d8489a44c78aceef7192851d3deb93b63ccec66310753d0cddff9c4db15c93dc1c1279e311dfbd3efcc096f0f8bc05d65b7a9ce9d1e606a17a75ea9b0e9db805a163198ecfcd4c3b04bccdf13e242f5302a6923a64ca772d82cdf74f64f2e82b3653f507f2866cf3b914cb6e64787c64f68e849cca6762e63a50d4f18331dcf014cc77179c4de1f0fca6921cb2e5b8d0ae503fa9cc3d14d3a6d936f63ef38c66cfd38246372f7298accfff0197276cea9b768e9fbf29ffc1c02ff9429e903a75f71400bff7597672fb050fd541d5c80b2405c769c9b090fce6fb5575a4a84e70154c1f8e42b7de7803ca7b0a4ce314fd4bf77df5c01bbabd243977d8eeb39b3c3f0f93cf6523b8df170cc14de456bb3c9e0b759c5d2687d4f52fb1936a618c517ca13cd8c03293232bfe5b9f65ee425ddfb42f8cb6c073ae6268536ea05475da5db92f95)
(br 165
(br 194
(pk 9 31 0xd08ab81b95f3cae58e19ed5bf4761374ee1f1fc5e7dd3d08676c3b80ce273cd20a4d25f33c5f1e7e70079a5fcd5f1e91edb9f9ec120531c4b7bccd9f6792e1374bab4628f909ba3b63e30ee0ad1c3e87f732b1a1c250687d147a27b86b90cf4bba12f7438e2a5a77a80dc7e7d087a7bbaa7c4e4be09075b67bfbc1f1df1bd4253cca87478bc62b97723507a131d1f7c79dcec9aa987e7238f8b82863dc62fb4e6dbdc6ef3b4f81abde39ddbfbc7f5eafe6b907b61d9fa345a38555fefad52c9e1f6384a1ce2925d9f7baa9428344b2fba11779e4f6f57bbcf77bb636f79c522e27abc91aae42ad620d29927b0f5ee2f9ae347e612c3f3512fdd5e74536c3d2d71b471d87b6a101bea7fb40767f2a2a336c8712cf3da2b1bfdd0ab2f1555e9ef30cff057ce00f342b8b9740ea2a7a9ba1d8c3eea2856a3b829b6522fbe50ec6d605dd654951e99)
(pk 9 29 0xeb74393425d6736ca4751700e542b94bddd2154d2639dca5d26ae2a3ee99165eafbc9a5f7e9cd3b9d7a339d139c9ff7d7a0d49e95e3b67dfae7174ba9b6672dc1ec69ce123aa925b590e76190189fbacd26be9d4269c7c02cd21582132bd297ce92f7efb0723a5beb9730dc6bc74062cb122bd50e8f3b93c762b0f8060433b582e4f627e63b00d4c05da1296368d74ed98ba92c0d42105492f24376d8217e61b61f75d70f7ba7b2344a4b5c2e1f37cc67f5f0c96e6dba4cfda0f401abe336be5b57ba49ea57dd7a0257d4ee817bb790e387c53f50f786a075751eaa17015ecfc3cb424f476fef124744b9fb1c34c970f42ed762ed05db630d8adcafb3ae67caf87c7625fa098f5257e6a47e3824352990e570aa076422b2bfee32e9651138805928d27f3ec84ce6da542a32aa170f5dc321255f760e0e9ac1dc0de7ff3b1c9fd7d2a53ba3bf68f529ab957198737b2abc473cf619c6769ec725f))
(br 169
(pk 9 32 0x13515b56e9bf57a8d20b2915cc97b1bd503b0768ce88ee8f17bd58fbe194f4246669c5fff8637aaa9ed244fdaa5a285f3424058ff785edb0fc2a1efba7717c3ff71af477e91a9dfb90bcca16cf3a85da3be42a61ae4973fd038a5df8f0968f7453ee5a24f5421de044f6f42ffd3223fef20d6daf4cefc7b814dfd688357cec1d0393d4d351a0d0974c5d77cd0a3dac9e8357a84a0774c79c3550117cceba4ae3d54a423a86bf98be37cfcc1be1a99284b77e0838bf33076e4057ccbc9d2b969d23a865a37da141a0ef2f093425ae96d89e99d0ccbffbca65aed9bfb07be877f2bfe5a642a120878c758abe8cf321d03b0380bd4672a0bbef38abfa0769c962f9487e4f3b73cdb3a624a667a2fb8dbf9c668d7aa7d9ab7065eed62e5ae54d08d65f142edaa86fad3eff9c9e87483a8a835a3a34bbf945774c6656aafd637aa74074bd8deb0389d020112534fb357a211dff705f3cecf729b7815874a1108cc1abbe52023b31e49244ae413ee2f8157f5f)
(br 214
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 177
(pk 6 23 0x5681c3f0aaf67e8ad3a7d5f2bcdb7de43f7c491ea1322729a53e8d2f210d83be757fa45d776bfb9147cd733055ce3f3ff94d699d7efd01)
(br 145
(pk 8 27 0xea46e51d2a67774ce89db4e994ac8ae7329fc5b5f0bc7c5bff013b464a64f29eb2b2b6656f2f298feeb012da29c405621f36ccaa55f46857ed14dbcce1fa425075d2f866b546a4bb4ca9d0117dcc6b1f7747b6af26a5e076d5a3398eea457dd292e88583e8e65aa65d70fd68099cb716f69b73e68e8a9f33ca81a6fddf0645f69d552aff94d353aad229787f0e7fd54f7fa27ee89)
(pk 9 33 0x456350ce9fbde6b45d37ce74b140eefa74f6ec1c9e9ac3a53afbc6fad35adc28e032ebd8d7ff33be5fa9532f54f81ae83c78c9e68774ce7469731cd7bd24540e24263aa350c2e1ec79ceaf95f7b1e755ea565d35a9866497936c535b98fff5a0fdf45f2e9533d875d3e3957ef2ecdddf3be6bb4b736c5a7fc4ed0df374fff7c50f69918a3e7f94a432cb2a5e115215a32ca277f47cfd2428f6323d4995ec2f923bc0ef56f0f37aa9be74f8060fc7a3d54cdf24874660d5df31cf63e3a5dd153f3881a94d4be4ce8e5d0ac0ea99f9bd5f2587e530f99cdb7e9c4f6f52f83fc78be4850eaa92f50ccac09948f02e968f7e13e8abea6a9b82c2e332dcdb468ca1c5f0f94e4ad7e814d497c06bd5bc2a4b57b1a34a10599c2ed3a7cbb5f8f0122be4b60b339b6032abf2789))))))))
(br 160
(br 165
(br 176
(pk 7 21 0x41a9beeed4d77013dcef51c0527ba0d4eda98fe00c0bfa5470ac8e68d88242ee621501bbdf16d97180196dddc42ba7867561927c9fa4c62b8bdbc7729a90662874f9678916ddf04b78edbbfa85703)
(br 218
(pk 8 25 0x3e4ac2a69ccdd36cbad58c898f2ecdc02273a23b6adfa339e5d713c4be7b4931c946524f7da1b4fa55773b1ecfaf33c95498bdc1245ed579ecf552f73b53c7c81d51f797dee17c8fba152b0298bd4f64a5e2ebd64774b56154dc8f12b97b91e9e0fc93d8c974ae768aebae919135cbdebfbe17ddf50c65ab68ee900c2f2b2789f28e93dc2b91fbe15ba4f49a0187c15f509ea82fb9c093e81e29ee2b74e50bedb06f93dba4ad39918e0a9eee47976a3768bc942fd64e277ddc2664a4135477caca72e3)
(br 206
(pk 8 24 0xa21ea838424f59d94967a21a92e7b6b85c4f4c8cf838f729dd0b78f12288bb28bb3494bbf87cbc518b3e229267e690f74e7df1d27ce9ba154fdf3b0743769c5976e7abbe7be52078f67a86ba0514dbc2b670968c68eca1aeaccf8a0fa8a68129abc8d59a38f84c4a6b28eef5a273b4e057ce4f5f7c0c27fd148e321f3d93fbea0dc1f124fe8ec68a942ee0e9ebe708efbcbcba5df08408f7ca17bd4de7740ea0e4b03b9)
(pk 9 27 0xea48e63bb849bc4e6fbdccf81ba467a4f5032981d942dccb3c7c2395e76d8d6a6d94a077bba596e427b9e65b96686ddc87df7bf32e6fe6f540e4d0e810cb760e8e930b84dae7174bd6e4eeed09b42390999aed1c949b63422ed74fb395fc37d6d76d790bd1ef51940d94be3424fb3bdfbe5d77c0be0a5eef808352b3b6547d5976bc8ea7864242a4edbbe3092e9c6283fea68c5fa0debfb5610d574567a7e0d49709b51a2990df3fee42bca4154d17210de6aed193d3ba2e3837ebf8f805b57a33e6781af7f470bebbf79e21eb5c969fd393eed8565314f1abcba53770f89a9e8bdfc5a930f8aeba2fbd4480a321c9dbcd8f0185f0c85e777a97c2bca030553d3b6d399e4e5b32f48ee3e36c5f130fafe70dc21817d44cb34c06bbfb34b6e91fce7086bf9847179c1070840b3f77c8e8978f0d4bc99d031e7e725))))
(br 177
(br 111
(pk 7 19 0x6651e2512ff8bd0350a29cc0691f8ecd134b2773cc3579ec7028487e8f508a2ee287be798034d2b34ea61dd42aa76cde29bcccd553bbad8e648f121dd4253ac99b0398f159e847a7735d68193d3a944331d5645e4d17ca125520f4a62bfb3d5d0f524e740ddc77ff8a12718f03bad9a76cf31ed8a167a5e17bda2903cf0778149a4ec794d8e1701aabb3d037fc49d696a3)
(br 139
(pk 7 21 0xae4a6917d030afdcd1dc59a17c901a73137dc2a47811394c2f3db2b1e6f73bcfbffe7fd3d09257570ef5b7babcafe9e923d472999ae6ff9927e5181dd249ff3e4effffdca679dd76c17a4f7d287c3279c5)
(pk 9 28 0xd599ffa0554427a679dfc0d9f50806cd2a38e7fe015b0ade604bb4f39f1be4e92bb63ae7eaa2b80d7e96dff33d3cc67b9a124d270a116545d7d314fd09afe40ede357fa0a1f94bbe090a540ccf42b039db12e18df2693a15ba20fd9cf1afe0fcd58143f264e7fc024e9d133d0720791c73159380756034e2017fe28562fe39ff1f2bfb1d480c5083276cea3e64de8c530cdb669d42c50c0cde090341227a32071f826892771c3f2c8e6193fe5691cb6678a0f47e036e8a4be15815100bd21f0b986645bc71e73a876cd08be731912a2d70c81af00467a39731eda9867b40263a8bfe3db0a615bad7f618cebfe3db121fb6881d6dba3aa9250acafdf0c8b6b8abced91734b65070531dd4a0fae02b98f6ee87eae7c8dfc5163b98420185c16255719fbe5d1fbb515e71e07d448193d09e8cbf8eabb561f30fb524f656158ba89039e439d8f752e74542cd2e8281d74938671cc1648514ae070afb59a93ee39c81dd5a12070ad45259eb6ad8567b613542c3ef8747feb97ea4abf93fdf4a288175c3ff77dca13dbb60bcb9c78ac7b6e95b54c25d1efbca2ebbab69ec2e52f32f)))
(pk 9 33 0x5114bde3fa41c1a555572693d40ce6054a89149786f1233243f2540aee4f5b0bf1ca676b10c47c534f0b9ec1ebfb033f4a56d57399edbca68d22418a9bfe9577cfe5b05aebb83e12efb5cf68d292f94a991894503c70be5b7ca3d72ba9229fa97812b63f8353beda17bbe16d4fa9ebd22b9ec9e1539dff074c51e5381c3f5035c899b6d75b4931678fe4f3dbb43ef90995f700557f77dda1f014be4f095b3ecc8ff2acf3125be51e56066557d25abd6c568f2687cc41d1fcf31dfa4a604f716c332b67bef2f4785c032e4c9ec9e52179fc04c43e1083a7993a6fca003cf0f9e6f513729db5b09749883b1404a6995329d58e8f4fc77a2996427391d511d5db134cabcc0533835684325f3be9d27ad83a5331c60563c1a8bcdfceda474f826691de9faae0b342e940c57f8f74f7c91c7d72028a942da8a29e632ca8f27497ac5d0e92bf448a90a7e76cf37fdabfd75aa38163e1d3741594ed87e2fb5c64f313d578c84ffdd6edf70ae4866da49f51144a792ad83a8f298424e04b8f23ee4ace89ec4b84a785eed98ebc2bf1242178fceff599f148f5ca691ece4e15fbbf42a7700c66251295bf47d8e627994594ea02a1)))
(br 202
(pk 0 0 0x0)
(br 165
(br 194
(br 180
(pk 9 33 0x7a24e1431e0d5df5b42e52927b089eaae7a2f8f19a2035b5bd09948159ab9c63b1ea2bba2f2703344a4bfdc4fe3dee1526a1d77d3c469218f2b5b57692bd63849a1f44a551cf6883a4723cbdd33778edee15ab9eaabe8e68e17a7ade0af47a688fee70eebc55d3528b06f1e4f44eb60ac9cba2741a5df11c40d68d9c8463aabafa8d0bb9d3c7b41ee38f09bb1c7b1e9e4785cf6ed6d85e04efaf56c15c7aec24e2bd6357aac395f43fb9df33144f0bcdebb4957f15cf41ac78bdee9b9dfab80d2f70eb7da2a0e17dc85f5f73abc77cb21ec523f4716d3473c6924787620a8ac0bf7c81d7974cd6bdb4693a2a19436848fb92bf6d11c509d857cafd10571f34890d0c485bbc2a77c470470ab5946e9689ac3515f2b1d823c3a7a17fb89ea3ce71d16f9f923bef636213abe3c63e0728a34aa389ea9a0d2683511291fcc58f83777)
(br 222
(br 110
(pk 8 28 0x1ac4d5f7537639c70ca12ef6f3ba15642e3c80a79550af749b357d6f398f0c221bf763a15d4247c8602d64efcdc057175321d388f639335b347c287e5a7f70f3762ee6bb9df6d8757bc2ef769d6988a66a2da99ee1a4aae6dabce287635f576acb9d23c5d373bdc8f7a5c2be6b1d30f46bb0038ea5d83ab21730e1b9e896dba86ec6a5f4142e9ef6863ba97a1ce291d2a8ad1d8d839dd766db35db7a321669355a6db5218ba97c4abbea574bbd6d3a9dc2ebdb7cecd029ad7a3d)
(br 190
(pk 7 22 0xa8fe743a41dfa2f39df7923bef3d5ce771efe92b0ae3c7f0a96c3e097f3c792138933440611cf7d1ce967a4d287479cefbdab0a96c3e2f8076d179bd1abf9dfa2b2425368f1ebdb4513abfb2a861d356031ab1beab82e0dc093a21d60ddea36e2bf33b80a3e36d1ebb7f309c2a879a53d)
(br 199
(pk 0 0 0x0)
(br 246
(pk 0 0 0x0)
(br 220
(pk 8 26 0x1bd4479315e7cc6bbc739f34691ad2e3bbd7071ce657489d239212b7eba6cf45ab9c739f3524742fc78ad839ec9091f8e0e9db25dbcecb6d23c030b8be6ef43948037aab2a8e90727bf55715fcf4f65b12091f61adacd36c973ba29d51a173d96aca274f17dac8d1f564e93f921d58251ebaf53dbb51d5cdd823826eda22931b5615bba1fa55909fa9c4276d169ef380674df43f3edbb3b63d04e3f4e21ed492bbc5fee7b8971d5d1e6f4131edda27387c3db5b74af5884d14ea02c3bd5591e58d4a8fdd54cb3e36f76170f2247bfcf4c6baf536e172f3d8124dda4f5a8153edb27d2e45066898dd0927bcf48a793d9dcae3de9c8f15af594c427ea13ae990da85c243a13dce19947d3d)
(pk 8 31 0x137f97b93dcea49c58eababe625094bb4ed497cb1b359e5de35894b0077650fd455e3e34c39f356ea61a485eda6acf24799a5f7551b3c25ee39d3d370523fa4b61f0493a7cc70e5ac55d89eb114c90b801daf691e9ff5c8459dd395f3ddac7a1db8e5e8d090270cb54baf3b6aecf55492850ec652f569cc71ea6994edf9c9e9df529a4f5a1889150ef70e91706e4f3173b2a3e6bd90bd48d5547922cfef38f7b6c7394ada61daaedda7b73169ddb1f2c6634539fb70c9bb6c67b248f12715d92dd261e6a7c2e52f5b9))))))
(br 234
(br 246
(pk 8 24 0x3ae98ac2a7453f9a56881d509dd957d48ef9c479336c9f8903a9e173d844438763cee56074df75da077dc2a9e89a1508f4357c5ec7934dde153db19bc5e5f5dd689d89c91e0ebb66521c54a4ee76d7b2a4f9db13d771394d2bae856887a6b26bb4a12733c479374d1a4e78708e1db79493cc6ee43fb99e27ba1da41dab08e266f3b9db7a8ef25303815e93baa3e520d0564c771eafe872dade0a8adeebaee39f293e8d0b8be6d89eb7f490fd329b5a887774ae933445655f52075291c04746da2dad7ab5117607c71ed8be934f4a615a684eed8777a35a074a8755fc1c377847158ffd1ce9d59ab6f3a64727d9e4e33fa4d62eca48edb74c8fa183b17cf89d4d440a438755fcd)
(br 242
(pk 5 17 0x7de331e26afbd523be72420aa47d1c7f5ebdc47a8bde864d33f321951593d)
(br 54
(pk 9 30 0x7a95f33fef297aabc8d54326175b57a950d31e464151d396e9a3c0e2b1773c470f743f72571c3eddde47b293581c899e1281dbced2d1c313b29bc97322a3e97bc3a88291ed83ed5934b0ab5ada272bd1912ed17bbc9a9550c141edad7ef02bb4f9634543bd5573779a8c1f0a8ad839edbdc2b4852a4c973d974236d47af4ee4ba54fcd83997bc87742c35a26dc3d0d30744e4034fabefbcbe3569a3201aa23f987c2a74407561f1ed9ced1c9e745d33df49e7a272744e7be91aba35e3657aa8387d1734bed648d4957f71023fc9454c2fa1c03650fa344ef5450e8e7f9c9080328d0cd5c8eaf8edee3ba877a74af4fe15c04fdee777c61b5b07e90f8064c7904cf85c6b0fa88545191c15469dbb4e74be137df7d04dfcd7a79e8ee284e4e88557a51a188d26c1c5f3f80308a03a1b077e62723b0ab475e91aa4266b0ccc79ab28595431392423faf5df07655a127a5d01446a969e824ec1dc7fce8d5e89eca90ea2f727b280514736ebb8965e1e42c938a13d4bc61e45cf61b79f2597c4f496c746b2974bc778721e544f542cd5fcd14f61712d46fa291d4aeba9b9c451f9d7a4b89d594a85d9a6447bf31fdd211c8d275ea547a2e94ada9070a87cde7b4a8befcfbf3f)
(pk 8 27 0x2c92e086f7b34ddfd44513c8eb759c87946aaf88f17be8f7bddeef3fc3d7424858d47bda12cebbf9d4793db1afb9a66849b71e57d0527a13c994309ead6d483920ea48372af5ee2b517a921099fe8f742f56689cab2e94b12ce88755f07961dd2daa1936386f52a225e8e3b6ea5deebd243f78f792cca81d7aa22f6eb47fbc288dde0ebb574e8fded1e3c99763ebd94e763299ecc69e2f3ba2afa288a80a860ac8ebdd595f68ebd484517dfee07dd2c6f50e915d24cfed097a7454340f2a7682f86bebd443ba99164325f02986968d49e88a6ae3444b8d3d85d9e2424b6da7aa8e7b713d5f5d31fce7f903a657a22c79dd239ce9a52b4323cde7b1fd34ba673bd48d5a38f89f8767afa8d36ecd04ccb75ea129e8284db67703a9e6ac7def16b9e73b1a86caa2efcff21))))
(br 216
(br 212
(pk 7 28 0xe90ecf4baf07fd44e534b28bcee27e8d26154d22738c01bed55a211c790c7834a3a6ef943bfc6414ed944973e74e7bc2e7ca7ebf9b0708e50846a243e9251650b9c5039db1390973f6dcde8d12f3e0d33d2f3e60ddf2bd6d887512ab6cf7aec965d053d9153c931a19c6b4c4b1fe67b47abd1438493378540e855963a9f2d3c327e6d815da76ecd1)
(br 190
(pk 8 28 0x20d5fccdb01a67a79ec2ebd14728489f8c5e6be748a177453b0f9885f4ed943f06d643b870cbd4aa9e8a6d9d21f4557f27893d5c5ee657484abfabe8abf9b3ee85c3212aa928d0f97629153cae1d0ecfbc983757f3ef2ca1d2843efcc028beea482afd47a1cc477957d1555a3fa975dcf51f33cffbf98aa246acb375573a87ce24c8e817283fcb21d041ca2bd60dd5fd5f11c2e45496d90699544f213b06ea19f7de25ae5a74693dea02acc787595373896c5e8720d6ad950e7b091de51a4bcb3dbd14a22704e3cdedb2a3f72ebb87ab1ab25b051d944f633518f517874f64fcf1e5485c6dfcfce749d143bf5a38aca48f3b3136d439a4d583db6dba43a9f7cb1847015e9427f)
(pk 9 24 0x9c67a88edee565b4385594de1d975ce5e73b56569a4f7ca150badac1ca4172f328ee8f43854adfe36f396b04e0d7693c76c75dbdc2a120a3a46d8149d3e4c239db310abb49c9ee15bd5e4797de3247983726fd5ed8ef2f737798dbce74897b64e150afd413f3a3fd8ef72b3a7467bd5cbe8b9c544cf13097dabc84e7d76172f18c45792882b95f7d0c15932937827e8f3a2b9c5ef1a11d266f0d2950a87be19363bd42ad39b70b98f7d32dd389daba5e2582aaebc8d323cc7945e647931c8b950ea8da7029bc25b61d0f86d9787d8deafbdec2b0ac9d41ca4d60bb4f946bc61df2dd1d975e89796d328ac3a63e742f71356623fb4760def6c4e4cbf791f8385e764fddf698cdb0917bddbcd58f8c4e9517b2dac6f567808ec3e4f09e384c4aec2a0a6531ce2173db3bada6aee948087c8af6479ac042e152ae1d3125d595d9799b9)))
(br 214
(pk 6 16 0x9fc3bb6a4f0b87d8eef91d0511fab11f837e968e6d9a3e50ff9f6add2567ad5cf51f2602dd84e8713f75de955291787c97029dc61a864d34af177b9c576296d991143a7195)
(br 176
(pk 4 11 0x3a4b66f6ac50c8394d760577d4374c1d)
(br 246
(pk 7 21 0x3df34b29ec2ed1c5f0af0703acdba6f3fcb67711d1a5433a237b77b4774c8d274583857d26f0a6073f3cdd588f81d1a5d350dab76c67b5fc08f5fca11dbc7b6812df0e5a3954400dc4c9ef7b4542bb46a12c56b69305)
(pk 9 33 0x41a11056967b4f389dc2e2583db134bd5dd1422737a1ca6f6fef21fdcfbcbe150c7abcf2914899781dca87511ea26f70fabcdde6ffbca3a388757f5133d68eca0577cbbd434d23db3885cc8e228e42ed8d5b29ddd33a22cda28d415438f9bbd5b4d350d15ea270f80cab825eaa1fde1f2899a3d455d8bcee9f30700cb5564ddec1c9737a838348ec25fbc94fdebb41a746e90e2a2d4574fe6b4733d5a21560e50944ee440372f9b663438545e3c4f064544f74512f9590e85ca44d9e1f7f7c0b74440368ec75d94b3c2f1e7b2bffaa1cba8d45167bbe053d87a87509bbca34c1a6ef2179ca233668bb76d0d5e0ed1c2391ede9a4bb6d515071d834db5141d3a2c30fb79d8e8d096368e52e84f61703a27b71ec1d8f749e1746b79d8d5a3a5986a26acbe23bab38b472917c2e76ca23d0be8f5de47b3dfbc1eb34ea173b664d1c66ddfbfd446eada3aeddf028471927a842f8b4d90eadb6103dd651936d44deef8142e2af72d586631ce5f1d19b1e325df519420182d898f1f11f6a01fa9d3ab98dea922fe7417a95b729ab8a6adb64da1))))))))
(br 114
(br 119
(pk 6 22 0x679b77429a95f922450979c503a925d5fda324da95e291ea993e291e81529ef00dcb3a9aba127e558c4fa718814549f552b0f6a5256e29c8439)
(br 117
(pk 7 19 0xabfbead4bf456c4a13dcdf3562f728809422b0a9fcd1f0e47a993f1f0a6bc2e039090e64524d63d5957c3e02530bb9c77d4a7e5b4aabe62e98cf55f6f0a80bee1fe913872789bcdd11)
(br 113
(pk 6 21 0xe58fbaa87cff36cd6508ecde07c72e222c6ab97a4a341f389bca6a6ad2d576428d3a9b6c754653527b938625e65e2e9)
(pk 9 24 0xf59f5729056ae5113b9d29e8c0e0363cb4abadd94ba44db04aa53555f3e1cba2d4b5e579d2b51fd2398ab22b0e8547cc61587cd66d8071e5ab68b8a53515e491ea663aa55dc405176faf13a809925bb53e8d0eeae31197ca5346068acef82a5615d546977814053252e21292cbbcf7aef7d2aaf806cae91fe0b240163ccab2f957d95249c5b578f8976dbb89f144e95d6296d38b5b72d5fe5a8f462ac9ad7ae75db54ea5a8e4ef9ce2b977b4773a52e268fe26d96b1a1395bb8cfb83d63d555c576ac2a1daa0e9d4ff6ad5777c2ac41e9d5bcf99f0ccd456294b188f89718efea58c159f642051915c781ed536c3e4b770ef3eed532d53e4455c0d632d94d2a77f7725bbe054d4bbdc4f955c94c51eac977a6acf5f4721cee26dcea27e63a5f458a545a776ac39dc4df1c68375094e45700d5f1e0b6be73808479fa54c54c15d8e4212fa2751c89732eb96dcff3ab56ce1cfe88ae5b506e317131e3ccaa61e713839d18eea8c72103aa5447518e5638ff2d7e4159769c8f5264d591eb4883894d7c424fef5df2bf3e7f9d476c1cefda24b8c7e71281b97ace1e8c9aeb374ab94b562977652a959b61f172f))))
(br 184
(br 110
(pk 8 22 0x87507654519e9be110d49e8acb48a2f951fe264e379d8dec4e2292bf931f1445269f1abc97be712d091d98e63af7be515d9b6d1c5298ea4f1e0f4aaa5dc29d5b582389a1cf612272d679ab6f0f9a31533a2be4452613ab87aaf090f9684c90b217ebbea4c75db5ca55e5722bbc78a5ac484ed7771328047c3a0322be7dcb50df1acbdedcf1ca17d4650e6e50dec5a95d20eba702bdd213dd5c4424abe7b1f5c4de23b091be4a6b1113a484fbecf76aee28a18f48a4cbbc8081edf4df00662a1bfc3fe865e77c888fb5cf1fe776b25b674d18bc6bcbf245179d55544a0dc77aba6aca22f90afa59ef73d9884a6f5fcd192d7dd)
(br 98
(pk 7 20 0x27d31e7129492d9bc4eaf3212fa1edd772d6ec3be43ea1a309efaee9babddf4f8893eefb892a687635a338fb2eefb462b4a96cc5ab356033d7213791d0349906ad2a3af55c49742f5355d3e29a787c01896f21327b6c5a31f56333ae49ead1014a43b1e5)
(br 218
(pk 8 20 0x2d4a278fa1c7b5247bb91fa31df4a1f3dfa8b5ab650fd51da3eff117b43a310f9a79b6ed579ec2716487cf19030f9ef4e1bc93c4f6df683f25ead39796306a2a0e6f5faa0e9563ba6e96713315b3a47e9ce9ad09a8916fa152f2cb74ba4a96a1ca43e00ddf2f2d39dfd19d11384307f06f1eaf261346c914d522bbee92d29139d575258d3c0d147b13d890b67ceebb41a5d93b4e4a496d812af5d8a4c924a6d87d0f8e57a935d03aa13e34bd826bcb4e677c9dd57106ed187cdb2ff7)
(pk 8 24 0x1371f29929d53ed39dff5129de1dee346a26b77c9577745db6dec27dde7914a6efca84d766da344fed0bdec278cdeef87ebe0cea7ab90980687515d9775f20d5e4b7006f70d4ee55d5f1587dee6d9daeebb1de5474933bc39a301b399e0ffa9ecdb6b21c083bba56b8e457ef94b468a0f9abef8ce96933079f057ef91a9eef41595650157c0e9031f512067692137b2874a612753fdef68810ca6974e76aeb46d3afa768f506bdc2425ef94499bc4b3e7fe188d295f27f80d7e5068b3df60f34876f7d7d0d5ae69e3a43a89bd8ced7b0352896b5f46643839feb73bf720b43af967848acff152d867634b0750741a6f6ac471683537b2af209e3e5b3783fea2f6350768c9ae9dd3d09f37906e3e2f43b3957021e9d8d3d20df53d1aaaf2287ace2ddbc8cfda2d89b57a301b1))))
(br 94
(br 117
(pk 8 26 0x16d7f45a4dca18d1d9ef25cd1c56699e8155f0e5b925ad51f30e5b9afb95e0515aec595462bb4eaa3ebd0123fd4aaf5227cbdd21aa888f26f098fb57e22478f207efb563faabe423352d2d923bbe22aaf94d43ec84cf5032da894d5e054a80e39f35710f352ef638ed5e5b310280bbe7a8ed5ebcbe4db749fbab1137921f4e1f0f51ea48f4934644b6a8e02fd294862d3d590b4ebd8f3212711ea2dcf47cdea271e53f508b4cd8f5ca58af72a3d791ede5353341d57d5c8ff92aedf7447bb60243b421eb4e66c515c4b747396c5722f917)
(br 119
(pk 8 18 0x449be4c534850930a8224d3f31138c47eec26cd5d92d284cdf26a154b8e3a7923c54273abec84c5e8adb1e6bbe54ce68a48df0f54a99bd1e5a920a4e0252a0e5177c8f38a84f957eec0eaef3c0e91fdf40e9aabd24a43cdd80b90b37a4af9765a4d35550f2ee944a0eba5f2af854a601b11ef0d34aaec4a792befbddb0f4cdd71db6359094571e4f5b4c508a8bc73b796ceff4a6a5228d070ae559091ba5d2d57588d38fa859706a019b71aeec63ae5295b9)
(pk 9 25 0x3b4ff07eaa1d90abdf2b69bc6431f9e314b857771db9f8db9ffee0a1875aaf407b5943e45af08ed7e2ad13b35a74fcdecf1dedb24c855e317bc9c70c85dbc70f56d7c9bd552498f725d1dd98ea477530285632f9a3c9a177288a17a294cdc70f3d225ab84a74a431e5b7a2b6806fc9bdc4cd55cdf283b1cbd27149da9829aa37a2abbe5df352414034b6ca2b3c4c858eed99a0b43b53892ba73a7d12d66a7b7254a457f21e6ae00d88c44208528ac93b6992b1cc5039c54201a4b15dfdc2afd22a30f5f7a85763c9213b656aa4ac8629302a947cd7663aaea17a2523b7ea6a2849d940a6f7ce78a8f90bef6186fdebf4576ad03b2b1d5198694b6e912c937967d78a27bab39094228590a427de58ef91f780ca27ca9f7f3ddf2012b035042a602936399c4b9f8f2c301aa86a6eaf16b9beb9af84e25f34053b41a0eaf266b103aace78a62b5a2484b64f57376579a11e52894affc8959a631cd19c0dca18284ff36a3b1f3321284b4b7351df8fcf27e02e680a06ecfa8cbb029a15476420d40331d589a829445b9fe50eb5f01ad39459e792d496bfd12f143f7539358aed580af4a19a7f12b2bed08d0a57e8ec8f0a169f1c9af406efbc791dbcd8a5b37a548dd)))
(br 84
(br 234
(pk 9 27 0x23ca639cced62798f75959aee73bef5b5e25b9a1679387389c14480bea8d3d85fe46782c0e5a85e0bdf13566890e85e17fca3a4b132ef21e8a61d5e4f2dd14f7ee3a25227b7a13f718c49ce8767a296e4fb53d81ea98d2359daeb6c690ad3f298104abca555ae022f6d824f5053d8f8539faf992c9e4fe3c52f96b0ca0717143efb2f481d9977c5b9e39a2554a6a8df796843240efbc9adef41c7b9e6343c82ef932f5469391a32e2229d848434792cee4f2946912a3990c7e7813cf323ea20bbc049ae9911296ba36d122805325470250ebd5774adb75e2afe5dc67b43bd43c8155e3224ba2f533dca69e8d09a1db643b8890bb8ab9456af439bc9e6789749dce22e016addf09532a2ef4833743a4f2e95c23140ec39c4263e635d771213bb790cb6c3219777a8887c9e5dfbcb7ac9556acbab2be92c4cb736d5e7b454384fb8e31a289ea3e7743bdcde4db52a1)
(pk 9 22 0x8f531d9bc4ef713d770f4e20ac9ee9497746c1cdb7deef91e81e8640e46e8c54c3e5afb98d7784c61938f12197b07de49fc9ed55434f04d0e3df50bdeac34b90edb2ebb8c43d4b18a90cbc46f23d6393cdb5aada7b25ca73cc6127ccd74fe35445d9fada1e89c9bcbbe258cde713d84daebb086e84c7aafe5b8eda88cb584db65dd381d06bf38a2f7508a38381d623e6e8cbb9a3532a2065113c725a4c27fabd90fee3dca8bccd1333afa819455734714fbdf31e50d2c530bfdd212f5f2259f740e735dcfbd9ea192d033a2bd4a89d958eef8ef181aa54af8e49650d44bb9e0976c77f9170bd2dba835ab36d8c3508e6fe40cdfd7afbd9c761f5a20a0352f035da650ba43e7b668576db2814edb07322ecbd8c27a9b3c24983bd7cb4e75361bef36d9e12d592f9a5de505c7c3bbcee64a199b766d96eca13ee2ef25d97bd426999637b1eef71ad65780574f66f2d15d0ec6c71701d17aa0fbb95e9e3461d4a87a7150760ef94755fc20dfbed39bc983d5d4b292edd8f70303ab4414512596ed389c89fdec5a1))
(br 214
(br 44
(pk 8 25 0x1a346aae4ce9ed36e25d73b87dee5d3219173dd3ca5dfc8d2252f224640520e4ce9ba024bb5c9070e827be6dcd58a974ca899723d29f3128fbdc059f8de707508138f7a9dcef83acaf5baa20d40a6b091c7c4e058f2427708e9fa50cd65ef5fc4e2b293d5b5aeaaababc5e6f12e64cf096576a93b9ec2be3cee576693d4f065da522f65075448f7776c322ef76d8fcc9f8de40eb6ea30a951890ae3eef8a60706a76a57b9ef14498fe65a30982fce36c950f0304c7c2e3ffb520e9b895bd74a594bc8a7460181bbec1d89df7491495d227438743e13942fd35a29b602fa87e3c289be0566bd5b4cf602242e0284c2e9e8de7b5a360e669f32f2c6be21d8bbe1ca34a4dbd3974c55921c3a12f595)
(br 68
(pk 7 24 0x1eed3a50cb0ee9da5733afa6dcaf7faaa1c38d468761a59da2e9fba1177e6863f6abdee8d094fda75dc77bf89606e2566bde15d6e1928ef5175daa125636b9450ecd55258a385c4b1ce5cc776cdb)
(pk 9 28 0x3ef072943e09e39ab250fb466dc7228455d096e17c304f1f79c7a2e9456785cef8e572ae7bbb0f9aeaefe455c9bd412fb52bd5421746854d095fc7c50b0dbcf7f098ab937af7f12dd9fed768f2e5d235f32a4f4772b290aef7ee5ddd4acaef87c2af740dab3424f4d652cb9b73fc2e95ac9ea25c70e2ef7f7ab19b79f9aeb5cd043a3406e193ddf4ae3abfbe58c3eaf295dbd49b4617123b48b7422eece4c365c5701bfc94ed5b997cd4a85cedaf3358f5dee096326645d4fc06af92ca58ec62666aed1a4b15c3e02aba1cde2ec7fa89103ba4f29f704a7a1ea2bbae75d9253d8d291ebb279dd8fb40e9b795334258ca55e64143bf1ecbaa380c04bad5b39978184d4207e3d034ae9d384f0557df79ec1374ce04829eb8692c68ad193234806f9d2ad098d441387c24f68a771ca5017dc9fb2f761736cd3975170d5ef13b9492adb029900754ed9473f5a711528ae3c5e09f92d89ebb617e0e6f3b91a683b56e918e0aafb284e405964760e8180668ea26f6ac7c0f80ce7075abefb1)))
(pk 0 0 0x0)))))))
(br 180
(br 218
(pk 8 27 0x1038bb1cdd7dbe56d3bf142e094dd764b0bb5e1cef8fc77c73a69325f18ba643f40f1d07e068e78d2074f7a867260a9f8563b7c8f6cf963269dc461c9757f074ff8fdea4fb9346fb46bbe90702d7c30c987b1d2d32f21381c3f25da710ebc8178d5f77d3fbe9b639c56baafe81c1d7fc970fee6fc27f7dff5c877d21f3bea1a689e1daf2475d015df5d7de187c790f5a7127355c06969218af0e0e83f6d264b3d75cf58a48edb3bbb43f9f0069f7cec2d03d7814be2471e24427a515d61f85becceff87d434fced0286521a4715c3e8a4c05babb0163a63e740680b3e76c682f6d11a0526b54dc498d74be2eeefa95abc632b4fcf)
(pk 8 28 0x13137a8e5574687eed77f02c37630b84f34def931bd4eed7450bbed0692e1fbe4674798e89d76b6c0764df67325bb416be6db5e7c041c9da267b3534fce2e93630599da12be054f09d5a1f749ac0a35db496bd5aae6bc7aabc1d0fc0b5f048bb1bb49f9081fdab3d7a64325f69c5d74a1ebcbb6d2da9e8a2b0ef9de448fb1273b51ceefa6e874d5570513e3a3592c3d3362dd0addf475570774e35b4e2e4c3f3b4561de9c1d179d3f378efc63a4ac1a5ce8b927e26f399dc9e11c6f928fa8ffaf26dde8af55cee76221fb1bd4565f0160e8ef77d5cf7a57aff9cee753f50d2389d2f22f93778fabef25c2a7adca7e3bc572a3b69eb352ede98ed4ac3f17b354fcf1f98c625159eaf398be1ffc8f987a4badaed1de66fca187772bd35ad106aaf09a749e9753cced74d))
(pk 8 28 0xdf7e19afe516557c44560d4e9bd4fcde1981c9fad01542765ea885a1f33df02e7c059db596d0345b6a2bceebe240d75c2b7ecdc5bf67a2672f23bc560d4d757077df8a2428aab97973ad18151a737cb5c962f82d3f0e1d9bc4db63fe57f9f94ca128a1c2eafb9d60dda33b15834bf445f2ee1beda8a877db5d3e1717cdbed1da6f4d4b514a676bb8c0585f2ff4eff9bd1a29ff487b6e981c6f770ef5a57ddabe2c80d2ef73a76fb0f9b63f017d59e4f)))))))))
(br 182
(br 106
(br 94
(br 92
(pk 5 17 0x3e82034eb91c94dd577d895c57e223e83d54164d479b7)
(br 123
(pk 8 30 0xf1e6d42ba3929a8ade2fd4aeb651da5c03fdd2ff6cb3a8f1f44bc1b0afbc924ecf07cf463b1e7399c55ef14b12d53fc5e6dc0dbd7e7ba4bbc3e9181f0dd064b2a48ce25b1f41e97206965795e4a2b78e79d8e31e4d3fcb7cb6e9ca33ced9523ab87f3aa23c543e0ff49349f08aff720a51297ad0b64625822f26a3dd6ca613b1f44e0f12f5461c37cf136bcc35abfdb616e8d9e411db2a3d976783df6d299e4e6d8bc7dbb3091)
(pk 9 31 0x5a8f253492d6bc0ffb12f1e1e58e5e3f3cf12e0d3d74b12ff6cdb8ed6a5e1d92d796dff0ed9c06a067fc8a469537879ca5351d8f22ba1bbe5f6ea8e9650ee6aaf2540c44bdedc8ea0d8e4a0a2a979382a271c4ee3d0404af2bfbff3da333eae6799f1e96058c54c4eab92d07dcf73ff2a27378b63b533dfef31c087d6229c79437de108352f2c28463bd0dcf6ebd7db1599d2bb8973ef8187696af314791f049a11b7c3b13b384e3b6dd438422d1e823b30e48ad23114a83551e76bbc52efb1f9bfd8536f59034d892c566125812ceb3caf7f984144beb84bbb83d9fa3419f6c4bbbb469513888b24d566a8975a7baae05cbb980fc2d73b94d54ca5257d29799ef73892bbfbedb6ccf4b33f1c3bfc8aec73880d67984be49ee4a2b41c746392c2fafc29724d643de4e1aabc4d74b81ea2527933e3c5c8e89c79bb)))
(br 184
(pk 8 30 0x378df23009d976e615978ee3bc72877e8b114ceb6afc3eb57594abc5ecf27a340c7806ddcfac745a3d884e551fce6325e8f1d93a6f530fe5367a36731bc4e5367a76087f48c278b0e6139d41d5fd88ef4dd5750c2b7416d587dd28239ae9ed1a1500d7a6e9e9189c7617b78e6ab30e28cb151a5d531cd3d2330938e36d19daedf54c755058df5ee92e991f9d28b0e20c3e787867298ef2efab2be87e8a3b0f2573d251a2f13a46e99bf183eb7809121c0f8a74c7ada0aa2bb9236f57976098e1fadbae558d7b6bd91eaf55dff46c0a8b45236087e3bd3c2895f4c874791114ca3c968d0ec3c565311c62702be92840a1f106e038e0b73aabaecfb754518d1edb63dd78f6ab294903e2b18897ad)
(br 194
(pk 7 22 0x2154bdba5e1750ca8d24661c2fc64f3dc19dd4d9e264a2d63c7d1960cbd0ecf7b938447d6f1f7c586c14cbe0e5575bc56176307dedee551193c713b47a282b2a5de384a2aa60ff7cb7f29375e94d958eb6bef1cc9cab638722aed1e4f3db19294cdf1d0a11546d1eeb5b4de8b39b2f4826e79e5b59e8317810f)
(br 204
(br 34
(pk 9 29 0x106a3010111978af5193deeca17b78fe5b20ddb633ba0a987b636f484f72700db4273780c8c02273e873834548fbf8de41cb031148b76ff98e58d5908b2cb8f28e8670c7b6d89c4176cde1f041c77882eddc9794d29636d377db0f9bde22763c3700e7201173ecc7ef25d28ba5e03dcc0a8b131f483bade919237720d0749c2741aac3ba5eba2a07543dd14559410740d29bc7d41903aa2f7489e8a07fe37e786740d1eca918ab3dd320817de6639a4648c1e04f69a8559ec68a760cf0c0a2f22ea8fa4413cf68b77045e2732ae878bba8e47120e5b76ffe17912ecde41f727809dc3a015e47bc55d2b2d4b7d32ef5c5da8d44263386c63b61dbfbeec56c33b9796d357c4e9a528ed9ae1e1b199f79af518cd862f632e991f4d72b05544a8c9cd7ff92f4a0cf7010ed979ef5e64835442fc68185e829481adf775306f9b65e1302820d9db05e1e2b4a57c0c264e6f1bc8c7877c99be3e814dbb2846e821ff83681aad681522c336e67137dbc4cf49272992c8a1e45af115cca64667c16b82f32afc663034bb0522d523d8d5f8e4933db677fdd8d0633c13df5cd74577d37479460d0cc746d9e41b2a307a0b6e2e45818eeab87)
(br 54
(pk 9 27 0x30c988a2d03251f48782a10142602ddb0c1b63abc3263938f17a84a6b4c790b0e4daada90d0302b1d163ea844a1e19f7179bcf762db985df6cdb9bca7f641aa25d8cf6dc05aff79ae4b861725cb7dfe3ff213c8792088b289c479349179b77bad50d767dad1132f56b14387fe18fa4a2202ce42e3fdbf96b46eb7de4baecca85909790f2b6edc260533c0a64797de222f26f0e25f5c3fcf3033995c17982028f5d8ad2bac5a447d61423f78ec82b9270838b45fe716142ed7259b78335c32146d4f21f83504c7c6fb6bb05b04decf1fc76228d386918faab92d76fb64c266fc28a256130ce3278423caec566f26dd060a13115e43c817462d0987a28bd9e271974c2325df2a1889158d8e264b875dfde2464cbb3c8ae823199b976e1fe53c31776fbdceee9808bc230842e819e6f4df)
(pk 9 26 0x2d57a3e2aa845e3ee0b152bea8af749ec60fe7ee5a6efe1c94d8d45c2f05a6e5d27412dd719d04ab3ff211445ff6c19cdfe851633fb8841efc6adbb79c1aad1165908721765d8efb7850796dc17fddd0e453aa176b9cd8eb3a3ecabf71a67582ebd535c8cc34d04440807aad46db956c67faaebd7db117fdbc3c92313a08af74159c88b240353d372297b1d5441927f82d37295b516220f67215d3d561de2b6e438a6e63f01e2ede37c7b6c5d6f3dd6b116a1c2f618ae4d62bfd1e3fc7e104df7f99dff311164f782cdf8c31619e7b5eff3989a6f1166e90e5a3f98287792c6528a7302872b3a0e71a8390fe7145c8afb79c95efb754c90e3b26e4e47a1dbd23cf0043d9e2f5cba61f3788864a1271e31b11f71f3ee0f4795f143e7349290282d0ec6cf55cdefb704734dd15b6279f7150ec62f67c862d2988e393208c42ae751e2b74d8e9eaa1f379688872cf40c5e8a26eee226f55ce60b788db322f4522b0cae55c852e2d50d7a834a155271219309995ea06c7c630ee58e818bc14039ca5)))
(br 54
(br 224
(pk 9 25 0x13ed6c56959cbfeababc1f8a7d2f71790408abac7fc56c294d75300dd64e5ab1ee2f6b8a8ac7d1328bac1ec314032312fde74a0dc9797deafb1ca128ada3e8bdd6918a884472f4ed942b91027af4a4b285951e2f6babe10906bd0788a88af88e4bbb00c50d28065083602923251fbc0ea46bb4126b43fd76b6df1ec1e733f188ec315e09052e25deaec5bae48ebd8345e2b14384ba57a9a36043fe50f8044deed745afa91a362b1fedf1f5887653110ed9f8e830e16a9e3f43c087e6180a0dae5ebb46a4b1a9a2a467dc16780507dc83fbc4e227b897f797a5d8aa245398f9770cbd0252c64f49111ff1e2f5ff85415a2d5afee2d2ba4876228f8a821e71b0b0e015ebddf798504b53d0e320a0791b2d511f58c7f15a1d1a2d9198fef2855f24676224cdf04f94b64a12d423c9444d69ee444ae617b0bdd4c137b8fe6fc3ae435)
(pk 8 25 0x437cac6c7f7496c1b3fe943da511c957f980746270f3a4356503e3d036bb19ed1b25d1aa0e0d585177f68d459bc35d8abe23fb8145528bbf64c02647cfd854df2be4e2d92e512e796f9ce8159466bf84213d6dfb6be8c9537d9f4308b8dd2c4fcd6fa06271f44a0543046f831bd1e7b8de051a4106d5f483a86a0ecafd37a57ffec324e5122bfce461be749f7036f2dfde41ba437c3e1eb69bd0503870e6919bc4e6f8364a819d811e468b5b4945e3e91))
(pk 8 34 0x8c9817ed1a3f98ae2b37bf5284cdf1d30fca85c976ac563f84610b39560cdaf07a48a4adb20c786f3b815106a5a303175bcbc6fb682705f6f291494ec4e2db1956277492eb698dbd9432b189eb63233fb36d8537a473398c149767a582453b6391f232da1a9428180f7e76f8a8c725cdb0f3e8766f8b2370603cdf208140c1a866df2ac1982c5077a2547ba145b1c37d8d7c2f251a30f2be3775249e3fa297b95030caf4fa453b129d9d0f27156db05f7dbc1948df17545d0f3ba488233f7ee41cf22978de7d459cc9bc191e4e4ddb607f3ac71bc4e3e81f0602774540ea84a04edbc8b64a8b221796fca9560f95604bdac98ba45b6f09e3c919140c231607c187))))))
(br 98
(br 109
(br 94
(br 135
(pk 7 26 0x749e0c419add39bd25b0a9dd947e41b39ce9f89879d1d3e9061f93a9ada7b9d81fdaad16a92fc89a3610d1a9c1dab56531e618fa226b65ee43b0d91d6697a0d988f38e6768375b29bc4c8ee7e14780968791ec2941b7c2a60b5b4a444e24a5b8e07b340dda8acdbe6fe526dc9ab9313de3cf85fe1bc3cb5ab49358d6760d4b71622dbcff1106b03)
(br 139
(pk 6 19 0xb79af5139e24d5e9213daa4785d648dbd6d19b43546ff9422681836275a8f1f42774ad4239bc1b35a065b5316a7e272986a16fb9037305b0d85944df2b68fa6b82bf)
(pk 9 31 0x9fb3f359551987fe6f271638cfb54b49758ecb52bbd1336a39fe6830f3bd15464af14d4eab54371593f90c158799b5f40c04779e7bb3b999e0f33a4329025cd570bc5061a7f6c04a5e6e5d86096133f35b704a48eacdaf3364355c6f2a4591ceb22d8b61b2ec736f6d1bc3b730343e99ec267737caaef1494fcb5971f824f72db84947609ff87a7ef10487ee67ce192b8ecb905684f9e22710b1d4a8e2b94d5192c863b67bed80d0fcb6d650655dfe64d49619e43b37867cd5b55e1250a0e148dab06a5793895ac3cee2255acf118f1f21e39bdcc42a6b111f73c7940cbf55e3cafc72beda5a8488b3d5940c2c8f8b09d6986481b33c17f8251e3c968fb7635165f292f1618ad949ae788b2e4c2dc5a063de94ce2b5faa88f273a4b78456839f80bed99b9e23667c21e66a5b0c92e97f999abf7f8226dd840f823ac5aa94f34a5e32199b97079c3d21ba4b4cd92f12630da92bc4e2cf0b11724944d1e91a6a13f483c4b3fe08de549d3e2f955c164d23de94b633f4a0f089f5)))
(br 171
(pk 9 28 0xe9419972f35fddff113ed94706d7cc06e3c87d139328432f79f8cb8a8cc45940fb7c625e99334cd6f866544c1574b58bda18890699fde6f848cdf2bf04cd8333138f20d49627dfc2711ff8661bf975080182aaca8d9be9badac6f51f44e50cbdff06e7eea4fd06626b7fdbcd5a48bc8bd1efb6ababc99bcd591fa33268e6e13195e939a3db3a2dfcbb5d853de1ab18cb9325ba6d674c4f9402228207b7bdd5ec71b0cc47ac8f1f67e9a4113a533413eec63ea3dae2baa9ef237fd96063dcd1cbcdf26a3c51d5188bfe8b63869ba11e52556045d41f97269858222c705c1a6ddae01f9a6dcff834577503c364d631f516663df341effb29699dbb5c7957c74632651cbd378fa83d29b83f1105923773266bdd28f7cd07aacd5b479f943271976d30f1377df7949ce55a7e8189cbcd186a66a1b9d5ae76dd292334df1470fc160d5ef27e96fb67f956ffc181f9986f81f9ef39a4b03c99ce2204b7fa827192e1886eff3dc5e4cab23a95429d)
(br 101
(pk 7 24 0x63259494d4e47d41a6ea8ce2613a938a49f34537253e47d2735a060250d842aa8e3ea9c9d986a3639943eba931d654565cd3725546bf8b2a391c3ca7ec233064a89f5665525e30e6b0cdbb1c4dee719a84ec7571ee4e9e2989d8cd6119727d41b1d7e4d7703bcd7db4861faae9b94951eb2953372e1c9ae1ba2ccd8336e716b92c2cc64425c25c8bc3d2392ca506919dd16bbf5)
(br 185
(pk 8 25 0x17237c8c79d5e0b30a0c3dab8fab9905abd76f5090ec3c07bd709e74195fd3b9a6688c4ef5812f5b906c79e541f93cee9a1de54de919a37357bc7dc08ebfa5529592f2af7e5fb08e66f6ac25d49d26a2c121e73bdc832f40d4c2f612228e377856538340c779183d9e1229fa8fa47a535679c250f2f0bc895cd73d63a2bf469e45abf94c953f123137c0b5799d1df714726903750f39f4ee252dc7c1)
(br 192
(pk 8 32 0x7d0faa63a2e617bd60dfab7d168184f1e0fa5f9e5585e45231fe63dd85eeb970bf5c2f412ac539fb0c1b4588ec129afd2d79f28f3792ddc19bf2f32ce41b5dadf11c279e522cefdb1bddb1f6e3de7901bb21338271f4caec1b48c06f5941a81ba8f7d7c7bd3a4ae84ff5c8538232916ad03bf03b278f194a33c9cac29bde9fc196a13993b99dea81c8cf54787bee5bcee8528986e4b21b8bd24b932835de5c7517c596d19e918cdc9eb6d68eb7c47298fa04dcd7972ee3f4470fd9ef5758ed94565311844bc118df8f0df8b24637d9efbda13ef098182367c18645e6f50dff1167a74275c8f7c197306dfc74113ea2d2348682abcd)
(pk 9 31 0x1da06c65b30cdc6fd5a0c56260d57e611d985561ee933eecabe5c5b771dde3ee1332ea0964e7df8506f741079079e222c8461bc3c4737cb66ba50ec1a9247d4dd77056a2cb5691c0c3bbdfd08eec6f53dc0dcb9247d24703196798f2e9d2ec1e4ffddb709cacbde92f737888368b07a077e26f5920f2e4e85ddf03734586b4c22c6bf20dbd5e32f7127aabc9c746f3a41ea65cbdcce9be101f6a83332f05859d11c1aa5b933d159dc5ed5ba483ee11be66711e4ec16accc1eeb00bc372e93b03c95ee37de20b111f5d6de7ba983b4ec8c0fbf0b2b68ecd73bbddeab6ba57ce9cadf1f49d27023bf830cc11efc1a91e274137d6d275d4b93e45fa3565ea2c9699a31208e337526aa8e12f75ad5d6dcb88f4a5331c868e8df1dadf275063e91ebd05995b411dfcfc26b865f895de5ee276378823c1bfcafe275ea6e3ff5ea8d573bfbada07dfaac477469a9bdae68d295610ab26ddd0895f9904cebe3a9073f5f8426dd851d3cc37))))))
(br 111
(pk 9 32 0x20673b6a4d59292590653759893c1b1fd0341158ec486af131111c15bf4a0f8e86ba5c7709ccc2ea116139a6a827565e2ccf17797532132f2d5219cc2c520ff3b94a6f6131adf8ec1e4ce624bd20b5bfc8e8cba43528b09b35853dfa91b283c7cc4f8f4a31750f3b7ad4b5419223dd4cb1d371ac12de0fcf14c18e77491e5cf4a7ede90d59298fcd709dc8584a6f1541a494a2effec3b05a06c73588a4682ee0d6b625245eab07e12f53de27173866e13773ae0c929617c595613df83ea826e96793cff2ac3c5e6b4d082a523772acf58b6382c1e1bebc48de74878fc9e47a58af4968e324e93f1f8bd8e531d342aa76c16334a20a5198bd168f81ad49338df08e4d2e4c86acf198a390dc2d03334f3ab27f9ef6ac4791271d96c4a1e138c8fc5a81bacf7a362b1dafc9aaa3f96cce7f83e2ccfe91064fa9cd8e20dc8fe37c767f83c2a4d75a0675919dc521fc18bcab87)
(br 117
(pk 9 27 0x15e873de530fa94f94d2d3f0abe4762715c7d39c4febc7d206751f7d4523f99bcb099d7240e46b6b0e48955ff227f5ee74b7de083e531be1c572d49d5f6f85b6adf23b3df5e922b3589deef137955d1d8e83098b62b4b1f4b488e746da916cfd85f23b41b1ebd56415cb1dcebe52a7bc7683139575703133d7b566f82275516e1ca62b26f17ca0c762922c737924757fd0ab25c97ab98506f049fbad78adceb0df283554f04e13bed9aca4575462bffa95e4ea8e6ddcbee08bcb793522be9308dfada3b20ad7cb1d16830b06198afd1a6e5d24b5bf5e5b0148c068ae4f004c59c5479ff94d4577d92c2a21be15b0b09c76da6957502ea89eb49aae0a78704b554b6abb1c79d7b0e8339878a436c167561f3ae90fd7aae2273639902c45043e946f83585a5b914709ebd2331299351d3a95e1e3248dbc27870ae2c9d9050ea432b40b57e393278412da5264b05ba45691969bc264e3367b1d07f648c4556738f)
(pk 9 27 0x7731e0d235f89ca68ea2d06492df6d727951fd81ac1a2d85f2533297888b49cc73b93ee4a2787d2f48c96da412da740506d766afceec24d63a79bd3e2f7320ff4aa16398790691c385e77522d4ef84e25da6e5591d8b41b0ad4ff2d67c8dbbc91797e35dbc7d1fc5e0240da3a53391d91bc5850725f6d4814281b0c6c79e3a8324933e4c525abb2ac56c282dfa1f4bce2269f4d27c81ae4b5fa2b1f52325b53fc924e1b852c3ae6bc37459bce24d15aed7f218bb17aac3fd47b809c47911554f439bc5e7fa7c4c61535ab1dee26a496ea7ae7892546ff78bedb5d48ff9b9affa8e9ef5dbe487cf0bc99d4e273079910e649a0f639565ab68953dce9ccf57515fea6f13678ec08f553775f8bd3f1e39d1302f3c040b9b99568b4ae4d7dde39a2d844fae918e6e23994757a49903dae8b129148d069d1cd252307a0d3f8e8ab23524b40d3e3f))))
(br 167
(br 210
(pk 9 23 0x835fb9934b95b1f45e178fdb648e2ab207b3d1559ff72268a233787daf8664637a882e3f6d89f379ccf6f76db0e7d0c0bc47433785f5f57f634fc643bf7025b79ffa3585476dd78bbed956cb8cafac6d757d54550f9356d416da369f88c0b8a7bc8cdf1bee8c3b97ab5ceb1f506d6b7d8432f74fd06c26f5d0756fd5105b7142723fbc5fa58f1452a01a927f8ca6e2bc7d6b8be6aec494a0f26db35774c2ab0766d8fb9e9fb2ec26f7b926da559ddead79f1ed9e390963dd6fd1f5ac32c26f63468db9306919147d37aed51555ebc3e7346aedf205db6af2628c95aa099e3b9a826a99e0f0b2d8776d2bc92db37b2e5e41772aeb89f8937bad053505b5ceeab07d1e7775c523f1c384dbd1e2f5e927be1aac2381f355dad413545b492749b04af5fbd8a211d2554a38c82e9f490f89cfc828fcb8f7aec6f502edb8a7a956ee24b1aa8b8db7b191f8556188db67fa0d2accf61cd57d3ccd2dfcfba79)
(br 218
(pk 8 32 0x21c67c908e2e09118df1ed3432eadb5f32fc1e9e7707d6d930db870fa7e3b69d4d26b4a1b65f878bad51abb3fceef5631325112f21c7e4841d6d855d327eaf0ac79b7564963dc6aecff054176d93097ec7d1f21ba1c8a09f64a9e07a68f6331d0483f327b2fdac7d2fcbd058c6b2737057d436d28bc2af577b906b27720f2592dd0d67b3b93db64b5d2c808f7e3da746f9345a9edb05d7e5eba7908344e19f9b2ed38ade88ba48f3bc5b676c965d57a504eeda91a92e20a5034a702a27a68d0ffeabb1b6e6419fb5e7c91b2e124a0cfbc23e9edeac6175d3a66db0abe4a5f54122250f0b5d1ebaab2a348c57e46875cabc5e2b1dc8384d0d33ab09fedb0925546b7c3cb995055ace982fd5df7)
(br 234
(pk 8 24 0x2ac3cd68d1f476837d94e8340f248df7e2e7b83d568d2d6ec4379beb937fb0ca3d6824d68313d68bd9ee648ea84b4d7721ba293d9e119dc97976d86f558f7974db831f4a77db11d1a19d7557d969dd9727bdd76ea5f556f7414fd1a4baecff15cf692db65d140788e967ddd20dd708765c315efd72644b5a51c1cdb63223bd55432eed74375d2ac9d2c8642e41bae133464a7498e80bdf9bdb6822c9dc6dfb87e55d77aaeb0cf87d174bd9ebb0b9eefc1f83469dc6d996b93e1e3bad023b6c7e08fee17e304bdc1ed73da6ec6321fae8bc2f546dbdd3c17c279)
(br 242
(br 50
(pk 6 16 0x57f2a52472f1b691e1d0629f4d3f2e9f524448b2304704f5098f2fcc9ff20a3cf62f6bb6dbcfd27e9fca8a82b55d2773c11e1)
(br 171
(pk 3 5 0x7abdee8f48c7d)
(br 42
(pk 5 17 0x1b73fd9a11c9775ea7b0fd3f632790e5d9f3decacd4fc9df93a5f899edeabb7669f5cab)
(br 34
(pk 7 23 0x5f9cf86272cbada5f878fa924e81e5e6f047f727e0b08bf6d8cc18724787d6d81d0f7b894c82a4e4ea831aeec9dcf0c83a7b50c2a559a1918238cbdd84dfc08cd6db378eef39d0584dfd2a7efbdae91b2ae9db93abc8c6a239de2525cf6328729df7aec9675108289f41e5587d454197a7e35c7df8dbdd997dd9761b7d5f)
(br 143
(pk 5 14 0x926efe651482241e91bdc5e4f8fc5d7607d507fae5faac1fa0c963)
(br 199
(pk 6 23 0x36d8612cbc7aabd58cf6948d4ff02c3d75240ff7156ea3bb7823c2479d84f9fa0bd4fa13195be55aa82709ed250575eac695d38db37e548c9d)
(br 227
(pk 7 26 0x19e23b4ff6daed38bc3f493fcdbad5764baacf83a12cf8483dd9d5be53c327ef981eb7c170fdb6fbe0d27409cd55558d7970536d88e36eafbb084a235fcfc0791e24abef7e32d74fd976368f8d4aa0936d1e0fbf5649d3afd9a71c91eab23)
(br 87
(pk 5 14 0x6785d1e1f8793279ff0dc832576437d705cca6a7b6d93a751b7a7)
(pk 9 29 0x30a0b6c03d06873e8fcf23c656fc8c5fcfaac5511adf29e7e1933db61cfde27fef1167ba6326b25479bd3fca2ad9f3ecacf7ebacdef719bf1b6f78239f93e6dfef65c392ac8c86f06bce1af3cab7420955146f4deeb1933c64aef74fcca6d89c92fdf7e15c720bc8ea3046cf006eeb5ddf94c259729deb3e11558664636d97dd8436e7d55bcefe65dd67e0af9e1f44fc7b5bac4bf7dfbdd0584179f9572e0bc8ea31ef205e7c7d41a6927def32cff211dfe7eb221b92dc89afabb25ba11f56f9a17de75be64fd3a0adfad5a55d6f75e9284703e6a8347df97f3f30f4765d7cc39286d1e46c78d44f957ef6da7e8fd387bf3c971f46d9238b93c9f55bdefccb3f21bb3f2e678e447c37919235f97f1ede35a74aaca91a3f4f10703caabd1b706e851eeb274de1f51e11834b0aeb6bbf1befa5f9bd2b2e3267fba0b08d62b7df23b443aaab6daeba4ff2aec6b5585125299565e8f7ba09dd767365dae918ab925f8909fab0cf80bcf847bf4fcab65dae3bd061ca464fe8f8d44a48d951ecf6de9d8e41caa9faf89f5d9562302e099f6d85eab1b7ef7e27def9f8179fcb97eeb6ac77a692746dc183d1ec35fc2adad075f2ab5d1ec3a7cd)))))))))
(br 250
(pk 9 31 0x9fb91873e2e32c6a7b3425be3e8cf8f4a92adb6adac77a0efc5fe6aac6de9c6f07d50d68309cd523f4e4a69cefbffbc86f3f33f2e250919079568f1defbe4636d34afeb4546b694c3f6b0472f2568e3b2a8797e5a3b8f02e923b74df8d6a6125ad72ae0c4d684907c24fc16306a230279f725147a6abea0dae68496fbc4bd385e6f7e87d7a0f1afef33cdb831afa4cf8f27fdc5d8f4a9fdf84376b11b4e327b5bf970e42ac51986f2309e7d4d0466b1097eca7797a8f5a51c30f3e7cc36b1549aeb470fcbfcf35ea3246bb3e82c623803ca559646b5e83ed0d44de485d65e0f08e46a272bdb5f477bef47823a57b8cdf8ce87e76f9291aa695edafa6fe1083514713e6fedb5f584475fccdcb87227d1e4a5a77ebe9bfe7a7e08d348f23e7d693e8b233c8ab47a742508e7dfbdc172f759bd3f1b70625c67bc8dae920b9bddc0f1da0dd6952d6ba460b1f85ef7558969d4187)
(br 258
(pk 8 33 0x1dc1ab6c3e2f37a0c12774187e3787d3f57c5cbf4d1b755ae36d565fa47244dc625bd8702b74d43fbbf4ad72fe0c7f1d9141e7d04754d7cbaedd9db941299d49a36d5636e7e2fdb76fa4625af8de0f251fe1c54678487a3cee5fb987e8a4509545688562300cb63fdf92e9f8fa2e08e3ec90acec6f83147d5aec33e4f928351f44d11ad1ee5653179bc7f1f4a20f27e0cb4ab5d9ecea01936f98d3dca4737aed5f28968fa833a884255eb5cbd047123eb5ea3119a12fd3464033bc9fa748f5bf59)
(br 266
(pk 8 23 0xf1f5adb67ed5748db6f1d39eaafd9a49467df92c795ff2e35a7e46551f410435f17355bf8b7ee6f993a32dfa68c341df83d54bf8f2eebe4a9187d4d0fa093bf66783e98645d665b541b5df9bf907541e4fc8cfbc7d04bf4d2757ce8387664e66b2daeefc949d67a220b1797f9e2e833b8655e3f22da906196dd50856d05f5cf75597f244b8d061c08e6b4193a5e57cc216dcfcf74fad61)
(br 50
(pk 7 21 0x684f725678ea1a1bf17550fc4f773fcd3aac7b4d11d765fc9196d811e3dee1f0fc11d3c2e03594d0a6ebdb166692528a54571ed806839a406beddfd7a4d5edb28c9a1ba8e99e1a11725d6a7778b2aae4955b6cabdd145f7ace924b2cb8ba121f548f5d8a0beb8f7facf86daad0e9d0355ed89c92bb7)
(br 34
(pk 8 40 0x7526c62f0b97900dee7b4923db6bb5b3aa198d9e657aaa3bbc1e61c1dfa544adfc4a675849a36d569f86b4b9732bb705cba8359dbdb07d3eca4e47484f4fb2e1af6d44ca8f1393b8bd54de646f55df8ce97ecabdb3425e5dfcd62cfb8d73f65d86df0cf3e83d06320476b7acd250d5676e3bbc8327247a52df871b77b635966fd974fcbcfde179d0e3db7baec944223c1df0e3cb9caf74fefd2a0a48fa831ad066fed7634fcbd8426173a884554a87684266dded8272dbb7c9fadf55895d2edc464381f553a26a7d7e4b0badf00d941f7ef6849d193bc322511ad0e486e25d392e7b3a8c8064d918b94b5f)
(br 18
(pk 8 28 0x36cab249ad544b5cbf323ddadecf75a33db6de36d84880edfc57ab18bf11e3c55c12fcbf2ac7725eaafbb86b32078ba3d8c7e2fdb67baadaeaf96b0b1a79f78c866add0f47a0b08493d9e3e86ddf8ac16f1fb3fd1abb37b4e459269ea9765924ad2ae31674e992c96d101a272684df7436ebd5f491659506826f615db5d767c4ff511f7eee37aac0f41f73ee462a33c5df2bb2fd57dd251a3fcdeab6b925dccf8a2cee341870b94a2383501acabdb34227247cf9564ebb7)
(br 2
(pk 8 33 0xbf925c9d4bf558b94e7b05e569df9563e9ff9abb0f380dc39619d4c987ae5b6a97220b5847689bf9791395be7b2e6a92bef5d92f2e27ed606bae67994d6d968c753491b0be1b0a272fbd7a4bbf26b2143872cbaaefb613773da7e39996eab226d1872cf48cc94e39eb866a8c3b9efe07a3d56054fa831398e99fea36c6f870fad66fe8e89ca0d850847791eab6bbbfaf6dd56743de941a80d4a806bd26b29cd1bdb2f227255bb72fcb2268c92a7eb4558ab874e8af67d7895b47d2aefc3f3b8bc594dd149701af155dea53a7ecd5d9cd972bcab5d7ac9186bc94e2e269de1f523aa2a894978a3af55d25c28db831297976ed7619f)
(br 143
(pk 6 24 0x39b6d5e9f758882ca75ebbf8db23c495f14e6918b99f6d02cbc26edc0f1f823a46591b73f1b61fc18198adb77128db32919dd3f41d507fae0b84c93dd25562511c66bc1)
(br 199
(pk 7 29 0x8e4f8f578ec2e22f53da5468ae034774376b93c3f3db4edb096e63a36dd49a0be109e5cab35e7c2582f5633b71da0e499ab4263957c2bdb623b79ae9f748acd6f1095d3b71dabe83ee049f49426328adb0faed6af727ae907244a7f13eda7b12c12e718ec1b786ba135ec61f9e07bdd84eddeac6afd548c9d)
(br 227
(pk 8 23 0xcf47b5cf6684ab130470bd2faa5e70cde4a115b456d5badac226f1dc7a56fccdcb8727bb4e55c8c7de11dacf6c6108ca0cab5548d2ac2ea67a477ccaa1acfa1dc796f94c94bdd37e0f48cfbef987d05d65597e7ffb955dbb088c556da68c2828eaea51797e7d6721f811db61e1b6d75fc69c7e9f619a168e91a3d760c6b1c8f6337cc8f3b246bf5d0e55676e570469d21b8bd15c78fad6c6338629d5bf3372ec28243791943d39947c0f4d04775564a1df3274edfec26b5cfc91ad)
(br 87
(pk 7 24 0x36c776d88ed608f55ee7dfd64a20c1e4fdfb6d8d96f46f138f00d826fec208e9f9a46b04cfc8c6d9ae9ffbf4e35a3ca64b135d9a17de9fbe6190bafe7e287735f23d3eb46b2796bd5e2ba3f8c83dae3bd8d341f5ae3a5a2edc11dd49d)
(br 80
(pk 7 25 0xc21560b8be86db67fa29f9fe82e90fc5eeb65d3f5d9564b1062f3e3b6daf45977f35e3dac6b3fe692867d04afcee2f3aadaf5132ad8d348ef1d8fade23e1bae46bfbd431392f3741bd6744776e4fad2751d)
(br 241
(pk 7 21 0x23d434ada695add32acde9250dcc7d41df81e4aedc0372e47c8c67cfc124afc76ba1c96caa0687eee07fa8d61f5741ecf175d30fcdec29f67c96fd976b97811c2be78ec9adb9f93f5ac65c934eb5f)
(br 248
(pk 6 24 0x33fbffdeeb1392f24d74dd28f08eafe11af6c48eab3db62c8a70610906dec2554a7deb976e7ba746474ccf6f5b6fca6cb823c1a095646f72aa512bb76b12ad)
(br 255
(pk 6 17 0xc9edb64f0f3b87e22258f27e082e0faac9e1f8cb2bd4fa478faedc17afe1cdad564648eafb0a32b49f6546a5dafc39025b79ec276ecac632ff1dfe7e3a2aa5b5c3b8f6f)
(br 52
(pk 1 0 0x8f)
(br 59
(pk 6 26 0x2ac5d3edfbdd1e0fc303e2aece65f890496453facfb5d8464a7219ca3e9bea85715623be64f85cab9f9f24b478ce5c7555af832d6118e40911ad12bde462567b2bb763)
(br 45
(pk 7 18 0x6173e7d1e07d519d6ba3aefe76e01b74baaabdcacb87225557a3233d1af93e67dfb212745757d74edcab86be68e9392bd05fad73d87e777aae93aca76ec62f1db784fe187e4fbf57f2add31b73f57c6b6f1afd49f8291af99db9f43debdc2ad)
(br 38
(pk 3 3 0x1b6cf4fcaa9fe5)
(br 24
(pk 6 22 0x19e6b478477bdfb0a7e2fdaf0a5f88d7cc536f30acf3bc3bdbf8d66f9a57408efc9cb1a0c32bf2c83586adb7de3bd8465959e27f7f3e835e4bf61a7e8232cf654796aeb1a51569d)
(br 188
(pk 4 7 0x4a5a1741742bb7de4d)
(pk 9 29 0x3eaf3432e89ffbea93c56bdb2f24b95853b71651e55615be512688e3255918643e99e2319bf5d94dee4a8276e8f6b023d567cfc3e86db5d741ec20688d23479db872ab0d09795ed0c2ae86db75a697b9bc94591947a7e36c4b3e4d06ab7c470e4a1c8c046db653eaeca69fa46f725413b747b593de408edb0cd52aeb886edb9f47bd574119eb3fdfc11bb71f7ae9347779791667d348ce5196acfc139bf24e53787291aacbbbc5be23139bedc513ef1199d04cd088cdef71904effef0cc8c36daeba4b09035231b6958686132c91eaeefbe6359fe171f4de33a3954725d0474f9319cf1141fde6f7b9283d051ec267aacfc6bcb8f7781ba38571c8d68f918577df7ce3444a26559349fc2987f6c59194fc09aa4d6b8db9f33cc956238bcdd2698394fa1b916fd941727e78d66413eaba534c32fbddb9f78db5788e37e55d5f3193b767e727de196d8fc6b23fef3b1544995fa8f558975c3f2861f5ac5c277491997a9777826d77db9ed8de01b7e48d05d6d1daefd6548eba558fa269fb5d7f0faba18794beaa7ecb823dcf4bbdeebe61cb09bc9f9191b7db8c9773cedc226f0fa41e791646cadb247972fdddea3df1e255f9fcedd2a828eb5836e0d05fa91d75947d6bafe3de44abd47ad63))))))))))))))))))))))))))
(br 90
(br 113
(pk 8 24 0x2d46504e2cf61a35d5f64d5fa49bcab5d9ae2d05f09bc65d40f4d1acaeb903efdf75ed1d231dbfe7fa4929bd682e66fb2688a2d0607aad72bf6173017d72ad6e9c6bad19bf4ceb95f94cde3f12c8a9e714fc4417545a3b6507e6f33afd25e207fb9cc5c1fc188a068b1f4e22fe0dad54bc3a8d64b5f7eb2ae609afa70584b056d4592da78d1788a6999c1f3e904887ec71da8669e0d54d3e15fa9)
(br 117
(pk 8 30 0x818b69375bfa5a6f2567253174875e2d85ceae60ba6e5b39fdb4e4d134abb95ac14695e3edd896b5aa3b2be0c81aed3c173dc3ea9caac754f2ffa455cdc9a7fd7a35761e07894a60a6a91bc56a831dfc88d6f5103b5592d3728adf7482edf5e3f9bc49a36f249e527fbecb50369d764fb9858a4831a0b5ab1ce63eb0a064c4b222d8af3e9693af17b928b9ee768d169318e4c8afc133eafd351623498fe61e1148c1ebd45d527c4eee28b55efd1da54de22bf0794c9a7faa8a5f20bfbc3b4ebb3207867b5a54394cea4b8eb5e3235b99d27574d6c1788ac8766c8caf3b246de2d9f8a706413a8ef08b5053cc2ab8f)
(br 118
(pk 7 23 0x13f84766f34f57579acb4c70097a36fd1dbc5960c55df2021515b1e4c8c9354837331c3e41fba992390c9193e0956d42f0b5d9f37e8b13c53c22df73fd3e6f0f0ee06b23930e2d522d8f)
(br 101
(pk 5 18 0x1ae6105c3948fa65777c8fdf6735b51506af322f35d2cea269f)
(br 100
(pk 7 24 0xc24aa478e03141dc8e488f918fc7537cc7e84de5320d3e9ae750f03d0e07c56704f0f670d4f713dde081e5e2543d04de0d73cd3aae91ae59e8a6f11c4a69d3a6b31d42925cfb86989dff989dce428e6fa9c5d0321dfa4b40d1e530135dfaed1ab5)
(pk 9 32 0x3ed0427d7bfe225a4919cb7de28ea2389ea66f0e61e3f011de222c2fb6973e95a710feef14fcee92226fbf1841e1ffb9bc7d112f106bc0f8ac738b4ef1f91f7eec2825337e52bc3f8f07e82f969de27528bf56d25afd1e2f27a913caf43b99ac8ab411e46459f1d7e4448a8ff44836f058dfe261ef95ea4533ec867c87e3ab98558e4a41c3ae5a703f06494a3c45e23de4c8cf13e802eb84cc48c471be2567d72cd69c3f29fb9ee451e143255f29c11f41fb78b4bc4f03e2a4b3b08f75322ad3de7c4445f750949bdd486e2d2988bd141f7179d584021f56c533d71734e25dce341ef21a9c8749e9b96c031e1eb7c83d22e7b858eca18fd1a6b41b1cff26d78894bc516b539a479ebb33d6aabb9d6394d86f74abe543579ad24cf2235c15b47d418cec71da54a69199b851eee491512341bba0ad35c3cf18a34e41d733c963bc506919cc7f3299231fb083df22d8f066820f252d99d3f66bc53b145cf10a8a3b1d0e11cb55eb6b4eea452287df82bb982c2b808727fc507faee22f4b4561f771de46bb73a73614a9c5f28f07871178abf29fd833222d0f29979919b14ef03))))))
(br 50
(br 190
(pk 0 0 0x0)
(br 110
(pk 1 0 0x83)
(br 226
(pk 7 28 0x5d169256abd825d7add9ea7d2be1c52ee7a955eabdba09af247ae873b84f1ba87deb04c7891a1d5f0fd1ecf9f8b33cac6f7ba9925074ebf81867bb051a12fcc835cf45a4d8372ee350fd7a6bc7afd162b81cf93d8cf6174a29978156f5543878aa447f259a4228b118a3061bf840f4d)
(pk 9 29 0x6799e1f6f4526944233efca0bcb7e297f9f3eaa0f4a93fd2673e8e99150853affb0f71d9bd57749dee9ebdf552dfca112b2df37c4b8fcf93ca73db18f526aa7b57ba4dec627093f0619eaff3e5d83555d26fc2bb0b956670781083606e97ba699f26af5f78df7ccf6abbed5e770b956c64a5099dac55097ab195677147295d9bc46fe1c04cfb2e2b1e17a92a18364d4d210b7bef35a1e7c2514f653b1a3576224f2999cab8b09ad2a84c7725d7f522e787e712784576fb6175854de4577748dfba67e5229d8bb6f7b92ad56915ec2e9156537657b848b6eb0fc52945cf906aed1d4ec92e80629dc9ef58f0cfeb0e41b8e4632e2457be4944b2a1d6d3ba2e7c5b095daf9bdd4ad59ebd388685d4a65af7147293bb46abb5df686e4ac28eabcf3d1ffa37abe47d651beaf5b4112bfd4e7cd122be25eecabd635ab99495dc031e09530de7d658b9fba5da0d4f033f3629dee9bc5b5dbe4974dce28b0ffae5d7a28e8729d5e9d1d36f017e6ef9ce3f928548b371a1c2b281b3edc6f8449becf71f5ea1cbaef3e1be4aaf93b0dc37ca3825236567b3957cdb82412bb0afee1f7e6bd2749f77cd46898a3fde53906a7c932ef641a6b43a371c1))))
(br 190
(pk 0 0 0x0)
(br 66
(br 194
(pk 7 28 0x8dd7ab3cb7fef27464158a3b438662e28aacee556f1fd2ac6672527c2f33eebdcde4b26cd25634cfc64f235ec87aa749bcc8e748e9426ab3567392d4c6f05a287c08df943c656391ba8a2b5651a12ef92c098b9e119526847ac9e1f865dd5ee9013ea1d8cce4ad66acde838f27d54cee9ba4051e12f545288bc9ef78b)
(br 64
(pk 8 22 0x17aa0c5282c03758fa96339d9d41b112638ca969348253a74b522e36489f729487325a02aaf75b5e2209dd3c2ef792192f1dcfa634d0bc3ead2533e8e49015580f177b03c23852a9192528f704abf5d71dd042aaa67879561d163e924119d49b8c76f7c27b05cbc91aaf2896743af0606c663c0a9293a7726eb89d33895154a5a813b9355c2dd75585a5e644b3097c792ac27b55c64ee3e8ac1b7bb1ca65a11935899a166bc186b97a983c9d5cb569baae0b17a1eb4c2ab9da46c609e1f5258895754c2112f3b99a7661c62bf8dd)
(br 84
(pk 8 23 0x2d187dc46e9943d8d6d1bf85055f48cb445e224b7d3af503dec0ba08ed3761f70d95e5a5586fd5112f186a80a3d159725c57565ea4eafaa763975147bd68ecce1f646221f6a8bb5e8a9548c3ce903eebd8f6ff2bd1e3b4a8df2f636399105234798b28b88bef3cca225ac70afca2fee9e0dfaf1d81f9e9600c14a9a32bc06b1d2368c49ea77bab48215cf07cfe2ec8cec9563f4c0ec48174c44a67d6303cbc28cab3829dbe2b452842106c1e04cd1531c21beb7de28dbf45b75948b54ee4ae13394c8b8caa761c56c7d220ecdf2758f3c0f2f324c2acaf2ace2bd78dd3b64bf7f25b3df6c705c195f1a8b)
(br 156
(pk 5 22 0x13fc5ae8f678bee99bcebd57d33b1c574dce2fbca255a55f6d1a7f94e4b)
(br 184
(pk 8 22 0x8d2d639782d5e6b9794dd27d448eeb1ca1e850e5d63a1d949e1b16a74ba93142d2b126b9fc13e201255843c5e923fb3994b50e7607e3268b1fe551fe162d71ebddf31ba43b8955dc51d9cbc5ae2beea1c017f98e31b7899d0e91bae29741f0dcba3f3ef181e5a5e4c6386f8aea81f8c9ab2c2a73214568fe0f75b28ed8c44f6ba5befcd2c00e14b01e91fd8f50f29eb8485644469f5821dc930e30fbe219416730988550eef96942c65e3386c9e35036ab)
(pk 8 39 0x17097b93c443f3db1bc4272491e7a6a115533c3faf789dd8ee99c2694af638660aaa5cdb824874a1725c03052c0febcdb93d8c971e5c8658e4a0263a7b18679d3eee8952c991aa3f5d160fdd9a7d50e2b17a4b19f99b77db46a6f2a77668ce94444f500dd46b3c1ef725cfce46078fc229e31caac95648cec10da26bc78fa48ebe11a2d7a7f85e5131415a211e118545f63bbd167e6aca3625319a476ef506ad108cff325d288fe55a6ef527a6968d1a2203d9c772aaf9be0148d0e952daceaf888b9040450a5234fb8560d27e63b4974ccef7d1c327d12ba794d1dc8973c824a45166bba42a8f04bed1e920487f767c8d3a3a5af05d63ed6c8de2aac73f3247eecf30913c55607a98a60f7c89d48c4636fd14e3c08bc1f6746a2ca36fc37))))))
(br 161
(pk 8 26 0xbb15ff0a87eaa777d977d51e4a093788a2608fea5d32df22ff9bc4b770a87fee1f2a396f1c8b54037f512aebd2117112a084c78ee5b67aa8462855eb249826337de4b3393dd23b2512ca2b47e12d53ea71d55613a343859efd55c48353894e928b63e31cdecf73d96c2a6f4796beac65592a56018b1056b4e222b4588e2752eb8cf5b74bf5d61f7fc2a67557a92a06d6917dd95d64c7639a506ffab79eac755d37669b349f0f9bc5637c2b1d9233e0de843ec9dd8f09aaeec1bc460893dcb646e28354dee9ef8e01538bbefae5d2b83e5baa2d8de24ee2b7487d6df5117ea1f7ba54545b6394e3ce9b835291fd94566b8f2ea29d9ee92f6250ae32a87df5413bbdd57722d292ac2bf56387)
(pk 9 25 0x8a6689be5f7ae4a7493d86dae652b0bfa62b85e3e63bb9eab57d07ea8cd0d9bd598a517ba2c561fcf916f7755ebef3f33d4df75ada772513f28d7c65e133b809d9545ef57b2a82b3e6f7a9cc24055784513b87d55eaa68704bd574a65b1e14723a65751beabfb82a22af8df2d0f81b3341a28e76cfbcaefa54989506b0a6774948aeaf8cf160271d7033cd257aba6bf9bc8ed7dae3de53aa2cfbbb2e6b29608e694e0237d6d74825eede135a5345b584c942ba2cf6f715c237b0bdd567ab1c381b3abe5a34587c24a4e6b692ad4a725b18a38ce573de78d1c924abe16fdc5584f7772eaac945d4ace457492e8e5d45097a8fa6fe695fd70eb7f3147299293027dd435ea3df28a0283494ceefa2d950e009299c27350f9e7aeb80d94894ab2e1684f953cfc1)))))))))
(br 186
(br 152
(br 133
(pk 6 23 0x2fc77d3b48c79c263318ada8e6572d4fa712875e17e780b24c20465e100d723ea7e92c4db35a3576ed0fa1c9e53)
(br 161
(pk 8 29 0x2ba7caff74de4abeb3568cc6bfa8ae09ae0519e30f99c4ddbdac6bca7a97d56487a454df68de25339fe2c817d5cc6f0ebf4744a273ada9b3db1a293c4f76ae8bb3e736f0912e362cb846f247f5346b4545b454d8135c35cb79b069ad3ed1cf62fbb55f13eb70acb058e672369f22ad4a09ff8b4966d542bee13c5f76b15b5eee23792ba61f1f56d554d854fb4d433129b555b58e155adb148b704ba046f1f453a66dda4f0ae78cdcf5d20a5556512a7bdcdb01eb049d89575ae06d766dda8a4f1bc1b0276f583e7615658f)
(br 165
(br 121
(pk 6 14 0x66d7ad678052bfe251228bfe9a7ae9cc70ae53d55eaba4d535d555f359aea6b92bf2bd85a685ff5c92faa28ae128f8d0af4d5bda32a547df8a6028a96b4e62ed26e3)
(br 109
(pk 8 29 0x288de8f7cbf456efbfe37c41c1ab1c822b3e7fdac9a57eac738118abd437fc1d50717ce2512d9ec5739d4c9ff73d51f373357f146b22afdfa9fa6a527392c0a37cdeafcd2da48beed4f9d8bb8b945b76b2aa3be4a5853e0517cf6b6bdd3737abea835b7afda7b53ef2484b64d0aa9cb3d51bc5f2ef8ec04949f26aa3617b9bd5f5e8760ebc5df69c544d5e8bed69ba8855ab4dd5ef15525af40aa8dff00c04d61e92aed5f5caff37286f5db36d495df6218b9f465f935db1422dd8a80d48ed58df4dd5e054f9bc4a79cd5cd5e2f91ce5f1fb6a6b524d2995cbcbf68c9763b4e2f99756f155cea738d624e29262cf76a2e32da3462a28a96380a83bbe2517ef451256f3d8976ce985d397a4896080312258a12cfbd5a74dd5eaba2b193eeaffe6ad)
(pk 9 36 0x4a3ef90973aa8e9f80b575c9970d526b2596319b937bb78b1daeffd502826be1e8feefafd72090d85f7ac24d5b5fa73ba4f3d9217eae1210f8fe5f7cb373c6f534fcef99732f9e5f82499baedae14cbe2f2d879cd2d4934e6f2debf3be1d0f49f9fc2fa89a7aa5fb211ff501f5a97d9ca0b78c5ad4363a6e0bcbeb5afab06fb9d179350d97c3d0296c9a534dda70bfea095a9fabe7ce6c782fa3eae760f9b7e50bc82cddcf5ea515f8eca8dbc5b1a02cdc7f1a75b54055f89c617dfa0548af1da6a5ee9633dcdb61a8cc62aca5ad1954db67aecff5215e49358e178579f38bc63c4b04cfcb0bc0a6fda13568673b2d26b1b0afd87558a05f1f77c79d769a98afca196a94757236dc4d5ae41b6b2acfc2be39abcd357a72f1484b1b3ce2b969c2b046b55f5457b)))
(br 194
(pk 0 0 0x0)
(br 121
(pk 6 23 0x3dc1557c55d63fd7943ca2b94ce2738edaf7ef20add83562096b810087c0ac6ca40eb6484bfdbd58cad2876b1fbc304f737cbeba99b9e6b5b47d55)
(br 163
(pk 8 34 0x11407dd247934237c5f4ff6adf41a8726b34e73787349b5126b3a8256deaef94d7d048c28d6db4691b9a754dc9ab7cf625ff478dfeab46da49fc57dd2fd68eff935df12b6ed52190a905b34de9073d83a951b3596ddf090aa28af1804874fa51fddf453de78a4c61209d3b5c975db35ea8da5748acfb8a45153a9ecd6ce10e9da1bbe6b013abdc6fa29ec2b3f08a0528485f9f7abbf846ba52d77c4b0e03d62bfa2c969ddf05bad1b1fda3abe6f074561536c053e7bca05f01769c54a49b6decf0ab2a29f437fba48056bfe150b40bfec29f8ce943d76d7bbe12895315c7d479255e39d68acb6effa9eef6711eb3e4ac79e00a516ffe28b6255bd612fb9ad43014d4a4de2fa7f2dd)
(pk 8 30 0xd717a34a3d6a5b7344db0f67dbca1f68474fc24732f73cf8a3b3cf64b6723b553399651ed1e55e8d2deab8ac735b028be1dc7dd2ebb718f62885ed39d99a69fedf20d40ae746da3ba3f84ba43bc61f1532ddb14ed339678ec568aaf63bf42a4a91c26e810b62a6dbfe2b789ced7493da86c7df0835bd8e2fb19d5577cabc6f9f7a2730563d26eb56e987c16520394318e72f0b3983502dd556ac158f1cea48fefba43e02cbd639c39ee8aa471e73abc41602cf09f7)))))))
(br 160
(br 101
(pk 9 26 0x1122714af57e91b5b28a48be55baca56d279231575fc9e2448dc448fd488ece676e52553c81d97ef1f16c9180910507a258ac48a66a0722d5b2896eae4f54f17e6c8a38f6d787e6b96c0fd2e5255894894be55e303e5aaacfbd449703d9a892584775fa8549aaaeda715469b48c94960b7d8742aedae755c5b732d43eabadaafe2f9cd2b5eed5d1ce3f01651db78925b7db1c53893cc4a729029ccab768beb687f8ef705f1f6368c57f6562defd18bb6c1c0fe50d43f0bfee4d8aa363d47c5f95151f2a55f292fb45c72dbac7b9edcbe0ea6cc7ab994f39efae4d32b1e28a4c7ed1f27dda9734f24ca1f6694bd8e61f9489e313667509bd258c2a0fcaa53b03e2afbd6fa83ad59a3f9ce4aad8db29d449495ca4e98999789b4a739757a73bfe9f857296c9f4b9230d89654fbc1ea5624aa89360a26eefb8b6ca6b81d2fb792affc53d499369e48d2a2fb779224d96c47dc7c6140a44e24d43777f07d89db668fe7385495ca4b923f7331ce6f65312d895ee931b1102179da6627528882b97490f9b65d4fc777)
(br 185
(pk 9 33 0x26e29151b36d36efadb2bac1b3130a6160a50ec0ea0b2815dfba521fcf8ca1d46d6d0fc8beeefca86862a37da77d564a97c6152a9b3a82aa25b77c7fcefdc3b05ba5d4f2497ddc6167cab27bb45f289585e896bf8cc0ab6dd0adcca2d5e155e622f948563f27b3d05941b75c784a76333b87eeb4a88ec905bc09c2836514ab649f2e52c12dbacde5d258d9366f904ccab17fd468f2c131b2e874a736d8ed916c157a19a57b43f27f3c83243f9b65f22c780ea5f51234bdf12db5d66ffb08a7656fb0749b158edd3490db958da5279565d12eb05489f7ea77c960891ced9ec1ddf09749883a8d2b7c9e55a0fba84454128abf816e857757ad5b5cecc505df5b497029b6af7dad416521f9d18f12a79073c2583da1bfb276b3d51c5f02c92acd9124aa47ea2afdc82d922eb2dade57)
(br 199
(br 87
(pk 7 24 0xf76ef0917cdb13950cce614b681d8385741c4b97a372a41ff94207d6d445bfd03fb27f5e9ce3117a3d7a81d8e3fb6427be0d44ac1b692a06b95d23faf4a128bfeba8f17874f93e8f63f1eb2b2316cc724f6deeb)
(pk 9 33 0x221177d2894ecc2e38351be135100ac719d4f63d888ed566312a0936cb1d5e8a8f2d914ec513a858164bd3892361b36c22be536ed99be28f12ab80d2077fc4bdfba4ae58e8be47d62771b64a6324a715fcdbb52fbac2fe51bd5650846462492988fe243d55d375d65178be77052541e6ec529ca13b3fecabd57f77c5ed59447f36d3717cab2d8771e91badb38e3b8fc17d2cce86e7b7ed0df26c5f2af1cc43665254d5e7aa1a4dd00d3b4106c7f76ba5ab68eff9b6ee34e509dc532c6c7ccda296d577897a46eb4dc6781d7fddb68d06e91328ed25d2ab2e8fc8a24efecfbcf8764a753b65387a6849d06d94db28998ca76558353298874249d26929ec6645074ef854dc8b04b6eb19fa3953352bb26c95d8c47cfc8cac559ea55b2d3563a0826293fb29522626c88a51425b614c66c269a12feae215c7bac6781448ef3427139d233b08e5126d4db15df290daeffb2e8e8f2035e2abf68245e8f7a97c35e7ebca73a8abc70954605268bed9f700a5f6bbb4cd8ac77735c397b1f))
(pk 9 35 0x7ccb769bd72e904828b97b8289bb4829a76d6883673bc43f3f92e1986a94a26584bb43fd91be769bc3e7d77ccf35edaf5092536eb96313951edea6dc973792a9572052f07174a4bdd2bbed9130fc9e952edb58ec7afa70ac3ef5678483d26c60d5d44ea2a4bbeb69d4dfd6284ed353ba476ac51e946c2bca53bb40a2fad4bcd7af07fb23e8fe3dd563e46e6e578adff74956d5a6e1f9b26eda2ecde7becca4a6da6e4b8351fc9ad776b64ab8f1de460e73b6546ddafb25ba5d47a379e1dec9ef238a2d4508bc8f7fd4af47a6ef12523fbec748df6e946c79d6af51267a070939db28f15ae41abd43e0fe46050effe1df7d6c6726fff46c8b94ab19ee8975cb70448ce6820512afeca57f7387dbc0fb5fd107497c9b6d5c178b2c09836d6bb4e7a81a6ba5d23768b715367fcf56f1174a6cd0815df4a02958af13eecac702dda0359ef140ecb6bb2a28acb94bb22ad9eba22761fca904cbee46c2bcb749b769a14a4792f7c3eadaafed1c5ee960ef53dfbf727b9ee94ea0a17aacf5eb0d7b538faae9ea5e1fb3c4ad965678fa1f8f5dade02899bc058d8df25b2029f44b19f))))
(br 180
(br 161
(br 114
(pk 6 20 0x1049f6f1cf3cd1b3fec28bb8151a9f8724d523d8edb14a1cabce8933cb5547eb5df748f3a6cde0e87c0affaa83e5ac112ed68ecac71cc7ecff73d8f69bf5)
(pk 9 32 0x3cc95d73aca827a8ae0836f16ba6c9f4f58e1f898158bf4db26ea95488f5aa9e76a846f0ac7e548f3148eb6a36f515a4a540dc9d611d37df125754568cd759c5a7d70fc226f16bba3dd68374db2ee79d65a2d826f924f879d71f7e620c98718aa80609561c417ec6dff10f9ade4dc8bbe5a9b104992d964b906efacf837b2e4d1aefb1ca5361f9f43b2e3c4997679c59a8d36decc71ef4382bb71852bad73ba3ce26dbd4c51072e66c1fcf13d76f3eca1f93ddac67b0161bbef0d45a8721e29d9250e7b76aa83a7de4c4f5889cbdccc883845249e12f736ddabbaa67158aeb69cc63ea3f91b7ea0739e2813040804235f337fcc2988fbbe759d891c7d5f07dbc8db2d44f7410e8eedb24c503ac5684cef8ec0c784192a43f7abde1d3a410249bb49ebaf167a4aaada3f9dc1aa3c7a8ac7cee8f9b77d891b8c9b875a2497bbad959e6da34fccce6643911bcec6ba84c4778cd9514630e87d95ea11dd23be20e7b4906af74dad1a307f8cf6b4de2b33bbe3b06a3a2f79b31fa26f24fe79c433923bb6c8b9093f1e4f87f0eeb514d))
(br 155
(pk 8 23 0x105ea7b71e705a54828d819246c3e62cb4aaec487e01ed00f899a51ef813241bbd1e444944987e4131ed143967c9f1fd1b096716bf6f618c6d4c46e7c92ee2f1fc05127b0fca646c08ee665f09f231b6f0cddb8c220f9dd20ef97fdfa4fc7aae2f26cf24c5258be45ed3db1a093e6c022f9d89ef5478e6f547abf5c5e0b13cc719df57ccc75a7e9d3d855ea0db2deebd19c5318cd14f6cb059bdee24121a8ed1a5da0fca1fb81541d354f8ec16eb68dea125f27e6d69360ee12f5a1bf48af67c3f3be9e06b6ce9363b0211512f54c9e9439563759ecde62fbbf)
(br 165
(br 177
(pk 7 29 0xcbafc158a5117debd10bceea11355dee7cdb55f3f74a705f76771ea342f0517b3f9e6d87467f5c776392179dd8dee5f0f86ef7748e81ca6f17e9b6aba3d8c3e92a48f5d2937b1893dcee29ab9351477c68f38b5e1c22ddaaf67baa8eeaab68af74ca771f0bdbca59e7b47b1f68ee2f4781)
(br 217
(pk 9 23 0x5b42f0125d5705facd793f659249c68d6baec4cdb095a5dcf168553c8f658a0ffa82b7e17d577e9ce39f185f7754778aedae6d98e485f469b65a4d295788f68e7f73d53c0222485fa5b14532dd18d1d658dea5a5d2f808bc549f893b5147ea95f1593f5a05297e89889bbc3b9317d5f1e4d116ee79df479dd8371f1dd1ede04fd551cdf24a59eaf823b8db8a1db77ba6fcba725a287d1a055b456bb678e3daf44158f41090afd4db13ab80685f01a6f92cf69d76055b44ca551d1fce99ed18314bb501a9abf795edd29cbb1e9db1a57f3a17c7cbaa486e4bf52a8553568eabbd74e2aaef6f88bbeeed78828e8932f11a49eae55f7de0692cd1deeab92d1b85055c4efec481c3e1ee3abc62bbc4dca6debcf8538cee4f7de2c96b3e6d92ebb0175c7e79624a78127eb4b90d9ae4f88ae5fa9fbf33efcb8365a5f9db6ba83b0ad1968297f762fdf9837a7ba1467d897e82524f01abd20dc87cde4fd88b57f575531f189cd)
(pk 8 24 0x96d3cfa4bc4ee2b9c4be267fdeced2d6569d8e26773427b8a7ffd4d74f04ae735f391e76811270a3deb37e124f68e2a7a89fbb1e2b2927a4849ed8d03910084686e9b1e530bff2bebf87abaeb4ee988bc5ee2ba484bfe2b32f29edea0f7185ee25f1d114686afe26e99ce17c35285760ab1d14258e3c9eb44f6218f167c45ee524f093db19dd3412f5279ec9e89a2a3e290a79f4f47e7f7af4e899c7f4ab349f3fef8f64f097abef3b6e40a26d7f2bf97c12509edd5)))
(br 48
(pk 6 17 0xaddad3cfb34ed92538999a9e57c072ebdb92696974055f6566eb80ec926fa93e95668f8b5ecedc64987)
(pk 9 31 0x1da67814fc566f02bef669480ec792d3755cde52331229f522bb8568a1f924925d3c81d1f74330fdb433495b61c91decb7b42a3c92e03596538160abb36c12055737abce239a7948242b8b25d20aa48cddb6d13ddced286073c9f870b952240412565f15e26e97ca36cb149f10722a36457739b3c0341d6d441c1add0cecd62f65a57915881551d433f4b41f9f81d571896f6747b5316a74950159f5f41c7eba4dbaf96e694374bf5420ab9c459fca2346484827de1c120647b51dc1eaeae498556a710e5ee6d9eb1407b5ef70e49b17b4bb94af0515fdaf668c153a5967a82b157fed3c7ad79b6717b8b4589eb5f4f4f83d4fdd2be7b818b9a27a36ba06b5f3d8cc8d23e018a955a87d713a2992e87298db1a83519872538f21e84b079da34b530e2b110757492b5572fbea7b2f9ae27ae63a4bb2ec6b9a17e340ad7c62315cc74b4454d0aefd90dc0b3718998354a930be1c8f28d29c664b84f35c43e6fd76a34a4b784e92cb4772fa3497fb07b0e51c62870f74e03aa67104b052983e75e3d38fd9ff5a1cb4ec534126bf9aba0d541ce7199a11565284c4974a8a3bb45f26e7e3)))))
(br 161
(pk 8 25 0x16c8a7765cd87eca55771e9c446e9f7da13559ec5f22b6c3e5db3dcc016db2c572b336d3bec5f9209eba0bb59e3bdd2ac3f3d8eedb6f116edea5deba8655becf6731bc2afb7ac906a8d198beb437c8a3e1ea5c2b450fc389e014d8f6fa09ad55fc2a3797cf68a3ea20ff1852de9b4d5542a49f563209356f2637dd4515804de44c69e378f9ec497d05499b67311318887e8b0e1fc716c129282230ef976b3d75949e346fded63b4e752684c484ca3745a13365d5cf4c4629759e1fa6d55bcf926fb49eee36cfb8af607c4b3cf6fb15f7)
(br 165
(br 143
(pk 7 17 0x3b525d3c667a4774df99e566f3b5dc533e29f51dcde1536d722f117118c89dd24e38e49bb15188bf557b6288d50fb935299b89f36d96b927e3d69d575fa924cdc2a2b6312158c7218db522492f97714488d7373a1d75b4714ffd45a5eab)
(pk 9 29 0x14e4bd64abe9b898d64492b405ca29abb1e7c9fac93e9bbe7dc7717ee4db2b2c4047f6ac4cdb520357e154dd72bb63bdebc9f169363b5c5fef856ba26af6ba094eda27f762bcf2b23d4beba51133f70763cf93f36ccf72225d2b2ac49ff2efaa79eaf61214fbe445dd9e67ed346d709935ed29e487a13f155cd700d3f35b8b1c22cf5a847fe8281cb64fee403347da9bdd2e890f6bb89a9e546f603147127e4bc58eab8be7b08bb9564fd913c9f1aeeafc049f156d7c93fcf1bbf64ab0917c26ee76ae911dd9ede2ebba92b86f5a2fae5762b5f8bb41c542205eacf77cbcf7010cb3e2afd4fd0399e96c055f745f5b4ab09292e979ec23b276006a683425373a8be6b41049137ba6efa7f8c0bd4dd38a7cab4d5ea27e5a5f7cbb974ad7e3796b568d5b5fa1d14a786b2f29dfa924f077dc2fac8538c493703bd365152b3148af73b329694a6e6f31874db7a9ddee447b7e96c52de15451df6d5))
(pk 9 31 0x3ec551b237239ead6b43e3fecbf41149d97b87ede4f84ada7e365694aeabcbe2b0d644a43f38bdcdb4fdff2dabdf6a6094ff1934099f48bb99d0e16f4abfbfefd3e59d3e25ae098a4f15c45da769be7bf70ce8b67db6a0e450905bf5f24f7a8df3d88b18a821b2c66d63a8c5353e22ed2acf6f5638347b03fae75029363003f7199add35b57c751bed0afaefe140f53e24e26da4827a65d7776854ab65278db8a7a9115811b70e0f8df6acc41b39aea3633278066b293db4700b7b19367e07e7ddad763d9248deb6221f2f80140b3aa3313594827f6bea8605bbeed937956f517c6dafa4f9312c7723e726b7c4fae4eb3f3fede026cb6c5f81cd9883826256c6b34ed7922720e9bbc5f2d9886a3157cf59f0d9b2f5278be7b2b04abcde6becb389e5a262ba28f9f609b29fbf21c0529d1a5b6bc9133887b13219dc9e2b1ec7cf5223f9458f6d08b3e52924fdc87e09ea9a2b5f8fe41ca416f789cd6d3b7640b0150dff15bc56aab84ebcaf1eab2737b96c493eb6b12793e3eb1c56bf5d2f8261c04ad80c1438a9ed8df79e0b7ffb2c615014394cec3eaebb42a7b48ec6beab20217d6979eabaafe710fb2d5))))))
(br 194
(br 156
(br 176
(pk 9 25 0xb349399258854a3743f468bed615d49b61246d3c2fc6cf2cdb314b6f53d67c51774fc74b58d774f1327dd7dda24cfe7d41cba0a6cb3ff49f917b5d355ca6cb4f87cdb7ad99f3ae534a7e515be1f88b679eafba4bc9c1503b46f3d44b6cb1fcdbb3748bca53e6394638fc16ca6da7dda52124f3b888b7668b5481c2a525b17bed6662abee2983dcf02fb53722e5b1dee71653ba7c2712f529870c8778c518736cf61f09452d6bccf4f2bd662e76f5977914f77b17c258e34e646d8b4e57a9cba8dcf9745e0aa2bb7ac0d8f93d3f549ff50f0548d85ea49b8a9ee2f5645e7ecb619ee2f9faf51789c9bbd4c385f27f742ac3b90b4d729f2f2afa41c1b1be4f67e14c38bd544eb91bf069459c7b3bb6c1ebf5157217325d03610d41cceeec6522f41a7bed117b53c41b14ee2f2227c8a6e6ef028f23bbc65592782f152b851222182bd30ccd20a8ae3d438fe676b9b)
(br 181
(pk 6 30 0x1743e7b6508bcfc5f469f781b93d02bb5862cedfac83d9f65a3dea11939c568b658e02015335bddd20f1de15)
(br 192
(pk 6 18 0x4d99c2a4b2744514035d0f21b1574a361f478fcc435cba13d853051185e2e670549d864b00f343d65)
(br 248
(pk 0 0 0x0)
(br 159
(pk 4 7 0x26f0bb2479da1cc59ef765)
(br 157
(pk 3 5 0xcae8bd151ee9)
(br 206
(pk 6 26 0x875e92d83707cbce74693b60bf0e1d27cfc9f8acd8350b7371b0a61fbe57ee40eabfd0bec9fe6e561b2d853384633)
(pk 9 34 0x50c1f478edc2afbb276d4ca126dd22b2223604eef30a9d0bea8d9531e89b1786c56fd0a82c3d8713a238065f48d06f9ec377d25af6d3ea65e5fa768be453d06a3bc4de142e2f3daf5b6220ea637c430377213d50c1a554e6e9bf54c45d2b905b3c3d275b3aca5526c7727a5d2f3982dee8b5523957ef2a9dcec9dca0ab899a5722c1a1f9ee290e9d99ce727ab9c6f515854db13cda2bb943e9936573de6e717fdfa1d8587f0e0afd817870fcfe175432869ecda0d36c76fb43a6e3f9362e7305e509450fdead99f1dc8ddd278108777cad9278089c0e9487e7b5d2e7a1213d9b15276be05c9eee520b17ce21f9ec24e64dc57aa1c7c27af5450f5ab6d374e1c9efb0f857a477294f9c415021f2e89059b6ca1fbd4e64f8f9f8e908e1f4522004cc23e14a766b0d3e9276cdb5eda6d4c1f877e8fb6f7de93e1a8ef21c431ef7e88b3c164e46c7a5edcb288c15c3ba55917ce92f40a1c3f3b50c5f6364fe6c9f8f08ded87ba98473ba7eb945c28a6766d985c61ee683d17c39d24f5f286ba1fbed9a030699a27642fbcc802877b854bd019d2773f7defd76b2d1e2253cac35b))))))))
(br 176
(br 165
(br 143
(pk 8 19 0x3dcbff45fdca75d9b6057689d5d6d113f49aa6e473c172992713b4bd769b66bf708e9cf7fd5a84a6ebb558a4fc224f18158bea157dd26aecaf56355813258eaf38b28beed7ab1b3cf91d83a2bd2a26db46be92a6a37c4c3d3b57b14c62e2aeaf935931cfc6d9572195eaafd06d3568c6f87ac778815db373280b55daa40b92e22d3e33de054fbb4be1583a1353ea497177)
(br 119
(pk 6 20 0x551de430a9d33f4927a0d57d7763ac9b9e8155651131be6e4ddace90a912ea6e7e91145ac1e6f9729223430ee273f5201a5e564a79d07a9e7b)
(pk 9 29 0x3b82e1edaf55eedca5d2708f9e9562fdd655e956bb788cbdb24ca1b24f3a15bcf683bf40a2622ee9bcf822d6de48650e29b60574a36ff9bdb33f17a9fa4374b653712b79daa1be7dcd73e32c4926b5209c55b224520514bbbdcbc8af613e0b75768e7eea502956259fba1117719014bd7dac817179ee2996e935434fc9f272ef6989bca73c8a9e453b42e53a364aac9562fa6e2ab684af4de1ec61882fb154727aab975af560d9ab152f4d462d1aa355d353a215090f7ea48d714274f38888271c45153588849d8d63bf71ab2f32b79c557086b6a838ef2e9b0706d8e9a8493c76fd0bc564709a65157b979569f17d24253f1eee9e5628d13298c8e9a9c4de17e3056da4f7ea2d788a4e1d2e91bcaed40e46828decbce8acbbe7a5ee360e486d615c8886ed7370d735114f329e702b740d32be453c6a468c15e2afeaf8fa0dba6296b5eb0701a3ce5e158fefd29c445f146b1af2bf56cfd2535abe0358dd360e10d72229f86a143dabd1fdfa90cb64fe2a838bcbb94fd27d394dc0eba6fd6f7a24e76e3bbd5)))
(br 159
(pk 9 29 0x9dd1daa17a8cca7e92bfdcbaeb7307b150bd7ec8a63fb64151fc6c33945ec51f76d30596c7c678aee95eedf76c8a25f2ecdf5b4f712052ac12baf9638698ace6d9171cdeedb02c248b74ab2633e861f17fd67c5e8a1ba51a197a3eafe2cb4e630fe38a2a72ec5135b5ea056474a0fbb5a399d88ce4ae9b561f28c6ea97a7b46d357a9f67d3a2313a2f539d52d91b1f33d458dbc6f1bdd3aa4f6cbddd6319f5e8c56caa792f5286557183f5136f280b7bbd1785f57b4642fc72ef0bf4e5ab2aa96d8f1a2f814051217aaca74f8bbda124c2ffb063db145f1ed9562605551f0153c3f22f4e2a7d593aa434dca2cabeba61f0b9b61f8bed3a34a71327b1df6139e0147a2efbae98f985ce2d38983f5389e1655aae3228cf4de2b2dd32a527bec0b1b19f77d4ca12f56fb3197dae74569f39dec525cea3b62df4db1c636d3ad56d29cedaa651f833978fd3eb32faec0a06ffb8ace62ed3ada7b77cad4985fe922bad375987ef95aa509abd8e0bc60149897a9eeab87)
(pk 9 37 0x1da289ff9457a2d62f1464706df64fa993f8e1dbd47794e83b198ddf22deb3c9a5ca0b0efef914ac9a66e46c5f8721fa60597910ad7b2382b8aefb8956b7c2b5eb39f3ee4d03b3f0883aefba68748ed660dc957bfa45eb18ff54ccaf9ffb563594c7c27f5b33282e17918a9f9494d41cf526ab9c465eed5dd1aebc19b58ec3fd20bd8ad91957ca6734a05277a9769e7767abcd6fd17bddd2d5bad0e520d87cfe2285f24f47f44c3db484ba9e17d5cfd1f2ad9476c70a77afd6793c247ff722ec949947f6607fb4ebc1b19ad8276c8aeaaafbbef74a22877eb78248a4ff4cc1b8bde28d949bc3ed9658242df2ca1dde648badac15ee8fc9e5596a0bc9a2b649ec2b2c6466eb6b927b17ddabe84eed2acf6326f6d925dc4d35d53659d3f3e8a26c8e2e9dabbe223bcf19a49e976e4e25db5d98cfd67dd7c6bc78a2af77d427507c63b7fd0e7710efbb92e48375a2512cda11de10c4e4dde67abd1d8ac5f94b35d6150e6694ab26adf2ea984a47f41fd78a6b3f7166baaf7e8ece2334b3f04b288b18bdbc51e92d8a85e1782ee9dd959efb554fdfb6d31)))
(br 180
(br 165
(br 143
(pk 8 33 0x1861ebb88b4720ef15530d1fe889fbbc863e6153d19ab1c538502e333cc4458eca835ceab8a6476591edb32b7aed3e1df7727ea9b8ae29044acaa5f192966a7eeeb6c905ac7cfd489157198f4dd5ed198e253ebb7fd7a926dc513f95f6da34fcdb26aa387a9aa6ed1c9eb1dff02aaecd45f7195bdeec631e5229f2f0c81eb0aeeab92f18bcdb7bb884f45cf4551ecf3a6442415615ce7b97a0d18a2b2fde3588e08ea44deda8f3b82a577245ab91b4577ff4f1634931bbb3c241ebc62de8af55f34ab979ce6f2f72c8e36c9a4be27564a73f17)
(br 101
(pk 8 23 0xe897a3bc9342a9bba67b76b47ee7fc13fdbbd5462f96bdaf55b42f65e98f735ba32dd638ecf78c37994d6e73de865ef554602a48dfe879c76d18dea594f79b8de1e9a89c5637db52576ae5ebd4484e9e3b49aeda71929ceff3e769e4bac671494fa58f6db68e539131437fa913dcbb6d04c8e4f45294d58deb5efb66b4d210c4e5f7ba6b443d08cca2a0d45b4d62fd2e49a9f9581d11cca7792eca60e9bca471b9314ff340751b2b7e96ca49aa18093d60dd94889e36f35754376de856157aadad1bd13782f97bd49e85dda6db193d494e5744ea1aede8de97a440d18c3a3ce5bc777)
(br 94
(pk 8 25 0x651585d51d370f477af5d81417d953f525e479323c48243c1131927778bfea728f55ced713c49825256afb6bbc705d1ac50c543528a126b0a8ee4d9a37e5aec52220bea66994bc5617db45a9d115a364f4769ab9ef44e0a87934defd16d7e935f91393d09cadcfea6513d2faf0c5cfee1039de5ee922afd3f32860d2fd507285df2b17bdfc152b02475ac86e5f02a56bb65b3543ca0561bb105f7acbe888f6231cade3ef1ecfcaa6990dcbec327acb76db5dc2f057dcdefd18fa8a6aefbc04d639c9cfb71fff1f2e704febff478911d2f479bc891f9651cd7a8f9bcf466af454bc06b3d068cb153bc89edc898c7a19425b075345b06a796531fa633df72f7f49abbff69961e913b648f7cfe2dd)
(pk 9 34 0x17bba41d83729117b93dd373a23c7b1427928d0291e248af6623bb784c9fb213451909158473dbfe11e463aaf5d84745ba474abc76ea34bb6a92d1dcec6aaf0be47096c92e7ac529cc607a7b655e2ba287bce8a7c73d8237524e22ca299015e3371763b762a3fea617877dc2655c9d168f0f4974ddee8ba71eb2439c89eaaf1102aaefb657d64558e3f3d38afb555d2eee583d488f5149ef97db4926f70c91e4c54bbfa61de83dbb4fddc25c545b11c15d97428a7769d1612c469faf4ee051eb13298b477ca3d4e68560aadaff9bc1e8f19cd024ae96db0a12f2f8445eaf099e237b6d24a28e957c62a25bc6e9167e2f7c49653a3acb631e926da31ade959b6d78b90f446c734a451c5f1776825d5feea36e74abe50564bb91e924856dff2ae1e46caf93b2178affa17bd11acae28efea520aa2877932fd197765135bd4961ebb9eb1a4926789864d24a559358be689e07dd41a4d120abd515b2e74881))))
(br 167
(br 151
(pk 9 35 0x998ce7cd1da2bc5b4c9e9e33ee75948845cc2e499102be55709e327a66fa936697fc3beb172eb26cabb450f5d355ceb7365959dcf47ecba3f0484ee9cd969e120ec66f39b6993d148931d9dc3f5dbedd7b20fcbe1bc15d61fa293c9adb36402f0f34994e39e37d93c5c3b66bf6ee928bd10bbadf211dd315ebdad7a48e9096d67875da9f8c8f9320b8bb3e3d0ae4e28577746814198a7667be5b67cd5c5f08f688aed33d17ceef52bd90fce6887a668b81e82fab2d375e8c9ce2f866e8902b892bfb19e44a6f555c3f1dbf6e76c5c614c3d26b6aedda6d917ec25b29e09748a76d0fca767bd44f0d20e8cad58ebc540acbbdff4fdd326245dcd29da30b82e284fb477b698be196169f3ed99c2bfcb1dd0696685ca7130afee282216249f9e63530fca1e51d29f5704815b6633a69e2f82dd67f0b52b60dcce3fbac9a9a937d8262aaeba0e8be13ed63650ffc4ed6f049da5ddd1fdd374a072b63650fccd986473b8ce912e999fd64d26cb5d87e2f8263f15dd632e965a7ebcf9658145f5ab9873935a8be9b911cc4df3144fdf6bb25a7d7af98aee116f87)
(br 141
(pk 5 13 0x7b5ba6224f748cdd0b89a7eeb3a4550e77)
(br 179
(pk 6 16 0x1502c2a9acd28551c909bce7c659cf8b64fc2af7b34ffde3b22dee1d878febb3bc382a577a5db5a86e9)
(pk 9 30 0x45873d0ffe6303abd0f09153bb65d2286afe5b7ba7f66560a825ef4303cec7f137a61db7916d933c3a07719ccee03c57ec8baf31a47118234680daa67b199c9ebc4b62f7a3a27badc1a318aa988d59a6b341d81c37d9f4955038b30eae9cef4e72ef489bdceee995a88abd9aaa7d5e05878bce66d9ddb215a2e0d3f3fbc5d5b1fc760f334bd3eaf379dce7d659825f5a2f2dff08f4ba6a2159445467aa64d6b054a8e49cb05e7c0beb159cd457653749de1c17a581d4fc2a6f054b77bb20289bc5ff3d8be6f5da7fd4bbaa5ed0c33749a17b67a45ea3442b666daa9217fd9e6b50def16459adce0abb80950f658c56bca1b997b0e369c8e1f1b2a83c11175a8abec8b4f057accf46f3f69a4740e1d57f2075a8a8233bcacaff8ce882387ab6484922de7dca7e5db188bd415cbe9844ed1539e97a7f3b4db05854a28357490ae53f8b177965392da70bba6055772c238c85c4d3f1de56c650c3a487ef1a16cb18985490ba623df16c509e72427b78aa92d8fac4b31914927ba690c4c2ebbcd3be8d9256d729a2f7aea385111bbe5e5d3086b44b7d36659823bac2abb3a62f8b2b2cea3bfe4d6b17656928b873bc5))))
(br 210
(pk 6 22 0xf91781f8549e29dd43acdb4e36299dbacd9fd1cdfa163654d44f7b91bdfaa1a1d377b93dce1e03eb66fd74cd6eb3794aea9bef2682ddf07e76ab9ceb945c7a2a7e77)
(br 169
(br 141
(pk 3 2 0xb6d6738f)
(br 143
(pk 5 17 0x154902d489aaa9135e93d40e1517cdde11c578dd6737b9ce4545fa87e77)
(br 101
(pk 3 3 0x198b133bc5)
(br 157
(pk 8 31 0x507236b5d905e8d80ee31e854c6cbcfd96393c2575038124fd4c60a32f65142cb9229425e7445f1ed94e4f5a84b187e5345815dfe92b1e892d3493d2f2f48b1527c5638eda83931c71915210fd1a2e95b2e8b9929dda268da0f15b9e996069b68b3c414a0e45284de6e81551dcee78f391b67e19166a5d306eb78e78bbe7b66797cba2fb5816a4e916d4a6a9bba66b01a1ed9312048be168d9bcb9d81c66b3c66a345ba67177c2f81ca427197503af4a58ed440f6a529b9b69e0980dbad1a6a8d0927a0729658145ff519fda8acb19ecd36c471d94e026b5d8579d638be9f0741189015e882c053e15f529ce0dd7a2f71a7ecc785b0b490fcf681da3bd4cfd96f0545b1f8da79f74db0ca3c5cc6f62dcd26f291335853c67b4f2f76490e5)
(pk 8 25 0x6685e8d93f855d82b246439e3c14f628e527a8b33d16e98bdbdacf1bd05634c6f3c54f4734a673abefd0eefca81cfd051856b17ddb1e4f81448a115cec90703a151740ebb028d625da06914664e48f46fbe22b5bd133d5e9ce8e85f8f13940e057efde35a7cef45892050863bdfa2f9ef64efea3651e907135c85477b0ad78cacf55b0d714de15c9ba051269fd90bb5aecdb29769ec6525ee4f45746919b24171fb0a7b096324fa8a2ee6c9de23d3e335e847d9ef9b3fa278d62e0bcfbb4257246b15ee565b5da194e5df678be125b279ddea47b5ae81)))))
(pk 8 34 0x4d58bad6b75d3278e9a7e55ebf4f60a7239d16217ffdfafbcbb4377c37e5b375942021e599fcfb6301a7b27ad594ca3f9203d4c4a6e236f6fd2ccbeae1662b8dd27617a37e2054c6bd78a7cdb17e57b9bcf751242fd75a475357aae73c385e6f468beaa9ba49aca47393f53d5558e2c6f2e99b998d663b18dabbefd650b00848e6f5eb1359cdee6ef57b1a9c6ca274f582d3f07ac8e0d3d6a7fa9b8c6e4533b7ff64ee125ee6f6212ff887b3eb7a9d146ce70a2968d87e2f013a26f7bec9cceea6af77dfa8b5cad996da1d899785c90ba6f441a4572d9c49e6f5e9b6bb4f80d290bfec121eba63291f877e2b69b3ea31af31e1ce677530145c791e513ec48db053653cdcf7f55427eaafe875d2b45)))))
(pk 8 25 0x2df2d8ef06a1a62bba59b382c6fbeba43b9f81f1a8a127b06fbaa2052235a7e9e43a86a58613b6c92379f41ef97eacd560799c085e4389015987dd2cf35b29bcc4564f3da2fb9433a15f4796328dd2ad24cb0ef51961fa4558f988f5939633e1995570fba524abf709d3c7b33ba16b1553cc63d8b362ac8d1fe9f37c56fb5106aeb1151f36c644516f31598150d56c7d136026f1da8ad14f98ab2ce5762b0f26c02de4f63678168b66873167ed))))
(br 114
(br 156
(br 165
(pk 8 34 0x78a91e74d55955923b24a5df6cea6d85da301a714a89d57475218e68a1ddcc877871e92a560237c792c0f40aa728f55ce202afb51d85679c2b2731fc8fa92f125dd23f1c47b78542ef70fe5baf014a8ed743e27121bd48cad5973cf63bec925355a89c2a712beee022b43a57d4ba43c95511b26be55e3619020fa3c9c932a47e116a25b637b894e4f9561e89d8e1f0b92ce28faf0a61f3cf657)
(pk 9 38 0x647384782bbf749732b53e23dbe1c15f12ea5abe04a344c99e8fe045d1217758ee64095152b7e484e29bb541de1df6c3d39a433aa8ae5765413fa7d93f1e27c2014cb88eff2156251fb25d479bc1b7dea1988ec050f9e13d984e621eb08fc0b501648fb756aa9d5e2ee1f32af9765477c22d87399bdb24b2ac2e9f59e502c2e2bb470f948ec0b87759c5f2b7d72aafd6559b3d2b8e0c9396bd83ac0e9defb1e3bcd5f6c36e9b397ce67aaf5265a332d546b4e559ef40ed90bad0abf5f271599bc973d92d743f13e301612b4ff4d584b62b59a3c962dd4b3ce2ebf5004870ba596e538fe322b976482d54a57a0d6debdba3fbb824042a3e02b9d8e2be49ce8d92c16d939e515fd90b94855597481473b0f1b7fd547eb451125dc16c70f8af89288c8fe6a8e7fbed82ca7075d2c7875a2b87e07eb4a296aa760ffac77f967adf5cbf4f6b3f7))
(br 160
(pk 9 28 0x1e40a5e1e94e50ad7dc3b123f9443e73aab652450aeb46ef9d83aef9423f96eb50fbbb640d26d571cf71f83f53b3e7c2977c600d9b47fa8a62adff2f00db21dc7e514dff7b8f21fba416777a94e5aec85c9e9a386e1dd53ff95291ebbf63fe96087387ce64ad58fe5efd5782ca167a36efbd5d282fb2b83eca5aec956bac62f9501a94e6d9fe713c9570a5a8494cea0a5085e767d82f1c965585d539b1fd1b0f9372aca0d43d288797ba0a369540e25ca052d8fa3b254ef0fe3b37c16ed8f7ca91d051ef51de9550875057bbd5b2244d9d92af9cff055c87a69d2b3cf8c292a0a53825433ef53d8fac7df12bec753b2d9766c82574abd58f3c543b8ab1a3db2274d928ec15d38ae527132eb23d1b4a9ce81c7d1de3f87cb5f57b87eff857df7db643b1202c16793e77ca27e3cee32823308eb67af59375408b663e93db561f0140b7cbadfbee02a4e7b298cc87ca67b270916c5602eb46c9d77c77b3dd2abc78df32b3d75552432f66337c0bf73df6424bacaa67fdd1013b023327f05f749394a6b50f8fe132af5b3)
(br 180
(br 165
(pk 8 27 0xeecad3dd2daeec73882e4e5b82a9a9dd5f1e69fed92ee7477f123c7d1a6dcf95931927b19634d58c33f6c1ed7a978abe8d0a9ac9715c63538b98d1ae257cafbb94ef19f36d24f9637b2ee381511abe8d53936c64a1273182d5092e8bb6d67abeab84b470fbfe2b14c7cf9ed8e08efb26363525b15c2aafbbbbe6b139ee5e4b87cb7158a7173df1c63be828baf72f4b24abe1ebed94e1746aae3f376ce9d59f6c8a63cdb24942ff9ce1f13bbe0358e2b075b22435fb84b1d571789c976ca49b6f6b429822d3dd88aeafe034e8bc42e2b49029b68d3c52d8e3b0a8916997dcbcef94d5dfa2d53017aca9c62925d3e326da35dc1229af19159892eafe151fc4f1f0e1dc3e5f6bd4bc59ed94914a9a3c775f5c40a4b5a9ef0edb5c11390e97f5)
(pk 9 31 0x4f941bad47e1f479f77253a59f79ec703b945e7b8599c76951ed4c65f2f56338bf7656ab4567452a3b0b8ae534861e9b63271638b42c0baafd7b9fa2446e37b3f4bc16e3654b4fdd33c7167dd8f7ad991e2d89d43cafd0bbef3ce0fdeefd6c8143e2b9c4e6ba0ec7f1ef5f132bf5dc1a3c6aab47e6d848bce2f76791f0efd33ae5483bc79385d2b5e35976d4ba2a484bbfaf567acd0e02e3468ce24733acdd350d2b1b0d4e2fd36ca63f896d67fd6d4924538dee36c48b8a14386f2965d2ca3a0a3cada539de7c5b5982a678bb59ddb214ebfdc8d9596bd58c0dc0fca9ceff9d35ca54ded9fd57cf3848e095d2bf78d8ae5a2e6e87c2e325a2bba67b4b8f39723b81acf0296a1ce76b2ed9b12863fb3c2dde9ddef24c6a61ed9999e77957ebfe297b1aedb94af9fa33653cec65a7edb45667fb9ecaff5d1caf358feeb74dd25b2dcdb39ce67146dff21cc854b4577a8ac3e276cc7c1))
(pk 8 32 0x8d8c99eb58b4fa2ead5bf6ac6192b29c1178fe3b2884d44a366b7fce8b1c1075d31fca2d1a90ad7adaaa272a8fd12b549357f25ad194e0356d555257e38701b1ac357e809454b192e155aaafa98cac82e207a2405df7caae7578aa9ec567113b3ee8bc713d56a2f2f64327d485eb75377cdb49771ec259e666c559245cb7648221d483550d54f66b0abfe2b6ac25e0aac4eba7163179dca79b6cdc8b4a5045b51d5728abc38fe716caf452b47d75e386b74c11f0fc1f63b3))))
(br 98
(br 160
(br 157
(pk 7 21 0xeaedf4bf5ee2bbab61f13bf3bbeced905e6db56ce0210a3a8dae5d31e27e5614c47f4a92b062b2944b9f3aaf999d6fa844ae37a9be17a55ab19298e967e363bdd27287c53d924cf816ab01093b16c9d5be6db65f3942eb0d95b63cd8e9fe28e08dd44a5e74a69b2c44ec18df011fc47)
(br 185
(pk 6 20 0x836caa99478fe92fb26a070f9754ddd9e4f07d1b50777d73ea48e3fc12e9cdb2238765641bf53a07c5516d92ad1f9447a6d4d951b5ca7d16b6eb)
(br 199
(pk 8 30 0x19aaaeee938806824b5309fd45eb945bbecf9b16b9a5d8e8ba23a75b22f03dcd1fbf451d8e66cfa5128f8959b4fa698fec37c3f0629ad867299456a132b469b9c44dff63adad90587efb77d9e1f07e64fa3a97aeeb6a071d24e4d1f59c9d2858e57f2f41a496d9e33729fe9a96d8e0b179dd03e3250f9d98c96653b8b511ada0196cce4b9a8318a0d94769dbafb2fa17ae027aaee4ea366694ce7106eafe4ee50bceee9956c7f250fd3757a08aefb67b67dc3573e763fa48aef55b47d4a9b6832508ed97d84d6cd9f75512138ed9ad96bada82668f9eaa104a6b1aa951ad8a7955626e4ebff756d091fc943f4aa0c2f3b33)
(pk 8 29 0x73a0b1a5254fb62ce4ddbeaa00cc4db6ac567739b1b5cea3bd5256ca2d4c4a82736c9dc9e32fb4aa3dae3e7eaea744f88ddf46d160193b9a07d4c4d95eb2865d198f13ebaa6d7479796adf6a0fea4d678679b824eae5fa048f8cbf5ae8f39c9bd2c60f93d9ec6831b27f64df0fa7abff54cc9b194793a12d983107ff478f3a5536d5b3d243ed927c48cdae32c676478068b46d7a8327ab95b3a33ac2bed056c4db1cdd5491fddf275d23ea2dfaeb2f18ca8061f1dcec643b39a6e0b3b8facd1f92a668f6c867ec77824de798d0655aea6d3cb79425554d8fa4d97a9ae4b68da2db2ef88e27))))
(br 156
(pk 8 33 0x11b4f8053ebd06cd775368f77d68ec26f1e862d3a8068624a19787692de4dbbbbad36c7f6b9ce9202fb4382c3f27d0c24e66becfb83a84adba0b326f8b53ed700c96931a2e8cb7cd233d2a33b159389e15a773cbac77b8fe1f8cfcbfe1be6cd61bea137f5be018de00edf9f01671eb2424e68f0ab751deb8c8f83f3a8f0aa1a0d6787a0d5f38c1b93a369b389d137bef749ce1faf51e1557c0662b61391b1f2dd983203eb27c4ffbb36eb193a274cb3c4eb33787c03ca004befaaacd2744dd3a1f9ce6212d9f72840335a4adf330bd0ed939b3c56b31387e4f46b1ba61f13e27d4ab49339b6323395)
(br 176
(pk 9 28 0x9f27d258e322b0124ad269f554e687631fca62f3d43d6baecbbee04d9e7d41dd25a242bcf17a6ec64f195a531fdeeaa4f8cf1be993c2a0246ee44fc864e287d3c848750e6eef81fcce537bae54df301a6937299a441ace9ba360dbbe10adf247b962054a50e26b99f4dc5e4f630359a4c4b5db19d728d6b3eda7ef66c1e904fac7748fe5beb576328e94eda552431535b182c3f29a86730f969d882bec3727d768d0f4db2d50a50ea24e21f82556325327b196ec832f50faf5f22b085fa674d26b5ca845e1433e96cd7d9b40e6717bf5ee3fadf483a6ebb13bbe3b0aaf53bde9484cd824da665ef04c71acf75082663a6d9b72ad657b72090994946b3c9e12f59b378109ab905cdd043bf786e1f47c7aa4c11315eb686cf468fff60495d7a777b82d25f7b23d66d95ae777b9ef0587d373889e1c1389aa1be548ee6db21f5307d37469d57a5273139dc4d12cea1bab26dd94f767898344167336f767cba3f07eca02654d378fe872e939a3c167be43eb97ed99be26aeacced83a1f98c5e3ac16c9ac035afd2533)
(br 157
(pk 8 29 0xf55b7b942e9178feff89c74ce9a83f7dd63fba572a1a088e5d12f93a2f9dfa41130f9487e08d6a1dea1276d169f47ffc3f6ee9bfe6b5af924246a76cbb723faaa6911d892d945d2e45aba978d238938eb2742264e9662d1c8d410e56b8eaa8c9b6129a412bb3e2352c5b7d4d0aff4ce25b645e1f87a7aad2e6342f4d388c9b69a75de2a119e6287ff8e9cd3111a07259d30fc3ee909745944b8b4e9ee63276f1d811ad6c87e76d3e877a8fd530496caa635bef66a351b6c9db45be77e9d177ca141334a2da0ba8df)
(br 202
(pk 5 17 0xcafd47ae9ceef9db7ceaf9428b7deaa8d21f34761fa5)
(br 118
(pk 3 3 0xf5276341)
(br 180
(br 204
(pk 5 14 0x13be60a36a181d620fc460d4477ea2c3d62c4787642aaca4d)
(br 163
(pk 8 28 0x12f511d4b1352ca6cad72425b588c795f5f6d970aa1b91d15c7a6da69094f3366e0b1ac243e7459e6dbf5375aadaa8d36924c133e09f704d0dcaec6be97d1504629bdd5e4eeb041f348bf9ca1b9d948faf9f39471ad8936e82a3ed8941aa1cfa349f50afabb3176c0d4a15a334a146d4abcdb38bdd3e2767b2ada76c4d7fc49ce1c118239cd0f72641f2edee155e8c93bf5f3a36d71358a2d5f67)
(pk 9 32 0x54615ca5f71e3f83531d643e25c91364f94931a8b7eae4463b0a5d69b0fbf43f27a5b0a7421fc96b11e4e1e3a6d8caa827ba1fabe487ea0a86b93faab2c738ad45ecf19d97e8b573a2d92f968c46b6b1ce2cf2e95c5e7dfee5d33362d1fa1cf7531d3d7eccd09b4fcd6396e3db4d35242b91199ff63e62f4387e8dbf45a2b1d0594e304ed6878b5511c0b49dff3131d4c7f3a2f7490ae277b857933648572fd11a1c9ba97ce1f9b3f643c58cc7554a38d61ffcd28447279a409c78ab88ef1654967cddd26fdc718d4387ed99f0179a4b497e9f7ee8b398b4a17e82def7449f6c796725304f1e095aabed99f7ce9a5d0e68ed8f43cc691aaecbb7d6b989428b67054d647a6dd32777c164db3ba45c939d9370e7bb3c3f4793f2a68d68e935852e57a73cd972c4b49fd96f)))
(pk 6 24 0x3f2d94d557ca7ab578fee921c48ae2b7598e3ce70bdcc041632c3c17d8ca35939ce0bba8d43a0cf9ab290fce77482c76530915bacfa26cbd5e4dc90afa8ff4f))))))))
(br 90
(br 218
(pk 9 27 0x2489c370ba0cff5d80ec1acc3f0f80a0a54c95612eb1e5161f483e8895ac04c2c38242e4eefbecab6be3523d66c29fe3ebbeafa0d69727506494d77ccb496d709ca62f1abbe4f3fd6f956954d106f63dcaa1c0463ad00d63fa22e7a283ca5ea54c9842534c2ff1dfbecf1ad665aaa8d0596eef9fe4b4787e559570aec9c872d5e9ce2700d7d947f359feefc107daa2302ba1c5cb7751e43f6792e7f85b2ab3059fecd30fcab167ef0611bda482e65df86e6bfd83b241d054a6c580bade1b98536646b2b0f92b042577726f95feecba492c5c9295a736e78e3ada25ad0ecbc3f2932ee69b5aaec21ed71d245bd7b2e7368c4825662f45aa7f81336774b84b878b2aa6cf89537c37cca4aaabefb5d846b961250df4d538ea3afb9062f453dcd90e236351729b4b1e5cc120fd9062b5e9bf944d6c2808ecb46f8bd8d6cc753e87deb20a3e7c9f418b57fef)
(br 86
(pk 7 26 0x149925dee714d275d3a34ff28b215d9f7947269ad5f1be679ee2c37e54bb69c7e69d6e2608e9b6517abc73d3789db23eaf9b21359455f611be2e47aacd70bc184e4b9fe3e9bdff36c9ceef809455fb9)
(pk 9 32 0xb08ddc2e4a1fa86c2944531628e877deb32d3be3bc460b7df9acf3fdf68739c7d3594506b300d1682026f1389f21c0be167e6c9f828f614a2aa57de1075993d06a4fc18cadf04a88061552a0e1451ce700c056fa1b9ec64a2d6294f9d62cf222c328b046cf27135d8f651c97ff6ca539c52a20184e176b1560432ea0464f8449cd279bd1eb7c96fd288bc7d534e8234585cabaf88e1dc534e9ad66fb4177c4e6f4d96b3d85326f8cd55296b9456787bf876d5f751d446020189dc2a1df79acc366eb4d2828b1db4b9082a0b938ecde7b758a6aa3c8f55af4efa2c3f3789cc8528b4127a083b79db2fbd3bbf99d1ec9e177580c4a8b66026b57c01c183bc27fbeddf041df79acde8759a0a2d143eb7c04df12e6983b0552876b65b406321d9be2761dd6fbcd608388c04deaf8edc19862f216720cd706ddf9e42aa4b96e52772adaf3e7b5f59ccf325a9a5850ede42323c89d95366f76e41fd8ca679a617aeda7cdf1e4a39574f2a06f4a5114b588ed39c4caf9bef1be28ec71fc236100d3eaf87c05947695b90cf9b26e1d665a75521f89c37f09a78a197b144472f9c692c9e260cc5b59569f4d)))
(br 218
(br 184
(pk 8 26 0x9c5e2fa6775df3209ae3576b5788b75d280abe410d8cb05897d018a65412d3c958a717bd46546458b2f7aa091b1789cae773bf1e12a36fa558a5ae1c3bbfee9a8c8f26670aa2f79c37d050e8ac2819b12aa641d941abbe55aec4e1574b5c9736eb41a3f8ef2d6fe12a6fcd89c95da6834c544319b0a8eca27e8b7699be3bc9b938a5acfa45a546f9a393f4c3b89d36b68ae64bea539ccee912fd95557841d6ee113a08fe5a872edb42f6b1473c4dc5fa974490dc989bbab53982d541b7a2827169deeaf4a098d29e7c299b59a093650fdf0dbe57824bb15ea8f3880a1e6c33663ecd6947d5beb3012d825dcf09dbcf8467fbbd5164a7f94f3f59)
(br 94
(pk 8 22 0x15e130f49c59e6b1fcd9612705fdd1a45b343ca847744c2ecd311f34a8af6c6fefcd238423c70824ac79d1aaa559bef779ac8a126b77d0e3bc9dae7619a784eeda6cd7c2bf713c517b650e74fd576520da6e5d123f808777eb8a5d3afa3c3f36289564dc7c58acf4d2187ca41aa6e458fc77d92e949c5ee3bb33bfacc5d76379c48b5eef09d37aebb38dd6c9d317027ba53aeb36c849b22e715d9e49bc209df362eda359a6940129bad97bb08b6df1fc273ebbeca7be7a1c17b699e5a5beed9492e1be57a52d32ed5ddfefe2436e2e0fb2af725d18d794b45ae65f34b8e3af1461baab3ae2c3cc6c10bdeaa7)
(br 176
(pk 7 19 0x5be1f1de270fef989dd6877aad4a43eb6adf18d9ba4766359bc1b843043108d6131897b698f6c6f557ec8fae9415a2424e1ffe453365d19bd0995e2f9e4187f33b28794b7f3d59749566f08b551c3f748e64f1a2dcaf9e6ecdf75)
(pk 9 39 0x4f16e3d963949ec2efd06d5946a1cca1edfb9c59eead701a0189d6894f27e68d0594894367b38b3dee122423e73bfe5109b650e8a0b297b87f2bbf956f15501b30362b093898cd2b68b4fac22696698561357aeba4eeea13ca7444e6f8bbeb384aab50e6b2fa944b1a0fcb34bae761ad550e021211ba87c3ca5151a1cd6d188ddfc2a02aa9a43e124e6c13cafd47a6d5e8d67ab24dfa876f67361288df5bea71ae5a439365ff7a53175a3c7d67b085cacec88d4afbdb28f2dd9e735e806b7d064e02613155e9c4bbb30bbe025ead310f8fec6b7dd21be231ddc5d63ef839a44d1e3296bacd8763f22aeaa8fe67633b9c5e2fd4da536987d1e1fc38ca8767b1aa50f90eeed5bace62f7de3faf405499365364b3675cd962ba0be78b4ae4dd64e20fc46eb35e3c7d3dc08e356be10e5a9b77d5f69d5975a59a7834d63210c4b474423186e6fe673ef76c6fadf11808fad73ac10e2b3617d8426b474c70e3bcd71fada235dabe558df8b))))
(br 54
(pk 0 0 0x0)
(br 156
(pk 5 14 0x1b4d25b6682f9a61092d9ef75be57d2ac2b7c6dc4f3e57cc4215befbc03beb38034e944fcca7)
(br 202
(pk 8 31 0xe91d92a6395ea2f4796dd61f754cada4b417a9dfcbc331e17531854e8fe4d0ec4bd49582650e9ce67022744efdecbef4d26b4389e1f5d290bc7e4d5a1beb5f38ef47bd49e5208396dd45a9afbdd2019db5be7399cd63f92d049db32ad1a16a6a9c835f184cea71616a0ba60e8fe6727534e88ece730a7779acf7b35f79db084fcdf3b655f612fb16efa342e954a04b1a28bcc98588b7b2fb0ce6877093b6327bec2bf77a92d9e2f2adb4c5b3a70640c1439adf7a35d6af9695623)
(br 204
(pk 6 23 0x777cd4dee37c94970b8986fbae17bbdf79a78225eb3ef6f678fa611a3d344b3c2947d625f3cd309a4e64636f906be02316b)
(pk 9 30 0x6c5f7b35df57cd6553588c3ed9176559a86e171f6ed39569a49424ef8a8ae6df38fe745fa7394d1e3a2533588c778d795626359a450d28475f76c37db712ada3eabe95092af79c9a734c69f5d367c118624dbb9befb77db2821f27d54fa3f36b26b34e55d4ba8d8acd601811ff6c9fe9071f5056faf41b7de875073f376c9a1f35abeb60fa54c2a6fbc04d7d626c4676c778fed915c1d46dd2b7df7af47d011be537596cd601bec63cda6990ca361f74a29ce02ef8068f17a693f31856cfd2f43a087dd2a637ceab7ecc4f89f4bff358edc387c2133d31a8ca988c4576e54c28a4db30127ebe3b7b23eb79cec3589faf1797926a360db19dd0e33364de9d664b2a1f1f9ecbf43f4789b34b7812b34766b2d88ccbe9c48448497bf2aedaf4be674e547d1d96d1ac39e4a979c7de6d07041c1bf2b0e619a487be896be4d3c9a7fbd9a63dcba95d0bb67fbbe1f6699bdf7af4edcfcc6f93403b32714ddfce6e9358fe1f3f3149d8df1f49b613c82d0404deaf9dfc2b9967a1c53ee0839f7bce713ec2c836620dd3c906be013b614d1f69ab34f136ecc2324e611f9568d8b)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3.result
