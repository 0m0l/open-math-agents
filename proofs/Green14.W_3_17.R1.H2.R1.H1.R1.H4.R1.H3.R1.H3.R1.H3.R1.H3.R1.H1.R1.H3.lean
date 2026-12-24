import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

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

private def cellTable : Nat := 0x4001f60008a7f9fd800579fc7ee000db00026800109f87de001b27d9f580077c000b4f9be50002a800804003ecf7bdc7c1ed3e2f61f47ae0019c7a9e93f2f41fa79e00187000853caf240039a00170789e1800479e077cf1bbd000a380063400154edbb4771d93baec1e675e000a90010f8008a9d474e00012749d1800891d073e002190010439ae61ce72e00022729c9800129c871e000fc719c5800759c470e001ce709c13aae04001dcdfb7d000cf800661bc6ee0013e6e9b937adc4002b60008f000e2800511b46ccdab646d9b18002bc00346000f66b9ad35ed61b06acdbb54759a98005fc0009e001f4699a58008340002e0001b0000880088c00434cfb3c6819d342ce1a266e0002700002332cc19a65cd1b2d000ed32aca1a464e001bc649918002419063cd3b1d000ac8001dc00248c5b15000d6312c418c61cc6b0d0009c8001cc0008e001fb0001f302c01825fcc1afc6117d8003297c5ee000c45e9798002f400118bbaed000b52eaba1785ccc2ae5000c2800269705be00165000d080078400390b5ad5000338000ac00428b3acd000312cab2400080b1ac45a1612d2b016c57cb6abc5b95d8002d400292000c8569592b6ac400262001c70002b2aaaa15654e0007a5495180046c00348a7a9c5414d2aea615c52cb8a946a14980081c003fca3a8d000fc28aa24003da0002850941286a0400072000304f93d27e9e40037c9da75000a6800709384de001aa4d9352729a40019899a6500051800444003ca000504b92d25e964002e495a544c129262944000fa001ba499258005892448e0016f000702429012247c93a3d0004b80038c002a88da3447119800294003048ba2c4611580063c0014c89a25000608002b11043c88a1c4510d23a864001ce00132429098003b4000420000c419058007a90440e0001d00110800829003fe0000f000051fa7e40044c7d9f50010b1f27c0fe3de002043d8f52027a1023ce001fd000161e2780f23be001363b8ed20e764001c8759d4420e98001e40021c739cd0008b1ca7240016c719c43a0e18005f4002806f9bd000328006d8dc36e000190001b800078d835c6c9ad0000a800020d434e00213000011a2684004586799d0011419a660d232c6a995000e5192644000d06398c368c58003a0c430c6e9850004e8006c400092001e82f8bd8001d0bc2ec5f974300b98002e4002f45b96c2e0b51825a0e02cc85964520b18006bc003c6001f30001d15a560ae2ae001dc2a8a98001c0a829c5794d0007c14a524002c200088288a114650400106001742789d8006009c26e0007f000ea8007489825c4c92d000638001789424c4a925000ca1224809a23c4f91d00061800264002d845914230898002fc001644390c2208511a4240027a001a620881800658801fe00093000dc8006d07c1ec3e8f5000a90f23c07e1de0019b000d40ea3a400314398e500043800508701bc388dc1d86d800344001d4358d5000670d2344002ce0006f000e880083c00000318c5000120c2304004202f8bd0001e0ba2e06416e001d90001a0b22c05a15c328ad000c90aa2a06614c338a41b051106284002d2000f1000e08004884c12e000841284909a2404e11e000df000588004d400100218841104108a200460fe001570006b07a1e4000d60006c0e839800278380de0012f001018000b8340ce000330010e062184003dc1785c0c82d8001482c0ac1a8550002e052144003101384c0d8250761203e08e00095000508007c4003cc0f83d0002c03a0e02006c10835000bb0320c40032200178058158003481404c0b8250005d8003cc000c2000440380d01e0601002e0014a02809800354002b80380c020050220202200c278042c001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x2010000300000000000000000000000000000000, 0x6d735c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010100340000000000000000000000000000000, 0x2069421c04000000000000000000000000000000) ∧
    ClosedState 279 (0x40010100300040000000000000000000000000000, 0x2069421c44000000000000000000000000000000) :=
⟨(br 135
(br 155
(br 126
(br 109
(br 152
(pk 7 21 0xe70ce3f0dc567ee7cff2d90b2ee1e70773fcb480ee7ccb85c67b34ab9096c08bb573df6c7b09d99aac131f17605641601f168a3eb945d68d1b78c88cccb4fb8b6598c80d1c011d058051f1f8f456a3b1873cd8dbf7f21d43c4ceae12b80da4b671d951f89)
(br 173
(pk 9 24 0x23d95b0fc739ecd8d52726f2c04cdc9e63024ac73825174e5d99ae282f12bf90f4267ea7a0717a7bce458495db60af9cb3f52b424798eba6cbbbd02174256ccdc1fa9d9dff775c332c9013bbffce7c2bb61eecd5a04b1a4e2b5b97a020906416baff53c429ffc1569e2c60c93b592e4b61ef95931a0af69cae33265e81ffd5271a955967a59d0293c1e8fc13ce419b22de4ce863ea0bff8e8cbf25550c56754d8075b1655dce13c60cbabb3a2cd194a3fcbbf7ac2ede86cbba86a76ce5af2bcaad11aa4f413469c13a71fa2c1ffd56e7780753ab4ae7fdaf4f9a349d5acb1f82cea6a8756e6db66b23535eb2b768a9cff209db33af395ab636c13c6539df5679056d51ec165223f509babacbbe9cf21b2b87489cbbcc90279938efabc2ba7e321eb27568c1d71cda08048781cae1d758acf78278c37963ac0a0a9c87d9bd0f416570eaaf6653c5e9)
(pk 9 30 0x29cd5472965cff8eae76cc09538afbe546e256c92038b14fcfc66cedc5b0d5ce23c5ac9cf3ed10dc92e393bac4f9eaf715a3f16b749da223b8d4eed8d406b37a2da9c5ec586d2a555c4a47aa1a32fab2e1fed4347cbad13fe47a7019656f9c05f5aadc69b2db2e95d99ed08bbaddb305af749c604c643dc615e122bd96fd9c65a8fc3710f1219e7d5c87c12dc7422fea863e21d996da2350fb595d70dd3cfd9710972575cac878188b42cb89a7f663ff56ba4f8e8033527f2d9dc21587e55b71766d8c3954cfc57ff7091fb3362255bfead4ab9f43d37df0246b2a048dd1e0a32b5ba922dfd295be73ea688560dcd79df5ffaddc9708866c55ffd6cdac3c1f9fffaf6e9c0914fb76cc37e75c4e70b027eae1f70b3c6fad5948d597a414d586f494e169b36c37018746a69e36306acee111d04368f59319eef49f2a81264993353a0aada27274fc7ab2e9904a9e19d5b85168f29eff27c84db04b457706d574314fff5d1ff1bf78f52905b851e37e71ff4df3f1253e929fb67389837c4a2d1fb314f77f9db3f729d058c24fd32f74e1c84345b9cf1d98a60906e22cbdd59c4a09499fd4f122cccf6ed88e11e0de9ef9)))
(br 133
(pk 8 33 0x23af586b8b8cc731c7198727a997754f5e9c3bfc884f498ff5265248d763be0198ccae2444770ebb76def639ed1e35d6670cdf5ab00f9c491dedaab57bcc51ebd7588e6776d767be146cd30614b1e5c08e6f1e2c314db444e87e093871d7d48c568b53adc6a7f87ccdc7ab715bdd863553bea1b739fed26775a2d57c2017d4f683f270e52106664c6847c2cb88eeb29dcf5634f93a82d327ed4301b9e2c23a3a582383664f64516e1dc2eb33aac4d5cd219cdbdc06e1795c43a575ec10c48c56bd73c3c02e77d56ebd75456a7a6c96d2f742b9)
(br 118
(br 93
(pk 6 21 0x7b439899e6deef5d5311893fddb6d46a0d1e66e063df92088c8e11119308c58da915708c6deee25d6ab)
(pk 9 28 0xb0c66cb88de467cd8576e0131f180c4d8d6d5717b26cc39c6518f7046a31c09ed8a8e06f1a6c06ce65c82f6c919c3a3341f21dc6711edf9c3bce76393338cc4e9928c8d8c703ef60c8d0586c51a59120c195cb77d5eee365c77eb3ea1dc8c061fbdce79b7bd1f76dc49afbeaf667c9e13d2f23d887c711c74ae64807ac7b8310e662b46ba6daae26320c0805ecc5c495e0883f58cd919f8e1a4b679b1257209c66054715a3e8cb45f573adc0304da8f434877d7c9175bddd57131e2cb0c77e72bdef059888c36c72598dc64116a343bdc6f62dd1da51ecbd58465e8992de7ea82333da3e2c1a7b594f95cb7cf6d4d10d01b6a44cb88d8c9b8f96e67bd95f8dd6352cd58fd899feda86eeb31954bd356795dfd2b127b7017ea1f22e8ee71f582ee9543a3539edcb78f8f6052765cae238f64463e3f23b62d4aaf6d14595dce238cc9f3473e0b42baaa3add1947e3c2b88c0e0b4db0daf8cdd6011d459aaab10f9e8f8d54768a32e715b16f0ce0fd91dddb6855b8b6f637a329398808ef3ba360c6246724355aee9895ccd861b03e37f392c8ecb81f8b06dc168b2eeb339ec7f2affa1))
(br 112
(br 111
(pk 8 26 0x6788fff1c99fcb92e257153ce1d498af44f9c5bc7318c94c99d7ac7187a739c6ac73cd3aa93ee30301f552f5e59284bd2919bcc9c1c843a1521b80ce7e244623473c933ced115ba30e47ab890bde0fbad5621eece72667d3b89038d19b6556beb8a8ef653bc9aba464b37337b777c9fbd2ee5b3167a9d86b89065526226ab6a27d6edaa9c07ceb8b470455265c3db988eeeb43d9e93ae2bb292df1c473d8f61611bd3ae8e73a7d09c391812dc6228c9203697180992834cb3847cdcb722d115947a774611c2d7b19)
(pk 9 29 0x8f023f04bdcaa3500d1ddb6798af54343c6732c0a110e8976c601231379e133ce0a0162630dd9e03e1d309743d81093fa23bd0c58c7ed20cdce057a5283e5a22b0f7c38b573a7d471588c1bdb87ed225f9086bd74633e31c668f3ca56ef34e06ea3a5c640b5c446c922258a59d717bc16994644cf19d30e5a2f7f93199ce7bb4654711932ec9d0af03ed585016b8f949124960ba77125eb1d866284228ca65764b3190e5ccb92443ccaed921b5e7221c824b7c739c7e11aee9d1951c2bc2925c4bde3c66e70f6e4c4611e38ee29e4466d782c11919b89126027249c3d1c9687265922dc8e5c21de2c72202c9f0eb725b2ee4c790aec093e5b099afa1f3ccf1abbe9f3a9775e5b5e915d9894813464ce5c3d274038e64b8961a326d50a9e086626b77197747a325d10b55c492cea9966e6753bdec72bcc3cb82fac5d9eaf586b887ca7117bc4e92d06b8992232918e390a3247ff96e8c82de0ffe351dd0f3167bdea751c21d0e3f397642f11ab6aa1b3da5e5ef77d9cc78f3c72e2352990b5151f3bac8e7887cf3c278e6e5bba98c167bab))
(br 93
(pk 5 19 0xa701a6cae99b911b0d161c91bbe5763a541f1378bbaa7bc94bea4496cb99c16e7)
(br 100
(pk 8 26 0xad62a73d3a8c5eda2bd5bb8c3429e301c78a72e0d2cd3d1c1a03364ea7a10c09c52c914c594f1f7594fe46499c167547868b514d1eac71d1de4041f3aa3c34455ccf55fbcb720d92cf2bc12ac0b1915c02426d8143ab70168ef71880c64aea59b8042defb9063a7cf2136d86cb019ea3549c0ab74794ebd29defca8e828f87bf22b8d2bcff33e9dd642b70208ebda22b214dc6516de7fc28567baa4b925273398a8f64ae5952bae59427f92c265792c8499025d639ffd602f12013fbd1621755c4988e27c9abbe59a70e9a39e598c9efc725879b3ff7ba9dc921b7ab2aca654ab1a8fe7)
(br 119
(pk 7 24 0x1f51a0d0f80b3c03193cd5bea07e7c0277d95697153c8c1b6a5765c551f64c26ed86ae2b96d7c4b71dc66bd115c44d772dd56da971265765d48457ab773908ef2a73e1a2c7a856bcbbd2a2bcf2f56e43feaea9d67caa5eadd08092b68b3c45b53508533e57a04f222261ae8dea19a2da2ab62318c8f356434fff00845e7eac602877e798c78c6bd3ebdb1f68b7b)
(pk 9 31 0x15a5916a3d40dd8c7acccf2e09cc406927901212d8246a03310f8376a10f3ab59f3e6977da2ed87130e4380d9e5b8356cc95b9b8339fbd16c05af68b89199f5015b861ccd49c4f5866e71acdd4f263be04e71c6e24d9a4b7f279e76d6c99f5ad19ceb9229cf14cd96f7a4907c07dd15608513aee76dc02743b440667e55e767bb6ab66ee25d1c1d964834c973a55769f137f5d63d21313eab71e955ff031900b196f971d627ff3fd1901a7d9b8f41f4a86ab62cbb06fd5ec7b3cae2008d0f989ee0db5774b8a4a2d2a444f81798f1ea494ca3ceb4592e03875ee62216780a6cc4b7ce9f4cb370d07ffe01ad0198fc4ab5c43961809d323b888684ef55ccf1e2029b67fd548a632ab2bdc8aa32665dd6d44ebb6cbb1d5a8b725d602955c8d5212de2c27ce7d63c45f3f92df2ea41af64790de9cef2ae234e1729f16a632678812ba0c12f70ce9d7aeb71243ff75))))))))
(br 154
(br 171
(br 200
(pk 4 7 0x414d5fa4f72bd70e7d)
(br 120
(pk 7 17 0xab546524975b87bf8b07e174a7eab75f8eb978b22f6631ca370ed9998d6c38b04aacf4e1e699769c38a5948e076dc12031ac56a7bc5710532eae23e038d7fd0fc3d57c12bbdb16d99aa1acac774d36dbc1099066caf95c277e0921208181)
(pk 9 29 0xfa9fd76d566a76c32bee36becb88e1f8885db29b04aa7531d9423994aa5b746feeccfab666b20bfb7a31cabf5009ef5afbba9ae1c2c6fab9ee1f80e5dd6e35af5c3807b332ecb7f163eaa72baf62df43649c06b74174c238d26c247d223bcbfef93630fea3f0d88e576be6a9b6ead931d7f7a5bae9f5a70258e82d7cae1caf55f71905c62394994bb9d5b28408bbda6f86c01ecc925defc6395be97fc383f990d62bf7f1f07eba47e9c07e565d49c97a195e2263e1600f6aff8c05ddac9bc45b30515408eaca4586d1fb3995e7e2244872cdd974ba6b6682e8d89dd31571cd9dedb8d9ba6afa9d8e15d9354ea0365c1643d75c602d75c6047d8284e7fb5ce899eacb4cb8cde5eba92cad6fb2e276ee949554e7b8a4ac4cefa597a067512d90c16eed39b5bce377d276fb2e41d9c580b938143f2abba9965cde6fd59b66888939aefcefb6603a9edc755c7433a9fb3bb4ecb65caad9ade6c2ec9d360413e994e6b36ca9bdd66d9ac7010e5dd2965035eda735fa1a0943bd6cd06e8d1f1aa0416fbf533)))
(br 176
(pk 8 26 0x4cafccd164f8fa565d71b8444a4df2fcd6198d88e2dc135e0a1ac0c826b436cca3a3c6867164b56ae3a1a4e9ae11129418757e6f22cd483ff1acdf0d7b326df7ea0d727754af9ef3609143a387e1b818141d0de6596f171aedce6235ebf3eaec5b5d3373936c5973e82072640b2bbac6dcd6cc9943b0a4ddd9ea0db26607665bee129366447a0cc346ed786f1b1e6d95c59d7bea6f47cc8dfe259bb826391c22c774cb6364186be99742ecdc72bbe89b330d6fb7e05a207ea23d2277fcbb994af9f55db7)
(pk 9 32 0x5c99bd0c36bf23ea26abfa57d4e0b2e51ffa917df2e9b3e7264148fb9edc5b458196f36077510234281d7c3976259c4db4c2e99776ccf7c31eea3cd11d560b21a189bb31aa9dc71650cac31098b3e88ee36d35f05e3a9d86048cdb5075e221995856fe99446fdd895b2bebb28e45a9c3a67e2bf79b018086e44f1f1af24e8544afa8ea76a9376e1097756a6d95dc38b55b5c4071586e22efcd6367176e5c5f45be32be4d84a9c055e117ee57c36b6d3f1ddc6d997750ddf0195ebb2b9138d61b8ac141adf419cd8938ae3e8301c3335b8c3a3ed38177e50e0adfb9076665fab44059440a6aa1ea386cae18a10cc473e86e8e7f665c3bb6b71b7ea0a57c715a7cafadb8d4e02ba1acfa1cbea2b55a3e9b2be05d38faab4da0caf2be1b45c6f70d5366670f6e051f8821740662b6a74d916d9b0e8f1ff774c8b3b88811e3ed99f57e3b86c1263eeaf18b6651618586e7a91f1f95dc7cf643663a363c7fea09f72b8a70c333fb3ea169d77186c51fdc6b4e0fa6bf7d3f1476cc4763b8fdd34562d5ea51c1433992be4d515b0fda2bb3dc8f8338b358fabae30cd45430dadb443f2bea74231d779d3fef)))
(br 158
(br 151
(pk 9 28 0x136f65b7d6d209c7e835330520cb64b93b9cbfcb893d9e75c201917b466ca2c9656c0d9c7d19f28f68365c0b33c77fcbf32dc88cab82329f5cea38d46b5ba0b3f1a5c666e71ad043ad17b8d5475bae76617ecac3d27d02b9d477fcafaf4d31f11848637b05b2e7d6cc3f68955ee8b2eae43dfbf4adfc95601db38b75a4ee71dbad74fa6b7d2491a29ff4601c18ab351fb59b9365b47872f6ee86bbf00f8d03e53312753af46a9e164d94fd9996e42dd7aa7daab3353dce9b26d9572ba00d365d45a86075b9afe905b95dff201ee2595f848e531df9d47797ffd05b9d0f47d5a052e92c139739de56413ff0cb3619f682ddb7fdcb671c6ce2c8c5b797386a0b0498f649cabf2655b86bf773ae21b9e609fb53caf99f68ca67b93de68f63a53e39f44687a8edf)
(br 171
(br 106
(pk 8 23 0x6cc12cb02d9bac56f72dbc4cfdb4068f9b4066601a9e0a4de4fa130cc0b365b06dea9c9b53b39593465b15b679e47e2ca73eb680424d1a2db315b47c9109af6e570b1d2a65e793b90cc2607565fa936a01cf618933661e89e4ff6d0ebaac368af4779d5171f30d162623290d55b82701384937dfa5cff49bee9726cef5a31a8666ce2c0dbc77444aa054e6f72b0d568b15b1c6af701aec03b5c22a88d5ad163a9edc1b72df)
(br 118
(pk 7 18 0x6d9a4c969500d94ccc86f6131c802c67ecceda440b011adf93756b73e867ede64303adcfd9f7c97f5a3d403f19557125c6a1d638cec2909bd365557adde4462c8b0199e057a6df20b00bf6ea9f46aab56d3c8b088d33f1ed2eb70e927013587245d58d4036515f9e2bc45f467efdd900d162b7baddc68323)
(br 133
(pk 8 25 0xa69d323d75875c2da6514b3d326f8b22f2dee0347c07e3526e5332e876f4331ca9e17bb4cc2c199305b3ee4daa7db8340699a4e064d4f7284fbe040b17a4c681606a76d1e9119607017d2f43aa7194eff18141642993eabc53ae8115f8653fb84cfaad05a640a4941a9e0650c05bccfb929e2c8c1fa043f55e0392ecb8677a090ceacefc58bb72658d62b31b7972223915a9ed5ee32eb45ef4e3699be9a353fc816555ca9e35ae21a235e8d596c7bb)
(pk 9 31 0x4c07378de4d558d65fa1f82f6b9d25a0ddf01f243b2c6acb9124cf3ca3a82f3ccccfcbf0adc64b7b1c65f92e9c8726f7b2e1399287c933369ed6e0b4de8521fd53f6728e9df67e68cadcb174d5362cbf1169bfe83f93b94cc5fc5bd94e04b99a1d03064c5aec3406f79c993b957fb57219815c403cb8038b5ea5d94569306c5e386f33afddf332ffde0de754f25c67c75c463648c36f2d874cf0f1bd368b9a4db3f099ecde6383346459a936047bda9fb2597e6f135c4396399f92e759a0c2d9ee5b2154ab2e80ebef63d99c6bbf3fc396384812ad65d7a04c58d4fd9a36584f1d491683058660bda355c4a4066f0d63911488b67e53df8a8cd6dabb73a93cbfcb065ecb2045fd906596f2bb3a82c04cdf4333e80cbae4aac5a82c12057086a2d721d379df15bdd4e337b23))))
(br 120
(pk 5 22 0x27b5b31587596b73aa6d471a8df427f59f86bebf767806de5203a4e02b299def)
(br 176
(pk 9 31 0xb25f83210c128f113ab16997b0e5d6ff8220bb318fb3938090dcd7e401f679e049b30135807e2754cbe84ca4fadf31d1fad00a3c858ef3760096c742c32a0de4a57e6fda6fae8bfe5774037d5698c770e844fa0691f204013db7f4c37915d0f68bf2ed9aa1d1bd5f2168975ee8f8dea63c11021c8ad1f08b7b69f434afffc25dbd7e35a7c56d17b93e870d6e3aad857c7703b30271e08d6093d53e0b4daecba044dc2ffa6534efd4d9b503028f7b35b9373e3bbff0463522e9ab8c56f71f60195f15bddc62d46b295b00d098f2700a6d2771bdd32071beca6cec906fd1646a77ba6caf87e3ec5bbaecb158158e8b67b94890340e449235539336cd7247515809ac221b04f74da8e4268d4e036415ed013184ec84c6a938ad9eb7ffa0df835917d286359177ed9835bef902a6c2604d9a4e9abf630d6ed936fd949a72d9e743772243c6b09dfc10316d36a775484d180b2cfacf5231bfe03afd163e81b8dee5fd9209c84ca4600e6c038d716cf318acca6cf8c0559f201deade3184caf8136d0f3d426462e9ab0a6500f8d76110b3ced7b908862d6edf33)
(br 84
(pk 6 19 0x1ac434ee577d270915f476182cc63dcfb663e9a86ab62da9de496550c3dfa7c6a4c9825df3d4bbb943aad2498d320b63974b635053c9129c3aeb56a4e279e6f)
(pk 9 33 0x3ebc8143ac32e90eeb0d1ee7dc69390aadce7f9484811f243868d5862a877df813cb46ad27f1c2484b706c8c86131cbd81c24f0982c71dead49c269951c6ab72d828fb7e03b9769e557ff09b29d4df65c1960597050320cf8dfc71f55ea3a4e5215457c998e056f82d2765ddf023b80f9eab15fb7158dfa72aecb8cee857dd59c9f48ad8df4129423edf8b7ee4605a95ef601d905aac56e34dab541b2ee56d0561485ce65f9d987d7b2653e4138a32925d3407eff6a43b8cf356eb0d4187aba2a9331f68f7471b684abc33fc24891fa93ab5b3670f70181536f6c724eb6b7b25261ffcea6fb2e658f8f235013e47d424b51d271a9e67ca77a93786ce3f45556c11cbe5eeda92cf54f8d40726b7137475b19d9ef21615f03d98cf759742416cb2e09bd919d415e12c7cf51c6b1aadc77b2e5b6cc8905bf166180c84af31826c84c39f8261d5a57b8c24166d6494f4749ec9e5ea20d6b7dcede022b69b56a4b49caf7baac07018af832edaacc6fa13cb91957ff43dcee347dcada0a6514f96cd7e2df6a0afc6ae74f8f4face4059f64036d37c6a9f8b0b79b26ce416f2133))))))
(br 170
(br 114
(br 171
(pk 8 23 0x32c7b9a3ad0c87d395e01ecd6fd1e9861f81cac4668d960350c7118e4c2b6f2fc0c366faef1d5cfc2b07e477a0cfe6c3cdf0190f3787edaeb7250f8c6f8eacb71bbee1caadb0d80c08571173b357a4d6f0adbe1acc2b73ff21049b6ca4239a033bc13006f456df6de14116d8cb7a9aad41e521ebd3392f5d5c610e4ccadf6d977b1d4e5101c7c45bab8732869b645cd7288d6457f2209f4af923f604da966d3954b7cb236843a89abe650faafb7de5b30daf49a27962bd6c75bfe2422dd525b31eb1c751b0d5bf4bbcbf67ea711379be0367)
(pk 9 27 0x7d413280cdeb755ba9e504cb6dae4af7bd1f50c792b26410fe69340c67ad0995c8c8f945cee349d6e1c87ead2bcaf9fb65aedef3392cca575fba9cef2dff708c03997750188c99c96737c58ca3ae5a9c752c81c0e98bbbaf6536caf88a09bf66130c8ebc6458573672726eab23780cfb20becd5693654821b45b8d1f25bdeec36c980595766486c7a7d7bb6b7ccb39d30adf1f6b2c444eaf90686a720a88fa197bb8d1646614ea032092f66e31bec83284827d7198caf9254e01030daec45e46ab37e35f62f201233acc1bb816cc36c71ea544496f106a881dcebf9f067499be1bb706e6fab57642c3412ee1fb8c46b2577a1ec9bd6bae3bd8e651e9be794201c5a9ef57222d354e8f80ded0cbd45b6cf32a79bb2aeb5647b287646c076f4df8fbcdb95fca0d97aa19a30d4d73a1df2a1adb0dcf27158dd0f16e9cd1afd6ea38f40e01c4b67f960dabc3f17ab6495876bd4765b9e3e57caa3bdc6753dcea3eccb5e959e58ae4f2af2bee338e3e843106f97c87ab72be62073a82857f2ff95f159a8b62b21eafdf0ac1b61b6aad16bf410395e8fb8f921ee867556b2d8e6361b2ee329e1eefb7f89))
(br 118
(pk 9 35 0x27064491f75b36c360c8a8df5ca615bd9716f392bef67f95eab1efa624393f0eadd677c97a93f02afd03fad59f9d58e02918ef3dfbe0d9861e8440c83e46a77ead8eafa13c3614ae657b08c77bac6c65422b938d907aeb7f7aef95e04650171a4ee755adcc43f0cb7abf2bd717bd2773aadd64c2ddef93790c7c146f2c70193b92dcbd1b3f41def4468376d6eab7beb43523f047b47dee06394bd8f819b6795fa1ee72e31b6cfcc4bd75113799d74c3d950de03eb9a47c3aab02a09c3debcef06b7b6e7be391f5788d73162fcfa57dc93795e2c366d0751f8b67bc86c3d36d97ededa2643633429fa658fa061b2bf7a11ad007165777cb62304bd4141e3985230fa4641df81d136df90184f94a211bd38d08122cf65fc121659b4cb34cfcfd8cac6adb9d220b9cf2f6072f5d4c78b1e40f9c85b793173aac9addca833d1655d08bd7b32e891de75558fd6388c6f89)
(br 112
(pk 8 26 0x1328e1b3de4fa01c2198a9d1e3b12bb02cf36cde46135fe91be08eb717b1eda7a33cb3847c66d31b1fde00647c9e26721d2276bb41a3d8e274fa657592ee361f29ca0218bddeb69de0f94ae24b13688ac462d5d6bd6934693afc25ef061dec96ed9d8955346b881f4ba4eb75df941d903f0921413a826f6bfd2528f41b85dbab16423d259e57b19c7e30dc606f55c022331793cc1cb85e932583df2bdb279036965bdb2e50f1cbf5c62247e233afb86336f2af51ebf7b618657bcb8c4caffb6b45275ba0cae15deb2ef75fb6c15abf491f8e75e24bde7)
(br 106
(pk 8 22 0x91540dee7d16b896c98389decbc4a5cee565c521fffcea425737c3df93950b9c3765d6ede231ec512bf27822f7648f5de11ad8cf234861ddd6e747c359f8c64979019779497776d5ae57ff2c23d23c4896c128f75bfe5747efcd25b42042f409eb499e4600bd8d72b9d163ddf97fd6a7611ffcbf4245d58b76f863e9644baca3e5504b2dec0bacbb9f65db5cee54184d654a2c8bab09ffd6f8e61a2c0a1df2ee99fe3ed1e1b97731394fff2729bfb67945ab8eb265fe5d6c69267a2be5dcb6032131368281b9)
(pk 9 34 0x70ef37e1a5716c96713afaf4cdefcf7f2b29bfee752fb33f6bd9655158d4c4c6c71f65b53dc3b3dd8947cd096ca870bd2bc9b2a3c1f3bc57194ef8b1cb728b2f4ef31790336a2cdf1de845dce52585ab895b8d53e62a7ed65478ca8bbf5edd88b7537dc25ef936f294e260672a1196cbee67ed8df5cb8d7a0902223dd8615e63da71cd53925e4251f19d2f90c36d2f16338e409e518d9f8128902439ab3923bdc499f8adce8c380a692c443e310327d7e228bbdb222d94ceb262057bb2e3bd8e22094d522bcb259c3095e9771f6228f72877c584fb645d58051201cb872de2bc3a877aef1ab3c983e9a055612f2e848cb26d712b37e2cf9bd0155824ef8896c072cc7d7659bf3a97f7a025a8968b76272c0945a932c02d2af12e44de8c619591a55f01bdd9f824daad8b756466582246054e2bfdd76da21650fc32e5de80c5788a3fa4cf2d95e2cef22c0246bd9f7d)))))
(br 174
(br 118
(pk 8 25 0xb31c22352ac44765c62557b089f5b63d86b3965e9d8a39e1e930f58e388db87816ae0d8329e82333284c68359e3d139aa38f765270f10d26f6ae28f384d27e838e638598f5a79659d496845ae3c1318d53091708a33795c3bb24473ea6ac8ae3e8eb8d9e1d45a9f58b8cafa6c7a51038d5ecc7117f87a8f01c1fbea689acb1f0c30faadf06477a00f7ae570b68b532bc95c65198f4c92abdb9c6d723ac650347c3a57d063d26790b29f363195f98426f641ad00e4601d927c07c641437e38c772332efccbf222716aaa3624bbcd986841eb6dc93307e36d5536af77c1b06919f5aa1a9f443054461be9946670df81e92cb8ca23a82a3ae1de4642a7659670d907accae7b7)
(br 106
(br 172
(pk 6 24 0x23f34775c8fdc26f96fdd7c8761baf49aa51729d5ce79c4e36d35866a95f289aa7c841caee8f2d8ef)
(br 171
(pk 7 22 0x186de1b7543a515387a46bd22c308cda9ca20976d760b1138186caefab90bbdff936a3461be9bc0b03420a5bc5ae5aedb436661119afdcac73fced9fe464c11cf15fc3238facf539443407df06c93fc31302b3c77eb)
(br 176
(pk 8 27 0x5d67ebe7d1ec442347e780cff9eac99f33b50c72d139ff9b2ee37a3dff65d7fd6fd2ef1aa6ddfac4e2efd7c8c6be473564065726678bbcff7ffba8f2b8756c0d88bdf9738de3d8d7cc93d3e9b5a791ab48aedb4cb139a378f5fe01b3c4e3c2efcf5b045efc8ae21c9d9d7a0daf9162722736c373d5cee507de2bb06cf407597910765dd7b192ae6f6d9f0df9e67d695de48e739e424ea9d711cf547845ecae117d1f40efc8f4f96cae23afc77420ef32e114be90734bf8f11c5ddbc3bc1589de577d6775b54fbcb68c642deff846cbbf576571311c68fa6332c4cde463d9e9080c37bd80fcb9c233da3db5657635d621cd7ffd64a43484f7327744e68ea03df8debfad33)
(pk 8 30 0x559901b95cde133ee129479b575073348f2766f8d7c24987a470aa7a570e974a29a8fcb13246f153bca6ca2bb3db3743e787a4e87a6795caa7565848e2077e383e8f0fc1646576d36b34cbbb7d7587b1aa8305230242d32f2351f07b0dc3f5d86b84f48ca59ca0caef24f81c223a4cc787d2308ba9e97db1394adfa512b9347954752ef2895cfa8f6581ddf1491c7773307e5a874ce457dd4123572c071b835499750652094791877e588e570eb6de5d60a47cd6226e5a7dd6f24d93d139653463b579420e99612352276bcc45b6da3e3aa153bc93ecb1fbadea13e508a4fe70c9479f4ee7b47c0642b908c9877ebbf))))
(pk 9 36 0x2e9174667ecdc7a12dec4b57bd254889d12df54e7752426231e3fcef08a1c4cdebd4266248dd63d434ff25bacfaad2be8fa4f75457cb4da4ea4bd6ab1c7b3d738359dbe1183062498583199c6deb9c4e87bbd77487189355ceca6155ae752eb1eb79afe502caf971857b758d85b0d7b3acef49e3501977a4fb425936bc779b63d47b3c3965cd027e01bd59e136d932cef27b1de1b568d46d911e82efc2609b8c0ecf248681aca4b24b2c36df13aeb1de93b94a5347a7d5fde955df1a99f82eec36f69f436351b40ec4aa37f24bd0309f3a5ef1bbe7a92cbf59c99f9fbb237c3a95efc6fbeb6c37df55a52e33a9165cbf3d019bdb4ce1b79093db7c39f42dca02644b7d953492e505892fa33f3d6d99dec6f93a1370e87758e36154e4d8eb965d2a6f30aae347b5f8896392e6f0dbaa2353b3e6c062748728b8dd61b674837deb7c7d529a1b24fb5e4fd9a6c9c3df98b9d086386cf565b3f5e0da3dec7adf82cde223d0d3ede89d73e8f4bb438681c03bd4afb259425faefb3933f01b2f3e034eabbda1b65d7eeb0f7cb8d8e652fc349693a0dd63d6388912bb9a70e47a5cae7b7)))
(pk 9 28 0xe0323e8784f5fbd3df8cb2276b7718ddcfdb9d0f0e945df1f9ee03355c846c62def6095ecf087932b3e8a46db43ed5a1007b7873871194b970a15b6ab59e05dc816c603df8dee1def37e3e3466ff1884437eca2bc3682b2e5289a376c5adbe90a58c779eae1cc49b231a87e4237154f7177579c79e609cad6eab31a83a038fbd7cd2af97e8552b8f99c807f7a18af6beb701dea77c7e036bc3773f901f9311a3e4b9ed8e6708c32423d20edd267f1b5e1b9a6ddcf9717e4c9742c754bb9f6b5e4cdaafc39a62dcabd0dc5742e30a3bacdb28bfd397007a4674fdafccfc7d8affa2efee3a8991f2105b2e7abfa1f95ddf43c5606c4d304e72be03f236f97f4bf0b728ef6be6aaf5ee8fb49a8ad79dee879d5ca6aa8603ba66351d7a76decc5c3994ab4b8d9ff0da08d485e6dc79d218c0d9416a3b9c2a8d795bcd83bee62879b43f42df06d6f89))))))
(br 173
(br 126
(br 125
(br 158
(pk 7 21 0x279498eb2990d335c8fea8c68dbc9bb729c4f2afc83f788f5715ca43263cebfbe1377cea1207257c9c9e13eb14a58200b7cf97137912663c16230c48825b759dd569d77bd1ea729e2c664ca7bb30a4a02122da91e62c96f4bbb25c91df82610e5a77b9caf974830f05015a31d69dbc906ac1c7ac1dc2a2c7bdd4afbc8cd2b7a1de7c2777b3)
(br 176
(pk 8 26 0x149cf64751b37b8c9b1d4f2b826de777f5161a239a364c732d98bb3ad4f3b5e5b4ddb93220a9058d533ce63bf1d4ac02c8f388e30e6f5959d41a13afc661c95c8c73cca6c46c4224126571d48e6f04f9edce74a2f0ef7f3e338bcbad3fce523a97addfd3188c9b6bdccf3ebb44563f27cc4ed18249f2b058d1091a98c3bcfdf93e2f458688928246a75c716437769f4e2738124cc6352308d8968443d0e54f4aa7c8c5eb233758f2bb4dc198c973a88ed98bd8e116f0d820dd28579fbf1066626a408bad782f537eb70d31a7)
(br 194
(pk 9 27 0x1dfab22643d2df888c6c1611cb88e5745930d0ff1b0d4a1e72e364a1bd6136f0724a4e84d761320912b88f32d98233294b73121c49fe8c9923832fc9461deeab2d9bcd7910b86dd712afc9911cfe4b97f4e4e3c4193257251e0e6fd7709cd13f9a34fb8cee07e05013d7bb92bb0d3f6e30b84c1697be5902d717886b2f32c29856f11b66189bf2fe3e54b880b2655dd9c6775ba9e1a3af58672a23866958f0cd0e3ae8844776f993453f2797e1b1dc356e3896e5a2c3a9e8b4ab666f2a154e8f49eeb7afaf68e17372fc570937aca90f456c74195cde1a8b0ac8ed987a7f17a2cde2e1599928125d83dbb528b82e37bc161b2514eb12058c25391ca78ef3204964fec8704a495850ef322b65d5efc13da2ea9aff2e30dc56f5d47f10ac952e0f67c4d4e460e37505bf3fbbe9f6142d17b0def0597e9d50609f5c3097e2eea94f2308d2e6f29d285675658bfafa38795977b5f2fb75baa6a975367329fbded796ddf3f94857ee0bd1c372bea7168af2da5536ef8895fd106c24118104cc92b1)
(br 212
(pk 8 29 0x5a09e030f538f113d4e07251b45b525c870d11c5601f1379300c780a265a5fca85bdf0b2fcc4956833be750b47b4462436ec70f7e9937e14bf098885a0cc291c0b1b02d64728f0d23008475da2dee2d0b39bacb6d1049d732b2824ac487a93fac4ba82416f53cb6335870284e731797f3653a0aacb657b18c668ddf30e31eb7b89982a70931f871df03eb8ea2798552591744fd131cb641633e29c4f31049594f473d14e394c8b6dc0dc9809fb2e85aea9fb7887fdf4a80abbcd19fc5e9f50c1bfae171c6ef91e5b7e2f44e13a71334e53df8aeb6b2f14dbbfaf2fdaf53a7f0a71db826f5c2f7e8f638bc61d6ea7a6d497ed113c06c0ae21b32c737)
(pk 9 23 0xae43c6d56b3af5cbf1189ec70cd271c8047402c45dafc4fd13440ee8825efdfa70acc2df9698e8b1129e70e4c2c332311c231e11837b8990b414384c6932de02afc344cf58985b66834a2fc0bdd561ad109e438d1995c87101386bdc27a545b2e83e2130d1364d7e46a7817b575929891bce399b710fbf775ef638890ea429132384c17860e4c384cc4a2c52c53e61d3c0b99758528b5395c9a9f99ba64fd3af2c8236ec0b828ef2b65a42a6cb6ef8118ebe1c45fb18047165a6c0aaf04f53aebdc4beb98fc385781c1fd39758e3308f3e02a507e46e1debbde6493b2d4ef5c6e013186e122d94e27a6f4457837a7b73d024c7823392b0d85627c3c7343f8cbfa72fcbf73f1b8a50e7184f8f3797e441c52857bf1c8662de1c0d935fa9c3bc89183971a9edc5384f6be4c5a4ac7a375)))))
(br 119
(br 118
(pk 8 26 0x2704db0e4371109e7abd2bb8c5d71af5e431ab3a8d4b4bd1dd104f33a1e8127229f7a137576caf3ef6eb0db3ff604d275132b5baafc423c25eadfcc17dbae2e9aad8543cc79cb76a82c09f3ed17b82d97690c44f26e10d06caaadceeb459e3e6ce2dc394dbde0b311dda4698ddb09ee339d5cce8b65ccc7b33847a7645e90ead275c2c05eb9391e92fe63bbe548f697b23cf73e73e5d16b211de706112bf88d3e6c29ed1fc218bcd972be5d01695e92e2f31869fee1239ecae8b2631a3dc28b25c6b564609e346f304ceb27511a6c83a4663a8d05a2c0dd2447569eb22c444fcdc3f5)
(br 158
(pk 7 26 0x6aacd3b53fd869fb26760d723bbc4a4f63ec070e9e2a7a0d75d5736c3263bc7b5d1489e13199ec093e26f31e2955d6b0a677bc16410d4c9120bc80ecb0d4a99d86f782d56f7419a34e5c28b)
(br 115
(pk 7 24 0x3b81732cdcc33fd0f7bc8e9858565d5a8b2660847b70bcff4780f5811c791cc466a7ade5482c6398bcfe9b76d5a6158d0f66ea47a4b930dd5aefd0c211886cb872f108c153ea7a6c777bd06c319b38c67fa2c23735bf09e23accadc0af5c3a440471d672211a9619e26611828b08d5c5a83d2f7)
(pk 9 28 0x15dce0984e657b657131b5e8f0d70809324cd92276c720acafa70e8fdd4d3afa863ec13da4883fb20889e5257b6c9559ab70a2ca729cc4c785e11b2355582bdc475da7f4ee372444aae11704c4f7318a9ef5ec0fc0213d8807aab770bd85d1f9580705354f37a3135165ecc74e5a069139949645f9c4d89e09ec4fe57c03c61393c3d03ab5d18ea2f459a61383f8f0851ad3845644329ef49fe7256adee3ddd5cca70fd8610d56d20fd8d7af77384d4f65484c631e8b17a6c8968b484ec8729f23c8b85064e45c8c23758e71eae4727ccc4ad904e55965d7b912a71d6642f0ccf5e4714d88a7edc99ed9710dbb252953d398c489ead0117153c3890f3d3a8098b2e4c995c54f739cd75e3c5c4af643099287b2eeb56e8ebc3fa9692cb1e483f2f69d8c2f49bb61b32577251e52015cd3838cc20e25aad31ba32b1cc3ae6fdb2a8eb712e3308e6edae2ab1a2bec85b1653c8bdc139c6bd75e4ea8f7ae2722fbd0eb375bb44175b9cf9c99225bf6c3dad820b7193ecee1f1))))
(br 107
(br 176
(pk 8 27 0x1ce5d08c5c2187eb3a2d08d5f7bcf30cb139271b8ade5c67b7d404f9b4bd77bd89c197937c7469f3eb0bd36177915b6a7b6ddcdf41f12b8e7b70b9983332feb04231b5b9ce4728e1916f13837d641f5cf7ab887e9a7b20ef8e2d31e9debbfae379693d9763694a704bd7bf0ac2b0ed9d6ddc5ac4eeb15fd2f228cc7a3907d70fc7fa731d4e0922750da5e5e2232f63047c74180a5d3abd7639542eeaab85fe20befe085ac63777f4f67391acbdcc403cd8cc36e62d8831b3eb04cde40762737c334a51e6cfad97084efc33624191112ae11f5c4a5e5f91c1edf86bd8239ce970de3b6a337467b37cc95f9181)
(br 77
(pk 9 32 0x63f25c3ae28b325477bc37758ea1925cc7951d76a68d686d91dc2261fb87b708d5ab2747760e2a39300faf9723a952e5eeac0ddd765b50d7bd1695e708e955961489c219887e097aee10647708d2edaab43739e9c08264761aca8ee72ce88886ef786992eb55addc22784d6ef70fc196d427aadeff12b8366338408197b78bcb877595f2e1d181230ddc2b75c4eb01076dceba78049b0a75a4feb9e2c4e7f7077494710f1cb704c8f1da48731bcbddd79718c4f08fef2bf98f101939e24d27833f51c3dbb2e2300933316dcfa7eb27ee49186ed15b8827e1c1333ad5c427bc87a041e90f8e276e75c9614374ab0da2b7f3324ab2dccc68661975823271eda88f6391b0c4ede4ff0327a77fdc13f4aadd6470071df5f13ba8f3ea25d4ef10eaac348c984f5f7b7bcefa1e1b9ede62c73f55ab8045ba770e119686b5a5778bcbdf2e0656e638131b45e20975bdef3eb80143e3bac6674ecbde36df08e7ae3504809319847b74ab985a1f9973a847edd3bea75811a80973e72add6f713c631e998eb238e8c3ab27675bde39d5a9d5c31d5b2e57e1c0916a9ccb81648274e7355bdc12f7b2e577b112e7718134ef1798bbf)
(br 187
(pk 8 20 0x201e70b825c38b5af846f64a9575b840644f3db6ddf04a088cb60477ee722da73dd5ea3813c8cffce333d39d472ea9d97789702333f8567fa7412bb543a00e0427e6e104076d9eb1c3df5dee11b9874233dcf5aa5ce6e24e7b8508f9c6e09e738175b8751daf8745a049587ed289c01232e86e732d8243f6953f18eaf5c0c82eea1e848749b6a969a69c5463989e225b4abbe2be71d7873d7eb04ff1d1)
(br 209
(pk 8 27 0x1cc5b691378bd739c8c751b1c2e37e9a5285bc386ba80846bf76dec68f7c033d195185dc3dfbd71cdec46a761184846bfe705c122bfa5feea53c58695982c4baa9c278094f3bcfdacbc87efebd73377f1b8737f01d6ee39c6c2e3339c8cbc7b5fe58118a8d77b480937586baafdcfc8c27bd773ac974b65d9de4e268cfd9b604979c7df17ddacc0cb62495addccde5475f1693bee70170ee32ac25d6cba2efd96d508c05540204c11ff7ef337c175572565c25639fd717b48148eb84baa3a8adce2e169dfbf0485e4602ada8e13dfd08f4827bf9ec5f62e59f25665387b2d0bbdd69cea33f8fb19a0de5e2eb70b9dcfd9609e02a769553d15e2bf7cd1d22b3bfce13b28eb8682bd2090bb9d3f668db611b35185af6739bf59785)
(pk 8 23 0xcb09e0b4f63c2e179ed3a8eb72da86f72dfd77897483e30242f9b87a3f0f5ebb8fbeea15eeaa3bdcafb1c1216c13fb98e8c5ce6ae3a99bf19a69dc3998dfb23d873fce48d96bb2247766e093bf65c2832bb2e5d99846361ea522771810b504d268da213cb63edd516a8f4e1fadcafa860929fdcfff50f627bc45a5def5d4e2c9ef95f8d5d25f62e51edb73acf543ed64cbe77aef7d7c01daba21e8fd8bdb8db1596dc28f04b2eab63a9dc6c6738e936f318ec646f2bf09eb211d58f7ef45fd45bcdb98237d40e5b538e7ee3ea61c4f13598121face95f3ea5a01e36d837efd597a4a72fc097fdfa79df3eb4e6d8fb5f601573bc1ebea77b8c57f38fb53baa7d7be7d63aeff85)))))
(br 71
(br 115
(br 242
(pk 8 32 0x4ca4ed9b0c0d67ad15ae2d790ee723d2e0d25d9b8721c60c63ecd1e0953fd4c770e0c89d4ccfbde25df54e4cdc47c43fd5c11816cd5ace4c73fd419539e98ee1edc2724609f06518190171a7daf0ce47c38a351def789fc570f08d8c539188e5c789131feab73f82def4ca3c27ca8aee6ed8675715a0c87146edadfac578b5d805b37bcebedab54eb75d88d72631cece28d7101c1855d86adcbbc4279cd2a2efc38e7177e31d648def47bad0f4caec6c6cd1ef5ce6f3ce3189e73e5ddb53932aebf4ac1)
(pk 9 31 0x73715efc7a5f9113a089dc8c2299b263d688d0f225c92ffa66fb0c2ef1d1ac75721cf5d2ee738726b90d5e4044586630d6392f972cbac029cafdeb8f4c7322cab898b7326313c11cbcab3802ced9ac9b127375b371ea54231d74cb2f0603aa78eb91b729c11c75db3c7fa887e5ca85bb2fdd67593775e24386adc7afaa5577db00a4b814cb2e2b4abc4c6fa816fa8712bd472eb8c573beeef678eb9cd762ef2ee7bf3fc784653dfa662c6729efd971370ea1bea8f45fb997132c8c7224613c4d76996743c6c4cc198db32649acafc3127bdd9dc1df37573ea445c4efd19332a2654e5d09e5b7bfd63e089712f0628c218321f9f50b133fd860c48d8241f6def03a462c02c7c2806ed321190634ff75bde995dd92c96e1e417320df856065e24611f3b5e6140933043bac80df98f16016fab98e7aeaf4e14f6488d8f10b0d63bd))
(br 133
(pk 4 7 0x18c053282cba2d72eb)
(br 75
(pk 6 27 0x573cb1bdc072ed9bc40ee99877119ecdf8cf722cabb0c36cbc11cedddd30b7653c79642df534f094fc9f3a8f5f55bae4367eb1c55e1c590e830d)
(pk 9 33 0x589f392e03ae2ef918720478fb30e4c3b3731db36741843e3d918c27b35941b85eb89e11bc5719503543de84f5c5df0e52a3a1de269c99bb9c241193a70af9f51cdc5eb8252ae15eadd6609112f0f20dd84d8ee1c16f7a0ceef6d5c2a71a4ab0a6709ea743eb4b309c5b41ab2f4cef153c587bcdd3eae3d8ad079719c8700e2d05a1d93992d7ddd0213c1b0b1923423832be45165719eb41b260909d381c9ff717755a578225e1e6ceaca7cbe95c804ad2b816cb91e07219a5aa4ab4645933bf4322c75ce56bfc7b30ebda71175a82730ad896cc33bd98616e11ec7b67a70eab40bb929cce955d919d1d5830a4329c753bbd9c179763008185a203dfa77884f73af5b3346ba02f840b184ce5755a2fb673ace8f4ffd8ce95f7ae1caf572d139c0e66ec6f13d731ba6878e8083ad19c6278fd730c29fd5fbebd73bde95b20e26174eb122bac88804747a0b6b121b3da2df55cb9e7c3fbc80bbe63268b538fd39ec9a81c5ce7f9353bea02a76b976d655adaaec3be3d16e12e3e25ddec1bf0f5c22762bd906dfe00df919dd84ec307af7721e9793f1e73f1eeac8756b2e834584dcc1856609778e1a9599))))
(br 89
(br 115
(pk 9 31 0x4e89b39d46f2e35bf49c4ffdbfeef33599fb3351bbf40a77f370ea3b7398ef9d4764efb46213b3ff411f7cbc1bf4892846afc38ce2f2d825afb8776de6c39762f7f561e54952b3fa733acc6ee5467ecd1bbf40b1e66efe3bc75c66fdf34ceb84e958ce6677dcc2fea99bf6c2bb0e5e99c83bb752c809b6c70dd04663a89ef2ea8bc82a7ef822573b959679cbd4cf6c010531c2fc441e9fa875bd7366a310efe08c6e578bddb7919eec56e1df577fdcbb3fbdd2b1e3a91feeefbfa36d0e2687a652ae1cfe4ae934847df670d8967b26fd1c3fb9fdceea9d41977d66df4fc3491ff40402373f60b48cbcbbdaf89523624eb98959fc1593b0e587bb275f9c2ecbddfb0f6e15c8cced2b7751d43120a238f1a48c0456ef9cc23b24e49d0bc69b227fb9a4ce793eddffaaa85ae1d5a82337941a64af88b83fa9c7b32cdb9c74715f71a8e633f6a8c332cc1f3906e64a92ecb92bc57aad1998d3251d8fc671db9dc4ab751c472b99fb6058ea63a2e75bbea278770171c269c819b)
(pk 9 32 0x104427d9b17382d8ead2ba65765ddc4f6a701de47fb7186ea8c7733b0ac4ef7a8e6cc0b87064164cbd02c637a05d5a4f538db5e9309ef600b6e0957b300ae58fe20ef64396a8024d7b761ddb3e71b33ddc983fb95dbdfbea763bc27877bdf484d6d7bf5127e4c2d897b5d89d66f2a3bef2f1774bbd8fa2d996cbafa5fe6cd326ab9d7a5e9444f75713186125da27fb9d860bd9ab43bc1932ae3dc109e144bb38f72a3da72274df2266e29d06cb66672659e1ce76e8b12b9f2e115c9aa93d06574c84f36a054e44e5edbb9cce82470baf8eb7094c7f539cc9dc63ab61859fae6e2704270620e6ebd1ed8733b2e8b2b98998b24d2a41331308161a2cee13990f72eab0648212e1c84e161ddbef711d7256199f518ff575d7295ef1e7d44dbeba4ab9947aec66f72c5ce5dde8fadc9ec99a78707424fa85909cbbd5a0b7bbb44ff2294efb676e29c0a3c12c35683ae13bb73ae778813565ddba66087b265612fd4faccaedceb0c568f0ee2b05bb687aedb56fb2e8204b4a66acc51657419999dd4438954123a56ebb5cb9de110e21c14db2729937d64ea336d402f170e83169391be6313d4e2399c992bc2135708e4ebdd16ab65c8c15c1eb))
(br 115
(br 158
(pk 6 24 0x29d6e2761d25d8506527a7d27272d113aeb21c57d660c23c75c84446e4bb6ebd98b71ef7bbf576f713)
(br 109
(pk 7 21 0x22c966ec2d93be4e835eb23bc499c319246ad34a7219332ce43aa1a9daf56e2ff73449cdc8c943dce1d4cbac2784eb19395cfbc3fec930f726f7bbe22ae64ae56ec3d984e4f7a75776ddf568098c5e275ef5b999a5ee03c3966ecd99e9e5eebb8f3489815761c536b775bc8b5ee2b80ecc28d8cd99e8afe20ddeeefb443fe73677170f97)
(pk 9 28 0xd47b3264964886c4d9552ef03ae4ebbf4ea3aa663c836398915e1393eb76d82db7e1c70e47c4f24e7496e3d70e15ec8c4ebd2af113bc90bd0e2bfb85eb4e397af5c0b8d06b70cecccba3318aa7a047d7b45c6f778f43a93d06ad69071636cc7ee1c362d21c981908e4e40dc422637886db32bb4f08c636edf2e00b1d7a1fb8586cba9dceb88c4ebda2eda545a630db6643b923455dc3a55d198c5a43d91b9c602a7738d44703aae9c98e874a9ceb929f9e8afce8af862742ef22768af56e47318b5b30e81890516e3b6debc7ae223d0e3915ad9c7acc1932c931d86e30fc5a350e50647ab843cb84fc429f91d3664f08438bf1d65e23600aca8ee1697b8d48e278738e80be38e78ecc01277be78b193ae0cd90ea37f8aec93624d3c25698d643b323247a6a448c41382bc875b301319d46fd3fc9c8320e54fc2d10c27bdecb9d50436c4904ef7a1d9b83904fe7b89645e5d01eb239d7c264bc5db19b87bb)))
(br 93
(pk 3 3 0x3a5328f)
(br 109
(pk 8 28 0x30a5de1304309ef7ba60b198f436eb0274d928c23ab4cb4f93e02afa586b773f5a6ddf66e2e227d59d67a11fd4fa95fa770f666402264899f7f536f7135d72c3f5bd768d91e9d7ef5c86c6e05770fc7642627a9e65ec3d8111dd47fbb71e9529c2302f116badc395dcf972643d75776d6f866c48f405a25de13d2a4cf611e3d65cc3a93029ed2a70eb8b98afdb1130ed999766ec31e8c39d53209ea70e2b2c35c49826b6cb9feb961bde07337e74a7224a91c1d7953c792a4e9db70e11d6555ebbcbc5f55e827aceb08dd5a4cd8cab77cd3fa73bfce2f5eb9d759a85b1850973269f17bdeeb696cd2a35798b)
(pk 8 40 0xd28370e31c8dcee1cae1b9f4c84cef8644eac975c43f0e4047a13d7a1d15db3d2a734a1dec26ff1bfef1ccaf8ead3870bbb6da2bd7b7388d5b32316cf9204f7b83002a77b262775e6cedc28edb5c56da52782c278d98f860e2559ef370ddd8e1e75e7cd9b8721d06d24499eb1d36cc16f6c753badce2765437cc638b37719fd7ba9cd573bacedcc89d587620ffbe4c98ddf66ef7829279f3ada2e8c4509db54fab8438e29f2f58bdddf55a9cae6a9fe0b23013fd11180baf491cf7aacd9934cab54ee775a7feb6466fb37531d1e994e4e1c4c46666ccf79736716b9)))))))))
(br 158
(br 171
(br 174
(pk 8 23 0x99d181efdd527b187563e987e977dcb1dce8452f4ecb7541d32cb8df848bbb1c93ccc0e44674af5c87e5de4be726d99cbf65f6eacd84ceedf94ed453df9ed96ce2ef3e754639b01ddfd980ff5fbd53bfa35ae5e6de3d80714a4f2b411ac99fb75596df26d7ad999c8e8eb966f1de879bed51dddafb13a9cbecaf77d72bf31f666fae2ba49f270d693c5922657b09dcbc45dcc9754166fb784e4e3d81c493ba347edbef13cd9c99ef9b653bce45da72e5bcce4ac29dccbdbc5db70e33b7d5eea813095537859047a416f53bb65ddcb0f1be9a5fb3dd94ed973653b2fec9fe9a8365c0e6637ecfc82786ac3ceeece4ce8eba9dae9055e03a4f1ddd279764ef241bd0ee1204a0bbe70e391d2d)
(br 204
(br 77
(pk 7 18 0x5a2d5adf632605913da69db8b2ade67a6665ee45a5cb78bf7b4592ead55b2ef3e53cc09ef974efada7d2770baa6f16c3c49dede6e3231bc0b6f89e2cdfa9c74e304a7dcb6444952644ebaec393844c3b6aab7745372e1459ed35978e06b845a165531ec898466b2e30e7562c637b0b6e57fb3)
(pk 9 26 0x8b5fa9eb888dd67b0de3387f28e7e7b7d112ca51285b65ef11395bc73f3bc4677798de73f7992e23b31cfc7b6f6309b7cf78f7cb97269bcdfb93cce7fc39cab2d9832eb4fbba2337b294ef79bd05c3d684c27562d0e84f5c4466fac88a90cdb30d70b9492ad5cb87458a7cd9714b2e38a56477bc9957229f35fb66cb90565bd34f6ad5da2c975bb87553b8c09b24c87d3c1d2d12912e5648c3bde7660cd8c6726765b3169ec199ec2490dc96cc5b06b506ae4c6f78258613c66a76f18ec69f71a4ee1c27b66b287ab4469565fcc82065d6092b56f26411a631cbc79756b7c713cb39754eaad0e9bccb9b3c849dfbf104cde2b924365d8cf3a20aa667efcb450f4fbbecbae5e22b568fc635fab58e4b824469c33e529c4f08acb2e30eee8dfef8677e595582d8ebf7f88c7ba78d1b78a7cf8e64bf08d92eab44c46cb81a444f666f8277f726ccd98df6365d4eb97b6f03597ccb2943d9378aac09c73e98e46ee92a2ce5bf08d97ad618cbc7b95385))
(pk 8 24 0x93c4ec998a726c6138b0279d2cc114e4f94a75dc3a04a4f8e70ea77984999771dead70baacbb943ac7671169384a5c0499815bc5d01f663d9740ad0a0b354fda7dd549da2821d63b96e45d0480e1acbb7e9f49db3751bf0c1071d7499fb755cad9af46b7949d6c5b13cd993eba0949c3a5a718ce9aa2d8bf6caee938d6e50fc89c8241b2eb6f84e683f76dbd0f77c0c89f29057449e333066137e04a08585dd642528c79714825f5b3f2792d2c84c6f2ee9a1b64bf10cb3566655eccf3972cbe9c7df09f881c04bd899bc16ad65dcba229066a4567b4daf6c867b314c1025066b44e3359972dc73c47401d6dc62d72bc9be16b7dc9ca4bbaa49f274c9bea18ac3af70fc6ff1974a19fb43c6b49c3f72999f44fcb)))
(br 176
(pk 9 25 0x1ee559b658ac555d75831aee4d497e7a4943c630b0fc9bff8a5ff8b17782e3330340f3ee510f0994e58eb3eeab440af70382dca2b411d64e57c93f1824097b16e38ba093065de370267c7fd997702d8caa4fffcf62eb46292537baa7d729bed9e5998b5be7fdbaa9f688b26612b7e8896cba93f21fdb47b66ff8674ecbb9969f7b14b19ca7b2d83e42dbaa2d7e6f37c1263f88e85282bf332727d28fe68b6cd3e1c918c75210f8e7b329bee526416f058278fb3098db9bf311f8f89c8f2979afb127baf545dc925dcda4fc1623296397f89cc7f308dbe3bbc9c3f29dae998052a87e82c61d37c12cb2eebc297f72cb3a5a5d25cbedd563ebe134d877c43bd391ff2607aa4cf2fc863cd8dfcb05b8fb3025772724c0e24f65bfa5f6a4ceeb37b0a03a4e7d255fb66225d24bcec8224cf306f908e3b2c7abb0138f23f30eeebff047bc4e31c6a55f8d7db379ff43a5de5f6bf5d87eff9bd5f0b40e2ffcd99f02a7)
(br 116
(pk 9 34 0x338efacb7db5619f47f331de0cb0a6f520416ee8cd96111aab005be37f1d96995201fe8ba0397708b7ff16ec8009ea919d5b7d24f24eb6cbb0e3a83a4dff4abaab2af8ea5d7ff5e63f19df59f729dbcfe738b4066cd1828cb0231d38fc2dc19f3be9c877c8b84675ff3472a6f3a9fc632dab52626dec7e3d80ee33fb861ec2872cb8f737662be03b9d36359f5971be661f925ff273163a8877ba94f8726f80e6732b85167f2737265c5229eeaec77ac9072ae74ba9a6671cf80a32e5d35161d4fdc9df7f073b3bf022bf7533ac9317e0ab22d527b97e5a35b39b917e1a0565c6f700a4f664867d2723ad0fbe5cb79ee33639259745ae4ba6f2720709b7c6f0126dd47e68cbf9f6d91e33318983fb4d8b51392e27864dcc2ad532c4e0758d309ddd276271ac394fbbf4327cadee3b943e33dce35781c03aea9c334e4022d27d5f2ea9d27597bb8f1c5316120881366ea416f175bee37ba1e2927452c920d58a784ca29b21359bf36734c7416ccea3a21eea5d71a3d7e65590e7fe7fd04047e2ca97d13c639c3ada9458720b09ebf6cc4564c3025c8fd0ff3)
(pk 8 30 0x1fd5e555fec3965d6a13d27ab4ea3bce55b04f77cd606fcaf263f3d385dddf330916d7477dff6657d4ec750d09e7b2be6f3e8e8f24c27b39b1fd57e662c99926725dca93a4f01c6b3eaadef1dfbf2a9f4bf1ff3933a37708b799b4457d3904bb77cc3a9394a7acefb2dbe758cd2893f7c339ff3f23ff78641ac39de1755fc73cc0493cef2d2c3bcc339f77c1677e9f8c7977dec90d863397f35d3332fda30257477b1c522d99c12e1d47267f346a7b7c26094a3fecc13f268fac33639be7967f3035e633a5502bf9c952278af015d6a4da31492ee399614c949cfd82d4f0df2d987534cedfee7187988b3bfe9ac725330e97ef36729553cdf04f60e47d3ff7ef370ee3330ef7c4156b1c8361ccd470177cd89643475c3a0395892eb0ae352d1090712d38da35bb673764a7797))))
(br 162
(br 156
(br 118
(pk 8 18 0x9875e9cd2ef949b0616e18c31f7359c94b50463ca68daf79a7e544ae535f3509d87ef395bcfe1b3947ff320caf3e13cb257090667d215b4cd0079f4d7bffc63158b4ba038ddf97e1d797cd05c27be69bc94bb578f39534ce6244bf06b8e6722134d824dab19201f1d0633bf9bec86757510deea363788835443626e8cba0116e3859199636cffdf97ece226f9f4d7bf9056aaf821b9fc9847cc5d9fb7)
(pk 9 27 0x314f964325a66a0dbc3887b3e37e6e2b2d0ffcf827e23294d2dbb0b438df847db0df352e324af546d781a9affbcc8d7e5788aec4c2c3242e6487f888796afdf45de15f2a5462b171a84c7437754d51885e9de4a21de5dc2d2b0b55e1ac5a371ff0f268e48f1b9623ca2172aacb792ee10dac3a0cdf79d7887bac9e29f30a2560ea25b5d24cb9c3494df3e32d3fce85a528f41936bc177e0468abc7da1e951de0e66837af1d664277e16bf93edfca2ac7d821dc35d9742b8f2fcfb23f449d7275e0843558ff8f30c75658e462085fb8f70b3521e6bcfba702e6268e59965110cb5d197e8754ed79a23f47bfbaf904464a7d2ecade7db1685f5f2430eb867d736bc5655f2bdead76c0b5d28ba30db2d728861d35f4e1681c6896913bddaf159acd1c757894fa449a2d4b9ca2bdd34b9cb76657bd8e8f12e466423e220918acfa15c9dcece4359aed7e4791e561d49c94828f9a47e2700f7e0effdd7c8f15d389722bb82efe88c3ac4e3a9ad4ec176d9a14b54eaf35e2d5ff902aeb7))
(br 171
(br 116
(pk 8 22 0x334d37c0bce4eb3571755366257a9d8115c0e013585703d1866039d4df53b4d9888bdc75359e81755317b9757e87b646a82f1c29df46eeb5534c59cf18a264b38752881268fcbf5eca78ce55ee39a3db1a7d5a8c59cba1ff35bcc76f8677baacfda1ec7570e9c6bad531c6d138bb8262e32d1aa1e81ca20b3a95e2dd99c63e99c96913fe3984072ee17dd8471d0e36fa713787ebf01db3178b42f1b08ebb9c6ae0cd885c740b3d91023ab39f7e33a85ddfa23b42b39754b62d075f5e60105c10d81b168b9e8eeead4a23337cc276d8511cfab2337b3cf660efbabcce4ba56a8b8de6bf1ec36a4f73587b6f673cd5c7bc70f4c70b6af8b6ca7366af0d9aef0d5e83b224364889aa1d3a98c5e31c12ef1ce3f1d1)
(br 193
(pk 8 19 0x1ee9cb622332eef328863a71d7945dd442c1f9ac6f2b81d8e7bcea5f9dfb3098c6a27dcb130dbd9446b2bca445727d7994e66d9baa04038cdb3ad03fb9112bcba83198fca70225decc5bc0261cd1ed867a6aaed8e07708eb7e017d00f98ab6f0d6ea3d355a2e505ecc1f9e622ff709e7ca68c6e0813bb299a3d2d9a326bdd93aa56a02dbe655e3de58578de14f303b6656b678c71ba977a0cb662cb28844e499858bbcf4b32a7186f1a16f666e8376df)
(pk 9 27 0x442e8bb8efc3a5fba907aa9b15feeb900b2bcc23806cae4ca3f4977bcb246686adf97f04412eb2eccd19d2fc6c9b8e89c2d1dec4f33245e5de6350c7aa706c11022657ba6133d0f669bebb4276d8bd72f63f457ad70b384bb7d35db724ca822887a6bbf639985f9ed95fa64059cd9f25e2eeae44e84d95b6ad354655388ab9be7d1ee0817e6e1252fdb33ecd2fcce9d81920a689945c64865ddc2c72a8fd5686c0b1384ca25d355ca1b63a9d5dd6a43332acb94c7d982305c63bc1623bdccea7c681a266fb04e9b7b867c6bae1b31892a20dd9b941b1be92ce658e47fee6948ffd91179c662546ad4393466be6f98dc796a7bdc5e9b33ade07f4e134b6c93416bfe58279c8510fe593c1fd0ce5951be5d1d397c4c363036b92d88a541932bdeb25b8e1447ee59918cd7dbccab9174bf57872abb22bf1dc9128c6c8767cb2b60bdbd7305ec2b85d68f7bd84794190b42c1dbf20babdc82519b2eecc5728baaf71ed34778161d6f32ae57f96ad18dd4bf2bf6628a864861d9fe3d1)))
(br 116
(br 181
(pk 9 30 0x1ec8e379cf3e24326edc11bc61a4356ae27fa0d1e7fec3dbae5717c126cc8108e4f87baf2275b8be0ceb8470b4927fbb6027b5cb860a24824d63dd124f7d18576d890e7c4909cd609c0ecf959fc7b5de1620ba97dac9fcf65de7fec7a573ff3e73b1b8ccc330b70d5eb719bdc6f2715b9ff560b13a2f21c03726497e62ad221c81732238ff8f3395770c108ecabb87fcee56a45568f5db840334393d977921c120caacb8cffdd3c1cedeb75c417869947bc4393257205c19ee090784cab24781920f3b7a8eb7238c7c615ffe66d1823a54637b43c5ef782575f8b69c7fcf5062748755861325c27fe54d1bc5470999a64fe65597195f1ca7002ce498b4f4df0444d54cb0ae319ba35237a68e7ce0b5da1e0ca8e6493472b21de4411ffa6e39ffbd998e027b416ccc5c29a1d01d4efa18c2b9368dbd7ebb113989d1becb92eeb1ca4ce45d68cfe752275d8725a1e82caf63aeddd70888a79d88021c4de64872c71795e0ffc0e24cc7b31b)
(pk 8 25 0x13271ae813ff4eb739827eea1d288ea1d9b0b5aa06d87cb26e4b45b62b2e87eb25dd4ee356b1c3ebdb8d8e7464702016a84e657e1b3b6658e2738220e3b2d5af3a91d5cebf5ba64bbc665d4db8db37258efe29cbae7156c39328ebc21f04df11d061b4790fd9b1cf63db3930d4884e65761d70ac97f96161c94f0bf66366aebf05aec471337b386723a1c09f8bceabb56a7315c72991a56a4c85afe094f98a237ecc5fe73644175f306cf61ba0837b35fa6514468aed9911d57437a8b54a79e8e3d9888cc3becbf868d3dd4ae7c7f1ce0e2f77d9b14c86e0b20f88a26655d3933c6597b0649905484c3a51416cefcbf7d3c42716d94b39b3e70fcd9ba97fff1cc3f73b84f4394c8267b046c1fe9db382c511b02d50a7550cc31d312941f3f7))
(br 111
(pk 9 32 0x7fcaf0de36665284e6ab9d6e2b19c66af4106ccdce5fa6d8487041b33d79fd5d6237db84cc382e7e02d77064fc2081dce6f2eb104fd327b570477bc28af1be0c27269ed6cd78075ba9ef601d4d873e9ef3795c661bc3962820c95ded6ebbd9928377fee2c3fb96d2aa1cd934ce066de57fb931ec4d0682364a19f593327e0d92a0ab9ffdad9ee4b09c6f9535f61d6e2dfdcf61aad33a6bde573ea938eff3926bfcf74c84c0fc5d378704e37b30f66eb05c1ade0d936bc92ff9f494ccb7199ee54f7bf68c1b00eafe67b945e609f808dafb8de4c9295253dafdff0d56a8799961e13961c16b604fe6c6f3dc3326eb6bc358e03cc8cf7e493de6d2a9c4146215a92d37c06e2dc36f68233d7d5e059bb8d7dee4f26738933ce0fdb36a84effdd2ad7bf9ff14e7b34c138b4fea7815a7e6ab9c56b7124f6a39fee72bd7e2b53db644bb37ba3175edca4a6bc88ccbfff9049d319f)
(pk 9 34 0x3d05af69aea0ff9c5ede36c6f039eb958e7f8b44e99219cd7504ee43a5d796727b5de571246ccdcff73c79aa043bc6aebe4fc624386d8ef27f1985b2a1636a52f6d183de6ede133d0db946f9ac75cdb8d7c78c668af92bae31290d87295bb14ea5f4623464f666bcae2f04fcd19fc36547dd1caa56fc2310f6c75e574c814aa6ab9c362b5b9135f0050f2b7528a6c5a546ce5ce68cfe2f3676fff062f6839a9922773a4fdc92a304fcfe1b169a3294a25cb752d79f5b330ffe8f168a66aed09cf6186ee97b1c92bb7fda3952acd45c2229ba7801c3659ed4e514a8b4989902a4497f726fc00faf26830d24fcd7b10dd982d32e48e7059325d06398d09c7b66b76f0de4ded61c2661ffc6cb70b7d6ee4dbdfc0ddffd149f92e7295afc737b4d53ee265447f63e653b07effb13fe167ff393fddb569cc0b512861ceccbb4d14f29d4626b3556ebf06eb6a73bcb77feb17e070dbfa75147fe09abd7eb96386ca205ab8b457b543bd743df256058b488d51bf9c723db1259f)))))
(br 118
(br 170
(pk 9 20 0x59330f69553b0d8e24e409af6201d5a1b5b6145b671ce1308e3ba9ec50d64ef169467d85311ffb9a6f02462bfde19f282e315b0d3ddc8587835a8b5df33a7fc8f2de039d446c743d3eefae4f22f162e24c4d7b02832bab42b330ce2c4d03641c7945fc162749e4865a13e4ee565ca23a2131b0cc058579a86e156a2dbc6da1e1fb447ff6d1879686fc8c5723345bcb38f6bb5fed7ee10e9bc2b3339bc90d979ad17ba0c3bd7796d1647a48f9a69eb11add7ef33a8accb47513471eb49fb2e2bd1e2302f35f93269769462ca55df957646af353d5c1691b456ef21d28805a58904e44fe1d66b7835cfc62360dc29a4ea62d7897c32ddbd7fb1bd920dc5604f7bc488ff96df87513b77f057a44de57fb1be53bee579a9dab5759445772b1015fc63ee3ccb6dc620257750b7c965bcbf1b1b123627be4459230db957fa59fd7)
(br 191
(pk 0 0 0x0)
(br 182
(br 156
(pk 8 24 0x3449a4397656f353d0610d16479106eea955867502b138880e83b73e99765af95e3a25c8c11008eb929a46b77596fff065ef5599403c28309a505896ed97c7088d83a513e8c735ff2eb4df909c756ed7e2359d1130af23f321e7998ceb958c7acbf2f2ed1ebf1181038b2cc5762b6d9e6353ae657089badd1b37257fd35afb952eae4788c53d06db570daddbc1b9964c0a833a9b6d3cabb25ecea688b1cde378e2233be7f672e180e27cad7efa44fc370c2e988c450675aeec793c63f7c072fb2ee572eee4b9f25e9dcbd7fefcaf024d02df69dc1)
(pk 9 25 0x174bb9a31f65b2bee34598823b2f2795d7a1b15e2dc60a0288600deacea9dc118c023fcf86b3379770e5866371def389500f9adfa68ddf338bbb13e8327753b11c0e2bb0c7e3a9e46581c3a1f88d7657c36a773e0d1dd883b8ddd6f5df7b1d475418de3ae707415ef45de9a31ed97e5df17958268223027effad9d5d6637a7377d87a20060de86c3af7856ff95597e5a27b5929eae7397aaecf7eab27c9f021de2bef877b17bc6dc5b445c2b412e987d6735f8c46eb2627b0e3ec5d5b177bef7a2d36d1799a27e09d57689f82c4f80d3dff37a699c9f7ec8dd51a86eeb0cf8e1d4d8327f37a08bfcdef05e2cc5e55e2f5050657d75e439013882ba4bab84cc62c043db6c7b15e05a20700f048c796d8460b11dd6c7418998a0ab80dbf44f95c680a5007f202eb250db0cf667bf16d0f53b1198e23578bdd63ba417b70db5fc12b9776431fac700e1f8e4265663c586eb7b9))
(br 119
(pk 7 16 0x1984677010cee56233d38c6e1182905ec232b97b04bdb2ce4bac457231e8d41f95608674edec7b4102bc95ea18dd770ace3234d98b9d9c874376bd1e3333a08c4703ac82dd63d998d93e9c91e67419867a33f303b89cd2113a3570dac9181de7d7)
(pk 9 29 0x77177d23332ac99c8f33994bf834abc6f4d2674ef841bdbf03acfae2fd07c5ca1fb2eb2b882c6e65d0619c9f9218ce977393d7186077088e630d7af048c0dffe8f79994663bc95371ce75e97beba0bad72cdc11af7cdd4bb6519fa64a0dc26cb3427334cc3bbc403f9dfab904332cab842ae2e8d77788f54763b4fdca130355d77478f505e2c73139d48c2601cf4465d70b3de965ffb09e724e5ec3a46d7ba3187324d5739e603e38757b822559eb42313238cf4728f9b98e4af7719a55af5c7bae531d5c23e165c3a8071d0291bbee9a563ce13c49dfb3909877918b8bd0e43f2eae24623afc9435972bb3700f3ee5673ff3c57a82177965d309aa5d672ad47cd0c7230ef17757919fa636f48cc67448875fb0b75c9c92a6858070ef3ae5d15e464388e0bb20e8c38f65c0e159dd8e3a856755881c038dc03d3b3187e23f390b232fd354403f9f5c88ff9d71c7b593c488f40e11b38ff91f743180e46ebe72517bce237aed29f3d95efc2b331b)))))
(br 114
(br 170
(pk 9 24 0x1bc094d797b8b76f7326f744bf39b60fc694839a762efc8dcad6fc52cbad9e4a49a04b6f635e4e1f04ce77cfa4a025e407bf7e4ab7cde39f837675209fbb8cde1fa54ac011c8b8f6d18b7d633f98df117180f6e5fadd35ccb77f0059cbfffbbe6d8049d2ee013d6386ade7ec9641337948ac27355765160df18f73e4e49bce7565d72125dde236c5d881c9c944d1acbbe1390953fb8ef2492e7b0fc2e29029f31254a42e9f7d1f5354ee30d249493913221ce4c0844f6b72bd5a370fc75730efefbddc94fc109c8095f0d0e53ea72894c1317199dbc7345b2eab5b977413d090c7efe413395d9741aac02c56e597b3f8cfee1fb7c8cda8046fd1a0f6088ca4db05fa32dbdd8e1ee5c7bad5c68b775d47b04c087e7fc1164ff8244ae7d63bdee3259a65c65e6925fe0e27aad76cf6e30ddf82902e365cad2ab21ae7e31c99298cf6ed9be1b37ab577812525d8d5bf58e00f8c145a86ee97784e692f2829cb89cdf97e3665c884fcd16db2ab3e9)
(br 174
(br 116
(pk 8 22 0x6d63c9948922e5dd7e292f469752ea739ca26541cd1e82c8329c4e09df82c9729990afb1809d89cba5176d9d3e14bfeea1a7fd1e161370ebb47cd33dc88f6f09a95f87af6674fe5c62635cf5421c9a7f1c52249a4bd9f3ae3910ce49b2f6cb936098fd35f8eac6ed82df41a3ecd32ac9bd7226ae1272c492912594bdbae31a7592601cf4278e5ea8e137b65cae510fd124a86de9cbea8ffb9089ed647b5274d3aedf271db52bb5c82d970cb7c6f9bc6fa9314f877e902d5c6f8df573db1ef4091df9c2e834de3)
(br 171
(pk 8 29 0x59d5bcd55ea6a544453ca939cbe61c82ef35532823060c296ff7482f37f8ab8e3876395e5c6f82ccb4eccb8aaff21c3977416659905645f47d09b6a56a763db7c35e7645cc137c8261ddd05dd9321a6570e8327237fc576cba69f55c264e535286f72abb2e4a223d2a82d04d57746c1359438695d349cb38bd387675392bac3924934c87a440386eca0df8facba08a5be15b284426a57e83750ee166abba67ad)
(pk 9 28 0x1bc6f15ffeb0e524c2941a6252eb249fe486df3949407189704e6518751ce6574786c5ddbcff2436db1de64c6f1bc9b8c90de6c70df88ca1d54bcac3924453f04751a3fcde16953e8a7cc75d78779bec4f212412b827fe56290161b14bb6ffbc5bd0e225577c6bdce49114397c170e4f9e95cca4a7d1702ec5df2905d0ebbf46e2bbd24a0c15609dfd60d7b32b8765c995c9c9f669e67b3cc6b397a2ee82a4ce9f0d8bd27ffbf0882b266fb1ddd01daf2b8f5ca93f4184fb62b85de99eb463cd72a68bcf64c9c8c548ff931ba54a23d1458e8f4ca54fc106cfd26f3a251a068f6a5afbd02a7dc3b6ce8d5c7b6526e5cfa136f99c2bf302f277a1b79bbecb8f4cf7e0bbb017da832bb1ff1726c4aeeb49e1a5293b8cbb0b9459c95c34ac7b5db1c161a3d8dcf9ff0d86f7c43b7c1b3db38cec70f42f32ad0586c9f491ee4fc7bbb3facb06fbe5633b7df46da6daf27cac6ff7c34141ea92abb67fb9506c7127febb1ed3ece3d8d14a67acae20a1cde7b2b86932644c22cf2a37948a49925be291fddfb59b7a4a264884ec6c2334f65576cc6e32b93e4c95c3df83dbf37dc60495f9d9)))
(pk 8 28 0x1ee5129559954afbbe6f86fad9a3826f76c97755567f6ddfde86c4e11847ff06f8e2b5d286071cfd97d7c6f9ff0d33d0d89c0743c7e7fdcb16099442ef42e91af64f1d5391cfeebdb72bc05c10fd7e1204f1937c863bd7bbd92a1787e9c4c13bb126a997231a3bd03897a1ebdd7ce531bd9caa2e33a8b8e980e4bb1d34a41bf197fe64bee3d8acd57380ec725c13f4c88c6bfbf7e52126bdfc6f6bd0f175ed93fae301d890f4d106695a3f5905dec527be55e8aa5f61609e9fa095f558d1aa4c9aa3f32e9c9ed27abccb844342d2793973f2b08a6afd338123a8586cf77e2e9aa1ff1e9)))
(br 170
(br 106
(br 156
(pk 8 24 0xc4eeeb5dcb8b7a543bf99f5e21892363e5c04e09186371b15898339474cb9fedd565baefb604b6c6f4d1c4e5bfd89c85ccbb257e5faeeb70debe31ad4b73a9642fdf073766f02471395fc1ddbd7fa43bdb677d888cb416cd2886dd611abca46f0b5488cefddbb61d75868563676e0e1e0d88fc4692378a430de77aef1df17d7bcc37cbbcaf359b928a5f5dd6bc44cb6f4186bcc363bf963d236206959cc578b4873bc63d64d1c9293135ffe426526f86caa09289bd64f31c85a7798c75c1b43d3921eefdf81)
(pk 8 24 0x168d25b720d4d37bd958930d2196cb9d782475eb1ed72efb98f715fd2cba3ee49a971b679d29566ef616b4d6a3926110f0af5fd23796b5eb70dcbb9af7ffdee46f4f9a4138e38ab532c141c50f3dacb99de728ac3777cdb2eed782588c7b2511461d479d5d6b921effabc3f0ebc8771c8b95f0073ba885de776215e27277c377c44ac4872f21d209c24291769c703638828ae23065b3c63c1e8bdc958739a371be37d4bfe6f0c54aeecb88b84ae658d0763d061b7983b8d9cc97146632be1d16ba347945064c3be7c8c292673f10f27ff70a6a0c235b4788df80b91b134814fad7c9a2f8e1b0c4b787ac74c3af05daf132dd905fb6bf3b6370af6189a0c34b765dd0e4238f5f8edf3a63932ddc964886db61e86de4a295737b0243c46172deb553be7))
(pk 8 28 0x1ca7281107ca691a622650d4d9378653be69641737f2c584d6f813ea7d06f7ae28f7092556cb92869bccaf715fa42415fca52c2e94139df06f49924e5973e9bcb316027f3106c9721ca4592d44ae26f6386b2e8b3ea3dc27fed8fb34d14138ef06381261a7d47b8444a4ffda9cef272ab7bb4597795f84b385795913b47495f4d2937f392ef418747da3ddf0d255d916caf72db1cfa62ea31bca3c34fe5737a6a617b877b7d8e02eddc817f2b9730b2360d93024e431b2d2fa49558fa2ef7638a4023bcf4671be06c803a5d45b76251ee165cdfa7e1befb372182e4e49858cd2fac2a09c9b72017323))
(br 116
(pk 9 24 0x472e95f28a9eb8824bec53b50f393fab3e21ecbef872bd05071b91ddd7a16dce93beb904b10f5ff3da0c36f5d1e5776c1a5e4cf5efcb97fca664b3a57cc57ef5d7aac4847889db6eee7f95ce7d565f3847172f49f02a1d0f5ca6ddf475d9677df57e171310f323bff619440a7b7098fe616a95fb3923dbde21de3542c3b72659348e3f0eb7a43e4f1706d96e3e907572120b42ebbb85e39aaf10fd9c9bdff5f8fbbc8862752d8e9aa9a238ea77a647b712e55c37fd07fa9b93d7f36386dd5355a4ac49df6228b39755278ddcf4e2928a9e61e90ef5ae105ee4bd4191ce65c8c231241913d8bb3d4d7478e5ea0d7247b786da5c2952b927b66d7fe0873bd2ec331cf4639ea0d497234c77b0f5768f774c74387bff2bf6cc761cc9314f2677576439926da908e37cc7feec3a221df0d737e0719761c34267886aecf4ffb14fe681a4d5443bfd32ad520ac9c783d27c2290f4987439bf0683f7b4785d7e44f5c4c6c1b227ff83662f3d78f68f1321dce7fb783bd4b485ec30ef4386932f7ccb643fbe1399098b43b72691c88f22277f4f63)
(br 109
(pk 7 28 0x2ed7bff1b65665d30ef49c8ff091796c989d6d4c975ab464bfeaea4b95db842c47007b9325d6e19a30dff2623a6bacebb99921f75cf31493951cc879de0c09de88eb8b2e9561ffc88c6f2ef974929f76cea3bbe83bfae6d9d57ad2a72d88e5775b0de6390eb7a5ebec7822bd2e24de69f5692506e505bad760907b32af2b9dc4767364b2262e917b)
(br 193
(pk 9 26 0x72cfbaca4aa570584fc7ba8bc9fb23a91708dbbb3cf2b1c53343bd3293fbe0ef52fa49ea709e6e0b00f3e3687e853f66da42b39479ddddb2becb1129961aee76dec5a3a8e9ff9f07eff95d96efb95c2e7f722e1df61c03a8bccc41d61ede577982e93c9c84b0c278e2ebb67bb91bde47409510882588de4d2f265655a7aefbcc9ac58e09bddc972a2073941662756f8de3d930d19d419547bbb3fc6f6f888dea2e1639de7d30c3d1f82c6da88de902e7552eabad3e512db5eb0ef331e71443615eedff2a99c5349b2ec756a929caf21ce55556d90b6542b936f8a5660c1b1df1e591a5cf093477877ffdf49a1a441abb21dc22293d2a5da9f33fe5df98e7d72641ddbdd5693a8df86bb639f4c60918f76831b3bcb2b62df38ae3a1685cbbcea74c8e7b07748eb279671c526abb932bb13909f31af5dfc8c596dfbd)
(pk 9 30 0xff2c912a4445eefa9cbbcea6f05e90c510ef52b3a95cb49e13ff9977a5ea5c4462dfeb96472138302586b91f965f4b34f4781dd885ece1bbef2b8bba7f84c882e2f259b3237c7b8457f583bcdc706d061dfbe0efdf9aeeb87d73d71bc6fc4fa1337aef1ff28a3d674db0efaeedb8487b926d3c59efae43a1f96cafa6d4f5ed8701d17b973888071b2be4cc794e125d419f5d40efefd90bc9faf045674bae765bbac770a9eb90d255ecc94bbe9c92a83238593b85c9ccd7092e1b53dd695479f409e5921a861c8ef7595c3f30ef4af3e977a139dfb73351e131b2723705cbeec135deb20a1107457b2ad63a3cef3e478623d2bdb647ae252ea3ab982e169f4d1128b7b1c398888ebd2d95e1d6d82c2229efb24bd44e4b6461b1efd17105a3cea1b6d9bf76135570937ba774e6ef8d0aa5b0079f64927f7de4af77ed92f5771bdccbbc7d4e4ea131b538dc26272a45ae1b97b0c5bcea9a5d6ddd1d72536ef722249ebbc9f7d2726be2e37b7cb92e261cafcb0933475dd18f721d0b9772729537cffb3ea90de9099bd1e4fddb844447f3))))))))))
(br 125
(br 152
(br 100
(pk 1 0 0xc3)
(br 126
(br 112
(pk 8 24 0x2dccf8e52ab7bd43688ad7e4ae2412f716ee9b374fbde7ee6c377122f04b2c57279c6c6011738c23746c45aa3a7c3f3986ee25a22b7b96a31d9d0936990ddb7765afd970b8c48ac1faa99866993d19d7e2b214fbdd9bb47c878aa86e664a62ab4f96c5a1613e95b5ee553d4da1ba92fecbbfe5861ca3c44c4e8d7121a38b6438e7b8bc44f3df296be7bf1b1d9b9d405017bf56532f7131d40eb617969df4c9fb9fb700a4be38a31e87e18993f3bf7c9e7c4e377732402f887e0700e3903ce00ba62ecddd199c5e2af3a8e0bfbbac422f6233f1b453f19)
(pk 9 29 0x4d1bbea3fd59f1c927d54fd97b73dfac679512df50ef123c40b10980b19e4b6953132e04699ed68a9eb89ef7263867a385de475465576e630142eb88131d56faf88b7a3b4c744956de8f0cf2ea477ccccebb5c89912d10fb373893d084cc21331581465962f45b5ee25eed1718b42c0cc6250a3cc5dfe73996c173d597290fdaf15872cb3fddf47b1c0b45c60b178b47b063be9b05c68daf8612fdf3ce6a9d4177d56d5bb43a628ca8ee316ae67c12ef13325a33b47ac35c4fa858bcc62d51d5a8b6bda24491002553ea0bf9648ac6763db99929a3568eb1fb48924b44fac598c7acddc732231e23c527cc5849f226ce19abec34a82250c5a919c3e298f1cf3e19fd56c3378b6cc865f387e1d47caaf771a3fc85b4457ca7a547747ae23aa9266ddc489f3e5c33aebadcb88e24868fb44a6acb4b766efa86e4916d9c17191d409c6149981630abb778ab421c590a543352028cd1c2d65d19297d4fa8edc8276e4fad82d2a99319080919b4335d76d59747f8ae28b4645e6753d474a9102d973c67ca52df84b6e0210d19013ba366e6abea672919d9))
(pk 7 20 0x464071ec85bcb91b698fc4bdde4cb8bf0932e4ce64f96ddf3167359922656d3ef7b8925bbff50b7f50b0d6fa00a47f5223dfc4a5c4fe182df58c8c56548da867754cdf9192eeb296d026fe7619bc7780e5104bdcc37126b325db3de328f6392ecb9d4564ded1b33)))
(br 94
(pk 8 28 0x176773fdf5b96186c1b22bf0fefadcf12832982ab004a4126537bace66b7b8b79cfad6b8cf3b31f516ecfde78bea7337888b6fe7b977527a988a42e2defa7c2935a13ea1316317121c9951eab5d99c4c364b7bcae034e7d48c82448de46733ac984cca63c48bf23fa84ce6e2669f5b912dc49aa635b95f28aeddf3f88899ce3e3985f66134d06f893d4a5ef318d49673a8a7db32b889fdc7e42b86cdefa899ac34f525995d6043dead35854794406fd9ccc5e1997f16feb1daf6cc34966572b69bc44b6028242529f9b05cb1f73dd29aca2fe9cc5ee78c8a79b2d92a2dd69f2101410b22c853eba6ef)
(br 158
(br 126
(br 103
(pk 7 23 0x3a60a05c79fe8b04c2f894c84e6d4709e557bc1f057128f3fdc85dd98d5367fa9d75c9299225ca6609ef1df4a9dcaf8b5e6e54e77f1c450468b6b74b30ab9da077757945a093bd7590447a1f1db5ef7592d56c2af548874205b1de5d54cb6ae67c7fb22109)
(pk 9 36 0x1b62cf54f955c4b2d2aefaec7aeb07d321a0e35693925c913a6f76c625e2bb6bef78094e02c34cb1975c2c7aa96274580a07061fc53ae495d707fc83f62fa33be7f9539cab21ce7bae7ff24a989134ebcf87543d7b4da447a6600276de999bc4ab3ba3202951463d26136180a2c85195e957e2a427b30072cea4b8eead07d87761345d3c27712ec6bd626cb7e278c5cf91616d6e42ef8d07cce649923046d3fa53e5dd2b53aed9f4627455eb26db36f1e8683e66cb3691712ce06adbad171e33842eafe9ff045b1fae4a64ff66f16d98b5716d5d64907d1ea7bc4162202198d25e388722f6bad271eb1dc4bde671dd1e0b4cdc80ad8c53e4cead9b89d5c4c91e9067c3db91b54e53a165885519fdc91aa923e920f48953cd93108128781d059baf5733e6580fd71620dc43d3319c52feb71ab6b0e2d4e55ad90577a3ce53a0bc43e61ae4844ea4e6499c672a6d45c79e213daf773247aa7815a23b9e6e4f145c1991e466c32d8f67cead9b13a9d5aa75cc6d14aae44c2c33c58ee46fc53d58ccde4b0e52a0213c4bc7233be0d5f80e951f63fafc7a5d055ea8e26c675627808a4b6b73780f96d49997d655cf88bde9392c166711d9))
(br 165
(pk 7 30 0x2f5e46a5509e35a4e9547b2c394d75994fae70d72bc49761aad8e4fc125269aabf412ef2592d92d94f59297f58738cba10d4e7d0e5365257ae42792ef16182d5602e763a0929fdd519)
(pk 9 35 0x1fd8f049b08be8d65ff9728745a00fd95d88a6a3e667d0d77e6c3a2d1ad2a134eec36386d91a8175c1091fd36942bebf11719999496b2b61a825747df78f23fbc9997453f192d1cea125b1ad6eeb8b46402953fecdb4c716ccdb32582cdb11aec5d077115b6d1a3ab28b6a49835bac58ea2b4a824bbaf2a8a4c71d4cc2d3aa90ee94ca4cd9e1426190acd30df8676e00a7104afdef23eca3a3ed39fd5d9b3ca2d0f51da21d718acba35bad2a0547b46199ade97f72558c3b6a954d8d57ebb0e5651e653e92c4f04f1e6cbde6511b66bf6d1fee4ba359732bdf6581189f05cab2ef8fe7731d941203a9c486eaa79b32b6a3b8cea6bbe4b3bf6e6d8eb0f1cf36dad877f5276cc6b33196e4825a5bae9b6f43fb663f99816c3f93ca1f2a5be593156d1b9572cb6d048ccbaef9a8eb1e137e435b526236182496b2ce5873ab665625bd472bd7af890ee9b104ca67c749cfa1cb0c6b1745d03adcca65cd99de8ba462ef7c19f9578f24b7a5fecddf755713e88c336d2bdd53ab0d8ee777cbfb21a5b820404f97f096e53a999945a4a5d51db586c7ab5c84f9f)))
(br 164
(br 126
(br 176
(pk 7 28 0x53a6c8bda3522fa663bf36d4f24adc96c710a713787bb32dc883eb2211791c238d4a85e8f7f0dfb5a3088d8ae68d2802daae6725a32c7755c67f75cf988ae5f98c5a7dc62e8d22cee68d64661b23)
(pk 9 26 0x22628c82d63648eef8251f465c68f010d1106db837681f2f0be7cb7526d1493117bd1e42029fbf1c737a7ece01eb0457ece5fad8bdd652623369f90c5956954e131eb16179eeb60b66dd57b82b8edcb3c494e2f420229172adfc7f17ca85e16c5f7cd19195bcf9ee7321592e80f582ad3a16210ed5caedc4ac8d2e57e1b712942d639fcba87a322913c58777c14356d4e2dff4022e1309ed18a79b01bb35ee24bc9b42eb2322157136222efe7f376a8421b5de6d62023d1783647118de1f0d08e15d08ccb60f86b1b210ed3469511c47b31100adc9884674a4b6557f188854a50956cbabb16a03df023b153a3ede6d5b08eb7b24abb7ec2f0b7ddcc67315d8688c4296090dc05af07c4cd78241f7888b68d8a52cd98662f16cdb51e1a2ef7c4aae1dc84c5659b8f4364b33047d9c589b217251e1a47232ddcc627f2fe247f0dc123b99d16b79f08ecdc575224a7c6a5b04c599bc793e1f7b91fb4e374c1f5c44ea3def0e53ae4486c5f4f590affbf591eeb199e847951eaa72e80ea7a3c921cbde2b99b6613d2ada529d70d8f5d6024cf11791125562df8a55b30da5bfe7))
(pk 9 26 0x7b7e229a211121c3956aecaefa188969f22edaad16fa6f13231ff685e0383f1be24f77128be5330dc3312e0392afc6ee7a97e4ab707d34fb64da873899529c6719112ca588e3f38e4f3898f8475230cb764678e117123915c0935646a651946c024c34371115c05f5db6be955f9189e0cae7188d8086eeb2913cfaa71adb4233f4e25aace2713caae8fae56e8b0d513efcb41b5b80ab535caf795c44dec3759af9f2eac988ef06df519118b6f5ca9b04f621bb5e0db993258bcb6425ba52eafd34de225e84f2d04f25b1c666f2d8885deaef8bd47cb4e667e269b718f46642226f8b027b6a4437a68d44f23af556bf1323072222f77c36b91eb6afcca3375b9494086b04606f67c5b8cecc14326817d291755dca261b64b35a4ced109b69f8903bbe8112e9aab9913719194e9f8b331746e4a2d09))
(br 176
(br 126
(br 109
(pk 7 22 0x95164489221b442bf59788922dfd17ab91692ce3d488219e98db3016446c4702e3c1995d3fd7b54f0bc3517abd39b65426e980e95159eaa78cd8623b6c644a10c5e5e7f3d5ee0547cce5d7ae9ba718736e1a32b7011322de494470d9efa747c668c80b69a8a71bc78958d48522d2f5953c925b66e3f445b452e9c58f44731bca541f8256a4ff18080ed13186c4723)
(pk 9 29 0x75a2c751fcb66489fb27a8f87a0404f322d4593f6f061ee396ec71ac322d5cc622edd49040900cc97d9d4d547dee31353cb19fc03368ca9c6aa320234cdebed0afd6f3a259148d7cb6b0d1e298b012384c133bbca3db58bba5725a2d6e521a4412ccdee733ffac7a5dc7da3c3d226332f73ab8c777bd868f63b6bb6cdc6e25f742ba79fcc61e8599c62a4e7d11891c03db8d8ea25a7c22029fb2f775836ff4798e1d53a54afa0db93e7d96e34c73275a945a526c5dc5cf8095cfe63688f4b71a35113792ecc1b3a8360d92cca595d16313318953d09d044ab7eb1bd492a5a2937f2430e33bb208d2ef665bcf979d193eeb249eac36cddd0aa971f9c639276c5b373c92ca9e44306cf41b238f54ac153c4a82ae4fbc8108e82ebb22559a713e75ecd9b99a9d969511cc63d17b388b33539a3758f5bceb05e66824a366712e38f52384302fbb337911c950e25c28bb831622f6b79964a2b11e54ae1ff9eca91cfb49499751a8427f1c4d0e1f82c396d4c7492baceb8c3a8b0c26483257d069907d4e12b1ede0d4b5d94e572617cf86757cc98b2381be7b23323))
(br 154
(pk 8 26 0x16d321ac072678db32e8143f5d999fc942b4dbb98669745b04b6ee976c91ceca3c264482ae2389bb42b8d9ea569847a950e4a45723b66a7b2865daa186d1e232718f34ae6bf32fa023360aed889b8c2c0c39325666ee9ce0866ae8f1bd3594ebb213d99dcb2239870468655941a0cc8d4aa52d9a5026cd76524a94888fb76c36eb4f998688e5e41294f8152771928d623b9d66fc1d5756c5f6e26afd3e1f8f45b7d1799aefde17e88a42d2f2e87e253eb1c082d2a17df9ce4a9847395a713ab040b43b5f31c0f3e3ab8d2716814aa35bdca5fc0d8dc571f949a906dc1a4175134f88976961b32ecfd7)
(br 118
(pk 8 26 0x1f65f865bb0d11caf9bdfd5de7c266ac30d71c9617a5668ebe24f37f1f2fd3e01f897538931d77443464d8c45c7edcf79163ac43ee3bd723136084cee673786c16e490654310da614272295134183dc72384e09185e824a35f5c9af5facefd63a0ccada4a737901cc3273e31883986095efc9f4204950aeeddd2ba3d3e1b5f999341b5f81252622f7b4484339a11f5c33e241a4649f8996e2c25f5cebe74fb2beea259534485bc0293212595f111a98b46017d73786cfae6099988cf83ec0e4b6271a90a7c03c5a696c5623e45bb70996cde7361b1deb874a293b8d2af231f122b8f9ac4a92955ee6b3e814afb9d36f25d179ea623372446429f7f)
(br 114
(pk 9 29 0x135324293e094aecce051f3ac369f2597a3cae1a65235d4b75a7c3901d761fbb6f2ad05bde528f86df4bfbda939069f1548932f20b11e51081d4e339190669d601038ef6d5ef37c7c0234aef7b20bc5937c482b4386949d4fe9d403cd1ddcacdabeceb15b1b1107364ea703bed2e8ade52a8376c892902cae24468b26b71af027d265e50e8f7bab56be6be3e304e3779fbb637a5ccef78a40e5745862052a9f01cde8b13237121274e24c57d7a3d4e8b2dbddc48d76adc74026314f97b8befc6585c85e41b6bd96433e510285e62a4f37e0984e09dd4ecfa411eb6ee36f20720c3a4604c91885a3e68dee5d0824c08147d8bc5dc0e5d39a3ebf0bbdc5dd6c23ea802a50aff601e7dc4a2c9bad43f75286375bf38f21afe8ef0262268f52496f5ec7023bc8976d963ac08d954343bcace64d5a8b5b88dc4bdf8c4b8b28504565dc3ab707d7e5dcfa86263502f586bb639d05655a4b71f59c716b601029de0add4b6237294a7d946f0d7323e02eda0b89325f4010ae08fb9a233ebdc9f1b0eedaa776c369f03a2dc6e258934a53ebf47fc9ac9b1adc6c3217f)
(pk 8 27 0x4188ff38aca21725f5cfa952d95f4f9897e06e5a4b8f4da369941a9250854e3ac88c344acb75b117ea654170d06e5b78c536cb220ee1bfeacbac43b57e3580e591a1dd5cda946d3bb7807f5e7c1a4718bb61b9aa1d288b40725d7637bac46992be1974bb1c9fe592ebba2d0d94e39352bd75f8693027af4e17ac8adc486ec4944a363a8d60a7f0bcb43581c30b94eeeb39806ec7da6d1f0c463a1877c4e6bc0e1dc8c177756d53e096bcdeeeb176c3ae52bb6afcd61a070c47688c325021b06fad0a9c7e1af18cd5f9174c84a4525aeb2fc4eec0a3ef73f8fb2d9a345f9)))))
(br 118
(pk 9 31 0x189896d8647e2c66c718969518b5f71d6331681fcb928c9fc44f70989ede09e7b827e8b109e3ac398ed18279a38fa2c63e427cbb47f2dca9eed11f973df156f24d75cfae70441c35c92b94971de330f7de19ab8b473f93c271e3c81dcb2a095889e2d448c47e1ec5893f7f3dfca5535ccc71cd21f7f8902d44f947c8f13d9cf70774a8c8af72f2418b37b172a54cebf42027c9f93792110827ab9fd19339bc4ce27c88b11fcc7bf9b8ea1abbf16963ab1da33e4187e28c092a63ed44d434fbc55ac339cfb057e63d5856e6420d6f0147e68cd71263fba2c8ce51fa65113ef63846ae224a5b011b1284660b5e63a5728096e45d4de4cf72b4851efdff27bb9406c39e4d4712952cef9e4449cd19b88b6f7cea2ff7ca8fb0c070dcaf49cea4e2cf70ba4edb06c7a9ae5653be05395fe5477c2e5a9387561d96f2357b8452df4145d4159b8f535af2a349c3efc80f58ea87d7)
(br 114
(pk 8 27 0x2b8f8af82eaf2dcd135dbc47a227fc307e1bd0a7c3ac42426340be1b24e7efa0c63162bee6ed87be4213d0247c0534452a7f7d0affbbc8082c12ad068b114d49de5d65733df8de7f112b99c4c63f28bb132b75b0a676d54888ceae3620a19512eda8042e425b796be09ccaf3400c1d877a8569fa2dee61cdbf30cde7f649ca574583e267d5f92ccfdbb22106ee11587054b87eef90a4e518f9cccaf2bf4fdb9567598efcc434ca28ede32098e9a015741aadf4de31f70693324ca8b719180fc37718ceba89e7f39efd9b8f5161b3e90803e1a86260547cfe0e88c2e87b2cc6093e95f7571b133775b24634e139509a58aff7de789)
(pk 9 30 0x1948c945a7d2fce252847ce712fa3f12f2141733872041bda5227986bff782572ae135286d06b711018c805b474d5d6485e2fa26ab94a51112dc91fca3d171eeae6a2bbf85a465939e337e148b8d4fe9a235c9bd6444a2023d0dc3f5ce27ca2c5a57b924a0c8bda1ac7110d9bc12b216f1243c8cab9505f3717386c4b29748515f5464d7d3452b9c6d43b8bbac95c488d64aec58e7d0da112e17255d9a32895f5cba64d2d14be82ec444ab3f95f1fd89d66de248fd5933adbc445fd59686e18de462782b0a62c956e7ff2968f46a4239415066d95e138b485069c4babe8fa5602a8c7cbf11f038f52acb36c17a30947d525a3561cd0827378b8d41251e7f5c7b956c937adcf71c4fa056716887e578759b8d4e2589685a36310388839090b8f5cfe415d96d5f88978889bf3d31c8c17648fa2781372317904a1c792bc5cff28b1c4fd70d18f58a528bb1742049777294b9cb9177625db725ce9cdb55fbd70e4f5faf0c62fe040a8dd40b0cbbb1d64de2e5772bad561a1ea500521f3b456e3fee516688fa2e5a011bcfc1))))))))
(br 119
(br 152
(br 100
(pk 3 5 0x8b494532b2d1)
(br 133
(pk 5 13 0x3c45af63df932c09fea7b9cd6a3a9d5a2f4d91719)
(br 95
(pk 5 18 0xc9131fb4749adef218fd0fdfaa32b8aac1aded5d06cbed1748c89568728b)
(br 126
(pk 8 36 0x851916e7d817e73cdb93ff5398afe921e75021399955aa80657df5c339fde63332dc0549f5695bbb6bbb84031e292dcfbd10fbb88b739f39d18b84329694c9397d45ab8b8e2c753a37d6dc4e664c42e7d79cc67f67c5a457208c64664abc7cae473dbe89196890bdf8c2198c5ad2abcb89f31010098978f3abed3c6333604aa66b8b138ef2ee1357b8dc2f70cf2eeb1f68f5cbde73c583b8576c1d7f8565e29ad26e8629879a58cdaedbdd1945b8da2ad6200a931a1136051657d3242e610bebb67c42d26aab9f52df30b733da8c95c05c2222d5c86ed7d1c5709c194a2df551c21a7c9c90aac66630bac919e56e2d36967498d47215b95c5f561700e059b8f4397b)
(pk 8 31 0x26a70dd2799b8c5ab892ea783e8f73bc5568370b2e7d4750d6664d3645dc992b210ad13180d6ef10ea4ff508bfad3b547b2d06b1fa10a835cae2223f03a48b1729c3f6cf38f6c350c374fa2c8b5bfd5562d3d1d459d3f50b89d3f68a71a75ff26d86fb4af9ccc6952ab9da25171b0c5ab90ea8e349d5edaf1ec972968b8d9742034a8742e730cf9cd61a7ea1d28a8e633399090eaf66db9c1f41adca532e1448da6b4e44b87a9933943fa94449b316c3368856fa43a2fab22e0c5595110cda5f55c944445e1b01cb913193c9ec04cdf4ab8757b45ac8e40dc139716a7c1f249fe62e351d4e42634c97407178887565a47502461b7deebd2e12b872a7a3c8c9f54661ee35b874af161b4a944dace22cddcfe61b72e69222f41874a265018cb3759ad)))))
(br 158
(br 126
(br 116
(pk 5 16 0xd766ad8f7089cf99fead291d2af5f53ba35c9e6c68789ac8cce78b)
(br 118
(pk 8 24 0x22ca7bba19ed32e3ffa458f28745d3d65ec7f60f991fc256a091137fd4e5e60b6b8445d553c2b45dea3cf2fe1d12e5dd5f3deb53c90e89fda7c80c727ca1685354773d88a322b0ea9fd3116973551c9bb71e608132d8c7e36c4e5174f29f653ae95672cb93964824fac8205a0d6ad17bc66e1e710e3ded04f6d91175bcc3ec4bc58973d1faad823fc45d68f79bdfa2059e28f7b1ee0b18d)
(pk 9 33 0xdb187da4ca0c7ec11ff723d63dc229223dbfd75c4e9254f1fa02773a1cb0d2a3adcc107cd1a3c335ca3ddd3da93ce141fccf682ce9b467b6141fb26d3547461c11994d6b84448cb6f982266961991e97595c9ed97273b6f11dcea1d19b18d0833e6d81659fceaf707f031fa9efea3c449b01ba9b6f7da114b4e43fd364b690ce4fb40ac37383ef7a9e0db20d528f0112cadda7b22e15cb247b36b641f7f58664a8eee99c774788a4e4e5ef05b0a294b06d68f772007c9aa2d2eead07e0b1907c27a597bbba87ae5e2757bdc239cf307050f5970811dcce9399ca72c30592facf736c04e05672e48f7dd017faad3aa3c8306a094964a60fa60d53bfc994663c3fc1e706e14821f39c27e47f699f25adca54e67b409bff95387484c69575a72e1ab1e4f2c4f0483a586411a43c4d3ee8c1f3a842998879a50c1b92550474276f3e61fa44f2a7134654ed8b)))
(br 116
(pk 7 25 0x3580ed3161a021c9fe0b6184f5383ee720c9666ad4c95a3d84fd9c10eaecd4ef79717a66c6208145a64995599b9d9739d8d36a41be624a2d069923e084f587221ef669c83a00b2edf1abdcd36547479fc9a2c84d2c67fa7d360fb288204dfb9)
(br 171
(br 96
(pk 8 29 0x1568982f1f2b75eb8cf79fe64a1bd40679a75c80ea78a194326df36d3e9b5eb92229ae153dec347b2f794747f416a8b483190acd61ac3aea10f06b4b30f0662b798293992655599c967511493942c53e61fd7a664b8bbd32c9aca1f916807c653cd4359beb2528353eacb9c324eb91d15e3ac3dc91a897ab82558cc2c5780c676e7190fb978b0c9747cbb80eed9726b615e6227f54943650b4ddc3b19da29f94f66da789949be75c1659aa33cd8d51ab7169b4dbe3cb904e49c659f23f5e9363534cc890e867192f4d7b3)
(pk 9 34 0x6fd0ffb499d3ad46506d9872baeeea9ec4e9ae15cb2eea84c0ccad55e5d09eb9464f553fa684f04699def3b6044f579770868cf4dc60c8ee1341ab09cc887f4dec0d26ce74cd630fa74f2ad32095ea90ab7b5e8251f2e8d63bab60a5f6802f6b2966d59830af83b3709b72e3da1fd18f7dd050cc2bdc62de98755aee94f72cb8f6b25cc1023db1a6b85b31a162866602cb9b766e1293bc3305f98c3b2832e92ee11695eff729e6053d910a6090797ac1be636cded65d51d330e87ae4c635964ac128fc121f4e7f973d6e1578ff89de683728feee8b572f3729ffef0e45c8fd820c3930590fb93f90fab320ecc43deed208e4d19c91aca53794ee907662bcb36bb64965d062b2e8680b7c1f80468d6b0ef7758f4c9346d9a58f652b0ee4aac7f82edb183f0d7cada0b4d339b393804ea49937d921a7bbfd9331ecda7fac9fd5704df79b84a506e565e9e1adb34123e437c66f6448fd0067ed59d3e11b4cc3a64b853665190ce0c263953ddd5cb2ee565))
(pk 9 31 0x4d8d6d9a67c96ea51925c391bef65bd3916baad618b40619a126cd4038a4ce8e130bf71490bf9fd023fca887ac15f951e7c4ff92beb0e3bd1f2e80a9c5a1995a325464e2cb32bfad7bdc3d4260dd69ae509b470f1fc366b28305d6a1cb92992be1593972561db33d4b2d98727f312b73323e7f8b2c8d0b56f7237c567ac3c52dbf2346ba591d56fb8fe6a559fc9ca11ec6b0e4673e632b4fe06083947ba6eb1faad61a1e1d4c86f9916ea27245ecd860b47cb71d067430e82841a1c7f948b358eb0f318df07b2b16bba8f80d96631ad398252d780775058122dfd19f99362e90c5a7cfe68ec84e50f581a1333028b93809266fb6b926d98c84f536f985a056ce7c82166cc5663110580d3c031f965b43df760cd8f50d7f20b2c0af17b9fdb45dcd6a7c8a7dab213330cf0c9b630e84c08720fa320152cb7a21db51ea7b8d85799e5ea64ba6f7ae50f20ecceb75265e67e9b31c98579859666b84f61f659187479d6656b0e73ba8ea356d8366ccef37093259b64e6513c0fbac4c6797))))
(br 164
(br 126
(pk 8 34 0x5d6e0bbdd6ee32bc96db7b18979afd5b0def3f8d5d633a913dc2296a95603d95e9710b458369c0219543925889e91c628f80baa93a9e57c122d4fe552f7080ee325447ab595ebdbaf5e0f801e2d3e62318d017b3557a951119d4ed14c6425c4f45ab4a54e73f31b313d4e021711746a78ee11ead679c1786a2decc637157b55c239484729da45bd8bc0468c922e0f8c41f318ee1a7b25b6d9425bb660d3b76e620baddaf9d3738b058096f2a01927a32bed14a24c6226611c2384f8f3fd7a09e441717abb84e72608fcf160bf67e6311d4bc558b7bd3823d3b184b2383e02bd5395cff1113b27b9dc7b558eec308f71111edeae145a75c7bbd523323)
(pk 9 26 0x29c2798824572c8e4b7e2dd6665eecc33f322cc43af7117288e8fb66ea7f7bc6b0d627ebd725ecd9fc0664912054eab0e4d78d913a9e2d0dc27b6653834db13cfe031afdc13cdb65035d345d94f8b4375c4470b272f626c6b49ead07e66b9272e70e80c5bef6e539b37b2f0c40337cd609efeb718ca9b69b53af6c92c162f346f33aa10475e2d43a1c80ec37bd6e217b7386dadc753589606998b329986c22ccd6f3623bbb4e2f174b40976dd92aae252239d5ce1d2bb1179391ac08e49558aace652da9fe4b113acc4f1703a96abc1a0536f6f705b9c072953862f712cbd5cce438ce4c34c2835d4e6a724bb61aa58c592319af618b665f2a4d95c26c42f64266fa652a4b0079d309746d942f2252278ae13c329302ab3198764cc17abcbb160b89dc82f7b89fe60d6ae03112ea6b9c5e4b82d3e170dc9caac5ab21b0923))
(br 176
(br 126
(br 115
(pk 8 26 0x5d7af6e2396f36a77bc1610c39792b8d4c53e3a0211074076b9de4acc345bac5e8401420e8340b0cac1d0ca55194f8e3db6e6611c4ca56e8b4c2a7272e71e988965e462ddb5e5ce353c91c5e3ba20743f2b53ca451b44462fa18eb04832143c045a1ca32f7b45c25b91c557244711822aff4834f072f113230ff2b069dc3b91b445aae15d16461d20db80da2a1bcc7ecc45c650f7f443c6412bcf9ea738115f5e0d43dfc7390dbf58d49f2f7308e11e9db30699bace8f8433f790a9e528249c5e82773c4a363)
(pk 9 31 0xa712710c856ee773a4b24bc47eaeb8d4b998174229b7e8c190687c994590f4cf1a79e3c25bc7866628c83ea7ba316e18561679d7b44e8c0747a13bd8054e9c8d27ba7910660573a320f8326234a6c9161994dbb4416e8c5a0268f9272794c91830468f73814fed10b85ae6b20cbde39746e3290bdaf11a6e9d6e2a8694c641773acb480b0d091c7b1f6335383e285746351108cf88eeb17a2ca43523571fe4d85cfecb2c3a939d966a95f169751f01da2eaf7724751d4fdbb4a1efe8db0bbdcaa52844aeda71540273fdce645f6daf60d06c1bba4fa723d35f4f05cbc3bcf6a42f42044e47b2f7588e01178fb3fdd634a42b33216883fa763148971ad263013fd3e3df9009de5b9114a1b21f63bcd52e874eb421169990bb454eb2528b16abc101a0df103fc929de14cc5a8cba3272d1da2387244a9e47d6e2f07edb8d34c5809092b6423969e2f243b60b844ff8911d18f14bbc83783039063a040290c82477183222757def45bd80c88bd90b8c1bb447570f6d23970ba313418bc00c0b9c0fe20d571aa2cc647b3))
(br 154
(pk 8 22 0xcf5e02b2174d9e20702e2cda0bc311c33e30089bda66f5d1e2f0bc3502331ace68b4dc1110b88e6d6cc2e7330f9dc24b4d88e19b28885f16b2459af5f34730bacb8cba22fe9f1864c5d821d4e717b36882febb5f3d73594493b9debd916db86cc7e55b74ca6d4e092bea1a1e0b16b8cca026232abe907e418349ccc3a521ddbe65021c93920e1817161b6cc65238573302c40a51658fb0b9cd369f272551aae9a41a87a2cab32f74ab9c9cf18bb5ab44b26b20974369b1f7e2b72b)
(br 118
(br 172
(pk 5 14 0xea056270ebc4733315af2faed29b3d72f00ea247d771eb9af8c465d)
(pk 9 28 0x213301f9117ae8f6bc9bd63d96a9e1cab437e8877b1695f827ae019efca4e9a2d2432ee6d9dde2c432a0ddea00e7bf25dcaf815369f198e8487fd0dc367a977029b679d10d72a411cc7c1b9e91f00fca3c440aadf10624b8b4f9ac19788fd0e54f5695f4e479417b2f0352df29b214f9d477b49582b8f9e466074a88a865dcdb6bc0ad153d362fe70d64e47b8fab4d2c4bb80ee77922d5f8c82161a159237231e6ae0d330dbadca238d6e4a55af7908c0343048236d0b8423577288e728e45a1be718685390e33bcac470e44d661acdc2c4ee72ee4c3a33b9186a45ca788d82cc6f25e03fc911d93adca2398764161aad1183af20b1c9e2c9272579a0f468a2658d4d26228f15e0cd22f6bc56c4e225dc5a21e3c3dc328c10bd07a33cd3c2f4225f942f1b130a5d8621cbc03c18d47a4606c13cf8b218349687592383467c608c440e5ddd1a9d8cc5ae4867658c3a98a7c369b2885f9b81dc623a611a907cb24486f26b32cc5397b0e7589d1e1a553e1705b8c7a464e5e5d61decb84ceda41f286fd7021319bc47b823517b5e5f67f759085faf62b16877c9e46c7b4e5afab50f5e2470bb979e4cce6e12722d75ab6680e01e77bc79e78b7aed15d))
(br 114
(br 170
(pk 8 33 0x4492eda97799deee5ddea1535eca54e2598d0e95260c8c636eb1e41b024c0be21700bfc7be50df2b06bdb9801f12b21c3e01a56e52bba361827e4cbedec27352a17069fa0c993b4794d1f6032605121a4ee33fa7cc601651ba2701b657b4d1de7f1efdce7af06a0ca53e4b71a9cc94d186f704dfb26d07d3e75719046a110db8975b89715c7ca5a4e4e14833e41276210f8611483e897195c97165b965084c8fc18b3122543ad20a7c2e9381482920fb5eb7213242675652338cf24c0ab7f3)
(pk 9 30 0x7a7b3acd5af102eeef052780c9b49f3462ea24f1bab42e4f949e81c1a00e1b937b49ec679d79a509369f1580ceb966591fe50f3ab94c5072c7a5f6f6d7927d9215682dbe788ae3a64dec3bb19aa347a087072713fb4f1824e83701d5a6bcd4a47a37f485d3e425e7920a102a545fe62ccf9d5e631524b31b495c55260b1b1ed042e31b109cf8f72709ab89799230df627260b492c9aea5237d0469325e4d9398543d6318f62e91978d4263721a703d9dc094bddfd3c8fca25d47c2ba5c1947def61ba7b5062ba9c6c990b9493e6b282f214bc586f8129009b525279cd369924359d2a31b6af9a3188dc639600918ac15ee9f178d017cc6fa4f2e82490cf29b2b1218dc2e9f79bdc5e871e65eb3af3480596c5277b934bfac2b814c98d1f74def41b95b594134bc58e8f14bdb809f2f3f0d3bbb6804a12bf983013a4fcea0186bcd8c6dd7a081ce9a61230ac740ba726d749911a0a4e8fa0c85be648d781c166fa4f0ee182e9f49e42828f84d126482cae016515cbc6c8f8dd16b7e70f69a05b7c1f1159738147e98a54a47f91912ad4f9a50a0c6af98d349bfd6791b08d4ec7ea690e52e55680e5165539a62deeb7e3))
(pk 9 24 0x48f6f8049ce192dca61d9369be9264994c34201d22225d1f8b118753f8762ca2cb31ac988ee227909c7d2a78f984d8ab527b2c6364c3eb1ec7e374f9e290da4388c41d2f00e0e9ac34e69c83a347a954c29711c239ae18c37f82e23a10ef6244388cff8305e85e2ee9548958743c7be426b247cd0d325067f8e42723d62f3179dd9f224d868c5b488c4a539261ee986df43c62ea3ab98c63d45cead2426f978a239bddf3e478bd322722f9f694d8f4ea2261c15cc29969cb0884755b2f609b1178d5a49c85ce69ff5c2b4d1dc848f4e4ffeb020bcc631da6dad593fc7b0bb69130c627a560d17a241a2f997581215bb45ceaf803830da3c3bfae30cd60b5931bc8722623987eb810571fb705cb5a27af33cb04260df969593c506ee99c364fd2783244a9e52573c86b7c21fbc0132a9e7f39824449ce1b2c363ed1e14717c61ee3ed2e3a7)))))
(br 203
(pk 9 26 0x3371947299b2c075c5d324c5b45d623a4e672dc85627989b79c04425bbcf6613fd7098ac6cc6cfbaf6b914fae2e22f30174c5f461d66279ef16622133a53f465b90f58c40caa1dde7175cb999bbd8a4f62bfe8f68fba60ba131b4433a188a721931f23217e76581f6d41a3d0892e9aee10c5ecc445beb82e39a172848088457a608b715b663efdc69eb9cf0c2e274393259bbad0704733347813c5eacf5dee620fc5905ec04849645e90cdca8b653d732b7c466814ffa37b8b1ec85d6d1d25b8afe202ab5cc6442730175ae794df3d713c47c5c68574cf7e7538b5b337fd7b71104b484f15aace5b93d80c10da784da445e942b72ef6712e8236ae61bfa5973706c095402c11a3ddc48787c33cb867d18c7729a56b179827ecc9af3316cfd739cc59b8726506e0485d067b8257539892534c60f9fe669c88534c41bb315e9cbd7366367f83e8f79b39e6447b8b23)
(br 104
(pk 8 30 0xfb6a55970dd4eb739ae54f2b94fe614543e4aeb95e7f95f65c2e73f773aa7b6a11881884ac3fc1ff749e45d0c51a7897096df29f18811b6af4a5608cbf9d11ee6fb69fecb75c14acd056f7820bcd7bdd60245e968931a51e9a22e13389c59b59572349398bf239fb98726f86c05ec758f1ab13177731f657fb98636b7186369a9f43c5667052a7b3289e04c5667e5cead010cd0995162182199fe02eb339ee684d5c46c88241f3ee0dbda7cc5a416f93101a2cacd204144782ec36587ddd43cfed2449349b6c149f9e6d2b77f904ff2a11f82e495ccef792d08b405a527fe444725895e9a1d2a9fd96d21083e5165fdde2e1eb0aa2f2a3126b753cf705d9997d7)
(pk 9 28 0xf72c397724a9c360246c862c3b986f2e9f36685e6223ded06f98c8dedb44748b2467e8475a7ba72eb2cdb8ff18b9dd3b56e834ab5ecb2af661dfad1e7f9ce08332b938688d15a0db3260ce3ec3ab5b8c5bf64d2392ad66b4442169018880b119918df4b15def5c5563ed1f5ca0d5ab765c02df653ca73343ecaada9cc562369fb8444966d6517095e485cbbbc58a9c92035b815a7ee12593749a3294f9cc46273971276bce2c5919c8277458c71ec44734018257815d19fb6bc8745ed3ce5c592726fcd02e6e6526913f9b5d222f4e9f9b52c66e84eeb9a26d792cca23f1139b73461b798efd42d2a7d708365561b7bc128b464660301624b027b168ca4826256048661762b0e2c9f7eb965fecb88ce6594b3468473d9bcc2c80cce2c87c10100918699c42c42333a7ec3765b4561e7cb223a793e2b0526db8f5d894f43af15e622347cda68de49725937665789e797afe2118d80d4e4112ecdb86613c0f9f66fbd72bd0f3980d6ef28487887b125ded1158b8279b509be2662a710f93a3f13c5cd9732e4611b2ecea413debf9fb82646f327100cf8ce86761d2ad7a3ef7a2caa625586caa8b09117fe7)))))))
(br 107
(br 209
(br 152
(pk 9 28 0x995b2e1d53b3d92db4b63d33945d74a8e8b79215904bddef1b61597e468f87e2db48f5b58ef7b3bc90998f6bf3de84e7162d80b7d5a19dbec76885da516ad6db2158d9ac11f7535baa9380e5d2895f15b8d0bbe62a717809971179732e05e2ea1f99d64750143a43768c6406d963847a42e621bae5762b3486e2b026b5f98f165a024d165dd74b8c7bb2a3ab4055cb202012345b54420d797173115bbe2f7902f16cbc7cc6025771b445bce1d4466331d25dee70cbad82b85712b913b487edaeb254186cbf330b811b7e416e9f707ad1c6657595b011b97f7605dd5ee2d2b0adcce701147c71b252f0afa457a22ca2cbbf39cc674c6d7d8e2b355a22efa38b6ea7b8b9ee17cdc8b659e82e6365a3ed12f1d4042ed115b8e325f657c8ce942215f8af9192e171be5a98f97597b6ef)
(br 164
(pk 8 21 0x5b6d6ef5ddf919332fc4f311ac022ad17ce11c0b8dbbd34362d0c647012277b0498e7b272ad5fa64369a37232f4316ef0d91b984cdf198467b44e1777cae2bc64476db223931b0e944ba8faef53c61c9ca64f68b55b6a7d1ec6689cae11c5c94bc3da32ea2bc072a944af85c9c561d7b6586232e8ae05fd1442e278bc038f3e75b0b8bd4e6385d294f2795f3ac098cbecaa05f1db54e023bc7d9aa2f3d564c68fbf8f7bd2fb2aa9da7e0295feb778f6bf639bef3465b42786c371eec87efea3e550135a1)
(br 170
(br 106
(br 176
(pk 6 17 0x4266d25b3e81516014e45dcd23ff26ddc3f50c2e052db136efee3e93923177243398cc9cbd8e6fed1638ff4e3cc0a3ec74583b5a992b247df7d7)
(pk 9 27 0x177bbe36a0493f71fbdaee96cbb4a3db7cc3812f5c2e6339afcff8eb804da2ebecf747db4175f61ad1422fb0ea34a1d47a7fa48c90b44467b82939393a4574f32e6d5ec46f363899e63430ea7e13e7409bf36a189bfa79d37f98e4295a22722b5d9f7697fd66d5763b6045a8ac995de27fb4473fbf3463eeb18c64f5d8f16f31f5280509eb86e9ce6e2520d085b162b3e97f972efa6f12e5ec0eb918f64af3028cc08dabd8ada2c7a37565f58086e3358736bfd0af696cfd92899a30282a330eb20975a9e87dcc67bb9a5402c5df3f8ff7e2d98f98371cdfd4e2ef9705f21bd70d9219191fd1e70dfec48b5199390fc0913883ae566ad3fd7e61ed0cdd49427b92eb3ad8fb80996262319ae57eb6272316596a2c663eda2f2f72ff68b82b750a2b3252e4c6c759d13aab57e1d4b4671f75e91921fb9d161b86101775c2733fd975f8c5f55c36a4ba71b27b39b1d61d97272955f8cccb235ca10fff5c840bc5c7dc2d10b6e41bad9177e1df86c765cc755b0cc437419443b81593339dce3334952d815ce4e55a1ac71faeb2e79d3fb2e4b8ac3b8adf473f8b312ed0b0c704f7764f36f82bbb6d75b0cc3f1708d8024a4cf76f85d5aeb27264b0c0a7f33e5))
(pk 9 30 0x37c627d050f4098e12176927246bb5f894df1f6a78258ebb21539fcfa3bef475791e92e2c2a37d50c5a3e848322d427809bfca11939737b2fcc6edb1ee5b5e61b5689afab921f5c0b76a6d43d33933fb7d06572ac6bd9febb0dab4daed63d9185f5da2bfeb0ff64ebce11f753cccbb2fae8442ae2526026d37cac77dd46e195d474797f3bf15db4df65e68046c2d017d22cc7b93e9ccd284b6ce26abd911f17639895f3f96ce7ce17fb2b0268d4301c371f65b39dec644497e9c82e966742f25774c21d28909bd9e6da515fb2e122b8256dc679dec58eac4e30ac9f89160ba25138128b12f2cd17e7d6d3181407619138fa853aebbb8eecfe232891b82e5ee937def313f8143710ade38f68f96c3f793f8256fdef8f65ddcc279e66fb8dce5b0b9fc12311bb1c084abb8693956a69bec355b2e273b52181bb137ddf02a2d96d23fb224f6459edf4ff645e95861d1f1f65f61d753f655159bfaf722fcae565df3138c327b8dc0aa196cff4e3e8afe5c1a53aef15f4e576ea2b015b625c594fc61f813ce170af4812847d5f997695d85d7e7a041b7a13c27061cc25ee175eb484f724071c7d22efe6918f7de98e61ed313ed965d431b33))
(pk 9 29 0x2f2df5ce63ec2e052d80ee734e3866375f88cc6e3217947cf6465d61b0dd7c964a42f33eab4cab67349caa5921575f85df04ac625116e91db73b1e09295de457657f846f315f1cf6735fa4e12f0589caefa657518e4d197962239138ef82176925909b6da95dd64e44294d2237d20d6994bcea6f8d1d4129409bf32cef11381cfaeb1e8f542bb32db59c261e84d90127ab149ebf1de5dc7e32dea5617024bc19d09d22ee39b52517b6a4e62e35f899d46c1dc9695e21b3d55ad22f159f5d665a1571b603aca4f2595f690b8566561b2ff8e3266099192e5fe90bc6e11e3904ac2ff10ffd702692ea3e631f65de6219978b5a2057ae1bd394e19e9f70cc8489debb45e45ac37f188025ee137c3664832da85d863d2315bc46668c9cbbf27f47cf7df8078c01615c61d6d48d4e6fa0b6a3e5d79759774ab457fce0bd4e1b95c66752ebdeecfed202942f3257eb653ac8fb7b34c59ee93954b6c347c7afe85d9649c08aa5e6bf161f9277f18e94feed00c13388b894bcf717aee5391c463f9d447f32ece77e049d4af9c4af3a50857196ef))))
(br 203
(br 158
(br 126
(pk 8 30 0x1ee19cd975fd6895f1debb2fb754db2a88c660a5d12c64dace5fc5bfa3ff9ce72ec9f890f873878f8b523e7794e93d1f2d7545b57c550d7fef8b63a5394f72e1c7e0fead6866ded2a31de8cb2caa2d70ef5758245622dc38157494f50b5a8245bbf47c5a15b6c057f34fc74a7546cb4d9a3d2038c119ed13c0e8cc5a2bda2efa4fe3d758ddef4b94657e84332dc1215c9c4caaef80705659be77f4e3bac057f0ef3fc56015b71d6d1f7277eec93a11fd1a5b37ccf4e63f382df9f0e46250d33f41ae2bb6d51f49c8496bd65bd8f77e049b04cccff49ed14a4de907409367a8f338339b2d928257bb4efb7c5a1995867abbf5c5d619f0e3380b7ef609812be1fbacbba8ea75ef980af3230677a0267939df2d8095f47dfca75ea163)
(br 116
(pk 7 29 0xc753a080e4e5c39b6b749ea18d6e32a3346cb0ddce57c5b0b64c9c9fc57c104affbe0a7a87e387333eb1de6d25d9b5e87b2fccd9c05bd4c8660749d7116cd62df3834cbd38e4cb1d946732bf813cc3709bda0afc9cb9c742bf497b37161bebd02e74d936cee3420082a4e0c99d16e1de77206597719ecafb2cdf2bcb9b72e82449d5fa45b7f3d46757a43ee1f4157e37d944f)
(pk 9 33 0x45ada86e98d693de8ddc56f7808055aa09ee6b5bb9dc6d7cccaf232fd8afdc919ab20be85a278e55b16b1c8bbd55ae5fc41bd4200a109e7edc63f26c042402c77b0cf2e6d4d824dfef97e3bf19e1c13e643b6a39fdf9732dde2cef916bb162412e316c664e36933770cd161d72fdfcf512dfb2dc8b26df1c3d3aa309e5ea6c09165f7ca465ee2d2a3eb0553319d3f6a1d3b8775527719fcb6f7168db5b96fcc13332eef39b1bebed280200f4fdf333f6ad413f5e829b4e9866ac8b7b0d6fa16e2c742d0eb2e0901cb1be132df7c973f6da19d69a25ab7151bf8fb7e0694f8e95d55b898ad967aafcfed12b568b1f0e3217f4eadfe8adca7f65dc95a5fff7cc02012d1d82133fb8d361d5e9171968f4845f9e900999f46fafd34faf64dd58c97772e34933f67d55b2e873f87faf49ad8044f23fca423cd72027b775778f4f6509a6c04e1c13a74da9e8fabc3ad100f992937967b5ea4ee3d24e46d40be8d2e1db47a4c02e3b933a4eeb272ab3edd84c7e26dc3939262d77c561242e763)))
(br 152
(pk 9 28 0x5f945944ba6a6f69b6dc15eda7d2512591fc73353c47e337215b1b448b7b0dc35837cb95e4623e2fce17eb939f944078b6888f496866e60998ce6e7332f02f97ad0b4afae8c333a38f7b699b455a03ae4a21b9edce5d319cd097273e319cc70c77e3d6384cad728fadccc89cf7a423991bec4c3a798f5a4204b923203a55cd21d1796c965def17186e0b919cc561723f9b2be05659ea227f753b1ee3e3bd7e2b26c5dd62bcc703b98cdce2f3be3f7ceb76e227a198873ed3150d1f6965b2e4a2e8403b1843d5718077180acebb0cd0f9b6a168dc2e0dd28675886af98d11f33632dc86e4bb56ae5e3b42b0ddc4330bae55c1b6f9777e71afc84bf330adbe198d18989cb906113c65b26edc3dcb8759679e9c7064663d5087e638bb6abf2300726575fbd816ef)
(br 164
(pk 8 23 0x3de8493f3d82404470d91842677e04f7b56aaf0c0cc8cd67a97467436eb0144e0d6478e2272d36c651f00b0d4eb77b8bcb65bbda27e8f846845b7a1ca66857213c055c37037bf568cc364b6397ec643aac2ee7310d0bc322e5a9ccaf974538b89e0678d7799243af404f613798d39c6e2ec58248c13cf5d673ed01aad66c5b8f82805277a8ef39fdc2e738da326dbf39cf58b10e5e0bde807aedc1771f7cee67f538f477916da4b170d929c6176324e5753b8dce1775810097a16ef)
(br 170
(br 106
(pk 8 25 0xad28c64cbb9fba625fc4af972fe63bd81257dcc2b1703aec4f5edc16a8f875ef43e8cdce1bbccf6125105dcd08ff06f76b71b26c6495df6902afcdf159fccc8cae62deb8bb8c9682ec4d2af8851fe73a63122b1b1886e5c8fbe866421b15b495fbdda10c7dee621b10b45dd69348d5b9ffd73dccca7adf585b21168c6f61d73fd972305d278b76e2d875d96513fafcb7f316843d6fa57c4639fa3fa4f62785bbd49e5ee933f04a0c5a573f97b1f5f97b190f506262e07b76fa7705e3c3fcf7cc1319dd8d9b4051b720baf43626d38e6931eb0c6ec9d78f130dc3d0de6b1cf169b91b60a2e2f662433691af34a2f45ca23d79b48c4348dd6f12bc94feefa3feb81)
(pk 9 31 0x9c8c6f69aef8bba563913b9c7a2fcbd6fe91e93953b285632dfad9fcbf0cdb62e69830cf94f304e5c04a723653dc8bf2db6c9761a6ae58e2d3f9a51394e2e5ebdc58cbc5aef0cc05162b3f8dcbdd1037bdb70bb5e99b0c5acb95dd69b16b9731cfc4f04eb99a0def78a2d8e4d4e4e4faf30db46f588bb84c7319810c498825a5f5ed5abf18f2ea71cff451665d397986ddf2bd724626c651f5bafd06a7b2188cfa2ef7b0d726ded9ecda5ddeee6eb8b2ff95430d2a84e62c5647d454e28f9e911f3dc5826f457b7cd2bd0213c36844e46f9b67d0155e9a28a17199a9e21c23627f56a9e422d0236d355a1f89e19dd91642e53e8b5ef0109f7e45c7c3365c0a0947c6f98d5ebb01d245abbad7209de82597da19f986636109f62e32ce5c9ce5737cc4f1cbc64cbc59a3e6bd74cc35c8c55c126fbcdca1f919734246516b7065d378b6b0dcab9ad068100376984af0d8ee628b3acc45d339f95b9434875690a3efa0578e3ed8a9c5ab777d7a7f02ba67d1b88fd7))
(pk 9 38 0x47c11332c7a174b831230dd4ec5a81c3f1694412bb8c4ac8223324e68919707aa1328523dd5e9b9ce74293afcf11b027f5381a2d41c10e92de246317ab9532671b6fa13da136fbac944419a660f38ee255f88d06361fdc9d5a131986e426f99c37e6043bd3b183d022d5d3a300e66a7339ddd5c7b324857e2d2b8df1a4718fde8b0bc37ad410ec5a42e4a41422b0bded5a1a6711798153832939393295d178e0b976dc638bb8d09979186cafebb4432aea4e5de9a1b6d7b9fc2e8fafd6e68c377390b0cc92beeb39a2f8c333d7d2415f974bedebb485c827d2b0d8ca33e30991c0856bf8b3f9058fa20bbd70dede32212da6cbaeda3e63a52ee6279e8a9c632d2ee3257cda7181253ba2e658dc3ad13f898898f380284bc730b89b2cafa322d0eb4c59277391ff1057ce8589c7f0522c5c5e1bb722c091710b980812a72f05f4ec77e3985ec6f60d739cfe60cb6a11e9ce7f15bb8c7b6f85c0ebc58cc8bbf236ef)))))
(br 197
(br 158
(br 126
(pk 8 28 0xe97a353fadc09a78b2bea39fb09eb21d51c4756d3f59d6726dbf324d183a372ad5f1a96e6defa9d824df3fc5badaf9df5d1de37d72335f89ebd051fe861ffbea18b53d596eb15874ba8f9b4d56fce34899c94da8fd3ef8327ed7ea1bad7a4df39e87fa1a108fbf8ac864ecb7388ce7827b020ce6c3f1688c5a875e2bd639be7a9a30dc85725ec11a8ad96f332c0bad8c2cabdb6b501c1953bde419e304a7da6656a7ff38c68442a757c6df7df905ed725f91fdaf31353812fdb59c33bd29e2fc8ed9ff72ad4643fee71d1e5cf931cb9ad8b36fbc63bf26ef4278c685564b26c05fd788ee31a5badef5f9feda53bf6b749cbae718f4e57dd34df7cd3ee26dfe8606463abf277cd42798e851e77e2ccc2a3efc1a5)
(br 116
(pk 7 21 0xafbebdd362d71bcd7e31d397eb73d89c1136a703ce6913cf3648c7564da098d271d06613ead3602bd615e78e098684f01dc6bfd2bab907fefe98b06626e315af7486736021b64617cdc631bda0afd0939)
(pk 9 30 0x2634ba67f31b6a513b15b8cf53a65eb18c6feb75da32e338d290b1c689d3247aeb337b8072520c776192ecbbb66a9740ae33f8d74836322244f5fb441a9fc5693b8cafed51c6b0495e5ef92161c588b33465a2fedcd0dce4e46f832c7ab11f8b1d0f54daadee3d539993963bd8bda1be9fb0f5f205ab1a9c6a2b2bef7332612bfd9f9fb395be4e5ce34a6ccdf497143e58b3d8b447f48e974f237ef58e134a0553add32e7479390216bddcef22eb7c4f3cda5087f264a0efb977273723499af4bd5c46b61909fd7e8f02539fee5e6e73f71982112dc6fd69d644868cb670ddbebb6d31cca9cdbc67926666d3d8fa12ebab29d2e3e89e0cc3551f690c5b9c05761a7b09f8e048d2fef77266c2b13c7f6f8676e63813dcef4c9084cbbf37b06c8047be999d3bcd73a56ebb579ea1d0dc07355a293a3e015d0712d0956e93833a5567f6151f117bda24e95f51dc6a1b9c26b22cc17980a86df3465957c5abb71b9fc93917244fccf4a8e57dc6e72738e3f94eb923fe55e1b9eac73d9e7a61d3547fa1b8cba2d346e72bea396e6a4e62c8337df)))
(br 164
(pk 7 19 0x2c8242302262ef0526b9c06dc2e6637e3e09f7e1b8b413ded1900908869c372ea3e2dbd39c9b53db95f0ddd571824841701e74d8bcc4ac38ef1f609217f1a82e1fb119d8cf64640565d61717908d5c611b153de83bdfc461f6857af505fce3d01475c778d519313df7ca18477aef8b42373f76ef)
(br 176
(pk 9 40 0xc504f396d2bf330cc98848d362f2e8826b75504ba0ffcacab5362753ae614f5b419336f8f6bf4659981c01c6e3d4a1711c857e19846f6fa0bba53d4ccfaae1293c7188757dde5a4e40ad8c127242091acce572ea9ed3e63e8cce9937f8f6420f6c5390bc18f02e44c10eff16380e26eb2511d7e423623e64ad7d53d8ef30d88e2431ff603824cc98b4c9272572211cfaf125ab53222572553c33049379896fc8236425e047b47e2c42d34e0dc9acb7928bc543355326f80e13bf02ad4baa706fefeb803824cd4fc629ccda5e42e2d7f04a832ea640877c382a78b5e21b0af1def0fa04baae1f7c62384bb8cccbf2b264df985e63e98b0b42f33b73d7d18c873e71ded21a96a3c25cb62773a09e4988e9b0215b2cfe8f5398f1a32173d72178e8889193195185cf3025e6939c59ce8fa6c85eb86c8f8adcc2fc4e5db731c1e8104f98b437718123a2a36f8a30860da705e056ecb5385e540389c2f0c916664611a0928348ef6132ed5cc63b8c7ef6d6182f162be434e016de729cfbbf6ef)
(pk 9 25 0x11b1cc6021fb2db6411747bbe090b6e4f5ef114595c3fe090a0def5f99c6236228b5c9048ddff5cf731029be0907367b2857ea1898fa8233d59395385c8c678b3315f0bb44c73e8ce844d6e2bf5e3222c8dfc50fd77197e997cb1187d89ebf188bbbe316f8cfedc02fe77c85967f798263211b98237f05e71ee6713d72828f95ecb538278b8246211b3b4fc3f41289770b92a3e4e456041ed93ef90c59d0964546e71601e300bfbd8f64209802f646638f4cdbef5c368b7995d05193ceec5d8cd64bf45a173dda413d8cd280508577edbd206682128fb10ddce5787e7915f627d977846b22e3df7cf7ad46a2ba13bf193bf1646459623747d6e2ad8a32e32b3bf7e3515ecb3ec44d16738d0bde4794f8ce38fadf00c18c64637f2feb82705ce232137dcc8cb0c27b1cefb13d8fb163fd04cd4f0cd7e4c672359d334593361ae47eab54f79909f4b2b71b0ce2c3ebd8b8f6fe37dcca765a09ab89e2af4885394aac8984dcfd7e0116c7c9adf3cdbbbe3443f2b3172fdfe083a1323c7f71f595fae4060b0a428b11f5cf5c3639a13111614cf97e5))))
(br 158
(br 111
(pk 9 30 0x8b5b2ef18777def36d76e492c569a5d694d99fb2ca7412642664b8b40d822794e6d338c8123a5592ec35c4791a55813c136f5b2c26893bbc346ad4fb4c38f5133d2ad04e41fbd852599dbbc461310effca3f8ffc9024c3a9c66f633b376157139c4c7f824d8d7bccfc73ed3f8499867c3893c64cee75c3bde8482a3b8749d6e23215d3d905c39c139fdd61ac28aeadbbc7f6d13cca4bc72acd2f6bd7287f76c871ea9cc742ce53ed62cab6d86bf21fd47674655604936199863c5b3a5c7f40b8ee1eb493f7f84dc38ccf6a78dfa4255e3b7789626a39fcff6d59442d27f5696e08e770ef5795b9dde2b02b49b537eb0aa78c39fe65377f2433d5bddc4d355ab894f992afde19e18e7c7649fd73c64e76ef1b6c72ad08ceb4c1917c3ed6f857d5a65b483168cab54e77de54e7f34fd97a4ad4d4357a998338ccd91fa3835a6d9c3332ead271adcedf7bd19426d5044f7d)
(br 165
(pk 6 27 0x8cae95f09ed11adce8327299659fdc603824df65c03f934a0f9a3c8bab1bbeec4e6f4837e45a5994f623)
(br 202
(pk 8 32 0x16bbe9b4ca42ab51f71bfb8e8b2725dd5ef7b9caf2d8ef33ae2eb086f7ab42dd3728345bc5a206f728b15fe2cb5d118b75678de9efa726c35d6ab53a3f9cf788efdbbc6d57aad36832ee8b78b8d1f5ea9c0e1570536134a6501d2154371e3a65164e54ef7af57ef63acd5f3e9054eb9e50df5b53a2cd64da9dce3595f0931c2ddd6ede3bfb7290ab62de19ead14cb8d2787e091695f176f4df1b5bbe0c6b7385b6ef697399d3296ab5f9393ec64c715e47471bbc4f)
(pk 9 31 0x4db77a8e3595ed299411bbd7a82f31f0df821fab57657dc13a8e4104a2dce356399f9ea57c5fdaef5e9ac4e97f1fe323fc783f0493949c8cd3b8eb4bd698faed4770f4338c0e1ce7715ad95e51ffa44e57d27a4edde465c6bd37780e1302b9d35e6e3a3b87795b99fcd998775e8666a824e5741ef33135dd0d7a2760ca9e3f75bb4dbea35c45b990cf0d0645e5c3086b689b6f35c45b05977e7b2085d1dc3be3ed70e53b77a8e4e5c657de4cfe86cb0b704b46ef039eee4333c8c3a6c04e3547ab46b1dcf6e98ce0be94ebd0cdbeca231ce5d93a0c645a9393d45da768adb0cab49c671f1f60fed5b2e6af33eb451f5b67e46468bbb9cba07755c394e125396b8c47c3bf39ea57ad8f32bc3bdcad87eea8fb8c99f8664b0fdd51f605329be231acba4f1ea1f86b9ccfdc3d3b8c8c96db8e4c13591957cda56addfe45cf9027e056ef3db1dc23ed4f130fcce578d6237f1be8b7bcf68fbc80e5cc66645b26d5e5d739c3f91695f01c5ab8c12db15a9278c9a913b0c073f95e35b8cdb15e5a69ff947c6ef45904ef7b95971a88ccaf33e9cfc4db5a7e90eb3251bf5fb7a85271232db0d6d4676fb8dcad2e13465795f3bfbe3c8e20ee3bf6b4d0ce51acb20cc8ce96bb36cbf2d01c893d88c4f))))
(br 152
(pk 8 24 0x1770bb77a86038dde372dc7e092e8ddeaf866b21b9085e688cf895f0dce6b31651791bbe8e570f54c9f4af47cf26662859d193ce5d16050fc5e990f38ca0d279bfdf4cc7c4716c2ebf65d3ae66377abe377a1b731de430ab85d6efa18dde3a7353f3889c2bf8e8fb9d972587e510b967cdb9685a7387565061f8b5a36ea19cfe54e9bc6345c62d5b2be2f013ae42e3cdbbdb659d23778eba34d539184c9b640dcce2ccba3e1b9f4df0da5d7263d3dc65c96917e433573589a143f28fb6dbebb459395f929acb76ef2892d477b)
(br 170
(br 77
(pk 7 21 0x7bab73956fae5272313eed1ee9e4674add7e478fa27bdef2091b1fa59ad34c58c39a6e44e435ca7d79f314ff5de79707f7d639393984f7b231e6cb1debb6bcc377a27137c45deb9b6b947bb2bb16e6adc2bee662cb42799f61be7d5b73812db5ba2ccfd191f61befae43513c5b37cfeb0e62f31f6efafc27b2f1f12ebd55b2fe44237ee933)
(br 221
(pk 8 23 0x1db4e4ae7d11afe08af7315e6a67e2d7d72be26f28b7bc8fdc89a53e3e7af7e5b77c6a39f89e57e091f736965c13c8d852d7182bead964a122cc12b8fae6bfe4ae437ecae499518af230dfb2f2192089e3137cafa4b232c7ef5ec18e1dcbb651259cdc6f788fc1065a4b62765065da6bc71cc7f35eb2e1b8c8f5d056e6faf4af96de6f3b4125df9c049c6af01c11f1a5c23cb815a427bcb2c097b30cf74fc9a1ec64d1814ae57cf66f9cc278137a6a0b875433f604a7136b355a0bddac97ae61e86c37029bed195f14301c6ec42715eaddb91fef8bf83970f4364e57be426b29ae57b17a4c8c2798733)
(pk 8 26 0x490dd98530cd1a1177ebc679ce7d15f977db064762608cc30f64460addda59c447c5ca27f31029ebb998999fd9c412ad32afc46b6d38619f95c905e4e7f5d5c4679cdfe33d716e6786f7ae5167f71f296e72a1159040ef7b48fe7a313311a689e0c3b7fb637d1909e732bae48c9caeb337fd735e48b653c2e3571a15f97efe5746446f37a41158e7f6e5a5f9be1fc736ff6257e3572f244decbf6d792d90e0275689b49ec19cb868171f86619837c3427fe486727e12e2b1fafc46125d81fe1f24ef06613f93db2a147fa760c9ebf195a968848b59c2bd82f191edc6f37a2ff9f2e412d43ecef9879a2f5ec7b68fbc4bd38f65ea86052da699f99aee2bf8d8e7f1ecb47bcb81b81e3259118b7d708c32466e4278dd3f)))
(pk 9 25 0x1fcd501c2e19f389e090dc354cc210db21b77d878e26b978afc23f167f2579a13eaff9e325f8279b79f924b50cda85d61a7a97e73b1c1257c5ee3efb38120da17339ddf23046b6ed95d4edd6622fa706cb67f5399d19c34966d23ae2f782443d666fc93ac6c0c869186e73abd91cea8c279cd27efe824965b8dae4174204d9759eb77894a7333e9138ae375f88e68b709e0ddcc34c5645bb3918f5bbc1bc64b4bf169bbc62713c8ef647c8cab85e9b51c85e46e78bc6335ab5f755c67af769b47c073cf4cdf4d89836ec7d9ff9c0a6364ebe8c43fd2ec85b5164a2f539bb8566d43430bd160ee3919a5e6fdbbc04a5a6d65ec1b048db426de315ac9fd4732a64fa62233da9c5c108f5ebe7355196ef130ea3e6275d0248c0a1b312727d119bf4d2e88cbc5faf6f2e60156e356ef1bbf48ac1d9b2cada3e17d3846ba53b174d792dbd09b478c88c0fe32232875f330cd5c05d2f5cdb35505447b30da4cf9597)))))))
(br 95
(br 191
(br 158
(pk 9 30 0x2096409bd6d46a0342147fe8cebd4bf35ac3bbe3d7870ae139bef2b60d6dab87795b2ffbe6faef1fb7b3ad947ec8c47a3e5d4cb955ab6eb2f7c9d43d9adf5ef3669c9ca66cb995b52c37e0a51ed046f919e76633e244b04847474657a35599b0eed98b5d62370ef37220bc906c9689e024f643dbe7f8682d976cd97e504b92d46404f7e8e6cc8c6735024d9d1d965543cdf465ea0ce9be1be46a0677d6eba77d432712bc075e8fb7539c9c88c8bb9253292d2706ff7cd7c48eafede86bb23957ab26b6d059ea75e09ceff0e11b67471b64ee25e5df1a0d12c5d6ad82dd99e6080e73918cc4f262ad0766061e1edadf907c956904e9b19d2a84f0db24b92d8e16f2ae4f646430e6b793aae45a5df0e411a4bb6a3525ed366b2ce168cdc3919943336b654e12e09ceb333f2431de5b6580e5619cd9e5cb72750e94e5b7925d32cb45f0e45badfe3af7cf296ad0cd738e412336b2b2e0b7c936ca670e51965a2f6635266d0d7087213bb09bda2c1dee7de13e1c2613bb9384d2c7b6d4b861df4330b09897b78273fc8b55b24d9d6afcd99b575060c64ae5952e9)
(br 170
(br 171
(pk 8 22 0x9d965872b972aadecc3593fe0904b44a7b8b30d391edf4f5c7d57918f64a65cb85b77cce8b2d719055cb9c3bf74dec9642c7709d3bb1ed6cbbf7af55a3dd93cc18a7ed7f8827b4e70c16a5caf162ef651edb59c25038b4ea036199d2745994985aa1e01d5f63b31884d395f861df4cb89819b3551fbe50564c9c94eae03da36dcada86b2ea763995b528da56272db5f95495c92182663f47cae032bdc63b92d8ea1bfa2ff669c8dbe1ddf0cdf59729d16efdc99cb9d11b74528fdafd0f15fd99d406845b19)
(br 187
(pk 8 29 0x487ed7d04aaa3aedcaf68b36e18b67d57759b7893a9571956b1c951e2aa865909065cacb20c6427162aa721705dd4b3c6712bb4a3dbe9987a30ccc9aec3916d9483d6e56bc95c68b20d6dc81713839700719c6e6099d472aab4982f194850fcc75765d9becce2509db43db20b8e4b3d6ad10667044676b1dcae36cee46db2ce0d64ecb6d465be414643972ab72e8445c15c87deccb40383704bde8f2b977f2750ddf0d19158aadf2fd71de803b7c5ab24641324cad79044dca4a5b0645ab5fb3366fa2096caf9f5ef48503d91d3274309998ae2d95ce4c1d999c6646279048c8b70d16ad20b7c973e8260722dd42dc33963ca8c6a15ba316c67662ba1391904e22cfdc641d2ac10fb5730dbe23209dc5a243f21689f64822e60c7e5fd7)
(br 195
(pk 8 28 0xc73d9be4a093671ff2cbbde4b23f8e757398ee7f5c1bc48ffe5268b0db093a87e8b3395f5b99866fa16a330b6e45df66323389a09c546d9837fe9de25bf12b2819c1f25b328fdd90309b6a9e3bd65e5eba0a8e57c0655170f696f5d7e82463da0b95e5cebf209c7b32e96660f7e5bebfb2231c88b26713b332f044e8b5fd11b873f6e6075c2db0d2ee33336af62ddf87b2d4b6df1ec978730c13eb82d7d7d9904e4591ff2e770ee60b60895e5ce8bd9995645b41333ffbbfe48dad90d12e66d9916e68f5cc6737)
(pk 8 21 0x366464cdef10dd99ccb1fbc35b85ca29392fae7aedb0aee7609dde3baed96343924f7243c941f5fbb12cdc06ad0d6bcdb37cb6096506263e13cdf538ca2e2d65c0639bac331ac7168b504b2e3b95e0bd702506e4a8c2d99a724c16c9de939712f6e1c19d2e63bef5824db0d479d79b95c770c38b64cce66410b80c86e433e1c334b3d9962c4e57ee1cdf718b4846525bd84f7ae4674f66f26d44f32906e496c765dca74decbf7ae191b63ec0657d7a5109119b32fef59763a0a323547c464e4cc33e1c997a8404f3df9199d7b315e19b6f97383e0c9be34e7230cf8726fe92c9cb981353f8223329d77ee1c1f709b54acdcfa4b71242e4c587bbd04db72d987d9d5d68b6737c6ddf939097b595c393032466d437377256ceb712fdd87))))
(pk 9 29 0x3d8941747ab875d98f5edca3b8c4ea99650eacbb472ecfde1181c65bf0376986c5afb21a96cebd6168ae46fa278ba8fc583117bfbc489e0380c5b7209e2ba6dd56e1c8962c467d5876cccc04812073eae407c496cceb25c919ccaf2ef7c33099080d9b97788588c5cd364b37ceb239b5ef98e3335fb30ee16a701addd631738bb228a5479d5731931d75b48536033ab94e6b2372ddecbf561d4f22706e5af5c8ce9175a43917716e0cf5ecbde33a2efc9619d2589b5e034d96d288f1931c5adaae6d19d5dd46d8ae63eb92d478f20c5656aae6625bd927a2706a422f5d5b87a96c7a0c89f9f6600e6231258dd65b42f3b88e2b01c656e9b21693da882ff5ca2c33d9d42dd2ca3adb4c4963b81d2f6be661a01e8e23ac905645e4ad7c77458cf4c6506653dd0ca70b5a44c12ba4622f4adc84f6d9f182d712f5c5e17b4afc9ff4127532d040e6f97790b44a2e38f82d64e6581c3771baa8f8ac06e7f37acb82323f6e422503999941fa9d6e6f88e2325c3732d1c33e7233722d1be4b8f6d34ec311cca0dcb4471626e860395c56fe98b2fc4bcb8f87)))
(br 158
(pk 9 27 0x4bb7949c9c88d167d7fdde66b315de917647780979458acbb7bc49c4db84fac266b17a05ea049d4afa9c95194d88cd9a5a11ce044d564a6a4ddc893c5a5de6c07df29cf513cda15931776bba8223277e49aa6dab5b99b843bbccc8a0c1c445760b7bc5af6415580a0cbb9acf7b68d176f77126dc6278346b6d325c693addb316872ad7fa539dc315e19bde35a504a3e1d118b16e663ba3eda82022bbf00529069c168b15a6c89fa4f2d61916cf7273afed909845ed0f01c96ab17f64a72650c2c9b67410c638910d332c8677f1659ef8c6eab8941d988b823bbde03968c61adad98ff820b16e5c266377ee7c80327065323365d657e464da9c63abd2782d971de05cca3e1c84c09d5df02c6b0307f6e2fc098e9c0367330e8af8b36928255a010b0ec64bf2d2c91f0e459326cef4cdca234150c7b4b83387a9cc61aefb2fc97e3b8105665a278b3b4bdbf70e4ac7c1908e655a8b65c88046b01b457a8f8b55a03bde8b8cbee9)
(br 152
(pk 8 27 0x1ef2185aa258e224625f41be293cd2ae6dbb65c9c8724a7936a3eb70dccccfc128f93897daddaf77c9c998b9bea3866afafc33230240c23730ea2e119359019be04d60b83f1187bda510181596bc6b389a3824af9986f4ead0d657214c9449cab4c95c88d7ec339889bec78b0db86b76382439325a2cba9e23ab74909f63200403192b658bd476bd64cc1b69533255970b2f48bdaf51dd77ed10dca3f127120646509be69091d486e44616712b27d0d61243ce3dacf187b712d24a8b12dc9acf511c16bf2d)
(br 164
(pk 8 31 0x464a7d7544fd2799f913b5e1badc45430891cdac3909ea035d69c6b0dc855aef88eb2c4df1a8eaef88c4c0c330905d65cc5e5d12bde6fb0ceb5705dc8667d17974df115fc59c482313d65ed365a3abbe4a06f64fac45e0426b73d5af2e8bcc443c488ef40ef399296827b135e02ea22332725d171a8f606421771ceac30ea86f78cef435dc86b05cbd644622d7a6e2f6605ce716624319)
(br 170
(br 171
(pk 8 28 0x1b32599c3f661ca2c7b090fdd6426be75511472c93815e8078c45eccb4066ce32412294e51141e121e57e89af972ad57af4120ca9c05c68c80c87684d05968caf4674977182484660ebb357b2d9704af5c7c49a34ee14580c683556562bc664615d90037b4a096d75803a32db3695c161867c95684f21367eba2c68dcf08946751f33f1241231b6336188dc4f3a01ecb11df20abd2804ace252ce24cca8cbf4a1e5972222573a662bd38866560702477757bf3890488aef87c84ae483266cb5eb8c570262592244e08a71312b2c818cff445a8c919129ddb6fc46e15dc3d12b648896fd160936f59d3ab082722eb74f1cf7a0dfe1688918977bc937663c646cdb6ed5d970f697110aec92c4b2365dc4846ae03337d)
(pk 9 34 0x7afb3389269466e71739d4e3f0d1ce2e77ccd4e7af7a02130300bd89466442634df09df8041d77599d1eda6f9086dcbabc83f7ae9c9d602125ebd7012b008076613c35052a463faefecc12b936d2a2b71361c0108fd7754abe9e44e26ff7ec8ef9330c0dca4b3d889b6e719af4467d5933f16824d44ebf126f86605976885dc77964ac3bccc334a4e40ae5a2e24e98ccfb26712fa6cc663bc6a2d4659725729ec04463e1be7784f230cc045d4e01ef87d8b42e02b901fc8eb8fc59b38f00fae5a5fa8f80e90a37e867ae3f2cf59390d33b85e46fbe9c4dcbde414ae50fb7b389cb95b1e709fb43c5c277a41090257a17331d64c77c587a0f44f5f2711f6f2efa9dc6d9d9272011720e5c17018fb851644d7c2ebd8cca837046df253a9ec6f8fbbd26a74781904fa571d7660311ae5080708824f434bb83db213dbe4e55619a52865dc9ca9da23f79166f4fb65d72596cc4633168ef04f128b366b28428d06327398c3b1f0df25458cef40ddf3663ac0b66090b63304838b22d39338df5cd58c63b80deee02833665a94828ca09c8cb679700d198f366446f8ae048fd7366b909eb2f2e245e13b1))
(pk 9 27 0x5d1aa6cce63e9790e44b8b22c8e065b5ec7317c79160b6d3ea6ce66353d0456179522deb928bde50657cf64c6900e5feb8371d2bee71ab13acc37b1f5ce3e9391d7180ef24a25fc4ba3c5ed5b8e01eec876634c11311c9cbc9282416ff076fd060f49afcee5f88e6763ab88225ba86ef609213397895221a5136dafdad9a0cba3523e060373b8d28ac3a52636c7b224bae75d67d5d8d67128bafc63c91b499ea2b1101ab83b80d2a589726ca2eab8cc52a996381d06759adfa5f848f6bbcce03d224f0b42664abac7719c797ed78bcea8f06e224a171a9aa7fafcbbcb696bd064197ecfd7026f98e626cc88d5a5afb8c47175299c771c6d2ad4f50b8d4ee31830981c06bf1897856ba0ff4a4c6a7d3d75e8b22d9c031e66d11b45a11d22ee04d294db7e67d9fae01c175db78c827b341a3c61c2e352080e2d008ea3c2d950cc243981dc223c184e863ec6a0f5ce040d880574277eb7210b52c4b590b95d7e42fa005ec67058e577ae0c99f48878c5d8b37c9c91884c6234d874df7288e05df894d42e0fecb9d6e4e4bf7d16bd7a7))))))
(br 158
(br 115
(pk 8 23 0x2654f13da077f24944e60b779052e3faddfef389260cf899b65c619295e67a44ced727942d7bd944a9609fc2ff12c960c4606fd07def25da253d68912ff25aeb8960c4b8ebb11b9506c9ca82df066ff65d8ee257223377b393209e5b3c5c48fb13938853961c195e590b3eb2e29f684f3fa09bbd8ed99b451a0c6597331184f8716d046ef13c471e3f9088da44ee42bdbbcdba57a1caedc488dc2ce1984f6510b7daa02f97a64fc90b66e31ac27b1cfe66f798e6ef369bbcfe67162b76f0e6d4b3963c2e3b3c774c393ea65c3aedca94224cc96e4da19cd99d4f0e5e2c336fbd7645b778fa944ab3b325ae6327122633cb9a5be237096f04fd)
(br 93
(pk 3 2 0x1ede59ba59b)
(br 116
(pk 5 19 0xb2d0182d067f19ae2fa4e5328284e26ad47ae4dde7565cdf)
(br 111
(pk 8 29 0x131dd365d6392d6e7f9967f8b4fe83c926e0d28f6b6358824c4f2084fe509c584b4b9df93f19a139df83b312df43ddb96c1693992c766fc38063584873fb7da1b76a7395a9c05f9820320cd917195e8fecdd1c12e1c964dcac73ebd4198af686b09f0416c722f663d50792bb20f2f58fa41da7b424c8dde3326c7539a3659cafa0ad54eef21db5013c1324feef9b31fe08af9b729f5e43b99b871bf5b5287ff6afcdc4aab20e6d86e553e5bb84b2dddddeefb0a6533a2d96dafd91963b66c332badb545a5b2cfefe8ac3a93c2780e35b8ccaf2af2da9d8609fa4e8b02df44b093a6663eeccdaf24027e1cc96d72bde9)
(pk 9 32 0x13ae72ecc4650704160c987d31dde2f7a65563f9bbc15456a7f0f29e328f8d60971e95b8ea279d393b66666cc74d35a09f471a4cd867b4dde9a50794693f8accf0a3ca6ccc56d10184fe248bb8933f6458dded2f79be420901c09f2c29a40c13ad459ac753f47a1fbb334de99b94975c52ce58f31db4dac7ad6d346f7a64cdf1c3e77c13f893bf3277369599e7219b70a7126fd2674ae4873336deae2135cf2973765ce5ccdd8e3699e9821dc4c74bae4b8f4198e13337b389725a4b634c171375c51a6d724397a25dfe4ce25a597728d67b1facdd5ab914643bbe1920c27392efdc4b8ed1fb6dc29df130feccad3bfb35c4b8fbd1ee1d767b6d0b4a12e904f0cf4a5b95f4349477bdae1c1907c9b37346bb34b7d061d3e8a70863f5860fed8b72916c95c48bb912f2ec747b2874f92dde3f8fd032dde4d9674dfe6d831bbd3947ab41993e51bbee23fd718219b95855c5ef0cfa6bb0e5e20cb873d8ee6765a329956a8f72cb885be7d63bd40fb74da47e9aa4e23d5c4959fb33aeb9983e4b0b77ad2e25d43a6d4fe95b9d0fde5b936acbb43361995f4d9b46cbeb)))))
(br 152
(pk 8 28 0x31e336e07eb2990f5e61d4cf3b8edc2c99a576f3720cb4df5c5bbcab2f12dd9779734dc82c332beb7288b7c6f26fae4e684e7e110866b6a716ab96e5cc64ba0b28a9f44f123266fa05adbb24b53b4bd87b33b6a9ecab5c22b5b867e6b9359df0d7b79d6e1c989083e9966e0b43d973329def2b9096c6b41bca528e358e907c68b02deccee1568b4fa51e242b969beb965dc2a719918ae7b1eb291647)
(br 164
(pk 9 27 0x33d824df3ab9413dfee104f4a018fc3711c1acba855c7f858afe9813761fc9c4963ed16ef824e6bd4dd9e310b5433a70d613c120b2d1b44a5bcdf98b5eee4b5ebbf6457ab132deec4747b8632b914ec3f5917baedcce8b04989c7b413dec42ae2e9ec2c8f91209132b80e7b77d6c5701ef44b79929ccaf3aec86e62e12b97111ffa8f1377f9cd9bcc4bd9bb39c279685cf7edcd5a76ef04f1ac127d3a9679dca6f88ea75c8cd944b251bbc67e61c90ea7ab44b7613c1626e10cded715c9f4caa71ac47f11bbc7b74c6b0e6c90e4b83e5d53825710fdc72727d31e3c7fdc8cc33bdd5867165eb29be0ff754d9be8b2fdf35381613f3992d567b238f7c246119b63d0dcbab88137fb28c89eb711d726572af664199ac5a0901d16ef9cc062f2e86684d51b3b76ef1bbd9c160afd98ddfd627899be7d28a2ddf01bf8f77a1339b92d1e8b3372b684c4f31759ea5509818d74e6ccb73d89e8b7583e03a9ccee55591dc213377adc4715c4f2bca70372909df5d15c43b345a1e5177c06fe2ede9ca3335f983b99c4f6cc9b6ef45989e6ad377a2c876d4e6631ee1559ec8f89)
(br 170
(br 56
(pk 7 19 0x72c795febb0c2d4ccab0942e13cc131645db813f49f4c496e177caaa8c576f83345a15592c27ed2ef2e427479d59b826096495e5df459cd43338249872c125d98fe625b10804eb7e6bd2a807f22ebadf7ccc0139325b991622f668f63f2fae09ece5d70965f1204ddbda6621b24abd5bf4cda1def413cf41ff965cedc5adcd9dc9b3f5ccfe2594123)
(pk 9 29 0x4a139ef929d75d95cbd823d932a156e1356a2e4fc7d0cb3773bbe13f3b22baa322ddf7565c3d0b642d17af7a13ce99bf5a43374e0ae72c547ce1dfcd75d9ba5066950794d3f8f0bd7ae96d9a3d65cb96cdd75de6a7b285dd915adf2ceacbb95e7d679b4ff84d2b273253aaf7688215fcccc757f2d8669433ef8e7ece8f39afd2f5edcbc4844a15dba6f1739df311361b8da59733158334bb2eb916bbe730920be904b7b2c75ca9fb42582b2d9843d9729f46d82730e6e5b3724aedb07cef89d3c8376f6099caf2dad9b2e4b4a84e426621fd739a9e7de25c237d6572d98cdcef5d94e503fb59c7d064df5cb85048eac6cd7ad18ef1f65b3cb94ceda6ff7cf397464f227046cc97c49f54e6f8ac128b6d417399cae8c8ef75fae13730cf49a508957af5fa65d95c12e48128519b219866652641f5c338b09e67467c44b721991b84f20909eb9397d73892d3dfa2254209dde9366cee165cdf46443648c83a81ccf8938913d5ce24da97c413c8ce583e6ff))
(pk 8 30 0x118462ff30dc0bda2edb8fa7ebc51f7906e5d1988e826f82406676d2be233e9ff8968908b625a12b82c332f37cfa2389646621756edde1d790ae772f47d065bc7885ffcdca2ddbbe087aed25fe82f6ef2de716e42dde5175b4b972c31594a0ff696f273119f4fef779967dd2f61aab63bc6ee0901d771a344e2d39fd70efd68f6ef0eefe73d0cc44ca21d3d70508c974b94d242f66d731bbdce1bf901beddcfee3e28d4fc617749afb4fae573ea645635f5dc6747d95dfdb23a818573687944e64cd0c07097cc475682cae673994516a1974be32104bfcc23d2c32bb94f6cb3ef085d7b63a3de67d37c4761bc51f73ab565b5322b3f8bb6ea194446e32165)))))))))))
(br 145
(br 126
(br 119
(br 158
(br 165
(pk 7 20 0x6db920fcc55592c07689179c7d8ac8aafbac023bd36a1b66ab4101d5a56a03f7eb5f5ccf8451961995722319a0b45a38b415680c6ddca1e68cafb9c7d8cde40715b469c9f6cc2e02fe6d3445dee0941751e24482054f7a00c543c44fe8257d61dee2568d3e45d5907661108cff880283b4fb7b00266758adaa71d40c03a7906c23ec0768a3e01d2de62b63)
(br 176
(pk 6 23 0xc70589de5b32643a0702a764a26c0a9dc59d4fe87e5a9fdee2098c8fefd3fec964a055aa4e7f3262917ff064af857192eef7b0c46a7)
(br 181
(pk 6 22 0x25213afb1f8750f5cd39b75e33738c6067f8ab0ecddaf8974b01de4b0e7d8140968cf201b0ecb61a9e6c27ee75)
(br 174
(pk 9 26 0x13716e73f837c93e0731b2c0a5de029049d870359cbfe13d613019fd14b309b291772d9914947a8345b5f22e7ba6139f11658b33319e4d3e418a2d4ce69dec13636bef34fa4e2d01d7277853b8a5d0e848b51f22f3a9caf86b6c05027e4b39c17cb429e5b66bd3f9e01e5914ef1599f36ad3c48b8c9ecba93c67af961d14f6cb09bf9437fcb320b6c260ada9e617723d88b667f95e8b56d847920dc818fedc959e67c034a02999e72ca1b87e7e989ffe8ceae51f6bc9bb0eeabfef2cf659b63d9662b5381c8a0ebd9140d8c7e00d36ad1facb82339066575d06ad0ccee5879d0776619cabac6972dbe61981c0e24b8ee8b585320d6d8db3f596260dee99ecb67069691fdb04077fe3c5db98277759d16a879fc977919a65611370413af856033ece9c5a0c01bd81c01d3ef7b333c030c25d8be7e24dc64412e8fbf3ce3dbcd164bae42c03a5866caf5)
(pk 7 22 0x24f3e50db38a8f814062b3303f966522bfe9443c7eb0e68c5a8ab9758ade7ee224681faeea2cceac338225cb32a55d6ff9e6db9cd1a4ea780deecb478ac94347f8a412d8301488338ac606a2ffe8331994b31b40e68c4c68c0daf4db2c5998c3d40f9c8680736c3dfcaf8419fd99fc72f620ffdb69c8222dfffe68dafbdd72eb329ed4e8f11b73660d7b457398d274b)))))
(br 152
(pk 8 27 0x2e048ac42e45c4e1fae40a0401e7799b22adcb3223c408eb5f2b5b35c59cf33e10cd995b06d7cca26b96195f7bf8c6ccceac5519a29b716014dade321112cf9683ac62648bca2bdc1257cc6451d68adc5aabcf1ea7b80db9eee705e2866c509ceb7d11692710cb78ced232b72300b99ee791eb0f048b5af758fd9ce28845c091d1b604f26de6e627465986647ce39e7ab8c59e420f1629f038ef47c5609086984bad17b872b76595f2139b6c5ace9b2bbd86242e42050199d9679e78f543049744fab96bdc59988898d1975)
(br 155
(pk 9 28 0x18a0a87320b18f3a7ccf33dfcc4565dcaf11059ffcbac3e5b33a30eecba0c2cf304579aa7a7f39edcb9a720899fe3e41ab8a0cd062679ed927cb95e73ab9940b667515cd809cddb9b69f3123e2816cc450212e3058acae758b11867559d43a8febe2a8695d711107fe41275626bf362b453fb456ef626e9e570d3fc5f69b8a7515a32d13cb479d4e8f88d6f7a3d483b511d795e453bcada76451d3287af93322859068604330eca8f1821219f18d58c9334e19e0bd9d4028b7a73e88ac469b5d0b76abc801c7ed3f7566d27659db62ce3d84932fe41cdc36e08757416570d59b4f9b7ce04626bf3719154ffc64d9fef4ea6ccada223052dd9e3fb9c1636c74833e1a418acf1fe9c7b4ca0adcce218831e7b65ccaa722919b3b6b7570267e88ffc565d1f065ef3fa9d6f7a1aa3bc0ab0ebd4e6d8757acf8c9ce562323867ebc7b221decb86c50755e7f8ce5af95ef67d9325a90444369c5eb5f7b32a67c810074cf887bf1f3c671d5834cccf2b3ab4446c603ee0b13cc8cc45b34f86acf88c5021f6c601d4f7a7395b44467503)
(br 173
(br 153
(pk 7 30 0xfedcbbdfd3f61b9ea8f2b9aad7da336e75e82419cd8478cf98e3b77f6598c5788e6d9fc2ecb55968098abd825ed0c953ec552bed165824c7af1ce27057468c8b757b2085b17d708d7a5d417afee2088ee38bd622f99148e458295075ec5d3d577b6a3cd2af1169751e8b0ea327b0bdacdc99675e81)
(pk 9 31 0x56cb17db6d4e5de0fbcb1b898ac0395d73e25f665f6d713c4f5ecba1de15de8f4450f256d823323c44572f7c4f13d36b393fce887226cec22e33f043be9c2e672af7b254cd88bd26959b024db46cdc090fd4ee3f3355ce1ec2e93ae952266e2e587ce644c2601c4373b6c10071fbdb10c3e59e74f024a68f5e4ce88376885d4fee6d6bedc35e67ce3d4b54e22d9bf899267f8471a119542753d61568c72c3ad99a32568addefd66d04726091129dede716a9e36ec271c3cc60774a570f48ed54199c8eb38bc45bf42e6c4d8242de6268f65bac0b36c88d5ce2ed95c3f0ebc998e336caf332bf4636e09064cf1b2c470e91edac43930b4f20fac8fb09c677e7020e8041772939a32bbd8ed894661619849c7d19dbe487e77759d49eb8bc5e43a04f653c15595f18f3adc5a68d36d15d1a3f78a75118ae00858c6772bba38acb41ae22bf5f7386dc1f929c0e29e2ae87a46538eaf5a27386b2c9404ba8f089f65a19bcfb88a5a033e5ebdd14db4f6e13117fc2e5bc17f188448d9c36b101d7c67d7))
(br 176
(br 159
(pk 8 30 0x4ba24b65c9714732172ab5f08c8ed980f380a176bf6e264e7a202dbb666359d1b82fe4b78fa2cd9b4488ca5a865e765d86225dd1f45a0bc8b51f8f7f39fd1f4d99499173398d0853ba19cc46377110b8ffb03ce2d5b770eebb989e3eb745c527c964a25573827262390a282c5abd83122703a6dec473bb90bccaf8b510cd508ff3ce9b6be631de34612f12a301cbec7d917fa879d56be038fb7f4c4c6aa3dc7d6e4d829d4e757c8f8b917dda23a00898dcc4b7317bf9adfa79cb8f6392648e31d983a2198cff85cc597796ccc6029f8239c0ed13188e4632fa2b711ca9694f188af36f6b77b9fe12ddd1d0bc51ec8c799a39922c8d17fe4d85d09fe9cf37b85cc43a4b22d296eca13fe88c254b2241a1847660319)
(pk 9 26 0x375b8acaa4a821687fe42e2ec64af8f796799b21ee3346d12ea0a32550baee3da6d893646798a11d148b6e02ed689eb91b2db32a85cc4ffce0099b73158dc472be68c2e554546543659298975d6778baf2440ef96339d163e7ae71abb9c0c820572ac5ede64a62718e0bc489cba033c57dbaaf2e38a0471d627d936633389c77b428b435997ebd7754af824e66aa4e159f617228ea6c2bd7d5c4a9f68eba6c0e4108ef21cc5338ee53c3be2b6bd877a53291489166c3df1cc917ff1b6079f0ac418f1626284456731f73e0280f4fc110ec57fec2361c7b45130e4312cb8f38db60e654f17774c9058daf9de11d9623d6650ac35fe15997fe318780e5a88f4fc1844740768516974cbce3111e3204b72ed394e57137b456d7d969f33954e745d99130fdcdbd302f4315a9ed7c92677bb0d972667d1f820fb57413db981761c587915fc08f15e4af80e938fb3fed2595dafb2deed9a7dd67378c5914af87eeb3fd1f32bfa2d5ef01de2cb6322c2a9de440a1))
(br 68
(pk 8 27 0x743b97175ae53253dee081f8f4a8168885747b23dede6e8e86092541907040bc78c20fcee2740bfe2d7bd380d67040bf8ad4069edc8250dedcc26a741907adef61a3fd70833d81065ef65c631cb469c23f4c469f16b389fc2c7be9cfe634d85aaf3d7b739ba8db16a7ca7b7ab128ee7771ab32cba0fc400bdbc4bcba0eebc57cfbfe5f668fc895e4cc689150de55a41d99e7fe730460c0906e275a3d1d74aa3e5d2bc837f238e6d9d588c21de7e54e8f1133e7)
(br 86
(pk 8 38 0x8f4cbc9e306037744bc583e267f8ad9666eb35e6ab2c8872121d01a868fb13869cc96e8d5af5199283458971f83b9c5974c9ddd675715c9dc8f10c7fcee337957128460db52a6d33e7089ce956d33086b8ae574478e4798f57238c621ec2f604af81d192ae04e69b00cc98d1f15decbb974b44b5636f395c8f2f5c88e3b9fe73ccb0c7785f1674c8866e7f1354b3aa197da54f19919810cdcc87bba0619ae8db57c02f73e16874feea01a6dc6461b6e74ff11cfd8895d72f30efd608b6d2c832b478777b0215c0f3977346131785cfdebc0d99032e66deed13a88e9c0efa747dcfb476c0bd75cae2db58439998b83b811c817a72308639f8fc4da175729c22330ee12b0b5596d1630085c8e738ceac9842e02637b1c6d557ce7199efc817e7f761a1)
(pk 8 24 0x32e1cae2f7bad869b399fd3e2f13788b423a9fcc1890c4817910604eb6129e7f56aaa20fa3a19b474f5c8c9f0f862766418d0afb48e45ef13089970fd11570e5b6b8899da4711bc815b8b5eb9ea0275bf4ba26f7008bd5e0def3de3ba3e7cb7c3f3e7558af162105cadda26ab7bdff09811b7c6689dc7eadfa1faaf2dd773a37bf2e7bf6611011a74647e710c5a51965a96e57a865d0e9b7cbbacb1fe7af5acb4dbad5c313b3286941705c4cc48132e5d3bf3a3e0121a75583b8e8db684e733fa7cba1d27161ede355bbaeda5d16c4e66169e42b0b8d133cb6cad48ab48323bfe0116adf68eb0ef93df2d5aee85d4e4b9996e777027175967723db36d11f44d1c3e78205e9deca763))))))))
(br 115
(br 155
(br 174
(pk 9 27 0xfb01b492cfdb55d50fbbf2a96c3bc0a088c60a86d20b5c5aa0071e57b3a270077e331b96f611fcdbb126bed30f015d52aaddb61aa123353954db792eb0a6be2eb55c67aa1e6bfe6ff3c0900a060936c7e7ec3ae3d3f23cf5315392ee35c5d53b97f9753b1eaba1d708b7c3ebc0944e5fca997d98cebf2394f652b60d6fce4596c3f1f66d9eb7a03f83af258168bcbb1c5fad84936664de969f8ffbd0b74f1d46ba8deee7f8cdcebf6e111fd79619b4f9fe36f377086af4887aa6caa8fc78219de5789d3ff89dc2827eda52dddceb0e478a1149cd9ea055b8c7a7994668b112fd240b8f74679438120a452aa6edf5e33e926c9b8b7aae3fa638f4c9e443bfb0641cd98c51af4ab776715713c123c35fe45abc8b952588a55835cb668b4c9fee101936ce4b33c69af2757a49222490736fd9e57eea998c75d31a4eb61175ecf7969fb138438f25bd4cbf533c7da7c7ae75e2b741976fd94f5bbea6499f1e3ed3e992219da71c17972c28f4b23cf53313777ff23f845519f6c4ddb91d851b)
(pk 9 29 0x39ce373817ffaf4535efd8b50482d4370e06619e7a679ce7f770ebc4b491ff01d9c86d16c4f6fc7e441ffa0c9223f51ef6f0f31124ff71997c8251622626a9d59faf3cc7bb6ad7d4973e2d8b7c3a9c3f2aa286c7c5b08fd7938db9aa8b049d5c3817fe21f07ea45e144ffffb6e35692d74057b9eef36e093cfd66c4b1ef1fff8c81de703b36b60efd5192339ea747ef4f77388ecf33fea9521ca7cd9af7aa328f81447b326d3e11ffee33bc01e7db373b446ee5ed0c0ae3464fd95ee1d1f7ba9ffa06c24f51de6a9d5976898af5fd11d0f47c0a3d43f53af78c92c60e96d36fea3e31b551953af40c19b1a290615d4f67bf15e64ca65c8e9c63d3db936f7bd0775f1363a22823776780d4f1938de7662fe9c7babd9d7a8c86f0a24897ee31a32546052ecdb3c8cadbcb66fde9))
(br 125
(br 159
(pk 7 26 0x4b4d88fce3b98825e27fa9d1f4a8cd161b41758ef8a995f95411b139c8204e79f75629147a91da7f36418c89b8b4e616c3dd843a5bfa0a1693f14051953a3ed7a0887b778a657e4d8082ad9289bbf4654e4a87aecc6138dbef8d112d764e2074fa6cbbc0944e4a243b732e1bc7d16f49b5bb5e5780ed11f6b65ef911427eb0e09259e403decfa6c09f828dbd78b6d5e7f7)
(pk 9 28 0x8735f2a12c432dd5c8e091fafa86b0cb75b16c12c616ce606f42d0498cd147c560b0ead80e82e8df533969a3319740599d6f8ca8c23f38aeb76dbd1d7877a85ab7731f5dae33bcbd05106f42be716f3da7e04861d78e373adaec56550fd9e357aa5f6efc5105c6d5b719e344cc9614164b01d7e8f1998e332daf76fd46335eaa2d05033621c2bf38ccc68347dfb5ffae5eb3cb66bedc9d1f50266b32f58dc3a48059b29eb67f827eefd7aecf4a0d1a0db73c7d8dbf5c0aad5dfe73ab8743c5a67464c7dc8a4d81313a92bdd7a052dd39a7e7bd3cbbd61cba7ec6ee5f668ce1f5e757f586620984ad8b4e754f9b3be5b5f97a56e370e62f73bccf3df5feb9eb9b48e5b8a012b6239de879d4c5c3b3de4ff7592c13f77e9b6f5d0e0fb11daf1de9b0e9377bee02f774597b877670e1df15cc3ba0c3bfd739b87499f))
(br 173
(br 71
(pk 9 27 0x35e4abb6d53b1b56d87ce8afb9bddc4cc105ac2bb265fe3f4871eafd171e5865413efe144a350f3bed7f5985454ced47bd52787ef79b7c8af7e15f1e0cf21d5dd165fdd80608ced79893a8f55d8c4c643d55d0604deadfae64a19c5b7edea550fd162a8b57716ef47ab1adfa739f63ea06323d5c61f827fa048c77ab0eea7f4637aadfae7dfa16a323edd569f89412eafd4d53af7c1a7d59da2c2906e6e4a557668f93be956f612325fed0fdc6ad2be77f660ea86ad77c0fef360624275e73afd6ed131977b9a8e6c9b5510e3d69d99d195fbfab72ab443f53bf63d56f7a4ded26edfa2b1ea16fcfb26cb6ba7539df5cff0726eeeb22f7c885f8ea9fdde4ba227a8ddcfd94f148cbdfbe1e9eece7ede55e6be718ecd8578e969b45ae653b184e1e6bd2a044a8d74622bd4a0ee057ad16180e5b7b95e753184719f106afcaf48eaadebc5891bbf3b4fdb33aa1e2b7f4af9757a01793ec6cf5e7ea138bbd7a500fd608d6fbee33cbbfee7ba9f83b865f92e91fb1f58fefac39d50f691f6d3f2d9f)
(pk 8 27 0x6df70c4b0adb364e2febffb9d70879b224db6e93493a275fdfd743ddf08deec4da9b266934cdba81bc29eed99855b2c3813dd5411c2aea315e46997351ff4f75b999fd7bade3cb0e6dfeb19ee2d937977eb679b83aeb3609f9857f87f66cdbd22b621593a3fb1ef33efecda9dce63012fb3df3769f9d509f8055561ce1dea76dd5a22b0d118239b69f9554e5f6c48f276865ea8663012fb311eab7eb8029ffe9c7eea72abcac39d7be87b382eb3a33eef5c5a09fa1e62630102435a7e274becbbcba55317aed1159b7fd26c5aeaadd0f4643a02553115bd775bddec38074a9cea00a6ddba76efa3ae87a65615db6bffb8a694a232fa88cdaed0f584db3a98a2bddc954ef5f3726f5efd83ab3cd84ba7e6bffb1e8b34df897d71293a9fee914febbf8573))
(br 215
(pk 8 28 0x1862f709fb50d32ef8aca7847ab3318364191cbc23bfdc219d224dfd42f9f0b096e9c3392775f54aa1e3cee84b4f695731b1d615b1b625e4a9cbf2f7742186deef7d5615e89d3fc6ee5ed3ce72f36deb87795812c295df0567a81199d5f577cc65ec10af9c01bd2d49b835b005b69ba70acfda6cdb1aab09792bd753c7e97e9a331bbe3f0d52282a1bbe4a2c205fe017a96a309474320669dffd95f09392a7ed3b12a78b50ebffb4ebadfaefd1bbb9ceb319d3a8adcce32be6d83a5a5caf4af2eb8cdb022da2cff0b77c832f398976e91a004eefab876398db52c47418b64eb85cea3c9b5e0e896db5eb85ce33a7a8ad430be7df5f712df517c3e29c2ce55)
(br 207
(pk 0 0 0x0)
(br 89
(br 197
(pk 7 26 0x13619acfc86cbcffdddac2a7899e66ddf07e063bce7ad4e70173688478cf268c06019b3995f6d093ebef14f701621cf139b62d4d195eef976bd2f131dc66dae3631c612b7a71dff701e1cea3ddc74f53809b64d9b62beb7016be03ef88af47da5739ea62738b511412ba6cafaf4bcc749426d67)
(pk 9 24 0x1b3572da2de2edb68cd0495e41d0be3293c66a773db94e56259950cbd4243c6df505ba7be6971d69df6947c8543538aea77ed04577395e15eda6d8ba7b92d56186deeee11aa3f4883adac64186ec336107066ceb35c5c97088b0bf5043951aa4dfba5576d23d36cea3ba0ccc4726cb099f90827e36cef739d4b0b4d667d686d1ef8854ed1885b56c5b3122dfbe02331273d3bdb7d7074b716a9fbfee58404efd9b631975b7bde9df3fc89b31df429970c197b2a33788442c4b1b3be33e36dd29477edc02a73d311596da2198d95f2c3e47903ce06c0858e61d39cee037a77cd202945677cc4a3e33fe9acc02d33ae0b5e8ce8d59bea877961ef9ea33a9b43cefecdee844a1b5e88ec65f148fb9faae487a5aa7b846acdbdc7797b61538078d5ac56896e9b07a04c7e71de8f9efc604d6a1eaf7c896db25784f202e31dfc98a3a73b98e7f72ba861fbffb3d5af8acdb464446a9dfdf2f42d9b6300ca9d87760cfc0cdd84db30d0e26ec2b636269e3373bde2b442ce1117bb112802f533f008fe09c9da0efb9ef7a226d8efc53bc8a677ea678f))
(pk 8 20 0x413fae8f96e36fbe9f21f70dfab653d4fc68cb65f67321e74f71b3bef72d9d50f29fbfcf78b1114fda7e222c4bacda23a467e23a75fdcbb8f3fceeada53dc2bd2426339e19eba3c75efca96d5ceb32fb31906393ddef1638fd7d52a3eb86aa2b9eeeb33122bf24234e21724aabb47bdd286c775ea2dfb89b4ac233a738d91e6c832293db6e492847bb31e3cbd7f94e7e84cff5d96a11d5ceead8aebd1cf4412954391e1dc8c7c93c3b8611f117a5a8d8f515c9bdd767bd06474a86c3931f761b4bce0ee3abbbf2f)))))))
(br 77
(pk 9 42 0x172b7312ea3ee3538323f558acc6d15e88ee74f95f36752b8ea8b47ad9167fa1eef9cfd09ce75b27101836e2c7efab9e7ce9ddb0c4febde5f573b4fccfdfd56804259711cdb2d83fffc7853c7817753e6da1e9398d7789fd7bd447cd8c4a9cae87de8e79f6798d7a1f958f575bf1046f1c8f00a4392e9931b8c567a98a2cb67527ff23d5ccc1fff33e037d40a23989d58eee93eb3f60ef9b7971af5ff15e587ae3a7cb8dc88e1873bbefcbf1d387332b9100beabd739b5f126df519a32e3738a365efcff7ff6616e668f11d0f75ae4e71b65a32d9fffdc01c8b8c9c3bdb9c993309da70ae9e7bf599f977ee49fb4f85b56cdb2cc4fdbadc967a7c875cabb6ac76cf0a15a3cf500e5b6ae4aedee344db1ca82fb1fab499fecb7ba2def1598c037a76cc6bda7853fb9163315b45eee763cd95e8f26833131af596e4ffd973f6756d4f70f88e36c886a4843924c4f3a09df224abbddd0623b1d1620deac753adda7ebb14f6fee11d9bde8b2b90e058f08e59fb73a9653c77ded72059b7589d4198b1c477bd847d766c725bdc67c25982bf5e35eebbf02413ddc8afc397ecf36cba5b029cfcea82efa9e87ff5b52597fee198db1c4e9662388dc21a9fd22d6d)
(br 103
(br 159
(pk 8 26 0x478f7a5badee368b53b1c9f65a3ecdcd1a32ca2282957885d76d98ea8561cf6d20226b088401b9789eb9ce7b731e09cfe4af8058f4e07205cf431abdb3a653a87561b4c998269755a642c091ea0d847b4a90aed6eea66ecb95f68957735a1156ad111c390fd972b8754f7a39c1657d7a22d297d980dc9ecba3daace45a87e82ab2be058b50fa729dd4eb30b55b68af58d6edb0d19d2fb4d96c75634f8c6854366e557894fce77d5c1dbd6385c0eb186c476396c098f0f39faa4b9ce759ba609fa1e239d5df6395f0fc5a41907ce970bb4bdd57b34b0090bdea7f9cae021d12fb331a2cf7a73dcef06e08042f72ebffc5)
(br 197
(pk 0 0 0x0)
(br 175
(pk 5 19 0x1ff6bc376cda26cfea034d9080a3cb622b900bd78a67bffdd328cc0a17)
(br 165
(pk 6 33 0x5c643a99d3a6c68ef11d972bac27b5fba353b78a0dd6d986ccdd77337e305866445699a6c4436e8db3da0e446f4efc75c02a7046e46d3ca7c13671671cf957f5177e72dc5)
(br 171
(pk 9 26 0xb953b6a0d97569fef79ede2c70e504021b113fd5ac7059e8997ec30e7ada759bfa577882d9633f9b1d46663182f66410e9ff61c95db532a7bd0ae61de2bdb0c56be1a263a770e5d1b4cf370f46c7ff1866161c8ffb08c7b32c37b14450bf1750fd9ef3d77c7519df758abd3beff20aeeb08ce1e2e61e172e47b4e239738e5b30bc6f10cc2c68663678c10cd32da30ecb11dd6ae4c8174f83313a9eb9475fbb142dd7c0705875a2f7a6c12341b7553b6b6657deee32ba0dec6cc2fa3074ae82a701bd20b67611720436756bed12d9ef5e2b816b670e5877038fd35f2ae1c0bab6cc377f9e5e8352a4cb661c9c6c6daf6eb41b2e238755b4b5d6ac236115d7fef0e32715ebdbac47bf6271efde1adb4e55c58e331ecf1c0ffeee396adaf11b8a654b043f37077330e50557d34a92c696d6111cf6e8c7bbf26505b69e0089d718d16ba35f95daf3ab6de2830cd046cdb7b15afdb97271df8676f19)
(pk 8 23 0x3bcaed78744d724cbeb613375798ef2e301d72bf5d5b997173e9e11e6cf20622d84779af1f6034dbfaedb877d49adbfa8a67ee365af56e043ad9925b5d51deefd01fae77daf24f3bc069bbb19ead63a09168bb30efbd35f734f6d8b7452bd96bf0fe9ed995f50c3bef5c3bea0371ba883450fb77fc99eaf97722d0caf00aeadc2b9f77b4f738ccea03879af77c77a1e1d018b537ee0ef53c6d2ad999279451f92465b72accb324cfbab4ae32fac05170404c5b92acf71682c0be73deaeb909266f43a9538749117e47f7e2f4af77c93d9be78d98e163d6ccca45b9f5ffe05))))))
(br 97
(pk 0 0 0x0)
(br 121
(pk 7 30 0x1566e9ead22b72cdeee9976d2ae15dae5568f264945b4b2d0f7bbba6505986cc6a727d952aab7bd1e4c2ce65a492ee8062ce77e23b921ad982cc340ea6c072cd8ec69f25c1b55adc067fa7d8fdd0b9cd1e4c92cb0b3f701a59b1c3955b6673427a795cc497fa506b88b5c97b41)
(br 179
(pk 9 35 0xae7b11a7d56a789d73bddd8e66e7b41912ccdb3ab9d18517810be9caee34c9d3f773af6e1dcec30bc6c4e88efc55c725c8705ef75653e5d060dffd16961a5391ccdc012f568d7fccc1b4588c5aa0d4e33fa8669f2d9ed16c326f9d11179fec7346570bb49ce08f131b4cd83bcd98efd8565c5e2395ee4199e5ee8b11ddfa62a7ff8cea1e63116977cbf4f88c374f2cc2e733aebca79dd9be10658ef4a83e5b77ed3c3777a8cb02f27778d0ef5ecdab49645763d498ef92c624884bde3faf53353904ae7b1e88ebbb91c653db3458c69604751f7382192e656e3313205cf04265df4f7e7fd4fee59bbb1e3feb943c4668db353d96e32fb018ce9ffbf3121e2209cf47d4e00dff09667fef5eb909fb39bdc35df0b9d5fc18efc7f03bf5f9f1e832b815e8adce8d998e9ead018adce913f6bb3ffee5999fa4f7239d401679cdee4dc234f74beb)
(br 182
(pk 0 0 0x0)
(br 155
(br 91
(br 125
(pk 8 32 0x3fa6cb649824b99825c3f3988bff34e57a32c37bd7163b8d1e4db8e2c960b5e80bf2bd570836e8b795b5395ee4f77234a994eb208f7836e0e3f5e76850498a32c295e8f718d9e4a78c91c82c60b609d3566fbea19ea2dae9dd4ef26305d61ae1d8e3ea66c7318f5c662eb1b2597f973be0549d4ee331048c6e4ff63b2eda92caf4920b6d2a8f0bab8dfb2eb943dc663162388323b282c9927edd5cfade81)
(pk 9 29 0x1272a8012746d90c05ef994ba9976dc336ad2b82325cd8e906e46649774e119d33f2fb9b3ab49eac3127be696db2e9601312cf337d793657775c2f78c4b2ecf5593a5c6081629c2e6cf1ed86c46b8a0aac660266daf0157b186bf3caae73d43928d322ba4d69e4c6d22df6f4fc6796e9df515bcaf5a7e4b2abfefcd59b4f98bfa1f9ddefb0d7a5fe92fdea2bbfc624db1ed255a3ddc9af231aabd8b639360b3d72e0599e149b614ff2492f9d18e36ad0e2b976c668b11cca8220d3ce176c1893167811fb9c4768e6e11c7b895e3c013a5b9d04667fab468984db2adf8bf5585b1bb653e0a0c4623b1c2aa669e5b689d4c56ebd691b26f9d3bfc25cc78992bb869f5a33329de63868b774c675afdf92ec745b844750d2fdc3d95c0b4b139772bce1b8adf5ead34a5df8f709c7b70b3da22b7d7fa29ef772c30095e2c4fdf80cef4197e467ba9f97198ff82c773a2386c3cb8a0b84f6c719877575eb456e831ec696cca237f))
(pk 8 26 0x365d91ffea79fd3e093af84f55c4bb9932e45ef7eb7774cb88e01d8c3a7bd38479f29e45f521ddd4b38447652dd321bb8c0753bb60b67a5456fabc43ae18316e55775c95dbdd7acbbfe0b1b5ce3845ee6619bdd919a799edb7ba7d6ebd4cdfc58ca2f6dc8eae53cf1bf3f80995ee43baa831998ff54595c47d989b29e4b2494f9b1d7bdfaac4bc765cb8ecd0657775ec31201bf2a97e637bbb6c73ebb30dd3d4eb77757ae106e0e0800fd5df3bcf17a97b6e4922f75d8d))
(pk 0 0 0x0))))))))))
(br 154
(br 156
(br 170
(br 194
(pk 5 17 0x2086c3a57815bd7665019cd7ecf7fd56c7256bc34607875d6bb32b1d8a9)
(br 171
(pk 8 27 0xbf04b1c943a345481eea815968fb12d8afe33fc56031432bc121dda8f87e6d260ebfc94fe2d38dcccbe7fb8bff714e3d685a2303c66653b6fa7f71b848f98b8c34d18140665da14ba8ac98a46c44b081ec753c44ca68c0a030da56bc5c2d89ab7af11a3eeb0d9fc37dd96036885c8457b32916a4ec70e8247741ab4fadad9ac30f3288b388986bcd7e0371929e3af02187eea516652d8ce4679930f52b66bf1088e681e22962d887f9e88e716bf07e567f65928080c440fbd)
(br 115
(pk 5 14 0x366dfb434a57a5b0102a3e65019b6c75db1)
(pk 9 35 0x1d4328ccfa2734ce3ece35b05c0bfab5615d877bfadb522fb0cd43db34ce4e20f15aec7d9ccd190afc06d78740af7585542907a53dc07a69770e83eb0994c436eb9b8e706292dde89a1345b3bc56e189dde22e1dcc70c7356e58ffef049b1e41834a88ce750516ed898ab6e02ad25330cd943a88e08d93488ea658ef8fac2ad017ba907d85fdd080507deb78ff1cd5a95210196d9cd1b0d7e521bdcc45b79a317751d72c67c71bef5615d9b7dd1fc536e639181d6268f5e2b5f92ac2bb36c073c9a03a3e156688faabb6057f66ecb7f41e0bf74ff23f5a5be3b3eac4d7f3dc4683251583e9533827e3bdd561130159d5e90815760332b5e0997b864afecb328890b79b74f07563974b0c405bcf74d7326d5b1d9b9f57a4a035dac26d92c681df69fee37b872f7adc3b96e668f934786a9e953eafc468332929e38efebd36c564bff9356ef7119d626b7d78157a1acb2599cb6c7018ac85766dab8d7c3716815db36c1304051e425b159ee8f96c4dff5d874045fa8f8af2aba808745c5b6d8245642a47f0fe8b52c78202226d86d3c2dcf161fdcdac59c7fbd259e8c46623427346955e9285bd7b3))))
(br 165
(pk 0 0 0x0)
(br 172
(pk 6 23 0x1c3edeebbc3d9f7a8f250e9cdff0dc3f3f60377ddf5c9286cef8d68aacc9c4b4b6f70281e5d693280dfdaf39dbc2d39d58cc051f)
(pk 9 36 0x11929a4f34d61abb100f7d2af15d94e9a943623d79b6fd961d3def47bdeb2dd657a3c95dfd99efa39e5fa58d39e11d12274795ecb0b928240468eacb2272ef2bc3aef987a209015209afd9b6c50641ff43aef86c944b967f6fc9b8e5bcf47bdc4a047d814b413d78055ef72916815a24b328dca181a3e6de708afd74cf1075ecb8ce6ae22bc98fb1185c5a5d029951f53a88523acb8f72eb0d4928b95c0a11b782f5a1f96111a8847a479a2c448f664dbf012f006f5eeefb1c161bb668fa3dce5116958a18ef04a1f46bb69079eebf03c561b92baa6215d0c0a8f6582c06510ba1e6fe30160f08dee1d0595c1ba956a5e4ad15fb3ceaae8ac17b3d89a33d59675719745c4d5157805cc524b8ea747daf01bbeaa08da39e5def733d447316b78cc578d857b0d486c662fb6f3460396d4302a270cd285aefbdcb605bf32eca0314e90b41e0b06eba63b459fb329cf568ebd1f1d78c05fc2903c464b7bd1ebf0d9b34a26db432fb399942f292bb68fb478991385f1c3f6782402c77997d968d5efb5e8fb8c57ff))))
(br 120
(pk 9 36 0x3eaeb05e22d54ed2745aad865d5b87f7fcbb9eb048f976dc569395e5995c2797719891f4257d361d36f9fb9f54a79f0e4d83c82ded986731f0fdc6ff9753682fe21626db44faf0e55170a45c0af32d1f52cc0c311feb747095d9e60e8254eab0295c94aae3a3b870fd0f018b42eadb085207bf86a54072be298b539096d27754af0e974560377c292fb4d815af27101db365c45fd55d6bb33bcc69fb3868995c122d4a4ba879aa59b3770e6d98813dd6eff98a8ea71680b9d5dace97d9fca42f9e2931ca4bfe365d36ee977b3714809db834f658037e943489c3d79e88af3c758f9eeba3dd4db96e0f00f15ecb89b0abf1f97ebb6b088ece57798f3da7a01f1d862ad9dc3bb633bbee1edcdaba53d0c25e9daa77fc4671b1f2dda28b1efb47e50dfcaea4746666d8299615d6f1619048eb09957e5776f3708c33b71d2fc5bf7d96090cd5f0d0e9af571f866ba7f01812cc9b3cd5fd983fa0a95babc63a9f76cc57df809160f14ae96e926de66a9b6efa3e2b2e80dc64d968146ff7659882e2d7f28f9bbfeb081ee62f)
(br 114
(br 159
(pk 0 0 0x0)
(br 171
(pk 9 27 0x7a565874e67f35bdd7e6ab0d9ea40ba139b3c73bf9a678e5b300f2153a3eef975c6eb619fd326aaed4810943583cfaa4fe1b79afd9630e7aa6c39ee842cb5da861d67b9d3f974d5535a03d7785745cd0d71f76db334ff8cba832c381215681faf189c6da556ae376f3c2c52e1c61cfe9b251a02e6b53b0dbb7af2108909529921e0f6cc07b5e05060fc2cf36a81234bb041d5f95f0fd8be5d43539fead719749a049b9e6ab66d782d36561df037e9ad774180e6a8b577ddbe315fc39fb7b94fa7edb3872b049c3a13f9eaa42699705327d4ba0ce6a5df6bc4d39bbea72e7f4dbdc7e0b2307e47fdedc71997538e8f98e0f0dbcc07df98e3a29d95f1edca1adc7e6bc4603f8cae1ae48ceb848fbf80f5de3a81fdb3f67573c8fb5ee39b01e061d41fdf264e983d745dc0fc31c6496db3d6fd03c069b3f977df871ba8e9770d1ac5a8ce80cfe9b1af8fc1f83e86cf3f74ecc71740e1db730a725df824d29235d82d9ee379a6f2fb41f80d048fa4f3647efd6eef80fe36797409ee034d9e6afeccb3)
(pk 8 32 0xcafea4025b03c9c4becc5d66b7f6bd06539660bb54f519e8e2b18ff5553ebdf823a8373dc5ab5ea715abe0a1e551d40e2db54db49f6e26fb9fd74078fc28e4b8322d5d1b42adcbae3f77f4226fb8180f51dcc17cf0e66b159f55b8739b054e31426d916634735fc38ac62ba145b7ee2e2cdbc2dc0f136f20b9bbe577b96c5c59cd8844a47cbab657a3955c6737fd9e02e1c2c023fefafbb84457ea7019280c1050060dd8fe2ccd55fecafb2c2cf8dc39ea42493ddbc314ba13a557e262cd4302d1ca18dc752a8b7ee39dda753d4af8acb3fa887be16736bb01b3c292be9b1f81e032177cc547731c7f528b3c92e1c2c8c35f471bcd6655d95f08d6caa73620353a6d9e0d6de0443f53ffdf5f848169b31f3)))
(br 116
(pk 0 0 0x0)
(br 174
(br 121
(pk 8 32 0xc29ea377d40a2d2ef37f9a1388e09fb4a549623364783c366501e948fb5e4b7f4ca0533ad980fcb5ba1ebf77c35b2dc3a91a7ed799c455a5245be88e984ba831760cd26caba620cdbb029e77a1b02cbd0766f0c1e4db70479a828b1c9c652d526c9bf36be3580e6525948995ffa9350652e302b48a41e5d14f6cca1466d9e551b3aaae23bbe4db7c726a09aa055e9affd5bcfaafcafeccb32117ed9e79afef9fb3d49682b703d1f2e9540abd6d80f2f)
(br 171
(pk 8 25 0x1940f77e1e7f4c90aec363ea0ddf3fa9d7e5d82b7522d4bf6a8c61e57d4e8fb8cbaef89a94c8886cd56bffa03f870a6fc53f5f05a7e2d44ad522f872103d6fe63cc25c61b15858ce9603c5304166579afdfd4dde856345e03c2747e35f1fa3e6dadc67ef9760935943632dfd2904a0e092e1d0dbd2dc471b66b571b6bd0275e07fe645df130ee36e316a03e0858a4bd821b059fcae831332adf1c29c777daa5f95f5e9b79e598cb22c0cb3d989acb253f92d2a993e9aabd17ba61c8ee832b9961ebf6cc3416f32d)
(pk 9 29 0x5516c1620fa6397cd21ddfac42e4aff96d0f1f6ad1117b10d9282dc7208bcbb73170c3a2c92872874f10e560bada90bd2c824cc36f1660b39a060f0aa4595936580c599285d5c2cefef4338db2b01de8bc957e0a47807044d96cf3780ff500f62313d2bb8767bf6148a44d2f00cb38273ade0f3295c770b3bf18e78ffb795deb872680ff511e2cdf541bd17add7e4dea0b31b8bd7e41faaec8497667983fa59e38acc72f25ef59e991dc8fb7ae304393ce2c822cd8e367ec23e696c7725b3cdf7a2b71e5b8718e04c1fe9bfea4a0189df90859ff20e7ac392bea55d79046795ffe957ea65c79e5d2e1b3ea03afe09447d40eaa627570e716160180fd311cbb4d0e92c4cde0f11682de577a41b880d3cd56680c45962cd27ecbbb77a209dfb9e2cfcd1f2bd713d7eae1ca20511c078d84d95af15adf1dc6799bc0f2f9b01fdf129483f1a14d6c701f871f4d80ddf1aafafe82c072bcbb046f652bb662f7f)))
(pk 9 31 0x1617d7dd362b3ea2e5549e1612f2a8dcebcb97d995c96cc4db547137dcb3719eff505f066c577a7b81b5e5b9b35ba0d96659a6d8ac2e9b6bdcc01e6203bfab0a3c360a6deef10eb69944506e37d459de848e32cd6ef7d23f81ee365c44fa656cd36bb25b4bcd08752cf873dc7d68ecb98e4d831f2cc83df107dd5ed98f72cc0c5d622ebfa1e03f0790769668370e7d258c2c3fcc8f8e9945a4a3a8c7758f9fcda6b01e359685fb6e3e7d10bafb9c6c7659fef44a5eae8ea904a6bc73fd5a6488e22bf0fd7b347bf9ac299214d250b34b158b42c79dfbb63ba0b682c9406627f25aec845a1a5d5eecf4935b343d6e44e0787e5e211de5d8fbb6da1fbbe2d2dbfa8f28bea7f51d48a3a97d5e82c45b3314d8bc5c35a650f78a9c569afa8b53635f4708cd9fd6e358b45d674426dafb0d6ca17d840a32deb79b343d97058b43f210bb697ade0577caf316bdc3bea035846b166aa3f85c0f2a8ac160377de6629b23e5dcafb72c253d7ada0f5b8bde6d7b660bd2425ed1dccaf16cf))))))
(br 158
(br 165
(br 121
(pk 8 23 0xba4b7b8a4752500bfcd1ab5d6228f6f2ad1f4c85cf7ca0780f4784a9c61c2ee4aedb53f6d79280c0e391e161dd568f32decb66f3d5ee11175d8695bc911afca66847811b4b008886daf00dbcebe714775e6e30349ed7c0773a1b37a3f3620b0cdf27a55674eaa75faecf549deca6295f16ae36881b796bcdf179c9b1faaa03a3ec60b51ee0b78085c36e7758771e872bf11b9506daab57105bac4acb2be7771dd36b89d42ee32ec592d76e70dc512f1cf52aecc03b9)
(br 116
(pk 7 24 0x5ce3b6cd2a99c174932861c687fdaa57605d4fb87a83e6c248699ccc3e228b9fe649b45295c995760bf3a67cb83dc54cb2e9b57ae4b67aaecca22533e2bdf4078655ca97fef82e7b6339dbf13e37663dcaa64b9f680e172dbbe7a9360f5dafd2cf70b8d8a707de81104a9f1d75af4d3798db30e46bf3)
(br 83
(pk 5 13 0x9359ac5c073dfc824ca6da7dbcceef9970b83c8a16c7)
(br 86
(pk 7 32 0x104040f66ef79f57ed9b1e2905b4ff73b0ae30790eda8eb38f13a36e9eee8672a6dd7c522bb79bbca6d8e2e4dfb883efd6bb1fdea0bf25c3ae24d98c04fe174aaac689bbd37bde3773181e03e62f6081eceef85ca8705e6ad2e7957ed7fb8ddc05df3d67c1ee692bdef5df55)
(br 81
(pk 4 12 0x2086f97cc6ee2bd495f5393e04c6ef85def)
(br 106
(pk 8 33 0xf171b65b47bba0d8c6de36dd89143fea958716244a7788f759ae5c91eb1fcb1707877948d0691f04e58096f0d2fbfe9a363b373d5fb05d388dfd501e6747a97e133f145607c61db46753eab8a4e20b9fb6d81702b3acb86ea72e8d4d754af68bcb2d9bb79ea2f62909c0a9dfc9f495fb9c570f21eeeebc3fbd4dfd603466b8a2e632d9b71f2e8ac669f7395eea22b7f987f4acea036f47de59c07f7c3c516df7ae72bd72efbcd8ef29a7acd84b86763e342d0dfcbd51e1fca7b396e4f35d3957b5abf0fea403754a57a0947ca1bf9d529a3b5ede049add6753d7680356b967c9279f3671cafdbce68e533bfb9d2436bdaf8ad6c0922bc98613432d9d66c73af4b0efedfb31e6bbdf0df1f28772331a3f287938b5e0315a6ddf17f71ca02635222a71fc041e00fde6ddf55)
(pk 8 28 0x8a5552f7069980c61ccd2995e5af1163eea038b87b35f7eb3708781d96358bbbaf20f06b3a9745fdc7f88a0d1e1a4907daf3fa6686eb1ec66eb3ff28cb9299b6c560d7e67dbc35bdd9c01dfd3efa3fc0799867cb3403f7c9b7e1554ae4668b8e294df30f76fbd3aae4ba33d98335c99f95f049fd065235baa57a6c51b52a52ea95f15ec1771974feea7d63bc9957e2b2abbe63f9d39e20bd39fb77d56334f9eaf79b)))))))
(br 174
(br 195
(pk 5 13 0xb0e940fff82c1b113f83d04772fb15ffe291f9b7f4392586b66cf)
(br 121
(br 155
(pk 8 31 0x3955572bf297f46ee2e334deb775576f314261d3ec57f2ccfca709a68fe6c091b024140b0fc1e075d64d321de2f2b92b88d68b0d4181e67bf641f994b2cca121b0f79ead43f9d1ed256771c5a88a6b2ea9f9c67b5f26d860e91c75fa2c0a12451fb399f0d604e3de8aa6f0d29755761b3c9bd758e5fa0f61cb1cda2c7b31f90771c7722a922ae84914ce6f1bba1e3ecab1f07709290e813169c8a04cd9bd1f2ebc97e8a739e7124aa0b046f6bcaa4e25f693dce6773a37707e7d8157af51541d0fd9cb0d4e45aa8121fcd56cdae4ca13bf06fcc6b1be7dce73a9038f69bb339cbd9b5b)
(pk 9 36 0x15b069a4966e0b7586936ad6bd9f1635b5f1364dd3f94cf6784a6bfae743094fd09de5c2e9af4c77f8c4cd9ceb7a0c378b4694fe2cdb8233ca80e414a63a931c559b1de3ec06cdc3f3380e6f226be1fe62926b902509c77a6d1e64b5f22f973acf1f647de75e04b6c5a806f34e417a9e574af80ef60750496289b5f01c16f23ec962e5b07bf3172c0fd821848af735fd73a2600d2e2263b39edceaff0c269c43665bfaa4a7e9502f8e0718e779ec5adb07b9a531436cb168e78a2e4e29573a6701cdb7aae483878cfd6c1e20a1e1de6b328483f5d3cf380e23d7da6c4cce4b7a9518ddcaf9050f20b78debec440f01d9606379f60b57d81e4e226db3c8b43f454124f7a9e79cc71d0fb5d0ef8782c4de79e046295f5cd3cf6cb03ccfc074d80cf5d785ab73e0fd89d711acaf8f60663754b6175cb1c41f222cb73aec5ab963c52aecc7f67d0f05))
(br 176
(pk 9 24 0x2cd1e366f038d621e6b47e286b02cf8cbb795936aa06c07c7f324e554f86e4a45bf1179a64725d3cd30bfef10e5d32e80e3bb0d06bf328c6de3a4d88b3c2ef27b65c06166c765c342e52d9a7c0e6cde2de127c72314cb8decb94b2e2b6693874daba6560182bfe0281cf35501e2e5b3593e0573e3acbc72d8b0c6de4fecd32552ea6de61d03c4d92b2d3e0732d9fb678e01dd84426b416d270eff4de59856038a172d4c4e1304916d998cde9703cfabf1d01b2ecb790b138baa1d2d9eae10748fb786c06d7cffc9e0522f95879b291fd8f2a9582d791337a1ee1f322946223f5b4f64a5334bbeb0fddf172c2e63a3c3653f5d8c6550fdd59b31d49379636dbdafbc83c8f23cd661e273395b0f1179297fcdb3fec63a38fb6be771afaecacb6091743b4332f1de4220937bc9dfbdd56afe29ff02629ac2b36c143bc130f9f0c72d37cfa685c4cc7090df97278bbd573c1f8484c5659acbecb0f767f66c26bbb5f19737e4d50efb3a6d8060a0266dddcf25a8bf9b339ff4551d0f36c0ade3a0f6c66a8eec70481a4f3bb875ea03ade133e7080d747909cf0d6f29b23c2444298fcb639ddc8aba0196a0487e6a8167cf3afb3c6cb3a9a35b4fd36b659c1)
(br 83
(pk 2 2 0x115bc07)
(br 173
(pk 6 20 0x8798d9bb0d2ad7c4d2762779658a4d6475c748abbc5a57c2d2b073cea760bee2b2e08b41257d89d4ee6407)
(pk 9 32 0x87887ff5714d53d61c1e2d1136c52335509a6856603f2ede2d61ffc3783c721ec66dec332fe2199dd718a1499cc8a445f4079175e261a3b9f4a69c6f1dc74b90d4d4db2e33c726d941359a0d1e879fddd45ae495fb29fbfe22da899ff2b1fb251b09c0f88b6b6a8f7ff5f14e7ef2cdc0186c9a2ee18e22d3543a1df9715ce1dde38aa9714dff935968fc71bc53f8a5511369766b1c93c6c1c4d5738d6ce44577a9e638f806e7e65f907935ff1583e37b6a38ae2a7bba8b1f6454a4e222e1249cfde4aac7b0e0fea7e3debe8f2292a0db4fd924eede018d3fef5271796395445c31d729c8fb979992866a98c1209fb4fc6b2eea72e8748bfd15813f051b5fb24b8456ffb1d7d8773fd873fe7d8abe49c5481f81e558fa64366c52b61317d9ea0fbbaded786b6c76c26136347868774ca3ead1ae139160f8a0ebd47be9b376f0db1be3dc2e9c57760d714dbfec7793e9547304d7c92f24a01cd1680ec2dd8063bcba95d984a3ec56f27ac27099fa9b1bde4362758ec4eb0e63a6ff54f3ff360f056666ee824aa0f9f5ca1b1147a6b9cc61d63a6f0c6f47db66b7737e6e22bfb1f0a7769d9cebccc80f1c96c8b2a00e28d0b))))))
(br 180
(br 121
(pk 8 32 0x88b4066f0de67ebcd6990d029a309cf967ca8f1680e1669fd993e06f6650d9257e4563a50b34f83cbd7bad82cf667b9b1cfcabd4d6ccaa8f458588ade37cfb1c9a0f0db84457e78c7c101f725380e03b717a03a9d725996c951e5eb7b1835a7cb6fda862db386cd189917eee74928f01cab6f522505b8e9b5bf29ce451e110d8ddd9ca680d2796c07d7ba65eb19cb721f9bfcc43c0c5a22051325346524973a9b22edd1e4feccc61adbd2c6f17)
(br 123
(pk 7 25 0x1d8987938bfc158736c7f1fe2c57fff96c5da1977824581dd33241b0c90f7d78bde294d9fd8ef622bf8592c7f17bd1bee4823faaa9cb6b0e6d999ffbb1fd05fb21e4e36e3ff7c1720c563)
(pk 9 28 0xcd06bf0cdec5aff164b3198fe6bb2d9ff9f1ee87afc0e63bdb2cfae52cc1678e5a8ff1467d9adc3971db494f6167b309cf9167b6f7fc2f7aab3f6d78ccd63f85b9d4e0b4bb97487c7d8f16e10c237c78946cf61c4e5d98d9c791735f47be99b32269fad9b3f109a3e091686c77e7c9b4ff9e39f4f30d9f466cba647745a90b39a2716f16fdf6d2fd37b6cdb4ebd06cde033598f9e26c3c03155fc12e15daff625c729da8f0a769c5fde75a90f359b4a5359ef38b1bcad71db667cc98f7a798e6860a5ff6adb2c4fa869c62b793edb3ea9ebf77caa5b0d0fe66598ceb72ee8a261b521fedee4579f51f4b8a18b3538e379495459bb6b977c526f830cedc975feccf5dd7e7dce24d9bc897896c36b9f327d7ae12dadd0f4d5f81336cf2b1ce0347fcd167f295f9f5964a6f06cee9a83cb83eddf2aaf4fe34c7526f2d96f28da599fb4d82ccdf0f9f479a327fbe166fabf2db2ca5ec799bd9f99e6f9f754564f9696f67ee024def6c632e47f2cb69b04b5e9ab0ecdc06ef938bf888bc1)))
(pk 9 32 0x1c920ebc263353d49ffdf3a7b26be86c9c5fdaf286062d1587409bf97732ed0eb5e030b39a1c9ceb386c5a465cf99e62d8a3aa5813752cec258767eecb03f9671f739772bd9606f9c573b05dd3cdb64b8f1b5c6035bb45ce2b2cc7bdcf7d1ecb038f77531cd812efe03f70d88899ed366dc14aff9c6a73f6d14173a3e2d258598b56125a3f36524acb079c79e366ef9673e585b4a5d5110ce8efb7457bc5a031624fda6d964a65d360bf31d73db34fbfeba2df1cc7037c731deeeab3d14c74b471d5d5f916da52cb07851c9596f7c7325742cfa3af28720e9f44603f6bd8f6cacb8a3c5ffc6b31807917e6cb8f81807b314772c1328430e4af80db32d1e7ff6be2cd96cf74dee03086e5788d6631ee863631c0e328eb6603cd7efbd104cb07299587e768d0daf2717f5eac2652ee0336c965d17))))
(br 118
(br 170
(br 116
(pk 6 14 0x61cd67f71dd8eaf5d8fb0d9fc4b0e9ec8857913fc5857d2220339fac243814b30af8ad7cdb33815a5cdce9f)
(br 156
(pk 8 26 0x1c714d7857c57747d9dd8b4a062bc0e79998ffb8225e3c2bcf0db056e7362969efff8872f48b9a422b32a0c67a5ff57268b5af6700d8800d2e98a44aa03e4b3af2bcc35d34d4a8aa83b4ae1f6457a22e0dc6d14147caf0ff10e63161ff28690705272bbc5d320cdd0a21c8c509d883e54d8b66ed169fb5f33bc969ca4125f111a781fedf2bba4a4b0d2b80dee452591e66dad782e95a7ed7d0b374d20fc48b84e0b9115ab12d0b4af109cf95af26ba86f04cfdfa0502d830667b0b79ce9554f36cd2578b4aa22f10dd1ecbcf2515e546ce4d1b2c06e9bc49437f700caaf71f65b43cd3e7a2ff8e8f7b0dff0d70b1cdb2d88b3731215d8ce28d88f1dc8b061b6f339f4c40afe0ce87b6cd15b3dd6e9815276bf49a333f47aac4436cb7fcaa7fbf)
(br 181
(pk 8 29 0x77747d07ba06016267123a1f144d03610ab163e510081c628347d6914072c4279ae547db568935cc1f0aafec507c071f6d18fec4887376f209e883a469828b47b2e8f9555ae59a34ce2b0d3c018a961686c8236eca19cf4fc3ab7ebe456d917fe37f9007ca2b01d973a92fdc1182b0e68cea4b65d2a2b7bf9c15c592804e704eaf702b138fb01de6f423dcd09dcecdd0f6f5e9f5a2fe5b)
(br 121
(pk 8 22 0x378e4c58ce83f87a7edfa6bd544d8bc4e4d733a88b96eb579b6c7116b0f357a83a41ef4cd01399b79e1141755061ba57bccac300b19a9f33a9ed7cdb399de790ef6f4fa9e41a59af62670d9947be123ee6bff70df3e7547dc253eed7e732a9f633e6943568d65ad877805044bf94a87bf2c4518f7ee697bad847650f6af56831edd4c747dcacdcca832bd8e69177e1b2cc4a0a1ef3949fb0abb45b3d8e3d33a3e5536c0a5b8f)
(pk 9 31 0x12c038cd5d7adabac050695209c8fa0d7aea0175b925a7d67cd117cd2c03dba5dd0d2abfe1ecab1855701def4a550735b4bd7539f9663d977363c47d9625bd944062b7286e932cb32a91114e68fbaa77b139d5347d80ef2de38737bdcb625dfb791988e959a69eb25afce61b90aec876d47b38def74562109ede5ff32afda6f5e63d5db5e2d2bcd29473f73a8cc073e1669f0535e8afe3de29ec41f91a17dd474fc5874f6377010ac14027791f5f6d795e0ef8a9f036f06dd9b623ede8b33f2ab84af639ed7e223d5db386d7dd8afc947abb36caa0726ffd9e5eba806b67b8ac0a47bdddd20dbdedd33defcf2db19966559e77aae4f989682b7bb5ede57b9d96eb23fe46fefd5d9b65e82917fe4d2d2b80ecf3ab98f78a7b6bda2bf7f22bddaf00f2c22e54a15f900f9e7b96989ef3e4d5712afdff4c1)))))
(br 194
(pk 7 32 0x9be46f2b97ee18ee635d95d9c8b629b7acb8bfbbe6d9f0eea28797ac73fc18dece4dff8eef4701c87e7b5e0edf811b68a9b2cd5605a5eef80d3e15d06c36f3b8071c796f4b56b14b661f0e87a8e07f173cea112cc370befda36113f8ee99ccde8f9fd7ea3fb9e7de233fe2305037dec5346756bd361f815ee1bbbe5b55b1ec22cf8c6f33)
(br 182
(br 119
(pk 8 21 0xae03f1c8e8dd5e2d2aa7644e03bd3f9d5ec1d05188b82deb82bdeec27503ff2e3f5c759b4ac503f02e2abb0c0a1731e887b572b0c7cd58f5d5e4645795d08b02bd798ebd73fc7cf34f9eb83ff21b8bd368f9d4f21d57974a7bfbdce9cf8e7478a73a239d5ee1c4fe3ba3ee54fde8f6f72b0298793c0bd715909f2cc6b0ef717a3e6717f1fd477ab5f059d57ae501c5cf3a23d91c1)
(pk 9 30 0x5c7562f7698a015b15ef48ff5c073189f417b01df5ff5f4a2c4b9379609a71cd204eb5c8dc515f79e0dcbcd19b34e6e3474ca9ebf747b44ea38b91875ce7c5a3eb08681b0613a57482c6965dd99fb8ddfa1b8f52beb80c3cd2be7b572ee95cfb8ae9a45c9cd361cdc7bbbe972f27e3c57d3f4726debf742ac6b1c2c4abe94aa3ddd51c5e28bb348752e9f0dd277762a2d840763bbe056be8f774db2ea3e1bf54d30f15dd5470729f22747c2e03b1d4717c59d57b5ea59058d2851e0c53abac375cbc91437f72f42c0a07f15efebaa88a47af5ea638b9cccb353e0568bdda5fcce12b1ceb7af04f79f8a23b8767af40a1b68997fe20a0c09068e56410e5dd5dac29566ee1d472598ddf33b6b3d3f7e0238e05ab98f04d58ba49a0751cea5501566dee378b7bcce7532cd4fb1da6f4832f60afcafff8050475c7318f84722c15d11704415fcdbc8101d9e5645348db9017a51f2abfe5d5de88c53e412b8050507347ded9867726fb8afca41bb15efe29777a1d3c78a459aff978d39ef71d1373dee0731e57d7008bc17cc2ba2a6a8e956d31c8e229b3d793c578ef98d3c97b23))
(br 112
(pk 5 20 0x3c5bc574abb77d86cbb84443eefd2e9a3c3799978dfcbebac23d8aa3afdff1662b)
(br 119
(pk 8 30 0x4a794aa3e730bb3901ba63ada18a6c077a3dbc6f4165795cfece45aa0c8ece2e53540714a2cf03f633b8437b89c62373c4bd1f82ca236d097a5a9fd9cb3fcc10862c5ec11dad59d22c65cfa9e4a4b208ddedd316ace52a512090b0e6ab4d570e070aa6aa3ecb82d3f01d2baf11edb4ab2e4b7292b876bc1415c88af1645f2b0e291eeb16663259288cd16a4d03839670578b27d86474a8ef7a0d2cc8371106e2238355d06953a7e33401ef5083529145dcaf64d0a2c5154f22c78bd363f19daa41f2937ac514baf0071e0b610c715ce8bcfe9b7966ea39997a02ca378b0d5a570aec63d611eaf4391460a3f14570397a3a6724f3bfae15cbd8a3ae1d9eb3a11e9f7b4dde887cdd60559d61b3e08bcc59c80e332b)
(pk 8 28 0x2e9048314ae198bd01c8945af3136e080726ca37ae1db4c5975720c2e688b22a7afd2cb320a1cbf9f5d8bb6d67a54031a7b38db6512080c5f7ad7aff4a7c575ea6c0e94a78cc0d04af47de4a2d7e93d43736d1e1d159899d0f01c5feb9142ce085980d2a1a459ba46d9e2348917872fc0ed79373cc739206bd4a874c4ce1a03fae10714355c67e4467f0f255b6e1cce03958950835351f77e60ef210c74157789752ac39a5e11037af7aefb87678b342733aa82cf3c837e4b5da3ea7868962bacb65d77c84c4db7ae030069767cf936aa8f17d8431a6b3fd73d8ae598aa9a660af2cec2ce1660770f9c89745211dcaaa3a3cf62f7f02869f9aa554a20cd7f67ac26dc501dc3af45cbd4179a7d4f70e2cc8a2fff))))))
(br 114
(br 170
(br 156
(pk 9 26 0xf7c18c99a9549f92e3dc0edc448f01bfa263601bc89f6ce34a6d6bd0fcb8db3d30dd4ffa6811349b0f1374de2cf01fb9a14ab9a4d830dc515737ba61df8cff34906f2c8abec1d7bccfc3f11130d89456124d7f597c645e75ee1599f9a37f50f0af2e0265b6c9b14443645e774fd488343c2b02cb55cd33f0debc2647a42b10a290f71a3d75dc24d2a23e64d0320dd5962362551143f0280b95a54b3c83ff8c7b66146cce2fbb700b29577e11afdc61aff95ecf3386f5f01b5efe6d15bb4daea3ac270d2138b8874ab6f3c53299ce37be6e453a9cd492a42720dcf6bad751a3cce4d652625c14cb8e6d7db96e06eb26c522dc7ca6be05fc5dca4ca94393ca9a758a84e27e60dc463a71869d1b95e62b5f338db7957043973a3e69b48335d59b8f44d8a51e51ff2c271620b962a2c3a03a9ca2cddcede7185d922bcac8ab64222f8c149a13d786ddd02b120c7fab4577596e1619186d73479554e0fb798a6b9c56425b67268460af7b8c17735219d8b6cffa68cedfe4c3134a945e40a5501d9725d9667bb32e8a7f14c10e4464193d20f)
(br 116
(pk 8 24 0x1ee295b43c83c33db8daf16ffefe5567977248fee5d05b4623f19752fed7b2c0fd4848dbe3d2024fe1b8755ee31eb9cb61c98b2def140fd4b8d088893eed23eccabf24b8dfd8565863a9578155abf3128b8c2449b3a4544e695dd9ed79083e22ffcf95c19dfc038bb98e79b9776592444341f4d05d8a28cb997f721dd5048144c3728812264df7c332f1657731cd94677b57b8dbc171fcda178a75659a7eda0f01cc6de62d27d5f97fc65b0310fd20563a095cc31b81dda57c896595456515fabc15f45d2c307cff35ec1ff4cd31cb8a20f36936867f2fd0dd5acdc3f02819bcb3)
(br 171
(pk 9 24 0x1482461ddd12ba31875701678ae249dd9e7547cf695209db55587262079f43afbfce68499a599d1e5c9a2b3cc962bdeedafd5ada798d65c0c5fa6badd53121c9776d8e21daa40630ee5670670780cc5c6f73ad3b01ebbc92eb2b8a66bf807b3c18f629c2b6977a2a540d747ca94192bc50e4637b3398897dd8618e7f9808951f317be5cd7b3cb33ccf3575872b36ed465458699c127b730b3679779b6daaac943a0347d466867f39f05987f8652feb853e4aed9ecf37335e2cc080c9af7018b7e7f5dd30dfe0f0db8a04a5288140662d3f03c4d4a078c3f748abbc58916d140fd78722cc3fce637ecd072dbf7268d2feb493ce875d79afbf7f261eeece7f54a48920f01e4ea283d1b01b5e0794449cdcbedaf89a53ba031bf79452832bd973d80c05d3117589bf856167af0ad4908a4962b2e25226228e584d97f3024e60f07b64c5166ee8188b1dd45fe6c1)
(br 106
(pk 9 29 0x4d32e7de76bc039a523edfd5bf4bbde2d7dcce5a7673c3daf39ffe0f01e7fe9812562adb805ec013cf141e84d79cb14443ab7288ac359e639b802fe7a03c07f2f90c7949fda0350d35c24a12fca9f7fc3aa1b5ec773b1430ea57e01ce7f230fe650f38897789315ab945265c7c1fe70da0c7b15cce714cd7f00cb327c42f2a198637ca6193394f4fecbba6bf167db36935cc599fdefdc7ffcd96454a7b84989ed344b94a103c0303760e6de017f6780fff8075eb7159150a9c3a1bca3fbdb2e22b7fb83f9f397cc09aaf298adee67f6bf9c48fb38b33bc6201a3c2cc6c13f71ee7ca2cb6f23ccb9661728c9f0966e3d2539e28de51f37744e3ca23e457e1808029f737f03f4fc0c39de26b33468326ebc1f6f0dee6d7ab47a8315e5c3d7b111af6f07dfc077fd9b837f75dbad3e0245d28df4ef311f6f454fb115e42cddee62062cdd4413bdcf2733acf82e959ed7bbaff9e52402739a33f2cc45b6039bdebecdc95e65fa67e5173bffee0372add1f5f81e2209f2c33a8c408282881c15adcb33a80c371f0495e0980fcccfde6285fdc8a94724c4e5c3a9662b439e22b052126bd8087fff9b6260f115b)
(pk 6 18 0x25c8ba7e25753e80fd7cda0fb9bddbdff43ddd67bdecb01cae3d2486a6b11587b9700f65d8f909b6c7f5b)))))
(br 174
(br 156
(pk 9 22 0x34b39aa7ed9c988ef1061335db0dc44368f34a90ada43b96316f06c9bdd261262ce477bbe9f70f9ebc34fd81b478d5f81a46697b2c2f06f4bb6261ca551e2294878946a7c0c264afe3aa7f1b20efd049706cffb41b2d8adcf9bbbeb91ca36e71449b2fe5a4941e45bc90f35463af49d2144a5a858723569ce556a2c447ecb81b43b946de5c44f30650e138db609cf3d30091bb85f1bc88982774c3f5dd44e3578e6f39604813e4956e7a6bc121fae5977465161909cf5e40c1461605e435b909dcc57273421cce2635fa09990aef58eb8c6c4cb8b8980d6fcede31c25df71b2e250d8378ec3e53ccac8b8f24fcb39d7a933047ab1f9c7ab4f908a3d16db3cb9dbc0972b9cae1b1fc98ada5cc618498d0622c79a73899df2f4d25bb531436f3a4d790483cdaf2e52ba713cafb3ccabba3ffce8d868946bf9d6f39d9a13b92f088985c366a9f4aee53f9eaa427df3cfcce2fecbe38fd93881a685c44e4dbc44ed5368599f83e7d0255c577ec9a06d3f00f9c1a5733fcb18973036a43407ffeee2814ce5155)
(br 171
(pk 9 36 0x31b8d8ee484b4fcf67d6d47efbb3457e519d7092e21db61cb2e2bdd8af3619dda4d143878ce8a7ba0b096d3d9b69413e5ad2fca2b966e96ef044b9679898bd971a0d28830e352ae484fb4f6061fe267d708436d06c279ab956bcca5048872935272bc66c61c6d4bdcdaf65afc6c178d88b9422bf79cd3d8ad7d3e0f30ba4e1d0fcbbfd43cfdbaa0b36d97166843c9b2c2677c526d342d28eb38b249897e072fd9c9ae52b06e7c4dceb86a95ea25d6714536c04e7b70e22b0f3586cb4f86f5f9e1e498067eb92cdd966dc5079fc1aa0ae50d3acccfd043b363bdd577cfd9481ecb26c2cda00fdaa21b1ddd683029ec361ee335e079aa7b2bee34582e68f61b2becb7297da2dc7366526add4bf9b62be1fde7af5177d5c1326e6a88694b2ddf36c88dad52ef4d728186a81efefebbe57116bee31e69ace21d2e9eacb43ce7e634177ca59d9f8920614abf24dbbf3fa1749ebc163bd979e0984bb55ca33f2675981b3cbeca33601bd50f23efd99ebaef89b67faf08b6c9b965314b3)
(pk 9 27 0x5bbf83a5d048ae68776f6bc556201f139ceb62dffed50717b0c4f6aadb0976fe482c6bdff7087ec44c5e1d01fb613bb1fc68de07b9894ffdf1101e067f2d54ec30eba37085af25dd3bbbc41bec482c3ddc84d1f0b3689949ddbc6d911fd04dc89b95df5db1c997f1a24f16affa7e1cd76253be2714289d82d06991faf1747343bc05c9ed553877a64d1eb376bd86e5638addf0e9740c9a5cfff79c8e550c6a85b78b5158dea59bbbe2f01b4fd8c2ee5c3637e720304b2f9e2812e70fcaa49f961d2eb0c8a1db922bd8ade407cf0736f8a36d567723ff74cbbc97bfec777c7f098976f7fd9cb8cf15ded8a411bca43c7be5587d7c2abf81c293c62bfa0cdf9b842703d9bb7ed249f5c970bbe1a1607e0b673148205c57f209cfb343fb785294de5eae1783bd1d1f136f2b9f40762538bee29cf3c6bdbc07427132db2ddf2bb4fc0e2c1eae62f0e319b)))
(br 156
(pk 7 21 0x2c46c4a58ebb048ac4947a5c5debc5735df250dcf32939d950c9e38363935af774529aafa44b763783fd25e6901d583f7182db5ce1b9bc988713295db1dc6f38f8a39d37ebc461bb1d9c6fff9155402f5f9e516bee763a1e2f32bc99f9afe301b4280fee690796c1e70fe338f49372e697fde257c736a2f140f2d80e67b7229e47e650580daf02b48bc0f7f)
(br 201
(pk 5 17 0xbdee230dc1ff382c237f65dc66328a6caf2a97406f25be9)
(br 171
(pk 9 29 0x1b5c62bd2ef7bba1a943a2b38fcdee0fe8606f1818892dde0936bb1457f5f1e82652576386b6bdd37343fcb9b59745e1ccb85609ebfcf3c453603670f45335ec50c7e5e134d83d8d263946fbc44bf9b14ced7e3e1373c45c3b5f3f62f26e5d482536033d95c8cee9e60dfa95d4f6d7c2e2315a6afc01a5eecdb3dd6492fb26ab8ad4a44cf672697858059fb141e7f05f80dcfd6ecbbb64cd89490af0ae4846e3410186f3a0efe62d4db55b6c506e785ba480d1768fcf7773af66de1329ce84d2488ea232a7bf59eea438775672039b5ec992ec72bc0601b246d1d6beae2fd8fba386ffde79f2cd1fd8a5ffbdaf9487e0f3ddc6fe599c6f702dc618e4caf0f5bf5775b96632488639b14f7030485df2ed7bf6058f70b2cce9bccd20a915f8fcce34d078820b5f61a94e32bf947b994a4ea3f7f0ce07d7c50d772f51)
(pk 7 38 0x31034756ad6b955efe909c0c8fcab78888c95d794c511446495ddd34d295132b1c8bef2bb9c6be2978baed085fdf1772645b72b40eff9543fed72b701d8e0b3dc111944bb86ecb95deff723e0b5b07eb701f98267b8259801e4ac76d406845def159c4eaef874a2bb7bc4caae733bfed7d432dae8b6f77f1062b18133631f0ecf20f9))))))
(br 170
(br 102
(br 180
(pk 9 32 0x2540f450d627558f407a51be695e5b11329a404b314dfb5ecf2f49412db1969c6f171b52abdef7cb3acc0ae09cb6413bb6a4e57ed1e7f9cccf177d01b5e0f92898ca476d037bd6bdee1a7f99714a1ebe9acf166ab2f48e546de7288df85a6501b5eda23bdcda5980fbf0d679ec58736f11d7edae74b63783c35a4fd86daf4d67b39966d449653f6cfd24a1b0bdd9ee45196e7ee7bcd1103c2ede5b1cf49eebd2cc07859dee382e03cb37d0b3cf1a72dee172f5bd4807b3dfc10b4167a509c55079369e1b09059cd1f80c0a9f0b300f9385bafaff9410d5cd3cea09240706cf9290f34813141e5b67e39d55ea2aa94f1b01e59a57aa788e84e5b0d67a7c62599624459ae6166ff131a5496ce9812d3ca5980fdc4d130d889fef767c58f00fd22e5e9cc7d97b3e0302ac398997eee50bb78de0b30dcaa8370b4aec246dfb8143f4ff299c50f3896a0381ec572b6c9a5ae38071700faf8c40f5f61)
(br 174
(br 121
(pk 8 22 0xfd2cecb2ef1f683530f2a86cb6754c4676798e586cb30b32642d78c463af1690b785c06025bc5de0607b4c535e31c4d86655ed3cb35f80fcb1bd498aec35a79423e283cce55155171c47c5731575e2d9333f00f8781c06652b9b57288e835c509cc5af6f115af6fcf22dd8443f2a9218b5025af413f62267edb2ec46295f03c03de9c607e92cc04b2196642822667e2d0b80cbbc8b7a65a7cd1bd3ec75db4a5)
(pk 9 31 0x65a288e973a5543d1f14ebec283e69da1cb2e2641de996695c340c3c53fe089b4fdb462159ce092c928312cbb8ff4273bc4274bfe9318cfb20cff04a9ecb47d041e0ba2a13ed2098898fb2cc43d882de8c75ede2914aabba5b39b5e0526e9258b33286b6c11c6f25de80f2d2d97d95daf69fb4a3e29940a94cb32c4459b6c092a94b1cb62ccd2060b3837a6525cd0a629252a3c34f4639e098b34509e9643bd6bd9eb895c6c149cc1e6f0d53c39177f1860799461cff6d46f268f2ba0d341f0d8b348df280f290ddf8a4032cd471dd9e1a7f2f44d4b9ff4a3ce6d780db41f8b0e57e650dbe97e6f368df7a2d5f96d0655821b056de1b36d9cafce67f2db5e4d9e7d67196facf73a550da0b5e4b7611424457f5ccdb2583e56038b30ad9f8895c946fcb638de36bf3e9944b76d37acf3f8bf525a039f))
(br 198
(pk 8 28 0x22ac2450192c7db79f4ca1b01d0874aa2ef7166dacd228b9bdb48a3a0f9957e1b3385b0435ee7b8c48bffb1596603e1e7281e3d6399cb62d24875fe166c64b0184814f702bba1abf293286c96da17261d6297796c03dbc0a3bcc6064913bd3ddfc3ddbcbec2efee107db54f2a84ba090eeea9f7a2f42d82deee9b7952a2f1417cb17adeca136d97b7e411b3e8fec565b5e438ddcc6bf24b851f6106ff163a4fd1e631f77aab658f4db729f468dece36995fd8b659b67d5f86c974b3df5f731ee5e8b8b7615fc54abb3948222a1f61459cd7a22658eb8b662bbe5126fc318ebbe88b7dcb29efea473bae32df7dc61b6c530e4501aec67bf329ef613bac7f79afb1c9966658ff4abf3f67d4b2c2341331af528de9)
(pk 9 34 0x7d03c46a452261b7188cb373a7ba580f4939506692e903dd208fa71d3e46a1afc52bf4faff6a1f292a0b8c74258bbb1f40f1f9046723029fcaa8787e754f81865410d67b8cfabfd223098fa463abb08e2cce1fa7c0aff19f86c5a82a1b138166e3d2523ad0e6a9fca6d85a8fc2cf9446833445b55d9cb7518ddd0f6190f07987ffda139af718dde9e6534ca80f166a1e58ebce8ce9265a50921e5b0514fe53af6c03c9bfc07cfa3caa6903b08cf075d7d43230ea2b2ef7e91126dd9ee367ed16032cc87bea3d7e67411a459cd07b953fb40d88c2ef2721cfabb45bbf5db52823ab47a487b2a3cfe2c3a446da8f6bc36cfd3f0284643c1e5deb715b2db5afd7c256c3148bcb8159e0faec96656bdb4368fe508e06557b8b9bc36bbb3444945dee03b5e5b6595407b6d3c7ad3f05db61a9522cfafccad7c9ba47bc5a9349bc351ebfe51345eec25d231da6283c176f3fcab61420b38a14afc921d117297780e6bf46c20353c566d8946cfa19ec25f966167ca6d92c36a78ac1fa41b82250547b2caa6f63))))
(br 156
(br 123
(pk 9 27 0x9a05014a5d4b47f4aa5a054326ebc8fe6e02809e80726968762554c48b576dc20f8f445ff0b56e21475cdd2163e16ff46bf1f021de2d66ed129ce273171482d8fffd9cbfacba0c0502cdd436bd9c17bd23f4e3f643ccb3c810dc0aaa5a222647ff4f3db0cf0f01346fe72a6f7487b1b5e32e01530f19d32f61c61d96228f4d7399accc628f97f4058f8373bc47c9824c91dee74fdaa94347daf7935f34c6e5176f622a9586d1bd0daf5b186da4a3622f2c124e24ac372b79077aee907ff35f76f2b0986837754f2504aec56f253f9c994f2261e6e0d8a72daf45b6ceb2c2a51ee107d7117ddd88c6daeffed3f41bc9687fc5dfc4c44f46dad8090fa3c4bb94db73896efb57da5c5d4ec82753d7acdd9ce18ab6e61d842bdceec8f3febc3b9cfff78930b41c5caeb66ed799387566be0c2d0130dbd61f518befc90f426d225b9b1465d1f2565b45fc09a7872bb2ee4522b2dcc5aaece75176bcc94cb32e1e5fedfc5aba804cf06291b2d17dbfc15a93ff08889e9)
(br 119
(pk 8 27 0x1164cc330d0e8343c1bf880e030e9cb1f148b8091f6123e5a051326ed0af86cbf6c27d331b13fc8b578042e44e745d1e1deb4ff7999726b0bcbac44177ff2e688f8094fc30baddd53d1e7702700c581dde69dcdfa268f3ce73d32f4eaa789b3965db487a31d51f795216d3b788378376cbd1b0ee2c2eaf726c7ce9b3f3acd9caee83e71d678e857973bf65dca7e17224ea4e2cf342ed53aeda07cc38b494eb65cd23dcf0641d848ff333c9f2c53c48b527323ee51dca7e5862dd199761dec5210065bd32f561e7229179b71359716c529316d23)
(pk 8 27 0x68e79686c6271b1cdd59ba4362b2d7391fd6ad1cd0f5855cc6221708dfc51ca5b96394b5f5b4618df5e450245b34497d149f72c370b40c441a3629587a6587c408f38a4a7fa3c38b9dd35b8c38b35b5e216be82b68bc4fba4a51e359fee0073cce1893df3effcc94023730edcf7e774de21a4c1a23f1ed7cd21ef33aa96d00beba6f111627995c4456cf136598b5ef13df927d739189b9e57213abdc46eb4794bc402d780efcce2267bc46cf14d118d02b2ebc5c315e3fcc94c31b4272da2f922111e5847b4fb972a88ffb92ffc453112e321e5f1c8c04fa69e575b5bb846bf73f34afe2c0d8def4b75ec7a9117f)))
(br 174
(br 175
(pk 6 19 0x4ad786c45c2ffb1e2a861778d8b42270de3cace28b079388df61c3bbe99c7a6d22e03d9d7e03d44c437)
(br 171
(pk 7 19 0x3cf3ddb0ad4b2c06423394bb66d89b1c1e02e6335ca28e586c3cb42d0b41ef350c4c59a3e038a0a35c59701ddb52030e5af7d22c531528e74c41e8325d161aa79295c4f6b3819333cb4ae0536d3e5217289884e958a72cbf224a42daba67729ec7251dce759c5256bd111b)
(pk 9 35 0x12cd0bba6490d65de87323f68c3a2dfd43e68577a624a23e7722ce45aeda0c362e15f5bcc3bdd68347bcd97214388417f1e58acdcce14f8a77cf861ffdb50d11d068f0ddeba6f2e71ffb5787765d1f62459f26de09f9dd80ef1582447774bb99fb7c55dbcdc20392de91f578de7d91577ff3c59cb64f8ef0b954ce848f9a2d5279a6e383be7c5a8251f78aed16512dbcc6747d96632e7c062d7088be826fe80e3ec57e58880cef1b66b794f1c98f06e723cde36294a392de844552224539bfb35e4847d80e037eca1bc8b500dc3161e47c9a730dfa52de310306e3f86239ca1bcb9e59c71c04b1ca4c6cbb9d448886c0774e0c8b3fe6f83649ff29edde99665c52cc1e03c3b8dec66bbab0e2b53c84fad3f25d793ecbbf0c4674aa6dbfef32d85ef4770c41e3bcf92b5ebf05045c52dcd2d2b888a5bcc767129be7c6f026696611e73fa456f03c8b2ccce63cfde8cb0947af46c03c5c57bded812d7a3c2d6714309e72681e067290ba6de0d8de5a5b33abce75123cce4965de8de2db3f6c0183c362f86311660b61)))
(br 204
(pk 8 26 0x27d6ecb77495af3e887e911f5bfbf98b7f76bdb7167541e79ff41f8e607cf14e1b9c517bba9547741e7bc5b0d5a752b88afcfa22f941e5761a5deea7bcd6e236176d3e169f59c88e798db41a3645b2e26da7d3d46369f73a5752e78a22e7ffe697fc140d0bee862a69d4ce0503e2dbcffa29bdfc461cc75b09fe3e7d304ece2c369fb5f3c937fcdb1186c26c51cdbdafc7cfe5b7fc1ee717)
(br 66
(pk 7 24 0xb35598153e27fcc5a32e85bd611bab4ffd1cfa0ce5a2ccbb268b7fc25bb1bf22245427d74f1c2d210798c464579173dcb0a87e47ec31bfdd1f0e9f46f79b7eba6831de1f8f58714ce07b9c36751180f173c82947d780ee62fdd57a4afe2ac0f4195cfe1ff288c36cf2433ee9)
(br 176
(pk 7 19 0xb300c036d4195fdfc9d5fd3ccef116f32963c7c90cfba4c4cbcf99747dee3ee9039fc8a3b877f2ff98c368324373b9d56b783712ef7790a3b09f5ff3fc7c8b835bb2514fb1b8ac7fff99c379dfdc547b412ab376c3a7d1ff4bca7e2c0773b98fbd3)
(br 194
(pk 3 3 0x47f9a3e09)
(br 210
(pk 6 15 0x1e40df5975bc7d9c4bbb4fc7969cbe382bf98b6dba65be194323f163701ee63dc8bd2ce3d0fcc6d13a85d6e731180cb45842cffeb747)
(br 216
(pk 7 25 0xfc3794ba8de23ccbf76f0d4203d9c8a4c07bf9eeb0dff288a4db60494ebb9bf3922d1cd2b09bc763f166851dece4cfcdb53afcea736718bf71368874599fcb60788844243f4186c6e23)
(br 181
(pk 5 14 0xc5978b3395ddff0d80f758b11304ed7c34db3ebfe5b114362f486e3e7f)
(pk 9 31 0x831f96e5bd8514b46703cd7875424b307869a368a29b627a51eff8127d86cde79231f51c2d7b8dc6d794ef0ef6bdd48a01e5a671337c5917dcd19d586453bcf74fc7b5e457f3c8288ffb9f6e6228988947585970dcb3659fc3645e98fad80b3d31f3998da3d890d9d76169fb388199722aac0f19f499f9d4b622b719c6cdb8fb4508b739fb997d27d048f345d22cc07bf8880c29e5248880dd4848adea388b37b0d4f6435fb8796c2297d3c8dce51b10cc23ccff16049666f0d9162cc1e7735f3fdb9a5a5120274798cff3f8b35c41e1b9557e11255018b347f2f9b6bfe6f79f9162dd1cfe1b875a459fb85a3880f7d65d6f363e06f098b8f8cb01b3951d14e71fab418673e7dc3f44fcc7d2ed8f5063cf2aa147761aacc90c04ea389ff71b968093fee3e84d0a2d8dc3f31e5d92d1c4e06e5bd3001f287d09f76be01d843bb7915cde439fbb42ab5b561796194615ffe2e3e8365c728e8458b093798a3cb71f3397301b2e31a3915fc62561b968fe0dd8fe6dcc6d144e3df49ee2b8dc1be38b5754aa0b3f77d0e2ad42db08746f8f8c79a37ffe27e7be71f2197a7c87ec36bd6ee61131fc8ef420fdd4d20a6368aee23)))))))))))
(br 176
(br 119
(br 72
(pk 8 24 0x311375f1b63151f26270ebccdb2cac62071667fcf518b6ac3e6e8f945e24de487af8697f3114f804bd51f2ecdf247e59ecf27ba7997d63da912ef203966373fe6217292f188a5ec5ec63f4d6d53e53fcc3fe3f69d3f77013907c93cf46520593252687c25d5dc9eb11fe7c445f925f2e0e8aa9729eeb78989227939ace8b328a8e15b1a246318e3e64116318c2dec2f3981fb1aee8fb2cff5bf79c57c38a3d989f2dd522c9e039155406171f67315a1)
(pk 9 20 0x189c03dccb51f294ca4fcda89d15e24211d1f05bc41de75d009cb43bd345288247e82dce8fa647a5d28c079cc875f35f1474312e019f636627368f50af58a6df926c7ff7e4978a2d3123909c0c7fb5f0b7c859a5d4f2d462f21701b2c84340e10aa9783ed88c536598bc1fdc9e1d8a7a8e3ec6155887ff9318254325ca7f148af23181824b36183be2c7e6100c5531f229fc551d1e7a8b317931afb3d74cf65f9168ae7c9b10cf8091a05b13b191f239090f29fafb0266813b587140781d9e03d610b9552ddd751a9e4fafd2fb6798d37fae64f8470d8a154bd8c0acf658b33cb152f6296d25de22ccff87e0901c1fb5f7f88f6215cda7d61cb7c9140725ca3dfa4cbfeae41f2943ad08e9908eb3a55dae52b818c915d1c7eef6be1acd27851570c274c7ecb8db2d3a67e83b43f20e8bcf18aea9440f6beff9168e47731e628bd0c58f205bcb25160f3c944aa8b3559714552d6183be2819163ecf155cfd7))
(br 155
(pk 7 23 0x3bc6de91de8f07944074fbd42e58fb739979e01ffd04ad8441b52c46703d24cb294b915355c8bff15c06d1380f97a514b761268b60ff322932fc7272c22625d51bbb6a1e491de478d83c9b144c0c419130ccfff76d8eda8f02669f59662ea932061b1b46d1f7b02ac23aaa21f9ec09f8d8ce837ff2fc37db1e46e28741e5fac21b4d579b)
(br 125
(pk 8 21 0x12f765645dfa7fccbbcdb450dbac52fe86d3633f148dc518a48eaddcf8ae2e5e22e7c56c72ef36c368a052a85c1f0d4d98e584d1dc89da7e5b53cef3d57e04c52fc0e63e7a7e6ca436eb26da454a6d130245f344c552f2dc70b8c6f31b1763e172ae39cc1f5fb689f3a0a4bf1e862ecbfc82e9f4a137f81b59dc73188e8304bcafe6c2ae3f58265a9f98439f4ca3a7c5655314d8576742f43e383673630bc8e0acb5362385fca6164813673a734f383c726d8c9b9d704a6111c72794f96fd709aed969b4d8a157b6e98bd9bb2ca42a978ab364921d1f3fae6eaa6118a6f5f09c196b688e8a4b160f)
(br 173
(pk 6 18 0x5840ef22a96bac2f34b6e72e88b2c1bcf9a4b6cb11f619f31df996d2fa293bc5dcf959e6364fa5)
(pk 9 30 0x18e83c7459ecbdcacba3e184172d61aece64d9331cac068f6d0254400ef6f5c731ea072d2ef2648baa28c713543ac44d96877b9f2473639fa1dde265abfb0e94516cb1fa47079967ad84972b81ccb41eda3193897b376be238b0979b7cea8e5a19c146c07fff70f01f1e0db07b9dd5584b4776d28ddb10129fcb425de0dbd400e9f3ecbb824c65f6ea814b4bbcba8f909de214a15447271b0977a9e6d9ea4b928153ffd0e7ce961399791e94f53eb85dd17106f2f5c7b1d4583d864b9f55ba42ed542e8516d2ae2ab4958d20ecfa3d77962bbf2d89a9015ec209fcd131b98de4575de23837bf2526c0c07bd407b6d55a416a1e09f97430a0ca26d95da5e40734acb62aa10ae7c4437e6791781779ac25e21d25b15a926d295c4c440634625d075d52fb05fd5551de0eae9fd2b0ab89f2c522f630aae70fd066a874bed89dfecb5f8ab613e81e739b67e0bd1385fe4cbc76271613bab986f39a63ad927bc430a8f1617bcc88a6fce77d189d47304eab356aeca51e1c913cd319e79c3f45bba0f0918693c5ab9cf65b9a2a83c4e3e44df3258f5f9f49b1b0301e834fb2c5ec71123c5)))))
(br 155
(pk 9 26 0x1dd9e5b3177c51a0ca791455cf2e815df4f9889d22cc79c8c6163f29fe629e0fc70f7368bfd0148fcd4922edb94e74d954631f95c346c03f07cd9ea8a6db3cc4ba7b0d912be59caa426534888ef3af4fa298ca79fef63d8d03fad2ba8f161b23fdb19d4b95bcf203c3f9b3d53e5b3108a8936ec671b99d8eb95d989475e1ba6172bfae145f9935d6a3b840f8a0ce0b07a8eeebaf1ca3b394c21ff08d867078466a48680f45523ccd2957394c66198c8df80ba7ae2e4b1d1f22d1cc7e15cbbabb0d5f94bd8f77104e4576e741e5d7595c7b8a5b0d7f828a2bd4374fbddde29b47de48b392b8ff7b2871661a4b94343652de1243c584babb88cd08cc80567b73e846e4bf33b1d6f1679c1bb64d819fdb5df1450f77d36ee8fe9753ca7944f778b63bbe03754038783f0900d13b383c9a4ddf80cfe5fed2600f7f6a8d935d504898a2ae5bf7c1b030e869af44fca12535df67104872995f83d4f131119d5bac2b88686dec44e7f522e95de4ef83db6134d77c0601cd9e60f29edb2e55c07be8c79b611afefd1316a3633fcb0af354c5d28f)
(br 164
(pk 9 28 0x16c518a2cf6de512bb94f3673967c9a0f3ab762b9559f9761bdf01c6f1b73803cd22b781863621bbbe7303caa4d72aec4bc59ec6f18473b8c5177167c25e2cc6f15c43b5a1bc2dfe123136caa0a04bc7c56bee74f84812a59e67a28de39ca35575afb4fd61c7ec24fe82549ff3ec03c3f2fb8b0f0f6134e3f616a0f6d8ba8aeee1deb0a9c363fb78debec2d5cd86bb5505aebc146f49e671525600b4e26de3781b5e8786c732d5db377fc12c362619cd8ed78e90f3fbfe6dadf9c24f9a4276db4fe295c3ab9584367abba03ffe31b14e2028af9a090181c73427018fb01daf924a5ce7f1a293ff7c7f5b01ca4de5f68f55455d9f45372271a7584c40aef93574c70b048e6343bffc36297fce607f3856578242d574e7a7a1874456f0dbfe478d66eb0e58772a9739354327107c9e6bd6cbca749e4c83f633b9cdafb9c07cf17)
(br 201
(pk 0 0 0x0)
(br 179
(br 156
(br 194
(pk 7 25 0x2c36129f3049544dfd50d7e8eb961579aa2bafb3cdcdaf3e81b8fff1df520f3aac403cb4bba0cd56be6894d529cb18c0c6d184e74e62a141f96c3135845870d5e3101ec65e478d01b79437559c9aa67306a26725b98baa5aa19aa038f82dc75b)
(br 218
(pk 7 17 0x1e91ed599e9b9428d925b8e21f6e38e63858d5b3a0d0350c43db7e477706d37cae4deda798f51342972d53cbbbc7cf2ef967544f31f1108b795e25ee36115452a20195bbf4e0b60c9a6ff265b195e8f976cb1b0f536e239)
(pk 9 37 0x36fc8361b7612af906e731be5913b9acca85243685754b6035b83751b3a0dfbe1b76fd144bc77bbf1f0dbf2c71377e1e59dfe968a356631559d0c36ecea3ee54592e5b559ab73911e37f296948129702f396ddee4b9053f5f65acb49ed79cb1f3c9dcb76758e131ca867a578ea92e5b7f444f96e5142932176740bd7954b98f8168fbf95eefb541770257dd9d77ceeef22f027391bf6ee520b2d2bd8c5cd9d7919cd9d510ee5128caff1618f239584c65236ee7b63ca6b94c6265ae99e46d432bcd5789fd8f216c73546ac7c971bc975da0cc79a0b1cb0f019541bf544c037a9279ef92d1e42e865cabde23558f2e048a347c0b1b49eb702daa57872631acc158259c95e836d944cb6bcaa09559ac2d526f886ee21696749935576bba2c388a3b94d26dc4ce50f28921a0d6ed7f92e55eae0dc65d9d5147e42853f6a86c30b2cb9791de4f5bb2eed8ef97dc3d1eea80c6a8d2d0ef8616a642c59db090f2f4c9cd9c80daf058dc2fb6aaee747431aa359a4295f9c40d0eea4ded5146129dcf4633f944dfdb1d563832e6dc3bc7c99c706cda7)))
(br 171
(pk 7 24 0xa7aba91365daa1c90a65295f94f6c369f895ca45abe5a0ccddc21b75d85af2e4b0f2978a4a33426cb355ccc3ad129ce9e90bacff3d5af4595d86269bb41a1b22268d0b036571a0617df8184ff0b71cc6ad2511e6b3976d064de50ee061a0d06b98db5e61ac21a8f837966c83220986c2444579fe6169355df43d85e1ee5a92d131fa16ed568674886d7e0f)
(br 181
(pk 8 31 0x57006c6c4e2b2b97d8b66b9e4f39e861b709e3e168589e76bd1f9d723c9b0ce77fe132391e8b6276a8db73a92680cb572b788f1dcc652e578b78f5ff04b138def6971b663728dfce36585ce9b8e0bc77868890c9e6aaedb51eb0b841de3ce52f24f6aaed48d516abb7fd9c5a7e4e2359b3ee45ca1e9961b7988de5a86c50dbd3ae7f7b5db8493cf6433437c27ffb1d610b036a45a80c1b4b9b8ae2d5f4b905f67e97e9dd1f1887e8534dbaf019e29947c363d16de3791c5fbceef8dfff3eb1e9c5ca914e3884b96f7fdc3b4dadb1ff6f0b3fbce7fcdec6458e43ff3809c57a1e8f9680727e01f299cf6d6f8673a42526f138329e553f90b397380cde362a94a9cb94ca3c16c32a9fc06def60ef4aff8980fbe0f025cec7354e7736589c4b406628791f1f1d)
(pk 8 29 0x23c2dc25277728ae1ddbd2e0ea87862be6e16e9f853864734fc0c031695e93ddf059bdaa3fcde3633f37b0d5a23f391e441b3cf0cdec63cd4dc8399876f6bd36d3f77d1f65bb67f86d3ef625d768b12e066aa4fc7e82d72e50d83cb88aa8f1541e730e4c7cf1b2530e68839a06e563aacd27e196dce0b254eba4fd3ef21848276594532f153cee12ea534fd3bf51e9f799111ee636d8cff250d0d9aae5296f5f87730dc3ca7f96c443bd6ab84d571fbb566ef3746226f2dae2c753a871670a3ca40fb93bf4de84e6383c07b9a7ca436bf5ca9cff7b09))))
(pk 8 25 0x475f5e2b1377e827eff94d668785613d7a4988891f6129e3f78868b087e1b99c12eb00febcd5c44c8f6329fb6ffb6ebcf5ee588ac639673796f27dec5fb94977963bfeb9133cbd86cdf3e5ff9a685d48121ba1eea8ef2e9bc3a2d4a4196c04a6a4f0eaed9cf9a9faf04fcbbd09cf6264ab0e3bddf5fcd82884b0d166d92e3c944ee832927e6267cd1d7223104cdb68ef3d9327b4a5c9df4a625a0e8272cd79ec6c575f86df49925b0e9))))))))))))
(br 126
(br 155
(br 174
(br 115
(pk 8 24 0xa58e7ec6391f4c273253e2ddb4643a91db95c459eadc069905e14b70ea9ddb795c95c6e5cb38a49247328c72236695eb3c1a0a6639a8db71f360f415ce5d5380d43049ea0e56f2708ec5e43be2bf8b78f39c6c967fa9e335ac37bb2dc1b054795198b3e08068bf5210af9919aec1647fd4848b23709db23ae467f238474b1171e928a118d8ce778cf7aa3e6a9d47a9b70a861f8efe1ce1c363878a232badceb31df4f22dfca7e78971e47fd4c48985774db325d54a9ddbb65c1f2599c3643b492516d7af)
(pk 9 32 0x4c865ee80ac4eb7238aefe0b23267ea317b1de33cca7b316158fcebb6e73bb1e66eae4c0fc8f0e1368b9ef28f3f9123ccf5e0ff235bb48c490bc5716bcf6ca7f05c588f4c91b9c16c289d9517a9b0e8cea1391f921963c37ac113d71d7acbb846c22029963c85169639e3c770d95e099c228a08c21c590664960b638253ae1c5c922ee2e1c35970d86146c1f41bb70ef61c3d6b153b8cc67b790d5e809c9644b8893c4311c5b87719af70e44c64b0d0d9339762732dedeae75bc79fc486624319143b4dac8f5ac8ff23511dc24b690ef1667088d90aed248bb08233b92ef21c838e3a3d05ce5e8d924aebb65c8532b099e9e7ec6a917ea413d11d1611de5fcb7e739df545316d91e84e234f08fb51cf6f5a31df51b492de543d71cff04bbead45b8d08db1d3eb7a215ee5cae3fb28c7fa96f36953111d4e45e71e931c39ebb6b71dc924db1e2c667a87aba45fa9fb11c36a732efee3233edf5112b977b4fd9c8b50dd4336d0f77c3f738d4127a9754e953f6cf3153d7a4dc53c87e8a62efa119cefb083a2f526c2cb9fb5c4cbe3961fa994fea7417b21e18bfb8c4dea638bb15d331193c682e731fad16efb0a138fcbb5a9))
(pk 9 31 0x17bc668caf1f58b678358d6f145dad24fdf0d429e7b8b6888ffa5515b3c769c3dd3a4e92024d56365ab57a8b5bcd80a9395ed79951647d2c072a824d1bbe5d5bab46af7d7c298b67bf67f2288e572a8acd199d96eb70a4eb0924fe9be2403baf3bfc79e7384e387e8afa925c4a3e62f75753cece4e7d7c3f2fb02bb64529fa8caff2b5550195361110772c566bf3ce39b31fcedc527b65c6eee16be225711c366514efaabf1c557d477f5f68e3e5997db346f34de912c49e716a1567ac2678ebf67f027af452ee3ecc5df25a3e497bb8f1c39d4b1dce897f539f87f701d9e297fb739d4e2b311d35f1587827ce49294566e7ecefdacd467874d1a3f9cc54e538a83b361f8a7eae25ee7d5fe8645bd1f5527d5c49fed66579856efbad1f25d0f65ccd361154dac37c65386dc644e3bd19cf63a43c5699455e91d8fca8e63ae4ca2ef2702ad6cb67a09fb56a6e324dbfaf263c78b52e8d4ae82ad77c65794dd386bce357894650f51c0cf732add9653a4e4df3f7c23e24c4b949d97e4effd4298795d6faf9fd227d5fb5ea1))
(br 151
(pk 9 35 0x14ef22bea70dbcb874a866e3c76581c87df577da5e6c8f59753d8cb37118f841be70691ac3149251d0ae51e2286a1e5d2da9ecbb6a957f0e9dd26e347b87259a517c9518fb0dd0f6896c16e1caf824198ef8ad179e3154b49939f87d2a3ce37514e95a4bc264b693fe5d8cf3ee638c722e971dca51986d064bb70c7fabdae6e263a2b878b22f3bd73be5b4253c92621a8325899089e02dcddfdce94628427d1c0d211fc3f8ebb4aa9ed7b2c3a8f836b0c74a0b70b2e2d1e99fb2d713f89ac2a3b1ae567ac596947c391b62796cd53aa9dc6a39e5fc4cae238a49215ca09951e470c7f510c59d45a8226a3bacaee1585b447670ffc619915273552afe3cadd09dfd16038ff145a67ecb2ea4ffaf7cae1685be48e08f3fddd56a565d2ab693d16b3a2382d07be8799d4fb90fff5eb19bac9ffbea7a1ed184b5b53dd6ad43dea16f8d8a8e7925d38f6ef8e9e5df9b2c89e7515)
(br 115
(br 179
(br 107
(pk 8 22 0x24e71bc96fd605fd5e9364df96353961cf26d855ef39c296620cfc9e40b0b0f1cfe5c627403df258b531758e9f593954af88ec6d215defa69ca7bd18c7e71bbf1f3aedcbd49c12637d474c4d39e77e6c25e92d0b5e7161efa1e82eeb44472baf4e31d73f92d6e713c1a8b34f5adc473be7a1f9a7857a4b026c20528842d632b89435d66d96f27b3d6159d2c287be3d7fa73d68740787027852a90cdbbee4813a41d725bac4e989feb0b9d73)
(br 112
(pk 9 34 0x4b8d76c77cfd9fe9494aa05a45af2a708667efabadef07cfaa9f0f095842f3feece741bdf53b4b0acff70091835eb8e7d454011ef93cb677716bdf1569c02875e85496eeeee94a00e3f38238ed2f753d3dcea581a66c72ab5e10cd7a1d8c694a27834c6eb4d83f71618f138c0af5ee154a10d0f0098dfd67a6dce988bdcec71a86133993eae9b9d0e47708613c4bbb0139fef78f586b88ab3223324fe777b0a11cfb202d52e0b78a5c77742a90f8e5b73a027775869613cef87e7a8279ca7ed94f775dde75b373d5367f6790eee99aee0c0163bddd6bb1a2325f0896392f50b3182184fcdc10f1c4aea3d5fc0beeba653b9fdda43902c54254be8c74d76830d12c43a770832e8c5ab8b0de4f4a3de91c02830fcf78793365e2bd8221198ff7f77da42a11e1ef74d85ec7970c48e7f5e8cddd70e63d973)
(br 72
(pk 8 25 0x147260bd2c88c7279e5b8d3efc642d116a71bf8079d0e572f7dac0893028bad29fbe033bbcfdb8cb6d23533702ae11dad435e8645783002355d6b13c62efa6d7a7f730696b26c606a9d763d45adcfe5e66022192f70e87a64c936c112f2644a5aeec8ae2a0de118502ef9fda27fac98d9ead638ae1563a55dd70e6e5eba805df31b1c220f85887f1addef4a9fdd67fbbe63cf66ee10c8c70b5ebbbc4b318135a3470f168931d5a61666e47a2e43e1af784f2e5c64b9905dac47c32b709e992b8f4a7bd286c90ebc60d294e06e3b3cba0d7ff1a0dc3ab516262d1feae731ee5cd153ccfce6fe90af42a13cbb98c1)
(pk 8 32 0xe743d643a14fa44b0ca2d77df7196f7a35032844489ea1a0b3c53d5d4feebdade2f7767bac8712cafe91f6a7a2d2aedc233110ce09eb8e254122d75a577787bb88ddd2f7bd76cbbdd2c998e2b9ce27bdd2cc967b2e4716b08e13d2c779d1c6019fac9dd68bc74acb8cd041d23a9c278a8eff195f53b841f3f66a8f416ad02432822623b5f3615c9504470b4571c4427bf8442abd690bc4f21cda8f8c0e52fcb873920abcb1caad213ce9b25ef0327abd4b4a827f2b54f758bcb518a15ef1321d5cbb044334fcf063a5b71fe0f9697bdd1ae2fe90fd6cc19178508ed23ecaf77d724211dfdc2cba2c6682c2a6c45c1f190765cc4ab2737f972c671ac81))))
(br 159
(pk 9 35 0x6388c84f1683293cbbf454e43c8dd5788ae0c95f2da6dd56bdc3aed72bdb749ca7330d57899920cbb613dce89d61995ef4abc5437585713a775a67beb947aeeb4eb1b31c8933970886d8ebb66ed7813fa2b8b00aedfd7bb922759ba540fd9ddf7bdb86d974588f92dc4623dd16e7ae704a860b2df374a31e1efe06c9d8f3cefa5927a38d3f1dc4e88da24ccfb70d98f0679879dff765cef864b767e7b824cfcb662d2d7a5259a37a7f33d8c5ea5c6463a3dac7b87413a57754a70b4de9fbfa0efba8e31abe68ebef2ceeb0474e7913ddb758db3719c13f2be9b2ab5f0d81d8cfbdb801e32ad16b2ece13ddb833deb76bcfead01e700bbe31e8f74bb653c808dbb2b0e837b8cfce590b04f631ebdd3f9966411aeec86d4e68c3cbbd61c4eb37775af319fd6f7b9e5ea591cb59b6efa1)
(br 171
(pk 8 30 0x2be7b968474f2ef12d2a5536a709ef27f15e2ad3f346a74a925044dee4a8ce8889947b64b24591bfc13d33af2c896d1236bd9747d4ef27f19de83d23ad08d8cf213fc4f12be5529e278ef47ca5367eddf2b0b4b263d1350185911b39952aaf08c8948cf6b7086924d7babbe4a2d3f92c087f3d7936d7a7ecf364f2ce3fdacff04fad6bc06dcbd67adcaf19b85ee154a92714f8f6ec284696a4f304efd6865b71d24ec67b98da2652677c05af2d80e3223e5b1680c03b5f7c8c8a9a367bcc189764261a52cff50adcc8c8a40a1)
(pk 9 34 0x38743d9ea46aad3463bcfd9284f2d83a81478d59e5b5ea9a399de4027e0a7367876df1cb7d79eafe98c3f810048eb7130db5e2754f2ba2cff00e1519cf7ae45b999f0f23275d4f26c68d1e1403dd161e6db1231e6e7a98e637543cff56a32b799018b73aaf5fda2352dac26d8ff1a9b6e6677970e84f2563ffb98eb731fd463132eec75def9e8fa3257c6a4af2a716f0a387c7b719d08acfe7f8a405ddfabd7125cfbe4dbdc2d84deabb04fc8dee13f3d7a2b620647bfd5fd31a9d97458848d278b4b6f5f1c27a08c4fef6ebdb58f2b5dbacea4f3bed1827e3551caf975e2dbb9518b505a6dfcefc9cc4b72338e862dd3b0b8e4c8e936f2c6bb33f26d324709e8c8a9366511843bfa8f08d92bb08e9f3682161dfd19a8ef786ecea7cd9e994ff75919224cfbe7a5409e7fd14a09e7f04fc2ae1ddf3980db82bf5159081f8789db24b))))
(br 159
(br 111
(pk 8 28 0x5b2a989ce437a0487eab22996388eb88c4a1689dfd250e0c4b57c2389eb708e5a032b5825b68f90f916b4b5b88e8fa9c85ec57de6f42ad714296939a3639ccaa312951312c4723cf1411e29150aed1eefb8727449c8323b0a11d8d2a7b8bc91150c1107ceae5bad657418c3b0a4965977a0896f5a78334158436cb6d56ef7aad7be4469534bd95dc911f3fac56ea938bbe31ebe3571d4f5870dc2b82832bad65deb7739099fc38ab2a3fbdf58724a9e5de83413d52a556d99f4707c9662ce21143018a12e1d1909ecb73898b47f55f3d61deb8157a68cc4ab0f2dc31da3eb2291156dceb30ee488cf64951ed684e956911dfc8aa389b4875c3b3c5aa7f7)
(pk 9 40 0x2499e63958ab753a3210c6b0dd1a8ee75e804cc889d7bc239753ca7c708c780400998d5a78a57c7b2d2d77a45a3b5ee1d1f636397db2e950b43dfd2d7e423a2ed973713cc103e477baad065701c84f31755587fa73107d567acb8457513e651933e0b447514f950dc547d1931c719bc5ad1140f899feebb00b1edc8be403ce03ec6165b889996e03c38013184c57bd1c1bbd009738e224398af4c68ca11a2273d86322d1311300dc8134e7f2be13cbbe280316b463c5b708f3919e1ccbbd7bb00c818aa74277fdc428a63a39e41b8b7b6b31c7af8eff060ee355613cd890138c49543b99aba518c27bb6457b7898e0746547198c74f55a0c475eb2ee72ba1ef7230a78c38f4c5e45a5ce3a8ee1dce35d1af44506eb05a52486ec27317ae1c88b54ecb95d5687bdc3363349a40652a8424f2c4afa0c27571483e710e588e0528fee5718d54f227a32455edb836efe883a632d07e5ad0f0e95711ec8d1e9631853f7f4ae7b26c72fb3abba138fcf3133fdd47755ce77d0886f4feca3c8d67))
(br 111
(br 171
(pk 8 30 0x12bbe52792d683fa95c71b5a561ae2a78f604fd90e199e9fdb0a09df1b12d4b69c7a2ad8a1ec958505b6c54244effb8f7f9238f316acf765057bce38cc55ef90af57101b595c16da23bf87fc715ac20a08c8b0d89275e83355324c49519b5809c61d5a573c82e9e5af5ee488c22f79e0936b2bc7ab8b9d2da9ebae952b82db55e895fefe1d1505a3de7993e57af719e470ebfada8d1924301169ccabc693f61ad6fa8cd9cc7559499f4e11d94554b47c847b14d59fd860b0e96ccf222955d388c07f50a4987e3d12dec471182db54f14b89556b1133e6c0657c9627843996fedade4470dab44b1c5b62b3d28364a57def05a669e11c99c717bc7148bf51563)
(br 77
(pk 0 0 0x0)
(br 175
(pk 8 32 0x36f9456144663f3846354efcf1154ab98eca04a5157f5678ef119fe65ef8a4f4ab7b4c98ec46573b3e8e08d15716d504ae7b5b995492495d6610e5b530f2287a6553c93cb9c9391420fcfea65ea7f50809298823d682e986605ef5b84f3188cf7144b4723d6c99f5ed61276825eee033695d0a64b5c7b92cf31cf4b5a515e13bd739fb96b318580660cae4a66a7a0addee879cd4e637a31dd6b7104ea52b6b11af41677d6d36a7a295db53fc278a8d51ee351690e9be75e908ebdab890f14bdf25eb2857f974f3c8a890aa93d8d5990591c449141017d45a68caf77d56092aa8ef5cb6a7ae215b59951e1b3d865b5b194fe48f64630e84e0242a4902b0c17d695c77bb688e1f)
(pk 9 30 0x75a0f9cabc76b05807871b6ff2bea77d5473ca909ed2d66a70f36418320ba78044b9956b0edc880b2202a7e02c8e147919977086a7619ed56a3b452c161f14f22b60aeda1e93023568add365246f50f06696e32968a0aad4fdf12cf295334153875fd68ab51a849c13812a39578c16fa9d53d24f8556a35689e7fa53c3eef95d6eab75ab71cab49c5abfacb5c5a275b92f570e57ccdfc8278094e02127a29286f5fa9e47391db556a765b877d5ea04e25297d68e724475708e6ee04b92fd9471fb65a598909394e4a45c6db2b9ea034b198ddcfd957f512d3c7e0969d1f11d2da26a95f6580a4ee1fbe0db4b6d412be12fa84f1b63f11d4efec3c8788e52a1a0b9ef410d4eab1072724ef6a784ae22338d5b3275bd4a4ab82115384f027025068e51ef6d68452330e33375dad28663a9b11c7a4dd596bf257cf253b025a0b5f27b168741d3d4096fea31c6c469e199f54a3900c847e2eea7d380b5ac56ad618fd9ea7b696b2319bac5af3daa2796b53a6c044711b68f4a6f58c1ed8e7a904eb8a5ac2bb12e9e99569472395d05b4dac2bbea508b59e1d53fb81f6381f7b11c5470e52966373))))
(br 153
(pk 4 10 0x46f753dfcca334795492a3b87)
(br 107
(br 191
(pk 6 20 0x2108ea7199c6e753bc9d443156c95cfe4c4a2dd1b3cebb46a21652e94e2bfcb9d6b39df52d119559fdfc715ae3c785df8feb8af16e97f0e9df4b70e9b)
(pk 9 32 0x1248954c72153c0741f2792395c24dac463a71e8e5819f9024968827f3645377116852847ad10867e7683569f8ef42b5bcf7c229b3168b6bbea7924cefd894542b614ef9964225feb0bc62b0ccb0819b8a71ad9c6ce77fea49c19fd58ecfcb1588ee358537e44de38b501cbbbfa1f815a2ef96c575a798f9a2454aaf9c64da515033fec577c0af2cf3d88ccefa8ae9c45cb87b9b7d488ac4753ca7efd1ef5f32cd4afde8333beaf5565c471a9aa756895f7188d3613c04774cef45692c609e8a28e0a8a2a9de0402b63d43be9e84e4817fa2be23058905e704fd14428a779cfdfa11c4f0fde61e1e90f02cbb443f3d5fd746ca10f7aa0a9dcf1413f55b45dfa68c7aa12da3ddb5b84f0fed631e1e8a5b0fda27b20fd5dfa5a2a8712be5d614c51f718b4129b2d9d6623ac3ad6879d7be7384f3a82536233d98beb9ef5c7902ab53e90067ea1682db5b45ecb52e9d4d57888debf7c16bdf53bcb9d75caa6d171ca8c54d27a815df1bb8ceb0a68dfd0dfc96cd568fd41b968ef43cfac57ae9b31c8c8493d5f14e8b8e04c7a3833f2441523b3c8a27b191485a433cbbd7f))
(br 191
(pk 5 17 0x1feb9569870586caa63dacefbf63575dce9244ca7e4b215e8b74f)
(pk 9 31 0xeeab78ab5b4699be3a544cafb5e5775a3211318cb63fea4ff5a7d7adc2780c77a6cc77d7fa666398cf413d6fe2639c64213d2d21927bd0c6318d99f93caf48e09e29f8eec9c6d2db5d1a9d36041b072c79e6380f241b3466ee2157016fae3aae9e0470263f91b6d06fbe68d5ad11695c6afd9e60e281dc6912a78a552b8a376dd666f56b71e8e893f1af5e5f524e04fd98ec22182451aa1ec09e8f7f522d6985da2d337c7061fbe846ba32da2ee4ca2f58c42f6ad10a165da2edab52be1faf54e9516259e7b632f52c03728fa09063a77ce34b76c0644e93a3e7fdab41db92165ff465ff46683e6285581930f1b18089e01127c50cbf68c8f2b98b6e064bd1fb6581030a778e22a763015c9ed07e4892e6dcb700dcae9dfad46477c3245ab01465a28401dcbfa5d464124b1dfa80519076f492a77d5e4b93c81a78050bde1113f5e1fd3bdc86d069553c920b5592cb6d63abf57f485af68ab561cfd96cba57c27a9c5a62e33abf8eb3f87519efbc9727a2d7df7ed7a0b29fea84e5dcefad8cd4f2e6b47b5cbeacb0e8726169d7a25b8435ef02a3e5b56a9d7a667f32dd6d11dc36b0af554339b1a95f6315)))))))))
(br 154
(br 155
(br 165
(pk 7 23 0xd2c78ff7c961b87ea4af613f6cb9bcefdc80cc4b0a882cc7b59348cf78f2c3e6584b0a92c223e632e95d8ca47196d665cd63560b8702cea8f1ad86fa04d2698bf787babe2235aadfd329fb41d2a71580d3651315da3ccc52f72bf0f)
(br 174
(br 116
(pk 9 29 0x3cc34bd8f4d04de6774d1acaf9131e55972f48eb5a0866d266dea7ae2f16395c96224593414dda1dc57cdb9bdbb87700c74248f4d9377affb15f6383a6d338b79d3b34a6fbe7d466a54e511340daa23d6b8b6392cdb355967ec0279a04dc86750e5eb686e34e75bc1fa90cc7a05914131c24a20f42c3d3321daa45b1d49dd88d5295ac4765d7657693254f53b28a9cd40f79d5e82de2a795d71114dda5235e3a316ae3866525171bbee982cae9aa7e638e465d4f47ed2899753166d0cc47bdbb22d9219b1c5df8c0fe0cd9c6ae31a702d446b7d4ef9e26ca316c74d539f5b0db9d18eecdc5701f6f03f162eeaee366e35a5cccc2e3a9efaad69ab08a477096511e0b3b92c8266495e906c2b599516524128c28d5c8f02f6da5f405913298faf077f3573d4056a8777ed966f08f97295ad3787)
(pk 8 21 0x79936caeb260fdf52bb7905aa4b5ac6b679f41dc3b34a25d7188f7a7d63c9a167ed360ae24b5d88b4199f36399f725dc33da5ebc586cba6ae54f638aed3e6ca938661f996ddc39f424deb8763a6dadf5d786be2caf6d9977cf35aef424260b78a9e09459a7ccfab94d224daf5348b572ddfb5c5c623b1cfab7a92688877c724bcc877092c4cfaa6ddb8b3eaa482344770e050ce0b6e2b98f367570a5576da238fb3559b815f5651f5f377c44a59b82d7ae3d361))
(pk 7 26 0x36c5a4b2c3a664b18ff5f773aa79f42a67dd94377f5e2394f61328936b3784c442cfd9f5f331f4414e168b2953cc9da05a597714d58d6834bae2c71488af7ea41dac1d7ec47799183f1e9aab588ddf25beabd53db82ac8c12d12ed0df52e69ec75bbaca769df8f9f5967ede704236bda2b880c0ae111d722397)))
(br 159
(pk 8 35 0x29dfe592bb396792cdc2db7cf2dc69040eee99e945f60ad25b31f5ce7e622a788e4b0b5ce68c16a2a1a9def0fc12d268deaf76bcbbb0c1fcd95f5e8d7cb7be63e5d5a73145db0e86e5ddd532a86d7b5f878375e81d4f26a5e89742db5954ea67b7867cf3332fc3808d44cb9e4d2d0eb5e04d3f995f17151168758e9bb088e5b2eb2c0a624b5e955a56e222b3aad604f715f168353457c8e7994fd8ef12be13e081005ebabbdd563a0ded813e0d68cc9a26cb8cc884e9f9e18e5b9e43e0b4a50ccafb790fb596e84e7723456bb31f)
(br 171
(pk 9 34 0x1f553d04477aed175427a2dd79e4b3be2b0e8095f3e98a9eb8a3ef17ae3fb8e29dc79e665d2be62572231159e9f5d13ea5a5acaa3370bdec375beace6aa93ea5aeccc8fa8251f22768e38add43377df50aed6d12ef584fbee9b1eeb5b2cb58187e8fb45274187571719ac474ad79bc4aab2b88ecb8b456f10d7053208c9456279e2d02d11122ed645bf6efa56e4faae5b483d5344db6736cc9d64c4a965af5e6391dd8df6e199df1595dc60b0fcfad7d3adcc36253814d805bc6f2388a102a91a97d5760b584cbc650ed6f7997f5cbab768b5e9b45929d5ee6fbd3ea292ca9c9749d7acbae3f52b98eb5977d1359bd16996bc47058a9df1df57c702e2d0466e754f5c85a4b9e7f8bb4e3373a5b0ae3baa84e3f4870e4ef93115d88c16034153ccecf5cfd4fa81dfaae71d762395cb9cf29cccfa85b44fa9dfc641295cbea3fecccd619b78778466b71812dc066cfa8de075e31e0cfdadc6b68b2e836b0cdf538c475ac94a423d78168adef414f57cf11c6b6711a2c23224b208ceec94576519edec835b6cde87cc7991ae516d7aec562be856e9b3173)
(pk 8 34 0x718109e2e4757f95e5b50cfdf9b5f7f5ce718e88f026db9d04a3df05255ba6ab5b73cf3a394e846637a9071bbebb6bc779181cf56975b4664afe954e62b38d0b45c3b9c247188f3cba09f6173b377f4d784f056883e6791c4dc394d99b6588205a29a6b22ed665c11a165c66824bf3169cc6bf719e75a1029760b8c94ca213309ed7a64af4599fe62d05fae71808f412335cbbecdca48bea4d1548dfd688e3573fdef5da08d466faadd65a3e622b5b3dee032dde879e7a9d6eb2331ead64a527543cb6d7b2dd513cf3f5c6b15))))
(br 158
(br 151
(br 162
(pk 7 24 0x43c2da87649a7d8ef08f8cc71ae1eea8778d0d6fb144b4d228a9f4dfd62aebe02c597f5396e0cd11bbaea99436330abd4834a358ac06cb2abc416e3419ed8623584cae124a3f1cead19148af3342a4c33328f6c74ab5dc8c720a51b4d6f6e32e80e29bc2a7a82d4e3a5cace9)
(br 171
(pk 8 29 0x65b949ed65d3fc368370b6b0c163d45a9e053eaad04ce4b0d29c968b330d82d4e04aee82e111a9e5d5ca75e2b0ab7019256132b68145b8e63a64367b41a0b5e1692d2a2d9cae20cc252787e8faf4393e896c263dca0a2e28952444e14eff0994636f22edf20c695160b3e899be2b2cba670ea0ae7ac569d5cadaaf7f127379176c59fca8ce532e2ca8d09caa396d68b2ab6abcff0cfe2ab51e872bd0fcf6830d379986fc8bad18de4b49c0c790376c59982cd1b2c3bd61bc46af0182809e541b0830e4d72e55c54f75bbe5d0d8cd94fa5996b196d12ae2a08aed60336d8575e3b0db4ba8b37d9)
(br 203
(pk 0 0 0x0)
(br 192
(pk 6 20 0x77d6bc77545bf7fca8e7a869bc96b22ccb75508c76d687924d56887e0905ac2da6f594d2aaac3bc62d26de8ac5b03)
(br 175
(pk 7 19 0x1d727029952a630cec8abfa418b1986baa7b5cb7855eeb5a6937be5ace76f8a4523f56d7a9da657a94454d2487e93c8bb932873dfb71df3bf1669a3199359d6b37d93be1f7154f5ad7a6f22cb353be3f25acf63370f8aa9e676d8791447a6966eb71d0d7aad32e7b452ad2955df1186d32c622bbee5f3648a9a235977d739b8ef47d0f03)
(br 164
(pk 0 0 0x0)
(br 189
(pk 6 15 0x4599565a2fecd2dae62814121fbfaa7f279a180e19bd4d19bc599e466794a2356b9565eec305a2d050fbd)
(br 160
(pk 7 27 0xda533791af1ed6e103fb446b8a6b0c70f6b659aa0b47dc8af19bdb445a253d8e95a072e48b8f4f1ed9d6cdb029e4afa4f01cf50cde50f58446356e40a449eae524f1875a25ee58b4122ae70d1df87a69ed279ea6a82cdb7586af45a1f95f0e8ac0a8ad7b45cf4e5522b78b3)
(pk 9 36 0xf20b5a55b3285b68d2c9d2799fb2cb5fbbff47d814926f35a68d1abe7f40eb0e84e8f6bdd5f731de7447ed540a83e878ef47d71337826b759e40771d2dace59a63bfc1cb95c39243f7b5c4b5b3dc80e054ce8b72dcb2eab2be03d6807fcb1cd6967d058b647de4a8caf9adc2eb05a0c5dd1683c70d32924d533194afa2c964647c6c3303eb913150b431998fef4271fb6b4586d57be3ad35c39ac0743c3a790f9bf9cf50e532f1fbf6b0d95f3465f65502b84efb286bb0b5eeb32dbcf52cc4b2d95f56a4f228598b68f83df5688c07b7116de1e456f268e9ebb4c70da6714e72be8f6d2fb1bbb5f338142aeb02b04157b2dd97140f99b6f7fc8afb79ac3a8b3d6c8371bba29dff72b533584f7a76da459a120488b6b5b7b80eb91ec752795f43cac0a81c6db93365c12a18cb8cc8cd65c81474f749689ea0b15f19a2ad47d874efbcfbb8caf3dde43f36dce57dbb5e0502455d66f0f66b2ccefaa8ad14f5a73dcb4450f82cc122b35f9bd)))))))))
(br 155
(br 171
(pk 9 36 0x8b491debae0eba542499ad68b7bc77ab5068a348bddeee19ad61d77cf68be53de3dccc356b0288bef611773cf2c4e2d5ef0646ab77ba48474e45adc73cdc4efa9d15ca72f932ccd6b45bd91672d85f48b5ac46a7346351de7ed15eee508dee5c5d2d6b0a48755a231f62a3ae05480406237208c9692e5199cb6b33ebc26134908b964daf335cbdcceab0eac2c293a011b046f7729f51f5229034f149fea7ab4fa5545ae4069577e0916c704951a925d5ab75ea9def019ed72e577c16050cc0692277dd9ca54054f65d044453e0ebc334b2e2fa1bda2e2a54f346ee8c39ea95318089d65cfdb28667971bb6b0aacc61d5cad6bb3386c53072c1ba792ccbd609bde0b71c50e974af5c8cc57b38458c06318d8c28d8106a030db2feecbe63dc19da1bdd55d5355a2ad1ad4ebd1aa93180c460b71bf8ba00d3dca4f177053f91606018d7c5d3ff4332ec9c93d597a615cb4eca0ad2e5c81f24580514fef6ff1040bcf748b3dea7cc0d7157a032b3247ad10eaad4e2301584cac60afe57916a1b53c072e88c16971ef6b138c667c60922ca5c21b1ade20b01d1f3fa9d853180c3a65418adc6abeb6f)
(br 195
(pk 6 21 0x16e7935bfa7b996efd6be05725d7188bef277f56e47346b50cdb19aac563bd96030fdd67abfac2925ce652610cd08fdcce55739a814cbcf)
(pk 9 24 0x7bf29f65395f3467ed96939eae72a82577112bc0bca359376b0a72c59c91efa7ee1eea40a6b7f90f493d43f0471fcc7bbd1edbec21736feeeb2bc44acbd8f10fcf719433ce1e0cb5e49f7330257a06089838b2ad8eb76d3ce1fee225bbd95efe49f140ccd615c4a4995e57d1f53caa2d5ce9a1f9fd560953b188a668b2bd4f53839b747a582d50f75b5f32ae4aaa767932eaacaf6d45e5c26cb36869f4fd948280a190250f5ce780281e5bf83b8535f141ad0fc74565c3993a9c57cbb20be9e5bc6f9392de6419a06651e608ce9ea2301c139e01f03819d6cb2e8b53a9951f0298c7e352bfaf0c6afb2cba3a32c680716752920c51de1b67877c42300ccd042ef41a8a615f43a8b3f61af2c01f1e4e064cc055d53aa84c8b9604cd058a78a67ae95f02995ec1939ef6de32c164e2be6b61068cb61b714f8e1f9bd87ce04fa1b3fe0919b5c30581065ee11d5b8de66f2580595ef5c9fb19fe38aba1ff4b993904028b68a4e220b16b96e32bd727be522f38fd8898e05717f4e77aa9e1fbdc7bda31f9d3dd38845a31dea402c7eb31d3524ea01353c836052c9385927b9033e7611b6bb2588bcd1e0caad8e7a99a1)))
(br 171
(br 115
(pk 8 30 0x7901ccbae88c6b4101031f3d5eaa4ddd569fd9c86b38ce391a80e811184f2e1755e0922cb40f8e639ac51809ce51c9fe4e790c8e51533a0dc8eb8b5c904fe05af3cb791765862923b731d042c060240b020388c0304557f32b2e01030646b8e360198d6445a5bba527f3786b3d32ad33f2994a8c6a5d01c16789361b2f060dbc8243f5e82d5a1ca4f01caf018d61d5cb0d17ef0bb277196d061d3295eb91189eab33f6cf4ca863fd897bf48761b9d3dffa559b79ee8be50086548a6f4ad729df8abd150dea5fd350e426ce031be0c5b8080dfd8b7f09796ec16189f9530a0dc2cb84f3f65d010b1b1fc88ce77c05764be6082b52e1098d0188994360b25631ca8b4b2567d933)
(br 119
(pk 7 23 0x1b76c4c04caf2090a99874356115a0c4e08042cc9065e21c8066589def65c8b19c9f2bacdb5a45a520a4e1c8ee99708f4c906597233a76b132f6c6318168bda3d14ff3d6b72bace331b6a51ec540d7b70899331646792ec133128f7b5cacb72795dd64ff)
(br 111
(pk 9 26 0x448833ad552ab5cca5f920f3c88366b0ee942254842d5bb629e4aec336d4970e872a75db924b558d6237b33f94b8c585ddc6d70435844354a33b1461ce5b5ab40a0fdb5e7bb62361a2d057132aac984d2771992c2bb6ab5b92fb418d776b4a8159b9fcfa8b3fdc961504cdcadad13d85866e315132c6336716b7bcc97bf708c16830d943e5758e5151182d9e66ad4104aff561d5ecefe71b3f0cda8f686b13d163374a44f2ba5850884fe6a210306cce042a96bdd5e0af90ce2ccb02a77f2589b3cad7963704e55bca2d4ec917da1cd18fe6a67c500992ebb099e356533ccf3d00c59119233a22673f92456a742a46d4978fb3de47b55cc82c26e7e1330e131c99ece29f88ceb84fac5de0846b46bd6c6a032a8895695fceb6d62cad7295e6724b5f01328c949f827688c3a09fda73fa1095545522ebb7b5e3971290e9abc16f95b7f05b8d2724a0c94652336a38b0ff61af92c30580f289516e530e3fd68b58164897df8e1ac83e51602675582d7a9975e799ef2c74f)
(br 103
(pk 9 37 0x424b47e2b37eb4c8d605329fcff3e9d59e2d7b855c2a78694956364bb6ac21d418ca29b0bdb95042606b8aa70901bdcbedd50d0a70bdf4c908893542c35bf8c636da66a78725590ad695bb1563bb6bb66b354434ed182411d419c6f60c3936520d84836e2dc73ac8455023fff471dae2b6956a74b0cc54fab09ed9e1d8b0448122bdfbed16bf8eba2bc2ee05c6844f1ca4118c24ccfeb72e8b71d710371f859c9040a0c35e5db4338b061d178eca63bd8668b7ba0dd98e828442367d1ecc6056795509cfa837596d051761005eee32dfbe261ae2ac263c75c4fa9706b0fd0d3f9986c075de39122ac5872bd217b9f561cbf2258a7b8d27ae32770897631ae2951b2e77e9ff6d7c392a8d7fd02bc81979cf3fcc2d6916dc25909cff8a19813ab0a63679dc347aad13a4baeb98f97415c54f261320dac5b2a411d31e2c82cb8760ccf19ed3eac24406d69ddca56a9c278d6ba8c3a02cdd4f4c80ccdde86cdc06d695c71e868c49cb8506c272619f6ccf82e98f77109b295a45611956b8b20edb9)
(pk 8 24 0xfe274977590ab5973e924365d33c842a2ddfcf6f22211267d11bf92c23fd65867b5d6b89f70a274a742af06e2f7d614115e49e74d18d54f0d61b1132ab4224c63bf919e6f4f361229de5d538f3150810f2fe238e265856e7bf71e60d3c1be3569f4ca63c58f7f284c7eff286b3d802469282f71262dd63a11199ce919f5df0ac464381223feab46a924cbf6a715f613f9962aeb63)))))
(br 162
(pk 6 24 0x156fea1a4e4bb0aeea937875d568bc877cd215c9172c527925cd19eacb22c11f83eb95dbd8a63c55eb13257992c0cea4aae4bfa87b5e0b25b2f33d4ea1ae17f5c9bc961d15)
(br 175
(br 165
(pk 7 21 0x3bec7136adce5784c501c8a6653deb2cce63ebee739219d7af932fb9158c8ff7c457aa6c9df29c34c6bd7b235c96409e58e8202a797780e332499ccae765ac3c3c59ef8a69e94b5996f6670b10402f276c16663ee2d90cec39a377d97eb32c1f71ac3bb66526fb97788cd1a9eb96f1d6a5c6ea59f3)
(br 120
(pk 5 18 0x31fcb5ed0aa19aa37ca9940623318ee0b0280a2b687e7b)
(br 174
(pk 6 20 0x8a546373545a0301e4e01d277a9954f640a6f39d1f43d4e038d61a4a6577e8164f2cac3a3c94075386817be0c848a5d5e64865deb7)
(br 116
(pk 3 3 0x2d765347b15)
(br 86
(pk 2 1 0x1982d9)
(br 189
(pk 5 15 0x41094509b58ccde5b20ef561c07b23fbe59c87e557a86a3e15f07cd5a05)
(pk 9 34 0xe555998a56b19a9c5a9f5e7dff2a1b5e3bcb7053ca1cf50fd27b2c93f3cf25e24ba4f1addd79b5edbca096d6088a1398def07916e3e6ef7ef8c7cff3056298fb4f731c1582f7454188a128774cff6df235b6a650fd48338a4455c12084ace99293cfa1fcd03352e7057ce39ea63c50fc4ca972527848661f5c445e7163971c15f838eda0550d96d7bbe93b8cf522d179dd63b905d7677c9cec90abc74e1fbde35a5ec82af76f02ada7d32b8e2f0cb21ee9a7ab393e92784c153d931f91ac8a6675107cc5bd80a85317e492c8683c776c975c46b3183ec30dadd27b370fec8c7f2f64a6f113a8b3e5ef3fc37e6072d69a31ddf45097b9ee6f0f917956e1ae108b6bb2054a22f79f4ca33f220bbeb3a03a9dce22f7a4f0fc66b3e4c6a19ea09f33a8e41ca378f049a22395151e67c7117dfa663c3c3931c8857a2dce124496debe4b587c6bb27531c056cc17f4aa7a8241cf2a9daf225432dc6d27f2f1110fd27833e6595d7c306fde6337d3c7bc5a13bacfa0f8895f43d34ea952dfcdafad1e68229ad151adb53d88a6b698cdf970454bcc342a4b83e6f65d4f4d2cc1bd)))))))
(br 120
(pk 4 9 0x7bc110ed53875df63ac2025b)
(br 119
(pk 6 20 0x7d1604a101289b27f62e4e1b53cf573f922fac0968c8ba39175a45a5c68d7af3048233cb8f735b8fcc7b00c098c8c0b593a2c3a639aad346649fef3b09e6cf15)
(br 121
(pk 7 23 0x31dce82486a7bdd080cc4e04aacf43cf68bb2cf2a80b2d0f5bacea4f0fcf383e47bbd3c8a8d18e99e2d43a5b5e8558c324d1a8e4b56d9cdddd31c6847d47436504057156a3df1d9693de283e49479e568c02fd8747b635263b8defd52c99238ded2709208fc04e30eeeab57a6b)
(pk 9 29 0x416bc4594bbaef8acf583e5ca6bf2cfc75acaf6d297bdd67ad93cf8aac150b208fc773df0d960a84af44af32c98e4b70b6a79a95586b2e6b148a97b17e4cf0c99e16da79d78b79656f7407ec857acbd41354f50fd560905b6a2d4703332082ac1f3f37132cc70901239e1db57af61ace99fe993d5ce5b5e8c98b413dcc392b2eeef951e686b00764c2bf6eff965c16447b1e527b235a9dce57998b5d9090d4d2cd3cd7e5c3f63051ccc45df538d6e7090fdf7eaef2bc2e9ec77b2c254e57f1844c7324d6da7d61974168b1779c5d1f8eff19c966e7f9ea1bf779b69987b058ccb7564d84e19e6e956d39deaf3579ca336308b09a1ad6635231c268f271ecf25ab9c3f5387bc3e4eda664af7f6a1982c9750db54f73948254e04e4d820ce1f7a39dddc94fae50fc975382def2bd7a4b1acc7b58c7b5949998dc3d6d90d421ac3dabd16cbace87e8235a9c32d75e7efce50df57a1a84c615230f6089499f953d862f4aa961152a7b19ea38270913aeb4c9f5cf3462709130b799ce704e66cb25d0866c305872c7ef8c70964a9ce56394e16f3ad053e6f5ce759977809ddf21820ee37efd18f27a399e04bea9c35e3b877991d9754195b81)))))))))
(br 162
(br 114
(pk 9 34 0x86353143f0a73daf95cb5868fdafe35d82c962cf5aad09d1f0d110b6d01918c9944ee78d5aedb52c637b38c7e013ebb663a6404afaee1fd6b3e2b5f5b94a515626e14ade2536e7ab6e46f2b5b27a2967d20f82eefe9d66eaaedc2daadeb5acf61a09b1ab52e92d1f0fa5639f446570fcc7890bba86c33380b195d6e9b18c8caf989751f2f36972860817eb8de2356ac9251e67297ae8f9cc05afb4bf9c67bf21d311258ad7bb6451b0b33a54fe254267908fc437613ad7aee122a95966e82b7f303e6f5ac0596454a9b43cce574147ca4c45e51028a5fc3f2179f39eb8c4afbba4bae5d603679bcf693a3e8afe148899c8c75427b37ae46f5de7f7acb58afd98a293d38dff48c47ff5c3e2ad72cf2ab69bc3b05eba860f9139fc3702add28020bce3785adac2871f4bf391fb2572e48ce7f5c4be8d5ac31ef1238911b136d763d56ad6d20dfc4b1b2731bd2cd2a4696257958c40c266f5901c51f9a487ccd61fc8c7a36f126b7558e2f5906b3f99293d4e952a2b0fcc7e3b592dd639a1678894bce8e3896238e3f8e22baf987afc682ab16a1fcc9feed9bc6b31f897888dfc79e3ad68f55b89378595ab5bcee47f7b15)
(br 106
(br 161
(pk 7 23 0x1c4cdb5ecb693461e526f0f6ce47659294a2d95bb8434466f5c8ddda7efe7d1fe7ff234badfd7259527a345451ee24367d753fa7d06e7bf26fb58470fcf63a1e9c94a8f3fd0f36ca44cb5f58a2ea6b)
(pk 9 32 0xe737bba031aa1e1d3386809a243cde4d24fb24a7b5ac2cae66aef75ed2ce386f148b2afe37a129d2196f891cd4767e11f8a1a7be251eb2020bf896f5ad447f10f7f73c5586dc45584e63ee4f28809b648667e5a37a922f996e02db9e5c910cdc6b3dfc1f758b92f3ff544494c423d933f7120a187612db1c462e582d317ff5c6718e86accf5c95f71252476d56e7fd20fd140a57c98b27b5c9fe3f1dde2ee85af6cdcff7624370ea9e511ef4fd8e77ead83f7d0dae789171558af65727d6bc57ed9abb63b3721116d8179ddb668105b373c39b7ac234b36b79c57ae3cc7ea4b9ed83f6702f91fcf329679a32d8ffce8069eeabfa67c786e3d33f65888289ad6eb255921159b668913baa032beb26795989b67d1121005d52e90b668de37a68f4db23d84e7b7269d311b5b9c5ddcc7dbccb607eaf07dc254289b1dd31ddfd627c30adcfb457dd4c50f197ce3ed0f7f5d53798b1c4ceab595fa19b48cff14313cc55c9f561119d6692bba4d1a312d2e69e47a890b495188b647b261d3ca8a0c43b445c30f8ea9457ee5bc5ced5b3925bb5f126b))
(br 98
(pk 9 34 0x5947b7b1cf651252139f637ba869b6c4d60b1569c043780b12d1a9c4f93fcaf07df12fe5b110b3eb9ad5aa4a39ffccad4f5d088f487edfdea219b154bcad1c6f21a4b611110b55ef3e8e77217ddbb626d969da6d4897b0c48d8fdd180fd76b294dfa5b5559ea2389a6989a4bc39b6baceeab3db1cdf7211e70b06c5ddbc6b3f6bb569f4962f75134e6daa0c363f56ac77192db5ce31359d4e7a79f5648cfe1adb44d64b27b73bf90e4deb2e5286d4f3e8692c0e8b4bcfa0fae5c6e8c36c774cb7e7891aae7759f4f6c77467553146f3fbcce8c43c3e46e70d5dac26d9add5355e4143af893583e9b5c90e421b0292c63a45e1af20b79b38d21474f1b451e3f6382c0278808348f49a4d661dbf99a6e4b26884601d3c693adfcc579ad0f0531c6b451c8b902c8dd7a2d7dce7543d4f113cc0a68725e3441623f3ad2cbcfd71e68ae377e8ad767a81114bc56b771bde7bb217abcb6ed9fec702f902bc7faf88de6a3bde8a1b9edc6e7b2ff9e28f3666e9b251ae95c4d3d61f8463778936eab775596d79afb1cd7edd064a657f5d8fef60fb61f996e28f5c466f7f3561e3f67f258d61f15764ca6af1226cb7c48b5a4f5fccff723ff915)
(br 161
(pk 7 16 0x2d60c6c875c922663ac8678930a6713d22ce9e4d95ad867f995c21a43b4fc9233e94277f0fe0cd92fb5c487137743a51527121cb920fa3c4dc6d7a29d4a58696596f2e20f9bcc7b9249d4b2943a4b0b)
(br 170
(pk 8 27 0xcf0d0d9f572657f45a57ceadb6d075bc232c88d5eceb0e9068e411b795f34228e70f1396c7da3c7554fd65728f07c14286c56e0f8c4faea9a46fe6bf76313deb76b10ac258472da3ed1e7f02a509447149ac48467d21966e18db213cd61988d1bed65acb295e40a964530dbcff25b484fc6f15fa496a8c57bc98945b44674df58e1599c36ff21258976bc4e11a86b608d8f363f89)
(pk 9 30 0xbce308d736b38d6cff618f5761c99cde2f02d645133889796c236b0bd2d766bfd52d64b30ade94262bdbfba57c6f595acb5912bea51f6322ac96e907d344db91a269e38ad7c0aea9a408d4b63d292a80d1f014b4afa6d8ec20bc2bc44aacbe6ae4962b69fed7cce3f4796d90fc8c4ec615e17352159b84c684a2f65bcb1875cc54325c791355cd0c8b62f5acb53a9b6c224f6be33e85ac56625f34515780cd1b689607eaf0429f6a79a9d730b6b29f8ff05a50725ac6de2bcaf9a348556a9950c5a5fa2d2272f2711779eb2cd1b49751f6d988baa195f9c48705a176b0323605f196b5b02c19ea85dedf613ef742f62713755c61a4a753e8b50f8370191cf971e38b67d1f5448c3c8dc3f47cc5b4479c8df7f609b7a5ee457f0f89044a435b4ff4a37b0c46c25b119f5085e4a16b1ad6319cdbd659e05297f))))))
(br 114
(br 170
(br 151
(pk 8 26 0xf204fcb8d861fe530f1cf3ce10fc707d97ad04868129668e3e5f665d8d2a0c4b7b09f2943e3b59cbc25adca5981a4bf28798dcab971ed05bdb17ac2b9669236b95723f2d64925bda3ede751d46d55a557637b2a5d974139414fa5992a0ce5b586c14fd127f4a82568d24b84461b41b695d878e3d059f2bba627d4186d972b9bcf665d2a582cf69bfaf481eed3da4efe924fa095cb49898e95efdf20dfb20ad897d6bd378836b5e988b3e579421df0f8d1bd1e9632f8f6b32f722db19b70dd6d3eb9db258985be52be1bab5e5878e423d84bd7012f77a231ee0cb5b198e0a82e73cb7905f5d63d2bb6d901f6d47cc603815853ab4a5bbe427f47ae5dd70994ab6f73)
(br 155
(pk 8 29 0x790fc4e9388ef5683293b8d2aeb259251e6f09915bcce4d5a7d5da3c8f18995bc8cdb1e86c091e9638e288d48464483d63788d14d402d7e3e5da48f7eef3bd209bc54f7b718854f7b7ef83a8f11ef6a268cfdb1ddf2b0448c8f1460833eef3379fb4211905b57aea81da72b56814a2030a97a461b774cade1ef94ce5115fb8ca73aa5b633e38578bd673afd8562307edee13aef56fd5ac2ac7492f4c72d63446652632d68727edd696125cacb9ec9914a8ca7d75bca109f997272f99080bad6bbbd2697f)
(br 172
(pk 6 23 0xf790be55a75739943f8fb0c0a03bac46157ae1d2880c5be338d65141f731fc8915ecf3b921)
(br 161
(pk 4 7 0xa5d6266dbcd76f211e9)
(pk 9 32 0x89eadeba29cd09c3f47d7a7b1145deea918117b152a057afe4c67f08dece6de1191046b62512aacfef6523d6d2b8b78e5af3c790f86d8e3dd5b92573192f295602461cb6b0f95dcedbee07dbcab738a296782bd7b217a4d662bd7f3025b5af47a7d739cc87ad78edb16cbbaf5c8a34b2ce750967b79bacfa4ada9251ef5ccf648b05726511bba451a22871cd04def5ddf5284130421f4b0fd07c8f4c6f3255c9c72b8454b6887a65adf5ce255ad4f7acfb25e91885e6e6ee86ae5b62d64b4a2f7a64c870e434fddac362aed765c2da832b9644d49044388b0ecf2964f4e306910d90b6bac50990ba78522b8d1f1625962281e999cacb5dc9243a99635b488357a956b33bd81282ad0e44c3f65cf7ee7f16bb93db781126ab4a4937961c5605117bd8e37bddc909ffc42bc0436dead064db24994fd8f4fe4ae4ac9650f98ad2ee85c6b2578089fae015974c976d6143deea0dc282570fcf6bd149964c88051acf6f3f91e920c4c04770d87e275863d65d72f1615ceb84aebd775e67523e25933b706425982730484c0b0d972bb86296b4113ae750665318add635b4f35ad9cf3492f5ec468fbb)))))
(br 178
(br 155
(pk 8 32 0xa28799de6495ac965bfbb2e7a9fd8eda6377c1bf123be963f145c79e713ce2a9a8ac824587e83b5fd72bc98a107e87918da85c66aa2d477088ad6f31a8981808822ab94ea97115ad15ec358e3d758af2b0648a1c69724a4f28b7bde79855ac7245a58e58be645e740fdb61db733eb467bb1e545082be35019325bdfb9fccf233cad6752bb1daf8b50ff890afc49eaeabbe9567945eeeeb5eeb3f8f4214b94a2ca26d9176b72b792cf7f3653ee904657b795fcf7088b1dc9225e6e9a5423c299d1f3daeccfc8496e274b9cd3367f478098bdcfa16395c6220ce934b280e630d51c370cfe8663031164e6cd36e7d31739c70fbd)
(pk 9 30 0x6384c5429b0e815c48568ac611dc85e0443565ea92d8759333f1df632f12d161a86280e6736a26452f7121fdac0b47eacb2f30fdbc6368c1872fb3df6b25bbfdfaf33d87e57d794303378840b894a652a30298f186baf87f7bf6b75485e663016db9d206bef52f1a1178096e1e11fab2f4d96de602d265339f40a712f36f7f0fa8f9ea8ebbaa0956a87a088c6ab95e98c53f83bebaa91450e2b1ba6f322932dbbee301e73be025c97a1e652d80e557ae17a102db9145ddc6fee92e9ec526ae24fed7c077afeef204c8f233db6a5e69b2c631a92cb17b85efe17f909629ec46da827fb91d6a7e2f49e95595ebd76f0d2175a80a2d97224c52a1b9ebc143d64febdf31725e236f9e49e04d592c445671bb6513122aee0d43f8942118122cd85f6e17932ab3c6f71222030508c8549c7e602ad85fef4718cf2e318d8fa49694ba517081efc8c4932bb428f5d6cb929ab720fa0bb67fa1e4b56975bc3a6511914d2c6f36463522e78fccd2f36e3f9bfd715))
(br 176
(br 155
(pk 8 21 0x7240fed259ec0fe58afdd0da0ba64975876c9c586945d331b4925ca7b25baed66de14501ba48077ab9c6d996473633f8a73a9b719de1b4ba92b41645e75ca341a461df5e8f759748b5a4c269614925d6e726ff09ed0198fba8cd284a7e1b412224e2ee4e6c831fe622f48ae4dca1d30a0ae974c9dd9726e173c509a91b78d867ab3c0a8f70b2e05893ba5c92524c8c7762c1009cf43fed4749c759768553b2895c84ca0e91a24262efdd09abb94391e84c8db5051ef6411b6f)
(pk 9 38 0xa4237d35e94524b6596ad21c85867fb6a59eb70b2eda52447a09cc9edca43f95da088e299623ce053ac634b75043a7e4524ca8b0945389c5a9940b962c4b6a34ce3d7d252b2de09a52165db4737b0db9cae23213c5896fa21c6aec3e6bc82840e8f3c9ec8249c261265c2c67446c68f908f6a25de5d73c56be33f0386cca8f338c626de3abce5978847189acb2c674ae0646c3e7b8a05249ea530f18c658ac89af35ec764bbc7b4ba51e296fcf056d7e9131185f15888a5234ae1b6d1491994d295d55da0a2d64ce8f37cd88a4c28bc9124a5f6770296c90c06a7649e3329e236670df14456f0d9978dce051a96d1e62a47293632289d68a3eb9160805d26247a280d0f0dbd7f242492b5902cf2de754aac80eeacd893c57389b1d2e8bd27f2ad1bd8d2a1b250778a3d5698d32622f22ebc37a4f18245a4fd538c0e05595505e3fecb2e2b21c7aa76058d994928f4b3abd701d36670c8e38b130d70b9d4159bb09978e92bcff3))
(br 156
(pk 4 8 0x15cc8e86c5397e4995b3149c6323)
(br 171
(pk 9 31 0x3d98ccb2b3108dcabb45a08f41634943bebcf24b7271ae59c4abbc59636f0ae82e511313f652b22f2bf3094dfab5aedb475dad4869ea7d12a589a64f54ab6ae51edac3be78365ec370b2eda154f548c385e0357569f4792634f304464405f1cd9bce54d8f5ffd816618df1bcab43d82756c8a499c7972c8bdd6190bca7a31bf3fcc522d4526385a5793e81617d3b21788d07799b585e4605bdb18ae775edc2eb3cc8a55760ef0363908f516eda51bf6dcc53f8926765ce5b5b85b4fd86c4ca289cd8b539545041bce9af8fce773ccfb5a93cc36cbbb39d0b2d68b4b2d64b453ce2f5e1aaa527797f089e74923f9259ea5eccf66e064f516462d76e2493eb149fd94cb8ea52552dc7e33dc89d20f5931ef3722fccad8a3d8584d176b1978b75517847aed208d80c9936f9679e9b46adb8d3372673c779186d4bbad5af30b2972bc99c92cba3e1de8fdb86e4e759ec3446c2bba1b0194595bcd78ea8d3abad974cb2dbd04cabb065081921615f4b3)
(pk 8 25 0xb214735436947b621d6d2908f90fcdaeb45b1cf4636fb20dbcf39e4c60885f435dd8a37ba92745dc8c62868fa2cae25e3d90db9e280e75774ce1a216f22dca0b2cbc0b3379679ba3dd45ba5cf47d5514f4c111a7d37859966f510f4fb8e0164cb36bee564ce46eb01f0b326de52e575c589b2662b745bae088791f38ade4945e0a0ee37933abbebb5acceeeb1d648cca2b088b3636d5d6f26d110583becd0daf77435726f4145c531cf16dd573b3d05167f22ab9551e9bf3))))))
(br 170
(br 102
(br 151
(br 180
(pk 8 23 0xca1dd3ed966a3c94efd91589a59a115f4b0b36f06b4613042cfafb7e9032b0928b30f5945dd89bc540f43a4a965184ec701f966390e95f7d662bf2a3dd5eefbb6b2e1f371b54b84e558abdf1e59438b2bb95fe9dac3d4d3a362d23796616796cb8af7d82124fbbd07259094119d7625a7ebd2d6c42d74ad9b56b289cc3aea8598291fef9296b70ef76d625ad0e167fd06ca1bbefebb6bdb5875b7a604e6fbad8cafa6d821ce6b2d09cb68fb0906c865cf7be2cc285b5a0af468d6c542b316f1b8c939d91897625dd4eb964cecd26b87586e4c433ab659bd49f9cfc870b529d35eb78ff379cddf26b6dca9672a0be97a34e9a4f4275ebde0965cb390c0ebc15d83993f72dacb5af5cab08b32cb78dc5)
(pk 8 32 0x18eb74364304a252f0ec138e55e1f98ceb6b619fe1a491afa5924348d05c2b0b688a8295b586aa658abdc43ccb627d695b02bdcaab0b843492ce0aaaf5acaf91d1494637f98b78af32b0ccedadb12cca599a516f46f3385461cbec1f36cbd2ccaeb24c2cc636f5acffb90c76b8f0caaf6d12df4343f1bc9af7943fd2a092c63235923efa587653dd157a87b9589150f59db345cc52d66502b0d725466757b68ca59dd8467d2fb33a13bb68f86c1cadc462da59d54e49d88c459dc98fdbb5af47b9f6696ccebd47c36ff1f7944aedaed2a2cd945c972ca03a3e492cc361a68d2a4a8fda439b4fa1b822576d844b31346de3796b4a627d5ee931caf2bee5659c398b0dca57d2d7a9a33ab0e77f495d1f65089695136906aaa28f4fa8f73))
(br 155
(pk 9 29 0x18edb9c535afb6a1387e053979d41b098e92224d655ace76f436024d5f6455acef344bde5639ce8997b0572cf0d7be5862810dad796658f44d09cf3eb8732bbe1761396e1db5fb09e38a4148cbd02a58651aaf4c362040aeda0b94057fb785c93f7153467282b5dc2ad16f415c8af7533f0c753bc8bdf1ea54bd450e79d0acea1acc7a956380adfaefa4889b62bc6d6b07ab5e7ae48ccb79bb046deca585f452654bd218ccb2a944bb889d4c60530dbdc39f48c09df113eaed07484fdd6b76cd38e3be052dca066d45d80cc709cb232f50ee355adc56e1c1dcf2d7fd08dbc2a5eaed56f7271e35f35fbd028fbcae46361345fb32d24f279513298fbbb6659e573ef8e5cbbbca7b80bcf7e97a625e95ec7232c2397957189b78721c65f733ad6edaf505e47e4118d87fa26d8654097ba59eed185d8d3fcfac700e7df7233dfcb963c84ee1ceacb8ac7701bbf4ca72abc46de3eaf4ca6f33a55764bd28465697f)
(br 119
(pk 8 25 0x3aac23a35859b914995707488f8d252bef71a954065f6cb41bd2397a4a7d81de4e05fd32556cf73a73b1f9a155acd7cd36b4db2e52bef6cf4c8aff1fe3f00734259b966547fa58afd3f09b9fb5f49f842af6700a699cafb08ce8aa4b2d1b940a15f200de95e3ecce15ebeb2155adca74e6b18b090e5f6650ef0902f72cf9346050a957a5898539bc872ab4aa2929859a09baa29cde527ec8695da69633fdca050aad772029af98f49cdcabd4d7f1d4b3e4057a7fb94c6b90a88d09c9626738f)
(pk 9 34 0x8c05022eed6bd6d49d8571994c6238984711954b09d41925c7319cae76299e44e2b32d25ca8a042bd26d65850e012d69586238224bea90cebd31419f585234b345ff483e11cd03e7bdac47d08f2136b0e47b43558b43a25e336aa18fdb44221484e23909e69f43ac36d3fe3e08dae4fe4e7bc12d6062d6cff2d187f94f92ad87356be53caac36ae72812030fc451f61aee6d8404cd50cbb95f3ebaae5115849b96aa0e893a12be55f7230aa7d2e24b4a521d10f918819ca3672ab84813fc515e03af852fa50cb5fbcf4ae4a10eb6b7e9f49c56e3774b03e9a3d4203996f402ce19d6c92da220f8cebfa55018298e830322693f47c0ca4fc896b2fb2d694c5615591d066be47ed6bb133fcffdf2d4ae0657a235b6182522abb598cff6195c248f88a1b23e56b61f2855f2495d95c0a7f8f27a2b22747cae4425c54a7f61994fa0402b5b9506e4906924abbcf1540275799e57812b99e872d6859c6dedd3642bf5f250fef94ea131856dd9584d12312d13b92bd1de2c8698aed611948c6df914bfcb507219c708c25ca5eb1e907c54d23ecbb899544d5e90e7db2c38a45cb34a58feeaefb98c6da82225b5aee4b262021b5e9f59eb98f))))
(pk 9 28 0x1d322a15d9dfb34cb1bb2e47cb33dfcc269b1e79d0cf3053cc54897f93318af165cb37aad0d83e6711b841b4d2cc9be665c79644dbc6293c3d2f5bf2ca8ddf24fcf0b3d237b3fccb2236d52786b4b3951caf67aef2f59fe1934b24c8a4396e734b111937cc11d259a3f1cdabf8265981a46deeb6923c892bcd64144d378d14a6e3aec45c2f3256d47d84659fcde516d2315a6af5db21238103def96db76a23869b58f6916626cb9fe4a1be2421135936f49d7c4a3db47de9b9c59d587bc7f125258629c4adba62257edc7bf98598c4266b69e6dba44dcbf1271294f3ed986ed91c4af273134d67db859929c4cdab3488cc4475b86b69ccce5a45213978906e1809ca57e909a6a2b9b7dc82cb7f588fcd26f7d4ae494472da52aa7644e61dd846db06e52f7b708f9ac55690c4d2dec9694576bd019f5cef24a5de4f3c9bd9f964ac3794bbeda22b26dab5af4a126aeca58e2b26251889cd1fdbd7293d9733f1bcab96312b196c5085ab6d277c5a753113b5f1227101aca42a689b9de4eef159099fb4aefcfd7))
(br 172
(pk 7 24 0x1dddf2f47929bcbec674aa351df2f2d0ef7cde3f113946c942ccab6bf253d964a033396a75289aba4b0aa3175e2f9c3d1173bcec8b097918ef059cd8783d1f8681c557f51c23116a44c8b19cf5bc7feb0d8eaba8f1a96611f265f39725e878fe5aef92ac829e50bd7)
(br 100
(pk 8 28 0xf54bd8f6ff45b6b84ce02e435d96630cb3f339cc4844714b645578ac447b26379b61aa721798ae3c8a5e45dac228fec222f3b22d0bc5a3dc50def65237c56783e13b5889150b5eeb2d6599e29911b095ef48bdb1b6d7888287af1f3f23129213a8ac46a381c45166f347d87be23cdb2cc56b2f38e09bef9d4c4148c1177cc945bcbade20a599b6686da3c140716bcbbe9af62b2145b928efe117b4359b8aa4d89c5dfbade37abc67c5eb15b1ccf3791aedc2b581a59dc8ce45b7f98eac59ede764cf6236caf59169d44607069e64d65c2752f1116561c6da93a8b33573c4ef7c8a6596684d7bfe9)
(br 73
(pk 8 26 0xd31535e4f7357106d84c3c707cf3c2189b9427758a7a6618d8460ab58b97fad71e1dca41f793d851c7b789a466fda30dbf496609d215c99c7a7d5dcd63a8e2d1aad6cf65815a436625e72948773fc9be45ca1d4fce6de0fb9d8e5b45ad62f26006b923179884b9caa05694786d6b168c76993d96d3f13a055afc9354f7cb95840b3c7b0af4ff754866ad61b69223d5615ad61ceaea98aed7a1b6d296911f5c1b8094275516a3eb8ac2585cddb3db3753c365854b497173b0c1f3bbb4ad6855b1429459a578b5215c54ee76967baac41b90b3c0e127e799fa3e3d7299c6ee76bda4aa42053101c1fef8f5cbce662438ea3d91e62b9c85721a752ef118b30b30531697f)
(pk 9 25 0x450fb3fee4eb1eb349a3fdbd4a9ee507d76e15ac360fd54d7c7fa5cae550e91936e4b333d6b3ea2de5ce2d5c928ff8b8e31ee55e5b01337be5c929126af4ea2d5ce7d0d88c856b2f3cb982d0fe28c394815a4e704a1b237a29caaa2d2a313a4a57294d45a9e5776dd652f147c4e9dccee126e3fcc67cb110ab32e15ca3e3c62c3916ad61b7a6722f7d76953db2db4449748d2274aa57dc25e3bc0a462f45a33bcfbe78946a789d5d747bb695119787722b0e2ef756d09d6f29f5c37de9cdb4f6b91182596c4226bef6b90d1779d3f315761fe0adabd21ebb8bbf5f1f6ef95c8c8a5763b108d7211b1f7708bc986de4e9ddb58ff7595db572c70d9a6d77dca9ad7cdb36f939d7759e9ac5542353b1e3ce779cb30f66f3fcaedab8b37759e66f6776fc89b9febb1d6b4794815a446c9312b9ccef5c5abf9af88c1347)))))))))))),
(br 114
(br 106
(br 92
(pk 9 30 0x14df527c4d5b531bcf44d9c7f53f59f5ed8cf2aad0bc5c2f3cb3d90882a87cf0ffdbbea1dcf9553473f4d533dd499e5396a72dd6d0714c54533fbff2915aec442a5f0f0bca4ff0ec26e68385db4d31a2994e674de787617176b55b9ba1ad6eec4e5b97e9450f77ab3354f9557613226b93e07dff689ae26d36d5b673bee494da3c2fb8b659623e2adbccbb9a1a7f0ddcff9156925b55d9cfcbc8aa635d9e1ba42f29b69ba8f56955072cdad9c3465634eb4fef347b48bc763a71576674d7b887cf47b98a6b2bb15620feffa7bdc523fca6f75bb6dd8541f0d33d90ff9f78b3db4cdc8b499dd61ade690bbac2b6b6d459f70fff3f56d596d21a15491145d6eb5b6b347f96e6ef4d9e531bb89dcc6da2a6d5a3ae7ec8f5ff96c8add148ecdbee2ee90d679a76a7bbfe738eedc67c9dcc521da28bb4d0bc5a2755d70fc6e879aeeea6836ed4ed2679aa3c92674d954a61d8dd5b7b827ff09ddbaca629a28ae56ace1ad0172ccf0d2dab59615da9973e1333e7d36c9965e5f)
(br 76
(pk 8 27 0x25d2a5ce1715aec93c27f179a6f33cdccbb5359156a7fe674f956da8e48db7337bb2ee7dc267da36bb5574f1299e363cebbf2610d798bc9852f898cff85d7eeb6d226150f73aeb80c449267316d53b0c5e0b85ff114cabea9854e676d1b90c4798dd6bb21da52b844451bba3533dacda450a8d576eea51eb843e17c7fd82e7f1ae71aa978855dd53d9e0d4a2f4f94de6bf12dac76c6dd9e604e0f889e6cfd3)
(br 87
(pk 0 0 0x0)
(br 68
(pk 7 28 0xf1e139d0525d89cce2754d6ee9909d5a59e62f117ad669d581a7eee2f8fd88c42f7bb8be45535dd5976cfaf3dfc40fc1c8386ba9a0e17d7bd666bf48a7d67fcd127b6457594b4b79ce8926fab34dc22f9feeb1a0bb876a14e69af7e53e7c70a90d21d769576cc429174f9892eeb21d0a53840fa99139d9eb7114fd9)
(br 77
(pk 7 22 0x18dffc367675a9add7eab03b0bd8ce6b7c37941d4e495d464c73da8a2f2b79f3fe537586a9c92ed8179d2ac37924ebf586baa636eb8270d7c92e67d1d4e1dadc22b629a12918b9afc0324b3e7f684ed67b9bcf7f17f8265313b860f9cdce9257663615e4219fed7)
(pk 9 35 0x685c8729b4810a4dcd0717cd2d42930db9ae03248746e8744ec431a085511598a1427630878ad464d27787e7e1a2c29270c3a34a29d701f6c29399bcb769bb6352e124be6f4f94d9b90dfd8d30cfcbe5139adc7fb39fe1a7ca678f580d0fb54e2d86f949f830fc430cd35c97eb28cf7764877eb9b92cec068396c6af74de185c2a2fbcd7e9f29b6af2bfb67dd71eefdb299ae43bfe5e289929a1aa735de45f765da520ebaeff068967cb67341d34a61f0d79a0fbb72a1af3e35f3cd37740d43978d42a0768a6f07c6b98a5093ea675f24c30d3fd8fd09f881a522e29531fa62bb4a06f027c377438f39ffe7589c7ebc5d6fa9279cd762f29c9d789eee1d7137f59ea683cd035e24cc53587a4c33f85e529203146d1539c95d835fe95d6151aa7ce76fc7f9fd085e0dbfb0f893e22953ed8338e887fff24a9d75d9bbba5535c9b6a42f7725693fe8b34be34db573a4a6f0c2758d3527e945146994fb6085cf10ee71fa38893e239d6982154de21c6684a7f838d038b5c34a69ab728feee43b9d0acc42b98a3a49a7443f35c87344429b7776e9cbfb6ac24fa2dd29d441d8d7fc5456b313b636acab9500b4e62a4516b8d1a5c2154ed8c26535fa7c1f1a25f4391))))))
(br 98
(br 109
(pk 8 27 0x64d3259249f528a7f051a999e6a05453f99f3e731dead7ccf794f38cf75da140bbbcf4dce49cb1371573fde65b259c28eeb97822bb25809fece1c492bae8aedb9c67b3fbd4ead50f0a305871065ef45615070aa9fcb6c0eb3b3eb49abb7389a9814e6493fc96c2bb6e8dd6da8ccf65886ce33d9cacd7f629ad3b9ef754f787d3e25bf621fc9e6d34d0bc9909b57bcff5267d3afec2f7ba29ab856ce173a9f9d64ec4d53796851466d9ccffb42594454f30552d4f131ea21aebaec5dca7e3714633e7a697a1e42eb65028d9243aedef7773cea497fc154b3f8876b85f35140c8eec2b3776c26f79559c92e705ab7ac4eec869a6d9e154f94f2ca7e8790e29ad248a317aca5)
(br 115
(pk 9 25 0x3c994d3055cc5e9f04345d2e100a1b9ea9b6e2b375eed267bc54c0fb2868f7939ddcbf53e1fa8e2b3688ddb72dfc95bce512f032c8668a7c342fff9ff533c86974a2d115327c4f3f71f4d35120d69b39369c2f24285f9e15299373fedc55350543b0bf3d3ae52351467cc493735c2698e8dd177b70ad3544b69b0ec35cf6e3dcbc0935cc74fe226289a1d8eb49cd14ba0e813f779cfc430e6452f1d2ebbb85e1dedd3e5664d808dc67e33c5a6a71d64393771b3a986a1ba512fb7539fd1454944b3ffce5bb29cd343415adfa628c1633fbc2b3b8cb3514bf0a779d6daff906151bace7fcd48b3e3772c5f63b08e7834713fedb7f617a7c043b45c2f88578ae93df344d730997a9dc669a7c2acb3b909d341f112521d3e2f8f13f15489f010ddbb8543f1793ecb0bd4c7eec8687e25e763779f828e0d9278a0dcc4b2b3693c8b134e129de68aedcb71752c2fd210d1ef7a682aaf15a9d95883a0d10ceb06f8a254e250c81c5eff1650e6cab728cf7cd34eb5)
(pk 9 27 0xb2eb7fca5e425d978aec890ef96941fe22e1676cd46b2c352ebad128f10ce761f10705a9c992cd1d34a6bacb6ae1678ad77ef33cd778c1a52882c92229f3dfc93bb86e2f94de2bb36d865b591dd34518436799d08cb4a2f819529ac92c8d05fd88764b7512cf3861d75c960f938b9d0838f8f5b9267f4cebcec28c9ab7692918f1a89a67d8567634eca53aca7a5f2157ad7f61dd2b624b29acf1461dbcbc5ff27621e0c4a1914db671baca5070b8d53485b51e1896b60768ac2a11a08669ba652534fb0ae6568849a218d41914324eb9466c4b42875d68a32436be521df1814ba2b3c3069c6c2e88a334c451e9a13b3fb24821f5b9cf7d6f88c58776759d75a0cafec5196da5eee1b641476435297f6851ad065366770a3d4e7f1ab6a260f909b65b0d618ad34da16d2da7c54e9a28c0489658191d5d97ce68365)))
(br 92
(br 93
(pk 5 15 0x79a5577b7ad568f2486ad60f9bc67150b9cd34d7)
(pk 9 31 0x39fa9c225f59154edbc4163747ba99d65fcfc355985f67f966e3781874ab3a728c96679a642d29f1870c24b29b6c2fb28f2a669a9d2afa9092d6c6571b3c5f37a9c2e739a29f8be8a6ddda69f298fc308a31bbf5338e71fbea7bbe7ebe0852a97cbafdbc309f916f864381afec1852cc3d210f4cff78a9e78b9d9ab629faff6eb0b94cff4f564a85f5dbb7d6f77d5eee71cd739d1f24e7676867d3c4ae7b37538897dc90ab2ad325ed3299c7aeead75a2617fc5f6baaccdb3f6eda296de56512150d444bcad45f0190d5b65b73a7f1dffe14eaceb9f1dd4f79fa55dbe9889c7d1b493f073983b2fa6ed3247a65520be690ec7b93a3121d9fea7e1bea17d96acabbfb1cc3217d3fe4ffca9cf5a6759da2f2242acb491ae4fb798aed1e25cd26e39ddb2a6db23c4ffb7ad07399923d179956b0ec2a4522cb0f893887113276589b9f978dece6b7755157480c3139e1497cf89bab528cdaba85255f5b267a7f68cee494fdff11386bb4ab3fac2962e672564ce29956d78beb5a1497cd0bc2a34dbbb6cf33bc58b2f999e150cac54bfe0ad96d36a84d708bd373ab2ad161e839b77211ffc4052a5f255d33780acbc4e796398b8d))
(br 84
(br 97
(br 117
(pk 5 17 0xaf4955ff24887e96f1fcc49a5aee751e147498d9dbde6aedf55f85c4c6af3)
(br 103
(pk 8 19 0x17ddb95ede762f8173e9c4ade495a357671f899ded461e3855386128ddb375a2a2058dfe2ad0d6767f77795a210b0c3b5521a9a1da7c3f4ee725a61fb8535c6b94f5835e2f779e21f0ef7756254daa8bb651f9f85f1aea3d19e217c8435c25567caba324b92bb55b6a9756aac51aec9731539ef472b47685e25592ea71768e2fcd26e0505f9c37148beffa14271524b17c3221298d7bb0b8173ed624fefad9)
(br 75
(pk 8 22 0x1fa17ca726e03d23497f3c6718b5fa334b1aef15421cf17eea349c42a2671bb5312a17ec9ff38a2aade24b9666b6a51f27fcd25f746b292ed89234d08ff751b4a9268c5260e2a9244bf464399f9c6bbc414a7694b39f0c7eb3713a2ab4cc35274d9cd7fb6d6242fa2ddd5beb338d2e28cf8328f18638d68a536fc963179f944dd7d46ad3d1aee568d0c4538b9e33cbfa48496da99ca41f1fd5453b26917da60c5ba5f8385653cec29ed92c329f25436b4596eb6a9f73a4b4ab42a8f764fa6949373cc61d9fd5aab25b42a0f7f0f)
(br 79
(pk 4 7 0x34dcef20859a635d92ebf)
(br 61
(pk 7 19 0x6d44b897432fb0a6bab53cb3869148ade1da55a565470d39a3f9214610de2e8ddbb598379c0fd68e4ffdce4b33df8f135dbd09c4ca7e4b87176ca6baebfab0be0997cdedd02e8ef318756851ab5a634c4d3f567471e33df80cf94b5dc6f593741973aef9d0eda242a751ddb6bd64d72f9e24b83ab483bc6ad7f0f)
(pk 9 26 0x20f0f21e028dd23dde6b90cf9e29a5905fd327799cc6814accf3fa7c6a8bce12e566e79b0f2d6651b2183225c614ebb0af307ddb3b85f4b348d4de534f9769a561ba299e4eb8ee525322e6edaaecbeb29f8786fab29a6a121f2a41d2d88b59b9ddbab2ca574cb77056633958c39a6be95faed1e1599dce731c2856775c1fab34406534f875157628cd428b55387e9720e7f676c974b5dc69975cd72f9cc2de7e76c73abb25d5586539a4d6707d7786935cbe173988668aece754e6f292fa7ca635da6f114c0c7266dd7ab2ff650a34e75c10c53ab0f8aaed9ae518770c82de62148f1fed74d0be343fcd4abcf14d85d276d2e0b79faee0867f629aef34ceb9c94b5d73f93a4f9354ca4ab62d7814dd3fa9de683ac9a6c65692e5ddce0f8c3934d7154770c2faa1ecdd854fdd77fcbae1dda6addd3e5f26a98d752a701c74575fc5f5cf3c52e5d87eac191e253f5dba628507df5177cf03fce535631a76d43086e9506416214f34b79fdd460860c3cf92e174553b13a55b117d90cfefe8373c1a847f8392deef067cba3))))))
(br 103
(pk 8 30 0x71e151e62f7348f7a67fb3cd7042cd0590ee8dba3bbcc9b9a6178308d8a4b228aac8972f8e4b5ddb25938b42aca98958f9f12c0fc5538dc5594f4d53cb13abae950d56ba325a9d93f649bfd431cd47b3c96a7b0b7e1441726f35eea398833a5e4def33f87617df8c5a617f4617c50d5154c351522cf89b89be15e40a1da7c2ff503ba8cd2fa90be6ba6bea8a10a5217e543419678a2a6616b49b92c87342f46b3760a749fe0ebb37a6d14c4d333d4c31e5945cee8c7fdac7faeb8b9d1e852eba9d9e3082ac444a6e05d49552ed71ae1f0a5a6cf3f8be9b67628cdf2a17cc6341be217c63abed9270bd6bc90e49cc5157e6359d4b5905a11765e28c890649c5d67f1faf325c566184a7ed0a955f89ba117dc217cd65)
(pk 8 34 0xf34d399bd9556030ba0e67708545f3c94945c2bb6764dc2a8a62a60b47b3c7ab22987dc91ae85e255838b5e5e69bcfe68760ca1e4b615486be42f6778853c93d1460fa3d4e3285e3b53de2f26999fcc26f360e3ff085ea607c540eb9e5a6849b9e1ed91eef2967907633fbb6ad25ac99ea6c283e8f79857ac9b178ee0fa3dff7929ac9a6f143d071e8559e4267e8cab9f23c2c4fbacd30d4bd4a3c69c270d4c38a31dd55a92675a7d9cf27f9a33d91252c63532ac7a63a729c4d56eaa7ceb63cf6bdf85d479ea39448f7d5d492c28389343c3b4ebb92b585496eda2996fde2bb4ab4988be32f9a1c2f17d15f5217242e0fa6ac8d)))
(br 82
(br 103
(br 143
(pk 7 19 0x35c3b859492d3eeabfaa24b8611fe9c4289abad3e4f975fa6167f422894e857634f174ceb30f9674c326853d1fd789e2baa2a779271298323d68522a58e9c68a4e2a73fbc8e3d267b5c4fa61acb41ceb6eb86695a274eeab8c8935d1e9f0d5fe3fd24c544971875d8f4194d95)
(pk 9 24 0x144170ef85351fc7d4fdad59ef145da1d5516146f7f9deebbb64fa58b7d0a973c43545c29baed9fd9ec67bb86437d6ab594a9e2b3258a668d7bf1afd305d124556a97cb16afab68143f0e9dd96e983f6b56998c51839bde59e7fa70ee9a3862e16540859aeea482a0bad15ac1c5e633fa6c9269b3c68bdba28b180db5a29b29aec3ae771bca7d7e24f1756a7db6dc2f31bf975c06d2527f65869fb68c50352f9e4d67a6d5abae4b41e9cea92405a9bfa655da6c966b86d39fe7f158784d699a9aecdd7f66335e5ef10d6d668b792c51152ec32568774bb73f8a669e919ed30ab742f31b4add3406cf34c683b7b9ae633f8eeda158399e8a030bcfb123d7ebae529ae991fceb92a7aedc2952edc3db12b85ad385fe17b480cfee17d59e7f9a6838d1d42a49e8a7baf11e8a538b2e2bdc19568769f0a45c04e6245531eb2d2c07d2fb64a944a758932f3c534d6da79bd071af8af27f2a8a852d30aa7dae658d5d283bdd275b87ee7374f70eea6d2a2edb6bc93a1466ab53f6b1ae52ff1675447db3d76f25d7385575caa62da6d698f46a1))
(br 113
(pk 6 28 0x31243b920f86a5e38a1e838141f213b8c6d7676677d4fff88e67ac2bb67f84d2c2f8f56854c47d5af3ee11fa1ad26f)
(br 93
(pk 5 16 0x2fe78bebb6176afca715618a60e3d14dcc0617d25341f14fb5bcd7)
(br 89
(pk 6 28 0xc4c34bc33fd1ea78ee1f815c966e43f4909d34935cbeb7da9507c2fa91ba3a22b16928c1cc64d171ae3f8df176aed1e5b9fc2e8780c84eecf28b9a6c492f33f2c7a15)
(br 68
(pk 5 21 0xe7e45a705a9855ceaecff21ca4a74b29e3efc359f10bf64d4925ccec2b49bc5f31)
(br 79
(pk 8 26 0xc885bf53cc29dcc45f76ca23f8f23f5bdc61d9e36ebf29fbacff3e29d2792eb8cf2fe3b8764b10d3b497c39d097d94319a7279ce69f13189064e48ece7316f1ba1fb493a4d184966712fb6a7b4f68a435da54fd325c6ea9da4a2f3ee7f9e3dbda3d69e6718864c3ced2aa65f8bbe29fff9bcb51a4e6ebea6513af213399fda509cdfd33386135d4fdacb6194fceddb28c52bf676ff99c7e979760cb6aa798b9d0b0ef1e15)
(br 97
(br 189
(pk 6 18 0x67e7b9a9c2e656f35e0a878d4c4c3d25d797587d4eebb73b3b0fc3bfdde66815db015ef4f2ec32a63a662d2df85568619dce6faa9bb6c2bcab63d07)
(pk 9 29 0xc29b54b75a5cff33bea377fe0fbade4a3b9cce0fb789fe9e157e0cb5c6f35c9f526a0eed3e74799f5fd3c6f35d86fe1dead4cb9c4733dcd4f3145dcde6bb17d4a3a2295d72767fcff9e5d707c48654655e73ac32650298b9d67c3c2db5e3c450ef75cf1b72d8e64c96a7b4d9e527f43ccaf33418f267f48dd1a8b619a7344cee778d686bb4c45cf07f553bdd7724c5b507c6376a79a43c1fe74e989858d30c9e3db1cd2cb5999ec63c453b93e9673289fce79b5a975c05ad69e3143eb45d9a9ae457352316934c699b14d29649fbf8d3520c8c75e843121e99fe2db4deefaa9e8ff267945f53eb3586e7675327e0e0d73b95908765b28bc55aa7077e514352d92d270efee1f9a8556815a54e53f933a06576dd06a775dc5d94c3adb2716194535ea29cfe31334ceedafece78a4293bc4de524392d3e4d5b1bdd6264392d7f6d726a9dc68ba42b66ed2ca450529cd705b9d2596fcf4c3d489ece8ac6b92dfd057b98bb6ce2718fd4ed21b7d332b42e271d335159950aa20ffc9d6ba3c73d1e8ae75692c845505354efa25f))
(pk 8 36 0x10f0e26376de20b0c386aead139e298cee87bdd36ea92cfe31a9838d3bccd14cc74f76c224eeeeaedd67f94ddb1de4b35cc6a75231ba6ed9ff0714c5e16150d75d775939f00bad4eeeb0f8147354e7731a1bf18c875382ddb6730c5f851d3529701c4ef0ec1615453543d433392c2e7eddb78875d521cec0fa554f291a549cd3e2f26538e2028184eeb92e17b194f159eedbc4326185e1975b28d721cc62f5d76192ef231938f18eb4de4d2f8a588fd))))))))
(pk 9 32 0x1855fbaa2ae13abdcaa7f35ddd3625e669876cf2c97c3ba892e94e66707c3b8be5b0c2d2839cc1f131a9840be3ba53218652b1e185766b92e2b3f46bf4c840d4a25bfced34bb0323bab52a5f0b8a33ebf72453f312f1e4abc42fcd3783b6999fe6fa9084ef3b6148a2e17c1463071a0ec3b87767623869f5fbcd373de7e1d0eecfe48357f4e0d3f492b2bb25b87d463a634de534fafc6e864518356cbab2510332710a0bee98d317dba1fb7621bf0c9274b8faf3a1fb76518979516dfce35139d1a17f87c8aafaa9e5112a53f8a53a550b9d3f8567f5e983f5388640cf086886c8c53e5dcaf678d41b0726a9927b6a5f33da507e327fc4ad1d2b544ee56b3e3cc292a196768fd120e6992d35a48451e9b8c35ba9768276fc51267935c27588d8943ab4ea147ea863b877518f2fc611ae974d2f176bf7d59dab533c7bd4625f22508d6f9a6a6117ba60f8616483ba54abea42f20fba661b5c970d0c2bb29fcdc29bd612d9179bcd325d3e7336abb2f95ae7e493d))))))
(br 120
(br 106
(br 97
(pk 7 22 0x353576733edc20c2ff375e7e5dd1e1c79e7daf989777b9fde4dd288353e389ce5deed1eab75dc421bb67b0a67eb49f34cde2d0866e861568dcab24bac4c870d49e938346139d219716fb1c435ad4781c6e2ab47cf85b43e72377b6558fed5ca38dd4ca39118e9)
(br 164
(pk 8 31 0x317fd9f9e9a8ddd207c0c3b37926ad9e29b3d778dd93c5b7f00f7f63ff565e228f156cf533f876d24860335cde2e3852792b751eeb695fd8bd48ebab7085ccf1a956b6a6228f77787ab49aedd33e3d7456abb76c2ea18bdd375b74370e51215b3cb617478276ac2bd7807f73fa29897426ceeaa4fc62a54c07850bf6a3873efc29b743701d7e2a375ce1d9bcce93db52ac5d085e6bc2fbfe7799bd0f210a9ae6ebfc67e7242a2e422b17c5362daafd9e0ecbcedb7921bd8055317b3c6f7b01a2975c29b79b983598ff57a73cc5f0bd0f7b98ab5354fea77fd9ee73745f1a96c84ac6e8bf38a3c8f17e4f1169b7)
(br 214
(pk 7 21 0x43f8dc55d48acc50a53e70ae9d76c8b2ab59b842fcaea59fceb753bfc2f3ff3897e7fbc7ddc3d6fb2ebd9ff2ec9e06adf67dbdae25a06aa7e26f6bc5eeb5accff5fd87e2d296e816b3b9d4d9e6f221fd7fe31e2b99f1f3e738354c61)
(br 34
(pk 7 27 0x1fe9f29a9d3da7d37675c25d7ad1bb9c47f63d146f70bebe3de91676ac9d3d665d79312ad6de7e79fa4fcba9f35e75887d7ffc3b0763498784fe93f1797e4284ee9a92ebbfc2e17b986a7326f5b78df3f5606bc6adc22f6d42e9f79957356cd7e70bc5de1effde7e51179ae174f873ce79fbfc1ab6c4f2a0ff0bd4f9da4b6a79445f0a99357322894c88f7db3c471)
(br 107
(pk 6 20 0x2b4fe171794cde3535e7e574f899363f9d9c5279e4b47fca6267316b456e9af3f3279c218fd1fec90cfecb59e92b7b6225cf567b)
(pk 9 23 0x19eb53e9945690b9fe0d3fdec6997e9f67ae356d13fd9d534c2ad76c7f1a478ec150d950545ce485c8f574863488f5908c5ed5a7f7785e69674d1243ab6f0bc5f2682a692ff5b926a8579e673eea675afd365b212489ab61e568ecdece014bc5f0ec84d34fdb85bab21e6436ea1c2ee13d66375fe5fe7222faa2bdc225ef772ac545b9ffff887f9e5c953355a7c55665dc3f3d8ff6df69854eb7374fec5a0b68716d6de21f8725f2bab2517b84466f54bea7494231e266a86ab6f32b67cd75100a6e8bd710be57ff110e30f0dd2d9888a2ffd09d31eb4c2f452d86a3f97956b7e2bfb3acfffd22cab8493b751e0f70a9f22455f88c9f84d1e7f454f8e2a67095b1e9a2e0a175f7bb9923754d7f693f17cc21eef1bbe26bc712b1928735d1e1d9284dbc8ff30b8c99f5fd88bfc1a47a99085d3eff95c51298e26f345fe984d71edacc8a6719c4cf598ff6cb455fd85d3ea64fbfe45309fd91e99558ff6172de7090c773593ce028ead66f37bbcd705fe2f59914069b67aee3fb0e2eda55c24d457b6710164f6720f5bc353262532b992b0afdc26b855e6870f5f12cebdfbb8b4e75d73))))))
(br 102
(br 82
(pk 6 22 0xa66f1489a9d0ff6a610f3dea8aa7db6fc2ea3992bf53d2caa3ed1e03679fc6a17b394dd4e908354dc5ed30a3e25f4f86a26f8b393eca3a48931e6265b92dd4fa981f34f6a50fb99)
(br 186
(pk 5 17 0x114ae9a62d2b8a6e0b12887bf532242e5b04aa77f47128d6fb28971da99)
(br 139
(pk 7 28 0x2f24a4e30e055d89d21ddb53a184c91461cbc5d55c4aee14c94e84313cf0d310ee99450aa9d708ba24cc8d1310dd9a73938e8e65f8853d3216bdc2972667c96944a0bcef3496e153a269f3396c870f84ccf990b2686ed06e4a17929549a2f8d2655c2616b88112f92010f84b27e24c8a803a5a390e0ab38977e24a96d221797f1469e789455343da39851a3fed8f)
(pk 9 29 0x21d9f689444dda6354a2f1bf679bd34570f9486ae20b09b38a2c4c28864b88b7f6e04243f2d0a44ece4395c4d512b255aa4e511682c5c3885b471d4a5ae5fbc744bc21f3933c259925c4c7a5e12cccf9aeb882c3eca55c57e8c2f10cce04ce74438bc425cbe8eff0befe8067c56a75a24dd082f310c23ba50dc4a1a4935dc22f834999c16b8810e217d1ca421912fc7ecc41df55271686e9a520535da20bafc92991693289787151c84425f12818ac264388621da69628ef12f4c8be0b0dd4e8a828932f4529708a52c7a33c9b2b9828a557eedb5e4b95dbec09292e7cd3da25007bec5a04a24a8d8933a9eb890e7516948714adf978a5152a624baa9fd6d6fbcf51c2a25cbe0e46c78a751f6b35cce229a650d259489971df9a6938f45af2d12b869493313f855a49717d475b))))
(br 98
(br 115
(pk 8 23 0xb3af14519f3cb7f7248cf32d7a987617a3d473aa2bddfe068dc3a5321c518dd67313253703bfbe79582b2f0ec08f775526e0b452db3e68df65ed3398e64a0d9a69ed06927537f2642f45ce49b80854474804a6220f82cb6daeb3a87607c54f726699cd1494d44b0a937719121ba8e5bb98d406a7137d20d7f012666b6b299e7fb490e449241f0ece73e5ba3c10dfe27617c576dc973b8449f7a9)
(br 159
(pk 7 24 0x2e79af328a5522f7e8d70d1b91edd3dde35efec3fb07dfb06ef57d5008d717650ee9953d24bae6a1463524f460078f9951c92e4bc59e8712cab34df6ebd221c65d28902a171aa2945cf6ef7a94a12d283244562967)
(pk 9 29 0xddabae8f7754f248d4fb1b576f15351d1e1add14f38a6c2cea98d65b7de90a6852c29d476c4956354c9bbfe514d8374912146370d77d8a86ec277f3c59ed245283ed9e94921d9574e91fee4797c573e369442ecf0d3754e8563dae53c5199f1e350b77114adaff85f491fda75cbfb44a98acfe6b86bed4ca3c892485c1f33f7fc564b9f23db575dd6449ae7f1ae123ca61b617f9b56c4b3692a9b9de49feb12cac9fda93e9255956a6227f51dce276f284a3b74388b0f4d3f1e55a25c21dc969f086facc56664894a6a72da24ab2b27fafde4fe92ed16e2032f78d52ae2e12fa911fbede435d6a741f55bc4df61b32ce1d6dd114a10c1674fde74c775255dc4daff2ae64df6cf5b4d9eefe8f07d4ecd14c96da6243a7c89792aeed9ef11fed70d7589732670e5c205e7e3d4eb4931446a7f0bfff12816d65124a7e65731beca7ab13da449ef9a32eacdd0644d34cb3b80e514a739870779a2f80e518ff4b0876958dd491d7fd0f93e2fcc87fd59ba340ce93de6d7fadb849f0a769f6731583e26676bbc44a2fc784b4acf4f83e267f7096cce6bd3ad3)))
(br 107
(pk 0 0 0x0)
(br 84
(pk 8 30 0x19e6b82c56ffad60594eb5c96e12579909fefcb5ca8bb96c875857e497589b85dd479453f564ab694cd4e8c96ffb74a75e66bb3816e8c4be62a25d21fe95bcd2ca69329bc56672dbfe5f36b98e98b6acce7f13afea4eb0b3ce66b8698b49bc6ebc52bccca8f194bf3534e6533b690d9bb6aee8545f0b469924b84306f8851b7a559cbfa4b12b28ca87121e9991294d0f39bfe950d1b83e5f92c563bb44c46acddd60f945a5ae1a9aecdc1921db54a83ed2621ab5b39e7cc6bc9d472f)
(br 103
(pk 8 24 0x853b62e71add677c4c90bd44f13b89630b48a2dd1baa60c3566448b4648fff1478b512dba5a8ce353ba4d7c7adf6f24485cc976c6153b68dd1f8a65b56298dc1794f6e92d75c7fb1e8fb47d5b68ee2d23c6e4bb8d371f9454f0d17caa3bc06fe82f3e2aca842b3cc916b68d4a642357a6d26d3b8112c880f69f56da8c2e6bab4ca3087f94db42f4bab28cb5190e3c5febb3fb0fcda042ff3f2ee17d163c7fb246ab45b4b42f91e7)
(pk 9 38 0x1c61d01739fe438f4c4f31a1335a7f89d150ed75c2c923c42cbe53c553c2eff80b326652c0bfc4f1532585c30bea10a8b32770154dc196b127fcc86108553c2e7570a287dd187226e53b89ae29cd2e284325d6cf0e487584b70aa247a79dc4530c8a2163ff8d1469b0bea8a777cd14c5e64d76d4430be6bcf96126442980aceba69118915a1390e4953c5a4b7b8997909eee6178ee64d702da60bd355ac2b9cce2d259354d27f3234d254e65b8d4e7f13a030ecd353d3e27e605f081bb845ea6a39ae2b1e29954843b450a8bd566ad2586e2d45ae73277ddf80dfcc478aa9cca2bfe7f399a69f17c4c8fbf950967bf9873350f4db3dfd21c5a175da4fc194abac3b0d584c4842ae16917d940bed8344c5aa38096df535dff0ec962b7bbac4b24fc2c51b9cd70320b1cbc4363c53d25fca9940b3502d0861264be44d3a0aa5e45bc679e7fbec977ed25b3126489bdd19080ddbc88174e97ed317f9ea68710ee66fb6b8a7470d32b9f692e3ccce5e0dc5426d770bb6174aa9d21c34de47b4c972139996d61b73d34308c9f2f13fe6e945b575aec84d4e62f249b46d43346ace56b25bb64d735da3c3ac61e72f9926454a7bfc4b478d56b45e1bf0d69328be6fab)))))))
(br 106
(br 164
(br 60
(pk 8 26 0x178737e6f1c88a68f56f0e6398ab580c233637e97a9085ed74db4b1380c3f355ba2e1bc4dcc44b67f95da57e526aad250ab6f5f8b94d15d547908546ad203c287bf6cd7291de2ea1afdd6030aab5fc1539b133ca60f898eff32fe9d17c0d07c4dfebb2bb0d5aeb76d4e99ea61517e1e29479cd4ea2956a75d7c94aa0e1d92b4bccdf610e72f378ba9d24ff3210a889c5e227fa1e3d6eb138bf6e374cff301814fe9786bce29ebc356f0ec8507188a989cbe87ad6b7670fe2f99f142635b75d85c85bc3ed8854ae3fa997e6b9785fe616a52ad9e7341dd5210b9294cb63452267fb588ffc8a17d9eb71143ca6eabac9453b0b7422b61d85c5a5bbf8dd8380c87e9da7986356677f4a4954c5fa7)
(br 178
(pk 4 11 0x37d599d366242da6432f84d4c7e87fb3fb243)
(br 192
(pk 9 25 0x1e85f2ca9e1bc4f62f9ab4bcc356f43c6eb0cde0524b399f656e1a9133dfe29bf965ec2b0fb7f311fa84f78f036c8d46bffd9e2a5f8d715591369171ae4937b98ffbfb4c1c29bf9ba622f8685ce6d23f561124e6b70b90d9dbaf80db4f52fac25c7cc06bf0b94f0d7330c54972bbc43d0bf09dec37509865f0a95dc2a4238b2364ea75f55fac26f08e5f1fcb4c95bc787a6f6d18934792e57788e213479ea51895b890ec370992fabc4fd0cea6ff0fdb7b6afe0e1bd87076be7fb49cc2a87b694d61abed8a6b2ab4a4d8be61a98eb1cdbdaf6e8767a619460b86b15fe0bc78471f62fbf8fe97c177f838a646860eb4234aedae15fadcff528f136b76e8fb731ff9cce3530eac22b7216d4a26ec81964be6d39bfe175aca6f30ed579e838c4fb4dd05e0ec379e9ad)
(br 172
(pk 5 15 0xdd7985eb5ffad7fd866f75b3889dcfad1eb2c32b9ae265f90cffb1467b55bd463f447)
(br 182
(pk 8 36 0x5ea62f755d63ccbfb68f6d49f867628d4b25f01c9d6173599aa6e8de2180b979e83dc33dbfec51eda1785efe033742fb8a6bcbc3d1b8476eb42b111b8abc9a2c9bd25ed27e22a757e239dbdae15d990fac04e5c63deb303ec68356b57ac211eed9da9d5f8470fb84f4ff618950abf3bbabcd57fd87b1ac90d4172f399fc06374be4ec5b3b62e1d80ce6350505c9a89e70de5e2997c53eb018764d07dc2bf450d737fc4efd46189f557e1b69ec6130c7f8c3dc46aff9cc7fb355ce1efb6471c8a694d7ddb013d580714c6f76cbc2f1ad289fb42abcb25f49e3892728cb89719a59c3250c21caadf54517c3b3f41bcbc2f2b0ec4dd6033ddcc6b90d7eab44e1db2f693fc945cceab0c228c7eac2db07243)
(pk 9 27 0x14a98a4bf0de229bd8be29ad8567b3ac9a6e79ea3db4ae1ed58f64429bda5a19aa0302ae202ffabc4347eebe57542813d7df5559afca7ea74471bf21aa159c5ea32bf6cf66715acded279f967b6bf70bdbc4ff14ffe733fe531a85dc2faa93d1279ea32395de267df8fd24f6c3b90a1e86a1767ebed73c4c3238c2017eaedd586f0b8d59f867b41cae1ed5bc4265fa182ff6c0c5355a55783ac9df6d86429a7b225b772bbc5f51257e84ec6e170ff21a2705d7f5a73598a779e49cbe730ba0e316f178f57f0bfe3af85fa757b9ddd0744fc5f6eafc3925e3df507261a25f50f45c85f5111ab3c373f9eef14a1de7868f0e4fecf598972850479a67648c95706e51bc5b686ad1d6172b5cc53ff6d1fec29b2b0a995a5f06b6a3095a0790c90d4344e30df53d4d41c846aeb709af67afdd50edff41c84e61e9a992f15ad9c648e45317dc2bf7f16ca33fe44a1ab8a4fd2276df518137fcf5bde23f56135493fb5badb489cc9abe7))))))
(br 74
(br 119
(pk 9 27 0x9a0d61799fce98a20d5c5b55d7e99a6f60f9d3ab618ff1eeb0dd4ef6c7f9fa479fed19920e7a479fe031f618462530b0a6242a758622b7738f575e7cbaece311a87af4c273ae4962701950a9851ed103f1532a2179ea6c83bf85e0ed88ad1e0f90767e93a6cfe8a172aefb33ccf176986174c1d08cf34fa63d4da2a430bd9e98484a859f631449529f8777bd4ab9e4de69907a4d5e9a24c79d68f179fdfe42c3076ce05c9cfb98be5583e4ea4f2f930f5a67567ae2833533e69d65e41f3a678e4263492077d6e67fb6a0af3c5e67bb30caf39f993508ab262e17c439a95e5579b6a490dce62f0e4ff7f0a35607d9c856ef3679b51efb4a9fe2f9f03d83a5509d356e9b0bb9d4190a28bd3e7bbeadeee439fe9435339291ff9d30aad1692f95f5647b7dcf956ff61a75c444ec2e06af53a79e5f3d975d86df73e4a9133f48675fe871a24c15e78774eb920fa551e67691a19c46bd53ef75dac26755b993e1a7f954221f4a74c959b8693fa4ce8f39a5524699254e85d3e3f430e90cb8913fc49731468455aea347cf86b376fb2569110312c1ed)
(br 121
(pk 7 27 0x2ce835579ba75f6a0e2a540f96f06f733f596fdb2688634ed75aad2b853482b2c896d4be2575a0e7cff4c976844b4ebccad151e98c2e5dbac9aa756b345ab70a557e726b444ab448ff7a8e64bf8f3ac460c2e452ff3d4ecfa98eb6d4f90e9b02b92a647d3de66773)
(br 143
(pk 0 0 0x0)
(br 171
(pk 5 11 0x1e651f329ae2171a79cc84d327fd5957c2a7417836d)
(pk 9 30 0xa7b439614c69511085a777d339f872da83e27da7d67f975c88dbd34f8729b262ebd5d69d72a73ffb84ab2ad715353b34ffa6a2469f7428599264ae265e05db6694e3c061cd3e998cc9a7534e6951788b0a1cab7fe9253af6708a84fc1a50e43509cb6edab42e4c8958bae3c8f950bdfcffbaacf3ff63541c2e955f90921c50963eec421a1cb44edb10a9fc388a34aae2f6730bc7b9f3ff061a0d6327dd4bfeb125af4fd5892e641909cc2e7b1d844f67375816540ed24d4992560c4512d37084f8ba4912b7453fb3cb6224ae14a9219cc9dac29925765790eb5a13a66fcc4126fcfe62c2ffd4f2ed588b85863aed71e75cd1fdba3fb0cf6844b07419cc2a1a06197d67b55895d77634cea349afee11565eff93b59ff0ed3ae74f92ad4fbad851177507a742a53acf0aa99e85e3ad4f3d3683876679d3a767c53ad6d4d7f413bf29a6bfbee3f50662ce7b898e61c9bacf339d7ff832896c43e18355e2bcb66eb18e64fb1cc8344dfe13a7e9ffb89075a4a9a33e0c94ff4d9509d3ae127cc60d2f2513a0d7f9a675a9ae2267553d148894c673076e48d53c625c215f6bbf345fe2ed32feb1bea837badd9de4cedd6d79fd96bf534d8ff3)))))
(br 54
(br 224
(pk 8 27 0xdab3b3845e2e73ffc39cd672c9cded56264fed32630617c53d8436be3da892eab19d5fc8b776fca9d567fb01799f26a798a8be1ab98179944e559ff17e0d1e7b614cfd30dee153adaadda2e70a8be1a67993fdff25c7130f219613fc7b8f5d27cebab3aeee61438f3fe85c4fc1d939e6937a67f59d567f53f6b26ccafeb49a288a3cecea75c21a4db599afc3c2140307e2e5b2242cc59fe74d53c184c97b21974d345b22f8d42e83b0d5c8356f4c9f614ae1ac324b6a171679d6b3b7ff93e350ed2a8a10a750fc1f70a1ea74d31e85dff0aa0f7e28a2bd910925d8353a4ed12dba6dab7db0c153d8d30d44b0d5a9d14784ae0cea2ff55bd46b228bcd67b733a4d15384d3db47a6985475f63)
(br 160
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 194
(br 193
(pk 8 26 0x3fe9aeb8af73f8761169b3d763edc2f337534b09a8bbb98debb3fcf3ff8896c2fd3833785d8542768bace6698761f1a9249be68794daf0e25e1faa256df85e9f2eeff96c457e351f65170bced61fc5f0707107d60fb854eb0db5585d34d3ff7ea7ab934bec867b87fa98ff9fcf20ffe9b3dcd47fa127dbc3b1fea28384e9894dcce997c44e51c866434f89d5aeb59ceb0bce635071a74e8be2a3534f9d61e8db217aaccedf6ae759ba3d1796d072c2ff3ad2e21ad39fc19d6da868fecaf90cf3e12557e8a7fb854e95f3b0f7ca9)
(pk 9 32 0xb0a7cb7ac5ec435e99fc84a6cb39fac3065b1be9d3ff86e1149565aeb4191cab157ff2d5adc38506a5c427e81a5b322ec5b997bbadd35ef064b92406426e8be3f58764f27a79f9253ae0355d6937219e49bd38f0b34349c5a55019bb83b3556e42952aa2779478f45c1a8c0b7ae0c2d34d3f764bab43970b0caa52c866ee3d731243994cb5ba2f9067ab24b8a45287c30870b95d7ee14d53a3d3d45f3778380d1eba29e6fab5117e792f49cd52eb218dee683a7c5f2d15c6b350d5a51672ece48fd229beadc22d5f847573770b3a871462754f377e9a3c7b7f613e35487e5a14d539b9acc2ed7d27255757f6a19455a39bfead2985cae5b5ad082e62511486caa29067f639c796c8353d072b87775c6f032acb6529553ac3448a50653d12c97c8f674382f3129f5872a7456d5b6a7f0d59f0cdac79612f96c2fb211d518a8f2c39b745c39f4cce3b20d1e179f16c0dabc36d5ff5ad4e99d09ff41c1fddffa1fe2f6758534674fa99299f9d95a3927cf41a471bc45b24233abcf81f69ba61dc18eb9f3390904edf6c2a9d34c5f11dc2c36d49253ff8a6ff9a86799bf087ff07164bca68380fc55fcf8b91))
(pk 9 28 0x9add4793eb7831ba7e95ae65dc6e9f6838870dc319d5a591ae113b146f23f72195a0f5cdbadf60e7363f0d071791c9710855a3323987e1accb390c4285e152cc525d86f31657497521ee4356bfc1cd4e99d418dd597a92e3ed75bec5a990fdf289cc307c498368aedc241855fe293ecf2b72f0befec20dd59e5d019cc30b6aa7436ca1c3d3f4218e75a4ba0f308dd149ecb7a617c5e68c541d3ef217fdc8a4863f07e3ba182f3fb3d4f250a86a6b6a28ecbddcb31ec8610c73f374c4fd9670aefd5c178ff9f1be0e1a2f9cfe0c946a7f68a86a77983e98432c87c7e89f833d0b5124191c95e16154e84737ba6eb9a79e1b6a16a0d3ece41bcd5cedac8554e95be667b72dd434bafffe02be42dc5fe47f145a374be41a2707ea1aed96430835db2472663c7eb0c33caf4c83ad2b4764433a0c8b3221c545e3525caf9d9d6a748e4ce14679f0bfaf1e45fe6a452834232d4a3c1d7758be59732167cd07e5d6fb15a6cdd4d4aa7daf82b1e592d2267653ff11e4732d06ce0d4d524517c89db10a57054cfc9b08a7572979085089edf82f832c8b664977b53)))))
(br 102
(pk 8 32 0x148b87aa63fee20bc5ccede3791c133394cfb48545fb290a27ca635708e3fd49c0be38924fe276576daa0e0f9aec47f439af3ebf6d4dd4ab85070a8feda41f31294d168ce7b6b17113ece7f5c6c8e2c861c8df342d8f1326fb27fae3db70b6a0b577651eda9feb891c374a61ca7c713fb2cdac3fca6155fb844d1e10f5f76db517cf1dbb2b88bca47a263f85dbc3d1d88e340fa517153ab0f52e559336b0e8ffeda6826dee484fba8aa789d0a9a62f8725255d3a0b771ffe7f1eed99ec2a9e6f5c4f417b598a68deed8d1c47f94d2efaf4c5ffa8d90dd35955b1956bf0c3dc7681e8985c6baf8a143087b7e3899fdb2e2972cdac3d3792e470850f6acb8a8838ed49c95740e2926f17d9e5c54d3e076e31ee11bca3564a636d07db5b59abce683)
(br 194
(br 44
(br 107
(pk 7 20 0x2b6994df50d725097f145dbfb22abc5a53a6a453f61ab22139bfd4ea1f614785bb2352f94e8ec7f34ed66d8394e975f7d9ae3f47b6aedd3a75ce88eaf0c25d79fbba2eeac9956ae44ab6fc5747b7dd92e2c48fb5cf8f24a9eacab6edff7f473b586a69797e83f08269a532f13a1ae1f3)
(pk 9 29 0xa79e39817bb06cd65e7a6c1afe2bfea17e65ef64547e46d0b8d42132c39e42da924e67a2865f6790a9dab2ca9d4d32d9c846ee22df77e1af6136cd210b9cd71133f9a87329d579fe515911bf2af69b50e559a988aa345f698a751edf77e4399c3d23c4db6cb3735d86ab015a66722e59ee9655c35da64e8a761cf1affd2c89b6a3cbf3e0ff6bab514937e2b97c7669a6c3b3f95e264dcf3145774ab2fee26bcf9355d5b4eb9d3fc55f4cbf3d0e55a7fa698dd9cc44976184cbee10dff847bead13d5367f709feffa1f3c671a699cd1537ccb25913775145a5356bfa578f66e9a623dca65b50d27f9e275a2490fdfd5d72aa2ab5af39f99d52fbfe1a5e10e3db2b0a64fe5fc7965cc6b886feacdb142fb4ca79796489566721c8492e755a84e238727f8a6d739ac8892e2f61b87fe0bf6135f7ee13fd9e5fc790888be6937cc36549a5735c7ab88985dff3f8be0e35e67732a30be7c8aff19d0ead2c958d4bf9a799bb9e72a4f917090a0f6b))
(br 24
(pk 9 24 0x9223c176f2f11f1469fd1b86a56b70dfe7349a7ae639a115c8844ff9f03f1ef33746ebf8dd73832bcae5dae2dea7bcd9ba4fe0c35d52b9785e17ae2f3839b650717c9f399fcb61697bfa352c9bcb6354542220d10aea4f711ccb6a78d7cc97269fe1d8f56edab9fffd4e88f1a1735c7aa7bfe95134fa98a7bec4786fb28f29cfc18be13a1b85269a8768391ee7613ccdeb7793fc1b9e4fc78356f2f2ec767fc8a1e839085ee67b8bc2f67ad8573ec864fae9af9a17edce63fd085f32d4c6d927d1edf6f30d7fed6ce3fdfd2648a0ebb17caf2b94f5353a3f5286fc305d656b26b0bcd072effe1ff9526b72387a3574c85074f977b924935de7eff2cf93a6bb8f30ca66badcfd14e9d03aee486cd07489171f3fb28f2e2a65df98b27b27e47d84448d14286125c43fd832b85856e351f4c47df641a552294199bdda3c8f09ae25d5909cdc329a0e951a61913cfca14984348e74c6106bca0e4fce9ae3bec0d47e7e83b08a32b92ed)
(br 107
(pk 7 28 0x33b5bb7da0e3d1ff41e0cd50f3ff588e2fa7cce1ce0c5f33b21a486804ea2e7473b0afc74e0c945f4fb219a6e757e516b8370a2afa68341cb6ad2bd6149fed1d6eeab4afff924dd615e7eda99d610d17d072af6d3a2c2345c585b5ff53b8667531ff8335c3a512985c93fda49fb0c6bfcda6da7434fd26baddd614b6da99d4eb7d9afc9f8a634d12d2bc832395bb45f1fb64ad4eb8a67ac3e1)
(pk 9 31 0x1d30a7d3225922ca95b787c95f36bc94921d97ac2114279fcca4fccecd474c88bd64393fd4c17f586ed49f1abdcfe93f8384afbb8ac061acd5a90fd66aa7c3b1f6b767a4fc2f2d733fe3791248b839e1830a1bbbc3968cc2f36d4445f5fdac2bfad0c60c5bd6bd460fa68b792952257eba3ae0cce274ba1abf70907676844f5872984ba275c2b2ad285127218834c2ab30dedc8450a8aa183e9a9916b6872471e69f346754507de7eff19f8530acb218727e87fa7c8702bcc34f53117d9c4ea556b0b9fd155e2546f3fed3e9b0a677088e7f85a948afedbd64a942ab4ff8fb9f3fee4a9a9e70c9f85aaf0d76deb3f41bdae44927ac7ead683ab45665b3fc721a2f8ff4d250ed36628a2fa0e6f0d2dd8449253dab04a41c3e9f093d373b7e2e946a78de0a41c9d33ffc4709db08fd6dab56bcd65334e8a653a7acddb55b85d3ec867f87f94345e98e67b5695116f1cdc9288ddcff7ffbaa78a7c22139259bd594c6bcfd64cf2db7d8d451a0e1d8bd6e517fcf566e9f53a1ebfe516f74db59c3dad0e75732f3c3))))
(br 204
(br 34
(pk 8 25 0x8eb25f8c52a316b9241c8f7ad4c2ecec2fd92d164b7cfc9a21467cd0287fdfb5cc45fe9967b65fa6b485cff59524a5967b49fc3f6764a349955a98a77ece7507c3b2d9fd153e69805aba7494a43ae9fd45facbcfc0aa67f4576cd3250b9574ef914c9aa74c7567f34ca784e9a6a545f53cab6707c3445c2f3f59da1245f2599267cac932dd0dc50a5d64374db5e7e7e8abcf19e7ca45f1798928fd0d0b43fff0517fda4c65293f70f59eb31e8721afad5bcfed633c35d732b5a4ea7bca54f21aa7badff39f4c7f9fa2d732921c8443e8a274277354eb84a750e4a5df3)
(br 159
(pk 8 25 0x37cdc287249310d6ac44b66bfe627c6a3d677fa29fced87e6ea6924ff1e47dacc1f944c48d710a1bae6625a2566bcffe176de4da53e49117fc5df535ea6570b492156887a94d9d6b085511a6d73b72a5dabbfe168d5ff0e842bea579a559edf8567a8c214921b27e950ba2810aa33e7fb25da3c4fbbb76f311ca68f5c4995c95b2ff976d71fafa85ab23d5fcd25d488f9f3aa298956297f9307364970ebfe599a4f912b87fc7f98a49b561aa63ddc44cb2d990e4f3fb8965ddd0f35f4f8e92e4fd598bfe5d9ab3f9)
(pk 9 33 0x1b51e20ed796a2a9e1dbeae17f2b96cce01dffefc56fa83f8be4472e8ff86579f23c74dccf33e4fdc47ed594ea995c4770a90fd8768b3e5b0a356532e8d414c673b089ff2e1b586d9acd22b218724b89c7eabf7fdee3f6c971f313fe4e679bb4c95d35c2228f3fc55f91ab0f68db4eab511d33a268ae9e6d602a2d398de6b25c556a64ca8b4c79acf9658ab52f3597f153cc6f736d4f379952a30574535f51580abb9a6b08ffb4ce346f4f94f48de5f039c543ceaa7532acd69028762c8d2f9fcd741d3e4dda266993e5dee20af927cfe691759155a64797dbc52da510ec34e6bb33a9c2e5b298ff074f857fe16244d073f9db8f690a88dac0d8be6c4a791f4e8bee7489439d5b53fddd13a3f514394a9fce61553df553b6443f6cb2a79370810ec8bfb4faa5d865851e1d898d33b0bbcfcaebf47a0f34bf4d29d9f31bb756157d3086edb0ae74ff6d42a7359bfff8ff399fd4f5c5613b71e2f8e7b493d9c8f6df3f7b8d7eacf467d2338b67cc35588527d33f56f04d4e94eaca210c7ea9ec315a285bbad669917c977754ed34215f576caee10d1159698b273453fcca6a3cd37d6d61eade5461dbdc6ad26984e7c1aa699f3cf)))
(pk 0 0 0x0)))))))
(br 102
(br 109
(br 117
(pk 5 14 0xe63f0a96c3f935223a54bc357aae22581596790a9d6d)
(br 159
(pk 9 23 0x273e1e9375213b2950f6ad472594c02c61858dd5111e9541f258c66b8432a8b472524f9d524308ce2a3183bea9463393ea4d4ea8543bc281f8a29b5c75c25a91573ddd615148e33d5c7a678598c1f07296146355524821ba87be21dc6123ed66791c1854828faa491aa8e2b4ec9b33985ea8765de454f94876c627d9d2463248e9dd248a32a144319cd557ef14f3a3267547169ac92c2a35c3e6761522118a3199d717242a1c476261266a4fdac942bbdf3ae24933f63b84d8d49a2152aad6cf3552731b7da286ea38d56e35c0bf86bf54568a2258c263b18da3087cf0abd43d27610c8a475adee491ae14ef18c3751caf1ea1bb7d969ba2acd8fd8b91e39fa911c16a79fb8a1372d289fb1d8c6ea9ae390762258c87c2961cea8ecf55ad3ece3de4c947f0ba6cdd34c3b52f135ad430b163cf753c96ce34ddde7f07cd1b591e940f99c69dad54922ed1e4aa6572488e29c2707ca7c511bae251ce7c7609bdd74bdd2e234fa60b0e4b61dbba9d70c2e74920f92dae32da69b20ebbcfedf60b0edee0e24ec674b33e288ac9399)
(br 82
(pk 8 22 0x33ad62652170e5beca7cf92c4b493fa6c6fbf1133f9258ce61353b4727e3c9f1aa2921b459c98dfe29838a4d3789371e88ea3a529d796d25259fe83a7d092a22e7b4d9c89d94fc96755088e633c43e4a2bd4b7d992a629a8ecf672df60f92a0e9b325e2ee8a93e74d4b3ca76d6512287d4f42714e64df67f9a8533f1e6791cdf7dd148d4c499e8aa7929cfcff2890974928f4dc534a94b98e6dd1fc6a2a47ed0160fef)
(br 103
(pk 7 20 0xcfdaf4785deeeaa3cf57253651a9e578850e2a630892c3f0b83eb0e87a3e7c67cff749f521d896920a8a524c6fe21838276af47ba307cdd6142b6b08e0b351328fb5908fb09e1564a60b2b889bad3)
(pk 9 24 0x1ae754eac59f248463c4c8f24a91afb4ce2bc7a3ec44c90b8ec6b83b0e4ce8786113b13af1113267ca5a6229e9a8a5544927e67dc9f0433db584ebcf8d77f53b64aa1d89ba6a7d3ada9544d7673708e71ef16895da674cc6993fdeece4aac2a6ce6ce4fa9fb4649858f1ba53e3de2872b9d55b43c4e89d9d31a6b68f210c27bcf9559c050f5ae670190b0ad163264d713a573fd85b673fb84f5019ae6d557925c51fb54c571a6db4f13ad12ab3951de2e14d8991164c6170ddd39f3fc44aa9b377ba3a6d327d9c442e733fdb4d48a9f3fd1ee168daf3c05c512afe3b99c57d907c4596a615f67dc534b4d949246a1d8a893aca89542a47264ed886491fe086b649f7a3c1450f3e3b9088723f467547229570aa5b44daccdd10e2a7bc610f488a6154f924392747bc3b42c631ad64ec67cf9c267cca991f4e8cfee7f2a8b51567322a1d924a76d60dc92a4439c96b636480eba7c5a4ce7854536e89df78e253a49f109d13e23673c3bda36b4cc6026bbec8a5307)))))
(br 119
(br 103
(pk 9 26 0x3f85da2997f9d4c43b5526fb83bc2862aa0a459f1943b33a5e22bead790f438b955fd0edea4fb6aa7bc4964492258fb031fe9d7093e1f62e7f8ef113a9ffb6880d4e98e79af455d7328cba268954760d25911ea9fcf2483f0370a9dd2112582ea50867b855e1f6d7bfdb527cef27c88bc092c6534e7b110fbcbe249342ec68e1e951842ba3288616fb18c6e0dd55e226f67492a38fb7080c8596dd0873fd7649708f445343131e1468965ff14191223a644b9fe427ecfe1b8a22f1fd8977b198530b0f214dc6fb52e4f460d9a3fd352427575c16529a6a07fdb71974a24718b6a0ecbd352c4b83f78c6c2a554e86129e5188e4b9ef4dc8929d00dd46e6934b1bfc030ec852c21cf51752c9154375b8777b1997d40334fd5d463766166b841d9fc984c6a95314c244c18161848e78a569d1929625c895204d224bf8bea768f073488a9d25a55767fa7c0684e4b8d0a9757a6ed)
(br 97
(pk 8 23 0x23d89fd4ea6a3c968a6999fa447019543ed08922e3509c8a6a9f05f261f6fe8f2adde9d0192da4d24b0185cc50a1395e187479ccfedf73e9bd18a345086a792e991dcd895c40711d75dbed1e5d757b85a756029ea35c30f3e8f0adcc45ba8eaf389fd457f23dfe3fb3e1e55b3f49a5177d87ab4d8a1c238a397c0a7f6e85c85e490c0666ed76727be7caf42727e3d778af5592e7f6720b4d211fc09cdbec30e248869d72101a7c51ba31dfc4df6f174d2aa74aaf2626fb2f86a6c793b27ccf8f3749fdf65551c5f2253a43d2afe239cc779080d09c2e3565)
(pk 8 28 0x1b54d7f6fb1698c3b3390e9b34c5e17a920f4e82e85159e510e94e8cfa776a6d59e5e6d50e0320e84554929d2f9359457f0a8e6a248bc73f52e6374e62fb2214b213a0e491785cfb0a5a5653483a490a2bfbfcf7678bca59bac85c968a738f30a0b13b4db85db25a3db518dcfc7a3dee6920de9d33a0c1b3221d07248f4cecf47b1125a636bef353a32f896f5189db7d8428974dc1749124d47f17b98e20bdea33a434da0dc27f9b5cf13b23d74891472f1a05ece9b2b6585c6a7f41a65d1b2925bec0893c218acc0874e6cf6fb042a892e7fa2b44724c41d245f17a2a0c888f699fd6e678dc6a47b14eb8fb06e35ee94fd850cf64674b224a9eaa54e83885e2ecf213e1417624b2619d7f806df69247a9dab08a19f)))
(br 117
(pk 9 31 0x4d44c63b52413b0a43a8ef70aa659eb8b6ae14aa0c53654e893341f16a3498baa690baa331a6dfd0eb84caeb5a0c9b86ea742f7886e9b25caf7971a5beaa3adc760ab9364a74171dbf82fb74c9fec359acf4a1ba3b0b50ec75659e35cec11c5e5d3decedeedd7f0bb3d6ece42d68ef109cd25b982ad2620bc2a96cb3cfe2b1f65f0fe94cf9a9234a2ee85aa5d199fdb6d41f06cc8392fadc8e28d0633a577882fb1290bb3cf528936556e941db3b4b0499a52471e8ce8be4b79b8978134952ff1fe9d0352b13239aae34d815309749506b7d225b5c061aa512f66e4b4cb981098a76ae167633a6bb3d564b4db480c1f16aa747f2fad89a4717ce4a50ed08d269188974b6b8778530af53aa9d5d87a92cb7d3da877b9f8fec29f61af0fab33cb76e2397c546578af2387617dfc371353a3ef44d2a78fb135953a9203164be5b42174271aed)
(br 82
(pk 6 21 0x41cc48c6fea78541f210ecbb69a7c57a2528af526925ca44dd45dd19e9bcd2669d10b4fdeb887151caf3fd1ecf1a8c4bc6eb192cea7be2854c94a0f9368e24cf872250321cd7170fb73)
(br 164
(pk 8 21 0xbeaa4c1f243098b890d2e6ee76939744284c472d33b6a14ceedc26cfd78044c2d512038b472085e32b82c5307c92309c6518d70eef78d1111f6d910e0c22ea46a17988999d854636b578262edd02cbaa65ae4e44b7514f50182f273fa0e1dfbc0dec9693459226d6573746db86ed941c2ea7e0b81c3d0592e470163d11c3b16ba657788dc883b85cff1534c070129a3c9848e570ede2e9a0fc67bc3768420548d52843)
(br 44
(pk 9 27 0x13249169bad17bcc92f0bd885ee6151fe157f4d13a4aa10185f57b14f85894925c7772d2eb395bb8c4e847df6266482f6b9156c3fb8f0be6b8c9a4cba054c6bae2518238168b3934dfd3a8cec5ef0d39909aefaad6871d57f8556b01847439ae35c6bba0a77534bb7b80c89d373205bedef2865dabd444c3a11f8c996e8475d0d71365cce72a6b7689375f9e2667cd37bc1d7724a7e28d7109a3d85312490814d0c21cba3f2135c4fe71e1428c064e857b5e7d6e13a2e21c8e493de9f42375cf6d907a675ba7dd18a34d1353c96b8b8c39b2521791c53648990861aeeba30a9929aa792c4cae1cd9f2b3acf22351712e3324b9fce6b59a3c5e13a4737ddd465de4fcd93ec9b21c847085043993fad611d92046bad62754f4d25b69127cd4b5b7d8b524a42749876c4c10a97536fb217544bed32453b8d92494a0e1d8552a1c88e34679dc21b45d30e49de76f1)
(br 111
(br 174
(pk 8 23 0x79679dd33c5e448f1a9464958940cb62383f6735f4782e92a44908f32aa9a0fec699f9dbb67fecce8f34c922a9eaa4993ed706a6ae2879d4d312dacb599d01a9d35c3e6786ab94f35f688f192c4569a1aa773ccf5533c989767155b60f9bed3eb66b97c1757b2c5a979aa6ba6d436fb12f9692d8eee1b96975c60321fee69b6bf85e4383e5d0d67b994e8be5125d35b4b626df6239a45eaa17cd23629145e174a2aa6e318638534c69cf88f3217afb018d753f0b66b8c06ccabc065d4dcec3d66ed1a62f4a2d93cf0bc69e7a680d4e927ea09b398a906d8ad9f3c63359d9322f264a1787c922a9fdaeda0316f7dfba98f3432e8443edf635d44c64b835dd11ca5242491da037ba1)
(pk 9 24 0x6bc2210c5ae139ffdb3b64b8d39f872cee6417c6ed13a25cba4721c25a51b73b6e8952e10fb63c4a25da4494603eaf4c2676dd1dddd112519bec430eb96b338973c979910e4c2f90e21d9c215b534a48e11c2c05886da086e7eb892e3417dd50c3a9a0f441ad721c57cf82dfe26792450f8959f3e252d19c8e6893a264eb8597894da8a88eda259f2935d27de21c10b324f9a642949910c92d78a6dd059fe7a33dba375293ae495318d126bd2188715187d9e676765e178cef59f264f4718438f0379215b975c73e0f9549bbdce607c548a29aa9799d8d27c99239e1e88b8de45199e973fd89a7fa9e1a676d57107d4c675ba294d018690bf8f2a65a81d736bc93936b29f3e47906c5325f1362f897cfe48d35e11034b33d0e18addb5e4863143ae9f42946e05ee3991e9746d50b3c2f91cfe3d17a50692c5a920c2ce11dfe3747859d1930bcdb8b508611677bec2fae845d1bb6a2e305e72c90bce7eb3aa19a6150e485e411c2eaf6780c871ddb54c16abf3b2667cd42a6d308a341ae2df65ac7f8786825e1e34ce08735ee52a6216b9326b97c4fb92ce73b648e3cec366c2a2a3299799daef058dd169459e473680c52473933e2f274239bec376946d6683f799e4c9f0d793d5b))
(pk 8 28 0x5bdf6d17b954c5a6a74347d9ba8f67b49fe5283975cd2995dbdd45ee221dadd898d85259d410b1428c2332ff478a235e8c5c0bb497a3deea7bf86e9375bbeaf73a8ba3d761d9fd4f0f893d53ba1bec5d2575e640aa78d506a751f3e318d58553a4b7b9883e076af9f33a22b4aa98f442d5d8fe5e55188d28948770891332672c949c5192fa469288c2ce52741e88e99d3187492e1ba7df5688749bfbc02f7efb1ba2d3d27c4430b4b50a085b70bc51f470727c4fc1c2e5e35155fe25c3e17e8b49d3a77c4d22f014fa2e78968f41cc4c60131e91a81a50fb0082e7bca544b3a043b839ba017f77576031a99e374512da634c6384e7da500ada10af289a7de178dc17e8c23e20b87c06942f25c21872958f12d3a2a73))))))))
(br 100
(br 109
(br 117
(pk 7 22 0x49157ba6c30807b617b190ebb53a90e59e591ea0492bb76c2f1526e1ab1b6ae109b876029ace63cf26bfb69d48f4cae2e7e66797f9b9dc6a3add4e0217427709fd565707d37ba294a2138554f582a859ba9d)
(br 107
(pk 9 25 0x6e3dfd60877635cceed9a8cf5a56a566ea89d95ab24bc6b8c23de38b922766730e0afd1fbdc62d37536530a9fc5e947be7c2af35c4969b3de6725ae25e921797143c780dc7fef5c58c04357c7b9d309e83569a3c5b4e93a49abb64d8d5928784286e7f0fecb55a53f7821c79efb3a438af4e5c58c0589c6ddd7129a4f085f79efed90e25f598d89ccec0b38acee431eefb0bd89c5a80a9c85ce185072531925719a3dfbec7f9f24a692d072995e5b39ed1ba8f01a7434cff37d87e352f51db430e0a37efbc2db4e9d0bdb54c639f1ef1a97c1cf7c9c57224927f89b8b7ba16d3a68e6e4c28756893470986874e9e85a03baadaa3b374a90e3d6b8efd2b455bbaa93b42ab4ac48fc9f4b1ff771e739c921bbd1817de37ea9d2de0ea75d1ddf7b6ee951e96c2f2b3585ce89da8e0aa7e9d08622793810fdea74872598d121eb50a17f6c69d39614ab8abc838c924a8e83b74339a979ffd61afef2ea9d618fab)
(br 97
(pk 7 27 0x9f0756b3eb13b0b59cb6a6c28ae84451f9e298c26987667f98b253cf24f46a74ea21dd7ce350a79ee610feb10cd38a6fb2bffc26f5a4fd3ea66d5a6e15db9243b9d1a6af2d9363dd1a2bfe34d2467a76ac539259bb3a3fb633d4dff0b1efbed34852d07)
(br 87
(pk 8 22 0x16243b15e039ea38c9e3289efb979ba9b2d8ea4b1751d6e21f8db62bc3d1785d9d0bcd79f3ddd29c7d19ef4d5accc951ead4e7fcce4b53a7d747bba697c1c2f150f4ba6488f389beeea768a8622631fd86ee70aefb1ff0864dab4f92809fde2763d073470133de67f51d3eba125749bf395a8ce2af1b9ddc2eeaa4f719aa5110eba4931b44bb9fd8d131fbf7da9cb457887a3821865d616b18bb56493de94487becf31b85e9b947e714710c04e7f727)
(pk 8 29 0x31a7d325513a959d7299fb318726fb2ed433d4ba985cf3aea259ea93e536c493f9b9eefee9bcf538d4424ca9cd0ec920b428fbc72276e48884ee642777d9d7769b0bd650e9b9e0b67c3b72530a679c3ff302dbee9d0bc5310cf76ba5884fef593adfea73aeeb9650bddd85399d6a69b73a1c9254e8f7b64f85e13beff334c453484e63d29a9dff8eb53a63584626688a6bff0b9ce84671d85bcd6980c7aa751d379e17ba9ffcdccddeefe1a6cecf2bbdc2f3e66ea753e9417cd7312bfc2fee863f7a9d5306bd63758c6369a65475396dae53a2bcaad377469b5c96ec1727c1bbcf4e9affdd61ab99518d30529dcf19d37aa7fe9ca6ba2496d4e964de1ab1356e8a5f070a237df9fbd6e3d55b3a8e5d719a33a9e6df6224cdb9740aa626e439fe75350ba9d14fe17a515)))))
(br 117
(br 143
(pk 7 22 0x61bdf4a9d53e8944370e924d228e1cd057876e6d7fe3c7f4c81964c3b7256680b2c71bd6c268e93ff3c76d5e8f0dcbb9b60361b443a512c39eb309c8f9b3dee701312bcb7f750cea1d814058f1fd6f4ead802b6f70f8b332a38a862f55bbdd36f7924ea7fa56ecb89785e02a38767f0a8b4cdd5ca2ed8c7fe94dad27a9776592a1)
(br 153
(pk 8 24 0x1329b2ab2cf3750a8d4ce6bbfa52dab083e1716ef30abf8dedad72ee67951fde6564ae6e12e3ed868f0eca5ff5bbf930a5fd082e37cd82e2b75299a0aca596dae4b7bafdc3fef37b854aedd2e2f3299a3aa17f23c084e8eb72ef644c99e6bb744db227ee374545c5ba843b7f2ee4d3ec2bb751d88de3f9e635cf017b856646fc861685527ee6ecd2542737de01cdc67f9b9cdef766e517bc7f811ae6bc93cc9a4d48068e4d18cc8b815c4f6e13728a8f34f331b92ff6886eb24dc318fde0eba4fca8c190ee612f)
(pk 9 31 0xffe6d2f707c2e3cc041a75296fb35cac0e524976798c045c1fbb2db21b49fc0fc726a8c3a8e510725a15a6e5773a79c7cd00554cf551695ddb6d4a52a6eb0fccaca2154a3e6c6418650f21cf31512e0ca6dcfa25b0ac76547c90924ccff32b9ae756d41f4796da4fee4a6fbc63061cf74bb3e6bb64c308568729693f6dab921db79569abb2ec543b4a5e1ef339300f98a25af5194344e13630a8ff072024ac7db5c4bc2f378b45acaa9d7585f89c17fbf4964b22a1d8d256bb2fd510bc74abd115f8c971fe9c3fb020e8ff64a2d1e7129680c9585cde49e04263aa741f585c6a76d8046e1447ec6af6d991fc9ae705553b319a04fe1d9ae565da518b79a3a42e19d5b0af3a8d89d5a9abfb3f664aacdced26f6e9c915fef7383e5db4810aca97a8e0ad34d72bab5272ed2e64bb6ffb0c52c672654bcc36f51dcea726e8badb5611b8a69d134a4c4bcbbb84b67f4aa9d6937cd82d15c0335fe375bc7ff3854bdea30bd71ed8ff1718953adb326a690ba6c3b5d0e72b01cdd7ff6ce2cf064371464f0a9782ba42fa39a575329bb730ca38942fef6e99c35760fa1)))
(br 111
(br 107
(pk 8 23 0x12e4ae437bdd7becd79f2e95e69b44aa35dcc7f6e8fe319f6d12ebb98d760210d4e50cbb25f380a9c4baedee6efbf7d8c48a105fdf6739a3ae7c5f1bee7d0e0a25c4befb1870ad0e5b754c6a70ba10bae2eb06404af51c451eda8144cde05c929b33b7dadf0c4cd702cf84dfc9a5f1fcb589e88905befdf605398e6836ea3c04afed82efee8507a4bb22a5814fed2587acaf151ae392dd7bd14493d171ba5741a98a6370d7ea959cfdfd758af2d854ff7bd1e6e817fe29aa8ffd11ff957f14dd52f9ff31cd1354d9c30e2ed35218b932f)
(br 77
(pk 9 26 0x108449867a0c8446e036e99286b62d7bc998f627f82a4bb4abc7994d4e2b34dce737bbb12de65365bc9ca22d0556c0fffc0a43b74426edd92a29e76d2276dacdc9527536d790e6f2667c676a684da4fa1d5cb08a8438eb4afbbc84be1e80909fe0cc188717c2a3d114ca0edc75cc90a9d1eeab6ada05abc3dbb39c9d747ee29b3734c4ea7ca3dba6d77e79e36b98ebb894733cb5ef552880a3ccf5b5337bfe3d43f2f9b55de73402e71fe564933ec2ff9ba215179a1e0310ecf5da645bffa3c3fb233e7bcb47462d0b79f3dd576d4ccf2da6c992faa85a5713a1913f90d4e494c9baf7fb8049d8edd0cf46e9095c7a4bbb62fe914c577d99e4d2d88e79445a73f4d96dd6d24bf3319779584d7a93747cf6a0b7cdceb71eb7d9eacfc15f5aecd897240a7ec446742a9b3acbec45bff85626870090e0bea9d7ef35c0cadd32f79d6bbdd50f9a2020ca6c373496a55473cedc3d4b8a2025b3f62f861064a8c16f78f5364e9377d99da55ba3ae6a6ce65b5bb10be1f1b6b7155d85a17d8aedae4d5db1a991ef7a6524b71897cb7cf9f2f)
(br 161
(pk 7 22 0x5d8f462baa717d674ea14cfeb15d2992c8651edd060e332df6424c201e4320d4ea297f607fa325ca9ff10cd1996fb6486eef3bb0975da39d6c40a274aaf329b0c9bf25961d71adc04e4b8e4e19fd8c21e976194cabc6e4cfbc5750c970c24dddb7468969)
(br 97
(pk 7 22 0x3fcd0c2a3a4fc428be6f0649bba35d93532aee49d1a5576c34c22151ead2dd5c9d15f21a64f78ad5ad3344bf58a146bc9f80efb3acfd10eebcdc9a4b9bdcc9a285725d19bdbed323f49d8d75d82fabe690fdf6e496cde2d8f52fb0dd6699ba8700ab586441c4ba4ec4dc5a99724610d7eb0c8bbdcc432656e6e90f6c61aec5f56bb79e9a03060b)
(br 62
(pk 6 17 0x320e40814528b7d82c9705d2c560de9e54985218778c2248e24ad1c1cfbc25fbd073224a862f9376780a655664865b53a11ba89)
(br 87
(pk 8 23 0x496d4def35853e1ca5c5a1f9370658683992b99f6e587ba2e8f668d74dc861ae87f792c4e89f4ab5cde994d53f599eb636b9e67d1d15069b9e1ca4fdd182cfe05024dee8dde718c9d1af6e5713b2d9929f531ae990b5d1bdc87cf7fc7bbec35c7ab60eac2dae788399264195dc949fba3d10751cc9339ba988399551173c1fdf3cca5c620199a70afcf9a5f3fe7fde6da8720b5842eea89bbce6e795c2fb5c2fcf92dbec89eecc8628605ce44e2f8c5cf3e0433fb0f990c326432d8a4935ce75106edd51c1d67807fe2f944bb8196b845f73d4a9772d24a8ee725da2af12dff17cd7f78cb1c85cdd16b7d8052ec31e67f6c866e99221990c2c277de2da59b5eb9a317387e93edcbc2f2b8f4972ee7c95830be7f62eaa9fcbb6b915372ed4cdd7bc64cca5)
(pk 8 30 0x1c6e69f2983efe8b444ff17f24e3bb0e8b0bcd09c1622c925cc327d926797facdd2ecbc6e7992e1c82cb51a9cff1307e68a79b6b319ebb64811ddcf10a9a84eeb17d9b8880ba3649ae7f83e4b30eb43a4905a9c975c49bca897320dd53f242c5e995b9fee725d28baa18c39f13f432f374a69ab7211ab71e733d5c2f2b813fb143cf015b0c33be29ccd3299fe5512e6492cdd0fed0e0b5dd0cfff540c20f8dc4d2abb1690f308979d71434dd245d2f8dd990d101648b5889adc9ba4fcff2d8bd7643a671387293c0b1d539e8a79845e19)))))))
(br 115
(br 107
(pk 7 24 0x1ef2f453f92ceaa763ec6a38bfcea94d61ad43b0219780ac238b5bbab4194c243bfdef3abad377615614c44d8082b6e5b2f53b48d41796cd67087eacf805d50edfd584ea534f9fdcc619beeec965e274bb4399c2a5d79f057b6054be3c562edbb0bff1344792ae2a9efffa5)
(br 97
(pk 5 14 0x95392e67546b9a1cce5b1ce6bdcd314f49ef9926575fac4bbb14dd66aa7)
(br 77
(pk 8 23 0x349ef3ff3facb634d6e34c6025debc151d8dd9b2dd0e5bcf8a7ff392b73fdbc9f21cacd2cf47cd7bcb4dd76cae0b61856497f4deffebd2ddccf2753e4aad8e4cdd237432222abdf3209cd3509d3de1cd0c17d64cb0ddb7743f0a92dff28b5f56a4e9f4851a8b64e8c215aee8e4d5d74c924443b021bb7616cc8b73590c3093245470106889bc2a557a857c9edf61dd176c44aefac2d68ba33feddb2996ca2df67dab4bbff9246fb9b1e28cc24ec72438cc259d0c80a8e6273fbb72f)
(pk 8 40 0x4d2f2ee575c79c352a4aad889babb1b5197a69a64b1cfd12b0872179babf4e14d375cccf4ba9d9267cc80be6f392f0d321a29d3a02224a573fb1892a64b6063993097864cf028fd209dd6f799fae20b76dd536e28b536ad614d37a87f7a21fc7750f15ceaddceadd77088a5efeaaac217cd01434b0cd537b81c8ea0eec7f4939c762edcc0c032391a1dbdd866f25dd1a0d776e21d346ee7876e8dee6f1cffe4aba1933664031cdb522ca80ffeeb254d7b9d5df6e134ca696a7109c1a87315b87657137b97a65c2b71e321a59ff5dabd4e5bcc24c23745e8f2b8a6218dc1b9164857d3a43032308af1c450ffe5da38345e51dba25b86dd75c390181d8fbb75b994410fde2be64a1a24542f37749ff3991e4af788a58add647e79fe5b9f))))
(br 95
(pk 6 22 0x83e141fde29e18683e0314a10be2ba5d29b20f15c36134cab375ccf7978c6d73fd4e85f8f04dcbeaffe17e782c39)
(br 87
(pk 6 27 0x1fdccd848b9cff26e6351db42e0244e5d67bdcd31b58556bac94892c927fbde7c339bc956e1a157248c1c4f98d9e4dd850d2d916b845ba7f398965ebb27cbbb73fa914ffdef)
(pk 9 31 0xbd22f9766fb26d4d09072f9576e4eb94fc85158884b72145168763ee7ce67f98d07d673a2f8d3de7bcfa1e8a152bda25d97d369412a898f49cd768af76e81d4b41915214e863129b3b7da559e6326ea744e645597c842fa9bfa26a74d74a8450e1acfda26e7f8173ffbd3e3d775d66855c44a9ba48374393ec635cd469c1809ef4fd3aa41c9127d9c3fa7c177bc3745169fc0a5551c9be1a93745ba901a8e2f9fc4ad715663eb3545127bacf5c452171b071d7076785dff4fb0f6a670e4b0929108907ab26e1f08b4cf7addcf92294f99c344590cbc3deb728a2a0c7e871071df6854e8154f566fb221bb4af05fab0e44b07d8524e1bac9b9fef789ba5c22d739947ab31809242f076fb0d3fd9615e6aea4bb6a4a7f4d80ba5f7978a39ff56f790b4c2f4b12f060bd2930097c2f9f1ff21ddd3fdb535eac674b898bbcbc51b705c8496e61ea48c92492e17831145fff1b8b3bff0dc2fbef0c1e8864922a4c3399ba51c882f6ca90769e10b5860b6d26ee73243925ddb558c68a9f17fde73996f)))))))
(br 92
(br 115
(br 159
(pk 8 24 0x22aba53745595ff9d696318f3ac614c8eb1dcf66eee9ef75bfa1cb48ee2a31c3392cf66eeebde95b2456f3acb78f1314da6b88774dceb648893fb61bdead67072023bc679939216f1298dab3a6e06e58d57e8343e621eeff2050d5ba9b32f3d5a2a0e9371d9bc896e992de3c4c564b61bdefaa48441bff2ee4967dac990d7fd2ebb0b74b21da456ad324055def597d57618497652edff2c80f251ef78b57126ef161b2db55ae68ca4aaed6fff25d3548ffb12dd2ac8acca37cd0edf512a5d76450ece693f26f320e85897b583b4526e4bf8889e211e71c964f1b767344b6b5)
(br 117
(pk 5 17 0x2c8772d64924b6272ee2d7314e91f69a693539c5aa733ffdb404b6bb)
(br 139
(pk 7 25 0x7906bc488dc8b1e955d9496f64a77d7def7690ce031be18551ab60d45b3a5b832e34a837c846c8356d76539c8a80914ac523edcc53ce7fcd534f7a3dd35ba4f71bfad22d059e256190af0dce788dc3efadef032c9176b4069d25c53bc99906ed3693235292a1d538b128f6d452afd4a755ad10ea9c970587f7b430832024a7bd6ec9c65b676dab6cdcf)
(pk 9 31 0x1282a1d96d5cb2970e54ec79645628766da5456b59499caa4396c8894fb1570c6dacbfedaaddba36cb65a26e9d2b887088b49764bde45faa55766e997a27b9bac4777cdbff64b77ae799e629f22f5f896e45e32a917ddd65bdd722819e4fec7b3d8925b54dc61ffc45bc156673f4a2bff2ab2c56689bb9e0a9f6037396dfc5753ad3128445ae1a74156e92b5662255c676d96f6b297fdef2da7cd471846c974541593c96d7d3e4be90ff8c212f89ec814a56fd9f29f844ef00f2c8f7f694a9ea5b029a00f0ccfb27f3d534db4a96c03a4dd68ed096ff94ad695eb5d8afc275ed2c335cc30c6e2eb8cc48add24b6a78e961a6e254b29d375fcf1b3a375867ecb61ca610ed69cc55ef34cf13a63b86536ad22989134c5674d6e02b999dbaf2227de5b69571ba8bce478125ca41cba7ff10e61bdeafb469147fff976e499ec9ff63affe0a3f6b77ff3cba1af9a7))))
(br 121
(br 117
(pk 5 20 0x19673a4c4eb3ed1e0578b9c04d2b617c9d4d85f4d524dc4d4e85c6a4273)
(br 161
(pk 6 20 0x6191217064ff0e5674a434ae49f798b8dee9b0185c972aa3d61d2d914b467a9efa74e679774cee4a9d4cbfa0fb3dc2eb3cb0c2e454c53f11c6c3b25b2e9baab78e9148bed7)
(pk 9 27 0x4ade32d8876e701eb51e4e275f6c08de2e06a85917902424e24be782f914fed1159e44a556ab8de25cfb6d3a4d10f154ccf6d8a600f9e6a6d1e4b1dc7f61d9fe1737e19e56c2985f12d89294fd2ac329dad065d521c2f85d96a75364a6ad3159ea7a9c89e8e117ab0be0bb7b5c9517c69f57b8862a3cb69b12cff6d256594e7c6f879b7ac62348790a2acee903bda4b8b43a5f04953c1cd70d37bbbd6f29a574d80a5f4795b4e94cedad8881520ef423ba3c8a44354ebdd9ee343d3704975ed3acd5d5e722b13ae3c04dd73649240aeea6d9653e9d627676263df356cae02d325f1307dce424429f5fb92ca4dade1710948a77af3c52973394fcc3ee83e179f3acaeff01642452817e650e2744c972924929542e7f83e11eb8f0379f25c5f10cd5bbaa738eb3c92a744ba50bf4e02c8ba333bba30eb5989d2925cc317c5a9bc173494997fa3c2fd3925927a0ff65a12b872bb53a8f533794fdd63415cc8c99a5d12814f846ddf521d2042a9eda4b9dde7bd0a6c96e8dd57770d3eed8320221520f90e57731ef0659d89b6a9dcf2db48695dce17216ed9)))
(br 139
(pk 8 32 0xb881f1a2332bb7189d9489bb6574d53a7f653a223082c0c332c3eb33bad09dacc3b9769c4393a035ae5b758055c16a7665308645b25fde39d4bbad27e0c9efedba37bb9866983ef2edbac95f78970644c5aa756bac5f9943aecc39a2de273ad5c0de7408ae4417b41a15294933b6782d0c9f5678b54e55450abb69a573fb990d8f0c3cc8ea4f3392e777b3cd749f88274499da1cb51a9c374aab56b30d7bc4c16e8c2a0cb0c92a75db293d02e44222f17edc190d676cf29d5c2aa7492984ba52e37bd9223fb6759924bcc9325e110b077eae8c6774e4b9750b8c170ee44613ba6bf3887de7241a45ef44a5)
(br 54
(pk 9 31 0x954a355ac85d34caceb3973aedb77096d7e28f4d05b0dc2051ab52b0d7e912bba606d65ac0ef137434195ba53de893395cb587d768f3fc9b80b3fdd19ea43b3b4f9775b95d2b6a353a8fb225e14d6180cd919d5dff6d46354aad67fb0c88595d4a994c2020cb45ce4dd86b74dad1b841ffe0ee2af7d956a656ece4aee991294b3a42610b4b675c206c1c2e5b56811bde45f2220f9ddad369c1bc6e37b4d3add369f26e94ae676d35d9127597c351e13230a52f12f0b9c5ad2f8a6b0d243797c3b2a8ac2eeea6174c9b9322a7f33b854eaed2a78a3ffe0f964dd4f8fb7bc8733bc51effaedc2a74ff0b56896d65b4d61f18056b70ab548ff8e73bb48ffb72f0ffb31e7d5cf7f64c865e24ff4d34844e3071fe692f7fdd34a90a0e34f7a91f641c34ff6f4a29e12db0d2e26bac7be57fe9496a782d09c4b53d6897ba672d6ff2d83e1cb857643b0caf560052ccbc5564dc2ffa94aec4de6b0cb659676842f3512897f536d76e14d2901b8d4e1c908b8ad945773)
(br 136
(pk 8 28 0x2f0bb3c846ee934ca767c04951780e9feb47a533b846a27dd1a56b94e9af32ad0a9ccd26b9bd94734b9370c391fe3ae64ee131cbde2d71b49096cba6ea9d61a9ec8e70ec37689bab71d7550769215add1912e3538546a5d02c61256191264f3fb734da4fe449255a0dd0a9d5c2acbd3ec55aa7188109b296b152adccab3535bbd949f95c9753aa4699ba0ecf92d346b86a69cdfee98887675a973a9d05aac6a83bfe67b7ed03a06ffd2ade311756a55585f3532e125c6ada1532b8ce657f1)
(br 74
(pk 7 25 0x37434ffec46835248f6c4b8c9718cc24dc7bc5d6b53b2a3b65ea75146eb7e58d13758e93fe4dc2fcb35196c42e2a29edeff18f545ae5405dd53e7ce37249bbb69aa7a7c2b323497bad4e9089b283567877ff693fc2af74f907cb117551e5f0d444cb5a01c3444061718905ab4d341f6a51baae73)
(br 66
(pk 0 0 0x0)
(br 105
(pk 5 15 0xbe18528770ef321912f94db259c327e5457ff8166a05ed40b2656a92256b)
(br 107
(pk 7 22 0x1bcab3ed8b9d69bba34d35db53fdff083cadac34d73feafde653de0770a3cb5d692ab7450d56bea4dd1e192b825c610d42050dde52ae1097c33757764e8d65cfc6e9aa689f61d586e3bf4cb64f9ba4bffc9507da108d50747a7c5ecb3fb795c89619b6542a9aad3297c0bed7d6838be6547832bb2dac89812ad669d)
(br 91
(pk 7 25 0x7bffe5eff83e9b7bd92fb9c9baacca59575da9d47b0c594b3e314fb4b0c5e571d85eb26eaed1effb0c929aa7171db2f0db581465f5dd4eaad09dd37fc7db9cde565b09bff6f0b95a2d0b8ac0b9d1e9f455d96d8657838de0c85c5e4dcff5d9b63fd95ce9f2b96d866a1bb65a63f9a6eb1f61daad3e0d8a350173)
(pk 9 32 0x950df07032ff16b4837692df57464dfdeb720e95026d5e53ecb759377465e3785dba0640e944bc7ab4ce2d697224d71fdcc96cae4ae5989ea4b7bba6c068f693de067922a0afd53269a53de567744497a6527a9d1e699cdfc2f16b49a6427353a3c5c1d2dcbc30cf80ee04bd2701a86e3794a8f159ef4cfd44a84955d33a5c7f8965fce0ff4abb82f4b328f15b5c991ba8435dd3acbd715719fdb0d5bb201bb006c85f1bfac2e9b177d268b497bde3506e85289bf3aece6ca25db507e10d375b4892f7cfd925e1883b79cc5f593bbc1f0becb34593de2a777aa455dd3662e36d5a46ae99d3b5885bd3e374356b3ecd32d71e94b6c3739af4e84b83ee1758ee8f49fba64affc8f029a3ecd6260e599f26ed55a942c00fd67f92a9f1a92e03994f77bead20d4214737de4a9388c40e193392ba28572d3259d4ab394b32e860b8352c74e7ad2549a839a684fef5ba2a6e4fed1bf85296d8673ab)))))))))))
(br 117
(pk 9 31 0x14f2cffcce510152d472aaac042e352cafc96d624871a9ea0f84bb2ff8d49b8dd7328887b701895674f985c54a7d97380cca1e1db0dc28f3133a6cf34b559361f0b937ff36d6fee696b8fe5679ed44861acdb375f92cbb9aef7260b82b36d2a4f39a130995668f54ada83ecdc1df54150eec39ac4a932c1d85664d17f1ab3dc951ca233aef010552181c939a055bec7534cbcf51cfe339a93408ce99baf7e7fca76a16c6a2acf3c4acad9a7f938962b12c32e751d9e43dbf9851261d94ba80ef7da56d4df6567775585f484b7259b94bfddd6b8fd8ffb756ef76d49b808762bf35589932b8cd1fb526bb12f12899ea1ac33a83ecdc675263760d4dda7f46fb15791a9480b3da7cd76bf15a6d84bf1452bdcce1abb5c532dabaa354d07db4b684256d4b12f4808c7feb8985b26792ae29b17aae682aea2cb3da52f59d5a741f36b496c3596020fa9d7f12cebb3765dadc8707d4e92c045e5b4ced40d7f421768435ff0e97753bcb9d9e5bb139f8fb2d9ebb4d25b4b4270ede2a74d3341f2b156969a7f01525f)
(br 115
(br 107
(pk 7 24 0x754536719d25b56d09dadf7832f224e1487bf13b133ae3c442fc317753b13a6a77929f945cedf6ad619e49926dc6d63c19e481933f09717bc21a3c4da586620cd6a30f4a3e6896e48198f4a6fb19d0f61)
(br 97
(pk 8 24 0x4b7fc8a9532bf3fe6a7f889ba5b4799f156efe9b66e8d40cea5551dc94cbac8f3fba79fc7f67634baed30066bf3de2ce222ea9fe2afcb6e133bfef2df64af77a93fa4ff84a7f61a2ee6776675cbbf3dd64b3f8fe0d7ab99beefd4c0d34daf1fd9fd4c3b0e38a346af7b9bdc94566ffbc85335df66fb4bd13c434e6990680a1393b1eb1e35255d7799a2ccc83e8f7bb96ccff75fbfe7f258966b85bec4de43ba7)
(br 103
(pk 6 15 0xe490e67eeaac2057b8760f80c1aeed3a98c4acb7d9614b4d9441645f78a89732057fefe698779f)
(br 77
(pk 9 27 0x3165b8d7fbec57ddbede202b7724c5ceb851e5f88a3c3acdc4d4f99375a27aa9d349975a6b7dba32bd9c8fb0e8c927487033ef2df3726f09fd4cc7a99fd6bcd44ca980cd8c9111590ed29be78751afd3eeb4b2dd3e3561815649f9b2da6ffc9b5fbfa62d2a76bc56350126e49374763dc23667caf21cfe9d7ee5bff9ff350126e6ea6f93ffb0c93599792fe7de28f2648b0c64a656c359b3114dba3774b4c32f3b30c99cec7db153a98ea3738a6a2050189aa6b64cb4c059bbc8769b7fc4c68dd0a9e2b71bb9d3e5b158db19f8dc4339f444dc37f22fd0dc760439915bbb96e7573c6a9f4d967c82a9b9fd2b739323b0eff71d16e2a78b777d8f7995b811e545eec301132049ebc0ae76057abe44eb373abeeeb4b00cad814aae8c6aadb77bffe393a4777fd9ec324bdf340dc9d0cef3fde872c9fead69f81999224f8ecd10aa5804ee5bbdfff3446a02b701fac7ba58d5028a8ac4f7d9ef75ce48089dcdbf2f)
(pk 7 15 0x29f95b94c0c8863bffcf296e710e74c775c4b70cffc4c621f2f22d3c0f92cff9905fb50182e69d6ff83215746267fcbc44875be78af43b6a5e1db84061fd9baa7151c619457336ae98e21ba10d4e750ca49b5f770ef35ef1a452bc96d3043c54b9f)))))
(br 89
(pk 7 38 0x2f8f78864335d70f350ab59ab57f6732649d8ff93f2eeed873f53e4ed368430e4ff9d9349aeefc3032eb30e6d63cda870a88d90ced4e644c870ec851e04e676265e0c4be550b9cd967f25856ca3c4c5eebf7716153130ed1213bb2c2924cb5d4e9b52893dd7fc1f78ba6ab)
(br 125
(pk 8 31 0x2acd3350e57649374ff1dce6152594fd34a61bac8b33e8a33a99794e92528aba74149f3389a6854a6438724a7fbb6b21b8927730e5927c672f350129a2f58fe4a35a7124a3832f78acef01450dce7e3527c6a9acead5852153a17b4cab064d33fcc3807a7128bd4c2f7f12def5b522bc6b9e2880e799f26e79fcb7b6fcda43ae23502b7e92e167910a624b4d3565365dac979ba4dcf2d9fc2b7e74e9d3f604efc334e0f8a30bcd4dab2bb39ceea75433fa7de556279d86eb3d3e154d3fac93effbf2fd241f41cb2532f1bb8417a5910a7ac96a74452efb618963c253bb1)
(br 109
(br 107
(pk 8 20 0x7753a34d37ab53a6ca62f0c38d335248350ca1724499f12c1cadeb0d5cc39b39786a9bfbc75eb123ba1e0394d362b1787f9aa7c94c3ae253f37da4dd86a2f24930ea327d4ea4a2bac95769673af715cfb0a8492215330b09d3442fe5d899dc9601579675ba34dbecfe553a9a9560cbdee64fad956f783ed1377165832ab5385f4f05d242f4a7f614c2ed07126871a65129ddf69b2da0e1521c9d753e1)
(pk 9 25 0x1ae02e6b857643a98a74e94e532614d5f9b8e6359f0a74ead8575a4f8854c4d35071375d97d3c2d89a9e64658dbf72dcc8a62ef2f0e5becb64dd1e7a9d0bcd43b1eef644ddd7460f9a6595b0ed4ecfaca9d4d6144e9cc4dddcf06ee4aac1f792f1a876699461ab6ae8c06df6a743c3b266c9cc853e6ee4fa494dce89d399fb1dd4e74e9e350ec57d3a26cddafcf24a1c6b94d9e69cdb381afbdd6d766e0fbba8a1de6ab49ba9d4a5392a69ef654e932a617a1c991de2e71017645ecdd4ea383e490eca667b4c89561da9d09d535392a2a583b96c58913aa6553aa2ba60f9fcb2eb07c3b698d4276ab73acdd654e5313aa79fd15072d937084cd313a75454c9fd0753e9d2492f6c16277da9c2e6d815272d8984ff59fd5f9e218a2acef34599f754a7e6e90b0a17249ccfe5b6fb26b4cac4514fe516bc5b9f7244eb9d615d31105aac4dc2bbcf4384557a98744c45af0fbdf6ea9d40a5b14dfd9d9257617550b8bfdd39f374aa9a8ae1111366fe4eb7b9cc76157acd49f4b41f699bbdcaf13a0fa4e4380c840a1dbc86ea980d159b876f7790b9ef274cdd0e29a58856eac53229b14dfc923515))
(br 85
(pk 5 16 0x2f94db42a5f0b9450773a7c8753a353fd4fdf642ad)
(br 101
(pk 7 20 0x1c933725da4b0e5866711b27bd764b67b4cb72f14f0e40390a9e773fb499ec8df6444312a9fa9d34cab32e9aac47d870d0f566267429b374b0a489fb080a0fa4b097ceee767f34c45c22f5da93c9b50e4b53a523b926e2eb13)
(br 99
(pk 5 16 0x83855a534d317cfe535c406e175b3cce264a2991)
(br 111
(pk 9 29 0x4c9353dc6cdd3669989cdc9cf4551ddd538673244516648776c21499cdd6e19c4c74c92ef13a62f715954eef3b843ae2b799cf6d43f73b925513a276cea3bbb9da992c67153ac0e2ce7f93bb265fc151710edabba7f93e96bb4a33d9dbddce4dcff6d59c4d1461c9f29a28aca21c9fee4a1c7fddd8421f3b42585240676a730a898bd49321dcbc197592d68eb9a5c443d86a734ebbb3af0ab719d0e17faa4d239e17cdf734ea4d8a497ba126487a796e0c9334f4a7189f914d48c3eb36c0a61aab4c3169252fa69a626a794957ddc791ef99df6a3bdcaa5f34d6cf7ae2bfb086ed8ee0ca656e67ee8d8566e7aac2522b10a1f924d7f0b81147a1dce0262517bb93327faec4203274a7dd72eb9fd99e942e49299f0c7ad3e7f45212485dcf680be15b0cc9baa7b924ca9872c364bbaed899b0a1d15764ccd0b89d5c4fe21c9ab433b3b5ba9a29fc2e5e4a89)
(pk 7 20 0x2ec53f789c1c5f3dd090ea39d344854196b135677415e4dac79a4d3b6288f16c925f2932415da90fbec164473a4b98a413bb4870ec07bee7c28ed21d3e6d5bad12c350a9085db5539919243b4e782a291f629c2aad074c80d9f3e0db073fc8a9d4f76c89137bd56bbdf65f3dea7e4ff742fcd0d45f146f14ce5a5)))))))))))))))),
(br 158
(br 165
(br 141
(pk 7 24 0x4dd4c3d745dca49e3e352ee35bdcf7020b8ed174997cea42a556d4ceb592d34d7418dd1a358768a0f01e1f2d896c8b315ce69f7dabf01e4ada82296fb5fe59e65d38ac5d452cbaa7b9fa0b4a86bbf57e59228ddd5559aef9175ef964535692fc09a33dc04f74b5a2cfbe89ce59f7cf17fe4ac292b5b9f)
(br 161
(pk 8 29 0x5595ee53d9138b125467d56a972d7e67ea69b296882ad2a9e599ca437a43b2d927f900de46ab745c659374d9362e494a1b9f504681663d39a30d338fb41bca1e5b6bdbe8f895366b05c5929b2d28a7a5366741ff4d7295fae82eaa9ba5b47bfe6fa2d38d6f39e65a2b0dd5f714c2a9d5af93cafb25f83cd50d74dd2b958e1eecff4b234755baf77d14c87ba9ea8a0cb5e68c9c4a8c7721da59cab50dcd567e2acd8dd29cb19fc7c2efe65)
(br 146
(pk 9 31 0x3de82e7788f4770644561c3fc1be99faedb55907c96bf069ff689594166d9962bcf0a37b3396b8f43c3b22bac82ed8099cd75d8ee9af7b1d4929144aa7aaad3f61b841f9821ea505a699c51882946883bf10c4b5a4156ff48b9f96758df521923cea9220ccea4f6497bc166a0f8197941924b610c56962515b28ba1d8bf5bba429f20279578d4373ad052a4b0ec358bce451a0ed27a50cadd2eed12ea2a0e9dad31285d65b7e2b4561cd19baf7738aca4d74d4783e75258df35c3235758a51234d95bc8336078837d0fa798293dd4babf522a819922a9f4f47533a3acd8abfd36da50f0f5f26277993c53c92fac2a382f78eebb729ed1e15bab7e4a496d73c2ec5254d8dc17ff8aaf3b43a95b3cf206ce4831fa6caa3779cf7be83f3bda141fb543756a759d7451f3c81697f0a5f405ff3553)
(br 117
(pk 3 3 0x43da4fa7f)
(br 171
(pk 8 21 0x25135299c6b966b9486c57961b3d951bb635975afa7a5cb17577aec556b855a7d14d8d79e3764e01b2cac6bb3f1aa3e4b533f8e595291ff686c6904a40f6c9cff346ea8dd755ad969b35f1f5d8d6b287a54d35ca8c5cc76d339a6a79fb03c96e529aca4f485292ee1b45cfef768c3e4f3e3fa7b4a5dd3e6d5784347c890d812bab5347d96ad35435963fabeadae2a9a86c45b52503c53b252172c876df5acda9be44c1a7d47017d)
(br 111
(pk 8 28 0x523d1ad863bbde41ed0195e28caa8a6aa8e415d2da3e02feb9c367bd27ad67d25a69fa51eb482da160dafc9f35bfa552273c02fcab5ff73c56d4567d14f6fba92c63b4d4a6c0f1ef9ada8459cbf6b90e35df5ca32daf8524ecb52a6dd14b68d096377f4167ed36699fd0f1bba9db48acfd2a0792af50d2a94ea6943acf9c7afbb5e753dad66eb2c28dfd15fd3e94d1f68556a1a3a8bbe452a64a07836291fee4b3def21b27c9c8f9e443ce453a751c4582b582c966f7fdee1ad517)
(pk 9 36 0xc38785dc27ece72c6a1b9ddd27a42ab46ec9dce4e2ea0ff42b0dd6daa61ae48967c47df75e29bccd83f5f495a7e9b6196c34fe0f19d5ac6e8ec1baa657bebcad61d869a6db21e06e9db4faa635551776d0b858e72e8b92b78738b8fcb6eb19d2a9f4a7dccb129ca29b5f2cb6354db743b3f99d3e63a7ed6685619d5d6cb1acdd6f1ba534fbf60de95e7dd0e6276d522ee1e341aa98fe354fff0d329dadab2d7eb58dd4d4db5cf7bb3d92a0c8a351efa2996b5d1745b37daf9c43d775f3f629c9e6ea9d1f51d5a9ced53cbe8a65d51e3d96738ba4b3e0f9bc16b586a8f140595b9d2a8f9a3faa7362e069bcb6a3ab5539ba8f9aacb4d8bbfe459a6d918229254291adaa72eef315bc2b0b07d8e674795e15a9afdd634ed622df0fe4da69567b6554d3e4e21a29b7c536d8df7a8a695966fcf14d2781)))))))
(br 77
(br 141
(pk 6 23 0x1050f2f37c35ff04cbf2d65e46b03b2f025b5b9ceff4447aeb3f6830d01396dcfe4c91aab67cffa1e061afb84d2c17b756ef70196e68ffcf86ed2cf18343ea71efb5ce0f)
(br 161
(pk 9 31 0x9b65b6aeb7554ec2f2ac99f8f41f3eadd0f2fda41e21e3d2483c0bbf568fb61d966bdcb9ed2fe09d96f81afaeb5fbcda49ba91e7ee9614bf82aac0794e38fe6a26e1b133e9bebf3fa1eca0ec160fa3deee8fbfa8781ef3759957e23ff16dee93de46a0c8f393f443fab5d182ab32c0fbf32dbe0531daa345fffe49e7778f956ba1b9ea3f76e1fc0f270f2f0bbd5eab319d29acd1d72a3754921b9ba37d61e1fe5a26abf9e6064b15561cfea4e93cf9222374a1e59ac01e7bd4bf3cecb42a1e27ee375dd587729eaad5431ada2f28f6bd7717d976375ec96e178b92c375f19c7067bf90a3419de7a8ddea8eed3819c90673c45f4f263b7c03adb73dd96f37fdd507c4c96fe83aee4b846ee8f3d8b5112933f3d4a7d7ae9ee6a0fc556599f8df6581efe07eff432fd5fb3de5ba65886b71f61b86abaf73d4bc831f53)
(br 159
(pk 9 27 0x3c9e7cd7e7ec3737cf5059aa8f9755a9b39e8e7bf543f028d434d2878ecfeedd90fc3607889c9d29d765a68fe67f983e07a1ee1328d1c9536f8df298e24133c16a66f1103e9e5ad2441b59fc341f0d9940f0ec1da488e39056548e4d967a8efa3f82cdf03c87e7f5414d48a736082cde6aaed7e6a2987e962a948f7ca1da1e7f6bb74b21f8faf35f9beea8761be58d4d73f813cccf33f2d5a96d54f3520dc7756a4f3d8fc10c3f47d27b54bfd133caa5ad4cfabf029ba2da97f0b2aaeabdc44db25f929938bf55a921a3e93cfdb42ab41943c0a5b0ed27689054f49e656aa4f54d31daa725bca6cf689a8d143dfccfcfa11939bd1f028fab79c9ee82cf49d753709baac1f01258766af3595fffcd2f36726f9fb0d7fd9e7f2ddb9cad27953672e4a3c96b21aff9fcb67b819f)
(pk 9 36 0x1ac7de75fa3c5fb6cff5baa59079eaf32cb4931bfb60bf76721aff534fe9cabf3fbe69beec73dc09fd8ebab553b3d59ca6d0fcf2cb95c23eda54bfe5526e410afc8b26ee8780d4e9b68a4fca76d55a6c2d9c9ee7d5fd69ee7a672d71eace925669c8913619b6eea4ea1a7cfe9b8249eecb3e56e719257e9f0dcfaeabba8269a715adde536f5196aa2b0dc92d2597f10fc6649dd7d1540a6a6d370b3e686ce50f1f6b7019fd366b3922ad3e3f3c5d1acd4f2b2d23f33c062bc7ef2d7adc04774d25bfa35006aa354dd37ce1fcc95fab51f65957dd6549cfff531bc68059e6df74a83ef221e3c8361dd520df9f463b4cfdac967a8bf2b52557fc9ba9c14d23de0a3ee30d79a1a1e4fe78ec33fce7d6b4d7fc6b739ae8fbca9d7e8287ad9a46b86b2bc3d2c9bf55666abfbaabb47e79cfaf3d5364dcb3a45969feaec9b92cd75ad7e67ed7b9c0c7d52691f9367f6d52782ffe3e9aeb2aaa61d89bad8ffe5966f0281e1add03dd5b68d56ec779a9d7e82028f73e79fd7386e8347a4f5ba9cd51a8ceb459cb2caad2028f8fb7f0fc375fdf5af2594a99bc3b2dbc81435be6965))))
(br 55
(br 159
(pk 9 31 0x1f299aed0aeaad6ff87641208b83227143bad6fa14c5dbe4163afd2b52c7f1b82fee72adfccad67c6af78ad366a92416a622575c9b374a96c824e82bc23aa154db5c87417bbc8d7879271cf77fe82a3b2d7144a8a34b78f1ae0f379049668df2543c92962486f2663a535e1e2760e3fa6a53d1e9a6f256921ed751e081fca1fd3e9b478d5354ddb7d20ffeacc31054d17a6d0a7ec5372575c1f1ea496b6f96c74faafeab537876d1354fa8eb705c164dc7abb47843ed887b22526e3d24aafde0adf86ab5df4bf20e93e83e07899be7770c31f0df056f7226e10c167709d3e8d73d558eed15ba3e960fcfa5b4d8ac35071e876f12e82d1f02e57b2c98e4922b7c6ebd8ab840f7984a344c0965bc02d709929beac05bad1e2a1bbfaf35902c8bc586c72525a98d7ff816454b7fc21df8375e4fe0216ab1393c21f293ecb159bc4dce83795b5013a54eb4a493dde3c157ff841ab3767feac6fe99fff10554c0b6b87a6f53c3b74de26bbd93e05a5c78236559ae7544afa2e6f31e68ac26df26dfbfef33abcab765)
(br 161
(pk 9 27 0x3cbf949fd4bb295a14df009e9c6ab7d7a3ae37cfb2ca905cfed1a99ea0de929d7734453fe80f2cf3ee1306f494cd816e51bfe6ac175938dfd5a9b69292eec3559246a0f349542e7f75e9b3f8dfb2f7a0936d72aed6535a9a403553467a96d1e4392c926f8f6a46895947bd5af1817a4a56ec356bdfccb28a531a9be5462210e6f9fe83aecca948b8e82b7618d86fa9bff560583c55a9a3c0f2d975c6174d9fdae29a08d4d703dec9247df936f73fa2a93bce13dd96d75dad63bbc434b5aad7687c532d2d361dbfe79170186e0a75e3f5fc52b6bb4850fdf293cff86be91f6a60f8687ed9065ba798ec529bf190f7bb2ddb53db55ade6bf112578994360f86acbfead69c0794d695aa1e1aff85d655a7b82386ad360787ebf1179ac92bfaf132a9d9575a8a682f6d51fc6ebc78cb61dbdc770d15f642ead4d9adf48aea8d68794d7e69cb2d896dc65597f03c2f1f)
(br 117
(pk 3 2 0xf76934ed)
(br 141
(pk 7 24 0x1af792d0e3d759aef77bc961aa4f7271498706c6b5a861defb4160d648bb5b3e550ed1f0fef54e5824b00edcfe9499f8b9af1da7c526a01d3a55292517484ebdceef5d7457186d4e4907d2a2b0d796f08a6bc9c036f05c765dc074ad68796de5bebf)
(pk 9 32 0xffd2cb2ae953d2af78ee0c8082e724a8c1936c074b5ce51b32faca7d692c4b6b5d77fc4aa51e2b531154eec4d8a71469bf888ddd34dadef3827ec957ecb0bf38d2a7ee1fd3de95349da14966f4a9fc2d65e434008b8770353f4781adae6d1f8b89d3f4ea85cac5581f589c437b6c5fc904563f51effdd8d77fc2cf28356605cfaa70c1de7d974045a82d27b8c3f451a411de9b9521f9635deeb58ddcaf659ee06da6d8d1b7b44a6c8e793976b505ce35d7f459fff9799c6fa1b9ceaf65b443b54286f7baeb9fd4dffe1e0d7fecb5e8f26d4ab565bd40ba1ede9b3fd2a520b8ec57a41f61eb5a086b6a3c5c373ffce6f175375a9ce3b3fb156e0ed5ed1659140e3ae15ab983ceb739c08d752d1350feb70fbf2de3597730f9d8ead47ad652eb3e8eac18a6973a3c6b159fd3693cbf437012bdc7fd39cd5974ee7c1f74b8cdd07c16f17f5ce41b58acd2fe8f25806e78aa6dab2f21a6f43c3b6f8e57fe0bfa1d92cd76be02b21743dee9a6f86ad85256a9416fe9f4d414695ecb65d71a1e1a9b89aaaeda54571f)))))
(br 44
(br 231
(pk 8 23 0x4d1ab749afaf30ecdeb5869b67cdadf06f219347e449d30b84cbc9a55ed5fa7ddb5314c456994cd45fff36dc935b5b50d4fae7949a4da7e385e536d728dbce08fa2f0fcee6d0dad1367fcbcdba609baf79557e69a694cdf520d2d95e6ea69bef38f02e8d7431775cf904eb9fdabf799be69d906d946f7bd9e6d72bcd94f6418f0d4dc41535906b7de67d3dafc548a4fd90ecdf538d5346f5937f3c29261d80c05ee5ddb5638ad3ea71a92d5ba46f8761b6d5ee9f5fbaa35012f157ce9a15695386c1f07)
(pk 9 32 0x291b384f5c96941c51d58fd5accf3fb7bce08a71e7fc890729a3e692c9a4b0d9871f07dec1ee1d924f0261a6e20bcd34a56effb9cbee430c5d7f6bf21d1e10e0bcdc6da89ae47ed3b74c57b0c3241d34df76d1eb27b47cee26e26effbad1f29a3cf69ac866f26f341c7e9e767de298bc37eae0b6ab26520e82d222b2da8fd78b3cca1a362587c0fc720ef321c4c519e7f8ef7b8f940bb04bd4a0eeb07c4dc641e51dd8e649135a37de60fafd5a7d53a6aac34cd136e8fd3da3d5a294ddd37982798d7b85fca02b2d30d30d45b9a4dd2b7828f1f537ad49683905074783eedbde10cb669d9729bde45d650d34b3c5c53f71a6df56ed1b749efb2638d9ee7c6bc0b936394d27e5edac1754777592d4e69da131b09ad9b41ebf1fc2b2e86c06f7aed8e2d46b0173ad67d29b8c5cd375496eb03d7f3e4fb37269325affdc2f6f90576bf03c5407c682a53cf1ecbdff20b7afcdf13ef696b5b96c834d317d685e456f8ed9fee163c1ab73a139a4b759cba419718ee5b7ba7d5aa76d7549f078557f0704cbd65b4df29854773e81e9b82acb0f))
(br 33
(br 209
(br 117
(pk 4 6 0x3e9785e9bb8d4edabf)
(br 141
(pk 6 29 0xab72e97580c179f7982f7010bf3c773d837b64b21c561b907649fda155b5283c82de5b069bc5e3617ffc2f5937c53de9cd78a85e59821535c925b256d6f8d7bf)
(br 159
(pk 8 24 0x3e8ae5bfa170d5ade2dac14fb84440f2580fea9bd340ff247f4fb962905969f065b503c96ea9f5c3db035c25321c570575cea9be2a7b9337a692795575c87754926f03d353e2b6bb924b0dd6bb3de2b5a6b928a4b7d20ffeac3bbc3b45d7b9c170aa2dd73ee851be3b6df049bbff2a35cb7e4a08696628161ab72db467c0bea8092c8356e5028fcc9e8a5fa6ea6ef60fe2ad707dfd3e82b64569f696850ecb23515d5175d0e9637e54eaffcff83c82de3bbd2a55491b1fc4c2a797bdba7d2a37)
(pk 9 31 0xf7183ed7bac61d6eedb9de7686eff9f41fbfef7b2153759669550541dded71521ec80c5d79f131706ed0147603ffeb5bf93e6db37e089fab2fe86dff1bbac386ede0bca8bae6f032a31f62b36dc2eaa9d9655594aafcf2da696f6bc0693cfefba8e797f659aab753a3e37cd8ba56551727ffe3fb7608696f175d701b370ec37755d6cb7f561cbf15cf0157b7d55baad2bf2a9bdb628bad34d3dc6b4dbc8d2ea9ac4c5c0fed19e2ea73ab8deeb77935e682bcf71a9dee5565b74171b73c06e17556fa628bb8ab9ee7797196b6bdbabae0501a6fba05f4a586ee0ca0d960bcfb4bc9540afe34c9a2fff20da5149496abed8e38372aacf141f91af9efe87ea5815ff15531644dfd457fc45b4daffcd534aad613079d69a493e80efcfff3964682b3614695ee29e92d6d337a6e053553de780c06c38a6eae492bfa1d82d9b869bdb515be15e2a1edd5157f5270d7283c8adf34db5cecf694d5b))))
(br 198
(pk 8 23 0x115e60780c52a69b2eeb74a656d7fc561751c05273e92702854f7b682d052a6c5326efe022980a8eeee36be8a6d7292b5b83ec593951814eee6d9d43b416d1720912153d32e9194fab641b78d737da6e73dc1461b93d5b437995a9fc366eb5e530b9be560922affa26a87e15ae8f36e86c19042ab4611ba7e9aae76d46eee017bcfefa0095ac913472d95a1b9ab6e3742d958dd7f76d7eeabff430554c1dbfe157ba3c5c441dae8ff475bc12f)
(br 146
(pk 8 28 0xe32d955e2c7089a19abaa50c15273a837579c7a2455d0ec5617176dd2ae707704de2d83cc4e78be99fce176895ed26e99e7d8f4125530a338fde6f85c4ec56610d04b60bda1314e983906296fb44af738ad2a1734c951eda344a69b281ac1b7504ba799f57e561760a4f1fa0f92bde7d17452d99f1e1f42f0616b7efe7389860dbad5065a206505a241e184493f79a57548370b2f1ba5d7b)
(pk 9 28 0x1966f8ddc731d2832ab1ef3ed92657b445fa6b5bb8c738bcf8fa6fe8520e6ff54b249718598e41f4bfc8a375390715514bca6fc8be60bc95d365567f8d6599a4af3293e95eb9820b90749f5e6e15f92cca53db23c44d7b2dd2eb840f68579928d7c7345a608ee45ab208dcb26b32889522eabcf51bbd505e9d6e2a41d3483e787652f303ede827f37f68659d40a2e5dd2a73fa6d148b3e111579949a86a1a6f2c9305e370720f351e0a83c56755079f17e2be635d95b7fe12b75ff35c3599218bd64770659ed3128179123dab2758e6fb5c448b84c890e5fd904d06b2c32544bfec777788941dd776c69b32a8f065beb74770ddcd63d49fb42b9cba1b9574e3ab7dd19578ed73f42e8566f9fde2facdbba5db1a92c0a9f419d5ceffed2c8326ba905fa9448abfee76783bbf87ac2858f6d2fd4fd27ee8d0622d7324fff8907f598d99ef64798609a9fd5b3c6c276b07cab9aedb1ca785d34f4cf7b0dd224f5483d553a95e5dc4e679361ba4eaa1f949edce35c187af11566a0cebb46edfc153))))
(br 169
(pk 0 0 0x0)
(br 198
(pk 9 30 0x65ff5fd14de52535b9774aa56d3285d470115a4e7d2af1a0ead36b0489419be1b0d5ad14de5205d2e392782ba35c9af41fba1d9eefe4df338c520a1b15128060fd65bb2e91aed30556dce0dc59448308d82c7f1b9179d5a076570600a9cba1837d78ddd13547fa383b5d05cfe2e8dccaeee3e86decadb720e3cb63d8ac368f1bf65ca05a99bd077fca78962bb12f74d7fd1e532d9bc5c0edfc2af71432b5b6941cba1ed1c9affdb9bd496e5f62e97d8b82f34b66e9f5fd65ebe097803ca455d501876e54d82a6b325475b9774ada025b2fd94561734d273e92781693bfa9d703dee1da2b0c9636774696c4b0776d2aad0dd56be92ed1edbc8381548f7d182be625b90f6fad332e97386b9bc160235ffee8c6ddb4a9f482a4835a3ce4f2efbcf3e51be02bfa39e64dd9493dec1bb72f2b3)
(pk 9 30 0x262a3cf00c55e24b5d77f48945533feacab0b37bb65695629e9777b6a1a67e7d21cf7792d2a28d75cff4a55cf8ab4d7461da58384d6c1310c8936fc154f8bd07ff808a7ca178d315195a16d7a7c2aa674d6cffab76d5a6badf486b6a1d8d22e8a9a5ebae7f41d3e53bfc872bcd34a73ae13fd869f33e68692be81618488ab176f14605dc9e54fcb040586fbd3506c9562f738f629f7572ff8a9bcd34f8fa05ead2e9156a776d2afe0e220213e5593b80593596d4faee9646bbbc2f4fba683a28326fafde2ab70ad85be50784435d34a6f2fd3e961d19dc989295b55f81d7530644bf120a9cd72d9fcff158681ebf3797f0721d3e1635fdeeb8d849fc7a617851b4e8a6156a6a95f278b501374bf4c972afd3709b4e2ea55c9ff48765b378e997305d550c96ad41c694c8224f718ba0e343b4a3792fc8df14490eeac49dbd07ff9ff233e24fa4e98b955ff7d1a54c96550ec2e5b253786b7483d929c3b698f17d0d4dccf6fed0985e2a3da6ebf6d65))))))))
(br 102
(br 136
(br 112
(pk 8 23 0x15ca6350e21a7f09f93df84f7da22654a81e2b83de4b6b70b9be42838d724973fdb455698ec1ba46d1b3e0092c0f34c2e9f3243f55994da771da51ae69f745503fe6c9eef2e31149c2e032d9fdb4846a07b49924a17b2d3c0b98a611f98a55d39f78a9e4a7f1cc2c69be2569b48d40dd2cae0b03ee6bf2f09a98440f8d1378f28a621c95071a83c5f562538d2c4be55907fdd06d3c1c75e2f3a63707f0747c2158622f3f0580f077c53e51c9e29dd34da53e2f02f94ca7fbc5c24a17f4c4bb4da0b250e28af15335fab36a7c5e6bb48d75370add2aab0132ba34be797e6fa6d967f175e54c3f01e34b77301a0ff25d627901f566597ff4b70fc171f0be8e0de330a534d81e7f07d286a537f89426a60a298ba164453cf23e23a4736515)
(br 104
(pk 8 28 0x2986e620ecd53607c5cb65598fb9c6ca0ef485463b316d5ef03da565082c83a5c1ba6e1d4f8162a10e9722a6ed0a897b5057a312e5e5db6a7d2ada99c8430ebe2a9150e0b718543b3387c10aed80c431349acb6ab8876df122854350f8b5290ed566f1ab1ef1469709dd592dd1977957e2222f5fa25a6b2f9074dbc7473de3758842a4f15982c4ec37369fc1f34ca7c71f0dacb308374b8742a13bed95c4b978accf28f28c28c430bc980852b49e4b950a4b9847fb086d20313b68d5afec2fd4bb4471b7a38768ad7a3dee9b7890e5b304e2767fecfeed8e69f33ada80c6d4683c0fd910a7f0da465352941c44ef161baa5e040db588bb6ab3282d9209ba5c3b0a30b2cab84376de2da4c84674064dabcf)
(br 60
(br 209
(pk 9 28 0x14cc4963f07e5507efe8bb4aebb657b5f0578c2271f8378dcc55da71956ce406a76bb9e02d4dafb8c6e2865bab696d29bcfdd1bc5db2af3d4ec93f4417d5c56e8160f8971fa6e0202c428214da4bdb276f726e2d44bd18bbe7efacdb519ba1be9437decf4ae32981ef77756b0a948c48fedf20f341ad733efdc2308344306e2760b0c2f519fcbcd116b6e35c556193652682cdd821dd920fe049db8d2e2dcb50ec165b4d9fce68a6ed5bbb85fb6e77768520eaf15e04c95f9fc0f5fec57f1d1c2fb03cdd5d01e65374d19d5ee845e9b49e2d5a41eb15babf40be2f24a4a8c5aa0e459f1b8c5a55e0fc75c665b99c7a25b3fa8f2706e9f0d00b985493e710578ccf1d12924c5eea61302c527f6895678146e298ab5e6e955b7447f7b96a45291d88717a4ed15b9ba8a93c3a211aab34dc0203e7c2e8a4fbdd2852e6034d68955160afc8afe25c2e9b8d3da25d56a60d151ff9)
(br 165
(pk 7 23 0x393271596cd71155924fe34ee863140a6d29518c4761500b6a7f3c15b707e0b648bba201a39a2e635c1f01e8bb5563d669ee94f70d170af91a639ebe1f9376e934dd310fc1f2595527618175667a6e670a956d75309bbdf6aac2a7f39afc1f65)
(pk 9 26 0x29978a892341a3f49ddb3dea4534fb3d079235d140fa5925c60522914bc684f3d074f8d710f9ea63de5e0bbf11608b8aa67f197429a1dfecb151145d29d40271e146a2ba3d3b10e34d3e49029aecf299d69ded392da1db28873c60b246bfe2da1fd586be2e033764e39238d59562146bebb7fb0bbafb246ee8893b74db147e0fcb63a678dccfa38d16725de2ab0fedc6496b3ab21c161a115224eabe743569e712d6fe1b80c1493b3ca7c624b92ab0e9fed2176d651ae14cbc981e9a0b0bcd9ea333813397f4bf43a7fb69bae36712432bc890bb164e19d3ff3c062e8bf44d7d949d928945d2fe2b49ef6e17252f718775229156d229fc6a153983cb70762f3e0bdee5b2a34d8767fa8657a8e0b71bbb811924ddc6b5aacd74553c29de614990e6d494db0a0f13a09fbde22b5985526d2761732d2c2f6f8a5ba155b4685d6b454fb4c1b9e24b3e694cda949e41bc505c54fe698d3b7ef4f8614d20fb49aa6940dc76e3725b5946b9b5520b4d116d36a53749b8621d4d475bc10766ea6d9c96c5e7f0a82a8ae67771bb5663b8aa7f0e96a459512fc5a4f1cf51c4173136892da159cdbd596b05d2b8c1a0f64b1)))
(br 84
(pk 8 23 0x9f28c53455ac8b1ecf4381f3514d541dca99e8bb44dc4fd9da34da1a2f4b3c869aec4173f8d4a663344d2f594927db49a0fa98beac55caac92d1e1567b7c1a69a6e91ae0fb285ea44dd251a14fb8c1abb427626fac90e137375475429ddc536b77e34fbcb691058928de43e1469f3eef25830d9d044a34aa6a9e524b73f10e229aa3989492de327348848ab534c7ddb0a92cc4a7eb334b2dc61d3fdee1741c2ab2b3a2aa98519569e9f24e96538503a6d9a5326d3dd18676d6150194643d47984965666d6518b6d5a509bb5c1f5f90e1b9e524e3cf055be26e6a7fb4b685f642f8385ea629aca502a63e6acd23d60e6bcf883b126bf8d5a5b4cf536e93)
(pk 9 24 0xa8543bf202054f92d2ad714c0fb595cab8a22459a53cd7b22492ea4f20fb7d1f1fb2dbfa17775216c909a61363141a7b4874b85d6b07c7622659aa84e1d7f4ba953f83e8adf0feb29f72492eab6a1773523183b49962a3426e0fc378a15248761f29649644cd3a39fd2690a0e22a12981f155d0abfd020d9f00c15470e94665956c40f34c3a1f82fc60d020de7c10b344b4db72c493e55593f854a7e415137429fb3a34c69b102a9eb5a694f740f921934a05b6bdc3b339152df844d3b5073f8d47a932ccd36b985469acf747f6b8e75659bf02cabda0aa5d4f3c8a6b855e252625b8d2b81fdb93042d582c9bb3c3b02c9b94d8667259882adf06a49afab9b7710c2764c970ced583556d703b26ed71aed30f8214a68f87ed7d7e4b07ae84bc7da15565fb470d500c85450fdafbfaad59789c3b3108843a3aacba2763a0dc27ee9aab1d4aa1f03efd81f8a7bdf8d45b150c62b7c6f9fcce4be7f92f)))))
(br 146
(br 106
(br 188
(pk 5 15 0x1bc2e5d14615178d67bcaaccc90eaff693de3d3)
(br 120
(pk 7 20 0x2f03e9495351a66b66e179a7148a168f8d369b7ed1a88b3c95b53fcf4ce0fa3d08543d3382d4c536d0f416d325db536b7f4c53bf12e06e161d96da3d3261ebc46fe9afdc2670aa3ca63894a61)
(br 238
(pk 5 10 0x24f59d0f47e6f74cf58a176bec4e48a88426c42e4a3b20c6bc7ec7dc2f2991)
(pk 9 31 0x9c1ce6347e6bb680caf21da3277b85473f225f84b7698d30f9e4d30b3445ef77770c38abb3453cce179e0d05b24f27955f102c2a6bc7e0514b161b6a98d324e890354bddfb60d1f9275785e736f1a99ea61d1b81b8551f0545d2a161fad66735c6f86ecf0a8bc839bc5e94e60c508bf2da634cacb612596bafe340a85ba88a5e4583bc8d4218a3f39907c286f3453c2c3f0a86e615254c5306a5e101766fccb188dd4f39b3c3af20fe2855c36e7a3c43fa135ffeace8754f3d2297871188fcb21fe183f7532e3e2667a9948a45575ea3485ab311385e1f99e6d8abb3d2fc7606c51714c033d47c97c4daa0ee11794ec5ce1e983e5347899466785c741e8dedd74e9e43318a743bfd989c27605bb6379afe78d36b144adf0a85fc20ba99eafc2764d741f47cc21a68a341f29b841fcd3f9afe95fec2bf4a0e12c7ccb1fc50a8c4d4157f0e996bb533cf0afd6e7a47c9453f2519e56e9a57bcfc0a64b8549ac6b94ce683855db112165b256ecce6fa3dc2248a353dc94529a3c17657f633df99e44bfb0f817b52c93254ce6b87e0eba0e15318765b2f04da6b26fb6a8f1a20e92f28f5da983))))
(br 46
(br 109
(pk 7 20 0x1142a17ebece25d1bb5f9e030bc7615abc1d49e43a21e908b9722f8f9afad98c0dcbcd4cf1e9acf767105577c9442f3f9448a0a9a9fcc9f23f1e442a18fd1f830220c55f7f943c93ba9ef579e475ee17829173c57c7cc62983aea27bdd38380afd19ceea929ed365)
(br 133
(pk 8 22 0xee86fbc62e683976a60dcf3df309318b38e78613493241657054ce6b992b58846b0c3e03e9416229567b0c2e0a0d5902c349c18494a992d3210a83eca3fbcfca7d31bade730fc1d747daf2664944ba42bb3f82d659e4a5393832dae4d8687afd3f9745d93927d1018f58a257bcf7b28756416c325cd190a038f986a61094cd32eacb38b5f68525d214ee0b020e6de4da48524c928c1142157461d5b92eb2c29e8ca5741b92d2521541c16cf299fc7bb5)
(pk 8 34 0x1ee8a5516c559e0985dafa1cc2909aa683e3461ca7e6f746c28756b25a6b44c283e6a7f2eb428627f1a87ed14d10a4b1b9dc4383e4ec2e8d550a21f327835d7c37658089d8593465f93fa57de4d421a3fda5c1769571882e420bf2530850eed1cb4c227683f546d574a21764861c3bac46a1c43d3dd1ad64bbde45353fc96459a4dbb329e9a4870350b3d3469ed515a4ee7525994cf261dca26a3247aa657b719e3487058166ae7576539384d9653b2f0ea4e17854a4ff7276a350687cbb07e6996a639fabdca502c352fe98699a1106aab58929fbb60273bba339f8d49779379492c4ec28d924df777752718a690ed79e897da9655c9846abae73f7bb83eee87a3a164d2b34a2999634167303e5f7228f4cbb6549004bf0c5b21e0c2f63)))
(br 70
(pk 8 33 0x3c99641def1a1e94621b94a80f0d692621533429e50dd94fcf069599075aca7652b95d33981ac4ea1428f613a6b153dc2555db5e757b92cce6b9bdd55fedaf9fc1a3747cb702e635c5bc51b0711f73313cd9050156c41c6e9096d3351ae21f2a61a94cfea7a6a0e940dd66dcaf010bb4e7ed1a66b988d36f21d96bb07d3652ca7082e8749d071e994d7345d37256b249ae1f3bbc3899cbc1dc436428c685c7ff794f614cabb709e85dcb0b95e6a9963e099465667918528a80d43db52da2b4fcb4a3c842a7f09d90194c921dc6f0d2642d2172fedea59494a25cf10e4ae985c146f34cfe43271bf68feb3c98541f2139b288a43ad66f29339ddedab3ceec91a64ac296f6461d9ef790e5d8d65b6a7adf)
(pk 9 32 0x2621e0243d27808c3b596266dcf1a350aafc51374ba5e17a980b8d6d70a682c0572d7d9c5a143bb55db5f8c235adc7a9142de28fbb6f781e26b75d6895d274a1a9be73418bc95f78557e4aca68bde93c8518aea54d8d59e89f9ff6635bb38ab5672e995c50aed86d1307da6b722c1c06e985450a4d535d16e95726ae8531ab576c9da0c4aaedfbde2535bd464195ab1addb51906d52b82ce9959b7413bdaf78bc2a9b76c3092b29b42bbf18c7d6f21405b74ba8376e4e2ee88dca197e4abb03cae3bbc57eb6eeb767217ae8bf64e0d6be6bbc5765d6f8924c9381e8b0f01fa3e4cf0eedaafcdd4a07a4ed120fb6c911f76cb5bb45c2833d3389aa6f24e518ad16be5b094d42fe44aba6be153586f9a9bc35241bc1c29b1da3797e8c437da2f7306a94e61541c371a64c5f9e0dfb5982e959fe433aba2e8dd7f628528693a3d72bf4acc352d837537bce651ad45d2579b721e8a2f15c2b8514fc996fcf25d50cf3ef1c44590a50def41cd71f1d))))
(br 106
(br 112
(pk 9 33 0x6d09c9d3e83ed32410cf5960530c7e0b1a4ba551e537b9f5e5760f85c1a5e153fce6ee9b54f13f14892a88a7bb5324a7ed2756792e4fa4888d125a444549f027009c161f112ce10c9f6dbb05e154b8e23fb30b0c21c79864c17f69afb7ca6951321cff06dd94f0f84325ca30be2f67843f7b23498f3da602d9f855605956873fd2a3ea3c4d3e1e85b3db54c699f1a79f87a160f92e5e1ad8dae3746eb113082c5f795b8d6bf3e17dbe3534c5e6d6786c1c0d27dff851d80b30bb49222349d82fb21f29fee66ea783e7fa75c3b25c546797c0b131534c871a876f1ee95ab5f0856795a9ade7ec624a9ea6692fd31d58dd6be1fbc8bc3a3586e15e9a5094347fdb3e5d76e90e49c510ec6b9fd20d05038ac89d80cead7e4e2b7b8141ac60e37fba3744da636e15361d945dd25132f89fdb9e1be840d1fb5f9f35dee6490e8392e78d586fd3368e8973530a5e3dde7d9b99db568a3eb70ebba2f82cd379178a38f0fe1b87fd3186ab139387605175d87b64bbf702fe25e6154fcabeea3cc2a7c2c261755e786ee6d2b4bb99dd3c46b59d01a28d35d4f21c5ecf47aac5179ff4c97636f)
(br 60
(br 160
(pk 4 7 0x789ad5e8abfd94406d1)
(br 139
(pk 9 24 0x53c267689fe9553de7e619addb7967928179a9224c1907e224cfafc693cfbebd14aa4f9ac959e4c0ba53ea68973fd8bc95830f89a4f687f4d61d4a8bc0a156bc7e4f908ff7e527b390d7a4519aa29f98270c26ba7cce1d67aaccdd5d07e35dfeda3560dd49f126ed19dea5210ab3a6b8ff618fc6b513dc3d53ca78a8a25f2fd9c3d6b9fe17e1916541d5509828fc518df4ae78585461e85e94183e69262e9bafa2befc3d22374baed9799f3e3115e6e944baaa2e1ba16cb4a313759fe46b8d78bb69ac6745f7530a6287bb61d79144be8318b3cadea53cceab0e20fbc5b40b35dbae48887ee125439e53e0bb16917b3ed66799e5f0510e3c74a8a0c3fd11245d1acb6cb3758997a47bbf3c4c0a35cbc7af0892da5f5f8ce871f4877f536172d9a60f8bd3585a790f17d28c477892cf6b188bfcfb8ce2f21cf77aad06a405a483e677896dce99fb2c05b5c9ad653d28fe4ab5e9125884efca4575f)
(br 153
(pk 8 21 0xf79f06a92a87624fe4d6a380d170a5faeabfa1702b3c87f930cd639d6f1c46f492ebaea373ace0fc38ca81ad3422ac2ede677b9ee7b9ac2e4c9fb5a8faf85eb5b1438dd288a20bc51faacc2fa390f359c2ce159bac42b7bcf92785c5661a8a927c5e314ffb9e61e6a8dd7f51f5ff770342cce4b8c39ee7a28a8e6af887a6b037c8d6a6fec179272b0d7e5278a7fa13bfb09f8b759c9fd1d33d146ad53ccf8dc93ca2791778a2db8a48715)
(pk 9 29 0xbcde28c0677796d75d4f36b2a3403259f15806df34c4a1f126fdc2c30bec845f1a350ec377951c6b02fdc690ec2fb757e3f0eb456e4ff905c14bfa385ff72d9bee13d1bd35a54717d2e7bf88ddcf06292bf2f9b59a0fbc60e34ae835c9d44639e1d0296de46f211705da66141ff730add1eee34cff88d70ed4cf174a234d741d4770a1ccfbfd7c2e87e8b3e1d2d8765551cdd37c6a0dd9399ed2ba34aa35028765f7b89f1ad334a5c6ff927c3ebf70afd0dd4573ba5eef26ba9e1ada6671a83ee10ebe87a03344be6b99c5d7d7dbdce8d3350d73e6be921841f84ecf83f2fa0e0fe6bc442d5ed03b3f8d61ecf0ed3e7f0296dc2696bb45ee4fbddebf3fa6a0d679597c35e7c5c2fb7c9f375db4d0dc4ec3ab77b85d7e3569bc8899e53dae67113750743ed06979f40b4a4ccb4f80b6d79d7c3f6f73a9b090e7c1f304e28d966fa8e8a2e28a493ece1bc2f3e83bf82f34158765fa8a55339ba6f96d361e3a73a371abfc2517150491467cfe6f8545e35563183176883f6b9b5e130fcfcce9a1ba9))))
(br 188
(pk 0 0 0x0)
(br 160
(pk 3 4 0x3e7d679ae61)
(br 68
(br 139
(pk 7 25 0x1abc99cd35c88b2d6b02ac92988bc840bd270dd91315762e2b62d122d59856fe9fda3a5c1390f5b3aa3e73058b7e40b313ee5996948a84d797cd1ba5b1782cab17f097c0bbf384a5a22f3f91f05ebc84c45f2e9d5518219a2f8d65dd7d7e5fa4be783129e56675d79af35643afec0a9d707e974aac88ed30d855947c6b2e94aec54f20b9f02acebb83)
(pk 9 29 0x1852292ade0bbc8873da21b8d73fb4ff33afd6b1275d0dd176837c8156f3eb58d4166eb2d284b8de1ded5fad6d7da2cf42df035bd1586bf4fad66b99d77073371cecfe154f5da0e5f1bcff0d1acd741d4f24a548907ee88a5f2545d8541d961bb074517deee947f6f9a05e0e5b1ad6ef267876bf1153cd76bcb6358dfb67d1f4d8e934daa12e67cceb5afc9a950730cbe4d5b3b79629f8be5b47c77dc6142cbc2a3782f8a05e2cf835a0edbafe78d7b99b8a9865f03524fe6fee9bebf0370a2749f2233f1527d2e0588b0af74933cc3a9e3bbdbcb602e13ed5d7da8d34fb936b27c9fd2ce06f7417c6cfdd9eeedb2a693f8bf36c835cf93e1da8ebf559be69914bc6a2ef70a9aea4ee8babf37c2aa19fc5f53d3e4fb3d94d8319be91794f099637654956982c9583708e1177754bdc2b299a02d17cdc8f7da1b3e1573))
(pk 8 29 0x2feccfe4838d0a9ae9a1d949bc5f01f534a868beb28a1d9788a9a1f1ac3b0a949bc5f53f6788a1f7bb4c10c1759edf74ed9896464b9b9f8a787d4c0b8a35cb7985db750a2f99c6bf772611742e2fa3e2f5b86a869fb2531accfa40fa69fe6717d7fe259298ff150ec6b2229bc4ce2f8543b2ce786a3e359cda204e05bb62f99ddd53b559ace84ecf24fdadb52953cdfdb17cce0b1f9e4d63b61bf95599ffe21db64f95faad51f2b56afa8c593c54cbcb234fec0d7a8260f9af88764ff788fec6b8320d351f3ebb6b59baa6019ba264485cf57329ed728c76c0626e1174b80d3fc5fc528736fab2bc531acd7dac3))))))
(br 186
(br 141
(br 104
(pk 5 13 0x167c4bc0f49ce3c86832581bb4bef7ba36785e442fcd29)
(pk 9 27 0xbfba1d91f2589dbf3de7f7bb481e5770aea35dbc5f47d6487d8353f09e78837d7f9ef599a59da21f8534ed249feb294da1a4b6430e29a6724bc44a5f144fa8fb84bc4b27664949bc880b3165b8451a5128fafe8a6fd9074a47f81e939f4b6bb44df896682fc7c21bbb9ef33927b633c4359da2249a946a41df8a3a517113db6d5fa7a3e929b4df059ae2f9bc3a05a58bcc95d89e157e02d2fbae30fba52af17745e6f51ab124947f7d0b87617a597e0f5587c594a7d2883b47c372f3781eab31631ef7195ce7e1d0dc8528ffab04cc5276313ab075cae67e6718949c674a8587b4f7bb9af4bb41d4694145184e49cbcbe51c947a35a28616d56e6490ea786a68bd2cc86636f1be4bf598cf4a55b7ad6a7aeb9b6680c5cd10f813352fa8eb70b8546b452d90951df8c610d48ab252f83b0b97897ee118a6887c1a8bd2ca8c6b2d85c85c77e615fc4ba452c90dc1aab631fcc67d9a3868904cbc1db1b6bef4cc28c4681bb628140f30df4b3d1afc03e28543b0f8dfc205bfc2fe781a496d35cceb74ad922bb18d6e175da5463d205f081e94bb1c4516d61f4c28a42b1b6b3cf17d02ecaec38933683eae1e9dd0bab1b))
(br 111
(pk 9 30 0x7d01e3ec56798c86fc2f2d46fb3d7e8702bddc30890b260863435bdc8407d09af358bcfea64b4a8a77e39c535fa449262f851858179e4dda03fb46fbc17c3485ce95c62e74874aad7b53fc920fb3c1d728c0ff6db4fa4b4a259566fa358110a8fc4310a4a5aca316a17c371428599e359064b11616fcc2a9adc950b6d4341bf42c0b22951205ff3f2999d87b669e873f3d3982de4345e836f19ce63d28a8eb598612d975a42a359e222f3392dd1aedaf8a3c33251e1ceb134a57d66bfbe3228dcc65100a35a64f068e94f2896c96bfb11694a978eecc27f98c9da4e099169cf33c9456693c3a28fa32bcf519768953d867a0ea860af18473c1bf461464eca21ff90b0540b1a2f67bd467f90eeeab84d1e4b1fdde1f1467f62b85c09ca7ba32b8b510c448e2360bc3e266321cde10daf41bb6cfe5)
(br 101
(br 92
(pk 5 16 0x2f1acd3291d83b6f31735fd8611107c7df7148aa681e7f8bee5)
(br 86
(pk 6 18 0x5330c6d2a21c3e67ed12b75dd31bf6ace317e9368d037a5bc1e94734c283def113869524a1c2e8fba30bd1f28c51637183773f0a36214634e9ed254896f8342b564d72178a3e5)
(br 104
(pk 5 15 0x1b41f9840fe1afec7f9468f86e6353b30d0ee75c2bb29df46f7885)
(br 120
(pk 1 0 0x6d)
(br 6
(pk 6 21 0x17f61b224f5c228cff30a214448d718e7dd056a61fbe90e1d042b7ddd0d9e944c6ab31853d3e94ca51e4b36cd491275f71afed7f563e92cde44224ce8c3e57)
(pk 9 32 0x86172fd30c6d7fb2883eafd1cc26a634b0d7eb9d4aed65f4c1db7c277e06d58d8a3d5d6a02b567374de45fa1d3c06dd30545ca743ab14c9f6ee4c36e5f8dc3dbb0bc3e3f746214c60fd345f1d06e3e2adefd30370cff643985477359b3cb61d31aacf8c10c30ebe3a310c10c533e8aa4cdf14efcd7a97743b111f8851d3daab6f1d18878503b3eb68545f36b78fd1f0eb04e08626bfd7c10a567ef61a61614ff2d46c862142ddc7f695bb87af7a56ee3fb25afef6a32acff60ddacd7e0e655a991385f8c6af23d25a8f43e9857f4d8c1feddc985f4566a76bfdbcfd566516be8fba30dcd61fec35317ce30c34ed565fb6a575f1fec698ec71f460f8bd30975e5767fbbabf615afba6360794637d9606fa55cca64d3d0a8a63756222142ddd7e8ff650c430519a5d3ab0d88afd0862b5b8ff635a88fbd18732afde5311248850d8a32b33df56605fef9846e3ec7daf96a746615b43b6183eeefbcff74d7f6ae2fc921b6a734e8c99ffde1a075c882fdd21c0de4b7c6f8b5e99572a724ff67bc3e35ee98f6adc907c6c2f33dbe513fc26378621c2183e26ae559fe571e8fe7321c8549d1b183e0d944ff24e181e3b035ab1b17c840f69317bcc6de89))))))
(pk 9 28 0x89558971f0d82ec59e32822890760be9a6ae4bc5f418b50bc4497d72836f8a26337d06decf2623e112f0b0fcc4bf44b9e7d2a35ad4c298bf27aac6133c43006a6cf2a341994fa17e312b3dfe12a3ea21767a12897c28c1e8302c3bcb098280f3d3fb0dfd09a98532f33912d84d882f530f81605d5b7c279e03c6ad60ed940b658769b099d56e3d2f10b132e284c0b0fa6dce8765777492df3fd6b098d3f81e944dbfa6242479124b3c341f1965e943d5c851a9f6c2c05afb32ad69b216f84cb502cbf535acca3598bf97ee9b0cdf0d315accaeeb9816a7bfc1d83098ed0e1165a1e7f02dbe1ab7315ac3b32e912c2897c7622a4255147868a6c4856e6149bba2fae4bf53f1e94f178b897061373618a2a6ec261d8f4d52509e90eb92e3019fc22a63107be8a829fe42d56361b98cae837bc4ea4e55b242f056184e5415cf5aca42635769a0f99794e3076341b850165f378764b5647d8662845384e33818f49afa0da78950e10b1251ea9e7d699fc1b175b81b0bbb02cd4e9b2ed))))
(br 86
(br 112
(pk 9 23 0x35c93f4927b2ca2f235fdceeea387affc294769ee86b8bb124f24f6be649ddec94def9e35db51dd93f4bdd2a0a0e8bfa31bc375e638acf5303db4deee9fccf9fd2615dd34c76a399fe4c2fb9dd6b90e5973e330a3d1b81a452f3fcc97bd90f8a7e9318eed7cd35fd89d815ddab092c4d72fed8dd1bc5e463e57d661b8376b218d493db435c5fd25339f18d4b2351d0bc6e51930dfeeb2da4f3fd2ac256ff74d7249a73c3dcb33c9b13c86ff75965351dc3c664f46053ca1e5b6933b2c13eeb135c0acf438c4d47f2f32d27899ddc3f02b8d472fb8f8cbb2f2cf14f9453353fc960b8c267b48be92440eec575ecbaaa792556438d4ff12a587c5435f2c0517d93783768b60d02c61ff8cba50a7f8c75617cded27ff74ab593fc4ec1e146a394590e4e08851d9e351c04ba7fb696661559bf3c4a0d22a781ea392450aab3fc6ada7b07)
(br 52
(br 141
(pk 7 28 0x5171d3c625a1529bec313b0ebbb8ffe23f85102cf0ec060785d29dc0149439c61f05f4b644b21417c84ff3ae6b92427655c33e428fbbd566ce2b3ace49289ff18768e5967f741ff8d9ed295922e9464e21e8b432681e77ab068f3c3b614df635932f48bfde53ceefbdc961992bb70ac88907b6a0d0fa3fdb0951fa1aff69f688064f3d418632f9ef6515850a9096c2e93b681f7ee5)
(pk 9 28 0xd9f3168bdde4ab77cf775340f1c694bebae3506b5c1ae605f01a5d2a63d02f64946a3a692f19e7d665668fe9614e31da8e737b94cc91790e1d41927b5d24719474a9f560925f4aab5d71e874d2d76f80bf674a576de5ee078f7b2c46a4974d34d2cf21d4ce66335d0689069a52845123d3a6d75585fee829b46e35c0f17efcb21a4a1f27c4de3004beda8ad1596fb8487d2f23117d2bdc026a1deacf3ca83398e3d2ab530befc2f1b93114c908e789d9c20ff4ddb3996468a7e78c0f9b507ceeeea9e777685ab1e862426fa55d3c96a0c54528f45e6fc7c07c373116a214286c46e4941d93dfdb2cb7c7a1deace347cc5cda14c13b5f449962a9cd1f59d43d96d7d472e86945678c74f28a87a3c3a030ec7943ecf19c6a22faae4f1a9fd249e54cdf35f9e351287556c462845c2fe515))
(pk 9 26 0x9235f2cf0b8f3f2ec9e93b45ef34a5854a249fe425c1c6e1ed94a03a96551dc5d9e2d87ea7b7704b1517d25146a598394fc2fca96c3abe4556493c1d30992a37e2528ac86e64d6a10f7e1e9ad1c2894c55341f2fdaeb267c1cbfb92fe0c731b9e593c61473d491a45010b7f677418f5743d90a658fc3d9383e0ea89924529ae42e733f8096d9ee9a0f8dbe74c1d2f631d3d269da731307f1bb4c707793a62a0d45507bf1c63a6351ca25f1557e37c3ef76d1599c62e2fa98e3da0bb6a598d244a536d2a8da31a583f4c9856a336b8e8e35fc907bfbae4db9207d3c177929f2835078df0efb748a26de31a9cf3cdbca0ab151c3a5ff9b91c92eb8d37c5f2ded53c2fa5b44e66903c54a67b563deb2e11fed7f664df86b6ae44ed8610a2f809bd4f4abf51c4a871ab0a512fdcc9671a99fe24f5d51cb50ea68d717d4f03cff14fefc3534e7562583544a5f237b4afc9d98c1a8a2fed3b8cf9879461)))
(br 206
(br 36
(br 104
(pk 5 14 0xa66547c2af75fda6176da44ea0e2766181f790ab0c4376c69922f)
(br 62
(pk 8 24 0x7bc7713e2f8ea5c370c2250fb8c1a2fb7d379adc66b7925614bf41da38b58ba88f77be9276d3e96a35f87707cde893689fbbfbb0c41dbebf2492f74da7d2853dcf74a7317ceacf9ef534a916fcc937e583b8e992276526f7bb9b4bec31843e9ac945eb728992276c3986c87f1af2c7a0794d76591347929d4fe533381eb5bdde3e9429b54783ec3144ee5a8c5ee1485325fd32bcaef0a2a0615221407c54bb7d614a6da37ad63e8fa7b145f0a9b49bba5ad4cc2dfd910c6d358429c621897615f44b94285fa5132b04e1dc61718428432999f2dc3a417c8502b54658a9bc5f20e04944b8e8bd7e4d46d15bbc944a7d3369ef4a262850ddc61d165f4d659535f94fc1f7d665910c4bf4c358a84a970c210c5eda51c1f0abba9251618a3ef02c1cd5a78dfb9)
(br 141
(pk 7 27 0x50fa61c5ef019287687a27efac4e4d46d0a069ddd306e94fecc289fa4f020a9fc14e9e7215dc6772767bb8e8e3e8be7f25938340474c93428d71f0971ad278d49def5fa696527a6bde93afc95b5f4bf4219e9aa45d10ac3a9f658d4df317bd2768978984f5c6184389a14ee1d3a6d11dcbc351db9b49f25acbeba669e48fac492179a90876b7348105e776f8d79dd2afecc951)
(br 111
(pk 9 32 0x10a176589d155eeda9afa248fa7f45e3c5f34d2799d7e22d224886bb774bf4a625d77346d52e967a1eb7cf3f0e210a2f89d688144ecdf2607de7ebb132d46285478a8973d4c23bb6ae4ad6627556eeb3a5133ed0850c253145f43d4903ae04e69f3f0697c0f9783dcb151eaf3f07da24c10effde3eb244b809d6b28a4f0ddc616ee10aa78614a0431a451ebe89d96f4706a10697c5e456f943511f4570c35c3899dc6fa0bbde939290b7c7fb13b129e9a4be1dcfb473243d10c7d37c2a2fa5c6bfb8d0a57a4edaa55f4c9619ac0fa985f35efc27351217dbe82e1ae3131dc93be9ff2d3e6dd249d6a32dcd72851c6352996da029f33f9056bee8e21de5bc1acb2f84cc3835c792c1f79f86132421842898d7c325f70d60f8fb851313b11774c9379ee943427e361efe52e4aa38972f128aa4e51142bde10a229af3f2241bc33255cb747dc642d5)
(pk 9 24 0x7708634da437fbcf8e6a586791a6d10a7c5cd63981e6a3ced6180a893e7347cce0a145a61adf6b992696523ee318936d48913b324a25fa5f0fae669b0c3e37c30b4978fa3d7befc9432c3ae773fb922a0367af7b5d7edae986107cd32ada94427868a691307e68bf155ba6ca293bcb3ad6131f50f4b908be62ae6492a98df21e629f7d27c69b5c8401da5f1aedf009d4c93979c138c23fde90be94024ec17d5cdf4c2b9043bb0db4ade429f438bc8a141f47994d7708faf3d34c235875c5f6cb3fd82797ef03fc9152bb852a2f013b5ca6055ae364af7a42944d513b0b773dedb86985721850e6481724b486e5fa93c4ba257ed7325b5250867a06a5c2a2f1476d8ac0f4d7d24ef7b0c61056fec25d251261c9e0fafc5317ccada2f24afdef57087a3ed717399a4768a25c544eda25fa5103b1d05074a146b989bc5ff202f96fa4a1513b2fd0d650af222547dc3bc9e2246c99936b34b0be19749127d145ef3e3ea996e2a1dcbd7e0f88925fded725002778d65171e924f8fbc854da5f274f)))))
(br 141
(pk 8 21 0xeec30557d17325566705caa7f1a8a378280f02ff0046bde9a624268a5e4562774ee8a150ec4586eebe89d8746f9f64e0de99d33eab9b5648943e3fda58b74b0a9fc563510eff4537c67ab2a302896c53e011b35cf4317d8302e3ec54b210f4081e7fbf009fc7f261a0d9f5b8262a3625d854a25d5c4a1f0685f4a844b87ac494964920dbebf2b9f592155fe6d92c92ad63d338fa15210ec7a1af0a34938e84d442610a697d129784c77de0be0efce989ab83fdb)
(br 68
(pk 6 19 0x2c8cb154f82ad7055be5597c68591a2e35dbee62adf8923ba2b7e1dbb6e9c198741adc044eda237e92c4bd3d72b5aec5f456d4364aa665aca8ec35fbcadc0576b96d4364bee7bcd)
(br 111
(pk 7 22 0x4525124df21d7e670f8e4a2b7c0fa50548978974821ceec469db2580fee8771a188ac199c17a3992f77d4d055ef570f89a61010be1bdb1bee7eda99cbfb49061e7d75df425f799cfa8a2852f009c4d6a3129f656ee135303ec90be4ec7d07c711f668ff6574b8442734d7217741f7549713a7bd0e3eb7cae35e182ad2192388c44290e344bee571b)
(pk 9 25 0xd82a96151d8be37fba07afcb598764473675c9a437773e982a25be8da7c1503de5fe9a25cca356f27c5e040eb9480a983e8a8ed14d317ca6512aa680a7cdfee4cc30d4f928c3ae4df49c3690a64843115f9255c075c986c3e559cc31736933a8e1daeb9ceb7cd21d84c719f14d54359afab90ef2a29b0c8437754df17c9731378d9d30d94c85215ee2fab83e258fb577e310b8a7befba8e1ab907d7e732f1552144cc3079fc5f2ac685f1b14f48a81b7bc5c6acad7136698bc5d15eeb5aecff2903d4f4f802d70d0ed140f33892e6bb7d210bc544f80bcfce7e4d283ba7c9df81b5ac5ddb25455d854c54c6bb0c4ec85dd1172404e10c38ae4c976cdf24afd761b570543e87068351527c5cc498e6df055b537cffc315426d7220d854943e03e4fb60fad793c3af20415115ad72a634989332809f4e6bbf70082a2ac763fcd6656b8099238a611cee427d31fec0ff6dee61be86b6709a507176e9e971ae21cca364abf07c4572ae0a04efc55273246ba55b57bbeaec6fe94d83)))))
(br 141
(pk 7 21 0xdb0caef79241f4d259fc0acf47c96ff15ec86b4b99e938dc51e98770d648f7d974c970eda49635d13de3a2b8da523e1b3d03e1ea586d1536ac1ac61dd10a4b86c683e672595d34092707e0c8a4a57bf1283b0abdc1e67d903b5fafe2fda39afdfeccf4d25876078dc5157934363e2cbdfdb8a33f193eae637d)
(pk 9 33 0xb21cc8b3e4d4b3cce0795df56b4d34a0c6b2bbfa4fe79be4b5acaba7b9262a67912f4a7fde7bd0e1b81e9abb77410e0ccefa21e558635f7d4b9ee53ab005f4d2df47da2ce25a8736f9acd267cfd96b802f76798bca980794c6b68a0cceb3a67ce64e833d97740f16a9a6927499bc6a835ded416bee027337d3ebb68a29e99234d94ed83b4f945145d34de6993eae358d069e926b59fc3b591aeb34f0dda229aa9af67b9a3e39c50777667347dc736f1ac1445b24fe7ba6225332835b794d64aeea86e4bb5cda9e965be076d7351b06c1b7bd90f8e74702e34cf0ecaa6f8d4a5dd2b9307d4f2d6e7e8fa533c951dcb68a4b27d4954c9251e80f355ad068f8b9941fbf06bf56a2358afe30349816195c4aa62bb0cc31bb3a5e506648f4cabf2f9a4cf1a6bc99b6591ba0cd7be84efce6171f47d6ba0d7e6bc996d9ea61af139e423af21c4d56b5a3e1b146bd7694d70f9646b875c4c5f7f2fcf28a1bb8df48732928db1aa435c9b920f1284dfc969b28a2bde57658ff2f83e439c7a5763b15))))))))
(br 174
(br 136
(br 107
(pk 7 27 0x9e3baa0ba49fcbca61879f3959c4b1e21cd5b531f698fd65bb7d075d83cf59ad662b314288bbab76d49617a5c7feb39e28dfe135db51e0c8d9cc9f1b6cb2d1e7f4bbba3fb7c4503dd6670862bc72f5d9cb342fda8e62f4f8434929c98d1ffe672b280ced07461793d036dc5ea3994968f13097c7bb1ac44c537de75abf)
(br 104
(pk 9 27 0x1ce5787e44e0b0659de235a9c9b0cca4d15997cce70768f1469e91fc0f8384eca1b3cf8627f68afe889f8c370ba9da41f9a9d429e2af28f074f8c5070643747a9c2e354f83cc3f51c8523f42ab4178fd0784315fe2e70e307f38ad4e1f86e7fdb3895ec4e27697393e7e0d39cbdd637cf9af2a79b294773e851b20e578bd474a329db1a0d9f23dbc1a0f0592897838d331a3ab76832928dcc87e26deb3ad2e25cf12bf9bc650fb6ad207a0e67cfabd5a10c7f6848a210dd4e1d718ad360573b4c6b0ec69e799e6a9a02c75dd2fd479788a553f8da6b6c1c7f17b29149f638d39cbd4ec1912fb5c28f79bc4cae603c078dc1ba14553b0a31786c787e4567f1a9c6747886338640ce3f6fc83985fa8c7f6c725c51ab5e22f2147889c34f14a1b814cead738bf218a742cb9c85545dae1113c79308d85e4cb5f6c8ac3eb12ecb4f8acddb49e22d22f146ce234954a71fa8c985cf8e47e72d0aadb7)
(br 117
(pk 5 17 0xa3974af249fcce5dc6b792583e845e255e2e36383e7f338bd9e4ad31b7084dcde6bf)
(br 76
(pk 6 23 0x3388ad31abb2481e840f5d9fd07299546acf595d13774db4f017841f178d72229df9b5179c4f8badad28450ad7b2d431bf4f71858341ebf5d89bba942ee7e8bd2c61ed226dd6b)
(br 90
(pk 8 28 0x5e9f61c539b2184376c973f8f4d31cc0f2aa0ed2c3da34daa676c96c9b4e63b7b85574f6a8e7f179a6b74781e0f876ce0c2954d9fc0fd903c5e8f0864a44b5c6d5303cd4450d1bee8b234219fee76bdee2f5b90eeb114936f084fc575876733f8bcd315b0c2192e34d71a659184a6f26baef69b43692e122a3c2183c1bee8a635a7d477592444feee8766fb845e8f03d9cfd1286b53f68640ebc928b526ee7788340f6967bca5c3d73874a14f25d41c6a4aa50bda7f0d587d64c25664484317cd13e0f78aed1534364c5dde4a6b2f747b9c0f70a68d5afbb64b9cc4cd74b)
(pk 9 34 0x1c6c4eee5ddee085bfc73dd61851947f69b4c47ecdddd3383f6bb854f79f8bc4b37a9a16996c0a7f6917895be25cb12f99cd073fc53cf618943f14c283c1be11589442977e5fcd74cce1faa6a6954d76e6e326f344c8f43bcda48b072d8d4e9cf9e4952c0d555dc0c27a50a4fa1eff06b393e2a8d6f2283b73051e508d42e6fb5e5b4fb499cde8f51c369e4d39a0e2aa9e79340f45bfda7253e67a9851ddba6bf0f41e26676b859b4770de51a5e8ca78aabf9a53f3926a50ec2f1890e2f8a93f33b394b0abe45e4a4dccece527ee8dae1c5d6b70c9e22183f6845e25698acce254b11398d4a7a9837cd640f18db8d7bf1b0e29a8933c6f3c9d31ad31310a98de0f0198a97688bb6fc535df0913db1c6361e90e4a9085c6a1fa0f3fd86e1730f54c26df1bede5b02f48c60e1cfc80cbaf15b99d4f43e7f6853c55ba1e5b4f8d4ce6fda0a02ca7b5e62669a68adc39e35cbd6b07f640beb4b834d6e7))))))
(br 146
(br 104
(pk 8 28 0x1fa6553cd75978b8c0f1ddc3fe750caf5c9fbbccfd2e5fa93c4bf195c3fbf10dd07b406b0edf6b3ceef953c864e7ad05894650d03c8fc1d3099d9697086b2518356b678d55ac3295937ed4da25dcdce93c37679073501f6b30865dd8e25da64c4a794b908d428f9d5ab72bcacce32c8dd1e5faf163a0d5a0b285186258396f6907eb338979547898431bc94165535195cc73dab3fcfc9a6d6b9bc0683ac8987cea92e5e379cc7aaa9fe5dc168a0fb3cb703f3)
(br 98
(pk 8 23 0x1898a9e7b0a4d674d876172dafcbf7f39821976d2fa3f12e6a21f143b0bafc1bb38cb7d1f9789a5e5a83a63beddc42d0d7244ed7d7e8ce17b9a0e551ab497eaddaa1fcdab4cdf0ec639e4b85d7490c6d98b3c6242e486a6d289f97ea12ed34cf62055f9f4ea6a9085c3bdbc850e6b92da68eec305913f19aa351790aee2ee6710fdf4f707f14aa5b62839cc0a12e3f1a79fb29d3cf07742ba3cffa61f974563be90a855d3ef1abc50ccfda14d516a7acd6e578eead5faa2453f81a8d7ea0c89cfabf42339e328d6e34f3cbb8d45a8a5443f38e6cf30b17f9)
(br 90
(pk 8 24 0xb70ddaecf0d618865d0d77fc2ecf05ed42f1450e6d7690794f14c9a6dc92892436687e86837acdf455ac0f36cd1afe42993cf6dce21b95492ad1dc5a9aa8f86b6eee6971b5b542cdc96cf659244d946fa25062ef09ce5d2989b2ccaa474c1e5b9eb2c5315a5c29a448d59e83839e443a99101e5e06ead7899f8f4adda777b6a859e0b36ee6a2f1e51f2bca285ce2973bcbc43bdbb80f2f67a242552e53293fa18f069a937db53fa117876cf3cfcd4168f6d1ec9e2956c1d287f6190a7340bd0753ca610afe85da41e651dc37266f8970fb6b5c172247927ed35c19b21b7cfe68e635c24bc50975332a57d)
(br 38
(pk 5 11 0x6b92b79ae7fcf4d553cce0be799e4f68308bdd64b7e79b692cd1ae89)
(br 10
(pk 0 0 0x0)
(br 24
(pk 7 22 0x11f112ff876276bb338a301b3d67ccd70cee6f265678a1437da31352cc1c06e5e5d6796d12bb1428d5070c2b28f1edf8e70f2cb6b0d091f22a10b8999d1e35dcc449a893d12da9ab073cefcc377701ebf2f0138daa2507179aa379a8abfb0d3981e30e9857e8f259ddc04e28dd19aac3b598ba6ddf8c5e185d181edabf26a3147e4ed9428370c9db3d7d)
(pk 9 27 0x22477758fd9e1a39fcd8bc4bf52797fc6ed8c69d9db18475bc5d1a286fd31ebeb35fdafc50bb6861de1e42f5181a2183e69912651785eced23126678eeecfe667f197eda6b89a0ec333b9ca15747af9a25e2bf754c4ca3d0b96db5a4e642b598d75f946c31964f2432fd065cf1f35eb702afc5e0fe42b9daa1154c8f2903cc5ee0fa135d644ccb7f4bc2fbf0aa8ad7cd50fca8dee1a376191f7fcea621783b4bf8c78d746a33f1307db444a9aec5567478d71ae4dfc2fbf113c635a183f737d0846716728949fc9ef331298bd147e1aaee49f6ee8de22d4eee5fa18ebfc618414a250a1eea8bcc4eeeb75d0aca15b49a8fc85de1b88528964f67ed12e5e4495be6696f8972259cf5192f18f18f0fd124692afd359fb47a8320c6110a2463e60c78f3d4c18489d0a2998bcc534a732ee90a67baa2b029ae2293ccfd7ecb2ed0c6e2535097777485355e42e89f944f393cbca30b)))))))
(br 141
(br 86
(pk 7 23 0x355388a87f2fe551e8142bb24b0d52fa51feaebb06a2cd0f6ff69bc632f12c427f2f8ecdf10d1dd62b92a8e116fb2dd62f37bbb9e117689928d5ee0f3dd15bd9e06a5a3a0c4bc2452267f253e6baec226b92944bcb2ae3fdf8d8fe6f35cae90aad17d47678bcdf67)
(pk 9 26 0x36a2bc49f525da90d48525ad6e135e865e17d08f41b7d0378f64485da94de5686dc2f10652147adaa7078a395f693e94bb6e5236b2b59ae2f9bc0f3e8323d215bb21b85b5214ad4a214294501e4a367773e8f686a76d93c78d0dd3215d95a0f17cdee1293556e4a81fb52160c07888bc1f6430d949ceae6f35cce3eab6ec23e222d6b7c112b946ce313f1f50adc52c790b861c6fe561d1e85cc6ea83e359a7b97bc5760fa24b6078d527a7de485850bbd14fe9f1135d35cef3fa1a4f2f8d71b7095a95d689fa42b21b6df83bede51ae522bcfb492c922f81e2f4d29d3496577d05e21c6a7df306cb2abacff614377e03e9a194a5bb68b2fe252f85f056932d8b0c0faedbe7d5706ca147d2f0beff219864d10f94032955d7e07a4f4a8610863e83e1a6f92ba67fa246fb69bd2a07b859cbf3d61f6c7e538a315975141b04d4bdd652a2f8f49213bb252daa837dd1ca36fe37e8e25ada193e1b6ba68840df94d71b243159252a9a4b538fc790bef730cc3a8f4328e2e25eff60c9cb214960f34a93aeec07924962fa9cf42fe798e728d67cd1346e9f4a72a129eb769f4fd))
(br 171
(br 86
(pk 8 24 0x42dae305f8a299298cd56d422be7f3c51538fc2f8a714144a1472ec9ee33697d50a3dcf1434fb8f3d5199fc442a72aa8e7f6176a3244a54fbac8baf1776771a0c4de6a1817fa143da56537592b8c4c4236c4570d614e362173fae5064489bcdd7349f2983cbb0ba7f289aed7c9ece27568e36836721f9aa6325c90d34bc22b3daa57d399c3b2b91215ab514c6beef3f7795c90caf3bbd0d722247e6da3c85)
(pk 9 25 0x9576dae9a86650db928c8970db5ca2ae464f46b9495c922b8faf35376651149a538ca28a522f92bce68770fb07862ba5db5249060f06c1b7dc725b20d9e93e531ae0f1137c57f306b2734d0a94a22be9cca3f2c92a115ca283b719e039a11f17e87064b1436513290adeff60efc6b968516a8fb1cdf2bc95470fb0714854eb749f2151297159451f719749a8c1774289bfda862bb139a8550d7202790a7772ec9d8f4dbdb10adc7a6a154c2928a9dc6534ab6ad6223ba4f47cadf452dace2b948f45e7d2ed9ec82bf4f6c50a779e2114e2be8bdee1dae98d3095893b76f066389b0c83b20f09a2f9d682fad418881e4a1b26a37a8c224efc412e5f17d6a7c50ac34d2116e9fdad72bdc6f3f0df28c451daeea9449bd64d566e134cbbae5af94f3c6b292b13499784c1e0dc506c7e6d1a6d0d94c44d709a580f1a0d8139b66d91a6ca2281e3d32944bab3b4df61d69ca35c6de284517ba8e490d6bc0a1d954df17c96e117b687e5de8ab216af11b09cd32a52edf4fd))
(br 111
(br 191
(pk 8 20 0x15ce5ad2d63d0fdcb7f625d5abfb0b321f38e64cbf2fde6e505e0d1f2147a5e50d6e032277a8dce5797fe7ac1f8d906bf24b9d53ab4177e7fbad8eb594dfd9ae89106537f6fa20cbe4b5b86c5741e3ad6f256a94d9f0fce65f97cbf3bab56b10be81f5b15f1ceaa94493586eb01afc845f2b73e4f7297e5fed33f3cd899ece16fd8438dab5d69a05912adbfb14932fecbdca6b9f4fd2fd9e0dc2cb6eb6397642bf5772a684482d7d94dd52f06d4817b452216b89b95345e7e9066ba692e428f6d638fd7d312210beb596b431e7ed7e1b2254f35c0f4a5f867f365adc8324f54eab118f915e1e5e5784ca6e67f3ad08a65f108a79e730ff68c54ee31ac84a1d68a70c1344b6e3be80fc79fd6b0bc6c852aa9b56e627f4d1ae89398bc43936f)
(pk 8 20 0x8b2144a03ce7b45e1644bc91f7e1dd48954cdb8e0ff9c449adca7d23cc4da16bb14e3e73cab915cc87dfec5ab954ea38c5081e45029cca662f23f31d866b10db8d8344a63145e5fa5ad6729acbfcf3ed688a422257ee7f3e6a94caa1fdb99438f98c35f95b83f5f97a33060d1307753c6d29476b8944d240bad1294de48b9e0dd1d4e3dc7129cca4a60f1152b7d34fa2551ca8cd33f9a850298fce619e9f5e4239fb4fd))
(pk 7 20 0xadee124bc69a1527926623510cf81fa94fb795a9f37ca87d2b5307e426b1137e17afd3e65311ac6b4336cd099f4ad731783c1a25c352b85340cb2894bd8e0f89f28872b869ee5e5879f2fdbe530b0aca6bf27f6e79f4bce69b4fbca5407f5519618d54e620ef696cad058e6c4a1cfb0fdcf7315321f9e22594448d83))))))
(br 190
(br 70
(br 123
(pk 7 23 0x1741c3bdba4d518cd1378f36cab84d25f36a9b2dd64d79759377b94c1913b64d283a511e9477150b095174a89054c73b00bab4a362986f9ca5866586be761aa376b84678794bf9923fd5a6c0d63a4262a05b6b2d2896b4abb90d72a253fcc367f336ab49b9e454954cb26729798687649f4877e77d6635cf9b5a4a65fe51d3ab7d)
(br 179
(pk 8 22 0x2c4db3b443b4cc96bcb3d639a91fd649b9c0d7f0dad6e1258560e39dcbb5bcdb659dab5d537de62b37090e1505ad617cf295320f56298a63885d64d30fd5a0b614cf83a3e53a42674c3669aba0e9afa1ff6a54db341f3693137e13e94aae3c5595aa7d21f98ed36bfa3cda365f036b2163685b9596d7ad69a3f4c54c29d59d5bb1514c5cd29b82a3b568af1e526f34b6b4cfe942d85c0b74c6b95d7b475ddba62746cc914c7bccfa615283756f19f)
(pk 8 28 0xecdb9eb5a6e693ad9e8f0a9d63f46ecbccd27d79464c43751d4e1532965e67d6dcf6bdb65585c2a16568679f464ac68b3a456f3379cdbe678dba268cd30ef49bde537bb2d633d4c2a6b9a6a3994a46b37dde7627cae0e6961469c2d97387695569372937a0e94e481db6baeef3c6d698d379fc137eca7a41b4a137d30720e7326f308c8689fc415b91cc2a6f41d90c893f99cf8f903ff71ac3b9f0534a9f7382be6ae0fe0ef1569775fed9df4c57348ab284dd9fca9f7941c8925643950d7576e298a74e59cf4dba37392735a0e696f82de405ed32f886cbe41c1fb482c83937cf0194a86f7329bf69cc1f314d9a66d37e76db1e9bb85767acdf598389fae49b6d174d90c8924bdf9e52ab3685b5e2f9ccc907d4c37b4959894c945c6f6bccbe60fdd7becd)))
(br 54
(br 141
(pk 7 22 0x2d2863e9d5a572ba37741f78bfedd26eb2c31167603ca2e106b1bb03d0ee4a7c1b6447952a7f85aac67a5632afa670ae8fee178ffc6ce107d3e2252b37e1dce1bf0dd4e620fb21974fe8fb0c92b222ceeb47f1126ead676ce0d896a41b4a0fab9f44a634507ccecf3ecd)
(br 161
(pk 9 24 0x5cdf2b87f4dc57d2ff99daed5ae486d1422fa3b197a64da93ac3207d1f67cccecdfd789b41f9df84447fccae4defcf3cecc4d3761728ed27f78baacb43c2fcaa8c0646cb22a30edee52621bf34663c8970afdd34a14e9ab2eecb2d7e6f83f365fe6e4b75a8e69a73fffd6bc2e35f65e66314d20ab93cfc9e6577f435ca62d2fe5ff4d5616558eea2e9896edc967a321fb65ff3cdfb8457670b5b8af86115fc1833df85945866aaddfd0c814eb2ed1e47f892d2bfe0fad675c1b0cbb5fa3cceffb490e25e1abd79565da5524787719c2c446c75dd8644bfd086da9d75a0182867eb0f9075605dc9e21badfcf28059dd2ae5e6ad07c4ab31efe8bb8f4b1bbff1291147c837d35ac4aa487d588926f0620d30a3ec285aec1f25814a4cf794a41d59e48dfaa30ddbb7892ab5f54c28cb236ad55ad60d5205a494fdff33835fc4b9d8ff86793ac34949b8ee51696765fac4920d29fbff7622779b3e66979f08ce9619f960c4a4e290a546f3569446ef7e3179ba32580d7eeb1d826f7e1729c1be83c4a146fcfe495d95c2c51e512d91bebf0d15ec945d31b144765f)
(pk 8 30 0xb70db2a7a2924e6eebfe594fbf93ed374de21d80dc54f8d036cba3692a98c9f836734a5876790d5dfffcccf0d1714f841b6f5ac1a4ff9913cc4416df23de25f1ce6853670a6a7e78be630be449fd7906966d66b3b75d906f86fcd2172aadcd35f9bef1374ff74c11173763ccf47bb6b5a9b859da6a534a7dd6a473268d37b9ce51d8e6d33adbe8799c2e5b0ce8f6715682efdca159de73709256b0d0eceb0ed88173467879374e78892a6e27cb2b58d733781e5b70afd35d64a1f02ef7bf314a954df2a379893c52a8ee515adee1733bca6e5b2ce79654cb38641f088bac53d207ba62981fe26bc3e9a111b0ec95f44dd944a257269e6f21cff7099cbab9418badfab)))
(br 62
(br 141
(pk 7 28 0x12e97596b4a1ab72ebaf4a1ea3894beeed5bddc28a2b2d8ee290eefcd2ae297b95e7c75a531e79fc3ff2ab53e63677fc6f0fac8ffa9453de12fae28ac620f5d9474abf2f914fe5122adb480c1f9ad47ab06ef8f59fcea0d8a4dd9da9ee8c4a16b7cf08a5fe9bc4ebbb06a5570ab2f86b101fe40acf1faa7add764a0fd480fcef94ff87c1aebb3b4577d)
(br 161
(pk 9 23 0xf2ecd23b1883c6efbc7723d774a03edce5cf12f93cffe0fe0c26131da9e5365b3c5f70b381629e795e3bbade6ff8952ccfd215e26702dfad65da281ee9a91e77e0f9249b99c0f7d12ab4df5fb485186a0c9d842bc913648a02dfbc92a3cbfb75907776ae01ea47ec1c7cab521413f2a4ce7592b7c3f36e3cce7f7fc0f62b5a997f06559777ba0d542992afe2aecaa07be85dd2bc976a586f78955c2ddd7e41989b241b94a4df2bab78403f3b23d2ff4539fd21ead1f33f533130dbeeaa6cfa0a3e8a41695cba44abf0ec4a6b3137d3602e92d97f5e799e77eab67652e99f4ffbf89be93deecc42eca1283cdf6780f627bc21d2f2ad6ff81764b5dfb0cbf83019ab2552a60bb287f837d003e3d89fca467a1e6f94f14660d96274833fb2cb65103ca6cfbf59017caf7b2c8953dd31dca55a94837df301e55a509a9d2759e64d56527f2ef3b0bb2c9229e9adc1f14b7cfa34bf2fd28ff6547baccf33d4fc4137ff214dfe761ab2bb0c4be9e6527f5d9f56588bfd8a776ddd25f85ab8ca36c536f816a37e078979453255fd9692faa3)
(pk 9 39 0x7fc0e3e6374495979a3d069b9062ee4a99ef3f9e41ebcbf2b9fb74de2a3a9cb6962573ccfa4479e6b2af9ec429abb9295cec4dd9e346d4ddeeced1e3b13e341e33b1a4ddbc1a533f89db485d064b27dbc9f079b6c85ad62fd0fc20d23cde26ffa9e731ba37cc1bb794618fc7d4fd92b90e1db959d94d4e5b695215daf05afd4d6b0fae6a4decedbe3699cb28f65bfe0533b15aca57e530b9fff767b982f3e6d29b94b65514f3d9dc3c3989bb175629fca6057ba9cb6cf274736f87e9377df2451be0f899cafe359124953adc694cfabf394fa52f72e94da21dc196c79c793724e78b21da8ecf73676f70b9494d7eae4f8fb9fa5a6077a447ed53d3e44ab5760b74d2ada924df0ae9f72a3d9d06ffd95af3cda2ab3bba1dad64b3edf96e340f3794f594f27f4bba264fa594a51fc9bb284c516f34cca8ab59152d58af9e698d67fb0ca2637755b760277bbbc92d36030ec89724b643bc42bb21ab76bc8fd224ce0b2675b4ca99e9267b7a3c95789bdc92243f754e9858fb6580d7635ff33ccfda0365b93ca29f08da63592bc0bf78ee0372e92ba3d28d1d21bbfa7aae5ff0ed1ed787e5b1f6ea80de33e252cdda93f803d20f33efcca5f)))
(br 86
(br 103
(pk 9 30 0x1853746154fa66b925c2bae2a5f9aee12fbaaeb0b945964b37c5556cecb3ee62459b14fba1dbcc7e869af1e17e0e25b78e5ab7f1fda635e7c30a51b8487798611d6bb9dda5d33dc5de2b4a32a22a9f3783c3197d153e47f29be4b37bccd3599533c2a1dbddca1751d7e6f03c1f464d30d4aa7cf2554a9bead51f679dd2fa32699763d9d8928926e83dd85f3922f944473de61d92c3417f2d56cf2a828e9c8f43915455649530ed362af98dda38a27e8fdaac5ccbe12ce90d2ec5f3497f15378570b7c54de4d92c3b6996654d3072fc92636922b19f2fcd77f0dd310d8aced56e17b85d473f83e53f4ab2c3b41d3e6f078340ae9439bcd707c15f301ee7e1de3e01b8792452fa8eab2ce78dd951e79e5d8a954ab07d3907632eda603d145f3fcff28d85f1bb9e65c55fa8e7f9a2ec9a5fcf019bdaf7926bf93727c1e111d934de6b8b9a5d34d07c06178a37cdd698df2aa683e4b0193899fe45107a999f9ded)
(br 89
(pk 8 28 0x37c8a83b151c3b20f9e052f83e6f9cc0fb4d1e67b785f6b9a43b07de4fe5635d9fc901e2fb48b64839cc17cfe0f724d7398d83e1702b3c9b9a7ca67ac9fd19224929b0fd47f31bf7645e120ebb570b7e24407aac9b9cd651eb904d370ba9cf50fc2fc1cee69889133406cce3b5ccd3756295dc26f81444d7229a79e675396da4df9d81d83c0a2facae5e6735d95c44d747cf8c3e513b0c2ad13aa7b9d17dc2e4b0a4495c44920f9e77679f8aacdf15)
(br 153
(pk 6 16 0x678a655df8ab3b19e87da35d37bb28b6a9ebf708ef47d19f31aeae67aada63cf3e8e26ede799f4d59)
(br 75
(pk 7 28 0x3dc1e536d4e50a307f983eab02aecd75f85f5701ef30df84552a9a17d0ee15db0cff74d5a9507d64d73383c969b0720cd7491fc45357f2731976df1d303c568e0dbcd766ea55c26bafd2147672889aebf5da4e954d4dc079be954dcece56f34c83cf9e66fa6b853e83b3b4515e91beff9e2bbf35935d5aab23233a9df915bb8df2fafe54bb5fe761d9bc675daae0e4aa0f3e5fcdcf)
(pk 9 33 0x2e4ffe5075d8f75347a6c370ecfe93df9898d2a33cbe315bda14c5488c32f855ae53d9e7f170977e0798a8e920fd24b3e0e539f23d2adf3a6eeb82751d3e575caef49070f8312d769870dfa9d68bb1b37dbc6b97c4c560fa4e1df0a8e3b85f8398c6be782b4f2497f2a2fcbe2b615be3f8b8e4c1da21da9f3e03f9d1b54eecc2afe28d78f1b44cbe1fa6dee939fb754924b9a67b4c2e4af5365a0e174fab4c65168e7a54feee855c28ac29a60792f48ff8eea63bad72f9fc1f4f8df172fee2a3c2a956235dbc3f4f51f74c6d2c283ef1378ee078d83fed07aeca603ee4b96f34cbbee83e95e5ab19ece8f9886135d5a6f97f5aa54d309a240a4b6907c0f41d3714fcf37c3b259ae5703ccf15ced64bb33b699f1e25e766f89b83796dbf33e55af0eee2afe7083c572b14da4153e31698766ff3)))))
(br 124
(pk 7 16 0x136d079374188bb655cde20ad1cf12278ad82a0aa6d4f0d34c3b8ba47ff6aecdf0ecd30ae7873f8320f3dcebb0ba3ca6686ddeec56ac259b42aa7e21fa3c4ddcd765da937d3478f9a69bfa49ad357268ff660e3699d2a1b7646748a41e579f)
(br 117
(pk 6 17 0x4daedca72864cfe4977f335c54d34aa69a534be5b7380c3b6b86ef778adcdf79937da378bb3b)
(br 89
(pk 8 24 0x3683d6e8a0a8ec0a7f22e76a7b68a8ec96fccf117379b5ae79b93a49b249bdbe3781e1f36b4ade7c696b9bf5636f4c0f6764ff2ab46f0f9124ddef78aecaf072ec3fc1eccd20d64aeffaeca55acf1135c1f4d5596da5a66d3f69f724dee1112972a6912b2ad0a956df35d765f01e28f076e9be523f85e2854ae74eb56e1fa4488ffde641cde9b87fda152a9bdff07d569f0db9ac8a7ee9b3c9b86c2a02737cae3f4c6d7036a6ec83907ab34ce6eb379133407a0f9d93)
(pk 9 34 0x5dc50dd10bb58507d1e6725d58216558aacd4ec6ba0c6f038b5eecbb83a28e9932b3ab348a9acbb0dc2a839be8bd1bcc6fcec9522691179a4e33e7615f10d7534dcda236443bcdc2cede226ecef683fca298be6fa7d07676ad774db4f1124a3cd7595707e5d74c53c6bf75e6a669876226f41d3f9e8fdb82fd58388b81bc1e294c57f1798ce9b87343dbf38e76ba0e0f19ca54a27ecc61d80d648965c1f3c925f378de6e92c6d068f35ca463ab676b734de62ddfc5f39fdc2fc541b5eab531d3e702a429ae9531bce7c0f0e9ed14c9bde49479a79e6f2903d3714d2a033d58524b2cfed78767acd272898dca699375935c6bc1d3eb7259bde653a4f34517d64a40f1547c4ab74538a36b5dd33195c45af41d14be4b290a6b60f2b7cc3f0e9a6fe61b5941d566f9ca5db735ca4549512d4f3b14b4d3e7bcba41cbe2957b93a4e56f63d62494f1af566786b2fbc564abe70b772ac9d34a934b4cfd49e67a6e29f9f9d99f06676ae17643da5bb99b5bc1f79cd))))))))
(br 198
(br 62
(br 103
(pk 9 28 0x176843b0bae54779bdc1db4c34c0beea149d361dc78de7a0d7f0761551cbd4f5ac89054658aa542e85276d4351ee4ab5b4a6a4478a7dd0b7bcdea7ad61d5ef51d190fd0b6b6af337b3b522f3f9dc3df76a4991e34c982efcd2bf288763590a298d962f34bf97c95032a477b70a549ffdd0b8bc3f4322a6349db43094fd96a7a547a28cfa3eef29899bc1e28ea43b0badc0a2f5acde4b25d2717c4ca7226ecfe7d146ad07d7f070ee15f1052153de84a3a46b5fda610dc422152d310bf8dd5ddac7a7dc718e863c435a0fb84de25ed17c7fbf6511e478d639fe530799ddd8a71a05d0a0d938a55a3b8bea7e0c82a2fcb5b94763c1c29bb261faadf10a347a8817cee54ced2acbca33f658983e0ac5259be298bbdd6b3f9129553cd3693494e84be0b979ca0c8f54f1bb92cbad26edb8177e83d902c3b29a0e05035a6031460b5979a6cdf298bf765b978a5f49bf10a45ca6621d65adc4c93cbe2842a443c95bdc835fcdb4f1a6692fb6a312bb5902898a4bc8f4dc2fcec6f8bc5c530706f89b69f2a5b909a5a653b59bcfe82c7258ea77562a6d4702b3b1ac4c875bb84ff3f8bfca2ee5eb5948f5a4544944c1)
(br 159
(pk 8 25 0x5f97ecb1d9056cbf155d8832792da45663145b085512099edc41b79bf076766b771bd77045f5682dc2c865125cce4c26fa3f41fdc18643ec1fbcf7b295a65a391496bb24aeb955073fbba2fc1dfa8e1a512b1293dfd69726c9e38678ad60b159b485d76e14797e8957f93c30b92f781fea98cbb057c41647ca96f07e60a9456ea65ba5ccbca7087f7ca7d5ad64e5c860f16f06f11fa4dd9da8e7705dfcc99a3c2173190e493e80e865ba5d3ec18adf31a5ba5c95c3089d2b0626c865147a8e5d25cf3ad18723efcc67d1fb04490ef7e7a5fa0d76a624bcc973ef2468a4292abba4e8ab70bb74ba3f4bf0c9067a41a9b927d28b3b51c971dd123e83d485305c22f81e33930be89098e2138f112a63f5ef1dc1932906fae49bef1c7)
(br 93
(pk 5 18 0x16e522fb3b0647a49135f8bf13528ad7b93ef0583eb5b95b4de8381e53)
(br 90
(pk 7 23 0xca6e0b5bb3b5d9ba5320e4dc7eadd19159a861fa0ce76c7685f650aad61332f29122df683e0deb0ab6aa1835c92f81f1885f1affadcffda170abddc7fa93d36dc8710be7e96ec7ac5f209d853fc9761b6a0b07d90c38a9e675c90635be296d17dff531b529b1e5131a6eb299c98f293f898fdb5c1)
(br 106
(pk 8 34 0x2fb695efebfb4b9293f291ebfe1d634beb26f2bf9d0bb0af307c7e99c9720c2d720de59520e3fb066f7fcd365f59920fad61756bcfc42fdd70bf867f8063183dd8cb2fa98363cfabf0cb1a260b37b6c5069e8fbaf0d77e3758c3fd866b3d4ad9d8fb4716b05e28d28ae6ddcc8f4184df4ad6c35ca3d883e93caf1e9e6feff85c26eb52535f8a8496d1898d4f45eb1255afe29533fa2a75b7844ede1f8325c2918d96140fa4947adff25d2a175d76d1fdfe3590c1ace569fa36c19beeea9e44e1529ab4b3308fd33858faaf06dc835b5e52b4daa42aff82cfe677894dcb86455c8541f49cdf5918b794e3cda5f1ff69dfa1)
(pk 8 25 0x6964098d21d25f0b8b2d34dd6e690795ac5654f25f58985ceb5b0f70abb6925e0e0d051a8f072fa9e17379a7ca348d36f0eb11302ace762dd64de35ccb207bfefa693ebfea7b56b02e9bbdd75b51ad09cda226a19ba7597dd1834a613749f6a117fdeb7729b60e0327d39ae48761519da0f395d79da900b07a3244bf81407add364b249a6e61d9bebb1be83b79b63ca6ced6b130f826eb77fc69bc1aa5cfcc627299d898068feb4d9fc962af3a27443fbb93762f7912cb78f99242e3d37c54d237ad64b696594b4cf39b3f9a499f49573137f117d94699fc154da4e8bef1dcffd903dd68394c5f05b3bbf))))))
(br 70
(br 106
(pk 9 27 0x2ebf6ff934be1d9ae5d8290eb73785f8ab59bef31756e5b1ad144ec4e90e6f318bed313621a6676a62f9ecc233930a6b2d2aa72fb4f299dac8c4565f3783e056585cdf798d2eca6e113799bc1a5fb914c6f05d6e7a631af6b98c71e2694cad8f42fa4d5d94fd07348d3493768cabcc176f885a632cb2244cdb6e0ba9a50bbadd9c6b0b9fd1495fd0f508a94726e92d9351387d9bfd113f289a562f8552b75d153098c2e5e0bc7a83bae6907bb22a335a56be85ea64d2f9a6e4578a87dc298537c6985b906dfd9854a25e52ef12f58947a893976a639f492635c8fb5b7679fc651e8435889f9c34895c9cc2a4a12cc3e7e1db75206f2b1c160dc86059fa455d9e9fe6d69856438d6e5eb2ed28565d69f1038c5788be159842b67615253fd4310f07e49b563069287e1530b9dff40bb9c2a2fc565bac6b78abcc77d1cfb46f1a7d23d8e945d0b0711ce7d485539fe2e35cc23fdb3b8a05b92d72dd273ff941db1a11b)
(br 172
(pk 7 19 0x19d854cecd633b420d734853947fa13fed0d62a0ab29bb9ce5e6df3f05f5a1b79f9dd342f0d6e7689aa609d4ecbb913975879d9ccac0dadd2e5da490a89ab568568b13ae4ba8f70b218f7a331d12729d6771f8c729fae6b4ca5d64337d651e1b4a485f1)
(br 104
(pk 7 21 0x28e9a0cb6a2b21689eb378beb31461b06c6b15b45ef4d12931f8da8d4df307c5dd0c5f3194d5a73daa728e41e4287e161ffcc2ed24af786cbc1569651fcca0b8ff07da2d97bccdae615694dc531359cbcca17c55386e151ef93a122a612ed138d947739955e4dd1071113f383f3b)
(br 90
(pk 8 26 0x15a950737c56422f02a839be2b213f46e674d69689d69a1fa8ca51fed122e8d15a373d07139e86fa5687ca1b287ef89275695a4f68ba3d149235ad64b4d8c668e64cdaa6e137c83a50891adef429b13698218bce7f49cc956832a4cb36a15b3cfd944a5e1536eef13ee90d35221536d45373ed131f494bc648aaea6e5d883f39fa3637d071e9275d0be864dcbb8586978c850b2269c32a907617398d7b434c0fda6544e5db68d8ca1f2273b)
(pk 9 27 0x2f9ae6222a14b31875ff2981ee11b56bcc4cce250d51c6b7394ca71b9a4be2634655870733b41ccec6ab4d7130bb49aa630799df5ed06d1e6721f107a83a325b51f69b4be676a6f37589cd02c6b7323ccb4a5b73a6979f4ced941fa3f35dc2a4689aa5d51c4cbb8a2ed0c2c73ced21417523599454171cd89b7926fbcca6a7225d65b26979644f4b84b294938ac8965ab59d8996dae2d9cc6b652285c170f77ed62facc89738954a3dff29b4ccedcc1a6d53b1f82e1f5691390cdadf3e98d085d2efb54753b2242c058f577b7c42ca9bb12a115f786f954d6d56b1f5940f7891e65b2b440f41c2a2f4b214fe2b2d815d68386855a45ed13789d992e703cee7bc3e7bd36c83597528ac0f67e7bca73b0d78693bcc2eb9c90a2fef029cee6eb0644c4ed0749f699d37)))))
(br 86
(br 159
(pk 8 28 0x24e8a413fc79151eba3bb392865d6be3b94eb51753703b6ee58199a22c1830fe2b3621fa4557e6bbfe05379ea550364f8a1fb74ad5374da4e3b8ad37447f6a86eb165a6c2e1dfb9a59662a215ad0cd56432557e87946dd451ddfde44e938ad96cec775b0ee90c1d8b6a2c6232dd49d968ac4e0eca22e27644ecec772e8e80f1fe28f3079cbe27e856b6bb22df8b6dd3989582cec90c0f622d8ea69ab471aa16aa7655672fe41ab5a1b45eecec2d59cb446cc637)
(br 103
(pk 9 39 0x67f647e9becb5f8769c42d502913bdef31dc6e818aa4ea1974f3f701e057f31b6a9e9a6f1fd02b74772e874c69acb49cc5ee5f29ccb37c554f379fd373b229fda653c058ba43fa10eb4a6e228a89afcded2631897c761aa2a26636764dc0af777515e64b9b3de0e2ff2cc6a25941c1db4d1e2651029542a0aa98b893876a72ea134a8afc4c87e76cb1a62e37415074dca912310a23edee030e951e5a3c1fd381e5533f6761da6da2a184ec64b2ba7f15379ae0d83996624c5fa8d3c216321431a18ee5465d210eca25f1c27eccbb27f4db4aebb5e553959fa32262a6f35c151d9be13212f9a5445195fe99db21b489b69965f41c6ea9874262fc64a2955dafc3b75981a2fb2e2c9c53693f9a476516987ed0869a6b0e557ba0e6b94e55288a951898b996d2375fd4e1741c146eb18d8ad4fd24304fc1bafa0e5fb54961ae620537a287683aa15eeced9c8ee7f7888987d38891341c3b2a815150fd269a1807343b47)
(pk 8 22 0x1082715077f0aa87fa0295874c6cb1ba8ab6d1368ec774782e7f7322a8907a71bebbbcc671502e2fa0eb3b51e6b90729855a53703f960ae761159394beff94d9d99dac8a82affa6e0af986f7fd0b5fac0f5ae4b37cce8f26e43a129855e62f98eec2fb69ae53799074dda4c907882536765d42f351ca22f89cd01fc5dacedcf6ed423b8a28b071bbca6b883ed4dd366d1736c7b3b5d8da85be289375d98d363b85c4e6bcc6d59158ee1b85f925dcceff924d74db983b7f3c4e6c71dcfe2f85d9db94f307898a85f212234ced048bb5367893741cad764b1bad73182a442e15e90562bf)))
(br 106
(pk 9 39 0x5292e74c6bb774873fc519d66a7bc5ff35c9b99c3b7365b848a1f03e1eb9b78fe7fdbdc253d60d9b3541093aeeef676fe86b17bb8898cfe8ced6983672534dfb5c27e907da836232c76e939c981bb5ff6d52787ef76963ac9aee1294d0f655195d97cf139a558ea78be226bb857669acb7c2f842d341dc22fb9cfea41fad06fccd26bbfe2fa328a521739b844c6bb846d4c5b85f1bb4e4b9a0e177999da9aede3ca41c7f6951c6b0ed363d18f2c2690cd327a325f06b984d48733f8d1ffada628d3b7052ec847af13c499aee10997cc753150de848a698d319c99b18a98df2f89a32378b9fc15b74a85f9b1e798878f5d86b481f9a6315990d9c839fa449c3e24914622294d3d131fc2e157b945af2ea29e7e273b7915771ce3b9b1ae45a4e778db8d979b4d797b6a1243644e7f2a83ef7422f6987629e1464df36b987b8e4d26299460d3e7374a228d0a697468528534ce2f51cfe8c89a55771e0fcba7f1794eb44ddb077d)
(pk 9 30 0x20c45be754dd1ac3f1e8879c6f1a35c90d89cba51b710b184fc46c6fa6e6512c2f5267210d7d06eec7d7f03cd283b1db59a1376952920d1781e9b9d8e62f130aaed9d81fe66d11220f923444d0d4f1ba5e07b85b46c7bf688520d0735ca8c890649287b2d4717d6994591fbe81fed6d4899a0642a52dbe64187be9f432bca6b2496e81e6b8fa1f28a6e309b524fb547e50831f8851f549bc3b3fbcc7a155da0e65f3f0d5b8731aa198d96f73753415656bf066b83e8967601e891b28ef3f289bad7f68078de5089131b41b946eed01947a3087cfcacc328c2085b74d13288a33e9ba3f5d1dacc170a945ca3ec1fc45d3e84910a1d9fe0de60c8659450a0e6926737d1746994fef3448acdca9bc9e17ebde5186c214191773b4d2b75f5d899f47e8c7cfdceeee1b6866aa42baad12e814b24f9c65359caf70fbb60e130d354d359179bed720ef7ad0d7e742fe0c8fa1ba76150890daa1527355caad146f71dcbb6e0a7735ee1d9ae85894edcc0a9b2dcbccb9d934a1ed3194ce6f7b97c472f8c9e37368fd9feba21368ff4888f7aecd189a26a9475fb5669af76e92a42b651e4e0b829c94d5d8d1fdf4a241b1def6f19)))))
(br 206
(br 70
(br 172
(br 106
(pk 8 24 0x52da425dc89ce653a49b8d5a29f7b854d3641fad4853dda4bc2fb5d775db1326a332521489e613ddc89da42a2f0adb44c89c3a74fffdb33b73ab29c1d5d1fec89c38e712ad9dab4e9828f47f7ce2af37594a3fce6eb79acb6928d813744f30b48999dc21a8d5abb2be5017d0b566f874ce55ed7993707c4c2bb2e7bfb21eff930a139dcbc8de524a94a7c2a35e54f069afce9b7ac9ff30846d927db41dbfef490fe114a5061eec50aab464892eb219eef864c2eb7b95ff3ab4572f70ede66c7ba0eb23fb5fd877c8f5a4bab90ab219d34ddc24b9c50e8f)
(pk 8 31 0x19d974f407c31f3b4a679f8d8f4185ff69f3cfd74da4b1acf3b0bd9d8a90fe12612643c2a3a3103cfe9f065c2da1b83d584c35dab5a0e93f6c1d4a1e7e4eaf49b6c86b4c390df59937569653e5db984c95e65e1de0e25b843217f4c739b05e945c7bacc54dc3b99ca44dc9bf817e77e6da4a1aa6f34ceccecbccaf741c654dd4e563c8ee0cd94274ce75d3249b977530ee6dad015373a66f934d0eedbe674d4ced86437a55ce7071dacec6aaf99b67f12fddc283a6836ec73950b9e62a79d912f3936a989727f26d791a8ceb2953a687f63499e4bc2664d599d9b50f30873dab5189873b029eb37d66d153ace959b6fec6d1b5a6d2935cde8a079fca6154c2ab17aca7d29b77791b2b497499c8fede5ff7ca2b45489b9))
(br 123
(br 124
(pk 5 16 0xab85a45e1a3f9dd3e7f9741f4ab5ddb450ea0e1b)
(pk 9 31 0x4fa3cb3ee0d260d1d26e3f63b05d9f70a549bff46efd53a843c0defe49c5a143b7f464e1cb159e7cc533621352ac87c1d1528ba79f7533cd393e530ef484be49b9155ea70ed36d2aa3cfba7d771efe4be7099215eaa5d077d521fee1d450e229b38bef3f23274282edb693cd771a8a8e9c9cbbd1c49d76b455c309b94941f35c9609b97ca6d4f9d9154c45839cc5c352f826bba4f3643a251335c54c30d9542a7f15a6caba7d11ae13a2e9ae4c6d7ef3b228d84e56ad648b342c5d0ad1c4a8a0f8d7619330e7292b4b0f2c6bb6a6b490e649497ea8f90c0e3caa710ce553dac5dad3453762614da530ab2744ff3b3993e62035ac5de6558dac95e1bf91b7cfd661294fca249bb0c565586c74da5f6433599d96b17355e42e83ff437754aa751895883abc36fecb7901ad6426b0fd3777fc960ec85c94f9b6a7bfe6a0dd93968e0bcd86bcddcaf359774d87484962bcc4a424483e26ff9fd14cedc226386adae4a0da130d12b9d0af33944ecb2fdc83e431cd370e570e7756b28f0dae47a4a42c864dd4cb9ad03fed3f5643a1db21c1cbfce1fdf2554d2ee76b20f9249b85da494ab3b94bcd15472f))
(br 165
(br 180
(pk 8 24 0x19c73be55585da655b7c69a505d49cb6422735877ef0764dd5c4df3927f4469f393f07395b53e823f7dc41d89cc94a4cb1722929aeced36da459f1f632b685e1fee72bdcc5371feab5d27cb3140cab27105cc9bac8ee177746a65728779a552bdfc253f8d4df2ac9cbe26ea620d91bdefb462d3368d8db9a05a3d343d8396652ca913f074a7b9297ce77bf54cedbe689ccd4e537c345f4da1efe6d531b964a62a2955a687635dbd3e7339c6b9fc5cbaf755ed0df6d753de7f3b1ea3d5378a592f8aa5d7385d4c0f8a9caeb15f768f3b79c609043f7afabb94a62f85514ab1846d7e82a554d6d34c5fa7)
(pk 9 30 0x29876154a3bad3294795deee9ada03676af8ad119d6beff924579f69b1a6fd8d31d947ea995a5882f07158a683995d56943cd5552ce2732ad62d55af795c4ed647a1a7f8b9fb36cf8ce9fca68785f2b59417313d5994a6157ba7d88cb34c920a6fa14d5194c4a655ea8fe9f355d524a1e5461da6deecec6e6852b0d0affad6c45cae1ba0e5335cd46270aa9dbdd886f195d36865174f88a2fee94aa6b06a81a56d4646acec69a7629f41c56d17baee129886dee492ef7548afdace95186ed7d3637cc4f14d70d9fb19d7bbaa3169d1c9b8c8c4d48a4df77f3dd0fce21a52868b9bb9afba803623183ffc82f74dc69aa8fe5f03569fbb2ae817d77495c9c0ff56aff71f69b018762e9a99f8dac43ee7cdb56121976ac7d9a3590d72a3e08c40d5a6a8d32bd3715e9f32bf89fda4e2571f60f959ca3ba27e2b3295ca564346cfe91f3f362e7b93749e28fe5f2289b8d36d917c1f2bb7c486172bc5f1a82e6b0ec2fa6c58388f4d4d8b9b4372eb5ed35937c4de28be960d73ea6cbe7))
(br 95
(pk 8 25 0x28e1fd774874db688d183b4c54642bf70bba40c6f17229fdf59dbcc8a7f527ba0e17a70d6d3479953615e5d2a9775393b42a6cab6d85c676f2ad2cd0afa577bf9c57e5b454e36fc8df072acae6b9dc83a520c65e66d7fcbe53b28ba65d26a2a94994cef719f9cf73556a8c8be4d85d168e5e26e22ff47bbfa92adbc9b82e36089bbd6622b4f3b069b7ddec956cecee35e563b979e4e7ab17b5ed1531b73b4b3289b8c7cf99374773)
(pk 9 34 0x24e738b86e6717caa4dcba1d83599d8ecaf2b2ea8e15c1c2e6a158bd2717c0ed742ea3b12430ef5a97ee913e3b26e5359f217b49fe2a18a6ca62a69a0e579aaa3b3b0182a3b0bd381af9d5ed151c2ae6294d9a63537dee0f82cc28a76768a5ff573e92b846d1c43552b90d82e080653294dcc2978a4e72f8386a0e2c45493b0ba4da2ee92f80ad28383a67e83aef4e6d18f92e89b850f694fa0e2f0abfeb5826ae1845e1a449aa7f8fd70aad75c6dc33d52ad33b0b1c2a4353626ea9fee1522f5af0a275e5db07c160302d0f0e2def336dd736b846d5b04c2a4ebb8c44df0af71be0e1569028a4bcab18587a221e2f0ebd68e02b4a0e29e14d5a739c7bb3b9f39d5bde310306d4c7756b84ae4dd07693599d9cd3ea70ebfe533de9bb84fa838bc2ab5b9f86a5314c545e41bae943fa4f072b86112f8495965356b497fa6254f89bed294156c799d8378513eba2e7d20a5708c4989ba98e1734fbaba26760a39bab646f8383df787362f26f5ae0853f3a255b4794713fee579292f26d076dad4cb17aeea382f4e29a0e2fd2017b5ff68b9e4ead65887ab7294d1e4a5f14c2e14e768f1b5926ed27320e5f35cac53454e9b29c7719)))))
(br 86
(br 180
(br 161
(pk 7 22 0x5f99d0f47acbdccfcf50b8683e23d454c5fd3a506b0afe339ffcd9d8a71b339fa53b823757e87a6c5e171bafe07db75617a3ae6d8aa5f4186f4c87c51ba8a0b99dff29d580fc868307d048b7625274260a136b95c45889453df92d91cc6b3b2fe08a62e3f6a26d85593ecea1)
(pk 9 28 0xa61ae760506f3e7fd279ba9adbb86f073f94ecdb0fcb0dc6a571bb927039f02a27e2625b6c1c37c1ffe016095d120dc1b9f34c0a67e8fb220ec4bc35530846e49d88fb3f6beef1aaaccda9b9d8ee0d0525b9883a6b84950630b9483a1f5649ffe0c365cfcda41c44070544078bc519f3980cb2fe5333b0579c9f149f28a4303593a894dd535e93c5f0f1a61de580c0a6e9d5753f8b883c51ff2f1a9a65120fb50e9a530c5cc6add14dae41ecb5f0d45ceab3f478e99dafd1e051a97ed379a0ac9bcdd299fd9c3b9099dc9e537fcd71a8c5ba4861733aa86b87676245d0885bd066743caa26f336d640f672034d815073fd383d21c9c4db561a2f65c1c920ed2a9c559a9779fb24324a6c061db2c83829076720f4ed79158a3d4403530860f64aa5fbf97c3133c9c82d3136bc8383c0ba16bc9f8aa2532acbe6e92745cec0798bf85f451b91e629f2a92a0e311701fca4fa98c4bf96f327c9fcb17d21843b504c92b884e69f83259251e6772898d74a6d2fbcec9148ac4aa5ea7f7))
(br 178
(pk 8 29 0x94d5354710a9bdde6b27f03ffa8386dab24351c569b56ad0a0795ffd1dd15072f81be1bfd4d8a3d7ba537a0e26a50da297f49a4516895e4aa9ff5074e2691aaa84225358ac4e211d8868e1aaa8dd7b97d073fee4285f2612129e9131f6bf3a9543ace536f7757a6f7a50327715f07593a6da3513f0db3b00d37475dc35c7f2f955bab91dc4da2cedef1e17c56216e876bf03caa13b7f14eeba3d51853ab0bbaa92c89fc7a56bd90c51f78a772c4e028d86a912942e776891e2f9c20f01e344375c7a6bfddc897bd72e9ff45506671ae172286ee27152245891341cfe4b4a497fdef5c8883622150f80f6f1ca86544bd320fb4e500e2f9894d76d37456377cc0fbb02a6f42df1fb3748aaf56a1734cce6ba98a60a2bd14be1450a0e685641c546da12a85f4b1)
(br 186
(pk 9 27 0x1271094cf72b754938b9eeea95d27318c4fc465886a4e2b37c5efe7b86ffcad484fe5f18854066f862d342bf178dc7505d2b48ec17e5493d5828746d9be93b2c09d03c74540b7e0bc742fc9d13f34afe0a8996ad5897fff7f4628439d5b5e17619b6ffcd00fcb15a6ccfc2e059503e02a8ed209bed2f30d8d7676bdb5ff34c0a2141c0ac5bcda510e8ecd4299abdda5540db1057fa1a95386ad2140a939a67310ef32f01f072fd65be3faac6a17da31189a97c251b974ae9a8f4856d49ca2bf2ee350bb6ee55c1d0807a517a429bc35ff5d7399071708c9caa4c283b255caa695d1223dccbae35d69b2765a3caaf7754feb4ca684e98a8bc6a112f9b4ddd7e671211bb87596534852eebf1ad5a0cfe9be4a8f399eef6473f32982e5e2f86a445d150460db66b106a5f0503642cb1ba27e9ae9afc2e627ab57c10a756753f60341c6d4a954290a2f17d06f32ae98a03a552f03c362e029ab68ac0573075772b542450d6b501454ad5091713907aa5d626715743d347)
(br 188
(pk 8 28 0x18b7ac832ad4ae1846f83c54d5f8c5251e27e0f5bccdf12b4c69b5c62a604e29742bab145493896ac744a5339f82834c4422ae625310d37cbe558547a8b95c457e83ac907ccbc051a62f36318c99c2f2c3df9ef4aa760568888ac9b258a55a6a312a0e3b8bd2abb85e4a22f315129562e83ed11529fe9f2986c4fd5c115b9513f112bb24250ad59fe6989d464aee106c952a4cd717f582a5334d2a2b3259cd49a8a0783206c1688ee0ca1177a246585d28154cab1ae89116f84104ea1ad4a07a6b94a6496d3fead4ef0a20e6ba4f56c42f559fe4a8d03cd36717283b4d14a55b7cae4c31ab325271127e95defad46ff99565592b044512d7956c4569840f6d2b8d844a52485d3e622b350a68c1112b769b5141e6d5624834ec67f31fe938d8360a30e9)
(pk 8 27 0x4b3e426720e34423b0852a9d80da2bf029be2b0dcab0f1fc0f4d97c938e9efff3ffd62533b185650876261b9b52dff2ba0f3e4ffb8ad7e212f9276fb44bf7f0beff8284aa193b474bcc939a8c2ff476297642269388869fdff0de0dcf8ba0ef77981e2f883ed7f20c2eff779b52cd11fa46295c173fb5d367b908154eda3a4418b642f9050d1c2f9fd8b3589640f5f8d43a4562ff8a9153e175fbaa7f68e1ab3b3542ef30dc76458f18bf82b192cb3893d5e92f)))))
(br 172
(pk 9 34 0x41d89a62f2c8a9d66132977ce41de8549d9c5ce2b11258abe9a8a28373b905cca62fb7acc3f61a8ec8763eca273448e68381e6bacb49a332a3dee2f33931178d6610a905be53173480b047da0f674eb0e26f89d8323d6d0c210ca68f32a61197950693d37211370dd5b3655b685c9bebc10c0f9253e24fb77da346f4fa321bb389d514fe1d854bf4df6249d3e4cad2f329b49d9b6ac829a2f4f9451228937f31fcbed4c5944ab4ee5934499371dd5c836d07964633e5fa5f67fb9d5653112a2651b5d2ac4215709db2f4c2228f8207aca0c226c82e07c1c6c8f3386f940d4dd5bb41703c5e4dcd41a24f073790c3d368f3a8773e0d537f31be4da6eca1780a7f1556a429f6d26ea689c39c6c2b298ce85496d23eef2768229e7153b59d5d3de4e731b4434dc98432510364dcfec96d2ab79f2930aac0a5dd27354a24c3054ed5aa3244c4fc5d2214c9dd6b7417311ae8455b1350a9e7ee634d9464d68c5370c6ad4cab39ab496b2225e09a2fab36a153b0ac4fe615db851e411a07d94bf59c527b6ee4b0dc2187113b1156f28baaf9d82e649cc175706b9c6d645f6a64122773832054dc1a74d9238892a2985a23173a27e77113bd6629a6132f9f84dd94a69a3bc8506126e2765336ef309ee43)
(br 170
(pk 9 25 0xcec2a34fdc2a43d0d650f0983ca1e93f9376236c3c2ab30720828680cab57b74f76599406d0a4862b2f857d59a649c681ee62ac6305ba078be49d0477754a7a47db5e319b56a486036850ed9ca103ab11aafd2a888143657b75360315b3934e852433f81e93d1ccb3dd972743caf01ee639d90aac73b1945419194c4061db3956a846e9f1ef93ab489324bb913a7c5f56a188d4aa57b753f4301b396852b5a3c517e93e4304d1a867f0ecab0780daf0dc4235dcc89de649cbf60b5e1db741ec17bc3b0dcbf5a144ec063bd6a24e1bcfab5ce45586da74708284aa3559133f81e2ed780d14dd578c5ee3550cfecb20cff586a7f4447db42921a1e07acd0d3ece4f75797cce4147f0ff0490d6686ce53e1ba89939c20f2136fbc7724e4ee0e311339b2f3849f3b26e6713f62a8aba686e50d994066b9370ab11438a0f00f0dc9caa0344fc2f214277849a26e85a42ab22fbcccec1e0acc2558d463998bfedef2b642b5f1a36bdd0937546754879593779927531d57e8761717caa030aa2720e1539951a4e0c93715d6a74cd341c1455afd417bc3605a381957b7461)
(br 186
(br 169
(pk 9 32 0x93b3bda736941c0f291786bc9ca5cea66d2f92767e35c5cb3aa26d1a8cc4f7dde15ab559927cb146322328a154da0f9a8db52ee1a8cc93f779494556713f04322131960fcc643e54c25793b3de76dcae9d5a27e1526e191aeae44feb479fbc9b83e571af9dab4abd7c7a22087068912a528375995e6224deb5212bb7cab0de2fd5876d2d70ab3b36b288b94ae360da324d8399dff0a8895c4edf4f72613dd90d5a9efce57cd35c9baf974f5db28937946d2aa2a0e53398bf341f21e27e3156b76466b42b5e7e16d1b24e1b4c24c188a7b7dd961717caaa387743288a6c97086d56e75f77a6156b5fe98e58ae744fd0c10be0b9f654d33994c1f7986ddcc6560d371bed2dead0a9b43776cec2ae5426c45f2242776e4a91107e089baeba0c448913672ec30f2836bb5739c1f25b4a0e4dd085f09b10292bce5720c5f448892ace3d39d0b5c1d9cdee5102992cec2b1915444a6ececd77fce6178ab29073e943627339fcdb69754ba55659cd2719d178fd949ebee50cfaa2e58241d2c26d734b2bcc531335d370aa5f9dcd177a686cd7798c60dcacec1ebf44526f706efd7271fb8cb2c52e62acf6e7611419785e6b8ec73650bcca2a37)
(pk 9 35 0x450abf6cb7baacde69a3ae5336cea68c89c55d23ec066bb10557d975a231838065f0541451e73280acb68978e6cbea8fe81815a27fbfee11f65f6eaa0e22d3273498cd8da6d69b1188dccb1a6518bdca32703c5f39e6c92ea8ab625526ef7974ae68c2a6ba6ca8cd528a9a110835be265507ca622eaa0e5fa298295f3b1fd4197dc9cd7179748bce49c3fbdbba27ef7974da49d8e7668c7d9be37751c939132a10a9547d10bf6af1b64e8eb9d484a66b994c53655d272a6e6be6bf054409c537ce62e83e4e37d5ed78c6429fb2a32a9a645e72c82756d356aa181f472ac524cbc2f2ae76315326e0d15028e6cec5e15655fa2e28615756b56917bccce2f8ece70becec5e6abfe4dd2773baa9bad4a617b986e560e62ec4a65556a21651897c0ad10acbc171d8eadd8881e2a510de3222d5868761700c2afa21e70761a6f3ebacdf34de655a2cd2985462e77ba139cbfeee41c1bf3a4e7d26e5d02958d7676ca0ecad4ac629b9f5a2ce21537cbce520fd3179ae215245699154c878862fb8d718a124abc1ba54ac952124b94be0dc65422a33b9556c641dcd8d76d72a6c1e8735e838767ba14ae97f))
(br 194
(pk 8 22 0x2bd0937358a5d1fdbe174d54cc2ca9ee73bb6bcd78a7149884564b2e8dc425f22978fe41359b0061aa1833e4f937137260f22a4ea222c11d843fddfd474aaca6ca26f81ed726daf10bdd154ed5a9ff7b776d53e68c361baaf2c01ff514eaaea1e6fa557617cfb01ebb728ec2ebfa2a10366a1a9aee9f5b4aa93a8e2b3770d4fa96454fac86a3715a8e448a5f072285f7fe0ead4fe6b93733a8e87828fe29d9a9750637c1cfe03598a87856a634d3564c94aa2988f7699aa93876738255fbc939e8eb35d27d4c1db7c829b8bb074239b2964e66f94cad53743d077d20e5e037b5cb0735d0f4d8bd64a60f17)
(pk 9 40 0x8a35dfc0f1ff6a1e068b83e956151e1de76267abdd4f7fc45af56a0eeb01ea5065710eda2b4a8995ecc528683e8a6cff3e7baa31071de92a9a40f3d68e4503d370768382e839376f35d0f2ab45be3dc68c3b6f9f18bfa3d4726eb26f829fff320e318a7feecdf4d9097c7f22d5a98c43258c503c548a625527168a6deef31a8859da9cd17e8e9c19acec1f14d5856a6350d7260f345be5e179bcdf1fcbeca6d4e5c29fb25a3c440f2b84582351e345beac0f0a87c9f0d95dc269a3caf019cc3b4abcfc2a2f81e0fa482e938175f05236281e698bfd520b481e4cab1e7f5707691473621142a61cc622a37ccab11f04360535c1b22d7c4d0f1a26ea6da2184582d7c164f19d3ef3478555a8c91dbaacb348b8323b917de5303cbc79927558bc13ce294c5e07cda32397485c3b1dd5a8a79fd592cbbe17bc6ba12b85ea64555828773382baf87cbb1b14bd660aaefcc261b079a873da1b655102ed7cd3f856b362e941d470d0ec2997669360e2edd99c9a6a5e6959f312d76df0d5a605c96b2832bae86316ee7c8a034649233a9b0d8dc2eed2907905cc570ba4dc2a506651133a32cb157d)))))))
(br 146
(pk 9 36 0x840f67345123a704cf42449464567d9d7f4bf05208eee351a68eec43ba515b063cdd51671189e4f7bcafad5b7741914354a944de75313ce28ee87a6cbcdf0d4118ed1ba1565a1e9b2bd2843c9d06eabddfd559b5f67167228c3d2795e63658ee8f227cf1d676798e66597dfb6a6c0f4d379d5ee8a61444b39ba5b3aa6d974ecda8acb07c95086ace25b6599fb3b217bb114d141a94f6b15fa1e6d3159759450b2e0854375cc93a10a921a27e44ea7641cf10c9f1e79afc73fffa4f678aacea788a8942158319ece262bbfe4bbf4d3781e751d5085e2a8a49d169d853b83176d9df22fe2b85363bb3b0c60e08d3da6a8dac468d49634c98bf15f32fc35db341ade49c1e1e99ebf65b3a99e66dcf7315fcd96dd37aec0f258aaa69a0dd55672b7f45df717f062b35c764b8f5827517628af0f14d88ce776765e2a83b6763174fe83a50bac45334f3d5e17b2cc68a67aef07b96bf5d33d4c90ccfd9d99fb4da773986928e8af56a28454a07a1378145e9a67f980cdd6d09ddf95ac937d36267f435da68407270bc75745d1d9158ca1b994e3c7f3247ada0a8bd96c7446e1652651ad6ee72fd)
(br 181
(pk 0 0 0x0)
(br 214
(br 86
(br 186
(br 161
(pk 7 19 0xbb7f5350c6dd496078b529c0c3b09436ea847f50d1ecfc5dc0ac336cdf50caa2d49893dffc91e79e794de45fee1303c07bf90b123ae5d50c34c445199b2323569c74627babf2c6225f176cbfff81e6a178d57f79830ef23d0c5)
(pk 9 29 0x1ee2f19ea64a932eefc96078b53a97cf2d306dccc3570bcd31d8d3620d8d19e35286a97ce68f33b5f8a1af32999f86ad536f26d8bce645621d2429b7ee17dd5349895082f27851ee6a2b6dab5db7554390a0559d25188d2fb4d99efe17d7428d12f32720cd7c62af3573d763142754d986fe36e9c2f1a8c6ad599763217909aa7f4d494350f3a9fd9f9fd20ccec2bcd0f452139b5543178f45d05791d9b48f537fde6fe085e15a9c6aa8ae03cbe9547a6ca62f0d559a2e58533195130be55bf33fc5e606e7ba9bcbf4212c853fbcd966f8a299a835cc5a92cc6df0623167e93e428cfe9c8941c52989884be8cb2c42a74650f5d76bdb6fc43af835fc7510afd4db4194523d34af5d8adaa5d418366af998906312b50cbec36f25d3fc9c4a4f3c7f2d429e4292c50bdfc1e3ad5e20b695a0d1e1eafdfc1b938af620dc673c44fbc5a92cc72a06cdf7993a6bb69fdff3fc4c359ec8ce0bbcfe5d2f932149c6ccfdee6d9ff2f37cc64b1889d9659afcd098ffe7c1b541b4a96a0d346b24bda6d078fe8b7e67876575d908bc674cf5525bb66aa69bc0f4b07))
(br 178
(pk 8 26 0x678ab0714dee8a2997c6a4bcb4d87633bcb33fdd290733e29a75663dd4d1e9525bcccfcaa07a6db67be85109b6f76241c9483f97f20e4adf3acfe07b698928157e17da207a0fee6d9a63d4dd90be7f5972bcd1e9b21ed31a4799ef2a71eb3a06d0a3ecf2af56a87b445fec1e42ba33c0cbaf743cee03de59f9e629f903d9c533cfbdd829b563ccfd5a8dddff43dee1d0daee17c555305128ecb2cb790288bfe878be679b32c8f7f1a00daa1dbddc25d23f3d0f02c5196841edfd93c82965be59bfd81e2d60c2bcf5d11fbf26dab53feba3463cce2d5e20a2ec1b1150ac3b63)
(pk 9 35 0x19e1536a0693a7d960aa529bcdb4273610d3cae1520c7ae999ce5854ff0490a5f49e0c8acc3f55892c8c20fd1b0a907051221de6dbf71fb36c595208547620e41c78a0a6d310fd2c3d913a2fb3d27f71150f2b4d9fc6a750edf8db33fdc9905a641cf7b20a596b9ee33f622a108cfff25f7379ae672d7baad1b0e41cbe151ac9e599520d7ef3298eedb345de1549ecfab31b6150879ff7030db8397e2a3b0acce7dc83edaacdaf87621e5338ae3a6b94f2c627f0aa68ad361d8d28cc2a4f339a3361d48500e7dafb2c838af3d1e4268a7c762d6ce869ed67aed1e4fa54d79a0e0d078ae5e0ecd4db4ec9f0dfb61e1fae553b8f0e9b4d5071897c50c6867aa986a5315cec8b0514cfc7d8ddc674063d793d5c21ac72575496f10e8ffdf9a97e0f5d80f620ec64542f3fb5cfd893eccf8c56768fe50e2b7c1d698fe9f1fe285a9a8ad34be3f613ad7cf9ea37737c34c5097fb3167c3c133afc46c8a1f5699fb48adf5f883b33e06f90793485281b8a5e368bd0eeb03c94d4f2cf6701e622a794b01e3b2863b07369087ef6a4ef349e2b659a66da86bf4d3562934af0733cbcda431e6d55108a9e4d73b5d)))
(br 186
(br 170
(pk 7 24 0x1431462b36a4ea5356f04ebb26f10c1c9a6f7f626b96eff1a631da34186ce9650f6bdd515b9eb579883c137c988b27658766f732c9cc14cb3aa1eea97c62531e81e2a33f57843bad6443f25d188743edd1ea643e0e676de09a9b9893a99cd43f318912dc54c4e3a9bf6a100caa05ad47f578bf9e1aa0e73631bde669b3b65)
(pk 9 26 0xe53abde83019895e52728a974ca5dadc5665d0accd5d30d738883c744b955c6ab3c5bb88cb3bedb9430912823d19df6cbc44fbe7e2b9aa6278c9ca563576d5abde578aeba7d15f3be8d962bb3cd70b7779f842a08e5cfed815277ba6bf934f3730f5ff69b1c357be76078bcff97c17c1152b8de078be158784c2a1b5b8bea7e23167a4e2a8af9f19a198c06e7b135686b2532bc0f35dd511671ee07e768462ea87bfe52298d50f2136c0f2ef551ab853f9b5db2ba0e67d90d297fc276e64c352f8aa125065f329cc9baa75216273e99d8af41a1c43ae948faaa23b56150f50c353d20d9fc9e139b1e7e235432e9ac9ae521addb929b2588908a84ec2a879d72cc7af89395ec507354f3f0febad50d80d43ab3064a1ab52eab98d96cee285e22087cf377b25625ee6a99e2190a6a9585f10c5fe9066d5a8aad7229772c9600dfd8c6a844225f3fe56fec137c96ad4c613cb329a964536bdb90456fe950a07ab5964b2131b956e3b3facf24e4d143b286cfcd556ab7730a356a7548588fe424b37d9fb2c79fd0cd5e55b99f0f0bec707e7))
(pk 9 32 0xc55a52b235188ab529b951e9a6aa4e4f845050741d19f56a41f2d1e550ee2b5eea98cd79b43b27d8c1d9c5af9590767e177b9e2cd20f27466860edae1bc46292dd570a6954d73d4df2297a0e1d9973b08243938e8a3c7a5f17bfa1db1cd71fad7ca649f3b93c1d99d9a8bc1e7f43b732c8da5f20f058e6f8bca6ba9535c41c13b83c15d2b9ccc7350f7f135ee6f9aea76e73d574b30703c93dfd27319ccad627e063df3cfd99debeaf082a693d0703d9dc51138ed6519151ce35f714f3c351503c0a633fcd86d455341dd520bfbc4daffd19158ce533e49fee6770f22cd9afab995ceba27d742a93dea1d904d513f427281b571dcca36c879fb8aea9ea35213a9ccca1549e5de9daacdcb9d844a7687729ce099ed51764ef773db8ad79c62d79aa8a9a93bfa44f048afa73a112d9e143e7d139a1e431467f3b5dfd671f729de76627728a87793caf90a10f9f86ee0a33770294a3e086c56ade759d676634d854ca6b)))
(br 178
(pk 9 41 0xaf0562b2c579aef337bfe2bcbe9a06599b1fb1a03d8bde32d5f9cb4298c0150ff75334ccfd22297d8c2fa11579ffd0a7066bcc0f055a9a88be28b57489a27e10a88a9278983c832a0a82afd3694d234d4588d32d7a62dc851886ae7989a6056a15af9bd3687bdf3b0d357d1c5da13f4d67cab500fcecf3af318be2b1d1ff57a8e35212583813ba4af03cdead4f50aa57f415535176cb6677fcbfde7b392a9a58c56b934eade6229b312bacbcb1c4c2a2b949ec756a63795982793f713f18c748b214ab25e7624f512ff3dfd029a6799a49f15d5f72fd168e834488a5f1be953f6b20bf3099c847da29ff60551144ebafa8e0dc3cbf1d1bf2173cd7cf4f3288d055aa15af8b59844d5abfec3ad7a54363551cad5d33a68713b6ee9428c5dea3ef313bddfd74c0cfbd3669ae456eaa428759f8289aace95180cea3d21c4e67e698696d0ff217c566da429d4bedfd211b65aa2a6da47bf6d89dcad5ce20542a14a347e4f56bda477bdeb95143d9c72c10c52a9bef333f5134d13f15b38a6cb690ac62ef62dd)
(br 164
(pk 4 8 0x72956c6861163432271d33efce6b21b)
(br 180
(pk 8 26 0xeef6629fb25b135d3ecf21e84439fa41cb16a90a0aca30d90a3dfd258eea228883a251a42bce4f109a6ce1465f14521889689452796c5f23ca285c1395d5e34cce25ecb051a1f71a6cf731fb2f8417995978e8e6f38a0f64eab317daf87449e28745f28d8b742b1650fb8be591b79bfccb1d54de67ab3cea85704bece92a21d446d21514507aed342fe789f8b04f76f0c6ed34bc2f9167c5f7e59d134b07189ffd8ad44d165934a2759a0e53b6f17c133b741be287535bacfc063128b6ee1d48501ba89b07cf0be7599d5af44fd76bf4852a8415183a27f1485ea0f555514db2d4ed04c4cfd13f01b5cd1197160e67e033a99cae229465f35f389dd4b9a8e562497556749485765dba6a768f2159d49f1455bf3fc54cf24f299d496777426f0e8b62a679a856ae0a8d3de7f3b)
(br 136
(pk 0 0 0x0)
(br 70
(pk 0 0 0x0)
(br 186
(br 52
(pk 9 22 0x1aed79854ceeb299896d07ef0a656bf33f0ab44872ce581f7585e0f7f5e655a9a2989a8566356333cd50519fbfa83ac814566f7b2cc6b7309a60aeacc6b22b37be6c4df35586c6a838f797b0b7e4a6b9cc0f62715a97bdd36fea6b697ec61a65a50558cc2590a8579e31355319f214ad72a897c1ad0c56513fed0f41d9c5d1a4e41fdf674510534c746df7a136cb6b21acb799121b61bde8333898acf3cf9846df7c9c41d5b134f49346314ffb0a944268b9e1a4a676199662840d661cf6a9a6054aaed278249c85af8e6530ebaa052da27ed7f2db45a9885433d4cd4340a4ad6b688769678d36b8142ac42f73d1145ff627626a895834cbd9c5f3dd89d593874bf150d72ccf3fe6a2f8be29d514cd49469b141b2f4d0c5150c53029a629978bed44ad142ad51b45fd2c7d3)
(pk 9 34 0x5c8f5a586e8cc965a0c3a93c832fe549389afcff30d451215b557f6dbd3252ed867faca5521515ca6a972cb510c883a26a93b4787ed580f1aeb6d28268cd07642927afb5f8c5084cacd1cf0d5ff3093093085419ab5da54ce4293915561d19c5661ecc22855fdc1b90ebab6d35661d250dff636dc93b044b4951a1f9f43344544ec1949c93daa05830f779862908ac4cb650e0c7ef3ca1b24ff7461599fa2760c9a6052fdff6938d81acc209588145534de93a0e658d17c517f30cdb3cd3d144f5a9af12ad2579e0302afccfc519385e00f3da4bea7669ad57d9ca68faa50f3caa034c2d21b5697c1933f39f85fbf0d7aa07b5c6955c29a5af338bc0f878f3cf6984c685e2b3d5cc20e79a94e6cd364ea14cb9515907c369b5f8d4ad08cfa1a27e1a68c06757550f2149d6c33a86a205755af304e03d10aa2f97e5805358a8397202a986a1ab39d536bae8f33f2db4a2aecbc541aa89565f1fa5fd6a1e9386a54ab427a957d55972aeb930ed3a63bd960ca1e7fd8e8863d9e96ce85e289a60c375aba66b8a2351889c1435276716308b1e8356c9e047cfc639fa20bd13432b56336a89e66f0d37cef32cc45415c28e8be3cfc8993d0b48a67f98819dacfef))
(pk 9 26 0x456bc23f3c57443507a553415426bc8524f777749ccf9f33cadb4c6211bf14cfdb0720e77762224631d5b062857f30ae4af822ff60a865ef89daf4f9081493f957f65428fd33ccfad4dbefef2d988370572627ab2bd6a301eab18def44996422a621d417bab5a85209962ad6d27214f9286a4f1182956d22b6908ee222193d3e9a93e794663e9853cb210860c54f83b64a1c9ccfc5641d6ece8bf228bfffd81e2a5625272d98a690a7c67ffd31cd930843dd3b832b3a5589b50af3453bba4ee11172bde9a2579f4c1b648eefb45504b5ad5b4295e226a33f2b3bbe7ee574c1bf30d7698d3e17c9c67f780ac7446b81f5a112df3bb8df2b0ad4c15f30af68cfcef279a622f35fedfd2da5436672ec15d66a9f2b58893d12add0a50dff6939fd24f56a136b3bad345feead4c53ee9b7cc47a61bf4df61a556445e61b648da8a67e051ab2dd62f5dc9fef28c15a10d6eeac42d19fe9864dd8d4655abcf579b6a269a21ee98c72435af9656b10befa67e9677cfc893a66f79b39308db955ac12be9))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3.result
