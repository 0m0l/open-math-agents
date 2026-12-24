import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One theorem holds all blocks: Lean checks them one after another, which keeps the peak memory low.

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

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

private def cellTable : Nat := 0x4000ce001c47c9f1800221f07be000987b9ed800331ec7ae0018f000768007c40042e0020c799e53cef24003b8f1bc50002f3c2f04003c60004500105800811dc76e001fc769d93baec1de75cefbac7a1d53d2ea1ea74e000e5000583a2e840010e00148739cd800214000e600079000f28007e40002e00228719c5800099c470e0001b0000a382e01c26fce3b7c721bd392de1ca6ece5b74731b939edc1d26de000dd00047800729b46ce001766c9b136ad8400116001b06b9ad800561ac6acd7b55000d4800479a869e0013a699a5800591a468e000a9000498000f40006ccfb3d000918000c99c66cceb350002b332cc1a065e000eb0003a32aca40036cc9b2465991342c81a263cd4b1c6d98d800644001e4c5b150009e8006a98861e00130619858005698460cc4b05000748006b9805fe001825f97d8001bc000f8bdaf5000ca2f2bc400158bbaec5f175302ba40016a000b25c97180070c003de00041001158000796c5ae000245a9692dab416e59e001eb000fd2cab216658cb7ac5000cc2c2b04002d0afabc5c15d80032c0018cadab5000648006715855cacaac571552e6aa18c54e001a5000712a2a84002b8a7a9d0007d800154003a2000bc52949296a414c51e001ac519458003994450ca6a85000518002ac003a6000650001f80045c000249da75001132729c400442000064d93526e9a400436000224c93126698400012000024b92d8000812c4ac97a544f12927a94400062001450001524a9240041c91a444992124e9013e47c9fa3c5011d8002fc002f08da34471192828c4001c2001bc459158002591444e000ef000e78007191043c88a1d000df8000e40007485a15000fb212844000c483a0d000268007d10440e001184090120a8010c3fc869fc448fd800344002dc7d9f5000611f27c0fc3dc8b9ed000e08002e0f43ce001c90002c80057c0031200225001041da76400050759d43b8e91de740f039c789cd0007c1ca720f238e00197000461c2700e237e001e1000eb1ba6e4001046d9b5000bf1b26c4001886b9ac378d58001b40025c699a50002e80010c000b46799d000dd19a660d032c68995000cd800508c831c6498d000c38005ac0031461984310c118a600d42fc7a97c548bd8003040036a001ff001038000b8b82dc5c96d000ec16a5a0ba2ce001a22c8b1800610b02bc5d95d000c0800538ac2ae001742a8a915a544000a60004a298a580077c0003200212288a1800070a027c5193c2909d8001a09c26e00140268998006809825e00061000ea12a4a4000ec499250005d1224809623e000db000408005188c22c469142388914e444002ce001b3000358004908420c42904218818002bc002e20019e1f87d0fe3e0801ee000a1000a90f23c400092001e61d8758008040043200011000060e238400438378dd0010f0da360721ae002101a8698004d86819c398cd000f40ca3207418e000941886180044c003702f8bc1805d0ee2e40026a0009e168598005885815c2d8ac1e85510e2a40029a0010b000530a22805213e000910003f09a2640034c25895000528003fc002e42388c120450922204e10e0017d0006708220400136000de0f83d8005e83c0ec1f8741083980034c003b6000510002780088c004281986500016800014000001785d0011605a160300ac188540d02906a1403609e001cd000f68007c82408c12844098218006302007c1b83d000b680055c0016c0d8340701903a0c4000f6000470001a8008081404c0a825000380220801603e000f40380d80027400294058140300980064c001a80380c0200502e0203800c298042f001

private theorem pk (g h code : Nat) {s : Nat × Nat}
    (hok : rejectFast g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState 279 s :=
  rejectFast_sound hok

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState 279 (0x8030000100000000000000000000000000000000, 0x1249709e48248000000000000000000000000000) ∧
    ClosedState 279 (0x40030000101000000000000000000000000000000, 0x9249609e48000000000000000000000000000000) ∧
    ClosedState 279 (0x40030000100200000000000000000000000000000, 0x9249609e49000000000000000000000000000000) ∧
    ClosedState 279 (0x40030000100008000000000000000000000000000, 0x9249609e49200000000000000000000000000000) :=
⟨(br 143
(br 162
(br 121
(br 102
(pk 8 33 0x107e81d7e59a2dd48bdc4e993309f2cbe52944f7deeb85c74cf9323454093b5acf6279221b2d17ff974379d6838e809166c6c8984d1404be3387c5fb25acba4566c89ab7af049b46cb268a1c5e1b40aedf346d5106889afd46597b8ea1f4d9ded9488254a3de4945749bcb13f265f6a36523343b5ce4d92d7a0fca2969c50f78c7b6b4d9af4fa90d75b0b808997d0e568631edf608bffda06a932564ba56e7e1d9b26e4557886f008d6a407e2c70c659ea752b6da8a711beaa657e2f1ee446ccd8ed013a7baedc8360929659bdc57e4b13832594fdaf23)
(pk 8 23 0x5c8bc28b38b8cc1da254a0f55dd9743261dcbd8faa52fac6cfafd14ab3255237647b87c239a55648ad452acd5119ec9eec7b52c2b114cf88272c17148bf2475220d2b8a5eadbc2f2b94bbb06a45f55bcf9ce533651489997cf6a2e763b3fd50c463a574dd50ed74c9551d5dbcb8ea8a441abf179740851ea5d5ae7cada94a536bf5b88706be85dec7a3ad7bb241e2f4d9157fd71d6885e640719e593163671afeb32cb1ef1d0f8eb33362f3ecd7121932023b4ced4ba27175ff81bc52263f3bb2e99c1b4427364da67f64cf5c7bd12f974c7e270125c3195ea33883bf6919a25dce5f54aa47de4c8e932a50e02c74d18ed66629b3dc4473f))
(br 161
(pk 7 27 0x1ba75afc4dce37922fe2ef12bb2cbb1d81c9f03b0bb9c6d354a5dbbd2a5e7ba99ae123a3faf495578aa4db99536848de3b2b876db922fe3327ca6072ec7618fe21dcc8eac394b02e5e5751432ed2afa4e5f8bd2a23f7850066cfc0a19)
(pk 9 27 0x6d5d2a3792dd5fb59bbb2f414379a271db447f526ca3c768a5713b52abf0ec34a5eed581356b9295fc7f29f5c530c97a4f94428cbebdd81d817774625c763d29c71fc6dab30979d0eca204bbf42d1d89cbd00857ed664ae59fefa87293aa1d14d3651fe32687f0661f570ed9cbd13829abeedce6ca3dec56c3bad777d719e3b6acf62e3ffd3ff0c727d7454c92e6d1fdc548754d87a8b2cff308ae3ac71efae35df94b8aaa64308e9df51879db921eadee5cbf811edab0d38ae8c7d5ae5c475d4a49727d96faeecba6c875fd1f3608ea76cb27c6e5e9ed92573bb1793057ed8eb3557b8afab3f999c4158799d5b090bc69f5d1f5c96e6ca69fe177d71eed8e33513fa3cc3de13647eecb77381717d4d4fe9a6ca3e7e75c4b97a6c8ec747861f7950c30c971994a646fef2881c9817e2824fa1be6fe43e7065964365ae7564d75d364774eead5832f69f8fe6127f3764d0a813e79f784be87356f6378cc7b52c7738489bae1a1c86f52bd288591)))
(br 174
(br 115
(pk 6 20 0xc9771525cea194a6dca6743a3df441028e61eee268113533ae570c9d76ac856e192b775cba079c78c094c8e0d79e957ecba8b98dd8572129979b227)
(br 186
(pk 8 27 0x23b566aea1e4569b169dc0de23799c770ed47719a37adc4b80f0ee4a8796eb906644916ad72ad12e3b56fd68b71b356775ca455e5cf3a5467134d84537f10d808e48e039f8e5fd368f2633fdf5d7488328356ccee75cb5e2d554ab1d3548ae428b9825c5906a380ca62122d43c475682ad72e57a5ca9598d69312fc4ce23f39d94d9a70df22513fbb812dcbc37ee8a50a76452ee6ae0df483e7052fbaea879066b6e52a0d45cd968f3644fbb)
(pk 9 27 0x15548d92a1e5e2a1e9b7ec55fce7679448ae717c185e831f54c0effc2e4e0380f45720b999fe970cf3f6fac3d14be71f9d54d8676a6b26ee45b8b9fe83ca87bf67aee4706bbb1088e5fab31fa76594914cee74d8b43570d6603297f1786d2a543d4ddddc97253550a35706cf289559c37932dcb987d96ee1fe08ee4dab16852efe323b5a3bb5baa1e14ab776885ceaf30f17956a1ec72a1e8ab9338347247e204764a578cbb3b392ee41ead726cc5cc1bcae8b9a3ddc37abd665956cd63916a6d8eb1ae403cb8844e4746a1d74779d397a0d0eee338bdc4e9f1d96dbc72fe2d1dc5ca9b74bd4906b71fcb79b00f5c55a87b5cfdacdba5f4aba8642f4720c6f0685d1732721eae44b9178a879da0442a66706414cf00f385fd745ccd91390ced06550f0689d1efdb2d173133b26b7d5567f765d2e64403c50e37626cfe6b294cf1ff9ddc7fe23f8cc8b220a3bae9d92f23a3d17310cfc064ed48ba90ced064af16bac1a54c95d75c5beadc4a8786950f8b98d586b3cecbbb29832fa65dffc1acf9fcb777026c89d1e01711c91c2578a964506eb99e3fdcf7cd)))
(pk 9 36 0x616ad66b979e035fa2e6378c2d5c888dbaeed2a53975362b1bfb4a6bf2ba55ab41f1bb3f725cb5653069e3e3349f32ee71b29b4add4ecf12ece22a468e14acbb750af3a1ca4910cb5e8f4d771d922238e46f6eb731dbdd748c2317437637c893e0d3584b9cee5f6e8329b3ff78ef17300439668123f9175611d83761a30ee91d36777f89ae2aa265f25c751e1bb45cc6f9156c021a1ff359fd5883f39543dba5706976fee7032761293e30a449f1d91a6cee2e1dcdc9f365229ae75b8835deee88c24208c6e2161776910a14e3a57bc61b2440bb874af58a0cffcbb1984f9d2ede34d094d71143202332bfbd5187fa21bbfdb9c5b9ea5433eed1e1c918a3225745cc197edd51e1bb78caf23bbb4a8f41c9b0a211dfd06ec014186ec766cb09c6884ad43d854ce9743fd1a5cb900d43d8791537223fee8a600b086c8e83293aeccd7d14c9f11bb8c212ecb56425cf79fb71f70ee6ba3758518325dd973812ebdcee7aeecbc75bf6830dcb77738ae906a73fc9a42388157a2e64bbbdda2e8e92eb33fbbced418f48a6bf564e0de393591e8874a50f81c724725bf6ed1bb74ba9517a8d1731e82884463bc70ee0af74d8bc4907d381dba6b517313b3dd7)))
(br 133
(br 158
(br 122
(pk 9 25 0x5b968755364d6957283b3522a15f2463c87c16cd7992bde7305b4894b386f7d852d7de14f38be1bb471f3397509488cbba741470740947079731bcff757d9225a1bda70673d43c52234d6b7116e1bb4688c3a7276324ce76739b272713673e4516aa8765792f34ea0aa45304b76e70abf91f2c09558325cd32b546b323cec839141543cb735eaf1c03038da15b772a070196ef21972dcefb8d282543f1fce86e0e952783165ad0146edc50ee5cd6c886d3b45f32ec3a0af980d3e246a8f2a4b71be0c1276f9976a2ff1791f356752b7a64ab5aa25bb945e7f4b85e9109e1a9caa5233bfc6878dd82bd92c60b99d99a47c9f1b8bd375609f570e0519da7225567f1c17b27562d28280c7267754da108d7a29752d0b56f14a396ad1f2c47658de6b5f343338b4aa47f25397a4b97612eb0a3d654bb27f05b0210e021bb2f9dfce8e45611d508e1f4895e8c148cb4cfe74e41d1cd28d488e917d8d904877dcae8eaa9593e14ed995799731927da3bf647ed78d79b51dce6cbc88f97b795acf9ca04d33fc5fd5b5c2bd18a57bba518974b9af5ac7f9d40982dcd6adee120765b5e5392e2bfc9d774ea37bbe44d386e3)
(br 127
(pk 8 24 0x269489c72c16c8ecb3af549720c6e4b8377967b08f05b04b54cbb30cfd7a109c746e973bf32c5c7b471ec1f1c16f38f582dbaee306ef9471a94c16cf62f25db720f1c1df328dc66b57ef194e5297a2b6bd25c376332972c5fe3f39cedbb743ae7eb9070ceba082e75eca5fcaa52ea9731694a55f8b472474d23e0e11eac0775d87a6f760571a192ecb0bbfceb9c69f0a4f4dd4174ea1139ad27cef932c23b8f9cf6dd374e76ee3b2ce7bf2331d49dd9ed062d2a1f5c71a7c6385d1fc98e1731f2cf652e76eafd2e27d4bde6e9feeba885d82da55d47b79e0a031b95d2a52afc4ecb25d82d91fb5e740e869a23f93b)
(br 152
(pk 9 23 0x74394d8778fce046bf868397320cbdfbaaea739b81476eb82da0f1dd582d94ad5a191dc535d772f642fcf98e1bb2bcffc2ec16d347a71b6e2192c4d6a3bb2273a0e0ecda529d36ef675cc99b421da5cee4d63a186f5f88f062ecdc251bb25cdb725c64e394a5e25c5375e19d8777351dca4b8bcc7d58ee1f04e3763b72a08e9d6cb98e3bc16c72c3e529b16b899c15d719ddc0dda9ebc8655a560ddc17b04f8fd46b485b1d9c46edaf4135dee2360b60e08cef9c719dd1f6dc479a518bd2e418dfdd84e61e8e9b74e824b95dceb572f0f3e418f9c189b8ef64b915a07c1c63bd95669afc4b9bdacc24972f1ee08f78790dc60dc9c76ee41b9c8c4dbf0a43ec773a5cd0c460adbd50228ca5ecfb4335c83f77ec6e7388efc9621bb129764b91f6d21f571107cd0eb9cbb25c2f43ba4333f0625f05b1b90d4c837b377ae60b6ee43776e30e3294141e7cbfbc0381bbbf3a4353cb98ddd49736dc43f83739b5e78ebd88e1de7dd39c77f6728ee2338def5427c71dc16cc7072049c694d6915ee128f8e3e72f7f)
(br 102
(pk 8 36 0x48e0b6ec90785d1c1dc536d5ba812afd79e01eba5545ec2ae3e5e88ffda0a128077b1ed2eebee8f6378dd803a3bd9149738c25ee95543f1c19c7fc66be341bb6b4a720dd77d6efec107b2efda8d2e687e2add6a45ec25ee951384a9b00fcd694e32e7b4aa6c2b05b3a1ab910dd82bebda3e230ba9448fcc7ff65c6ed2b7e1060e29e243b0f72a397a2d2acd85297307bf02297d88f34ea2e7ddd11dd43760a9730957ef9a4437b3e38025e2a817b48eac915197a3e6538489e461a5cdc648944ef93c6c16c8edd4acbd791782919c8058e01521716942f54df82ed719e6c13c8f5148dd80c5e918758ebf718ff92ec7dd23fde38d8fd7e726d348a17d6c7b4bb885e5a53b95b4739e88742ea3abcb)
(pk 9 27 0x25cc414711d43c7b87c24543def2db98a879974735c5a56e72c5ee3388e4b87b060ebf32c480f2a4acedd632fbd7bcd39e947b3b30623075f9ac764e3d9d3139adee7fe120a93f0681f0bf284b80d4503e9b05391b848ed7ea2db1dd73bf109c3bcb3b2462d2baed6895a9c06530925e441bdd70188c7a3709a36e68fafca395871a9dc65cc4748c18976b8b4af77f8bf41e9122a1dd7292fcd6770241fb1f8ee9700be998d67b0be3804f6fd92ecb853eb92e77ce75c75fef7620f9621725f7506cbc8a1c4edd1d6de9a8057a8e6997c8aeb987cd291addc913b9d987eac21a3b2e9abbca4767273919ee14524743050b8e5abeec417b488f7ce6bbf6578dc7d8551138e223fe5e8c06eb9f6dc26994a6c07bff80607390f6047a6f517edab830067b027dbae3dcd9c70c37bdc4e0ab323f7620cbc8d1f543db755ea286b18e85dd714651c183946db95a500fcd684abf25c915fc32f5d474d7aa97a9f35c47e751776f7028fece0b603ed7585a5687b9c080c462d33a6de7b956c53522923c51f7ecee01718a878ab565311b95ce77421bb)))))
(br 162
(br 122
(pk 9 32 0xa32f8bc4c2b7aa6aed1e6adfdfb36e2719bbcba2fa90367512a31b55cff7695e6b98e748ca8abb8e3a56d780d6ae5052f424f46f11d1919948a5ff06dd31d065e0d9c4f5ba52ba4d77949fcd2863978d9da7f2edad0cebf5cc4e17c9c1beb1fe4c70b66b89fe52bf6e51329dbc3b16975fb29138ce1cf25d81c4eef3ed062d6acc7472f5448c7ed48ecbb3b474fe7daa91f9c04abac76497a5f1bca44e2f2ec75dfe7dc144edc555d71c07876de7ff73dd491dceef4188e448708eeaffcfe3b7563d1d779d673aec7f9351dc7c92223331f67215c8e5888e963e68e671d1377b8c190fb0f8c8b8dc4f0cc917ce4f75d6acf9c32548c1ec333d733e64e712ea948663f5629a2f7edfe43ef1ee3665c6941cf23d5797e2f5e90c2a952dc3dd5a8c1946a2ae62758ccba0cfe953a138eaecef4f810fb86a346915fb779478e8c9f33fdef344755874790ce44c054746a3c8afd88f0d19568fb25829a65789a6a45dec76dc3ac3557da33ce63998721bd59cba6a32c92b472aa3efc807de33136adda518e5fb17bdcd33ed228352e3)
(br 110
(pk 8 28 0x4d25d069f2f5d5e58e23570bdc992946f3dc3051ad2709d6e64bb51c0547eecfb713a89f71cd92a7b7f11e7bf24f8971380f753f8de178315b2241adc67ba27cb3c74888cced7b8df95beb839c73faf8fe3b5ac9f7735ebf13e5eeedba9a38c46dd3dddde452aecca6c91ea489c238bbbcbf96abf6ea68bdd4eb065fa45c4dfd723f1c3792eeed6e3ae3939d5daa4076bcf6c91dddda90be0a459e31dc65d2d44627830dfd704a144bbb4c76998e23c3c23ffe56f5e3db58ae2351416bcd63df203a0bcfb9064b97ac3e184663b8efc7d7b99d1fbb1eeeb81f94a3832392e27793b548a59f19)
(br 102
(pk 8 24 0x1ca296ab1c46f23b9cebf1b638efb86f2964402fa9b6bc74c7e8fb75fb9501e34bf4885c23d5b1cae4b9ee4d64654d73ba6d749b55239ae7763a560c032b81d06e77b01ce36787bf2be72ad3eded2e1c81356663dba6679156cf197617dd36e38c7b03ce07b37aabecf689c4cad47771f67735673f403366ace3551efca346faf06cf69beb82391139ec973bbcae8bb7e7d7975d7f19232cf864314fb99fc40e367a97706c8ccfc18eeba2ec3638d363c6435a54f7ca9a95c8a174d93754e587954bac3c04aeeac79a0e6330f9ce0139296bc39aa8e1c8dc062300aea0e442cb1f757e9120d533cefc68cea38d9e3b8386783939d60d7e5d31caeb301a657f4429a25d25dd4366b5e3f20940e953aed)
(br 98
(pk 8 26 0x3b46f648ebb50ebf1bc5fc9a2270dc1c1767a445e831931e9738c5beac65ea99275f5c1743eec24619d85c5f231798ee3331c63b4892eeb977fb095e71799236765d13a0d22718768e63fa3056bb4ec6e2f31f97a5d1da977d13bf6334377671a0e320ad75c970a8bc63f8c8b7ea770554eb22392356364a3bbb3afab00c1906679daebbbbe24199e777566caa83277b3c60ba7c4e452951a8f3b66413bba0bf6010bcc70259f5cb720aee8ce51d938cfea41c65ec7b769d6882a6c769d1a6e31469f2ec769123b9cba8f4a8e91a90ec3b7b1ec2f21bda88391455b74a43b8f050ab83aa1dd8cabd70e6343b1935eba293ae76ed0edca74fcb9c641eebe3877d4dd46bc7322920fe67b913afc48223050b9dd0c9be23a41eea03ddf9)
(pk 8 31 0x79102a692eaa0da94bb23a6caf1d1e8157a48eaca3d9f7037456e17d19ae2aa190fd1b3ea54ab940d97bacf1d11cb2a14a383f2f41b5b947d452f641783a7c5c26e8c5ef71a532e5267ccdd41cc7ee72893ff3216dd7324d48b56528f4d7519dd744327df3174a94a8c19445e2f429752a4e33ce36afbb0a527dddbae9b4d073ac33e8fcc7773654b72eff66491ccf16b1dca1cf63776711e4496d4a1d9d333d6ae2ea6d7656443919a3931e6c8651cdc182f91331fb47eec57d583b97a5476e5ccfa319f22a25d946da33faa93a99e65c9decda366f7ed2b7764bd1bb25e80cd72bd0d3446f9935742475ee1d85517515c9c9be31eed43dd5833bb78d07e25218db54db97a17bdd2eb5776bb0369af72203a1ccf9)))))
(br 122
(br 166
(br 151
(pk 7 18 0x25fdc060712f0cd688e0a7aaa01fd386c35a76440a6f41fa5c2e45648f4da9ac7550197a57a300def2e608c0e9919cb99de397d95c1b3d3aced25cc494c86976bc54ea3a3b42ee61f6365e9790ca43911cb99229705dd)
(br 106
(pk 8 28 0x2f9d57332e7f289c4ef47864303051bb30f9908effe36bc1c7ff72bc755a771343de375a9b10e73e4ba655cccb88e7bd0f08e7bcb8753e0b61e581bb074c99d6a2d13ee879072ea8eb1395c2365d1cf70b34f7432fa886c87d4977cc9f3c67aba1d0ecd7f8749f433f9fe3ad7707c1d92253395186e8787b07c875cc3d4b828753fb9852be1d8e4b5c45a535a0f87ed5f1209d59e30ddbf8ea25cf60c2d38cbe7c6d1b78cf9bf8979a4ce5a3ff695cc9f1e84bc6e53fd07cfe1b2e9785d5f1e87ad588e2b06c3dcba6427f18fff31ff5cc3dcf92e1dcb32cbc4ba7ded)
(pk 9 30 0x5309f78d1e9946828e51c8a1bb43e7f2bccb8de03235ab1ebf6b743760a335f365547f2f1dbc68f7d974ff0e9b5935aa72e5f48ad88e4b48a2993e1b3b4db8fb05a23d17b747d9c92e6b4468e4302bb63e06ee459c5dbc6456ac5a5489ad35aa8e5fe683b3b7fb5d9553c70d1e8d0dda656a332611f9150f900f8de0a8e26e879745a6cb0f553fc471bb3f95a33e22e3a86ed1fbd9615e3ad952273a89704a2f8d95e6ba3c977594c7fa878de97307488a64794d96128c839066f3255c5f0a29ae938af63f01fdc121be9c7f298ed2a1f47d4132e613fb8a6c7e4d3840df582543e446f6c8075f13bdcbb122d8995cff3f86ef743847a3fb1f978ed083fdaeda2f740faccbd478fe269735c7a233b8e1451e4bf517c9dee5d6595c7d948ece8376d60dda32fe09d7c5bab1fe5f8eb5430ecd5ed)))
(br 186
(pk 9 30 0x71750e452c889dab11c6fea1bd620414ae0e46df62ed0c8c5191356ff8306ecbb65cbd017ae582f96c5350ff3c83658bcbb7505366082dcdc0bac2389dc4ff0916aaacc9f4aafc0a32cf8b4a3905a5025e1c9d9f601cb0d0f03426ca1ebc1d9461a548c6e7589cbecb29e70562a7270275922c7e5b873451a118bd761bb04f22d7915194688fb20e40a5cd068d2a1e3767da3245715e8830291518648b65cecb7f3b40700eed7583338ec418387aa2ed135541fa3d0e027fe4e41c88d74f8fe5e01ddabe5132c9c2e8ca3c5e3648a0dfe25ce8a07d5895e2e115675bcf25cce44e236ea446f17c28bd5a178769d8548a987253815dacb479220e9706f5ea8d227da088cffc4b4b93ed93a9fe9733f9d72cdc1bb3b40bcd4b84efe71839513eea9731ba54fb1c8bc4d1f5552364ed3fa859f33f97ce27c76391e9ffa44cba850e8f0bdb2517b404a43707f1d060b2e6b56ea0b0f65a84a64bafc96372b8b7a334c39b30188c50cb9a0cd925cbc973cf9356607874e0c973ecde3b7a90676ca83767d8094a7c973f717a2ddf70d22e3)
(pk 8 21 0xbc0a81d492e6cb75471bc53c3836e90d50f126b4d91ffce779feaa41f4d1a71bc4ba3a6a017f73b7402ba008ed4e4b9eebabe712fc320d349739dfc6de72e7aa5d17aa1e2e7ba096f2cbd33ff3692e8311f89d3543fa82eee11792edcc376fdb95351bdf7ab9111dda0399dab35a68e618de434733c9726e5b563da5e5eb0f0502ff6b5e3702e73b4ae9a939c4543d48110e0f568c8edd63fc6f2fd2e67f911ff0c7fcb750a7343657753b269965e4e1be0cbf17aaebc5d1d8df1912e6042e8e3fd9f0bd0e2e7fe723)))
(br 199
(pk 0 0 0x0)
(br 166
(br 127
(pk 8 22 0x2f22e657c7c8fee8ff528f6582f3263bf87bde9d6776f63fbee2d9968d3da0dab1194b6f7d27169f4d7c6d541bf975dda899723f963843647dd0f33b16dfe38d3e65badb785d8e579ec6ecebbbdf18ec20f1db04ecadbfab123f956a3fd54c86ecc7718973fee9e15511f1c2fcb3b53257a7cebb78fe475225625d4ffd726228f64f907b945bd756cd692e474d479c6176bd961d8dd9ffd911e768d0dda0db79c6cb15a513894d6b5e7fa65d77769a524f9d)
(br 216
(pk 4 9 0x26a0ccbab60536fa6cb74fb)
(br 102
(pk 8 24 0xcb1fbcb5bba265ccb06d06cba2718dd9fb6bd03e7fef9bc68de523e832f06799cb4b839da3a1d06d76010732dda1360688dd8ea593aaad91d4e95625ff62eccb1bb379b7c714c53270bfabae86769b4071b7cde301829b2f604f8ed78eea5d70bfe83bb26bf95323a0af1b2c987ee65b75d144124c6d0c973f988339fd828d78ddae8e34b85cdbacdffa5b3695d3550f4b997a0375d0cd92ebb242b40f829ad7cc47434bbdee8a4378e51c2e41e23cd2297c7b771df74838f82ba1e865d4c84e7bd598ee2eb9eccbbbd3763e3761ece43601f9b4d6b744dd70b9dc971b4bdc414e826a483c36862d2975c535ab1a547d321d1bb8d06edc628bedde379742e2d23899559c2d2bb875ed50f0571cb91)
(pk 9 30 0x4245a574e6b4f1968de8fa451e237b827569a9b23f365d4fb1389b8f3d98f1acb543c8b9f7a4bbdd35426c9fb25682a4badd0556fae32eda5770edf56645477b6de8f9c63ba5ce5c73afc4fb9665d09047d537b1bc06f74ace51b0920ca6a172bf69f0215b75c9bd9fe6cbea3ef77ec7b0306c4b7427eec95ba1e12a113a3ebebb2f0ee7ed2b4b981743d4227f947764f731ddff9dda5cff4692b272f13ebe01f99342b76882fb7635ef7d9488499c9b67cf79612ef65da126a19964f44c2b476b4179060397f43dee97340f82a8b7302dd38df4d917098cbc95eeb73508b4a826b50c2e38ce547c36051cd93d1b99f55b1b4f8738e6ca447a41a11d94fbd89c37d628d13e270647f69438c0a68ec5c53dd922ff6e9d2b6eb803c1cb0082548dbe1591f959748aeb9d665f645266e87a84cb0db5a1dda535e022e9f11fcd007f68d47f94264e5e29dd3651f327dd505e4d08f34d301b56231d2e88e8fa7c5d1271a6cd5c89dc7be25e1ec311c4eeca84d34d891595a12e2e5ce34325cde4d11c8d50fcb0365347138ea1a6e0c71b694f7821409d9996e9f7550781ed43c0a69cd6b3eb1a3596eedcac7713ed3536ea37636522233abb8e54217ef))))
(br 99
(pk 8 31 0x3f97f5efe3aea9a0eeb67d6c5633fe5916832e7fa8799c6e97307c70ee07e3c7f4436eb226399cad922ce528cbd51b923d4a70bc6d36fe9730d2ab8fed78f5d9e52a1ec3cae763fb5ae998e1da87a6dd5345a51e8b52c13b2e29a456c496aa6b5fdafe3febc76eef24e9d7a30f53291bb03ace63e1e0e525331c9c579aeed6e03b03f41430be54970a83ed3f96e6f4b98413f97a99d358d352e7e3f0dd92cbd0bea1edb8eb1977f1fd6eeec5a5770b720f1720c6ed365f77ac67fd8fc45ba7c084e32178bf8e384af16f6afadbca878dd9151a872a1ea4ff6583767633e045c5b950f91830bddc4d193ef9c9731d0a4d46775173)
(pk 9 30 0x3b201ea1e6f33acc2729a694ee14d869cec8a682f1f99dc6a1e7613b6eeb89b71a333ba87593bb27686973295b8ecd543a6dfda5e82ae9e95fc7654e2e6047faa522acc3cea1f28d43cd6872af4abae5d028b99d90a26fb2ff01c5c5b9e898c3c0a7c5b9d8ddb74523b6786b19ea46b0b767d79d8143eaa1b62e6ba33d149bdd100f9695dc72e765d3b8ada18dcedd59c8a8f295966786ed1a6bea1e1dc39fdba267df380eaecb7ff516de9732f4ce0eeadadce3945cd06771ae6dc55550f020af46c3c968b997a7733b8a8aa1e05669f0ec285b86ec0a90ec1550f711b9add575ba1db3f1c52d901c769491466830393e0a27d778c4ec3cd69b19192511bc7fdb727051fc1574277710fd6fce431bd9e558b98a5dd9dd96740b1dd7464836cfd0d30363aa596eb50f7858799ce71bc75630d3b972f9ff2caab0ddba9dbbc08a76f38aa1e39132d39fae14a95de5f0dda3d1a870bb9d748a20f1dcd2a1f8e33f567d80dd50bced4408ff03e86ea3a457791)))))))
(br 127
(br 146
(pk 9 29 0x475245665c70944cc2e8b99d63ad7c3652a84af1d09c39e2e7d5db8e8b19ee674537663f3ff77a3a78c7a0e953091f7f1bbce26ecaed7c1fd7c7689fec77647aedf7352765173fd8de09d0e6f19b3f9676e5dabc9552cb98ec3a9d8e930b82717e2e6951bc59edcecc7ea830eea8becb67d104d7c1936ead8c93bb576fd93aee83b26a535e470de2edd6de1dfd4333c06ad92d06aa52eacea4736ec728f6f1e7576ea32e60665b96a3239b741f9b2973439765f6e88b8efe6dee7eb1734b997a0381a0c15e7a547a6dc5fdd61e7b4037f25cc3222e7d4e85fea720651c8b9aa9694a3edd4bd81918e6f45ce5cd965798e28865bb2e6454733c1bf18ee7e3ddfc16b3c7a3797c522556dbbd4526b2b85c8c5f4717cec3faf8ef563de487707c6aded4a1db8eec95e7eba1d1376af973eb92e66ca3dddb2505ee573b97c46d5bae24298d753a84e4d6a230efbd09d5d3761292c7dde9846d6877939651dcc0cb25ee33291dfecedd5e1b6e9fb7b21cf47f077d68bb75d876e5c79baede5cc1b099dc1f0ef5663a3447e5eb84e331da3c7add6add71205a539f1ea7e0395ec74d4248fb85d6f57ecf6dd8b9f9)
(br 166
(pk 8 21 0x11f52293aecbeb2e3f3f1699915929730da3c75173996acdd3f733de2291de12f27e0721142ab1f23add8a6645a1241ed5a1cf412991deb8d91bb20ca28eeba6ec46d5b2dd93ff6e08e3e23e7e41ed5849d64b2c5a7622bae75cf7c66586ecbb4b9b251e8b98ed8ed59382e67de14d4ed0e8323efe56f562b76f0edcaea95aa88e25a77f72cfc438e3382f969fab6eecfed59185a337768d4cab6dbd0ed58153b27d5b1db3f3b31aab8f07c75c719cb59286237d05e76f6adb6f776bb11caf3b7bcc72abb5484709d2e52fe56ba85221fd6a88eae5d114bc76909d61f5fbb9044b9dceb284ae0e7beafd9dda7e4fa09ecebd2a5717307b2b11f1d32866b0dd8547632eed3ff5c9876e7c422aeadd4f08978cbaeca6a762ea564663f6e516ad2e623cb32dabdbc3b71fbc277f61)
(pk 8 28 0x14a3a521d47753f9da3311fbcdb95aaa4c7f5d02d993f35e765cc472f22e64267f2433295f09c7e393fcb0925cdba121d4fa2e6528848c4e0e7a226aaa48a333fe385c27ec848b4a6b1bcc7ef4325d845223d59ce674fc9f09cf6ea238531c84e94a761b215659491735522e73fea41ef6eca65fb7b8474fbf66b5fa18de5772884e8e77edf57e9947dcadd9fbdca29f2ebb2fe1694bc5d233ad98489dddd739c6717e5cdd7599cf1e07c7198ef8303a7eb565abc3b17fae2fd59d475d782610e93e3a5cd7e0ca8ba8e51e210e8867e73a9149985f46519592e6af14d525cc9dab39cec2f7eca52e7922961338c761cb3bd13bf706463dbaacd0621038324fbb875d4140eb317a5c071d10984668f0b85fbad592e3d0527cf62d1da97b7)))
(br 122
(br 119
(pk 9 23 0x5cba31de371f297317d125a54a74d6398eedf22d2848edc9068de2679cb31c17231bf8938c9127f4d390ff5f1cbc62764a644cfea407ec8271711c184e79a29707647fb03b15093eca7c9e81de3bb40324f8e8652bb2364b1fe463a72e6388bc198ed7a9269f67f393a38f64a6f2c92936465c9c4d61cbe7faa9a4b9ae39edc264c6f186ed632f92c5f523f9ca68a6558310ba1fd908535ed25cf1c835794a327c93e6b88409cb1517f6e0e5b78dd8a6ed1a51192eedcab067923fcb17639d79dbfcca2cb76ea70ed3a16960c2ea50730e53f18972ea0c5e7a2eb3c9c084e13e59fcedcbb038265cc9733a13ca9929ad95125cc34aa833edc4723df267f1e1c52b2fb232fccc867ca520a7c95c6f1d06d141a5cc1ecb99749ca32a21f2476237844af935552e617069f637848cc27e2ecc784ec3fc635)
(br 115
(br 146
(pk 7 26 0x6593f9364a419639d9cfa35427fb7474032210a95ca19da9e45c919a01658698ef21e93b2c0d79a210ee82e7424a576fc419d14894a2113af944eb23ce710a7a3232a7cc2d4d63d15d006441bfb19d7e014397cbbe487738872ca31a9526c8922743aa523)
(pk 9 31 0x5127178bfa3ba515e95eeb4cb9c968d9f61d9135a2fcd4acaf55635bf333ebdf25d288e83555884cf1bc146c9782d3af4f2bb04a32a5286f6497b6a67f9c1d7f9d61df279212e843cb94a5f06eceb67c0e5736593349aaf0c7e77ad3cb2e555d8ce4c8c2f4a84e4fd14b88a5175a2d82bb46b4533a7a09f3af1aab7cc9717857ca44ba2e8baeaff1c9da21e21fe0791b506c918e46ee69479ffb409c933a69e4997442951ce43bfd87d12ec0e672328bb42352f84eb4768bfff0bd22e2758e4ba51264b8f4230e63fc94669db1f0e9e88d97548661bbfd8461feba469c9d77325c23e729e8976468531b06fc8deead93da57829d0376f2360e01adcc99d4d29c3a360dd8384ebae710bb442b12fb99e80e4ba69da211e976571c325ad35c71c4dce52e585ea19195e390525fb70be09fc82bb476a7d227f92e7b688e13b3c4a3e332669970a691a2ea9b1390bf225713a8b624b52f0bfe5743a9a4609e8e580aed1bcba154365909d4ff3b54a14f242f23edc578a5edd0cf24eb5489e3b1998363a232bccb8342a122960f9220e2633fd81))
(pk 6 29 0x3f98e672957c4e33eaf18bf22995980cd917c6a672ed8791835dbc48b66386afda35bda68799e1cf110e357386ecbe8a6386a708dbf8bb43312a5e11bd1e4d17)))
(br 177
(pk 6 21 0x7603550e830ddb9cf345de67acccb1223cfc022717a7e3b349f8d4f32e67d2ec892e7db9078bae2467f8e7f)
(br 157
(pk 8 34 0x45cc6f0680ceca60c865c08ee717beca445a35289c2761df38960c80dba0dcf955c58e2d1540a880d499922c76c8a54d66168947f50762725c542ea32a5128a87a92eef5589d60d7ed1e5dfb878507dd3b1decaf1a84c35f52a2979c7bfda3c255c0a92c19017b2eb27bb17c4f320ecba911acd2647627717d87559d11ee4592357f14664917f77648cd6489b1e5cc376131ec77ea5d63b3e0d4ee8835577769734d9f944f65d84e4fdefabbb09768ee9f244bc3258eae973297b84f345f4c695148def74ca8b64fe2cbb5662bc346a124f86ec5fab035ea48bb89ced7b8de4f8bcae59438314682bf7bc8a0c1a53169fd6612eefbdd7)
(br 125
(pk 6 25 0x3bc9f0a65cde1364661729fd1694bd35e47a8725c5f27c98377b7806c1fc9377aa11cfc5f024d0adf9dbeac3575c7419)
(br 102
(br 119
(pk 8 31 0x8e74c7e2ad2a536bd8e2779eb37b80cbd35a129b7096583931d1c4e12059fa220c0864465d6ea3e990194da2473db94769ef1ca43a2713e0e03aecf67b47b1bb3c7c47b065ee531dc702138bfe932a247dd2579672aef93e8f610ee50736e0cbdbe68e120d11ce5e304f12e811180d326f148ed55026dcba0ca943782fe7ae2601d1cf65911a5cd9f4cb8a6948be9a47dd1f6db9ba1a4d23e3884c75192e26aa5774e768deec91d0e02ba35)
(pk 9 33 0xedc1aa9432ec454893feabf3591f92b5d6c8ed0316945348b1cdbbad2b8ab4c89deeb3659346cb3eb31793e5952456ea231ef9c4fe58fbf084e4688468fc09c8a92ba1a54ed27d74a25d0ce2c88d4d1518d4a54892fba27c4f9796941779f25832dd6e14c8ab7536f529129a567ed23f1dabb45467848c8ac5a59f93f256522ed7e0c9306f91204fca909ef08eb306d1edddcc70ddbe97ca4e43ae8ad91b235018b4b2e65bb488bc081694991f034ceea9127ddc8ff3d16de026b2470f75d49cb5b018bc37661e722d6399966cb3d9749f04d4c8b9c250d5b7ff43ec7c90d9f0ccbc246357de1e51cf887974ed30f3922ba946a8b55b12d3930643ec6b964fcfb7b0984e64bada556d55ed30f43cb98ee2656c8d963936e2d554b98d945c7729322e56c4c9feb9d7118dd8eb5f3b7028eef22b19b24de1af772e872a2911ab6f52559a76bae17324086ed8e37f1))
(br 187
(pk 7 33 0x11ea8d47b5f7511ab6c741a447eddbb95e78cc2e63f1d94d45320e032e86f566dcd9aab34b98b42446e748978059c1d919156356c971e8ea458e877da7e15c5e04fb08fb75984a3cd63a2d2b2d3f771ab3380c4c4ee5cbadd7b3b5964b9f7c4edfbdd7)
(br 118
(pk 4 10 0xfa8f1731992e3d3b4351083ee6a3885dca5)
(br 186
(pk 6 15 0xa4f6ee9f20f7143f15b63ead5d1f56522bad54dc4a2962fcb980c9732135735ec08a60c4b93b9cfb)
(br 167
(pk 8 30 0x11f75d1a95529a53899fe397d199b725c2e029127c3bd1fd9e3a11684b98fc5a02fa65ca4ed6de26ada0cae5f63d104d4bb88ff1017ec570b9b7290ec9e69b2adb1d06a49f1eb1d06237143bebf61b13ab6869a291e81365dc77ddf217c5e766ca3c5fd5998dbdde643b88c6a4f9da57638768e95364d76de4b0d8bd325265c6758886a84636fb768fd543884d701bf6d5b8b1c66ebbeca505f7575d4bbf782fbbd13ed1eebbbd7ec67ce10ced04d76deead7ab6044d06b1a6acfb1dbaeb9f63760ec4884ea6779205de79178a54d2a132bf53be8a8496eedbc6b5443b911714d223767d9a845cc83d426b5fbf2ef9f06c91024b0194e1f8a65582f0242516acef34297775c706ef9c3b6dcf2fb12fba254ae6dc8e760bbec472b908afd4e322357b)
(pk 8 31 0x284ec52ee0299469969183009e9351bb17dad0e7886e6769736e479a7f9f6ef17f741f7f4eee24bc1904465312e76044ac240f9114eecbef08eece597695469fe4fa3edd00f386ec5a517edced92476589df4ae95914662d6deadb56e2030d86ed8e833fd34ea248f78577748992d580eae6dc5aa60d84ddd23442751e22ba5884a25306765d40c087702ef6ade4a66847834a92c36037548b74a69a7778b4a83c26775163f3b7e709d062d283496dd4d9733bdf4eefb7b))))))))))))),
(br 139
(br 171
(br 165
(br 105
(br 137
(pk 7 20 0x1925f06afdba2f2352cebf4037edef0580c0317a4affc9e63e0bdb2d5f408f2eb2b6d8e496957d72ed22406816fcdd85e09455f93eead25d82249159fb496ce0d8daef2ea6de5bf6b3f3caac38fbf3339b73b)
(br 102
(pk 8 24 0x1aa9f83496ce1a97caa4b390b04a297e9bde779377eee2282e6c1b771afb4e0d6d49b032b45bb2cb068b472bf2f987b644c5fe533a1d345c17df37c085bc597c7be50113779deaf904643b28bd9dcf33eef0c6875d1b2021bdff47c47ab02a05a4cfb4ce46df1ff78fc9be0b98365d017b14b1a7546b48b23e233396f41a94a3383f047b70e22a7cdf3d86d926c91f88c9f6961e87035225b01b4a8cd26f0b86f7fc694e79641b1279ea4d83bd9b84ff837ca67e6dde179534ae9e300c2ddf867871cf33134d5293fcb08b87bb80ace83197e360b93010bf569a670082b43a7c4fa54742e7767d34e7b2cce5291fd)
(pk 9 26 0x1be5297d6a3b47c629a490b8f76adbfe56c4ba5bd0e9a17024d02b7cca51dc3e6fa3f1b48cee297fc0262f54a9dc87c8ca3bf3fe015d0938a24f70d268b823522677d20be1fde0139716c75968777a1efe99b7c02a53141de9472a48673f61e37b3e87339308b3f00f9ec3d966241e1a82293523159ecb7914373fd21bdf3096ac048a056f1b7c5c171ed2447ff57c7ed1ae24a582a6f3dd1806ca29c3cb788a21e2e03a7e07bc32a96943f61e490b8ceb791f9d89fbbca517a5446f68960477346c82d03490ecfdab124493fdb34a7ff49fe297e5512034d3da452c9953f6965a8c6a7b96ba7bc6d0d9ab7b03e7241333107883c4996b51ff0233ea3140bc7cbe40d86b2c4c750e3505fb68fc9601951ca87026f37c6637e96fefdb16d8ccdb914b52687c0ecb4e43652f45e3de6c0c266f0c4098ac77c93e5d173a9e45c964f9743633771ec2e33fa1fe6f7d751d014a86a463147f97b48b4f7f2924722a1f7ff1c25d658e42ffa11c1f06b0f0878e17961e4517187aa8bcd954ff3299f56bb825879759f22931e780decaf648de5d1c85c8edcc461bfdc9f258c409e66f78b)))
(br 119
(pk 9 26 0x3288cffaa9e171a59bcca32e4bb28f5264ede6d9c85d54aa05366da4ef8f23796c314924ba2f96a28bd87c7f871d85eed88c97342316200a691bc9956a0335eab06cba41378b79190e5dc920839374829c9656b92db7369cba6e1bc7f2d8ef807b5371b5d3188b9e76c960bfc9bf6af3c96bd3ca9003c3449e3f378d41aa1907c5ce31bc17aa2f3852a06ea8de0443f216b6cdeca169b769230b4d30c6e4b49006372f52a35c6fb7a5f1fc48bc6c2d18cff92a375d478e11325aaa4caeef865ded4ae58ec34c6e6899095972f51e4511c392a4517a4b14f20376dfc9207e8b0625ac3038b4d27cdb994c54b2d749be69f7034aafc455a9bc6f9bc8c2301c0637b74961a915ee2c61029aa42d14fba68e4db92cff931b6d2a3793ebf0b40c17ffcdb73c329bde401f8d58ad95517a1aa286f0fe49d)
(br 140
(pk 7 19 0x1250b79e87dee31cb12c48592c6faa25bab6e55258b955061f0df87f780fb6470d47d1973aeeef258629f2385c137e378343604c2c916b7cea311d06cdc3136c6cdb3a62cb13272c1b7a7f306defc84cee023098896e9b9d0413de19eedf8fa3a24965e1973a4b6e86c5e79612fc98cfde3317fe83505482c2fef038ea8dd52525afd04c903be927f)
(br 154
(pk 8 28 0x3bd20d179de26333da7eaae5487d9c3bf2453eb6e6c1624757e4b35cf216fadb520e8544caf17be459efba2f4fc626727c4655bf3d93f951bbee7b9d866905dbb55452181b2b045f22fd08cb53a4b22b6cc2cf85b05f6c6432548df45edacb625455e4b7d64db1d6564d6d4746b9b9efb4e4b038b7d41129219a1faa8f33ac69a8979f2494a8d1ff4da1f365359973f7a3e9bb155ec629b39db77d02c3ce7008593db025de330baa45391de93ec8f601f30e473be6817f72cd2f27487012391fb2cba9b294ed3f771edf42a166f)
(br 213
(pk 5 12 0x2fdd45e9538ced1f596c97477aa524c9284dde7e5e91496db4d)
(br 161
(pk 7 23 0x3796c45b2546eadb0ce6f869a05c4f48bdb46d951249b333f21924fadadfef36c07ab559de7cfe80a7e474d5dc9f9b60df3f5274cf73b6d3b7eaaf70380dba9fb486c244dde0273c5a39296f8e8bc6f19bf82f524c4532a264b67e16a3a5b0eb9e5f839fd878ded7)
(pk 9 38 0x19dce59495b79c6c3c6f15b3683e649d88d77aa55df370b9c5837df472ad561b9d3c86bc3556ef0a93e07518deeb2db285a34fbd7427e752507ce361e821b4b6faa41bf2772f4f6a318be80c0e5d259ae2f4a932da453645895a480d7e718757cbd03a8c984e1cdf790224cfc9285e584dfc02726f9a5e4cd1f47a5b4fc8a761c6ee9bb2f50e161aa64fe9f9cf35c9b0b6ce1e0b3f9861f1b64d87a3879f4d247555a1be92de11a443f3352c887cad5592c5e2c7273cba034aa8d87e48b549571f81c77488d6497c751e8675db4924b36bf2d5c7e507d98d2a495be2f295967b4aa5b01ef0fd61e5a0ba6cee929859252b9cf6bf4fd0ecb32409fcdf474abfe1cb92260323f09b640e5d160ba34fc048a7f478d937df45e2cbe24a2a3e4aaad07c0b33069fc2ee54d94acb4d48a2d2fa3d93543787c72c3c8fde36ddcd765bbc0475b7b7dca2d649bc2f77c69d566341f4b637c719373a65962d63124e13d3ef66334d3f3fa0fa3e036aaacba37bea90ad1d9a62b527ebb2613f948b60894d)))))))
(br 140
(br 137
(pk 8 26 0x23d45e5063a923938d5359c4076c5fdc96906fe5fe586e8a0b8b3888de2e57b1b8eb2d54c24fe92351c5f7db0f105fdba7fb9c6eef010d3e8f2bfc4188b094b2bf2f5fb00fc0ef765f7979940c22f1a26025316f19968ddb2951ec3cca7db682cef7d2158b409ef2f4905f8ac6e5c1abf4199587a0ef88e3b233303f17d25f125079302e3cc3f2cf7e47b27dee5e69528d7d6954173503a3d0587b8a6c727bdf32deedd18a894a8d418f987bfc55e5c088e53653b3e8fb012aefa1afee6643b1d288100f93c898745f2cb1f788ad6e71ed1e2639658628e694f9a70f0b1b277f49b7d84c05b66b0b4da3c768d7391dd6d577)
(br 172
(pk 9 29 0x1bc363598807b90deef522516fdd04b9977dc86f53a403c177b28e9a28286522bb2fa7f53c4070daf9d4aae986c24ef01ba925abe22c13379dcc25f21f4974e76690b97ccfa482e5f3785a3e0b77f70efa46274e277bbb563b628fb7f9b1b7169b47fbdce2d23bad3dd94a6332aa972b2c7726327bcdbb2c8e249334a9fa16749d6ac9b7d812dc22cfb58c17cfbe2969ec8ce0bdcc11ddbe03fd550b82f567793992a86f7d58cee4cec1bc5c4c7de24af82e75845f1f652d6f727dffd9f17f8b2ce22c5ca90b233ecdaa91db7a3efed71fcf671490dff4251300e0cf7d277898532ce8fed680e6b475e984af765a646c0a8d61f200eefde1b7160adf6158b554a518bfc7622a4b6f6da3e3ce293729323b3b8b9be77a4b080bdffa52a3ee54dbf8a56f8e84b15ad6d)
(br 179
(pk 9 27 0x4a8f6d5fa3ddee283f46dce88bf65c25044dbe01fac703efa1a85cfe6b8debe6578d71b0412df4714694b253460e551bbd8367be9c094c48744316d308a2a4e874de0c330dc0e990d596527f3585e88c46f507dc3b08c92a43b770bdd06c6f83b68e8768807eca1845f493b84a7babf15063a77cdb943bf436cb58d8785c03e3469353fc83e5f0536f8e2b95f47436cb61e7cfc7e59094c5579ad1863c58c3d918a754637af99301cc3ea828ebe898a46cd69b22d3ee64fe2d46defc8ee7d61e3965f7b6d727d85b361df12489bef1b9de926b764496719b6c171a9ed3bcef77764661b3386a3bccf2b4905d0d466eb97ed04b1efa996591efb05f0f728aaee495cb88ebb2dbd1e3edc533f44c99db61ee5c505cce9a9d8b05bbc16ceb92958416fe7109dc92476a31ba1b172e52984fe73c6dfbd4e9)
(br 186
(pk 8 28 0x237d64cbf5548e87c0dfa59bfde863b6095b72d77306bba3fc3e27e0cde18f3837bf89008362eda3fbdf0b99144fc2d9be294d89b708b50f8491c03c5ce457f528fe13d2ce1b73286fe80fc1afa42966595fdad028d739fa4fb3b97a1b370077eb98fe7f8ff32025283cb09f58db61a9bcdb44173fe6b7394a993b86c83c03f2fb95e79482e9f8d077a4d2c27da64352f94c786d038a14a1b1f623b92499477be4f9dc492936b9c9809ab6920f3eccefe37f6c627db95338a18af8da7fa240f8985c451ffdc249fd25f0d9b9becf86dce02a267d079f67fcb65c578586d326b436e2811173e69db7b9fcfb30f9)
(br 207
(pk 8 25 0x6f36996032b6924f79de0392b19c7c6711ca29249b9d63295e30b915acf09dd1ce277ec9a66439d5cd837e9df3896936fb3cdc86fcd4db267dcdbbcc2e71197354966b92549e4ee760d8e7a91dfd03637f13a67fedf35dab739941ab186fc5419f63b7d3cbea97b2de050171824681c4f80e89ed8a5374e1bdae51a338c13be641a411bfdc0aca578493ecee3b09f11b015178cdcc638be57cd58fb11a95f82804a21af9b3eae6014fb7d97c4fae2528348ba4fa33784041572ae67db2c5867de3ecb923413292d07e5f06c5a882d3ef20acb99073d0f57320ae25a06d45e4f772a30d536aa0d477f)
(pk 8 23 0xb117880492e21b8b852923feaf480d7fdd73892e307dc73efbec3fbef3e711cfb60201a2495ffb89dc8fe528d5c9ee0aa33edc76c9f6eee62914a0dfd4afa6ac5d7235a05451ee736d1c46676eb2c14fb3fd1ff77d9918a05dc389fe6c594a3c66993eca532e26235c8093efbde43712898a246f0efdf1e1b0d4d5a672ce214fb32dc5fc7f611f3c5b9f735be4df013b1d3943d5441fc5ec35a3663f779ffbe94a34a4f96af6831dcdb6adde831d9df0f3106e6c8d1a5294967b51a0db98686fc517e6b4ca8fcc57d9dd36317286a173dbbd0949fa2069ae32bd8f63681f1b7dcd37e79f37798fde793ea2c541855f))))))
(br 205
(br 105
(br 102
(pk 8 30 0xc96daa8de31511567c83db986a5e9cabe171b7cb1a0b896060e290d00e1d5cc87671d3ea1d3e0d5f5ca46b397af3c749f35c267e12e519f848d4cbf25bc6d8d15ef6162f8ba1c07f3da5dfd4188dedadd47cbd3753e071d3cd106adc05c68b99dde96e87068cd7e511bc2e9fa1fcbcf1df701bf49f73c795f3ebda1716f5de5b82e8fd517dcf9a3a97ca60c67172de164ab592bee23ecf0e20ded1f092de17f4679f8ea37c1a95be419d2aa92cd7294f8f6f3c0eb72acd01d066f8d5caa3e4528689f73ca274081777a172acb4fdbe2e85e343fea53e43b286f4a8eb7f74fa37b9e51038d9ef0ba7ec939fa48c256b7157bafcd73580dd4f721e0b89dc88cbf9a875a5cf1b74d66c269b11a1ce7cfc9abccd77)
(br 152
(pk 7 31 0x958c4064b5a92e3341f78ff393dd9fa9ef04b791f9f63ff247783e1dfef8a8d478cf94a4763d907e8cd28f6452a5107c0c249935e31985a7c0aa0d35df74ea31fa28fbc39e4f205e79d1b497107d5ec2511bdfee5531648754a7d8b886da4b8de35aebee124ddd290553e75263133e37fd3ec3e13ec9922f3f058cc760252264fc2535a2e23df)
(pk 9 29 0x3a92431930d62e334a86f79c2b3ca905c481009d317dc6f430adad9652cd45d2673c47be797fc9a9580cba73c7274adcc97024b5fa3e128c4a32bd49f6e807dc6f2694ac519af9d44f7c0224f2e5f230689b29409145c39fd535dc9ba7bc43b6de4a5363903ab99cf6fbbdf735c4cc567b7d3ca69e4bfca01fd294fbb63f6f69151a493b97c9806d75733e97dcf153dd2a460ab4db14efee396fab99b739e267b7d0dbee12a195e63f25db9bf6529b7189ec09bc2fb5d3e35c159a676dbc8deb781733918e79b7b56296f00fc8cb6da201fd083db7b3f4f9dc90087262ae50e6dd856ba6c856cd9362f3500a29be06c9659be47f546f3dc2e3346a3f9403ddf2ae6552336d486f753b808cc2e8706abe0d1d261dfa2f9365f7f8ff12635cacb23f90e48a5f83e7ed394e10e408c5ebf4d21a087a6ae52ff511a8b62e2b42f345f229fb5356f27c79f4adf659ff125fe1706893364d9c25277aa37f78c57d5f4d3e8b9d8b)))
(br 87
(pk 8 26 0x8ced9c2f0b9925b685b2e575df353fe05e2a03eaac2efdf4e0efa70ec8cff97483c2a5f5cc7c75e9c669aa3d924777a8b3e5f4523efe71892df5cc1315de7f43f259ff0b23e1744465233bde0b7c4bdb9a249df357271883724573924baaad2da6f6d92e99de2f8efcae46f46f3f96e52a089223db38c484a3133f7a8822b03d4ce4dee34c586f3641e61595ba4db38f24efe72192d72db1ba48057c260212907c9299c523c5b245d1500bcfbf8acc5473a85891db98499d0e0cdb33a6c040224e8be4b8d0097cba7fd32e72380ce792d1e67873244722a3f14332676315977795b3477caa1c9f46a6bf88c3a023123f29544c5332545c83ce64be84e6fbc2dc0ed98b342683c9aff1f77)
(br 111
(pk 8 23 0x1e4a2be18c591ada26979cb27c296d2336c46b727e86bf752989a05965bdbb36d149705931888ba4fbc513f9b08f6d1a5bd965f18a542fce7435aff78ce9b0532e52f46e2329e29970b32948cc22e2e499cef0b5f26498c993f9a4d8243fd84b1d162341b9fa09a6de199297b97a654d3ec87f24b76db8c18937d7eb6ce341124d89ae59252151362c4de15cb24d39a9c642dcd02dd3db1f7060c4eaf4b9030589b90704694d3d8c42e96c5a080d2ce792d9d9933f328d723df)
(br 75
(br 114
(pk 6 20 0x35c8d1f975f65c8b0199504dbe19eca69b36c46308b1d3b941c508f749a9dedc88ce32dde784add3d890c2a499cf3e99f16763ee7e629bcc54d6d94af46dcd4b)
(pk 9 25 0x53613b825f63ed8a6631bd7202cb80ea22e4d5badd879cb2455cbad25c24a42a766517205dcd2ea5f6598826b9cc6770bf91f69b3f3a6d87625c63b80a6cd80273cb266311cd1c91ce326b31dc948a76ce84a6f24e9c77288d4e3013b27de294994a246260bdc8fb1bd92029a623ec772af6ced56132026165ce8ec4ca4ba154d9ede3778b269cf23a6609fc9a0d5f64b2e8967d86a47b696fd89d8cd9b6a423ef11e7e5cbf8464b3da6c2de4b7e9c1d23771fff60d7670aa641a04e9cdc6f2dd1e06f7984767de290e5202b93fbd339e0d77a5b25890e7da88adbb90174ef25a8b16e01161fd15f68fad48e3b4d47a7efdbb8ce3532843eceda5b919fb3ec16359b059f68f1f7b69aa5b726dc6049d431d92d3f0d4bd3f9c69b32876ce4c6d92de16dcdbe68c5cf8eddc7236e8e5226718de158307c313f97f34ce17256e4829627f4bc8a511f78cef6054093225c508cadfd80e023ab72663c775e82a1a2e48e536d2ddba9573972a449721d23259ae9b0929c90e7bb8ea28cec91d9f935c613fb64ccf9dfd))
(pk 9 27 0xa433b7d4b4d3f1367d965cbfb9736f293f97a152e947ccd20f949b8ff047da2904df7db1592fd84a5b11994044cfedb99245866fcd8c55271b3e75de7f6fbecf158114f84999f92c8f5e8991473c6f8601d318e948dce7cd131e488a525d43e1a9c6233b0759cc547becfe73c4e6c675c92c2aecbc296dbe5e973b6129b38f97219f63ece99c46d303b6d797da1f6fb244d951c3127f07dbeb7099fc4d9d26fa9a67f0241f3f95a73c063775338250f9b2c53b3f26e680e72015b93792ef1dbb867e6ddd0e332fb976fbbc047db952a276ecb7834f667db7adc4ca3cd26d14db6726bf8dbc93fa3e73ce32878fb52418e80c6f09756ea54f66c915924b3b99d0ee4db09a7d723735c06230e8c5debd267a8b9dbe52b48a73d1f33b4c77f41d31b97a8e15532e8e4d32922ba9dd3626b9258b)))))
(br 195
(br 137
(pk 8 25 0x3b8ee091b1db504b6e16c11b3558db9b2763a65fbb9b83769491fb504ecd61ba3858b688125343a674b6c6e7f512fa7e1d99efc5aefc3c769f96f413d8d2985deaa7fe914c4afc52f38b49251f7fd94496d260c8f2899937695dfbec1256f4ec6ba4a5b27dee77b3baa08f7443b7dca9363b8b238689b599a3be54559596f0a1e5a9adf43a485bf4fb06b6da50677bdc580256bddb66c0d4726edac493b16f41adf88d7778ab41ba8e9fd947f7147d327fb6c046200dbf6318b8aa97da14374d57c373a8fa4aab3bc54ad4a9cbee650d7373f8b5c506fc83719f4627d985be9a9d3713d8d7d2823641b496fa2234d3be925acaa0ccabf1adf63fc7cc2c3c77d43b013d85a6b709055a2ded6ea26ef67b9)
(br 151
(pk 8 24 0xb19643637a0a542d0a5eb7081cdbb6f35b6c8a3645a8fa7e73cbd04f7f6c6bbb914dbb6f1b739e4b692d63b8b773ea89736e6f41891549b270f27cdb099f5fc7fdf166b0141d59e487e0cd1b26dd878b5beef02fba69cf473e9fc6df7c45db30bec16813be2cca8209c9f2b54fcd5adc1bfda5534fb3b3c9ddf16528574afd0695324dff3ee61439fc6b3a8b9a6c85b878f7f3b601eac0e35de46c07aa0b987eaceeab048f9abf1f9bc73da5e4d7471a5be2d0e7f13255a3b56fbb9)
(br 186
(pk 8 20 0x8acb01b5d060d04f53ae93267e2b4adf53739e7ab1951bf6a651bd3a647f465694f9deadd81fdc0491f7a035a91fee654196a316d25c31d227db7378d224166f0588df725e9b8db8d20edaf3c1a24a7e9a5f2bdeee76f808de5e9be28db8477e9ab500fc6296274ca67fec541b75e783689be021bd3ec53577e1bcec7f7fe18a5c021ab76ac37be6ffba69c8aef4c26acbe49261ad1b36afd5bd24a0cc224cb8717a32dacfcd5cd26edd3ad56ed34e5f32bb824fb133b02fc44c085780fcbe7b9ab1bdf551ad7f01b9007e0d807fbedd43ef1f8de9dcffbbd228da6e530146b1f8257b83797445b806677535d1f3b997f76e8c4dad29fe2f9)
(br 179
(br 105
(pk 8 26 0x11b65e5362cb79de6a835f8ccdb554d3a567d2402d636e8a7b96f41798c9b006ab9507de2f8b9ac353fcb40277affd0462df4e970f0ffef69561581672a9e66a7618bcb282e23ff2f3c1722cd86a04f9db168da044dc1b4a57f4aa4adffbf7f1b4959145a74e6da5068fb0f1d838477e42c8a959dea8abe6fccbd912476c3cdbc1008ec664509bea1d3f0161f8a5bccaf9bcf257ba83189b4eb53294a23188d9ef456e0924a6df600df407bde470892eeec89994fb4133b971ddc80355de5f05dfdcf)
(pk 9 32 0xe78dc2cc252b9714f295188292ed32b4b63840b0d2d5c561edbd41054b64b92bf7bd4409aeb1a0cda1b6e92e95295a4f70e1ab9c2e4116859182e3c73c481754cc7725dce12da5cb08de77c3316e460b6cbec513726e56fa8f39e12c3cd93ee3e552609bbc97c565b0f16a0a8a0cb78057d0e8a793de88a37e4b81c63633d95449f625c5861f30f98a8a419514a26453ed34c3a4ec3103b28767d9cfb90be6703931632f96b481d9f1b84bdcef8aa28f3646739f1f015f38b340573c5a8f3676c3103b4a3e6b553b919defb36cefb56533e176d9f7727b8b0284b48ed0e4567fd35b6b95125667f27b9b86eb7816fcef23419f6771f61db3c118535acdb7b92e7b8158d067d9dd6f35059f6aa6533f2b05fd6da2a48ee0ac3c760b4ecd97ff2deecb3a0f932cb7d995367e1ac9b454cca8325c148ad546bbf1adae298939e9b137f))
(br 207
(pk 9 30 0x4ddda833b53dfe67bf99ae6ddee452d67e36e0462363f7b4b441b1a857a7dff1cf5cb176c0e3e81dfcfb3bb15ee5a809cfa2ac57a04c62d7c40e6df7c97379377d390fa992aca16a4c8bd59ab5eb3e7738d54fcde35d1cb565299248c7b032e5460cf9bf64ba657ec511ae476d2aa4fd7a15347b3566bda82afb47f1fc6f69596dad4b506cb555ae4e7cb6c56e9c76f51ffa00dfd068a1ae3bb59f8657bf3c74db6652300fb8fad77fd2c4d2236d988cac5536d00893a4656b81cdbad4bd26e54c54d5327d44a32b11803c57e3fe6c73ddc7fb9239bfbc72fb8bd25b3f8591d3554bd2fc63ee87cdbda9abdb228d8f7a38a189b774edb0948abed5135f48365925da5d3838a2b7bf6c57b97a06651b42863064d38da065bc559ae18cffd063fee9946f1892e077edb6f66936bdd4fc87f26ed5f346bcf2d7c83497e2729fd451c5ad12282cacf9fb9c63cb5df06fa2877d877e2a506f9b3be2847f368349107c594bf1bc8c717fd586f3b9f676b7)
(br 87
(pk 8 22 0x1e5ff3396eefe20d4d7f7d25a772edbcff01239a6491dda9d36d92e0a9577b0f1699cc57726db60ad0f36cde4702fe4ec0d4aa0a8bccd0fff4a4afc9dfca67255de2e7941e1bde405fc37836dab7008d7891a3bb89bcbe3b3be694434971372fc9b64acd4de28ce7777a6e1f1f106549577248ed72f23be28ff928bee3f6f237189e44fb9e58fc9779e18ca86f0dbe65bc974b1073ce293e3f81f746afdd8a0d1bc24fec2389bdece29ba4335f02efe3dfa523f69249d3ef34a1ff5ff1091bc18925b80d064b93edd693db7ca51d9eebeefe7)
(pk 9 38 0x187cd86affebed416d97a3381a6a2acdb9cf7f3b2d911a88b795aff882d5a4bbb179ebf15682b501a0f9b2fe2fcdfc5d91fe6d8a71265281ab716f0e718f86a6d934dc0eac4d4b6c3d6a8fbfae50446bf4ace796eec99d970371bd37562d04cec547bb29f8988c8ff6f06f3584e216530a1be65cb9b6d30ff366b80c695fb3089a642e73ca68f6288cbeb9cf850f16fc51e12230dee3ab26b08ff32b934c2df622ae446e5cd31bcd771054702a0a487dfffe71d92a33cdbd3765ab02e6c7f36e6756f4d3f77a6f39e6de97a0e4d2fa4846ef5306f0decac573bbc25ac609f34b8ce3ff78682d6aec455ae3f25525e99cf6ac1a4b81c626b985bf2c4950c524e7851de6bbbd3ff9525db6244cb566fdd1ab3790ac06c5d894c929620aef6292e0d370dc07e08bab37a6c767fe02b90b18b14f4c2e566dc95b9e1dc5cdd34b54906d1008066cfe7d924242e1be7e34a0b01fa589b71e52994626d6f94c02df478d8ec14975b86e7d9bf6a1b1bcb59a722a1d3f08ff140831122e718f86a821253fc56acfbe51649bbb561059d82cc20b9622b6ee44733b943b1a85ae5dec5c3ca24528af48eb95fbf86f1fc046d07ddc1b05298bdcb5fcd2e4dfd5b2f9f7)))))))
(br 200
(br 105
(br 152
(pk 7 30 0x7785f50db746f3dac3d1f78d34fe4741ac558d04179a3b034ccdfec98aa529119e76c091bc741b8adf0d94a05e79f6288e8cc46db2958792e8fc5e505d461c51c5764caf3d250ba6dbf3f147e67ccde6b53f438094ae57f)
(br 166
(pk 8 26 0x348bb0ad35964917de7f2f8e82f6ec7fd1765e3348d50e8f4fc9b8f85fdb2286a875f806fe7d63596a2fed58ef7b536cb4911fe4bc626bfc7c47e76659fdbf3f7ef708be9f86a517f4d5c8ec1ace65d5037f31d9ed47d54146f78ad0efda88e81024cfa49b70190eee595fa3e83d53fc5008dec3d636d8bda41416be172fe4a7f6e86d1e0b1a98b3f317c63bca3266ddf362f33a6a1d3f8d5f8df038daf9bfe326f2c177cd1f3feef33b94091f37615a5df7299c2cec8f80eac01138a0a925ab82416514dcbf623e6c9b033f643c28db24efee8ef78dfe9f8cdd94950e1b3be3cfecb32c6a468bd117c2d0ebf6599476675147c8f9fb956ec67c5013a3f85d1e6b25792ef35)
(pk 9 24 0x115f32540a8b49258a8d1b4026d06b45f37f3fd54022c7da4b48046d1aa0ba71dcfd48ca4fe6859197e9b0525856952521e2f47e0bb2b94fc5c6d08c350b438d2925bac552cb29403f188bdbe72e91aeaff3c3f8d4fda2ae58a4fce9dfd4a6cde9dc92bfc878ba6d968f33a485bd75023f6cfc5285cd39ec3ce9c5e9a47397cf3394a8f5fdc9931f00925941675397705849192abe35d3417167b5fb291997dfc772bc468f9fe674fdfb16bcf238292ca49202cfc137d8a09074794a7f11a89977461e69237f92a170201f3c1623770698782c5c0e9a6f49535efc031fabde36c2ec5c93268aaa4a7f3a39e25c0ea2fee5c7628df811ac052a035147b2e1c38fd55365e11b94a5478ec67a41799bfc11bfa9349d2fc5e4b8de95ed23b8a0b97cbf022fc8c87b3e3bbe05f6ddecf80a6e7e0a5029f8bbb23939e522367d36ce6f)))
(br 114
(pk 9 24 0x79209197ef2311bd365b8b9da6411a911d7d36fb14b8c1aaf4791f6a4cc1708d7dce47ef24a2f06aa469f7b3f9238f2cf3363a74ce792e2592ef58dcb932be3b04f8fd7e0d8f32a48958591c8f9b2dd05243123db099f224feb19946f1d0b06810d6233b1d06a237d9b66faac17b36f1f8b294177f06dd3059782c350b9996aca1bc65c90b6eaaba74d936920b535f06c1aaa53413285810597ce82cef560b88e6938cbe0d1b8b490c409951eaad2c524936c09928ecf9fe7e9a19873d4ca0a35bf81f691d9223bec990a6574c6b90f0b04f8fdbbe433f3c6bdf81b74e73cca38fdab222d987b5dd425d3820932baafd32e73a058b82d24d3751d36ad64d37e24ee82ce9b904239bc957e16e5d2c7191c05e42cfb7ccde0b7a82e0bac73273cbe927f88c6f12f77bee4c91f65f36f23da62c469ad5877259692378e7c93b61e1197a5ba0a6a1d5f238de4b05e5ed82f8b2f5b780fccd9367e1d188de95a081c5)
(br 87
(pk 8 19 0xbe82e3494d82e998f364cb0d48d87937b61259c6f2dd37ce0d51c16032512595ef00a946b3c7e462925e3e35f94d92db61db66691e79a28d1d99c8e87009988ddc5247c3808c28d4797dce76494cdc85f33038ed0534477712bd535b6e9c08ee128f8c5ba03438de4d7502a3e4c99b26423024b95e9b039dc50de4d95791986aef06aa5966cb6dfcf1f8dcb71bd87914968f987c164937b7ab)
(br 177
(pk 8 27 0x48f4ae5811d6d4dd94ba7446f4971796ef2f0a097e5ff91192e2f1a55f38c2d65047b734e37846025b85984ec05eda4b0f05924b41b1b97da67f330ed4a0b3e66e38fc82fbd878bea2ef53f4a8cf6c85b5b8de7f121bb4afdfb179c6654ab6d878e45b2506a492dca509fa4b292ed2bf1dc78de3a63b2319437994b78f4ddb3e63a7326115e1a99bbca5b7671bec7977a9049699cf2673b56201f9fd253ecd26e69954d3cadccbd3816e98dd34e82750b85cc8d282f9cbe3b439fc0434a7f528de95b9)
(pk 9 29 0x172382f6b16f79e76f4fd45ab11c8cfe6acfb6dee5d92f3dd3858ec9ace35013bc25b381c50052c5ad04d71ac6adbdab1f6a4772a0388e73c08d68a2fbec98d1e778ba7e9a3b771dea31ec92bc6ae54094a3ec6b361bbcb14468292a342a0d0b4fc3700e2bb907564d5b8d5814fd054ed81aa95c8dc04cfcfc3712236203f39d3fc51b6893f37a03b14cba2b94a9496ed4a5c988773f093b89fb5dc66f0de9285ed8a272b2e0462b71ffc02923b47e2b2da534eb909f29b046da4fdaeac46f5a425ab5c807e24e2932b19b81d251c6c205d15b9a5d4c25f6afc818fcb6f57311ae4e59f93f6b40e6120f188d6e58106aa5cc623f2f920f79e962312362ac40e629bcd69f61f6b4a3cc91dcfc6b46a1beb98a634c5529e45e8b039f6d25285d1e6e32e9f86a1746f6472f903994972362d2314aa3c07e4fe4a137c849957e6b9f66d8f1bca40584b783e06fcb6b22b565f0129095ca6ca54abf9d)))))
(br 133
(br 105
(pk 7 28 0x6f6f974ff9f6671d3ff91ffe84916a2df41f364ce475f9cf27c727f4d2ef794a0913172af2e494ae15517135fa099cef9a7f29634f6a349f08793fe2bef1d57323a3c7f268341557655a767d8ae5d631f7b673cce52a284c6f7d41e5539efb87925255fe1c470bb7ca4ce761b4a57d1339efe87478ec8e395577)
(br 110
(pk 7 16 0x87cd4bf7c5a4bc2468d7e19a7d4c9342a5b2ee7cce3eb5e1e4d4e9974e333bec9bffc0bb59c914c3dde6f5fa56b0f5b11c9dd1a67198d6fb19c5a8a263955c240fcd0f6f828e1468988d45ac5c1f0d734cce3961e4b36e5a4722bef2e0bc2a9)
(pk 9 27 0xf6e36daaa4974724b16b56cf85a08dec3cd58a5aa34d2446820b92823e9f6caa2698c69b9ec3cfb3416266afd411bce7898b84992b974bdf339ab093d4992cc99a8267c502da699e70d3aa3fe87de1411bb6d266a32664ce16c3d1c3c7250b263916b5652a0f91d87a5b36e674506e926ca1f3fec3dab411bc5a16fae73391d361c523cedb4c69cd22b0817be2b76cc2477d8fb7f3cbcf2d48a06a2671b84afc6dc81fbc7f0427ed89bc1be69c75f4cdd2d3523c7dccb0f4172b9cf1fbf8662e6700676a9d52c4b1bd7e71a0b6e4520b9ed70a21427f4d33ff17a9495344f9d09f3b0f1ff567d173ec52993da799a37416ac5d7db0f5731ed470baa5cf1cf1d23df1cf49514aa0afb0e37f6dce875f9f68f1baa89f1711b0814d72281446aacf914e85933350715d36b1f59f7938dd5b6827fcfb490b238e5878de675136e73c7f6b77092c923c958a495851e0c7ce61f3511d4a1bc38b5049abec45671245bd4df11d8668748c929b77645e9abab2498dffd0fa8974d93591ddc6f293b)))
(br 151
(pk 7 24 0x4853e9d8bc3b291b4d3ab179e6b8062c403df1d948db2c558630506fcf7ecd743e7fdcedf2ea0ed41b1f732c90b0941eac771dc4f796ae73b8da2413e7a69d36a8364b07099e7893a058c11afab4f824f1f9af560aaa6f09a4a18bbca45a0c5526ee092d73b8904d505479992b29db2d4a5b734e9a7df5)
(br 115
(pk 8 22 0x4ad5249975fb1d3d5b14461ba6d87a09f6351d3fa2ed5125055537ce14fc7ece1ba885c1b8d3894d6ac92c1119f5342f1474c4b96492f8fd04499a6e15607f6bd6945bc92e1e7da285e37d87935192be88e7e037d6945e5bd048e15172494a4955bdfbc4ade86a169b24a935c3a6dcd76e925031f705fb4d26919e4bc59ea14fe8a8c2627dd58492f3ec1f521d7579c542b069cf3efc974192892988e4c26ce5fade24f859f04cd824bc7192fec0bc94660b44f22a0bcd208cf548c310b4da889b9ce7492396f52739156364bc25bca54dc59599239c9d571033aa4ca54ad967da1c727fa3c46e217f4d6ee4fd0f94beaa8484674ba134fd479c828af9b1445616de78fc6a6f)
(br 187
(pk 8 28 0xdb3ec73c8fc8a35e6cba4bf1091b7a2c51ae9be738d57cc0b2f097cf7c6dc3377134392e122c849746e53db517cc5c1d107ca5c9fbc54563764ff32ee708e65e136f6f77a9058b275044605f1439782ea52589f6a2bc2dbf566d9aec2b1bef101b9cba531b97ed70ce1cbfc0fc871716c5ac2e64b63e1239abdbd3645258748a65c8ef0b6f4dbccfc2336eee0c625fb1b689c4d58b88cfbf9bf864be85d7ecfa1c8a125e830c7c42305096d8dca677971ae5acd8d4f1f85eef0b97547882f361a9dc0bd678b5677739bf36a22a098cf8bbdbecf86aa381f85e96d3)
(pk 9 37 0x6dc971d0517bcf3730a8c4dbf50d52a6ad9247051b02fec1b62a7cdd79e9ba23ab5dfb0db6d34148c0a9aedbe22eb569b9a62893dfd4c2264b1a22bc34ce11bbc92a4233a1ab6897514b1f446776b14ade6dc8ae9c967386a998a596e9fd35ab7ecdf92a89b85bfbdcae87bc685b516d8568f659df54177f3c6351320f0db144620ffa87161dfd4b7b6cdb8b25bbafd04e799f882e64166e3af13fb948f3f2af840c4482b9cc29925ce79b3d4e94ce46a5bc2791b5f81c9f298a7be5bc460b29c38a6aa4b81de15f9dcdd05f492cfd634905ad42446825e3bf89c66e69c47d2ef133bc9976f8e5e279ff48a3733b15329a9b6da3c0a124c5957932354902b8a39256126bf94c5a0bda26d253f88cdb8bc5b8becef1330b9d322f389b7456de64fd05bec9bf08b7a634d52207fc84c17ef3fc8ac356ff124b3234cd77d9e53199c699b86f3f3be0875ef325245fc46e995bc28785a3dce7da64c2e9cdb915914d96de57be892d30d555486bc97c23094a943885bef5ef3ed969f8929f38899f69fbffa0fbea0ab4d977125e239e5e9f9f6f0ed92508bf5be0a8273c45dbe239785b85b79f6fe672b))))))))))
(br 122
(br 111
(br 114
(pk 9 32 0x8cb3ec56daa8e39a19ac6aac5b3da56bc28f20f06a35d967db791f9ad666de0b8a3adb3ccd5f0cf9c6b056797fb5604a340b35125367fbcff8420acda3843cf512533732b562e0cfdcae0a057551995345e7abe38d2c373a5bb3ad9f1d328d82f5f1c2d5938efb77ba10eab5e6d34cca371d0d8b7ce2d8666e1569a67ffc2779b7a4a1f69a6db64f96b3246e1b05259ac4e83c2313b2e3c279ad9a7927195c1a171899496ea08dff18b49981afb3c9d821069b82acc0679230b7a74e31ffea74c62c5259977086ed71e7962f8c437b89e3c8f9ab71de4676994252c95e372346a718e834b7e71626a0541a8c745e46c557080ee7995d4ef7d96ec6673f6f316cc57da5e334c7086999866fff385e17f782b0cc71f7b2e11cd3cb148eaa37a9af1f65482fe159d6b1f917c2d55e178dd933164e11ed2d478171aec9d23d970f79c6b17375d9557394adc981765ab76657fb9c2d629fe833299a9569c87e3279470ee4a56e3dab14bc64c279fcb)
(br 177
(pk 9 26 0x530cc4c6e2ec9d1f449f05ce946548d6517b140bca8849543f277ed8a460ec8ca32511e686a138dc5e939d55ca1627476c04ca46afba71d8493ec532e2f15e1a8ddee4b2c909a4ea91a59c53460c73c55b8c13173f6277b9a57e65011a8ec539289d105dc60babc2674d38a7a69290123e693ec55b9a40d74859fe6674dd39ac231704adafd96459c543ef72a89510582b3dc5705604170c719b605194acca3b494033452175f0bd7621629e824a5356e62599947f9d9c676a568c8cc9a8dc95a6af8bda48f2d0b4d28b2b9a32bb0be871a5d8f4983a4c7a19c7df9ca3d28fb9fea4b76260568ff187a121de9c5394f191a68ff78c158cc8706119a52c80acbf8a266bc48118aa27876dd9553b66a098d38c76cd1d9acea6e236ad991c02524d1f963157ca5f7e4f743084315f7ba9164085b2527cae2917c18339abbd469af2c52e30af5f8c8e38f1ffce38d1c86fb19345da51650493eb35146808438a2c517902b5f29139b4ed2385b2cd62f6953ef)
(br 195
(pk 9 29 0x5966589807e9527d977388c93739ff4ab56834d13e9115cf630cbf901f723c1c6b5ce028365a3c9fa219c5c66339308cb424421d7fc8de708d7cd39605c5821171e02c905d9d961993358661a4110ba7e6a8ad26acecb73f786ee9d9fdb172c4ff779152dbe7d55b3a6272355c332d3ecadc127c37474a8ea7673d4cea961a8215f1993ebf132314c8eeb2509ab647830b5deb18bece514f8dbe9907148e6dadc5ba0cdc676b6ac23298b05868104d6e0bf2e3d78d79ad7cc4a5db749f038ad170eecc1aef653a885ce82109db2c662fb5ed20b8ecec94c5ad97ebd17f3e1dbbc73eb6464946e2162b9c46d309b8c8a3c810b9a638c8c670d27c42494de68a6338c8ad7d847cdf22eddfa5ce2307a2d3a3ced8d1c7ba2ca3d7c1ef5f728b4e28a69638c472a762aae9c349f1e635945fff1e417856042e33ca995f327d1a35a1741e0b6eb2e62aaac61a88c2e823b4648aad3a0c6bcf9c666314697ca5433678f18a7f8127d1ae54648a7185a3fc651e7008dc7a78fc936582e58c67e5cca5a0d12c8554d6699f68d1ef8a2d253ca39c6e746597de1098acb37465def3a41d023b5bdbb)
(br 186
(pk 8 29 0xbb2dd6ecda120b8986dba6d09563442f3d2f85b695b7aea7b4fb32b3ea245169e98560563f227d44b711a344fa1e2b98985d763bdf2c7e52b509468bb020765c8d28859f68dae6ff0dd5ff2169332fca573792717d63010bbb417f70ed015c1f9e82f637b89c0ed691a31f98ca84cce165213e4c471a7fbdc25ca27d21d9a44d4848dc175d97c5f2720d6e1bb1f9fe3de702e2d1a4f8996e6b694aac7ab059cfb65332a546583f56c4e3cf2ebe0bcd8f3dd1e47a34ff33b6cd3348fd973c8340805922d62d89d108f9dabcb)
(pk 9 25 0x56db61edc5465e2b468cc598a5df95f95ccbee519518acd5ccaf259e4ffce784a071a535a41e02371b0560c952711f33013d5f394ae6af12d05b32a0cb49f6917c213b13e2c4741e8323507e4f18347a045cf216e30a57c8e51c1834fb11d9d1905e35a4174fb97b27569103fa229951e9e4dc158326790bb0ac7bf9107e906a322de2b47c67338f1494427e413b70b6454d05eacdbc909c94451367114c4170f8f28a2796290b1485f97fc7ed197271e10a4ad7842ceada3fbcf23699636d3d462118ccbc2602d26d65d132dc6573396e7911449ff494ae718cfbc65d2c9ff4c950ffd562c5a2e05eab13bbcef523741b2f9c09f51b89d968f071d9cb5b106a6859a498be4e1333f219fc968be353c8c498c4ee5ce7b2506953599c5a2e084586bce04e289d0695289885c65d1fcb1e811ca0402bef769ef75d5)))))
(br 146
(br 119
(pk 7 21 0x1ff174fe874d23f32c57df232993987b58bb07c272edee7195c7b0c13e30b4fecb830df2a3a0d08594168ca1c047a96965d2ecbd46b2d9237869212e93efa6b0f3ec2ca66b18a5545060d37c420d43b2a9)
(pk 9 26 0x3f6b3e45611f2e0e45a66f09158357c23f2f87815fe6da282f5b17458ad85511ac585c72cf91566477f23c7af194abf6f82b10c8e75b6adafdb223b8c0566cb7cff0dedb3338d482ce31e4d6151e6ca8d041b45fb02a933814ae7cfc8a4fe6c95f7da421ec3c5ccc71e254a57e1c52f684f9613810e85458abb79ad9c8c236d00859e80b54366e017b90602957ec9c42d2108b3b4b4ea3c3e428842d466b79e3a13ab8bbd20d3a9b8bf7e43670f5bea415cd1744e00b5f51a66e09cb0b4cc35af88ffa8b0b6541ba39c7e105b285aaace38d486f922ad6c7af743e596bcae2d4d599551ac3cae9af18f4b22ce30a9746e65213b2595b43fbec3c46db3a9fca565a936e87332b8540b056ec16b6ca541f1d0685eb682dc24c657456396b67085dd1691d74e372b8a5120bcb6b1daf76985ace32c4b5c53461182a39b67f05609c917c8f1e20dfdcaf992dfb648dc2e474399c0ae18c7e41ed25dbc9158b40b0c476c9dac99b19))
(br 151
(pk 9 34 0x72892fb9d9602769ee7a7f78cfff52ebbca42a5e9d497052ab57ed9217918de8303aaad7ba7019da968353726519736fa5ce575fb95eed7b9743e738cf6cff47a1de3b903b54ede332950fba7b93ceda3f7d967b9b7e9119da3e2902fd934763af3c53a51e01fd9884676a55af7cdbe121637898b829b9d2176bc3b1f5a9b6244d96fd80bf8ae35cd13929a47fa911a3fbc29ae17de5b63d29bdc2c3673c28e119a3cd96bdceb3131d196d6b1afc052a87125b95d06451bc9f32c31488d1ee57edce7f36efb0a5d52e8c02e9520736dfcd27a1c9bcf7fd807bc3b769743b929ae4fa8c2f831d3519da4f964a65d41cd02becef16eef0de4655b6f1d9af0cf72e5a4db8aa56312c8dedbd3eca6867b8bcec4c3d3a76975ba6b81d461bf2431db2a3b56416ac040e6b9d60f44bddf303a6b6c3b1b6ac2912b336e75bdcef900dff432b815751e6ad9423ef36cde4b21)
(br 161
(br 106
(pk 6 14 0x672d9b07c8fb7aa956e4e7815744f828b4541b4a89c9b15bc2a420d89c482d215ca92fca657750919eac1886a64714d5160555d7843ab)
(br 81
(pk 8 26 0x1449da546fb11d9d1e055f21e19445ff2f1b48ce2f343ec291f526cbf88fffc47432d2e4a77c52df47963729ff56c0abe672978c83e6b9dd6292630f51c381549b224a36f84e3e2ee699d3762995866e99b72fc64058c8b11f8ca6d52321fe68557ca53fda51edf23e2ee726c3992e73313268b1765a421fdbe170b43215561e7da697f566f82cb26fc644a8869b6f16898ab2dd495a0945b242934524d1c53fb148dedf0566ac5316db994bf15cd373cd92b5ab26aedc843460dfbe2f85cd86bd6adaf01cbd2a42753a3564354d5b6e11ff98605f55fade6b04a39d545066b2ed18a5b40aa982557f85cb7328a5f6e743ae45f8fbdbdd273c875f34c6554620563ade4842116862d0a679a8ae9a8683053fdd50e4733995461799506a2aa6fcb)
(pk 8 22 0xb4d7ff0b42d9b0c2d0568c85e1d3d25a8d5178d35490e1f05a1ebc3b296b935b24d4530e32e2dce33aa16a1af48703997fd826a9b19c0feaf7934aa76cfe5853871f23f463fe86754d77c6c9d3aae985cdb73bde4283b77f987c17af058b5d314af4849aab3e52907a34ff56dde559a73c2d5d2a8aae50e37ce95d2a2f32854835d55196e51c2ea38589bbf5e6fa6c644cb21276ad8582f6f2e9fd35176e52b0bafb157782e895de3158e957a44e866de2d5dba705d54ae685f6bd78d276e788f190a1cf652e9fdde799ab94649f75a30bc2d7f4dd58873b028be684ee78ce8e1bc4f193570f876d90fe3101acd0c8e595195d7ee764a08997f7c5baf268deba0935d6373ab66716b3e5fef2117)))
(br 106
(pk 9 29 0x9f1d9ffa8d2a591bd06651b93506294293e3d1bc158530567f22a1d632d20cd6d7ee110e89304b9a1506f196e8ac51863a0e14c620ad5cc9f65a546f2dd973c2e5ce1269344fb78f42a4739ed7aa9946f131c25ba1e08d3258b09cea73c6f4a85adb906fe23b290614eb139d02bdea92a2cbb722c67624294245c84530d0ff06530b06885489a0ae9cd77ed065ba9ae46e52aa217be28fe5d188ff0687c29372113f4486ca5b9b6d7ab14428c40ed592c259f0b5506a4a213f999341664a3a4a17533fd1f1c9145daa45638466d7884245bdcf780b34059a5e85bb79372466a6698844702fb8357e215ad5328419a0ae4a20e09358a37baa1f9ff2ca0c2dc8f7c55d1068e3b616c995b314ec48ba959ae1253164d58a9b96329b7548665628bd58760b128a19e0817ef727f13a0dab658354f9)
(pk 9 21 0x132909b7cba8e5ccd06e8edb95bffee5c69ebc4720e6ae4bd1bc321b289a8f541292ae4ce654de9c999e913a1dee056c54321c8efb2dc878f232ff3a76717dbf347d90e358a5b9b5a51978d1fca64ae4ba34a7ccb7df15f1937c9815bf85026e4fb328dd0cb7750ba33150f2c41bf89c2a5d28931cb9437cb37d482d95cb9acfb4dd598a0560a127f2320927be373295c32526e582596e54d1b859ee4e3783674cbab210550e47cd02b135ff5178fb5d58c5d1578c2f2d72ebf61e674d329d88f19778477d85b34fe2fa3f7cdb43930b59465b98611ee466675f94d1e2aef80ae685e2cb94d23ede7623f788e2d4d8c91f0e5cbf8ba167f439da6778d0cb9dbd7efb0a26fcd725cef8cc171e464991f0e658d099f67f4d06a350fab3560b8f04cbced23fabdc4e5f2abf9b7a3ef9ab7fcce3566f34b30a4d4782b1e113de652117))))))
(br 143
(br 151
(pk 9 32 0x1dd8422fef2b8a498461c2d24ddc41e2e875c82413d409de26778161ead97c29d4439309c0c82a5e98de6dc75af7d188552a3b94aea7e4397892549ffd95b4fc5a14ca6936e86276defaf0a1f18b0f77ab69fd993fe709c5a41e9f94adbc72e561ecb0289db62d20f6bd35ad918a53fdf157bc5f348f131e93e6c9956a9a5d61e8e6d7ba3d0ee73fdf428c546768e86dba270395daf05f6c0b85229305cbcefc3c6beeceaee9a695d27ee6640afaeeceecb17a6c761d17a90ef9d346de910a1a8d963b7769b3f2e423656b86505c293951dcde2e4092a4c6f5d13e48ca1b1bd2a270118eac43a4bf6f7238764729b6f1eb6c6f7ba1c29fe5d94be96ec0b743637749d1f6e49c13be9a25d981c7ec99b23b599748e9b3f27ccad5adc0bddb01a3e154ba7779ae76a1a1f61e452e92c05465712ddc5d9a0bc8d1f3b4972cacc8a4f94cae37a1eac2d657f)
(br 161
(pk 9 26 0x1ee21779beca416b8ca5ecb6905a42db52378ae5249511de17499dab4351dca69746556d72db43b959669d5a693826929adf41e098577975be9a02a3510e5de172709f566acdf5433329755b9f8ec0232a4bb89f2b6ef212f8de3a3fcbf88e21b075499d3f43e90a0a8deca414738b5c152ed181bf8b2828e9ada2691bd32fb0d963fe9f2b8bb35b7b562b90815a50fb9deee9c156b8a5ab21554c8159cfa172d36ee4b98d36e7e47779ef3596dbcbc1789777f02a542926741799cec046df0a667ee715fbe0709808b97cd2fe17ab81b1fd3f77a0565fc45afa715f0553ecfa5417b92e9dcae6f05efa24bf212995d9f4c95b493bae4ced727f4677a5f8601518042d13484a1a1f92546a25d389bc766d3b8feaee74a939449233e2a74ce2765c91fc15fa52a18be9bcbe149f3fe7e6b9ad66531bc4ef7693ff039fe5ea210aea91fe1d964ff242eef09faecbda52a8e20afb7e686fae90d199cef19)
(br 121
(br 169
(pk 6 20 0x9f8ed176d06bdd5b43bff1178766c7665d9f16e3733a4804fe87659b777cc8040df1f9c1f7d1df4471efb91d939af533882b)
(br 111
(pk 7 17 0x62a540cdb2da43a58f6cce4c664ccfc26be3ab4cdf79de9fa8b4a1869354c4e20f79364d3f208129a69d76c03979f2a978559b6ec44a8d6a950a80dc44f92692586d72e295514f954be7d2f4d0699c4eef05e6cc9597b)
(pk 9 33 0x2299f3fbe815a57a93e7ecbcea9a574b117a5637a6edb7b84f9c26ba77abc829a19a55ee31692efaa8b6f16aa1c74379ec451478a24746f4a80e6ef704c3a8932be7be7c3a9f3157412fe9b54093472b24d9f8ce33e2e58072eabb4ab67686d457e9515c9c5ec92c8ea1f5e0768b80a8d0d352fdde8783d4ef4b7f11483eb7263fa3d8a7fafcffbda0bb4c3e439cbdc76aa88a0ebe559a779ff2fafd0cd69f26ca8ff359787f513fc9f18bf61b697ba6a3d6e5f5f92cd7d90bfde2dc09df35ee87c5e038bd153f3d05e2e8ba2ac8ffe585ff4145ac2a2e3febf57bfb6df5ee6ca68bd1e3fd534cbaeec2fcb1c938261736436bf179adfce84e2f4fcb7c9e22dc4e0ebea1ea8dddda8a189de12aaf955ffb9db78917a6a32cfa7e0cdb78dd35ef0405fc318ff5b6599cb21a00e6f129501ba75f95e590a82e8d069edde52bf9de7bc46e8f6295498fec5fa9f8ff32e71ff6cce1ffc56e0aac804ffd94652acff5035b24f9c4bc41e079766cd7a32a6753b)))
(br 102
(pk 5 22 0x11ea82b892d369fefab997605212eba842eb348d8a03efd88f44529a57cc0a9a9f78cf633)
(br 127
(pk 0 0 0x0)
(br 110
(pk 4 6 0x9a7572eceada4a6ccb0f)
(pk 9 31 0x137442a183aa62e5d258ca2e5ac5a757c16b5a6fa8752d053a672def197e0837854a91c47651bbb286769eea6875fed86d17210a23b7a8decb27d8a368dec54b4dccafce9926e0e05aa33aa8845ca88b9bcd2684363e205ea94c34655118b8eac2d21aa9dbd49a0e7ba393e652e9442adc7b85331ee14423b19ba96e82e29b3f324ed437b054574fe1f28b297cc50a6ac0ad8a768dda52b926ac9cc52f0c71597433b4ae6b93e629b97601f80ac858b6629e8bc13de834b703995ab0b1d1834ae5e8f4ca053f6ad364f828d59b8f505d4159db44a30488725b60a2b82b3b536d7be96e2e272e4133fd200ed804b5ce5cfd13f2965dd941b18f423dc8b8a49c17ea5c9d96ac59a03add365fdf3a4fd8a0286ea9af61ee142ed789f6dd92f993f4c52f330067e8f65beb7d358a87d041aea3a8badc5e2769e22b8690b9287e7697a820d1bba8eb9932bc3b6a31a42932428264885941a6d85d3f33f510c6b9975bd3327708b51a656ac1a6e693b4766de7d6e32a7fce743a16eebc94d9ec0e29b2a081899dc26e1c9401f2dd96a6dc4cfd93c2df33995f45e6d969a54b614cdd6afa2d51915834c9e24b4110890497ea9349)))))))
(br 115
(br 137
(br 118
(pk 7 23 0x1226126e370bd99d4d4d85443d35496de87cba3308b66953aae8284f104cfbd5b7f932a55eee74db6459a4adc6c892436a0969fd9a457496b0d7e4e20466d3448251090add36ea6024dd2618d6e3)
(br 114
(pk 8 21 0x8fb798fd2dde17181c6e09c9176e4173a11fcb5cc9a305bfcfb0c1347531c60bf92dde119be85e475f09f38f6fb1e05d1e689c5f9b0df2d24b90b3dd1d9475260dc8e9224f624b28c4fb725db509a9372395519812cc1ba48269366cb09fd26f6f43e4756fca0ad404ba42124e9fe310c7e8f472ad81dd42cba651251c158922f8bda442273fd9652f5516c2ef90affe862edff1)
(pk 9 23 0x1da7dd2dda224f412a5c06dbccb478f6fdbbe45d77174b714dacaefa6c8aa54f2125d358de866bffab3135d2a7047a77e0e14d24d212b6f4daa965ca6e9503a89d3eafd2a2999d189269859b224ebd44b712749da1b9d054cc614c3c4817c661e3dd5fa5533d1825b3e55bea050170f3ba388f460bae85b6e29b285337198d25f4ea543aca25ca64f9edf4af6bd7fce6dc7729c10dceeaa12dbd87b3e8fbe97d2aa2b54705863c632c15cd4396e152a7b2ab2462953d89269666e952edc8aa249815af33397b181426192a6772fd4a226ca137ca54e75327cf6146586454d4b921abf53c8905a23d58dce450b12ba186c4e78c4955ddf43d329d0ea7c9af66e92041ddf5726e3a17b482b47784d68f19a941997e6bccc49f6cd364739ea954bcf2db833f2050d2a0a5f9d09366ca4cfaba3d939081702729729209aec112484216c906682e0133aa78c9c492f05dd6fca20305fffe4a5e202fb5894351937bbc6dd2dd5bea36f3d24a192eb628f9a45c74368f7b8502ca904bc172711c1c62e3)))
(br 152
(pk 9 29 0x1954a29f5cf9ae8f8094aaa7d95c4e7b556596de4f8dceed585aca23bc9de6e18a62a5518a8a0743e7f89dee590e81648abffa5643e46df4fca5abe2719a005be5a464fa69cc7eaad92157ed66d58eb8c3a0b77da53f19f86a3359dc2d049867cb55aaa172db6f3385b364d94c532333965ba71ace561973e71865691fa1f4d50ee718a6ee4a7a80f234042da49c9f077ebe555be590b7393edd03bd9363645ad4dc71b7c2d7eaa9a7771338748f25240c7a8b57ed5949f69fb7dffde1038a94dcec901e5714b0c6e163bcd9bc753ac132f92c88dbabf1bdfb7bb9cea5a65c824ec90b4d8dca67195d745b171ac61b32b88deb9598e71bde784ae28dd246753134b884a2a41fa28f8e31c79f24b25673f0e39ffb8d31e3d18b9deffb2895e1720f43e168faab9dbef75ccd8f191bfc71a94fae28f9a6904bf55c5dbc9d124cfd8c16a4aa84a1b18cd95d34a53fdc4e3768e32717e519a825253f73dec659328de9b2b8a64e11b8c363a4dbd9dadf1c6a502164dbe4a6316fbe6f3cf6378264675791d32e92e25267e0f857e7ccdb7a0e909b6e0954a9b8a4f85)
(br 97
(pk 9 25 0xe810d9baf93bb9c493a78c543af2a4f2ba01dd6a6ca12872e88dce57299aefda55d4ed719e36b093e4b498ee2cfc9088ce989cce5287cd62d29b6e1c28e108ba370f8484a49a1f2351cf0f38f70eaac87d9c26d63cbaca4b43d01c17d2eb43ee74ab7524ab343732e746a05c2474d6cfa6a491fb563c6c55a88d252ad91bc275412e30dd94c52d7ba1f1391e182e65908cc920560bb2e2fe2fd019a4935b11d13aa955499587bdfc907d878f70e3543e0bae8ee6f12668bbf43873e6be2124ba1be6c5d232936f0bb8cd653269afa14b6221717f9d50cb624e08fea4892a41f68d89271cd4faf6378dc214d97c1bcd88c25242771b3e092a7a9eccad588e6a9a3526c13919aca53625133d95e14234d249c629260d4dc71854db43c130b8fb4be73cd40bf849241efa4e6b1116cde68782f6c417651e82e6ec2b3a3143533e219ad887a077b978f6b43cff1879248c2a659a8ff6d1242e3965aaf11c71e1182b8cd3c6cb4dc3e1188437c3ccbab2e9357642e6b41f3ff0ce3d348ee2fda00c4dd69ab8a1f6ac72cb2ee2f9df)
(br 87
(br 86
(pk 7 21 0x87f28f5ca6b2d369a8b46b2ef132c8c2d262e748066a3d97e1172ba5289d37e8d63fd7446fbbe792f06b1a35eeecf94acb4d5c70f10fc5f587bdc6e0a57119377cfb722d26c9e0d8835451248e230510b3812ee7191fb94929a8088d961325df333e14d25e27599fe33676494adfe7)
(pk 9 38 0x1086b6ac9d6ddeb16c3ed23f23a6a3965b24ff0d4050fe56a0999bba6c232d1261580b2d1f87c4da1c5acb17a6b0ff2795227d0f00536cb7285e4ca44a1f4d86c461fd4421c918470f90fe4ae536137d23f35bba68e8bc1c0d44666a521f1dded5c0850c08defd92e95bbd3d8bfc90fabcdf2729394f24d8acb1c95ff42e927cc100b8cdf2329428038568f62d9f4cd96621a1efa3591a9282d5fcc467d6ddbe384a5b78687e159e4cc330adf438e1296deba3a4cc2b445b4d1c61c7f5a1e77528266a87f49cba6bab6f4da6a396ad2acb43866cbdf14a95a7dc4dba8117ccd34f744268a08fede4d92669b4d4a79c237851a56c62d6c0b72d34689099091aff248aead8b9022d77ad591fb8520aba7f924e36f8bd0e2eabff68ef484f6867f82a3485b49235c68ac8737e346a414515bfab967d0e5fc3c490d4aee57d3d91fb279c6b00ae5cff5e187cc90e7ebb996d58e4e3175964637c8fad628dca561f3597064f43ca408cfc84c8c4e01291c2cfef8d79619a94df7f9df88a49a90f8428a4d63ecb137d3fd97125acf37e87021309927a9984ac84761924a4d39675a29be767))
(pk 9 28 0x3a496b06e2392594e9ed9c14c0a49b703cd19cbc651b9086551024e248a88e6b379354cd766343e03138cdbecfa8d2d81c2a926bf0815a6298961e1099788269f9d4d49fa889c667b0237a6d4832a996a69b22f4d9368ec3dc4dbc8403e12189db9976b8fc5c2535117afc1b3d9a62a2ac2ffba3cf6591b6c6d22110b9efa685f8a7bcfc7a140a67433bd21329d4921f22b16b0f4d44227c81339ce812c8928e17d4cdc0336699f852281c35cde1837494d89c846f6ac255c5902cd0295d4d36215d1b2556a5cea2475f695c023795c42ba9508e159caadae6537c9cd29597ca4d916994aea671694a93e0a958de32af95c430c56c4963293584ae4280a8d2a5737c9d0fb9c52a60edf8bcae957385d7c524d13f26da2134ff3e5989dd3a55ce676b995248c214fcbad7802f25a9b43b2d878054a3c8fde10a13f3846cab36ac239ae31acaef247edbc65675f892f24611894d1e48d745d718a66f784a421ff94321d953f1274f173a6c250fb0f2b8de1bceb6f11b56718cfe12e8ce6e423518b0c2a61e262f67f894a9b785ce3777)))))
(br 164
(br 151
(pk 8 28 0x2377a09069fb7436d7691e88f1d188f5baa30b554a906d2464b492cd9899236b0d28707b6592b526cdab1cb0f4dab616ef3bbbb267f0d5c38341298c4fb290dbbb25969b721d664236f2d6aed4d588ca4de364ee4bb49fcdb94cef7da6aa8f46f1092ca51c34a48b5d38a1eeec2e4d36d59f69a138203720b52dbbb5f8f48e9a4911dd64c949ab169fad48e65bbb2453dd9305a6c3e3ff38524ea909ac82b508fbbef5c94c2977dca5a0cbc471f49a0cdc2e7eed0d352dab00919a45e5d95d0d24b23129fec215d)
(br 121
(pk 9 30 0x2adfa4a6bbbb3fa548a7b06c0563f692ae6cb49f6c3e0cfe518dc0292741b1669959057651ebca26f863bd87c50da436a23a435751b8ae5252b1c9ad193f91d879c4de24b0c2c7256edb5e955920c9ba462dcd7e576bd2aa237a99459486e2d2db8ae534acdb9f6b9e9c6b924bc1db90b553e99d2a3d2ec7404f6d77792586cb4fcfafe4951f8e4a627e77149a8ef134cd2a97946ca133de03fb1d4ffbb1a72c3741418f525c43b8a7fd341702e7189a5ce591c94c6f2bbbdec158f63dc1a2967795524495b918ae8300cd6965a7e777dee9c2cfb2abf8ffc4aadb74c26e3b998aef7587f825b80d7e37bbcb2165303d36ba00e4cfe6f79ef9b4b5e49189942f4b17e6f8a17f13e637c102c74a7e827f01bbd5a8c619c40adece2361d5fa192e547b38e95d17c6f2321)
(br 161
(pk 8 25 0x518afa45e5be0cef6fd0cb37fd636e965cea3151ff6f1fc0f2995cde5cfec379fc6c860462124370d46ca71249f6db4d77a75ca87f0a94c1bbdfba20ec377a4b69ad3452b0eb151b21a3b732ec62fd95d6e51924eb776591bdab16815875e91bdddb565e5b9464951e2ab0459f100c36dc332c66f4d414397c2cae7f055c564dc259671497bdeaa3fa7f0f8a40c37892779c84379061bbb094362f79e1bce96f0ebac2bd4bcf1d6296f0df7e2f9f86f8c80318caacfbdd390ff6534185e3a0ac0bc3a2435b85)
(br 165
(pk 5 13 0x5cdc962695993db17189b6e98dbb39f8e9b5c9ff5a27ed2cba94905d949f9bc056657f)
(br 111
(pk 9 28 0x6298fcd74fc92dca32aac04be9a0d712c94cead9d3814d00cfd0fd67456f257d296bc2a34c052db5ea37229ad82b0f82b8a4d452db730c69afa526bb5ec5670abe9e8c82bd08f3f7dc1875c1b49640e169535e6c5d86367c06164b5fa542a82a61078a25db766310d92e18f54653570cb9d419ad2a6ba8b3e9b019376d3348a9f631d590415758d2be60ac335c3bab4d9ff8c46bf6e7e59c9572ca3e696dd25c7abf510ec30ad1995722d56d363dabe64e293f9a2dfb24fd48ffd583e21160c2d5b4d18a8944082b079f660572529ba73ec4661ab94c18b196f079f0fb0e0d1c379b14ca46e8f02b9a3140f9764953fd2f600ad6601f91b1562aac360718b8a5827045cbe03419d198db056a6d584f14ca5e21ab915a5b2f545550fae55b34d367db899286571af368c96e3d0b15266090d95a7bc3d8c40b4bbd36862ffd82510746182b8186f62f7d4a9067b6e62f09545d65d8c482744df7fecbf9f80acdca4365b85)
(pk 8 30 0x314963440afbb5706e8d7e950f4e9ae1d651951405736378cb0dab028159b945ab073bb52aa05929dd996e4db05e221e8bd8539a25a18dfc536526e62a71eec828614518aa4baf3bb2d20b563d570f5dd9442fc4158a4a312d6e5de2570516b56362925aab9d250b9ae714b994a372431bf56218af760a74262e8f9acc6c54b387c51928c92f1b926fbb28f14ef4cbab0082b34a1969a50c0f389ab71872d8828e92d51194737008c6fe52d1a18f46f1d6aca40adcb9cbaff1357540565a4951dce19b560372ef19e326977e28b2649a6e346b1a199d729294cd27fdda584342b4b43f4dab8f60ac30a3dae52a1b69294ef1ed188565be184fbd1c40eadcffb06f5c97c141597fd83))))))
(br 87
(br 206
(br 57
(br 102
(pk 7 29 0x1d40612452b9ed0d0e82a335ab66749592e2a265c7db7865e1c0a6c25d0e0cd3566ac4a6a4a67db085351d7208c84f6fd91d72ee1af5652b2c3dbb811d37c6a4b7345aea6e38a32429ab91b86eeeea3a5e0cf894a16c647b77468d7b920a39199b512339659a6d1c18ee9ae3)
(br 86
(pk 7 20 0x17ab01b0f4795c1384e06d8919d689b20fb4dd720ac18460276a8945d446925b1ef0b63243dcc337d0637511d47a3811bb0f7d0b778de0b8cb56012136fbb2348d07ca51236d2483d140105f791d9252a1c8d1e83229dab99a8331248c5ae48a836491cd69b43b8c4743b6f119d68d772663e418a59a23365a45ec3c9a022d1a76915727743f1)
(pk 9 28 0x38924cb3dc397732525c5ab4d0f60c3d615b946cc2b2710797cff7b028f107fd1784d507af8087da0fb72cb75731c264808e126e659665c17538f0ac218fdff2009ef8a01cb479fe2d43b8f9a2528b31d091c8544e573d5842464dea41f773b4a5028d47b7c232f37db6528051c24ee8cbbb0d60c569d37ad7764b9da2747ca517e585f6d9dc09bc777bee365c26a92b2e71a3d3537be529dc8ae2a287d211756c3d1a83e8ca3ca53978a1c2f3394b32719dc99eec02493bb4a3587a322fc937d7ccdca5f02cb0b1d57c8c83272ce6587b4895a49784b9257c4892ed0bd5c5f37846e2708464210924bf19127c23663e24cd91909c0884a5fa3152506126e79714723201839a6fb15056ec8a671ea3c4e7b295068fa68b7bb20f97c4623f7567c7a451794a23f21fa4c62ff12b9b0ae6c8fd7bb87a6f91a3c8ee3ef)))
(br 68
(pk 9 34 0x47c8a33419fc3deeca7eb56b934c834925843c48fb8cce7798acb97c7aeecb72399ddd0e8d1c2779242ceec51c6ff6ac6e6746cc8ee748fede0947df4f665f6c36c00f99d346dcd11a0d87b2e4df08dce2a4ae69b85cc6d34a3a01f9ab716b4c7e714bb2c0571f357320fb4f71a573777f3567a29fa8f1a83891edb6f7f1ec2a4b9dabf691d7141eac709fe3fe592cee5cc7ccb8f248f58a83c7b7b88c57831d0d3dbea6acdc9ae31fe6c167fcb17df7bd321dfba46711a8e859c6ff3edc87f999c27ba3d32123d7d14683db5724d718f63d5f2dc13ba32c8cf7992f872667dd5ae4cbe24e430b4d75199b8eaaf13c18bee29a9e3ffabb0cdb671a6c8e9a52997ff3be3f94ae5d0f5bb1eb2cbe9908fbc233858a7189af7bfd8563a0d5bef68fa946ff52ec7a2cf67ff9410fe471925caebf1b84e98c7082cea892cf0c199c9b1bdc82d3279312dd0506928f94a3fcfeb97184265e3cf2491e8a57f8dd45ca8fef3cb8a3c7492ed19f1666fa77a29dee2ee8717)
(br 79
(pk 9 26 0x8930e0b8ce4c67b964a0fa32c3c35c64ae6cab6c3d728738e4a8f33295dd8a4b46d858b52520f5bb75afa31492fa3e1e817763a1a94a8f9923804ce928ce926b7d294e323fcb314a51e815a355cc243381faeed728f01769f5776c91562f2b51aae6232668dcf9c6f0a3ca5261ab0f3648e5f7702fcb1417968364b972f94a65d6c825bb8d8782db6a482db2961e52a650ece4c892ce83190c59969b248fdab61e7fb94a556ccf7229eec4ca4a3d879fe5f3596e6cb242eee49404ce525a34a34ce8f4ca494ad58d402528ecb92c6f7b8845aadae42cd9332962b4b0f468bd1e529b60259a935add86a52a3c99dc835bb2c74bfc41609c19e4f532a28f69659b71249e4ac3c8e418cc1717c41683524954a2934dc64955c7d17dd9c46e28ab60b4ed32616e23890f569c61a69621e83cff530f47e0b4ebe2b5b2efde3ceac0506877564ab66714a026878bc7b174685bbcb765f17846e41968bb3a475cbe9c646898a5ef77025dc356adb7197f)
(br 189
(br 24
(pk 8 27 0xef74d1f009b9c2fd898dfdddb63acb4382a350db7cd23bf4aba5b4d42a83491dfbb238927bb91ddf552d5905257529008bb300b56efbf149deeee337cd271a48de7518c379bb2cfe467f63fc386d7eb9296ad06474b0e365c139933659fc0d49f56c3c8e3bc6433929bfdd82c92297e8091dddb953564f79dea48430f25f562bd28857e5fef3aa92df88ef14a4808e8c544494c60d788eefe35a3619c3f56ad7e4651690dcadec3f7015c95dd96746015d87aed38c1541b48e334a65b5a2faed2527176f609f88a525dd858855afd1a6d23f34ceb770e5c624ede4b6bfd595b4b6928588ecc374b7e986f0c624201b8854ef771dd356fb95960434efa71928dc76859de32dbc9a8dd27af9)
(pk 9 25 0x357b7b19a901009392e769be8fce300a1eb98a634d598846a55f83793d2133a09e93db7462929be36274d8e95c3db93e8d4e383009ee886d29466771b40f53a818f54453ef8a1fefa8ddf4651e52a8898b8f67716f5365297dcaf3da49200ddc4615494c5e27dc3d1f008bf528c49f3cae8671c191e333caf93907fb09d077fde1ecccbb4d5be6ac0a3e5f4691bc4db52b90cd1a71a3e23871ee89e572e287ae6fe77b7cf6270b2b8eb156e795996a77239b58a57378ff7e3fc64a500932b602e56bc5a474149587f7987a92b67f3a752dcaec3d662d1bca45277973246a6e4180dd46ed58ebb635512cd6e523bb8d2db4e2d3566322b0b9fcd94d8e45a2ce0cd6493aa5f120f2449b536e09242457e5e16defa71cb66df878428e38ddedf7162be86bdd816431900926e43ceac582d25926e20c09b716b6f4c9e6e46e0bc6426748343fd2e46fe161e3a8dd24592ceae3928ea249b8b494b777b0f23b2572eec24f571ab82949b15921538c0a0c02964c899ec8fc2e834797c96fbde131a9ded7bf82f1a1ed52dc8a5c3c6b390e5b23db14a54705baf7601132df8bbc01f))
(pk 8 30 0x9c0568215f22d7ec62b9695136e6ac430cc54b087895c011dc938aef42be4cb1a91fc4fe3b9fe34a512435dfea629dcbc378d5e3f3a6fdccba7266fc9706aef6d8092e31153ce2893a4ee29c3c0d493d5bee946ac865b5c84ed202db8466dc36b91bc9786119f26f4709d053603cb7369b751b48deef23d1107aab849865a909b82371db694cb75dea21a95d92476ad72109bbf8eaee494162bbc6e5bb569602b3b8cce5495c95c6e4725a1cbe16cff21c6eb94332c092ebf6917bbd44ae6fc792ca5170cb803e0adab5c8dc928f0b9dc46207f4403f216f14e81d6db2948daf85b778b5d3a6d7e4ef4da4db8eba8470dfb2b92c2ee3)))))
(br 192
(br 146
(pk 8 20 0xd0f8f5b14d49a0ac24be13975064bd59371f3b80dd592d2aea5287d1f4917c665df13392bca455111f32df35a6c6f2fab625ead448e4aa904267c449fd9f4efdd83a930c99e10dc9a3e31793b9ffd0f32fbe52a0fdffce296f08161a426af6f64a3e466b9a191c71cd1cbc446f70deb99ef191341f8f7f51f5f26cc9d654e2eefe7d4d8de4d899dd878de2c7b52e878a7bb3f91cffe7)
(br 110
(pk 8 26 0x5b1fa2759a480d0c6f511266cfe2d4105af98a465df20b249c217e4a2d830be1c24682687a8c6696292b62a416a34d4972947119fbdd8ad2f99c8edf092bf1e0926384fe2dd4a24d6c7f8c6c3f892cfa15e6f238f8e217a94acad49536457f85f837b8e55f2306a6d1f49258468e71eedff92a492fcc85d7147d0b62d237ba564b9a3afd67dc446750baf32b3a9bc999c21a30bb055d447fc8ccc21993cb888d7cfb35eee70ded2a39b025e41af72e9ff3347c9714bc532a2fe4b17dff87ffe8cc8a4b33b9d32ff0f307ccdee574d8bcbee74c9ffa55d4967f8b77)
(pk 9 28 0x1067b2bc4292e25d8932501afc2a292cd253692869a7ff9ab38449f09046edba18636de61e6743fa1e8be0ce3f275230afea953d8b536574946e4b6ded5ae8a7a1e0cc86277df1ff932e797fe43579ddbfd1e5f1044ce3f208b65dba9ff9ff2be6a4d53657a3cc413fa964d465f492e0c41e3369e226cff6ded3e44c97d0f185626fad2692b9af99a3cfff21f6bbd36f16ca532ef62e87da4b23f7124baba1e32fa4ff294f2667fcf670ef86e1249a54062343ec2b295eee22fd2fa5d9d025a5367b7549a2187eac378c9cbc41a2f7ba651ff2098302f5707e7d955114bc9c4cbefa1ae48c834b37d1cdb5288e3dafab338c8496e279df7b94b345dbea88e3454a9d7f125af2395e7f16efa7f4543e9a236274ffc72529ff14bee7fbb84909a9fa9916e7536472f8cbc39ddbff3ebd8ceee19bfc65e3e3ffa27fe7)))
(br 167
(pk 8 21 0x1dc43f4b71bd048c66c505c98359b5109e0c951df2bf448eeadba70aa09ad1eb15be2334fc84212c5db15c42b50091eac4d2341b25b7a6dd385424d32d325b671b56db80225cacb36edf169361535929061091a91f549a6929ff8634d8feef723cc682a059601ef3c8690e2e3f809fe0152b99a802a51ecb5ca1c7ad27fd078a7900872a66ad23d19ae46f77ef8475cc26aff7bc9fddc5f3c8143ae4ed0da886adb0b931fe7b86d2a3d2bdffc0ac4e0487e3508ccc9aed5cb5f1)
(br 68
(pk 8 39 0x956ad965b99dca868f9079c6ef0fb4d69b2ed5ccee6b7c8158bf2ab97a57f3570e3316a3ca426abf1e9549394f443632a056b9478f507e0b7bccc83fe9b6775291af2b97d439764919a3ce3171df9c8cb5687713ea9c5264e11dc52a94d99c5a877d25b9d06db38cbb7f877e2cb12e6b9ced5ca0c63f718f492742971f25b8748c2d65cfe3317e329bb2328279e32b0e4f3e57b6119bc2d4db8c718b8495f3d3e88f561d2191dcef90e0bf1479b687fa37866be4d996ad5cc8765cf2a499cb1e19a4d63f0cf6cce8c9ae9b3bbf88c8b97cbb47f28faa5969aa526ca406cb3bab7ce35)
(br 119
(pk 5 8 0x42db11a684735725e512785b08c1a35d1e26d9b92c2383)
(br 90
(pk 7 18 0x16edbdca3a9a9249b9592648177b0f35eeecb892039f0a632a507524064a5116e930f3207bd2b2ec628d20f6943a3276a3f9636d8a92217d0cc4246ef67d9c77092ce6b43b3e058794a2e3bbf892779b096ee4684d9dbe9b491be92671e909fc275b05f2c6a2dc4dbeef65a6cfee3)
(pk 9 29 0x2048d376992dd90b4cd295be333ff0c6514ab2d1aec97d0e18da524966ca3c490569b1680249f2951794a4b1e89c77895e2f8fe0596eca3e42dcca3ca517f7c29027f2f99b4a6ec6f1a9fe7845c1a8dc469b02b71771fee465ef80b8c1705c9808525be15b94524c5e01f9be3b49af88ff16dde85c56c9c650e139921c7f90b7262dc0b6dca2952bc26b4c85d971b63952cb017f0a2160da4319ff92ee406cdd24962f7ba0c463a0341f89c72528a511a0c0a55dcf2401f0a18c6f18bcf17a0d662365a64fee30eedb4a8dcd7729a6232b92c4cd6927f005cbe788efe11bcc1b18ca646a2496e6b1ae1c49718bd07d352557c02cbfae509dc8e400eff952295285e623807c46c952fe148126be43513a3dca7901494424d97c4e3370b62401511ba6ca52b92e16c3df6d660377a62bf29b1092c144bf67ba5de78f45e951b545fe6bfe9ff9e6095e833cf310dde74e289b47bebcf753f84f2a3ae0a0c7aee1323ddd96cfa4846267f3fdcabe2fb0f0840a92192c42ce401f2d08c422f1e9d6952589dd5ffc708a508dde16d04022e76a0f88cb2308dc734afef)))))))
(br 80
(br 192
(br 96
(pk 8 32 0x2b6e20859283e2f7e44611ca8667a10c78feb706e4319299e365d1f521df5b32fe73e465fe5cc94467bc17b0fef7b2ecffc0e2c7f4b1c55c2fe3d47becef1084af7c65a506e2655c9ee4a9b294920f3c63fcacc9c42d8c99d9f494cb9f67b20f479fea50b47b7f4c8fe2c83c93347f3a0b42117ab77647259251ef27d8f5c62ea0cbb25914924df22f4da3e52b6c75322c6f6a7145ad29971ff56f2d27b4d067c4842171085fd9f358b4987b6691619197112794709a4935079a5fe353c653328ff3da9779f7ce29037aebdb152a3d4d2ec18d945e629d7517506351ec1b7feb7e2648eb14d696990b5c68c8f635e490cdc963df5176b70de1f32e75c528e32fd835322f4901bccb923bc45992a6f938ddda32423296e473f)
(pk 9 33 0x248e323d248cf8f9d3605624b4bbbc50393ff27b199195287193f5123a48158928a74ba4c9fc94162572258eeac4649ae60f89216fb09647d7a4a1283e1d2584eac477dbf8db119adb78b5fc964fd24ff62cd087bc168ca0df34a914465ba655b38cce92ae4967958c74e33ccfd2523867193ff3c63556c8fcce58d2a8fa7f3287c997fdee92134b6ea073ff2ba1f33bdf14a577630f7f494ce4b0b1fc2cbfb61d499a0f7144c5f1ab5eb9777ce4fd342d1e497d98a2156265c665281de4354d38dfe08341faf96a3dce7fab6d791fb496e929f92c7ff5124e14651f23bbb49534a53ff7c30251e2c0dd29fafc74d307e485bc3d5b2c68a0b5d1163eeacf9343e47e274108636a25d937f1fdff1fd9cf27f43e41e83f339b71f4fd9f0d975f364a0c52833fa091dec74966bab98bb2a36e549c7a350ba12332ec43e4ff251369f9637ff23ab71e4f68347c8a4ccf8a4fc3fef6beae6952dd7283f20f228eb1492ffc692f47d441a6575412dfbc5f7f8be49093e30da94fd0fbbc95f992aff67c955d107eff4ff14c50d7b277899763c3791fe7566d84e3d6e460745e2d5cc5d234fc9963ef3fc2635384ef52f1))
(br 111
(pk 8 30 0x17c14f242fa6b00b149a02be71b9c8c2403ab1317ce3b94d93f26c3a055d94c95f959b3be935950b9352b9181401f13364ef2d15b9a92cd916f116f0842a0c568abf617fbbea3d347548adb9d3671b31a3c4df42f854610aff78eb6c3536a3c2e9934d3f7d4da6b9c7ba6884ae1456919a6b37d1acdc09f4a4db21f09c4d91bc33eb8c5f38cb46c95b52b33a55561c7fd3804851a2d716af319566d82def2325964ffc0e374d4ddce49922d33a6d1ee70bf64faad835d4e32bbdc2e715f6d8bb9a9b73bb39f2b638c4d8aea05323276e6cad9d4784d48066adcdb051d34cb735b3e17432649bea6c64ef1c73f6d94a3dc5d97d8679528e6c5a4a97c05c6056b9aecb1a54e907c4956b442778986e04d6f9256682e9b1f25)
(pk 9 28 0x1e45d7dae534334699cadc642e0f4ce7e02f2d60269b9733ab6175bb4fd9f1ea333435a185c75a5f52b59cd1a85b1e5ccd8fbc531404158db524c285f4aacc7fb93c6bb4d8f40ad3f47cd56dffcd9094672438d34b64a0ddfcfb3ad5b2962ead46418b97f130aa241e2b9d190db8c99d48d41acfd254b33e397255fd9f0a6ccd7ff6bcd741ab65292a32a3ef0a37ffa860a6ad7dffcce9b6bc664667e8f1e4db7f26a4d6a8d4cc64352fa8cdb9a136c81aedb6e46474b785098b70f08d3724cea4957f8677f4fc5c4a8bd664b4da3c4f353f719e44f1415e71376c0937bd252106a3f8113f53065d86b17015f7b8be2559df5fd3664933e8c65903b4807cbb28f46b143ff95d81c393e4de2ec04a4e88fcfbad8054a1700bcc976cf2faec8878ff353f33bbcff09a54a302e6b76f3f51e2efb24d67e8d629f54a385de7f9452ad5bb205485f6b6ac073e462e84e6d4dda1f8b427670c6ef1bc3789fe835590de3febb3a438317c5d1a09d7603e5fcff3cc97ff852bfdcf1)))
(pk 9 27 0x525c9c68f08d1f3f1f70e52a0a3d3f4a9ed36fb2dd72d7628e4952669b242c71c94378c82d48a6b68e3f8dc47ab17c9b470b38e68496327dfd5f949dfbc1a854750d060d02b329f6b921ab69935f5677bc86aff1f6b96af5e75718d716ab626655c8e5d4060bd591ef9de651b85bfb5e122a4ab92906afa92968f3de7d994a5fe4aa7eee2fb7dde16650d75356e36b3e899150e9fbbfbb0460d3fe5ba6a2d3e9c90736b92950e9aadbf8e106f1ae5f47efe0d3f6b3e1a91d0e2347ab639773a8351e1ab7cbf0f9fe08c54f79264883faa23afe1a8237f9bb36e0a869feef52291670ddda09feec88c3184a2a29056cfb28f2453ff6cd66c94b25af0366cd274d70e846fe69b24f69b37835384064df57d778be2293ac6536dbcf3b645264597d0e9a6d8aef6f3c17d423824711e64bee23bbe29e71046feedc611f780b2391c650e9a8677f108ce99db7a6c65decbe4c8d4e37f9f4eed19df4d8ccce056e28777938e34644f2a465dcdb3bc943c9367dee7b3b8ce32671691d669ac91d0d46dbea91697cf9a2a55de874d4eecfa6f89c63d82b7f3bd041abf1685a1ca5343543599b8a4e36521))))))))
(br 137
(br 127
(br 133
(pk 9 28 0x1d051ee82e7492cb942dde614b025c1860a4ff5c5e03c2fff99e51e3b6f4d89c27d8e315176e9aef4973a6cc2dd0660c24ad36d8eef309b7552185125577cfe8ef2471d4c6e5d32870b339fc5a0a6dce5d7b6d5b34c83050c9d79a3fbaf0cad85a1a0d840cef85e570b6bd0c8edd696f9852ccfea254927ff2d33a6f541df8610b6bdb7a0dcadbf269b1d0cdd4927ce46f89cf612921316e2dfca3cff127ad728ed61473ec33eede8775cbe52f576ebf09d54d99e766f8c214493b168d6dba192d74db0e91f0a3ff0f7d0e79c56b6e16c93bcbdb634d8c5e3a47b2e1df226c24d7dc70da388faf5f99e259361d505aad99be2667b94b476914ff43a0848592dde831799e8f95ab36396757ae41a7c2d435d3be6c01ecfc1933d417de27d744c78ef2638576e92e3)
(br 140
(pk 8 26 0x1d72c4d631c2f09ac1a5d4172a3fe402ea8b5ff2d8e6b23fd3da63999fe86e76de23bbb6c338aaeeb3fa6b26d7b1cf1b5e8e0bc1f84ded1ac73e1147cb4a0c6b267b58efa2ceaff0b66a4828617d554d6391ce58fb9cff4916a657c19ef2ee4cad077abd4ce6b41fab6f2f0accb20dfa39eae1e6139c327f19e6cfb345f308853226593ef92a864d68d61e2c0dc717c287b6dd54960a7b546c74333b75051fbc5d0f7e42832150b5f8e5d51a1333365af2fa190cabe4a65f1e49b5afde109851857453c7177e9e333e5a49559e0d294ff3b)
(br 98
(br 217
(pk 8 18 0x1fd0c0c9bee33912eb9b73590e6cf2b2097ff8e3cfacc760d2b65709d974ebe3996769d3e939d5c69931fca38090cbaedd415197d1d8eae177bb87504dbc76df37d8fd732ddfa90619d75d2169374189f740ef259b31d77e6985b1c5acf9e4e8e441b10dcaea67ff3a298cc8ad33f5965577ea1cb958e472c80f1dacc7296c133c2a6b719f4fa76ba7d1d43210826e1686832ca98e424593ff8beaf271992bacf992422ddf49)
(br 210
(pk 8 26 0xa323e768a7738febff92e039cb064f8bc4ef3b64ce5882762b6cbf5c76bb8cbe387624e74b0ee8914cfa492e7f77893328e8f9acfea295295b6dd36e0ca992cfa8e259326fd71c99e419790c8eee24df9069f13e33718e31c6242be47b5b6ef4c92c36a80ef21c68e23e667749fa0ed271c23c347fae799904baf07cc7db1ede347f79f486cf1ef1cdbb7341f65cfdd6198e4e313b1de4868e5a09fcacd7e1db948e3d8f93f129849f1c6390c8929624c31adfc0cf79b7a946dc195f93eefeb85)
(br 203
(pk 8 28 0x2c6d24b05eb80a8fde99105dad3e4dc2efae1197f0883c7fed2186a98ed5198e764e3ec1bcb64ebaa89dd0f47a3eef4ca5c33c23c17b3b73876ba23b649687d062e6392ccc73a0a3974b23a33784ad856b1637def1156e7df23af09adce42dcca1f6c2b7d7474cbe9adfc726488aada382f87ab8496a34319e59b73f11da546864b6dbae75d7f7c358efaef20d1637c2f3b754167dde0daae33e9dc37840788e2ae54b65909fca545edd3e8967c7233f552c25a9e393e25df90496e3145bc75d0a34b41094acc45b835fa99a671895d20735a3d3b545e504edbb3e99c1276869943f514c533b7519a0cba2c8257796e9747217d9c8fd471a5b3e64c18bb7e1916de953fbe43f6394de1258508b9f23a18c3be6b2eb946b0a35a2b0bdb49)
(pk 9 24 0x208ccba929b41f05550b02a99d32567623b640ad624ed8322721968925fb695c0ba47a1e8940e1b6e80c857a696c54f9976eb03355f9093d45a13c327d06db3a02eedf25e9fd960c9ad362d3da8c2d3f436dc33e193e7f61e372eb1c190a9b7772a8aea6613ae38329b1c9ac7507c9f2e82a585a02b8d55ac9632cdfaae341393ac1a1c0bde6739414a339c726c841bdaaf23a3965bb85d6b0bb0c0eeadd30b1ce46be5c6b533aa63109d7ca486f45bd7017fa9b35a28b7aadf1699cc21efaef387993ca22bf9f5e333e58c3c324fcc9f5ba9941f46a1b7c14cfde8e729add5f4e31c95c2118cd955667964fabf2c9d59dca140db8c71f5c6e454714e08756747c72e84e7854caa5d518e175d1a2c1643d55a186e74cf1c9b233dc63e9ce39542a49d8927e830d))))
(br 182
(pk 8 26 0x106e9a3b77a974db97c0c855ff7a1caafe79169b1c8b474053651d7e45623aecd175ac5d639d817de130c47edc0c8b67e06df326bd546c247cfdba5995fea193e790710f3e4347833aa7e720523a1968e9974768ac9f90e0f2479617389d7eb33e9da19b9f4839fb6476a0c9f2dcd6997d0527f1e748f41b3c7b41f6e920d1a4ba7b3649f28d9e927f06a5863a55ce67aa5517de3a0ca6d0e9acb0d696b225bf9743d4f809a334d5b4fdb7d58ead61e0d3647227fb70bad94777)
(br 189
(pk 9 32 0x9237cdd4c1914d2cba21e2d1c8d7de29997bfe4f3069b43b1cee24b8c3ffbc2e6dd0cfa2dd761e3daa51d2e89f7955df114ff3b1ffce05865065d719be249c65d3b41e27e64f30e8e73b7d7e6ddde436b27db60c99e4b12dc624bba0d362df1d966396cfcdf33c722c4ebf053a682fbe51f6de4529532870249ba0909acf676574ab2c9f33c1921859f97c5a24bb449db36e8cf2fb0643cd90dd7bc41f78ec86928e5188e9296419edaf4d88483de13fd878e415e4193b4750e162e9de39be639d36e0ad7f39e5f5af553ae3a1cfa2e3b0ee7e9b27e2c1ca4ef8efea173aef83b6f27e9b638ec6cdd795b9be5a2dd3ee3043d4926b1c91dde3cfe087c9ac1964964ba4b1c7de06c8b9db945876beef22a64d60bc917eaa48e38677c10875443f5dc19293be86719de58a7ce08a67649dd664f92db7a19acd9fa933f0ec878533b1b92ca510f739dc4e9987059accefe0efc850582ed9ca172d0ecae4b5fb6c53b34fc49718b71c876d8b5ce0acb47dcac70b5247fcfcdf5b80efe673b9c875e388749398333)
(pk 7 20 0xc73b7792e7b76e9a8703306e711ddaa320d2d32df430288a8ff44b16059f9e4a69bb2fbf64b9ec2a1cb1e0d46951850d746b094290fc616ed1a58152b4f896534ad0f7e4fdda924fcbaaa6781de4c2ef36e1520d3e0d125ad8ee3))))))
(br 151
(br 133
(br 111
(pk 8 23 0x3e7a507eae65d8d748a7cad4d0c44e0bc24cc6a3cd24f9767a0125babac91437ba57b737522ff8ba750a4e13c70d2257d27c9b9535323148b5827d4fb22276790dcaaa0209c1a7cb748a3ddb8386b917ba6d465d9ad6e81fc9ca26176d99e468d0f0a5a7ff160b47a3aab115d67ff073ec7d362fa6f1c5f3d01ef00cd2162f1d3e7e4964cbae83ee7b81911e812b50197a391e8bf48e95d06bf6e839069f3e93f460ff1286bf6e8ea0c15af478b405ed6b9de164c34a1f7f5678cff53595af71ebb741acc7414baf2fa02394d239382cea276b2453197506757fa8c1417d7c7df)
(pk 9 34 0x11362d1adfcdf4b932cbbb73937c9cf275b642702839a5bbea1f56c03b6eb872917db3edf913ec4bfb9a62ac0799ebf2b9752a830177d06871adfdb55b3b5460b20efc33adce433d02939d712263ec8a18121adc4316ad8b4073e9baa30ebc558626d2ebbc6f2ad85a3cfeea5963a35dc9179308996e591c8f44eead7b6d14df1eb5e0a2d2c8613fa0eacd43754b1acbbde3fbca34a50e6642e3fadd1e3d7d27d36e5d5b0905df512fe5db85d5c2190f2ff9ee387f52c8818fd0c9b47a17638bcff2a489060d3e04f18486d84ea0563bfb5932831e86df4b76935a59e3263afd6de070130b1c7f8b87a1c85c1c7db5e640bfd267576e4e09fabf8190578df44caf245afe77c993b5e49747c965756d054602271da0219051321adcade38f3fa9b4956b96e8f22a6c4f067f9e7dc43d203ce18bcf7b9790da496835e85e91edc61739da7d8bde5367a41a19be7a27794d9d6c707ef47))
(br 98
(br 121
(pk 8 21 0x7d12eb872ea92db1773e0d093f42f2233e1cf599073aa45ae34939e3ea2f069e891db46887b6f6bdd5fc2574bd13b6c973b472cb1d038086cfe4947254963d3ac33272ed6347c5e4883a7e3b83c24f8d1a3b60f4793eb72445e5d0e1ebde236aa3c769f8772c0999693b476938551c244e4d91292c1e7ed22ba1386f93c6391246dfca3876b73ee3bc26c83bea5eef0f4540c8690f0793e096790cdb8e8e4d90b1fb524efaa8f16e19913e83b5d4933c9f2ac88358e6dc91c1e676a65)
(br 110
(pk 5 17 0x16457d72bc65f4901050686ba49ad7925c882ff69523832ad94a8f)
(br 102
(pk 0 0 0x0)
(br 115
(pk 8 27 0x107a992cac74a91f3a5336ec3ccb4fd0cca950b4e1a64b1e4473c3488b16e5963864cf05c368b975cad661ff4fb7e6925d2b5f8646bf1bcf0d81c1b4702e0f02e4ecf27cd267c884e332f17cd62f1c876c7b2cd61e9991dbe5daa6e612b75466ca485d0b8e2e8d9491605c1e5f85e3723e4c1e5d064f09746b0c85753cb078e61cc1ea73f12ad9a4c3d4cdbad8aeb4b9c0612c3caf1ead89392edd43897069986c479133c1927c56f4e59e5589785e0e2dc49fa04692ed96142c196e8be7e7d72ca8b77d52fec4fd57a9d51de10b06335eabd4a683a592c3caacf2abab24742cbc470c93e0d60f30798ec1e3ba4192de444fd660d61f0c062f2ab91299221926f07b2860f652731fa8329107b5)
(pk 8 24 0x167e4bb7393ecb2956378c0b894152b8edf432fb59ad6f0ecbb2466392fa6c3917aaf18831719a7df4bf990cc766877e046b6133cf322923a95d0c27834b6591adbe2712756790dcaca0a84f91bfe6444fa45e7f6920e752ebae610105f29b7174b58793e678921736df194cf4197dd59f36e038e0d07459b773b1c9f7eca54796efb236a087669f35fd5e4ba2f1af7cc70a37f4c89cacf90ed63cd28ffd96648fd32a29d5be8d67a49239663b07bb67e470655b)))))
(br 102
(pk 5 21 0x791d2ecdbaee50b95a5f0155c913828b42d06ea64e3acc72df)
(br 189
(pk 9 31 0x6d0e76f22764575d3617011689a9d914d9494100adc03f46195245f4599e51b07a5802149c67cc89287de014dbb7796de271df36b23b2bbb86cc8c190c6de4476ba08fc09d8f5db9e70796eeba65de45b30ed961b3b51aa30649648fd0ed5a96c4fc3116cc915d7cd073f35e594893f8d294f276358b3ce5837ce258ed0e990b9a8b469a3bad76e72249be6793eedc7a0c8496b1b7913b9f82ea89f8bcb6dee50ec1c492705bb741e38b41dcfd227716f39ce75c75b94a05a6c7a0749991247791ef3bd1c4382f977b08edcb72f855f94aaa7751a1a65de48b1589c96957dc1f1e873b0181c91ea5e9da9fb94da760fe778cff96e6bfe94a1ce5a544e35b2f7cc77d2fa565e9da865d6ca64ee35e793b63887d5023beda0c3b2aefb1d92db73b94ffb2d3f35d329513a0cb716554531d2c76a0d33de0c3af0147876ea0bcd77c5b9cfb966be1c9a8537c5bd05c71229f80a1f7082ed93f3a9dc360227fa8a1397d0e43c4b34c7754e73cb0b7c6b9fb94e52400b97977853f6396ead22931b6f35d878326b2d33)
(pk 7 15 0x1beebe4962441f078cbf6e038ebc9387649fa3b7c1fcee502c6652ab7beb710e2df63ee6432e9f57333c1961e769125b0f065350f9c9222c24c30650fbdcdbf2b9d83d973f05b7d8e6dd07dffd055b7d60f43ed84e91ef)))))
(br 115
(br 163
(br 140
(pk 7 17 0x1ec2c977b975d51e271e984eb2ecaa7b1c914c77de255610b20984db95d74912fb89ed6b0ddd5548ecb3dbfccb33f2488f68891618648a94cb7655b0b2e8e42754ff47c6647e3d8057472330bf2f09ad45dc672ec25df)
(br 121
(pk 6 25 0x53d3cf83d55afd45e52da1f1db8eea397642d5b307cd854badbc433ee0f7ed22f6ea5d064034483e51cc1e7427210bbb52aa38438e5d79172673f6e6b)
(pk 9 29 0x29f5cd68610a1c892383cba794fd22c765c17cb3b4d31158e8e670b0875e63a458799daf3eb6f0f88e6511ddbd73c216c734cc7676f98faf35f2e1d6432b115ae0f7cbae9fb1efcc772f83d0c6dc459196c99e53f7f8a60d99e5bbdc1991756389d1f1d07a75d65d9fe63cfd83f9c910daab079fe3723d7fe584f2c1ebb661c8fb3f60f1c8dbebc26aa2e52bdcaa48e3ef853c765b0a19f4b7e73cbfeccba63ede6655edc29a1ac7a5460c89dee7cf9c9fa471cc2769ec96d7688097ebde442663b6707bb248ede60f7591f0e209343b6f0aebcf266867de73fcfbdb94a61fd84b64e139a53ad8ebf0aa8d36e5d4491863dbb5e105a75a90a7e3926f7738c2ba0463a7e4b9dad27b4adb78dd3608edeb86ece0753f4583f42ccf09fb5c2a6774e1b3089fe616bed557460545edf823a0613f1d6bc10b6dc35bd5a40687eebb1c4e2f4a832cc63a67211fffcb2c973b5d975efc9fbb70183295afed4bf1b80ff60116ad78f44c722e0f3af0c5999633d28a5ffbbae170176e4fc2fb79b7ef93f4b9b7bdccf0ccb0c8367ed67a545ec0ce0f02ecec1e6b65baf54171722209a483d7e6cb09bda89b73edfbf641c1edff2b5434aaef1)))
(br 167
(br 166
(pk 9 23 0x2388e5ff1f1937558e78e1ceb2205f089ccb9340b82bab960dbaae7ae5cb8bd93794f091f0e47a487addd2d3c4dbc384af985397ffe2a055fae54624759e35ff14517fc4e94a6f09c5b7403e7172f98cbfcb34bd847d32236a1ed89e143b950455b74f6a335fa56c522bf83e5fad8baa3ee28f02765fc286c5a453056965abc397c6647aa3db958e0b4f1e569d1edd78d0791cf680ad89d4e48f6bdca7b56c4ee02bf83eebab7e2b260295be3a57ef084f0f63713b8e5247b1eebc62138f9e31775a7f9e35fb2e5685aa9ad41f93734169f2d1ff469b30938f2eadb2c2ca3097ed1b7b5e3aa9220413f43972e3156dc4ffdeedbdf51e7faa80dc8e236b39a75a9a71bf55ebbe1ba1c4bd8de1199b7329b5222717ded9783c579ae6b874d8f42d91e36754905f482e7fef97e870bae5bebe02b05f8db131f078d7f090e3324b49cbef997264397eb9937940587397266b4667f8e57e316f86d5bf181555c72c1ea39e326ae619e5ab6e52f811345dc50e5f63d8d84e265e39964d07cf63dc8967be12488b048dd468c6b331e39ed221b7ed0fb6e4df09c5fe47cd93707827c409447dc7cebe365bad329ec1522dffb3f)
(pk 8 31 0x40f9378415ee6de44ed3295c5d44372c583cbf13f951acf617454d23c89a6e437a332997ce57fa2d644de94a307a4b087b7d11a4560fd32206e93a4eb2bab763268f9fe31579f40bafbed8de2b414adce3165acd36aa3967c2d1ba5cb81b379b2224cfcd3465732ef87d95fe94ae2b973985ff86e1ccfc9712b454c2e7b0217e2e5756d2b36ef093ffa4c24f43e935360f6de8f9ae48b0ba9146fb5ee5af0137ce4fa9135e7e5cf1085b73ef1c51198cfdbf4fa8e58f07b73d28f80994986f1aaac17aa34809bf2e0b8091cca95757d8718bb872937d30e96e905dc371a714dd282ed72fceb7176a5b25d2a1339105bfa5ecd68f6dbba9f6b932938246d5c5fb72e29bb4ddd52a46ab9a4eb713a60a9548d99b732933ff02e37329348c39a6e4629bd7))
(br 116
(pk 8 28 0x8641f2cf5ece48851d71d7a4f65e2b33f6ec2a52b0f35a08b9af4567163df9fe24499f3497ed07ca62febd14e35b72891338dc971d0563b0f56c9b6f3cb5a1d0ee47b1354b4e8d29bdc5dd0faa3c93e3167557294a7092275f2d9104925285ca7e33fc87b9639c45ab6aae879e9224547e4d4d2474d46b16ccf3734c6219c9f93294ae575a7fe4bc204dec262e7f8c7aadcd7b0f297e883d231f078d87ab66b1b85feb5eecaae925c98f6eb34e48f6d2b7349e9941954c9aec7463ce639a66bf0f25c2e87013fd342cfb5b7edca23885142754d2fab58663df84c7b0b33e45055c2eb4adb32e5158abf5ca313841772aa917248fde13a8774a3e12bf60764bc8c5ee4fadd97)
(br 171
(br 106
(pk 8 21 0x1eddb8c42e3933c5e650e4f67bf110a1fc8f63343a3ee57ec9f4a94a9b13434b84d7c82b065350c42f19658e3943e33cb19e2ae4e58e4f7bf16f45048dde484aa67a8b1df5ec173b7393df11ee6d9c7b5b97e5b9ecb265108bf9c454310cfc9a4b8f6cf6a2109439dcf6951d0d3a68daf21a71dc99a945e5e1298ea56215a9ecdce21b4aa1849eeccbf5b90c72ca793ccdb912bee51f27b29fec676780e65f9238ea89d33ff5a93e67be82b15bd338bbea55cec92f49)
(br 122
(pk 8 22 0x338a6b56bc71091cbe338b7388b83c14175fb07ede374ac331b86e6d3a66f9b4bad43ef0b3edbcd64523b9e6a5f2cc248e0b99a685a343613cb09f397c318fdf2d89adb219b7cf274be722cd4f0786ffb3e66f82b517ec66eddd694cca691b0a920bb2db796f20f5b160f784be17e8ad24991d0eb939c5d51a59ebf4dd9ffad413569656951c8c9373e653471c8b9dbc7c3760f2132954920eaac1760f3134b6409e0f0b8599e93b7c3)
(br 118
(pk 8 22 0x23c8a1759884d95a99e122284286ce7d0a9cbb2e764bcb7d1e8d0d28b96f7e05564324d65b24ce1b6d7975f8dce5d9783c1b8bc7a56f259b28761f2fd154ce73385c6e273637c4efc7085cff76ee3bfa5348a60f414f9a5ec5a9cca92ba237c49ad51f72563cf7f204a366a2f016c34e74a96cb5d2cf2d5c4b76c834e0d3bdefc2945943a3c2cec93c9cefb950e6fb5a33ca9ed44b510c78cf90fd364216531d0e146518c3b310c2e3de48a7b7a7fb49)
(br 114
(pk 8 24 0x86bf19dce5f54fb962fa3a35cba6b88e7aa67b709adfe1b8a9cebf0afb8facb129a17e4dbec65b9943933acb1c25efcf9e92dde4ca056a6348913b19b8e7b23ff9ed43df67c84d1c39aa1fe6ed60b3fc72c7fa099b58e39d2bf6c971fc78ce4778dce8f35f2e7d0b9b46e8f7391c3379c7b92a91c2c75b52d6fca6dbd54d6eb42ce95ee8f671cc31c7dc7216c79a79652d56e0bc3933e2373659f2d897ca6820a8665096b649d9f096efac773d9837e26ca569acf0cc2c66f92475c9b215d2313db1c721799c6e7b61596396c727ffd4782b05d634786dcecb1c8c4ca2f3db1e3524e71d333c0acddb7b1ddb8e5e4b79b)
(pk 9 27 0x2cad4973712f72f71899e652bcf65c978973a5fc780c3347e0f639ef44678a6b97159936dbaa8e853671b2db88b8ee29b61e3db6aa8cbbda3965fd1de1f49f46496a53cc68dd2920a17836fa2fd2da6b858e4afb547dca0aeb540747cefe3124faf72a24b2c5467711c9a636fc24b3b97c2661eccd94e72490ac726519a0f0076d5ce97ed1f738ea5c65df9ec8632ea8ba0f892fda22b2f88282edb937fb2abd8cff09c6c625ce96332ff44bdf867e7051d530d7cea5d26e3690c1cd29f47b1cfb2a1b3d99476887d4555d2a29532b8a34cb870b638e43228838b181d2439fa7d1f69e3f3adbf499436e13a566654b164a34da4b81d2af6c7710cccb1fc1e3c6e265495561e870bfe35784a3a71dd1a5242561e03f124e46b0bc78db978361934d7323c5819c732cd732afd72fdbe69702a22a48e4e951f726578555884a65c97bdf92669289b88e977f8747b26fd9ffa6b89b421f2b7)))))
(br 166
(pk 9 22 0x6d5cc2e16ecec3fc62491555eca621394927b0b9982e1b871b7768cf8e4d61e451b51c42c733a1f2c25c5da714547c363c68e0429a2fd389c9c72c2c4ac154ea84e4b9d30647406cb78ca61eead1bb83625e1caf3d8e42b04835b04b64da555bf19dc5f4bfb321029aceb10f1e9700d5e6c97fc4b73e63625c66056a329994f4125587a533a7cfe83d0717cab095631d1a5d23318382b7f960a9636d7b00accd46272997a49304965f4ca575cb2d662f2ccae72e35ab2426cae534675510f5a4d5ba48d9c3c10a4df9547a4925c6e1553df07676f15e26b92eeb5be03cca57056cc390b9f4998eff25c3d6535a88ff7656ee52bbad1970b8717e43e300bd84cab4919fe212c3cce03cd6fed6dca63b4e3cb9476f0959884190b3f388dc3c4d7092f9feed36f211d14c2a3dbecb18fc6fc1e8dd531cae2c154178d48b6392acd0d9ac57531d6597b85a8c07cac03d68b776633e9211fb4494612b944ebf02b2f4961)
(pk 9 24 0xa60ebb4ae654718b9c9ab29f85e66395cafceba2d26b81584a6980b66c8f48796c2769b94ac136635f2b33c72654d59a08d77257862e7e84ce5665f73aaa56f18a8666cb3195e591395d660702b165547c75be7b5fa697cd30944be90cf0570d66b95137492fcabb78b9738994ceacd54c2958f6ae9251f1849535c9b85049673958cd93ed726dc6fc48d4fc2cf629d11e3294981478cc2518b7dc56e1ee88490a8b8086c679f907e8b35584d94d2650a728d6ed1209530d6ed017bbea8e888f76adcb937f8df9dc71661da2e4e927d9be6e69129536f6dcca537cde33d8cc8419b3882ce3380fa54504fabb36f4080c974ac48670fab64cd22a338ce05f50fe319d1fafc0bc9fd14e185855d6a1c3d8137288497d0e05647e39aa0bad4042d0e75240e8eb824c2d24adc35536e528c466b712b2655691d4aa1a5b4aed462426b77))))))
(br 111
(br 167
(pk 9 28 0x1a436c1e82126b2bb750fe425854078957e797d394c8839f6b972d34db2c14cb06395664b1cd1bdced059a474331cb9bfdf374594db34191c589a2c0ad057e12b54191caea635a6a6ed7e8295754182506ed26af82d948eb1829bb0d84755fb0a5572e5058be73069b239ec428604433ed729bbf73a34f6534d770082b94d76fbf641bad6f95a33fa01fe13ed984cddd712ee49fe0f20d5e166535a7cb521df837e228dfc375e6826efa443e90b4fdde2281831c40850cf815a159d37d09166b10f2de994789afc9b0fdd3a18cd377be3ca65dfd4255bbe8f3ae8a77853befd2a2fc1bf64f898f6371efc815f285ff15f67d06db648e51efd8159a66b36a631179d1f06e26cfb951f5f23e652b0c373c8baa3bf8e384ddc69f3350e6f9ec08bf26168266534367b05fcbbcffdf09427fb011c89f05641c7a57edc86ed260f952191)
(br 171
(br 140
(pk 8 20 0x3dfce342e4f8cc057d1e477388e45faab726d07befe2aa6780a3c8efae727c585fd27b517b86dce02514f9f4bcda19c79f72cab1aee47b0822fd261ec592c16c7b95110fef3bdf544c29b0bb9cdc8626ceeb4e2b90bab175afdb9d453ecb1a686174db6c45e204266132c097dc573560c1665813a0ccf69ffde1b05fd78c2f6b3bda59e1e797a6c77e9885e837b02d0d9e21ece17dfac683be6911c085)
(br 165
(pk 6 18 0x96c7df163ac1e77653aca90c48cbf37a645132ee4acca8bf456e907d95896d92d0fccacc6eeb36fdf84a808977bb777aa1940a7e596fb4be6aa8fc971)
(br 195
(pk 9 24 0xfa2c9ba348e47f2c5f8f1efbdddc4d96d5fa6ac1e5b8b78218c6e0bd269592fd6f6f82b8846d1e26b9351282b575659be02268e8717ce60e56198ef1efb169067cd6e2d08e2dcbde9935b0792ebf3ef3e38f6ecb569deebffd8df3738cfdce4566ca648d4ad15a9fb8727f040429d12b4d66b9b4e95fb7bbb91efb1b5de1dbb6cacbd75a556f459ac4b3c374fc47c08a204ddfb23e7e5e8c46e14a816dff4df21ecf82daf894585327145601391853f43ed960f9a714d65a1d1e26aa19c878943e67f9c8e8f8e6cc739649b07a1cf79a0a3a773ec26d9650091c4cd54d0120d35cb8c45904b49947df05c6805a4dbca4c8e86f1a7ddf26514d189ad331f349b475baef566f7729324d1f018c5dba5c1d6d6502c0ca8be1b9367c5a394a8c40788ad1cbc5ee3375ae717d5a658d39499a7e9b47b51c168d7fa3cc9bf1b4cf992640a3e7d77efb9)
(br 210
(pk 5 12 0x1b6e5d34d3fa643f11159e9f98534799a7733c2fdd2a8f)
(br 121
(pk 5 15 0xaaa24ddb9b2513b71395fd1d34dab427547544ff97cd639454391ee748163a67e028f)
(pk 9 35 0x6b160a0d806fdba3a79df0b17a546fa578ba725bad4aecc625300f6e37cd65bb07d980b28bf02e981be2f2e59b28cc9b335ceef19849d46ebd3df120b99228629617a66fc8da25fb5a3dacae711b58850de3ce274b55fcadc8be1bc6a0a3d36cb25408059d32e7678b2258df89a66b52ab27fc8a6b5127c2e41f29dead1691c379ac7338b1f30de0c8acad4d2999d662eab2d83c273241f399227f4267459120a1ac7fc46f295a6b5f6d8b481f85fbc723f6fd27f8aa82e148e3cf36bdde3f9a0fc695d692e56cc84b3694d9ea6b5734d7bd924f86db78dd0467d31fd765c472131b5de504d635fd1c86e3fef6f11986e31af82f547b8b7d552bc2e397659715a6d9f6f6a39c4d669aa933ce3ef86ee24cfd2af963cd268df175f1cbb23322ab9b97b71e77c96259b9d1a6ef5105e7b938934dcce12a2e51cb3e457d34c3bda637df992679d96229360f794d8edf934e2cf765ca4773b2cbe120baa3ac1ebf0561d22e465d5710578c9a6e92b51f7932c0c3833d21d36fc1bdc12cf3ea3cce2613665b8b2d4253245517796e3a0483207ef4d1efa6b016b829becb3f))))))
(pk 9 25 0x2c8d256ce451367ddd462de3434f3e8a0b6ba2cbaa6517f073f2fccb83329d0ef555a21c4ddd3f4ac74b2836591c49462650e6b339301c595a33ab1e0a6c88aaa87e2156023a5f4c81c83ab345f0b516dce0bdd09df04b72e37772b9cd1172cff9377c9a728d35d52c84d5c158695f5182b9c05f7bcd63947a691c2c864de6e43add2984d3f6533f06e22ad046525df85f6854d725dcb5fde3347c2dbf3285dcebe3eea82841d9ae45b3e2d715fef9be5cb5cd0590972e25775d06f2953fecb4d7d87c71446d1ba9c32630ef45acae6c853416cd9a321cfc17be038aa69c7774ebf6b9445326a374e6763da8ed28db4ee0b43b5b489a8b6244d532fc0abc6b8a696b233e7df78dd8e456d84c19ffd0ee437e2ebb3c3a51116cc5e513a2d05c426431706437116898e48e822778cd6bf056298d9a28305c625f8f05c4ea3c41728fc6cb7288b1e6c994079557dbfe669440b056e2c765a3e0fbce235a0c5891a44af7d113c30aad4248ae202cf61)))
(br 133
(pk 0 0 0x0)
(br 100
(pk 7 39 0x2171768b6e7a954361258ef505f740d6b76e5bb24ce7f82ea575c0e30867895cca55fa30a7d87b2d1c5d35c0efb0059252a3bb7fda64c97f73b078199f82d22244c0b934fddbb9cfed79add5dd8e33)
(br 117
(pk 6 22 0x7763b89e515de51913b67e456bd8f1e47f394a7edfe6ce5489fe68a787877273263d531cf3457cc21a1bd98cd923f9ffd702b09)
(br 163
(br 70
(pk 0 0 0x0)
(br 99
(pk 9 29 0x2de446ef5cedef3398788cffb13245371c020ac31a641535c4e5f75512e86d1f1b7f16165a0a64fe26c737c821b0b1089bf67a5d9c4bc1b7b0324e2ee8b2c08199b2bf9244e28a5299cfee77ec4c519135c09357c02ebae867e38e797783226e5cced7b6e6d662edab0f4cacacecc54d74d596391378c3624459dadb1c89b3e45dbc02b73aed92aafb9721b979b20e390574614b2ad6c9a4d1777ee8912ff912922cfc60c0640a19da5bb7506eba454d0fa6afed2b535b7b4b7788e4d91b2671614b220ad87aa9747fe399775c91530bb2d32e76ffd02e2cc248aa832058e0666ccb8027acb13a2e74c94cfe4b3a71551c28f9edcba6ca533ac6c3db79fead97d8e61e65fbced4c89b2db71e1db358e6ba6c70885b6eba64dd056fb019550f683d46440b49fcba136c802197680ac584c4a13dd76e8f77)
(pk 9 26 0xdb1eaa7fe3a4d5bb1ceb1e89c7df9154ffeee70c6268341f639d65d0bb65af27e16bfef229bb1e9ae67a545491832ec1b027b3cd18d70c9da792724419578be17cd7f9c884adbdb65d80459daa3860a97f2274a25d0671c5b86dcadb20f47ca5133f8e85fa204a33f4be22445937f2275fa3e7697d8e421546df7e8367027f6e8e78b9c75b645591a28f388a8dbf8907965878ade57380898b821e52bced365cbebc48cfd9e10e39c5f63bb5976d4032d9130ba07ced692b587afe899e83ec7246688405bed79f6a61b997a5c4bb3ac4e0da98a6423d1ddec167103e491c3dba0de3b940334f3af38ef906fb05bf82b0176eecb942d8e65f9245ecbb1edd6247cdc7e01529ff89c63c79e241818dd878322c5d89e7a701e01772fd4c4fd2ad277913d89c020adce5d2ed46d7b6e3adc55b63b2c03351ee73fa8ea8fe162fb145a41589102b02694d6dd47a8c967d84a5d2ee19dbfb)))
(pk 7 26 0x209e46efadf7ecfe4b5913a568601096c34603c149f48a3e0c77f16fe911415946246ec1b8be616306e73fc89069f01ed79b747923ee2702b4310848b054989b91990bfb64b92a04ffbcb74d947b9dd695a9a27638ffbfbb8f3344c260506ae793b82a18ab1084a45d731c9a9841b0f9779aeeb964ae99133bbb4774365184fedb27d325f489378ee2776fbaefb)))))))))
(br 143
(br 151
(br 133
(br 110
(pk 8 39 0xcf94a642951d1e25e3224aba0b485d8e579e8adabc9c6f23e727535e91681d66f73fc048a4b34cbd1a736276d9da9a59ab9de182d09d6f0fa710e659e148537932461bc869a77ea1910c8fd5b71d61a092c665223064db99eb32c9fe4cdf8de4b9da63ffc16850b524af2dced4d3b94b1c4f6ec0289c07eb771ecb8922488c19739fe8e5226c7df10d04efffc8d0afe36f4b088e0b429cc1f0667bf48c80e6328f0fa99e67e6cee5212065da2d24ca8da491bd6a69ab67733d2a57014d297deec11a6f5be8f47d4676a0f9e89e64eab77d07a155c99b30b5fd34c2591bd2a455d02a540a92c3c9637b1cdba8c193bbec8879ed28e9724a8c4e18c0e379cf2a67984eb77634ab33fa448cfd2f12d229f)
(br 102
(pk 7 17 0x14ebe90b8665202fbbe752394ee815a403f2dcc75f077ca4cf1bcdd4bb565bfcceba6b7c06b98d7fcc7cf4856f8ba4e8f81e346ff5053a0537c14ae520b9bc1b0248fd394697a1900aec525db48eb1c2e86eb96fce6ac1b177cea4d7fd13979be5ba58192f4ae9b6bdab290eef9dc62aaed)
(pk 9 26 0x36edf3ff04c28b507aee708ce83237bbb3b4cf64a92582a3899dd92457297d0e9b045dfa5632a1b2b17b86d1e95e7179be9572a69255b63b9dab2390fabc5604913ec12ea7c52c90deef42bdc9f5db2e6484cc90a827772a6917aed59e837ccbfe0a4292cae87c8ac3c19465ab3be93751e3d73cc93e074d5b922ad84b56fda8d543bb6073b49686299a8f8f4ff01611beeec09dd1ec7729ff2fa1c4c91430bd24ed1e9ff0d8a537e440922c20e295b8ee53f449d5998049932e829551b25b68e0516e256e8e87ae725cbbea2f0111a4be80446129aec3d54bed20c8982ef84e32169bcea5d785ce7fc8afa8f065d743bbb5624b7f1c69491d1886d2ac9557688ec26f90f042a5ea3d92aa5bb0f30a54465d9a1bd3e00f493e6b9fe1b0122a1d8e3a2f4a975ce6acde61911711c410f42e95215e86872386c7a07d2ada4849ea5d7772893361740fa4ef8e315bff6ad1f7d4d27)))
(br 161
(pk 9 29 0xde924861189d82f3f556db5510e06925a8a983d7a4b0ec0875d1d8fa5f4629fb6ccf558c91956c76721469499588f4623ab8ae0783b26df0e67e027f2f532efbf21cfeef5518a326f0ecaf0da69fecc9f0560f013ba68b5545d81ee9cd6a69592421bf14e8c0628d1c48745298a7e1706dacec1b0523fece74ffdc4709ef0b43224849fc9c4651c920c89d2b5faa849c8a425eeec40789d46020c8b5ab7d4fcde5e3bdac4d4b1895d1cb303c766dc196507260f9ffd36e5786dee0ca08dedf25ac89f9a6d42aa97c0e3121d85be027f23a8caec3c37d6c49ef1d065ab3ba6c30daf3c99b75551be964526f34bba68095c2de420a1286261b02876d7a443ef598c4c237848b9fb188de274331590b9807efa57a07c4c83cc7e95c7cd3f30ee6a2963a1c83c1727debcf951245bbe294d465fc273fee905953f5d)
(br 119
(pk 7 21 0xdb1790b07a943ba75aa1836cb1cc11979514870efc885e622328e2e4909eb62f8e51e49439d6df431885d5b6110c4e212672d8efec3d1eb769532f07bbb7d24cd37d83c92ae23ab70f8ad939ad04265a86613b3ea547a3156dbe3f9d093222e57020e4927d9a3b2143bdc0cc1f21fbb65)
(br 189
(br 70
(pk 8 22 0xa0390f6df42def36e7e614961e7f61ea5b6290d3ac150c8d4916aa8ecd23b6114b590c1ddf83cc74fd87b6c5c552d026930885f492ef3f8157b5b174535596df27d5b06a7ec960f25892ae2f0bc850ff76349d9f549fd229fb6c2d021910fbfc5a7f7d2b42d3793eb32c8342ddb4109c843bea75072598ebd05a76198c8260e172b6776fdc7983d14a472db46affbd9660f56c17d7b2c0eec95a6786d929224a58faebdee743b5861e0d43d5eac76630220fd0e5356dd8ba1b2ca18340592171c92d5b83e039d8bb3f2aa7c172540bbc528f3fb07839259618fd9177)
(br 98
(pk 8 28 0xbd535f3675392597d22829b47db6f0bbb07bae92248516ee1cb4d28e75c938e2ac65fc3b70797c724783e0d7a48bccb03f47c8e5e9762d63b9ced228e11deb6125dd7cc27447c3b2c179b2ed83fbb17efe4905fa1cef983c46504cb8e8bbbd039dd83c9dd7757d3b0e97a0ca3e3d4a893d7415567575b7c2f1d4a884975d89cba24850eefedf1d9d6aacb7766f5f5488fa64e17ed7e292e829dfaedf7d23e93de01ddc99cb021d11a29eaeedf493b46b8218cae8c892424cae91421eec9137922193efecfa961c2043b7e1ec39a429d774773f)
(pk 8 34 0x1048a8f6da08f42a0d2ecfcbeadb1d0f99eef12fa9a52a4b4ca345f548f5bbb884c90a1d64f3993af13fc9471dca547f64db2d27e7665905258491192873f77afa6b31d159a45fb4a3846f06c7a746f5d70a5f4123cc9fad7bb88f9f9dc8a5f27cffdd710bac0a6b5d9a54a9502a57bc9fa59de0f83c7d9116aaab65f4a8325d247bc76ead91558797c04a4db9f91c194173c88742acc72fe1fcffda47472ea077732e870578dce171d9764e2c6a5de3bdf27e6daa965af1d4a93eee2d43808bc2d170691ed960f73b7fbb183caa1a17038324b27c0aba4d90997324df3c783ff0525bf695ef72a09dff40bce071d8f0bbfb51d0e6175c76df169fc5f19)))
(br 98
(pk 9 32 0x1927d07ccb60f24c892aba10eaf2594cda5743e75f8d588d2b2d8e75de7b2ead99e37a649717a544e0c8cc280b83d1f9f8777e32f1da44a54a93ff46ea48e8de95139765f21d8fa587b6f308fa5e272ee0f19e7601c9c5f9227eeed2a92ca4ca7e5b8de87dd92fbaedf33cc2f0b0f6de3b171dd8b8e8bd0f9041ea85efe0c8ae65ad9af45b3148275d24b9c148e439fbefec5a3bd6cbe3bbff78969105238752409de0328f3f1684e964ba54c1f6302f5c20fc7b2cb2454c96ef4ceb36e9559fec5fa49f11c05ebe93b8cdbe9fae85e742f070b885d6320521f772cacd8794cb71690d242a198ba2e7a6dd3f4165b7f48e9d81c834631d26442cf5dd1257a0ecfc2535cee25c0dd741f5519bebbc0edd51acf0799e0d00ca6772eba9bc183f49855592995fa58bae3347cf4fe6dc69596024b856efec69c1e072cb1c8e2d7ed3e0352e5e93e27e452b34cfdfb658b4bc60f63e977a6d2c9ae2f51acc0abd245480c0edd06908b7638edda183f4baef3c29d4eacc0e4fb25ba778c8422992edf33c425eb2cba86993b8ee9038de76b749f5710fc11a65a9f99e5e93e1510f7605c2a8cfeef29b285a864653feeca52219b5)
(pk 5 14 0x32d9267b6f10646a91449eec2763e0f56c559a965f31e3260f871d90e1761))))))
(br 161
(br 167
(pk 8 25 0xb9c74fc5f9a49464a383c8e4d3bdde44c1e8c8d836913337c093404970418fba88ebae4dea2333af49b7524d3b37dc48e3b35c6f650ca3186feb8af5777aa3f4411d7f47612bf4369137155c6f00fe8b2dbe52b730c6ebd184bd2423ae2d6d8e4965e85d0cebb90854bdcd6a2ad98748e5b6153fbbc07acc2f7e696d4fc665fc65f4042856b6ca66827debb9df1a29331b5345c916b3737b95c8736e4e2c2653253f3b2cca3471dc649ad25739cc22657b49d876d6ebe0f11bca8f65a566f95268cb6651c65b6c1e867701e4aa3f7259cac767cce105e882bf48d7b85c76a26f27)
(br 118
(pk 8 31 0x2459fde69328efa1296495fd9fd7e124b69064a3cfab6679aeef19c72ee378a70782e764963a1d96677ef0791de1064b7b5ee2678cfdb77a6466029a8637d0bb0f56c2a143fc2efa6f0ef8477190e9068ccf862c67b97fa707983e3203d667664f64247db51b6e836df9da19d2fe64fe4b2ca68952df368c840333594ee3b571e112770cc8e74dc70793644913ad949a049a60f9a85d46ffe83e761d2394735242fceb5dde759b40428b32f419a3019d6f3cd76db078366f403ee5d8042819387f660f32d486b6328e910ecd3bc08574dc1e26ec93e174648ecb3b21019c1e6f074bb19d623b06447171c22ed7a95e92f)
(br 111
(pk 9 25 0x990eb26a49f0dbdcff038f70a0502fba18ca743a77040acf28d5e88f1edb680526a4ced7245d9439a291def83b0a4278c653a6b8c4ae216117aa9223bae5ce415f186ab185d675d9e75e6427af1d7b96def8741cf76533e615502a40b0cd201132f5534c8922ee090735b6cae679959c9ae5c42ad976072b9dcca9628c769165553dc2a1d104205605be32839dc650be8e4482be2686678efeb2e08d62b6da650eeb96fd24701eb318bdc5e14969a7748e0f34a54366b4eb8a6b7ec64b01e9599e868778c7081d1f7d3b8c29aca4e024bc14ec07a199ef70a92d2257329ef442f89d0c1ee42d5ccc95b712e6476ce75c99e7fd32657d8715c5e6533c2f3b022bbb998659a2148b3e10b2c9c469d936385ea265258547291e21d7173d6d0ed7821bf36b1d2a14dffa35a65dc77aa6f8d2145f3265b92e4fa273b678b825ccd9848ab511c80f7a6e255912e77df414b3bf11c095e13c300b3caaee0bd4b088e422fe0fef)
(br 104
(pk 7 24 0x6f0a66f74d54e0f431ff0e4751b8ab633be9db7c4760fef05f9f43e38668771294ff5516b1d32ef1723261d58525eee60f4b0de3a2f61eef51c888e4b0560f4ca450d2b6adfc488328227a31d9845a4b9a0b55b39238de6b4c9ab4d138bccf19a9438edaf650a1e0a9a678b42faa41e3343107bb81)
(pk 9 26 0x244a5016dc88a5e27ba393f0d7e5733d1911cbca22f010a99e8cae5490e48af63c23ca8decedf12ada7f41519a1bd83c74bb4123a699e575f864349bcb92efdc428623f5c8cb1f7c1be325203efd0fc532b17a079ccee21437aab152b67d2abf2bb07eac31510b8defa762324733dc42a452c60f23c423923a354973de4670f4ca1c66638b9dd479c764e14b1c274751aa8b452424b2ca8f3b885eeed5ebc3a68eca0dfe32950e6d039ac3b391d7d638a561f5452cc9ce9f2fd3218cbf3a3b33caeeb88437a8caf577c9520b28845f3417087493864cd2e549c85d0fac68fb6f096393ee28d75df5fc2f32ebc2d23b4a557e571789c42ebb8905222152ada684b1c7667eac17d5139d63ff147bb9be6f8de3b0ac74aa893e593fe3217c286f2f39e445ca97f14810bf888e2d5f9fdc484b1cd6ad847f8077fa3470a6519337d63bae774d1c9f301fe0f1b)))))
(br 171
(br 133
(br 122
(pk 5 16 0x2690d9c73c5de5d13169fcca339781239357c5d370bd2aa31d521bf56e7)
(pk 9 29 0xc743e860a4cbee9b0f338e4ff2384d0f8a8cbc39ff0a5ec92ebf385e620aa8c5e266735c6e4b85e0e0407dcc47a209c38b9b431804662ff712e17432fa886ce9f4f71b816e19a6d8e713d23343a6a8f85125948744363961e9a0ca8cce19a894692ef020dfd2a8ebbe1b49518993e87013fc8a671720eac39738e9bc5243338123525deee778da36c52f1d70985d2dd3fc0436a2174d5d99083a4150c193fdab63f5cce470ce36043fdad3a6ff39a4ce37ca86f3a6ca1bb68d581a232e024525d0e95f7008dcba86fa7d959a37453a5973aed269377b3de540bde9a607c9a6732e7732a3ed26dc16880cbdb4a940a53b9849eb8327daa2d23a8b1c99a48744ee28360c92e49083dec9b4978044ceffbb9cbe17932299cee67923d8ce2ef71d2f86f41e24a3f05c67be36bdc75d0f4d534e4fff10bdab2291d8e6503286f637ab19ff873de0dcc8ca1c9bd2e06e1b6a69d78d016650e67293ae776399c5eeae2f7a4189bc19033048aa2d2ef43f70325137d19ae0648a474d639b80aa5f5b6e2c74ca69157477551caab328b4f985291de77f))
(br 121
(br 105
(pk 7 25 0x7bb2d8795b36526e1db31594b72881117b247e82eaeb9978e4fe1c41fa42f75dd5a5362e0ba94f4a60f3ad2873280a0baeea4c137d493fe6b5f1345ea817ea5b807dd96fac1e663d2cd6dbae7f85c9279e5e287870f519994bfde095fef2e6dfda17fd1ac5cbeaa877f)
(pk 9 22 0x3ff86e62a8933a82870ccbe9b229946fc921adc268783e79e2999034dcb780d86b71bc679584d079ef04663fcf707c084ce7e1927bcf7020751b4a1ddf36eb82a4d03edcc5e4ca963a6927f641f099e102bd2450d9d75cc5f99ee4383f2b107f17f61d5f3d9b6663cf3b470780e2d4e9319bf8063793189974bec975c2e8183e6636c86f8700c3e19cee0f267bcc1f8e751ad83dfe2629e73649620f694add67e663cb39dde33cc94b244d15b706f3a7217a49fc4841f8a3785e378963925452b4104f531464cfd8a74e99324c83c6652a3c8f150bcc4a32b411ad33d68c022f8bf247b26ef0682b1df8a2cb152668ef0563f930be540561b74c661ad2fc52493f81f510566fec5f1744f5fe85e1da2753d2f78f65ee7438f62e3aa24cc947e24a560ac178d3bdef1e0bded0786dfbcebc309ae843e1c364978474ebf3945e117d20109b4f5469986f09e920f43a0fcbe021bccdfcead3342951a4c04752a1b1d3330ed17cd1e9a1a269ce18c3255ec0b2e4d4b88a02a247ed24abd8bc7fa8d2ef1f8974b34a49e9437bcf4a77b1ca2d2a407a99907e2d5))
(br 109
(pk 9 23 0x3e93f2f038e92e2ff5c92d59eed5832e24b813bcdc95e97643388655f5a4ffbbc5cb73567de2fe0ee2be93fa3e1019ef05e0b24d91bb56c1e5bbc252c20dd8ba533be117e96e6124b7e3c492292e30f7bdc8acd93e6174c9fc8fbefdb1c21fd77d2f40465d45ee52b4a1cbeebb1c64d1024c8b8c1f0d33de4b99354e25502732a63beb07e58023aab45be87c8eaa61694936e62ef20aabfe45639df9677a5c56b3e479f8c2bd08f3f0c9df83c4901ebe28efe20b247e304dca3f583dde96e03cb780ce3d453667d30ca92abd5da31fc599f88a2528d4855beaa7132ea91c5cc53f80c43da4724566c9a51ed7c4ce2f5dee51e385f7b62eac614c85c7bdf4938832f1a545e1b20f2dc2e827b6ac391bbf9379662cfc0869c431c5069c45c61a26fa7ee2eb8deb2fddde23b2dfc0306ecdec30b3a89d1b77d011dd58323267e758f3cf7b0d9ba108dba89345eeef115ff88077cf89c45db84f3d14ff36507d32cfb1c7bc5391ef56b765)
(br 103
(pk 9 33 0x33a7e3167c877cf67f19aaa6cd6f98cfa4c1ed328e8b1467056ffe83e249940e4b8c47545a4d2ef239fe75df19e7e64c799474274536529868cffc5558bedb84cde4513f17d19258a2e9bdcef0b2ccadffa7396865c850e6b7162a3c4cdbd245658e8427261d5905464933fec2a8c2dfe3463a30e4b153f4c97adb39d0e46b3b292b713711cb4656dadcab83d25559b73f9146f6afdc329362ba97ae7778348a24a8d6ed2674d97c6f20e0fc7017cfe8dc707835a5de656fbae67c3c4fd32d2ebb7d6a74d367f2ffb8530781a72990e77d961be7eef73895c3dd7a327e3951b4bbdbe4b995d9e2613ed50de7b7ff38ad5443d96aadb9bde560a670c8456921d031bdfb064bab57841d65c9519936ecc201fff41f1cbb17560d4fccea330f1326ab1b6f6db85ea354e25a2dc2b1d8781)
(pk 8 26 0xef0d4fdab26c3260f37ad54660fc3c4fc75442af7696f80924378983da462efeb863c4e48e0566c9adb7b4a8dd7132eb9d55969b3e80b3eaad28d4dbae5d739b22647457f0d31fba3e383dbe0260fc3f1c370356e2f6951b3fd900b0828390b9275621e056456f082a8d36db35b3f923bcfe1456f3168c8e8f24e0f74e67ed5be65017667e170d670052401496f8e4db9f869fdf46f21c72672fe0f75cfa8b3262815b8832452d)))))
(br 121
(br 201
(br 117
(pk 7 24 0x57fa2b47f6b86aa5286327eefe255eb8f70d176d69525a65478a0af45edd7cfbe9b94cba2729532ebb6f10f2924b2d1e8725bc25f67e68fbde5da7e0cb73177dce4573c2379578b1fbc159a4be12a309c0e3d2980f0913e6f17435b9ab99e0ca0f8ae6cb6f29519b83767296492c4ee76bdfdc4980e7b3b18a379bd4a9d)
(br 118
(pk 7 19 0x33e3a29127ecd01e24b650fe4a324535da5969aa8ccfd78de4c868327f06f673fa64ad47b2c8a395bb6bd6a52d622833fafe9a0de2713fbea6c1f045e2fef72b9af671c20d26a4fecdb3af1464fe24c9c7)
(pk 9 31 0x19e43b584a6b5e19eab098c802f6f6056f70588d97ceafe3dd1693c564e034aca337a54d73bc3243a3296013a240d36e74ff6517ee18969f197117ab9dffc36cfa1a0fdd69fed7809afae3dbbd9e094ad466e9b54518eb769df1e057d545a4d74a99e37b5025d577855edacad01e59328e5d6e4297bd4534b23a8687c06369ef0686eaaf96ebf6def1be86fc958c2e8d43987915b6faa2d28f1d58ceb0ebf0697c9839c9d780555acbf35b24cf6927cf65906bf88afa22f51ce5f116e1dc9011bbe9fe767104bef77695b3e3a7b544b579b4cfa1d1257ba434cca90d3e1be9389de956d7edce126b9c415b49d76b7b0081e716502415bdc6e5797acb431d32869d73bc510cea2ef77b6fa3289c6e0d776d274ea764cdb0262b2c03933403c4264c9d02faf35a1fdb3fe9a4ce5ac667ec957dcf182e9d9352f0be91e8de2ea8f80e660d3fe1ccd324cf673e99c8fc43c8672e20d33cffa68b9ad7c4c932f85c04f0fd65b8f784d55de55520229ffe6de5bef385f17d1e3b37247603dd41aef7644f3549)))
(br 206
(br 117
(pk 7 25 0xcb84cffefeed1ffad0dafc6735e590d25327f8929647e6eff3f9259603c67fdbdca55a86c2624aa968f4d4c94d9e2b46f0ddfc9c0625e7c568977b4f807978ef4b1782b269ed324fb1c5ecb13c515c5e721d3d95c5e393b)
(br 102
(pk 7 25 0x9635e589897d47b03cad1d5a83b50c6f25b2f544e3a10f2b4d0f29259afc4679d5da3613be92de3a31ad3e43bf15ab224ffe19bb7ad15b8d869594887bb4e236db1d7ff4cbe99cd701e575f8bc9637dc9947532eb7c554024b65c13d691921f8bdd7e2f32ab476d12c9d668a8dacbcf8d63ffa2a655b3380c275519ea4f8bccacf96faf)
(br 111
(pk 7 17 0x3d85dc4ad397102b1e85e6a351e62f65a5af13815a21c8b81799511bc333875f66cd799ef63292ca5d78932573ad03eeec9f1d7d121c8cfebb64c7b1b88d87c9b13d52d9ff7bd53ebb2755bb3fefb9f15f24c93b4d5ee3ee7c9f1d9ae37c5330bdb6ea874cb4b8a351ed7a6dac35ebc866d38943ef72fd523d651acb7132f780487deb7)
(pk 9 38 0x72e64f76170df2c724f89c42f36f24bead8e58ef63ac2b0ba6b2cce040bbc792d91c4988aa75e78cd6391dbab161f009351fadcc965c9a27321bc4f3e8c8a45237bd95c366b0c57bea8719c5c089c9f09839c5178de0532d2d7bbb13a58fff13166d505512c756d630ba1f437de2cb259301241fb518a1f533cbb5162b3ee215aaf7329d7b24fb2c09635f15d6e20fbf6bf2cb5e8657131917cec46f51b9959732660cf38788ff1ffe9a3dc4a625dadc274a83e09d51c3dd8eb03c52fff116ab2afd04a32f1a5603556db8aa4659c4c319e8bad15acb9c405acaa0ac776db2b9ec4e28e5ea9c7bb75a7f97df5ffe1f007575eb9ea098085cbed7f5992aa7c7b2f00cb3a1a3218c2e1546915e301b3ed3d893965afcb2cf82958b0e6eceb32379c749f4a1e33c1947e466fc5fd79561f84e2f67d325ea349fa3232fab201cb5ca5994b7ef))))
(br 186
(pk 8 21 0x1c7a9daa25ea1aec366de5b25fd9f14a7e992fb9d24ea529fd4409ae2191eed4ffa9aef779e63f02b3d10c97d5af6d98fc25932a6925b9cd71e8ec1ae2a38a35d3e0fe4d763b069ad4365ab15bb47b14c7e31514fc3269c1e2b85e9971215433790c2b4649127c23faf8be7671248b92c172482b3c56363f99762dc9fdaf3c8fe889f26e29b73f05f2c9fa0f294fe04dc1713f7d15c935cce3736e24b58966f4d380f12fa896fe0d3886594a2711bafc925797a4b9378ad32d20560305e3c7fcb049e892ca9527)
(pk 9 28 0xad0d44629f9fcdb8322f85e3fd551afc9cff015bb0bfea7e315175c4a0f80f2cb143da3136e7ed38a7689c4325fd63955da521b2181a2370e7db700bf9b6034f4ffdba75bdccf2951e1b75ea9465e6ea8e28b26224cfc5d8c53f65956b6fe2942f83eeb8de86cfedd4fcb7b5121ed490165836491369529aec82bea28a590c4bf6fa7f139aedbd05417d512277ecae5e9ae7f0d002248a6bbbb67c0796f188f5a4af55b7177ba24adc86192c90f25ec2f4fd56958ab27da6dc8aec45c287e5bce999ed203c2e11561556f4e98324543f0cd2d66e163a582c68d7e4336e56bae9b192aab82724aaeaa3065d89b7b512564dcd7992cf3b1bc1c82b199fd6aa2271565687b332b96a124c125e13959ef1e1a069bc4b4f81a86f72bbae3792cdc47cfc963102b83e3bc1e127ebb2579ec623796e7f41f01e6b9daf702b65))))
(br 186
(br 111
(br 118
(pk 7 25 0x6e52cf9a62f6915da52a6b17e0f05e6a05eca1ab687c9af13b01de490854be8c37c520869928f0bcd0be64c54b3176c37a2769b7d4591349fa3326b8ec42269df136dac07944359411c13beb341c917828a8762e62e7c17ec898ca3b6b20f750681)
(pk 9 28 0x375183151c0ccb2ab9afced3389c278d478d58ef3e4cdc99c249972e6e0a8667c9c77048fd66271c97db858e86ec9ff2104cef94cf84d6c27ce23f2507814cbd45c5126f091f9fe3d6158c5be5c81e8781d937109258b9d7146e7fab602b7315cea4012ed0cbe171dd10d1c535168ad7fab6cf80994ffa551e271731fbc2db296100d5014ecdb0dc1e47a5596eb430b3c6ad899283c0562f67dfeaa0d3fe99d2014cba98ab73b5ba1b431393e8f13e99195d592b1be9d627a223631a1da65f15a1fdf65b5658d463c5be38b82a4facc1a5325baad4367f9ff2936a37cf20f1920af4b07cd18b449a2d33b289c5e012105434258e62b6d4a34a34fa3da45275024f8850c24a3d20ddf194a4ce0561241ed7aaa3da44f5b0c7ae29007dd5583dd751b4e2f38ca675f1a54b6cbe296725a1932680595ce2641ed798583c4ed2c7095728b4b14285f056a20d0509171377c156c5ce2f4a82e0d14cce0343b53ab4cb5ebad89337c5f171202b753ac1cc99aa3e3096e626f8971204eb0f8be26eb8a1362d128bebdc4e05c5653b0ec6937991ee15486ff40b4426372737c69daf53ae260537138c5464fadcf7149885d96e597))
(br 116
(pk 7 20 0xc560f56ced325f31ee4062d777ced59da6572be932369a09bb5329a2ee20192deec769a216ac8eaa76a18f46e5bb8add89812651a6f8db258e470df561373a2b07ab988e37a1a7cf680bf9beeed4a68bc4276a196e3d1d98b1dc5365f73976c2b197d2c1eff)
(pk 9 32 0x1ae75f56c988cbb4723708e210526b734e0f1d60fc7b945e60f5f7d4d9d83849bdc9f06b56b18dce7a2655258c6c8d2dcc42faec72ea6b37f8bf8fe6f9ff16f72ed4a8f4a46efb344d7fcb02725fe1a52efacb0bd0b9f03a0fb5605df179fe9acbe286c8494c84d6151bc1bc6855bfa460f21b32322f658682112f3d046f59b4ca9b6e3ee4652c3746689c71433c6442d21b716df5197d5da9a1db2cfc3b63a64a4caea38432a3d1876193b50c4db9296ac761326729e2b2a3c15980f35a124b1bc1a9b436df763296e128dc1a37829b7a973548236768f689924264815d50d2a4b10aaa6ccb1c76056d5f43cd5a55840bc467135c93e12572597214208d854bd29a1b6ab127cbb738c554159dda186e89beb70733267716d8482df85a2d5daca6585433795476d10d0847a37eac3787796aab91306b9d44dc5c3794b56b329bad32e7547052dcd77b8320d0159092d0d44d5a7c6ee77f32412361c2620c79483c1583d17da52b10d864bd084cbe7984397f2f06e1d853b49659cd432d424841735f29078df92ea2cf24420aea9a9ac2e123789ed8421a717f9f81)))
(br 191
(br 116
(pk 8 35 0x30f7d11956cbd25e9c717de36bc3765cedf48a23afb9715f5e3d0ecde4b10835ec47aa4c7edec1c27b67f87bc73b7bc2ddf15413b6596bc8a2126a5321b3bccf06884967b7d11db6c3ca4cf27dd864e1e4c8e8cc385b8dee577bd8481d8e9933dbe1da902028f62f038a3d9092dde62165499ee75aa8cae7d3b493e82b2816c64764cca37bbdbe2e4373915fc551daa4c7db26317791c8b83c3f817ed7e068d8f6a40d870327610979f4de06f76678f6962587642ca49d58c93143276eed83c62379fdbeef6d925b23f60640bdbbb4cacc3676924dfc9179beca2160f0bcd)
(br 119
(pk 7 29 0x1af5b3ffd6522aa9b709431fd0c24daad8321a17125327ac70856e32d11361f6d9fdd8b972c8548ac937032d60684e1e24df8107f21658760f09bb2109db5fad46e6b776c76496587a91259e37a32109db5e27)
(br 127
(pk 0 0 0x0)
(br 111
(pk 9 31 0x3078dc56c045a95a1bc3fda53925bbeb079d96f09c7f6b174afb3dfb0f7dc01ea3923cd429d669d68c39595f80acbe1a63ab69fc780d87d7a4b31467e8fd0eed555bdc07bff82d64a675effebe6292f7cf74deec4afbd9935da43ed705650fed1377b1c041acaec949850d83d544f664217890cf21fdf2ac3687ead94a540535eeef292cafc1a76b4ab7d6d4df2727cca4b3d96e9a9372467ebc5f015717f07a7e4dfa1fb44ced350daf2100668c346a83b2f9ed1a6b4c92e87ecc050d6a2fe38d2b9cef7dc29d38afd84850a44842766c8345f264fd5c960262d50859534bd9c556ad99cbd4fc348e651af266501871940165210a5699f05c841b7e39195addda68a4caaa33b597a8276b3c270699c050536190c1521590b4c5020564d2c9ad499e02b5e867a90a19ea4982a02eaec5559da0333d3f65dfdb)
(pk 8 28 0x32a18328e3b7397aa32fe29fcdb87a42109c22f199f49afcbf0a3785ecf1f51d5c476b0840aca54d3fbf6aa33e187746b662815a902b7c33132de18bc42aa993fb381326b7c15b2a38de109654505d4b41a8617b3c2dc3cc55bf761302b62e382f108999edf6533e763926dd0cc9aa030acd4b037673b33dbe0d10bfb4b77d0190d99639fd54484b572f5663f8da54ed065f37ed44f65b8dc0d86756799c592d11c42ca6b5f828de26123329db)))))
(br 174
(pk 8 26 0x71776cfbb20d5563bad32ee76d811491e3286aad970943826345ac71edeecca0b70a75be94da97d9f093b2aa28760a6560fd790e1dd8dd91c20d3ff10b73b7763180aaf1db9c9f233f379ffb36c952d55024c53be0de52cf099b884261a168b8e977c0d0206b284cef563c25bb07b6d552a4ce2cf7d37c2e3b0d37d95ca1df39fed5a4853ddb07927bc02b37d7eca5de769be366c99746583d0ecfcd09633c322c9bfcc95f3c1a5d0c6067a95c02622bf7cd303e25fbd3482b9d856124b750650e026b56e0732e2815c4d2958618caa72b4a19c221ed597dfb38b1fb9c65f1cde0de3d265b8633fc04ec18c491937fcfea359b88ca6c35a848ed54863bd295769d4255c0afd21496fa4dd4ff4d1add77dde9265b9)
(pk 9 27 0x2d126e739dae24ce22edb3c6dd58d481b327f88e3b4911ccf4363ef9bacddd98b3748960400f1249ba329960f291b0b4de9510c76491bcb7292b12eb2e990b45ccf01e903b57e96bccf4a832aa477edddf12d5a52e4ad986c05ee140237f48509310072792f7294c8dd8aca764050e494cb1dbe559a52f70db17a9b62ecd33c6f4c97ca48c853bb124ab9f1c0a427765a2eee85f1bd1acfb6c4ced72885ba994d8cbe8b70784d240c7352a06f5639250f964cf1740a357e5bb5fc499652a98f781be926e2fe258b57ec74aa8ca5a4760cb24cf1bc2dd2a92ef014c99f2d4645bf5149bc6bd24ecef7f9a46cdfc70a05465b799e37639170f27c4cb17dd943792476246ff8f8876f535e146f2eda5fc468b8a77c05358ea326335b0f710938a581c9f3fd5b908e360c8ec6f4a809fc1bab))))))))
(br 133
(br 151
(br 171
(br 195
(pk 8 28 0x3f85b4afd54de368d739f6dd34ef8077feb99a4ea553511fe87f2946c03f79ef746a5795d47d803df5fa0f563fa39be027782414bb68fe173e95bab729dcfb2e9fe8f99e456b80bdf29415066f32e7fb9c8a827df5c4c86e0cd1a4dbf5247d859b68ec23ea49a6c3cee52aabae75c5a1cfbbe024c79e92453f8e50554ea5a4b84a7d6d00b949245050651cb1bec7f9af7edc6b135607ed70b59e8f80a4b0f12a928a0b02caa651c738b2551df600b6fb8f9f55bcd2ee7582239bc7fe19ef09205f530efbaee9cefee5f1bdf4fe5bcd695e2675d2ac437eebbd23c6c8f8ff9)
(br 185
(pk 8 22 0x229dd2a42e66dcff43837b4cd6ba6029a92cdbe3ef94aa472aac6c5b4e375ad1b845cc8bfc9de0b0f9df630b797bcb248a8f698dff3878478b83eee79d584f82e93fd2a8f8af6dcde188b3dff253352e4ca34a5158f9df27ce9e5de37fd0091f75d8e7d023afe1b705528f0b163621723e93e8de39d596aff14838162d05b6e8f9d3f98e407c9f40668d8570ed3857d6faa8dbb5b044d8e1ec72911cb48fc2d66ea9a4574e16b5c65f56951d83)
(br 205
(pk 7 28 0x4f6cfedf79eef4b79b5662c51a9aedc5d7f2280a63176ab19f4c7f4ea24aa7f2dec901638ecb67cc6f89a4b6f4e1c9d4da936a058b4f9c12d70a492fb3b92fbcfbcb9b67da3812f2ef4d6fba74bb588e39c3ce9df60cae1055ed3ecda4573bdc31c11747505b7)
(pk 9 29 0x1b612bef25ab12f0da546dc6ddac5d01f4e8f4aa1c6f8bf06129287c8e6dce9c25ac47d5b5c6b74fffc3af7ef94fa7a4edc95efaac7b9aeb37ff1bd25b6ffb2d5d3d50476baa836d7a49667bf64ba54de1b4832bd346989b574e9535a37d49fdcba542e97d21b3a3977d106d7e9c36f4f4a03eaac87e0624985cd81fc186f03177c7e74e9f0daab17dabf7b7a5bc24892d7a8de1b7efc8b36d318fbb66bcd39e44bbf85de998acdb8542d6c7cbcfd23e7e6b11e7abbd79e26ac4e86dd3b7a699a75f96f739ef046d959d3ca9be125656a1501e94394abf4abe82eb141097d2ac4fe83ce797f96b2b096b934e096ba3ff6796f8251e79ef709df4d39f6fc9a7951bfe40326eb8b335ce6fccb24febff9e93bd37971e74be9fff68fae8752a6f0af03094a8de478306175ca5d28f21733fc751f5235d2437812de82da71b0a06dc4b819152b5f97748bdd359bae83756ea54bf1b7ec3782a69dfb5986fcb9c0ad769a091df61e9b4d2b1afa8f2946dfbcfae9cd7755d7b95505de49e734a38db8177))))
(br 111
(pk 8 22 0x4375c2948bbf507a486bb1d17604b36e9797e5fea2ee3e7d1047a4547dfd51dedc55d2f1a3f322ff9cc41185df0ba4fc8572580faaeabf0709a1a382d8def15c75ef0ce3d7e149bf446429c8ad82a6b9c4a5f0ba38cc6474d0afab3096e8bfb73a8d6b212563b605ad9ffbe37fa8bc1cb325d5c70591d0623b5dffca3568a38367c8ca335ab69b5f95ce4b241a8c07aebbb4f81b23c95028d6fbbc977bc30a4303cedc9ca40e0339c8621b9770b9e351e72efb166e10b45dd75a9f68fa6dcef1b96650e218390c9c982c5149975d36df43ebcc78c8d6cf9144c16fb63bbb0da6c27affa35e4e07a93ecf)
(br 177
(br 99
(pk 9 28 0x176047f9af3da44d177e70f0098a351ef3878c46f4694a8c9e87274870e21e4ca895035c2011c8de2e26397cf4bbf6232bd04fe3186da70ff8cca89759133efe7bc0146769cbc4d881438edc0c31af2aae14c85c4d1e85cc439cfcbfda178b5204812332a8f1e8bc4c6cc3c4bf7965da0d9da8f2ec7a6d3f3bcfc71dba432639ed431fc98c7e787e065b70bb6f31dda83df12b3b52a26873f9e47a8739638e9645e18e90c8f6c194b9721f395629032397d72e9b02261731c4f7db7d50e5ee7686db4fb036177ee54af0f4de576bd6a7b9785ff73f964ae8f1d7b4f25db7dde87eb1bcf6d1b436fd832ed1be52ef167c9b6f6b1d636d3b5ce0ce91dad255879e5439768f2fbb755064f2721cfb895e7a544cedd6e7d92bce5706f390c7c95da43963f79e559da2ba546e18169a5f3fac6edd2b0de1298361)
(br 87
(pk 7 23 0x18eaf4a89dee1b4c907bf6e5308b0116a6d066f05a791e8b0c86d0e3fb0ab6125faebe96ee7131bc27370c7f15b8efb07276985db9b763bea0e69563ecd3520ff3487c096e5d7d73ab6270c8d378ff1936e8fffe0dfbe0ce7cbed6de03daf3b5e79f6cf)
(br 101
(pk 8 30 0x19e6feda3e7fb95de028730b9c5e5f26356c1df71892e6f418876b0325e0b56dcafa5bb9774e024c6da3b6fc6bc91aded087e3625f391561ef1a7b56325ccf6b43ba735d06078192942e60b69379ed0d9da3d6125c5e7f9b50ee57919a3ec93949be97d5b41915b4c35af5fc02f49b4ed1793197436831ca98d7d3f85d5cc8acbead95b9f1ac8fef9b1de8f52df2d0b22cf79497acc6d64b25a76de4c6e5cbe6ddf53603cd3157343ff7c2d8d729f67f47e1f1642deb19)
(pk 9 35 0x276b0d86ddb66f4ac367f8086f36a1cfec94cbaefa7fb3c33f9cff217374e8fffe4380dda7d7ba54ed2d19ffb06c9d34167f9843239dd63537948d1ca6dfa4fec94136b580bab092e9a8f4d8b5646b34cad014d5d418615eba974ab13419178de4b8f5ca7fb5a0d1f1f5201bf3bdffced690da3e19b637c5a198ad351186d1e75f944dc315a2e6a1d5b1ca2c4d85ac6be5c9bd437ede6d8b59f191d5b6cf6de1775d0d5b14bdc36997385d45b132c968cfc3c2d569371f01cf8d66dd0e1d3e547dd43267c3e1d5fc75e405d7130d38d61187251f34c38d60cbffa5675bc89c7a5e830c2d68fb68613b51eedfaba72f5362703c679673ea58785c0d2c2d7d4daad97a0cbb2cfa3d069953be33f6d7e87af19e7533d4bec0f9bfafa6c62ef64858e1097387baf7851a8f370bfdf44d5b059bc9a1b73a1e32196b6f8ab3ecb2192b8f51f3ad558545905cd1ed786c4dce7fd0695bc7e5d373bf4d38d2a7a71acde6d97fb24d43c64db34d194c6e5c8d4d2acfb269355b0c6b0bd0cba752bf120dea6b6c26fc3e2d39))))
(br 99
(pk 9 31 0x28c042e9b14d8631ed832e135c366dced7f6987c31dac3c916d8e87e61f98cda72acfa2c2e190581e04a8f0f5e8195710b9ed9dcfb02dbadf864641e72c9fe2941b491f61edf67c8a9a7730f228b20a6b5f3537d36329b690c9e46c0652e0b029582c6d36dbceedb297625741890e506e73edde1602f0e16b1bec1956cb7808036a7d9fd6346f902e2cbf98c6d46a3ee7696db582e685df98cc31f6a41751bdda77c3f6dab9ca5b6df72e17b7b08a41ec3294ca3e689b487a993ffbc247956d2d94a57b9ceb6977b0a677c1b4b81916efb465346f45a8f3a4d9dc9dda41064de6fe3886b54650e170ca682fbda417be03cdbb6f21893ed8ff7a80c9390ce48662b56cdb849bc622ac83db85db7a6ea801863ed84b2fa7ff788c4e79e2cebba75527537b258eaa150995104475b36e5e9a4324b89715b0f94dc2877f2b698cea87cb8ef3f8ea3e26173f6ab5ac177da75c751b6f4d9dc9aa8d36c72f4efd88559237aaa0d2c166d8f693f052a0b9e85c1b4946d24b92d37d4ee7d86f73918978e37dd302dd313738a6ab7c49db97aaa5581c46791b1bc96192f)
(pk 8 27 0x1664e7b979beeee0d042717bb84e19ea82bf7ed465701e772f4ad3b40336eed06469bc37d5064f727c4faf437a943635c11ad14c70c8758dbdddc9bea5e368367f5527f6d36833b66a58ffeeec972f2ba6ba711a0d9f064ab0bd06993bbbb064b7414a94a4543baf0f804864467697ab52ed9a9414d95632393bb567da0f5e097db3f8bc2c1b5ea6dd39ddaf41a5974196c84bdb86006ac31d41b3e074133c192292c9557077a5b7c32b552eec7210f8ca18ff3439639182d8e3941437596a77a8df094d6de6b8c80bbd8e1511b56ab878729f2d18e776c72d4d136ad8ca8fa8de4dd566f90f14b9f59b56391d74e82154327d64137ae7f8f51ec72d3a948e5577c3d6f9785a3d7563814d4bd0c8abbaba6ac8c2ddb117bd1f30f9)))))
(br 127
(br 161
(pk 8 26 0x20fa88491d8b1209d36e613fbd34afa8eaeed1f7c7d49d785f541b24edafcba164fba706c2ec3c75a4326d513f97a0b8da382f5417b677e38aa19777d736e68eccf1ae3a8292776db8d2255d0329f05eb4f48de693a2ed114cd066fc0df53eaadf93e24b3f5e146b82a549f06547066937c24abdb7a82411bada5431d255ed7ea24b59cad2df2ed8aec55899e6b4ad99a7f624f4e4aaf4bfaa2ff49bd063dd9fdd9a4db0502b474f9dd8647d0df5a272832c74a81567ebc9cc7058fd3092a151f01e831bcdbdf5d4b)
(br 166
(pk 8 21 0x7d9b02e7fcd6bc177f6ac4d3fa3ef93524033bf06c3d8a5a339dc311c6e5edbc2d02a3e39361bee8e9fe3b63b15de0c8906b4977a6cfe6761e0c9d3867cc5e14ab0656b1fae0b82dbe8e7f94934b44e430a38483f09071f4785b9f6dec25110f74c27a1b7bb1f6c8d2abc6c5b70ec6e16fa3a182a3f6940651dfcd910dbe8f6a14a3adc1746efa6915878e1472d5fee511e3cdf6c82e7fadca58422e382d5b72a6d1e269961e527fbea3ba505f6f1be145b9349015876c0e4f78e18cc783e8320c36d88f8683614702a481924838cfb0eff78ff37d8506dbd879142d3252db75df75fd40aef049271c3b24b5fd5346df789b082e6412391bcae6b555bea19f3dd7f15cc212dbdf5d)
(pk 9 28 0x31faf6ea587985ab124ecce24bfc12a778f04960a2e62cd04d27eb5e52b7cfe9943358f618b69cf63fbda14aad68741c4b75698fed90c63febc13ea92edc25a0d575df1fffabbb6ad36168747d558de7b2c90524760b0c0a9a4befeb83fa586f0aefc7431b77b3a839d4e4d669e51a6c247db052ed0d97a47c71be8849529a3b7d00fcd695c193f8f532df4327124153e02c98dfa4c2317767f0d8e4763d139ddaa9dd9bc7f8db5e4973b0f30b757e1bdd4631b9d4ec7225d1cdb04bc05dd77d7767544aed7f51da26142692f19d7df11c321bbd9b70c6675dfd7e5fb1d2dde240586cf2e839fa2ac2eb314d54d88a52dab0deeefff9b259ebc1904828631d86433bb39ef019fb3463945b16872fa652d36e71d06545550cfa4c16a44f8576e25bf9851c4b1ee1f5c21865b6168def3aca5af20f25c66874c8e985dbafcfedf75fa90c9f21ab82afcc76df516615744f8b4983)))
(br 119
(br 171
(br 140
(pk 7 20 0x16db7f3147728105fd5f9325a4511d7c2d41a91fccbbec8d4335a8ff227cf7df2a815625e37c58dc332fe21e450b5aca7fb465c378b05beca4161bce5ca2f34d7e5204996beb4173b0594b0f22872160477cb87f0645a09f6dbca572e6b238ed8a52f641f33dcbe39b63dbfae9b6df49)
(br 195
(pk 8 26 0x1f41204f6eddd726c18dcfb05d74eba6b0f231f408dd062c162de5c36c58f682db25a6f0b68b6557d88adac6f96f2e2ecd1747276329b6023b37b0b43c9a8292009246cca1bbdb145924e9063831d77b4b8049265695bc7fc2e675da7c7e055ff74dd0ab14a5416b8fe610151377ef6e1b80e37a4bb4977cf9a6d86c24b2fda37c8c925cc2990d89bc8b3ec769a49016d0de6d1bbae55fa79f8a490d9d0de18e56d893247516f6c2406b2c92956a8f4d1c935ac466ba1c457057e411334d247d23aa6dbec23aca6afdcbaa8c4fb11e1e3ececaa3b239f6874d619a8046e82db791985c4cba7dbaeedc8329587a64aa6f23a35b6f2ff1f02d04998433faf73eddb8d30dde507709acca397f45)
(pk 9 33 0x6f897011a7e4a52a2d558dcdf6b239e4cf490de6bdb3298f040137aa848b5b69a85b6f403e9cdb524906e0914e4a5aeedcda9a8722a3ca5764fee5308e42e87c8e3687b4bfbe6d4d1d229fccf17f498c6d6b5f82eab0f059f47b419691c975fba65d1c8d7679ac966f17669c493730f8208fe8ba17be8274fe155db0e8d774fbe1bea91e1c8597f7d04db8374c7f4537df714df497de9174ca7d9d84616fae9d07f61fcf6da35cde9a7d82f6dee47358f7fda9a75f8edd6994ba82db80b3ff55d74d79e3787d8e687948362417ffc1612fa7434c4ef82db204f96b058ff68162fb5417d735b24c9c0fca413bef626c3eaf1a64ca69142d1a73d38d0f821bdf5d72c9a68fa644cd563bc28f9b3b848affe3b4d35a0b6e1d7164761ecc6820354a4b2398311cebbebd9546fee1378b049d2a9fdbfe40fb5d3c705a29be7f7d439c8c334965a19)))
(pk 9 34 0x32525ddb95541978355db16525af699ec5a0c8586e558337a5bca0c18bcae656f8a1efa0bad9ad3641f2e418dd366ba5b157760041eab752cf3ee25d8c4b520d297f4cb069f02fcc3e21c10c9078e41b977d9da20d3e928e418c2412b7cc36de7232b6e7767b3f9dafa396bd54d320e1ba712d5c0687c4725a1b6f43ec27f2aadbaadbbb2b8dcde45aa87e4192d658ed79b716826b2483224d20a74ed9fdaf22b43e6bb0f6ec1419bb0c438265569da0c83da5c12d20fcf5c4b6799f7764191aa20ab2a54071d510b8314f768eeb9ba9667b1cde34c1a7c55eecbc86926ddaf232191ccf3b1944e3789683877e1350e492d1c30caa3d3ff0c6f76298424a3455d5df3eca47f9be4dd8f8d78e027963f5c3796f7e599260cc74188d34073e694f945b710d853532c520dd72635ef846051f1330daf0943f74e6dea93e27ecc92964a89c04fb32bb2c93b5d))
(br 115
(br 157
(pk 7 21 0xc246024575d0efa3746920a95438ddd7562193e36bafb4a533e95100fb9bfdb82692da73bae6f1492b82378ddec739bcaa7be29b9b5d619db8d752a3d2a1b2f8a5ebfd0dcc752c322d79da9b)
(br 167
(pk 8 22 0x1fec717612f85b0ee72482a9b9202969251af098b924ca516f3610de46f0c6154a93d2313d85fae0c25be5ceffe4d77d0e0486343c2fd3a82b48c269c55972e18d47af0f0968526a494aebf547c6e1b6eaab11addce69fab516f7e871bd1a72faf5708acd3119e77cae14f24e378ae17a246998dcd2f6529358b3754296ba69be02e72696be949f57c2dea14aa6f22c89a5223789ca59f764a53ff7ff43e86f2574dbeb5eebbec3aebcaeec55586343a34b24d22f775c05dc18be57c69d7f5d35aac7348c67fe75df655571afa89034f57b5549add34046bd6e9ac24d873151ff4178d09a94f2be2fbaeff1)
(br 195
(pk 8 24 0xde614ab5d05f5e4f60a9c8d7026d055d304bae4947e79f719669b2eb222f893548a237d00bcf5cd91e8726f3ae6147e67c51382a628e269a28e4998bce928741f30adc739eccb22492ba547a2708d6fdb8529f61cdaeb2275bc6d79f655e2eca68eb8902ffe017d6bdc5dcca3d139d95bdf80233f1130d8dd3592eb220c96492233ac12b8922a550a653d8f44e20d5f3be059b)
(pk 9 30 0xc2bf249edf449774d8cfb1f898e26c27f97c0badc0877e8b57e9b0a5e5373edd5fbad13a6d04ca922a2924f5d7e611884a3d0651ee5168d39f491266c4e9a7fa1d6e3329405ee4b86c2873db8927b19b9475f47b02a49dc156df3e5297d0e7b81c50b74733ed29b0bce0d891e46c1c0bbe24a0919db849cf93014d09a943983effe47126d8b9452af99c52687bd91e79df438b8d6499aa1f02ede14a4c7c7baac1f6ad8b6e6c849268a793ebc85e056fa41e178646fdf47d45a46c37aaf41f4397edc334030b67b0277d241d038a37ce57cf24adec92075120f260a49bdbea5beb802921bdefb7097094d5135d2dbdde58563d998124c3e32e26a922e8b5433a1c21fd2b38c6e5649f5f613827d026d3a91ee8d55709945a1ba4f38a4ebe52b2c9c594537e474a8197b988197b9bc379b813f3a21781c6f36ffb738bf1b8be96191))))
(br 111
(br 167
(pk 9 27 0x20d5c055bf57b9debe13eb87a2ee29a2f8be32e2c301e62fb85be7c632bcfac5597398bbe8763807c18057065bd55b7cb22bc3ea62cd0dd07d71ac7224d2832b8af0c8a594bdd09bbd92e241d56f9076663ac84df9a46b96ea3154dbbb75c0ad3e166be372dc7a2709bf4d965d42ca39f020a9e61bb82c0b27c958fef10fae8fb6c9851ac2e795faa3ec75f14319b6aa282def33e8a333ed8e41e171b8a1ebf569cee46ed82e6ab1a1c728f85bbfc907a551f0aa0de33fd63438dc8fcfb6385c971cafd7ceb1fc534993c9a52cd3d7ef0c641e6b55a6d0d8db5967faa3d067d8d27dbda6e779a62e2c0bf93cafcd1ae37e73495a9f26a6333e99aabf15a5f4d45a2f9adb7b151fc5ce39197aadb2ab69d5a636cd070b5e4a936dd45335c71f7cea3705f2935ec622695779d54811ca05de2652ebbad063d777a836e86d467b267c8dcda51cd258d72333ed3df229dfc49a31fd91)
(br 106
(pk 8 32 0x9a8b10d9f32872de6d1b96e579647a8283796f9f50c3ed64ad897c0b34db64b4356a0c2bbee24367c88cf23c7c18c5f792faa06382874f8cf570d6a7ccb82fbeaa2641ed7afd045e74867ddf2ecae3d4a99ed78bfb737fbb095b2fbef1fa3ee2db2f43419ff1b89f33913adaf51247bc97246fde42ff1992965d95cbe2bb3c7a0accf9efb7fb4d875f22d17a0d7e030d8e828d2b7c3bf4c97fc5ff1862a23bdb9ca0a79df1d1721cac8869a1e44e4234fbbb02b1e96e9b9a11a54b72bcf682f2ef1d27)
(br 171
(br 110
(pk 9 30 0x51a428be4656efb951f7391cd3034f7edd9318addb2d75a85b518e4c96b0addfe723a3e6da7e6434f8d1a4b514ab735f729a62f02cc9321847db931b6dca1c933972d34c236df58f015ce479987c72c7e38e5477d84cee1867da285ffaeddddc43846fafbac69c44d70af88cffa6c59fdf7a57b47b7c62f9986bea4c6e12d150d732c9562385ce5e35b8bfcb766fb645c7556d16c5bb78f8a6c5cec9e51bed9516dce69b966a17c9af2f167e1f16ef942ee74ca6c514cf8be19a2bdbf48d12f7c2abed7523f11ed88a72ee15a97cb556b8958b3c5e4bbdfb71e7afd6899df7d93567ddb896d68e1882cbda7fc2edbdf4ac27492eb3178621e37b74ef9b5db8bd676a26bbe8e34b3f6aac4467facf147b4dfac40c7cc0e0ce74cb97ad0da7b463f376efa8379f448d75df5a6545f1655b45b37df64f850241a5e2ac4174b7cdbeb4d98d1ff95ef634abfc6257a4ff3d84b69a52dce79dd37e0c9aa39d7056d91d3e35b9c8e5eeddf70ac7389b3e6bb585cf6b94be69addbee38b)
(br 114
(pk 9 24 0x17d8e76e46653edb6648b9e1ecb9d1a25935b12a9682e8e13333ae27c4568d3173abae9a15f219d53fceb063da51e4fd1fb5f678fcd217fb8e32e63c7e29e49866371893ec2b25d4656f39f47b774af76ec2b0d8c456c336b9fc635de4bc7fcf21bcadd474d68b81724c57d82e5e716b639a52ce9b9fdc5846656db88ffb14585eda2d63b3cf2325edfa7b8b05a6b696c4dcdc22c6aac2b0bb3ec9eb931fd6b82e86cfaf865ea95bce15b6c51c11fd4b20848cde47b59f1b964dadd1ca6fda3349061b3e642f1b89b89eccf05609cc89bef94d88c4da8f169a4c66519b6de17382dce5f67c33ecb8bec2d0b7d6983af6bc9ad418f6b693186bf76da59ff36d9e25b4c5e65c90ad4c6726d87db595a3935c98e3dcf8e4c937e8763de5ce5f1ac4cccf773b6d4633233df8d5106a99e16693728db403e9c360569a657b07bd8f263dd762dad8bb23fedbd7c98c1dc97fe7db89a63934d53fdcfdba9)
(pk 8 25 0x62a1bdd6332a09dd0e5f19531baedb0dcad3a317ec7c5ac7315f59e05c316b1c0adee69a54282c8aa4e58d317b3ce649dc163751793ebba3e653a21bd815fb2a4fdbb3cbe9782d997851c11e9db1b6750cd375c8fea47c38bc290c17f6148a86e52749af5324cdb6470567575c5e520bd92617c75d9ff26b6d88d6b0aa55064b8cc5edb5f16874126c747dee7fdf5dbf13ae264bccf3491ad367db7b1d328ff5ce3355130ac66bedb34f845f8f0def388bf4990fb77bd54d)))
(pk 8 29 0x18b326b5d90d9b44e5da55b69a8f63a6bca5698fdb9dbef919151f7105cffbe91e8d9956cd6a347ed291bd69dfcbbe9f6c71af7c362f13438a52b67c75930dcc85b7e4667d1417daf7ce78fb94ff43714dbae17ec8d66e12f7c2386e54db885dde3775d5acf15e16f75198ebf0df2adc56a6449deb20b8ff94546bd322a168fadddd84aab02bdd015dfb7e0c268f2fb9d1f1e9ad15617057752abf37fb73a2ffae3923beb8a6adb67d8e9adf76f046b915c47416df607ead91c628fb8a6dde2a822acff4d2ff9))))
(br 103
(br 171
(br 140
(pk 8 21 0x418ebb6710200f51b20c833abe6fbebf893e8a8be02ff9f6b120d1451fbce2ff2152c9ff18a8b9cd6e2f18cddeee017d2f86ce727ce9fc77797b55e59b9dc5b79ce06c600bc8dfb8331895f007cff83a27eac68f228c3ce8d4c82f83f202f8c1f7bfc73ed8b46de8cc56b9560918db1679771c26d96b9cfe3ffd1fea9ee4f815d077aa392f7508bf5fc70b6f3fcabcedf7b36c73a58367bdf2fbc7e5edcc83e025f152ab3c709b76369517947914263973fd1dc7)
(br 185
(pk 9 28 0xd2993da83f0927d353b99c669572a3c8e2c5f1ffaeb1a6a1ca533a3fc5e1133d77f82c4f1c63cd8f3a5c38f5c4c66391c27fa64c2e5338b58c1625cef0a3ec76991a463bd6c4ffbb71885fe5c52ab1a5c0998fe8f70abafcc664711955dd1f63808e93e874d4781ca51d756b249f0cdfe25e3ef9e584237d3b808e99371390e8088bf79c63bdcd3e5a6393fcc23a029a82623673b7cfe3971655105a98cfa4d6fbfeeb984ce8fe275ea8698e78a28c27fd8c4a8b764749f012951e674cb2555dc3a698dd42c7245c70b554b1f1cc607205fdaebf17d823318dda64b4e6c91f9e0c7f2c85f7848efafe9ac50bc0958ef82f74fff23fc2f1252a6bb76fd52aade3f84c11b74116bce384ccec74b0de15e706feb8bc2505e5e14d2948e670163a3c72e7ef3ae37b8accdc552a932abf9e7eb2e4b0ad65f7c6e394d3a7edc2d33c10b0b1c97b)
(br 205
(br 105
(pk 7 23 0x3f8cc775f4d478ada2db6c8e13e53d2c1fac625458147cdf7fa1c26edd4a0bdbc72ef6ce75df60ffa0fae2cee3ff94048e8fa69f6529151e67ef05ff25bc6e4b89ac64533d05351feb9f687295b799ffb47f94a8d4391d843dc18c50485b79593cfb86f57afcf73cf53f858a1d3574ff914e41cbffd)
(pk 9 27 0x2345944462d8ed325584e9f9c5281114052d391bb612d3b5c969f47d51b76db64db68782cf4d74484bf2ebf2e95449cbb65d8add90f1e6abfc6719e2bdd3d525c969cd943f5a9fedbc582c8dd4fbdf07df5c5d77aa98c7da3d34a533b9ca1e1beef3ff973ed2e8e12a2c8e97aacdf239a6e709fa5528ae8e9efbe9e4ba24d0f0deefb6245390dde4da7f4b60ebb8dd0fd6a01e9cfe72ed7794a8763ea9e9dbb23c179ffa556c9cbba71b4e42aea4c7be02c0bb76dcd4ff77a7f46a1f8551f19ddc969ac922a395443df70611a4f972944b67229b6cf3f9318aaad133aeba370dfabb88efb0579c23bfb6472fb7de3eccf2cfb775365de3779df7b37c25d4cf22b9c96456bf35cd93b8f6dbbde0be9fe8fbb73097de51e022707c3792cdb67a6bbe3dba505d567d52a1c161bd55855b7b53ea651f63a6a8f01771a65aef9dd05b059c8e9f31f385a8b6ba5b4d46e6d25ba7795fa8905b3a3ece9cfb25b6e01774d648e535aa06ee982af6fb514aaab25a3e739d22a630d3d48e4576e7f551799eaadf63a6db7916e72ab771f6971d121d65575558bbbe67918dd1bda5ee235f9ae81fa8c16b))
(br 200
(pk 8 18 0x12b5475c5c4ce025f1d16e7189cf54c2a38a010a0e6a8c76b011633f10c5ef4b9feb762feb824dbdeef9a5cbf8c4a9ca9430e93db1a1dfc86dd4a3fb381118f194a042b1d0e46f5c03ce3a0de2cd31ae16c8de2156d9856305bf88ddeb1c31e7df1fee71c8c4ca6bc78d9e3f06fa46bf2a2aae98586ff977edf4e5fb6e0c5e7ab5c1be64a55fa5432fbfa48a87eb8c23bf7db78c5d94394bd7e226593d77143ac6fe71772fc1552815d)
(pk 9 33 0xbe8fdf1675184dbe64da5f5f92dd39b74d5e1c6c452fd1d75d0925d0ee54d5e16394ad68a56f9c9df347d40fd1ee54d39d5b70528782cda12529fcc29a73a451b5edacdf7d1b77f63a2b235fda67a6aeba630e608c74c8cbf5ddb9eddfbe617d99c16ef771d7df1f65f5bb4c82a66c2b6b628568b3691498fe72e4dad3aece35c5d65ddc164bf6e36b0d5174996b33cfe0aaa3a3faa9c86d6b611f61ffb582ba69a99e9592c8a774c605832b1174d7beeb4ff9145edb9cf245784638af0ae9c5b5b319319ce5a7dbf1165663ab42554592d7e9a854364fbb719a54ce7d9deffd45b58de16de9a52bca5c0192f3e0b6b097d663263365dc3bf385c19f47f6b0b7c9d71c9bb99be709f76f1bff555b2162ba0b16974878784a5df6b4ac24db92e21e6ff2e831d236a99c5d67c43c2ed8db82d8ee9bae77db16de2ebb99c33b2fb63ed9e74e17351fddee5eb476e7f578e8e9fde7ffe01acc035d1afa9bee9de5ce5af637f6cad5b11748df5348a72d30fff51a7fe7cdb7a26d9f4e5ce77470dbdf478b3feedc3333fbc83f1319a3d35dbf299cc2b19d53ece5d4a1361439b67705d520fcb483f3bfa52f8fbae14a99d350e52bf9e4e9d7dbd631ffef1)))))
(pk 8 24 0x11b1d3536e3b6d69ab53a516b0814a3317b91a67a93401f5db03c16a6e3ab4dffa1d7eb7d460359dd26daf3651f711230c1aa803f2d788c150616bdb3a6d29aeec8d2c243ab0ed846d67f21e08f1d5a1066bdb87e62b2c92cade3661560560ce513f38e7fedd3df890eff7d4c94a55119edfcdd4dcd35a7218adc7c8de9ff95e591860d367f4c8120c128b44c071cd93975e20f750e52a6404fee5db3978f5c0547f30f57be93fd1f5501e7689d36e275023d75c284df872ebb1c5aa20a129f0654beb985d4de0df54834b77))
(pk 0 0 0x0)))))))
(br 127
(br 146
(pk 9 31 0xd4309055fb75cf32aa379142cb1a49cad266295d9d4cf310371cd252ae8929b2bbd8bbab33e521d5d91d0c92d29b83cfa0e569fc9e433ea169ac71dcb1d8193a9d876ce4696b9df496294cde12a9bc671219852a8b1361aab47d56094c8ac463784ab6fa76168333d7ed592cae0b07c1b7289ca31a160dbdb0f05a4ecf4192c2d0a37afd7c9a47d1c2c6f6af6cf71d9745d9a79231bf1c376ea3c47fae5a0c158e6b5327416afb1c76d78dedb2584cd8b88e435f3bbc2164b16a65e414aa3b9b17aae1db580ace3b299a6f0855ddb945a16aa6d79490b493ba3b94afaa449c71ec52bfb60ed5c52a6c36472482c3c1e16987a3a6d326b2e98eaef28f6da0c960b07ccb14acbd2749834a5da386e920af9814f5065d638be6f31c9c0f4cd7d481737c89a925f2959f25a09acd20bcd471eb1dce37b571e1da68de41e0a332b94f8d844d372959660f3a19969ba97298981c62f70d8d2837f31183696db04c18ab96b1bc7d473cca6bc66bf07a8d6327264a55d0161933f2c28194332cde5d0681c074b7523bd82d55cbad8f6571bd7e990debb25dee3abe0f75507eb197ac1e9660ffadbcaac1edbc5baf2385a97f)
(br 122
(pk 8 34 0x3a05dcadb629ac5a56378f7c99daf1308d475d13f54be86529d9e4b455108b668cdb63d1bdfe6383616260dd51391a90148d923933a1ac6454125a3e476389f1708cff8f11d4a7fef3bc66f9f3863a5d53be18e937560d67e0c178b9fe0b8f35bc63d17d350bf79b7d41a37695156cff143c3ed41f9156c45e2c726b33a6c44395a6ed5b13bc57de0bf08eab4e3bf2830ccb45fc702e8e837cc9f794377d8c470be72b65f638ffef418b73e0519cbccc6075f7ff3c39f10bc64c472f91e05671bbc22762d9ac5a16c5aae6c527c5df8c7b341fef2a36906a0c709ffefaab1bb2263a3ff9507e2fa7c3bcef1a949)
(br 154
(pk 8 29 0x3a949ac6e0ad7b1cae29f2294719dfe79e53ec1f125e58e83e4fc78bae7c1e7918997518f863ee3786ef232ff4eb563a9773e763c8cdce4c960a4547dca05f947d5b2299cee7fe1d9d496ac37e0f6bc62739efe9fe5e14bbcd8670b26c75f0bda426660c92c1437e0f124ecba69dd7b85e624614dd42983978840b8567730ac324c62a273f9ef70ce3e9b26bd0f27d8e7fe5a69ba7b368dc7a0a3797c7423bbe96ac768f8b5354a3b80fe4bae50573cc95420f5aa7b557e403f52331c13d496129786f11e1e63a56161423219bc2395a8cbef1afdb779e11a1a892f7411fd03a7c37a56cb1180ff4d6b497d46dd79e4f8640a2591983e560d43678f2723fcabf5af36e3de1ee74db2fa93e5d09bc88bf5370de108bd4ba2cfb8e2a8b0d77ef)
(br 110
(pk 8 23 0x10c1c3919d260c67c720dae29f515a2cc73798f07c3311524e7db1259d1f08a978e0b174cd536ec3c1911c9a4d5ff540ce0f26c4a3d46ab855cc8fb2e033576c45066fcbf2b91f1c993da34988a1693e4db4d974d75f8f7863da7cbb83c7ffc1f965213ff472921089f87af4533b9c72ada6a0ca536f283e826dc428fa1f1bfa8ce2991f867b3a9ca2a1f90e8c1a7d6b739f7c227f5e3793667c3ca7742c3933e3927483a0d07a8f65ee77b813332ff527c5e974d0de33f08d68a4dc1e63f0de49211ed06f69f4ce4f946facbbff39e644f87ff2b22fd1bdee9b0c5f13ece2c677d638bd353617e6abb9d449755f13e7237996190cd4b0f6e91e37b2c9f1c833543782a9346149bdd484d61bd1c67b779ccb6dc8d032c727f2c92dd35a2c8f5d23)
(br 76
(pk 0 0 0x0)
(br 90
(pk 5 9 0x9e3bda0f729fc5ccb310b1964c75482f1aa299)
(pk 9 30 0x66363d2d53c9d7d78ccf58dddb7983cec150c8a60f23aa828de52a34f68ec0decbe9229ed1bd3b961dae9971f1323b472e8b867171db94d647c1f164c968423919ed833c1e4b169148e0d3ca97d58cbb8e7d11ec65d0695c4227f3e4de59d5b7b6c552132fa828658e9b0bcefc81bf30c3303ee8213bd505177b0e813f5e476a85b9706690cc8a058e911b259e17fa23e159ed4134c67c3108cf8fb95e4fb8edb0cc740d45aa519557dbac719a919c0d4377417901fa8bf8ef633c758b9ec291ec7228b46e1d6734d92aa2fae8345f8676752297c1af26b6d8b490dc4ca3fe484de7b4d6c1e7d33cb2aa7c21cf98e5a63a3843af33c03243961a4c82c8e2e8f84ae5ea0da581619198de26750733a3e962038aa16daf6de129ed72c30f2eb5cc4d32177d17b65f08a5a820aae65f6d89f17061c86796836d97ccf27fc6067e472f1fd57365c0bf2ba0b60d4804fdaa7b49796c747cbd6bcbe65e0f2b48edb0586eb9937c6673ea902c1996ba4611b07a6914f6a3ea50197d0b8864215072398ebd167d0910c8754324247338cbe0f452ab5edbad897067952f3c37ee86e9f032c75f7b7f)))))))
(br 115
(br 122
(pk 9 30 0x3a9e43317493e5afc7063b2524cfc8b11c8ccec1e916acd3765879155b4764a3ecb84fa3db1126a98efb19daf5623794cbab626dd542a27ce930ce248bf27db56d62e96af81d7e435d788d2232edbafb88e8753e3854bc206a44a5fe3c86d83c5abef09fe5d32e8f62f28a54a3562edfba1e5717c34da261b06f944fe4ae66663b96441ebfdcb44c5b193e4886ce9d54a04793fd1a7da896a26cfd5d947b97c61363ef99f1b201aa45299b7d6c720127d58e338b3ca49c45ab18dd745299ce363469266a06ecef19155b298a55dea4963bf691a164faf8bfab0dfe133f8788249ea27130b63907fca45e10d170d60592393fc2e13a949f468ba6b8f1ac582ef3e117f1ceae5478b4d67a1e7e68d7ff173fd1fe31e1473ff7c00a4a3fa8b58e0d6ab385ae53c9241a2d17107c785f105e0f6ae68b2912988c66272b804a51b02e900a92be468b8b0f5b71b7c71bc48a4976150694d1a39291e89c6fdf06ce923ab2f)
(br 114
(pk 8 21 0x19ee2472495c6a169b78467024db8ac62d5224e382e3ceceac32fa94a622727c6e177845e6558d8e7453c905b8865c09b7e903b38a5258e338cea4927b8b7105f1f3e3254d8c37ac6f60217468cc672618e6a74c2ac74785ea57118fcdf04d27517372acdc885e67a08551352243785432fe0f505ab907c213cd58c2fc92319627d4a5010bb246e4d55d36ba0ce457e2cb0f1261fcf88c74675293502d5804a50d08d5c91055f834ca825311ab602ba1685e0f83a2d0785f8e0bcd4dac7f45256c991c0aae64cd82e04ec88ece5d65c721bbb334525afbe3)
(br 106
(pk 8 29 0x4d07bcac51182bdc65d77c98a722eb5e27d0f174de912298a9bab2b994b39caff197197cf8ff9b961333e2ad59985e2635f4d4f8722f0db2c6f47ad597535d0f528166c5289f37b2c1a2d13b0acee2e728cbe29079adf7038de0c93e4d03832378ab561a8146c9713afa3e2e9306c0eff1566e59c4a44e4fe1e6584f1534d69d1ad5c9135a26e56bd2b13e925e5d8f41497828f4c4cea50b554cf2475188dcb2d5b8a09972283e5ef1a6d632aaf95cc99acf)
(br 98
(pk 9 29 0x32c8a29bc8a64f97a48925987cd2f25319aa9c88a3358ccb59fa2992bf2243a1dd23332c33493297ac63191ec5c7197528d68d462cdb8b1c177958c2c8aaad25ef6256914d46b1a1efd0cc549354a69b0d377c2b5f836075212467330eff587b8afd52acd9957fe465d146722997cf8b556c2c698cea59f5fbfb492917719f6f01d9f57708a56412570866ce9209dbd0f8cef36c495ff6f642499ab71f3492587ad5c5e5f45ad61dc1fa1e2efc62a954ecee19b236fccbb3b3ef2537d35914fa83c5d63ea248d7b38b0505a9ab8d63b9630f6f6a491ca6655f52b336e0a24fff56c6f08ebfb7992a51b8b4525ffaf095b16b73468de533662c7d8e648e357abc22e249ad5c05cdba8a9cbfd58d8a5718c57b9779c1eba75059e98dd1ab2cbadb9b3d4ea278fbc224ab0c7733a48f6497d78f88f283e674317361dca522d57178c66fa8d2f6383567ac633a3d96faf0bc624b2e4758c5c5f1ec366d2f33e44298b570d)
(pk 7 33 0x46bdd1f67d9d05fda4562334c74a519bcb2cd62daa592297483cf1afac6c3d5b17f895c8647f891de19ac700c8e9151064a62361e8d78596f755168bfab339763786f3a57c911d970931a0d41f9b741f61e3795c7483f468eafb2ce3358e2ccfa6fd)))))
(br 119
(br 109
(pk 7 18 0x4960f38a1aebb224e5a3c32e5f6924a5fd174b207896a512e64f63cae81cf6fe2fc9c6a3d363aaa5862760c6102fc6fc9f00a5907b78ebbb3909c0ccb7b64e92762191799e36dd3ce93280c0cd1288d4177b17e0c02e2960d5b700f7601c50d)
(br 106
(pk 9 27 0x1927c04a9f3a6f18445f30c83f8782eddb7c6d123297b066dfff0fe8f94a20f0da3e52ab6b185f95f5e3379e7bbe2085846a4312e6f61eadb9759986fc3786f473f8356141b0f3acb28612bf531b76fe3906e3af1e496e0c5afc35258978a19737a9b0f74e0d60b8d50960cb286ac3cdb861bf912dafe2d6358decf20d24290dbf85c3849f161bea8628a5284fbf98439528ffe358dcb97d578836660b6b41b0a9b5b9bdcca07f99c7c95899487cc4d6ab8a160335e0c6e530b97a0dde45bf70c360bf758cdbd1416831aa1f06dad57240d78b3cdb05a7cda1b4dd105fe71c831bd05be3135bc6476382ccca5f4a533f2cf2920de1b61fc4df1a835f2330b8dce2cf38c15532ecb4cdfc88da10f951c8a6f8659641e4b378654fc10d5af2487306bf6399eae3f95a570b6f8c31f116ab1544c5e51068a7cdfc7776ba087c91cd68ab36eac492bf1ad6f94b226114bc41b1a9bf8e0d837e58fcdf6286aeb36cdb997227fa27ec420ca1a09ae5221f92748807ef3c36c57cc2fca15cf197f95f8ab639944e4b36e1a9e8af06388b294559b74d85fbb0d)
(br 154
(pk 6 25 0x1245ff459ff95ef77677cc7cb78d6361e41d6d367d3a26303573776455179729e4924fbcf179b75f47ca5)
(br 122
(pk 7 27 0x7f6f848bf226f2ec1a571099544384a4cd35430d8bc0d1bc9c5fe520f71106c3c5ed3be3a5dbf87f24b89762e6e3c2dbcccff8e3d163ff8c1783ce2d62e841afc79f6650645edb17d76437f1fe0fa44742fe2523d16f1f91fc835f4b)
(pk 9 34 0x3f817794841afe32e5e831d2efe8f51a7b49f06bc40cc35faecb48b48e454cbf93e27d7ce5d78f51a16a9507c776cdb8f658dbfa5da677c1a8b70f395e4cf3c999762f3847b40d7ea0d36c3c73ca3a48afa347f4f9f72491679f54a8f65bbb3eaef84133e4cfaadf2ea0dc4de592b924ca01bc9544235418682e2f8be3295437eb246cffa0dd920f2c1b1abf99e0d6b99321b8f32e340cf3719ff55aaa5d468def82fd2c1e373d8cde4e1133e7f61085d264522fa37bc5683ed7b884a6ddb7b7491072445c7b1a8ebfb97468be8e2f5f65d06d07a64928f33c7bca55065edd52ec2517bd341f0378f916f5fc7f83f6f92479915d06a70bda4186a03797e55cd1a8f41f8e105f7cdfdbcdb659106bba09d795cf25a7d835e23f834fb1c248efbfe6da90de3f8d7078dbe459f8799f1b88491db2933cae48ae9d6c1e3d7ed3e2c20c35164b4c85f7ccf26794a52fd6d1f0f26683f4697c70a3c6d9fc6dcbf406bfe7c557f6f8b81a90ebc8f0bb9524db5232e47078b5f9bebab192d1fc7)))))
(br 102
(pk 5 27 0x2640dd562f713d90899accb858b5b99b77b843b60d4e91dcea4be6765c882a1a3ec74d)
(br 121
(br 111
(pk 9 29 0x7799c6767bbb0db2c33f977b74f64dc402ef831566d3442cb6bc967b3dae2350d2b40559e2c4c1af8c7a34d48bef3de7f8e22c4d63c50cfef3bfcb1536f6866db359ff0bbc619aff1409545f1777b763ecb2a85c4cf6f1a3cabdecbe7ea3bc67e4f65d9e11a9fe1735e0534e432e4c6797ccc5f4ad5bea216e8580d5228bd968f99d369a95d63ef19e2ee7fa697397e2e7422907d533b6cef9aa3e8d6de9a4d3900cd853557c47d546ac6f1be907f1764124567ccf296db750fac69a93149d65803542c5caa352b83856f1592ff2583cd21caba7c8e3eaa85e55d23933af842664d96473d3784fb3fe6b33be8b0997f6cfaaa17519b7b87faab2e172fa89d32417a2fd7bba88598db664f1410bd9c1a4717ea81043e5a4e72f47c621899a8bdf0785e36faa6a2f93e26732e2136c425f17f89fb5cb8342a9baa7dcb0cc0d5f8f1ed45ba2105f5867d25e0f05d1e8f806ab9c9b6760f658bfdfbc71f26765914cb907bc63851f58cff18a884ccc2fd991)
(br 146
(pk 6 21 0x63bdaf92d450ea95a52a3e83e3de1e1700e693442ba13679ce2467e582ccfe232e331894a64cf02c960f1d)
(br 117
(pk 5 16 0x4c2f33f3e94ba7ef4b3e28799ed793512edeea4d6869aef)
(pk 9 28 0x2113db3395a3933d1a6dc7bb2529f724623e8b4726a9958de3294bed61de73ebd8994710ae9d61c88a71cfb4d0f7b68fef6bcc5097d5de01f8e4f8d3739ffb14f6a65b677b6a0ccf696e6a262810a26dcf72bef20f9c835167cbb6c4297bded3be8cbe51028deb222e86c07dcbb09b14ff3140b1cf2f69b4d693ef711978cb93e75354d504d325173ae9356b294cf693db1cfb915577cd96ec2d1a55131d010da8be875563e448f4727c5df19d4550b9127c964dec1391b1b1c26cf0bb22c761e45ec907a3fc44faa8b9c4a614c59d60c36015daa294ae667ef1317c885fbfeae1e17c2f379ffa4f69ef44abe59706c173671cb77675976dbc848269ef7b02dfe9a51fbba09c88193395e5d4304885237edd1c2291b6df54e4ef4797ceb43e6c83d02990e7cd58f88d78d1fdefa022e0a7c8100a8c894add2a8bb4974f675a6b89f68e290dd7fa66af788f1f199de4cdd5785faa997d9deeb2ecef1765f3898597dee9b52aacffb0f56c83d63359fe6ddb7a3e7d8a79d0fb2d342604c2b470bb8e381d347ea9d687ce5f1c8e18d6c53239f2dd26f1a19f69a13cb33d63513fc2fd90d))))
(pk 9 35 0x7d912f9e587079ec7bc72ec2a2f1223ab1bcf0ee9c1e48b1c8b54f37ee878ba46488d5af2ec2a4d48095c65d9e8356c0ba4c35c1ed78e58780a96399e835505439b3ef50794702fa52b9d06db690c8689f33c5eb1b5e7b9f644bb0aaab0152bf39ce856aec3307a2ab6832af506a4b7c2e19e1af24f82c32c7055f9842bd842e523741ba9ec03be0d63ae8ecd0e732d8c352efea65ddbaa0c1a6ecd2645c2dad9d41a175fa0f5e010a135f14f65be60f67987c6247e99d7ef23d139b73079890984be0d7dce749307badaf5235c2821139133cd6397b82e58632ec2a860233faa0d5b084342edf2b99826739ed32f72eceb512646a0332354914917fce260c9644e5d9948c1189d5612460fb5f83cce9aa55b41b7ca21a064085d2c35e3a48e9c1e4d965f33c8ac73fc629a61244be168e8fa8835170156f88316446f294b18d79d1ecb6bdc54956641acda0d5b436f835f617bdcae9ac3cbebf4c8de4bef)))))))))),
(br 140
(br 143
(br 121
(br 122
(pk 7 20 0x79af91a8f5f49508e4ba34f6c664cdbdac2755e302f8fed9b79ad7e1c8a6bd4a312844c73ce439da16a16bd544dce45e205fba6b2b44e3dbd68b19924495f4125bca3e8f58c8f87ef0e59f20fa3ef377a1e68be07792468a9)
(pk 9 28 0xbdec1ecdbe3c41ebe76aa568f7b66e0b15dec9edd092ccd8ba7b270de57391749e46373ac49d2ef58e5275362bbd8cfb6d7ba71ce7c0e67865e7d5d8e693a874b3cf1079fe0ca85e325e991349eccbfa3df90e52433fd5f165e73e249d9a60f9a52e5e12c7b4f2fb888cf3de8325dc336e433a47fff9c5ed785f6693244cba34c48344826bc5d7d9b34e7ca541f0ddaf3b61e4d226679738afa111a4e3e47e6a44708c547d6436b098de479e644e92dba488384d36876de52aa45278de1b2f4d75a8fa89ae6487f70ba7b392b5ffc1901e6dc4e536384118e187246a20ca1db98bfc5ffe68534f6784b4f6b10d5cdc03c1378378f8a62c4e0741f58c4c7c58e43cdf70a1e27b3e6c34927d2c32fa6a08571c97c06378637aab8ae9ec37b594c43572336fe48d3d2c30d66e0786e6713c8c8aa53df5e7b8936e2fb3cec7cfc83215ed7a4dbdd739b687692951e9f227d22aab895acf8dcdb9ec65f9e29b75ed47224892e3848a7b3ff5e48f91af678327b3b17a6f2fef))
(br 161
(br 111
(pk 6 25 0x208bc82ae79a1cbfc5097d1888d5fef2ec5ff73b0bc9e425fcd467fac4752db04f271ec57d9a59f3966fe0ec0f052ffbc24a5b6213f91ce43abf2ecf767c314ae8319a9691)
(pk 9 32 0x6437c64740c853a674a6b99fb30de0dc6443547acde8a36c85197be93a57a321b4b16deaab064db8b4062c421457b5c168a8f8ab6b19f1bf6d190fe5e2d6eb9cae2c4259870e6fc336d9fc17ed9bc6dc5a905e72456ffeaa21464b2e9cef134e6f1d6d380cae1d74daf50a564ad645721164646c6b877ff55db05b5cdbb33fffac8cdf81e0e81eaa2167e68be77979d8ae37bc86f2b8b4d1dae8be0b83e57a3e828f439e972c4225d963b2bd32878c89f34a474f306d3935c25a5ba0b5e81e0fa3c66052136e27f2ccba12bdce4c43bbd7affeaa9a3b6134bc8d8076935a5c0b961b029ae37a378b50ef86f57e57795095e8caebfcef50b49de2c25dfe611d978a7cb6de278d836af15d192284a85744e7f4706f2ced8ec0acf8677974da5ea1b4828155e2eaf9b64e23fb72c4709de4231e329afe25c4e0e053af5a5862166e7a47f1d2f01ccdde3fdcb8c6b1bd68fc885f0ca1c37f7842ba1bd4a1997349bbe01e064e5c4db91e8e2167c21862c52a68bcbe76784be3b292f5ba5d0ea18bcbd2ef9263fc8fd))
(br 166
(br 122
(pk 6 16 0x1d64d347f9fce934ec9a6b1dafbffaa8597989c1f0e78812bf9bc8a1145aa8b5c46f5aa8d7e471df78ff0e432f84e766dc530ac3d548ae2871be3e23dfc76447f43a9)
(br 110
(pk 8 23 0x87e8f70c5318d05b9975a542a313a56b5511a49737178c4faf67d530f4ec9e27570ecbb7e35b6e14a2f2989336761467228597cbadb3f884bd415571c73e92dbf90f97a3e8f41378afeb1b415fb6ba371ecf55cdb9aaa059e8dcbc191f54c4586c7278da6ebf218c8a116d7afc9a85a48bcf9938d66f36e5605826da3dfd55c48683e8f9fe375fa8c77878170c768a1baacd0de596bd2b4116a3d190c8db4f232145e2723ad546bf6390fb8fef791)
(pk 9 26 0x67f0f10f4d885329a872689bb86ad43f4ac6f052ffd36ec6825347d8effe029bcb21d4515ada21e69a68d9872182e7cfa6e05b38c837a329628682535aac6ffe8f856b2651c36e1ca63317aba485d711c833368c19e329b34dc4925ffa0ac7bf32fd634e44396bdf48c9091c21913e9d5f9b692a4fa911776ccfa4e4e7ced41f139b56a248767a74bb12b178a1df843bc3c8d65bc6032f0ecde3dc64a52322f4327bf6072ec746ff4c79908f8bced5504d327976930e4799fcb58d0effe9b1cb0f411af1dc4bb4c97f6c49f58a55aa324967d325f29bffb257efafe279244e530182ce877ecd23cfe497d2780c4ea41ecdc72536326a79daf9b7343e270297bd6f08643ea9bd95e868f1b8f4bea346bbb43bd61cbb44f490768650e68df6c8cb3e9a29ace3c9a6e2c53292bafc0c5993d0d5dac843d863164910c893)))
(pk 9 34 0x3fa15a1fa6ecbb091b92e5925974ed279148eb1e383ba45e2e67e95ed2c97ff25ced7f58c709a7151f34bfcdfe74ac192e92cde1fca424ff053592cde5725cf3695f0df047f05f7a76adda363225c0e4b4885ed7a089c24960abd1e85eb5b5e4b2dfa56327a3e5f2e949dafa4ca13fdf85f0e3fac68ffacc267a689a05933a120a5d4dbdf48c45d8f8e53729de95923935a8849749682b199e7697dffc14a5fc1666911ffe8537ff5944525fce05ed267abbd28e12bcba2cff03ac6394148d08a534cf8724535ce0b8a1d3f90dda5f4db9c66a135a1efd243fc1686131785659d75a50fa51c23309b3d251f02e2a0f8de317d03b7ca5064ba762b814ed367f62b9d8794a451fc67266f6fa32f61af577d4348b9d4d557e473fa0f884a54da6587915eb1bd194d15ccf25d1f693ff03a0f89cdd37557136e12a3108324b5f8de4561e997ad194d2fef))))
(br 127
(br 146
(br 167
(pk 7 22 0x1ac2d1af2821db1e6ec24928747de7bc937b3b9a44a2bdf87f5eb4b9de4eef5a35060f937b62b9b73ad04ee7b4b15e8828a7270f7a57e4327059a26933fb2e1af749a4e4635cc723f7)
(pk 9 29 0x1bc3089ac8aa36e6775301e123d6e88dee6597846bb15cea3e65849d60a4e2ec1c53176d2434bb5db69aa31388d1f776674b61b26bb4d3ee570e838c43203847a415b665d344e3173d5219dd6612758ab0eaed1f14cc40781efc572ec2fe69180cf284727547a5e9b0d8ab0326e0de1e86a7e58e7911f2f23a987289978ae6ea629dfbdc379ba120fb4cd3c94d1a5d81dee9a67c391ff58c4ec1d15c2bd3866ded5cb6b315c322bf76cb40f81e890e52f5a3c258e991d7384efe3129c3d295b67f3bb17865e372ac8b6639d2fd970c6146dc0eae2feb4e7f5916e6c2fec417e93f8e9b86937fd8ea089cec2ab5daa849ba64aeb350958c79a54e4d4e6530dbddeb2de3d77ad58c44e0c8bb07dd019fdd13787d7f1679d1ed7b7305373750e3e9b556d9665e15c323b36f423f66bb6f8e077b0bb6ebf98e7701e6b57e74b78776ce5576ac0e36f1dec4e11fc6a13d81c72aed1a1911d4acb1f41e3e72a984c7597607378f7cf547f2aa2a8d2b67978746e057f9911ecb7a652856e9972ec4e0723e0afe3df74b))
(br 110
(pk 9 22 0x324f557cc87ee6dcd1784e423fa4887b62f24afcad07007b3cdb848de9b0bc2ff2da54b12bc29f6c3d0c07f70cf2ba4bf8176c0a194d1da0a86372b98ad7e496e93e42a60de5ea30324205f70399e9b35f1c32e7f571309ed8852c161155019f2424f829b5527cf24ff4a1bcdda44b1126a22aa5b38cfee19fdd9e511bc0f8ff14bf4cecb5fa0f92e6b6bcbc434f26ec6f3cf178329e278c6432713d9713fdd2de4a12851fa0fbea19083bb82789f577715c9fe4d726137f7bae847cb27cdb96f13ef74b7912c84678917a2c219585efa1674c32412f424ae298642c0ccaecc35cbc966dd3765e9a621bf1d64f5929c533dde5f53ccb16472f853ddbab313abcaacb3f78e35ed82f95bfc4d4272d1fe40c95d2e6f05e928f85ea54794e4afe9b72bd343199649f73b0ec37bea7853a797c2d663b1bc255cdb9a7f5d23)
(br 102
(pk 8 23 0x281e9a687acdb6c72129090ddb74d9bd9f34daf23815af03948898e795f8ab7d53659daa2670d85e0e742108b5896c0e2b9ca1d9669a58b943227861a78eba02c37baccbf5d0891c55bbd3da48bac7dd3bd16f06e4d45ee1b3ec3039b73596c7f2a30c8ce92dd3975624b7576084b9cca5659486ed65336e86fa1cf568f9ca6f4693aaf1bcf69612e373a29925eb090a2ac3737a881cf6865d4f97e12e1953690b2fdca6f35a084c53e055fb6e7ff076e8920de429f35c33f1b9c4fc7d96c72561936e298d9a65e13b1d748c0e4d68735c8a922f1ba69ca5661151a6d8e0ca9b56cf)
(br 182
(pk 2 1 0x9b77)
(br 82
(pk 7 19 0x23ceeaa5dd2464d87dca7d2d33dba3b9b844db4db75fe79a133f8e330e8de9b794307038dac65e9d6233fde78dca63d27ca76e9e5dd9397484983b53d42dcf487428146308b1cfa4e3747c4296f7)
(br 98
(br 166
(pk 8 24 0x299b70ea78f40ccac5af9e2f374785e36230edb45336efd8f51e6d3d86db6b790c74ab0949a0e269d8e8e64f0c61113d777e1f7f69e0d81cbc246e7b570ea1b1cf3d7e07a08ab1ee561b1cc253ea78d66e29bc28e423c7e74240c97b481c169e7b0943766052b8e86d5e7ad0c5d83a1f218905e386c6d91a6a79f3bf3d9386e0a5e57b1f9d64ba189d96413b094d8155caa464390f0dddc137e14908420ebf1bb2fd6298dceedb3a658eb1b06e6c74254f06db6c2b58c971de39b6c72bdb981c9769089b72f5da6f0ecb7934db82df848de0e3f1b7b025d3b98ed5d9340b7e4ec75d)
(pk 8 20 0x4f051d3c72c6965f67dfda4568f55091ec3a8ac288524cf1da1953014e9edf76c213791a67a42c72cb2493e2ec9fa11ac28d2752c499a1389f4b0ec2b6f1bd8f1e3ed09247484d207374a51cd1e4fa992dfe09f1d5e1bf9c337762490bc69a65e3e4d7d10ae9184e231f53c763a235f99ea63db2e1b1ed752c4fa7db763b26a142225b58cc6f402b59d8dd5e7b6385e90a6462490b146f4da68e9ec1dd6052587554cf47c666e218627b48bca1c732ec3c9f13f0cd21d37a3e6e695d137f4ae96227d5e568de17c1107a0b1c7fbeaed8a658e53c392b436c5470de9f23ed680e2ff3c846d8de56b1e0bcf694dfff09e42575d019864f974a623fd9af617a859e3d8bb4dd0b9d5474a1d2fa41f471177))
(pk 4 8 0x26cccf796167d9f71c23658f4de11fac73)))))))
(br 167
(br 146
(pk 8 35 0x3b3586fdbc25d26dd7ef4caf05fb74e1101e126dde4dda31bde7b897a45268b1b7870eddcd6b9dec612ee890c264689a69d80ca6ae5db9c469228eea914a1c629a30d12bbf97e13570a35d440780c14fe4b90fefd949b3754a58319f74934e2a4c577e651bc9c294d1db0a8fb88e11a8a84eca6a8ca9a113b9ca6f5502aba6f6cf72b82936922711ab989a89ff1c515f9965b0e49cad2382c44bff9aa86f7b63eac231fd7a96c92e2dcc963b3da882c897e121bc9ceb053b4ae7b21)
(br 166
(br 122
(pk 8 25 0x13a3d549a88c46b7f91465cb45787317dc4e5932b4fccd31bc3623088b2d78e47a9417eac78761457c7295af4384e468e3e6d7bff845de9355f4a3cc7761e4c468d11e6c1f092ff0897c72dbcee33638b14a8714a83ea21b32f37ad13c4657a446e1237a886cf9a389f8c9abb08f37bc112fcae92fe433dcaf34bbdb1946f2395d0e83ec70897fafd593446c708d1c6f77b6cffc42d09ed9fe11439247fd7a9)
(pk 9 40 0x15d0d3c92f286ddebc7e87ea15980df3298ab36eb2ec56ecf3e8c8697050af1eed0a54ffd8369aaf2fc6bc9d25fb68f4e4a252fd07730dcf624493280c5a9586355686772715c1ccab21b6e22bf119fb96d926e71ec73b90c4a2b8916f2e764ddb28dfca13797fab4c83b12accbd36a568d3dbf64f61ea2312280d0d463785a65ab910767b359335af9b942509e22e5d422d1ca6cbee213c772c948a3e9fe1efcf4f26a26158da0fc27b625f13c4b34d396133dfac4f990d6c3d8ef1b5ee29b4f3b8df1a2c8df22eec2d0e8e0bf71950d2d8de573b80d42bf3ea4a01f97c6f3b9948a79e4f577b8a5164dcb0e4ae4611b5a767f0067b3b91ef09a77de497cde31cd1a7b6ad361377a7b4d462a21b1cc26228d35915329b25aa10ddafa4c6dd58a07c6f5dea56651bc9c5f9d9da4ba1cae37891fcaf369b84af7512ff56315d82efedf8c4f64953c4fc7124fe66996bd44478debf3f8ec9b6e9102f8fba920a3e6dc7b35a2ac0782bf7254c9943bbf2b8de5d8c54522f7c5))
(br 119
(pk 4 9 0x1acde526d90976e2577763f8b4d)
(br 95
(pk 6 23 0x476946a4bd6e51cc6f328134921a45dd4dee8d3b359142c9ddec62a26b2951aab34535213e71bd3ff3df14a148a68b3be658e7ddf37d8a709637f)
(br 161
(pk 7 29 0x1be6f8c3374a45ee37a3089998c7c5e708e52e21b114c858937e9afe25922ef4225c9f2c46fa7bff26be938ff6515d37bc4def3fa56399952c44f1f0c60bf65d9ad1f1bd24bb143aab55629bf344db4a9e962612bc3637ba7430950a44ec379beae7087b925fe18cdce56fb3442db1385)
(pk 9 29 0xf64c870ec9a64c5e72589cb25de0b23b579311f9d25c41b9ee097ae5c44061392ca7eeee109bc77451dc5925651ae533841da4a4a4b7293cdbbbb0473b739fb4977776e51676944f2116c105c1f571b7b891ddcde842238ec23251bd04dfdab31b9d9a6e2c3cd63799443045ae5c704cc2ee7fb8a6548bf92bbb22b9c734384c1d93d26507b267649574c84f9c26420bef6111bc9a91ec42aa526992b9cffd7e996b80ddc2fe84cff1bbbdee8fb74db9d92c61a223b897a8b2509bda8dce7789a7bd65f90a64613fd49ee2c2de86bf094bd7b92ce9a7a85b7b7336848ee3b9301d18eda41544238a0c31ad3251096f2fc995ec5519ed32e718c09c10b3b909be4431693da565291d46378597e3780c3189bbc15a53211fbbe739244d255095c7cd842bbda448fd24c6f774c8afde08ef9976c41430889d0ebf218a73d87746167689cfb7e52dd10a98efb4a695da49355197991ad85de31519a04fcd43afdba9151a494a9a65878225e9bd8e16657f))))))
(br 171
(br 119
(pk 9 30 0x59e4e88536b1fd72ef746817be220845b3ed58c5e2dea0fc98c70a3594e55f1fe843f88e1e05fd50e29e6d79bf968f821efe0d903efe83e6f58cbe72ea11115f8ad7e38728b27d42cb993da34f1caf784f6eb417879971944466b197daf47d141cfdbf06d45b995e65d8a5f7b9bea59e0e46de406dcdca7b37c84c7c51ecbfd631cde5784417cb875e632a29af65c7f678f3089c8230c11bf58d1f61388cac74c9d27afc6665b3c1bd7b94cb996a43a65860ca36b318b73691fcde77c9f4858a731c58e2f2f8852c56ed551a9b16a16294afc18dedaf33e1c920b5fc7db88ffc39971cbf9325ee5feb0f1c2a51acb6d9247fc73daaa83e1d8f93652ac6fa9ab6f0b70fa11643a52f98a54e75a89ec99cb6da0fb2aaf85a4cb287dc62d2cf1499ec205f42aa3b0e0670f6d924fb1126c5e43a1b6f61edb34ca57e9b6e1728637f11f453ad5487d6189ff11c2208fac24ffdfc11d2aafa7ad9ea1df03650fbb74defa3db2cf4bbe5e3adf60fbd66db09a59e7bd11eed71bc8701b1f8bd3333dc4da769bf8b3018d8e3f56215e53ab121537b9b74b101efdb75b992424eb18807447f096df1696d37c37bf8c7ed2753267b2e10843e84d32930b5ee3e4582ca4e635)
(br 115
(br 137
(pk 8 22 0x1dc7b087bbd50de6c8abf1ef1db79644f289454cf603ef6e8e95e0dcf36ebe95f4250ad5ecb3a4b5019a54d6f099a5eea6032f4914df4af63e1e7d0cc9ed20e3a29f90de6c191b3e8740c4cf4d3d1af76a6d7926b7e590ccf63624a29367371439f5e9443d87e59e6ff1b73db29546b8331e823ff6fdf2fcbfef13c1b276a79be8e9b45f93d24acf6ef59bde8405b32cc4192d564dbd95be3d887cdc30cdbecb75a657d7ec50f3ccdf7958c62e279894197ba8914e41c866f2920cfcd546e8736e24a28ffeb426ca394ca47cc6a678de5e6e2509ef8fdedf61)
(br 172
(pk 8 28 0x7ce57de79e1499587e1594a9933497ec8b7f501f34ee6f61fffeebca4939f6b89e942853faf4c3226be94a4de0951a3f6c7c66525297deb3cce47438924da128b1faf4c7b7fe9623aaaf74693fded9f295f458d28accafd832bf039ac2d5cd1a3a2ffa6362b7af66940c8aaf633efc5209240c93cb06c0bffe6778daf1c94b6f0959f6b0ad7ff5631eded14b3679bd6cb468eef8959efeb7336bddba77e2b6f7286c7616cb1b1deb78d97d69bed307c9586d0edf611e4990e264935d2c5ecf9d567a71a29788d28e83ffeb73a147def96f58f67d3331fb4bc6bf3af7c6926fa45294ffc27e60f9bec27d5235)
(pk 8 26 0x529e4f30d1f09997511b3a9b728c30ef5b2c66eb4339941507c062d2fcd9972958e235bb0642fbc24f794af26d6ded21b62892c3e31d6a6611dfc8c4caa25275de0de1e3893b1945b1197d1b1f3bddbc163a2d1111a74dbe29e6431dc37e5b7836c2a526c19958a2dcd998699e4eafe3c7836cb24ac6dd4d8a7e991fde81fe83cc4d24190a7a4f31b7262ce9bbde13f215e2cca79be98714491b73ab33ee1e4fa8e585326a509a5b7cdd68cdeb3cdde1e64de4620aa20cbbe19c9ee374223c9b6deef4198674d67581c879f6398e366399a56ef41df21ca3965f95bd29907a34190b5aa950f82303cde9b34d185aca5fd1107b2de34b16e8b4fda798e6313ae3e286d524e893e5046fa95846a7b)))
(br 103
(br 165
(pk 9 28 0xa306c9bfd1ef59e65f05e664d6c7f48a8d257b68709d509f8dc5ec7be51180e268d1c2dd62df84cdb368b51abf73b6f2fdff9944f7d2c59737ce8f626af0c4cf998de37a7ec9a588ea34da872bc738c7eaff154a073fa62653da3a6df8f9665cc852a9d46fd8c57e75955ffa3c0e4b7a6aad07e0b4bc076e89a0fdec624b02636667ff7e1786fc6188bdb77c53b2e65c4746a6289a486f8daffb970f178e9e625f10b4ffc66f6b6d0e991a87ffc3c6a393ad8716f1cacdb669cc97cfd8b1cc7b124ca7fe8a74917d6383efe04c729be73e8da3c8fdec0e2341f4c8ebb8fe29db797fbe798e965b62f712798846278e27bac7f4906b6343b08350971103f0246fe8c5fd1a3a6b4267323c8717fd7b13235aa1d14fee3839fdcb0debfc514d2483e472bd8e3aee36e35e30d4928723b0f9)
(br 172
(pk 8 27 0x131b7d7b15350da8dfb1cbce3567da871dd27e9cfb79cfc5ed558c532d7b6f44cb784acc721631fa5f27dce4923bf813fa667b1fe6603e114ffcae1b1bf6476585fd6293dee58cc47b7f8350dfa7d68fec201c98b536f3deeeb5e3189fdeb118677e1b46a659633ea50cc99fc5aae13fe2633ff6f4da643323fbbe41248039249fd3ff27d01f7b369a6129adc5fb62bdc357586207309c227ce8fd9fde326bf1c8eb493585a651acb06636cb743de311a6d1ae26b0bdf19f24b7c47f40e8d35b89b75fa66c638474169ffdf1a9874827f445332fa643542d87f4cd19dc6f407dc5eef597fe62fd51d65a358a61f21edfc7f79e27f89b15a4928d659d63bb9807fa0dbdfca589e4c4993a38426ff158bfbff278a5d2b1b9c16f38a4fc1f)
(pk 8 26 0x1ce617acd79446a1606bb786f11e2297ffbfaa8c2bec502ccd879b416237f4c9fe3fd1aa984dbf1dcfbe3bd7f494cbcbebf9d6089881d07e3293639fe08d8c3165c2c3289689e44e8c61771977c8f6fa79471477d205bc86c226b2661039dfebcd7c3bfa48fe531a67f3bb1c9e994da88b79379cb8232493180fb1832164c36c722984ca1cf9d0e6d7d04c6cbc78b664df83f3c73618fcf6bdcb26d1bfbd7d2fdac197112dd8f7dfc6a748f0e82d3ba58fbe692647a484f732f8779c8f1da3967b)))
(pk 8 26 0x119971311bde862c9bcb3cc2f6158ca72f85fcefacf1f4bc6cbe77df964b5a33ea78eb2f3594226db3ccd73623f39148717e2943b9c7c269b0999942d38a22ba6dcc5392b5ead28bc9d218e8b099fe4f47cbe116eb14f325b2d253c9d7b427a9d0c8ed217ee16f2bdd61b6782c218f19942f309c7de32ff9ca1ef17b08a187198bc72c573bbd358be7f9acf36e19b7d3fe43847bc7b19bbf5e13338b1acc21b43f722d57700ef23dd095e110c64c62d20a16a2f7f585e33f9c6a05b09b5a43186a679cc6b050b7d05ac90f4a4a2105d18bc9f65bc9ec74737f))))
(pk 9 41 0x1cc3a758bc5b42995bb47b6d07dc5f4a52ec8e6178cf63965b2b75546a1871c63b28427f3ccbc61031fd3e638645a893cb231c6a7f4b13655167d8d514309fc5b49f7b66393c9f1c98555b67d8588874dc073089c9f278900f1dc3c184e95d3643a5b75546adb9bc7f0db9bd97d6058c30ef180cbe7b7ac031d116e93c9f658623bd6110fb1a9842506a72eed2d9bc24191bc114e059f4dbe1f3ef18fe724735bd6e23512d856edaf7ffe536cdcfb07d878449e4f91f8ea47f1b6aa7b20f58da49646c79bd7e112afac11c3c6a4f8dd0c9fbe30996652f13bbb513d90e192c8427308e19554b36edd0c2bf1ab7c2d54458793e4f1fcdc0d9d06dae477ccf60c9e4871c539b74361e4f27c6ea163fad4c29bf98524fa87e6eac087a1da44e416c6af1b7ca41901eaa6984a314b1b9fedb2f93e4f434d6782841ff3abc57389bbcee23)))))
(br 146
(pk 0 0 0x0)
(br 137
(br 151
(br 160
(pk 9 26 0x431b0ee7e4396cff44112706ea83b7ff8e14ff647d1261844e8976f2ff04e24de95e20d11b7f29e4af5c0893c99ce5b89f1f5b81fec98e9d95a29e7c115e822558c33514e184de330a351c238d6762aff687924684caf1bd18b58f2d6fe9fbbd2aba78eb127e111bd75c6c30a901ebf1562bc30da7e6609c9abff9f9088c573f4d49ff7c79e49b2dcba18d5594d7e8627dc13f94fd6f10fde95e5843b3f13817dac06876187e2d4ac1f3cc78bb00ffdbcf2c98ad369927bd36b43a2513e18767924add45b0db2c63461e76b27d8b45b90c988a6b7e3cacb1c4f477f1d296534e95a6c7fba62df0c2563afcb70ebfed2d13c9d686b39c1f177ce5f4a8a79630fa50e93d13d38637a57944c495ef75fbd0ab504e4d05fb4c8debbd7cde794e4b8af3d7b91f1b694a9ff947bcff4fca2c2eb80c3463934b675914537f07)
(br 115
(br 180
(pk 7 26 0x4302b2d0d05635bb2643294909a7bb12cc9b746bc16dca710f43098f65b3f611759e5df879490748dbcd42755987856de2ce098785a21b7f236ba7bda8a1fa7efbca1335a8bb44ffc779ca2fd927b71caffcae4f0d8a372b49ad6eaea6a82bf2bbdc0780fc81c7497120197944926c834559ae77c336e0bba17796efcb9d445e4ecd96ca2e966864c24d9df)
(br 190
(pk 7 25 0xaf294625941290d97cf30984d0b9c2b5822ffc125e071d7d00f0d00c12d6869b0c65d30f0a95afc0d82dd24c8942073ff1d8d107d3d6e488491af2826b06ae8f2d6159fa2038eb0375afabf1bd434d9aedd41b506b9126fa53069777c0e934d4add68cceb5feef65c89234482a686572490d22ba3fc76543a9e2e9231a24123a5ddf038bff4b7b3)
(pk 9 29 0x11e825706b3b9c92529b639b706c28be7e47552f8a366ec52bde59a080e5653029cacad9137de329d88d9765695ca62f05872797d1a48a491d2a2223ddf22531b70a654b822f31e67e23c6dd8cb12abff3b13a48f6e071227ef2148fa106dff94e37a9527b5eaa57ae966125d0da7e46a2b41f17db2dd7ec03c6998ac59cf43b2a050928b672c8d578b300e88689eb794d2a29ce9442922249fedf1ec22dc141a652e93f7c0b66b56dea58bb101e829a8c4b2fabf36a8ccb09954d89eae53254cc7caba053def3dd44bb0394c7add0d8e869dba5594f3125fb24689455c1297375967e7792b0ad9034f98895e9121d23664f048442935e6658155d24125d519a825b22bc7f852e92a6f596799992a4f6561024f40532977be549fa7cf4af9a78039fee8ca0e59a6caedbc85634a0d7ec9e531e93e12f9a54ba0a361981aba47c280f26d251eb3298ff4f4fc7689327e0a077b8c4ba03c7fd9efc3)))
(pk 9 28 0x1568c88f6181a4edd61e4fb1c0d1b5189e8e13a4574ca1753cfd9fb1e9f6b101eba072583d112393c6d0c9c3bcac884b1b09cb73b80c36263b0cce453bd1e898e27a4526d429d3c47f2a7db0f728e123ec3cc7ee57d508344466651ebfc11d744c9e8c860d4893ec7cb176a3ce2461f6e469232a0d1760fc53a547b4413e32ab39baa5049775e2946cfa41fef9927c91cb14f6a5af390fb7d30e648446baeb9c914961036fe7311e25d536e3ac3e549ed248df8f58ea33ad24d5ef3489d221a0893d7a43f18924365d7896ce03b4bc8d91a5093228e9574e587793aea9413b4a4cc84e48c33ec749f33bfc395545a79c4913a8c972bc1a3a07edc437fb0d9b7c9b04536599752daa99d967fe77247e87f852781922110712223d732c32ad18ab976a2e93f79fc4f3fa49444c6dbf3449738b34f03bfbb709e592edf521fe0293e1d12ebae4b90e27051792c490e5bbcb2ebaef9e9ef12d89cb775cbb69798776e3a79d986ca4efe76ffb846a4e91e81b1ecb045368a127492ecc87473f)))
(br 163
(br 115
(br 121
(pk 8 27 0x1ce610eb76d118618c7a236393ccc77780f2caa8e21f7d8cab2d98f0f92258c1c7be5f9d8e6bff63a83efa72ea3badc2a603c531d61e07211da43bf4db6448ebc57a0fcd9451c723a2f87ce5c720ca1f3668b6064f73623ae08663f64fce86a1064edaa29b1ced4da0fbf7de48842a64b8426e63abc5e823fdec7748557b65fefc93289cea2d282c73b7bfdcc3c72a23ac1de507d8e6b648f71e133af75265f6e511d2fcdca2f6950a5ee0e28509386ced7b9e6867588e6e9a86fce6182aacca95515d)
(pk 9 33 0x50a7eedc39652b94c8a9b00fa22a86445033ce75a5b47d99cff301e18c4b9b9b40e22fd1a444751edf0c6657d1b1fbc7b51c829a9ff6aa75b7c74db363ea9b7d8e5bdec55619a2289d6fdd2063fcaf12fb98e4b323ea6cb9f897dd01e29818f3aadff711f3f03b7d96d24bdf8a64fc8b66420467ec7109ec5bf9c6e0ca689b7d6bc6447b8b7a28892e39639da211b8531113719aaad7e275195ca56b040ce2974110a62eecdc54afcce073cdc4ae87c72bda5b725c9c826e2f01e01e363a39065ee0bb048fc71b6110b2c573373e71e7b299f98e2bd1eab665d1c94b2cf6ff2846df1c38fc75c555974a5967ed9fd12844c72035fb75c5e31d47d964dc7a89c432aac43226e9743cd4db2525ba6f7c228880cba216fe28692fa9932b8a7557e13915563a4fc32451efbc279629e2555fe291edda23d9dffb6e8e80f2bb88e55586d449c75aaa7fbe20a87e67eedd95d3f5dfbe42de3b1e5ed472229ac3c22b26fa616fb2d363947a6d52d5ce9b6fbfc52accf6fde48a3372db8c3))
(pk 9 30 0xff0db1469b8a466bcb2cf286ba0916ba1c3889d139dcaa6cbaee25d768ffc70b7433cd52ed10d8caf273d517d1cf0a63032f6931df49e71cf22ef7e281b431cd359647738658edf692a933a63f11ed72e5aa6f780c0c9cc8ad55b6f08a52fb2c0ca2c385b865a554f69bb018e6e777638870cb2c8a451f51bc89f8be6b5785b64fc449fa5c9fbd81dd69fe5d4372e5f4c94c8e7f13f2ed187e509954cb2b094d77ecbae2bf72bb66c47c739b5097ccb9deff2476c999b13b5ce3bf2e87729ce48cfd46db3b5cb81d04be87e24ff1cc238cd9fe873a6b31cef55558ee9f8dc9ff93d9852b8a29f5d87acc84213ba69da959ecbf08a8917c93639c8a0aab2e9c84c9f9ca74dbb2d4426ba59c13ee1e59bffc8748f9f91e1c215384f9c2179c521c87f2224def90e7b2ed521fae0dd067e08b6e56b974a88b44f65d13b7c269b55cfc426c507fe3e44584513a9675dda3148487653d97c27a2088980675da28bb5fc2ee1ed4269f9fcbbf4a25b8993f83e76cdbba9))
(br 116
(pk 6 28 0x9e77a793ec761ebaf20772a1cae3ad7e929bc2454c92442297f3b45dbf044e6e75a9ceee2eb159419)
(br 186
(pk 7 27 0x65127493d07d8e0caa93795561ba98079e525de96e96df6fcb321254a603065ce794fce62494c4539d9a6c6ecb7982411e7edc0961ed6db9b7ad4d7be39fb7136f97f3f36efaf24321adf87822b73b8dc198f2fc8bc4874486497b88594ec9722575189ced)
(br 171
(br 105
(pk 5 22 0x1b914f327ff45e6b27b1cf74d5d791af488a42edc61aa76df3d9fdde0cb6c969b)
(br 115
(br 98
(pk 9 28 0x374b67159fee5cee9b12f1f7e87dba6b3dc326cd76dc75a98af5d0e544248e0a53490d38508c65ad2a8b69503edcc0f6b663db680c93e6a4aa89c8dce71b9767e079587d136a5e27e5ffd3758fc972792b36eaf865f8334237a5f838bd66b22984565f3fccbcd45bd3eb34aa496bba17c392e1649b76e665dbb6af614e0ee78d2b85bb2c47f8f7636e80d540e4f2e965879b74d8a1f578af1661f83e4d886415e22b3b18db82bfc72c3d55ac7f8b2eedbcba24a38c565bf9df47fcfc87e0fa6c1916fbf1af74e16fe92cdba4947a6c5f5b79f4e4babfc712b32cdd04dbcd56624b59ec1934efa3e2cc7f9077a4b75f4b20cc3b535c0ebed09555b6f51793bb1c34e9aafcdbb28dbc5d9ae965a7eef3dbc9a4b543d08f3fa7a51799a54d29e920c846a499bbc7b574c3fcd53e8f7b7ef8bf77692ad996f530e2b4565b8731b362cd258e536521)
(pk 9 28 0x5e664f2bc50bb9357929d34f69ba21266d96033590f19f0f2eb945f64bfc8fd9a0f9a7e9f5ca9ab30c91c674d992938e09e7ef1f7bdb78e48ea53e93626c48b7a3a489366fa6dc192d5ec7ff3954f7878dbbdd77bc733cc722216e5380336eb72eb2c27dc536b051ad37ba6d30f951ddec9b0c8f63fd3f1c96d7ff44afdcbbe7bcf31cc78f6e727cba4534acab99f4e64396a92c71201c7c454d298644a88fb81bc7cb0930cd60c80e3c08e94783229ca8ccdaf776f44bf1ef4f99f87faead57e09771fe924d0672b1f5f91b2c5bacbf706c241c127ee5566cb862f9e68773abc7fa7807ae13fca64a9994e4fa25ff90e56707c4f1669f0c190e5dc53067c8de3d845ae3a3d34b798f7e87be1ca549e02d8bcb2f4d45b980f18b24eb6e8ebbf49057db30498f08d9a9832aac434977832d731db72ff6f0e66d356fb298efab313cefbf4ac7839132da6a23996479acac32c8e925d29acd1e27f60d8d60c89384b306564d2bf4d48e6527ef89287e590649e6e126fcb29b55f27797436617721))
(pk 7 26 0x6e4219b4a286c43cb24b9a7c97aef44ad52a0cc9cd4214f14f5f2b3f62187e10f9bb18554e41b885de89f7027679f10f3ec72772292c1536f9b28b78a70c869ef2f09168a4b0f4d06473)))
(pk 9 29 0x10eed09afcbfd24f1884d8555946b3a21bf7966225bb2dd94ffb573b17e760a03c8e867b120cc223fc6c1152c29f9fc3b2643239feb18ec7084f161c3b9b7780e56f8287452a372584a7eef4dfd1f329e94d8c496ef2de9513abc866943299d33b7b7708f1e71f3b1cc5a1de58930e5294a65361d89b4cfc87aa83e08bf89b266dfeb7ddea734c728dda1134b1c1492b2959dc0a2fc28b2dba5636ff688ed4f349baab712fecc8f1b423f31e8e3f12770f40ab7a8deea128e1ca379b2df67e35998da09dbbbf3ba563d25c2462f77159be8cd47de96ed4a59a3c38fd66d637aeb5e3094ac8fbb9c68c2707da584a27cdacdbaddb1c2615debf677c50123d27460a6ddec7b0513ef9d8f695afc07964267f8d710764f2c93476f935ae6c1116435cddbcf658cdde9dd127accaf6284f36ecb2ec9fec3ba36e8b784fb9fdbe2dff40ee0bb5dc3b9b189ed5c263e9eb7c6e312789d8a762f676f7eff20ec7b959657e4f3a52bb15aab3b50c6cf7a2725b5c7684dee2bb58f48e1567446e4f18b74fe7b7d519ba74d7e4e13ef8feb303c3d3df7f93cbb8762777bff06d5e08e292d0cd7655d))))))
(br 110
(br 151
(br 161
(pk 9 25 0xa226139090fbd35cb2439cf19139e19af769658e5e879caa2708b04f048790c21ef66477b1a98c7fa0cfd1c8d2ac3e9d0d322cfda5f10f13f3f658d97f3940f78df466aa6747915bff9dd24277ba651e6722aa92ea2f0ade2f44bbdd330ca682e9945664ce59ae6dca5464b28fe5c3bd5098b469cb9a68ac73a66f1438eaa2d2af5c258846f38452b1f8b5d720ff2907c0f238c7efe2c4647fc68be72cd0ec643a1aac7c5d365427fbad5573a3e35c6f8c8b4168e8f4d6644f795117bffbc2b182de45e9abd2917aef713a1cbabe23470a3ef2cb47c302f3e8e7f90f55ffd2427938250f4bbb588d0be84faff514fd0e83ececfa691cba13ef2ce2d693ae093f2eb6e7bef8f593975349f10c313c5ea296250bff3adf53596d2872a16925969f91cd93dda647dfb50ccf3cd111fc2215aebe850e9d24295d07cd3965d02a388f9f284530a4202b58b5b711ba77df71c384be7f870a485e0a4f67124b4a27fef3ca17fb8b3b)
(br 112
(pk 7 24 0x2e88e151af22f3e615ef214ba21e0552c32c8d3474d2286f9f89ea2e5d422d1bccf87e3e72b9c59d709cf4a765bb4570bb311469a3e385b9d969fa64dab323f864fa8c5e385e16384a890e092e448647de49c421a67ccfbb59c438b59faa671145f7647b1dce9b0b3394a761f34f51299b7791749dfd040d41aa7ff2879551f8ce827627b3c5e434b77)
(br 98
(br 217
(pk 7 30 0x10cde97c9e15fe169f8e17396efd965b4a12acc0669eba44eb9782d3e25c1c4b617c86d7f923e6890ce73dfa4fca6299c7e43f24b1f4c531629a5cb7762593facc0e4f80d5e10a468c41212b94d47bb19c87443457baee547de5f45efdbbd59a881ddd8f519069bced)
(pk 9 25 0x769ff463e1d9c8f7f95e769e91ecf2587a4205f19f3913c88f13d12f9ebae912bc975d0ec177c5d4f0f4bca2ef49947950ecee063fc7fd11bd21e3eeb95e777d4f9d7037e9fe07528d344ba213b44eb713213bbbe66b4161e8fc3288523fcaeec7ff38b4b76594640bcb8166496e73b45e41f47c3b38ee076dca112667ae03afb7caf8d107dfe63d178caf16ff67e4e8265c9f25cff1bd2a4b278bd225d19e7e415f4384eae15e1a84feffec7db31d7a6dc339def8eee1ead9944474d9dc42db06c39a3fccf728bc7a70fd29b99c275ea8badb86ff27687aaf14a296852adf73b94ba679389e1458924f1dc7a43239b6ee93e45dfa238af8f9f93247cfd0fb393f794b9e53f5624b94a5327cde9e945e270720f92c6f78555b94dbb6d5532fa9f97a0deec676d89d36e5c0e4daf6693f7de707b1a52a549e569ca99168afdb31ea8ec9f4ac1f73a68b1cbd547d8e2d509977a567c6f2bc1736cfb45e497d7391faffb))
(pk 9 24 0x28b20b0c172a7fe238bf3b5ee7a952491e18344eba5f84e1aa7235ffd3c0954efe379f52c5d411bd3e3fde41c4b2e83b0adffe3e67fbb468de90e07a17286f5fc13cda1d2483f3f12cce2ef764916f3f368925e43ca89fe8ff7d4d5878d6ce9fa1f2c1fda1a4ea20e4f2e8bc152a9fcc9f4cb67c1cb446685f57ccb07bf44283eeec0e4f0959ccb5d3b10d3d2276bdda406535090c9e0e271e828b1e7c301e0ad237bdd1be4cc2f0575a22bfd366792c972f4d6cb528ffdf7387f7d65c3234aa46b4c4292cb61f0e35e1589fdd9da519f8f4b32709fc94492aa4db5b1c5a43e1e554f2f8f3452af743ec3c9b9fc8987a7e8eba4121d3d856273eaead5e442eed66b713efa35aeaccb7bc8858e13a3c645b96f6dcd1ac6b2deae7d6709cd6cf26ddcb73b10e884af74aca736e6765813a64437c104a091544830e28aebb9b71dfb136d971255c835893891f7b5232421e94345beb5769f4278722f7609e0cd1ef22479f86892861253987adcf75f1fe4a9b4eb7ec2529ca7443df30e36e8b2e3158e3f9f884f24e4acb737acb2bc28ff26c8f07d6ecee27ef95e7fe78f))))
(br 161
(br 115
(pk 7 25 0x69f201e6941574f11fc23846b8f89f344fcf8e9c9c197cfe93e0af701abd2a4a99bca685b74495703849f9a79deb159f3b501e27d989fbeec40b0cec4497e4f6e8647857564fa5727211f5249f8320bf7959f4d28a64acafb12564e7bb3c5382a5c07d27bbeb6e7d379a41929f2c0c84bb81424429f80f07d1f33c6f7d77b8e5e794d2793e0a9fd1)
(br 127
(pk 7 21 0x7f269c671b717a4db1d327396b4d1dfa71fd31b70817aec77d0e7ff8e9acb3e04f8ee9a7e5d4d78534e5947d6afa8e5974d1f01e311bd2b3bbeb744ef2cb15eae071fe47438172fdc6ea5cbc3ba5c8e8fc77239ff3f510c8167fa648e72fa8f8ba9e9f8d3eb84f47453ee588d05729cb4e3aa8b39f11c17d747d556abf6b21)
(pk 9 32 0xfabacb3fcae6785716f207478b4fee9c7fc675f3fcdba12631ffca7b427f09166b5efae747d32724d0bb57ac8d245171c91eb9b6cfa3eeb887a1b64cf884876605acba88b1cbd6cf1565d48d50af0cd2e9b88dce4414326d21c9c63f2f4165a73f90c39aaf5bccc85f3f05fb872d93787926644140e6f3ae57b334f84379c221245b6a26703c30eb9bf4bbd2f4dbad44203d0dfe3490f47e0bb0fafaf1fecf0849137978b47dac2449e97515933d0d9f7d4fdce2d5aa1faabaec719bd66b1bfff81615376f29f884ba2f2784f66914905d7f9c4eb4f659b495a29fde45ae74cbe9cbaef5b1c926b1bd0fefccb3dcde18f491fad4cf35a9a48bf8856728fafd2b4b9224b1bd4c6beb4ae17cfcbd3ddbb0c87443599c72072f6452b4d2b92d453e1152eaaba2e99a6ec393de453c87e4952593d24862bd3c5e0785f86436937924d25e5d27772649a5d790527b88b1fe57df05cfc17eb0e63e270aeb2e22141fac747)))
(br 166
(br 154
(pk 8 23 0xda5257ee83e0930c7ff5c17ee6e26d1974928723a48657dd31cd3b66f0baaef62cee474d9efa504e9b2c8fd790fd087791479c84b9bab8287c1f128aa9b95bae1bab8dfd69427f91d373f3cf7b0c9d7165b6392ba1f8dfa58eaac63091db16693791c5a82c72ca3d7e1be3275e8f7c4915f4851dcec2bee84aa340fbe63b3a66dfa489e7d1a323b5fb2c373782924bc0557239ed9f2c83241f0d24bd6a31d8bfbb)
(br 112
(pk 7 19 0x136fe5f1b75727b88f619b765a1d8e16ffe0cd1ff736587a842f88d2ba2bc10b75b54672879428fc27af06323fd295d6ed42be139753656997d6859dafeee43e91557851f1bc395e89d9695bbb169785e1ebad17a95dd9dbd71daeec8427108bca52f8585)
(br 105
(pk 8 32 0x84341c834590fd1c882d228a37411333ad47247728cced437ed650fbd816f6ba035ed96475aa8cbcdb6fa7872674dcfc43f0cbf6cb2e9edbe82d60366bf85f9b1e1cdf8f69f89f0cf68459a2c7233777f41786939b68676ad54617443ea2cd61e76aa8ce3e3dc5e48bf9b707c45fa2cdd139b755e57ff47a3e826f0ba318fd95aaa866d6e8354458f51f5fa3cba4ff73e704f7d79f67e0190644db964d7b3f65f7cfae1bcba037681a864e0def765c897bb81a91109ff8e2785)
(pk 9 27 0x1a92c71ac6f407cbe1624a3f733fb60f94d8e0a1245a7eaa8f8de9bf30ed34b48e1d9efa4ed08eaafe72b13a68aef7f3d2287363ba85fc3d4795de791cfe12a3d369af3cad28b48e7f4896eeec4e17ef0de9b1cd291e6dd224dc3056b68814840d108c65128c3509b70c61641f33294e1042f997e31835369626d3fc7bcf23c9d965284a770b777f474d8fbe2f75c5d0ce32c7278a5faa33b447776768f6ff2e8e5af42d966a54d9da342b8534cff4ca350fb6d249b1b72be3834a5eb5f07df34ff6c591e8cef90d98dd38bdb98635566dd220cb1ddcfabe2340a922cdb8cbea6c77d791c728f9da8f7f2323906a4536473bcd13c7a7cc28bcff5bb3db7c37d097df4edeb9193f90c6f3b7ae23cd26fa505af89ec78705979198f82d8f224d9f85e0cbb98e91e533e91490bc92c70db53cf3b50d36893))))
(br 121
(br 171
(pk 8 30 0x17ee67f4d39ad3da5c0e86825f0c9b4625d27c4a867dc717b43e072ea07cda03cff2b1b96a7f179bc710b4ac32eb858a07cce27ba6ea0f99946965306f0cc792b3fb0f433d8bc2c49f40f8de24454795e311ca18dfeb27e874428785fe944d360d3fcd0718f96c61128d512e9e19a26ff0944de28f1355071ffce12eff2f3ac7f81ce13fa188a5a8b1ef89cef5d09c4d6be285ebdce07c17ee3d3e72f4382cbe4fafa475cbd1b8bde76592cf7f321d11709eea643333de07c977d09134f0ffd23844caf7d49)
(pk 9 23 0x2b8de1b863cf832dcc37f71fe333fae85d393fbff1c61bc245115fd5a2ba3ed63b25891f9a1a712855dee33c3b2cfea50ad26517fe7088fd162914be13896e606cd09865c45f71cb04bf819069146f62b1d343384e283ed60dfc463db218ba31be6c54a8e4aad2ccf06832b515c4fd2a955c496a563a35af0de8a6beb86e47b5e16034ad52191f0d271dad927cf5a2924573b0de7fe5e7f6a59349e2f3904a1bfc7f9985e9aeb89fe90c1a3b0975dec27abd10ffe8b5a9c7bff93dd690e8a0f90dfb1da9216cb7f34f4e13f3c49514d179f3d2ad1adc6ab349c94472bf3acd68f50fc4faf13dee378bc0f19f371cfac37da850f6bf147f3c6f77f692f4afc874456a790d5d46271bd01b5e0c8e449427d2b943cec8d2dc96dcc37f7298edd76bc2462031bc7f3db734f83304271ecf7277f273d9da0371862bbdf5e512bbff32d8fd8a13a5c7bdd3dc59bbe7944ff34f73b389e836e50f37432b9ff48972f059efae1a19bdc9e4f8ed44ae2f7147e316181a27e2fb8997c164f3b7ae53097c4f66ddf4c7e03cde65925fc37858e7d67b834dbb736ea8dd718964964f89e19aac27e2a3ed6066d4f716f867b2793efb440d064bc9b179ececf712cf07))
(br 105
(pk 6 24 0x1fe5d22cd6d942d2bd41069fdb992cd242617ed445e22a6d55ecfa2d97340ca541431cfca3f7037d6259a5fd44194113631bd9a4bdee6765a3d1f4fcdf22390e16b27f8e7ad9ebf)
(pk 9 34 0x3dc972e97a86212a968592c191bc5c8974aa5e239305c6b5e550a4883afc91a111e33eb11dfe0b465bec7997d03455f5a32fa2e1c6beaed82c5326be20f8b465ceaa143f7cbe476bdac7ac366c01a8cdba1acf4bd62f27bf64ca6c1afa47b523f052c97ad7e2f5c179ec35fb01e4f2597a0abf6c843e4b2f44265e8c1a7f58e45e1137ff33a3e396451f5533bd82dfecb3b4c5db2b9159b2271ccd00df5b4f5c727685e91a333afcae378904cfa86265daabf168ff32e4722cd31cc54f2582afd229a2df58fedf58af3d2eb6dbe953dbb47f90ec72bdedeb3b4259e3d79f62f76551324e32d7d710ef5829fc4c26a516a37ae671c9be0827f67e3b1b604ec7ed29943a99da4f5a90930cea625352f82d9e9b287ae48fb8a6fe298bd0fa6db6677b9fdb2920217b893b41f2bbf6aa16db294fe1d95f3ea6c561e3791426121fc8446f4e2524192b869a7d68c9982fb382a6c57b3d241943ec3c8ac533e9127b0f4ded94a7f2b7b346f465eb8f166a621b1e44347682c3c8af5a329a37d1))))))
(br 122
(br 121
(pk 8 24 0x5e17a78b9c273f14b9f23f9635c79c655572f9453f673cede4ac6f1327fa4cf068632ecd25e72719a6dae9f358c9c2f553cd1e269ac3e844b35b2e0db6dc5b784eba795da7ecb32dee9fb6f2ea3e3e2643a9508e2ffe70c6718e4cc513af2569ad35968a4911e2d3f2f84a3e65d92e73ccc9067ce6b27f11195af185a93641796087f3a2a69e59cc92651cf925fcdb325fe1bc53a3e0e3fd479cdc7086f5740726739c6af0e48a3fb5f101c87f35127114733412a2747bc33cd6a3a27658def9f9768748f67c5f266ef994ac57ec2727919459e2f88d74695fb0f4f358ba468fa841ac901b0fc8e9b7719e788c5492f3b)
(br 151
(pk 9 25 0x3d599ce2d2adb1e459247f235971fec68f9ffcebf2309b38751f9a73fec4b09a3b6d352253cfce74d6d94a672fe484cd3cf545f05f39e74269df1248e5382aa97db2cb0142353d222cea8554be92df6581db79ff1e2aa9365be4fc992d1e5d2f81d96862452b7d1ecb03bc9fd3f33107c47551e13eaf92af3836153f0ff47b9ccc86bb47c873f0514c47e47f86b589f91a380a46ff0e2ea885d2df44249e82c929c35a89eff4177a47a491823d36327e7a1b27e86759ae5380c3607ba71fe406312ed2a53a85b4b442428db95db98480f29b2504cf6639c2658a548737a758244d453cffd9e2b95e05f267c7c2ee90d14414e119b252c46f4364f33fec27c30710fcd1805ac48c3695519651f3a132980f6e94e1bd124fe0f978474fc3a2d9614a21a6bd745d9a64a9f713f2f7eca76ea1975ee5793c36950be3e0907324c5e43339f497f420bf241f3fe1c6b19bbd952d63e9a0dcfca14fcbc8c4f0290c8d24475d47d3f8f213b084263ad5d0b2b8de5303d186cb09ef8e12aee679c9509b71d28ca89e9657842a70486bb41091e4afba5b093b45e74d7ca8f8cdbec3c8ad7b2d450fab)
(br 111
(pk 8 24 0x11b6c72122f3fd7e0d11e849ab3e479f9b2c919b5611c7c842cb49748e31a14fcff11cd0ed132c1c1189f97c842262126231997f9c1bd21aaceb2bc130cf7a209d0a88748c9c2bf4a8a78becbd7833575d39c33f38cca6c6f77ec246250d10a2c7cfd6bc82f09cb1da4d3f1fee7b190def44265a19b5e9fa8a934c27512e84e46fd8edcb7bcd0bf3f1f3ce29d9ca9fafc5a7fb247242f29b17ba7e1d109b9424e50ae849d8273a1a4feb4e23e76be059d13b39ce5f72b5b5eaa2ffc8508e6a07618bdb0599c7867e6887907ac68f964be39292390934f6d0b5e3b5ac16f21a290b6bd0d96f24e3311c281dfc0d19e8ce5793f94aa8cc5b56239100726d59ac624b512782a7e12a652f76db9cfecf)
(pk 8 21 0x269a6fbdd348a95aaf11663ec91c5ac729b1e3f8986f76b2c4ea43da3358c8acb6bcdaaa6b9113eac87356e334a4840a1b06fee0bc4af8a433d3a2cb17be653598de2eb5b145d0a9f8dce28b7e7172a6b9f2dc44f9a6916e573a541614e29aa6cfc5737a887534430c2d1c76f21051bce28aba764d33e4354738b4ed0e0aaa16a25d710bcdea4e70bf8886449f9066b3ce216e72b95a43b3c746b489648456d50f0b242ecdad49ce86b196f2e94939a50c569d032cb8733caeffe6f148a78cff6c8e460d))))
(br 118
(br 125
(pk 6 23 0x2e84dba7bd111c0f0d3fcf48fc68bb8a6b6587615bfe40a3b3fc661b2e90bd6109154596a1436fbd6525e890d671aeede0b8f14c104feb15eccf0de9695)
(br 160
(pk 7 20 0x9657bcc163a6c42aad6a29caf4d1bc195aa9bdc36f59be6d836efc4573792c77531988737eb11c4c3d0cd5629c369220fbb89092422bbb849ff9c26e26bba6e540d61b8b2dfef1e2671dccf71d91c196dcdcf1fc99e4b069ede9896a7442bc38f5d7a65dbe6b51988ff3eb3cfff6589a58b5e6ddbe5395ee31d)
(br 115
(br 151
(pk 8 29 0x5316f369194e691209f3c1d236eb4fb97e538f0eac87f86c2b3cf72bdba590d81875426f431f4a5b25cdaa118bdc3617f61d4f9ff81427e8df0ad7b0f35a85963d08e3c77c816889729b4a89a448fa146dba4f8ec308ac49ae8f36e86030d08c0b443194e43125fe1eec5ba6b9b71096574fadf47a19e4ed185b9c2124f4bc975de84a0379e8f94e317d0daab3cd1016c86f3ee299d5193e2990834b223570c5f30a70a29d76899e4ba8da4241b04047de834bc499e699480d878462cdba3d0d0486ba57b3)
(pk 9 33 0x29a89ae4b8345e7ec18bac2b746de6f448a0661f05ae84ded0e72e3bdc0506fd3fcd6456def72f08727c842241d3cf2ddf31ce7c7afd974f64d47490d34c03e42b797d35daf094d343c7a1b4bb11892e952cd9a8c9a1a109b8f33e66f44cf0d38f5d4d42182f973a1f47cce38593466c59a894c2a6a6a0d43efd99e7bb539cbc29909a63fe6d0e6797544144821b19983a166f8a921caffe5ec701a1a0a88569a6cb63fd1d3585a89b829746ff2336dee7697bf112c4af237492e14d758dba7b8bcf73bdac519213a29f934bde6a7ed6410f7a24b335c522f238472fb5f09142f167ed0c872b799e6592a42ae033f44c2e6807a09bcb36941f094cf34dfa3de795e4ba352a5bd0535ba379ae9f04ed5638647c3143090dacd05a403570b215d134afe49f2ed123))
(br 165
(pk 8 24 0x759f9dbe06e4a1dfb054dda84d93c2756ec14e59a8b1c8aece48cd91ed964a481a1ea8c962f4cb9ecfe8ae0b4912435429b5d861ea7c31f1068caeff0921a6663a28a504192b8904d253766765bea6d87b24a4258e79452ef6c523319d2b4645bf0b3cf8b4da0a0f94b0f7ff1ca3edb239fe1d5d867e5f591669e49b136d90fc69a3458760a3e7fa8fc93643c34f295296920f9c9febf4dcd1cbe7ff8b3be2299b1cbbe211d96457ef1deb8c8a4e72f2851c66df2588f0e24c30be68478c857911c73c44591230064605e913a2cb77cc87fb3ff7a7a4877ef58a6ae3d6363d1311c2f919f0a5717cd814cc1b17868f7916d85e36b32385ebd74ebf259dee1e232b890a7690b916f9ffd92f282df3a4b2b8538615acbae3)
(pk 9 32 0x1b69b7d7734c3f8bddd9c2c6b57050a2aaf6d043417227b05518bcf74dbb948b24debf2364166f432302447f51d447427559edf52b05db22b5a816f73fd6a5933f9fed23a8cba332584b0f05e374e869e7dcb729c665bf6c520d7918a8b14e992d1e7bfa33dac880ddbffe2cdf9ee23822e8c600c5fb99c4da4e98631c20a7bf24722b4158dffc668fbead57ea3860b5d87fab10bc6f3dbde98b7b9b0ad03ea2261651509d915f81908f5ec8fbb2d1f1343be9ec376597afdd3f92e8fdc88bcb78ab1bcff43afd2c3a3185e3fab48c235d839f71d821e66fddce8765a54ba7b25be89a0a8c3181abf694a92cec31428ffb99bb818c8cd63717b3f88dddb3594e8f4acbb19ad546791d179ed04963328b672ee6791f6f01a3b9d690c88c2dee21edb137ff08fa3e4e4a30b135fbffa6d04ef0fc918f88bb78eefa679741a21effe47959f5760658a3a8667afc1a4f8f491373d975ed9a1fe6c4c46678fef699c8ee719e3924e3)))))
(br 114
(br 115
(pk 9 29 0x8613d5e461a6089c2d3d8ea3431eae9f4bf1ffa4279a4b9b74323086d40eaea106bd69b00e42311496f826dd428623dbdce7fe31296934bfcd90c5a4d67fc782dd30866d98ff0848ed42113e39ee10bc93b0f27d4c5d4113c8fd67f686b8c085fe47c58a0849df49f1fe465d7112139ba57ad4b210839b7413cae80d0c8d9f2f92e6b84a841a314d8d8860d71966599390b8a0942256a3b50dc4c423f1966b2c53a2b803fdd8e9ea14d9bc123d67af3c62f7019744e36ff5fcc25c6b31c642c57131d195f8e52b1eee338fc6f0da198acc72137358d2b2dea10d8de03cbe1bd213dc424f29f943649a635fe1def48c0bf21091fd0a0a70c531ebe85776e33b54611938346f679661d09efff234a7b2eb1a689e971fe0a668646dd08c9d429b0c8423ab76570973a3c5afa6e7d3e83485c4ed4d7b)
(br 112
(pk 6 18 0x5710b3b44f1d6687e5e350b9cd7f76054b3ca8442b3776e20d1cb4fa539d4ce746534720d1bc11364b71c888c19)
(br 125
(pk 7 24 0x1ab3569e8d61ec971628845b259f2bc0ea161ee205b33d8154ced2cf5d1e1089938577b2789d369916b0f5d05a5a8c030863ca63792d420f326d7b57664e2b7ea6dc64cb0f139ece3825089b75879ac8e46bdb24729b71628a7d75a9fe1a6add76785d7f89)
(br 180
(pk 6 15 0x464bee312f26923599ec0e7219160309416de3b6fcd91564b4323a8ccfe21c9daf0becd)
(br 151
(pk 5 20 0x2fa84ffb54125c89323848cced1bc1a6c96b192eb56231a57e8fe70a27cd)
(pk 9 28 0xcac9b8878ad5e13ffc8632e8190c57d77b817c9b6db80f67f481cda0d4b2781d666dc9f1eb0f2c8dc0799736834ebc26f38d18d5f5c26295af51f5dee7fc6614a83e69f9199fd7cad17d1c6bdbd1e39e231424ff94acbdb9b0de463ae1bd0bdb2b5b783203e2959b56acfaab1564701e154842ae15c854212c8c1bc79c0b1da2627c6a167f4905b2aac6255233ff5c0e8f19bcb2c76a962b56b38c84da962f5c46119da2c0f320909f3b562359846154c11f12982b3c26068a513dd779a389a0fafca4ce9b72e279ca3c252a842d273b60bff3ebbb4527b7fe253786680bebcdacd87a3c667f88c0d826a1e87a58349a5d0d99c8418f2f49ed1e09a4667dbd2c3cdab551b5e0d7f0fe212f7dceb3fd633745f6ac758a82b3db1bd643a0c8de6ba317caf6de7bc78eac626a49fe43e61a4b0c60a7fc5b5eb193c2f9ccd14a1ff16be8d375e6c927a6aaf5d46250344c59fe42b5aa5682b19b69fa58794a3c0d2fa69afcb5e6bcc479d19fe0f8d3d7e702c34fe9b29cdab55199f17859f4cc89ce23acd46913120f03bc9fd37e821489ed495d42073f8de1ac99feb18c40e82f75fa853213d7796288dc4cfc7))))))
(br 102
(br 160
(pk 9 23 0xf5bba893ec6ffef4c4247793ce39ff98fcae7145ddb6d606bc96496a2e33c9dce37a525d560de0d55638fcc1f6bc927b6ac0cb5b6dfb50abcaaccb09a9de5ddb62394e6ddc61326d185b32d1acf91d8ef226519b9250a0ffac27e316e262ec0edb4d8320378dee50d10dd786f06b1ca4a710a691c92f613d4fab8f84705c695a4b8c41a3dd0b6e13d786fab27f5c52720923ca721c1923ff68b472f58e3c91c6067efc83ad4397cbfff5aa13c93ac68f7b8b2f6136ee079c657070f3f20d83f441c83b9d5e4c85b6c1929cf62c736ee09ddd24cbf591fca4c0d085c7ab1151ad5ad462030921d3cc97b13ddfae516ac196d9ec8f46a49ebe5137ff9b0c791b63b9c473561a4ef73b8de01e3ca6d5d113c32eb89e96741a7e44cdc064d891dd7467c17ac82a4038b73f5c537e23e0e1a069084274721ccd25f1)
(br 165
(br 151
(pk 8 23 0x538b0acf8cc5ff5b566747898f5f5e6c24175583723ab29b25364b4789848289fe9366b091392d23b632e174275d420e72a471c32e9f1f1e650a3be9ac667ed395d71635e390e0bb66710f05cd9928aca5248216aad0c2f912995c3465c9b49ffe02d3ca44fc8bff94c1a5b892960bca135f13a321ad27f94251b0ff8b6de6ca3e8cb6d92d5bffb58495e7406faf2c578ffe9211a3b2ce84aab20fc888f1905868261bae33648460d1792c14ce068bf58af87e7)
(pk 8 37 0x3942557365fdaaaca747b6f4694274b5c7258b591cb3c2b047cab2a305124ae4c57579f41c8f13e7160351e9226be120b9101795cfeb21ec68fbff80d13e0fb6f61e0a2cd90950a8d92262d7ccf3eb8270d1d099b126fc1986b9d8fc4871d48a8b6dbc72ffe699ac43d32450379d36c900d0c6e5bd2da0b57c49ef98488d7fb6796adeb093ec8a3e5781c7d24c7b56753651b6d7e265deb87246248e4ba16a364b568f6b3ec38eb8d9cef6bf16f4a383f2e88d0fc4b34697ae214a347520fa1a2f56525d7ac4c7443e8bc40dcb10f0589fe4e46da8794f364998c8cc9dbca4ce3910f490ff9c837ff8233647566160d5aa8dabe2be05f28360f82d1e6896c71676c23e739c34d5c311c4627d711e1c877b059add75d6591efb367388fd719))
(br 105
(pk 9 31 0x348d82acc198d86976ebb6f27a8c1b6781936db3231a83e41e372fee136f43a28879b4d35189a1f27f9034db10f1d3d2c68ee729bc37c1facc1ba483e444fae1b7ab0d34d467b2788aeff422f5d66fa961d0a75d9e2c06bb86df22c960a4e290de770513058a1aab74e6dc14d37d13f22d1f4158d7e0b3ba8c25d70d5d05835fcb23a5deab103a0b27afeb0770cb24cf222b7ffb6f12252dbd92403eef36332f90e5f46a3cff8cc4dca0a522c4fce02bae2cffa8592dbcb20b8741f9e6672fa1f8cc8a6daebeac68fbffbd62c915dc77e70ee6f67918358ee90389c66f2e52fa56403e595aa85f5466d88d9133c4e0a2337a3cba59522cceffebf0bf92ee48f3ff68e7038ebc8d78780e667ed770de45233fffd6ac26030d8bcdbd26ace9e6a2da08671f7ff7399d46450d06f69434691fb9c6659069b226eebe17c9da7d63bb3f2c19e9136eed21a1bdec9b67b94bed5bfb5cf8e791d5099cc569b2186887afc5f864d90c64b43fa48d1b1deb34b3c52fa27b18be2736496871f3901a0bb17b6230c679ad49f0fc8bcba27a59b71f3cede6dca5467d0d5ab443d637ff1c86564ba8f93d6aa39110596fed2f43188fc93db7a8d2b156032933c6e4b273bcd)
(pk 9 29 0x124433a6c8cd96f9bf65d7188bf47199e4b179ec1c191fb5d0da88cf868bc196928c3073ff41f0b73944ebb84ca2ba0c82f90a736eee575564b1b8e8320b92288b393eabc8e358fb1ee31ad14f6f773945dd361bc16c933dc64bafd4621e0d61e9b339e446670b27bf637975dfb13e9f5dc48e2b1c569b77022d8b0735e8f0a28a4a3c2dce33843d242c6e4b61faf1b54c86460a729a79f1dc0cd7b6052b92ca6037d2f4ee379ecbc47fdc2d444cd8c1cf6ff8f3c8d33f41542031632f192958d1f6bc43c25366b238f7928f11967294dbb9af0d1df9c526bc5a6c6b13b61936cf65d7395e42b093fe7384864e7f189fd73ca1819e40eda793ae190a4fe90bc0deb9976482a3e9b6bc16ee4706d49ee461c167723fceb1a88724d8e63c6dce2b0bce2b0a0c97fc80e4dc7fa521f95ce4c8b40e69a094c46c3ca524898e5ca0c97c9be78f938c9719dd1f4893eebd0fac4913fcafc6e11865b62f924fa9ecb9ba0d719eb0688d742fc333bb9b649f735643c79b951ca124a3deb21bbe948cd))))
(br 82
(pk 9 26 0x6e7d77ac8e49638633ad6317a6d423acb7d3d31d1383aed27cff19e9e5d8f3b88c5e910523c83f367a67989c9f8721017a4ed83e2f13864eba8bac5d3fd8e2157083291119dd34170ac3fdc6168c91c5d83fdd8de9dd813b8c5e0e4af5ceb9bc4fd1558728a32709ed01c59dd9d371382a32a26784975637ff23a45b7a0fb6d0e7f83336785de85ca28f77f44935643b2ce127b5ee3119dde9be998fbdd9ca05eec5e3ac9c7da3f64f1e47bb47fbc68623295964950b5813c78ff6d1fe7a2f1f684ae58709c65cff2e8ec7be6064cb372ebb4359b9e8170e2521edd8ed75fc6692f07aedf3c2743addbc63d21ddaf3de3f658bd0784feb8b492cbeec467bbfa7de568784e06f77ba1da8610a4c38e43deecf3c5f965f9c7af3bbf989178d970ef9bbb1c907d669165f9e2c2733728cb8cfd3b907c83c3b507c3bbb3493beb94219123bd736bd107dda493ad5cd04144eeec2fcb13797f50e43a95cb6c41254a87bb0b4d3b50e7747bcc4943e2f92631)
(br 98
(br 166
(br 78
(br 69
(pk 6 25 0x3b4ddb73697cd1a8f67c21e8869394cbd1c6149b163fce8e3768763a6e4de290ea526c4ef609ce33b2f26c3236ca58719832ee2348937c5d7)
(pk 9 24 0x1ba0ee50840cf0cd7ad8e3a795b8cfdab9396e3d1245d8f79688562bb0393918163b5d9d0ba4eaf3e6ed0bd213736cdb43f29feebb2ced7ac32033ca34acb26cf4e57b394dce5210856e61ff4ac5fe3aeb84ee53ded29db0c3b72b1c8ecb38c5d945f3e51a53e7963a4e5796e14cb439fea2fd945241d86f76038bdd658c29ddaebae24d1b1c41f86ed158a347a76d171883e7b6b13be79631248f5d3d8e8bfd29b77aced43ec7770354637a358eeb9dce305032a6a23b2258c9a233b41f26e7d8e7726bb47752947d70a53b0a467bb3bbdb01c87d73796edba7fbbb2c96ef3c873d718144e740cc8876eee887606b8c2d294e3873fc399a3ffe90ef09dbb643bb93476c3f8943c9a4d49084358edb269cbe9dd9d94a6ec793442f7cb046d9c70ed599c72cb23924fda1e687b4638e888c9bf30de23e27cc236dcc70a0d23dd652bbb36f89c644674d1e9fed5acc6f36e86e219ed94af63a03e58b3bb1ea6a33eb24472a2715d21939c43446c7065eb1d771dd35c71482211c23341f4da19b70f5c6cb29487773fc0aa252fac7ff10642f231d0ee29de9))
(br 60
(br 46
(pk 7 16 0x5d9d73706a4566639186eb5871d776909c49aed10b77e63bfa563bb475b7bebae525f6d807ed2cb81447af26d350e3d78d1a43769dc9bc4877135a6f6c79f5d746746919db1c9af6afef767763b69519a577147681911be676b88ec797c66e536ce58a5272f76ff)
(pk 9 27 0x35e3fdfe333b108bc2961c590f0b619d733d2dab56f59a5007eed1ad079a56ea26aca505974ec52c7c2d3920bb47fc3e33b1ced064ad291c7b7baed591cbe7fb5aec3b9db0f1a3b7cf0efe61c8b4422f2f46f693d2695dd75148b6c5e6bc50b442aad5948e91c5e0c8285bf5d70b00fdf362a35ebeecdb6de8f97467eeced0cf1f1c94a3ed1d9fe6debdf66cdd02aa9da758770cba83c5a3b4a1e6de3b575ac43edbaefa5df4a3aeed823af0ecb8778a2e9194f33fb7dd9d7d7f8c2ef8ceb02e634a4b89c4f768ec5e5920fd77616473e37d468d2a3ddd8ec848d8f8ef0f8a57f877af63f11c627ed9f632437582fd63b0ed75af0efbb46f2817360b26bafa78ab99f441f1e768f8e31e3b47c668d7add78675c3be32b0a1e3bb6f8a94e2639daec9a676391b362c8193b76f9e639da3b58f1edd27bd6bf47c5faf0dc5e8d7c4ed16f3c7a970abd7e2469c64e3f616ec4bb7194a9a76ba6bc378bed69a87df51fe2ae6f58eccfe947187671ebd194d7aca58205e9269de2852ebd1ef4acb9c48f4f6392e8f8191bbb416ceff1f59d55b66ef5fbb11aed23ced191dbf31dbab37507bd60baa8667e691c3bd78190b9b36ced46f136fbb0851e466e6d7b75fe4d13fde5c2b))
(br 66
(pk 9 27 0x10c1923544d79ec778d3bbd5b89e9714cca50a5e5f181910ee7e9b3ed65842e51cbbb1d1ea8ca565fd2bd1eb181d856ebd9e7b6d3c6f0293d0acab4421a3762435913f89c4779b1186451d8e69ba0c9787a8f2beddc38ee6d34a671a07db6877285a72eca51bd2dc6f3cf4b9e7ee63db689f0d444bee90f9f6887528cb8a6b1cee339dbd67b479a0f7d57842e27b5af20f8ffd8297f69e536e60cb6d350b6faa26d00cebe1f74759732dab8706aecc7075f92b19978e955c485194d0e5dc11cacedeb21c765da37f620b899fcc339dbd652a3d8b69a7c2b3e7b4a1f3ef5766c5287053d834db5deec82d7addb6d97268ecfbdd9dcf6f586446429dc9a72301b694213b1d4d37a43a3c5dc6bd6332fbe7447be52704f0c9e373d8f5aed52990c84210c857c32c8ed8fc4719bc213aed)
(pk 9 27 0x3f636d168795c3ed14a1d22072790886e35336e2c70e27be6149c0ad7a94343ec687b609e1d7c21055eb741e90b490faf0c874e1bb4c53b4e8db52471d89116925f2899e1cfd8fb4eef1cd8277cdd6522361e16769dc19aa58cd652b5eaadb79842068b3b8ed436bd3652976c63bf8d0fc4cf841e7247e23b2bbc24938c912789ced3a1cb31cd96ed979a1363b4edc758a32860c9f3212ba6a1c6dcba0a249d85dac5c67a6df542efcdd605a690b6c19139daf60b4de3ca2c67b1ca8cafca0d7ec71a0f434659658c7286cb61e4e378ff61fddb885223f76a3216299d963ff8baeb6241e9b7b4cb9cae29b365552286c716925ab3399904e2a59f61ebe0e789250d22ee776777c4159f23a450c9287f5e03796694a578d299741fd8320bce3e54d43c3ce57f8b4ee19b38e4be2fa682e619b95a1e3db7716c67ce45eb18b48e330cd24beeecffb62729fe579d028e36879e874869206f77447b0e414744e425de23fcc3e3f2c86492eac69a4619e29dfd))))
(br 174
(pk 8 22 0x1a76f5ceb8b0366a3cd326b6e06ebce70a3b46b3b7ae678df0c87694327124d30d2554d787292c94a2bfaeffe39770cf15cef0ca4426b02c29d76789d1e6f871c91c3247c8fbb966e7051bd8799e8cd094a6667d191994a8f339d723834b2396bd485f760a1eba9b4c3a6b1c66fd89c52169a925e2ba682f2be90c826e0cfd390936180f0ded5af5136e0a0506b4978be24a51bc19533b2a8ed509ddca672f91c7275f9e089d1e6ac733477c77d0b034bc663be20495dda873621ddc3ae19f4a53907cac95c306b94661dc8fd74dd250a48ee9e1bf1c871e4dfa43cdd9346391)
(br 182
(pk 7 24 0x38d761b564b1fe10ac5d4f7d67ccf71c336eab2c4433bb75b8d8efa53839461ae20cb73118e883f3efd8680cbd2b8de06fa519a5624f28f48f19fd1dd9e0c8e3824b11b493886c4774ac1cdb80ccf2f4aefa4e0cbd64b2ca088cff27e841d4904e930cff3a603e9716380eed092b247dccba6e2490c4e957380cbb7edb65eb8c190a21f191)
(br 171
(pk 7 23 0x332f0cc849e3aad71658e3db1c23a7f9c49b42db9b2992e337382bf9fc67fb8a6dd75238f1c9bf582d0fce32492e1a4694a9b0c66765a3c5e6f0506feb8bc17422139dfec722b67de15a8cc8c39fae2c1a1936dd74d2f8e138c3924e33897bb81e643e327d58b9e1c233adb19b2fa41623053fc8da10652b2ebd687e5)
(br 190
(br 78
(pk 8 25 0x124b22302b158eff5794a3ff6cf5fcc769b8234d1c7e334650ee541f1bca55338f6941909c194d3fc66e2ee02fee6c9f1c65e4d0bddc246f315363d5d86eaeb36392cd613b8ddd9c4a7092109c0c71a7c27231dc320e424929dba4fbc7e950e9a49785e33e775894a37918ff79ad8b88927fe5842bd05a582c723b9a0845ed8777f864c78c8a6212b83504eedd1bc9612d5b8c73a3485c424ee9b271ab3786eeced3a03484ed6bdab238ede24641ad67b43b361deecefd7)
(pk 9 32 0x740b3a798352a67845b7a529495b1e70ee0f92ca50c03e0579e749f3b718b2ba108856cbf3c4ba7c967085d3b298c88e0fb4cf8f7f82f6c83e3feddcd2d886471bb40c9ce758a237ed2aaadb4d25bb80a4f8f27c422791b695cf0e23dc6249deec739761d348eeeced46f5c1d24b68db0e0e1dd248eb31bc1a95259e6e28614edcc490a953681c193a36c3c78a7eec863aed23dc66e67711807371bcbb776a74a9c6709743bbb51187a3ad4c06fda5b2e9db8bd6153473a984246e29e0ea7bb90cba85b95068298ef3a6b15fb3b6bca56db5676b89b90c37e203071dc6f0cabc715ff4c4b08ce834b7124dc9f4a81f742177676b891fae17a4658ce35d0680cb74a857b8c2814f427b8fe61192c3273a7c9b02cece9b821871daba7385f11d2ab8d37d7023db1daee9ef58e105f5c1e0ff8c738a704aea958a294ddfecb78c926629452eef6c9b335709b67a43f990ac52bb8de9384938f5c9f1db7338c58cef7683e776d2be637bce3d1a52b1076389c71a5cff2f))
(br 116
(pk 5 21 0x4135b5e533fc927b5ce6eac415dda545df088c9f0df7474f0978ed719d621)
(br 222
(pk 7 24 0x5302a6c76af0b6588c331793c43426b4dd84a3783558ac657a1a9c9f284ee6ec5073d32841fe846ba7de709d589d21c3d3bca0cca5348c9aefc42701dc7dd865a7b1474ee0e1de72e95e95f1874336283b2e8f)
(pk 9 26 0x4115ceedb71049d270ef9e1a829a4ba8cd7437ce54375e84e6f26a5a6c4b8a6925e20a496edd1bc249bbbac824970b25843fb12e5e3797ae301aaf104eeb165be65b8defa7fbcf71b31240c4ac853e15e7a4309d5ea682e51bd2a3adb717d0a1d81ae3eec098f8ed362f0c84ecf03b9e9b9995e6d019b647cfd893a6e312483424235e678e47d3c6f0cc0c9c570c93e068e33d018de86434d372b86e196293fba38c21271bc7296138e3958e34ba0f95c6f2f4f5864bc17b8c1bdd9fb258bf889741f108324b2cb14ff4dbbb7a6f3c21769d142761993fd13ddd8dc2f4913d362138dda57867f49f1da77c6139dce32b85bf64fa0f8e3f25c783904ee72e15f325ae89537a276e89e5736e12129648e37a69b5ba0bd27536bc257ecff78d7e4b95c7f92e192f27c0ca5a3c1c4bf289f2c5ce0bfac42a329abb17907cf3a13b74740eaf02c32e918a1072fb6c9e0958c9e525f1188534196d93942964f974156ede30eca8073b3bfd47b9d97))))))))
(pk 6 19 0xa53b228c545190b34a905ab43b799d7ac7fc39220cc2dc3beb1c8e4b924e23786b1975368c93fae331dd19278bf22f61ec7a192f2b84659e2f06f5fbb))))))))))),
(br 139
(br 140
(br 171
(br 166
(br 84
(pk 9 26 0xad2be62a87e0b121407d7e03dfc096194c0603d0501f6dbe64c4f073e742188b65f0bf9ac6129376466db1cdd6cb07375b0906873761341c9492888733a1fd7cd2a4ee3b4390d14878f815972505c155a856597a664321c28445822f30fe2c22c24301e8e28110bfb04a00fdfce82e5f01a3e1b32ebf0d5fb65bafdcea2f428149b2dde29c9442070dddc6b46292fd24b060bd862df47ed268d1b1de8996fa6b4e81669453ef870eb97713cc42ef438ed487527f36e6c2e69b4940ea2311d7b9ad1a50884f150eeb6d0e8019d7f77fb96ec0637bde175c98accefe8fb147f611a7e6b79f5f31608bcfa8c2f71fceede1d33a4201af4eaeb05406c556281f2f8857e0d63a0bbd2f481f6d1b933dcd3d46afd9d380dee0e928867cc0d55fc73658998426cb758eb928a4733a43db1b2d4066931038e986b15dedcceb0692bf6f6af)
(br 96
(pk 7 24 0xad1a9fccc7f82799a5494c457701fbc1b01abc43f031790862072cb4891dccee3362be8c17f5837b1fce515398fe0acd97c4204da207d63ea02ad397a5f17862f6fde28cffccd2f6fd8e66e04f4bbd9256f4445f8320cdded7e873680c9439a78733a109fcc98f85d5415798d72504748bd8e3b29cb)
(pk 9 28 0xcb3f8c68433437f1b0ffeb4c403e588fe0601f8d28fecb1dd23a98bcca55e65cdd9966dd0bf66598fa50c5e789e28c7f4d8b4472f43250ef7fd21b1b94de982b96fd849e2b9283642c5f983cfc5d207eafd97c0a75884c504bd0e6a6e5093d2d1dcc3c7fb9fccc5f4db634a5f1cc358d0370b643eb545e789435a65abdb99fe840696250bcca48d7a5f98d68db693c69131d97d0e798e9ad3fd0bc66118b14bc3a0cdb6cb57bad0ebfdca360dc3873412b4a80f8c52da1835dec1a8c2f9ccf31282bf632d0e0a61db08ae4767ed2b474f36d3ad8d15f8a038ebe65e1d2bf7332c731d2f415fb6e6a3371fbf4e88734f8f82f966084c85b87d2438bbd362a0cff779460e3ffa57ed5e135309178f3e8c428309dccaa62864f7b1561ca6332fbd3308dbab9601798f38d00f13f80428af1a8530943cbef04a3436b7657b4fcfdc43077cf3aee7a714f3410977a132f01bf64f0d8d2984d68c4cb1a8a5b679a0d0c15a5c5fb0942d36cb729cc21b0f9e1692bf612d1007c50db98bc0789bf8d79158e4cbe125950a0c6de9e2293121feceb8a75f4cf36e64f7b3a89f97efd9)))
(br 124
(pk 8 22 0xc7550ef63169f7362a19dfc2a2d2c636b78615f3fa6dac9b00d8f730ef63d58ce9b8d2353e01b14d9fcbe4dd8ce87f0747c04af2584b77bc1af8beb1f9ffb94eaf350aa8f38d1fd42f4c0a6deb110f340fb979b556dac63a4d8f338d8c77d5f77deb293abbca58416db7acce456e6e51280ec5b78c660512dad37633b2b18a86754cb963a13cc65febf871cff54dbbe93a9e6cb6ded5b4b1c86fe72ebe3fb5c7f2900eacfb3fdd973b2cf30c74b9788d38d0c5b78b58fbe11454be03de37dde5f764fe2b361d0d8f3dff4e0c9abad54b78da0df5b4558a98ebe821265cc56d58fea6f98dcdb676de0ac7c9be538a5868a3e332e6d8b764f3186c6f597c153c010d18ba85f8dd8d8fd1a58ce836eb2c69f72e4f21)
(br 173
(br 190
(pk 8 27 0xcc260a6716b7c26226d8b7bb2fa866c97f1f4582dfc61771fc63ef05d1ea13ec350b7d35cf38700be3176d2a589d61a95e7fee63c22c353099cfb056f8450c87b93a5c946f7dbe5cdb36d9f25dc8a75bd0c1abf4d5ac73dfe56dd63867eebf58cf33a73ce8d922d3aed817c246bd6bfdcc7f8715efb21bfdf506097add8b03f4d59279bb81634674359b14e4d8b6ea0d0c1df7a37ed7e77bdc361d26ee1d7b85ee4ecfad053c1d7541e9df4fb52750e8b7ecdf3af789bc27f9e6fa7d1acd8ef81f936679a9b4eb5b191504ec7bf789ac60bf2992ff05bcc86eef18df87f4334c6099e773cb89f5cb94c334e6fbe9f7bcf372e119b1fe29fd3cc746b86dd4a67fbc27991a2f7c26f629d6f12b7db18ec3373bf1632736761d13cb10c4475fc79bbcff0f25)
(pk 8 24 0x5fead44d6e9cbd7b9f67786160c6a21af4c8682dcde785cbd2cbdcda16ac7bca31a0a7b9fddf96750b7ba4a1eefe3bdf97099ce7a4b4441949cf33a4b445d4e79e1b28fb9464adf1e742532cbe92dd63ad0fdbec77625ea4a005d6337cc856fd8d9b6c7eef0d25964845adf94e8c9f0928c70db4e6bad476169592cb221092986dec7bdfa0d04318297e96df091bd7d2bdfb27ca621c528a0c36dd1d8494ce954fd97a6b9e680f8dec3133bfe6513dee997d90454de7887d77cddfa14df9098a81f0a12219ed4ea212bf6eb2fc2e831b1d4f))
(br 110
(br 222
(pk 8 21 0x16ecd217be0d338bb15ce103fa7afd3eb2e755f39c08040efaf4b926f80b08845f14ff4eb1ec94f2b856ecf6a34429a89b7c5327c337b41258853528634f6fa53e890c57dcef72f14e4f22a1df326fdcaf27db98be3e0490a18289f2f12d4c31bdc9ba2eb6314eb975538c6fd0e37af984a4b00fa629f733d85ad4f4cbc8ff7368dba4333af9e0747bf6539b4ffd6301fa58d5f25)
(pk 9 25 0x97a54c06597b892b7ca721dfcd60acde912d6501f43feaf4cea01dcc18bd4f97c4214fa4637e0e7a992cc4065eafc24fa09f4caaf64b5c7e4fcacd2c7e3d80d97de87f163b29ee66ec1979d4172b860229d8af72f496090b030be4a188880353df9d5a60c11fa6f3d2553431c5fec529d1f3fe17bd8cc7ff1e27ba9fd40e8fa1d968d2385c166257a3ca7433e7060a4f92c1aa314d7e53440bee2e789dc76c96f8166c3ff367f163f8547f8b1d836180bbe8d928ffb7d486f4a681f78fd5893ea2a708a9b8ff7d21089f56816d1eccf845fc763f8c57c5f7f93c6b9fdc572532fb732f33e51ef45f63469ee1a27954bc84ea15108bceec214cec77d2157d05258160c3b7bb4c42659ec425e3380623c4abbe032521ca74949e671d984425aaf8a77713e197253df80835ae08eb352aa0ae4bdf475aabe6108459ba4f86759b10840e460bd7d4c83539d429bba40d7a63fabeb2d0ee743e5eb24874fa0cbe0d38a5b1ceaa32321fa8d4dfc5f14e962ad75a5315b926119c631fc5d108ba469b9eb4334f179b42f63ef9fb4dd691093c8a16da72f4cead1ad516f94e7b6e884d72f49e079588a2d5341c956f))
(br 103
(pk 9 26 0xc91afbe6134cdf37d97199f679866c20218874bd46833695e17bd8b84281fcd46f897c45a79bf7d9d227fd2e44c6fb765eb358cfaf365f749d60c835e963c91b2ffc4fc3f100c44e2046613e752b5c99c677e19b7c84830d7f11e4fbf97a610b11f9cf6de533ec077f6c717fa226a4b63ad4077d725e80c5a7d99cf337dfc1fd9d1f808b447fb636d3d723fab6af105efe5cd56b06c2a2f1093de119b6f29b43ce2770441f8231efe0b984fe62058b162aab9dec7d99a8af86b8e8b8749b5e4d6a86a17b09f4cc38df835961d93c6663f34c4cbcfb9aef837b6a3e9811046ff8855b79976bbc2337f298696d2fafdffa93d8e3d968bf671693d8ecb01a1ffb97a0c6fdb4e15562872f4f642699f669162abf8597a21db0849f8a7510b6d0641bdb494e09a4536d0d538422bc214f3dd4fe94217b9f66d08b48bfa9722d19b1ca64b2bcfb69eb429f4b2c6a4d4e83af585b2cdf597501997544f87e111705d849f34858449f3dabc2f05c776d6a12035f8971a1129d5a726c5ec93579a1cf772edbc8a4b108429e7b751da1c671e6581076fc2ab502e625ec5069ef9c610379e889ff4aa16c90b8ffc6a79875841702beeb)
(br 182
(pk 5 11 0x2f71cf7f41bd2e29fc9f495ba6129c76da36a3c6a6d9d)
(pk 9 31 0x3d8dbaa35e16eb492c06aa7782758586616832f9305d3c2623c5a35b5cbe94268a2fbccd279e2887e360d62a0d0f8f34f64aa9163e38441264563a6c2dc5fe2f844f3cb0e279cd609d9961b4fffcc2c66ae17f32715d685ec227e5882e26aa7feca6cf31c3eb3e65f6d82c354633691a82e9595ef0a6c760ad9bd22c350a0d866a70da37f3037dd4679b149e047f00ed9d0fee20d01fac079c4959773808272518b143573d0943361d8b876aaf6509d24ac5179ec9e4218f5a6ff64cf8b008bf02da45044bc1a7b6975afe37e4a1d02ecaa9ec9eeb1a5fe1c3a7f495ba3173b97014dafc1a2f3d8ec9ea613550127af98e593ac425f01b9c249653050ba8c837b27ceb8a4f1df4822094ecf68fb14be83109799876ea114d93c8a6fc94427f0b01799be3b3ec694b33b1c2dfc418d81059dc4202bfa30085e669e01e70979fc524a088859f771d809309a84157f230c5a50e74c74ee536631d859427f13029f315544cfe2e1ecbc627f43ad52b3689f46e7804c97f14fe31d31f7cea2c3ba3278fb2f23ddc0cc9c94753e69c528cfebf178e918312f5fb96bfd)))))))
(br 161
(br 179
(pk 9 25 0xdd17d73042c0dbac0e2a148d9082ce8498ba47f273779c730128c7b4efd2ff9debe3f8d807d25f62fac0da9330daff969eb027bbd6d25590e1f14f38a42ddfba6e90e8d0fc31a5b16a28dd1687e1a75fa569a9a97cbc3a22f9696ec1946b300ea4544d50742506ad97dba2f98843193cdd8a97d3ec3e0be7c217628c8b3cf7ba3fc8e6419544f7873d29e1d0a0b8cfaac12ad6a0a550278ce68d7aca457052f028b05a4c3a35013b892cc2ca51bde3ecd09df3b234828cb389c2d027f1cc8f3fb3edb4d551636b7c2554fea48c9beb1a94d1db31a5b0b7aae770edce9a5a014c646417971cc21464156f568d72bb585a3ff34e752133372e6b3b8acdadbf82a1a3d4287c6bd4b3859dc6ced9e339b3e0b7f8a42c5bd72ef5b68bf54790abcf3190c440416ae16f5ad1f88fcfe5fef3c9ca58dadfc66ef00f8cff00844b41552df7d8f25c2270b748bc9e12db3a63982b0641b391f96f519e4f262811b138bc7fe91b66898ee566b059fdaf738b4ce9adb3684548a60803cb8595b7f738cdde0b6b65be1f90fb59de0298df60b0933a32af3561)
(br 172
(br 207
(pk 7 18 0x83529f3cf125736bdc079bb0a51774fa12e78bb42b04e9374bef98d83aaae24ba0b48cd76576ea0c9c82f24f8532cbe5bc26366b58a5fda97f34275d867a473d5c9f9583a4e6b51f148ef8c151aef17f15845227df0e9356def86cda50f91cf75b8827bc27571cf6ffd04d51cf34c6850e9769f1605418daef13b5d5b31f49046cef5262f9b9)
(pk 9 31 0x3dca5558fe17ad9ddfb5098fc62dcc9e4fa0a68635a8ad27af42fb7de7b732789030383b3a7b85d21d5bc4652b55216938ade5f6a3f2ab59f673c76031b00627bc4fdd26ada7db90bb25de7f90b0242d8e1bf2d665adedf348b4a5def78e7939d3a636e81cdd6d02fb8ef476df059596f35c117ddefa4f0b6282ba7658753efb029e7e9e5c2d0950b3e6debec133564935df39eec4169cf45634e7743f2de16aadaea656cef016cece9cd30a6b1fdde29a7cc2df7d8fb050b34cbd018ed8ad7da0909cdaa1537ef6f0242d4dae16ba55c9e44e87d35eb3685aa9aee781e05f83f5ba6101a786d1a29ef9cf090b13ab9d3afcb79af060513cea1fa6edba2f93c6cda3b01e836728b67b88421314fe24355d9d62e29d2572ac1859e42b740b0b609f8deb8d377e667dc4fefa17de77add41b882bd373899df8b5cc1727a0c15de168d7fcbf2b94c15069f14c1642b798a573cdf33c8541976d2ce30ab9ba7109d6ef5a80c1506576e938f5b89feff8067f7141a91ffbd345241d501829ae79bea78ef7c3394f6501f7d73a0c24be27087bdbe7fcbb3))
(br 177
(pk 7 23 0x1a4d29eef285de26611cf7f0e7a7c87fb51886d8b03e39ec53094e1cf62f91350bbc736d018b7e9dcc25208c659c193e3cff786218c72b2694dcf1d79e7fbdd197ad374a6ed06023cce639ebe79128c26279308e1ef1cfc57d27c545a9d2115e53854da7f778c43f8ef90d4630fcefb94dd9a4e64f93c4f21bf)
(pk 9 29 0x598920c619a072ccbb71509e6facb4692e1b12958ec9c06f3c9f77b74318fe863a34c9f2b45587436c769b30c7bc524e34a7e6a27c4fb0bec4fb64271d0db49689f51e7cdcf745e8d293edf3cdcef5a1b757f7231fccd8328dcf34b58a8860703b662a33518744c182b7e6c8ff72434181f9269d8e9b9edd0c6078c22ee1c10b52726aecef68cd6dcc276d7783742dd151da08c427d22d5763b1cf3a9bb097ccaf79e1b4ac62dd864b82aa76fb157ea61cda55cdd15e6a34d783908e7b1d462173b7ca63bf70eca727de786c972f5199a12bf610aeecc07b9c319055cd720e2b749595cc4aa00b63657177915eab1cdd3be6fdb740791953bf3c81be5cffacc2c8462f9bcf095ba3980f2b94c4e2462bc8b8c453343199c737110ed8138c8580c362b71901aa9dc2dd6cf8c3e485b653139985f8939efd8c5ba16421289fbc3a576bdf555c444415709d4d7eefd25fbc859bea7ee59a325355834f))))
(br 146
(br 122
(pk 9 24 0xf257671e8e914bb091da8da45369160b0156cbff2867fed23b519381cd7369e4e69aa15bca70a91e5d8b1d2b9b688f9a5a4d7adce45f1a3417be1fd4e5d8102204dad2f59e69af2df73bb28d3d004a70a12f23aaa156b105763d4b059b4e7d4768ce5e8ec705f18b38ecd616e5fab4b7cd301e5e9f6a4166b26c13cbf907c25f9cc8ec96397a699f79f33e2aaff92a978cefe6982af786290b9a291cf7c349bb5fa342757519d5ff87f02e5e6a5fb645a18bca91fc7a2d2bbb4759dcabe43431592a89c480e96795d8070ddd04e0e5d8487be4bc5d8bce9087f3389ceb690b2fb5c147a69290637f178d90ca71d315d117613abcb6176ce96c368d1ffbac7a421d63696d0fc8fe53b9d545a4ddd1789c2775b49ba7a72ea4ad934845935dc5d8f408ef537)
(br 115
(pk 7 19 0x83c4be699470f99d0c2d13cf95b1699c5c7bb1f53250faacd942cfb255c9b712c6be732afd2a8062e15297ff14f167c7beb3742f4399c7346b1c07d08b23ec99a5095d637b855eb3cd340942ad8bc3165c15730b9ec244e2bf2e5aa3b277c2ad0c2ab3169495df50e9abf03a1f53)
(br 101
(pk 7 21 0x1bedd2eda4284f46d5c96e77b15639949b4bd0b84abf7b87a5da6ec6e8dbd9ff15d9ca5a4dd4b1eee4bc211cd3455914f60df90b696e8f6ae4e5092ce881f0d86d13c836f37e097492e6b897b36e8f5ce43d09ba31f8dbf8eb092728dec1e90a0ac89bab447482c94b37)
(br 87
(pk 8 24 0x3f86fb633f11ccb516069b66e24e215258466a179d2e6696a0917364106a6c306ef5aec963a8f1e89c83c3ff339765ef62ef971cc62420685c671499a8462b351e77f6896524dcd422877fc7ac2cb605ad3a6c4e7cf8f581f714bc23a9b0559f4e3380cd3fb57c823701ad6e43ab910890bfe47a6f9cc39f3bd617ed55b52359a604f28ac0d670f5eb9a05b93c9480b4ae4bfee3393e273a6c4c2f93f09ce044e7fc73813995cf8842ce9aef7e67823ff10c6b534c2d0fb6f51f0ed0bc90496fa4bbac4b450e9301e75120bc6cd36d89a847add1d091685e964275860545b6c730901df04cb65ae912c4ddce21b69097916a2983cae26eb3899147ff58ffee7be58274f536d0dc431804e65bc9603293dd10d07)
(pk 8 23 0x7d56c05fcbe3d1d08bb23994937e805d6ce8700b92eb69942f30fe76a3e112fb3a347a8f765f47319e32b23adf49853bb2ce1129468e63d69f5944fe529b4db92b669890f6c7a1c7f539768fbebc63dbd9107dc8bc22f58febe2f9cf885f67e89ff9c1af670b1d377f0381a82f64b2fdae78d93a4372f39da42d4788e3e3784cb8cc2de603aa4a75ca6859975dbfa589e66b48564b907b4b69c49c5d9e95b291d4dfa1982c9d0811a1232aed273dd)))))
(br 166
(br 122
(br 66
(pk 8 26 0x11c6f0cf73a0db68af769463b2284d9c8fd5b4645a87c3b253efa83b8f2709c18e66e641bad1d579af75be63cce6e507387e99aff4a1cc9c08be2f9f674f3c76debe8d32e333686c75067fb9492930989168e66e70f90ffa50e939ff09c784f1c262f544701ef098e9787a1eb24096506ae68c885b57af8bf8a1dc78f31172a5647938be2e2f19807bd1a76804e6049e930a05431d7f)
(pk 9 30 0x1e6d2338eb9beec737326e5098de293c33638d60a4cf4691d29ea0c149d731ac157a39549cc2fa9271a62d540e83db786cff32ee5229ac731699c79ebc22054715a4f02ed9e653370f844f83264d4d0f67db66621ab65a0bf510f7925c78f09e75a3c2499daf729555bb58c4ecffa519c928f6aabce3c2dcac7eb41333baa0c621b1393cdce3e6914667fab64d6b45dc645a5213279363c8a47e3cd48b4ff1da2f5474baf1cfc66bc8ec5b63898be2e0a229893c17a2e578fd317814d378d1ead9f62d4362e879ff62d91ecb89cecf284c5dd69ad1cc2ce80855165f8618a1cd0bbeacc6155f946d691e42aab6276809d05e97cc39e2dca123af3cda2fc3f58ced015f8519cad8b233550c675f3995b1cf056b26329110847dbdca603349bc30d9655b0d1f3ae65e4356c75ca0b061cd54f73deb6145e17ef7f))
(br 106
(br 143
(pk 7 22 0x3fe6d7ba8cf45f5365976369d08816fcf34d3fb7096aa10d2caad0a1c3bf5b84a57e5301884b27fc35f17f0525cc5f98333a6dce1f509ff2c899e98af33df2fa90545b6311084aa325cb2531d5f97a031e9fc6c0a1d16431b26f57ec9751557b957730360945e678c75fcdc05cb4f)
(pk 9 27 0x14a4a20c547af7256b327bb1ea80f8ea7bb98389eb36ac1a150352503454064e06956f71d125332c4eae69a4f62b73728e63d05e18e909063adcdee52592386c7a53c9219b84efa145562bc7f4f69ff0ba882b3ed12a3fcb9251265bdaec50e5f036b9993b85b985d07eb76c5136733ee299d9f26d3c2e4960fd37944953fc63d13cc43e9be4ac8bedcd927f967dcfaffdf8d69abcf6ac2adc255450b9da872c9ff2a824e64f41f85c7bca3ea7afdb99ff0b8944f41c3e228ee2434aaf690fefd68f71eb96fdf59f685db676806a24ef307a6acea150ddb25d7e034ad35037dcf72d7d1882bf3295c83828dc755e09ea957e9653626d5671e77e1b8d84e7437a2a10b98a24958dca56603c0627929969e4954c92e498a091e70fb692ebf1387bee7be59253cecc2e4f0a22b888e145a1be4b2cd70e760db0dea1125ca535ee2727d51602407f71d1bd518a16d768f82ab842e83f7f))
(br 110
(pk 9 26 0x17f453e4a6bb481d7c9e57bad3385c05ab2524be9f53dc0f10f54b33624a172445dcc4f5ab49644ec95f89e14486bbac9632167b81c2ccecb7f00d0d4c35d6754ab7ff47f5fba8690f84978be04d533945649aafac64f479164a0529cd84f0a9a9173e478cf251eb258a5ff7173d5dcfa2c6999cee82a186762e5540c0a92a33d48a86773ec2cfe5e8fff10684eea7d95a7582593a89da9fcbd070cbd575a270bb70fd298a80d7b891ebcf368c42a591b828db0c5e7b849482acc27031ff3d04d09fc622fbf212193c31152362ae10bb733f9b55587327df8494caa4e550a2f833d30b1c71735b16a1f1d9a6a3172157eb36e62f06a840af7a5f442373fcab0c9b773df146297cd6d52f4168a34c542d9e93ca23ff5019492ed21093b1dee4f1638bb8fe231f0feff9656327b1dee8fa3d054dcf)
(br 124
(pk 5 21 0x2ff1aaa25e80f3258fb68c948594c6e0ab1845a507e3aae162d88425)
(br 102
(pk 9 26 0x33d564ea255c97d2b436d2cb3a9798f065e83b94a63a01e3d965d8e94c98e2a41ad7bc2335989b6f17892e2dbe7caae62fe399efcf9867b3aa1439428372533df8e9b871a247f5178dc62837cc8f0a34acb08dfd7083b1e2c65946442c757329a0c976913f28bc62f9df82b2e0fed4bd17d9d5b0b509440f28c12199ca60fcf73725df49a5f29198d29461c371b5c857a9ed2956c66cfbf603c6e27db8f00c444378f888406370db1efc01afc9c6efd80f7a64bfcc622600d0dfb19a6adb8f412f46edcc07e9058bd86a62bd7e1bbac7b494cc7277b9d3c63a5e0945cf52f5040794d0f4a6ed0fc08ab71f2b25d7e871317a1f2f851ac2a7b90bb2d2337d430517e6e5b9e1b69abe2f4ac25367ed3b48b962c88a32ae6b956d0e12b963e21a5b09072e407591b17cc546373aa1e91f3165f08acc28ff82a9883e0c07c77b)
(br 98
(pk 9 27 0xa3aa0d3b92eb52f5fb01e82832ac34b60e59d8c2f3af48363d884071b06ae5b63dfa63d17fe8366f540dfd2f238902e25a56ec7bd91dab241a98421684b6e0c1bbf176d26ee23dc70a4be1ed19da2dbf3a47874da5464ea258f7cc2def4b3471b2683bf65d843e7934f3094be7b08a194cbb1e7d7e82e8caa977e943a82867b834f24a6910f1ecb76dfae5542c747a6d2bc2815624f40a8292f25169251225cbd5cfab2c7b63c4b67b9247fec4d8f52cc3324eec716a99a41c3649437465fb253cc9291e97d36fa2f3a5435095a2d3a22849dc1306a9428f29338b097ea5da8cad2c9e6690595b1c9ec91ed531a6a5ed1f1e8e8bed6a1639145ab786c5e9b67c71fbd351a6a5cc155598d6245bddcb324a150554ee86411b2aa78b8af1ea1a1f9dc36f66962a1ca62cdcec3a858f65ecb75965c4159a0741d20b05e29d0b3427a1082f89765f0d0568b4d3bac68f2c9b5d68276a98147b1f0df1c869e298cd660d7edd40e3d2c93fe89f55cf)
(pk 7 25 0xdc4d57b964ce22b2edc2b1837aadc22d43cb3da4973e16a9a1f2ff24aab98321f6ce267c731d369a1a2ec8a63d19dd34846e13b15f0e14218c80e23f33b8d5164b65963b9e39ec903b2d7cf77d63bb2f3)))))))
(br 121
(br 122
(pk 8 27 0x494ff7acbe6b86cda176e8ea328d6947b3847a9425e4f738ce2c16a6068f321298ae2c174f6905cbcf1cd0041de9ab994eecb9ea8e938ffe19842174786e85a49e0e3bd4f301cbcad2643258bcbe4f138a79bb3ec22e7831920bfac42add09ac709fe5f088175316349d359ffac6385d6b2e8f88d173fcbfce41330ed50bb272786c74094226963ffc672f9e603343a799cfa25180c19b906cfa3c75ce50af9cc0b13b4afca603c25ee2f071b93dce4b41ac6114178d1fef)
(br 110
(pk 7 23 0x435f17eab8825a7d7f2425d512eb4abce13a112f74abee4663e2fe09088a1164cd42a47d566c26aa021387197fa41dd084548fac94e4a3261808bc07848cff50e1567d5b4daa9d83b0771516c9f3aab442e716aa6d2844a1bea3e4b9553ccba6bd4be2f01e6b82aa6755720fbafc5f4b3aacac6e783ff548ff707412873e534d5196e158dce590d)
(br 124
(pk 3 4 0xb90d0727884a29f)
(br 154
(pk 8 24 0x209c7d1ad2077ac87966d23e2e0b8ccf32dde5f643aab1e0f5cfa16719cec211509298aa9620e7dcf3aab9647536412f091ec9f060a89705a47aa627908e789809a60c7a9f24ad93ab689efb0ed082cefe803aedba95f52c94c2cdaa2830d02e9a2ffa85b6636d877427d131e7e9867483ffc173dbda05e0a1df6a90c4f8279bdccc837e0f6082e75efce28eaa583da12584af75f86c9e042bdee3e0b90c094e03c241a4b5fd102e1869f061333e9178f4fb0b3ffea1d0b6b76f592e8f3adb6e747c0598dffd3e5fbdc363d2c93e7b2137)
(pk 8 20 0x28892b3b25ab4f105b6e2b7f513c9cb766e418909dd5ac7141a631707a279292d066dfae843d7ac5427c948479868587af186e21e70b90e73c8a833d6cf4273a787bf4374fd50f38719eb055c3b2f219d2181ef088784854c927ee554db73ceaa66c866aa34d3c19c94be9a7569fd1b69f19ede27d4d421b7e8f5a5b682e7b8a586ca7aa8e908f5d529a0c343a29897843b24aaa2e3a537d67c69a38441b048627f529905b015f9aea1830f9c947a9f6ea5906d27d238be0a6c0475421798c1d96f09315e905e083482bb0bec49b33992e78af1ddd1cf123da7bc217b63b57e3da7909b93)))))
(br 181
(br 122
(pk 8 24 0x1cf6d050d8a2a38fd7d348ad2505428de82aef1cda5ae1cda637fbd3c5e69038bc85669a18e6024e24aa4d324a2b1a3d2893c4f86026e2591ed76714e695093d34e53ad87314eb614274b01730ab69d51d2ab65975e9ce9c2f154c62b9f6d7054e9e0cdd8ea04be754f2595ce9a3473028a89e74f33bc9e1827b6073cc62a177875fd25df5bc1afde4b151cc4e3727acccf460bdaedb0917c737f21850e6d319fa719c6c864fa313137704da27a91cc1c3998f7a1bbab7c34c73cd422f35cae7f1e604017dc334dbfab)
(br 164
(pk 8 24 0x15e89b46642b35cc7e4bb748292bd8bc9a8392ee9d0d669b35cb33a1cd5c548614dbd585c82157b17cbdfc7f0b9b9bac2e6961ec27f59ca5197add92998fc6e39a8a7804b795cf69b43219bbe8bc97ce02ad731f8d292c5b4084b0285633298734ddee9ff8fe977ccfa5e7a54f1ae4b417bac47b055f80f0c5bce8b7d13d1c52d426d2e4b915fa3d26ce65cd98733329972a7022ff0ca3671fe92ac69fa4521102aa74ab67d873ec7cb9ec84f2d37635e8c92a3d7c04c9693d7ac33c1a233f382e2804e3af2de1123f0ba1f1cc3d29a191ebf35694b68226a732fbf8fecb85c26ba0acd0d9f0280d2e5363aba3216f9abec9a8bc14864bab8090e6c07b7329415567ef)
(pk 9 24 0x1b80f722cb3eeb9c8564b8be0fc153afe03adeb301fd649499d45e2e29d7c8237027acf429eea197ca7010bb9c03f1d1e939442e147f1fdef4944e62977905d4c4cefdab101a5b08bc4b4b90a5cd10568da44e4dd84bd8735cc30178d982fbf4b114343d1ff14dcf11cc82363a12a234c0d169489f10359fa8a41adcc318b5369a3a75b55c92c0831cb635d6659d1010dbaa6e4a0e35c837e0d28d2c0d398097c868ab35a9bd501c62728f4a34b417b28d9c05ee4bc6c7f0bb9cff99dde25511df46452f9b9de07092989d46fc3739e38b781dfb35c5f03792938631291d64b8a35f248617798a7f5bd90eb11ba08fd86d594b1f486e82078fa5eea36533a8bcab252b8c51969431201851d60d10b79ae063a128c52c0d9d2bbf6c777a2f3db9d55a3e5f271551e5bc2fe226ff4d9557ccfd8c53ef43191f45b2b870c6434d55edd7e84d1ef68222f1bb1f253fd5b8f91f0273b2d36faad949fe025f171c55b01e7fc7dbe46724bf1ac7ef0ad3815bddeb563a9b69233de734f)))
(br 191
(br 177
(pk 8 27 0x2e27b264a4569b0936bd616764ddebdc3a827b8b8d8364e27f384c0c6b021564f3151394f42ac3b0ef141bfa5f47deb14e1dfd35932fd5e1dd09b9a5b417271cba4f44f3106e9fce2781f989eff8574f3985e2d092cd8bc2e8fab7927656a32ea87cfb0bef2b6fe5f89eae2f1f5ec2a74d2c47a0203368ffde4d444f863a9f26a891c7a63f1af48c5ce01ef1a54e376fbf81b7f3989ad63b162bbbd3e43f01278ec9b085e3fd63368e89c62a2f1a8466174af6d043b2d72e65d6cdb870bfea6a05df499857cfa370239c9e577b8b2f8beebf596264708ac603de1dfac3593ad5a42f5f9ba1a6ecda3305fd7ac860505fdcf)
(br 164
(pk 5 21 0x314593c2c445c9315aab01e0bf9bb1259b9061f81cbd5f8fa97193bc6e5ea26d8a80cfb)
(br 163
(pk 8 28 0x36dec24bd13b58e656c03c3ee7cd38d60656fa715e8c5457e5c2f45c326cd87fb50196f3685e15435eee86bdb8f856ed5cf4da68c8b7d44fa70c64fb45e62b7cdd548b69a772eada6d1f0b16d3bb16dea1fad4dc73c73c9d15886ad80d0f8d686e784e24eb467537163fa2b610d6ea73ca45e37db821fc7fdf0700fbec20d9c2027f9cff40686fb36ca3538c3be0bc3e3ee6cdb73c7dc31ffea632098e2973f6ce57d95620efa3e02eae9cc7574b33edfbf)
(pk 9 27 0x3e8d751a89b4feef308a4df56931a3ee53493a794742179d928f70ce785e35a4a0c7469e1b5095ce7925866ddb075849f5b1de9fba309251200e184becefb507da9618235d6c871f2582d61574d233f483b614b0ee8ddc525cfa9e573ffca3b5a455a0bdd1f4351bea6db4df06d5da49c1d6db1d4d138be9d0496125773c6bbfea2f8a64acfbd6456cb515098404292b4d62fbc3fc5c31e70f8928bf0914efad8a4e7a186d9602bf273c3360acd412355cec30a194ea301e56313738250ab9a52c75f45565fbbd41625ab8497ae7afd8e7a1856a57412ff53bf74618f8ec4f12bf639cc51b5dd44bbcf176d3ee62b4f1bf37e64946c7df6235ed47d892323dc9492ede6d937cc315c94f7ca494a1e4940f24b35d8906d4172d185b6f9d6d370fcef7b9425fba3fb56a34dba82f25bf0eb7bc1762592926c4914ec9a02a1779ca55be9b7e67f0d3bc261762bf09da9d3b15c945a6bab687e57c936c1b7d89b25df8e2d61f73c6104e1b4f1cdee27f79fd35229f70cef2f13f1d6add2b8b0c3254b37))))
(br 165
(pk 8 27 0x2840b7d9f2fa3216c936b569b63b94ae0a756f9e883dbe27d424f2903f4e7873dd4202c25f8293e731b8bb39eb327008cfb64c4d7e5e5f22a8ce784aac5d4ed0d904c4ffbdc4fb0a1c045dabc009cf52bb6dab1055386e531e2edb443a2a325f0bfa11f8188fcdc3631012a93d5b29cbbea1bb6b5efbbe6d8e7a93b435d4ef70da329e0b2f2b8380423f4fdf179bf96168ca35cefa452717058062fdf92d256da1c0ebb43177d4ea041ba33aa3deeda18fe8cbb1b93a326d86c9f36d768703ab9197539873438daceed7f)
(br 177
(pk 7 18 0x312a9d64a76f71b8f5ce13b694f7ef3dee76a3dd96dd1464df162bbdd72fe6295a9f349a5b5b63d3f932884a3629c7f3997c3993e9adf820dd6c573d2ccdc6d2717b08aea208bf825311b4484fee2f0c344f457d2753773c271b4a4f66398734b4f)
(br 173
(pk 8 28 0x12fa64a1a7170b69cbe874d464b97f13fb115f6e198ad03e27f52b121e963e282b8b1af2526a7a330db662b40fb1c559b7d5646b978bba303655b25ba1b27de7b9cb2cb4eb8fc25ab25d5c172c99f482f161aabb1756d3b9e17a495d6562bb369fdd89b7e7b69c7af734ac8eb1b86520795474f465f738b797b5e2d16fec5b6a11cc059cbd4b0b2b34d8ede784a276e8f5425e95cbdd61f82f617dad41a65ed9b159192bbad6a8f92e9aa8c611335d2cb5d58d5ab96618b23627f58221abd1)
(pk 9 29 0x37d176925dbadf146ad6dbddbe20b8efb944fb3b6d8a478390406f4c07afdd392e76a8de781c980bea96ea78bd411b13de7a90d94e4b848cb65df7153657996ce625da1c4c39ea5da0ab1f936090b5ae74dbabf2de035a9cf5267d2628dce08b984098a125dfaa6105dad62a90c655fa695db94fae7b752cf4c8235d46bf929d6768b84b92e905e7c56946a632295fb4a3e02c20fd40dbde0914ffbe8c5a427e0a5b1cc95e80f1da2536fe5aa09386713adedd2bde7bd30a85b497e1b79e076ada52cd734da97a3109860c57e0779ed23ac75813fe62fb984a7469f77c2cf76dbd322984af29d8adbd15a30a64a0287e7da092e495da27a9468fad49cbd6d17e1b271797b422fd84bee50186d637d20f2ff9dc4c93f811877c973ecbd279cc755db1ced51b6f4b2ac4625e8ed122f3d0f7825f8e605ce312ff7311976a584942027a3b453d1b6807143ed8482dbb7d4bda2411ccda3d57)))))))))))
(br 160
(br 146
(br 122
(pk 8 26 0x1100c2ccc110229dfcb30b3bf90591affca519a51c7209dcd967eac93cf2eca77b964798cdbe2772f93cfa111d03fa495accb22729c8de51d0db9dfc5f6e669b4a6c10a3bb256a468b21234d32def3c374475a52a590a6729c2ca24e0299c135d4621524d7cc9a062129accda6b8251b297b815fc1b95038f7f619873121a039445f0597e1f945deb6c7eac928ab8bb6b8bbfd85f99d6c8451f1f39b6d3022048ee7176fe056c822d3e50399770d47447a6dbaca734c42ce5104e230e681456ed95b16cb649ca4269b1cfbb337324ec172fca51906a5898fc966bab139cdde347ce32f998d3a27646cea7607f58fb0542536d11b504a774e151dc3f039476cdbf588594e547c217f7b94d44d3e41bab)
(br 115
(pk 7 20 0x27cba1c3a25fc9b4e34a99e85ce313a99c5c1504c6da8559c63a67710b74e03d0427490caaf5f54a8e9942a5adca1e6cc946894570dcd9b51d18aab7ed660356d72536484df9d4ce26165729bdd566b4f3e7cecf54d6bcd93a96a1c7789d45bc26b1a78a9059b9a55c1bf57738a1ca4ae8d6537c0e786ffd63121)
(br 101
(pk 8 27 0x2bf506cdcffbdc85b3d04fecda654d1d684fef71b86ee462d2d591f23dfc6344a13faf81a358cfae59499c152648b1a6ae3c9847ae49d04cf42eb21f886e50b2fa97657994623df239932f2a27f338e7d68fe263fc7face213a5839f10576c4267693d6e267b502a97d396b67d427c97ede47af3edb4b610b3b24966e5aeac6bbbd0a835ab7ede781dbeb3188e8f5ee4b5175571cacf192ab950ddf77e23c8fdf1cdfb1b2ec39ab94ef737cf4170d1887a7fa203a892e992eca47a399d14437d498ea4e398733de72a853838e64e793d739cebb3ac57a26e25)
(br 169
(pk 0 0 0x0)
(br 199
(pk 9 29 0x11aef40e116ad67b6e9c06adba8ce7a15188ea547557a24b22b7bbc94842261efae0906e4d63adaa0a1cbe06b591590fd4bdcebe413d390c1b356626b9e243f0ec174eb53cd5b64a6dfb086cc226bae4252a5a9d68accd7093fae49c2bedab7b786e4c63ce3cf00d7631a2fd8ce03f991b661bacf6f00ee412e6aa7dc3af7127393209c6ab2f92ef701955bac627f77ab3f585288009cf73a29514fb80c28148469da8345d9b673468f4dc950dd4fe94176dd993445ab26d0e2ddc39fc75ce9b7ff1708aa9ef5b1fd5b4651f088e603553cccd6aa18f10e38c4accbe3a030a4b02909b622d59381403ecc0beb5ab31835abe9c17e0aab0a6ba8d363d1cdd38d3b5b90dda4d27f2747cbe952ec372ecda070aa57249b124b218686e7a1e908dbe74c884e6ae7ec022e7f25b75139b40e18c06532b8349682a340fd11d670fe3367c22d22ee1cdbd47ff25f1e8a7ae613813c89009cc1dcf844cfce69953f610e9511d3c57661cd76538a7f70bc4ec9363ca71e33735d94ea3db6bd1a6964aabb9371d4aad40b3229e24f94fb)
(pk 7 20 0x28ee6213e71e399488f371b34a9caf25cd71e8c4067185437271d7b904824c5df4ecb09c7ff225e8423c471821657885b421d21af0424d7b79dc43478f7955ce2a2ce097acd70b4546bbc93439bea508dd0cae4bbd6217b86ca7188f5d681))))))
(br 151
(br 165
(pk 7 24 0xb55cf5a6bbd2bdf9b5e462d286ef44d9c0c822ac72cc158296c4d43b67afdc267427c903a6d26de9c36f25d81d9a1f9650dee2c039509cafab09bb8ee4f7b95d2c27935f9ed0c66d4797f5476ef79e47e56bbd7b850eb30bf6837e570b2ecdaf2d23ad5a189b7dde125979e317bda8ef6ac9deb1d99cefe70da18e9844d2a773d)
(br 101
(pk 5 15 0x2d4ee4ad7acdb4eec4eadf16d5b245935db6d3129abf339f615)
(br 179
(br 177
(pk 7 20 0xe896ab2caaa55de94e5789c97bf28aec1ce88d7559fd849a89c49e797eda63f0946f44eef4a72bc9713ef09a562774e09030b7cae19ef5598d0434e5792e3be49a2f88a93c8b37e37a3a57e90da77dfcad2daab1328e6315cec74a2a4ab09bd676ae16816d2b15696c7fe5258b0a6a87cd6308b288885af5cd0252d6c84da8ada6d0efdf64b1b9)
(br 183
(pk 6 15 0x12f66b92cefc75a79fc83454657034b14151d540fa69d2d857aaadb9eaacad8b09e27a705bbae4b84770b845e93a751e7c43f0430f4e2fb1)
(pk 9 25 0xec585a0e0bf0a1fa5b0ec4faaae6bd56d42674778b7f09dc81677be2785ed96ad211610ceb65cbb95406f0948b85d8ae45adb73cef157bcd71a6114d73c5d4655ad8aa3a47bae8ade01046acd427839cf1e83aff44f38d1f656dd77e479d9d3ab66b91b4696cfb16fb304668ed8475aab08a6946c3eb1ce73dfc5af59e6bfb90f51e5560e51ee6ef2bca2ef169d931cf1f6ae1e938e93f7c7f2ab264f36d84617d9f3171cf5d9a643bb8fe2c5ce1280545d613f797e7f539f379762593fefadc033bc7556cc76d78743bb9937ac6d278e89ef934f73dec12cc8f934b5deb7c1550b0116f18c5be56f58b7129e27aba1c59d5d259d19b495a5b279455c4c7ddcdf9727cfa7b50255cfb0b048389f72b31a705b577c0736bb88f8d6af26ec9e609f2a213ec55b1431fbe278137fd687ce2b3b19d66ad8b842c25052d967b61b6cf319dcef4ab7ca71cd5c117d87ae7f5b085a7acd31367c4f2d359dd2c7a76dea889beb16ad56ee1f05dc9d3a0b9720fac12ebc163722d0302fa726c761f0c68701f623585b8acb9ad967b62e6d45adb12e7c3)))
(br 206
(pk 0 0 0x0)
(br 194
(pk 0 0 0x0)
(br 188
(pk 6 18 0x14815b8984a27c7850d6160b56b335d461b4ed5c2788a0ad50e243b5f69cc5629ed24e3139ebf79)
(pk 9 30 0x794c9e9810b819ff8b73f7e5eeef3de0d13bfbd02abd3c2a512580db4a30e09134244c2a7a5895e18c73413ff439cf5d826d413de7a856e7774d04255a8a2dac27fe518715673d6546778e6ae29538c22de8a8caef205e514584694ab13dfca713f7c7f95e514f0efcb7c99cfd22e42bdc52db7951a1d13a184874c8477329c178f5c82e4c74126f4295e51f3c61399cf95144ec55bd67f011040f29d3dde93b560b20c336da766004959313f27f2c92d6e09ab4ecdc3042ace8595b9aefb45979411da3f2f8c4267f4f373f7a21e3023a538c56e01990e939fe57f38e50b52cfff328cb6573ec17b900932bfbdbe513ccd92bb2c6c93613733bd6fde850c60095eaa310a3b279d653b7d03e5bf9e1fcab72ad9e49f689eb23b37cebf7364ac9604b9cc62aba7fda557d3876af0a3a6fb2b6c2b55181b56b339f7e27afc2b68f9d7dedb7ac4e2c8ec4e7d812914b69e647dfc18caf34e3a4b4d0a15657795a818f3e18ec5bd1d0195cbed270ef7a569ae0a8e88031fff6f5855fb896ad77aef79e156a2226dce15eb5a8b4974a8e948ed467ecdaae767cf2bc9816bf6673d9cd7)))))))
(br 166
(br 165
(pk 9 25 0x63bf8ab5f8ddde75b6cdb309fd6a0c5dec9aa613ac16a4cb0325285b20da3ce9b7be24014d525123a9a9b43827bc47c9458eb6cb4cce557a63aee37c6d946f93851a60aef4ca2d5f80984ee09b58600e044fec8731fb27a348901cdfd3d40751bcf34da99ddebd994aad6a7a55578b3592ff1c1b12741b094f04fec69590a479dd6a12160a65864c7283c69dc2fbd350e5d824e603f8caa1b26311d04f64073b098763c4a022ffa9addedc20a1da9df106ccef13b543e385366ca55432cd8e25d90579e31697b09e9ea5f4d4385c2abf56279e80f95ebfb3556ef4d20e4b601e93ad0e5dbbd63938e8c4469d6506977deeadb25de80cca0718a1a1c6c7b02e78744e1b094f0095eae161589b4b1ddefecb51d2933a89a5b639e639abdf33ac07cb8ff4bbdfb090d9ef115e5532b7c9c04c2f71dcdc749a9e1b36a713b7fab)
(br 169
(pk 7 22 0x51f125dee5dad40af5439e87b42e79d61cff751209e80dab439d203e3ac913a3dab3fb5a01807041caac82740f1b9257b20989d4be716fb9edb1b2ab0abe63b59b56a61d0eb6bbd8401f5295cac6262d0b17f69f656b94d356d3625994f3edb112cc4d9d9fdad3d94d3207438ffab86184d68aa1a646213a8b3e593d92e92a1fa646287b329b885)
(br 173
(pk 8 22 0x1d647a2db5565fc125c496fdd3fa754b206c5e848e24a3463af49d95f9e97e465f63b0b697a6d580fdf048eb8f2ed01f20d101e9a3d5fd9945cf208bbe9d6a3b67d36d580f4d339dd2569531fd5594ff61d93ce797603fa6f3c7af6511fd1e9aeed22aadfd4b96ad67d385c336369fefb25b695cd19ee5cd1c11ee2d645ddfc313da5ab5fbe6fdad4f639e7a81f4955e156fd04a69a73089a84b25d89154eb12590b163d125c76e9d4651f4ce78df75914733dbf6162f4c0fa773083d618fd9e3f3e7efb98ff254d3ac04cb61a239b7c1dfbb9448a2feb54dbe6267a796a11cdbebb269dee9b11bf5c8b70a669d1933d11bd2bcb23b5a98ad254d4143b31768f9f313e5531f3f77ec4cd6ab14b825ec28c7fb9eebb79e264d12ae49a2257a785)
(br 177
(pk 9 28 0xf4d764f13692c94cbe4b8c5fcb372ee69bb13d5ebb7ec9e264b9ec6280f947d313fad2bda4d29a27598c7732a89d08e7f3098ffcb0e09caf431d7f37a24a4f18df94dca3a5b9ec08b71ddf0993fcf1645daabfb48095e34adf3afa82cdfacc2e6da201fa095e4b8c45dadc02731d09f4499577c6f5e789447a997e744f13b7da55572826b710aab48f278ed1238e5bf12d62095634789eadef45b88766bf29a78feda96dd417dcd1f04dd5bf23bf97744471c7e601f80e4ae466d28ca3e1172eae65f4cf2a1ddefb84f33ead958d54d97d6ab959bbd0a7ee9718fccea0301f92bd272b48a945ad8f1ffd334abc3fb6a3caf752f92eef49c7fe841ad371eb377bf32ca5b189b27da36b991f279ccf65993f7fbc2d5984d2571bf125b1af859c44dfb65cd1cc512d0216ace1caacfa4bde43a89664da73185de489b88277ed3342d2596c4d26dbd5b26fa88fd3de6b42509af966e4f0ae5de77c393d5b0b6fb4a93b2347bab766407ce88822c7ef3cf1dbb1ee22d6089b748ecea2ece930ebcf4f022c9017f4d1684fca74df34b616527652b69996f19d8d96b23e4dec931addfd69f6764e7444668b4bbd1327bad2cfcf32d3fb822af3361)
(br 189
(pk 7 19 0x3a754da592983a1b7d367d855c56a5ab089f69d31561a734cdaadaaad4e32b05ad5f69b110df8d156a16dedc9bea4fb299d64f30e39670e439d6df430d39f643ef0b8c9722d4b695ab68287e167630b7dcb8ef48743bb977)
(br 201
(pk 8 23 0xd29f33ac59b9e4fdf1b77a599e98457acd1e4c9c366d039852d93c55ab68cb6f4d75567db6c22bf51c3298dcecdeea377a533a177668c85459bf389c4a7bc04c2c71d16ba516f4d6db6f14b5a1b5ef0ab6b5aac1a5e23a862601dfd9f1d77b1eec8275dbe6ef6b47a02e789e27c7bec02cb3ed0e8f1cfae6eba226845d925d6a3330b9e5784a512613023b27bb843e2523d4cb9e2ac26b55f167db78b4fb4c819c64a2189c0c377da1538cd38e7d19aead95b35cbe1ccea69d78e133bb9)
(pk 9 27 0x511477ef4c2c5d913b480c00e3403d2fe876de97e4dcf1d8e79ef1038bba316c7a1db7a39b2fbc2e2d50a3d5b01f123c9915b6512ed3c037d85c20e3b862fc559dcb78a9444db6e78ec064f3a03a5e226e7da80fb2162f4cf4fe6513b0393c4e04cb7583321bf8ef1f6de8fb3a4563b93a257b08ec895a5eef981c01c38f407c80fa3da40f4251a1939c4ed8e018e7c369b92bc74bf4f0ebafb116a96cf51e7582fa4758d8e96536f989f8a65cf15606cda128a966fc9b8e613ec9edbdf0b5f3c559f63d13a8e181cb93b7b1eeb9b51125b00de3f1ee7fead2bc7f6a4f03c32d5edb7a27054fb27afdb7a75b76621a57444e722d8e844f674ce372087f895ec0fe19ee1bbc74eb3a6dbd81fdc94d32bf762261173d03e5935d2503da9cba909ecc478b17db6eab058758b8f5cf1363bcfe21ed989cbf2bde3f35a27d22acc207b50f7e60aa9b6f43d437b07ad22add889aab7b94c0e4f86f98184e077b86cc2c7299647aa4aa5abfb5e69b3e67770576cb37d87f96261407d55bad6de80caf293a13ecc47a72fdee025aefb6d55ba72d54f73)))))))
(br 121
(br 143
(pk 9 31 0x778749c8f7f479d2de7f95e69b6f3cd0e758f5eb16e0596f0bbc124fa947dc3aae0f6844eca1c4e956ee70b7cd725bde1ea657adee5718c3a7b59284dce2e9c4f3486069d4d03c69ea9e6ac13de35e486eb71d3280459549cb943cf84402c250e59c7d613a8d0fc9db4e4ba89aeb551892cbf6f72b84eaf0d8c412f62180d4f0b675138a86ea16bdc462a3018242edbdebebb991a5bb29e37784844efad9ae13adca1651886fad3c65b9d06ef605fc7f3bc06152764994655bbc26b8dceb5bb47e3c1b86f1f7f4f0ffdeaa47cfe249e652bc7498381109a10a8e9b52c7586b506bb104594ffedb37670157b7f1fc11b92cb5e3b3fd0edb045e7d465f54f1fca73fd1edc2758eb28ad1dcf82fcef082213aabbdcfd5b6ec945e6d20d7fcd32aede3d3a965ce4f2583498d705c3561a8ceb1d9b84c11e3eb0663cc45fdeb136101bb6613fb3e4f32a8bd60419d56716e13d52595ca6cfa1bc2dbcce698de6c1)
(pk 9 29 0x4109f7859f622758c808e6d2155f503619ff3aabcead701a248790fd69353c620eb976407a56a842ea4e3f8ff1f3fa84ff97c7a3851e0ef4a4dbfc8a1679d508777c7d63073fc982756dd8a24f77827ffc7d5c3e99d636faaf5a34be475bb438fe674d7ac8ea1823d659364cf33ac5c2b61ac89ea2569501f037737ac2513d4eec96409b84209ea7487130dfbcefd2e9c37778f43612572175a12fd49c078a212aadc49c121a7825ec9d4e9d8ef0751650edd44cca03497075567fe18cad2bcb26ca6a6501ee52bde7f151dea89d4ec3bd3042a8732834079c47c4c04744f052c372561b84dbb016e19fc2a7d8fbd795cca434b06a99e31074f397c05ee7f0dc1df34a80e9e17139d6ef16e12c47a834421b40796e37550735e2efe47254087a4c49d44ce8278604608dc79d50172e466b696c872b348442cb297d433150124e0e861a09430196546822657259d1dd1055d4be8c8342e029a07f588d3f846895b0d650377f3cc4ccb0ca7ab61))
(br 186
(br 102
(pk 9 25 0x145ee5b8536c49efc501f4300c8504a2366bdf8a31ea2b5b3176a6f701868096462570703671a26c80c62590763f31df656d3511084ae16287e7d8c4b26b854d6048843406f718964d76bab16f722dc5dd12615c20f724d129491ed92d51901ba70b59868128ff83f1aa510a0b888b2c77396e12b92623d7df603e9ea7bca91ed2314ab2c2cae5d884c7399ae7582d5a580da90a3ec9a855aa3f5b3ad19ae752de1883feb01f2c67b49934eaad2c0a4272ead840155eb7b36911f6618caf309aecb01baa1fb84a410717663f538a712573aa08e6365f93814c7e1b03862254c59d620d8fb603e039b636f72112f569e1ca2af7052ed06895c3721121ead0eca018c7f04135b86d0727e241f7659d59c31ff1962d2d591e74ed4ae2e60b2906b1234b92c9483bc69627fd325bc7c826210949ae9e27a58e31e8202e7237dc6344294d034ae53afab12cf8c9e65099092da596115d9c42e26573ab1d6eac4c94b3284fab62d9c6d77dcf)
(pk 9 31 0x5273c224b176eb7e61326544bd62b932b560496e7ff6499ff09b38bbcb20f3b20b320908b2d2c5588e1728385761be208a15995ab47c8a7fdce4e8704ae5020b75d930119f2c3d36ac6e74109add856cb3c7328dec9638f04a026120f3ff77a8f86d01f7a6dcc15965da1c5c05023286bbd39e58d768d479383a89794e56d0d9ff7e651cac3e31d9cc0e622055cc8e73cbb478050fe3eb48fc7a2134780a6403f1cc8fa9c1c651960848ab478282e765bb1cce7663e7d8e60731073db496576f932380c1acb3acd716ec28275f71cce24e3105c840fa4595a8b72fc9c6b21658eb35eff128b3873c0e39e0775f5138c608d3d4ec272536c42ae2bc4eff84e753b450f44d44170231e7158a8d51bd16fca1b0a16e4c7b2a39e3d0e6cb43e7fd55cf448a96299342dcead80f0e3b659ff2ff5c710cec4ca89eb9eca0588ab6c7494272fb9756d05961a58c2851273d29d9604eba4e7359326a8b4c3d139d944147a965567305b6a510d6501c4c858475db562df1881cff8e609ccb2dcd08bb478c4b7b96cdde84af778d7247b5b494eb769547cd7739be420714e78fb2d24d96189d7322ec36ef4a68607273fe136701ceb022beac5c734f))
(pk 9 27 0x6d9946e4d6b1afd48fad95b120ddae4a1b81e9b72e0928dd40e59613d9cf0a966ae097592836d5b2a6c132a1b81ea73a94ef58dc4e2fb9eb514ec233956d21bcd3b2b6a30972e828ca593c1b75fd96f01e2d3edeb6ac37129e039e8c44fa2156062ddd60a5436f52726a3203156ef52a7dbd8678c80c2d2c3384a5544b7957421b455a0a69b9fb7ac26562d3b1f61a6d82cddd5de1bb3b56150973c3ece785f5b53dd96182a3aaf86c96f728f48c486f63cfea9e2c4316fe4c613fabecc75707ae79ed9465e5cd58c226b60dc83d76ceafb2ac0932b9e053413366909599b534ef7c0d8964ab101e031f76ae9dee952d435a4aea26718df8cb13928597c8de5009a53a9cc12a70aeeba55e778c6495ec262a9a64a5c7af4a8aec15ad97e62f7136ff7c360ef7cdf111355e4c7307767de3f622d618cc826327ef48b73e72c68936b69e098095eb30ba7822fdab147d6d6a18fac7cd3e8bf8ac53cda5389d2c476d227891fffb3bd8f8082e6d93d632f9fc08e74474fcba8fad841762e7f9d36167c27364d9d8d6379a1762ef7e52cdfb92925384398d892a7bdc08973da88e63b18bdc5aef4c96f329650e8cad4db1f34f526a5856185))))))
(br 165
(br 161
(br 171
(pk 9 34 0xb507350f53158ceef6b869df57da2cb55e8bd7e826d9560b35dc405b67fdb797d0f5433d52de904545f68edb50ee9ddf920e6edcb5ef0a9b7f51635efdb6cc63ae69ab64a2b06c991dcd825ab3969b78d5ca96a0cb6ea6d2fbcfb54b67574a07256b7b888791dfb27c731893c2c17b78dbba2f091a45ba6dbd3aad7b13df69c65dfb69db7a7efd8c4fe8736858d8b595af427cace94e9b6f48edbe0867722d8180bf7bdeac425e7be96b3f76e5a989d77cda073ead57a4f96a5e55823753c0dae2a9af6cd37143f5aa68b462c9178591c066b8aa90c2ef4fe5407d24aee92b0fce99a56f20da89eb51b13cd7032562a0d9aeef0951c30497b9e1cdce5bd4672b69cda013ddfc6272cfcbfedc8e5af2ecb6b92ae78da5bf48c7e5698eb76e314fda425d8f51cc62b0b93629a8b39ee27f6daa8d3eacbe75217d4a7e6caa9ce6236f6e7f6906a9f97c04b5ab1cc17bff45abb1096bde78e95fc62d21afc40c8e6df3a91cc43cd9754d455b56bed4333b58a4bf0e16b69d7da399d9d)
(br 179
(br 103
(pk 8 31 0x18ef69760db5a87738f6f7d501468e66b8af1cdb43db7e02e735adf1297f0436e95398e78f4938d3bec20d8da2b8a72b9cbe39914e81bad988be5bc856c74b6b3139b45f82779cf743afa47d469b1aa5f79189d9a53c0edfd5c6c4696e81c546bdf5bf6aaae269eddb68fcbf03a566272cd1d27b4cc702b0fea891a42ae272d1a3fec49a9563476c559888b77dadb6397d3622c0ee6aadbffa6c4be245b16f548b6b318848b4d363a695b15aafadbdd8e58ef0e3f5789deedd36daa0bb127ca8617590ac6f495e9013dce9766d2fc4a4af9e270b0dacc2a143df6c62cb0776df5969e56e69a67fdba34af5df8495be72b6db4fc73779dbcd0ab5f8e1623c59a6c765b7e8b66d9ca2d044578e7f4daa6de9ab5ecc645682bf63ab4fb0f19)
(pk 9 29 0x673c8b431a9cda457ba6e995b9c872acc62ffc86373d519c736b8f2d7039d39e64aa3bfa6b15ed2b786b96cb6554f156ff74ad8b4daf7465c4d64534dba992b62c7fc8a96c0466cc7542d4fef139a45a2743797bb740e6d1708905a56cff8c5844e0dd53cb6cd424d36e9acb56bb318a9ca6174a5ac11359d5b22b8b6c1cf48a8d68527d997da4aed40ef4cd40e129d6338d8c5969d6ae9deeb8fea935cfa32154135d0fc57a184aef4ce1a71894e1b36a64731d72a0566b007cd6fa6ba0df85589348486d0fc4d34d6997d79414f1d3a5a3077dfd9a0bac695ce6d21597616dbd556556b78b78a91424bf95518b7a78e961fa320b73b2df4ad1fe9f9d93f6d6d9b7c389faf0e7ca0926054d4b48a395eeefbf0b27b3eecab4e27c4ce21f951969877346d279596659df6a32bfdd6c836150b51a87f549e171de3b1cdb6ab7e1571cfa326b0bc7))
(br 172
(br 199
(pk 8 24 0x2681de9bcf29dfb4f18a9095ee3fc3876853f36952c7bc83a4758d8eb7bbb231f21d675e7bdc06f214fb2a773c9e673deedf73bf62ff7bad87e7904fa6fbe58acb14ef9849f41073dd636f3ddebf6b377adf2b00d7677a0cdd9376d706d5c126b976a720977ba071dfa42436572330406f5a79f4bef1a851f309fdba79f2c5df2a666d048522dc9f25382815d64f63963b517ea91f6ff78773e29e7413bd5ca16dee2ad99cd7f456fca858eef613b98ef7279b5f66812a4da87e7767fd6763beb69a4f0d40edd04f91d2b62d6b855ba50eda8d274061366770eade556758e8d82acf8296f82e3)
(pk 9 39 0x29271f49ce7fdb9e9f9ad3ade413ee099bb1884a01aec13ba79f3cf2611b09db42ef7608a44e8a0dbc8c5ee520912b49778e1a51cff718b4914d6ef5f6ad5ba5bde4a58e75a6ecbb0726ecae6d4f90438fca13159cf0aa9c53f7ada7095eed25bde9938ae753f256eb15f746214e75a0cac2a56f2ce955bd055e7ed395c48ae27818d82e3a5be6ec164d6fb1d5d7a0390ad96da6e80eeb2de3b8a0193d3e407cda031327d58bdd340e5bcce1a8ead57601858e81ce7bdd35b4e5bd6ac7f227c76f2ef3fee729ce793cbb0e7aec9f2799ce85b33b10a99c4c63a7c5ee6d3389cae2ac0ceedd1cfb50eadecc62b96a6a2ee1fa55ae35dba7fe070a91f89de4f30589d6f8ed35166b5525674ffb453558183af22d84970852069f681635b36bd6ade869f3185c250f0b871c6b848b4274fb515a69c56dae15bf40e2da415758c60a9562ccd7b5c2c5ab6f8193ed3a52294915869ce2b23887a6acc7d888af6c16959b22ac43d3516b38694f1a5509ad4a8e93cd2b601d991f99cad143d8edb2b73434fd3812670d9157da74ecc5c2db3584edd1556f4e9609dcb780e3b6a41092939ebd1b5a40327410ae3))
(br 178
(br 151
(pk 7 21 0x15b3fb940c6bf79dd04aeecbe96f1caef16f9327eaa8e5eb62dffee72ac117dee29fbe35eb258bbdf8f7038581939e4284165c07272f5b6c701c494ebf6ebb1b33bc29adab3be91e4eb036fb75a44eec469ad81b94d90b14b65e95aec6cd92db16a56561d5bdab0b0535cd)
(br 215
(pk 7 27 0x3ff3b1c52bcb7b89ca15b959589beb1dbbdfbe538eadd9ff6bdca29c240cff33edda7369de6a4e39f0e7f11a74c8a303b33e9696f14a36a9bbebbf3b82c77ef572fd3535b568d4c96f3b8595c5a73148ffbf9ce99edc0e3126a559f3ef2fdcf76216ce103ea5662ddd2bfc89c56efd8a9a84ab7a6b39e71595ce9bbd6d397effc1)
(pk 9 30 0x145b00c2ad5c3a4103eb4e94e735a50e3f42b4dd8c4d91709c57d23a318d01549cf0e50352cc734275774c4ad4892b60517ef268ef90ec055769c13cd0d93e578ebd257a30d9d22649e6828aeb76f3de9b4fd778d39327793e1b7cc0c33c1572bdbaf4db4effc573481a0ab60a7317cd24e9b10bf336ed9f1ff9a4d5bbf223ed87313ab8c40dcaca428b1d6a32be280e4d05ce2ac318a7cf01fd31ce3241959cf168992ae3453af33accf9bcf4ab74a703048eb074ab74bdef00c74a732b6032b58edb53be1fb549e6469fce62d3ba6a0f10bddbc55afb4c5605d4b9e2d0c6821a72b9fcee3bc0d9c6bcfcd429b316b6f4d462b59abd53bcae4f9d29ff7ccef956e86c7415705fc5d81fd3ef4050f5ebcf7eddebb777a9758631ad2869cce0e6e96cd045a56c0cefb4e38fa64138fc319a4af75b9cdb62b232ad2326673c82d20e01c06a4318ab2bb9c9f171d607ef1d29df69c52298354b84729cf56f7103e06b36d3a651ab8fc558a6326f9d013ac1b1282156622bfbc57fefc95b188e61a743f170976b372bd3797eca72b1d2f3dee16fc0555d2d5aab79e758e9e7acf69d2d9e4bd73c0b04db4b176e74cf37ff7d6f91d355c3a566310f6d395efca4e62cf69c146c2c4eec56f)))
(pk 9 31 0x718e77fe7be696c39ade1618ca75a842b73fdcf73a1cfbd02be794e57a6ecbe0239b7377a39f2d80d7a5fd985ea91d1d72b0c6ef566f75d861d304263aef6def58e6b36d0e7cacdafa39ee31cc6c1d6af79ef58e6538b86fd2b0d8a56f36a0859d8ae7fd0ea3058a57a1b56c57a32fa3202f2c2562da4515ca32bbacbb41779d8a3556ebf99e40b3b576d3a65050e5d914e90ee2aa958e64506a77de857b32f4ffcc20ed63ad8e976a32b9df4a65191237cdfedc16768cabbc827bcfe59b0e38ae616b857c746457615ac3f7b82adf35cb7903f7a6823984a0ada98fc16e79ffbe6125d8ffcbba37169dd1d8812a3f1a86f7e6096096f348ad98351b2ec1259895de1a573cb7ad4bbf23fb7dde3bef48739e12b5cdd2bfb80b8c0bd21abbd7b9c687e29c6c29387a77ef99e7b697a368de94177ab37bc30da7912538e976821b4acb7d98b4bd048aa32b5072084a872de9f4adb9bb70afbfef4ef5ac625d81bf638fdd3ad4318de8597e9f0e7e786d758d835c373cfe39a56bd3a53cf96c0362b1ca3330ab7a42b36852ec7338c8fc76aa18c061b7ba5b820b6bb564563a8c24aedd95)))))
(br 146
(br 119
(pk 8 26 0x1a2c734fd5b7d12f58be3f939aefd2d97fa4f59695b16c1157bb48e61289d2b3740d82062acd704e061cf76ccb3cc65aa0836fea8271cd5b4de31f2b613f135ff697e35f145627e7b1b0bdbf274c8e66b16ed92b17bb9ba396a80decd30e2f89efc9aef8e6ae6e9ba360301c9ce81bdd865f8057a16296d0fcaa7306a3e5d95d2cca4fc0397cc8fa963a2cbb38c071518b48ca2583938484e71df84fee13b584e5581a57258e327dd09ce6261e9ee4fe443f126eabbd8b71cdf0cd7e39b7caa049d0c273a17b5b082d05b602654b639904d6874db69be63d357ec5ed22fdf82c9fe939b7c6c0d0b9b045fa1236f0b6cffb4bd877b7359fb4b91)
(br 112
(pk 9 25 0x1aaad20748a56c93dda5c57ec7db3b3ca69f99e6331b3af397e7ace33ba96906ccc76b80eae3b2367fca7598367a5e219e8bcca91714b6f936e21ec10a47bc6074fddb97c369aecb0955ce959d806d212afcbd1da09c774a735d6a2bdba3d694792c7b13559134ede2ac8afd34bd51b8a9dbe367281b7bf28253d0f79efcc0ff1c1edf819ecdb71d231ed61c676102fc504ec6106d4eca6d935e3bfd4331d9e5179858e1a30e9479cb1a25b4f38b017bf3d690b478eba79c03314386cfe7b0aa443c8a6dca246386acd226b92cc9bf47d059f1ff292cfa74b678608ab35c5fbf1360b3807b55fcd92ea8c748e91eaab5998eaa5fdd0d984d7258bd2dafd077c59b5e6fc8858a5b22b2d074b69d7e7663af40ddf97fa42cd734d99640bdf96a1baf1dab9b62b9565ec32a8d38fa3e1c96c2efe6872b9fefc361409998085a3cfee879378b6069ae5af543e705cbc97550eee6e7508de7aa1b00cccc7610cff359d6299d2394cc042d66990d850ed94da30f6e73)
(br 105
(pk 9 22 0x9bd4dd14e36176964df8758045dce29dfc8fcfa09aefc9c59bf9d008bc1ab33dfecdd3dc31ff2f8ad455734d47ff9cf1810cd9ceb0c0d6b39da4e573bfe7300d7ffbaa3b97ab3068fec90397a6b914b2fdc3f394bd2c5496ea0d34c9b9241e399cbced202df2861c0325a6a1c7499cef30b8b0bc6ba58e9a5ec872d09f53aede92dd991e178b1eb4a7e23f071ed76a31d09d2c04f2edce627fbbd440f8b5fb5f2955f45c49942ffd21dff3599c733ccff1c6bd78999d1f35e4a6c55534ab9f1561231582a55cd478c8ff24c939be9ad05b23dac887b31604d6c87aae5d3f4d5990e9a2c9fb2b1fa96a165a1e6f62d557bafc7b6535c32fc2f75b33a760e60296133da025f523cdb213bf96ab395850f6559ae65792b5361a4d32da1cd7766c6aa33fbda8cbf58e4508fcd71cfc8904b59a52c35ec6bf016d48dbb7054d76de9fd46bf364b202da560db292fa85e2281abe1665369fc5e3606fd373b4bd9b84ecd3347b0776e792580629bfd265ebf30a592aa41ecbb55f8347369259d91)
(br 98
(pk 8 27 0x1a44c886ce30a9145a194674914b21ab8af7e1e66e3b8e34895af38b5375fb7d48dbe50aa6608599bf4258a6445bea695c55afd1f0339d158bf43559b25b380e73df92d1e2f01bb8e51b65147ca2973a7e334b64534d8e9976215db25857b5762151615f940c8accb662697850f3cab1858a7e45156074ce902f6a1acfa5b7d1e44b045af4e57b31a1b753f2fa69652d8b4d37d9b5f9ceb1b39baee0a63b29afa8570ab7ecf6a6e6de061b8b7906fe31214e6ead6f9ac7b55520d9d0b5377917d5f43365195346e45094b65755417d786ccec42d9ad057a617368bdcb3250b59668f5398e55b58f904aeb30567d557ffb23ca40c53ce3b87)
(pk 8 32 0x72b1dce876dfa4dc2a96c1606f23134bdbdc0a894c2da7291d09c0c6caa83d4c0fd2c7ed26cc7c9556d8ab57007958522ea3b0196615036a9c64b1f72774a3193e47546dbed644dd384a147b090e7606f501c3bf9e906c6134f94765e3ada984d63b2f448f28ef6f031c648e495f9cea871da6db23cc89ca5e613c9d8770ed234d5d8e3a8689b3fda9bb6f2b854450316d5331606cdc351a87011cce989cddea2f51aab368b4e5032cc1c5569e9cdac94b12d470fc2f756b896e33645a999d8b5fd6c4aeabb137455d65b0066671b6c5595cd91a62aa317d1f8ecdb0448c2dd738ecd903a6c21fbf99a1c8aa32ecd91d8e60247dbcda4d9d11fa6f2ddc2709eb16506dca654dd964f6468b0a67)))))
(br 151
(br 119
(pk 7 23 0xca06b3f2958e7fd11fe53c43d353ee384a5b4d8e5169f96915afcd627a6534efd84ad5a462ae16c113cd97725b74e2d3295d04e591db1f4e81606cc25a5af17d6c2d489cc39fcae9d6a56b6d358e6b169dcd336e6c4fad9d63d7b9385e91df)
(br 112
(pk 8 27 0x2e776a7bdf9ffa69760727cb2b335d460bb69ff06f94249a4dcca78ae47e6bacc9f3fe127fa115e72f3a8cffd664f84cfc4fdd1fc13178fa85be058ba6ceec9509fcce4fe76e8360e5e1e9ba053d01cbc8fc9fca961373a1a84fe7fcae120a770b87007155386c667159ff7f033cd8e03c6b2d8b6e5cd37b8ff36758d3df2ec173d2b101a12840f352cc5e073b05c3939424b7289cfe73)
(pk 9 30 0x65368e7164ef709c967403df2acd08fc0ce7b9436399d82da60dc3a7e2bf782a36937a49bf72f48f1b23cbd6e986545a5b15b6996ae7c126ddcb559ab891efde7992d6a27671be7f1eed7958b3a51aec5621e4b2b4d91d8f4f663ad2a9f8da09cf3b9790e16a2dae73c960bb34b60b5e892b896ee9fb1db677b39c200c2a4eb54fcd72c9b4749f9558eb0a6dde7739e5e867a235fc96874fc2cda154f82a68bde5329aa1c2adc21475c8b94b23ac1d54a5ba4d739d1cae74cb75f4032b9e6b2ecaada9696aee0573ed8af8e17a28651bb32ccda654b1e40dbe7edaee74f07a767759aab1cdf4fef1dd665eb1d6a4b2b890bcfd848b5de0257a19e81cd3221ea59661b48b758e4577a192df36502ab9de9e2935e3c8d0bcebbda50b65781d0dfb4882a3c9fe458b3827d2fe097acf9953cee3ac5897ba03b69ba179fc6e44653d4f85780b694e75d9ae4f8d65e4ffd89fdd3f71eef4fe1734818eca93)))
(br 166
(br 154
(pk 9 31 0x18e362cd232b43f1d8ab315808b449d8dfba3d42df1bd562dd2bd667fefdbcf40f9d631152ecb20ee69db4a450b30ae3f77bcf0a9e922ce41f9a8d0c12f60d838f6b396da486128510c6d66ec5f32ecb25e8ab094c23abf1e869e9b7347be95eef51a181a8ad2bed1881b8e6bbb27982a82593a543f3ba4b7e1debf7e025a0a96c5dc64872fb64d286771a53382a5b0958cb2459589b728c53577b8b48b52baa0a3a86798b2fd8e75b7cb25567aef257a4ef7b31cc41475485a77a1f8b4125b52b3338d3630a0b429560abb82caa240e4535948a59cb3c778fc559dd01f43f056fc520a7b2506c25169d3b2d4eb639ae96cb243675f82f6cf7ef4d20e3143f1e6ee82016c6bb68905b3e2acec88ce43b56dab67b8cd0c5836d6770f3cef4852190fdcf4dfef61ea751e9640ea33a9654682af37ecc131e6c93b96c2c8aab0c4b6b52cb7faa8d047bee753a816c0e263d35a2ad7e59123cf077b1ee25ae2c657b694dfdcdd697e17484c4a8f9edeff30490f0c92dfb1c7642b396097ff33dd7eaf1b0297919068ecbd05d99d058aafb46df15f7e3bc3d23a5aac90d7a4adb4e3abf697d131567b412c899137)
(br 119
(pk 8 27 0x1ff7f23e6a65c7f916597a824f3647ab334ce78b58e47b09542c662f4c9fd7c5583f4fa2e3c3f36d932b639cfc2d4dddc379b696b2cd3f6505c22c363756c06d57723e7f79804ee4e13b2a7e69c7871768f56d0e914dd97c7375ac94c8082fe85a150eb9eca0b612c6fa9e3c62d32612f00938ca373d80d664f2ac3bf601278f91e02c70bf71ee09b32ab374889f0cca2cdb824328791e74d2f4d431affca00cc27b9e95b7361763d536b16c749b698060d2713279cf16026dc12b6ca32cfcd7be278bf73c25ca024ec700e4413819d0069f0cb51d650e8e73f099e8e781607a49bb072ed0cca4f7b1cf328f18b913d84e682d14eead96ee1cf189978e7fd17f1c034d4f2fc877f6384a6ed9f3bab69a45136b1edf45fdf025f9cc02659f8df1)
(br 105
(br 179
(pk 9 33 0x59807aac4ea9540cb316690b139b2a333b9e39e14e87ac896dcf67f5e494e9dc3b87e652cd2556a6c2992df9e789a3e33439a5fcaf3d8e7810ec6c73c9de61945525c7148bfcb97fca5f932fcff8e72cd2b4b2774fc0702162ecbed79fbe6b487cb3dfb134b8acd32d9eccb34ac71ee75e7ac81c578cd5b019eb9e72aa9cc7f4da56b311f8d81dde862767d3f65b50077da69152dea35c7e29656de9ae35c0352cfa4a1b74a02db6c6239eb2bf196572247ef9ed328c48af3c8f6d8d2ed632fb9706ab6774d26c3dbde9b9a97dca67133ba6d50989477d572df8bedd22cb9e5d9957fb9b1cbf09c79d9de6fc944f2c7fcbe3b3299ca4d919bcc7a514c79dc98cc798b97cf4bee097bf7dbb23cdf27399be7a29244be8fef3cd3476cb0dabc337784a3d1ce3e0f64a138f3d9cf72e9a39fd0ed7f3f34935a557dcd92b4bfdbd09c1c6944c8a3982c644ca592444a7ec77ff9877bf4f)
(br 188
(pk 8 24 0x46f2bf82684eb72e29c2b1fc5c9cce05f7cbc7b1e85fbf172de34ad28f4b6a32bc9826f68a3d9253b9f8db120e0972c30eb273bd7f73c271d96b678e6e87af71cefd0ce87f12bf2b13d1cc7462f7025abdc7473c4cfe34a06ca0bda95ebe19890a1eff72850f5bcfda64cd36b497afb5429ab6234ad27bbac524cb5152defa2c7f772d412bf2d9ee6d65048be1c138e55093997da760684a28f7b59f8240c8846948e6ac7e67cf7c0e43f6d38b8e8bddb0172e127741bf434f)
(pk 8 33 0x36f556d41aa36ebf6c72cbe6e788fc4c49677e656f80ac6456d4adde8d1bd2789efdeea7e870f7f3d24143f592c64f553fe7b2c851897605166fe4eaf2568d43afc2a2c85f3cdd27c309fbd2fd667a1b49d94821a5f68542577a872269432c97a5f011ccbb43f06bbd1a53284a3d5fda8b2aadf3dab372b2d397c765e77ab36e915ca0d2789ce93627247e64d8bacd5b3b93c481903e3a1ed997f588de806e7a1bbd489ba9ef3dae1d72b1ca4f66598909c34d71ed658e6e93014332a440bdfa78bf2767070277fbf1acec1a5979e9a700e0876cdfb18a187428cb22163ddbf72e171d2fecd3c5dc39fb0239e02870bb1cd76e9e9f3d21d9f84e029fa18ec48d2f19e707e4f1d02e6870123e7e1d3d3fcbbe5f7)))
(br 98
(pk 9 32 0x49407d2dd3efec064d4f375952265979b9d99b41a96cdcb27743f48bbd3281cd74642a2f1463bd2064d4f752095e77877b25686dd0a9a5207e659d1ba9ebb3e6437b6efa6059d97d7e4f1d0da69a65eb6d0f7c1d8353f1b4d5f97a01f84a372c99d965d90adfb7532e1dbe3a2f3589fde9baac4aefc9e1536ba853a84a3a0dbdbe6bf30b1dbe6b77bcf3f7a412856ea6cf4f19dc6b3bb24ebdedb47dcb03e524ad7a0bb31691ec243b6f1c6d9bcb635bbd47043dee81f49928e4653c4ad662cec7700d0774da0756f4bd77a3d8d8e8f42a1ddb40fd4041a774c3bf5a328d1c8caaa7c9449e7833215a18ea5b72f22c71b2ec0e03a1dec0971cf4ecbd2978df3d4373cc71ddd107d6240ffec870a24a6e117363d5559b1cb253a4c215a86aa69122cc7826e8eb95a323dc3f433323e5b1fd7cb279e0491756504aec743aea146531c582bf6d27bca0928f495458f404df59432f8e7b28e785efb5)
(br 194
(pk 5 14 0xaa6e8a8cd25aa3b375eeab0cd43d924bf47440fda619b64eeea3b97b0cb3c7)
(pk 9 30 0x1ff74032727e7f2f5efa4ca69758f636db00c36ea0b434f6109c9faf3e6bf3d8500ce8c71b75278cdf5960d0b948ddeedbcc0fdcf77ef93414c2399fe33279eeb1836b6451fc588aef72e995f1d78e8734caa17be3bd9ab19953f43bbcec8777c94b7a3eb1c582a37ece57251d2cea93d0c062f644315c8a3e6156c25156aac72c81c5915b524b2d855c644d8dbdc0ec75524a05e11ccbb27ab7aa305d98da2a8c9d32c80d5b6b946b5278defc26b54913a4d936fda8d2b45a4ae477cadaf937324f1d79632fa2d2d9b67f8243fd86e9b22a6522fa5685ddce59f82e1c7643557de1ff2709fa9d46e87f737c6c6f9dcfc9fafd328723bf6e5759be169fc89eedf3a465864b1fee07478c5a4764f3ec8a8cb2153cd353d37795a4f1db5e7d6cbbbc601e58efb64d8b09a6759a619de2e20b61661278c532f19ecfe04343c062d6ecdafc17226177b03f3a677cd49e3b4b7be0b4d8e679a1c04c2cb34d0d2dbebfd666d9f60fd0c733fb4acc06bd135699bfb601d56b33fc5b0413efb74dd0b37439bafe0737c6c2d758061b027a678ff7cdf75b2fdcef32cbc2a6b757651ed269e51ff1961929989))))))
(br 171
(br 154
(pk 8 21 0x528fde114bf69ac47ee212f0f79352d3c336c714cd38e7c0ac171db0552c67ec4dd2d4eb2dfa50c622cfa19f7bb91e6ba3e25ee9b7bdd89853f3ff73a3e579ae83d447e3dd6ca8dbd492a254e0b8111f2b0caadb4d0b4f14a7e3169519df7077316bbbcdd071c57b7eef50cdb8271f3ca71ae743ba53e696e81ceb1d0d0e58695afc95fb9560a780e74b2b54fc9f2a866562aa76cfda99f1e76ad581e0b7c750c9edb2d4496467ec48a51e48b5a31709d63aec5b4ebed3ac317a439fa767cceb8fc2c52d81d5749aeec57e594b37)
(br 189
(pk 8 25 0x3b91c77aa018734563bfb7770bc6cabeef5f10e786daaad1376e45035a6f5f16dea4e3d400b4ed5be52445b17092c8ee9cb2d79b8a1e3562adeb26cdc363b365dc75af6f91ca45c3e10bd0fd7ac912a0d3158ab411ccb2fbc4bda31c6d5571c294c9dd3673ea8e641ea6b2f76cdbec41b7780be96af71d779789a1c74ed7031486b56db4d8e625f6e3683807a474cec4062e1d3d47632b07fe7bb527cafe63a1b0392b4b6ad0cbd35cdc5cacd73a53d8ea1d6add6d38bc2556f5ee3ae96d1c7abdc0eda70197db21b3de761b2577eeb4a029bb25677820bd2dacbf0fa4d0d04ef2b3cf332582f7e7ffa4fa0ef72fc6d5bd3266ec74598f2f809b92c41b832b25)
(br 119
(pk 7 20 0xdae78b2ac13bb6c73195b6aa2f4abd682c73fed21a3bdf877b70e78db1c9e06cb6f9a6a4f956089b7c5aedf8f1278088791555af22b34d7ed29b4d3bb6d351cdac6d639ff7fe2962f4c62075530a64753f76edf439d696f7395d3bfb5d88e92cbd348b37)
(br 112
(pk 8 23 0xb403673bb6d550e05fec267f4fd04709a677d27ccb5d23678c4e1c19fe7a4d7017b3b77ccbe025ead434dc4f0162e3aed4dc06f7d3ce23fe21326d46f1a64f358d0fa47643b280bc2bf178fff75b469374b0f6fe1426efff31c28f834ca2f278cb3f4392c05ff0b52cafd0d055bd4b663f4d3e9370d80b88ef7c671fc5cbeedc0e8fc709e7c4c26df39cae77cdd669809ca4c31691799669cdbc711f9d9cad3b79c52c34fe60206dcfe3be739aedbc77fb155fddb899161d49a4d2c238405ca73)
(br 105
(pk 9 26 0x6d1546e093ed0ee6b9c34e770b1cdde3ad3e2f68cb2f4d7e5f9de53a40cd3db8823635a53b4a55dea43b3f1d0dbf62e16bb750c7f69829627992a3ada33e58bfdcef52aef3fbcffa149b46c85682cb77b9cb24c1b0ebf838170db9e56a6c55b6f57da958a6fc2a8287be3ad056f32d386c1b312c9cc58c6d8e590e163b6b740e7fc2af614df9b50cbd63a5b4ac2aef1cd07b702ae782bee1b3a51ccdd4ac11968cf62c9d430dbba75bbd1d29d0cf6820676f7e4a9d626edc367b03aaa68e6bf6995f5b50bceb73afc9e9a92bdda492cfce7edcfe9627914ca4f89ed72f9f40c6d03f29cf601f552863db349e4b697f1942eea452fbac01b3f38db9f0beff423ccec56bb8fed29a107fd4d89b68b1b4ff9612dffb7099f5fe4a2346dfb5193d2a6993e7fb942c1a01e93982e6b9b4315e9278b1cd9f414950cf36eef85e07019d66d3f694e8263f2fcc50c5f3dc5ac72a24b7e9e4a868e78a7a9257bcac9696d0749be7f3982c96efde00c968d27d05be7fd21c3e788a0ec73af6e3afdc39948d86639f2e06c971ad70e683c758e69e3ae682cee3b0d85482a4bc7bc79ed34ee6399d6c720f6dabf3)
(pk 8 25 0x34badb4edbd63ab177add79e5bc2a5e9ae290b7e8d8a6fc207edabf0d39d2ab12f50cd75906e09a65657a0b77e6128dd3cfe6cb3331f90adde8f9473f2f81c7404bd373486e52c94dbbcd70b431cfea034d2f857e6590103bd8671b04bf30d1f50f492dd62877394e3a5e96654eaf3dde81fb1012c175aa94eef738e978366d2895b69ca40ff32586c9ff4709ffa41bad38eb2cab103bbd2f4d715e9e6dbf0eb07012bf732080cbc524b95fd9de3b97e76526e2d4d7848acd736f826969b6cb51dca97a024ac3f1d14af9a434ca2f6392e69c1ed1b129fa168f81d7e96269dd1fe074b2bc050d2a9f))))))
(br 186
(br 154
(pk 8 26 0x1f45c4bd2c5b43b9c8629d76a45b3ac12a17336c1ccba6c764cdcdb0d5fbdde7bb257be9b82b899d0e2ad1f0dcedcadd3c72c57fd44b12f6d965194306bac108f0727d0e2ed737d2c56a363af3bdcc4a10bb8a6a0d438b5b66d1cbf46c315d933a5d305f0415e7b9c4f37c5edb07339bed737208136c6cf77d31eb41d3568bab12858fb6188504a5d8bb5f9798fc161ceb7b9e815660d396fc36a324bd492c3b1c569d9d7dc37df9f9ce32e4d1f4c97a27dae27c5c4b0739c76160775713ffe97c170227cf4360d9ae69259b904250386cbd5a9b424c7dc5d877a61cdd5a81c343b7bcfc260156c5d1a7f84f75e30395b05f27e8770e01b18ca647d9fb9cda999bb4782e2cbe6d3a7f2a9)
(br 119
(pk 7 21 0xbcbb160b024e9f899b4ead26bbe43ab77e2d1142e54bf9b007f5bfc4fb0c4f1e9cc6bb8afc7a954395d37db839e9e4e5716a1a6d3f1cc4f6c0d3093dee86ee6495cd35a84eeef73648ad63b70d13afb50457db2f49ed20bb31ca4f69c2f6b95bc5b1558697ae7b974d9acdc22c37b9ae4f27ce79ad940397aca1ec3834aebf3693c36aa35c0dee37694b)
(br 189
(pk 8 21 0x5f8c561640fc365ebbd39e4eea598e7f50b0d37cf41381ca9a44e1b2f00e7e0b2180434b34f4fcdcd304abf4d3255f836b32f24a021b27be9dc2c0c178940e2d0104aaedccf52a4cd3ee069cf0abdb598537ef769928e7a3ab656c4e27c49c0ef3cbb35cb2d239bb727898b42c42d660635e321b8ab018f5eee2b58609e07c654f4d460736a1deed295138bc06bdc902faacce29e6d3b4c996b8da52837e465076c4f1bc94bf772f4ae866f9fc629f8d97e4f43958f)
(br 203
(pk 8 29 0xf194e7f97c9f3f834e58d1d54bc65f36e7fcecb375b4530e3b22e7aa124a2b66fd0fea47acb50b6e64db2ac1d8b4139f1db67f4d2f8377c4979c7af4d589a6cb72e8fbe97c1a05cdb6a1016700692a796bd5de8b2144f9cd0e9f9ae3d3683631f87abb2727caf7ba6ed6edba5f06c1bb629e6d24bf59f17f241ec94ab09d7a5aba9cc5ef7a012ab2549fc2802145bd3d2efc3989d6a6b8f4da870105162933a7e1727e5d859ff9c75e96584f7c4e5e0197fd437880b324c9563b31fe9cece035716fe6ef080c558ffe7c8eea99294d2faa8ed047f6765be898a67e0b4cc389ff3ef942d29f97a7f189ae3ff06b64115cdf6cea1687c4ea96928aeef5d49f7ba1d3f32d64289e469382ff496ea52f706bbdbf8f)
(pk 8 23 0xeaa35f80dfc31823d4947327e76cb67c4fdcf05c90b2e7afc365e39e5a17ba8b6a8f7ea1b1cf656eb2c5e9b2a86ef8eb4d67fcef3cda1b3d30ba66c60d97cfc2de7a5436bf17aa869cecb8a61c9fef8e75dd096c41c9b36bf81a6e39fae92639faaaf6e738d7750181bcb9ff3f86efc9c13bf79e9510f149ebdc1a399d5c4da5786d1e31095eeca5ff6e271b5a52d09f24568bcdc5bd2fd7b8e39e270b44fa84e7fc5e1aedcab05834155c6506efd92d213dd06c3)))))
(pk 9 29 0x34a79544f26030a835db92c330257313d97ef65893bcffc382e033689e4d9602adeacd7cd413ef6bdb20b84dfe3efcfbd0e74db6f746b2cda43c7e283f866878f97cdc4e275543eb11e4bef659b29abe8ffa34b79b29abfbd7c47fcc56acdc7f468c45e17de033b76d12e1c3fc3fac2fe2349b9e994f69f3bcf67d3e7de2f439deff8f47ff5d532ee942fa33ad5f5ba1b958da06aa162cab8544e6bc4b8a5b3b3d667629ff2b71e62f7a69df55ab133fb08bed15d3cd94647bf9a6a2de97dbb847a03256576b9f32acbed5bc7b95758603da9945e274afe6591781c04daedde79aeaadd42f1b18b752a5564e36618759bfec9adb3388dab98c4cb59aab91974a3644eb789e2fef6fc803eea9280c92b6449ba3b76ef701ba9d28aec2315cac54871797e6fab0ed0f8833e7155b09b7931565385cdb670cfbcdb7ac0d54336c0fab0668723f15754f0eacef7b7741273713286c1)))))))
(br 180
(br 115
(br 177
(pk 8 25 0x3a5732d7d7ace5fc8e5dd65f671c6d633d6c379a38ade788a4532d2321c5229fac768beadcda5bc2532a564a4bb485a43c97cad453573ca4a5bcd9f6b64d8b017c9e5c2db251792b9ac6f9f3aabc5ba3e085bb65c564333fd48c5793c46bfde33e73c8c2abf79338dcae825359a4a5f2f3ca8bbc9a2a8d7aee4173e8cefdcb957bc163acb73ed23ee99a64c949293da45fc43b725991ca5c45a172c7b7992e785e2cf72305e6f91c602fa5785be534b79bdf23d4435e591c5a5272aff91e623020bef8be6605efd2a4f7158a79c75a3c46e7a128fec767ca3ca42dbe75f76d17c481d5f125e0936f78a537497feb61)
(br 161
(pk 8 22 0x755f1494c7435551eee9855cd5c554efeb2b167d7e82fb4e6b2f3279711cedcbf49dceb46556ae17b9e39d3cfa53accd63af72f0c5735df2857c03b18afcb9f61deb369ea9b4ead0139eeae31cbf79e98d45a8d5b3bac62ef3ef71c6619a519d1dcf773dd3f205ec7f33be348d9505cef8d309b2dd650581cdbdb8e36b1cbf55705febdea25d8ea6bcb7ddb8742d87bd194f2f37aee48777b4ade18ce33ec25ee571658e6fa30d515dac12c390fce23810b5deac7de3cee44b7d56f06ab9ec8358d0bfd64d5b8a6f596ee273c25e50f4c1)
(pk 9 32 0x1b7c1048d5beeddaf17a3d669a2ce3d44e86141773324aaf21968da73bd38eee786d28992a991e179d0d458127753f587af4c35525cbe9abf7edb856a03c2c5ece0b45e4d6fa916f97649b6ac71503b5fc4ceef38d25331b9c05de719e6899c5bd5fa8ecc4d7899c5ac7384e2e781779beb9dcadbc8aedd36d781ce377a3db247adc79e2ef47ad5a458eb00d10d3806cce9be5f8d4f304b777a6ee473d4c43e823cdcf11539eef16f1e3aaae9ddcb93728ab8cb773642dd38b4ce574a8bd845726ddce3f587316b2c02f2b3e279b949438e8bca37bcd92dc2c7bf9df11477f78f38b4806e3e700a3d84339df9741763eb1ddeb5312eb539eb9228dde4ec30effa2d1f76596e5c0e82c7711dee34dd53cdce34d2d8dda478d7f88d477e973d1389d1cf47df53679b69c5a7b73b8351e7e6e48702025aa35495de2f693ff571c7c8efa4af1e15f7fd617a4a573bb089ea37c87e5456a163982a35716d0d685b9dc5dc151abcc3972e5c03c3af95dceefb3006886ae30bea2f3820ab08071a9791beb65)))
(br 105
(br 143
(br 183
(pk 4 8 0x95fbdc9e154d73a5487e652f)
(br 114
(pk 6 16 0x2ffaf9ec49ff30db4b750c7927bfa8c8cf63d31d0c1cb30d20eac2fd9b560d650f316aa5fb90be1a249beb)
(pk 9 27 0x3567428854302aec749ec77f0231a3ff788dab4d2f9e68608bd8197262dd197a036488c14f783f3ac9f1e2ecf70fe425ce892cc20f3cc0c36f1f906a1d943fe74333fe79b2483dd9089d5f36adb62d7ec7f0a6578d438b7e50f961d150697a6dcd236234a821146f9509d6c71dc483386464f02afeca29cef8f659e60899a847ae5d1a147fe1cb7ae17ac1efe618daf586d66f70a5d92e5390e1d0aca054f178578527ae50ceeac436c76acffd477e29d0dba0e28e18690e055f11994225381c758e6db38be6787c150d826d39d52d81bd84baf844dab9179ff80c4bfd8cea708be8f63ac64f2dd04eabf639f3f217fc8510f0497a1a01c5415945d9d08c24ca9efe2e374368611091d4ab9743f500cbd9217ed93a870a0acd26b750d051ee5c7fe1c229523024bd0e5f294172e9a334a86c5c7bf412e82238d02978ee250caa1a1dd7ca3e6681ada02afa8c878a2be746b414ea695eb6394f723c81be65ba886d8ef621c541a2f35675baca4d1d17a1a7bfc7c5f3b8593c3aca052f199e6f5a1c2f3bc2995cba1c8cb99b0bce17de7)))
(br 178
(pk 8 23 0x5c8295e6bb5656bc97a5d81d824b874b25122de8e0c0abb0e976950d39d351b740ed5cd106d76d3e9556b7adc5f3a4b95e5382c186cbb2f425e61d9836137e7cdde94e57a08fd855bcbb3ff519ae07f707445942ec26cc556bfb3832cf7c0382f73d8a7074d827566b994bc436726acc137e2e143f1d4948625077797ebd20d561641556951d6e94e5ebf6bf09030dff98397a5d94e6bbf652122f5985f4ef7edcaa2dfb711e382588b95ebf6cd9bdc0e86d32b20ddc178f7db96ed215efe15efebf3ad9766fd839db8116f399666e81efc1806b3825dbddab0b4b)
(br 177
(pk 7 19 0x8729693f849ca5ff2fa5a9d7b9b4030e97ac972ea453e5de04ef012d3c9fc75b27d9e47473b302407caf759955fb65b7c07c895f2acce67d8b4cc7bbe6ac470bd6e71ed55d9ee47e8dc8353737f59bc9b5deaf2cd547383)
(pk 9 30 0x1040a8d66bfa0b3e21e699763a1239825e49bc90264bac036675e70eace4b7e21bfaf4bf19e97794646119fde5de3a5e1e9dfad46f497557d504d73ad0c04740c02f185ea2fe9659bd9e5deca03facf59fca76acb751a190dec46170d9736676e1a0ab28e6030612cbd7eb51bd010b95e430a6fcd65fd11a82a961645373a31491bd6b3093bf51d6743a8d4750d2b0d84dfb56d25b88e0ae40aa6cf3ab7addbbbdce3d1c37e2ace77716f4bfb33392cb70d06af615e864bdd06bc86c6f5663a0217831d7bc5e4b1d41bb72fc2a958bc538ec19670c74fe9a5bf8f6395ecd3168f7ab2d1e83871fc9683c77f5874f69592d763d8cbea4b245b5fa6cf3063a3842e2ffca6e8cb7df0744a0c8a733c8bd377220fcbd65c9c27159e76cee1a8e9e48c09e41b7bbabf9cbdb90604df013a3571f171eb12edfe6573773dc9bf3de2dddeb333f2e4b178683d53a8e9e475b33ae5cfb1692a1a3ff6e79798cc83ef2a91825650b71ec188dd90d86b5880daa966720ffeaf8eabe7db74f316b24366ae0c7a2325a6c3bdb86a7312cca2ac1aea83494b7095bb0e3f8e9b5545ae72fc6a2e5c9d46a234185ecbbe41843dfc2ac1bff6febc7))))
(br 110
(br 133
(pk 8 27 0x5f523e5013ad7e3ea7a59f55e11a9c6e7d15c4953ddbc34abf66d1ef28ad72ee89ea71f70408c31cc8e2d519afdea6e0c8624b0d3deea32bba8476a17af1cb0624dd78dd454faee0a8bc730938dd7cb7c8320d6e3ecd3ea17d94ec7aa549e461a707ffc36eff9c7106fd665fc19664615750a0502ba7e50e2f5567fe066ba8d7e3acbd860713d2c16ae373290efa7d7fddc872fabcf2e703b7e6a056fd8cf28f8f932790b360b3badc242d119c7040a860ae90fb45e4f00d94aebf38c6e68788fd2dce1208c114e7b38e3e7ff6bddcac55a569f1dfdcf)
(br 161
(pk 9 25 0x3cb9478c2daac2dd33f5055d3045aabf8e20d7cebdcc69ab101f623a83fb8db1f21845cf2a947e4493517ae781e2fb25ba86f1992c202eb5cae77d47ec6793085256a3256a3ec4034b9eeddf98ffa0ea8958a92e03dcc61ea39bc63abfee5d2c74a887af31e080d5b653aabbf9ee097903a0da5fd3c73df504ffc976f9d3d550a1d466d7b854413bd9973e1a884ba1b9e6d0a82b456a140b73cd79513e0cae6fa85440e4572e6764a1b28ca27d9e390425d882f571acca621e245584ac778cae01f2eaacd3beac542b5433ab4bf6037bd54650e43f4ab680f41855bbdb81459891d6e78ffd5da4a6a704f52366453d737bbc8e7b1de325def1f3e7421588ba9d84f729838c71257056982dd2b616527b4224bb9d3265cd30ceaa35f77c73c12c28f8e78532ca8c77f47c386a87ff2b6101ce34f1cf639879c0b83ef82ff482f765cb2f)
(br 189
(pk 8 23 0xbcbd530bea61a024f2595c83edcedda69b1f6b714e4a7d7716e14b34f4335844af2516a6a9b394f45e0aa2370b7b836a8928bc2d4c0c332bb1c97692a97f5184bef73ed040e16a318434ee6985b369292505020b3ecd377a8f92efd9cd0641b7f1ca3ba01a7f928c77958bf540e6993d3573c5537a3d76eb503accae1682279662caeedd2c7ffeea22b537e4bf6b9ef8e2a9554bb125838bce78fe1473d5cadb67a89617b9eeee3)
(pk 9 24 0x186b6758c92c65465ae0b723b5d3194c946fa9c90e38746466a8ca5f0a41b4c51bce39ccdd8717d5c10f5f6711b1197942a29cd39c638dad75693b739f2e7b8d36674e59a1c1218bcddbe5bbe70638d953614e5ec1854f2ccdf172ddd3b0835d42d41a085fd92c83f4c0a2e2dd84d74d9ac6eb506baa1df8e5c069e56ad48a398085835d5f33fee536a989687ba02afc0c0e827b1b97a571795bb32f807d41a6573c05f7757ec2ba739e9b298e67b35de9914cafa34ab54375036f8bc1be4446992ddcea0e63dd7afd4c079ed0f8dc67822d3ae96ea6c0ab9e53861ee070fc88342ca7920dfbdcae0d7a6758b5cf5441771b86e02d2c21bd5729af0d538652f85f9551cc70a3e02570a0392cae2d417534c6e6555c715c0ad3e42aa80dd8b24e7869852d338fb9295b9b3ac830cee57599ffdf9052c03076387dbaacc0e03bfb512e8c576571d1))))
(br 122
(pk 0 0 0x0)
(br 95
(br 177
(pk 8 21 0x198b601b977a57573aa3d339e688018f4afaa6d2f56b7e673a370ff1f23feb531fda46cf71abd77ee71bd430b0bb7caf418f4aacaf5bbbd00f1b1b86a5e8941d031506a557ebea06b0ef58e97cbf1985d06f588785bc8117db219bec5a47d8b61abc8dc7a5da8dc9422201510ba3deb9bcab625e9e66be3e0be705a787594af4d4170e63ad8f7b9c91ac450f963f585c3acefa793dc57f656c48ddfdcf)
(pk 9 31 0x2ec7df6e1586115082bab3385d2a3d0d97ab57ee0c5e3b8690d5c34a0d3e1ad47581e889e8d890fdce80e837b8b5720a81f93d31dbc1907e5252b97b0c9e11dd0e97a16773395c1a5f81a3deea3ce3eee9ab4f533b72b8d44d552d77688ddd39dcae117d376e7a8eafe3fc1b56171686b8e0b7acf5c180db7baef817d4157ba8f74fb1d0180f31d4cea0e024f1069f0c1babdf82abd20c2dc1cf373a8c2cbe5ea797ea6039297e1a95dd5ce21e151d0e70653325b27d80ddc7f012785aa86be42fd6a6ad760139a6b55460e00bb9d2fd1591cf5c3e15696e0cd329b9d8e6faf45183b7cd3752f4a7bafa015731cfefb0d1221f5514add385fabf5aa75c713d8ed77ecea064952db1d2b35d6a0e17c4b3191cd9494fb08ef92b2f31cfb2bd1827c9721207b8c7b845323a3d5ac375517ad8e63d08fe2ee73a8d5beca2f52d835ca872f9e62f5b7e4a2aecb7d3b16523c5c5ae9c752b97a0d4adcafe24654734a1abca3ce17fac00dffa90d5c2d72c935c07afdc6fd845cf))
(br 192
(pk 7 20 0x3568be5ee19254c65790f648fffd35e82d81643d5a7d479ff9a64993af56eb4e2edf64b672fd7ad32e747f8c72aed0fa4a77573095b62ef25ce83115ec2edcadbeb9a1f25a735ac5b1afc6db8fd539446652f5dbba9f6ae11abab1f951acf7f275b07e77b2a553dabc57d8de6fe40fc7ac7)
(br 90
(pk 6 18 0x3b739e3fe66353f8d6ad29119cf4c9dbf8c1a1645aa11a350bdfd09e3020539ef594c467da3cbfc75b8c7bffa7b)
(pk 9 25 0x2348c5e19b97658e17afa9a56a123fc137025f204027b1eb56cb38e0c0282d59ff0d15be5f19927f1721825eaedcf66d51a0cd26ee5c1af585e3cb92b56350dcbccae05c91fc0c568b806afed9d173b669bf62dde6179a3841733268e8cca64a26e4ab7f4337d6deb1ab66bf18b4d2a26bccdf60e81110347f7ff56090d5b6a376e7d8e9a71e751982434c98695b56115c815c6479b92fdc821226b6cdc384bde4e375771ae65f41ac7b2cdb17394e51a947dc803edb43627fdfd96990b853973fbcbaa864a1adff7905756ac1a832dccb9484af1be85cbb51b4ea82febbf14744ca951eb2de41b9fb4b416d8248de45a0f421c6465586d991c68dbf21584a7b25c65f31f049c6d585a097d422e0497a0b8954e51c78ab5f92c79a64ab1f0b519ecffbed56678e3dc25930d6c598d42331b93194e52993582e6521854d598f3ee466d9e5dccba6b5ee304498f560517d8aa963051dfedc972165c85f587ec66bb47fbae42e85606f576f78f994f75785d42f304bc94dec71bd6f27b2f35e114c883c5d4251f29a1f6a34f74ca3f55f4537b7fdcf))))))))
(br 115
(br 190
(br 171
(br 133
(pk 7 22 0xedcc92f22890ec6b3eeca180c179abf331e48070e6de1bc3d5928b463b5e1f0dbfe8c4dbc5e4a9a87c5a8705fbd0e0828d77d2324aedf88956f9d717e82a356e6a2f733e175564b6f35f9254bd0eedde63cc8efaaaedd8a47b1fbd1f879f65635214f6feb)
(br 173
(pk 8 21 0x2dea12f52991cf7c526e6c52d818dd7463661b03f1605fed1a1e1d60b9cd3bcc3ee62bcdfb7ad9c679f9149b14d0c5cd443a3db90ddc02e6db42c656cb4eaa2e158c77da705135f8b58e240a6782067f3285ec9be93e75cb2c7e309cfca119d100feb44fb2fb26102fb9dea3db8a75fad54c6df9209265bf7c8d5158c2e4f30bb7557bb7e6c94022d933272dbefb8a63f2286a614945bd0909cfddb949d)
(pk 9 28 0xef79a218dd38ef65a1e6f14ec827cb5c35cebef1afe4996f18a8fcb78986c28f22d553667f0bd61b3de0b2f230ff6faacd59275ac69ff39360b3cc807d3f38cb7b2c8ad939892cd4ea73e24dcd959d686aa4369b947376e799fe3a2c0bef6fbdc75b4cff85d922b0e85f1317c829e19b2de4db89b5e446457859ceccd2d1de3982b318e869cf76ae2f247ef096f6385b354616899aee29a2e10b173ad48ecc62376e96cce2cef1e25629e2b8915b23980b64d24b2b5bcd76634b667055dc4ac4a96c8c125bd73fd0e2264538f96f84cae4a71aa81bb511bdc06156b8f7e10b7eb1d469adbdeb1ce0813cfa6dc58aa2232de9a5a35fb723f3bba5358162ecb1afce7512bb527b5c9aa980de4bcc98f05fd26a26a2e309e5af5299c7db8558aaa17d39d392b13e125671c10f3edf6f20d18242a9)))
(br 161
(pk 8 25 0x1c6034115b2af7bebd6a312676b94cbf9a17e7c73369c505e98ea5b6d3ae5469a530df92cfb1026ad15a8aa76e8d1e7632efd31d4deaf5a0c3a1f335433a51dfb159a5b5c90e8cce39a5450f2bad5d3b3e6d29a6e484aa8e9accefab8fd9f7189f2b2562db55f6b69c5f6f5a203a5ef76de6b1cd0e25ae063b7123ccd881b69cceb5b339ea32b94d3458756f0279f0b76ef59b4a3aab309f63d50406f74d5b89e534f834e16b242c31b9ccf9795b201f0b71bd72b26b393731998d065b359634167dcf3a9cf3a7d5bceabfb91cf122b5485)
(br 173
(pk 9 31 0x474d3bb875a9da95c5e6b299296ab2f76fb1d5b13cceadafe6a3deb555c925120d40fd45a1e608b56747babbdf9d2bb74d67c76f559f494f65bd478d88ee59c0fc5a56c5897eb5ec5a634ceaefe9895f9166bc2d71fbd329d8e2d01eda756cb7a8c55ad554ae1abb767d34b567e9c03da8596e74074d72469b9e0760afb5b4ec6c5ba070b19294e03cb7a8d7e672ba6ad45ac940ec756d4ddb934246a76fe9d9882b9648486aee5bdd3b7cb216ea74e495357638a4d82417724bd4ebeb5324a82ae3cfb728c55bc7e16129bfd382d5cb78e7cd13f66eddba74e70ec967e0958fc8ce1d77458662875dfcac3186cda538f5055b0b27b9db4e57079b6bcf29caf1d56cd0f67f14ae3f64efc81f9f8c567b50b537b9e7936b344535a8eb9e2695ec696cb24f8604b6a5e167c9cf43120bfac4df94956a5743bd6e76fa0dc85)
(br 177
(pk 9 25 0x5f98b736d393dee16859ac5cd968daf30de28db447328869d48a4ebd6f72fc5b9f532b66713e6a88f4b21b7bbd66ca4b98c9b2565a43c0c57f8a9a4d96a985ad5eee2f59c73e05b3ddad02ee753727bab112892cad73052d8a2bf437515f359c2df5252784ae4d684aae36954d456318bddfb097ad362b971294133b9e0f4a54cbc9a766898b9f16e9b6305efaa99f1ccce95bcd3f7eccfc2d877f5c587c73fdc3396b3fc4f74fc493f6f8e7f12f3cf369d3c325003df1ea88a9b7a4bd4cf88fe6a1a6de67856f3147592aae25beb7724958495afccea7c9fdaef14945cf1639f2d82f7ca2873c96e1b7d51265a0b5704986c64dda9379241784d647eade7cc9929e164cfc5694855bead95d252ac9623ad5c37a57bebcf018ebc9ace78b579f52616adb384cdf2d9ae3)
(pk 8 24 0xee74e2d2991435263116eed4dae79ff82db2094e7facdf070c7b721f58d5b47bb74fc0e457aecc1a825edf89ebb92e4e36300fa70bf259ad4e80e799b2fa58e562d59b889edf439d794b645c51fff151f28f0d39844d5b169cf1cf16188c6128ffde7a726fd65781c18c0eee3b84a73cd65ba685a4b6a5ca8fbc39e2d4c37316e2fab9f206ee5ad0c657afc77b555598b4a714e273cb730a6c34e775c89afde5465ae28c4e8a83df14e855cad44f20ee71e8d6ef2516bb73b71a9e66c497eab8f703fa66b9ffbcf2ca1a3dba53a7e7586376eb52bf7812bdd0c9e076e6539ae765b4efa2dd0f7c7e7993631e86c474584dddc61b336573b9cc3ae789)))))
(br 200
(br 114
(pk 9 26 0x6b7e75ba8bccbdbcf2cb1c78edbc379a839eb17cd9558afda58e34cc742f65b2f350b412f8b5cee265d9f6a3472f3518887817374e5f38d485f5c213cbfc6571d174d18f25019f89ef313c3a2eb7185ce1a1e671e73c131e7e5f3ccb71d003e6d1cf7536867eb0cf8ae474f4291d759fe825d8c4bf3d3a816cc252b488b49b724db2c5b98cea465fa90e86daf169494d9216bf0b44a6f147f99f79cfc83bbe46dfe5ce172ed363af5b17c6025af5c88c55f979e0dcd94d7e5380fa82a914d9c692ab1413a3d6ed195c4fecce31a571d6ea6c46ca2bc1d097a7e42cbb3da1a8f51a5773bac0b3f7afc202d071592dd5f8cfc995eb2b8f474df16c012453c3532f38ef6e1fe253f155e6e3d46665deb739482a1bf57ad1a003ee735af094fa67a6b70257d359f0b32ee63d6f2c55fa1997d36e69ac211bd303bb74f2b9eb5cb89e8f1f930bb70d4668d85b0ffcbd8a5b86a4f53811f979ee9e4b762cd87664a2ecfaa9d2b653976c40bc74faf93295fd3047229e820a17a9db996675131e1988d6a622fa6b7229dd63d1edddef)
(br 90
(pk 8 23 0x51651972096f46abff08edd8f44945efff88629fabc579053f718515fdb8aaec97957a93c14ffc3d579bd12bdeeaf391bf3b96f1ea0965d959a8e897e5329d5c0abb76e629898a952ba088c83d53c5bc393f650211bbd225b89f0ce3042f952af528c947a67ca4299219aaa09491d9d5b6385b8d3677171453c48b3a19defc7a165721b282cbcdc5317325bf32984bf120b2305c892e0543adc4fd4f6e414f3a93cdce867fad1298bddba6c74246235)
(br 66
(pk 9 30 0x9a868722854ca0aeb724125e72e6739668ee5e3fcb6a9c45b9f00bda00e4a399f49634c917a359fad8872d6c828dfc94291a5a16e7c37470879dca647151c6263db7bb2512aa1ca692f7cd8ce32f0e494cca46223c51afc935f25c715789e64abe2aa3e4a5f4d62a09dc75d971cb04837d795ccb6729639952325364462d24bffcc916850ce2d63dfbffb8cef9b1ae68a3af17f6e43f10cfb21d5f1708def670ea6a6c5d5b325de027b4cb95a5a77c78c99132594153605cf814bcc553091c6ae6485c8f940a2bd9946184967c403221d29bcac53c563c940a3723ab6522d1199609c4eca932e122f38ac058e9b4d56c47d67e76ee50bbc5eb478cce8d17f64ccaf6ebcc4d8dcbf8a33f58a522f5bca6c5396f1bc265b397c6a19c5a6d36428e39576e775996ecdc77d8fc8660d6fd96c73b9b7a93f779b5e4f3169dd949fad89d2345bfb235df1e29aa23c048ee9cda3a9ab38665a48e38cad93bf2e2dfd6728bf1f343d7e3f4cc953978ce7929c94be1bcdc561)
(pk 9 34 0x79d14da4a370b1197c534f3cc097c86cc497c532828054e75806899c5ddeb0aca27506e4a5f2794e57a8e2995eb6100c2d8049b0de4b8a62da82914ce4da9d07ef59982d29e8d730c579b0b88ea0f04ff18be27c9714098a65a2096b9b2e0b1d209dcafd4ca0af594dc4f4c5cb2a817c5799fe5f7acb7c5b048a5e79729c6a31d84f3658663520f8d107e35358c5e4a727829e6b765e46809b20be2914cead91a46793ff9ebcc29c5d8bc47997cfc9f8eb177429872887f9175eb1a9c67d3c6665c280fba65b27c88a9b3388a5a58c66eb27b14cbc3ef32d07b890e677799209373fc83c007d6ec626c95c95ef23594e26610fcfa4534379b92ab62d23cfc2dd157c520b8759d3a29b6efa51d78b664bfc528a31ef1d712fa6a355b6de41f547faab97b27172bcc2c53facaa4763b3e0bd78b4d7b28eb5f197ff8be14cb7fbb74fca2e54fd8b3472d99d618f))))
(br 161
(pk 8 28 0x876d59872f9f6533ac69aa57dba34f3458a18cb5bf0e897ac9f055691fdfcd657e31b7e8b7a4d498ca6b4acb0505f11708be807dfda09dbc7317db21689bca8d8d8b6f1cd96e25fcc6824acd7b304cb50efb725a91555dc871d635d15eb128e682128d698addcb58bece0b8297fdb8ff6ca09ac96f318995bb33b8d3b933f7f505b6aa32c75b39e6eb692e56e550e438b1cf773a9d25592dbd73bd607208db753f0e6748fd94367aaad99666d4fb8c6b4393e9133875479668da0d3ebdfdea34622e103a891fae475ef5ac9517090da69345b249f1d57)
(br 171
(pk 8 26 0x12b6aa3170afc6ca8c4b893c17e4756cade519b2ee515a89b382c55eabe7703ac66b8b7ac93388793f8a5acd958b78252abf6b92b6a75674d3c816d7da4d9b1376a2dfd6ca4b64abcf50d380b6cf852d0d795b891f84af5b6f2d5c6c57975820d399dcefed23f29b6f4ac242d9633cd9dce61a71cddef216fd9685b8a4f81ca6edc95a24b7352d789dd468292a6e6335853413299cb49bc4ee160957dceedd25fa329d1943189f8dbf60776e4f33b8d7e16cac174504ee32816c3b7dac54d4949b47edbdd28774dbf7936831fec2c40725ca73de29f3c902d2e741625db9b855bed928e854067d6562a54efa21df234df525ea35cd25615ebb9)
(br 169
(pk 6 20 0x9285a095d724c267db9952e46c623cfdd7b3b835e27513feb67e4ef8d125ea0e18ae5253095ce86771ae4283b253714d3e43854625f76e74c67b51eddbadfd64f)
(br 179
(pk 8 25 0x628a9c6051a6278b616affc86a33fe78826e4037ad9d250b15bcfe29eb0726ce8c53345184c5df87cf23a619a7962a7894a687c5fef90b27a4aedc87c7aa6269371876d487e54ae33b88d4e28a38c48e662fac128b43579628edf8271e674db89e71a09ee9e40bd638d4e3984abe2285ad371099ff28af1d16fe7b745dca8838aa67b18a753ce9d5c9ff6e4fc0c3b5433df8d79c57049b84dcf24b721a9c60b96333738580e6cf4c25228584b097c1cd5d725f9b96e6d4ac6bb80287d6eedcae299b89ae2f935e2d9f82cf31223f358d4e28a4ddc8a671fae1c62b08c213e4bf43ec556d0f546179b1936a614e5638d5c77379290e2f9b71458cfdb8974ab7457164fb31dd25b9ef)
(pk 8 24 0x93d609770d4e9d9c31cda88162ee599d573b1bf7795b9f8749e53edc5796cc559bf6416e68ce574d8204d95a7f4ea6762ee4d3bc1314b2976bc3b72a22c8904c3946da0dad73aae20fbf331cb725155f6505fb2e412a5c71df9e8c457faca71b806b238c4934069e25d4c3d4f87a7909714e5b9479d6f58e3538e3bf1baccb24fa0b69e4bb7b0afc54fc6313e4a4d411b06c73570a0e92e39a1d05766e4f1ebf645687c2d2dae42463256e8543aae0338c12da8c971df85393c297fb4a167b0aa8cae4f9ffb74768bb721c6bce513a66d39e132a39e0ad9f1)))))))
(br 110
(br 190
(br 151
(br 177
(pk 8 26 0x1d417f5b4078e683f33696b12b52c4bd265ca82f3fdc127a095b99c4c4ccb1a2145a723545c8b96ea23de5cb91375579be0e9ccf4e865bc795ef3dca129fcdffa3df2169f60af84966b2bae4912bdd6518209611856f7e097ec5a823fc6329d0637afa57ae6b6049356195a5b295c8b42d3218cbd7b918c9552b50633b6598c07225ebdd5b3edf4b71e9ad72579b2b64b6fe51aa122332e79614fc9b3f9e9dc9d612e767d631c3323dd5ee72645c59724c69afd22f28257b7caeb513784ad91bfc269a94ac6cee79ee47adc57918a716df4f)
(pk 8 29 0xa2b70b7fda5a54a710d8d8a7e088306c7494af66df5ac33695cee991c2b760746b737b95e538e3f5139ec75f9adbe4662b12c58bc231796e4b7a6dcd7e0739e8f1215cfff32613f8a6aa085a7d7edf39e11892bc5441843c8d9257515ca64579b0b4f8e12bcd69cf5fb7c2684b3f215c588b42dd38c27f01898fee7b9c9bb19b4a5a3ff6e496fc7f4b00fb12e7e8af4f860882c060e73cd92d6e473f1c07373f4a4c92a7877aac78f1ffe98e4627a8a709b6bebf62f25a5411edc9f7b9e6896a7328bea19f6c6f3c4caf7b93efdbac2d4960c089d626fa24d72bca776ea3418e68fdf05cce1101ba735df5fb35a182a4e0822fb023be529964915ca8735a7dab9b737d37fc6951ffbddf40eac54e22d1a3c733ea4b04ea3fab5dc9fb991))
(br 137
(pk 9 27 0xde8c29c0e245b89485627abc59a7a589f05b98a7dd830dc9f7ec72854c531611ca682a44c2f7caa558363845c425fa557281e518a9064f1e85dec4f2f1d68d44f6535f8dfc9c455371675e6fa89d405be25a7f1d624874b1608bec4bfa9fc8904534b3dadcc221215165e9867e7a94e1841c597fc47daa8a7929f752a3af92f20bd9be774f4d945c542df73a35a6113a72f76e34c1dee1b22496edd2d863038f224af03c6f1298b142d37121e05b4e64374f022d7f0942fae28a7ed6f10ed5eedf29c11a63ff54ad7711466f0b8b9d3185a512cb3cd9f50c03dee7f232b0af1109ec5113085d32574d9adbe83464cc8ac8c93d0507e10ce9e7f7179525fd5438520d8e4d89ffe2fafe0a3da2bccc8b429537688f6a38af03a5c07f194eb1a1c6b50ab40be5f73c7d69319938e50cc9e3edcf776e9a80f7c8d4c95bcf2229c0313914f20ca735a1dbaa49177b9)
(br 158
(pk 8 24 0x1185412ea913b97ffb41846b79eefd8dcaf29ab6e9c596e48fa6094b4d825042e5ebac34f1f53c152329ecc23b50ffca6829f44118b3b93e82a1639fd63e206e9e222be3dc40637a41add6a27918f7ad28df4f29acceea151f08918f15e95530fe2fc659c1a847a661ffd0f52bdcac93f935f4add27c17f51e1b868da5967de1df0a8cf04b7c880c86bf6f80d6a91755359886b50991094b77b97a576f8af04d54f0556f0ef56fd055880d2a4350d1239587f918237f9578827cf01c8a08619ac1a88af12904247feb73702d1eff4f244c2662784a230b6fafe649130d8c4f1ffefaa99dc59fc76591eb1f28eada674a96ee565cb127de99fce63a80de339cfff94739105e0839b4d64573fc180f14e03cdb3275569cac75b9f53e77b9)
(br 102
(br 166
(pk 8 26 0x150d92f4cb928973d5cf031cf51ab447fbba638c8ee6dd23c8f416c55f50ee505487839e067774ff301efd94dec032f6592221e64a0b7e100efc0b8d6102f003e23510902fb91f0c43c132248abc0df4ad3319cad309d36e602d94794cbf717bd3451d5f379ef1fa1cd6b95f4007c5115dd178195a85612d81abcb76e9d36e6569cc7d6d4671c2d88b333b99c1451b9e6f8be247cd5d68ff9cc8f1723d19e5117ea650e1cf2ea88fe2710aa167d0d36fa8c9222258ddc913ba29cb558e3ac8854593)
(br 86
(pk 8 25 0xc9e21564b65d691e82a705436595bfaa143e7fdaf08f3e29b51ff46bb9c421e4b3bbab2417e6cf8dd66536bc589e4f8b78b4d8d7a285bb8dcdaa105a2327ff9ed0501cc82e1c78c58ab5fa0c0ec739e4f126bd5b50bea1c2c0f1b49125acdc53e1203ce78282f7c443701806e7acd5b4c9329bea5b873f8bb87773d3246235cfa24cc3be84539c5c8be88d5b4cf295b11df843f1ee4c74385d5)
(pk 9 27 0x41118df7a501f52dd930c64c3f4ada701c1bf6578da9612cb7f5531ca24065bf7309eee078af041277f70704d2b073695c24968295151d4b1b8b5e3996f1edf007d473334cb2c1d052a87ae108ce58343d08577bba839f6b5515c9637709371f67730b88684641539782f233ff54f60aa3446b380622e53b84c578993be9b73a641587054ea0f0ce21a562f3dee09007d3946da33be72d9f32327f8a0b2c735520b09ff26c228f65ef83827c23ff0f9561c178e77f4b227cc9b2b6e52b2596ef0ab64f6498428610339e6d01e5bb9d0e26116c1332ef68ad0dc24d9d92034508c59f6660bb931e3c687cd82f8972166b279ed8b6376392c1aaa55833bd6c771145ab69b64b2d423b85d5b62751655d5b1ed16cb13e3c7b2f06aaae44478c8bcaab0e63906469b7fcadeffd)))
(br 96
(pk 7 21 0x2a9c46591a5b3322b695be1793cf8114dcafc23bd8cadc658e244aa9123093b8dcbd3c57a32dcaab32b94d1941a8c02d9198be32aadc7fe3dc416060ceab1de122b888f116c249fb1d19261ff193bd8ca322b8b6958eb31194c25b7a8150a377505e397a8d364c79f3f68495d7e4b41419ddd69d56e87b9)
(pk 9 23 0x5829d6595f93fe949e7d8ffd4e071e8dcbd2ba0a32ad8ffc3ff53a7a569623fcde8cd72827ce16c4c9f0391807ae44d04ad7739437fd316615ffa5658cc8be43891bfcdff25e95cb90701ead92cee3713e0825e40f2c50fba01ca73d2ab7732af5a05169c6d53019c55e33244220a51a9ed28ffdc80e57ee898aa5a3993cfb3b845aa7ff89550e4c878c8f6e58eec31e38bfd5b47a844f41d505e64a60bc7244e6cb5989a33be00d54592ef08ff5347ab6b94182ce108f1d96b18b4e5464eeaa4f9c50dc82a460d19899fe1981f8bc922ebbe4acdcdf4f24406235997a5727fa63ba58e794e230a5f9f24414b71dd727ded28e799ceb43eb56327c15d793c73d5c0bee2b467c4c9c701cf33e2758e18f785dc149939d52849e5539ae7c6052b9dcbc489cc9f13639cf6d293d72f71785cb758f9c1ccff38ab6440a0f69cf7eda1912793e81f438d3cc392d8b4e3d32f33122374309a17715be32858aa624684bd27f5a21d0ab923ee2c01ccaab88914afd34342db73052bdba0ba7a8b6aa6e6e78e6531c22cae83df9b))))))
(br 158
(pk 9 29 0x1d585ba826ea880f29ae42d3c59bd34ba8ad5e79b471515ac1ee9842dee538c5fb2f56e15edd4f2994ef3c2a165ebdc62b5368f52ab24a95e95bf641a58f42cb24b8186e242de0c2be0d3cd6b29ba53bcf35af641b74b36d28894972cd5c6e168f4ac4bcd57e2bd3cb2018e69585544bd0b4b7fb4f9ba1a2e4cb7ec453cb70a973d441f81658e67fefdd10dea5cddaa5c84469ca22c16bd37501fb500d6be7853a7a8bd8b73d8af5cee97aca1efabe602cb1cca70b2f5b44f2fee56bee5f99f0bbed0d04a6d3128a7cfda98994f0196e6d41899120a9c5c3d4ae03caf1069e512d2ac5389403f3c2a79e9f2c9b4b95fa5cebd3a4a2bd2c83fd89e5be49442cc4bd5a806242e54f45f5064b9b4af27e4457f72556a1647c9594a27ae305cca7fefd92e310cfd4d694c2d2c4b930f3b75588a7a25e9ba0630e4ca94644dd1cc4af70923)
(br 102
(br 166
(pk 7 22 0x15e6dea5cf9e21ee51b80f12b0adfb955ea479b812140f2a8b2459437fd997446157fb954dae501f0679e6d71837af3c255a92fd603e4cb7c695e9a03eeaa212830d2add3c4f3680f7286357e8e36b4f3c8303abce636bcf26489e983bf648a99953765b93dec510ac79ec73328dcda83dd)
(br 96
(pk 7 25 0x1929e6481ae5ec9603d2a53832b85413544655bf39ee520c4adec44c7e954f963170b1aceb14f1dc1d6e198498fcf66e2e445634a92a3163fb515b8f9cf72aabff0d94f8b0ef4455b63f4b121581d542cf673c9f6d08be362da3e31fa7c2448dcbd84754e7c38ee8327ba84aac64371ff7b0d)
(pk 9 23 0x22278478bdc26f7c9046e47525bdf8df9d48c83125f9c44592b96e9ff96ef3c6e1744fb0ca4bc685bddba5088ab85beb9ad8736d142ce167dc642c998688f83f874f01e6df7753e72b220a398c461388ef7322b78b9911513ca7a28c8bf5b15f0e1bb75cf1456f4f84f33d984ae5c50e233686ee34457dd25fd313c114f9b52227e8a544d0e73d6e4643735cb7af9e9c39196b4374f9b4b7e52886d8c73c674fb9522b63323a7f98c50e5937e1f1b44a090772f62e6b64f3c614adfff3da8c9722272c949b772679cce35fd69b28713f92569b5ffc57b5915ca1bfa51cf14f44a29f43f4221f1a285dc220acf91b727b5ba4c22c3d519c2aea6d50aa88c03b96e8352a7b4e635a857ef193e73d92e70e666adb947fea89f1324c977713ad334d4678c9f60dcb8f821e32a9cd6afd194f0fda537ba795e7fec6203ea79501d588488d2e489172cda71599c6bf36a3259ca88c2a29de95cb634f87708ebdc63c953fee58713f320b43b25335472a352a962373ffa20b2332849af416d968710f78cd7dcaa90f1fd6907e18a5e84b929caf55df011b92ba9d668f091731f0e6513d4c8f7b44f95517b17)))
(br 88
(br 114
(pk 8 24 0x552dea1653258dcbd055566502f164af2018dc14cbee418f6aaf53acbdb517eb50abcf2f4d72581fe662095376f9bcf130ad53a78905b8d98129e0bc55a9959683613cf57048a716b57187fdcf54ca0d7b85d634c94df424f43df16d41ad7984b24b278dd1e27d197a126296a657e827195dcf09751964151e53c8b74cabf419bb32adb24bd2b92c7b723fde3019948fdee126c9ad1a9913488595429cf23)
(br 90
(pk 7 28 0x48e2afd368273ce3407ca623794e5f74941aae15ff17f95ccb8ca46ea4ae1730a670a540cea2380f8ff73c53a5ce37fe279fe079ba4c14c54f8b73c63fe9ff4acfb5630689f65d32129cf022b467f8bfe3cf4a35ccc2d81628c5bfd2558d05063d4688793e3156abc10f329c656bff6d28c5ee3d27c9e57b08fb15a2ca69283519fa38c73f8be9dc46add5)
(pk 9 30 0x154874955ab19ee151cc0637c911abd44f60d2ddcbd543834a64bb146bb76676bcd93fe8d01eb188c06ffc7cd5e7feb775c265cab325567dcf1fe154f8978c8929f6ffd3505553fcad6132d5b16aa9578998ad4db88ad4ce7cb76cb99f73c91c92653ead95baa1ed32525dd912dd8cb929f13fffcff9c58b54aa6673fd295632328ca5ac20e2af51894d376075626b49ea22656226a225047449fba7bf2325318446e0a163260cee82bf5a848dd5a9b7921dcf15f14568c6533c94edd4a8493e4425ad89d66556d0e2d7e8313ea168cd36ad86eef5412c5928c97b49293eb5755694e875f8f55c23339eda7b18a60ab9e1a5533bab1633f5ca4a88dca05656442373c0e3702bdbc82d8a8c863069ec6e073d16774b34b016464a33b9403cff331d32588d3e18c74d5c59ae12642dcfa227c539ff85d8565792e07188de4473d2c1a03c066534a18b9f56a282d4f83496a60354c6e57314b307330cdc61e96666ca0b4e8ac2599158a569cf6e892c8b14c2628b72c3e39f0e3ae657e8cf521f0578acc4633aa4886e9125ea9ec0629e5491fa7a607bc89a1)))
(br 137
(pk 9 26 0x47e57a94dd6a786d8f7b542714b6ad3a995ad244ab3ad01d51fe7a29c7b4f51a1c53d50701c9fe98313a69eb76a15503bd280bd32454eb714e826d1e92ab7bf11b1f438947fe3daabb4be786f5e786f603e4f130384a66014453ceb0b89b14eb7227b28ff87dc53f0143a84613d5793f15eaa0779e3d332e61fc6195ffee86602f3c25055994c7a6527a5cabbf5a71c630a3d2b4fc0d8a12aab5123732ab32aab955dc07007d5c6965626e01ef91eb5097505531e8ffc975fee8ee0790e48dcb289fc7922ff0946e530b42d8081db7dc329b4ab995739647ffba7185c884abf728f7e89515b1e37329a61720f5eac5d6b9c4519013cf1c6a73dccab79b48fdd13e5447a78b9bbf4d632a554c59b28af289e9ff8c02ee2e688d795a074c8b6e7a9d52e53377dc29e8b8ce70203172eab52f6540e9fa6405b42d20cdb72ca1ffc45c88818b48e169378d32029f22244caa3465727191f998f3b9ff0101efa6275a13e8b7794ef8a23e2247611e973bf63)
(br 151
(pk 9 28 0x67a112592dc2f1e773ecad3fff67c8a87c4ffa52555e30f91855a74f194fb53b9c3ec47e8a709a8ab6037388c25cab72d0b44f7d88f7c9943e124b614f4f995a767d0eb5410e68ace587c8a5a43b9e26569d9c2673c25dd675499569c9e7d2bfe6dfb9028b43d3a75a73e79f08d946bd6c4f7715ad93949f723f6660a126cbe6b91ecd8cb6793b4a4b88e47a782d73fab942d2b65b887acce7a6c2a778faa16a652c2bd587c550a6bacf243ee3c5a4adcbbd27c897e77267a8dbe4ae4b954153ddee7c2b88848548e02c255006cfc7d5523d695ae51aea71f38f9f6c2516b7d31e8aa6118baa7acc460357804b46fc08c4856019528a79b53ff182d65f52e53f7ccbee14f442785043e893c0e7fc8899efe664f2af7d2648d663d25403ccd1359dc969b27ab69f0ff7d4696f73899ae3d0f9a6771cc8a4733a16d971318cc8fcad0a828ff8123fff00cb79b4240aad2dde797aadbc9ae3d039e313673b93e27c8c956502fff259d0f27d989f39e4932fa47e6716b9e1333e5bbe0173b0d8c4f1ef32cf8f470a6cffef8252e4b3288d44032a266d78d0ea11cffa4f8b)
(pk 9 25 0x3bd75a5884af3c0e2dfc8618fa227f5a3cd53d23cfb9921dec61ec4e3726deaa8285cdbd57b740a7dd9966ca16b085a877d5316edd231c6cf7c030b664e7dc8ad05275a773846e2dd39e4f29a0994fb0385ac23e7440c2d23e1db49916dcfb8c2adbe91fc6422a644557ae644d67fc8ffa368b8b71f6b905916f91f81c2e877fab62dca2fb1346a3c9e0756f948716b9e61466c62a9ca066df71ff4208fd43accdda23091898b19c0a3dd51f732df1cccac9912553c8e15e2755c4fb5a89e141a654a9f35bb173e64d1199fe43d533954dc8318c26443ec2b2275aab943f32e728aced29d55774069979ea12c92799d5b5f9dc0e5e834992b592ad9dccf457205371ed8caa070071736f7c899555eee19ae5c52a17a835af2cb9e4c8dc5a5e834eafb533cb248f650dccc9187c03e738a46a81449549ee78ee0a597ec1af3d92113eccb3233ffb53628ef72dff720cb1a791c4caf20f695eeb8fcfb0699572b50a96414e7ab80e912f4f67d8e6530532a64b1fcd453e2b5ce6fd53dfc6dd1c2267bb9e8727cae43d08b9b)))))))
(br 171
(br 124
(pk 6 16 0x13662fedaac46a7f8e8cfbe7f9fde6315682f567db2c12e38779c04b5cdfd318669f13679bd6528f0d8d41aef9fc0f5458c752d92c1ae765bfbe93eee58f953f)
(pk 9 28 0x1fc22fa7f89a6a1c7f166b1b611fda306a2f241727d8f72047e8b7973b84c66e782deb3ba789a2efaf7439d6f3d44667d6b859af1464859f6674d837ef3b7cfae70e8f6a0fc8d4535a1cff8b82e877987b73d1a224b1a22c8e9ff8b0595a7dfd1ff6483873dafce05fdc8f3a077ed453dfd98c6de5c562fee5ce7999eb3fb6d35549f0c5b7b71fc161adfee59264f6e39e9e5b12f3d7b62e4d79c17333807ce7c13ef7c6b518e1364b1ab4ce8735c8a2f3fd98dcb9ce5927a5b9a8157f1793e08664fdb263fc664527e282e11f2eb193725e79ae0319335cf269f6451abeb9544ce798258732555343558df4f32619e2bac51e492b7f9fa90f6fef9b7dd4f70edabf60bcb69a26db73c96d92140dbded5fb313df15f45262be609f716870d39f35bcc5a251c90cddc6d1b0beb103cac6f806b22c27ad2992018b051a8d58b49514c58283027f3eafd84a0d0e0907228fea55886add1d1ada23ffbb2c364a4e79f607ebbe1ffeaf9a8cda352df729af17436247932aedb7305cbd2567c176f888e84eb11fd0555c03fee450398b6752798cf767cff8479709823354d728d431fa5539e7fcf1bcdf5dcea278a13a26637db1ee43ddeda39ff9))
(br 143
(pk 8 30 0x7547cd98ea8c3faded41466a253976dd7ae190c63370ed948f7a97a2f35c05f37e0d2c8a427726b91e1a53df50697add5f98ed68fe747f35b447fa31e82d37142c932ff2cb7ac207fdcd6ab11ef9599fe053335c128d8633caf438fded7e05036e90c35ebdf14f3806bb153a9fb030707f2dd8e9b3b7224290abf1e99c9f4a9fe86f5976774d0982054f05ef75f845eb0a18dce952ecdb758e9dd05466bacd343a248c27d6e9a7b178cdcedf4b3aa692c7a5bbd73f)
(pk 9 24 0x16e5589a694afc1227d42c3a6468614174b3dd67047f1d9289611bb7b3431cf16b7e43531434735a8e9ad3598d2a79a35730cfa8a756c737adce9a5d8e8942f4b11ebdb9bf048292e0c25c07ef71ad4f50a7e47fcc74bb01cbc4f2dfa9d607c6d1d4b20ca8357ace633d73035ec752623c5dde501486dd398d4f69a0d50eade90ad37c9d4588578a5fc12fc8c2fc4c77c869c622a7b4a9ae8212b315746198e67f4d0b5184a96830ea0de426e48320ef99274ff9ff822d84ce137fb73b77f9e6cb208e9079ff19bf8a4ea96d63f9cd3c0b895c9fcb91a925c91d12d8a868c7ec5821a73a9792c177a6865b8e664bfa783d513f455fb3e234e75b3adca88986a1cc1cb98701dd4b767dbb4656d3c23f599ca362bdd258241ca9f4bc39a0c7fea9627bde380d5b86a829a8b70abac188cd91ad2d3f73bebb8fe823f6649d4b430d2b1c4a3f8a8dd3b8a494fe9b1d81f10e76e43398b9346e9d9612ee63e6dcc752e7e29edc7f1ffeb9ce7067622adce032c88ddc4bbf14bf65e9f)))))))))
(br 140
(br 143
(br 166
(br 122
(pk 9 29 0x17e3c15277650f9656a516709ddc867a82310bd3ba3434b2bf01e82311ebb2f1bffa9b6c74ec94a6a2d56dde47014323e69347603c4f199dd967c665f6bd0dfccfa69fc76777a508b145aeb47af58b2dd9378ac9c4fe6706c3e0eacedf5003fac341109af5da347aae299a43cfde19b501f6e78a571d6db43d79346c67f4c4d8f5b1292995cf4439bc40dc7908a38f3a510d8ebd67acf7c611fb2ef6b48f4df4a51a3fad26bf9e356c2ca6f75f845766e023ee4deabf0b89c791e4e9e3f8ab1e7f62cd3acbe3fed95b237893db62603e33dd1c5fffe4d5d95c7f1fd7db65debd74430ac7884bb1dfe6c55f918155d978eb09bb8445ae2db779fdb98bc749e7f965e9bc6ecbd67cd480c887f1d72b5aaba1f93d1ab19d37cd8a2117afdeb0178c8fec851dc862b40e2bad3709dbc2768e8bf1af7962034788fe3f30f43408964be3bea5eafdd31d63c9e69e989cbca621aced9af4308b141a2f57389e68627134791db65717f5eba134d2c9e33b268697cd7f848fc22ef238b73e2b8e918ee1d03223b4366d812c8e9471e4226a2214ff1f)
(br 102
(pk 9 30 0x299e3712afb8aeaf04e849be32714d48cff46213bdcbc9a46bb316c6c1b26b8b5ebbb9691e3eab95fb1cae233da5274a23acd1d199aca21a5253f194458bc970db49b8ffbd3199a50be4412888289b0c85bfab95cf552adb2407e6d3b42cbd18bf62341108f68349f88f6888a4dc670b6d9b505fb1880c220b133a0e9128b5b929c8955998add8c1288afc280f0e752a8510a1d450ca62445ba99d350422521a273b49b7e5734a1ee96d5ef6afce8d2a57e0d7ecae9a3bca3f6834b2088ebbd3686c7686f16ee507e0684548235b0371d7e0b17f16cb2eb507eef58e76a8ab6e59a43876b63c530bee2fd869549d228696c59c554e2275f29cd2682a2eb6310ce8f0d8699bc56430d94cae3150b3e95d8c5d2d7a8dee40b15ca44624b97adcc54f3e189f4935da3a7ea7699da5b9858bcfaae2220f15ed269f3d7c66533fe2f2eced8715e110b2e4bc2bd86e6eb4adfd71a243579488c427d531d40f85cf19892ebb3731117a44360a040433522a135a3d7dd9e27694c46fa0a4d57cb)
(br 110
(pk 7 26 0x537b75a167d6a6d2bc6252c701b447b7a95e175ec9c762a0b103c5391103fd24562fbe89dd6c31fead551651c1218ecee117d69712fb393c3fd7d36299ac787bebe56b53fd464dc780c7c4743f3689c2525ca1b53a60b959ef0e568099c9e3b47d1ebf0acb)
(br 106
(pk 8 23 0xdcc2ea3f2fa46ab245e676591c1503e3adaae56e62aee6f365deb01fe6267575a9a7a1ff55c4c90a7b4ff89bd65f3d70b642d9d75a65bcd5e439dd82abdd681bf32ed46bf1d9920a41e3b963272c23e9411aa10a446286bf199fe7fdd6b1436f5b3847c97aee684db1b7ab0ba6a113397a6beb4d599b3ed7a53e7362de79d36be6fd8f566032981c622ab14226e363cd963d2399fa9c756038f434d58ce777e3168ff61584ae53fec45b40fa0fdfb1d79cda22ec8c5cab850ef37224d26a38b0f447ea4f65829084c0dc3e1d16eb3cdfb051fe7a33b8ac874b24241fbfe5e7cc1b772ba859f7571052394affd)
(br 98
(br 72
(pk 8 27 0x25c4e5a94de7ab96546bf017cf6bd1e579afcf94937c457c3638af059499d0d8f15f09e68c51c7ebef3d215e9779f5a70b857da6eb36e6ea52b93cf593cde3f5fa07c478a37a2777a742cbd908b97b1763c5fc733b6c43545325d5a76e61da56bf2734a1b8551a34a74d2b069744df3fabbd6e6b37ec420303894696e60a9df3c15d4f48f4f1c5dd3476eb9619cf46e9a8d2993fd602a9815ecc73d33a680c74f0faaf53272c0a4bfac3b36e1f230eb7b9114dd5eb78fde9ac80d16a32115c14064e5e2982fab2de9b8974749eed)
(pk 8 26 0x3dafb1c9e43888772743c691fb76473fca13b1ee698a9a13bda6cbe5550bbfd3ea84f59646ac6230527b6ceaf681d36715f358f4ff13e1e3c9ace26f135b5eaa7b5e16394d0e7f91ecb3d8bdc7e97cce3d6da911aefe9411268cb373fcece93c0e4d5302919362ec8ca4664e7cc22035d11f0cf3055f0766844be534394ed8f6faf4a5e148a92edcde940e2f29ac84f23bc334843d15c9cd333b8868da3b2243a8d722f08a16c82152738af8f6a476cd0dd22774e485f34d366b72c78bd85b6b068bc229593c5af3d8b647ebe348f68785f0e6bdfe785078863b1e4f17dbb09fc7e570a6cd91796483d98c7adb0fb50d8a1fe23594bcc6dc7fa51e6db3333e53b62174d23d9c583df4a02e5fe34d938ee1ab1adda16c9e5f0899c42169a53eb))
(pk 7 20 0x12fd93b3d4622f1af2bf51bd562321a98f5e90aaa21fac59e95ec5fa22be3c2517d45ca8f8284a552ffa798b2742f69912c69a2f0db8a1a6cf325caa74af696db736d0da5e8f19e6a8443d55b65fcb))))))
(br 161
(pk 9 25 0x12c6785007535f9785f7225a0accda17570042bf9dc7f16dffa1d33eae82a34386c2496bf3b8aa18fa759793c6b98a565c88bdd04ff22278285a4748beba2105e35f4cd398d1b14da579d0ea9c885e661b645fc17b68d8b453110ab47222504c7093b0ed9e09bf02e75057edf4388efe12420c53d75480d93c5f72ad91dc442530953b60581e9596f416e8552227a591d665d5195c7712bf1af2f6da900b8543438cc0edf290b7f1793f4dc814ec46abafc2487bc3680f74ee24f2f5f80c6f4b7b497496111d8a33b2673b3fe87712cd492cf3d753cfa04fe158287344f1792b1fc5eae6b555ba725da6cc4782122981e110459e179d9f4761417bd6073ff294d4115b913c07bddce15359fd666d19bbd2c2b88bb8b3d23b5d02ba4cf1d8ebea6c327)
(br 171
(br 133
(pk 8 21 0x269e6f943dfa4d734d8d5893d8a121152861b50a89d3ac3817cf9ddb68fb954218cda3343b9eaa08749e5ffa3acc56b89f265e2782cddb7bb2b18e504be52778ef3b27dc02f7df73e4feaa2f74398a5e5f7983a527547c5368365e04e72f8bfd6028ff9de2c5c0fa5542f52057bc1149d0a4ff9d9415697d0f9b28715e17d78e90788222f77ac2d0e6e2fd3c51f017d7f)
(pk 8 30 0xb71d261658a7e719c2fe3de19ebc050e309bb8a629d3bc54e9b733bfdc615f4690f968f43a95b123f17fc2f5984526613862fd08d3673166c377fc62a96b01fdd0430c7a6c4d968d2cb89d4222caa9ef758fbf4817c58f9c555423a5f08f38ad6ac74be0447f8a8555ab6bcbddc26cdb199fe5918b74f6b2dc7a86c799d8f776d23ca767d0e5e8cc04563a4e8053efe3884bc27f8cd6372e75a0e90e90ef89b27804b7b5e83f0b9799f1682870bd7ccf8bc2a12b196537de6bc444af2f9dddbe213ffd218fe0151784bd3adb46c6d0721b390fbc7f5306cfe37d214e67a2faec4af2f4a50c37e346349b837ef36d1dd14c595eee643348b18c9b3b890eb7b8041c4cc7eef6d519087594fa4429bb0de5667348c6117b06cbe02a32f0d05))
(br 165
(pk 8 28 0x5eaf6686ea1b9e6c9011d55067ecc8ef602ae178b115fa715c6cdfe5ce946eea139be13bfb68984f5427f717aa4b21389f504fa777a0fc8edd7b9d3d626e753dbfc5e9e8086a18b5307458fff5e16fa193c2c4623ac75ac9edba4f1cbdd66032e8bc967ff271881d5c267a53349aea52ce438dc7aa62cd3019d66b9b55546021b2918a184974964f33bb4368b8c55b51a8555d65b0bcea6e3d50da85d9e1df0d3ff01bbc55a84da02018ab27da9bd40d8d431d0949eb534c6234c63464d77ab20fea1437b8ea9aedde6d01189756a5927bb60852591b80e68f5f44e6b17a8788333da1fba695aab2bc807c43dcb93c29d39dadd1795cbb4d2ca18e46283eb2cc413ad48ab7b8f6d46259ab854bac90f618cd42ef7ad0e0a0dbf)
(br 121
(br 201
(pk 8 23 0x4ccbeafaef5ab3d9ff35974ea6bc5d427b29ceb55ebc509c38730c3702f733c1a0b9859629266581784ff9d455b399fb629ccb29db556e2faf5bdc9c1134c8fd1a25c9e8f73ed95fbc9bc63a1723f7acff99cf37d08a88ae37959ac8f811ae8433e723f2cd7c38c2e3de1b85475a51a113d89f56be06efb8a61798f5c50e671857c4f27cbac51d3a79265be97fb23080869eed7b3cd7fac524e7b38f7cd4fa769ed7ad96872ec7a5f3e81038c5e11a6ce1e6c2a4e287391764e691d259a4dcbb33bc24c138b808688667267152faf0aabdcd)
(br 167
(pk 0 0 0x0)
(br 90
(pk 6 17 0x4f08e5a850c241a298113a1b17371aef613270ccf47bb18a6be673e99e6c7b8f2358b448fef)
(pk 9 28 0x2e0b874aa9d35ac30d883e88b2a4c53d349391fb5e390880c62bf23cf317fe976d24b9e7859763d2633d08c27993b2fa8c53701291e8c544253e0100ac8e4bc2619e86cb162dbef2f4ae133a84c86c2bf4adeb0dd7aa939ee43eabf1895c079afd396aa2e9c0794bd6f72f4af8a13cd3e8d9d408da74ef04caf3fc2ec565a68f5543455ec9f3aa784fd887bdb2ed46da76943e696de86957bc2d7e52436b35cb23b21f621137034be2872c099e276bdf5de242be2bc6f097c7a437d08933fe7535ba7092fb6c7a1eaec2e046db3fbd2d4c12d9e5e9b47954c3ee0bcd3394896366d1f45408daae0abdc480d095a8a81a1295bcf3585cda686cb211439fec52b809e85e74874485bef407cda3a2c4df467856aa699c4f3ff461d934e2a9a61339b40f06968c9e4318cb38a1ace9f3e0dabe30c30c5e5925d0ec527c7c2ae7e8c2abf5c9649e9633a84082d5d6a2fb4a8caea2da1964764b8936f7780a96585926bf08a68bdee4f58d1e65ca487a544627fcd6628bf645f05f424eecfafa835e18f4116d4b4f84b967a81a24bd2ec129e43576592cd77b07))))
(br 191
(br 177
(pk 8 22 0x13762570c227bb5c5b1de105d6cc7fa3902fdd3c559bef30b89c5bbd96261add45f2e3c243d84adb5c3fd1e5617bdc62d26b8ab7671c7213216d85be6ba5647f2eecb2cf32b4729ab5e2243e4ab9937e0c5accb678eacfef5143021785cbe63f79dec54f097b9efbe34ab8c544e95bbf28d69c47f1ddf6333e1d26f32881009422d84ec171373b7c668fb1c22167fd4405ee31f59f46e7388a19ef0ebf4ac250413dec77adfc09dac9ea2117acf6db43e7df7bb)
(pk 9 33 0x4e3715cddf4bd13a68daffb49d3c3f1ba6e519386cdb0c6bc57bc15030d0b109fb1168b0880349d5dd88ab1c964559e3a716079d3a1a7ce5c769e012dd9dc126a58416c34bd33d486b168ac0dc4e6d35a69c7f862a2d04b7a56526fcd1d6040784443372908b3c574b15d3e6fa79deb21ef77b6154593bcf4ac15593b417466d0101e824f15d2c4f4fd10dd0c521bab89e0fb85737413a73b43f2088949d313915a897a7462ab98fdd8bbb25cbb1883d7ac357ad22b9d1fda406f64d13bd69605aab18bddba6d5192e0316bd301258a9845767f787548f99bd515d15978b2ad82e8ca42267bc29a2bd562b81e4c645682308599eaa95a1d34b3b64de5c5a0dc5c3777d40d28cfac53abd81c627f2c95c5d8f598c87dec34a3ef373d22a3dd1164f410dd9f6a4312bf))
(pk 9 25 0x51fdee4f67c7aa27d037e7db528bfedb3b411d228b6cfe159c1512869aa32c948da34c7ff709e28fc128ac0630baccea4d0f0ee1f4d84b8486f8a1a09387f539f0ed6d5ab154213c316056e76c5c93851fc2c37f47d82314f02859e88334fecfbe80ab6c5abd4139737e12ad58af3c042be8c40e6d091e8db44b2869aae649f45cfe2b8b50825a2d2a30925ca53e09f658f7e9f55a5da8dddafc76125925dae0b9fdb44ed2525e43075c39ab51ae2a2edbe262c5daf9be366b1d7d45c3b56f5ee3fed743f0ed65556ba4629354efa3d5d8105cbcd20d8ba1890762b5b1042a2f2f564d3d5b616a4164d21ac9b4a70c6b50d9aeaed20ac17109297556db4efe0aeeb150a09d5d427f3587f9af736bcdce2ee35d4a6881afa45cd704bb511134a8ca3b943f55054b37)))))))
(br 127
(br 122
(br 102
(pk 8 21 0x39515ed199ae3c7fc22bb116c66be0fcdbcf884ed19c069383945b55f2198d4f2aa370b946355dbbc58677fe6847ea91e6633f2846968a212ad188aed3dbe333ef1bd358c72110680e83eb628e3de32b76305fc5676998e6844e91e3ab1a3e57a7c3306b9c8e1725aa9ed52b623b41acea29d7c235a9c2e1d7976aec174fa3cad8c422661b846851f5b120fec81605ce56474d3594e75431c91d345e6b1aa3e177649aed5b11d1d4e98b215bbde99ff764ed7b4334f853b2b6241e21cd40ad64f94a085f07ea2d834538b95cf96c6cf86a01e83f8f5519f7299dac1507e832ffaad89ad293b4964f9d20fdcb1f5f0be72e723fbd5439d7872ad08964599a4194e3ace698478e0d26945b6777c3284580a2a759aa3e6b068d734c5b166ed173bfe73)
(br 90
(pk 7 22 0x478d51cf91c5e2134d48ffd63ef28ae8ffd46dd8cc511d52ef3928f7a23a84cedb6b3bc299f6482b6c4447292d156358e6b1391dde2d41fa3c128a2e550d17e18e50b9fe233594aecbe8f26752f844ab0c1a3ffef161d3ff8d3aae5caa4211aea19ac215fff83f05237bce52723edd99ff58b97c734f)
(br 112
(pk 6 22 0x728dc35470efc83483d0c6672a2a34262e0cfcdbb2875e46b6cd3aa2851d1f9e44f1ca1728348eeace0dccf55bd30d5a5e4bc50a389af9e33984c2742227508e697caa11db33a9)
(br 54
(pk 7 32 0x4724ace776d884179a4793f6ec984c5dcd553edb67ffe533b737589e75b986aab1e41b12bc0b9a16dbaf4a87cbaf15ab9a0fd6c5d68cf3183326a701c2e5a278ec24d32e9f62d25a18c5442b5e05c9bb23a216db3f42ad89b18d3daa4a12ea0c5edd2789dca0ad7a8ab69a52f36311a8e708e67fcff)
(pk 9 31 0x6df2b2364a3a56b48bb2f6d8fffdb3f42765d63fdb47659c5c178841e3e1ba3eaa469eaf8ecd73272619e568fc87faf0ff179a17d9f1c6267dd50c7603cac226b67da9b441c8dc4dfb6b0db16272f2b5f26309eb6ce765a62f9b6ce3919e56f158c4dafdb2e119c28e47d8e1ae3ffdaffbad0274f02a18e8d7b7a4be4c8fc65c4d1f62a0fd1ccfe15816be0775904c4c9a2697fc223fccc65ff6c78f1fda2ccba6844d68f9cc1632459185f3541f93c66f4a0e65f3fd4dd68cd2c59733f8e7546bb82dd60c860d3bb3ac60cc8e3fde1fe43ffe0af15934ad5b088d6673b84442ada69ff540527a1ac62f263a768ccd6b16dd8768519e1a38e623bfe3ff5e63f5a17e40a60d2ea0c0e4e0d51cd7d8d7d8a8d47d08cc2edd7a5189fef2138fbb29aeb4fff28e533afbc87665dfe83f23e3e7fc62a21d9cc266679ef429af89d1e2eeb4b417199a619e91ccba0d62d8c437ad6d7ac616d6dca557fa9)))))
(br 146
(br 157
(pk 8 23 0x1c84e3d09dae19643d9a435c8af2bfaf09da5fab6730a5d8ec531f61b86412be915efc67a24b0bf0cfe26c36b56c28ceee6e3c6bb15fea1c272581f2c59bf32c4f1a2ef9caadfc1daefd309c28bb5511349e978ce2ec0a86b90abfa87c62d46815e3cb58ced547215469572d0c46f8c0f0ecf482dae422be09f2eb4e11829cc670b8b79ddd84fb63f99d495a77705dcafa03e1c673b439adbbb1d8f4739a0d8bef199c25d25f919554853e95d935fdb63b85c27749f5)
(pk 9 27 0x1fe1b4cbf7d47918fe3ffad9c2cf1a3e1487b61ff76845112b25ffc742a5e9baae537d2fc8c2c247f0a325a63a4e75db0341d4e138d2fd9f3d3e9ff9c33855f39cbe7333e9af58a497139caa6863147bf8fe9617918e674e3b99d5b8221ee17d3fe26670a0503c8a2912da64605b31fdee26c959a990c49f77e691788f6c46a19436ec8a9a85f53597e8296113d9b61535a18685df911ba8921cd07006f8fd616fe8720f2fb2c7367c677682a379ea824ba417b28cdc4e3abf05118144687edb78fcd68ab069a69625f2e7d034dc75e44e23055f8a9ba69ac96ec2fd38f64b6b9e4f6bf29c747a2307c7104d7af9d7d41add79ef181c631f7b91fa27d65f9198f4737ad9d0e5315b2ff54d1cc8c53d8c7935bbd839f1d986d301aae2a34cbf235d19c83ffa2c65af88a9afd6eb3e7526538e8477e5a95ca778d7ecb41638a90e5d698ce3734c741b0cfa1273a13b))
(br 110
(br 161
(pk 8 21 0xad88b97639497e4fd9b74d616451cc8e0297bea8c253ca713d5c27a69d5d2c0a054f5d09f7f25cadab8fef691dcba8d7e2f5518c0712c2a8c53eebcafc542ac5d4f2117416a15625e6cae4d3339d842f70eea36dbdc1c4e05efdd6f4c738ba799ea9f4ec4d6a8509e53fa615e6a0ed2db739fc14de95b518ec8eb780a771a34a5c0e8f1b55e2634b34989548a5f3f94a344c73273391a22339d9f60c9ecf058aa8ec4e211cc9e5bf741178ac5f5)
(br 101
(pk 4 7 0x28e8c34ba13699075b35c534714cba5f3b)
(br 121
(pk 8 27 0xffe4f35b7425d58727c8fc2ec96d86bab5cccf9323df51443fd23d7ce4fab2557b43afa965b6176489a90b17c6b4fcb35f1a0e413aa453fe573fdb65255d7c789ed7c7c4f17d51a4f9ad5a7d56c6e178960e9f14c6e277556c84a42c45265690fc8566a3ec95b6558f90d3ece33f382e8447fa93e535d1da26677d2f8684fea7d849d312d64cf9ae18cfc39589f21fa96504ce3388b9d7c7243a3218ff43f555dc24321e4bcb8d64c7b626bd4ad27cce3908a3eef51a4c3ac7d5524dda561acf)
(br 166
(pk 7 19 0x125fa2785418267754250a84555e178ae4a52392ad6c0afb130b27f508315096e6f716255f4cd3070e6452ba1d730c03cad0ca44c2c4e7b358bc724f2b9080b350b3591ca76c1977b63c0e876d858e6fe077564a1d857ed7efed3fb38422f09545a4ba3741ba8b78efd3156b1b3e162570d)
(br 191
(pk 8 29 0x3ed3c9a9fe1a2f10bec0795e595995c9e6da3f35e9a8891f088b91c1c5559b2e47dc221bec4f474f90623ed93cf6b709c811039969e45928848e4d53e5247ce41b9220cd21aa1258d7b6dc2210891c1eb60391442ad8558f088bd0e4f83becabb656ce5ce6da3d731f6b3bf164cf0bc3473ba3ecab250a05ea8345867c9417b62ad7edd5512ecc14397d8455a17c5e03d082515925fa21e87cfa2d66cb85cba0d1c9d95b376d4241457ad467e6a3908852b4395bcad8b8351a4551b5e3b4e5e188b472567801e57251ba8c2edd238348fc7256ebf7080e5bccbc1375b6420e48506fc7da4a9e2a9148fe4a151e95a393b04453d6c148adb673becfe83570760e27f8ac5f50764f7559b48464a7f2f9fe572b4962151a3fc5be93)
(pk 8 27 0x4f0391566161506c301ead848bcfe17ea93e1a8c2b250e5eabed14cfed8995548fb12b91feb655a12a8669e172295fe89e2c3eeaa8c37a8121a5735cb24f431b69e222f671b68d5bdde955ec2e81f218c6dcc4e590a8bcaad306a8cbd3924a437d29c87bbd5b99b6ae13e3e0d3fda643150cded23f5ba27516f822af5d790cafd3ab6411555603d662f09bf24a961a68ccfb5c6e1133d7f54b24151a4a169ead014fb60e57bebff9ae4f86aea315cbc57ad8aebd21e7c117d85a7c86a2433d0a13755d))))))
(br 154
(br 98
(pk 9 24 0x7527c0b171bd6953197758eabb416399d5e8f86c751727cbd2ba09a54c1c6385cdc2837b1976a7028dd1dc9415d4227fbc2a62d50896ce53f412558b5664b0b415a97a2127dbaa6db3382c306ceadb14cbc14ebbd7cde7b7437bce8f9d653a7834d20a4b27b7574f3ca4fb8ea111bf375278bc0e76dd6dbd8c7452fbaa345a862bf8dbaeec8aca4a72b5b646853313c5e27d54dca1f09554807aa6669ffe14cdca5632c95e7fbd86692b9c6797a68724219c1509cbab4214ffd7707442ea9e6d0b3adc8fa2e5edb14a36a94e4d0aa126a76518dbcb8edcece598ec96d6109defc3bf62ba460cf2b3b412f4469a215cad4b25d2b9550efd5582a41d2eb104ed7277178856a5eb6c2cae233a1be382eeaf50d18e1b1795e57072e8afd2f66904f5179ec74b987eb52b94c42db0b1771c2f9)
(br 161
(pk 7 21 0x3e8ec19a2163aa93e754f36fd0892e6b177761558e1b4158c762ff4eb29d426620fd2f1ce67e563b0886d2f03abbc8427223e49f7f54c9a7a64282162aaceb29d423b2fae8b34f0b2eba9b5e4eb468cdaf5529d4b6ccb05d4fac73)
(pk 9 32 0x1d68b0564a0aab8bf92aab306b9c5c4d45ddc592d059cb5b0ecd21f8f9d61d6d3d90ff93cc945a7774c5314e6b941d8bd6caaee02e67732ec98f8b7c617c9f279dc0e6d530efc844173686da4ee868a038edba4fb245fcc58d1f53168a7f314d5a70893f256495a77a105c76f211729c9634791453e54dc714dfe7d98567cde46b077f57ea334c9f2523f73ab6c741e79770daf9bdcd364a0f407ed8a345cff33ebf9614cdde334c2cff72f8433e08293c965f673b267374dd2bd6c46272d8d449f0c5446e3625a883875b42b5addc92f383a4b568359c5c0bd12be3e25a09630705e2f1f639d6377b3ffeba1ec2b79962793d9972ed4685b5b175a47dcec733ca6b6275a2bb2f09fe971ad3567fbb13cbe1dc5fea90b3b057766706bad1c94e8f887ab6cf9a67fb9cc9aa3e8bac9cf0435b9f2cce22f0bc62b4d3784377db25e36de3913eceee0b2d1f54c1b8e4d41ae578cd30b4699daf527657d4266db0a54d8e4779f5845fa676d99e7a0502d106859f774c7212e8dc9e73)))
(br 98
(br 166
(pk 8 23 0x1ffcea13c32ed3c6717a351e10849a6aacd603d0725aa6d9e7b2fa91803f8ca45f548d0ef552558fc647537b4109a6bfaa6b2396566aad355be795e12dccae5e9b51f0d847962793a0c5e371e9d234784847ad23a2f1b845728343aafb42494770b6d9d31d494d68755359659238a83aed0bf538fa7850153d0da425740714daf8e042db339ac1ce9d5694347d34aefa1a1a7d45787d8e055fbbd35977e12088c8f8f48e5d430a11a9a1f9a4114e699614bc7f8b158c30dbe95a272bb24462d6702214748e7f8ba12b5aab550e7e8cc26337452081e1647c8e03c363a272b93d9e4a2ba4a5d9a8ba0a0b03a193ce995d722dea249a1a76229ac2252ecbea697a3a0abf04ace3dc7c8ecb7f)
(br 161
(pk 8 27 0xbff4ebaa29171a77e33c7c2cf1f2b1c673b5730a7ac691acb33998da2ecbd3e12ceefe848b9563483de9f4cc2c2f4173b3a78d37f3abeb1d7e423bbea83a1235f4ff58cbe7f324bc2c4b11338ed42d615cb52b309414685f513da60bb692e75573ec188f53ba6ed080f26b38e5ea8e11639d4ec14dbbeb7e10bf9f53e6b539b65f6392c42b90b19c4ed614777f43ffde563a851f6d8155e275d)
(br 121
(pk 7 17 0x1a2794f763fc47e5c6e9f36e0afc1d530e27a3da613ff4cc45e73e8cfbb6631c97d55eb3e8ba788e331c92e9f1d6dc7c7588a337daa2fe972edb05ce88daaad27017aa5d97fc6b19fe293af691f552aab47fa397d7e1106b380e67a113c862cbe6db3336422870701efc6db97eadc237776961bc100fd4bc49618dd3e67dcb93184b7088795adb7767552115317c661acf)
(pk 9 33 0xaa59259da2ba795a2bfd01e213a6eec5ea915e0e16a16d85414863625df84e24a71767a13884bef3c36074129776b90b6d817aaed34ee85d9ae2e373ade17d79e9e5f9e82e962f3dbaf0ac63d1398fe3e6eafdffa825c949c42268b0ba3e864b4178c34baea13aaadded84e0bb3c2c5ac727cf6143dc37f89f630d3b9cb2eab308a916c71fa1faab20a3aaa6aec50f848b4358bb31a3e9e0bdf9fe2111f764a49428d6d22c57495fc47c73718e742c278baaeed49251da184a0915885cb8443da3d564abef08290d3c929ef1c457f24b4243fdd8b7ea98cb7d5572accfff1b2563bc60b5f3f885d416ad32d48ebf4a71085d54b5dd8726b1eb1c2c2b6ccc3ac70dcc7e9f31d483dafe2e63f19d513eff0ec7c7a3faa8e938ce4f95dcb82afcc7ac7e80d4d7f67857fa0b9c7e3a9e6e177ae5c9e5bca705b5c4b1117ad319e4f13daedd86411d25849e89cf4c341cdb27c2a2f2849c538f4ebe82f7612d3e52494aee5fe89c3d63f13e09da19e1925aacbd3707bf4af0a0899c9e39dd14f1cc70d7b83))))
(br 157
(pk 7 21 0x1f65e46e95e129219e991bc335513910f09ca63a5236394e7cadb6f14e6ac5609cbff4ff99c5c29e7cdc0bf55bc65d6daf1f66eb9784ffea44c7251cd8e676b8cead2b617131c31105c2304a253ef40d9b81586570d8551038a65e676b0241246ec4f4fa701e57097aa193eef4968267a319c7335c6ec7590dc361f6c7e8fbeba71b8fb87cc5681f752b939965e670d)
(pk 9 27 0x6b23f7472474d17d9c475210fd4d428e3ce8ddeaa72b6ba1bc7cbf86f21097e77e88fd8e6c1f8863b1e5d894007f1ef3df3bf3e69aa28f9adb716c3ed1534be338fb338e46263f34d7319dfa1b14d5e5f75e29d440f1f478a747f190e2f36ce8cc58ffc53070d23f9cada19e4e5cef590df63b66a6edf423b90a3596a6d411cfa8725e1db30afcd0633511e619394ae465cbcf2d7ab476ba647e084696258ab3a051217a181e5cd9817bd0dc5ed61cbaa9df996f2ad888cf8476a568e525bf4177a167b179ac748417339ac421a51ae45e675b126325a0db7a697c22698e5eb0e5eb1cdb66988afb8f8928c4ced796229ad1e5341107cd5cbe8458362169ca42c5c8f3a5733feb9873eb2eb6573e507aa2fb94461623e636bc366bce65f8520cdc2e34d57c872f27419a2ab611cd65866732b7e8963acf8e039ad44225da5b437acf692e1c9cd6326aa2ce7d173d9f359b94dc670384a5f1c9aca710afc1462af01ce8834b81f083ada58842a124bb6f5f85b942631135c314a9b1dae17b48c4423a259cc8c536914cae2f3a8e9f)))))))
(br 163
(br 121
(br 122
(pk 8 27 0x133ff480f2840dd903b16de403c6ecb9b4d30b8ffd517c98423985c2fd6eb4a11af3fe317c7626a5d609af88f4239c7ca223ac6ebe70eb17de006beae665c4c66171b99f33bfe6beaa45e4f375a0c37d5a0fc3633eebc51fe73020184236a26d6eb492c22f98079a68e5709de63392c986706ef8601e851e10f97ecbd086190f484e960ab6942b22fae85f866edd0f4963a74286dd6913c10e45fb761ba3f36c8a0c212f8eb270d506af352b63e62af3dfb2f4f981e5914cdc9643ce77fbc679aa6d02ebe4cb1a905eea0eab04d41ccf5580dd4671a86c2c5a59fa12f11c7f8113299a3cd4443f2a2373594977340ef728f3b70bbc1ebcc855cc4d7a8dcbd43096916751b284bc4c7628898e6ae63845e1b039feef50c7c2c0f1)
(br 157
(pk 8 24 0xd27d4d80e4db780f0b26c87aaaec084d2eef09b690d059c0129cdf76038d80e1315d23386f9c9c353b23986b34865d99d6a12128f5a4dac57396435218484a1b693fdd947c352cedd101802958dc54ceeedce031ea8c19ba7781db46f415d257bdcb79440ed2ef759a57c6d531b9ee129e9b6127fc4dcacaf532736c123520fa703d3402e7130b8f4a4f59392e128ebecbe9d9593cc2e101a98bfa44bf7a5f50dbee1b289b898afd2691bc1c886726876bcd67f9e6cb7121c2ebe1dfd04eeb7125c3652eb4cb9e6fa50d502e72b10ef2dd5ba7d3def30ad558ec31ba71b80dc5ab167cfd32f)
(br 115
(pk 8 20 0x8da16bc04a48e7be58f7f42cf7ef1d63bc7fdb1128704e5d091caa41ff7c7c19e8448e72223f96eb48e04a187c98c784ce864d0f91d1ec576239a47b21d742f31d7bcf31be6300bbc4fecd954ce0dc2743352f1cfd678c5d431a80c2d8076300e1f10f01e33fadc51f15ef306a5f4201aa7f8d9265501fa5577b8c7b27c68f1c9e68d09b3a45633fd1f51098b94e2723f358e6fbd95f)
(br 192
(pk 6 15 0x1de2677be903efa39e2835e73eb9d8a423cc6bce273db5e0719feaec7d33ad380d7b2cefa798551ecf9319cbc0719fe9e65b11a95fe1aa551cdee799ecaedcc5f1f4d)
(pk 9 30 0x4db38aa42d229979af17f567c9bc635f561dab2380baa4d8d41e3cd5aecea731d6afd65b9c2855e6bcaf2673a3f0cfbcb78127592ccdaf41d24dbdae3545f7e081f333b6a9362facc9b19f54226cb23939fe4ba0fd9f01cf5e36ad0ecb23cd9576c43d540f9ffde0e5efc4d5258ce912941838aa7f9641c55afc550d07eeec8f44a21b419489b2c8e6725d973fe6de551676fdcbbc904ccf43eb26c219165f39ee77b5e2667aa98c50d57d0da0fd9f23b2cbc33b163f63024d81503886567645bd6e71c2dcc8ffb8bcf2db5d86a76d512802c513716636e64c73675a5efae710b4bb3352b875ab1e47ea12866a169b19b561b2846a47f6f00b3a34736591f3a50e7485a736498d967f99db7b24991c0227eb1ab9b6bccb8ccce47e527fc8efaad9ac73ec8367b7789f3af83d1397ef24d1ec54dd541b9c9b0d58b4426f6f30e40e5f1768cd04233a366daf47937b9943e3aa19a6300bb450f0580b9d9676a3f6c01f6f14c5ef41fbc6cb2edd93b7dc47dfbcc62d5c92b9af47cf68d7d2f58c1603354d1ed5f17)))))
(br 113
(pk 7 32 0x5f984ff55cba6d5b3cc2f02cbf213a28aa4ee5cae7ffc601f0b1417fd478d47f12805f33700799e380e27df04f5407bc25734decfa29bfb94f3dd2184a3701830bc61f27b7841b3741a0c8936db488887f05fde563b88f58a1ac3eacd66735621309cc488fe6fab6967854a5dee7)
(br 125
(pk 6 23 0x1c454753d1cd9e7876d462687e5bce94a581fad59eec48adf5d3938d70c24ba13909ec04fc49f2b6c27030604b39d90d352ef9)
(br 115
(br 109
(pk 7 21 0x1ecb770df32093bad178971aba83562fd3cc73f24bb745e1b3d81c229b06b96870b7daa0b7d570734332ecb43ef0be9ec2caef3138992fd928a9c87c8fcc6828fa983cfc6fb1f20e480f32e79865d95d6329c350b811e387df42ee267df)
(pk 9 30 0x556df6eb4bbc91758dc0e6f8a9e61f0555c6999e08ae33d9ce4c90a9040c2c6fc4fa160d6b67957dbc556f59efa807d6d920b8901906440dbade9bf6ac5eeda5f6b58253777da80e4e374f6031343ef5bcb49d68d2b9420e2d7e3dc8a3e0282a63ac6ace02474b10ce3e871cdde178044d47f33db7473059b8eba3220be45d33ca5c3dfa1cc022f7d3dc8ef8ff4c6058d55c33891e8e6e50cfe522cb2f7d762e5fb248835f2ec61835798092f672b80b15ffcd9239ec7aea69a8bca3feb08e350bad82fe446d46a2798ab17bafbe63007cc3e0b5d1d9161ab7cdf39923defa2a2b859385e6e12eaad095ef5b2cf31cde5d947b94353fde33b24df4051f23a9cd9defa79b7db7e38d27b37097ec9c5eb0b23a0938d71e01cb26b1f3cc170e09f1aa0ae0685d947fe4133ac7f952219e867f25d7522aac7b08ae733cfd0ff0bbb2fa2c8d2672e3a0a3ef180a98d2ec9ed1acb038e61b054a6f72b7d55f424b948cca1764a6522e76453c4a64c338b1efd073e2c956cc2330122b5f54577b86ca6fb0c6a02faf794697473649ac59fef1898cf8fef5f))
(pk 8 19 0xcb1cd8e5d1b80ed34310dffc1df6698609be4d1cdebc70950d5c7dad8180e61416e706412b9e6ada1cc78362985bfba3ad46fc076781100c85576c6f222ec53370319f46dfe449706cf31f8e9130d16929dd9f72180d74fbbe48ee88f7594e398d4373d154027bf4bc916e8911b29dbedd2137cf5ec576e82f576241d2d9384e6156c7a63abbcb75560c91678b1e5ee2c362728e7ccf04d6c48812f00e68052c488d9746e12c76e9ec9667c100bc80e0cf1805d947b747bb6fa353ca5c91df3c80c3f1)))))
(br 167
(br 133
(br 146
(pk 8 24 0x1bb37480f374d8ae9701bdc626e8c5b49b1df5284e68faa8b7938dad682a51752b46e0a9d8478b7ca2377586c721af592755701e23bf1c7953566df094380f2baa845f5fc270ffe909785f554b2032975dd7b289ddb67f01bdc6272f57686ed27bf2598dc2ce9c75175269ccf6145959baa5847edbce94309510550a3e38af9cc5f26e70117fe801ebe4445f8737dfcdd3791)
(br 161
(pk 7 22 0x2edb691fa47e1c14ae4ba0cad21eabfa347b7bc7fc71e67614877dfa51a7fe835f1b668fe0525be9d6ac51ac55186e45ca7321a0fc8733ff3891fa04dd792709c25a9eaef1cde53c1135c9aeaeb4195cad1cc4e3bdf)
(br 166
(pk 8 28 0x9441a44971b28d8a7b91152f4224b8db8e0acd2468748da3b0326aac304bacd9306e88c4ae277b9f44ebb1a5f326f3c8f4ba34bd418480cbb2b8c5eea2f31f462a10db578a5d95c97138103ba2121740f813db4b1c976e6576b45d84d5cbd79e9149462f74f176ea73099a64a27ab925129a5ad0ec49360664e38e617de0527b88e66b7d616a8fe29291e1cf88882f42756b4eb0d5411fa127ac73f15858ebc42a337ec2c2555f5ecf3e8c8a695cbb7f)
(br 180
(pk 2 2 0x7f0969)
(br 109
(pk 3 3 0x19fb31622da7139)
(br 173
(pk 7 31 0x2cc0d9dec7efeb37ba182a849f2fa8c7f4b096fa0d1b254b14394b1d6a16a3711bd24affc2504d7c7321d970c6ae6ef7f207f94b1bb8e1d224a62b6ac26b7b9431a8f4bacbf02c524a02ef4f103edf01928576f099cafe8fb14ffdcc399a7958b447f3be4a4f7b912ecae9b)
(pk 9 31 0x1d30882accad1bd6380d9ffe8c5b786347c06dae70094a35464d8a6f9e6dbdcaa2c50139c89253faf4d2b78fa39a344ceb6284c890725161323effb9906dd51518a42dfc973b51ac52f4be39e7c0a29833ac9f46b14623b3b4971341e9349896443d8a1147b751a6b3b49751c9415dccbd1b50624398ff0631b5c48a4a8d6acbd27e0c7dcf8474a19ad452c48c1ed88d1bf73d8c783056d80ac70b5785dfcad20e3e697b25c9f51ef06bc197e4472863b0da89ec73773dd3cbb3bb35d5cef12cc54554e9424ff3606c717f3ccdf929de873f8e1173c679fd09f2e947ca31b7492c25d92bcf6f7c51dfc473569dee9296f4f05b149fb7220914e1518acc9e03917ba18ef742618a780c77859fc2f2279b943bfa26e87e902e292e36fb8d7dd3b5364b5910e7980c89ecb78e62460c598bd90e7cef5bb9de3b133ac7ffa79873a2516d38a1ee80bf7b248fac2fc8ad4b79d6a4914f24aee9bbf2bf5)))))))
(br 137
(br 166
(pk 9 26 0x2fcaa4de272a90b6109c52591bc3f7ec5588e9e27bd97fa4ae4c6113332fc4f270e268dd445506e50893c9a7fa1dca573fe4f0891fd302314ed06e38e7a640fc53aafbcbf1d39dd135dfb314c51e1177a6b156d228e28b811bf2728aaf7b1c26f61683fa185d6ef014d4135c2c555b5e16ea5923844d607c1afc0784acd0f8ab785b6c934d366b2bb1c592b9f5f4c8ed7858a1cf616fe30946fc5f438d836d697efe3ffcc13bf47bbd0b41f9fddef3fe92efd98aef6bcc41bf15fc18618f62c68e2aa5bd45b99d84a0cffa412bb20f1c9e25198daf74eee229b24759d194564bd5a876aeef28e382503f4684462b4bacb7bc7ef7516389cf66b5df04b316243d5603c2cfe83a10bf7b854dc62125ebad6a830087397e99ee2c45f8d36437162fceecc26f62d9115c7cc9bb4be33711b4f19ac98d6c213f4c24aeef3b269422e0457693f693714549a270613f7a1c56669ac8f629b80f41ede15d65ae1447211bf3b0ed5d6f02a31358261c819ab213ef4edb62d3f97d063588f8465cd8d3d85)
(br 171
(pk 8 25 0x6e165e134ade536e86c2544f66ee245674d5f1f472366ce952d9fe287bc22deb8837476155325b437036a7dc73b16a6e7fcb2db21e419bad26941e6322849b9af472b4e9876b78c2ef6b1fe8321e6941a01f401f20e6a2c1350afdb6e2a26e8f0dd85ce7f0175418881b933b4dd808449e6bbac397e720b287edb21594e6e4dce9bb01189ed442c9ba79a4630669eaee2785acd376d9104efe306962d)
(pk 9 28 0x53a90f6738b930d94854dc4d25a79dcd629c990edd956277b8086cf9a7a88c42414ec27dd53315a607cd2ff8224f74c4121fb082e920a784a4fb7503e31515902a4cf64bb69c725bc36f09ffd4cb61b86f8a5f43844042993315de94c2543d195a8f8c5444eeee73f85b6ffa27f51a54d1f479b54275bdcfe12021b0958e311de8ba82bb427297505513265b0d92df84224394dce8fb7db7fd638b48ae5599a40bfccdaf3d4ddeb743ad4d76315126a36393ec335fd42a76168d371169b8c60a782762127a1b1de9b7dc566130a2d593fdf87209acafd4c6281f3feea16ae0226e769b22acc43cd94b64b2b4a5b6e22d1489c149f8e3bd53085f780a8492d66a789dc6f427d9938a5e981ef09caff9c73e5fb4ba659f7944a304ae2ac9769397eb74e98446f49fd42912c72795cb22cb782cdc399b8305267d1d06aae0aa844079b29b1092dc37772acdd41509e2714520d2c11d7879b242304aad318c5ca457a69b053a6df57638b42cd6d7)))
(br 121
(br 122
(pk 7 24 0x1e997db6e76ea85e6117843b47047bc1d8916373c2372608b492d064e23b643b2beef8d75af1b1473f113019ad23823b646ebcf69b7a9a6a4833897c4cdbdff39069db241a58d7370e4be730e3d40688991cd71d9cebe7b4daa4543986e3113aedde8d210733967d98ceb352ec22f33b4a40645e223364ae538dc3614f12609fc8132e472fcd)
(br 87
(pk 8 25 0x390e6dda9c50b23c5f3e45189ebcc67fc3513b9c73ea292de8ed8f136de5d8cdeea1017393eadaf9f45f8f47c2e021aa1f96f3b3bd39b56fda13f158a45f29264fc68271521e43a34dcdd3d99f294f1386a769084dde223a54348b14268d393cdce39873028709c18c4ffbbc06eec47bc24d0687facd8d5c186e8bb62791f03343943418f4f3e373a6758e6025f7b96f917ff1186a114b)
(pk 9 31 0x1369a5ffa214db6d0e11469fe024dd689e7309891a396ad9147323845d9469ee3e798f32443421350fac1347f8dd90724fe8451a134dadd8c51be11ccec64c8b647ba7bfe28fd48a58f690e05f4228d3651e4b47c5cf26b50c4653156f708bb136da53dd93fe83271e1579a5d4ae172ec77f4a7dd07b7e69ab76330b9308bffb5e538847d3db48a976a24727ba8450e215f6dbdd4934faa6833fe315138a9488e69f09cf308a848fbdf3847f57394cd92ed3657278850e4c4edd27c8e7fd0c737d08a845869876da8f7bbcd8568f8879fe9adb15fc9b24b244dd921d9e7c21dabc2e4d711d88436174dfd26327ee59e4aef69f53e7b8a1eb44364f8124477eb08d831fe72859273c51d45787a126cdc27264df8426a40422350ec4db985d2216e22b476f725a889dba2ae747d5cc27361d8c62175ef)))
(br 171
(pk 8 26 0x46168b413fdc7480c87167b4127da8a5fb5e4d30fc52a346314467edcc60a82871cd98c24ca71405de62d9914c587c26721e62e1c163919ac835718d3bdcac52d05df5de46be3c8068f129bc2dd34c9e23ad38232d3f6a09d47282235f8557e6c4261bd0a3f247d39a3c5fd7914539237b18ff27c4df71c1cc05f6d5de93ed115f911a5b7e87e6fbbc245a6ab1cd9d9fc22f1831929b4d5be763958cfecf92ca444f3b621)
(br 146
(pk 7 23 0xe51339bfe216525d94cb2692334bcb757e0b523eafa84f2a31f14e6211e22cd560b2d6a95eada0f4e4d21df91f513688d3d2e9cd7299b807ab4d97efe4103c425f8ddd5ba213fa3546241deea5b47d1aaa115a884fe5e9ad7b02a53b7c18ef9cced920b3704e39baf64d113f8855db64b05)
(br 81
(pk 6 22 0x75baff3c4fe5391c2230d500d4cabe150bbb35b7f562720f74834dc73c918ae7fe8ccb8720d3eef29)
(br 165
(pk 2 2 0xeecb2bf)
(br 125
(pk 7 20 0xec96144f26538467b17793f479f11da2e52138f9a4df58fa4fb241999064dc5aa4ddd2ab3e7d3bdf1e4ee8483e71d55d8a12a8c25caaa2d7141b9c97361d84562b9dcd25b9505542bfb50f90f9694b75cea61cc9b069f)
(pk 9 26 0x1362f13726e51893d440602fa275f315a62f96b1cc5139b26fbc64af88822c5778b02e1d8ead900fbc5647fbd5cf589bbec643eecb8ac66995d84713a8534ce3f317c0d848f161b649d447e9f1976057b139d53c5a4c3906f924e1c2b93cb388f361aa1ec9e2779b0ac2fe80aa8c7f89d44e14bb2b85c0cd209362b7cd6c93098a7d26be1427468605b523eda1b5117ebe4e317c8b17c0632fbe732d8f79be228d8be4c05deb1a0bb1370984d5c172ad4436dd5fcd85ff98739a573929531341298479e7c2702764993cebf4ecc3fe27d435711ce2bf43e469cdad451e28b05efcd42ffc9764badd94e55208d98a3417a935ac067ba9ad4730b45fef4d5f4bb5195f49d29de82a32bd98a7dd20bc9d8c3270e6ea2efc89dd3be679f777a78fabea48cc52990e467b1b9a6163b1e22a2fabad4482c69f2616393e1107fe5f243eae3fb0b1c977ec623641033db74824e03ca718459cb5497349a395e4bf0237e366e9c248207966ae9b2088c1907bfab)))))))))
(br 171
(br 133
(br 137
(br 110
(pk 8 22 0x1ec8fc6b3e8f7b9ae1619bdac9374f6cb9f59e33c66fa7d3b1fdf414fa7653d709e302e71ba310bb5c0f1f23e67f138809d63fb67d715082b4a0fde3468b4961277010b6993534ccb9dc2c47c7fe8b4a77393191fdb01114edd691a140fe6c7095b4f143ea65cd2f675e5c96e9cd6da7569351b6a7ea036e9b566eb4af296344a18d4301b74ffb8b6cd62d648ba3c967f418e15fb9d6315aff63ef91f08865fe9d80ab9858768f29d7cdb870ed1c8f8d0ccbef68ffdf6393)
(pk 8 33 0x3ecbe7f1d6b8dcd3648e48ff5fb4d2da23a3f75adb2b4ff78ac2c3f69bbfe3da0c8a6d35c8fdc55ccad4785c44d27b1d419ffc23e88a116dbf855d69d32b49fd28f6b05e347b4f05d926782fe86efebf58c8331239ffbe6e9fde31ff16312fbcc82df37cecbc3702bfb7c63ce1d3cd4258c2253a3c8e393cfebb8368317b6c74f31062ffa825385a66a1df0896f2b48ef73fe173ed127813a86c2a131d854627fbdfc60b7bde900fc6e831ed03f1ec5d14e307eae619c6807e991a14468bcf6ec93c9a3bad1ad5a2349c795ccd28e80a22d69a45f7f79e34a2f27bcc077b80c6207c8033ce97ec8f0720f885eda6b4747b86694fb745f53b7c98d24de635f3afc8fcff82e079709e798a7d2a26e0335c0e3fba68d4b187))
(br 102
(br 172
(pk 6 16 0x20bbf7d1f2fbc91507ef18d62f9af1b6ebdbbc06dfe214effb8efdf231af5647063be14dfae6369d)
(br 181
(pk 7 15 0xfb5a9ae74e06db25b7537f6cdc69be7e4165aeace60b136b6c6c98c5fe62a67d495a29cead41567f5e479a515aef163da7fdebdf3c6ef51ae603bbd8e112b4e7c47577bc9f3fa6ef086ea4e9dd286eef37adf7b05ccf8a77d1f7850fb5e02877d151ee1b25ab820e675f30d85)
(pk 9 26 0x1b4eb41b87713cdba7b8ea92598fbe0b7e7d110ebfe64963bf47c2546ea3a6e57340f887bf3718846880aaf8cc4647c7222f09478eaafed6aefce64737cf7436fdf8da6e0bde0d8da74a5eef989b2547c8a47b7bce307e50a3800f900fbc560bef9ca2c3b5ccef7a5f18e67799ff40a3a168226c9557bf90586f0fab3bc7db95ae827991c54d78361638fc231705fbde963cf734a0ea2bbc0e47a386f0b6a717fe9c608d71d551b8c60763fcd7314bbcf367d92337d7af7cc70b55398beea21e4a9c8fef23ab99077deb31ce606e3c0e26f5b735179e6d7bb1fc9bf7e2a430e62f56fdbb6e2d79a6f19155cc6634a870a77d5af587724f7f25f107e0beff30e86c31a9df58e1bf28758e7306d67b3e873ccf680c4c98f8b6cd7f850f8f6b4c6bbec525fe5ea3807dde5f522fa9d5ccdf477964b1cc739bd669a1c003fca41e2a35c8a83abb1e910c578c5def3dfb5f5ba5396f6faab734391c82318b5eaef3714889e7e4e97b)))
(br 88
(pk 8 25 0x58de4e937d3db94620be4e88c9b6c621100b2f5544030e13e7148b9a59e35e4cccaa31862a2f30ddf6842b7b2e733d6c542fa18cff8b0af7b5095a337380844f379e350dde7dc261ab9fd67131543ce731ec9f08ff240c4c639ed15d234fbb3c2431b9fbc8f3dbca0ceef1b6d1f148cfd6e72fe0b94f323f3fef0a1c7306b427d8f30229fbcc50b77a3ff7a8f3a4dcde498f62e7d027d0aef51f00e0c8d1b216fd3738eb140262f72f)
(br 81
(pk 8 24 0x47033fde45bc66f8137e0b94d7eedbda42ef19a64fb1c366e79f582e3c2f12d3c99e9b7caf6d007ad799b9bad47b9405e3ac41347847a9efdea73ec6493710899e799ac2cff8d611dfec845267fca727d8adf73d508ed7e13bde33593da51e6bf24c92f558702e4de422714b469e40b567fc9f7386adf3a2ac1942da0147de336ab12bca747bb2ab8adf790d5a466ef639cc476bdd4d63aeb5ee8d3dc23e5cd6698745fc5d4fbdf1cd0e3fc2c082c763dde72e3dad66991fb950e6ff780e4a9)
(br 112
(pk 5 10 0x2842ddf178e6178d357808e6e3e4625e396491c15428639f39be37f7)
(pk 9 22 0x83163ac49be744fa5876f18d9f402876bc83c5ea8a4dfc978f4ab989f25a0de7e29de75a1dcec527dca2685b36a85040f1a0b993dfb987b68dc4d320c45cbd43247fa7efac6a5ca7d11e2a87b218a0d589ad199ac523177a6bf1b15e620f14f98186fc9e453c5d4f2260316713ed04ebef05bbbd9bec925a1c62ae67723b5e6d62a082a8416ddeff723c162e2305de61ba0f3fd42861b47c0b0579e53e91481a0c36694f9306ea77b80c6a02e71f749478a833ccc416aa73511661bb5f17c82c34f7d488de1713582ce6f231795e33fc74224747fe87b4ad164c5ad1816353149866a3f42e45d26ffb9a4c5969c9bcf1ccff80c35015118915efe46ff9e39a7823e17989e83315c11dc14d33a57850479c6bddbe7b3923c0432fbef37df5219be9ef280f899ed066f8b4edd29db9bef7869efb8828eb4a16c709d67d828d8ebbc6b9889f2337714df0375fa7d41f91595aae6f19dc2202ff89e5501df47d42ef3b85dce56b8c112ca51c1af7dd5fa451cb9d92e5eb475bbe271a237bf73058b48a8fb95ce55264750f641a90662f33486d1be4773c818ebea4b6e9f655e2f65f9f))))))
(br 137
(br 121
(pk 9 27 0x5f1db9722a3e19d087097c09a49e8e508882f361674a6cbad2b467e6a3f68b266021b4daa93088eb0436724775a29bad2f26aad47fd1ecd3f5e61c8bff47629f8c060234a6b7c8a77d822bd9f44fa295634ff6da19d57f482ecf1e669aa9e4c22a26e2b44e1c4d9b86fb6862f088059c1781b761db68cf1e4df5a044efe804375375a2e47de67de719d3e7b72cd608fd3fe4d6c621e10a29ed958496598ce9463f21896fe9de919e890acdc0937161b3f4a726d7cf691416d7830628325b75a27b95a1f093a5d791e1143d53d3692bfc8538dd54cf79a204f3caaa74f178d72795e86cc659509b5e4dd750a9ffa45fee17afce994e8310a6d0da5f67d55010b508ec0c229d6db9a8cf6b0a9a5ed1a7b52fbc6d80c186ea6748f8ff7651e4f17931d01192ce4f46aa8451eff837a1358b14e6269798171e7cc9bd36941f91d7ce070c6809fe2de5ce2f27b751e4bef61)
(br 115
(br 157
(pk 6 19 0xb1be914b22c8bd2f71a45dde6fbfd3c2a6e0309038c46d390c4ef8d958d3970e77bdca674a6cab1019adc4dffad25e3bcbc2237021bd1)
(pk 9 23 0xfad7d2da4f16071d0d82fc8943f0a8d3e10ac743e2fa1ff11b5f5159d3d9b6f2bdf50f49d2afb5d42af20718b750fade3485854dd0f2d859e971439b9d28086fe42a4562fcc6187cb24e427adea2ea370a8be0874af0b0300a89bbc20dc9b7d3c67fa05ef0dc45548ac75bdaf74e46a6ad259120d9b28ac0d3fb93ea21b6f9c80bbdc296f377174f0fc12e2318dfd2070b849d293eef1d63129e88b7857505cdc8d2f82031b46e128c4e9424eb2d8847c2cc63921ff9237bd069fb1076b15bd8e0babc37677e2cc9b2c95ef8eb1d65e47dd53c53a23753d46cc7fd8c5fa7aae632fe3fbca21b72e390467cc6e2b785eaa531d7a4d39259efb895e5bd1ee24a6dcd5895edd2de2dea3c06c71a70f7dee94741290e3acbeb7a34a3a13f418bbdeea32b34cb13cdf3712df2d9f5dea24fb5d895eb20d89fde5950817df43898cff55426df7ec59beff0594ec23777ce9bfc749f689b82e8d2cc99c8537b84b74a737511d1f3b31b43189d2887a42ab329dba05f48918a888790ae56753947b68621b1ca89f45474e95667793d6f289b81b5))
(pk 8 24 0x514f829fe6d714e514f9d335ddef14579066d73cdb6e3960dd4fa4ea26037cdba3a4f77aa2dc305fdf1a3f88bdf1e33a366cf6df26bb70cb2cc6e747b6f5f4bd22cd5d46e261b6dee57651e7991ff788712b635be03deecf2ec70ffb5e6f3635ccc7d8b38d322bec96cb25e81d44363a9b5999c256ceda43cfb123dbd31b86d1e7d9c7e8ef91aee98b05daf147bfbd3d99e08d9129ab6c5b31a1cfb258b26e87c7243a7da28791498d34e0afa69a0b3fe183288153702311785e2c2f7cccb86dfef097df1a67c06088fef110054eff90edf7ddd388dd04da8d23618e43711673bc03b68dcdf2f164b5f82e8f2e144dcb22dac47c3be653b9dba14e05ba6e16ec82fefdf05c1f90607d3c0b95eec8b3f845965397d040e677d43d2cf)))
(br 121
(br 122
(pk 8 20 0xd623799422c06073aa919997148dc5c3a36f58f34711e2e4c0b71767a8993c36eff205896f32851c733532e562a4bd41551f606dc2f586fdca2a123812aa0cecbcdc49e333c23a4c271e46f78eae26e266b793acac59484f13ca68bbc6f60c4defcfb61d38f39c4a506a86da4bc3985cd3deb1bb279a08ce4dce8fafc04330bb9cd684549468fbb223b5be4d29f39dde52173cd1f508093f062f5f14b14d6293ae2f92cb88f347a791bce738cce6a1237bc1d18c7c360434ac5162f21)
(br 110
(pk 8 24 0x132f852fabe26218f72e8735e5e022fd08a4e609c7cd82239ed8fff3896392932ed7add884d6ce1c9f40dee676e97a34af094197a86e2cf01d5a5523157dd4872d91f68d3e517a51375add19844049ecf8bded1e63d36dd1199dd6848bcece215147de85f446833d93e272b02abe9b26d9cdf24a2150929addb8aab5e56a589d32293c29cac25afea629098afb0e7ce2f290df6c586e264785cf65391f96f1cea93e83f09d8c4678c33ad3a3c9e7f8dc46264fb5efb3536c15aacb936431f)
(br 106
(pk 8 22 0xa120fc9e65e9b73a199e1736e84dc306212f82e3dbcbe7f2c01f9e20ec1a9c2f86e7724362fb19ee5397c5f5417794db881c72472b4ffbc6aafb0e6d8bc7217fd0dea898ce0e510b9920f9f145e6fa2f131df23cd9f41f94e57becfaaaf2c96da9135c933aacde282f414b1d714329c6e830ba8a7cc536e88fb447446f3419f41d42730726d671445c4cddc41b29c62a31f2dd9cdabf59eb106ff9fe799cca77d2b4fa9f438b)
(pk 9 32 0x74236d75af33116ea866424f8b99c27e7c8d3b22f52597a1d1b454226e2314819af331b4847b5f3399ef30d93e9b29c0e17114fda568f6a9089a42bfc997739caf8be6614c6b5fcb88bb66d9159ea9323e09f1e9b260b899b9ace5feb567feac39b98ee5875c7bc60a63c3b5f26375b1143c2275d6875e7b28f91fbc2719b044bfb632e27ce7d333fe6b26d9f2418b5dfb79e6d79039d6d7a3e1db8a0907c29b36b6c64fd094d9b5b6eb11aa7c872ce3df3931e6fa830186dced27429cfd539df61cfaf279a3596e75f1e6fb2f0eaa446a95f1e5b49e4229db26b6247ed59ff358bece9b115ced5a6c62a2173fe6b1515a5f3da5eeb467d5ad599c4286c4cf2955fa0b4e5f333ec588a870f33b08aa848f0ed9f6c68a47a366cdd8212fe9788a66551e6663b6708b548498ce3b17be8b09f38cf79784ce2173e59ff3597e84ea34a9c9f36b7544dc0e7646c37e25f0188cea3733c2279b24d9238584e6d9cf4cbcfffac7f874798657f503b9ca729116a8759c67d78b8d22e47ee2890fcfea73))))
(br 165
(pk 0 0 0x0)
(br 200
(pk 8 28 0xcff7efe7d1edbcf316671deefc105a9c6767efcdf3b287cfa3e8269a3f5e29b19ad8e14efb2c04a747c251e57ab1e227c3055105c453ad1fde2f1854af862892f690d8371eda1bfa5ba21e2f27cac5a3fbdb780c3687d98ce94145f017ade1764f32d638e66c32fbe8f82a849e74f4a578f3a175af08cfd9087b5f04cf8517e3cea34e63cd8efa317e4ec0be2a3d0ecb051e4594f798b1f0bfdf923ff1db79d46c33a18b96608c274a1e24d99c0833e9177a6153582f1aef41713fc9bb180efb566ee720bf9f6db)
(br 119
(pk 7 28 0x7f39be9971b85c55e21cc131c1f17f6bc2c97f1572e71698bd5a334d5d694cf30fbaaf08bcd9598b46e173cf6d15eb5a9b848add3f9b9b65a81f6e61b0b143f343d66b510f2f4b306d662a3f8116b15bfc4df18cfb1f6d31fdd3833cb709791c58e5160b7f3ed7e2f7d9b05e2c7dc305da85ed35fb7c3f8bfa22711cc05ac7dc1)
(br 172
(pk 8 22 0xef76443c5a5951bad15133ccdbf7c58be4667f0ad2c4cfc69be0b924acdffaa3827db1803690be421ffa8d2d79028b6633a59b16add2d1cbad7d671f4057f8834de4da2e2daf413b24c8a6bcbe82f38eb18dbfb2fbc4e2ce613e813d2f7a9034e316d0a612bf634ebf519b4cfde0b3688c8a3385e3620b69bbd482d02dc119fc800bff7d4bef11d4a31889416701ceb0cfa5ae6d231577daf33fd0a824da1d6248c36093680eeb0dbf6230ada8b19fc83fdd953bea1797de20928c5a7e56069cb435ed54a8c9f3b35)
(br 89
(pk 7 26 0x2bc7362afdbeaa53bbd0c9e311d1677bd7af23bc6fa8fafc16be87c474d7b21d61019eb2d0dea96a610118a8bcfa89bea2d764f377bd67d6f8d5b98089416aa7f80d0fa34dff58ef5a1cdde679c8c265c2eeb72465d45d466177780a9)
(br 179
(pk 9 28 0x47f139b2d0e1138fd26ad6143cdc1717f8ff6bbde426cfd191c1cc8edfa105fb23ce3c8d7f844376b047944c5825c4e3f44ff227a6341236fc7d1247b7942e51997e5ada2f89e3ffbdbe8f7296ad6524d499e7f9160b6d7f6afd075e77b8d69ce20b97d1f82cdc47e17e59627eb23d3545059c635f4618f237bc04164d964d77c2d47388881af11205efb15964568d96c388b33cdcd938a3d48bfd89ac8fb798b041733fb791c2227eb28a8596dfad3915644f3a77783b42be96dd97d16bf419b136f0596bbce23347e3668e1f1de2dcaf2473cd0f899ad557e164cf3fdd913478b5faf85f47fc5eb0a6f89984220217b184611f79cfbcc5f52026b0b8b579fd14eff1779c839b7c582f5e6b5f9fb56341f080db1b427ff7a1f164f23b2d1f47bb2f59e6f191586fe41c3dea2dbdd90d5ca8f7856378de49e3322b3982bf57e399b0546981f2cc56d50cb7a8ca4dc25aa8e07ca5e4e984fcff4e3bd65ba25432d76948b2b081f4f1d47fa76633a61625bca57db362690b7c8e49e3994face35a72d48ca3821cd1e3a7996f6599f8d358a1e9b14d5de714f2288dafbf37ec6d3)
(pk 8 26 0xa64cc28f8286f6a5265c0a2edf011bf8f8a79b627d7cc22f152659cc1ce85e584c51cc8cc50269ef0e6b50a35e2cf347de31cccd7c1ab88a4733adf8d34c12898abe530d9ec475a72d505472b0871696de131e1f6bce9d34d52b411c88e6c459110e62ff10886a148aa6a117dd7809b4d246df77bc36304dbe171613ef2561d37c501bea1f1ccd9469b3c85778e40362a4d2465bd052b6988a52399e5851aeb5be9b0102a6c06ef6293e53291b8a96b052b08968f3c56c43a7152be28af9b42bc267d8ff5be4ae6dde37bf0dc620751948096f5f8e623712f94ef29e2f80428dddecf))))))))))
(br 101
(pk 4 8 0x2393ce973661aaab8a0ccf)
(br 179
(br 115
(br 207
(br 121
(pk 8 23 0xb50d4026962917ea568241f203b3dc45af846a5ab59c4e635bc239b09c82673de14fc40c8224fa58c8a6133dc445dcc9bad1affa6616027daa2ca56fa243d85ccb84936bd250b8f38fbbbd48416ce40498d0faabd603099b1b46bc4ff29d550ca64c63af2803e2cbddbabf2b661e334e658119eb516223a0b6711cfd67b28557bc4c68a5a86df32b120955509666cdc52798486a539f4fa09d15e7427fa3c3abe372c62e7b7acd7f9439304cd9af0229efb9)
(br 146
(pk 7 25 0xb67f7c4a0ba12f1cd03e50bb6d4cf05fa7569ce9e6c447aacd6451c8c461137d5f58c6f8b9a2f9e66d34d0867b69607c2faade4d645e5cdd57312903ea72a98a1d3788737d7922b5ef5bc2aa678ce3e3c3bf3629eecf59d95f75a6b7848e8d43a6a6c6ff179dc8cb3cc39b1bdcdff58096ad78dd84d647e1f89c7ebc29bbf)
(pk 9 29 0x748652dcd2b0dbdc0681f2f9846114e745828749f496af98af25cb295c945e3340faec4deca851fe2692612b75ee1b5fb14e8e13fd1f1e6497e8bbd661198bfc6287e9e98b44bf09cfb72bf1ee90c5176bdd3bbb0d9d523318688bc52faa11667b580da9b145d44dcaacaae89a54715968f8cc16be7328c364b8bccf0e85312d46ef60b47c179f497bc29e89761f7c273250eabc6617291b90ff7bd6046796659b50735e01e2df67c6b0a611ccd713bbd0f8a5a65bbaa372e5de524bd1acdeb17c1125a3018494acd5b16bd6958f37ac3daa8fe27ba3c2bb233fc4a5e1015979a65a7798b5eb26495eb3ccb7a3c7322a19981435bcf889925522ac92f848ec24b70f98a2c0e2928807d88bc6205c506e8efc52958482b085ace1f8d6925bf75a1301aaf0a1cf3598732d4d85d0892dff794c8725bf081c2e389d0d394a864a17a6fd6531e6758b77ac834c9a56a309ed2a85af2394c940b9f1797d362ff7a19de2e05f584f8dcf9)))
(br 177
(pk 8 25 0x40fb14facf55d2317adee55ef1554cf37ac9cef1605f7c68fb1e2509ddece39839bbc4ebe128bd256102ea62f33fde6f49621718bbd2506febd66b4253612a5bdf0b21298406dbdd235b4a5898fd663989a84637e769d7ba995d7e6b72b8a1c618f9e6398d298fd2dbd677bacefc5339dff457933d184264b8b8a7de23b5e086d61338dd66b92b9ad09453bf3bfed13d642e6f63fc433b58668cc737143bea859f0c334f6bbb71168d70f925ae662f654235e7c43bccc3e333b2c9a6c67e5b4dfac592bbd972673d8497c729b56c5bde6e177a6c79cd56ea8c22fc98af186e96c5de117cf342ce4b64e2329c5f5091faa1717b2d0fae59f3cdac287cc97bc71928bd54cf67ca709fa0bef81)
(br 189
(pk 9 30 0x3577b6aa8b2a6f18f1599d1e2c984c35ec44d8a1e87fa72bbc68ac728b6980ae55a702c479b40f8fb36253ec388fe3e6987c73468d41ad69d8a4da78ae0e4df7da9e66c42576a53279781c626cab4e9b159ae52d8196a018b3a01aabcbea5b1cbbd7202ee556f956341ab39563b2622dbcd9de4ef6315e0835016f85f13cb08aeec48c4acc48c2501bdc972f13a5b2b9847ab543a8b4964e5c670b9b18a1c7a53118d46d3995b296b08c35ae614ceb6bdbb2b35ab696d6a861b51691cc7a59c508c623d514d8bcf5ab5e76a1ac6d2672cf78571a83ae5c4eecf2aad4d275f45ecb7103d16da5d28d1a9f7145d9e3f27f9969dad6ed96e53163eef260ab7d1a81dde1679c57b0c31ac54f04fb2373591f9eb1a91bde3a0bfacb3ccff308b8663ce861c78dda4b90e752b29a9c7709b08591bdf1e4ac3525ca1277d29c0af89712ed2746e29ef1ae27ec58ae50d80bea5662a8c51c7b6ae407f4d421d0bb5a2705dde77132f28d8416b91e8d8b2d647a5b1eab8d70dc744e768b9564ff20193d8bbe0c4ec33a70eaabb4b2a335e08d76915de4bd1a86df7b022d9fed7b2c4c0411f5e6cba795f7bc96504d60b372282eee87c687f85b7aa725)
(br 201
(pk 9 25 0x69bac53a792d8254f188bcaf13c943bbac55d1874a60617ee11499dc7d60ab762f33eb7dd94f25be2b909f7da063ba6bb14b6dbd16afb546b25cd565197e2513978eb03dbb1d4f3bc22d8c45e2715fc8a721a7d1377e66f8da07c4fb315d5e0ebb5664a4942e0b8942f5705d65724968c4fb84cf99f17d48bfad8ac496fccfb4c9e2f4d04a360d9d0bdfe0347e1df2d3b15c4e99a63b4877257b8c9492cd8bc96b469bee5cbc9be86a17d5706b2d8b546597ae1f1b845eefb50673726f4e23b55563162b38d6db782e7296c172e101935ddb58522ead9ac06ee7133d98b551a78be4a35c2d85fee5f43f54799b265972b530cd4794a358a3cfb2ef47e27d515fd6a316aa4ae6d278c54686b94b77e01ede84652a662948975c817b93db7a612fdda57599f3861625c9dc13dccd00a930862af559e4a7bc6b5392942b35cb8973d880c575afd1d655aa87a5a96e1f24a1ff25172ab87c3a2c5422d018cddfbeb7827b749bba1f18a8572b32b8f534fa86b97129f231566786e56ed1e55735ba4e4a138d019eb19eaa353462352e4aedd16accb287ef15d0f85e35df7b)
(pk 8 25 0x71368cf3713a5b1a6ae0327bd7d3984aa8fd1a22cb665c66a12681a16c23ec9bfeb2791d9c3d7b1549e57a35cf93ca98ceee519eb571d3bbcc3e26cd5f4f7f2777ac5865f7c0e6b197facb7ade51f1991b427306c819fe2fbc7b14cd31b8ba84270e2bef8f64ec2b01bc9e9811ddc4d301facfa37aa35c77376118417fa2caa3fc5f788fcd73d1ae2315ed4e37e6980ca6d63bbbc6ef586b1a0b6fb2c571a8cc17de2b61f39e7c26f287016293c96fd6131618acfecbe7f46632754ae6767cb094e7d3b3e44a06a4e5309cea1e347b06b42612d7b21b99ee9d8aca729943f4262cf496c5bd84e643eb529bdcae26b19fef193fbc4f7d77ac6166b8f5f28bdcbb189d383accd943e4ac0cf7532353c958eba33712eaf25)))))
(br 137
(br 122
(pk 9 34 0x1c634af3ac53a6020b256eccd425dec55251bf6f10e22e8f6f45334f06418052b20f6de80cff5f85f14564120b751e1c8a8945e41e7fbd37b89eab14f84522fe34e95fd390616d70559e13a3d4266418540f0ea3b3e110dc26e6783864182ca747dd90a85cf31386be0a8166c9f6cf8682175fa98a4156aaa48ae8d0c8d03c539f78434e5f1c7e5333d2d386dc343e50f18358cbe3ec444d1f3fcdbd640e271690d0652a6f2bf05813c28a47e5c67bc8091552672fc180f23b3e8698c52d60150ab8bf525f35a195d2c14aa13c30b67c8e574ac223fa943e2d2c9d308f0f9723d2dffc765e6310f408bb7f0b0dd4e41a8e28f38f2193f128c4f67f8aa84e2c8382c5b1cbc3be1d6b00bc8510cdc376b28d7f04b5e9ca3df539a0edfb7c8e8f3b51a5350a1908a629a38e9da1b039cea15f8857c3be43383088a6f181da48e52f211261b806ce6b038e496b62ecafde3256f180d9f270d34e5c420472f425725b9ca7bc3cd6f3bcf372eaf67c228d23a3c2e5f62db9cd69b1f77)
(br 157
(pk 8 25 0x26309f2e43c3509ace9cf7864334a51a5d6a25c49a5da4f33f2b29ef034b9b9d6310901cf5443608a929cf76d21fd12b6b978966d22948c5d8abc436d270dc8a432d2794e53a416819176f45aa9155f8d757055b66c91585bb143e0b89a3530966b8b40784a994e01fd08ac8d725874e241c2dceee9a743016fa690d9f2de574d2d3a7a3338d67250f7105412e2a4170c6bb43c7d81e3673e435736c4474c3d86723692e7fe539fc5e1b14fa48a96c9e593783)
(br 178
(pk 8 23 0x33338b9ff229acbe79a69fe1054edd35938f8e7268fc38264188d5229ed5c858491c833ba3fffc53c7bc3edddc477b922849aca5342d8a0e31549ff6bc3fc99bf64a36eb4976f774e6b20df906277ce2b21eea5ba758dc5da4e8552cc17709a9212ab2dd68b5c426a462f70b4d23f0fe4530de0c51c194cef11822af7bb91f799de427bf937c6f8b9645a1129d7f04727b3ad45e4bf355a550ef0fde59711659cf73add4b147351f513cc627b229acb2b92b8d38b067fc83e4be791629212599f94f19062aa95311fc7de4b79e487d341083abe9ef81)
(pk 9 31 0x2fca3419c549306dda5f18bf40883f2536bc150ce3ba477f09c6a840113bfe73d9ac14bb50c81f8f0ddf9060cbf5bc53c6844038a6b3a1b60c6e2c29a6df9bb06ae218222eda52362071bd7983093ac960a1ef760809ac4f720c41cff3cc45d25f7392ced713edb84b780c05b55653694d3b9db6155237430520e25ce162dbd1ecc6d7b6c6e030a8b10ffff774ae0c772f1db1a22c385aa1bb8397c427239fa71490f849595a22a9a31482e87c5e8309407b480a180e96ee51a18b3fee76f82e7c828683059a39e0c8a227d28f7d422620f7f778bf8a3ff9cf09cb3514792651efc68bc7f1fe6c39a5342f9f1e152222dedc2a61319f9d342a10a2b5e7dbbcff91a175377115ee0de2a85bea33f8ee963a777028705669470d04df2f208883934a48a72b3f04eeb383bf35d5))))
(br 133
(pk 9 33 0x2fa375e64c2ca2fbce09df1ae46ef0486dfa0a9b9f4bd0e112181e3fa362099b94feb1e835520bc6bce3993c3982b078a59058a7b53ec45e2525909c1c4ee87301118b78d42304f5f9e508c2de4677dd77b7d2c142ca082a6b94e65ec6e7784223556cd3369ff2c850288edd88f7f7b4ff0f30a068d1145c15072c62cbfa358a8fc3f8d7b22362fbe54d804f1bfa85be3d134d8dc4e03f59a1e0dc560cef7e518985f9aefe1647ef59ff1ccf77fc356ca4cf88781f7b8b5b47f2616a96f9de262c271a369cc1b7f8ffffc27eb01e2a460b9b01c73291ffe828f46eef4da8dc52c7d75ab997caf3f807aac9c4323c51c2138f9fea11cdce7d17511bf6416778feda5246e29b7d7fe4325819eb591adeb1278456a6afe6b091ff6cf0bcc6e13771d97711c69be7a2f8dfd64dab4e7336c6b3fb3fc40c26a37156c7f6d01a3439cdcb60b899dd90fb6adb580d5c57285b50e775560b89f2e112b45944d26e1409771684d49d91756c799cc27be3cf6c56a6c73f587302179b6a5ffc635679be1cc5b4afc063cc09d)
(br 102
(pk 0 0 0x0)
(br 121
(br 122
(pk 9 32 0x3b56a6ed22f41afc12ae87cff33cad8b15c0c338133d0f8455a2bede0dd1cff01e6306b8b74208942f32fbad78c2e660b3a17afd0611e708e21a14b11c427f97d9f33d1e7233d5067de683691cede7339e3daf0887279c6942d650d5042f316738b80f109fc5e36de471c95fc837799b79c99cae7fbc26b32f3410b38458b6f0ad8b9d1adcd061b1793dba5391be94db3a65ce5f4ab990dfe5f793c6214d8f71263cdcef180ac6fb36c6623af8bccb8854847e2dce0b285ff3995a0b672ab2f39c84398fef062263372e526b7c8a46af4a384adb8bfc79b9719c78b20e1319e932e13a11e652371715a262219b39e36b1cb93f58a50f9e6ada3841e7f9ada42fc5e12395d42d794e113c6a4cb99c6763044d641eb185c750d348ec5b11eb6a15f14a84cb91a8e3313e70be08f3a910befb256cd6f59daeca3479a36691401418bcff3ccf57c62a3d0be633d5285d95388f1e238b8ed1108f16c13bccd64b50b6f0baa8dd1a53a3c8bc47fc2de3157849da272c9b5baf339955971e666e70373d5789ceb29dba2f2a8cd9cbe2bf84f28e65c72ecf423af16dce4c3a51141f80c9603df1f)
(br 110
(pk 8 25 0x3dfd7db9dba87c4d423d9ace47fd6c75e35c7c7da28837e6e432f95e3703cdc29643b9c2f6c3daf92c469e7d73948b8728fce762bea3e26179b348fb454d979b6cf544af0aca4ce568d22a35cda1c2c2e2667aa0e73faf26c2c8f5f65a6bf4d7bea6aa123136961667ce446fbc4b2cf01cb771edd23f7d201f469976d85d0f9ed2291f1f2b9656312039ce9e6d3e77e55032af8aced2cac68d21)
(br 157
(pk 8 18 0x2deb1bd63499fd1b809f4c4154d85f354697e84227647347a341555d231cf90ed6ec9b844a4247247e7fcd6faf58c45c15161891abb2c82fd919c5a0f9c8f32e29a0c0bcc073481fe8e4da1603a90f4c43139862d67d82cce8fbebd67989a68126ca4456d33848e45c170a99adf5c4531626f8a28cebc539c056f21597e4e29b68de89d929146372603d2e7176f335f44626d114667697e847a0f542529b561c37160bfac337394a6859cc2f0235)
(pk 9 27 0x35b4cffb6f009cbad1cb93ecb9c392fb9deb3ff1a0b914dcc53999cf274e03bf56ced0b3fcff9ad0e739cccf3625948e4f332eeccd0e439eca34ff9fe398450fb60b6d97d36fb2a8032b91c034b0dbd9fe0200d5c53c655fd00327f4558ebc8076ed357bf650e0dd34f3aa87011741f82afee59d90106fd9264bf588604ed1c7ed2f59e7d3398f68997deb1cced3ce03e133dbd6cb4d47335bb2a73dc42292609025380d07e2d3c4f14beafb16a9fee5c8a9aa691c2a22b70bbb2a8b82c9cff23bee7db6593cd63263ce88c4aa66e71cd971e339e49914f3e1389cc6713948441c0495bb4077397a68076c6a3d66e6b1ca3c39025f997469cc2235a3422ad99f9cbf6b49b870b2fd08d736858b9d423a523daf33845b7553513d2c6bac9b7cea10395c999f509cc25933ecae55e7518f8bf1a9ff81d351c95c4e39fac2926a13d9f69a859acae398180e173cdeb87dd))))
(pk 7 23 0x1e67d9b1f2923e4dba8d1985ca762a78551e08f386aaaa12b7be55ec80465ce66d4d8f542368b8e739d126aa4839f13c9873368f749f7cc189e05546a4179a8f8442176ab63350d53cac9f65539809e55c3507050403fcfeb35ab6fa22f113e6b2c9a67261388935062e7d9f534799e89c0af4e8b3e17028705cfa0bcd234194c0402fb5101e6752cf))))))
(pk 8 23 0x9b57710a80d44a69f5f97acf8753c0727938ae2e05c67e6885ff897c7378466a122b08fd2382bfd9aa1551cdac41f13709f831ebe9ec2e37b9006013fc1fd3d8669e0d93a84c2f5b4cb93d8d4e239844871aaa8f46ecf1547ff3e79fd4d48ef5993b79f7b28f00d0b74cf8bc6ec9556108454ec46c32e6e39550e4e63d3a62741b3cb9030dc442f1abb8cf551e8ad55fae2211b97a61df))))))))
(br 137
(br 160
(br 151
(br 177
(pk 9 23 0xd3e498a79f8c435fb92be786c57174196e24d25584c279cf2bf7f1ee2cf5f0a1fa6a0caeac431bbd79e1b129f32b96f4d41a1bc7e18d2a271ad1b5625ba1f8ab3fc783fadeba62b7a61b2dd1aef42eef4f0777e0ec4ac9a4b25585718fec9e2d6b85b342bac8ab4d46d5616e7c03c7754130cf0f5030ec5c063e7ee3c5b9ca4e848fcc91fe7364270173969f63a6a4aa8f7f90e2d09cda0519232d9094fb29ef15c8f9da6cfbc70ef03f1e63e5d8db1ee71c26b7c7e31caf1f7f23dee2cadddebcf2eccecb0d82e0412bcf1df64aa75a05d99a91e4d3c1777e4ec73c7f1e7f3a07605ce9b2f96f1f3586742ec98562e8d2ed1e3ac7095d64d39c44f2569d8b781368e91a834d36845495cfb610c3e58e3b18549f657019fd111fca75c70186c46acb5e552bdaf86bf23c8de55d2371c8f56a6bcf1fcb2727651c87e8ff70e8da7886d669a65cfd7b9)
(br 167
(pk 8 19 0x5560da7a8d061df51f608ebc11ffea335ee5336126b0fc53a3964e5c71e60961a106d1e2741a54549527f5caa6b49e57a0d329b2655610d890c613b504b46ebb4a850fc6255832c93fd313dd4ab3d3092bdfb0549c55a2fdc11b5ae75eb89a6efc6bcd66ba85851e5389d3607896c9eef49ca2047a3b2fc4a64bacda7561188d73f1af2a5720899924f4ad99aea30b44843d84d911df64793ee7bc3b2bcd4efebc3)
(br 207
(pk 0 0 0x0)
(br 179
(br 189
(pk 8 27 0x16a75b9d3f0eeab77bc90f0caa9e538273f638f9933b0dea6a22db18472ee557ff524fdb26bc9e27721d9549c9f0dac04ef2742f2f1bae79876be699141c93d7b1c4f1db6466522999169f335bb8a5f3b90d29ad2aaecf34c93dd6c384e75f380ea701da49e6d75c75e46b6173b1d46aa35da6fe3bc446607d30987a1bd2b93c309ceaab2871c27d79cbd90128f38cf046a84afe75a8f1d4f2a93fff880ff78cdaf2ec25764fff1a8f1d7580203071d7cef71e8ecbb5390c52773f1b71a46998994ec22e1d9b22d2ab67949a655772b4ff8cf3bb384ccf799e53c7733dfc8eeb8087667aaf78cf3b96542eb91c7467f7f38748d17793f91c4f7987bde3ff5cae6044a55c70f3e99989b08b1a6191e4ceb1ebbd3f5094eb7)
(pk 9 25 0xef09b0a85ca162578ea3c6b1289d34e364225bbb30e9dcbece4b967af1384a7615cef6f4558a3b60e19e8475ae203eab468c759f63a96efc556eb4a31e2d094aaeceafcc77889b52a5d96e592ba9cef332b689c564fcb689fe3db850fa3251d78ce3b771fc4dac8ac99aad34671316db09c267f22b4d0b1d87da47e3dceb6398ecc9f85a2c04eed7a69acb33b1df455c3d5b9f3412dd76538941357169fd1c0b7bd434404af4fc7aec966cb2646b6d97ce53a54a31e7f1139c4b617b53081d66d22fbffcca28e13ed9d6f7394cca2ff93f9943e33bad50889c8220cdfd0f44cb029f985f61c89a77668f3ec5bcacb5bf2ce8c53cc9ca4e2389858efbc9a29f94eb4fe0ca2cf6cc32843d0b6977a1b2bbdc9e2b56e821695adb03938d316df82d1d3427af8610ecf4123c37591f3b72c7))
(pk 6 26 0x138abde82260eb56bdd77ee18e9ae57bcf5f6966a721df85bd98926d1c82370601b5944ecef5974ef74f)))))
(br 127
(br 167
(pk 7 20 0xdcde8414fb1aff9a78b54ce56b4d71de14c239bf2fc6c3b30f50777e311287a27a855edcd2bd7229558d3f2d2959f85a396bd7252287a8c98f1c7cfc89d2a9a57b9c9e6165b5eeb32dde52f28747ddce5278af26a705c6bc10b83)
(br 179
(pk 9 24 0x2d5fb5d2b1c882413ad77a766333ac87e14076780f3ca7da27ede9e4741b0a67a56762ce0ba613a3208aa263a9e4b89ecd3f3bc6e3b615f9dccf8663a0a98aa66427a6a147f7e9162765acdb6673b91c9a08ef47c1b4b9c8eeb11c9ef70db49de665db9e1c83139f8b233e56767b9ec0effdd70adef1db94b29ff90b2a35aa7e4cb33b3a553ed8e3914b6439678728adaf438cf5690ccdfcf25381c4f8341164e8c28e6e1773a61db3c44f21285125513279e993c147534e5917695e541b4c33dfe4f5f84a073ff4d1d861d2acc9cad23d183a252397c9e678768db23e6eff296ca6760ccf787ef659dfce437f3653f6e634c282277e947721bdc7b070aafd8e7ff790f9ce57f1d8c0ffbfc876bf3a438777e67cfe3e88269a75a7a8c2a12a12871ce990fae03c143ff3bc84a74ef4d796bceccfb9)
(pk 8 33 0x14e4f13a8a5506f736843f3753c13a6a3264b735827d98f48e679a707de4189427d719eff1ae6906da5559f79fe0c2dfb55677bb8a6d629f622d092c8d6ef08acd722d8267fae33caa165933c8fc459f16894fda8bbcb784fff238b96b9a6e1bcfc33cb789d44dc3712764194d1f3a6f9b6d44369520c9c37d786ecf6186106cf864d26ace1b5e87e6b4d2cf168cf7714c4ad57275b44dd8f4203b125927936196f53094cf373b9d6b9514a8e7a707612f728382a3556569bba71cdf812b5414195aa26ec75cafd662a551df91318e48e870a9ac760790fc43f673b16a6a18a6b78bfa3067bdc86cd69d712b1c2853039303db489ff6a6f7c92ac5395094093bbf11585639dd6a3920a790814bfb325d6ab9139d)))
(br 179
(br 133
(pk 8 31 0xb2d78e1178ceb514d39a6d212ffee511f5ba8b4a1cff9acba5bceb1bb1f88d742ecf2b6f4222d0b23b1c4e5d4ac559a66badda64af388aa84ebf247c2216e5f5e20a7ab433f07895e699ae950ad123df2a113857bc4f04bc5ced7f5c28f11d8275aab639a61172e6bdf90620f892fde03df9ac5a3fd1f5784d1c839a3f9d0b3697c7a278603c094771c82fe143cc2afcb49eca7433cd561d34bda0eae67844a05ef2677f5ca14785dca79c688ff2a15f09a3e524723f4797e1c79b3e7b6908f39d9de779df4247e395bb78475e4a147bcdd69073184f9cd65277c39d85822fe23fff770230f849de4e759f6dbc7252cf)
(br 182
(br 166
(pk 8 26 0x56951e47ee6037b89cdbc4078334caadace36ab36bc5bbaaae27d19dc02eb103fc717e273ed669fa03e596e6ae6576beab2f954eceea375ac214f116274e277ba8c7ac73a23cea3802766d4d5aa0ca1553dad7a0d6a990ef96fcef7a6d309d19e9e3954588e98e3b9f97ea365b94ee477f27ed61dbac3a4de2331ebad38ad7b216c22a11f563404c2b31d05aec4a03a0cb2959d38b1518bb75a7cc6d3ce38e65bac6b5067751cfc38c6a96bc764778c2d845d8f51e7449def1a3de983befe3e47f1cad0463d42abd396fe5cd61857f1f36b4a843ed1d3ef3ac04533f3b0ecaac202ef08b1cb73ef885)
(pk 9 38 0x75c56a76c734d470fc6d3b712de75994ae029580c5dfcc363d3e7de8dd32f7aac42e76af3c053ab27f00b4c3b5f0efbc293b2edd351df8e37e34af997d2a597fe4f0b33cb54d01599d6f779e570b867789c82741c8d43129ec27058bbe2a50c6b5ac0d9d3a582a300969468e9931b1072fbbc251bacd2b151463b2ca928c0e75b9a5b5a96e2d1b8db2b41692b93c490c6d2de9a376e6520e55820156941baacaa29e236cd27df805b980fc8f3ac4a20f781e77b2a4d3d1d695a6bb286f63bc6e5be1b3caa745f94d5518a81de5bf34cbf873f0760aab09c70cbef1d0950f8bad51a5501f61833b208822242a9a71361037072687ee72b9d982129d8eb0eeac78b541a0d56982dfa7aa9e185d68f1d03d1852a63d3acb207678b51106e0e9fc7bb239e56ce1bb58e4b71380ea601c8f1efb0cc08ec377))
(br 189
(pk 9 29 0x20c371de0785455ad4a63db5ca72d7486d0e3b060157762db072ca561e9b88ebb16d83a9432b9dce5e1c3902959648f465ab97528d659e6eb8e56a99358ef0e262daa3bac8e90cee4c6c7d79e79fd5ce52b474ef771fe8d8e2d6ec41a969168ffe9f11edc409a4ee72c180f653c2cabd08ee78d9680f8980f3d86c2a3d8309dbb14e5bc31069eb2eb8b2741543ce2bcfc08be67d91ddc4ca474d972b89f31acf4776953d19c4573ec5bb21b518560c112b964e99ffa56523bf38eb8aec6c80445c72d842c8582f6aa65775c601ff2ec53f05957f355a5b284a7390e40753c7acc59821dc452b6bccbf202ec5357582aed4af0ca414d9007524c6f4f236f7139b296ce96a53c4ec3d2ab070993a7e7597cf9ede8a652bb75a501e07c2dd78a788536d7a69a7519d6e20297256a71b7cf1ed8fc25ddf734b61eab8ef074f0b565ee039fd423614c1bd3713acffc4e5916e9148f7aecf)
(br 203
(pk 8 28 0x13535d6858b9c2dd889f0edb4fc129988f8895ae7e5e0c83eb9ad8627228c2a4956574e40f9d964431d4f0d84af99ad7b8c27a04bc5328777b735bd3f106c2da1ef5d2a5d825778b7aed6483038ed5c4f048720bbced327f1985a7e7d8e50fa8cca5729c715c87e74283b5da54a74c92e270135cfe77a03fbf0139daecc7ed29f8b71e9f6539ad0b01d67897e9e1ced8fe9f8cfdff1a305b5ce84ac0fc6665210e996e419a7b4f5f9ad46650b74e1501e21054fd8e133b8f1b2478453fef46637a5b822d692ef3df301a0c363d69195468d5f938584c7416d6909ec08b081e39584762a553ad06d2c73095c1c271da0c0ed29585998d64831504e76421de38a68f88ef8f2ec06114d1d6ae833da7f9)
(pk 8 33 0x6d3d30b48a75f9154652950f60bc8041c7f6125607c5b8947f1b698309b4f5c4383f4c45c70e53c0aa5b831634f97a6761b92b1eb24179dcc69bf2738a0a8db79d367c060961bae958118215830e41f894c8e6b9a384665913c74b05dc186fc740eec5d729a0d8b6e5cfe4fcb4d30d391d3295cd6c9ce13e31e0a8b328e25974e6bb03f3591c668f154308869cd7cadd729807652d05a6acfbc26b4cbbccee5daf16d5e520ca6959b2cf0540f0545b8e0dddca633cac74e32d9d906fb0f52a1b4fcbb693f81c4eaf6a38c172b1d2d9f62d229b22bd487f47c26761db09ecbfcb6393f8b5e9901439dfc9940ec9bcd9f3f81cd716859d299086e7789fc85)))))
(pk 9 25 0x5fbae555141149e94e0ed84dbbf27329d70129cd2af0a4c0bd1139ae29edf8e3e61dbae1544ee53934f26853371c8c4ecae03cca9931efc26a701779ade55c8115335a16b918b4828909c9e2510ecc26545f8a76100bf97f3f75c62a629ddc538f4a8f4d684a360d8f7881b09f16143bbdd7728b3394c6473bda3389671c3d9b2cc36e514e8e9b556eba7872b7858a3395ce0791d6672c74ca6c6eef75cd715830d6aacb2c2690de6aaa1cece38e008da7803f3eb4121dd56b90462b77a36221844a4f0b135aecbd2bad4c85d3f0177f289f8986d03f0b135d32c73beab27c78721ba0f8bf97e3925c626529b489c8f89095068d27fa63df949e5591c13577cd1a1c90ed2764d88dfa64cb02ef1c4ee7e27f44aeb79fc3a6b3a2aa2ac62f70ecaea6e247699a12dac9c9ae473e6230651f99d9848e12b2d1a5fb4c22c73595e8325c3b2735c62ca35a0912dc9c46b115ccd4280b3424b2a30982a932bff9dc2c8e30ebca36b5c81e13156994fc221665b582d96d69768d1e80226763143fe24fe0cbfc70efbc397fa10f48d7f13ebf9))))
(br 165
(br 127
(pk 9 30 0x3941b1ad30cac4b74af25a081bf29e5bc4fa31854e1df5c77e73be57ab25fb5562f050b3ba0ef742412c22d2651d56efec708cdbe8f36a558d89d289c8ac34ec73ec967716956aac15d4b7a982c250fce94252de4faab753a613b51c93d74531647add69eafa2f056db7c5312aac977e14d1c35bb892deb58679255a6d4d606dee6b1d95aedc4f6a9e5e94c145eaacea271d8c4145e453eefc967437c1cf2a45ea1aa358a53cfbe514b0851f501fe8bfbc25279dc74590cb4612293f2cfa521d4f2f9fef2993ba389e1d860a2f0a92c2f531ef38ea6fbecd31889a6a2f25d52c9845a433a35eb52cbdcbb27a3cbe2d29ebcac910fbf11dd4253b85b749eba29a8c5e4f413d9cfd711ed5e42cbb8e284450df39d0abca197cba613914bc2169f10fcdcb78b7348b02d5597926ee767cd64511f928efa950d386ef0ebc2cd191434ebf7d0bcc60aa629965af02d855a1f82be9ec25af5d1461b36bebaa99f7ae8704d7bcb649f00ef2371643c43533d9649f36b752a5d27ba53ccb634b3ee72284a9afce8fbe50ce439c73bc5)
(br 167
(pk 8 31 0x2fdf3b5519160bcf431e79dfecdcfda7db659b0b1f48096a9f8db743b5aacc9c1576ae522bf6f66f9d2b7555a1d669e51b64962d260c2ee7b0d9bb1dcaebacc7b0a3371eddfe629dbbd26d7bb1ddeec4fdac93c6259c31d65bcf4ec77dd1d76bd66762cc130869c9f3d93c367fa7ecfa650c049f68525e296ac53913cbf229b477a3c5556596eacc5a27ea14efca37b27c6e864b121657ea49e0ddaa1d35169f6d7a1acc6fc47164849f6fcec6fe97ed0e2adba6ba18553f016ca65bcffb6c8564b599b84c09671e34b886d0cdd3c0f99dda915ba6e4c9ef71897a5325c3f12dd30827722accddee870ae935c62dd75478e45a4b4fd37602b22cccc8839911a549dca8599bba92c5a53a4b3b52f44e6ed1848b)
(br 171
(br 121
(pk 8 29 0x875f2c68a4f9dfe5deafc36128e48d0ba0af8ad8732fdca7239e63c48f69b29ff6099b94c96617d172b098134ac91e26995fa78249e747b0d8e5ba3a3cc7b469986c4bdc2547c27e4eca79df1e138709b49ecc3fb0cc09d91a872789fdeb79de3be3c48e426b709a9d5475fb12fe9f72a23914955915255e46ca7b586e1b99c2e8f93e2bf74674f26021149fd17d1c9972f9618c78a6779c825e65)
(br 199
(pk 8 25 0x6c78d624fa6d1a34a02de938c30a9f31b762533722b06c48763a4e94601f758bc62edd36e9c13df6a0f9e49bf1762314aaa94ddeb79d39c8ce2f4572b1f35bdb4d275e23be4f0e38f08963806f093ce475d44d9bda8d38e2f29e033add3965d88bc62ef4a60d389751d2bd1e1bb306ef77595936f0da9d280c74370fcf2fda556e10fe4ce7f26ef01198559416f6d77be9b2150ba3d36cc6e2803ec72cd158627217bac119fdff24d5a7f60dadcb3653b195fb87f3f)
(pk 8 23 0x7ed040bd203ac5f34a9e1ea0b12092797a1b88b124f8c5fb562eddee7cd1593f489e5e09c9479d654170d06567187e7ec543741038c4063a72f0e131eeebc5b406364484b8b5ff37ed0ecb469b9ee7cddb90acddbe8603e5c3a27d8824c7484f7b94e31b37509591b4e4d7da59096de9b1d06fe979d654e74abdc414fd9e56411246ebc50f4da1c838e6c84ac93902635663ae5d0efa6d8f1b5de37478a84d6f6a5313c1b5b9fcf60bf275a13745bbca7e3b369f7dce3622f796a6239c6d3b1b2fbd37b2c8bcef4f06dba869f8258f64b3fafb301b2f2c9a6c92fa1c2cfbb316fd21cdfef4b3aca803f27594389c9f4bcedce5325a6d9f4393cd70ecb3de7fc099dcfdcedf0940e53258e9b56e3702acbe44b1677cc81)))
(br 179
(br 154
(pk 9 24 0x1db28a7ba758dc1281c5bee877dceb1bdf92bef2fd8429df9a6aa5d81cda7a4fd2b62b17669453950e9a6374ad64a32ec2a0759849ad1a5095b9b756a59d2298ab25acc299dd1afd5e0a86c2462299f8caaf0b194a41a7bf090de8c0d3dfe3837e129876cc331d4784bbd3f671a535e3a7def09696d25b3395e34b546b445755de8778c2ac981c6b50fc284a2bc6ea31b3dc4cac01e566b68c6e556af77b3e34ac70ea916763dd476c41b655a964d79167e36e9639c703f1d3d189479485f2f91a5be7626a764b5316a54c2bf862bc6e9e0de8c537daaacd7298522577a1dfb6cbf5921e7e087cd5e7609d2db1894636e727b75ec8f9ce748d14f792be7149d0e68c39dbcd754e71b2abda0e154ab751e3d79239ac228de6ae726a558679a96f5af5792b96c8798c09f2721bc134bdd05ce31038d86586455f95e74263a69114cdeeda7965c2ddea402ef03a848a371d46b9d0db79f75e5338aea9da7e79279de0edd7b2fc9eef4b2a9d67b5f5f63be3402f32394b2cff6177)
(pk 9 25 0x4f479467289fde24ca0557b482587c8ee041d89597390e12741df90950fc55b1dbad2779f80e70bae0a9ec57c3828553203656396f7627b35a614369b36e964b39f94704c732887aa35e8d3c4f32d5646b08ab13d0d04ec3d591940e2a1d03e9b521c96590973a1baedd1b212772b26778eca8273e6ee592cce96a3addcca7934adb7cc8aaf34cf3ca7f3ccfcf3d723fff8f2afef06f9c98370477877e1b6d4958af138af3a761d816c6d1535c9679189fc3bd27b017795a9f461d5bc7b2bdb7a5bd670455b1c87ba2fb4e9d28545a959661f8d2d6268fa1d3f0f4edafeb826ab148b8fd49646e0367dbed6875a6a16596c437662ec696561d93cd713c143bf0ed7e82dd27e1b3a16c743f4503bbf09dd696cff9cba29fdde9f83ba3e50ec580e2429610eb52d6b2cdb6a07347548ac2cbecb50bbd1f4fcc31a1d985640b1b4f25bc7f3f33bc2d3f27e772bc48753))
(pk 0 0 0x0)))))
(br 180
(br 151
(br 115
(pk 8 27 0x26c9b2aea68542cced78ebb70180844240243cea724b73573bf62652096790d353ccbd8944e2b090a0496a08b6c95d3904d7546074aafd922e89013c845e9b257e53b9d95db8ca83df663e91a8c845a4c8b60776e7344aaff632b3c1b38ada5fb1a728808441a712ef10f0a2c72db7e6a04a0e93280a9f995c036afd545370df3762bed3a62ac33b2dee1279b75bf0c5bd0b6380d98af7e21e1a7790a9d38440bbab5f664de474e5a2c9762ca430a9ae5bdd880b69a74c55869df30a05fdf2e3a89052f)
(br 114
(pk 6 25 0x28fa9ae18c55ad71d2e825712e9eac42a25b2a0c14ba75bf02d3d7efab98631c9f3836d6bd6e48603c4a6fbc13dba0c5e65156cf31d1c72dd014d)
(br 110
(pk 8 30 0x59a0d50172dcd66d77a17551bd5670c4b8901e5561772514b2b9d40b66ba55ce3d013ec8dcb862b92d7e951e94372bed35d2efd8d79b15682ac59e25acca2cf5cfd10d46fd4e04898f5e981d2e7582f1be9788f2b5969e43edc96cc632e1e7ccf5082207be90e6c7aa38320f90a966a2ca2ff951a26db236847a43eafacb5d00d1a863d1f7444c7dc645dea6c949ac4fb90a2e848cf5a9542d194b9737e5cfd04d1ea2ad378e430513c99a1b9517d47)
(pk 9 25 0x753adc88a75aa055a550b7ab728f393af2e286e4a4e2b1784a5f01ee5d1f266b80e654abc8bce55d6594e3a0ad659dfbc95c2e5d1d4197f0ea94e0a4c656bebf6ddcf9bacbe701ce587db815b34129d5595afa0a86b53f95602f2e867f375acf09775e34fad76e568140807e8d7968f2ff9cd711238fe95044997653bc8e8a76b95e2dc6dee3fa0ae9943903b4bcbb70908f282e141b76e8e47c17f18116e47d9a55ee6506d755a9e0955414185496a2358d62e87e539ff9ff291bd7389a074cc37f0a1ff47dabfa8ab7ed9e2dc9635d3c2c72aa3945c031fc6dee9e4180c97515a94ea35b9dcf716dd038069616b2c308e4cab1726500c1dee4b1ea85f5461b3e6c0df52b4ca8367c8f468eb3d4b0e5d45acfb966447c38b967ce951d76e53b2df4147f47c7))))
(br 127
(pk 8 27 0x1e4ea78d6f2836dd55f80f751159e551316c711e4d7cdb5689edd63afff667d47b71fd1c09530dc4f13c27a68d2ca70ad989ed35fa0c4dee6730d9849328e74cb7afcaf0c262c4f0a03ccf04ae8168825dc0704a5c15d8974af2d6188ad372a54d959f513cbbe7bc2584d5792eafc14a19ad7be931bf65fd16e99fc72395aedd760dbc8749ba9c90c17ce56be81bc3054f295101e20eaa1f95cb79d37db3ef2290ddbaec83053a3be1dfbc85eef21a15f5098b30a5f6ebaa1f784ae88841bbd3d7e393da1b3dc301e0ac712d75d5e4e9b7ccfb93c86dfb6ea8b49e44b970c6075184e549e23c316f3706d0ddb93c26d4822e82a8e94d42a1a73a5792cefca3125af54aa98093a4cc2ef016d0555ad5fb5f94d5c03f55f9784c5ecf3b)
(br 167
(pk 8 32 0x23cec4d4d3220da9fd324b054f25c86b364863279ff80a3d44d31720abcb39a5bd0cfe9901e1d88fcc2b7e29c38efb651f78f9a1df97687e42b01edb96c12d71ddff0d377d9afca31272a384f748f618314eb5ea43b29de9cbde6e8bf1374d366bfb905da9169842202b36497ac7bf28fbcc7126b4185994eeb92394c6567f748d05669d32f415a422128363b75727223cd9a44d360a89a142a337d2923f7c9a4fe61229598cf49c56fddf97fde286c6ee3e626e41222055368d0ac156eb29d883ba779defcc2df03c65f56e91cef3b3bd26728b71d1b0e1da7f9)
(pk 9 28 0x153db4805a689d28b4fb7b83c31798d8c14a9055cca1303a5c6bfd479d84da67fcfb0b6d92d326b739e77229bff036a6fe36b48242af77a61bc31de8b94a70a6150b56f61e90709717b3d45cb558260a54dd43693acff92ccf5728595d8f7828f613179def896018622c10892e41b92080619a68f01f38b5d8b95be0b7e1d84cf6a4171c293b04a9b090c82876a0167b1c960aaf59b88bf26b9238ab094e5c75a1dcacc8f0a7621930896b0566470bbbd01e0a5dd13f904c7e1296a0ecf8448a432ed03f44147f5577217c4aa0740fb7c17482a24e826df75a521597f546da4a603598580f0906c150ed6c65bbf77a74a2ac97208391e3b2bc2dc71c1a73a56c8af7d876ce8c3b1ade5d5c23f2ff891c6da45ab3018483607877ca772edaf2bb0876ca073be5d95dde9ac24973cc07f09ad3b0b08a3dca8d3fa66e463897cca6a28def17225156bf7cd44281207469d2a5b1ca6ace8c3bb90a95defcf5))))
(br 115
(br 190
(br 151
(pk 9 29 0x1b21eb0bbc9e9a8d72bc362d7a76d1d0c696c1bfda1f06e08f4b55b9d7c930a96611952ce8c3e8546c749e4d4634e7787206c90e3f823d519794935f5ce2987e1482e9c756d2ce0a8c7a59ae99b73045d55a2b54e415211d499d34285217b7a23a9c94a08450d9e0f7758e5ca9a70c69b95869e44fad73581cdaf20bb31ea1948a4f4ed59de784aebbcacc5d4226162297f922224d7cbae2ca73bc1337acb91796c955ff89af9e033ad8acb53905e8c16ee4b1dd958a5ac437a7f36e653cb64fdf5de4b96b0ca7ec7a8977d433a48beca8f3dd69e15044df77b25b5d8898725345746c85120ebfa076e6dd2b68baa19e64ac87d449e7f5a5384f7c97067458d8816c12097a9893e1e6146c593ac329d921b0aa0bcd987a19b74bb2bdf47a53f5b53abeca8e8669e04ba7eacf57)
(br 127
(pk 8 28 0x10487e4315687fd3b5e1a99fe87e573a687bc2bf22ad49a3ad1656a72bde3ff998436f715e9ea6315acc10fbf3532c8393f6996bd884c5862b43115a9175e37cedc9ba545e03c2a1bea63322b9f14b26101e9f972672c80f269a74b63913ed566298a95fa89e95d102a6b4ae610af9a6a45410da6f6675bf4fdbafdf905916cb308e8abf2ec58e4ad5c0e74cf6b50de19ad46bf12055b75ec31f3052d8b1914d614d4e3ed7906f7df5e3f82ec4d0f1175e69a7e6e95753ed131c2947351ef8a7279121609b95d0fd96bf3825af6256f7a8c4b7a5407855445ea6cf)
(br 167
(br 166
(pk 8 23 0x1ca5cf501714f3299bb0ecb091778cefeb86c2b724bafc8ee2fd94d661b11e895c57c107a142c4dc24c5dd17f2c99048212a894d7e15ee1b2b849ad75814242ac226be9ff4212fcc8e5f00fddeae68755261175a34a6b4c2ecc89d99f8598bc10d8c4725bc2ccfd1bad2bae41716f7cc98c437822ac725c9eab9bdcb9ea2cb595c2966a67159ee8da277c42b287e6f3cac6e4f3c294c36917b)
(pk 9 32 0x147a1d615357b94ea3431e85305ed4cda1a72d45591431a7ef1f985f434ebf4d1661f9ee4bb5ee7ebb7470aa97d96bf0da4c5dbe2cafd4679b7334ca5c51adfc519fccb35adbb8214c9b253f4d987c26ff6264a1a8d6f0b370aa9b7d0ba7e6ea66fa93d8c42fbc05d650ce71afebb25382610b373cf10f05ef0d3889d795753eace887a1656ec2a9b7d6616ae0f31d76a7fe6e4d5487b47fad78f68a3e8bbc7446f5fb3e888a7436bf6f829575770ae2ca90c64ce2b18869d2db89ae1b2d5edd45426b52b9b54624522ac9e72b91de12bad6e6ecb9c62c9b527a1f844d7b89dee72fd0859f3c910fecc26a7b9992b7bad6e8b3d9006c4985efa182875d6499dfb4a3340fbcf6ea194ff6ec4dc77cb1a274caa0b96f46936f8c48d7de215bf1d8da8901726e575c2281f73be96bc424dd8e73894626bdbfde77b9dd6ba854e9a2dc95422fd469bb2cb5eaee77a6aeca68e1713c2eec214e6e12a6b7c633f395be6d3991))
(br 171
(br 173
(pk 9 29 0x3949be81dee34a6b483cff1ed7c72bebd99a5b27c252d57e4bae42ef727c2faea26e14d82458131a4c166642dd8c19915fb4d956f55425fa3f6cd284f6a63afae969c9bdd63234cd5c29a5f7d048ba1743c9f0b90788fcc1292f3f066fa34edccad294e12f10b52612b926359a8b8a9c4f99bc70e6104c2685df969622d5f5ecbe3da3b2dc572f727a342e6179822a9dee856ebbb10b00fc694bee2126b4f327df53f3d89e05b13eb2a2756de53dcf643ad07ff34b129b2dd9229e3333cc133f27fad285929a8765b89e69ff6e35849ec333d97d0eb3b51acee2208c68a7551d7ecf31986dd92bdbafa09865af62f729acc5828ce53a34f6453bade12e50f22f13b77529b3c469fffce884dc51a0b9e64777b921c4f9333d44beef710dbee5f39af034ebeeca07cff65be9ec4879df69aee719ba85f14378ac13de04cdaa96abebf8d0136ab29a8e167e6b5128d603933f6b74c5686b525cf7661678816c8d389342b0256b1bd89c5631afd5e17d73bbddbb3c2fe4934be4c241709afebc26d31af889e2505d1f9937e1e793e126fd324cc47e777dc813927389dabebb79f84fb553df)
(br 166
(pk 7 28 0x3313599ec2d36673fd42aa36ebbe11092b14ac284c2509f8d93f32e45c5ff7006f6ee7cff67cfae01f794c12f0bc6b3bf3ed14384c66177a577bdcbe8750807e9a682bad2bf2c0d8580c2bbe533b8454584563bf3f)
(pk 9 27 0x499c2d3647197c91dc22bf4d6de6796477676bce7a1765ca96c2e157ed02baf3365904f60a87ccf0d38558ea62fef80953a7c4a2577f37e93c072d6cf73265995ef1b7323b2c252af64629b04ff67c53331d0501849544a6d2d10b71088c7e8dbc2372cf19d1fa1db4077d20b6b31d1dee4626ca1fc26f865de63fcbfbe5375a8717cccc5b19989079febc623be80cbe31a11aedf679ddac19937650caf1d07f93b38247188284844eebf75a6790f3e9f5dd72a10b9f5bef76e6be369892eeb41299b24e426b31e7bee733c721cb8fd26a34ecc66ccfce7199ce723a50d98f3ec8daa6eb4e5cbe9a470bdf611c48ea20bf7b710fd096f74e5f09fdaaaf503d98633aae45e064359ca98e14b9eb49e2cfabad0a8b84cecb6ffd2e79c036f816c5cc35620396c4d44827dd5886d12f4fe673ef9157e1505ac82ef4c2a7b6fdc9d41cb90a18cb7cac43b94b14a82b7c9703c10da27253612a413ae576a4d4c9581c5e0ab9fd812cb6fb5caf4d94cda11edc2d44d4c53fcc7fe24dd9623ac8782cacbed76eeb729b27eb9b33e99d1ef)))
(pk 8 25 0xa76af73086cce3d77a563301836b979ec7e5a93c62bf6bc5cc33b8a74e220b6797da5333d7e6e14f1428a6895c156534ac9e4b84adcdba67e2876d54453772b86c7ab20abff1ae4f0a8ead41c628526343e9a75180ce7b574e393ff4b6b96eb8fcc5b81d3f5fa07c538b6614b14721559f626b49e775c8ae0e1d3ad2e3d1a56e9ed2b12097cd45c4b72de9a87e1adf09ad0fc2e5bcb7b91bf8a124acb7b94d77853a6743c5efa37762f3c4d0fc07d18a3052adecc51b02b8a0738a2aef2297d4772375794c1507048249826e46eee1b44a881d5c2c892ba882a1f94de3188ab9f8157cc28442e62adc077cfa71786c77578c474aeb3bf017146f850a858675656ec4363a9fb0f9)))))
(br 195
(br 151
(pk 8 23 0x33d66823adde9e59816c9562b36467fd2ce8a6e44fa74ae5ada95deeaa4bf791ca30f85896baf5180c12b98e892ea303be76edd8c14d09b69ded93dc1b6d13d49527dfb47b5e9151b753f64a8a09dc3621e9aba519b25fcac249ab3c74e949f7ec2a21e7a02c0e7a77ca9f75e1b64858d993dd88eb287a1eb9fe61e9d762517582755728ac85712b3cfb2a0bb276aee0944824ca625fa7eaac625733cda129f3b7fd822089eae8669ec9390e44fcc61359ebd2da549f198daf26ca2887a4c236b92134fd448799298c2d7a939a9d5461f16ad918c95ba8f9dbbb382410c6d7f609f5a3195de6d3a57eddd6e3ab38eb98c27bcd73686c4b7445ff98c405b27da9a9592a247dbf25cf4e4d93285)
(br 127
(pk 8 27 0x628d7592dea116f59ab9baab16f6a31317e9d1e9d30f7e6315fecf6330ecadd505d8bb74f6e86c03b74226ef63e64f2159ba5c6262ac86f3f22b3a6b5134dc98c623d1d3175e7b43f35331ade6d5309a7cf994c299ba7ae8ceeddfb62df9d4743a6e242d54d73d4741eae84d98e49f2b96462edcf72a13d96279351137533649f1c95cf6cf1ec9e372ed12694cae3109513bee4da951c85)
(br 171
(pk 9 28 0x17e414a9c8e9ec1cfd120d8c5d283339a2338b1b5f4b7a1f367bf215bad76ec918e6317f6a6d6c9ce11b919c957cc95132b512cb9d72cf28417fa8e0e56af795a5c33cab592b7bb7c2e96d3c51edc0e177b80b2d1adf2997236519f94448369f0b358e9ec8e3b9ff84a8f8c3ce4dbf0126b5e1667b8bb73b7b9f184decbfdf4f374f9bdefc14a6edc971d23b69b8b54d43a79b5f6cc5c972224b767f4a64d877b93d946d27b246c85c7b3c6b750fcb974473651fb3e0b6b552ccb7a9b0ca271aeddba8773a6cbb92365d28164cf6129b21e0b093fc06e74d9ee7f6a3af2bfb02d007d1e5bd0fca80d05ce0a3135e9e227bb3c758cf4b72afa07a213daeb2093398ac05b2e9d2aaa6efc27ac99e6e32e5134c2eeb9fef19b724cf811b7e97c0bbee7b90232a58e6a9b19ea6173640675652e53dfb05c48aa6eb936fbbbf782676f7e6535ffb3923bbc05b0b3dc77bda5b7d3ac3643f38edab7c0e08f6e9f822625a89487db453a366519a80b4f1b2b19373a7edf3a777df9b5f6d4150f96656131b3de8d43bb876e4f5be8accee6e2d5dba7a7e7b09d1e2b7)
(pk 8 40 0x4fc7b4d4c2312d58a9e9a1b2cfea9afcd714ddc7277cb604b6a3d5d9ade3f31f9b4b73ff77a33298a6364b85b74f74f779ec8ace981d6a1d3d18dd4d34e45687c72e2ebcac9a16d90e98e284ad2f8a82bf7cdd39d31896f03d56710313dc474625d9500d2a31038e8e4447bb74e9ec62ef094e9a5607b303a0e9fafc251980e2e03a7b747a5bbbc638a87c57d56f99dd66cbd43bf5570dca6415995deff65f95c726b38ac6220f796f2dc07a31e9f396cbed372d5b2b3ea5f9d4fdc5dbd11b2375f95d2b15c1d2a244566bc59ae3d6decc61143e9a6b6de86eee5bc72cf0dca65736a6a7e31714abe629f5d641c85dc390e044c5d44c551c5b18b7cf67d2dc06652b5beebf38cdcbd43bc173b948fc259fef35ecf554db24b3722bafcf63d511896e951c9b52b3285))))
(br 171
(pk 8 26 0x7b7c251e5375dd6ca972a111038d77f973d5ce03c75995e9d1091afba09df27f79720677b3422d9a5640fceb67da530100fa57a6071791fd93b236da08acdd42c5bd0534d367705e6305dbe0bb3675cd5254136651cc65792ee7019353d7e67f1067de9b404e4953a23c2ab94694dd882dfbc27cd97e980af4efca729f78369706dadbe166e9bb451e8d33ca22cb21b014f37ce9b8df5f82c5d048e72f96242ceff12080e1f9dcb63342bccc09d59423b69bf34df5fb932cbf442ffd91fcaeb824bf8f0bef0dd354ac72ef05c7889df0e056f8ea8b8cffc8a773bb29fb7505e406ea5792e0559a98146c748fe2512ce3dc6549ae3beb7)
(br 151
(pk 8 24 0xba0af98e40e538228f2bcf4538db743a5dbd10ac62ae3aecdbe4b75895eddf20977b46373f2dd958f9acd7e5d73b744bbd2e3cd1fd80b47240aa4512c851744ca81475f224e834e7995a691ca4a74a829d2b25b20564adc826cad566ea74add1d556e9caedf4f254590ab551a562a1bfd97627fbd2bad5501e74ab325cd95fbd3124f4ab74bc4aceb4b6cb121b4aa3ca71b6895d922acb21527b3c2cc78f5d40edd29c74b70d844ac5d3649b274ab365)
(br 219
(pk 7 24 0x1e4d71216275b743b6a6bd94137db8a8c8d2aab3c8899e2f2b824ae612ec662f4fc36b30a5c894d69d6a11b7cc0e172ecf262ebbbdb98bc5d9eb7608754e018dd2da1f9d32de67994c5eb845f359ad4eb1642b74a7ec46502987cafb6880709416e6962112eed5192c95d3f2bca70504b3d4c3b8bd45427fef4cd6b75e79ba7a6d12519b964af2beabf)
(pk 9 27 0x92dd2af229a374e9533dae79570eebc727395f722bfcf06d4c576de87565c5465bccf372ab8ae4d28a3ec425ba575cdf686eb32d4ea5c0336cafabf62bd2b7edc53c5725d1e2ba9ae5fb2780c953a2ac24282cf53bd3f1156212bd3b34a84bf6b564b157207bf3ca0d10082584c5578da75cad457eee0e964a2b78c5d38bcae776e94eb516f3cf7a578279071b477d31b22c3a0960adc12a7d5588ef2b077aa79de57156a2dd4167d563a50972fe7e74065b9b504625ff78eb95954530e71f9875e6f1aab01bae6390fc67e710a05e2d0943de4ac4accefb923e4765ae40f90b7bfe70e82d1abf3fb5d65f0119e2a56f9b9c0659cfdde7912b56e9e41f7ca70eca92a59531481d9fd454595f9468ca71caab0c64b86ea312310bf53e54642ad41b771eae41b4f0482f5ca1ef1de14255c87e43fb30b0895e77555a90714c2e62459d19a71b96e93ca7ea02df858c4b7a8c2a375a8633f6b21bdc92e1d6082c3f5f8d94edd0453dae3ae55740f7c8a2adebc9b5de8c45534e74364feaeb95c13d5c7a4bab10a370db76cc3aa706deb8a1b530e81cb775d9253ae3f5f99eb9b53a565))))))
(br 110
(br 195
(br 151
(pk 9 25 0x8f203e0b4b78fabd42c2caebf7ffeafd9f6c22ac6dc7b3c611ffd5689b2d3d72cffe4c576b07acfb94d8c29f85d988786125dca1133c4fa8f5729b6485bf79f1848fa54a31e09794a7659fc67ae55cd91ff7e6991e4faa6d671a059a5cf73d56af75facd37be1f7d51ce525b5cacc242a5162b8f6915f2cb36b91cebbeeb92e26ba2ba3dd7d44c2e16d2e51bd412dd925925cda57a546d948b606ec4b7054123b9fadc8affb4da0d2c2acd56622c93a54b62099f4a54b487333e64c3acac0626f1d13a55992e046d7d8edda60f2cc972e591699e578b76d8f16bd412a6df612ee47cfc3e6dbd4ba991b4eb75a825dd2333ac791acf25ddb80ee45b8eb726785cabae5780fdc7d9ed4caccbaedcff41053094e67efc89ce46bfd58bdcd6901f951fef1c7c83757cd6a578b59c7fba89137ffcce062bdffcef9605a23729abc67f91d969b05caf872f8499cef1e5c85d987fcb3263d193bbbd75cb719d5e17540b56adbea46d9abc993234d5aaa8f3084efa787159f622599365)
(br 171
(br 133
(pk 9 26 0x16c48d3eb754fca0fb56c5ba0272ebddb9949ef66efb82e5fdf1d744dd8f1b91f4afc624f738455cc378f016c5bd0b7a55bbd13fdc47e47a203028cca78d17c8e7fefcd4d7b74dadb6f9bb6c5741511fbbaf23dec27818ce348df3c654714fe3018f9dea8a091ed73af1a47fb9bbf33dd668f477d32ca91f4d4fee72f89a3c664d51fdb01900f9dc6d2d08e4cd9169ace98e9bfcba7b407b847fbeca2d85b3e02d31f77e3fc4c066d057d20cdaf66b0a7e5d236b291a8f9fe41d7ca88874c5eff505f7b17e95118f7b435f2f8cd7ed80dce0885a58bd33fcaf8d75c5f2658c0834e3d2a22cfc7c5f5f80f6e0bef931f11ec6dd223fac46246f381cb203a784fdd8f05c9e24dfedc8ff70eb1eda02dbad79e0280fa3efa26ebca8f4e368b3c32a0c2504fbea5f016c6d96d92166b562edc16b310f88f5370ab36ab1da7738fe08a35926b0b6d3b6b9c87f1a3e025f3ff940b4eedc98e563fe3c2cfe6b47d1cdd05f5df1b40fee407defd7006b125b6d47cff1bb751ebaad)
(pk 8 24 0x6d23b2c9eaa2b46bdd613c63e36659738eae247019ff466a714b6d7bad170bb16e8a71675f44dc717ffd847eaade9ed2a2456b89d2b7db85666bcdd57e9d7365c7318b13e3e35ceb8b73cfca2117d89fb9734d32c2b95a3e033398554f69edc63caa033a50bd69c6ebf59ab7af98897cda4f7384a57ac6f18fb50ace540c1812051a8f3642b7e8ad3dded171b55e5fc7c33256b4ebf58dfe087d62be04e48123c9ac7c98fbab2b0b7d12f5355a802d8bbaaa95e272b3a50485845f6e74f770a1d7b89fee77d169926a6bf88128c6837d7a79461c0211cb13f7ccb7d8f74f2bd2a6bbe67b443cdae31e01e5611368b7f5019d2ad5dc6eade95279305c7fede90eda266b7d12cf02c8790e64d99b23da2cb2e70467e4d1e7d99e7765))
(br 211
(pk 6 15 0x33cd36da8c2cba3b9742622e2df4f19ea63d28ee9b97414a61221e6b33dc45ac29b1bb45b472b40665)
(br 59
(pk 6 19 0x15c1d04e2b33c7787c967d8b48e3b8b374eef727b29b22de837233d73d739712b371048228eaa8f21fcfae3f5f88efb364ca553282d853f366cc7df1007f2b7c0ee5d7f7306415d)
(br 127
(pk 8 23 0x20fd7be293d0edb3facc67931ae24570dcdc2bf0566db091113c8fc63045745f0a1845f679ed7bb74ddb630844ee9e2be3e75b51d52e8945f6358913eccdd7b18ad74154c198454d8ae7137de51ca9e8e6ddc90e4fd7d529cbe6c9b40789be84f2fbe88b39576c98dbe089b875e1746b7c4db79f3268c65e7cc3cb94608acdb6cfa7ac64d57cff7380f3a938f13d66244f47044e526bf6f8f4f6b301f723093c2c18c231446a907b7a7b20f7c968d2e8b)
(pk 9 32 0x33cdda4654f3a68f82ba70191c08b3ed4d6a3364fb0908a34a787cced7b3f35026d5185ae3f01ad424e952d805f63ec2c4c5bd47f119fff8227dd98fb651f6e23ef5ebf34ccf98cdd473660c5bb01598881cdadf0b5fab9e9b4a89b26d47c5f8347b7587a86305bdd38b49ea34b66d3a57bbae65c571663155e79b5ee4bb4a8f151f6e9bafcd93ecdf5709f542b67d5fb5780cafb5995dce4566cc1b5e222d197977ff7b85f535fd751a34d621e18e7e0060df5ba13f70a58b4a547a0716b251a0b0e36df9add74accf11820a367e299c8e6cb25558ab6d3acd4d0465e5dfb5fa584c571061744dd048fa319c09f30192e51074f256a6659fc04c2db6bc2df6256236a3f99ebfd24696f26154cda542313daa3da50b3f8afee6b2f9f6afea1321e75651aed91d6899dffcaf19db84ae310764a0d2c2788a56370136443d7e2427fb770a7239ed4abdc6bc4774be238b0455e6b3b99e2d1cb06eb8b4d6831bd443c7511728b5937e1dfaa5bb70c6dfb9))))))
(br 171
(br 121
(pk 6 15 0x1fc9afdaafa25d14d39b211d79540c096bb39857cb8a7559b00ef342f4a57c68ebcb32c2ca103d161324aa22b9e72abe93)
(br 118
(pk 5 16 0x6e8bdb25cf6bad78466037d39e6ddbc19cbb8c53b594271b3c7185)
(br 95
(pk 4 5 0x1be4d9e7185a06bf7d)
(br 100
(pk 6 13 0x154fed32e5ae0a75169567c8a11a1d78e3fa7d228fbca71a380c4d55ac6bc73c22e7ea2a63074d5ab764b94c4d8ea72638d2559e55cb)
(br 245
(pk 6 14 0x2b456b4c44fedb2b423c57c98cf1b3ce5eb44cad5f5084e34ff8cccb9a7be08a64af6fbafce2fe38d64b6fa39af3acf64711c2342dd35a67bc635ef81e08fd)
(br 97
(pk 8 28 0x16a0920dafbee9dfb59a8bafd57f7d9281f7ec4f035984aedc5e537b9b4220b17f5137ce306b3ddf99cbb5a09efb8c1ee0cf9abcd6aab75e3e299dcc83950abc5ae74c24621ae25af2b42b353ecd91a65ae9ca6a71ffad0e10bb259f00ccf255c6531ffabcb9554e99264ced30e9e34d7f4aedca6eb466dd23f286b9b306b316ade091d653bff33cf4c1c26fdabcb7ba629cd37f96af9a8ab7ae9dee5d29acc250fca70b9b895ace0fcd086b8f6f16fc194e7f97c5e67fd12bc4f6df0929dace9ce51375d4ef23daaf284bfba74efefd8bed601b3c0b82f42a2db0aca15fb5228cfac4a126375ff94df4f1aeeb2a75cad53f128532db4ab97ad1d338fccd73edd6b7d2a2fb594ff4096b29f1c0bc695c3af2b859e2fe2dbae26df238daad23665d60ad386358e477de7b9)
(pk 8 21 0x7ce997f7a617dfdfb42e2634f3ed15af687f57999aec975a75c6b5f23443dca53d08d67f13f182eeb75baf1fce5038ba376df5c4c113fe3325c0cda4f00c87b3fc514e271e72d1ed0892ae569fd36df51c3acb41734c4de3e2eb48e9929c09c6d0b5e69bad22a679797c93ede17a56da6c5e99d603cd367c5f26475bb75a2d19b9cda98c15b42f6a6592eb4a77399715a7b5fc4c7f46603c8e21e6d3ab4f7c3aed6e5e65cedf7d71c7)))))))
(pk 9 31 0x2b9726114815f3e8daf5c974e98f4d3fff97215ec60cdf6b1aeafd461187a93d8e8e2b5f4f7059f095ae48e62b29c319ff80f599677504eac20735a8536244428e0cd67fe579642275ae5d3bcf57728d0e9585ae4ee0737173d45cc1a7853cdabe95c23d5f3513ac6253b752a2f1b965fb4fd8e03d664f22ae42506fcea831ba5626bf4dacc9e82a63aa8a7984f3f740e097715d472b176e57e9615c9ea675906242529dd880f790a857f5514ab15d38bcf66b79dd13ca603ca78220b179574470a418ab42820a4f53793c859d57d07bee734d8405ea77bf20d449e1282bf3ee7cf62f79052ee3875c13a85118c89e20c4a8c7a556fee6578a3c7b92dcd772f50882527a9c558eb2bca701f7e7df225c13e95e955d0ba9e037d15695396fd55963d6f8d3397c95fd428b24b151fe52a303add9142c9bffea143bea38470a592581d54e55d04547a967cb9d68c6bdf61718e31b8ae38e8c1e9b5c62545bae9fa98a2a38e08e375113d8260dc536cf)))
(br 171
(pk 9 39 0x3fe3730ac9be95be0327cf69fff3468bb3ec5b764df394db1c50f97986ee5765e793ec5b7fcb76eb2e5be7f9991a70a89e503fd71b846b5aee56c4d926e0d7e799a4f663638e498570efb1ee49f10f5f99eebb3e8fc37cb5f11fb69be6b67c7f3df74af37ccdfb5105fe6bff2ae6e531c9b7317d440e26e5d9f539353c8d451ad9e4f89479e534dd93ec9a72ae6dbdd716b1cf317f3e7299b2cb926a11e5be53b807c66cc6cf9b542796ba192ee5acf1b3cdf7f8254f8213cdc1a70dc0d39bab6682d9e6b8c5704726b65f8c2519eff91f92dc3fc91be2cbe1b7b907f3615afd96623f9e3073fcf365936c633edc1613324edf16d7e69fe333cdaf3ed97f429c257f0e7e93ddbb31b972853ecb87163df22a1d9618fde70fe5cf95f7d43f279e459f7aee572e223fe678371647fbe1150bb2bf4127b09f4649bbcb7d2b061160e09e51f844fa127fcc5cbafcdf67935f44db64543f01849b2d73f324591ff256fe2ebe3fa78bff4620ddfdb4b62eb7905e7e27c9b971999ee767)
(pk 8 24 0x3760e0c8a35d4a8c6131186cc09585ba5d896398f73d4751574657a540fd3b3e5ca562241c13a99d8eaaf62f05bc1b74a73ff038b4d7d5353c2cc1858553e0a80f06cf8456a4f74e060d6a472ba33638ba9e07338745a56b92dd2c72c10881cb7a5661795984897066e3ed9e18a6e112dc5696e2fa907f47a9f8256104a624b27c4f67a0b24bd2cc30f21999e3d2c97612ae6d7a8aa19e6092efc4d8208c1937ca7e9585)))))))
(br 143
(br 160
(br 151
(br 179
(br 201
(pk 8 21 0x10f1e52feaa3923d57bcc2ee6bd0ecc7729673bccf965533f7604a9df238a4b4df0203cd13f799d9be77f76e71685aab44eff09de8aceef5e0d33a8401036f91cae33dabc2a143aab59f3339d888111db3a69de1f8f35af99b5e781c2787d42555db2d2a1dee66da5b739656a3bb32a9a64f1756feec02aace514fdd8a34bb13974b712776676d8bb12aa87f7c9f89f0d5e4c6736d35a659238b49bdd937b26167c868ac12761dc3ed92d57e9a2677ceb1be2276d3439dc879f8ce874ca7eec4ffce518ed3437d6025daf6d0e066d74caeef42dcf964df5bd34ebf5ab5ea3b9)
(br 183
(pk 6 12 0x6fa886d0359f4eb9095180351badee867addda193eab4d38068abbe6aadef548f65a6bac2d9f5c831c37addc3ac5a8d6e339d)
(br 237
(pk 6 18 0x74e2d353f5f84a8c2c618f30c3a2c4f79df3dfbd427a7e781ed416366fee633c3f6bca72bc4e9529)
(pk 9 27 0xaa16039e4cdfd364799f6cf31fd85ce3a47a23b6f8b3167f2396e6d4b19f82cff0f8b38f43e610b384043b9a2d01630b76a2bd121f35f648e33cd478c03e79b5215acc75eddaa99ee5c582dbee2b1de681767af1dcda6733cba4fd3869a0b66743869c8e715a693c0b621fb54395e5a79eb3db264d331ab6699e459cf0ff4e21ddf5e21c9d5c01e67b3bc89c0e034396fac6d21f105b2bd1ef591dde132d15a5a236cb1176a2ad7edb6bd5b5196acf6c8ee876d8e9a40c4ccf29c31a69b45bb7a3595ccf14e74adabf23a68ee176a2b46311e8c57d796a34d5ad7bff8e51f33cb6e4023d169b51a336908b39f33b7762d63ae50e08fac75cc85380f3d3f9760736ab83d23f8fc6804ef776878dfd257f1fda81757271d63b9e89df35d0b2ce5779802c2f5a3d7287776aa5d9a8ee015d4c8b842247edf394bb47bae99439ffd6b73c22b8ae6b6ff4ebbb6235de7e34cba53a91dd0fb5e596fbcf27bdc3636f7c0e593d0c570de9b7ceb3b9bf2db6cf3c977b81e87e77bff51942b2ad89d9c27f4ea59e0e85d0cf0bac595b976f4c4ba9c6b01faf3bd1f94227cb776f8189))))
(br 183
(pk 6 21 0x2c9716fdaddadc8f827a7e79767babcf7574f1be9affcbb2b92e1a75fb4ae7ff9672a23d2a03d6faf13ce9dc4b80d449d3f509b4363d)
(br 89
(pk 5 17 0x138f462f9898ea55d3afcb2b376210956b509fc8aea34a8f5d8ad4b2f283440d1679f7)
(br 157
(pk 2 2 0xb23b43)
(br 167
(pk 8 32 0x35c4ee76a313680a64a689ac12765acd5c7e1e7c377162590c61123acc2728bbd59c3177ee31690b1824333e4fe9955040c77cb051c3270184bb8588c5321159ebc47a7e3da26119976116bd96035cbac3d4153879d984ef8a2f3c3194e6d864b82ea3a5ee47088c458432cbe6aae094b5e03442c7a360d3a2d7c151b2c31bd329dbe12b35cb1d5b01df8c20690ff4bba890e8daf08afe54aa43f27586c629f8debae023fbad776dcfbc513d77a3dd7a11d6af177e9b2cdb5392edf573f6b3210589b7c83eb4d3bae45aa0addee29c07e02696113373de41270b7b569795fbe627cfc3208b721ddcd69a2777c33aca73b1a68e26895e7ba70118be695a20b2351eb96b4d20a38b9df5923f2c6f80d061ab6030f9054ed7bff9dc3181e1d95ca74d114f)
(pk 8 29 0x4f3dfc933b4e41df20b5d4236e0846a94e10a976279165b9b5de95519b624078f42a87cee0341a2d0e74d46073694bd6348184a5bcdbd3a6876fecc84fd97081a721081c070fc8e110540f00e423677d11455e182c432d945b6d5c3e416addeee0a80d15570ee1bb6ec40d821ff574116ae48afff81bbe00f57369ff8631d5f9ae86a25c2369c37a72780c481bb3f24e06df37b81d3c972ec86622b6ab3e7e9b732bc16c13ad2ef28add0fb2ca70901e1536a847a77b5))))))
(br 166
(br 165
(pk 8 25 0x6d99c4dbe56aab219babcd359eb29ea10feb13338eb7dddcd21bd80e090564531e8dcec6b11e3613031e9d3a9d99be5696677d4593705bdeaaad49558efe63ac578627fd8b25b28cf43dbf6e6758a382b3762162363a0ef4e87a1b1541bfeb6afd96afdb49b877923117fd4761556c62ec4b25acb6336dc31be5dfad2dbbd02a03bf00fa8072db97f9bf64e10f29aa077f3d2dccfeaa2756dec75cec5f10cf8b570af7f0d5bd58ed9f13ccc2958744a0ab6b3e7f16fbef3cb3076e6f4c9a3a361d75f5648eb1d61b6d3bbdb323b1c17eb2ec749c77b6ab30e8db7364fb966ae0aa98c4276fbd967ab65)
(br 169
(pk 8 29 0x5aba9a506c35f562b5fb732cd5d74538e3cf3e750337fdc01b5afce97e3ab27575bd6598ebc7e6b81d0f92e5aa987689667a767d297db99d893877243abb2bc3a6d2ec0cb31d7455dd71706c8ff71ebcf75a0725cbb28ee63aefbac53eb95eb71dd323b5bc1844db9f52ec4fc4a6cf859613a75776c9238ccd6f5a1cbe59b54cbaeefef40328c74a4fc5e7bd328d7f7eff975e7b1d46dbd2c881f9e805afaf13cf3d77e77442709e6ba6d58275af1b301e51472b93f7ac2535a57bcf4ca1cbe074d80bac3ff103e58019ffe602309e80fa257ae5ab23acd97ee2dcbff756274cf33ac255c9aed5bcf2bef946df531467a972d4a6f70f77cbb37c9cf757b2dab28ab9d1506deeb53128453df7b)
(br 167
(pk 8 25 0xb2ad56eff8887a1f75acf8f5a91674c5580f238af66239b87abf75deeea760ec6c07bb96a57dcc75e22cafdd3ef96f659dce98ab01efd91c76b32be911f6c6d5fbdd66060ed7cae47b893c573b9a1ad571136ddc7678acc6b571d944eb5995d32f5a1dddaaaab01cdea1f3e2a5fb5980d55844aec738bbbfbae3faecaaceb6f8ebf75aa8c5dbb92fb9c12082a691636a63f1b9d3a8cebf996bd889e07bd301bf6aad5e23dbf05425792eaac06fd9d6e4eb20ade0aaec9c7bd127a35b64781b8f6b44d42f3d5dbe590dc0f3dd2eeb8c2f75d8bb3d36b493419954588b6d46ddb1dc0c16346e9deb76236e6c135e7cdb5bcdf3b71ea2b7a83464e3a96a834457936f857826f346981e5926d6cda27bf8677bcf31)
(br 179
(br 195
(pk 8 24 0x1a48235a541cfbb91c050f9764699d136474e9b77135ff82dff58af6651ebc569d395cffe7c8e2c5f6716857acd1e2b7b33788ef5599f9588562bd13b11b44038fdb067e8c599e69b2df6bddeadbff9ac662d712deaadb695f621335ee516a857d9f34db6777ac0bdf1756c2676eb82fbc34f3e0333fb6e269d7bb10b7f2d4df5799133de33365af169add8b8c1b91fc016cffda99dcb9ac34ead8ada347e3719cab19d5c664566d1316b073edbbf)
(pk 9 37 0xefcefde9a650e63f0b1659d6e5c0434e38d1d6f542df7846e474db1c5a5bd6a0a4e47ad466156efd1f9fee5c6e72e0677e247763344c3f976a45a1f148744deb77cf8377cddd7e2d5acac2b4ae9cf6dcd34e37e2162ec50f85d565fed887a328fd6b23f92def8dfa33de928cf471a313a3fde135bc51cb677762162aaceb1d032395bd9adb289b96b33725cafdf3779b53f309a69b4d67c53167626b7c26741b3d6985899f1dc3e5bb770575e1ddb3bbaac5c7f347a3a3feb8fca5d8b1daf3382be37ed359d3122d8fda760566b43d0f91582e2277e22bcb274c2513be6060383f8b88b7341f95fc5ddbbd75c76f584ef5b3e4d326f9e933df730415095bfa947f10891fde7591f50a6797016582a4df5ef87782eb8b52b56c2d36079c49906ab3975aade672376ea89a77762215772b8fccfdf955dcb23b6bd5c823d56c36d203dd395bb537d5cce2d609d550b4ad7ea3b3))
(pk 7 14 0x155b3e08ac9b6d6e9cee4fdbef59d83d2ca3c5789ab7b16ab982af02d64e2d2533b01ffb552ba89bf723651d2822acf60da7905e7aec9f9b7b11be36eb977eb3d6a6368dab277412bfbc3)))))
(br 186
(br 169
(pk 8 25 0x2697de177647299ff13b567cf70d01c1556150584e0b3e7fdd426c217f9242aac0615008be2eb4155209f5579e9044e643d4ca581a0bea5301e6f4b528f128a7e7a4b35a52da36b5c0c3c545d6b9d1ecfdaa66087a2cd729111042ebb479388e150b1096415524b35dfc5aa67ab252a316d380f39c993d208f5d9a2f71d3b51515fd720b7cdad705cfe995919332977211dd771309adbe213d0684e2fab)
(br 165
(pk 7 24 0x3b1324ed34d9018ce4d5b185d920e9189fd42a364afc01f51275324ecda3d508359c0359b9727e214f133811540382675086904cf376c12096d9e99e7e6de7c7139cb24f3f937a69a93c0e8db5ec467b767fc5bf5adbea1327cc87b559466d5227c335d9253138b11e26d24eae2ed5887ac2ef4d7297ba7e5318ca827574a98fc250de135ad53f56f56754b)
(br 193
(pk 5 16 0x4d762744545f3b69088588487fda4225392e4eee13eacd7415aae4053f)
(br 179
(pk 9 28 0x71018bb824763b2dbe3d02e7f6dbbb529b267f8f33b1dd859f0e21a061506c7aee1a75978477ad8eedb3ff13a138811648add30445916548bb030481e470d01a25bb017e28f12f0b5ecb23acd36cfbbb0d508b35b9b5e156c07a192d36eeceb6fb3fa58f461dcfea4517fe33f1a6b39920aa949dd9c1480fa24b1ff822667a36d8ec2259a0b973a65389db7a11278edee060ad5618e690fc369eacc8e4d8611a24b16638ec8af10892c8ace9f6cce18efca22bd761d9e8ce1a51f0bbb16ed304e910adb55b73a6c3cd6e6135bb89b440bae208589d6e76580bbe7c5907009961aff8cf54338ced6aae756ddd46ec596df63afc718335fc1de9510f684582c1a1226030abaecf9c5de7e14706684ccda9e34a845043b7766b798222dbe7581cff8b741521ac54591274d0d059f4d8b7111d39a0defab6fe25b4aadd079c5bf5c38a915bf28cc8a711ef3260ac0fbad0dbbd5125dd70b77647039d6dfb51dc2ca7513db9)
(pk 7 33 0xd0902a1a7fe3135cdad2f796ca695a301b6c2c406cd826fb6f29c3674bc42c83d6305bfe59b4c833203de167c31bbb4d8681b355b87e209578b3e9b0c61aa101e5691c729bb4e2983a78744346346e982444711ea8b3e1a877e215a6cec0dd58262422314d696ac2ed4d45fc7674ddc04b259dca7eb5)))))
(br 191
(br 114
(pk 7 19 0x34ecb2c1ea37435780da92c3b259d60acc2a7ff59047a422d4dcca4bdcc63936d0aef65dbe686679fe024b8dcf5e953fadce99290b6d884d6333fbbc05d7f713f08bd9b57e5733cc4373d7ce366d8ecf0908c496456240ad984816ce4b5d99e05f6d5c12117501bd9fc3dbeb9a4e097ac6b7f75deeb315c5a78cbab)
(br 195
(pk 7 19 0x3d84e1b6da56a3156126e6787f7aed4da270db6f46e12076df51eb9b0459f717c2c7bb3cd1bb6d3c96d6266bfbcf5b3cdafdb562f892c9ff3393cea6e3bcdfdc67a592b259ac126e097b73bdccfa796405fc67357e39aee3562fae21)
(pk 9 29 0x51897ad2b5d93b49feeb95ed5bf6b303484e9d5cfde5bbc04973e63603576222b81a25ec623b81e4f2ccae9675091bbbd96cf056d4b5054825a89aa9b177269e5656d9e3120a5803dddae3b9adab4fca4266a06e3ac6778b3aa7b13babfab82a1babcd3bcec2bbff5d7e0abc67fa6a08d64c079ae37650962d92d7a65eb7b8dc9e6d5f8beca9fac69b14d45f6ba6dbb2cc0dc10d09a31d3b28eca498c27ff865d511094ac98db7a8f295f9d341db01b328f36bdcb715cefde3b29eec28ce77b2dddedcc31bbd79ef73ff369762c34ca7ee540d2ad7e521256bff92c17d476435584e13a8c975f855ee678919cee67bd6bb00363f133f27f5885588748e9fe6072ecb22c77d583deaca13ab8cb2a108feae151fcc335eb7b811573d3246cbfec4053f0ae4e071659b3188aa06992ca7f2655ef2dc069570404be139a10eaecc061101e7715cddd5ec820595c1cb27b131fe3ee71d87b8f84cfc7b024247d76763ee1d876f59085cd0481a6e3b2cbb958ca99e03ff6a7)))
(br 206
(pk 9 36 0x160d2c9d6befd85c3463b35bae0bf740fb733743f74e3101ad4555bc25cf4362629a28705e981aa72d59d32163a71d7042c5c56a52ee1746ec4b3d5663ad0dd6fc21e8c306ad406756d1e8effb35c877eb32ca6462ae07aefd57eb33dad5459495d12e1359d280f7cdeeb8fce9948e451864e116d391c558ec9727ae56a032a8a7b556d72958edeb2900c9ca20d2ac2dd8f514eb52b8f595463135ca2b2b35fa66ab0d203ca3deec505ddd3bbd28b59ecaada35fd50406e9ee437778b1fc07f636b3a661ad4ca575fb3c284972709465a27cd730dfb10c7a1ab21e8112e361646ed4623d30d433a6395c8c5af29cff8eccab557775f8ef35acb0b10d99fc4a7436adfb59afcafa5322a09ecf2b86e5759518371129db6571fd641ff8b6b3c599b17ced0ceb72e778b307eeed6ec8fd970e33fafa8a352114d3a84725390fced053696c559ec318dcd74327285cb810ffa9df325cda592bb6cf1b65d68b3b98bec03e1b5ffd37b86ce344f1d08ebe35a8f46fde75ac21c7ffda1bfec57d580ce236f8bf97c360a9764e7f985e9a07e866dbac67510d812ab2ab153ac05d92b9656af61aee24d24f21)
(pk 9 28 0x19f1db9d97d427e13fe6db39b7dd9ac222fe914ea4627590e525796ecb5cf79963ffbd0fee755564bb27981a4deb2ac3a3f882ef15a835eb2fb0cd423f4a857d9f739af79bddeb2ab610f37678c69deae2a33bd6043af1f184e8ad4726105d86f15bbd66588bc22e98549d7bb338c668ff937a96ea11991ff73ccf7e736d5cce7147f799f716b19c0cfc86578d3a123e1714b585d86c30be87171330adf890d0f9f1ad1fffe3cccc6debc8fb58cc1bde64b39441efaf1512b97620fa164a1d9f13658b91feb19d93ffce26113578b2d71112be23a8b88b16ceaa5588bec2c91305c34ce3377d508fa98d67c22336484c2f1e0bb59ee1b01e5f39d4ce05fc1113f7c37c9555c9ff8ab177a6b821d2061ef50a3e3a669cd3ee5fae81be9068ef8da8b366311ec9bbe529e778967aae1ae195ff6af0af4b5567f6506eaf2fb94ff94aa92e7f711893fd64fc48d6361eca82af1f9b25fb37752df73eb837df99))))))
(br 125
(br 114
(pk 9 25 0x3d63a5b9ae51dc89fa5f4f5ae49c2b9d2cc309e6a121d05f6c2974271d0d0e85cca4210879b59359ecc5a5bbe8c49b8a4db91744425357acecfa5088cd8279af6330f73a6d6512c84250c3d03f52e8669e1d5b9ce253dbe8109e7e693a6fd67f822f59d9eb6b84fa42519833b302046cf8907e67ce8cf728cee28b321d586afdf3e9b2ba8ce8797668e9eda6d4b516622bac51d6db56aa4d5703c9a273df15c5ab05861ac2827798cd0c5a3cc9f53ab8b6ce9d97b26b2bedc842f71386f909f359e2ab4da42711258ae11facb4d8b636a6bb9d46d286ce456279089e4bdb005b645622f599c2a2ec3eaafa139b9a5aa093ecf15c96bd268086827d4d733d5580c41b333c9caac5427d595c267496cae306b26eba499109ec969b3289cd3ddfe7fcf75bbeb9fae3aeeb7271834cf33beb2c4dc44253ef)
(br 154
(pk 8 22 0x3ae0275c2a9822d3b60d5ccc8066a5971339ec34e0ae4cab736db47ba64cf434aa98a60259ea4f36b897669d5eefd84b89ae7bb68347a0e130ba900332527b5343e53b8a6aaab91df7814bd3613d5cbb76218d6a6b854bd0951a5554a629b3c77aa8385ce70201f5942f37a64cd561105535499f556b36d9cdbe2411243cdf51068daf7120a9cf66bb29de5eee04cf594250ca37b9ee8623f3d1088481cac436652a0bbdd3c02a40dd2aa2b852dc5e74552cf55a86bfb202dccaf7a7d487573ec91736b367b84cf73b24e8c36e9ecd736d43a419c33d976b1b737101e2eba218c4bd6e95f3ef753209ddb65eb495ce88772433b0a0506cf773d70f7f62af5ef075356704661704788af26eb9ee2528daeef55603cf69b6517f9)
(br 110
(pk 8 32 0x8887775994ca471c394a3e53a212b3ea2d79aae723b2d1ab184c841a45667d9e29672f4ca0a3ba1c8758c5a472b6a4650b1e367c8e3552656d55e48e671c23fc9d08a444abce75a05110223d1aee5d3287be426148e4fdccc9d48e67659c63b87c27c386bcf61d5b598299fd442671730d5b00b38e3112382aa608850163c4d723932c44073e092123f56648f19ab667f195573ceae33e2335172d7cc8cde3132c97932438b6e4a775a3b78ca555cfd70ee0b0ea22687cce2f10fd71)
(br 98
(br 166
(pk 8 25 0x2e49cf613ae8f4274312a6c31e82513ae90d9c86f60787b444d83ba5e87b276526a99b6030d1ece36e84bd909ca7b986e8680fa27b1380c7aae06b6ccf3604fd61a89d4f5ba434f0941a65cf8824ed70e32b95e6d33a66190d3ff63f67bd7179d880ca6aa13bacf1a79d0af0dbaf9b894cf5f56e62f1d65a8e9348ed368d2ea18ae2f4c84fd5d9b9047e972a45765194e9d9eb8519404bb292c6145e7284a74b19387a65f58cfcc96a150fa93788a6f5ad47aea59431d8f82765179767b20f1999cff0e8102f51dfd09cdd535ab48b274d282ce7ac290e3403d9798eacfcd4382a195e994f21d521)
(br 151
(pk 8 20 0x4b15410184ae49dcefd9d7cf09d749f19dd45e1e939ffa43ada23e4fe99d92672d2a6747c0342558d478b825e11df5e652edce33d9d49559e9bac2ea14a998ecb77aa097a571d3aca9ae75d744f5d834eae9d2d834ba6b2b9393e2790c3324661109e6467cb7ec9f4793357eab8350c4b6794848651d27822bae8ccbd5a965e79d4032589d95048fb533aa887d59e069059574c925cda310ad58996545ea096748963a114f8ce0447bb99dce4b03fecfa868f03a7d1)
(pk 9 28 0x6e9af8fcda12e93ab11d8342535c83a5c4150127c965d862efec5eefd7ac109094d751a18259c77955527cba0a2f10d5620938bba50c1a210557877529950e2d942d600f757735c050da4426b7b1fe8f20ccbd3338ef0ca2255900e4e0d17a3e42b7a6ac42e593fcd60b8943b29d203d901175e0cd0bc4a75d498b77275cec427f80fd729d5d7e73a9d61b4a549e5d2933007a5b3e864712d6424270d034bd6634a1c662d6d8395e26d55dd664ff0b8896ce593cfa9321469995d108c626b389ace4ea33d66775653b81b0c2639acf044cff4672686c3e67dac67109424fb6693fd1efdbcf25ca4ca4f6bccf89cff5199e3e9519b750cdaa202fa3b84ecedb328094cd798ee87109499ea833e1f537485fb69279b64f321e96a0e656d849afb1842ce9a1dfd36d0e044ba32f14be8f6cbd7531cb6a1965b2cb6d3764b27d0c59ea0b4497288389b927614d16d8bc0eaabb1349e842472d99cb6a9e50996e4ff2c7ce17834446d04a90514f9e79fd5724fe905c09d)))
(pk 9 31 0x1947667f9c8422f4c0e188f4a17cc5ed60d71f73ec380553212592e9b562e727adc2f129eefaa44df70696e9503b5744ac4e81c257b80d0f44d322b1c203ccf25acd0d2a4f751784ae49bc68c0552ae63d5122b0459ccc108cb9d3121c1c250bb8a1b68742267715980f27a18492c14b3212eb5cfa7996ef633943b612f71d35a92e6d291d8551bd7fb00e52f61ca5bdca3652ebaae49bf5937880e5e739d77006b3fbbf7425b9ac672684ba9768532eb7945a52093268bc6ea395cfd67c19fd798fdfdec943d0f28a64f387209f421b36533f560394e59d9338b94475869ae5b8bd728708f3b8ca1028e84a1b519eb88766907a85c5cccc33cde326c38ccf74d9c6a30193c36ea7ee6fcc86537543bd8dbfde590fd66e7ab0f5f4f61a3d943b623b2bb2ea67269edd4f376788290f9)))))
(br 165
(br 161
(br 151
(pk 8 21 0x4a8dbde75e94d7d0d9ae0727deb86dd21f909029d1d3692ba789f045397aa443b590ff4796b019933a8c4fd22790f33ea425eb115c17ff4fd34da8766019a4596f7b94e3a82a30509791ff35ab9e49feb0d62f971ca547f3d68e5588f349c27bca7e0662b3a629d7e1b6b2b52a12151c82979043a57a6a570d89f6b7e8d2d4156f0b092b1056d15c9d2a7d5d0708b33f79e45d95867d37c582a93b)
(br 177
(pk 7 29 0x742f35af3d15b480c629571648a406b77efa5d75cc56ef3b2f49686368b3cf42b13d1cd26f42a23ace0823fbd315975159ac8e23d6cbf8d779d86c6f496150b87e14dee9543a7e31297d75ced5bd0d97a1525b6c2d6f2d5ae27)
(br 183
(pk 2 1 0x5e8b)
(br 195
(pk 3 5 0x1345a4474d779)
(pk 9 30 0xeb77a2b1163ac93693ef3c0e82f22ac625d86c4acd6617adcecb6f9ff7793d98f20201fa2c4dce57b7c47ef2f4cecc667cab414f2cd0574c0fefd5c56d8ed799cad4d5569595e312f5be12da74f5239488a6762a43a6a42e1326669a78bcf7bcabd325624e3de2566b386dea3a84a7953a536869c582f52f4da40fba3dceb1899cda53863e5170bcf038daa63a7a472a9692bdcf922acec886c9a2f2705f90ea6827f4ce53a12e3d899faa139562de275d5576629b69eb63ad228d6fa3eb14ca1de59f36a7e5789c365d65a6ab6a5558ab4aca69503007a4c7530d84a0aaab7a2ac4eaacce2995bcab67206c9c55848a8da01f2e731596f35ddea16faab2e85fc4ce1256b69efc5d0aaab57a30a49a17f44ff26d696fd990e5585f54b3412cf7455bbd0ad1847919525684bf0b13e689fca9ad96b36929caf9114ef806bf2ad04eda9be26a995c5e35b9f09c68aebb3483855d9d4ee24e30ca83a5ea4a31259c143958b8b686b3dce53be53c6757a34bed5bca738ed3a54daa1bf0bc3be4b78100c2fe93547c5a390b73fde778e94bccfc3bc36eb41bf1d606166d50da853e90b0c6cc6f5ba5bd42128737c9d34da57014fc270bef5d3b)))))
(br 151
(br 119
(pk 7 17 0xd254f59ffe50fe9bf53c556577f2716120b27eae50930923e39ffe0a8654a77b97cf31e8bda44e7232b584a8123b29e53c244f5b0f34f4895a3d244daca32ab8360327091a705fda6b3a019691589a5624cc77f6580f94fca709ce5655b90dad33b6df)
(br 112
(pk 8 24 0x1fd84fe7bcd4f3691ff4d558a4494e415719fff937bea333f7e6e86caeba2bd6c87a1258f4033975741271e459d802bf1b56dbe573f868244f031d653a84bdb51e92cbc270a707738f49e361d931763d17bac5398bc8085f3f1ce4fbe06ab99f7cd2d9411f97c84a170f5b4ba5382e36797f0adf9863bcf9e4da313fadc270e799f8bd3f80cbcbf278bd2c152ea91e4552b29cfe6b95dee1b09df9385)
(br 85
(pk 5 22 0x5efd64b2aa9a6ffe529a3286bf65d4ac785c65e7338ab431c91c870b570501)
(br 98
(pk 8 24 0x4fef34c2aa35fa696696672dde5f5926525b0b1d554374e7a0b5d077357e6706854b7368f5f3820ed99742d5ccfb5a2c0cad2ece2b25806b1976f9beb29cece12692ba7b1c823af490ad3287096bc3bca7b661e97bb136d7472472700c91832a0a1ee93392d664fa455e4f20f4c9fc99eba68cdf49a040e10ba67e1ef91053c1c5e8c216c9553d2f1d30103b75e5220b4f41290ec9c5e897d03fd856adde4ff4ca4596473cdb69adf1d7d3380994b4f2166982dde82b75d8b2a560b0d2baccf2d25ea19d60aef2bcaec74f02b38f4a5d0ab707a141a0586f9b75d896406da029e9789e0e3389b5)
(pk 8 28 0x4f06dd8b389123a7c121ab8f42a5d1d89c332b8e5656d9347f5217227fa64bedf6584f0f1e13ae8db8fef0139c673945995af2f4e9a9437d4d5f9af87014f23c4e5d8cc2716064fbdc7a3a87759e619d32bcbab628f86dde9f809dd980bd7b9dffe3df4330b671ebbc3b4d276c8163adf4b7663902acb3f014d23a195d2c45629c91d89c7a6c9649f5985406d797a87e5e1399ca4c32a1cefeef0936536ccfbfb2f8e59f23a6c1676874ff1c43b52cb69c2a032ea1c8ef09683aa4ce083f9466fa8710f785cbab4edb18669caf3b34c9fe4cefbbc5a3923a563d3619c4cfc3302d305)))))
(br 166
(br 119
(pk 8 28 0x9e74e274c88795a2eccda7e22ce3425e9d29d333f052b56cfaae3d2982d1c4eca0cfabbd89c6e61758abff9f4f67fd7aab0089e2f69b34fcc7eaace8f64faa23f6cab2ab598c5e79d37bc3284aee2faaa2ade1239c82f55c4f8687e65699b7e09cabee75a842ef99ec7a2d8e990745b1c98f0b6d1aa11699410b97c2731c5939a308ebc33762fa575b3dc3aff8111e273f80a1c5fac7cc7a7ce3c6dfb5fa09a47add7b34c3d3b3f0d01b6bbe1e6fb5b6b)
(br 112
(br 231
(pk 8 30 0x19c6d164e1390fc1bd890aca60271372f5e122b38dbb1b786bb2df3f8b14d7e9a9901439fd04a4e9acde122b4d99c879ba3d65978d97edd74e2ad4226ac45e5e94ce43af17cc5e6b94ce9acc6dfb3a93bc2392eea8eb7eac4bd1e95e9b46c3f43a7e02162fd85b752df135c55aa94d056a0609cbd5cea75ec618e3becb4d9fdfb01130b46a653f0edaf2f5a850578541c4d07a9be76675a976572988567a1d33d0a16ca5908ff89944eaa0a870b4f)
(pk 9 26 0x1d6e2033dd5dfb3f69e7b839d4666d311d6578d818d9903f0b89ee7ca13f4cb3156cf16cbf3306a6536e50b9cb3f2ce1c6f1e4356334e3dcb74ac286d4c677ecafd206da6cd4651a7c882bcf43766df1bab137d3e03e12bd2bf2982d99fb3d2c93de995e3763f1be9e6b534e40fde981ca63d69dd0ae141885b32f065f74f0b728de834b7039b410ac540fd4cb57b744f7f4390ed6936e5d3644df821bd62310eb01ff28d9ee5ea1b74f407fd8ca144f13f7c7aa1055732cbc4d18acaf43a367d5bea570f4bc174da81a4f34a6c8891e2d27f278d86f7e27a0854ec4fad8be160b174caa82d84767a64ce2b5df06d9c3b826fa79a4f7a81b6916bf531c4ffeeac53f65284611e8d978fe15fd7dca13b6f8bc9e17e66f9be9a63f4ddf9d63ea12b8bd3226871c6fce2bfdf30af99de167fe680f99f16652fcdaae7cdc56659782d8fc8f9b28e6a873b029f3df8d006155b550aa34ab0556734efd826ca8e43f64bf62845a99bf9f3ad534dba96ce304b3570d12b329b7a86c5e572f48e05b37f27))
(br 105
(br 224
(pk 8 24 0x27e30fbf51b69036ccd72d56457b2836bd3a856fdfb3a8f6096ad3920a9392b1ff9fad4eb2c80d5234a336fbf68259d2ac4bd6586c0c298f77899946275a32cbec8836699113955d996774a31b978018f5ba1a2d5436df3ada9a53fb19fdecc91ff189b5952db4856385982df8c472aa9152594f0589c6e9bb2ec3ff4b953765d85505cb8347a31556ff53ab09d594b30b48887b69ce9b6f4df0d5085df46946c3df744e45d53c1b05f59fcd057f51bfb964597b32829be9ee50b28ff8c98bf1e47cbc273f638f3292f88acfda3fe6efb94038fa7ead96c45c12adc26c36375cd7fd3b)
(br 217
(pk 8 29 0x11a6b06c7f1377f50d7f3fd5889b6f5dedd5fd99d3189ec5e7b87595d5de2f910e8ca9106c7cfd2db1cea1ba92f45a6c8bc667b7ff590d77ece02f7c6d54e997a312cdd46206597eddedd4f0ca7436153d9769587644e98bc52fda2f86aa9c9230cea39d23393c08f71963c2a86371b1ad4f17ba1e1bbdce8be7a7548f2958bd90fc6fa4e55d87a043cd3ff6ab348f3dcf4bb1ee3d65599d18b75a5be0dbd8bc6e34f5215a6ed1efd8cc5ef718b7474eaca4f2f564913a6d62cc355568394f23d972cdd7523c6c8f5f86f48ff3f06c347fd1b5b65aac3875653d1793da50c28df27f5018c5221bf8b71efa17134fc05ca6b4e8bceabb035d4f48d6dec317a4f778cd0e151e9361cb67bab175bf637fdd5881cbd1e86c6fa48796c7a3)
(pk 8 26 0x13475a5d45e1b139d4b2ca0d3b5d540d5b20cac6e1e9bbd1e818de5b13a095e1ba32de87e328dcbed915c7effe2f35d0fcb7a56568b107653665da7ef71e8e877d4c91da8d0c7a3b7e372de87e2faaca35e8f63de91786c4e5eaab0d09a9efd8764e5d8becc1a3d75691d1b9fb862c865c24b6825d8c5baf4c4eaac6d862f5fa8c6e87e591509d0d7ec91b82d929e87e1b32857b13a96375cede7994ad3d97a96d042a16392de95b49ae8614bf48b4828ed2b43f1b594b2379a7)))
(br 98
(pk 8 29 0x571d834139d9edb8459d93a5669b18257cb93d9b3a0bad4c7a6f657f3c2509d5e3dadc69c705370efbc17b664f463f7a644729394d9413b4bcf36d9807ebf1d7f36de903f46bd32fc28d2b2c065e2fc2c29e87b03bac7bd4d257861eee8138f76d3595220d754fd0c5a023b09d9d472d86d3bd80eccaf2b8f45bf75e999522ec42a7d2f431bac83b2dc1aea6d5d9fe9fa1b495ecb016f85e7a745d9b677b0f637ede781c7a26ee141755fa18f4edba2bd6459671d675de6e134b5585916579b0140cb2573fd326efccbe7d02df431daa9d458e82cb53c15ab2a36f9493d0e2f051629ef58d057e3955cefa35f90cf466df14854db4c5a729ca75d50e3377b282d22524f6e91c9aaeef169b82d9c670e8b0db5)
(pk 8 27 0x3cc9e9b1a2dfcf6f29947f2758c7f52071e9ee13dff94a3b18c24e6565d6ecff13fad92b79b5e3a83c4fcff91f94cb81e84b193fe5fa554d0b509ff8b627ec5be5871116d7cea6534bd93cff62d97d0e7629439e71f0ecd6873d94a872c3a4f5533a3e758ab0a62e7e7fc7f273cc7b716cd63fa9658b8e99e6610b3302eb6cb990878ce56a91d97d3fef00abd7fc701a2d34f33fcffb2cec9ff468cf1c6763ede3cdad3f553f9a1e69b6cbddf)))))
(br 171
(br 163
(pk 8 19 0x69c02ce358ce04bd520a90f0de8ca3c70a72dfb70ecc633ff68db872f4679fa2b0f7663b345f4dfac03ab34a1f80546a46d5e8372b43198b2252bc401e219d4da97a9b34db63390f6e1e5c826d81cf8da1807d4da965462f762cfbe626ef0aa547594bfddb4b567784e2cadd2f4ff9647f7ecdc1b9951a18b5759d38fd14d6ab3697b80f565621b1a57ad2b2f50cec594a69f8ddf37ed6e7b94e545359f78b)
(br 169
(pk 9 32 0x6d98dcbb9db7964bd1d75019159d4f6950da565e98ace41b6f94eeb663fb7da671fa276acb3a8a91daf29b3e3fbe91d1ea16ace2be25a7eb73df9716fce993ac7f872d5eb6fe7cfa6ad6f3622c5f33fceb1f8421f3ed5b8baf6ae57d292d1ba6d3d93ca62f7853282a1b367cb3031d763b66d38b36ea951963951d50beda899adb6ec59ce2030dbecd8a66ec382adf4b37657bc2cccea4050e7ed167c5eb3a792ef2c99fea87e2f2f4f69513b56ae69c5215784ffb89a1e27e4bd33ac2ce50236eacea011b134aadcce7d9938fb85bf2b09d398adab3dbaa649563f0190ac99f4e7e6639b1c56feb16ada747bf129df9a7d06c7f5388334f61bdd6d393d2a279313dd40f89ce46a977c78a7c201acf3e26fd2d7be847f13d4987d617bacdd30be9b7972b1991ba5bf1f4c74f57f3)
(pk 8 27 0x3bc19b0cfc04be87e32a6efa6070194c6edf1ce2c1675b1b13a674a820b1416d2de4fbf61520caf13a89d222b0bc71c457bad053f27f4fac4ff8fd0ff6a5ae936a54e8fa3a5e8550c076a7fdfb4ab6c16b712b6e9351a7e0718bdca61b557ccbe34f4c1397670a76f1c9a5d5ee4b0ad4f376ea5475647f21e21f90f5180819cbd5167d6518b1a6adc92cbdd3f7d4337a343f0a8c52a1b3d97aeb2b1f31bbf7a405b41bd5670c5fb5bf1037e22bd3f5624f974992cf6861501e94a96f37345f1f326df4fc8ae69acbd0ea85f5351ed7a2c16f5cdbbd2d84b6fc24aa6b5e87ee9db6a17d04a986cbc713cf1d05a795e4fbbd2df46eb2c64717a2d59f4cd6d14bd79f2dc5d6b8b7db1c4ce9efb06cdab)))
(br 186
(br 119
(pk 7 25 0x16758a54065b9ae12bdc4e7d5dbb12bc0d5f2f4250496bf3c2162f2797abf5abff95a4b9a01f1158869ae4b7b81a4eca562f759b7d04be456db71094b7026d84e1a4b2ac476d89ce4714f866b)
(pk 9 27 0x1647aae3ae087a060bcce7b7e23b5c0e5bbb116ef3d2a4f03afdca820b67ea4d8635a3d188e4061b2bdd897a74cad35d0d2a069760b9fa081c8fcad4d0362e9e5fc34a8a46e6dd3d5047af74794e7fdf6fde79d30342579ee730ac93fea579d7165e9e607164ffbf905b4d7652ab2c876ef4fe070ddf97f102acf457f5e2373a6472f4ae6b850e5717ba9bf4d697534adcfada5627a27c1349a6082c79429fb6de79fd050cbd69519560f79cac7955c826b8f53f2dcdae72f564964fc729e9379e7f02b5c53d257369786de22159eb49d88196e96ca68657410db319f69577c2d35e99ca2535856cd35fd14ec229fdc0e27c48ecb020106accaeea3fbcc3b86075094ca1df39c98a5495adf3cd1e9a7432ba6d8efa45695753b9f82e7fc5b3afb86fa431f0bfb4518da180b4c318241db14d52f448ae12ac52ad263f35ca4b34d0bb172b854128d7b7e397504ae3f43f518b85d886852da569215bb136a5b412bd99357a9915c5a1f83db3a375266527))
(br 189
(pk 6 26 0x4a89c6f042535c7bd2a32eab7a2ad664b20f526a43c82da14d56772e13e2ad9c06fa5e2d56c9e0ed4cba87f7e338c612b82b55221ef080b97762bf0399d64db5743)
(br 115
(pk 8 24 0x5a9fa6bbda52b0a0727ce9d0acbb4dd95f66ae2dfcf187bc87feedd176f597616fcffc5c27ae1fa680b633ff1ebdd5ce2b273e6fd9fb59ab835344f050c2b8b051b3972edeb5fb2958df8f436143d9fbddba0718b4834579a9aa1b68ae3d62f9743f41a33c6cf827573fd0fdd715c2966ca4df4da7d029fbbc365e3bc55d9ac90c0528f7d07e6610a9651f012b8af9ff5bae0b9a2f370addf8f5ba82a3762153ff19fccb231328086d0cdbd52aa63be3536d43db496e9f937d038c5eb73f1)
(br 217
(pk 5 17 0xdb7c62596ea65fb4ab491ce3eb63a96ad0c5d4fdbee59a5705)
(br 210
(pk 7 21 0x7b7ad2a2615c9c2c5d8d9965046e2ac722f4ddeb7bb75de7adab27162bca9b5040687165da54af017299dcefaf5930d17b0c059b808680e4ee5d5b09d15a091c13e52ceda1cd10e4f7e4d4b0afb4af08085532789ed371)
(pk 9 30 0x1b2f52ff173bbcd2f6518f7a532f5b9c995cef953d7e113f9bab1957ed59ad3c950a4d294fc74e7acaec50c525713b49b61aef17bd855bb105959559ce72dce94b79b4eb39c1bbe673f90f350c58da960ba305b7df417b66706ac9de32cfd321b7b92c75b7cff81ddedd4d2cb687b42b274327e7f414acda1a0689f499f2bb486d937e6d3d1814ab8f1ec9bca04692717f3556df6e8c4d71e97682f0809b416ca0afff149ff4fd376b18e4bb3ff784d74acda8299156b3cf9b4e9633bfb51c758c564348d8d2bdcaf039ff96f27dba3d014ad0e5d8b370959ff869392c36392397a1859d1bc24e5941435e9d6fc5627a87e9593e5bcbf74d0e39556438d9d49c5de91568614b3368f4bb156d24733e14724b189655fd614e4d0ba64ae6d25a6c40695134fcd972ff595af556dc20185ebe6aaf940672b6aa95cb8fecc580704576dff68f6336506c6e2741556ab0e1422e1d158685b91a57370d59a54d72de5095dd74ffc299395948784e5b956df7ff08ecadb199158b5cbab4654389ce467ecdbe7f7280d3f22b6db58271b869adbf7e87ab53))))))))))
(br 180
(br 110
(br 151
(pk 9 28 0x23e1d0e34adbfbf7368243ed90f960a9b6fe463f9c8ffce4cab6be056da91ffdfd1c8fb31fc987fa187ca14c9494ecb8eff434c3b890d8f5995a0a659a6390ba095b0e87c5edb7389d52641aaa9aef9f415571ca1552d01709ad91dd4ad784adcd54834aaae6572ea125bea6c9969a1f112fc2475e943e95254295e4f25c13fb2e92c076511d1a22b36fadc01f685998f78caf03ba6679d417ff80e9603baca13d08c14d6bc82e6951d3538019740f7f3cf5431fc72cfaf98fe944b9c23ddf19e864ba2d85f0925caefe57b9ceb438e1ef40a3ffe53fef192e5d2b9ad43a852a3d47c7d350cfd8f4bf6a2f7094a92d324b806ffc0eb7098bafea329638496e57752b6cc7f43a88f4bff6e4820972e8d5fbb117bb994960986235991d5b43e1104856737ca214ec12ce10536bc834ae5ccd77d5b7ed0ee523476cf8460a660d1a68efda56844c918b8ffde68833dffa25a1b387a1b61efbf6fa151d95aa2f7679bf545f17d420d179c25d73b941498b)
(br 161
(pk 7 22 0x9a58586be4fb93392b416505c3f55156a302cd4b9ffe5cb3c99392e5dc8d4704417ee8734cee86aa9b105cd50fd2b51acc726fd8c0f38a56da2fa1b080702f93cc3b9017dd9e278c6794343ab896152967d96148aa9d9467e19484bbbf82453aba54a66784453acc29dcbc2f3b)
(br 166
(pk 8 26 0x2216f9fbfb8a90f132bbbd339ad659dec7af87da6879733521ae7ad15ff6436f97e09ef1f17c86478fa2431afae12e9948e3b25c551f9b7d0a3b4bf36971432b835be2632ba525cef574fd82a7945ad3db2dfc06c305aa38c7a3ee57ccb3cb610554773029dc11db5334be6699a95444760d5f95d0e53146aae31e3b5c85d1234be1665d0ee5263fa5ce2d2f638bf83546571da1ecc5cbda3e3e47945b8fb944c776878a5bf1a05f997c2e642d71612180f2fa8152983547f32f)
(pk 8 25 0x146eeb95fbbd4a92e96fa9a4fff15cc781a7f96cf64b94c1dce5d65bb8a8a7fb08acc38bbaf8ed720300d071d984ce4f77678ee6e5d12144254abb92fd4fdae424633291d66961dafc28e24ac482995fcef68ae566711dcd30d01e4759b3e0a2b045305c2ee4ba5b050c683d4b905fd8ed6695329bd288517fcccffdfb279b6fea63b2ab12b95701a53bb9959f55238cf9b4657feee0a474a8dec7d66fd9c53c39b91d8592fee17e140ea33b854f6a657328586f72e2fd807f9a548eb3094b2f0e31e8fa85fcd33275fa7cea882db390f8b145fc4b8a8bd322e40fe5cd8fd81143e2fe61770b2e4d296dfd367b278efee691518fd94da0e2bd992eaf))))
(br 122
(pk 8 26 0x790905c95f51fe18e99563770cbe4745a8c78e899434ea5e06994745e6b0bd581bfb194250da5041aa3b310ddccf233cfac770e8ba2aca32d9883e1b973c8b057d659a7872963b88bf60891cd0b0199fd46ecb5f8e48ec956c5a87e5d34d04ca59d8cae43792fd4c03b305749a5ff97eae069d168530d23fe40f4408b704b35fa5596820705d6e22be2b91879dfb3511d331f2e2d1cb95d929d4241f0844b71bcd37dd950854df766c679cb0b2dc3af6f115c47fb284463a5e08dff8e8de86c0ee2572e893b)
(br 114
(br 81
(pk 6 29 0x794d290396f4ac9aca538b953f519b24b721d51b833f2e5c318dcbd4ac3413b9279740785c6e65165cf392cbf122d6ac112333c8ecfbc25738ca699)
(pk 9 37 0x13475a314d986c7a7b25da40d115f2de45637a9580e09b78910f21f8528cccb34f1b966cad582239b93c8b33f89340f1192c51f4e5ea082deb0d6ac6e4b33df3092b972149b3325646fa99862b4525c9d0b787a84407966b90a374c9c4492dab1948caed32390483669b22b25d0c6e4b092de4f5f9a60a650edc9b4b94d88bc5637a5f972a46e4b26d9427a9f9873e2b1bd01c340da9124d8885df5fc46f099ec73395dab4cb59a537cecf8096735d8e2d67d7e5d01facf5bc85035fc6711329e55d42d2e3298742a790b40c3196e7ad4df4ffd7cb98d3d6bf86051614fe7462fafe081c5cab88814dc5f5d0f1a98b410d2cd04ba379a089e66babd6ca6967869f9ae7d6574108bea68ecd4c900c154d5d2cd940a745fb9f2678ddd4a717d6e3d60d5f659e65396ee71bcd78814ce6795c22d224ec50cca5d090b05230446dea08bc95c299408b704339749b2efc570d15f1c0899e2e0706974cbb49c5679893c2ecafd8e3933cca117cc2b35c60905595f37b3d60bf28d7d38ac120eaac22654d2b9d89d9b3b))
(br 98
(br 115
(pk 9 23 0x1c62ca75f84592531c67989e38f1e3c658fb9dc561264a84a238e85c56fd845dc153b8ee71a3ee2b9b31d0e0a85ddeb0771585c65f238d158ef0f8e3698bf04225305ffe79017c8af5bb9fe65394cb4d205a274c72c6e2bfa38ad92876bf8942e73cdf5362ce791e7a8e959455049efd974cf1b94cceeccd1a4293619195c7182aaefd81c1103168faee247d77678a33a6e431be7c129e7b05b3ea621f59a3ad94b1b278871b3653a8694a1be93ccecb28fade129bf7e42bc32317758a180caf25c9efdb2fc863095994c17363a63bf68d658f3677adf4fd8e8632bdf49727b8c255cb33cd94d2cf0ef117d0c8c2f2e32807e4ee0a9c6f2cb33facf3f4b37b12e25c4ac4e824e3232f26cbe9aea5169070e92ed6ef24b9d717d28b480687e43bd4a2eef302be7d634c107090af0c8cf24d155d20bcbd936527ac49acae0a82cfb9)
(br 161
(pk 6 18 0x8677219e335af91f2f3bae4bb725232b8ac5e0927f2ee70bf319a5e42b8c71bc9c99f9b0e3a64f51bf89be328d49564350cc966ce4dfa47)
(br 105
(pk 7 20 0x7deacf69370725c9ab74a93c5e758732853d609dc49b949b23bc3f751caf86eca3bf2e098751869e301ae9476625c29cbb38240a4bdc9b45e287887a18ddcba8ccac743e4f6b035665ea190f8eba701bb93c31974b7051620869b851a163a6ba87c1a87eac7279d428726eb5b290c4f9b97e4394b)
(pk 9 25 0x3a03517733b9c14caec4972e45f521f390ebcae5926732cd137a8e55e794f0e991f9fb90b5d3aa5805ceaafccb02fcc73e4a773facf26ddca390cebd3b3c1d5fa8da4aedb6bc8e67a22f4ba57f21a28f9fd8e7bf2b9d299e35ba66b97a01eba2ac1a220dd2aee3975089ecba9591c144bab891d4f5b3a1f4d07329ce2dfb0cfe96e5d0518ca212468dbeb4ca3c0f723bb3b6c343fa8b15cce4f3585b3c173475f9a8b492eb9092bcae9674e750a5e00c0f6d89e2ca2962201e338585fd8ae8e28853a63a47652aa1ba97435c6696acab44a736daf33f545ceaf62cdc638cae6b09db3cb8ac173d3cd18f8b3f23d3ce92dd44242ebe23e11f33638cdb99469ecca18c8f152ede994ef0a6deb78c06edd50702a6784f7a4f3281cee7197a6954e34c997b91c60a784f3d7c6b947c33e2d8fb84b9b1b5848d6ba0b785558e128f8f593b635858b904dc2ed1f0de8bb8d6e3d62c6e2f2bc7a1c83b24228fb1d6378416d6a60f49765bd3075c8582ccd0944a28fc697d96a1e787))))
(br 105
(pk 8 26 0xbfea5d468ee9586c33a1a3729ccf00ddcff9e5d6567b36d11dd3c0d653fe86f19ad58976fc094e947c637a578ab441c340d74c7fd9e7b3ce580d77822a2f074a2a877e3733c72a2d887fcc860b376d399e2f0185756057abb133d0f85aa8deb1dcada72e9d657722ea564f33d72224179fd9461d25fa8449e5d432ac1d41860375328ca22bfb32fc0897c2ee4e8cb0e5cc33394ecb15667850a277aacc96c29d5ecba75169cb3147e99948f871792edd691d3a62a373b30a7b054349fe4f9a56a3598bccf3d956649e7a8ab3d85a77edf3278456617338bcff83a919e3a2edca117ec9736bd61a349da32786303656b31782890d677a2d948448c1ff7cfa83b49a608a7aa823342c8db93d8878bc117582652b472b34b)
(br 174
(pk 5 12 0x3743ef24b2e807b2bf6510d21d99f3e50349ea65ec399efa7fd04dad2577cd722453e7)
(br 100
(pk 9 22 0x26c6652a96311c323b16f2434e19c942ad16fb67d77aa256852b6a66bc197ec555d3c94df92197393ab1ddb66562da8414addbcdb2b858b6d6f2b9c4f0b38c242202da69af5b9dde37d551726949acb778d5507e995c8cb98ffeb9d0ae3c4994ae5ea5b2e608f5ebc1c6e2ac305fe91955724b9a0951cd79c745ee7d06a5b0904aba9a2ac2a50f2a88d48fae32dcd7d10a0687188f5f0de94a216b112b72b3ef72fa6c301d45ef546f4436b6d8dcff998235ff90a7bd621ff86af7eeb9b9c178354657aa31fd8c6e651ac8c170a47ccc558fb940e47fdc0b7e41fe47985d1f578b73cd1fd9579c6b01e0fc25eb985e3e0b431a05c6bf6155141096482caf4d2bafb9c5f52bf357f44f83f36cee660aa6bb15cad86859945e038a81a6e6c847f4151aee6cc128e6bfa86e0d2bd465d2b8d5bb9760bac31dcca2f56c2c41125d23f9296cc99a17f5b67fceaf588c231265077381a2f2b6cad27773a971946329195c0711bb8d65e11c10bcdcffb6e841bd6788f862acef7a8d71a2f3fee315d44ca38f6951c8fcdacc2318c292b28a63295519b9c338f90ad4605faa6a7)
(pk 8 23 0xe30eba6373299ccf518e395932a257bc8bd8f865c8761df86ea328dc69595c795566d863ab9ea67994ebb6eecb2fc6bdc9dcb967a8ceb4471b2bdc6e5e857e627a8a58eeb946a56db518615e9d2d9d3f929c74bd1dccf4acdcca0e7aca72f0282deb7973b25b674a06cf99d96fa38cab03942ee2200ff24b7d2f4effb12b25c9ee31dd9c7181e38c878636d38ef7e572fc29d4e9de978cf5b1562f4b90a222499479c8ca3276debb9471742c666ee0e575191f152bcaa74be4573a03fec22651fffa092f0d))))))))
(br 115
(br 190
(br 114
(pk 8 30 0x14c364f8a6bee22ceabf0eb8acff16ef29d920b5f7b8a78da850a6bf350be17c96a0e77ac87bacaf94e098a6219f6ace14cde680c751bba726b3a993e629d1e81d04b30c04d1ef71653afd4c338a716a6be7f9a67fe5903b8f5414df989a0aeae5deea6070aa18c4671177ab8140ab5ea3c814dc3607ac4e947a53af9edde67dc98a0acd0750afab972b8682a375ec35ee4f93ecc19a6a7578f88dcd6ef5f3cc39eb4375c8b4ff2b9d7c735743cc3c51e81c2af9bbe6c753fc0edd16b3278159e822d4d793cc1ae3033fabdc75c7d9165849ef5b249f01975c5046e38cb5727b123cc83c4cf432fdde820751acd8e12e338ade9a93e1ae0ab9d99a1b23)
(br 90
(pk 8 22 0x1965f1ca1c3aa4e3778ef5b638d68e2d0e89a977d3a1f862c8627a9c2c8c3a86ce0936954eef2f192ce5c9d3d9742b3611f5cb562ae5ffd04bab76b718e2898495c7fc6a938d8eec98593633ae6b77ab439519b13f6125e33ef7088b373bc7fe7e3c456573ae71da8bc245c63a3c10a6ac4984f14e867abdd71d5f0e97c4152e36496f75c8cad9c7962dcb1badde9f85b38af11dc9921c64d3f5b8ddde79cd8523c46ebf1)
(br 84
(pk 8 35 0x3cb9471a8bc94e2a51539f8155c46866e13a79a0e7d5b3b8b4169343371fe9ec7093c6743c9a866c9bc526f16c2b46e169ca49a7eb9871e3f23b348212ce0e9c65302f533ea763858761930ebcd34ceb77b83b8ef939f639924602bccb45bcd9333d35d933d8c14e493cb02f3f6599859badc6f27ff7875e788cf778715781dffc9a923f09b58cfcf90796e713a743f2cce3350af8f3f586630b362cb238e10ba847467945c68fc6e6b17fbc29f527b24f3118dc773e2d3c99e6867af828f3718becef29a1d85b1180feb8619ebe248279f161)
(pk 9 31 0x2f2f96e0f196b2422ea16531ee2963d791c5e2fd74d86e3a9fcd784476b05d9c007c9fa68ebaeb1ab856ef94ff0b73d8bbc2e533bcc9b9602fae2e6772a8ae45e7fb2e33998f683ce505cb982699dde5caa44657216dc66293e742d47432b8536262d8b98b6bef0bc8cdcbe308e8df199e779b3c3965bb712e95c279bc3039c65399e0d1792e5311cd17c66cf99f3dbcc7256bc85dca63a3b58160a57337ff5bb4d7167260df5e26acecbb762d56c33c39a29c8c233a6bcc45f1216f2e5bb33c28cfc5841736eb169acb468e101e59433fdd7093cc103b74a70dc2cf49a16c7094a8bdd9199fe87de1798126e74d7bb86ecf3cbafc4a24635b8c8d199fe3ab1935e638e0b8b393046be8fc7b3aed67988ce2ce56a3479cd785363cfc6339f879bae65f849faccb0dc0e3ace41cf8b40be10866ea735c43d2f11975841114f445fc55c816148dba750708fc85a2505d7efa1))))
(br 195
(br 151
(pk 8 27 0xb77ade417454682b31b44d5cee0cc9e4bf923fbc61f990ef32d426ef0ab75d28bbc8c7727891dc2fe99604b7613fa4b8f66846d17956c2cbb3dc21eda57f2e2fec662119b7bc361534b20d673e65d3cdba1274d469a1ea5c373f04af723f0194e6b7d778069e076e84acd3447be12daf5b9c977b9c565951ba75095d0e1627d109f78da46dd21f9556cee0701a6b3c26165ff7b7d3f4d3388d3e069d16e21f677cc7a4b99e131a73696eefb54db5e873659f019e50e4fd6e3d057d778b2d42d1c0526953692e077937cccce5a099b458bf66e2b28d6c79b31b5e87cda5ab0ab602ee2fe895d3f311ceecb3bd362d84f95ee63f0cc1c3da1791e70e31f5879b3bbc4f5)
(br 116
(pk 7 21 0x5f1f335d67ec905394ddf325cff18a9ff65e65b15b9acfdc684c2e8e4fdeb8f827053f2c81de42e1c14e1c9d0907dc298293ed52da089f38b9f23266c157209e45a8424afde7d057923)
(br 88
(pk 8 24 0x1d3f5439dd357e4b62ac935cb24f8e9f9dca3377859d383455a9858ae4dc4f1ef926e4fc11d5de54377b0340c7b8253aef3bc163aade2a1d6e7738dfbd7d4f5dc849ae59b53ddd5c4e9c1cf6cf03574fa3a3bd0bbccf573bc8c25d4c289984ccecbcd34a2e9b7c365325c95a79ecf73a2ffa7ea710b8721dcb66438a7440c096ddbdc1b04f18099ddc95808588b504ce033d94d64df7ad7ea2dd135726bde43625bdc85dd10ee291f9)
(pk 9 36 0x1e5d38552b0693ed2bd350c607a32de2e1607e1d87f152a2c2c4374d82ed1cd88afaa1f6bcb783715dc5a4d3b241ace750355628f962fec9b64fcc6be6dd3bb11691c05be875fa6a032edc8ae3b661eea22c9ebf33ae7ada834de661762b335f54fd0e7b96c118aa27736858bc8b43e757bc14adfb599654dc4e9d2d947abdc518ddde9b6c64f5f9d234bb72953d86e2ef11d3dba7177ea1f4aad564f2a21ba79ecbab62fda5458a2bae9dd5be6d29c9718ad4c9b9571caa23d3ffc858acdfb0c65d2b80d049775a953d8681c4f7bbf65906a98af36afc7a0d0dbdca6c901879a1e662cdbbccefd99fbf308593cb1c394c57b3f282e218cb7ad428264389cd80985c4ae672877cc5ddf28d29ad504828fc1beb1e6249a373dae42415750735ba77adc4ae0acf0f2bb1d0dcd23))))
(br 177
(pk 8 25 0x4791f8f5330df95fe47453d15f7388ff9ef3bdcbb686c14f7fc9b5de121b230ec68da625ca3e1cbf9f87572df7785972cb361d77ca8259e63845e2b46ac6874fd6a18ddeaad4425721b1bab8bedf5177a61189b4a31aef4fccf824dafc5ac765a1d1f73a853f5a863045e7f67acde88c51e73a308c2664773b3e33fad92ecab60343810373f168de95e950125d5b1507be5de9fef9d467f6225c64d8c5d9659e9f91ebbca72f1e6c97ccad5cbd7d7)
(pk 9 30 0x14e5f06c1cae33dc60336bbdd72e9de4611f105a672c943456edde30ebd7c875b9a623368045a1ac09af7736d109718eb30ca9dec54f75ceb9967e01e21d7e46e7502952781aa700a7eb743cd3a9d5c587bd82751adce0d2e42365ac4ea62072d4b7a24fe56093caf25ce8eace3778de16bc24d36389ff55fb3ee35cb88b7919b592750315d92ff2d886e6825ceb629f9d3c94ccfdb138c653121f2ac3a06410d3cae88c9ef34def85879d182d2ebf03504065bd11ae1f18974f31cb1cffe2e56e8f5f3556b343a8984f18798b0b143f37d6c53f43f47fc5663af163c112f0f9c57eba72f850ecb9a1d0e8b7ad0efdacd72bfcf9d40ceaa7e5ce1d95090c3e4bc01fc6fda89bcd905ceac40fd715e69f7945c66781ae70dfbd2a4b98be433024aafd6a59095d2de57bf679718c5a12f35f7201f58bfc5dc825103368634fdc5baea23c8e31f218d96037ad72e75d20ef93fb559a6c1e66150a7fd93ab528f62bf6eba8baa4dc71f2ac4d287a9b4b8c20e73f5c3aac5bae3081f0173a84be8f039dc51a559a9945be9b1b86375dce7181d5894d6e3afbc532f4a8f4ce8e3ac54e75796e81ddeaf6515))))
(br 110
(br 190
(br 102
(br 133
(pk 9 24 0x5b96f1ba0bdc5ef90a2f36b5e265a6236d857edb5ead9a67bbe7e5d522163ca1eb9d4ae124b19accb28717a45ec47abc8795b11bc854974cee814396bc2e7fcad75cf6af038bc87dd19f8c7548bf6f159ac22ae63956c8d7b4ffabc6633c69c89ed56c671e0b3d458b694b77edd3b750c758f1551f243413c8a8501cbc8d72ab67fc8d57f5f8814adabc9735ea422c70b038d2b7486f6a14733ee52f8d292eb62a13d8f9ab6522ee505d0ead90f25e0fc8d6bccc438bb75b43e71e2e11a441c97f4a01dac5f152dcf616a172933fe67c8fd7e2d8db36c5d42adc682db7e343f5c5f23c3bf1178d2b62f0b2fa8b8c8e26eb92fcea70148c79ef7e425ce71a67d31cd8dff02819ed7c5fcf88d26ad75a7b458c99ff8f32ea134c798d16c72391fe2b23d1aa10d326d67b32e42b1114257afa5c2ff908b63597de3ae11a60516471cab84bf3234cffb6d1af4a13a178dd6bc57d71d7f98bfb63923b5e163da471146b1cdd9917df)
(pk 9 29 0x19e0b91891ea594c8541a6794ce30299e8222a429c222ed79ff3ff36fc7447cf88928d33fb37c7ce849f2794e998d26f689a1b885c1af15ac6b62f4a539976d844283566f4a8612237ff6bc35b8de66d46178d08f3e6df5a4773b9543d70149e38a48aceb88d6c391afc5b11871c60ba2578e326bf11b64df3dbad0699b2cbf20815c7e4242e912ca6caa0ba9d32cfa85bf464b15ecf34c53ab9330ca2ea7b0d63c7840fe8c4f7197afdab6bf33cae598a92cb3f4cf2e2154cab68f862591823524b43122f441bf0b51a933c9f09ab9b6e3265ff21ead1244964f2f07388be5917f6cffa649f1185de983a84ddf4a7b90d7dbbe4534b188bef67100c5cbccb0ba159c6a8ae533ff80cb77a62f7ec1d553c2fc8bc86356cf782861511bc56877ec2326af3ca342e57b8c5f0ad6159ee35e35a906c41a671701e63f08fc56fd89aaa646615438b77))
(br 114
(pk 8 24 0xafb5261519bddd694e4323259ec6e5310af1546dd28c2d8d08f9733c35dc6676bdd71136c678b088b57d1e6de7ceb8a373da92cc9682c50951ac82b4abe53c8f54d89854a0a6a373d92c150c22b1a1fe275cbf360b1b455ee79ea126738c347515bf0dc14718f738e0baa78291c0a2cebc8a921b38b59f33fd6a6e640a2b42cc895a6b5f0ad5f15baf039649ec72665c0baf998bfee4685f9c4b99070cc8d6bea17519ee8b1ba96dcc14af29c4d1adb1cbc8157c8c8deb42457c462f8b9c6f15923329a8d7b64716b1bfe046844c7ce857c5f6b73b6ceaad4ce7ccf81db6e78f015c675d3c6ecf13e4321f06e4ebaf58a5adc99e590a847f3e69c578941a629b8afeb4a727dee07278a766dd162e4447a074da1b75052c5f59b398e24468f57)
(br 116
(pk 5 15 0x1367d568522533fc998778c8d5f06b893ca4e30b)
(br 84
(pk 8 36 0x14b8cbe150c6ea5cc3038dca6a31eeac48e5fb95ab9dfb434174c856385e3f258632b94c9e140e95a8c6173f75122b2fa549f2794848e1753ff78fc0e5725b8c1f6ebe64f2917b9e4448cb908a9c69cd439771c38a6b6d7a8ea90d2b0d3384d322b66d42f7033687a9c9754cee7089554b2ddc438662d3d523f6dac6f08b4cead84443d8d5e58d972aaf90fb98bef68a416e532f7758ea6b2e8c406ada6c4eaffa183495f2e4b77118074325a84ff2dd7d5b78ac1b46797b456cd4d3e238c0e5501ce3770a95e18afe2233db3c0af2873f13cbe6732dd60aaa2d61)
(pk 9 29 0xc77f853dd465f3dd63e7431df756e3734a93e2fa185b15b71ad4d9629641a571995a5f4316a8daf3bb08e33088cee86269b2361c5bbda2de1f2bfa51c64cd08ccbe0d3bb38dce640ecf1428eeb1c677f1830af84c0647729ffb9a642a6dee3e7d457a9bddfb1790fae546fdbdc5fb4a269b235c64880614fda67238896666a3422e4f98b8d9a3423328445fb590758de86e4a4ad33bf67fa8bff14e50afbdd4430d0ee641b12b5dc8605a112e45ee4f0297919b9850b8ca614a743119ff57c2d89625f5073dd0c66f98bd23e4174b9ea14e940ae9a8d6611bacb20da142d9dc0e1d7425bcee6d42d81de644b916b72f3c2ad7943458a1289af95a47863adc7e9942a33b9fe4b2848de52c4a4addd05362f538c03384f7f24b11d08708d3f36ec6775a185a7eb45b16e6d351c26e7b4a57815159b87c63e62d4e797f843ed4722fc3e4dcfd362adafd04462f85e03cd9742e7fc6985dc16cf3dd6e244ff9b4be4cf118b087a3f1ced95a5c82ddf9cdb068455b1c99eb196e82a4cfc41715e46e2f28775b9608c2226569a67771523303bc8582f0ed7d5)))))
(br 133
(pk 8 24 0x1f7c853afa5427e5bbbe4f10f4dbad3dddf146ec8f393534dbff4c547258b28e089f1e20e2d8c16057e7a623cbdf226e3dfe16e701f7407c4cf3ba16f1e7f9d7b4a6eb5ebe6ff5c71f2cc88d9505f96fa3d7edd41230547f9e6657f1e4ca3846ae2bef92beef4cdd578ff53bc6e20216fada38d1e2323ddc23953db3cdd059dd2a8f412b6844665c578fbebaf0e05e7d5b3ad7a732a2d922b24b9bfba165f47299754f36a58c389ecf1b52c4cda8161c966792ee31740f7e03891180ae34888d3257793dd17f)
(pk 9 25 0x11e2aab4d919b8c5f56c2b763c9e12cc8d94775cf4c27e7dd5cbd52dd444cad026d94c973d8cdfc4c81134dbaef28ac7f508cd6ee3436f3f0e8d7cc972b56a2d5522b698facf87cc213238cd0efaeb96f3f1c746df13f3dc0665c62ab8e6a30a78c3632f9fca6ce55438ceb7309b6fe4565333d04f61a0660d2ca9c38b4aebf7948a8cd31196e87cce613dbaf7102a8d23ba9fc6f44d7a792eebb7c67ad5378a7d6d19f4629dbe134fab86735e54daa24fa8d22463aab8f41a1c67b453f1d717dc47e4eb8dccf6f92c9e18dd4ade22c0d1baf6f5a1ad050f99f458a2b892799872a62fab4ce2310f1e7d3317f89ed31635ce3ad334c9fe6c7f23066ae9967171323467237899f23738bbf6c57b898b05c7f4fcb2646dcac9e03cdaa3132e95a677f389fea8d9711655c53ae5ade3a936d89b4f6de299f167f09af88d5e7ec258a096888d3e2b98bd5ce1f69750f854469967dc5631d59d9e0416953a8923ca73aca93e9f8499e6723cb7f24a964fe8d91a2513f9b47a3ff925c3479e66ef4ce6d25db247a588fffe33094f13f2c46e377)))
(br 166
(br 133
(pk 8 34 0x2bc0eb350b695ee7575b6d58a58a0aac88f491c51d644e9071c089bf4efd9ed4536750a3f81c7aa21b3ba6cbaadc316ef7eb9d5d72c97a16ef7fb27f5187e9891df3696e3d417ba3c729b0af7bc8a1a0bf69afea3e9431410b9e9f5f94313adfb6285db648d541333dcbe247abf9bf0dd7f586e3bba4add5e781c2d663a4b9ed588f58a3f85dcc1b0397814f600fafd3bf63a5b85bf647a9a8f8636c1177744b998bcaf260f7223f80cafea9a1c9ffdf5209b1f7f977ff0e9cd293bb1d36ad90f3aa1a882c0dffc035d2dc7a74ab27b828e97a8975b8bd36a13b85cac7f629d4f61b05df743d42adb97ae2bc9a743faefb745feb2450dd4063d6e66fbf8fe10f9af585c79b98372274d0476cd44265e51dd1715)
(pk 9 29 0xea86917ad367fa85960d439e97d37647a7b72e17628a4984cbc7fdf0d91a31d2f4463d5f8b20dea75e5cf62368d3499230c272b30addd960956ee535feb2691ec5b16688aa09361fa565b94e2d81c6dba6e6f61efe7ca51f4cd7fac4b9d244bc464acdcdb26b968e1bf9b9937b27af7c37dd72e23b62055fd58887899fe1772e79b2deb17a1999961b2171d3defa1f2dd1f351a334adcbb96842919a855c31f0e288de8d42456e5dca333da56bf11945eedd5d037aa1f143da3c660d6d9ff598ad6d7c7f3fbaedb2f505662f15055d6337a651abc6201cadbafd8e91588c59370e9d77c1b22ad9f37b520ac350bda0680d7e220db737ec5e5a887ba762b737ed2dc3f35cd621f56286d468c1bda71baf9d1d988746b547a07dfb6ea8b737b9ad6f0bdeedccbaea1a1d77b8bcff43ab165a735d66c52de21eda706a6e8e46561ad2f9fe886ca3f5947c63a2f3d8777d5bd2de47cd3843dbe7b9a75c5ffb144f5bead6ac2cc8934e52006c54efa3c768fa88781d676a0ef47d522518b8c5b67b23fc5150e895d1f53a510f1a528d6f3dafb4b56ba19ac5e0d371656647e2206a8af4462cb51ae1f85))
(br 152
(pk 7 22 0x2e26b9ea1127cbd413ada7209b84a561bad425ee52a5d93fa80d921686b2a225ad472b37b218b335744bab135cbd3cc22b33fa906e4c24ba7f166757c341766eee3a0e059d61234ea74288db91febef5a1f9d3f)
(br 173
(pk 9 32 0x47e593e62ad8a1b048274bd043fae6ba31652b5551b5c110459e965aab43dc14f0241fa8eb8695aadeae57e592e59f0c77023d79aba23cff0765b5617331ab3a9594845fb2ead41a2c82143ff15634fd1a0b56ac9fe8758d1a74e43cd3516c56f2e75db1560b8651c11feef34559a1b27fab725ced790dcbedaf8597b8e8b2a985ddcb8767e72e55b25ff02cff9a9fb25636da08ab3da72fb84d70975da1e2cad4447f0b85f3d6f34120f9af765a35d772e7fa7fe31e6c2e787c43f1be6a281f0884bdc34b551b58a30bdcc9ec6c4743adccab28dae5bdb61d75156ebac84424a30d16a90a43fa964a845d18a1e6b6d8451f86b8d7f7a35d1d9364e9c63f3ffc64b7edd747ac8b3696a8ab3a8897462b8231861133fbb834cc14eb88f5f26c73fe36d5ae5479d5ac52962224b91bd719b1dfc2be340b88c7bcdeb16a18c59d4441554bac7df0be7fb5f705cdb3af58291fd4f1f5defce72eaa267f29005be9d6421e5bf6c3aea2336e42f9cba359346ea4b436f9475668453f7391f9acb7a5b056791)
(pk 9 29 0xc27f5b19ab54d9ecda9fa1ba97406121517976bf1b4e8cc14d70459eeba1c7bb93b875819d90a8b49bb9bdc247b5da55cf049175d3c2fca82f44ff465193c1c488568d2adb2306b68c1b2235ed57da6d4a93ec54fc24bd2ed04e83baec1bf025dfd66f74a9edae070d8353f91308f4bc410d678bf01a89766d1e9742a558502e0b933cf0b9b4035781c36fe2bdbfeb081fbf857dcdf13c51bfd7384f7e717c89ba75fdc5e6d27cbd413a67dc87f13e680c09bacc29546b15cf63578afaa83f15e175f6e9720f227f99e0aeb8eb7b01ce8f7a822039feb90536c8973b6679747f5d82fd47fa3cea2eee66a401c145e2335ce850ff75a8b29e951af66334fcd0f648d75d254ba4facdac4fadedbd468c1d0b13f7350a9edaee726b1e063a717ea29c340ddb0666bdf6d8f6ede6982effbddca79bd62fb95b6f5ebd453f738bd8a617581587ed7a8b64d5ae33516da5616447aa5369a1125a18b))))))))))
(br 125
(br 151
(pk 8 27 0xdf863a8f75d36870184817ea0e64613abbc9e724571b3ecee2ebad14197a95862f1d6f838ffa89dd04639ba71d1e96fba776fa580bbc8f04f1eea3ba919907ca89311e4e5507e8d29c3bc3047ef790df647857d998ade989c07ab8e84bb36b3a6ea3eab9c97506460ce3e7d274385ddee508bddce0417ef75add1388c34ec2b3dacc6e5dab99465eb56cd6e7044084e4cbd3ec12fddf4f07d6dd18d7ad95c8db66b7647356cf37d7ff015736c452c28c8db70cd75569a77736d31896235bc86d3d890c0d0fc3a5359aed7ae3f23b51de6c263fa399371e457df529055c35529ddeb563935c07c13a97b3c13cdb1ea096e55a59d35512c0c822444ba7735cfb16f9f518e53e59a55449f1789f0715)
(br 164
(pk 6 18 0x1d71dc2ec18888c74d5f5d2d8aede0c463a8f0a965c5db8e69bbe6ff3bbdeb518ef131136c148cba47266685597a8cfb36c5e24471576f1928e7c723b)
(br 167
(pk 8 31 0x4d0f39a86c50fb7c2931e4937eb6f2956c5a136eebc268aef3b26d5314ca114cb7fa751ad5c4fb2541e7e4c9eb9dbd64aadd3275eac302f4e462b84e14c9ebb49e4c5de0df540f937dcef7b94e57a55a4afd3b9d8a8f4f04d4f467c828ab51964b79f70c0f3a7437795c8627ca963af0d34631a4fdab86301e74aa313ba74f83155de462a6ea1f127715d543180f3ff2bc96157b8b4b2876fa65de235be12a650603dd68f3f1f943b4aa89d46e725a3cb786311bdd3c79dd5b84f5bbca1f5c08c19e89eefb63d71f62845c5065b9f68723ef309d575d327709d09bbd9479e979c02242a4b9b)
(br 179
(pk 9 28 0x8716b6cf31cdaf3e9f66536355084b88351cfae71593d7ee50e289923ef26c2a23f0ac31ea0c19ec87c269933e05db8e70457f93aff4bed3d3cfa3f258d79dadd8fb9db64b43fde0ba3cd6e2396da689ef9058a6bfbcfb09fd1cc39f92677e329e7789926ef4f765e4991aa8475be060a5a4723f7651ee70896f3ccef6ff7a875a9e6dd8d316b5e7b2b617e8f64e11c680b9f21f9a45693df8447416b16a77f5c28a81448465ac16bc2b3528405dddba6cada6c77f0faceb4b790ffd7a6e711dacc5154696a6b2729d0e5176bbd943a02f5bbdd752763ad9f013be18ef18d6a0adf3cc8605f49cdf76eb7b6c8608b5c0f21bfc76f0ce61de4efb0ca68c4c94e7ddb90ff3a1deb3cc2208edbb9eb144091bff3e8d7ad82c5f6ae6da1c5efa520a5bd46966f829e687015791a066dcd84f882a39ac89b6d1ccfbbe7d87db6ec46daac79c07c148ff708bae7169e73e81e0a9ee078126c734b14c38a412e94326569cd79336f5e66dd5601c9c3eedc6be2510a289373b49e7e33b2777b270cb0ca59f5a8557c7b2db1cde14c8a95c0c6acf)
(pk 7 30 0x39a7827c315704740fd73ed45362129a86a6fc1889ae323938b6c14ee231d099bec58ca7a6c6a9beef4704e32115086ac5019a019b01fb71ec4f21b3e329b1d27045f44e1b77978578316e461227f6e9b1de969b6b8bf7462c64f72dd448e69552376e464e9f6e2031d2ab81448fb3917a786addb311c4f279f19eca02d51ad9ecf8a904ec1d3d7bf9)))))
(br 160
(br 151
(br 157
(pk 8 24 0x12974f79e5d94ea35fbbd35c0e278d9b4a1f70c544e6523d50893ac5a8f37d5582c618b31ce62ba63762170b319b76c50f7dbb1b5fe3bd5d5e21db54e4b14b6867a13430b101faf04e2c2edf1e8452dc3f26c17befb3dc17de3d6f942ee2b8e63d3a62787c3dd7a58ae0b55e1aab4d9befb76203ed41296d49a44e7b9eeda0789a89deff1aea42f51a618a8734b603dd77bb7d2a51ef29138635f681c7a033b84c1)
(pk 9 24 0x21ad41cc4f45366b9b4b70b9d7bdeeaac292c4a70d5d71e89cffd74fb1dfbe46416da42dbfb5fb728f0ccb5df895bfad97e5b90f37f3e5fcd0a4aa88486c759f291e8ab25858a92d89cd77ed5b3fb5add8ad431ba71e8554613438e139750444432e90c9efdd7028197e36f700f7ca4bf3d67ea8c728cc85690d8f4c7ea52276fa1f67c2e0c63a55d546ec4559f603d0d76cc8ca6a8d063d25a38877e030b01e12b50737c8ea3ee3d74e1b55c72ea6acd32d211519f67701e032ba0a1f91e9bb2b7203fcaac42b462b7797ee3c740aaf0ea19384ef23a951b1f3860effe5aaac8e0ad79e616db6774135856f94391f7285d6e41831adce7b536777fcc61d4b15f2a2b4ee16a4b30581a89742787784725277aa4c2705f954e2abfbca3e57412582e155a73a9d3248e7d9fe8f8c55b29c66ae18f7b9e6e735b32139d4f99e68c3238e413ab137ff580a86afeb9d708b0c8ef2fe7d887cb0486ae770b735c794e3941fbbd4d5e79fd2a0309c6f5e79ffca47f8ce54775d442f784b130395d352a3abf3a559b59f6cf8e5d4271c79ef9bdca74d532ba52471d418492c5aa1892bbbd1d7b9492fa90c0c7da1aac131eb627df4f))
(br 167
(pk 9 29 0x29c4a26e9d633fd371fb2169b7284aa227c789fde094543b75a0c4f276e6310eff64d8913c4f1fc89e3be1a8cae59ea43d25389db780dd8ba74a8c55e7bcb67d995d3bdc4a2adcadcdfb691889c31832cc494e956f887ee2718b4a5406af7f31dbfd71a687e840953a85be11e73c9ca9e9b56ce5dc257844365ba1807beea7f97c76562a2e56b44f16e7657ef26d0a1ca2576e61246c5be2babc6fbf65d956eba49713c9c3653a54d693389bfe543d72cf9c28e236121118c3f894d77bae75f945f151671d4632f5bf06e690b7e513ff271ebc837c729591d5d707a5f59e509dfefcc7315515ecd9f1509c056b1b89cffefcaa22ada8f243105df5562b8ffe5b2c817ae317bbabbd36c33c89cab4425d721ab9d9f72fcbf57d23138ca947c26fa9195e1b53b1a8f775d193a7d390cbb79ea25389dcedf0d8540fb4863289de96e1b1e9d6df77a8c54835909e1863bf092abedd40f052558d49e12b6c07a0c4fef7711a4fb30c444079dcbb51509ad43754b)
(br 121
(pk 7 23 0x9e0a41de135ceb678e9ff35a0cb77904d9e8323b5e5b8ebc9ae19d91284de1739ae85040f0c06172cae3f29258ebc96e2e14119e8fafb51a74d2b0493da8c7ed26781de4ab35efb0ff838abf8cf3980e79714ff58cf19e69a0f708991a07857c15badda844f1647f9218a92fbc16a8255adc9e767d61267b9726ada6cd6695247a19ad079c22ef439df555)
(br 157
(pk 7 21 0xdccecfe6d18a64a52a1227710b0380d3618caef7328ca5101e1933fe759b6061229c5806653d37c272635a3fe26f90e11e2a426a2143fd6cdc2adb59d66b84d14e27a7fe71f58ece2a42c8f97c53bfbaf32298cf8cf189c0ea23d696d1cbd139f51a90fbdab)
(br 179
(br 115
(pk 7 20 0x23c5de51e744d0bbe793ce3e784f2b727d116a4d94df1da104f4f39e157209946a126915fcfacf59e6eccd8352397e1c2dc2bd9ce13a1eb9cbf7814824d0e799a9a97c358c826cae2ef07)
(pk 9 27 0x21a0c1abaab1d0257e8706e5deb6fa1f0729b8fbbdcb9fef723e4dbf5590fafc4aac0f0070425cb95c4c07b5edf43fb6412b63277a323ae5df61e9eff78b703c31615cab0b0f7d78fa5856c3edb2d45afb5d882e32ad92d1c722da1a69cd31aa0a1fad4e3ffc54224f373eb9fe5710652fe41ef13a641aa9c96caf0cff47e0e76cad23bffc644f26b197d9b6657177835031a69e7f95c991935e1f20d19259f79f26898b10496fe639c181e713fcd3134656ec0627944179e3fdabd643cff12bc5591caeb76990b84fb5690f5e03cd7b5ceb1f6e27443efdf2d487ca2c263adf56e33e4a2950a2c2a5d96e2ad44da9b054652ae52640a9d15c483b4bd679b95c46a20c1c5c8de703f9de2a3fed465062d4adf95a7333d8ae508b132250a51c1931998f89336c1adf855d71444ad6cfb4c394a4da69ba6e2a3bf43e418c91c2cf69629c27c5190b266ab25905b05ef28a8499256860dfe72e3a51df9ed0609455ffd3734ad9485a645708945aeb397b19339f50bbcff3d933d7df07f87c7f9922bb28f85cbb478d28948e5f02f7932d6817be0a7b267f8766874ab0ec64e3426f9eb495fc8fe4b75c2cc3f0441dfcf93217ffd4534ef69afcfff194fc7))
(pk 6 20 0xfee5518c86c35097113a595c1b833d8ae063d3dfbc0e27f902fbee32bf01dd70d4f3e52395b0d8e9b716d95cdc0a761d65))))))
(br 180
(br 151
(br 110
(pk 8 23 0x7d82be87715e83fab74691f0a1c845199a91e8d056b4f028d38fa10e496097a81f1c4347d8eea7cd33e4eb13e6a1457d0809ca0e63c18fbb3232964556825cce3baa33be1a69ea23d2ea6c144bf5018970cf7f1808b02935bf039cc0ac7e6ddfa6c5a7d9dcdf384adcd47ffbd504827a157b80c868ca79e32f9427f07057d37dac0b36c73a9321ab50e2c12fd4da70a3e09f0c1e34142b32052f13c73c92640b3ca16f93c2de347)
(pk 8 27 0xf61cba14770f41ecb6ef7b70d8d4ae6d76e5ba5bd27b9197406a233e08541c31ddd2826cf2f15f9f25874eff0cbb51092bbb74125ee86dd787f6d438d4e5fa3ff6990f34e54d7b9765acd81e33cd30e4c03519fcde86b80f5726e1abc264389b3ddb9a60373b974d02296d8e5dc018db9a7679e9d1ab9dd2c5d89c11dea2eaaa1d983aaf6bdf97e7a5d86c078502b682d2efaf75192c138767f510f0aaa97f6675dd3ae7f1c14e3977118cf87d58e96c7555d39f6154121e0c1cea0be402c3edce7b30d974960710592578625d7483b335ab659a59548dce119d1061afc0681f76e3a230afe2e92ddc4b86c9b072ec3bce47b2e9523444990defe53c32e0741937cefa264b08f4a7b1d45e4c7ea8edf))
(br 167
(pk 8 24 0x1f5e71d194308bdd54ef74cdde7027cda9769a6905873766cef18c042cf1ccb894eb35aa13d9fcddf20325bdc2286353b9a4dd11bdcbb0c70c9ab782bd38dc2efc853c89349de6c0af93c889dc08692377b0c2a129b25cf76a4379ef3b1a7cbdc6ebaf9154650e4ba319546771d4ec358643f70928c56545e8769b0dce870da54f6d2a30c677a59dd3c0a9c8449bc4060c562f99f3a237389e8a9ae0a7e51dbff65089f65eba73a852a81eb331e0c62b5ab1d0fc3b7774e03cbd32acc63031bfbafb807f793cbbbf)
(br 101
(pk 7 28 0x3b46d11ae851eec93738be66adb88e60d458ce9a6277efef597e3b5b8fe07123ff90b19f7f4ab975fcd9ce9b67e64e70ecc8aefe13db8cf9d95bedc4df4a51e071cb9c6612db04afe990bdf1e41dec82bf71dd03b151a9f616ffe7f21c296a87e29b679c47338cda321291d35be962de3e91a322a829b1684b894e0a119d96e119e41c4a7b5ff7f52ce0dab)
(br 105
(pk 7 28 0x433f8d7d943091ace59e1ad9edd81f07fbfe505ccb59a9373e9b36f19e2fe54d5a8b1a87d1303a1c58d57e7fd26e85d98fe9b0066dceeeaf16a2a124b329accf798ec9ad0e4576e9a353b0ffca145fa88ec0e7777a538d51a7b826fa684a87c25ee74153a5ef3ec3ab701fd6f3d5064f55)
(br 90
(pk 7 23 0xe5834d4467d97db67b3b8bcca0a1aa6c8cebb994f65ba351f5f85e1422994643b2d16ead0b1dfbcfedb3ec7fed30b61fa9db8ed3754ef01562018616914fe7777935508ce61ea1bb725efafc870443c06cf)
(pk 9 26 0x10601e1acd872278fe5776fde0a3d0dc1815ae3227813b1650763ab01dfa6c2c8e96e997f5b3b8360ff0622964641c7fad9f601eeeffe3be7c73541abbc148dbe118edc161bfb6f12c9b242d320317a6e1c43dffcad1ccf3011ab3edf77b3c4f3a133b3bfc886467b86b6a573ec9611c642c067ac982a8c0a659b091bd1e33cc4c8c4b2d5fcee464e42d327d95bde1cdaa1db6392b48db78bfca039cba499e3ad9e742432d21a551a7b25a84d24c6a7d3b9afdb139b0fe461653bb1058d5ebffe431dd0e03c6aef125aa6c350302a463e91931cc257e159e130d43fa6c6a5bbd657dfbbc4647020e7c66e81e0725ef97ea30394eadbd6f1c1791d348651a85eee4c2426be690a9b6bc3ab7288f3a14391a3c0d5f74a894a6cf358d1fd908cf33316e048c8988d5582a3d9e15d9ef63b88dee69a6a1d363a820e7d0b7f85e7e479265ba1dca8d47a6c47eb1dc460a8f2dfb70e44ddb88d98d348d2d0b40949e7ddeb15c468fbe08c5a45cfbb73da1854ee03094d53667f79df5))))))
(br 115
(br 195
(br 127
(pk 6 17 0x21ff269beb9c7bd47deba1c4c3614ebb3c254408a1da6477d3706abe34dfb45f3320fcc373aedcb7)
(br 167
(pk 8 22 0xd7f79ae5bd46699b66e8e286c4feb9afd234ebf8896f5e032796fea33fc514024536844bb7b96faa324053622ae27bcfc826be2fbccd332965ce6d778df7c3734dd48b7e75ce9c38d364c69c5936a762099e850093e5b5fa8ceaae35add2b8c57e4f32ad8ef9d955eba1c69f202af1bad6686edf18c75d6e6d0daaba9e6ad88bf4ecb4d3405be26f5f2793ce891827e5d4b74dfac2b9b4e9afd2203aa12bdc3da2373cfacd31ae4679ea4db54db2495651a9de6bfe9e546b55b84d6f0c6573bc45eef5a1c5bc6b9c77cd9b96404f23577)
(pk 9 34 0x1db8467431b5c690bde770e86dbeede6aa2826fa5547ddd97118aa2be1b594e9efc9db8e8757ffb4e21365419a0b7a12e7132f86dee153517dddfdaa33706ef7c9710c6cf26aeba1f32e79a34468264aaa3ccba1f01af91c9527968d6da76ff447e497df5c5bf9f06a470116f6462bcfc823df1b9d47e35a2de6b9a12114162bbc4618d0e1dfa67bb7393c86fd7f58ef23f32ee52d238e9fe3308b4b9d7e652ecf6ef72b5ef282fed08adc98e4d7cd411a09970523b5e72a3f19e2a6ae7779febf08fd1e6ef197e8457ebe1334b9c75caf734c262eb723fec814766c233cfb723e84350b4ecebc099f04b6bbe08f484a4f791bcd19446ae0de698b612fd729cbd756d1f4d839adf38cc23ef39c79fd508cdde57813afafeb43ff5eeb46e3d67809e976282a33291be80adc0e116f9f46a9b5f8f5354e4d4688ab7870da87015a88d7e83e304c8d6feb0b74516e67ad5d6e2afcd61177a3d1a7655a7d9b50849d9d78f3e21abdc78cdfd67d8721c0bbf5)))
(br 127
(pk 6 23 0xea15f27bf9092ca1c4d6c52a372bf57397cdf824f93ccf47ceb7e14d274151a9df46eddfb)
(br 190
(br 171
(pk 9 29 0x6bea33dc4f35f0c605f705e09ec263ead338cd48d7acbc0bd68be8d3cc52f59c57c5df5d0f4d8907997ec9f5be350bd8a79bcbdc8a3a14bda6fb3ed6800f8635f20f02e6fae53161c67c2cd891ce25f1af8cc0fc75df79b2504f2fa46f11d3cd7cdf7adf4bd0e2f8d4e335b184dc5f55c241e67bd67992e1af5c3cdc7e9ede138b59bf9205da60b99c46a6ff43d1a879a791f5e6161f0f36fe7c7dc56faacd1e6be6780a4d350897f25d73ebb2df6bc4d923517fd68d4391e84262902b893df08914d6872afd3cd1e8d4d4cca226c5485e719f69949327d5cc83df30886a4b86322a3c79ef8f39a558726fd19b9cc533dca55ebfb8cfa3de67789be8ff5879b178b9ccb8cdd8ba935d7130a2c9d3e9c77c6a35d9e2509baf92473705c3f6afbaac622979d98d2363c9bd675372851d0e47e6b7bbb9ce67cbe397adafdf1e6666fd091d0f8db9277edc1d055275df45d44facb9cf1e82333ae319d7f71acfa2e65de9978a4bea35991dd5eb2dec71d3cf7c34de7420b56647dfedc82ab348c34fae5f73bb726bbe8f02b3ca187c8a77ef)
(pk 8 30 0x29019be317cd45e78156f9564c1281bdd66a32b849c547742adee35f26f9bd0f6aeffc31946d496db99186c9b62a86549a9e2c9afce6fb15ce5f370be351193c6eee0bee2bf264d8baef30a710aef8f312edc7d791b9af88d415071f78b5e0379e9abc29b1bb3cf59e6fa2376e7dc57704d6e14d76bc66a1055be03f086aec7cb8b74a72799e2bde68c6eb30c67aed4f58388f3e3894e9b43bc2371af384b817320f4b173f65dbbea1cfaedc15e613f223508177db7a37090386a7418fd5e6fcace98976b8cd422aca74385598631ba8c87123cf9deb0d4a167afb43b6a0703c3717fca6bae2367d5fa87b54566a31b88daff2073aedfc9ef41))
(pk 8 26 0xf23cfae2be60402a762d8cba9154099a551a3d3d7ce8f2680d46b62c591f23af90380d92749e0a1204f90d9786eae15da7e10e91b9c01e44da5d9d63709792f1d38e2b1d49eb3ddf0dc17eb0e1d799b0e23bd95517599079976486a3d11a55e12b829afae2917f6e3acb5538295fde0537d42dd09778e5376dfc4149e05c6dae9501ddbbbcbcdfeb2276e3747b69c66a6c91eb9beebb9ce80eb78df1776e951d1a8f6fc951eb94dd511eb9668054b9d0e328d40aae1ef517fd60bf5c377702b7d348c75a8f784f0d819b5d208973aaa011df20776eb7))))
(br 119
(pk 0 0 0x0)
(br 110
(br 190
(br 127
(pk 8 25 0x63906ea74dbea34b2c9a6db3754efadf754b79e9512d64ebd089f7b12c0f29c6ef717bace9d5a26311f9727c22e9cba24570b8628c482b0df659df942836eb7c6ebf4357887f7e4f359650c295b5625e8bd464fb3c2b59e5380f36b74fb0541b1c5f042308a96397519fe30aaffe9a67db6cfe0941a9cfb045399f0c4f5d1a6ad23cd30b85114fe470b63f384c4f8b3f8d32b44407474315bd77c73718fe751cb754269e3f9)
(br 151
(pk 9 28 0x7059967de434c4e647bccad462b7725c79f7223af8fce29f1bff98ff4eb84677fa569931a9f15a2ba7e6a136382be8a74fa64fbe51328f7d6b03a79ca4c9cd5cc23fd4f9331a7a50779f4c117e9df24e5860a64c6a848eea21e2e13c5c2144f8a9f52c8f03ce7eb84873dff2c311ff59721d5e0567f1c0a4fd09d79914e0ef225f55b9927bc7857c7a8857a64f8bc87d59e057573806ea5a46f5c53af85a223efd31974715a2fbe83fdf278cfada6c55cc4ff2b6d926ff8c69491951ff8719899a645634c35de948ac5ef3f66a26db4537e34ee99245f54e33f42130ba677f1c2fe7da8d7a525bca16ccbbad132bd5a2f80dca5b93c9f7b933d7e72849f9b01c0a5f3852a877294ef19752275adf4f91cc7ebbc917731629c5f56f1d044f3a64b9117a98cdfb62343c15077304f1d04965f855b1a1237d3198d042e6d56c323c53d0bd378f9491fa11a39d474e47c853b4df52abf78d1416b188bcbffc0a578fa4c83b685fa82d3c6da251dcc2a7d2f7a6cf39d8e737f)
(br 167
(pk 9 28 0xb779e1461bdf943fbdf938897ddd0477ce2af3aa0c4bdd7174e097c9e449b6df3d8dc96079d53f1c3cac9497d9f78c70894062375d0c2214a211755993efcee34dbfeec501e4b2362876d2bc94ebe26451cadff2868729ca37ba194e8343ab5fc461c2319efce0b97c6b3871de3f3cf3da26e579b1853a84cb97dd6b9fdc398189cc9c42b45efa842657851e7c2dfa61301eebad0e7ce23317c7d71ee156e653d095a29c2e79dd7f1ff9ceb9fdb7d6c0f8e2fe6d01e038f1fdbe1edeb8b1c2770ebf1b6c7f0bee6d3ae699bd3940f24a1793f81723f737ce11fc98df325aded6e64543a1f1693194ee272bfb9c4c66bc76df5c72bf9338e3dabe0af11c31e1cbae1736da6318df05dcbc54259ed84c2f5dee0c6da699dd5b589ce9529c7febe2639d11ed35e3fa28b58c33873b84d7d1ec7fb2206e2b60f7c6ff5fea8458e44b0aaf56317df635d5cee9f)
(br 171
(br 102
(pk 9 24 0xf46f1a0997018982ed63945c4da64c67a5db35e8f6790e16c237975e39f5cea2f7621575ec60ea6d53cb6dbde51a52bdcef72780c8c399efc90e4a935eacffa34cf191c734c8d34697d426bd78b7b447265f5e360d8800f85a743e114a75f5c2bf73f295a6780df634cd63591a67abf5e8f3691e7b469c68ba891e066bd0e67fd17df4cfb621f71fe4579ad1c6b73a8854da86539cc28a74c82e39d446073ab3c58d7df66e8b75a2dea73ad13eb8dc20b56edbc3e947d9ed05218b118b8ff9e951ef69f6331ff52d317ef6fd05e3ef9ee232637535b9dfb514b35e1ed036bd7d9f5736d9e346a55589ff0b4ef27be500ce4e52b79c2fd8c2e8d8f37418c7b4ab579323c56a3cff99eaf3306ebe1620ca4ddae62b1cacde42a2f511b7a97e0601bfe0e2f800fbb71378accffa2344d1ef3d5ce157d01a1bb9e42efa6ca1f5b1229358d2f94eae61a7d55a7fc56f3888060b3d2c69afae150b6dbe7d7ffe6fd8dc4dcfd71ff05ab472c2b78c9aafb9c98ddb854e62fe3f1)
(br 97
(pk 8 28 0x1e97246e653ee13c9797f974375f4baf2351c8d7a5110cf88fdad6fa3dc2e2687f5f9f34e84a4d7a0ffb70cd1532399e94af0cfe8afedcedc5c2f21e2667fc6993eaf9e34f26ad33eca5ed07b75ff343f5c5f7dc702e45db639acd71c2ae10e133007bff2f76efa26ebb3cad10c56e491fc665c22416ceb81803678cc9e65dac03991e35f85b0ccad9b10d7a0fd0fae1579628e162dad8addbc69b171dd7a521e756d1333e172fd082e5f75ca710f1315b92faf1cd419a6aedc46a1171ffc917dadf68b643624c9ac66d7a85c7709ff119f63fea74f8c5b5f359973fe8ddb3aedb130bbee3ef84f9ac2ff4fa8ef73ed0b6cf199a651ac71cc1756f5a00ce5f7436fc69caa12382b7cbd8ec2b1cc01cc8e1229cbc7ae6ff6e37d321135b1faebe2f9305d3e00e3415be26cf7de7)
(pk 8 24 0x257e9995e86f775de37392a9775aea46e398fdb9193264a37aef185a7b57dcec70a76e8e3944d8b6c7874c8b5ce472633590515e3db29284e6096d350f5c23131b25e9bb5a54362eb45d8e8d993a95e8e4699863f5e679c2bc4542330ab6c981598d45b6bc72f0b3e5393193e2b5e9b7496a1784176d7c35afa6a6d32e4f9a6e71c91c98fe98e0739ef9e4f22bfdc23071533e7ffd499698f6fd01d8ac2e2fb95324ff6e7b8f3dc5eedcfb4286ee31c8fbe7585dce790a8687729cebefb71)))
(pk 8 27 0x11956eb4b1ba8cb7b7ca7714b618db566ec45787eb54ac86b75f8b541b5cb79150c0edbd1471dbe3d79e4d2b33f2da8d364cdf886464367becc7e22a36ab4dd2bad40f2fb42cad13ed4b4f0635930ac0e3751afc75a8a582a078af4f2ca567b41bb87f3740e2cd6d705f6287ebed2598e2a21fc1b1d1f897678919fe27113e436b5ce998e96ec424ae95b6f536e2862bc997eb72b407964f61471dd03)))))
(br 157
(pk 7 25 0x3b70c7ba4fb5351fdf647e230561d7e3f9ec076a3115e9fd435d3fdcf7822b146c8899ed47444fc90ff2214151def57f648fff776e5e80e543691a59ba088b7b82e545a26ae2be6c32f51bb24bd057b849d654ae2301e9b25f5c8f7d3d09c64754f15e757f9dbaf545588af64818db232a3263c8a7a3ac7cc80787097577aa2cf80a6d3217ee20a5c074f11ef857a7fa6e3)
(br 171
(br 102
(pk 8 24 0xd7bc858879a680f95eeb4ee7fdd72c62235ee51cb6d8b68a5f1ec4414e5a12bd5ce1c85b9926173aa795a532807e34a7a57b38c2536bdd2a0aeb95ef31a79562578984c45d6a38eb664f6a10523e158666bd163c1139b7c469d51aee5f4505f7daf23f479f647cc9b851c996b264bf7e714c9c8e66fb89bf1afa37446d34513c0bd4cba0a84471eeb4f7772382c14ffbadd789af1391a6dc2392622f68d79321746b691cdddfeac932e32f58942b628ff5cac42b9cd7a6794075f3a95e46f5c99be271e2ea286bc199462a24f562077916f46d0a7574db4e5a8457472dadf9d44fae562ebb7547dc5fedf89af562dc28ff5aad)
(pk 8 26 0x3b701e893ce537a478b8735127b5f9f1d7be58f9caf78c8fbfc3fcdbeb32f1997470542d4778caf6bc087fc3cd4773dbf43ffef56c4b7ab10ba840ef1f95e9abeb68e5ea57bea6a4cb8d1ff27385bbe2378c2296a34ff7999eb8ebee9bb924cedcba157b394227711907de540a51263125cf67d021295757b94e8716b94454d5f4ee02236da1c0cfb5f713d2efb5e453591fa90e2afed649bb58a16c03db285c64191a06a71efbea2dd4af5a6e93fb71bfdb90f2379cd79adf638d3546b4c3ff9501f7134c69f5791c60ead284df5f261ed2d8933894eeb4e9bfcdbc2b04a16c62037999df72907e34a8ff45eb8beeb80ccff8ce337fb73c6edd148e87fa2d7a8981cd738de5328d25c73628298bee0b4f2a53b68b))
(pk 9 27 0xaef77d51598ae3fdf9b5efd495edc5f128d70a36988ba2cff0b23a327f0947feda03fa80d66313ae0cb225b7fe6b8289bea0c8fea39b8c17413eb8f52c9e8de9440839eebc656a851ac500e0c71e4a32fbd72ab0c624ea2cdfa8a329611dd422568e7ba758f5b4a02b325bae1259057b974dc8315d07a9c6c518a5b2c84839baf3c0eac4eb1e95ac92595db4a74ddb8963bbeeeb96f3de09066e0a8d2c8c594832ef912ef9bb775c45165d7b00df353a0f9471a6302cc8ba25175ed094d92caf23df375a53f7db9069704b456e72ab8470bee254af71933dcaf071cabbd7175dcca376e904ee71a54af10622033bbf883113b83945b088b20c8fbfc3b14776bc98c4d1f32bf3ffaef53ffa0826144569c7cd789d6275d0798c05f9fd35e2e3238cea7efbd38d5e7b75c8cfb8bbf7cb7cdd412f46eedc82b71ae41e7d5eac5fb18a5545ee01eaac1c47f7eda72c82b242bce6dd7b8115d02ccc79efbe7bf2414b3ff8ff0382d07aefa6d1ec9229dde301439064785cc63accc7c5ba8931741654f4a0af1a3c57efa1c53f5d1f79229ddfdc6ad4f))))
(br 167
(br 199
(pk 7 18 0x2efebea3220d475abd368d06ae94e63f9ae8d27c375cc4c4d0c6699158edbcfb6d828e19137628d4069bd9aa41e4540fab687738262ea4fe7fc267f128ffebeb82abd2a95aee1fc6f22c5fa433d)
(pk 9 29 0x6e93e3d6f8dc70a6ccfcd5574e5698e249e3f8895e08b3e1527c4fe2bc7d71642855c71312847c94618aab21122b5e377f7649f6de6f94e28bb3e7658acc6ae6d3289b9f975ceb14edacfbb22d20f08f28f3dd0f517f6deae6c539022feae6c52299847bfb6f628d7d7228b8e4007d5ec7148cc75d485452f68b728bf1e9aa13cbf934b57f15e319b8254d6d3c9aec675eb9933c95e0bef8debcf01b166300fc9f36a8545ff0a7aa197cf24d8a030abb85f1762c38feeb95e73073161cc2e8a39089ff05d4f381bf2e735c7334d8eae6dbc5fa2eb93e6d09729c5b313cbbfac137285dcea54239a89c218569a2637517b5fd8ea127d0e7ed62b9c2e77fa56205d8b627bf8a2fd0943c03e950db3191bb9ab995e12a3cc5e705cc48f0bab984451f2175f43bf9ce4d27f43ffd4737d0aab9bbbce44f585211399e3df58c57b7de68737e685fdf173c933e629ce62537db49aebfd1cabe6e7a6129edd97b9b5426f98d73912f44b293d9b5367ae1848f3377508aa8f6bef74ee35))
(br 171
(br 124
(pk 7 23 0x3ceef5c5f0757085ff18d4708eb86abeff9bf630f37f3317f318631e2b70ac7acad7579d08eaf325b42d81ceb5fe5047e8eaeb988ebe2d93d5545fded055d71ed00fae1b7503931ef9bfeb7d19f2e0c55685f5cbb78f31fc233505ff18d5b78545b9717f7c72fa3ccea379cebba85e29eb39fae9f0d6e75f7d85f8d3591bbf8e7577)
(br 166
(pk 8 22 0x6c4dfcaf19903ed682ef33c7eb75c5ffa6bc6a3d80fc0bfcc4a34a09afc78aa164f318fe268f46d087df57b8ffe31ff3e2f23d7d34178d1efb219bc6f3234d29b7fac74c774d6f1afafbda3ce86d89d91178ad1a5578fd298b7632342eff83af3003e55523e6bfd0f17d5e743cf38f09aa998c7e268f291f7c03e62d89ee82eaf75dfcaa1cafcd3ab6f47ab84dbde7ebdf26bcf1c8547486df518540fd4dcdae1357b7545f714512606dd5fc4d71f8e55afaee3f863be12b14744cd6457dc7)
(br 173
(pk 8 28 0x87aabed62ea16bcd33ba1c271a0bb3c2247e337f2aede13cfaf9fd9f46bdc1446b95fdb6a4971fe1cf1b58be6643a3f05f6f05e84f192e68b0bed7ab50e18c74459a698459f72edbd8b6305855f5384b1bb2f18d46d97c2e298deca1d34ffd717df6c70f9935785d8a34a1ab1de605d0ebe69b6f3cd1ee5c9a7993e25edc7f3b93e8ff586d7f63a68f346afb94f681f6636de4f943cbbfe4d29dca66326f184f14ee4f8fe23f475db765eeeb9e6f5bb758cfe81f23ddc56af9d7e53a9fe34227fd8efbce0b1351713aa3326333cecbc6358f356db16bdd0f67c52228f2fd31b9c663cd35ff3c742be0b9d9ebac63347b6da63c7351a2fa927bd61117de60bbfe2fc7b9c5fedc7fccc4a2f85d54d37ac2af6cedd9e2e10b11660e633d63cc5ede0cc45f6c7df)
(pk 8 25 0xd7bcd046b9aedccf1ed3908a1c6986a266633f1c9f1c9ed7d85611072be03ab5fd44fb369c03e46af91e8a1c27fec91ae87931702f1e67d7de63cfd62fbaac679f6e47c387f5f316f7cccdf2a8b8d46fa6a345f6f1d7aa67ac679a1cea57ac64d47142ab5e8d67d7cf621eeb86c72fec5e505bd6479372a1dd734cf351cc623dd919bfb940e6decf62a893e1176e161afd013be2eeaa285b3689e85b26b1a6bb711f8d4279f07b6a8ba37dc2c7b793d065f5127cd934d55d45fd61379a1c11fbcba913575d550e3343089e675a886ac71cafb708bfcadbcda0b8cd8b6cfac6113cdf50fcba855cdff0077f62845b6fa69a927c75ee1501aabb715a7663daf6e11723f14bfe7d6b50bb8262f7d7acbe11526d97c2db7ef88bdb9cafe7fc67c7887453fb7e0baec7e7))))
(pk 7 21 0xbed04407ca35c16350fda8a873cfac82d89e38b840d6d65b0e77e6e818e51ad18a98f8a41b1d5a28f1d2cf35f965f435469d508ccd31306bca9a030b4396e140c64c061ce0cfb368c40f0ce5c062deb586bf25a78cfc37717ca56a01d4bb8a65b06a7a7da1cb5798358629f587a870a297f00faecf)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c hc ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal ha) closedAll.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal ha) closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2.result
